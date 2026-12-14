import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primorials, Rough Model Definitions, and Elementary Mertens Upper Bound

Defines `primorial`, `primorialIoc`, `lambdaQ`, `lambdaQW`, `roughQ`, `sieveD`, `brunK`,
and proves basic squarefree divisor identities together with an elementary Mertens upper bound
`P(Q) / φ(P(Q)) ≤ exp(8) * (log Q)^3` derived from Chebyshev's `theta` estimate.
-/

namespace MrtTt2018

open Finset Real
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Primorial `P(Q) = ∏_{p ≤ Q} p`. -/
def primorial (Q : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, p

/-- Interval primorial `P(w, Q) = ∏_{w < p ≤ Q} p`. -/
def primorialIoc (w Q : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Ioc w Q).filter Nat.Prime, p

/-- Smooth-rough sieve approximant `Λ_Q(n)`. -/
def lambdaQ (Q n : ℕ) : ℝ :=
  if Nat.Coprime n (primorial Q) then
    ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ))
  else 0

/-- W-tricked rough model `(Λ_Q)_{b, W}(n) = (φ(W) / W) * Λ_Q(W * n + b)`. -/
def lambdaQW (Q w b n : ℕ) : ℝ :=
  ((Nat.totient (primorial w) : ℝ) / (primorial w : ℝ)) * lambdaQ Q (primorial w * n + b)

/-- Roughness cutoff `Q(N) = ⌊exp((log N)^(1/10))⌋₊`. -/
def roughQ (N : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ))⌋₊

/-- Sieve level `D(N) = ⌊N^(1/100)⌋₊`. -/
def sieveD (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 100 : ℝ)⌋₊

/-- Brun pure sieve depth parameter `k` satisfying `Q^(2k) ≤ D`. -/
def brunK (Q D : ℕ) : ℕ :=
  if 2 ≤ Q ∧ 1 ≤ D then ⌊Real.log (D : ℝ) / (2 * Real.log (Q : ℝ))⌋₊ else 0

/-- Upper Brun sieve weight supported on divisors of `∏_{p ∈ S} p` with at most `2k` prime factors. -/
def brunWtUpper (S : Finset ℕ) (k d : ℕ) : ℝ :=
  if d ∣ (∏ p ∈ S, p) ∧ d.primeFactors.card ≤ 2 * k then (μ d : ℝ) else 0

/-- Lower Brun sieve weight supported on divisors of `∏_{p ∈ S} p` with at most `2k - 1` prime factors. -/
def brunWtLower (S : Finset ℕ) (k d : ℕ) : ℝ :=
  if k = 0 then 0
  else if d ∣ (∏ p ∈ S, p) ∧ d.primeFactors.card ≤ 2 * k - 1 then (μ d : ℝ) else 0

/-- Type I sieve approximant associated to prime set `S` and divisor weight `wt`. -/
def sieveTypeI (S : Finset ℕ) (wt : ℕ → ℝ) (n : ℕ) : ℝ :=
  (((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ)) *
    ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d => d ∣ n), wt d

/-! ## Basic Product Inequality and Squarefree Prime-Product API -/

lemma prod_le_prod_nn {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a t)
    have hft : ∀ x ∈ t, 0 ≤ f x := fun x hx => hf x (mem_insert_of_mem hx)
    have hpt : 0 ≤ ∏ x ∈ t, f x := Finset.prod_nonneg hft
    exact mul_le_mul (hfg a (mem_insert_self a t))
      (ih hft fun x hx => hfg x (mem_insert_of_mem hx)) hpt (hfa.trans (hfg a (mem_insert_self a t)))

lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp => (hS p hp).pos

lemma prod_primes_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, p) ≠ 0 :=
  (prod_primes_pos hS).ne'

lemma coprime_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S) : Nat.Coprime p (∏ q ∈ S, q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  exact (Nat.coprime_primes hp (hS q hq)).mpr (fun h => hpS (h ▸ hq))

lemma prod_primes_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    exact (Nat.squarefree_mul (coprime_prod_primes hs hp hps)).mpr ⟨hp.squarefree, ih hs⟩

lemma prime_dvd_prod_primes_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime) :
    q ∣ (∏ p ∈ S, p) ↔ q ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hq.ne_one]
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    rw [Finset.prod_insert hps, hq.dvd_mul, ih hs, mem_insert, Nat.prime_dvd_prime_iff_eq hq hp]

lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors]
  exact ⟨fun ⟨hq, hd, _⟩ => (prime_dvd_prod_primes_iff hS hq).mp hd,
    fun hq => ⟨hS q hq, Finset.dvd_prod_of_mem _ hq, prod_primes_ne_zero hS⟩⟩

lemma card_primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors.card = S.card := by
  rw [primeFactors_prod_primes hS]

lemma cardFactors_of_squarefree {d : ℕ} (hd0 : d ≠ 0) (hsq : Squarefree d) :
    ArithmeticFunction.cardFactors d = d.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hnd : d.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hd0).mp hsq
  have hlen := List.toFinset_card_of_nodup hnd
  rw [← hlen]
  rfl

lemma moebius_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    μ (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  have hsq := prod_primes_squarefree hS
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq,
    cardFactors_of_squarefree (prod_primes_ne_zero hS) hsq, card_primeFactors_prod_primes hS]

lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      Nat.totient_mul (coprime_prod_primes hs hp hps), Nat.totient_prime hp, ih hs]

lemma totient_prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < Nat.totient (∏ p ∈ S, p) :=
  Nat.totient_pos.mpr (prod_primes_pos hS)

lemma prod_primes_div_totient_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ)) =
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  rw [totient_prod_primes hS]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (hS p hp).two_le
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hcast]
  field_simp [hpR.ne', hp1.ne']

lemma prod_primes_div_totient_ge_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.totient (∏ p ∈ S, p) : ℝ) := by
    exact_mod_cast totient_prod_primes_pos hS
  rw [one_le_div hpos]
  exact_mod_cast Nat.totient_le (∏ p ∈ S, p)

lemma prod_primes_divisors_eq_image {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).divisors = S.powerset.image (fun A => ∏ p ∈ A, p) := by
  ext d
  simp only [Nat.mem_divisors, mem_image, mem_powerset]
  constructor
  · rintro ⟨hdvd, _⟩
    have hsq : Squarefree d := (prod_primes_squarefree hS).squarefree_of_dvd hdvd
    refine ⟨d.primeFactors, fun p hp => ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    exact (prime_dvd_prod_primes_iff hS (Nat.prime_of_mem_primeFactors hp)).mp
      ((Nat.dvd_of_mem_primeFactors hp).trans hdvd)
  · rintro ⟨A, hAS, rfl⟩
    exact ⟨Finset.prod_dvd_prod_of_subset A S id hAS, prod_primes_ne_zero hS⟩

lemma prod_primes_injOn_powerset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (S.powerset : Set (Finset ℕ)) := by
  intro A hA B hB hab
  dsimp only at hab
  have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (mem_powerset.mp (mem_coe.mp hA) hp)
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => hS p (mem_powerset.mp (mem_coe.mp hB) hp)
  rw [← primeFactors_prod_primes hAp, ← primeFactors_prod_primes hBp, hab]

lemma sum_divisors_prod_primes {α : Type*} [AddCommMonoid α] {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (f : ℕ → α) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, f d = ∑ A ∈ S.powerset, f (∏ p ∈ A, p) := by
  rw [prod_primes_divisors_eq_image hS, Finset.sum_image (prod_primes_injOn_powerset hS)]

lemma prod_primes_dvd_iff_subset {S A : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hAS : A ⊆ S) (n : ℕ) :
    (∏ p ∈ A, p) ∣ n ↔ A ⊆ S.filter (fun p => p ∣ n) := by
  constructor
  · intro hd p hp
    exact mem_filter.mpr ⟨hAS hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩
  · intro hsub
    have hA : ∀ p ∈ A, p.Prime := fun p hp => hS p (hAS hp)
    have hdiv : ∀ p ∈ A, p ∣ n := fun p hp => (mem_filter.mp (hsub hp)).2
    clear hAS hS hsub
    induction A using Finset.induction_on with
    | empty => simp
    | insert p s hps ih =>
      have hp : p.Prime := hA p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hA q (mem_insert_of_mem hq)
      rw [Finset.prod_insert hps]
      exact (coprime_prod_primes hs hp hps).mul_dvd_of_dvd_of_dvd
        (hdiv p (mem_insert_self p s)) (ih hs fun q hq => hdiv q (mem_insert_of_mem hq))

lemma coprime_prod_primes_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    Nat.Coprime n (∏ p ∈ S, p) ↔ S.filter (fun p => p ∣ n) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hcop p hp
    rw [mem_filter] at hp
    have hd1 : p ∣ Nat.gcd n (∏ q ∈ S, q) := Nat.dvd_gcd hp.2 (Finset.dvd_prod_of_mem _ hp.1)
    rw [hcop.gcd_eq_one] at hd1
    exact (hS p hp.1).not_dvd_one hd1
  · intro hnone
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hS p hp).coprime_iff_not_dvd.mpr fun hd => hnone p (mem_filter.mpr ⟨hp, hd⟩)).symm

lemma sum_divisors_moebius_div {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, (μ d : ℝ) / (d : ℝ) =
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  rw [sum_divisors_prod_primes hS]
  have h1 : ∀ A ∈ S.powerset,
      (μ (∏ p ∈ A, p) : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) = ∏ p ∈ A, (-(p : ℝ)⁻¹) := by
    intro A hA
    have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (mem_powerset.mp hA hp)
    rw [moebius_prod_primes hAp, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Nat.cast_prod, div_eq_mul_inv, Finset.prod_neg, ← Finset.prod_inv_distrib]
  rw [Finset.sum_congr rfl h1, ← Finset.prod_one_add]
  refine Finset.prod_congr rfl fun p _ => by ring

/-! ## Primorial Splitting and W-Trick Reduction -/

lemma primorial_pos (Q : ℕ) : 0 < primorial Q :=
  prod_primes_pos fun _ hp => (mem_filter.mp hp).2

lemma primorialIoc_pos (w Q : ℕ) : 0 < primorialIoc w Q :=
  prod_primes_pos fun _ hp => (mem_filter.mp hp).2

lemma primorial_eq_mul_primorialIoc {w Q : ℕ} (hwQ : w ≤ Q) :
    primorial Q = primorial w * primorialIoc w Q := by
  unfold primorial primorialIoc
  have hdisj : Disjoint ((Finset.Icc 1 w).filter Nat.Prime) ((Finset.Ioc w Q).filter Nat.Prime) := by
    refine disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [mem_filter, mem_Icc, mem_Ioc] at hp1 hp2; omega
  have hunion : (Finset.Icc 1 Q).filter Nat.Prime =
      (Finset.Icc 1 w).filter Nat.Prime ∪ (Finset.Ioc w Q).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hpw : p ≤ w
      · exact Or.inl ⟨⟨h1, hpw⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, le_trans h2 hwQ⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  rw [hunion, Finset.prod_union hdisj]

lemma coprime_primorial_primorialIoc (w Q : ℕ) :
    Nat.Coprime (primorial w) (primorialIoc w Q) := by
  unfold primorial primorialIoc
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hpp : p.Prime := (mem_filter.mp hp).2
  have hpw : p ≤ w := (mem_Icc.mp (mem_filter.mp hp).1).2
  refine coprime_prod_primes (fun _ hq => (mem_filter.mp hq).2) hpp fun hmem => ?_
  have := (mem_Ioc.mp (mem_filter.mp hmem).1).1; omega

lemma lambdaQ_nonneg (Q n : ℕ) : 0 ≤ lambdaQ Q n := by
  unfold lambdaQ; split_ifs <;> positivity

lemma lambdaQW_nonneg (Q w b n : ℕ) : 0 ≤ lambdaQW Q w b n :=
  mul_nonneg (by positivity) (lambdaQ_nonneg Q _)

lemma lambdaQW_eq_coprime_Ioc {Q w b : ℕ} (hwQ : w ≤ Q) (hb : Nat.Coprime b (primorial w)) (n : ℕ) :
    lambdaQW Q w b n =
      if Nat.Coprime (primorial w * n + b) (primorialIoc w Q) then
        ((primorialIoc w Q : ℝ) / (Nat.totient (primorialIoc w Q) : ℝ))
      else 0 := by
  unfold lambdaQW lambdaQ
  have hsplit := primorial_eq_mul_primorialIoc hwQ
  have hcopW : Nat.Coprime (primorial w) (primorialIoc w Q) := coprime_primorial_primorialIoc w Q
  have hnb : Nat.Coprime (primorial w * n + b) (primorial w) := by
    rw [add_comm, Nat.coprime_add_mul_left_left]; exact hb
  have hiff : Nat.Coprime (primorial w * n + b) (primorial Q) ↔
      Nat.Coprime (primorial w * n + b) (primorialIoc w Q) := by
    rw [hsplit, Nat.coprime_mul_iff_right]; exact and_iff_right hnb
  split_ifs with h1 h2 h3
  · rw [hsplit, Nat.totient_mul hcopW]
    have hWpos : (primorial w : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos w).ne'
    have hφWpos : (Nat.totient (primorial w) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (primorial_pos w)).ne'
    push_cast; field_simp [hWpos, hφWpos]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · simp

/-! ## Elementary Mertens Upper Bound -/

private lemma prime_pow_div_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, p ^ (n / p) ∣ n.factorial := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    by_cases hd : p ∣ k + 1
    · have hdiv : (k + 1) / p = k / p + 1 := by
        rcases hd with ⟨m, hm⟩
        have hm0 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · omega
          · exact hpos
        have hpm : p * m = p * (m - 1) + p := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hm0]
        have hk : k = p * (m - 1) + (p - 1) := by have := hp.pos; omega
        have h1 : (k + 1) / p = m := by rw [hm, Nat.mul_div_cancel_left m hp.pos]
        have h2 : k / p = m - 1 := by
          rw [hk, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), add_zero]
        omega
      rw [hdiv, pow_succ']; exact mul_dvd_mul hd ih
    · have hdiv : (k + 1) / p = k / p := by
        have hmod : (k + 1) % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have hlt : k % p + 1 < p := by
          have hklt := Nat.mod_lt k hp.pos
          by_contra hge
          have heq : k % p + 1 = p := by omega
          have : (k + 1) % p = 0 := by
            rw [Nat.add_mod, show 1 % p = 1 from Nat.mod_eq_of_lt hp.one_lt, heq, Nat.mod_self]
          exact hmod this
        have hdm := Nat.div_add_mod k p
        have : k + 1 = p * (k / p) + (k % p + 1) := by omega
        rw [this, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv]; exact ih.trans (dvd_mul_left _ _)

private lemma prod_prime_pow_div_dvd_factorial (n : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n / p)) ∣ n.factorial := by
  have hS : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p.Prime := fun _ hp => (mem_filter.mp hp).2
  generalize hset : (Finset.Icc 1 n).filter Nat.Prime = S at hS ⊢
  clear hset
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime (p ^ (n / p)) (∏ q ∈ s, q ^ (n / q)) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes hp (hs q hq)).mpr fun h => hps (h ▸ hq)).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (prime_pow_div_dvd_factorial hp n) (ih hs)

private lemma sum_log_prime_div_prime_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (n : ℝ) + Real.log 4 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle : (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n / p)) ≤ n ^ n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) (prod_prime_pow_div_dvd_factorial n)).trans
      (Nat.factorial_le_pow n)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.mp hp).2) _
  have hlog_le :
      Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ) ≤
        (n : ℝ) * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log hprod_pos (show _ ≤ ((n ^ n : ℕ) : ℝ) by exact_mod_cast hle)
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have hlog_prod :
      Real.log ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n / p) : ℕ) : ℝ) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp => by
      exact_mod_cast (pow_pos (Nat.Prime.pos (mem_filter.mp hp).2) _).ne']
    exact Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
  have hlow :
      (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (mem_filter.mp hp).2
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hdm : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.div_add_mod n p
      have hrem : ((n % p : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mod_lt n hpp.pos).le
      have h2 := (div_le_iff₀ hpR).mpr (by linarith : (n : ℝ) ≤ (((n / p : ℕ) : ℝ) + 1) * (p : ℝ))
      linarith
    have heq : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
    linarith [mul_le_mul_of_nonneg_right hdiv hlp]
  have htheta : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
    have hset : (Finset.Icc 1 n).filter Nat.Prime = (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_Icc, mem_Ioc, Nat.floor_natCast]
      exact ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by omega, b⟩, h⟩, fun ⟨⟨a, b⟩, h⟩ => ⟨⟨by omega, b⟩, h⟩⟩
    rw [hset]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  rw [hlog_prod] at hlog_le
  exact le_of_mul_le_mul_left (by linarith : (n : ℝ) * _ ≤ (n : ℝ) * (Real.log (n : ℝ) + Real.log 4)) hnR

lemma sum_inv_prime_le (Q : ℕ) (hQ : 2 ≤ Q) :
    ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      6 + 3 * Real.log (Real.log (Q : ℝ)) := by
  let T : ℕ → ℝ := fun m => ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hTstep : ∀ m : ℕ, 2 ≤ m →
      (if m.Prime then (m : ℝ)⁻¹ else 0) = (T m - T (m - 1)) / Real.log (m : ℝ) := by
    intro m hm
    have hlm : Real.log (m : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
    have hsub : (Finset.Icc 1 m).filter Nat.Prime =
        (if m.Prime then insert m ((Finset.Icc 1 (m - 1)).filter Nat.Prime)
         else (Finset.Icc 1 (m - 1)).filter Nat.Prime) := by
      ext p; split_ifs with hmp
      · simp only [mem_filter, mem_Icc, mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpm : p = m
          · exact Or.inl hpm
          · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hmp⟩
          · exact ⟨⟨h1, by omega⟩, hp⟩
      · simp only [mem_filter, mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, by have : p ≠ m := fun h => hmp (h ▸ hp); omega⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, by omega⟩, hp⟩⟩
    dsimp only [T]; rw [hsub]; split_ifs with hmp
    · rw [Finset.sum_insert (by simp only [mem_filter, mem_Icc]; omega)]
      field_simp [hlm]; ring
    · simp
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ m ∈ Finset.Icc 2 Q, (T m - T (m - 1)) / Real.log (m : ℝ) := by
    have h1 : (Finset.Icc 1 Q).filter Nat.Prime = (Finset.Icc 2 Q).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩,
        fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩⟩
    rw [h1, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => hTstep m (mem_Icc.mp hm).1
  have hT1 : T 1 = 0 := by
    dsimp only [T]
    have : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
      ext p; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, hp⟩; have := hp.two_le; omega
    rw [this, Finset.sum_empty]
  have habel : ∀ N : ℕ, 2 ≤ N →
      ∑ m ∈ Finset.Icc 2 N, (T m - T (m - 1)) / Real.log (m : ℝ) =
        T N / Real.log (N : ℝ) +
          ∑ m ∈ Finset.Icc 2 (N - 1), T m * ((Real.log (m : ℝ))⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le (show 2 ≤ k + 1 from hN) with hlt | heq
      · have hk2 : 2 ≤ k := by omega
        have hI1 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hI2 : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hI1, Finset.sum_insert (by simp only [mem_Icc]; omega), ih hk2]
        simp only [Nat.add_sub_cancel]
        rw [hI2, Finset.sum_insert (by simp only [mem_Icc]; omega)]
        ring
      · have hk1 : k = 1 := by omega
        subst hk1
        have hI : Finset.Icc 2 2 = {2} := by ext x; simp only [mem_Icc, mem_singleton]; omega
        have hE : Finset.Icc 2 1 = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hI, hE, Finset.sum_singleton, Finset.sum_empty, add_zero]
        simp [hT1]
  have hTle : ∀ m : ℕ, 2 ≤ m → T m ≤ 3 * Real.log (m : ℝ) := by
    intro m hm
    have h1 := sum_log_prime_div_prime_le m (by omega)
    have hlog4 : Real.log 4 ≤ 2 * Real.log (m : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      have : Real.log 2 ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hm)
      push_cast; linarith
    linarith
  rw [hsum_eq, habel Q hQ]
  have hQlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hhead : T Q / Real.log (Q : ℝ) ≤ 3 := by rw [div_le_iff₀ hQlog]; linarith [hTle Q hQ]
  have htail :
      ∑ m ∈ Finset.Icc 2 (Q - 1), T m * ((Real.log (m : ℝ))⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) ≤
        3 * (Real.log (Real.log (Q : ℝ)) - Real.log (Real.log 2)) := by
    have hterm : ∀ m ∈ Finset.Icc 2 (Q - 1),
        T m * ((Real.log (m : ℝ))⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) ≤
          3 * (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) := by
      intro m hm
      have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
      have ha : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hb : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
      have hab : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast (by omega : m ≤ m + 1))
      have hdiff_nn : 0 ≤ (Real.log (m : ℝ))⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ ha hab)
      have h1 := mul_le_mul_of_nonneg_right (hTle m hm2) hdiff_nn
      have h2 : (3 * Real.log (m : ℝ)) * ((Real.log (m : ℝ))⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) =
          3 * (1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) := by
        field_simp [ha.ne', hb.ne']
      have h3 : 1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
        rw [Real.log_div ha.ne' hb.ne'] at hlog; linarith
      linarith
    have htele : ∀ N : ℕ, 2 ≤ N →
        ∑ m ∈ Finset.Icc 2 (N - 1),
          (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) =
          Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2) := by
      intro N hN
      induction N with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_or_eq_of_le (show 2 ≤ k + 1 from hN) with hlt | heq
        · have hk2 : 2 ≤ k := by omega
          have hI : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          simp only [Nat.add_sub_cancel]
          rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega), ih hk2]; ring
        · have hk1 : k = 1 := by omega
          subst hk1
          have hE : Finset.Icc 2 1 = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
          rw [Nat.add_sub_cancel, hE, Finset.sum_empty]; norm_num
    calc _ ≤ ∑ m ∈ Finset.Icc 2 (Q - 1),
            3 * (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = 3 * (Real.log (Real.log (Q : ℝ)) - Real.log (Real.log 2)) := by
          rw [← Finset.mul_sum, htele Q hQ]
  have hloglog2 : -1 ≤ Real.log (Real.log 2) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h2 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) h12
    have h3 : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  linarith

private lemma sum_inv_sq_Icc_le_one (Q : ℕ) :
    ∑ m ∈ Finset.Icc 2 Q, ((m : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have hle : ∀ m ∈ Finset.Icc 2 Q, ((m : ℝ) ^ 2)⁻¹ ≤ ((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
    intro m hm
    have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1R : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcast] at hm1R ⊢
    have h1 : ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ = ((m : ℝ) * ((m : ℝ) - 1))⁻¹ := by
      field_simp [hmR.ne', hm1R.ne']; ring
    rw [h1]
    exact inv_anti₀ (mul_pos hmR hm1R) (by nlinarith)
  have htele : ∀ N : ℕ, 2 ≤ N →
      ∑ m ∈ Finset.Icc 2 N, (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) = 1 - (N : ℝ)⁻¹ := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le (show 2 ≤ k + 1 from hN) with hlt | heq
      · have hk2 : 2 ≤ k := by omega
        have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega), ih hk2]
        simp only [Nat.add_sub_cancel]; ring
      · have hk1 : k = 1 := by omega
        subst hk1
        have hI : Finset.Icc 2 2 = {2} := by ext x; simp only [mem_Icc, mem_singleton]; omega
        rw [hI, Finset.sum_singleton]; norm_num
  by_cases hQ2 : 2 ≤ Q
  · calc _ ≤ ∑ m ∈ Finset.Icc 2 Q, (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) := Finset.sum_le_sum hle
      _ = 1 - (Q : ℝ)⁻¹ := htele Q hQ2
      _ ≤ 1 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) Q)]
  · have : Finset.Icc 2 Q = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]; norm_num

lemma prod_primes_div_totient_le {S : Finset ℕ} {Q : ℕ} (hQ : 2 ≤ Q)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Q) :
    (((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ)) ≤
      Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 := by
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  rw [prod_primes_div_totient_eq hSp]
  have hfac : ∀ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) := by
    intro p hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hSp p hp).two_le
    have h1 : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + ((p : ℝ) - 1)⁻¹ := by
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    have h2 : ((p : ℝ) - 1)⁻¹ ≤ (p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹ := by
      have hdiff : ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ = ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
      have h3 : ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
        rw [show 2 * ((p : ℝ) ^ 2)⁻¹ = 2 / (p : ℝ) ^ 2 by ring, inv_eq_one_div,
          div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      linarith
    rw [h1]
    exact (by linarith : 1 + ((p : ℝ) - 1)⁻¹ ≤ ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) + 1).trans
      (Real.add_one_le_exp _)
  have hsubP : S ⊆ (Finset.Icc 1 Q).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS p hp).1.pos, (hS p hp).2⟩, (hS p hp).1⟩
  have hsub2 : S ⊆ Finset.Icc 2 Q := fun p hp =>
    mem_Icc.mpr ⟨(hS p hp).1.two_le, (hS p hp).2⟩
  have hsum1 : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 6 + 3 * Real.log (Real.log (Q : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => by positivity).trans
      (sum_inv_prime_le Q hQ)
  have hsum2 : ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity).trans
      (sum_inv_sq_Icc_le_one Q)
  have hprod : ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      ∏ p ∈ S, Real.exp ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) :=
    prod_le_prod_nn (fun p hp => by
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hSp p hp).two_le
      have : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by rw [sub_pos, inv_lt_one_iff₀]; right; linarith
      exact (inv_pos.mpr this).le) hfac
  rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hprod
  have hQlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  calc ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹
      ≤ Real.exp ((∑ p ∈ S, (p : ℝ)⁻¹) + 2 * ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹) := hprod
    _ ≤ Real.exp (8 + 3 * Real.log (Real.log (Q : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 8 * Real.exp (3 * Real.log (Real.log (Q : ℝ))) := Real.exp_add _ _
    _ = Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 := by
        congr 1
        rw [show (3 : ℝ) * Real.log (Real.log (Q : ℝ)) = Real.log ((Real.log (Q : ℝ)) ^ (3 : ℕ)) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hQlog 3)]

end

end MrtTt2018

import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

-- Upper sieve bounds for arithmetic progressions (weak Brun-Titchmarsh) and
-- prime t-tuples (t <= 4), built on top of CentralSieveUpper.
-- Adapted from Karalis and Cleveland, Zenodo record 24943007 (CC BY 4.0),
-- Appendix O and Appendix S Part 2.

namespace KcMultSmallPrime

open Finset OAI.Problem337
open scoped BigOperators

noncomputable section

-- Multiplicative density function d |-> t^(omega(d)) / d for d != 0.
def nuPow (t : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else ((t : ℝ) ^ d.primeFactors.card) / (d : ℝ)
  map_zero' := by simp

lemma nuPow_apply {t d : ℕ} (hd : d ≠ 0) :
    nuPow t d = ((t : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  simp [nuPow, hd]

lemma nuPow_isMultiplicative (t : ℕ) : (nuPow t).IsMultiplicative := by
  refine ⟨by simp [nuPow], ?_⟩
  intro m n hcop
  by_cases hm : m = 0
  · simp [hm, nuPow]
  by_cases hn : n = 0
  · simp [hn, nuPow]
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
  rw [nuPow_apply hmn, nuPow_apply hm, nuPow_apply hn]
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.Coprime.primeFactors_mul hcop
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  rw [hpf, Finset.card_union_of_disjoint hdisj, pow_add, Nat.cast_mul]
  ring

lemma nuPow_prime {t p : ℕ} (hp : p.Prime) :
    nuPow t p = (t : ℝ) / (p : ℝ) := by
  rw [nuPow_apply hp.ne_zero, hp.primeFactors, Finset.card_singleton, pow_one]

lemma nuPow_prime_pos {t p : ℕ} (ht : 1 ≤ t) (hp : p.Prime) :
    0 < nuPow t p := by
  rw [nuPow_prime hp]
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  exact div_pos htR hpR

lemma nuPow_prime_lt_one {t p : ℕ} (hp : p.Prime) (htp : t < p) :
    nuPow t p < 1 := by
  rw [nuPow_prime hp, div_lt_one (by exact_mod_cast hp.pos)]
  exact_mod_cast htp

-- Product of distinct primes is squarefree and nonzero.
lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

lemma prod_primes_ne_zero (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero

-- Local Selberg weight g_t(p) = (t/p) * (1 - t/p)^(-1).
def gPow (t p : ℕ) : ℝ := ((t : ℝ) / (p : ℝ)) * (1 - (t : ℝ) / (p : ℝ))⁻¹

lemma gPow_pos {t p : ℕ} (ht : 1 ≤ t) (hp : p.Prime) (htp : t < p) :
    0 < gPow t p := by
  unfold gPow
  have h1 : 0 < (t : ℝ) / (p : ℝ) := div_pos (by exact_mod_cast ht) (by exact_mod_cast hp.pos)
  have h2 : (t : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast htp
  exact mul_pos h1 (inv_pos.mpr (by linarith))

lemma one_add_gPow {t p : ℕ} (hp : p.Prime) (htp : t < p) :
    1 + gPow t p = (1 - (t : ℝ) / (p : ℝ))⁻¹ := by
  unfold gPow
  have h2 : (t : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast htp
  have hne : 1 - (t : ℝ) / (p : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  ring

lemma gPow_ratio {t p : ℕ} (hp : p.Prime) (htp : t < p) :
    gPow t p / (1 + gPow t p) = (t : ℝ) / (p : ℝ) := by
  rw [one_add_gPow hp htp]
  unfold gPow
  have h2 : (t : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast htp
  have hne : 1 - (t : ℝ) / (p : ℝ) ≠ 0 := by linarith
  field_simp [hne]

lemma real_prod_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hs1 := ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma nat_prime_dvd_finset_prod {α : Type*} {p : ℕ} (hp : p.Prime) (s : Finset α) (f : α → ℕ)
    (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨x, hxs, hpx⟩ := ih hps
      exact ⟨x, Finset.mem_insert_of_mem hxs, hpx⟩

-- Real-valued product helpers (avoiding MulLeftMono ℝ).
lemma real_one_le_prod {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma real_prod_le_prod_of_subset {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t)
    (f : α → ℝ) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have h1 : ∏ x ∈ t, f x = (∏ x ∈ s, f x) * (∏ x ∈ t \ s, f x) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]
  have h2 : 1 ≤ ∏ x ∈ t \ s, f x :=
    real_one_le_prod _ f fun x hx => hf x (Finset.mem_sdiff.mp hx).1
  have h3 : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (h hx))
  rw [h1]
  exact le_mul_of_one_le_right h3 h2

-- Bernoulli lower bound: (1 - x)^t >= 1 - t*x for 0 <= x <= 1.
lemma one_sub_mul_le_one_sub_pow (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℕ) :
    1 - (t : ℝ) * x ≤ (1 - x) ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1mx
    have hkx2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

lemma inv_one_sub_pow_le_one_add_gPow {t p : ℕ} (hp : p.Prime) (htp : t < p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤ 1 + gPow t p := by
  rw [one_add_gPow hp htp, inv_pow]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have htpR : (t : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hpR]
    exact_mod_cast htp
  have hpos : 0 < 1 - (t : ℝ) / (p : ℝ) := by linarith
  apply inv_anti₀ hpos
  have hbern := one_sub_mul_le_one_sub_pow (p : ℝ)⁻¹ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)) t
  have heq : (t : ℝ) * (p : ℝ)⁻¹ = (t : ℝ) / (p : ℝ) := by rw [div_eq_mul_inv]
  rwa [heq] at hbern

-- Build the subset BoundingSieve on Ico a0 (a0 + L).
def subsetSieve (a0 L t : ℕ) (ht : 1 ≤ t) (f : ℕ → ℕ) (S : Finset ℕ)
    (hSp : ∀ p ∈ S, p.Prime) (hSt : ∀ p ∈ S, t < p) : BoundingSieve :=
  PrimePairSieve.imageSieve (Finset.Ico a0 (a0 + L)) f (∏ p ∈ S, p)
    (squarefree_prod_primes S hSp) (nuPow t) (nuPow_isMultiplicative t)
    (fun p hp _ => nuPow_prime_pos ht hp)
    (fun p hp hpdvd => by
      have hpS : p ∈ S := by
        have hmem : p ∈ (∏ q ∈ S, q).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hpdvd, prod_primes_ne_zero S hSp⟩
        rwa [Nat.primeFactors_prod hSp] at hmem
      exact nuPow_prime_lt_one hp (hSt p hpS))

lemma subsetSieve_normalizer_eq_sum (a0 L t z : ℕ) (ht : 1 ≤ t) (f : ℕ → ℕ)
    (S : Finset ℕ) (hSp : ∀ p ∈ S, p.Prime) (hSt : ∀ p ∈ S, t < p) :
    SelbergOptimal.normalizer (subsetSieve a0 L t ht f S hSp hSt) z =
      ∑ u ∈ S.powerset,
        if CentralSelberg.index u ≤ z then ∏ p ∈ u, gPow t p else 0 := by
  classical
  let P := ∏ p ∈ S, p
  have hPne : P ≠ 0 := prod_primes_ne_zero S hSp
  have hPsq : Squarefree P := squarefree_prod_primes S hSp
  have hPpf : P.primeFactors = S := Nat.primeFactors_prod hSp
  have hprime (u : Finset ℕ) (hu : u ∈ S.powerset) : ∀ p ∈ u, p.Prime :=
    fun p hp => hSp p ((Finset.mem_powerset.mp hu) hp)
  have hfac (u : Finset ℕ) (hu : u ∈ S.powerset) :
      (CentralSelberg.index u).primeFactors = u :=
    Nat.primeFactors_prod (hprime u hu)
  have hmap : P.divisors = S.powerset.image CentralSelberg.index := by
    ext d
    constructor
    · intro hd
      have hsq := hPsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hPne
      rw [hPpf] at hmono
      exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hmono,
        Nat.prod_primeFactors_of_squarefree hsq⟩
    · intro hd
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hu), hPne⟩
  unfold SelbergOptimal.normalizer
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh =>
    (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun u hu => ?_
  split_ifs
  · rw [BoundingSieve.selbergTerms_apply, hfac u hu]
    have hidxne : CentralSelberg.index u ≠ 0 := prod_primes_ne_zero u (hprime u hu)
    change nuPow t (CentralSelberg.index u) *
      ∏ p ∈ u, (1 - nuPow t p)⁻¹ = ∏ p ∈ u, gPow t p
    rw [nuPow_apply hidxne, hfac u hu]
    unfold CentralSelberg.index gPow
    rw [Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [nuPow_prime (hprime u hu p hp)]
  · rfl

lemma subsetSieve_retained (a0 L t y : ℕ) (ht : 1 ≤ t) (hy : 2 ≤ y) (f : ℕ → ℕ)
    (S : Finset ℕ) (hSy : S ⊆ y.primesLE) (hSt : ∀ p ∈ S, t < p) :
    ∏ p ∈ S, (1 + gPow t p) ≤
      2 * SelbergOptimal.normalizer
        (subsetSieve a0 L t ht f S (fun p hp => Nat.prime_of_mem_primesLE (hSy hp)) hSt)
        (y ^ (4 * t)) := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hSy hp)
  let s := subsetSieve a0 L t ht f S hSp hSt
  let z := y ^ (4 * t)
  let T := S.powerset
  let W : Finset ℕ → ℝ := fun u => ∏ p ∈ u, gPow t p
  let D := SelbergOptimal.normalizer s z
  have wp (u : Finset ℕ) (hu : u ∈ T) : 0 ≤ W u :=
    Finset.prod_nonneg fun p hp =>
      (gPow_pos ht (hSp p (Finset.mem_powerset.mp hu hp)) (hSt p (Finset.mem_powerset.mp hu hp))).le
  have total : (∑ u ∈ T, W u) = ∏ p ∈ S, (1 + gPow t p) := (Finset.prod_one_add _).symm
  have heavy_point (u : Finset ℕ) (hu : u ∈ T) :
      (if z < CentralSelberg.index u then W u else 0) * ((4 * t : ℝ) * Real.log y) ≤
        W u * Real.log (CentralSelberg.index u) := by
    have hip : 0 < CentralSelberg.index u := Finset.prod_pos fun p hp =>
      (hSp p (Finset.mem_powerset.mp hu hp)).pos
    split
    · rename_i hl
      apply mul_le_mul_of_nonneg_left _ (wp u hu)
      have hzpos : (0 : ℝ) < (z : ℝ) := by
        dsimp [z]
        have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hlog := Real.log_le_log hzpos (show (z : ℝ) ≤ CentralSelberg.index u by exact_mod_cast hl.le)
      have hlogz : Real.log (z : ℝ) = (4 * t : ℝ) * Real.log y := by
        dsimp [z]
        rw [Nat.cast_pow, Real.log_pow]
        push_cast
        ring
      linarith
    · rw [zero_mul]
      exact mul_nonneg (wp u hu) (Real.log_nonneg (by exact_mod_cast hip))
  have mean := CentralSelberg.powerset_moment S (gPow t) (fun p => Real.log (p : ℝ))
    (fun p hp => (gPow_pos ht (hSp p hp) (hSt p hp)).le)
  have hsumlog (u : Finset ℕ) (hu : u ∈ T) :
      Real.log (CentralSelberg.index u) = ∑ p ∈ u, Real.log (p : ℝ) := by
    unfold CentralSelberg.index
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hSp p (Finset.mem_powerset.mp hu hp)).ne_zero
  have bound : (∑ p ∈ S, gPow t p / (1 + gPow t p) * Real.log p) ≤ (2 * t : ℝ) * Real.log y := by
    have hsub : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ ∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSy
      intro p hp _
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
        (Nat.cast_nonneg p)
    have hwh := CentralSelberg.weighted_harmonic y (by omega)
    calc
      (∑ p ∈ S, gPow t p / (1 + gPow t p) * Real.log p)
          = ∑ p ∈ S, (t : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [gPow_ratio (hSp p hp) (hSt p hp)]
            ring
      _ = (t : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (t : ℝ) * (2 * Real.log y) :=
            mul_le_mul_of_nonneg_left (hsub.trans hwh) (Nat.cast_nonneg t)
      _ = (2 * t : ℝ) * Real.log y := by ring
  have hmass : 0 ≤ ∏ p ∈ S, (1 + gPow t p) := Finset.prod_nonneg fun p hp => by
    linarith [gPow_pos ht (hSp p hp) (hSt p hp)]
  have moment : (∑ u ∈ T, W u * Real.log (CentralSelberg.index u)) ≤
      (∏ p ∈ S, (1 + gPow t p)) * ((2 * t : ℝ) * Real.log y) := by
    calc
      _ = ∑ u ∈ S.powerset, (∏ p ∈ u, gPow t p) * (∑ p ∈ u, Real.log p) :=
            Finset.sum_congr rfl fun u hu => by rw [hsumlog u hu]
      _ = _ := mean
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hmass
  have hdiff : (∑ u ∈ T, if z < CentralSelberg.index u then W u else 0) =
      (∏ p ∈ S, (1 + gPow t p)) - D := by
    rw [← total]
    have hD : D = ∑ u ∈ T, if CentralSelberg.index u ≤ z then W u else 0 :=
      subsetSieve_normalizer_eq_sum a0 L t z ht f S hSp hSt
    rw [hD, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : CentralSelberg.index u ≤ z
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hh := (Finset.sum_le_sum heavy_point).trans moment
  rw [← Finset.sum_mul, hdiff] at hh
  have hl : 0 < (t : ℝ) * Real.log y :=
    mul_pos (by exact_mod_cast ht) (Real.log_pos (by exact_mod_cast (show 1 < y by omega)))
  change ∏ p ∈ S, (1 + gPow t p) ≤ 2 * D
  apply le_of_mul_le_mul_right (a := (t : ℝ) * Real.log y) _ hl
  nlinarith

-- General error bound for subsetSieve when |rem d| <= t^(omega(d)): errSum <= z^4.
lemma subsetSieve_errSum_le (a0 L t z : ℕ) (ht : 1 ≤ t) (hz : 1 ≤ z) (f : ℕ → ℕ)
    (S : Finset ℕ) (hSp : ∀ p ∈ S, p.Prime) (hSt : ∀ p ∈ S, t < p)
    (hrem : ∀ d : ℕ, d ∣ (∏ p ∈ S, p) →
      |((Finset.Ico a0 (a0 + L)).filter (fun x => d ∣ f x)).card -
        ((t : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (L : ℝ)| ≤
      (t : ℝ) ^ d.primeFactors.card) :
    let s := subsetSieve a0 L t ht f S hSp hSt
    s.errSum (BoundingSieve.lambdaSquared (SelbergOptimal.optimalWeight s z)) ≤ (z : ℝ) ^ 4 := by
  intro s
  let w : ℕ → ℝ := fun d => (t : ℝ) ^ d.primeFactors.card
  have hrem_lcm : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b := by
    intro a ha b hb
    have hdP : Nat.lcm a b ∣ ∏ p ∈ S, p :=
      Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩
    have hlcm_ne : Nat.lcm a b ≠ 0 :=
      (Nat.lcm_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)).ne'
    have hrem1 : |s.rem (Nat.lcm a b)| ≤ w (Nat.lcm a b) := by
      have hs_eq : s = subsetSieve a0 L t ht f S hSp hSt := rfl
      rw [hs_eq]
      unfold subsetSieve
      rw [PrimePairSieve.imageSieve_rem, Nat.card_Ico, Nat.add_sub_cancel_left,
        nuPow_apply hlcm_ne]
      exact hrem (Nat.lcm a b) hdP
    have hsub : (Nat.lcm a b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors]
      have hpa_or_pb : p ∣ a ∨ p ∣ b := hp.1.dvd_mul.mp (hp.2.1.trans (Nat.lcm_dvd_mul a b))
      rcases hpa_or_pb with hpa | hpb
      · exact Or.inl ⟨hp.1, hpa, (Nat.pos_of_mem_divisors ha).ne'⟩
      · exact Or.inr ⟨hp.1, hpb, (Nat.pos_of_mem_divisors hb).ne'⟩
    have hcard : (Nat.lcm a b).primeFactors.card ≤ a.primeFactors.card + b.primeFactors.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    calc |s.rem (Nat.lcm a b)| ≤ w (Nat.lcm a b) := hrem1
      _ ≤ (t : ℝ) ^ (a.primeFactors.card + b.primeFactors.card) :=
            pow_le_pow_right₀ ht1R hcard
      _ = w a * w b := pow_add (t : ℝ) _ _
  have hsq := SelbergError.errSum_lambdaSquared_le_sq s (SelbergOptimal.optimalWeight s z) w hrem_lcm
  have hsum_le : (∑ d ∈ s.prodPrimes.divisors, |SelbergOptimal.optimalWeight s z d| * w d) ≤ (z : ℝ) ^ 2 := by
    have hterm : ∀ d ∈ s.prodPrimes.divisors,
        |SelbergOptimal.optimalWeight s z d| * w d ≤ if d ≤ z then (z : ℝ) else 0 := by
      intro d hd
      by_cases hdz : d ≤ z
      · rw [if_pos hdz]
        have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
        have hdne : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        have hw := SelbergOptimal.abs_optimalWeight_le s hz hdP
        have hnu : s.nu d = w d / (d : ℝ) := nuPow_apply hdne
        have hwpos : 0 < w d := by
          dsimp [w]
          have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
          positivity
        rw [hnu] at hw
        have hmul := mul_le_mul_of_nonneg_right hw hwpos.le
        have hsimp : (w d / (d : ℝ))⁻¹ * w d = (d : ℝ) := by
          rw [inv_div]
          field_simp [hwpos.ne']
        rw [hsimp] at hmul
        exact hmul.trans (by exact_mod_cast hdz)
      · rw [if_neg hdz]
        rw [SelbergOptimal.optimalWeight_eq_zero_of_lt s (lt_of_not_ge hdz), abs_zero, zero_mul]
    have h1 := Finset.sum_le_sum hterm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
    have hsub : s.prodPrimes.divisors.filter (fun d => d ≤ z) ⊆ Finset.Icc 1 z := by
      intro d hd
      rw [Finset.mem_filter] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
    have hcard : ((s.prodPrimes.divisors.filter (fun d => d ≤ z)).card : ℝ) ≤ (z : ℝ) := by
      have hc := (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 z).card ≤ z)
      exact_mod_cast hc
    calc (∑ d ∈ s.prodPrimes.divisors, |SelbergOptimal.optimalWeight s z d| * w d)
        ≤ ((s.prodPrimes.divisors.filter (fun d => d ≤ z)).card : ℝ) * (z : ℝ) := h1
      _ ≤ (z : ℝ) * (z : ℝ) := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg z)
      _ = (z : ℝ) ^ 2 := by ring
  have hsum_nn : 0 ≤ ∑ d ∈ s.prodPrimes.divisors, |SelbergOptimal.optimalWeight s z d| * w d :=
    Finset.sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (by dsimp [w]; positivity)
  calc s.errSum (BoundingSieve.lambdaSquared (SelbergOptimal.optimalWeight s z))
      ≤ (∑ d ∈ s.prodPrimes.divisors, |SelbergOptimal.optimalWeight s z d| * w d) ^ 2 := hsq
    _ ≤ ((z : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hsum_nn hsum_le 2
    _ = (z : ℝ) ^ 4 := by ring

-- Master subset Selberg upper bound on Ico a0 (a0 + L).
theorem subset_selberg_bound (a0 L t y : ℕ) (ht : 1 ≤ t) (hy : 2 ≤ y) (f : ℕ → ℕ)
    (S : Finset ℕ) (hSy : S ⊆ y.primesLE) (hSt : ∀ p ∈ S, t < p)
    (hrem : ∀ d : ℕ, d ∣ (∏ p ∈ S, p) →
      |((Finset.Ico a0 (a0 + L)).filter (fun x => d ∣ f x)).card -
        ((t : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (L : ℝ)| ≤
      (t : ℝ) ^ d.primeFactors.card) :
    (((Finset.Ico a0 (a0 + L)).filter (fun x => (∏ p ∈ S, p).Coprime (f x))).card : ℝ) ≤
      2 * (L : ℝ) / (∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) + ((y ^ (4 * t) : ℕ) : ℝ) ^ 4 := by
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hSy hp)
  let s := subsetSieve a0 L t ht f S hSp hSt
  let z := y ^ (4 * t)
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have hmain := SelbergOptimal.siftedSum_le s hz
  have hsift : s.siftedSum =
      (((Finset.Ico a0 (a0 + L)).filter (fun x => (∏ p ∈ S, p).Coprime (f x))).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have htot : s.totalMass = (L : ℝ) := by
    change ((Finset.Ico a0 (a0 + L)).card : ℝ) = (L : ℝ)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have herr := subsetSieve_errSum_le a0 L t z ht hz f S hSp hSt hrem
  have hret := subsetSieve_retained a0 L t y ht hy f S hSy hSt
  have hprod_le : ∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤ ∏ p ∈ S, (1 + gPow t p) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hSp p hp).one_lt
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        linarith
      positivity
    · intro p hp
      exact inv_one_sub_pow_le_one_add_gPow (hSp p hp) (hSt p hp)
  have hprod_pos : 0 < ∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t := by
    apply Finset.prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hSp p hp).one_lt
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    positivity
  have hnorm_low : (∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) / 2 ≤ SelbergOptimal.normalizer s z := by
    linarith [hprod_le.trans hret]
  have hdiv : (L : ℝ) / SelbergOptimal.normalizer s z ≤
      2 * (L : ℝ) / (∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) := by
    have h1 : (L : ℝ) / SelbergOptimal.normalizer s z ≤
        (L : ℝ) / ((∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) / 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity) hnorm_low
    have h2 : (L : ℝ) / ((∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) / 2) =
        2 * (L : ℝ) / (∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) := by ring
    linarith
  rw [hsift, htot] at hmain
  linarith

-- Real-valued Euler product formula for Euler totient.
lemma totient_div_eq_prod {m : ℕ} (hm : 1 ≤ m) :
    (Nat.totient m : ℝ) / (m : ℝ) = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hmne : m ≠ 0 := by omega
  have hq : (Nat.totient m : ℚ) = (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors m
  have hr : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hcast := congrArg (Rat.cast (K := ℝ)) hq
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using hcast
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hmne
  rw [hr, mul_div_cancel_left₀ _ hmR]

-- Weak Brun-Titchmarsh in arithmetic progressions with explicit constant 90.
theorem primes_ap_le (h : ℝ) (m : ℕ) (r : ℤ) (hm : 1 ≤ m) (hT : 2 * (m : ℝ) ≤ h) :
    (((Finset.Icc 1 (Nat.floor h)).filter (fun p : ℕ =>
      Nat.Prime p ∧ (m : ℤ) ∣ ((p : ℤ) - r))).card : ℝ) ≤
    90 * h / ((Nat.totient m : ℝ) * Real.log (h / (m : ℝ))) := by
  classical
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set T : ℝ := h / (m : ℝ)
  have hT2 : 2 ≤ T := by
    dsimp [T]
    rw [le_div_iff₀ hmR]
    linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hm
  have hphi_le : (Nat.totient m : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.totient_le m
  -- Canonical remainder r0 in [0, m).
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let r0 : ℕ := Int.toNat (r.emod (m : ℤ))
  have hr0_lt : r0 < m := by
    have h1 : 0 ≤ r.emod (m : ℤ) := Int.emod_nonneg r hmZ
    have h2 : r.emod (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos r (by exact_mod_cast hm)
    omega
  have hr0_mod : (r0 : ℤ) = r.emod (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r hmZ)
  let L : ℕ := Nat.floor T + 1
  have hTL : T ≤ (L : ℝ) := by
    dsimp [L]; push_cast; exact (Nat.lt_floor_add_one T).le
  have hLT : (L : ℝ) ≤ 2 * T := by
    have hfl : (Nat.floor T : ℝ) ≤ T := Nat.floor_le (by linarith)
    dsimp [L]
    push_cast
    linarith
  -- Every counted prime p has p = m * k + r0 with k in Ico 0 L.
  have hrep : ∀ p ∈ (Finset.Icc 1 (Nat.floor h)).filter (fun p => Nat.Prime p ∧ (m : ℤ) ∣ ((p : ℤ) - r)),
      ∃ k ∈ Finset.Ico 0 L, m * k + r0 = p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, _, hdvd⟩
    have hpm : (p : ℤ).emod (m : ℤ) = r.emod (m : ℤ) := by
      have hmod : (p : ℤ) ≡ r [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr (by
        obtain ⟨c, hc⟩ := hdvd
        exact ⟨-c, by linarith⟩)
      exact hmod
    have hpmod : Nat.mod p m = r0 := by
      have h1 : ((Nat.mod p m : ℕ) : ℤ) = (p : ℤ).emod (m : ℤ) := Int.natCast_emod p m
      omega
    refine ⟨p / m, Finset.mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · have hp_le_h : (p : ℝ) ≤ h :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le (by linarith))
      have hdiv_le : ((p / m : ℕ) : ℝ) ≤ T := by
        dsimp [T]
        rw [le_div_iff₀ hmR]
        exact (by exact_mod_cast Nat.div_mul_le_self p m : ((p / m : ℕ) : ℝ) * (m : ℝ) ≤ (p : ℝ)).trans hp_le_h
      have hdiv_fl : p / m ≤ Nat.floor T := Nat.le_floor hdiv_le
      omega
    · have hdm := Nat.div_add_mod p m
      have hmeq : p % m = Nat.mod p m := rfl
      omega
  -- Case 1: T < 2^40 (trivial counting bound).
  by_cases hTsmall : T < (2 : ℝ) ^ 40
  · let Aset := (Finset.Icc 1 (Nat.floor h)).filter (fun p => Nat.Prime p ∧ (m : ℤ) ∣ ((p : ℤ) - r))
    have hcard_le : Aset.card ≤ L := by
      have hsub : Aset ⊆ (Finset.Ico 0 L).image (fun k => m * k + r0) := by
        intro p hp
        obtain ⟨k, hk, hmk⟩ := hrep p hp
        exact Finset.mem_image.mpr ⟨k, hk, hmk⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hlogT_le : Real.log T ≤ 40 := by
      have h1 : Real.log T ≤ Real.log ((2 : ℝ) ^ 40) :=
        Real.log_le_log (by linarith) hTsmall.le
      rw [Real.log_pow] at h1
      push_cast at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      nlinarith
    have hT_le_rhs : 2 * T ≤ 90 * h / ((Nat.totient m : ℝ) * Real.log T) := by
      rw [le_div_iff₀ (mul_pos hphi_pos hlogT_pos)]
      have hTm : T * (m : ℝ) = h := div_mul_cancel₀ h hmR.ne'
      have hstep1 : 2 * T * ((Nat.totient m : ℝ) * Real.log T) ≤ 2 * T * ((m : ℝ) * 40) := by
        have h1 : (Nat.totient m : ℝ) * Real.log T ≤ (m : ℝ) * 40 :=
          mul_le_mul hphi_le hlogT_le hlogT_pos.le hmR.le
        nlinarith
      nlinarith
    exact ((Nat.cast_le (α := ℝ).mpr hcard_le).trans hLT).trans hT_le_rhs
  -- Case 2: 2^40 <= T (Selberg sieve on k in Ico 0 L).
  push_neg at hTsmall
  let y : ℕ := Nat.floor (T ^ (1 / 20 : ℝ))
  have hT_pow_ge : (4 : ℝ) ≤ T ^ (1 / 20 : ℝ) := by
    have h1 : ((2 : ℝ) ^ 40) ^ (1 / 20 : ℝ) ≤ T ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hTsmall (by positivity)
    have h2 : ((2 : ℝ) ^ 40) ^ (1 / 20 : ℝ) = 4 := by
      rw [← Real.rpow_natCast (2 : ℝ) 40, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hy4 : 4 ≤ y := Nat.le_floor hT_pow_ge
  have hy2 : 2 ≤ y := by omega
  let S : Finset ℕ := y.primesLE.filter (fun p => ¬ (p ∣ m))
  have hSy : S ⊆ y.primesLE := Finset.filter_subset _ _
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hSy hp)
  have hSt : ∀ p ∈ S, 1 < p := fun p hp => (hSp p hp).one_lt
  let P : ℕ := ∏ p ∈ S, p
  let f : ℕ → ℕ := fun k => m * k + r0
  -- Remainder bound for d | P via zmod_predicate_Ico_discrepancy.
  have hrem : ∀ d : ℕ, d ∣ P →
      |((Finset.Ico 0 (0 + L)).filter (fun k => d ∣ f k)).card -
        ((1 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (L : ℝ)| ≤
      (1 : ℝ) ^ d.primeFactors.card := by
    intro d hdP
    have hPne : P ≠ 0 := prod_primes_ne_zero S hSp
    have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hPne hdP)
    haveI : NeZero d := ⟨hdpos.ne'⟩
    have hcop_dm : Nat.Coprime d m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpd1 : p ∣ d := hpd.trans (Nat.gcd_dvd_left d m)
      have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right d m)
      have hpS : p ∈ S := by
        have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd1.trans hdP, hPne⟩
        rwa [Nat.primeFactors_prod hSp] at hmem
      exact (Finset.mem_filter.mp hpS).2 hpm
    let pred : ZMod d → Prop := fun x => (m : ZMod d) * x + (r0 : ZMod d) = 0
    have hfilt : (Finset.Ico 0 (0 + L)).filter (fun k : ℕ => d ∣ f k) =
        (Finset.Ico 0 (0 + L)).filter (fun k : ℕ => pred (k : ZMod d)) := by
      ext k
      simp only [Finset.mem_filter, f, pred]
      refine and_congr_right fun _ => ?_
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rfl
    have hunit : IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hcop_dm.symm
    obtain ⟨u, hu⟩ := hunit
    have hcard_pred : (Finset.univ.filter pred).card = 1 := by
      have heq : Finset.univ.filter pred = {-(u⁻¹ : (ZMod d)ˣ).val * (r0 : ZMod d)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pred]
        rw [← hu]
        constructor
        · intro hx
          have hx1 : (u : ZMod d) * x = -(r0 : ZMod d) := eq_neg_of_add_eq_zero_left hx
          have hx2 := congrArg (fun z : ZMod d => ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * z) hx1
          simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hx2
          simpa only [mul_neg, neg_mul] using hx2
        · intro hx
          rw [hx]
          simp only [neg_mul, mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, one_mul, neg_add_cancel]
      rw [heq, Finset.card_singleton]
    have hdisc := zmod_predicate_Ico_discrepancy d pred 0 L
    rw [hcard_pred, Nat.cast_one, mul_one] at hdisc
    rw [hfilt, one_pow]
    have heq2 : (1 / (d : ℝ)) * (L : ℝ) = (L : ℝ) / (d : ℝ) := by ring
    rw [heq2]
    exact hdisc
  have hsel := subset_selberg_bound 0 L 1 y le_rfl hy2 f S hSy hSt hrem
  simp only [Nat.zero_add, pow_one, mul_one] at hsel
  -- Compare prod_{p in S} (1 - 1/p)^(-1) >= (phi(m)/m) * log(y+1).
  have heuler : (Nat.totient m : ℝ) / (m : ℝ) * Real.log ((y : ℝ) + 1) ≤
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
    let Sm := y.primesLE.filter (fun p => p ∣ m)
    have hpart : ∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ =
        (∏ p ∈ Sm, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹) :=
      (Finset.prod_filter_mul_prod_filter_not y.primesLE (fun p => p ∣ m) _).symm
    have hSm_pos : ∀ p ∈ Sm, 0 < 1 - (p : ℝ)⁻¹ := fun p hp => by
      have hp1 : (1 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    have hSm_prod_pos : 0 < ∏ p ∈ Sm, (1 - (p : ℝ)⁻¹) :=
      Finset.prod_pos hSm_pos
    have hmul_eq : (∏ p ∈ Sm, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) =
        ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [hpart, ← mul_assoc, Finset.prod_inv_distrib, mul_inv_cancel₀ hSm_prod_pos.ne', one_mul]
    have hSm_sub : Sm ⊆ m.primeFactors := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpL, hpm⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpL, hpm, by omega⟩
    have hphi_le_Sm : (Nat.totient m : ℝ) / (m : ℝ) ≤ ∏ p ∈ Sm, (1 - (p : ℝ)⁻¹) := by
      rw [totient_div_eq_prod hm]
      have hsplit : ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) =
          (∏ p ∈ m.primeFactors \ Sm, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ Sm, (1 - (p : ℝ)⁻¹)) :=
        (Finset.prod_sdiff hSm_sub).symm
      rw [hsplit]
      have hrest_le : ∏ p ∈ m.primeFactors \ Sm, (1 - (p : ℝ)⁻¹) ≤ 1 := by
        apply real_prod_le_one
        · intro p hp
          have hp1 : (1 : ℝ) < (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_lt
          have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
          linarith
        · intro p _
          have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
          linarith
      nlinarith [mul_le_mul_of_nonneg_right hrest_le hSm_prod_pos.le]
    have hharm := CentralSelberg.harmonic_product y
    have hlog_nn : 0 ≤ Real.log ((y : ℝ) + 1) := Real.log_nonneg (by linarith)
    calc (Nat.totient m : ℝ) / (m : ℝ) * Real.log ((y : ℝ) + 1)
        ≤ (∏ p ∈ Sm, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) :=
          mul_le_mul hphi_le_Sm hharm hlog_nn hSm_prod_pos.le
      _ = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := hmul_eq
  -- Bound log(y + 1) >= (1/20) * log T.
  have hlog_y : Real.log T / 20 ≤ Real.log ((y : ℝ) + 1) := by
    have h1 : T ^ (1 / 20 : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) h1.le
    rw [Real.log_rpow (by linarith)] at h2
    linarith
  -- Split counted primes into p <= y and p > y (the latter sifted by P).
  let Aset := (Finset.Icc 1 (Nat.floor h)).filter (fun p => Nat.Prime p ∧ (m : ℤ) ∣ ((p : ℤ) - r))
  let Asifted := (Finset.Ico 0 L).filter (fun k => P.Coprime (f k))
  have hA_sub : Aset ⊆ Finset.Icc 1 y ∪ Asifted.image f := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpp, _⟩
    by_cases hpy : p ≤ y
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hpp.pos, hpy⟩)
    · apply Finset.mem_union_right
      obtain ⟨k, hk, hfk⟩ := hrep p hp
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩, hfk⟩
      dsimp only [f]
      rw [hfk]
      refine Nat.Coprime.prod_left fun q hqS => ?_
      have hqy : q ≤ y := (Nat.mem_primesLE.mp (hSy hqS)).1
      exact (Nat.coprime_primes (hSp q hqS) hpp).mpr (by omega)
  have hcard_split : (Aset.card : ℝ) ≤ (y : ℝ) + (Asifted.card : ℝ) := by
    have hc1 := (Finset.card_le_card hA_sub).trans (Finset.card_union_le _ _)
    have hc2 : (Finset.Icc 1 y).card = y := by simp
    have hc3 : (Asifted.image f).card ≤ Asifted.card := Finset.card_image_le
    have hc4 : Aset.card ≤ y + Asifted.card := by omega
    exact_mod_cast hc4
  -- Bound main term: 2 * L / prod <= 80 * h / (phi(m) * log T).
  have hmain_term : 2 * (L : ℝ) / (∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹) ≤
      80 * h / ((Nat.totient m : ℝ) * Real.log T) := by
    have hden_pos : 0 < (Nat.totient m : ℝ) / (m : ℝ) * (Real.log T / 20) := by positivity
    have hden_le : (Nat.totient m : ℝ) / (m : ℝ) * (Real.log T / 20) ≤
        ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ :=
      (mul_le_mul_of_nonneg_left hlog_y (by positivity)).trans heuler
    calc 2 * (L : ℝ) / (∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹)
        ≤ 2 * (2 * T) / ((Nat.totient m : ℝ) / (m : ℝ) * (Real.log T / 20)) :=
          div_le_div₀ (by positivity) (by linarith) hden_pos hden_le
      _ = 80 * h / ((Nat.totient m : ℝ) * Real.log T) := by
          dsimp [T]
          field_simp [hmR.ne', hphi_pos.ne', hlogT_pos.ne']
          ring
  -- Bound error + small primes: y + (y^4)^4 <= 10 * T / log T <= 10 * h / (phi(m) * log T).
  have hy_le_rpow : (y : ℝ) ≤ T ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
  have hlogT_rpow : Real.log T ≤ 5 * T ^ (1 / 5 : ℝ) := by
    have hpos : 0 < T ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have herr_le : (y : ℝ) + ((y ^ 4 : ℕ) : ℝ) ^ 4 ≤
      10 * h / ((Nat.totient m : ℝ) * Real.log T) := by
    have hy16 : ((y ^ 4 : ℕ) : ℝ) ^ 4 ≤ T ^ (4 / 5 : ℝ) := by
      have h1 : ((y ^ 4 : ℕ) : ℝ) ^ 4 = (y : ℝ) ^ 16 := by push_cast; ring
      rw [h1]
      calc (y : ℝ) ^ 16 ≤ (T ^ (1 / 20 : ℝ)) ^ 16 := pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le_rpow 16
        _ = T ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
    have hy_le_45 : (y : ℝ) ≤ T ^ (4 / 5 : ℝ) :=
      hy_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hT45 : T ^ (4 / 5 : ℝ) * Real.log T ≤ 5 * T := by
      calc T ^ (4 / 5 : ℝ) * Real.log T
          ≤ T ^ (4 / 5 : ℝ) * (5 * T ^ (1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogT_rpow (by positivity)
        _ = 5 * (T ^ (4 / 5 : ℝ) * T ^ (1 / 5 : ℝ)) := by ring
        _ = 5 * T := by
            rw [← Real.rpow_add (by linarith)]
            norm_num
    have hT45_div : T ^ (4 / 5 : ℝ) ≤ 5 * h / ((Nat.totient m : ℝ) * Real.log T) := by
      rw [le_div_iff₀ (mul_pos hphi_pos hlogT_pos)]
      have hTm : T * (m : ℝ) = h := div_mul_cancel₀ h hmR.ne'
      have hstep : T ^ (4 / 5 : ℝ) * ((Nat.totient m : ℝ) * Real.log T) ≤
          (T ^ (4 / 5 : ℝ) * Real.log T) * (m : ℝ) := by
        have : T ^ (4 / 5 : ℝ) * ((Nat.totient m : ℝ) * Real.log T) =
            (T ^ (4 / 5 : ℝ) * Real.log T) * (Nat.totient m : ℝ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hphi_le (by positivity)
      nlinarith
    have h10 : 10 * h / ((Nat.totient m : ℝ) * Real.log T) =
        2 * (5 * h / ((Nat.totient m : ℝ) * Real.log T)) := by ring
    linarith
  have hcomb : (Aset.card : ℝ) ≤
      (y : ℝ) + (2 * (L : ℝ) / (∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹) + ((y ^ 4 : ℕ) : ℝ) ^ 4) := by
    linarith
  have h90 : 90 * h / ((Nat.totient m : ℝ) * Real.log T) =
      80 * h / ((Nat.totient m : ℝ) * Real.log T) + 10 * h / ((Nat.totient m : ℝ) * Real.log T) := by ring
  change (Aset.card : ℝ) ≤ 90 * h / ((Nat.totient m : ℝ) * Real.log T)
  linarith

-- Singular factor F_t(u) = prod_{p | u} (1 - 1/p)^(-t).
def F_t (t u : ℕ) : ℝ :=
  ∏ p ∈ u.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t

lemma one_le_F_t (t u : ℕ) : 1 ≤ F_t t u := by
  unfold F_t
  apply real_one_le_prod
  intro p hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have h1 : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have h2 : 1 - (p : ℝ)⁻¹ ≤ 1 := by
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    linarith
  exact one_le_pow₀ ((one_le_inv₀ h1).mpr h2)

lemma F_t_pos (t u : ℕ) : 0 < F_t t u := lt_of_lt_of_le zero_lt_one (one_le_F_t t u)

-- Multiplicativity of root count of a polynomial over ZMod d via CRT.
lemma zmod_prod_root_card_mul {t a b : ℕ} [NeZero a] [NeZero b] (hcop : a.Coprime b)
    (u : Fin t → ℕ) :
    haveI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    (Finset.univ.filter (fun x : ZMod (a * b) => ∏ i : Fin t, (x + (u i : ZMod (a * b))) = 0)).card =
      (Finset.univ.filter (fun x : ZMod a => ∏ i : Fin t, (x + (u i : ZMod a)) = 0)).card *
      (Finset.univ.filter (fun y : ZMod b => ∏ i : Fin t, (y + (u i : ZMod b)) = 0)).card := by
  classical
  haveI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let e := ZMod.chineseRemainder hcop
  let SA := Finset.univ.filter (fun x : ZMod a => ∏ i : Fin t, (x + (u i : ZMod a)) = 0)
  let SB := Finset.univ.filter (fun y : ZMod b => ∏ i : Fin t, (y + (u i : ZMod b)) = 0)
  let SAB := Finset.univ.filter (fun x : ZMod (a * b) => ∏ i : Fin t, (x + (u i : ZMod (a * b))) = 0)
  have he_img : SAB.image e = SA ×ˢ SB := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, SAB, SA, SB]
    constructor
    · rintro ⟨z, hz, hze⟩
      have hmap := congrArg e hz
      rw [map_prod, map_zero] at hmap
      have hfst : ∏ i : Fin t, ((e z).1 + (u i : ZMod a)) = 0 := by
        have h1 := congrArg Prod.fst hmap
        simpa only [Prod.fst_prod, Prod.fst_zero, map_add, map_natCast, Prod.fst_add,
          Prod.fst_natCast] using h1
      have hsnd : ∏ i : Fin t, ((e z).2 + (u i : ZMod b)) = 0 := by
        have h1 := congrArg Prod.snd hmap
        simpa only [Prod.snd_prod, Prod.snd_zero, map_add, map_natCast, Prod.snd_add,
          Prod.snd_natCast] using h1
      rw [hze] at hfst hsnd
      exact ⟨hfst, hsnd⟩
    · rintro ⟨hx, hy⟩
      refine ⟨e.symm (x, y), ?_, e.apply_symm_apply (x, y)⟩
      apply e.injective
      rw [map_prod, map_zero]
      apply Prod.ext
      · simpa only [Prod.fst_prod, Prod.fst_zero, map_add, map_natCast, Prod.fst_add,
          Prod.fst_natCast, RingEquiv.apply_symm_apply] using hx
      · simpa only [Prod.snd_prod, Prod.snd_zero, map_add, map_natCast, Prod.snd_add,
          Prod.snd_natCast, RingEquiv.apply_symm_apply] using hy
  rw [← Finset.card_product, ← he_img, Finset.card_image_of_injective _ e.injective]

-- Root count of prod_i (x + u_i) = 0 in ZMod p for prime p not dividing pairwise differences.
lemma zmod_prod_root_card_prime {t p : ℕ} (hp : p.Prime) (u : Fin t → ℕ)
    (hu : StrictMono u) (hndvd : ∀ i j : Fin t, i < j → ¬ (p ∣ (u j - u i))) :
    haveI : Fact p.Prime := ⟨hp⟩
    (Finset.univ.filter (fun x : ZMod p => ∏ i : Fin t, (x + (u i : ZMod p)) = 0)).card = t := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have heq : Finset.univ.filter (fun x : ZMod p => ∏ i : Fin t, (x + (u i : ZMod p)) = 0) =
      Finset.univ.image (fun i : Fin t => -(u i : ZMod p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hx
      exact ⟨i, (eq_neg_of_add_eq_zero_left hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (neg_add_cancel _)
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have heq2 : (u i : ZMod p) = (u j : ZMod p) := neg_inj.mp hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      apply hndvd i j hlt
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hu hlt).le, heq2, sub_self]
    · rfl
    · exfalso
      apply hndvd j i hgt
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hu hgt).le, heq2, sub_self]

-- Helper congruence for ZMod root counts under equality of moduli.
lemma zmod_prod_root_card_congr {t d1 d2 : ℕ} [NeZero d1] [NeZero d2] (h : d1 = d2)
    (u : Fin t → ℕ) :
    (Finset.univ.filter (fun x : ZMod d1 => ∏ i : Fin t, (x + (u i : ZMod d1)) = 0)).card =
    (Finset.univ.filter (fun x : ZMod d2 => ∏ i : Fin t, (x + (u i : ZMod d2)) = 0)).card := by
  subst h
  rfl

-- Root count for product of distinct primes S not dividing pairwise differences.
lemma zmod_prod_root_card_prod_primes {t : ℕ} (S : Finset ℕ) (hSp : ∀ p ∈ S, p.Prime)
    (u : Fin t → ℕ) (hu : StrictMono u)
    (hndvd : ∀ p ∈ S, ∀ i j : Fin t, i < j → ¬ (p ∣ (u j - u i))) :
    haveI : NeZero (∏ p ∈ S, p) := ⟨prod_primes_ne_zero S hSp⟩
    (Finset.univ.filter (fun x : ZMod (∏ p ∈ S, p) =>
      ∏ i : Fin t, (x + (u i : ZMod (∏ p ∈ S, p))) = 0)).card = t ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    haveI : NeZero (∏ p ∈ (∅ : Finset ℕ), p) := ⟨by simp⟩
    rw [zmod_prod_root_card_congr (d1 := ∏ p ∈ (∅ : Finset ℕ), p) (d2 := 1) (by simp) u]
    simp only [Finset.card_empty, pow_zero]
    have h1 : Finset.univ.filter (fun x : ZMod 1 => ∏ i : Fin t, (x + (u i : ZMod 1)) = 0) =
        Finset.univ := by
      ext x
      simp [Subsingleton.elim _ (0 : ZMod 1)]
    rw [h1]
    simp
  | @insert p s hps ih =>
    have hp : p.Prime := hSp p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hSp q (Finset.mem_insert_of_mem hq)
    have hsndvd : ∀ q ∈ s, ∀ i j : Fin t, i < j → ¬ (q ∣ (u j - u i)) :=
      fun q hq => hndvd q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero (∏ q ∈ s, q) := ⟨prod_primes_ne_zero s hs⟩
    haveI : NeZero (p * ∏ q ∈ s, q) := ⟨Nat.mul_ne_zero hp.ne_zero (prod_primes_ne_zero s hs)⟩
    haveI : NeZero (∏ q ∈ insert p s, q) := ⟨prod_primes_ne_zero (insert p s) hSp⟩
    rw [zmod_prod_root_card_congr (Finset.prod_insert hps) u,
      Finset.card_insert_of_notMem hps, pow_succ',
      zmod_prod_root_card_mul hcop u,
      zmod_prod_root_card_prime hp u hu (hndvd p (Finset.mem_insert_self p s)),
      ih hs hsndvd]

-- Root count for squarefree d whose prime factors do not divide pairwise differences.
lemma zmod_prod_root_card_squarefree {t d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0)
    (u : Fin t → ℕ) (hu : StrictMono u)
    (hndvd : ∀ p ∈ d.primeFactors, ∀ i j : Fin t, i < j → ¬ (p ∣ (u j - u i))) :
    haveI : NeZero d := ⟨hd0⟩
    (Finset.univ.filter (fun x : ZMod d => ∏ i : Fin t, (x + (u i : ZMod d)) = 0)).card =
      t ^ d.primeFactors.card := by
  haveI : NeZero d := ⟨hd0⟩
  have hprod : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
  haveI : NeZero (∏ p ∈ d.primeFactors, p) :=
    ⟨prod_primes_ne_zero d.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp⟩
  rw [zmod_prod_root_card_congr hprod u]
  exact zmod_prod_root_card_prod_primes d.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) u hu hndvd

-- Auxiliary bound for omitted primes in the t-tuple sieve.
lemma omitted_primes_prod_le (t y : ℕ) (ht4 : t ≤ 4) (u : Fin t → ℕ) (hu : StrictMono u) :
    let pairs := (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2)
    let Delta : ℕ := ∏ ij ∈ pairs, (u ij.2 - u ij.1)
    let Bad := y.primesLE.filter (fun p => ¬ (t < p ∧ ¬ (p ∣ Delta)))
    ∏ p ∈ Bad, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤
      81 * ∏ ij ∈ pairs, F_t t (u ij.2 - u ij.1) := by
  classical
  intro pairs Delta Bad
  let Fprod : ℝ := ∏ ij ∈ pairs, F_t t (u ij.2 - u ij.1)
  have hDelta_pos : 0 < Delta := by
    apply Finset.prod_pos
    intro ij hij
    have hult : u ij.1 < u ij.2 := hu (Finset.mem_filter.mp hij).2
    omega
  have hBad_sub : Bad ⊆ ({2, 3} : Finset ℕ) ∪ Delta.primeFactors := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpL, hnot⟩
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hpL
    by_cases hpt : p ≤ t
    · apply Finset.mem_union_left
      have hp2 : 2 ≤ p := hpp.two_le
      have : p = 2 ∨ p = 3 := by
        have hpne4 : p ≠ 4 := fun h => by subst h; norm_num at hpp
        omega
      rcases this with rfl | rfl <;> simp
    · apply Finset.mem_union_right
      have hpd : p ∣ Delta := by
        by_contra hnd
        exact hnot ⟨by omega, hnd⟩
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, hDelta_pos.ne'⟩
  have hterm_ge1 : ∀ p ∈ ({2, 3} : Finset ℕ) ∪ Delta.primeFactors,
      1 ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ t := by
    intro p hp
    have hpp : p.Prime := by
      rcases Finset.mem_union.mp hp with h23 | hD
      · rcases Finset.mem_insert.mp h23 with rfl | h3
        · norm_num
        · rw [Finset.mem_singleton.mp h3]; norm_num
      · exact Nat.prime_of_mem_primeFactors hD
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have h1 : 0 < 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith only [this]
    have h2 : 1 - (p : ℝ)⁻¹ ≤ 1 := by
      have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith only [this]
    exact one_le_pow₀ ((one_le_inv₀ h1).mpr h2)
  have h1 : ∏ p ∈ Bad, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤
      ∏ p ∈ ({2, 3} : Finset ℕ) ∪ Delta.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t :=
    real_prod_le_prod_of_subset hBad_sub _ hterm_ge1
  have h2 : ∏ p ∈ ({2, 3} : Finset ℕ) ∪ Delta.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤
      (∏ p ∈ ({2, 3} : Finset ℕ), ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) *
      (∏ p ∈ Delta.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) := by
    have hun := Finset.prod_union_inter (s₁ := ({2, 3} : Finset ℕ)) (s₂ := Delta.primeFactors)
      (f := fun p => ((1 - (p : ℝ)⁻¹)⁻¹) ^ t)
    have hinter_ge1 : 1 ≤ ∏ p ∈ ({2, 3} : Finset ℕ) ∩ Delta.primeFactors,
        ((1 - (p : ℝ)⁻¹)⁻¹) ^ t :=
      real_one_le_prod _ _ fun p hp => hterm_ge1 p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1)
    have hlhs_nn : 0 ≤ ∏ p ∈ ({2, 3} : Finset ℕ) ∪ Delta.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t :=
      Finset.prod_nonneg fun p hp => le_trans zero_le_one (hterm_ge1 p hp)
    rw [← hun]
    exact le_mul_of_one_le_right hlhs_nn hinter_ge1
  have h23 : ∏ p ∈ ({2, 3} : Finset ℕ), ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤ 81 := by
    have hne : (2 : ℕ) ∉ ({3} : Finset ℕ) := by simp
    rw [Finset.prod_insert hne, Finset.prod_singleton]
    norm_num
    have hpow : (2 : ℝ) ^ t * (3 / 2 : ℝ) ^ t = (3 : ℝ) ^ t := by
      rw [← mul_pow]; norm_num
    rw [hpow]
    calc (3 : ℝ) ^ t ≤ (3 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) ht4
      _ = 81 := by norm_num
  have hDelta_le : ∏ p ∈ Delta.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤ Fprod := by
    have hpf_sub : Delta.primeFactors ⊆ pairs.biUnion (fun ij => (u ij.2 - u ij.1).primeFactors) := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpd, _⟩
      obtain ⟨ij, hij, hpij⟩ := nat_prime_dvd_finset_prod hpp pairs (fun ij => u ij.2 - u ij.1) hpd
      refine Finset.mem_biUnion.mpr ⟨ij, hij, Nat.mem_primeFactors.mpr ⟨hpp, hpij, ?_⟩⟩
      have hult := hu (Finset.mem_filter.mp hij).2
      omega
    have hbu_ge1 : ∀ p ∈ pairs.biUnion (fun ij => (u ij.2 - u ij.1).primeFactors),
        1 ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ t := by
      intro p hp
      obtain ⟨ij, _, hpij⟩ := Finset.mem_biUnion.mp hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hpij).one_lt
      have h1' : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        linarith only [this]
      have h2' : 1 - (p : ℝ)⁻¹ ≤ 1 := by
        have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
        linarith only [this]
      exact one_le_pow₀ ((one_le_inv₀ h1').mpr h2')
    have hstep1 : ∏ p ∈ Delta.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤
        ∏ p ∈ pairs.biUnion (fun ij => (u ij.2 - u ij.1).primeFactors),
          ((1 - (p : ℝ)⁻¹)⁻¹) ^ t :=
      real_prod_le_prod_of_subset hpf_sub _ hbu_ge1
    have hstep2 : ∀ (T : Finset (Fin t × Fin t)),
        (∀ ij ∈ T, ∀ p ∈ (u ij.2 - u ij.1).primeFactors, 1 ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) →
        ∏ p ∈ T.biUnion (fun ij => (u ij.2 - u ij.1).primeFactors), ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤
          ∏ ij ∈ T, F_t t (u ij.2 - u ij.1) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s has ih =>
        intro hge1
        rw [Finset.biUnion_insert, Finset.prod_insert has]
        let A := (u a.2 - u a.1).primeFactors
        let B := s.biUnion (fun ij => (u ij.2 - u ij.1).primeFactors)
        have hA_ge1 : ∀ p ∈ A, 1 ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ t :=
          hge1 a (Finset.mem_insert_self a s)
        have hB_ge1 : ∀ p ∈ B, 1 ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ t := by
          intro p hp
          obtain ⟨ij, hij, hpij⟩ := Finset.mem_biUnion.mp hp
          exact hge1 ij (Finset.mem_insert_of_mem hij) p hpij
        have hun := Finset.prod_union_inter (s₁ := A) (s₂ := B)
          (f := fun p => ((1 - (p : ℝ)⁻¹)⁻¹) ^ t)
        have hinter_ge1 : 1 ≤ ∏ p ∈ A ∩ B, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t :=
          real_one_le_prod _ _ fun p hp => hA_ge1 p (Finset.mem_inter.mp hp).1
        have hAB_nn : 0 ≤ ∏ p ∈ A ∪ B, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t :=
          Finset.prod_nonneg fun p hp => by
            rcases Finset.mem_union.mp hp with hpA | hpB
            · exact le_trans zero_le_one (hA_ge1 p hpA)
            · exact le_trans zero_le_one (hB_ge1 p hpB)
        have hprod_le : ∏ p ∈ A ∪ B, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤
            (∏ p ∈ A, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) * (∏ p ∈ B, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) := by
          rw [← hun]
          exact le_mul_of_one_le_right hAB_nn hinter_ge1
        have hih := ih (fun ij hij => hge1 ij (Finset.mem_insert_of_mem hij))
        have hF_nn : 0 ≤ F_t t (u a.2 - u a.1) := (F_t_pos t _).le
        exact hprod_le.trans (mul_le_mul_of_nonneg_left hih hF_nn)
    exact hstep1.trans (hstep2 pairs (fun ij hij p hp =>
      hbu_ge1 p (Finset.mem_biUnion.mpr ⟨ij, hij, hp⟩)))
  have hD_nn : 0 ≤ ∏ p ∈ Delta.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (hterm_ge1 p (Finset.mem_union_right _ hp))
  exact h1.trans (h2.trans (mul_le_mul h23 hDelta_le hD_nn (by norm_num)))

-- Prime t-tuple Selberg upper bound for 1 <= t <= 4, uniform in a0, L >= 2, and strictly increasing u.
def C_sieve : ℝ := 200 ^ 5

lemma C_sieve_pos : 0 < C_sieve := by unfold C_sieve; positivity

set_option maxRecDepth 4096 in
theorem prime_tuple_sieve_le (t : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (a0 L : ℕ) (hL : 2 ≤ L) (u : Fin t → ℕ) (hu : StrictMono u) :
    (((Finset.Ico a0 (a0 + L)).filter (fun q => ∀ i : Fin t, Nat.Prime (q + u i))).card : ℝ) ≤
      C_sieve * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) *
        ∏ ij ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2),
          F_t t (u ij.2 - u ij.1) := by
  classical
  let pairs := (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2)
  let Fprod : ℝ := ∏ ij ∈ pairs, F_t t (u ij.2 - u ij.1)
  have hFprod_ge1 : 1 ≤ Fprod := real_one_le_prod pairs _ fun ij _ => one_le_F_t t _
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  -- Case 1: L < 2^200 (trivial cardinality bound).
  by_cases hLsmall : (L : ℝ) < (2 : ℝ) ^ 200
  · have hlog_le : Real.log (L : ℝ) ≤ 200 := by
      have h1 := Real.log_le_log hLpos hLsmall.le
      rw [Real.log_pow] at h1
      push_cast at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [this]
      nlinarith only [h1, hlog2]
    have hlog_pow_le : (Real.log (L : ℝ)) ^ t ≤ 200 ^ 4 := by
      calc (Real.log (L : ℝ)) ^ t ≤ (200 : ℝ) ^ t := pow_le_pow_left₀ hlogL_pos.le hlog_le t
        _ ≤ (200 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) ht4
    have hcard_le : (((Finset.Ico a0 (a0 + L)).filter (fun q => ∀ i : Fin t, Nat.Prime (q + u i))).card : ℝ) ≤
        (L : ℝ) := by
      have hc : ((Finset.Ico a0 (a0 + L)).filter (fun q => ∀ i : Fin t, Nat.Prime (q + u i))).card ≤ L :=
        (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])
      exact_mod_cast hc
    have hL_le : (L : ℝ) ≤ C_sieve * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by
      have h1 : (L : ℝ) ≤ 200 ^ 4 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) := by
        rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogL_pos t)]
        exact (mul_le_mul_of_nonneg_left hlog_pow_le hLpos.le).trans_eq (mul_comm _ _)
      have h2 : (200 : ℝ) ^ 4 ≤ C_sieve := by unfold C_sieve; norm_num
      have h3 : (200 : ℝ) ^ 4 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) ≤
          C_sieve * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : C_sieve * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) ≤
          C_sieve * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod :=
        le_mul_of_one_le_right (by have := C_sieve_pos; positivity) hFprod_ge1
      exact h1.trans (h3.trans h4)
    exact hcard_le.trans hL_le
  -- Case 2: 2^200 <= L (t-tuple Selberg sieve).
  push_neg at hLsmall
  let y : ℕ := Nat.floor ((L : ℝ) ^ (1 / 200 : ℝ))
  have hL_rpow_ge2 : (2 : ℝ) ≤ (L : ℝ) ^ (1 / 200 : ℝ) := by
    have h1 : ((2 : ℝ) ^ 200) ^ (1 / 200 : ℝ) ≤ (L : ℝ) ^ (1 / 200 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hLsmall (by positivity)
    have h2 : ((2 : ℝ) ^ 200) ^ (1 / 200 : ℝ) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) 200, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hy2 : 2 ≤ y := Nat.le_floor hL_rpow_ge2
  let Delta : ℕ := ∏ ij ∈ pairs, (u ij.2 - u ij.1)
  have hDelta_pos : 0 < Delta := by
    apply Finset.prod_pos
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    have hult : u ij.1 < u ij.2 := hu hlt
    omega
  let S : Finset ℕ := y.primesLE.filter (fun p => t < p ∧ ¬ (p ∣ Delta))
  have hSy : S ⊆ y.primesLE := Finset.filter_subset _ _
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hSy hp)
  have hSt : ∀ p ∈ S, t < p := fun p hp => (Finset.mem_filter.mp hp).2.1
  let P : ℕ := ∏ p ∈ S, p
  let f : ℕ → ℕ := fun q => ∏ i : Fin t, (q + u i)
  -- Remainder bound for d | P via zmod_prod_root_card_squarefree + zmod_predicate_Ico_discrepancy.
  have hrem : ∀ d : ℕ, d ∣ P →
      |((Finset.Ico a0 (a0 + L)).filter (fun q => d ∣ f q)).card -
        ((t : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (L : ℝ)| ≤
      (t : ℝ) ^ d.primeFactors.card := by
    intro d hdP
    have hPne : P ≠ 0 := prod_primes_ne_zero S hSp
    have hPsq : Squarefree P := squarefree_prod_primes S hSp
    have hdne : d ≠ 0 := ne_zero_of_dvd_ne_zero hPne hdP
    have hdsq : Squarefree d := hPsq.squarefree_of_dvd hdP
    haveI : NeZero d := ⟨hdne⟩
    have hndvd : ∀ p ∈ d.primeFactors, ∀ i j : Fin t, i < j → ¬ (p ∣ (u j - u i)) := by
      intro p hp i j hij hpdvd
      have hpS : p ∈ S := by
        have h1 : p ∈ P.primeFactors := Nat.primeFactors_mono hdP hPne hp
        rwa [Nat.primeFactors_prod hSp] at h1
      have hp_not_Delta : ¬ (p ∣ Delta) := (Finset.mem_filter.mp hpS).2.2
      apply hp_not_Delta
      exact hpdvd.trans (Finset.dvd_prod_of_mem (fun ij : Fin t × Fin t => u ij.2 - u ij.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩))
    let pred : ZMod d → Prop := fun x => ∏ i : Fin t, (x + (u i : ZMod d)) = 0
    have hfilt : (Finset.Ico a0 (a0 + L)).filter (fun q : ℕ => d ∣ f q) =
        (Finset.Ico a0 (a0 + L)).filter (fun q : ℕ => pred (q : ZMod d)) := by
      ext q
      simp only [Finset.mem_filter, f, pred]
      refine and_congr_right fun _ => ?_
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rfl
    have hcard := zmod_prod_root_card_squarefree hdsq hdne u hu hndvd
    have hdisc := zmod_predicate_Ico_discrepancy d pred a0 L
    rw [hcard, Nat.cast_pow] at hdisc
    rw [hfilt]
    have heq : ((t : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (L : ℝ) =
        (L : ℝ) * (t : ℝ) ^ d.primeFactors.card / (d : ℝ) := by ring
    rw [heq]
    exact hdisc
  have hsel := subset_selberg_bound a0 L t y ht1 hy2 f S hSy hSt hrem
  -- Lower bound on prod_{p in S} (1 - 1/p)^(-t).
  let Bad := y.primesLE.filter (fun p => ¬ (t < p ∧ ¬ (p ∣ Delta)))
  have hpart : ∏ p ∈ y.primesLE, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t =
      (∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) * (∏ p ∈ Bad, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) :=
    (Finset.prod_filter_mul_prod_filter_not y.primesLE (fun p => t < p ∧ ¬ (p ∣ Delta)) _).symm
  have hBad_le : ∏ p ∈ Bad, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t ≤ 81 * Fprod :=
    omitted_primes_prod_le t y ht4 u hu
  -- Combine harmonic_product with hBad_le.
  have hlog_y : Real.log (L : ℝ) / 200 ≤ Real.log ((y : ℝ) + 1) := by
    have h1 : (L : ℝ) ^ (1 / 200 : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos hLpos _) h1.le
    rw [Real.log_rpow hLpos] at h2
    linarith
  have hS_prod_pos : 0 < ∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t := by
    apply Finset.prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hSp p hp).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    positivity
  have hBad_pos : 0 < ∏ p ∈ Bad, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t := by
    apply Finset.prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    positivity
  have hS_low : (Real.log (L : ℝ) / 200) ^ t / (81 * Fprod) ≤
      ∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t := by
    have hharm := CentralSelberg.harmonic_product y
    have hpow : (Real.log (L : ℝ) / 200) ^ t ≤ ∏ p ∈ y.primesLE, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t := by
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (by positivity) (hlog_y.trans hharm) t
    rw [hpart] at hpow
    rw [div_le_iff₀ (by positivity)]
    exact hpow.trans (mul_le_mul_of_nonneg_left hBad_le hS_prod_pos.le)
  -- Split counted q in Ico a0 (a0 + L) into q <= y and q > y.
  let Qset := (Finset.Ico a0 (a0 + L)).filter (fun q => ∀ i : Fin t, Nat.Prime (q + u i))
  let Qsift := (Finset.Ico a0 (a0 + L)).filter (fun q => P.Coprime (f q))
  have hQ_sub : Qset ⊆ Finset.Icc 0 y ∪ Qsift := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
    by_cases hqy : q ≤ y
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hqy⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hqI, ?_⟩
      refine Nat.Coprime.prod_left fun p hpS => ?_
      refine Nat.Coprime.prod_right fun i _ => ?_
      have hpy : p ≤ y := (Nat.mem_primesLE.mp (hSy hpS)).1
      exact (Nat.coprime_primes (hSp p hpS) (hqp i)).mpr (by omega)
  have hQ_card : (Qset.card : ℝ) ≤ ((y : ℝ) + 1) + (Qsift.card : ℝ) := by
    have hc1 := (Finset.card_le_card hQ_sub).trans (Finset.card_union_le _ _)
    have hc2 : (Finset.Icc 0 y).card = y + 1 := by simp
    have hc3 : Qset.card ≤ (y + 1) + Qsift.card := by omega
    exact_mod_cast hc3
  -- Bound main term.
  have hmain_term : 2 * (L : ℝ) / (∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) ≤
      162 * (200 : ℝ) ^ 4 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by
    have hlow_pos : 0 < (Real.log (L : ℝ) / 200) ^ t / (81 * Fprod) := by positivity
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (L : ℝ)) hlow_pos hS_low
    have h2 : 2 * (L : ℝ) / ((Real.log (L : ℝ) / 200) ^ t / (81 * Fprod)) =
        162 * (200 : ℝ) ^ t * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by
      rw [div_pow]
      field_simp [(pow_pos hlogL_pos t).ne', (lt_of_lt_of_le zero_lt_one hFprod_ge1).ne']
      ring
    have h3 : (200 : ℝ) ^ t ≤ (200 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) ht4
    rw [h2] at h1
    have hnn : 0 ≤ 162 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by positivity
    have h4 : 162 * (200 : ℝ) ^ t * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod ≤
        162 * (200 : ℝ) ^ 4 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by
      have hm := mul_le_mul_of_nonneg_right h3 hnn
      linarith only [hm]
    exact h1.trans h4
  -- Bound error + small q: (y + 1) + y^(16*t) <= 3 * L^(1/2) <= 12288 * L / (log L)^t * Fprod.
  have hy_le : (y : ℝ) ≤ (L : ℝ) ^ (1 / 200 : ℝ) := Nat.floor_le (by positivity)
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_ge_exp1 : Real.exp 1 ≤ (L : ℝ) := by
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ 200 := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ 200 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith only [hLsmall, h2, hexp]
  have hlogL_ge1 : 1 ≤ Real.log (L : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 1) hL_ge_exp1
    rwa [Real.log_exp] at this
  have hlog4_le : (Real.log (L : ℝ)) ^ 4 ≤ 4096 * (L : ℝ) ^ (1 / 2 : ℝ) := by
    have hpos : 0 < (L : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_rpow hLpos] at h1
    have h2 : Real.log (L : ℝ) ≤ 8 * (L : ℝ) ^ (1 / 8 : ℝ) := by linarith only [h1]
    calc (Real.log (L : ℝ)) ^ 4 ≤ (8 * (L : ℝ) ^ (1 / 8 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ hlogL_pos.le h2 4
      _ = 4096 * ((L : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by ring
      _ = 4096 * (L : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
          norm_num
  have herr_small : ((y : ℝ) + 1) + ((y ^ (4 * t) : ℕ) : ℝ) ^ 4 ≤
      12288 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by
    have h1 : (y : ℝ) + 1 ≤ 2 * (L : ℝ) ^ (1 / 2 : ℝ) := by
      have h1a : (y : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) :=
        hy_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge2]) (by norm_num))
      have h1b : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hL_ge2]) (by norm_num)
      linarith only [h1a, h1b]
    have h2 : ((y ^ (4 * t) : ℕ) : ℝ) ^ 4 ≤ (L : ℝ) ^ (1 / 2 : ℝ) := by
      have hpow : ((y ^ (4 * t) : ℕ) : ℝ) ^ 4 = (y : ℝ) ^ (16 * t) := by
        push_cast
        rw [← pow_mul]
        congr 1
        ring
      rw [hpow]
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
      calc (y : ℝ) ^ (16 * t) ≤ (y : ℝ) ^ 64 := pow_le_pow_right₀ hy1 (by omega)
        _ ≤ ((L : ℝ) ^ (1 / 200 : ℝ)) ^ 64 := pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le 64
        _ = (L : ℝ) ^ (64 / 200 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
            norm_num
        _ ≤ (L : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge2]) (by norm_num)
    have h3 : 3 * (L : ℝ) ^ (1 / 2 : ℝ) ≤ 12288 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) := by
      have hlog_pow : (Real.log (L : ℝ)) ^ t ≤ (Real.log (L : ℝ)) ^ 4 :=
        pow_le_pow_right₀ hlogL_ge1 ht4
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogL_pos t)]
      have hmul : (L : ℝ) ^ (1 / 2 : ℝ) * (Real.log (L : ℝ)) ^ t ≤
          (L : ℝ) ^ (1 / 2 : ℝ) * (4096 * (L : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlog_pow.trans hlog4_le) (by positivity)
      have hsq : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) = (L : ℝ) := by
        rw [← Real.rpow_add hLpos]
        norm_num
      have hmul2 : (L : ℝ) ^ (1 / 2 : ℝ) * (4096 * (L : ℝ) ^ (1 / 2 : ℝ)) = 4096 * (L : ℝ) := by
        linarith only [hsq, show (L : ℝ) ^ (1 / 2 : ℝ) * (4096 * (L : ℝ) ^ (1 / 2 : ℝ)) =
          4096 * ((L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ)) by ring]
      linarith only [hmul, hmul2]
    have h4 : 12288 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) ≤
        12288 * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod :=
      le_mul_of_one_le_right (by positivity) hFprod_ge1
    linarith only [h1, h2, h3, h4]
  have hC : 162 * (200 : ℝ) ^ 4 + 12288 ≤ C_sieve := by unfold C_sieve; norm_num
  have hQ_all : (Qset.card : ℝ) ≤
      (162 * (200 : ℝ) ^ 4 + 12288) * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by
    have hcomb : (Qset.card : ℝ) ≤
        2 * (L : ℝ) / (∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹) ^ t) +
        (((y : ℝ) + 1) + ((y ^ (4 * t) : ℕ) : ℝ) ^ 4) := by linarith only [hQ_card, hsel]
    linarith only [hcomb, hmain_term, herr_small]
  have hfac_nn : 0 ≤ ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by positivity
  calc (Qset.card : ℝ)
      ≤ (162 * (200 : ℝ) ^ 4 + 12288) * (((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod) := by
        linarith only [hQ_all]
    _ ≤ C_sieve * (((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod) :=
        mul_le_mul_of_nonneg_right hC hfac_nn
    _ = C_sieve * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) * Fprod := by ring

end

end KcMultSmallPrime

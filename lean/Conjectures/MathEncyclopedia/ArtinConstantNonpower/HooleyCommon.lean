import Mathlib
import Conjectures.Erdos.Beal55KummerRealization

/-!
# Shared Definitions, Imported Verified Hypotheses, and Elementary Number Theory
for the Artin Primitive Root 4-Pack (Hooley 1967 under ERH).
-/

namespace ArtinHooleyArtinConstantNonpower

open Finset Filter Real
open scoped BigOperators Topology

/-! ## Imported Verified Hypotheses (exact verbatim types) -/

/-- Exact statement of `Conjectures.Erdos.Beal55SplitPrimeEstimate`. -/
abbrev Beal55SplitHyp : Prop :=
  letI := Classical.propDecidable
  let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
  ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    let n := Module.finrank ℚ K
    let split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
      Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
    ∀ X : ℕ, 100 ≤ X →
      |(((primes X).filter split).card : ℝ) - ((primes X).card : ℝ) / n| ≤
        C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / n)

/-- Exact statement of `Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh`. -/
abbrev MV73Hyp : Prop :=
  letI := Classical.propDecidable
  ∀ (x : ℝ) (q a : ℕ),
    1 ≤ q → (q : ℝ) < x → Nat.Coprime a q →
    ((((Finset.Icc 2 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ p % q = a % q)).card : ℝ)) ≤
      2 * x / (((Nat.totient q : ℝ)) * Real.log (x / (q : ℝ)))

/-- Exact statement of `Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly.2.1`. -/
abbrev FiHugeHyp : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let count := fun (S : Finset ℕ) (F : ℕ → Prop) => ((S.filter F).card : ℝ)
  let ord := fun (b : ℤ) (p : ℕ) => orderOf (b : ZMod p)
  let idx := fun (b : ℤ) (p : ℕ) => (p - 1) / ord b p
  let unitB := fun (b : ℤ) (p : ℕ) => ¬ (p : ℤ) ∣ b
  let tail := fun (b : ℤ) (T : ℝ) p => unitB b p ∧ ∃ q : ℕ, q.Prime ∧ T < q ∧ q ∣ idx b p
  ∀ b : ℤ, 1 < |b| → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
    count (Finset.range (X + 1)) (fun p => p.Prime ∧ tail b (Real.sqrt X * (Real.log X) ^ 2) p)
      ≤ C * X / (Real.log X) ^ 5

/-! ## Core Definitions -/

noncomputable def primesIcc (X : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Icc 2 X).filter Nat.Prime

noncomputable def primesRange (N : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.range N).filter Nat.Prime

lemma primesRange_eq_primesIcc {N : ℕ} (hN : 2 ≤ N) :
    primesRange N = primesIcc (N - 1) := by
  classical
  ext p
  simp only [primesRange, primesIcc, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp⟩
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨by omega, hp⟩

/-- `q` is a prime dividing the index `(p - 1) / ord_p(a)` (with `p ∤ a`). -/
def offender (a : ℤ) (q p : ℕ) : Prop :=
  ¬ (p : ℤ) ∣ a ∧ q ∣ (p - 1) / orderOf (a : ZMod p)

/-- Every prime divisor `q` of `k` is an offender for `(a, p)`. -/
def allOffenders (a : ℤ) (k p : ℕ) : Prop :=
  ¬ (p : ℤ) ∣ a ∧ ∀ q : ℕ, q.Prime → q ∣ k → q ∣ (p - 1) / orderOf (a : ZMod p)

lemma allOffenders_iff_dvd {a : ℤ} {k p : ℕ} (hk : Squarefree k) :
    allOffenders a k p ↔ ¬ (p : ℤ) ∣ a ∧ k ∣ (p - 1) / orderOf (a : ZMod p) := by
  constructor
  · rintro ⟨hndvd, hq⟩
    refine ⟨hndvd, ?_⟩
    have h1 : k = ∏ q ∈ k.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hk).symm
    rw [h1]
    exact Finset.prod_primes_dvd _ (fun q hq' => (Nat.prime_of_mem_primeFactors hq').prime)
      (fun q hq' => hq q (Nat.prime_of_mem_primeFactors hq') (Nat.dvd_of_mem_primeFactors hq'))
  · rintro ⟨hndvd, hk_dvd⟩
    exact ⟨hndvd, fun q _ hqk => hqk.trans hk_dvd⟩

lemma primRoot_iff_no_offender {a : ℤ} {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p : ℤ) ∣ a) :
    orderOf (a : ZMod p) = p - 1 ↔ ∀ q : ℕ, q.Prime → ¬ offender a q p := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hndvd
  have hdvd : orderOf (a : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  have hpos : 0 < orderOf (a : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, ZMod.pow_card_sub_one_eq_one ha0⟩)
  constructor
  · intro hord q hq ⟨_, hqdiv⟩
    rw [hord, Nat.div_self (Nat.sub_pos_of_lt hp.one_lt)] at hqdiv
    exact hq.not_dvd_one hqdiv
  · intro hno
    by_contra hne
    have hlt : orderOf (a : ZMod p) < p - 1 :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd) hne
    have hqgt : 1 < (p - 1) / orderOf (a : ZMod p) := by
      have hm := Nat.mul_div_cancel' hdvd
      nlinarith
    obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd (by omega : (p - 1) / orderOf (a : ZMod p) ≠ 1)
    exact hno q hq ⟨hndvd, hqdiv⟩

/-! ## Universal Kummer Degree and Artin Density Constants -/

/-- Exact degree `[ℚ(ζ_k, a^{1/k}) : ℚ]` for squarefree `k`, maximal odd power `m`, squarefree part `u`. -/
def kummerDeg (m : ℕ) (u : ℤ) (k : ℕ) : ℕ :=
  let k1 := k / Nat.gcd k m
  if u % 4 = 1 ∧ 2 ∣ k ∧ u.natAbs ∣ k then
    (Nat.totient k * k1) / 2
  else
    Nat.totient k * k1

noncomputable def artinConst : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / ((p.val : ℝ) * (p.val - 1)))

noncomputable def powerCorr (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (p : ℝ) * (p - 2) / ((p : ℝ) ^ 2 - (p : ℝ) - 1)

noncomputable def entangleCorr (m : ℕ) (u : ℤ) : ℝ :=
  if u % 4 = 1 then
    1 - (∏ p ∈ (u.natAbs.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
        (∏ p ∈ u.natAbs.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2))
  else
    1

noncomputable def artinDensity (m : ℕ) (u : ℤ) : ℝ :=
  artinConst * powerCorr m * entangleCorr m u

/-- Cutoff `y(X) = ⌊log X / 6⌋`. -/
noncomputable def hooleyCutoff (X : ℕ) : ℕ :=
  ⌊Real.log X / 6⌋₊

/-! ## Basic Properties of `artinConst`, `powerCorr`, `entangleCorr` -/

lemma artinTerm_mem_Ioo (p : Nat.Primes) :
    0 < 1 - 1 / ((p.val : ℝ) * (p.val - 1)) ∧ 1 - 1 / ((p.val : ℝ) * (p.val - 1)) < 1 := by
  have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hden : (2 : ℝ) ≤ (p.val : ℝ) * (p.val - 1) := by nlinarith
  constructor
  · have : 1 / ((p.val : ℝ) * (p.val - 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  · have : 0 < 1 / ((p.val : ℝ) * (p.val - 1)) := by positivity
    linarith

lemma summable_inv_prime_mul_pred :
    Summable (fun p : Nat.Primes => (1 : ℝ) / ((p.val : ℝ) * (p.val - 1))) := by
  have h2 : Summable (fun n : ℕ => (2 : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2))) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 2
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    refine Summable.of_nonneg_of_le ?_ ?_ h2
    · intro n
      rcases n with _ | _ | n
      · simp
      · simp
      · have hn : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
        have hden : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) := by nlinarith
        exact div_nonneg zero_le_one hden.le
    · intro n
      rcases n with _ | _ | n
      · simp
      · simp
      · have hn : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
        have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by linarith
        have hpos1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) - 1 := by linarith
        rw [mul_one_div, div_le_div_iff₀ (mul_pos hpos hpos1) (sq_pos_of_pos hpos)]
        nlinarith
  exact hnat.comp_injective Subtype.val_injective

lemma multipliable_artinConst :
    Multipliable (fun p : Nat.Primes => 1 - 1 / ((p.val : ℝ) * (p.val - 1))) := by
  have hsum : Summable (fun p : Nat.Primes => -((1 : ℝ) / ((p.val : ℝ) * (p.val - 1)))) :=
    summable_inv_prime_mul_pred.neg
  have hmul := Real.multipliable_one_add_of_summable hsum
  simpa [sub_eq_add_neg] using hmul

lemma artinConst_pos : 0 < artinConst := by
  unfold artinConst
  have hsum : Summable (fun p : Nat.Primes => Real.log (1 - 1 / ((p.val : ℝ) * (p.val - 1)))) := by
    have hlog : ∀ p : Nat.Primes,
        ‖Real.log (1 - 1 / ((p.val : ℝ) * (p.val - 1)))‖ ≤
          2 * (1 / ((p.val : ℝ) * (p.val - 1))) := by
      intro p
      have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      have hden : (2 : ℝ) ≤ (p.val : ℝ) * (p.val - 1) := by nlinarith
      have hx_le : 1 / ((p.val : ℝ) * (p.val - 1)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hden
      have hx_pos : 0 < 1 / ((p.val : ℝ) * (p.val - 1)) := by
        exact div_pos zero_lt_one (by linarith)
      have h1 : 0 < 1 - 1 / ((p.val : ℝ) * (p.val - 1)) := by linarith
      have h2 : 1 - 1 / ((p.val : ℝ) * (p.val - 1)) ≤ 1 := by linarith
      rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos h1.le h2)]
      have hlog_inv : -Real.log (1 - 1 / ((p.val : ℝ) * (p.val - 1))) =
          Real.log ((1 - 1 / ((p.val : ℝ) * (p.val - 1)))⁻¹) := by
        rw [Real.log_inv]
      rw [hlog_inv]
      have hbound := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
      set x := 1 / ((p.val : ℝ) * (p.val - 1))
      have halg : (1 - x)⁻¹ - 1 ≤ 2 * x := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1]
        nlinarith
      linarith
    exact Summable.of_norm_bounded (summable_inv_prime_mul_pred.mul_left 2) hlog
  have hprod : HasProd (fun p : Nat.Primes => 1 - 1 / ((p.val : ℝ) * (p.val - 1)))
      (Real.exp (∑' p : Nat.Primes, Real.log (1 - 1 / ((p.val : ℝ) * (p.val - 1))))) := by
    have hrexp := hsum.hasSum.rexp
    refine hrexp.congr_fun fun p => ?_
    exact (Real.exp_log (artinTerm_mem_Ioo p).1).symm
  rw [hprod.tprod_eq]
  exact Real.exp_pos _

lemma powerCorr_pos {m : ℕ} (hodd : Odd m) : 0 < powerCorr m := by
  unfold powerCorr
  apply Finset.prod_pos
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hp3 : (3 : ℝ) ≤ p := by
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
    exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
  have hnum : (0 : ℝ) < (p : ℝ) * (p - 2) := by nlinarith
  have hden : (0 : ℝ) < (p : ℝ) ^ 2 - (p : ℝ) - 1 := by nlinarith
  exact div_pos hnum hden

lemma powerCorr_one : powerCorr 1 = 1 := by
  simp [powerCorr]

private lemma prod_abs_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, |f i| ≤ 1) : ∏ i ∈ s, |f i| ≤ 1 := by
  have := Finset.prod_induction (s := s) (f := fun i => |f i|)
    (p := fun x => 0 ≤ x ∧ x ≤ 1)
    (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by linarith)⟩)
    ⟨zero_le_one, le_rfl⟩
    (fun i hi => ⟨abs_nonneg _, h i hi⟩)
  exact this.2

lemma entangleCorr_pos {m : ℕ} {u : ℤ} (_hodd : Odd m) (_hu_sqf : Squarefree u)
    (hu_ne_one : u ≠ 1) : 0 < entangleCorr m u := by
  unfold entangleCorr
  split_ifs with hmod
  · -- Need R < 1 where R = (∏_{p | gcd(|u|, m)} 1/(2-p)) * (∏_{p | |u|, p ∤ m} 1/(1+p-p^2))
    set S1 := (u.natAbs.gcd m).primeFactors
    set S2 := u.natAbs.primeFactors \ m.primeFactors
    set P1 : ℝ := ∏ p ∈ S1, 1 / (2 - (p : ℝ))
    set P2 : ℝ := ∏ p ∈ S2, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)
    suffices hlt : P1 * P2 < 1 by linarith
    have hu_odd : Odd u.natAbs := by
      have : u % 2 = 1 := by omega
      have h2 : ¬ (2 : ℤ) ∣ u := by omega
      have h2n : ¬ 2 ∣ u.natAbs := fun h => h2 (Int.natCast_dvd.mpr h)
      exact Nat.odd_iff.mpr (by omega)
    have hu_ne_zero : u.natAbs ≠ 0 := by
      intro hz
      have : u = 0 := Int.natAbs_eq_zero.mp hz
      omega
    have hu_ge3 : 3 ≤ u.natAbs := by
      by_contra hlt3
      have h1 : u.natAbs = 1 := by
        obtain ⟨k, hk⟩ := hu_odd
        omega
      rcases Int.natAbs_eq u with heq | heq
      · exact hu_ne_one (by omega)
      · omega
    have hp_ge3 : ∀ p ∈ u.natAbs.primeFactors, 3 ≤ p := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr hdvd)
      have := hpr.two_le; omega
    have hP1_le : |P1| ≤ 1 := by
      rw [Finset.abs_prod]
      refine prod_abs_le_one S1 _ (fun p hp => ?_)
      have hp' : p ∈ u.natAbs.primeFactors := by
        rw [Nat.mem_primeFactors] at hp ⊢
        exact ⟨hp.1, hp.2.1.trans (Nat.gcd_dvd_left _ _), hu_ne_zero⟩
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp_ge3 p hp'
      rw [abs_div, abs_one, abs_of_neg (by linarith : 2 - (p : ℝ) < 0)]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hP2_le : |P2| ≤ 1 := by
      rw [Finset.abs_prod]
      refine prod_abs_le_one S2 _ (fun p hp => ?_)
      have hp' : p ∈ u.natAbs.primeFactors := (Finset.mem_sdiff.mp hp).1
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp_ge3 p hp'
      rw [abs_div, abs_one, abs_of_neg (by nlinarith : 1 + (p : ℝ) - (p : ℝ) ^ 2 < 0)]
      exact div_le_one_of_le₀ (by nlinarith) (by nlinarith)
    -- If either S2 is nonempty OR S1 contains a prime ≥ 5, then |P1 * P2| < 1!
    by_cases hS2 : S2.Nonempty
    · obtain ⟨q, hq⟩ := hS2
      have hP2_lt : |P2| < 1 := by
        rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ hq]
        have hq' : q ∈ u.natAbs.primeFactors := (Finset.mem_sdiff.mp hq).1
        have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hp_ge3 q hq'
        have hq_lt : |1 / (1 + (q : ℝ) - (q : ℝ) ^ 2)| < 1 := by
          rw [abs_div, abs_one, abs_of_neg (by nlinarith : 1 + (q : ℝ) - (q : ℝ) ^ 2 < 0)]
          exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
        have hrest : ∏ p ∈ S2.erase q, |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)| ≤ 1 := by
          refine prod_abs_le_one (S2.erase q) _ (fun p hp => ?_)
          have hp' : p ∈ u.natAbs.primeFactors := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1
          have h3p : (3 : ℝ) ≤ p := by exact_mod_cast hp_ge3 p hp'
          rw [abs_div, abs_one, abs_of_neg (by nlinarith : 1 + (p : ℝ) - (p : ℝ) ^ 2 < 0)]
          exact div_le_one_of_le₀ (by nlinarith) (by nlinarith)
        calc
          |1 / (1 + (q : ℝ) - (q : ℝ) ^ 2)| * ∏ p ∈ S2.erase q, |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)|
              ≤ |1 / (1 + (q : ℝ) - (q : ℝ) ^ 2)| * 1 :=
                mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
          _ < 1 := by linarith
      have habs : |P1 * P2| < 1 := by
        rw [abs_mul]
        calc
          |P1| * |P2| ≤ 1 * |P2| := mul_le_mul_of_nonneg_right hP1_le (abs_nonneg _)
          _ < 1 := by linarith
      exact (abs_lt.mp habs).2
    · -- S2 is empty, so every prime of u.natAbs divides m, hence S1 = u.natAbs.primeFactors
      rw [Finset.not_nonempty_iff_eq_empty] at hS2
      have hP2_eq : P2 = 1 := by simp [P2, hS2]
      by_cases hgt3 : ∃ q ∈ S1, 5 ≤ q
      · obtain ⟨q, hq, hq5⟩ := hgt3
        have hP1_lt : |P1| < 1 := by
          rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ hq]
          have hq5' : (5 : ℝ) ≤ q := by exact_mod_cast hq5
          have hq_lt : |1 / (2 - (q : ℝ))| < 1 := by
            rw [abs_div, abs_one, abs_of_neg (by linarith : 2 - (q : ℝ) < 0)]
            exact (div_lt_one (by linarith)).mpr (by linarith)
          have hrest : ∏ p ∈ S1.erase q, |1 / (2 - (p : ℝ))| ≤ 1 := by
            refine prod_abs_le_one (S1.erase q) _ (fun p hp => ?_)
            have hp' : p ∈ u.natAbs.primeFactors := by
              have hm := Finset.mem_of_mem_erase hp
              rw [Nat.mem_primeFactors] at hm ⊢
              exact ⟨hm.1, hm.2.1.trans (Nat.gcd_dvd_left _ _), hu_ne_zero⟩
            have h3p : (3 : ℝ) ≤ p := by exact_mod_cast hp_ge3 p hp'
            rw [abs_div, abs_one, abs_of_neg (by linarith : 2 - (p : ℝ) < 0)]
            exact div_le_one_of_le₀ (by linarith) (by linarith)
          calc
            |1 / (2 - (q : ℝ))| * ∏ p ∈ S1.erase q, |1 / (2 - (p : ℝ))|
                ≤ |1 / (2 - (q : ℝ))| * 1 := mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
            _ < 1 := by linarith
        rw [hP2_eq, mul_one]
        exact (abs_lt.mp hP1_lt).2
      · -- Every prime in S1 is 3, and S1 = u.natAbs.primeFactors is nonempty (u.natAbs ≥ 3)
        push Not at hgt3
        have hS1_eq : S1 = {3} := by
          ext p
          simp only [Finset.mem_singleton]
          constructor
          · intro hp
            have hlt5 : p < 5 := hgt3 p hp
            have hp' : p ∈ u.natAbs.primeFactors := by
              rw [Nat.mem_primeFactors] at hp ⊢
              exact ⟨hp.1, hp.2.1.trans (Nat.gcd_dvd_left _ _), hu_ne_zero⟩
            have h3p : 3 ≤ p := hp_ge3 p hp'
            have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
            interval_cases p <;> first | rfl | norm_num at hpr
          · rintro rfl
            obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : u.natAbs ≠ 1)
            have hq_mem : q ∈ u.natAbs.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, hu_ne_zero⟩
            have hq_m : q ∈ m.primeFactors := by
              by_contra hm
              have : q ∈ S2 := Finset.mem_sdiff.mpr ⟨hq_mem, hm⟩
              rw [hS2] at this
              exact Finset.notMem_empty q this
            have hq_S1 : q ∈ S1 := by
              rw [Nat.mem_primeFactors]
              refine ⟨hq_pr, Nat.dvd_gcd hq_dvd (Nat.dvd_of_mem_primeFactors hq_m), ?_⟩
              exact Nat.gcd_ne_zero_left hu_ne_zero
            have hq3 : 3 ≤ q := hp_ge3 q hq_mem
            have hq5 : q < 5 := hgt3 q hq_S1
            have : q = 3 := by interval_cases q <;> first | rfl | norm_num at hq_pr
            rwa [← this]
        have hP1_eq : P1 = -1 := by
          simp [P1, hS1_eq]
          norm_num
        rw [hP1_eq, hP2_eq]
        norm_num
  · norm_num

lemma artinDensity_pos {m : ℕ} {u : ℤ} (hodd : Odd m) (hu_sqf : Squarefree u)
    (hu_ne_one : u ≠ 1) : 0 < artinDensity m u :=
  mul_pos (mul_pos artinConst_pos (powerCorr_pos hodd)) (entangleCorr_pos hodd hu_sqf hu_ne_one)

/-! ## Canonical Power & Squarefree Decomposition for `a : ℤ` -/

/-- Decompose a natural `b` into squarefree part `d` and square `c^2`. -/
lemma nat_sqfree_decomp (b : ℕ) (hb : b ≠ 0) :
    let d := b.factorization.prod (fun p e : ℕ => p ^ (e % 2))
    Squarefree d ∧ ∃ c : ℕ, b = d * c ^ 2 := by
  intro d
  let c := b.factorization.prod (fun p e : ℕ => p ^ (e / 2))
  have hmul : d * c ^ 2 = b := by
    have hprod : d * c ^ 2 = b.factorization.prod (fun p e => p ^ e) := by
      dsimp only [d, c, Finsupp.prod]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    rw [hprod, Nat.prod_factorization_pow_eq_self hb]
  refine ⟨?_, c, hmul.symm⟩
  -- Squarefree d: each prime factor p appears with exponent e % 2 ≤ 1
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    rw [this, zero_mul] at hmul
    exact hb hmul.symm
  have hd_fact : d.factorization p ≤ 1 := by
    have hsupp : d = ∏ q ∈ b.factorization.support, q ^ (b.factorization q % 2) := rfl
    rw [hsupp, Nat.factorization_prod (fun q hq => pow_ne_zero _
      (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)).ne_zero)]
    have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ),
        (∑ q ∈ s, f q) p = ∑ q ∈ s, f q p := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha _ => simp [Finset.sum_insert ha]
    rw [hsum_apply]
    rw [Finset.sum_eq_single p]
    · by_cases hp' : p ∈ b.factorization.support
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
        omega
      · simp [Finsupp.notMem_support_iff.mp hp']
    · intro q hq hqp
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hq_pr.factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
    · intro hp'
      simp [Finsupp.notMem_support_iff.mp hp']
  have h2 : 2 ≤ d.factorization p := by
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hd_pos.ne').mpr
      (by simpa only [sq] using hsq) p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at h
    exact h
  omega

/-- Canonical maximal-power + squarefree decomposition for any non-square `a : ℤ`, `a ≠ -1`. -/
lemma int_canonical_decomp {a : ℤ} (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    1 < |a| ∧
    ∃ (b u c : ℤ) (m : ℕ),
      1 ≤ m ∧ Odd m ∧ a = b ^ m ∧
      (∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q) ∧
      Squarefree u ∧ u ≠ 1 ∧ a = u * c ^ 2 := by
  classical
  have ha_abs : 1 < |a| := by
    by_contra hle
    have hle' : |a| ≤ 1 := not_lt.mp hle
    rw [abs_le] at hle'
    have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl | rfl
    · exact hne rfl
    · exact hnsq ⟨0, by norm_num⟩
    · exact hnsq ⟨1, by norm_num⟩
  have ha_nat_gt : 1 < a.natAbs := by
    rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  -- Maximal m ≥ 1 such that ∃ b : ℤ, a = b ^ m (bounded above by a.natAbs since |b| ≥ 2 ⇒ 2^m ≤ |a|)
  have hbdd : ∀ m : ℕ, (∃ b : ℤ, a = b ^ m) → m ≤ a.natAbs := by
    rintro m ⟨b, rfl⟩
    by_cases hm : m = 0
    · omega
    have hb2 : 2 ≤ b.natAbs := by
      by_contra hlt
      have hb01 : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl | rfl
      · rcases Nat.even_or_odd m with hev | hodd
        · rw [hev.neg_one_pow] at ha_abs; norm_num at ha_abs
        · rw [hodd.neg_one_pow] at ha_abs; norm_num at ha_abs
      · rw [zero_pow hm] at ha_abs; norm_num at ha_abs
      · rw [one_pow] at ha_abs; norm_num at ha_abs
    have hpow : m < 2 ^ m := Nat.lt_two_pow_self
    have hle2 : 2 ^ m ≤ b.natAbs ^ m := Nat.pow_le_pow_left hb2 m
    rw [Int.natAbs_pow]
    omega
  let S : Finset ℕ := (Finset.Icc 1 a.natAbs).filter (fun m => ∃ b : ℤ, a = b ^ m)
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, a, (pow_one a).symm⟩
  let m := S.max' ⟨1, h1S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  obtain ⟨hmIcc, b, hab⟩ := Finset.mem_filter.mp hmS
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
  have hmodd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, hk⟩
    apply hnsq
    refine ⟨b ^ k, ?_⟩
    rw [hab, hk, ← two_mul, mul_comm, pow_mul, sq]
  have hb_nonpow : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q := by
    intro q hq _ v hbv
    have hqm : ∃ w : ℤ, a = w ^ (q * m) := ⟨v, by rw [hab, hbv, ← pow_mul]⟩
    have hqm_le : q * m ≤ a.natAbs := hbdd (q * m) hqm
    have hqm_in : q * m ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hq.pos (by omega), hqm_le⟩, hqm⟩
    have hle_max : q * m ≤ m := Finset.le_max' S (q * m) hqm_in
    have hq2 := hq.two_le
    nlinarith
  -- Squarefree decomposition of a
  obtain ⟨hd_sqf, c0, hc0⟩ := nat_sqfree_decomp a.natAbs (by omega)
  let d := a.natAbs.factorization.prod (fun p e : ℕ => p ^ (e % 2))
  change Squarefree d at hd_sqf
  change a.natAbs = d * c0 ^ 2 at hc0
  by_cases ha_pos : 0 ≤ a
  · refine ⟨ha_abs, b, (d : ℤ), (c0 : ℤ), m, hm1, hmodd, hab, hb_nonpow,
      Int.squarefree_natCast.mpr hd_sqf, ?_, ?_⟩
    · intro hd1
      have hd1' : d = 1 := Int.ofNat.inj hd1
      rw [hd1', one_mul] at hc0
      apply hnsq
      refine ⟨(c0 : ℤ), ?_⟩
      have : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha_pos).symm
      rw [this, hc0]; push_cast; ring
    · have : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha_pos).symm
      rw [this, hc0]; push_cast; ring
  · refine ⟨ha_abs, b, -(d : ℤ), (c0 : ℤ), m, hm1, hmodd, hab, hb_nonpow,
      (fun x hx => Int.squarefree_natCast.mpr hd_sqf x (dvd_neg.mp hx)), ?_, ?_⟩
    · omega
    · have : a = -(a.natAbs : ℤ) := by omega
      rw [this, hc0]; push_cast; ring

end ArtinHooleyArtinConstantNonpower

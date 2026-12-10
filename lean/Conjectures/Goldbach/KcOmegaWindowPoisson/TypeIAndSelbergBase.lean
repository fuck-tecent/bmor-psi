import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.KcOmegaTargetModmV2.DirichletPowGrh
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common

/-!
# Signed-Shift Character Decomposition and Non-Principal GRH Bounds

Generalizes the shift +2 character decomposition and non-principal GRH bounds to any
fixed nonzero integer shift `b : ℤ` (`b ≠ 0`) and unified `flat : Bool` multiplicative
weight `multWeight flat z_c u` (`z_c ^ Ω(u)` or `μ²(u) z_c ^ Ω(u)`).
-/

namespace KcOmegaWindowPoisson

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.DirichletPowGrh
open KcOmegaTargetModmV2.CharProgZ
open KcOmegaTargetModmV2.PrincipalRoughBounds
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-! ### 1. Basic Signed-Shift, Parity, and Prime-Pool Lemmas -/

/-- Parity predicate on `u = |n - b|` induced by odd `n`: odd when `b` is even, even when `b` is odd. -/
def parityOk (b : ℤ) (u : ℕ) : Prop :=
  if Even b then Odd u else Even u

lemma mem_P1_two_iff {z p : ℕ} :
    p ∈ P1 z 2 ↔ 1 ≤ p ∧ p ≤ z ∧ Nat.Prime p ∧ 2 < p := by
  simp only [P1, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hpr, hcop⟩
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl 2) (dvd_refl 2)
      omega
    exact ⟨h1, h2, hpr, by have := hpr.two_le; omega⟩
  · rintro ⟨h1, h2, hpr, hgt2⟩
    refine ⟨⟨h1, h2⟩, hpr, hpr.coprime_iff_not_dvd.mpr fun hd => ?_⟩
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega

lemma mem_P1_two_mul_iff {z h p : ℕ} :
    p ∈ P1 z (2 * h) ↔ 1 ≤ p ∧ p ≤ z ∧ Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ h := by
  simp only [P1, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hpr, hcop⟩
    have hcop2 : p.Coprime 2 := (Nat.coprime_mul_iff_right.mp hcop).1
    have hcoph : p.Coprime h := (Nat.coprime_mul_iff_right.mp hcop).2
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h21 : 2 ∣ 1 := hcop2 ▸ Nat.dvd_gcd (dvd_refl 2) (dvd_refl 2)
      omega
    exact ⟨h1, h2, hpr, by have := hpr.two_le; omega, hpr.coprime_iff_not_dvd.mp hcoph⟩
  · rintro ⟨h1, h2, hpr, hgt2, hnd⟩
    have hcop2 : p.Coprime 2 := hpr.coprime_iff_not_dvd.mpr fun hd => by
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      omega
    have hcoph : p.Coprime h := hpr.coprime_iff_not_dvd.mpr hnd
    exact ⟨⟨h1, h2⟩, hpr, hcop2.mul_right hcoph⟩

lemma P1_two_mul_subset_P1_two (z h : ℕ) : P1 z (2 * h) ⊆ P1 z 2 := by
  intro p hp
  rcases mem_P1_two_mul_iff.mp hp with ⟨h1, h2, hpr, hgt2, _⟩
  exact mem_P1_two_iff.mpr ⟨h1, h2, hpr, hgt2⟩

lemma coprime_two_iff_odd (n : ℕ) : n.Coprime 2 ↔ Odd n := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.odd_iff,
    Nat.dvd_iff_mod_eq_zero]
  omega

lemma odd_of_isRoughZ {z n : ℕ} (hz : 2 ≤ z) (hr : isRoughZ z n) : Odd n := by
  rw [Nat.odd_iff]
  by_contra hne
  have h2n : 2 ∣ n := by omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, by have := hr.1; omega⟩
  have hgt := hr.2 2 hmem
  omega

lemma coprime_of_isRoughZ {z h n : ℕ} (hh : 1 ≤ h) (hz : h ≤ z) (hr : isRoughZ z n) : n.Coprime h := by
  by_contra hnc
  obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hnc
  have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left n h)
  have hph : p ∣ h := dvd_trans hpg (Nat.gcd_dvd_right n h)
  have hple : p ≤ h := Nat.le_of_dvd (by omega) hph
  have hgt := hr.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpn, by have := hr.1; omega⟩)
  omega

lemma q07_h_eq_indicator {z h n : ℕ} (hz : max 2 h ≤ z) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    GoldbachVaughan.q07 z h n = if isRoughZ z n then 1 else 0 := by
  unfold GoldbachVaughan.q07 GoldbachTypeI.q2z
  by_cases hr : isRoughZ z n
  · have hcop : n.Coprime h := coprime_of_isRoughZ hh (le_trans (le_max_right 2 h) hz) hr
    rw [ite_eq_left hr.2, ite_eq_left hcop, ite_eq_left hr, mul_one]
  · have hnot : ¬ ∀ p ∈ n.primeFactors, z < p := fun h => hr ⟨hn, h⟩
    rw [ite_eq_right hnot, ite_eq_right hr, zero_mul]

lemma parityOk_iff_odd_shift {b : ℤ} {n : ℕ} (hn : Int.natAbs b ≤ n) :
    parityOk b (shiftNat b n) ↔ Odd n := by
  have hcast := shiftNat_cast_of_gt hn
  unfold parityOk
  by_cases hbe : Even b
  · rw [ite_eq_left hbe]
    rcases hbe with ⟨k, rfl⟩
    constructor
    · rintro ⟨t, ht⟩
      have heq : (n : ℤ) = 2 * ((t : ℤ) + k) + 1 := by omega
      have hmod : n % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hmod
    · rintro ⟨t, rfl⟩
      have hmod : shiftNat (k + k) (2 * t + 1) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hmod
  · rw [ite_eq_right hbe]
    rw [Int.not_even_iff_odd] at hbe
    rcases hbe with ⟨k, rfl⟩
    constructor
    · rintro ⟨t, ht⟩
      have hmod : n % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hmod
    · rintro ⟨t, rfl⟩
      have hmod : shiftNat (2 * k + 1) (2 * t + 1) % 2 = 0 := by omega
      exact Nat.even_iff.mpr hmod

lemma parityOk_and_coprime_iff {b : ℤ} (hb : b ≠ 0) (u : ℕ) :
    (parityOk b u ∧ u.Coprime (Int.natAbs b)) ↔ (u.Coprime (Int.natAbs b) ∧ Even (b * (u : ℤ))) := by
  have _ := hb
  unfold parityOk
  by_cases hbe : Even b
  · rw [ite_eq_left hbe]
    have h2h : 2 ∣ Int.natAbs b := by
      rcases hbe with ⟨k, rfl⟩
      have h1 : Int.natAbs (k + k) = 2 * Int.natAbs k := by omega
      exact ⟨Int.natAbs k, h1⟩
    constructor
    · rintro ⟨_, hcop⟩
      rcases hbe with ⟨k, rfl⟩
      exact ⟨hcop, ⟨k * (u : ℤ), by ring⟩⟩
    · rintro ⟨hcop, _⟩
      refine ⟨?_, hcop⟩
      rw [← coprime_two_iff_odd]
      exact Nat.Coprime.coprime_dvd_right h2h hcop
  · rw [ite_eq_right hbe]
    rw [Int.not_even_iff_odd] at hbe
    constructor
    · rintro ⟨hu, hcop⟩
      rcases hu with ⟨t, rfl⟩
      exact ⟨hcop, ⟨b * (t : ℤ), by push_cast; ring⟩⟩
    · rintro ⟨hcop, hev⟩
      refine ⟨?_, hcop⟩
      rcases hbe with ⟨k, rfl⟩
      rcases hev with ⟨t, ht⟩
      have hlin : 2 * (k * (u : ℤ)) + (u : ℤ) = 2 * t := by linarith
      have hmod : u % 2 = 0 := by omega
      exact Nat.even_iff.mpr hmod

lemma coprime_h_iff_avoid_odd_primeFactors {b : ℤ} (hb : b ≠ 0) {u : ℕ} (hp : parityOk b u) :
    u.Coprime (Int.natAbs b) ↔ ∀ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ¬ p ∣ u := by
  set h := Int.natAbs b
  have hh0 : h ≠ 0 := Int.natAbs_ne_zero.mpr hb
  constructor
  · intro hcop p hpm hpu
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpm).1
    have hph := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpm).1
    exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hph)
  · intro hav
    by_contra hnc
    obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hnc
    have hpu : p ∣ u := dvd_trans hpg (Nat.gcd_dvd_left u h)
    have hph : p ∣ h := dvd_trans hpg (Nat.gcd_dvd_right u h)
    by_cases hp2 : p = 2
    · subst hp2
      have hbe : Even b := by
        have h2b : 2 ∣ Int.natAbs b := hph
        have hmod : Int.natAbs b % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2b
        exact Int.even_iff.mpr (by omega)
      unfold parityOk at hp
      rw [ite_eq_left hbe] at hp
      have hodd := Nat.odd_iff.mp hp
      have hev := Nat.dvd_iff_mod_eq_zero.mp hpu
      omega
    · have hgt2 : 2 < p := by have := hpr.two_le; omega
      exact hav p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hph, hh0⟩, hgt2⟩) hpu

lemma isRoughZ_iff_odd_avoid_P1_and_bad {z h c : ℕ} (hz : max 8 h ≤ z) (hh : 1 ≤ h) (hc : 1 ≤ c) :
    isRoughZ z c ↔
      Odd c ∧ (∀ p ∈ P1 z (2 * h), ¬ p ∣ c) ∧
        (∀ p ∈ h.primeFactors.filter (fun p => 2 < p), ¬ p ∣ c) := by
  constructor
  · intro hr
    refine ⟨odd_of_isRoughZ (by omega) hr, fun p hp hpc => ?_, fun p hp hpc => ?_⟩
    · rcases mem_P1_two_mul_iff.mp hp with ⟨_, hpz, hpr, _, _⟩
      have hgt := hr.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpc, by omega⟩)
      omega
    · have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hph := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hple : p ≤ h := Nat.le_of_dvd (by omega) hph
      have hgt := hr.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpc, by omega⟩)
      omega
  · rintro ⟨hodd, hav1, hav2⟩
    refine ⟨hc, fun p hp => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpc := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have := Nat.odd_iff.mp hodd
      omega
    have hp_gt2 : 2 < p := by have := hpr.two_le; omega
    by_contra hle
    push Not at hle
    by_cases hph : p ∣ h
    · exact hav2 p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hph, by omega⟩, hp_gt2⟩) hpc
    · exact hav1 p (mem_P1_two_mul_iff.mpr ⟨hpr.one_le, hle, hpr, hp_gt2, hph⟩) hpc

lemma q02_subset_P1_two_mul {x h j : ℕ} (hx : 16 ≤ x) (hL : 100 ≤ Real.log (x : ℝ))
    (hj : j < GoldbachTypeI.q6j x) :
    GoldbachTypeI.q02 x h j ⊆ P1 (GoldbachTypeI.q1n x) (2 * h) := by
  intro p hp
  have hpr : Nat.Prime p := GoldbachTypeI.q1z hp
  have hcop_h : p.Coprime h := GoldbachTypeI.q5k hp
  have hnd_h : ¬ p ∣ h := hpr.coprime_iff_not_dvd.mp hcop_h
  have hlez : p ≤ GoldbachTypeI.q1n x := GoldbachTypeI.q9q hx hj hp
  have hp_gt2 : 2 < p := by
    have hlo : ⌊Real.exp (GoldbachTypeI.q12 x j)⌋₊ < p := by
      unfold GoldbachTypeI.q02 at hp
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hq12_ge1 : (1 : ℝ) ≤ GoldbachTypeI.q12 x j := by
      unfold GoldbachTypeI.q12
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hL10 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 10 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (GoldbachTypeI.q12 x j) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h1.trans (Real.exp_le_exp.mpr hq12_ge1)
    have hfl_ge2 : 2 ≤ ⌊Real.exp (GoldbachTypeI.q12 x j)⌋₊ := Nat.le_floor (by push_cast; exact hexp_ge2)
    omega
  exact mem_P1_two_mul_iff.mpr ⟨hpr.one_le, hlez, hpr, hp_gt2, hnd_h⟩

def avoidPools (x : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.range (GoldbachTypeI.q6j x)).filter (fun j => j ∉ J ∧ ∃ i ∈ J, j < i)

lemma avoidPools_subset (x : ℕ) (J : Finset ℕ) :
    avoidPools x J ⊆ Finset.range (GoldbachTypeI.q6j x) :=
  Finset.filter_subset _ _

private lemma qdd_iff_hit_avoid {x h k : ℕ} {J : Finset ℕ}
    (hJsub : J ⊆ Finset.range (GoldbachTypeI.q6j x)) (hJcard : J.card = 3 * k) (u : ℕ) :
    GoldbachTypeI.qdd x h k J u ↔
      (∀ j ∈ J, ∃ p ∈ GoldbachTypeI.q02 x h j, p ∣ u) ∧
      (∀ j ∈ avoidPools x J, ∀ p ∈ GoldbachTypeI.q02 x h j, ¬ p ∣ u) := by
  have hmem_q9h : ∀ j, j ∈ GoldbachTypeI.q9h x h u ↔
      j ∈ Finset.range (GoldbachTypeI.q6j x) ∧ ∃ p ∈ GoldbachTypeI.q02 x h j, p ∣ u := by
    intro j
    unfold GoldbachTypeI.q9h GoldbachTypeI.q3m
    simp only [Finset.mem_filter, Finset.card_pos]
    constructor
    · rintro ⟨hj, ⟨p, hp⟩⟩
      exact ⟨hj, p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    · rintro ⟨hj, p, hp, hpu⟩
      exact ⟨hj, ⟨p, Finset.mem_filter.mpr ⟨hp, hpu⟩⟩⟩
  constructor
  · rintro ⟨hsub, _, hmin⟩
    refine ⟨fun j hj => ((hmem_q9h j).mp (hsub hj)).2, fun j hj p hp hpu => ?_⟩
    rcases Finset.mem_filter.mp hj with ⟨hjR, hjnJ, i, hiJ, hji⟩
    have hj_in : j ∈ GoldbachTypeI.q9h x h u := (hmem_q9h j).mpr ⟨hjR, p, hp, hpu⟩
    have hlt := hmin j hj_in hjnJ i hiJ
    omega
  · rintro ⟨hhit, hav⟩
    refine ⟨fun j hj => (hmem_q9h j).mpr ⟨hJsub hj, hhit j hj⟩, hJcard, fun j hj hjnJ i hiJ => ?_⟩
    rcases (hmem_q9h j).mp hj with ⟨hjR, p, hp, hpu⟩
    by_contra hge
    have hne : j ≠ i := fun heq => hjnJ (heq ▸ hiJ)
    have hji : j < i := by omega
    exact hav j (Finset.mem_filter.mpr ⟨hjR, hjnJ, i, hiJ, hji⟩) p hp hpu

lemma F_J_eq_pool_indicator {flat : Bool} {x h k : ℕ} {J : Finset ℕ}
    (hJsub : J ⊆ Finset.range (GoldbachTypeI.q6j x)) (hJcard : J.card = 3 * k) (z_c : ℂ) (u : ℕ) :
    F_J flat x h k J z_c u =
      if (∀ j ∈ J, ∃ p ∈ GoldbachTypeI.q02 x h j, p ∣ u) ∧
         (∀ j ∈ avoidPools x J, ∀ p ∈ GoldbachTypeI.q02 x h j, ¬ p ∣ u)
      then multWeight flat z_c u else 0 := by
  unfold F_J GoldbachTypeI.q1f
  have hiff := qdd_iff_hit_avoid (h := h) hJsub hJcard u
  by_cases hq : GoldbachTypeI.qdd x h k J u
  · rw [ite_eq_left hq, ite_eq_left (hiff.mp hq), Complex.ofReal_one, mul_one]
  · rw [ite_eq_right hq, ite_eq_right (mt hiff.mpr hq), Complex.ofReal_zero, mul_zero]

lemma card_powerset_le_bound {α : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) :
    ((U.powersetCard m).card : ℝ) ≤ (U.card : ℝ) ^ m ∧
    ((U.powerset.filter (fun t => t.card ≤ m)).card : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * ((U.card + 1 : ℕ) : ℝ) ^ m := by
  constructor
  · rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_pow U.card m
  · have hsub : U.powerset.filter (fun t => t.card ≤ m) ⊆
        (Finset.range (m + 1)).biUnion (fun r => U.powersetCard r) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htU, htc⟩
      exact Finset.mem_biUnion.mpr ⟨t.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp htU, rfl⟩⟩
    have hcard : (U.powerset.filter (fun t => t.card ≤ m)).card ≤
        ∑ r ∈ Finset.range (m + 1), (U.powersetCard r).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hnat : (U.powerset.filter (fun t => t.card ≤ m)).card ≤ (m + 1) * (U.card + 1) ^ m := by
      calc _ ≤ ∑ r ∈ Finset.range (m + 1), (U.card + 1) ^ m := hcard.trans (Finset.sum_le_sum fun r hr => by
            rw [Finset.card_powersetCard]
            calc U.card.choose r ≤ U.card ^ r := Nat.choose_le_pow U.card r
              _ ≤ (U.card + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ _) r
              _ ≤ (U.card + 1) ^ m := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
        _ = (m + 1) * (U.card + 1) ^ m := by simp
    exact_mod_cast hnat

lemma pow_div_factorial_le_inv_pow_mul_exp {S t : ℝ} (hS : 0 ≤ S) (ht : 0 < t) (m : ℕ) :
    S ^ m / (Nat.factorial m : ℝ) ≤ t⁻¹ ^ m * Real.exp (t * S) := by
  have h1 : (t * S) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (t * S) :=
    Real.pow_div_factorial_le_exp (t * S) (mul_nonneg ht.le hS) m
  have hrew : S ^ m / (Nat.factorial m : ℝ) = t⁻¹ ^ m * ((t * S) ^ m / (Nat.factorial m : ℝ)) := by
    rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.mpr ht.le) m)

lemma prod_one_add_le_exp_sum {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ s, 0 ≤ f p) :
    ∏ p ∈ s, (1 + f p) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a u)
    have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
    have h2 : ∏ p ∈ u, (1 + f p) ≤ ∏ p ∈ u, Real.exp (f p) :=
      ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hnn : 0 ≤ ∏ p ∈ u, (1 + f p) :=
      Finset.prod_nonneg fun p hp => by linarith [hf p (Finset.mem_insert_of_mem hp)]
    exact mul_le_mul h1 h2 hnn (Real.exp_nonneg _)

lemma card_Ioc_dvd_le {d A B : ℕ} (hd : 1 ≤ d) (hAB : A ≤ B) :
    ((Finset.Ioc A B).filter (fun u => d ∣ u)).card ≤ (B - A) / d + 1 := by
  have hcard_eq : ((Finset.Ioc A B).filter (fun u => d ∣ u)).card = (Finset.Ioc (A / d) (B / d)).card := by
    refine Finset.card_bij (fun u _ => u / d) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hdu⟩
      rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
      have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdu
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right huB⟩
      by_contra hle
      push Not at hle
      have h1 : d * (u / d) ≤ d * (A / d) := Nat.mul_le_mul_left d hle
      have h2 : d * (A / d) ≤ A := Nat.mul_div_le A d
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
      have hA_lt : A < d * k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hAk
        rw [mul_comm] at this
        exact this
      have hB_le : d * k ≤ B := (Nat.mul_le_mul_left d hkB).trans (Nat.mul_div_le B d)
      exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
  rw [hcard_eq, Nat.card_Ioc]
  have h1 : B / d ≤ (B - A) / d + A / d + 1 := by
    have hB : B = (B - A) + A := (Nat.sub_add_cancel hAB).symm
    have hlt1 : B - A < ((B - A) / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := B - A) (by omega : 0 < d)
      linarith
    have hlt2 : A < (A / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := A) (by omega : 0 < d)
      linarith
    have hsum : B < ((B - A) / d + A / d + 2) * d := by nlinarith
    have hdiv := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsum)
    omega
  exact Nat.sub_le_of_le_add (by omega)

private lemma isUnit_neg_zmod_of_coprime {Q : ℕ} {b : ℤ} (hQb : Q.Coprime (Int.natAbs b)) :
    IsUnit ((-b : ℤ) : ZMod Q) := by
  have hu : IsUnit ((Int.natAbs b : ℕ) : ZMod Q) := (ZMod.isUnit_iff_coprime (Int.natAbs b) Q).mpr hQb.symm
  by_cases hb0 : 0 ≤ b
  · have hcast : ((-b : ℤ) : ZMod Q) = -((Int.natAbs b : ℕ) : ZMod Q) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb0, Int.cast_neg]
    rw [hcast]
    exact hu.neg
  · have hcast : ((-b : ℤ) : ZMod Q) = ((Int.natAbs b : ℕ) : ZMod Q) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega)]
    rw [hcast]
    exact hu

private lemma card_Ioc_modEq_neg_b_and_dvd_le {Q d A B : ℕ} {b : ℤ}
    (hQ : 1 ≤ Q) (hd : 1 ≤ d) (hQb : Q.Coprime (Int.natAbs b)) (hAB : A ≤ B) :
    ((Finset.Ioc A B).filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)).card ≤
      (B - A) / (Q * d) + 1 := by
  by_cases hdQ : d.Coprime Q
  · set M := Q * d
    have hMpos : 0 < M := Nat.mul_pos hQ hd
    set S := (Finset.Ioc A B).filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)
    by_cases hS : S.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hS
      rcases Finset.mem_filter.mp hu₀ with ⟨_, hu₀Q, hu₀d⟩
      have hsame_mod : ∀ u ∈ S, u % M = u₀ % M := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨_, huQ, hud⟩
        have hmodQ : u ≡ u₀ [MOD Q] := by
          have h1 : (u : ZMod Q) = (u₀ : ZMod Q) := huQ.symm.trans hu₀Q
          exact (ZMod.natCast_eq_natCast_iff u u₀ Q).mp h1
        have hmodd : u ≡ u₀ [MOD d] := by
          change u % d = u₀ % d
          rw [Nat.mod_eq_zero_of_dvd hud, Nat.mod_eq_zero_of_dvd hu₀d]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hdQ.symm).mp ⟨hmodQ, hmodd⟩
      have hcard_le : S.card ≤ (Finset.range ((B - A) / M + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u - A - 1) / M) ?_ ?_
        · intro u hu
          have huI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
          have hle : u - A - 1 ≤ B - A := by omega
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu₁).1
          have h2I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu₂).1
          have hm : u₁ % M = u₂ % M := (hsame_mod u₁ hu₁).trans (hsame_mod u₂ hu₂).symm
          have hdiff_lt : (u₁ - A - 1) < ((u₁ - A - 1) / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := u₁ - A - 1) hMpos; linarith
          have hdiff_ge : ((u₁ - A - 1) / M) * M ≤ u₁ - A - 1 := by
            rw [mul_comm]; exact Nat.mul_div_le _ _
          have hdiff2_lt : (u₂ - A - 1) < ((u₂ - A - 1) / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := u₂ - A - 1) hMpos; linarith
          have hdiff2_ge : ((u₂ - A - 1) / M) * M ≤ u₂ - A - 1 := by
            rw [mul_comm]; exact Nat.mul_div_le _ _
          dsimp only at heq
          rw [heq] at hdiff_lt hdiff_ge
          have hM_mul : ((u₂ - A - 1) / M + 1) * M = ((u₂ - A - 1) / M) * M + M := by ring
          rw [hM_mul] at hdiff_lt hdiff2_lt
          have hgap : (u₁ ≤ u₂ ∧ u₂ - u₁ < M) ∨ (u₂ ≤ u₁ ∧ u₁ - u₂ < M) := by omega
          rcases hgap with ⟨hle, hlt⟩ | ⟨hle, hlt⟩
          · have hdvd : M ∣ u₂ - u₁ := by
              have : (u₂ - u₁) % M = 0 := by
                have hsub : u₁ + (u₂ - u₁) = u₂ := Nat.add_sub_of_le hle
                have h2 : (u₁ % M + (u₂ - u₁) % M) % M = u₁ % M := by
                  rw [← Nat.add_mod, hsub, hm]
                have hlt1 : u₁ % M < M := Nat.mod_lt u₁ hMpos
                have hlt2 : (u₂ - u₁) % M < M := Nat.mod_lt (u₂ - u₁) hMpos
                by_cases hs : u₁ % M + (u₂ - u₁) % M < M
                · rw [Nat.mod_eq_of_lt hs] at h2; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
              exact Nat.dvd_of_mod_eq_zero this
            have h0 : u₂ - u₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
          · have hdvd : M ∣ u₁ - u₂ := by
              have : (u₁ - u₂) % M = 0 := by
                have hsub : u₂ + (u₁ - u₂) = u₁ := Nat.add_sub_of_le hle
                have h2 : (u₂ % M + (u₁ - u₂) % M) % M = u₂ % M := by
                  rw [← Nat.add_mod, hsub, hm]
                have hlt1 : u₂ % M < M := Nat.mod_lt u₂ hMpos
                have hlt2 : (u₁ - u₂) % M < M := Nat.mod_lt (u₁ - u₂) hMpos
                by_cases hs : u₂ % M + (u₁ - u₂) % M < M
                · rw [Nat.mod_eq_of_lt hs] at h2; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
              exact Nat.dvd_of_mod_eq_zero this
            have h0 : u₁ - u₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
      simpa only [Finset.card_range] using hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Nat.zero_le _
  · have hemp : (Finset.Ioc A B).filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q) ∧ d ∣ u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, huQ, hdu⟩
      have hg_ne1 : Nat.gcd d Q ≠ 1 := hdQ
      obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hg_ne1
      have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_left d Q)
      have hpQ : p ∣ Q := dvd_trans hpg (Nat.gcd_dvd_right d Q)
      have hpu : p ∣ u := dvd_trans hpd hdu
      have hQ_dvd : (Q : ℤ) ∣ (u : ℤ) + b := by
        have h0 : (((u : ℤ) + b : ℤ) : ZMod Q) = 0 := by
          rw [Int.cast_add, Int.cast_natCast, ← huQ, Int.cast_neg]; ring
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) + b) Q).mp h0
      have hp_dvd_sum : (p : ℤ) ∣ (u : ℤ) + b := dvd_trans (Int.ofNat_dvd.mpr hpQ) hQ_dvd
      have hp_dvd_u : (p : ℤ) ∣ (u : ℤ) := Int.ofNat_dvd.mpr hpu
      have hp_dvd_b : (p : ℤ) ∣ b := by
        have := dvd_sub hp_dvd_sum hp_dvd_u
        simpa using this
      have hp_dvd_abs : p ∣ Int.natAbs b := Int.ofNat_dvd_left.mp hp_dvd_b
      exact hpr.ne_one (Nat.dvd_one.mp (hQb ▸ Nat.dvd_gcd hpQ hp_dvd_abs))
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

lemma phiJ_indicator_expand_C (hit : ℕ → ℕ → Prop) (J Avoid : Finset ℕ) (u : ℕ) :
    (if (∀ j ∈ J, hit j u) ∧ (∀ j ∈ Avoid, ¬ hit j u) then (1 : ℂ) else 0) =
      ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card * (if ∀ j ∈ J' ∪ Avoid, ¬ hit j u then (1 : ℂ) else 0) := by
  by_cases hAv : ∀ j ∈ Avoid, ¬ hit j u
  · have hif : (if (∀ j ∈ J, hit j u) ∧ (∀ j ∈ Avoid, ¬ hit j u) then (1 : ℂ) else 0) =
        if ∀ j ∈ J, hit j u then (1 : ℂ) else 0 := by split_ifs <;> tauto
    rw [hif]
    have hprod : (if ∀ j ∈ J, hit j u then (1 : ℂ) else 0) =
        ∏ j ∈ J, ((1 : ℂ) + if ¬ hit j u then (-1 : ℂ) else 0) := by
      by_cases hJ : ∀ j ∈ J, hit j u
      · rw [ite_eq_left hJ]
        symm
        refine Finset.prod_eq_one fun j hj => by rw [ite_eq_right (not_not.mpr (hJ j hj)), add_zero]
      · rw [ite_eq_right hJ]
        push Not at hJ
        obtain ⟨j₀, hj₀, hnh⟩ := hJ
        symm
        exact Finset.prod_eq_zero hj₀ (by rw [ite_eq_left hnh]; norm_num)
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases hJ' : ∀ j ∈ J', ¬ hit j u
    · have hu' : ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun j hj =>
        (Finset.mem_union.mp hj).elim (hJ' j) (hAv j)
      rw [ite_eq_left hu', mul_one]
      calc ∏ j ∈ J', (if ¬ hit j u then (-1 : ℂ) else 0)
          = ∏ _j ∈ J', (-1 : ℂ) := Finset.prod_congr rfl fun j hj => ite_eq_left (hJ' j hj)
        _ = (-1 : ℂ) ^ J'.card := Finset.prod_const _
    · have nhu' : ¬ ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun h => hJ' fun j hj => h j (Finset.mem_union_left _ hj)
      rw [ite_eq_right nhu', mul_zero]
      push Not at hJ'
      obtain ⟨j₀, hj₀, hh⟩ := hJ'
      exact Finset.prod_eq_zero hj₀ (ite_eq_right (not_not.mpr hh))
  · rw [ite_eq_right (fun h => hAv h.2)]
    symm
    refine Finset.sum_eq_zero fun J' _ => ?_
    have nhu' : ¬ ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun h => hAv fun j hj => h j (Finset.mem_union_right _ hj)
    rw [ite_eq_right nhu', mul_zero]

/-! ### 2. Non-Principal GRH Character Bounds for `multWeight flat` -/

private lemma indicator_squarefree_eq_sum_moebius {X u : ℕ} (hu1 : 1 ≤ u) (huX : u ≤ X) :
    (if Squarefree u then (1 : ℂ) else 0) =
      ∑ a ∈ Finset.Icc 1 (Nat.sqrt X), if a ^ 2 ∣ u then (μ a : ℂ) else 0 := by
  obtain ⟨s, f, hfs, hsf⟩ := exists_sq_mul_squarefree u
  have hu0 : u ≠ 0 := by omega
  have hs0 : s ≠ 0 := by intro h0; subst h0; simp at hfs; omega
  have hf0 : f ≠ 0 := by intro h0; subst h0; simp at hfs; omega
  have hs_le : s ≤ Nat.sqrt X := by
    refine Nat.le_sqrt.mpr ?_
    calc s * s = s ^ 2 := (sq s).symm
      _ ≤ s ^ 2 * f := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hf0)
      _ = u := hfs
      _ ≤ X := huX
  have hdvd_iff : ∀ a : ℕ, 1 ≤ a → (a ^ 2 ∣ u ↔ a ∣ s) := by
    intro a ha1
    constructor
    · intro ha2u
      rw [← Nat.factorization_le_iff_dvd (by omega) hs0]
      intro p
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) hu0).mpr ha2u p
      rw [← hfs, Nat.factorization_mul (pow_ne_zero 2 hs0) hf0, Nat.factorization_pow,
        Nat.factorization_pow] at hle
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
      have hf_le1 : f.factorization p ≤ 1 := hsf.natFactorization_le_one p
      omega
    · rintro ⟨k, rfl⟩
      refine ⟨k ^ 2 * f, ?_⟩
      rw [← hfs]; ring
  have hfilt : (Finset.Icc 1 (Nat.sqrt X)).filter (fun a => a ^ 2 ∣ u) = s.divisors := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨ha1, _⟩, ha2u⟩
      exact ⟨(hdvd_iff a ha1).mp ha2u, hs0⟩
    · rintro ⟨has, _⟩
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos has (Nat.pos_of_ne_zero hs0)
      have hale : a ≤ Nat.sqrt X := (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) has).trans hs_le
      exact ⟨⟨ha1, hale⟩, (hdvd_iff a ha1).mpr has⟩
  rw [← Finset.sum_filter, hfilt]
  have hsumZ : (∑ a ∈ s.divisors, (μ a : ℤ)) = if s = 1 then 1 else 0 := by
    have hmul := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) s
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hmul
    have hrew : (∑ a ∈ s.divisors, μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (s / a)) = ∑ a ∈ s.divisors, μ a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have has := (Nat.mem_divisors.mp ha).1
      have hq_ne : s / a ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' has
        rw [h0, mul_zero] at this
        exact hs0 this.symm
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right hq_ne,
        Nat.cast_one, mul_one]
    rw [hrew] at hmul
    rw [hmul, ArithmeticFunction.one_apply]
  have hsumC : (∑ a ∈ s.divisors, (μ a : ℂ)) = if s = 1 then (1 : ℂ) else 0 := by
    have h1 : (∑ a ∈ s.divisors, (μ a : ℂ)) = ((∑ a ∈ s.divisors, (μ a : ℤ) : ℤ) : ℂ) := by
      push_cast; rfl
    rw [h1, hsumZ]
    split_ifs <;> simp
  rw [hsumC]
  have hs_iff : s = 1 ↔ Squarefree u := by
    constructor
    · intro h1; subst h1; simpa [← hfs] using hsf
    · intro hsu
      have hsq_dvd : s * s ∣ u := ⟨f, by rw [← hfs]; ring⟩
      exact Nat.isUnit_iff.mp (hsu s hsq_dvd)
  by_cases h1 : s = 1
  · rw [ite_eq_left (hs_iff.mp h1), ite_eq_left h1]
  · rw [ite_eq_right (mt hs_iff.mpr h1), ite_eq_right h1]

private lemma sum_Ioc_inv_sq_le {D M : ℕ} (hD : 1 ≤ D) :
    ∑ a ∈ Finset.Ioc D M, (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / (D : ℝ) := by
  induction M with
  | zero =>
    have hemp : Finset.Ioc D 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  | succ k ih =>
    by_cases hk : k < D
    · have hemp : Finset.Ioc D (k + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      positivity
    · have hkD : D ≤ k := by omega
      have hset : Finset.Ioc D (k + 1) = insert (k + 1) (Finset.Ioc D k) := by
        ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Ioc D k := by simp
      have hstep : ∀ n : ℕ, D ≤ n →
          ∑ a ∈ Finset.Ioc D n, (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / (D : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ihm =>
          by_cases hm : m < D
          · have hmeq : D = m + 1 := by omega
            subst hmeq
            rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, sub_self]
          · have hmD : D ≤ m := by omega
            have hsetm : Finset.Ioc D (m + 1) = insert (m + 1) (Finset.Ioc D m) := by
              ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hnotm : m + 1 ∉ Finset.Ioc D m := by simp
            rw [hsetm, Finset.sum_insert hnotm]
            have hih := ihm hmD
            have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hterm : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp [hmpos.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
              rw [hdiff]
              refine one_div_le_one_div_of_le (mul_pos hmpos hm1) ?_
              push_cast; nlinarith
            linarith
      have h1 := hstep (k + 1) (by omega)
      have hnn : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma sum_Icc_inv_seven_fourths_le (D : ℕ) :
    ∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ) ≤ 3 := by
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ) ≤ 3 - 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp; norm_num
      · have hm1 : 1 ≤ m := by omega
        have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hset, Finset.sum_insert hnot]
        have hih := ih hm1
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
        have hsq_m1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1pos.le
        have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
        have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1pos
        have hle_sqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
        have hpow_ge : ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ) := by
          have h32 : ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            conv_lhs => arg 1; rw [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]
            rw [← Real.rpow_add hm1pos]; norm_num
          rw [h32]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by norm_num)
        have hterm1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (7 / 4 : ℝ) ≤
            1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hm1pos hsm1_pos) hpow_ge
        have hterm2 : 1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
            2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          have hdiff : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
              2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) /
                (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
            field_simp [hsm_pos.ne', hsm1_pos.ne']
          rw [hdiff, div_le_div_iff₀ (mul_pos hm1pos hsm1_pos) (mul_pos hsm_pos hsm1_pos)]
          have hsub_sq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
            have h1 : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) =
                Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 := by ring
            rw [h1, hsq_m1, hsq_m]; push_cast; ring
          have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by linarith
          have hkey : Real.sqrt (m : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
              2 * ((m + 1 : ℕ) : ℝ) := by
            nlinarith [hsq_m, hsq_m1, hle_sqrt, hsm_pos, hsm1_pos]
          have hmul : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
              2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
            have hrhs : 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                  (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                  (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) =
                2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
              calc _ = 2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                    ((Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                      (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by ring
                _ = 2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) * 1 := by rw [hsub_sq]
                _ = _ := mul_one _
            rw [hrhs]
            calc Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                    (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))
                = (Real.sqrt (m : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) *
                    Real.sqrt ((m + 1 : ℕ) : ℝ) := by ring
              _ ≤ (2 * ((m + 1 : ℕ) : ℝ)) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hkey hsm1_pos.le
          have hcancel : 1 * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
              2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
            rw [one_mul]
            exact le_of_mul_le_mul_right hmul hsum_pos
          exact hcancel
        linarith
  by_cases hD : D = 0
  · subst hD; simp
  · have h1 := htele D (by omega)
    have hnn : (0 : ℝ) ≤ 2 / Real.sqrt (D : ℝ) := by positivity
    linarith

private lemma norm_sum_Ioc_dvd_mono_scaled_le {C_grh : ℝ} (hC : 0 < C_grh)
    (hGRH_Ioc : ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (A B : ℕ), A ≤ B → 2 ≤ B →
        ‖∑ n ∈ Finset.Ioc A B, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
          C_grh * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ))
    {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1)
    {X m A B : ℕ} (hX : 2 ≤ X) (hm : 1 ≤ m) (hAB : A ≤ B) (hBX : B ≤ X)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max) (hw_bd : ∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max)
    (hw_mono : MonotoneOn w (Finset.Ioc A B : Set ℕ)) :
    ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
      2 * C_grh * W_max * ((X : ℝ) / (m : ℝ)) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) + 2 * W_max := by
  have _ := hX
  have hbij : (∑ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
      (z_c ^ ArithmeticFunction.cardFactors m * χ (m : ZMod Q)) *
        ∑ k ∈ Finset.Ioc (A / m) (B / m),
          (w (m * k) : ℂ) * (z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u / m) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hmu⟩
      rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
      have hmul : m * (u / m) = u := Nat.mul_div_cancel' hmu
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right huB⟩
      by_contra hle
      push Not at hle
      have h1 : m * (u / m) ≤ m * (A / m) := Nat.mul_le_mul_left m hle
      have h2 : m * (A / m) ≤ A := Nat.mul_div_le A m
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
      have hA_lt : A < m * k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hAk
        rw [mul_comm] at this
        exact this
      have hB_le : m * k ≤ B := (Nat.mul_le_mul_left m hkB).trans (Nat.mul_div_le B m)
      exact ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, dvd_mul_right m k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hmu⟩
      have hmul : m * (u / m) = u := Nat.mul_div_cancel' hmu
      have hu_pos : 0 < u := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp huI).1
      have hk_ne : u / m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
      have hcf : ArithmeticFunction.cardFactors u =
          ArithmeticFunction.cardFactors m + ArithmeticFunction.cardFactors (u / m) := by
        conv_lhs => rw [← hmul]
        exact ArithmeticFunction.cardFactors_mul (by omega) hk_ne
      have hch : χ (u : ZMod Q) = χ (m : ZMod Q) * χ ((u / m : ℕ) : ZMod Q) := by
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, map_mul]
      rw [hmul, hcf, pow_add, hch]; ring
  rw [hbij, norm_mul]
  have hfac_le : ‖z_c ^ ArithmeticFunction.cardFactors m * χ (m : ZMod Q)‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have h1 : ‖z_c‖ ^ ArithmeticFunction.cardFactors m ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have h2 : ‖χ (m : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    nlinarith [norm_nonneg (χ (m : ZMod Q)), pow_nonneg (norm_nonneg z_c) (ArithmeticFunction.cardFactors m)]
  refine (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)).trans ?_
  rw [one_mul]
  let M_bd : ℝ := C_grh * ((X : ℝ) / (m : ℝ)) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) + 1
  have hM_nn : 0 ≤ M_bd := by dsimp only [M_bd]; positivity
  have hBm_div : ((B / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
    have h1 : (B / m) * m ≤ X := by
      calc (B / m) * m = m * (B / m) := mul_comm _ _
        _ ≤ B := Nat.mul_div_le B m
        _ ≤ X := hBX
    exact_mod_cast h1
  have hsub_bd : ∀ k, A / m ≤ k → k ≤ B / m →
      ‖∑ n ∈ Finset.Ioc (A / m) k, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖ ≤ M_bd := by
    intro k hk1 hk2
    by_cases hk_ge2 : 2 ≤ k
    · have h1 := hGRH_Ioc z_c hz Q χ hχ (A / m) k hk1 hk_ge2
      have hk_le : (k : ℝ) ≤ (X : ℝ) / (m : ℝ) := (by exact_mod_cast hk2 : (k : ℝ) ≤ ((B / m : ℕ) : ℝ)).trans hBm_div
      have hkX : (k : ℝ) ^ (7 / 8 : ℝ) ≤ ((X : ℝ) / (m : ℝ)) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le (by norm_num)
      calc _ ≤ C_grh * (k : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := h1
        _ ≤ C_grh * ((X : ℝ) / (m : ℝ)) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkX hC.le) (by positivity)
        _ ≤ M_bd := by dsimp only [M_bd]; linarith
    · have hk_le1 : k ≤ 1 := by omega
      have hcard : (Finset.Ioc (A / m) k).card ≤ 1 := by
        rw [Nat.card_Ioc]; exact (Nat.sub_le _ _).trans hk_le1
      calc ‖∑ n ∈ Finset.Ioc (A / m) k, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖
          ≤ ∑ n ∈ Finset.Ioc (A / m) k, ‖z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ioc (A / m) k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_pow]
            have h1 := pow_le_one₀ (norm_nonneg z_c) hz (n := ArithmeticFunction.cardFactors n)
            have h2 := DirichletCharacter.norm_le_one χ (n : ZMod Q)
            nlinarith [norm_nonneg (χ (n : ZMod Q))]
        _ = ((Finset.Ioc (A / m) k).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
        _ ≤ M_bd := by dsimp only [M_bd]; linarith [show 0 ≤ C_grh * ((X : ℝ) / (m : ℝ)) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) by positivity]
  have hmap_mem : ∀ k ∈ Finset.Ioc (A / m) (B / m), m * k ∈ Finset.Ioc A B := by
    intro k hk
    rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
    have hA_lt : A < m * k := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hAk; rw [mul_comm] at this; exact this
    have hB_le : m * k ≤ B := (Nat.mul_le_mul_left m hkB).trans (Nat.mul_div_le B m)
    exact Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩
  have habel := norm_sum_Ioc_mul_monotone_le (A := A / m) (B := B / m)
    (f := fun n => z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q))
    (w := fun k => w (m * k)) (W := W_max) (M := M_bd)
    (hM := hM_nn) (hW := hW) (hAB := Nat.div_le_div_right hAB)
    (fun k hk => (hw_bd (m * k) (hmap_mem k hk)).1)
    (fun k hk => (hw_bd (m * k) (hmap_mem k hk)).2)
    (fun n hn1 hn2 => hw_mono (hmap_mem n (Finset.mem_Ioc.mpr ⟨hn1, hn2.le⟩))
      (hmap_mem (n + 1) (Finset.mem_Ioc.mpr ⟨by omega, hn2⟩)) (Nat.mul_le_mul_left m (Nat.le_succ n)))
    hsub_bd
  calc _ ≤ 2 * W_max * M_bd := habel
    _ = 2 * C_grh * W_max * ((X : ℝ) / (m : ℝ)) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) + 2 * W_max := by
        dsimp only [M_bd]; ring

private lemma norm_sum_Ioc_dvd_multWeight_mono_le {C_grh : ℝ} (hC : 0 < C_grh)
    (hGRH_Ioc : ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (A B : ℕ), A ≤ B → 2 ≤ B →
        ‖∑ n ∈ Finset.Ioc A B, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
          C_grh * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ))
    (flat : Bool) {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1)
    {X m A B : ℕ} (hX : 2 ≤ X) (hm : 1 ≤ m) (hAB : A ≤ B) (hBX : B ≤ X)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max) (hw_bd : ∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max)
    (hw_mono : MonotoneOn w (Finset.Ioc A B : Set ℕ)) :
    ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
        (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q)‖ ≤
      (6 * C_grh + 6) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne Q))) (by norm_num)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX78_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hXQ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith
  cases flat
  · have hrew : ∀ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
        (w u : ℂ) * multWeight false z_c u * χ (u : ZMod Q) =
          (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) := fun _ _ => rfl
    rw [Finset.sum_congr rfl hrew]
    have h1 := norm_sum_Ioc_dvd_mono_scaled_le hC hGRH_Ioc hz hχ hX hm hAB hBX hW hw_bd hw_mono
    have hdiv_le : ((X : ℝ) / (m : ℝ)) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (div_le_self (Nat.cast_nonneg X) (by exact_mod_cast hm)) (by norm_num)
    have h2 : 2 * C_grh * W_max * ((X : ℝ) / (m : ℝ)) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) ≤
        2 * C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (by positivity)
    have h3 : 2 * W_max ≤ 2 * W_max * ((X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by nlinarith
    have hnn : 0 ≤ C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by positivity
    nlinarith
  · set Msq := Nat.sqrt X
    set D := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
    have hD1 : 1 ≤ D := Nat.le_floor (by push_cast; exact Real.one_le_rpow hX1 (by norm_num))
    have hD_le : (D : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
    have hD_ge : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (D : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 8 : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      linarith
    have hswap : (∑ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
          (w u : ℂ) * multWeight true z_c u * χ (u : ZMod Q)) =
        ∑ a ∈ Finset.Icc 1 Msq, (μ a : ℂ) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) := by
      have hpt : ∀ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
          (w u : ℂ) * multWeight true z_c u * χ (u : ZMod Q) =
          ∑ a ∈ Finset.Icc 1 Msq,
            if a ^ 2 ∣ u then
              (μ a : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))
            else 0 := by
        intro u hu
        have huI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
        have hu1 : 1 ≤ u := by omega
        have huX : u ≤ X := huI.2.trans hBX
        have hmw : multWeight true z_c u =
            (if Squarefree u then (1 : ℂ) else 0) * z_c ^ ArithmeticFunction.cardFactors u := by
          unfold multWeight; simp only [↓reduceIte]; split_ifs <;> simp
        rw [hmw, indicator_squarefree_eq_sum_moebius hu1 huX, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter, Nat.lcm_dvd_iff, and_assoc]
    rw [hswap]
    have hpart : (∑ a ∈ Finset.Icc 1 Msq, (μ a : ℂ) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
        (∑ a ∈ (Finset.Icc 1 Msq).filter (fun a => a ≤ D), (μ a : ℂ) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) +
        (∑ a ∈ (Finset.Icc 1 Msq).filter (fun a => ¬ a ≤ D), (μ a : ℂ) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hpart]
    have hhead : ‖∑ a ∈ (Finset.Icc 1 Msq).filter (fun a => a ≤ D), (μ a : ℂ) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
        (6 * C_grh + 2) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ a ∈ (Finset.Icc 1 Msq).filter (fun a => a ≤ D),
          ‖(μ a : ℂ) * ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
              (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
            2 * C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) *
              ((1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ)) + 2 * W_max := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        rw [norm_mul]
        have hmu1 : ‖(μ a : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
        refine (mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans ?_
        rw [one_mul]
        set g := Nat.lcm m (a ^ 2)
        have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (pow_ne_zero 2 (by omega)))
        have ha2_le_g : a ^ 2 ≤ g := Nat.le_of_dvd hg1 (Nat.dvd_lcm_right m (a ^ 2))
        have hsc := norm_sum_Ioc_dvd_mono_scaled_le hC hGRH_Ioc hz hχ hX hg1 hAB hBX hW hw_bd hw_mono
        have hdiv_le : ((X : ℝ) / (g : ℝ)) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) * ((1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ)) := by
          have h1 : (X : ℝ) / (g : ℝ) ≤ (X : ℝ) / ((a : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) (by exact_mod_cast ha2_le_g)
          calc ((X : ℝ) / (g : ℝ)) ^ (7 / 8 : ℝ)
              ≤ ((X : ℝ) / ((a : ℝ) ^ 2)) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
            _ = (X : ℝ) ^ (7 / 8 : ℝ) / ((a : ℝ) ^ 2) ^ (7 / 8 : ℝ) :=
                Real.div_rpow (Nat.cast_nonneg X) (by positivity) _
            _ = (X : ℝ) ^ (7 / 8 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ) := by
                congr 1
                rw [← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg a)]
                norm_num
            _ = (X : ℝ) ^ (7 / 8 : ℝ) * ((1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ)) := by ring
        have hmul_le : 2 * C_grh * W_max * ((X : ℝ) / (g : ℝ)) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) ≤
            2 * C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) *
              ((1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ)) := by
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ 2 * C_grh * W_max))
            (by positivity : 0 ≤ (Q : ℝ) ^ (1 / 1000 : ℝ))
          linarith only [h2, show 2 * C_grh * W_max * ((X : ℝ) ^ (7 / 8 : ℝ) * ((1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ))) *
              (Q : ℝ) ^ (1 / 1000 : ℝ) =
            2 * C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) *
              ((1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ)) by ring]
        linarith only [hsc, hmul_le]
      have hsubD : (Finset.Icc 1 Msq).filter (fun a => a ≤ D) ⊆ Finset.Icc 1 D := fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨haI, haD⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp haI).1, haD⟩
      calc _ ≤ ∑ a ∈ (Finset.Icc 1 Msq).filter (fun a => a ≤ D),
            (2 * C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) *
              ((1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ)) + 2 * W_max) := Finset.sum_le_sum hterm
        _ ≤ ∑ a ∈ Finset.Icc 1 D,
            (2 * C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) *
              ((1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ)) + 2 * W_max) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubD fun _ _ _ => by positivity
        _ = (2 * C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) *
              (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ) ^ (7 / 4 : ℝ)) + (D : ℝ) * (2 * W_max) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (2 * C_grh * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) * 3 +
              (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) * (2 * W_max) := by
            have hsum3 := sum_Icc_inv_seven_fourths_le D
            have hD_le_XQ : (D : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
              have h1 : (D : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
                hD_le.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
              nlinarith [show (0 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) by positivity]
            exact add_le_add (mul_le_mul_of_nonneg_left hsum3 (by positivity))
              (mul_le_mul_of_nonneg_right hD_le_XQ (by positivity))
        _ = _ := by ring
    have htail : ‖∑ a ∈ (Finset.Icc 1 Msq).filter (fun a => ¬ a ≤ D), (μ a : ℂ) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
        4 * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ a ∈ (Finset.Icc 1 Msq).filter (fun a => ¬ a ≤ D),
          ‖(μ a : ℂ) * ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
              (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
            W_max * ((X : ℝ) * ((1 : ℝ) / (a : ℝ) ^ 2) + 1) := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        rw [norm_mul]
        have hmu1 : ‖(μ a : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
        refine (mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans ?_
        rw [one_mul]
        have hinner : ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
              (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
            W_max * (((Finset.Ioc A B).filter (fun u => a ^ 2 ∣ u)).card : ℝ) := by
          calc _ ≤ ∑ u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u),
                ‖(w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ := norm_sum_le _ _
            _ ≤ ∑ _u ∈ (Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u), W_max := by
                refine Finset.sum_le_sum fun u hu => ?_
                have hwu := hw_bd u (Finset.mem_filter.mp hu).1
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwu.1, norm_pow]
                have h1 := pow_le_one₀ (norm_nonneg z_c) hz (n := ArithmeticFunction.cardFactors u)
                have h2 := DirichletCharacter.norm_le_one χ (u : ZMod Q)
                have h12 : ‖z_c‖ ^ ArithmeticFunction.cardFactors u * ‖χ (u : ZMod Q)‖ ≤ 1 := by
                  nlinarith [norm_nonneg (χ (u : ZMod Q)), pow_nonneg (norm_nonneg z_c) (ArithmeticFunction.cardFactors u)]
                calc w u * ‖z_c‖ ^ ArithmeticFunction.cardFactors u * ‖χ (u : ZMod Q)‖
                    = w u * (‖z_c‖ ^ ArithmeticFunction.cardFactors u * ‖χ (u : ZMod Q)‖) := by ring
                  _ ≤ W_max * 1 := mul_le_mul hwu.2 h12 (by positivity) hW
                  _ = W_max := mul_one W_max
            _ = (((Finset.Ioc A B).filter (fun u => Nat.lcm m (a ^ 2) ∣ u)).card : ℝ) * W_max := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((Finset.Ioc A B).filter (fun u => a ^ 2 ∣ u)).card : ℝ) * W_max := by
                refine mul_le_mul_of_nonneg_right ?_ hW
                exact_mod_cast Finset.card_le_card fun u hu => by
                  rcases Finset.mem_filter.mp hu with ⟨huI, hgu⟩
                  exact Finset.mem_filter.mpr ⟨huI, dvd_trans (Nat.dvd_lcm_right m (a ^ 2)) hgu⟩
            _ = _ := mul_comm _ _
        refine hinner.trans (mul_le_mul_of_nonneg_left ?_ hW)
        have hcnt : (((Finset.Ioc A B).filter (fun u => a ^ 2 ∣ u)).card : ℝ) ≤
            (((B - A) / a ^ 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast card_Ioc_dvd_le (Nat.one_le_pow 2 a (by omega)) hAB
        have hdiv : (((B - A) / a ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) * ((1 : ℝ) / (a : ℝ) ^ 2) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          have h1 : ((B - A) / a ^ 2) * a ^ 2 ≤ X := by
            calc ((B - A) / a ^ 2) * a ^ 2 = a ^ 2 * ((B - A) / a ^ 2) := mul_comm _ _
              _ ≤ B - A := Nat.mul_div_le (B - A) (a ^ 2)
              _ ≤ B := Nat.sub_le B A
              _ ≤ X := hBX
          exact_mod_cast h1
        linarith
      have hsub_tail : (Finset.Icc 1 Msq).filter (fun a => ¬ a ≤ D) ⊆ Finset.Ioc D Msq := fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨haI, haD⟩
        exact Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp haI).2⟩
      have hMsq_le : (Msq : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
        have h1 : (Msq : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg Msq) (Nat.cast_nonneg X), sq]
          exact_mod_cast Nat.sqrt_le X
        have h2 : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        exact h1.trans h2
      have hX_div_D : (X : ℝ) * (1 / (D : ℝ)) ≤ 2 * (X : ℝ) ^ (7 / 8 : ℝ) := by
        rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hD1)]
        calc (X : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_add (by linarith)]; norm_num
          _ = 2 * (X : ℝ) ^ (7 / 8 : ℝ) * ((X : ℝ) ^ (1 / 8 : ℝ) / 2) := by ring
          _ ≤ 2 * (X : ℝ) ^ (7 / 8 : ℝ) * (D : ℝ) :=
              mul_le_mul_of_nonneg_left hD_ge (by positivity)
      calc _ ≤ ∑ a ∈ (Finset.Icc 1 Msq).filter (fun a => ¬ a ≤ D), W_max * ((X : ℝ) * ((1 : ℝ) / (a : ℝ) ^ 2) + 1) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ a ∈ Finset.Ioc D Msq, W_max * ((X : ℝ) * ((1 : ℝ) / (a : ℝ) ^ 2) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_tail fun _ _ _ => by positivity
        _ = W_max * ((X : ℝ) * (∑ a ∈ Finset.Ioc D Msq, (1 : ℝ) / (a : ℝ) ^ 2) + ((Finset.Ioc D Msq).card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ W_max * ((X : ℝ) * (1 / (D : ℝ)) + (Msq : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hW
            · exact mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hD1) (Nat.cast_nonneg X)
            · rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le Msq D
        _ ≤ W_max * (4 * (X : ℝ) ^ (7 / 8 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hW
            linarith [hX_div_D, hMsq_le, show (0 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) by positivity]
        _ ≤ 4 * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
            have hnn : 0 ≤ 4 * W_max * (X : ℝ) ^ (7 / 8 : ℝ) := by positivity
            nlinarith
    exact (norm_add_le _ _).trans (by linarith [hhead, htail])

private lemma norm_sum_Ioc_parity_dvd_multWeight_mono_le {C_grh : ℝ} (hC : 0 < C_grh)
    (hGRH_Ioc : ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (A B : ℕ), A ≤ B → 2 ≤ B →
        ‖∑ n ∈ Finset.Ioc A B, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
          C_grh * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ))
    (b : ℤ) (flat : Bool) {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1)
    {X r A B : ℕ} (hX : 2 ≤ X) (hr : 1 ≤ r) (hrodd : Odd r) (hAB : A ≤ B) (hBX : B ≤ X)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max) (hw_bd : ∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max)
    (hw_mono : MonotoneOn w (Finset.Ioc A B : Set ℕ)) :
    ‖∑ u ∈ ((Finset.Ioc A B).filter (parityOk b)).filter (fun u => r ∣ u),
        (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q)‖ ≤
      (12 * C_grh + 12) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  have hr2 : (2 : ℕ).Coprime r := ((coprime_two_iff_odd r).mpr hrodd).symm
  by_cases hbe : Even b
  · have hpar : ((Finset.Ioc A B).filter (parityOk b)).filter (fun u => r ∣ u) =
        ((Finset.Ioc A B).filter Odd).filter (fun u => r ∣ u) := by
      ext u; simp only [Finset.mem_filter, parityOk, ite_eq_left hbe]
    rw [hpar]
    have hsplit : (∑ u ∈ ((Finset.Ioc A B).filter Odd).filter (fun u => r ∣ u),
          (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q)) =
        (∑ u ∈ (Finset.Ioc A B).filter (fun u => r ∣ u),
          (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q)) -
        (∑ u ∈ (Finset.Ioc A B).filter (fun u => (2 * r) ∣ u),
          (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not ((Finset.Ioc A B).filter (fun u => r ∣ u))
        (fun u => Odd u)
        (fun u => (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q))).symm
      have hf1 : ((Finset.Ioc A B).filter (fun u => r ∣ u)).filter Odd =
          ((Finset.Ioc A B).filter Odd).filter (fun u => r ∣ u) := by
        ext u; simp only [Finset.mem_filter]; tauto
      have hf2 : ((Finset.Ioc A B).filter (fun u => r ∣ u)).filter (fun u => ¬ Odd u) =
          (Finset.Ioc A B).filter (fun u => (2 * r) ∣ u) := by
        ext u
        simp only [Finset.mem_filter, Nat.not_odd_iff_even, even_iff_two_dvd]
        constructor
        · rintro ⟨⟨huI, hru⟩, h2u⟩
          exact ⟨huI, hr2.mul_dvd_of_dvd_of_dvd h2u hru⟩
        · rintro ⟨huI, h2ru⟩
          exact ⟨⟨huI, dvd_trans (dvd_mul_left r 2) h2ru⟩, dvd_trans (dvd_mul_right 2 r) h2ru⟩
      rw [hf1, hf2] at hpart
      linear_combination -hpart
    rw [hsplit]
    have h1 := norm_sum_Ioc_dvd_multWeight_mono_le hC hGRH_Ioc flat hz hχ hX hr hAB hBX hW hw_bd hw_mono
    have h2 := norm_sum_Ioc_dvd_multWeight_mono_le hC hGRH_Ioc flat hz hχ hX (by omega : 1 ≤ 2 * r) hAB hBX hW hw_bd hw_mono
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  · have hpar : ((Finset.Ioc A B).filter (parityOk b)).filter (fun u => r ∣ u) =
        (Finset.Ioc A B).filter (fun u => (2 * r) ∣ u) := by
      ext u
      simp only [Finset.mem_filter, parityOk, ite_eq_right hbe]
      simp only [even_iff_two_dvd]
      constructor
      · rintro ⟨⟨huI, h2u⟩, hru⟩
        exact ⟨huI, hr2.mul_dvd_of_dvd_of_dvd h2u hru⟩
      · rintro ⟨huI, h2ru⟩
        exact ⟨⟨huI, dvd_trans (dvd_mul_right 2 r) h2ru⟩, dvd_trans (dvd_mul_left r 2) h2ru⟩
    rw [hpar]
    have h1 := norm_sum_Ioc_dvd_multWeight_mono_le hC hGRH_Ioc flat hz hχ hX (by omega : 1 ≤ 2 * r) hAB hBX hW hw_bd hw_mono
    have hnn : 0 ≤ (6 * C_grh + 6) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by positivity
    linarith only [h1, hnn]

lemma indicator_modEq_neg_b_decomp {Q : ℕ} [NeZero Q] {b : ℤ}
    (hQb : Q.Coprime (Int.natAbs b)) (u : ℕ) :
    (if ((-b : ℤ) : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) =
      ((Q.totient : ℂ)⁻¹ * (if u.Coprime Q then (1 : ℂ) else 0)) +
      (Q.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
          χ (((-b : ℤ) : ZMod Q)⁻¹) * χ (u : ZMod Q) := by
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hphi_ne : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hQpos).ne'
  have hbunit : IsUnit ((-b : ℤ) : ZMod Q) := isUnit_neg_zmod_of_coprime hQb
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hbunit (u : ZMod Q)
  have h1 : (if ((-b : ℤ) : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) =
      (Q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, χ (((-b : ℤ) : ZMod Q)⁻¹) * χ (u : ZMod Q) := by
    rw [horth]
    split_ifs
    · exact (inv_mul_cancel₀ hphi_ne).symm
    · rw [mul_zero]
  rw [h1]
  have hsplit : (∑ χ : DirichletCharacter ℂ Q, χ (((-b : ℤ) : ZMod Q)⁻¹) * χ (u : ZMod Q)) =
      ((1 : DirichletCharacter ℂ Q) (((-b : ℤ) : ZMod Q)⁻¹) * (1 : DirichletCharacter ℂ Q) (u : ZMod Q)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
        χ (((-b : ℤ) : ZMod Q)⁻¹) * χ (u : ZMod Q) := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ Q))
      (fun χ => χ (((-b : ℤ) : ZMod Q)⁻¹) * χ (u : ZMod Q)) (Finset.mem_univ (1 : DirichletCharacter ℂ Q))
    rw [← hs]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext χ; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
  rw [hsplit, mul_add]
  congr 2
  have hbinv_unit : IsUnit (((-b : ℤ) : ZMod Q)⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨((-b : ℤ) : ZMod Q),
      (ZMod.inv_mul_eq_one_of_isUnit hbunit ((-b : ℤ) : ZMod Q)).mpr rfl⟩
  have h1b : (1 : DirichletCharacter ℂ Q) (((-b : ℤ) : ZMod Q)⁻¹) = 1 := MulChar.one_apply hbinv_unit
  rw [h1b, one_mul]
  by_cases hu : u.Coprime Q
  · rw [ite_eq_left hu]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime u Q).mpr hu)
  · rw [ite_eq_right hu]
    exact MulChar.map_nonunit (1 : DirichletCharacter ℂ Q) (by rwa [ZMod.isUnit_iff_coprime])

lemma nonprincipal_avg_avoid_primes_signed_bound (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℤ) (flat : Bool) (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (X Q : ℕ) [NeZero Q], Q.Coprime (Int.natAbs b) → 2 ≤ X →
      ∀ (A B : ℕ), A ≤ B → B ≤ X →
      ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ 2 < p) →
      ∀ (R : ℕ),
      ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max) →
        MonotoneOn w (Finset.Ioc A B : Set ℕ) →
        ‖(Q.totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
              χ (((-b : ℤ) : ZMod Q)⁻¹) *
                ∑ u ∈ (Finset.Ioc A B).filter (fun u => parityOk b u ∧ ∀ p ∈ P, ¬ p ∣ u),
                  (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q)‖ ≤
          2 * W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
            ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
            ((P.powersetCard (2 * R)).card : ℝ)) +
          C * ((P.powerset.filter (fun s => s.card ≤ 2 * R)).card : ℝ) *
            W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C_grh, hCgrh, hGRH_Ioc⟩ := norm_sum_Ioc_cpow_cardFactors_mul_char_le hGRH
  refine ⟨12 * C_grh + 12, by positivity, fun b flat z_c hz X Q _ hQb hX A B hAB hBX P hP R w W_max hW hw_bd hw_mono => ?_⟩
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hphi_pos : 0 < Q.totient := Nat.totient_pos.mpr hQpos
  have hphi_posR : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr hphi_pos
  have hphi_ge1 : (1 : ℝ) ≤ (Q.totient : ℝ) := by exact_mod_cast hphi_pos
  have hphi_le_Q : (Q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  set S_bonf := P.powerset.filter (fun s => s.card ≤ 2 * R)
  set U_base := (Finset.Ioc A B).filter (parityOk b)
  set X_np := Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1)
  let B_ind : ℕ → ℝ := fun u => ∑ s ∈ S_bonf, if (∏ p ∈ s, p) ∣ u then (-1 : ℝ) ^ s.card else 0
  let Err_ind : ℕ → ℝ := fun u => (if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - B_ind u
  let M_part : ℂ := (Q.totient : ℂ)⁻¹ *
      ∑ χ ∈ X_np, χ (((-b : ℤ) : ZMod Q)⁻¹) *
        ∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q))
  let E_part : ℂ := (Q.totient : ℂ)⁻¹ *
      ∑ χ ∈ X_np, χ (((-b : ℤ) : ZMod Q)⁻¹) *
        ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q))
  have hsplit : (Q.totient : ℂ)⁻¹ *
        ∑ χ ∈ X_np, χ (((-b : ℤ) : ZMod Q)⁻¹) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => parityOk b u ∧ ∀ p ∈ P, ¬ p ∣ u),
            (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q) = M_part + E_part := by
    dsimp only [M_part, E_part]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    have hfilt : (Finset.Ioc A B).filter (fun u => parityOk b u ∧ ∀ p ∈ P, ¬ p ∣ u) =
        U_base.filter (fun u => ∀ p ∈ P, ¬ p ∣ u) := by
      ext u; simp only [U_base, Finset.mem_filter, and_assoc]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [Err_ind]
    split_ifs <;> push_cast <;> ring
  rw [hsplit]
  have hM_le : ‖M_part‖ ≤ (12 * C_grh + 12) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
    dsimp only [M_part]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hcard_le : (X_np.card : ℝ) ≤ (Q.totient : ℝ) := by
      have h1 : X_np.card ≤ Fintype.card (DirichletCharacter ℂ Q) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
      have h2 : Fintype.card (DirichletCharacter ℂ Q) = Q.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
      exact_mod_cast (h2 ▸ h1)
    have hsingle : ∀ χ ∈ X_np,
        ‖∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q))‖ ≤
          (12 * C_grh + 12) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
      intro χ hχ_mem
      have hχ_ne : χ ≠ 1 := (Finset.mem_filter.mp hχ_mem).2
      have hswap : (∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q))) =
          ∑ s ∈ S_bonf, (-1 : ℂ) ^ s.card *
            ∑ u ∈ U_base.filter (fun u => (∏ p ∈ s, p) ∣ u),
              (w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q) := by
        dsimp only [B_ind]
        simp_rw [Complex.ofReal_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter (s := U_base)]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [mul_assoc]
      rw [hswap]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _s ∈ S_bonf, (12 * C_grh + 12) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            have hsP : s ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
            have hr1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hP p (hsP hp)).1.one_le
            have hrodd : Odd (∏ p ∈ s, p) := by
              rw [← coprime_two_iff_odd]
              refine Nat.Coprime.prod_left fun p hp => ?_
              have hpr := (hP p (hsP hp)).1
              have hgt2 := (hP p (hsP hp)).2
              exact (coprime_two_iff_odd p).mpr (hpr.odd_of_ne_two (by omega))
            exact norm_sum_Ioc_parity_dvd_multWeight_mono_le hCgrh hGRH_Ioc b flat hz hχ_ne hX hr1 hrodd hAB hBX hW hw_bd hw_mono
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_le : ‖∑ χ ∈ X_np, χ (((-b : ℤ) : ZMod Q)⁻¹) *
          ∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q))‖ ≤
        (X_np.card : ℝ) * ((12 * C_grh + 12) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _χ ∈ X_np, ((12 * C_grh + 12) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            rw [norm_mul]
            have h1 : ‖χ (((-b : ℤ) : ZMod Q)⁻¹)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
            exact (mul_le_mul h1 (hsingle χ hχ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (Q.totient : ℝ)⁻¹ * ‖∑ χ ∈ X_np, _‖
        ≤ (Q.totient : ℝ)⁻¹ * ((X_np.card : ℝ) * ((12 * C_grh + 12) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hphi_posR.le)
      _ ≤ (Q.totient : ℝ)⁻¹ * ((Q.totient : ℝ) * ((12 * C_grh + 12) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (inv_nonneg.mpr hphi_posR.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hphi_posR.ne', one_mul]
  have hE_le : ‖E_part‖ ≤ 2 * W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
        ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
        ((P.powersetCard (2 * R)).card : ℝ)) := by
    have hE_rew : E_part =
        (∑ u ∈ U_base.filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q)),
          (Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u)) -
        (Q.totient : ℂ)⁻¹ *
          ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u) := by
      dsimp only [E_part]
      have hswap : (Q.totient : ℂ)⁻¹ *
            ∑ χ ∈ X_np, χ (((-b : ℤ) : ZMod Q)⁻¹) *
              ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q)) =
          ∑ u ∈ U_base,
            ((Q.totient : ℂ)⁻¹ * ∑ χ ∈ X_np, χ (((-b : ℤ) : ZMod Q)⁻¹) * χ (u : ZMod Q)) *
              ((Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u)) := by
        rw [Finset.mul_sum]
        have h1 : ∀ χ ∈ X_np, (Q.totient : ℂ)⁻¹ * (χ (((-b : ℤ) : ZMod Q)⁻¹) *
              ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u * χ (u : ZMod Q))) =
            ∑ u ∈ U_base, (Q.totient : ℂ)⁻¹ * (χ (((-b : ℤ) : ZMod Q)⁻¹) * χ (u : ZMod Q)) *
              ((Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u)) := fun χ _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_mul]
      rw [hswap, Finset.sum_filter (s := U_base), Finset.sum_filter (s := U_base),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have horth := indicator_modEq_neg_b_decomp hQb u
      have hsub : (Q.totient : ℂ)⁻¹ * ∑ χ ∈ X_np, χ (((-b : ℤ) : ZMod Q)⁻¹) * χ (u : ZMod Q) =
          (if ((-b : ℤ) : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) -
          (Q.totient : ℂ)⁻¹ * (if u.Coprime Q then (1 : ℂ) else 0) := by
        dsimp only [X_np]; linear_combination -horth
      rw [hsub]; split_ifs <;> ring
    have hpt_err : ∀ u ∈ U_base,
        ‖(Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u)‖ ≤
          W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
      intro u hu
      have huI : u ∈ Finset.Ioc A B := (Finset.mem_filter.mp hu).1
      have hwu := hw_bd u huI
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hwu.1]
      have h1 : |Err_ind u| ≤ ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
        bonferroni_avoid_primes (fun p hp => (hP p hp).1) R u
      have h2 : w u * ‖multWeight flat z_c u‖ ≤ W_max := by
        have ha : ‖multWeight flat z_c u‖ ≤ 1 := norm_multWeight_le_one hz u
        exact (mul_le_mul hwu.2 ha (norm_nonneg _) hW).trans_eq (mul_one _)
      exact (mul_le_mul h1 h2 (mul_nonneg hwu.1 (norm_nonneg _))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans_eq (mul_comm _ _)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * R) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmult : ∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]
      have hrew_prod : ∀ s ∈ P.powersetCard (2 * R),
          (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := fun s _ => by
        rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ => (one_div _).symm
      rw [Finset.sum_congr rfl hrew_prod]
      exact sum_powersetCard_prod_le (fun _ _ => by positivity) (2 * R)
    have hE1 : ‖∑ u ∈ U_base.filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q)),
          (Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u)‖ ≤
        W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
          ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
          ((P.powersetCard (2 * R)).card : ℝ)) := by
      calc _ ≤ ∑ u ∈ U_base.filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q)),
              W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => hpt_err u (Finset.mem_filter.mp hu).1)
        _ ≤ ∑ u ∈ (Finset.Ioc A B).filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q)),
              W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ =>
              mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
            rcases Finset.mem_filter.mp hu with ⟨huU, huQ⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huU).1, huQ⟩
        _ = W_max * ∑ s ∈ P.powersetCard (2 * R),
              (((Finset.Ioc A B).filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q) ∧ (∏ p ∈ s, p) ∣ u)).card : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext u; simp only [Finset.mem_filter, and_assoc]
        _ ≤ W_max * ∑ s ∈ P.powersetCard (2 * R),
              (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
            have hsP := (Finset.mem_powersetCard.mp hs).1
            set d := ∏ p ∈ s, p
            have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP p (hsP hp)).1.one_le
            have hcnt : (((Finset.Ioc A B).filter (fun u : ℕ => ((-b : ℤ) : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)).card : ℝ) ≤
                (((B - A) / (Q * d) : ℕ) : ℝ) + 1 := by
              exact_mod_cast card_Ioc_modEq_neg_b_and_dvd_le hQpos hd1 hQb hAB
            have hdiv : (((B - A) / (Q * d) : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / ((Q : ℝ) * (d : ℝ)) := by
              rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hQpos) (Nat.cast_pos.mpr hd1))]
              exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (B - A) (Q * d))
            have hphiQ : ((B - A : ℕ) : ℝ) / ((Q : ℝ) * (d : ℝ)) ≤
                ((B - A : ℕ) : ℝ) / (Q.totient : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
              rw [mul_one_div, div_div]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hphi_posR (Nat.cast_pos.mpr hd1))
                (mul_le_mul_of_nonneg_right hphi_le_Q (Nat.cast_nonneg d))
            linarith
        _ = W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
              (∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
              ((P.powersetCard (2 * R)).card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (by positivity)) le_rfl) hW
    have hE2 : ‖(Q.totient : ℂ)⁻¹ *
          ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u)‖ ≤
        W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
          ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
          ((P.powersetCard (2 * R)).card : ℝ)) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hinner : ‖∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * multWeight flat z_c u)‖ ≤
          W_max * (((B - A : ℕ) : ℝ) *
            ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
            ((P.powersetCard (2 * R)).card : ℝ)) := by
        calc _ ≤ ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
                W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => hpt_err u (Finset.mem_filter.mp hu).1)
          _ ≤ ∑ u ∈ Finset.Ioc A B,
                W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
                (fun _ _ _ => mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          _ = W_max * ∑ s ∈ P.powersetCard (2 * R),
                (((Finset.Ioc A B).filter (fun u => (∏ p ∈ s, p) ∣ u)).card : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
              refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter]; simp
          _ ≤ W_max * ∑ s ∈ P.powersetCard (2 * R),
                (((B - A : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
              have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp =>
                (hP p ((Finset.mem_powersetCard.mp hs).1 hp)).1.one_le
              have h1 : (((Finset.Ioc A B).filter (fun u => (∏ p ∈ s, p) ∣ u)).card : ℝ) ≤
                  (((B - A) / (∏ p ∈ s, p) : ℕ) : ℝ) + 1 := by exact_mod_cast card_Ioc_dvd_le hd1 hAB
              have h2 : (((B - A) / (∏ p ∈ s, p) : ℕ) : ℝ) ≤
                  ((B - A : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
                rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hd1)]
                exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (B - A) (∏ p ∈ s, p))
              linarith
          _ = W_max * (((B - A : ℕ) : ℝ) * (∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
                ((P.powersetCard (2 * R)).card : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (Nat.cast_nonneg _)) le_rfl) hW
      have hinv1 : (Q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hphi_ge1
      calc (Q.totient : ℝ)⁻¹ * ‖∑ u ∈ _, _‖
          ≤ (Q.totient : ℝ)⁻¹ * (W_max * (((B - A : ℕ) : ℝ) *
              ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
              ((P.powersetCard (2 * R)).card : ℝ))) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hphi_posR.le)
        _ = W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
              ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
              (Q.totient : ℝ)⁻¹ * ((P.powersetCard (2 * R)).card : ℝ)) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hW
            exact (mul_le_mul_of_nonneg_right hinv1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
    rw [hE_rew]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hE1, hE2]
  exact (norm_add_le M_part E_part).trans (by linarith [hM_le, hE_le])


end

end KcOmegaWindowPoisson

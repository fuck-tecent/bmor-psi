import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

-- Adapted for this bundle from SuperPolyChar2.Part47bWeilPowerSums. See entry for licenses and changes.
section Part47bWeilPowerSums
namespace SuperPolyChar2.Part47b

open Finset

set_option maxHeartbeats 4000000 in
theorem logarithmic_series_bound (S : ℕ → ℂ) (z : ℂ) (q R D : ℝ) (M : ℕ)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hsmall : R * ‖z‖ < 1)
    (heuler : ∀ k : ℕ, ‖S (k+1)‖ ≤ q^(k+1))
    (hweil : ∀ k : ℕ, ‖S (k+1)‖ ≤ D * R^(k+1)) :
    ‖∑' k : ℕ, S (k+1) * z^(k+1) / (k+1 : ℂ)‖ ≤
      (∑ k ∈ range M, (q * ‖z‖)^(k+1) / (k+1 : ℝ)) +
        (D * (R * ‖z‖)^(M+1) / (M+1 : ℝ)) * (1 - R * ‖z‖)⁻¹ := by
  let f (k : ℕ) := S (k+1) * z^(k+1) / (k+1 : ℂ)
  let t := R * ‖z‖
  have ht : 0 ≤ t := mul_nonneg hR (norm_nonneg z)
  have hn (k : ℕ) : ‖f k‖ = ‖S (k+1)‖ * ‖z‖^(k+1) / (k+1 : ℝ) := by
    simp only [f, norm_div, norm_mul, norm_pow, ← Nat.cast_succ, Complex.norm_natCast]
  have htail (k : ℕ) :
      ‖f (k+M)‖ ≤ (D * t^(M+1) / (M+1 : ℝ)) * t^k := by
    rw [hn]
    calc
      _ ≤ (D * R^(k+M+1)) * ‖z‖^(k+M+1) / ((k+M : ℕ)+1 : ℝ) := by
        gcongr
        exact hweil (k+M)
      _ = D * t^(k+M+1) / ((k+M : ℕ)+1 : ℝ) := by simp only [t, mul_pow, mul_assoc]
      _ ≤ D * t^(k+M+1) / (M+1 : ℝ) := by
        gcongr
        omega
      _ = _ := by rw [show k+M+1 = (M+1)+k by omega, pow_add]; ring
  have hmajor := (summable_geometric_of_lt_one ht hsmall).mul_left
    (D * t^(M+1) / (M+1 : ℝ))
  have hnormTail := hmajor.of_nonneg_of_le (fun k => norm_nonneg (f (k+M))) htail
  have hnorm : Summable (fun k => ‖f k‖) := (summable_nat_add_iff M).1 hnormTail
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  rw [← hnorm.sum_add_tsum_nat_add M]
  apply add_le_add
  · apply sum_le_sum
    intro k _
    rw [hn, mul_pow]
    gcongr
    exact heuler k
  · calc
      _ ≤ ∑' k : ℕ, (D * t^(M+1) / (M+1 : ℝ)) * t^k :=
        hnormTail.tsum_le_tsum htail hmajor
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ht hsmall]

set_option maxHeartbeats 4000000 in
theorem reciprocal_root_log_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) (z : ℂ) (q R : ℝ) (M : ℕ) (hR : 0 ≤ R)
    (hroot : ∀ i, ‖α i‖ ≤ R) (hsmall : R * ‖z‖ < 1)
    (heuler : ∀ k : ℕ, ‖∑ i, (α i)^(k+1)‖ ≤ q^(k+1)) :
    ‖∑ i, -Complex.log (1 - α i * z)‖ ≤
      (∑ k ∈ range M, (q * ‖z‖)^(k+1) / (k+1 : ℝ)) +
        (Fintype.card ι * (R * ‖z‖)^(M+1) / (M+1 : ℝ)) * (1 - R * ‖z‖)⁻¹ := by
  classical
  let S (k : ℕ) := ∑ i, (α i)^k
  have hsum : HasSum (fun k : ℕ => S (k+1) * z^(k+1) / (k+1 : ℂ))
      (∑ i, -Complex.log (1 - α i*z)) := by
    have hterm (i : ι) := Complex.hasSum_taylorSeries_neg_log' (z := α i*z)
      (show ‖α i*z‖ < 1 by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hroot i) (norm_nonneg z)).trans_lt hsmall)
    simpa [S, Finset.sum_mul, Finset.sum_div, mul_pow] using
      (hasSum_sum (s := (univ : Finset ι)) (fun i _ => hterm i))
  rw [← hsum.tsum_eq]
  apply logarithmic_series_bound S z q R (Fintype.card ι) M hR (by positivity)
    hsmall heuler
  intro k
  calc
    ‖S (k+1)‖ ≤ ∑ i, ‖(α i)^(k+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, R^(k+1) := by
      apply sum_le_sum
      intro i _
      rw [norm_pow]
      gcongr
      exact hroot i
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
theorem reciprocal_product_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) (z : ℂ) (q R : ℝ) (M : ℕ) (hR : 0 ≤ R)
    (hroot : ∀ i, ‖α i‖ ≤ R) (hsmall : R * ‖z‖ < 1)
    (heuler : ∀ k : ℕ, ‖∑ i, (α i)^(k+1)‖ ≤ q^(k+1)) :
    ‖(∏ i, (1 - α i*z))⁻¹‖ ≤ Real.exp
      ((∑ k ∈ range M, (q * ‖z‖)^(k+1) / (k+1 : ℝ)) +
        (Fintype.card ι * (R * ‖z‖)^(M+1) / (M+1 : ℝ)) * (1 - R * ‖z‖)⁻¹) := by
  classical
  have hne (i : ι) : 1 - α i*z ≠ 0 := by
    have hlt : ‖α i*z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hroot i) (norm_nonneg z)).trans_lt hsmall
    intro hz
    simp [← sub_eq_zero.mp hz] at hlt
  have he : Complex.exp (∑ i, -Complex.log (1 - α i*z)) =
      (∏ i, (1 - α i*z))⁻¹ := by
    simp [Complex.exp_sum, Complex.exp_neg, Complex.exp_log, hne]
  rw [← he, Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
    (reciprocal_root_log_bound α z q R M hR hroot hsmall heuler))

set_option maxHeartbeats 4000000 in
theorem reciprocal_product_coefficient_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) (q R ρ : ℝ) (M n : ℕ) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hroot : ∀ i, ‖α i‖ ≤ R) (hsmall : R * ρ < 1)
    (heuler : ∀ k : ℕ, ‖∑ i, (α i)^(k+1)‖ ≤ q^(k+1)) :
    ‖iteratedDeriv n (fun z : ℂ => (∏ i, (1 - α i*z))⁻¹) 0‖ / n.factorial ≤
      Real.exp ((∑ k ∈ range M, (q * ρ)^(k+1) / (k+1 : ℝ)) +
        (Fintype.card ι * (R * ρ)^(M+1) / (M+1 : ℝ)) * (1 - R * ρ)⁻¹) / ρ^n := by
  classical
  have hprod : Differentiable ℂ (fun z : ℂ => ∏ i, (1 - α i*z)) := by
    apply Differentiable.fun_finsetProd
    intro i _
    fun_prop
  have hdiff : DiffContOnCl ℂ (fun z : ℂ => (∏ i, (1 - α i*z))⁻¹) (Metric.ball 0 ρ) := by
    apply DifferentiableOn.diffContOnCl
    apply hprod.differentiableOn.inv
    intro z hz
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hzρ : ‖z‖ ≤ ρ := by
      simpa [closure_ball _ hρ.ne', Metric.mem_closedBall, dist_zero_right] using hz
    have hlt : ‖α i*z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul (hroot i) hzρ (norm_nonneg z) hR).trans_lt hsmall
    intro hz0
    simp [← sub_eq_zero.mp hz0] at hlt
  have hcircle (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) ρ) :
      ‖(∏ i, (1 - α i*z))⁻¹‖ ≤ Real.exp
        ((∑ k ∈ range M, (q * ρ)^(k+1) / (k+1 : ℝ)) +
          (Fintype.card ι * (R * ρ)^(M+1) / (M+1 : ℝ)) * (1 - R * ρ)⁻¹) := by
    have hzρ : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    simpa only [hzρ] using reciprocal_product_bound α z q R M hR hroot
      (hzρ ▸ hsmall) heuler
  rw [div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))]
  calc
    _ ≤ _ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hdiff hcircle
    _ = _ := by ring

end SuperPolyChar2.Part47b

end Part47bWeilPowerSums

-- Adapted for this bundle from SuperPolyChar2.Part46aBuchstab. See entry for licenses and changes.
section Part46aBuchstab
namespace SuperPolyChar2.Part46a

open Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
def Rough (z : ℕ) (F : K[X]) : Prop :=
  ∀ P ∈ normalizedFactors F, z ≤ P.natDegree

set_option maxHeartbeats 4000000 in
noncomputable def band (z y : ℕ) (F : K[X]) : Finset K[X] :=
  (normalizedFactors F).toFinset.filter (fun P => z ≤ P.natDegree ∧ P.natDegree ≤ y)

set_option maxHeartbeats 4000000 in
noncomputable def weight (z y : ℕ) (F : K[X]) : ℤ :=
  if Rough z F then 1 - ((band z y F).card : ℤ) else 0

set_option maxHeartbeats 4000000 in
theorem rough_div_band_iff {F P : K[X]} {z y : ℕ} (hF : F ≠ 0)
    (hP : P ∈ band z y F) : Rough z (F / P) ↔ Rough z F := by
  classical
  obtain ⟨hmem, hz, _⟩ := Finset.mem_filter.mp hP
  have hfac := Multiset.mem_toFinset.mp hmem
  have hir := irreducible_of_normalized_factor P hfac
  obtain ⟨Q,hQ⟩ := dvd_of_mem_normalizedFactors hfac
  have hQ0 : Q ≠ 0 := by intro h; simp [hQ,h] at hF
  rw [hQ, mul_div_cancel_left₀ Q hir.ne_zero]
  simp only [Rough, normalizedFactors_mul hir.ne_zero hQ0,
    normalizedFactors_irreducible hir, Multiset.mem_add, Multiset.mem_singleton]
  constructor
  · intro h R hR
    rcases hR with rfl | hr
    · simpa only [natDegree_normalize] using hz
    · exact h R hr
  · intro h R hr
    exact h R (Or.inr hr)

set_option maxHeartbeats 4000000 in
theorem weight_eq_difference {F : K[X]} (hF : F ≠ 0) (z y : ℕ) :
    weight z y F = (if Rough z F then 1 else 0) -
      (((band z y F).filter (fun P => Rough z (F / P))).card : ℤ) := by
  classical
  by_cases h : Rough z F
  · have he : (band z y F).filter (fun P => Rough z (F / P)) = band z y F :=
      Finset.filter_eq_self.mpr fun _ hp => (rough_div_band_iff hF hp).mpr h
    simp [weight,h,he]
  · have he : (band z y F).filter (fun P => Rough z (F / P)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ hp hq => h ((rough_div_band_iff hF hp).mp hq)
    simp [weight,h,he]

set_option maxHeartbeats 4000000 in
def Strip (y : ℕ) (F : K[X]) : Prop :=
  (normalizedFactors F).card = 2 ∧ Rough (y + 1) F

set_option maxHeartbeats 4000000 in
def FullTriple (z y : ℕ) (F : K[X]) : Prop :=
  (normalizedFactors F).card = 3 ∧ (band z y F).card = 3

set_option maxHeartbeats 4000000 in
noncomputable def remainder (z y : ℕ) (F : K[X]) : ℕ :=
  if Rough z F ∧ ¬ FullTriple z y F then (band z y F).card - 1 else 0

set_option maxHeartbeats 4000000 in
private theorem factor_count_one {F : K[X]} (hF : F ≠ 0) :
    (normalizedFactors F).card = 1 ↔ Irreducible F := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := Multiset.card_eq_one.mp h
    have hp : P ∈ normalizedFactors F := by simp [hP]
    have hprod := prod_normalizedFactors hF
    rw [hP, Multiset.prod_singleton] at hprod
    exact hprod.irreducible_iff.mp (irreducible_of_normalized_factor P hp)
  · intro h
    simp [normalizedFactors_irreducible h]

set_option maxHeartbeats 4000000 in
private theorem count_times_lower_bound {F : K[X]} {z : ℕ} (h : Rough z F) :
    (normalizedFactors F).card * z ≤ F.natDegree := by
  classical
  have hmem : ∀ x ∈ (normalizedFactors F).map natDegree, z ≤ x := by
    intro x hx
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx
    exact h P hP
  simpa only [Multiset.card_map, nsmul_eq_mul, Nat.cast_id, sum_natDegree_normalizedFactors]
    using Multiset.card_nsmul_le_sum hmem

set_option maxHeartbeats 4000000 in
private theorem band_empty_iff {F : K[X]} {z y : ℕ} (h : Rough z F) :
    (band z y F).card = 0 ↔ Rough (y+1) F := by
  classical
  rw [Finset.card_eq_zero, band, Finset.filter_eq_empty_iff]
  constructor
  · intro he P hP
    have hn := he (Multiset.mem_toFinset.mpr hP)
    have hz := h P hP
    omega
  · intro hy P hP hp
    have := hy P (Multiset.mem_toFinset.mp hP)
    omega

set_option maxHeartbeats 4000000 in
private theorem card_pos_of_degree_pos {F : K[X]} (h : 0 < F.natDegree) :
    0 < (normalizedFactors F).card := by
  classical
  by_contra! hn
  have he := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  have hs := sum_natDegree_normalizedFactors F
  rw [he] at hs
  simp at hs
  omega

set_option maxHeartbeats 4000000 in
private theorem fullTriple_rough {F : K[X]} {z y : ℕ} (h : FullTriple z y F) :
    Rough z F := by
  classical
  have hle : (normalizedFactors F).toFinset.card ≤ (normalizedFactors F).card :=
    Multiset.toFinset_card_le _
  have he : band z y F = (normalizedFactors F).toFinset := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    change (normalizedFactors F).toFinset.card ≤ (band z y F).card
    exact hle.trans (h.1.trans h.2.symm).le
  intro P hP
  have hp : P ∈ band z y F := he ▸ Multiset.mem_toFinset.mpr hP
  exact (Finset.mem_filter.mp hp).2.1

set_option maxHeartbeats 4000000 in
theorem buchstab_pointwise {F : K[X]} {z y : ℕ} (hzy : z ≤ y)
    (hy : y < F.natDegree) (hn : F.natDegree < 3 * (y+1)) :
    weight z y F =
      (if Irreducible F then 1 else 0) + (if Strip y F then 1 else 0) -
      2 * (if FullTriple z y F then 1 else 0) - (remainder z y F : ℤ) := by
  classical
  have hp : 0 < F.natDegree := Nat.zero_lt_of_lt hy
  have hF : F ≠ 0 := by rintro rfl; simp at hp
  have hpos := card_pos_of_degree_pos hp
  have h1 := factor_count_one hF
  by_cases hir : Irreducible F
  · have hr : Rough (y+1) F := by
      intro P hP
      rw [normalizedFactors_irreducible hir, Multiset.mem_singleton] at hP
      simpa [hP, natDegree_normalize] using hy
    have hrough : Rough z F := fun P hP => (by omega : z ≤ y+1).trans (hr P hP)
    have he := (band_empty_iff hrough).mpr hr
    have hcard := h1.mpr hir
    simp [weight, hrough, he, hir, Strip, FullTriple, hcard, remainder]
  · by_cases hrough : Rough z F
    · by_cases he : (band z y F).card = 0
      · have hr := (band_empty_iff hrough).mp he
        have hle := count_times_lower_bound hr
        have hlt : (normalizedFactors F).card < 3 := by
          by_contra! hh
          have := Nat.mul_le_mul_right (y+1) hh
          omega
        have hnotone : (normalizedFactors F).card ≠ 1 := fun h => hir (h1.mp h)
        have hcard : (normalizedFactors F).card = 2 := by omega
        simp [weight, hrough, he, hir, Strip, FullTriple, hcard, hr, remainder]
      · have hs : ¬ Strip y F := fun h => he ((band_empty_iff hrough).mpr h.2)
        by_cases ht : FullTriple z y F
        · simp [weight, hrough, ht, hs, hir, remainder, ht.2]
        · simp [weight, hrough, ht, hs, hir, remainder]
          omega
    · have hs : ¬ Strip y F := fun h => hrough (fun P hP =>
          (by omega : z ≤ y+1).trans (h.2 P hP))
      have ht : ¬ FullTriple z y F := fun h => hrough (fullTriple_rough h)
      simp [weight, remainder, hrough, hir, hs, ht]

set_option maxHeartbeats 4000000 in
theorem remainder_le_one {F : K[X]} {z y : ℕ} (hn : F.natDegree < 4*z) :
    remainder z y F ≤ 1 := by
  classical
  unfold remainder
  split
  · rename_i h
    have hmul := count_times_lower_bound h.1
    have hlt : (normalizedFactors F).card < 4 := by
      by_contra! hh
      have := Nat.mul_le_mul_right z hh
      omega
    have hcard : (band z y F).card ≤ (normalizedFactors F).card :=
      (Finset.card_filter_le _ _).trans (Multiset.toFinset_card_le _)
    have hnot : ¬ ((normalizedFactors F).card = 3 ∧ (band z y F).card = 3) := h.2
    omega
  · omega

set_option maxHeartbeats 4000000 in
theorem buchstab_upper {F : K[X]} {z y : ℕ} (hzy : z ≤ y)
    (hy : y < F.natDegree) (hn : F.natDegree < 3 * (y+1)) :
    weight z y F ≤ (if Irreducible F then 1 else 0) + (if Strip y F then 1 else 0) := by
  classical
  rw [buchstab_pointwise hzy hy hn]
  split <;> omega

end SuperPolyChar2.Part46a

end Part46aBuchstab

-- Adapted for this bundle from SuperPolyChar2.Part63CollarAlgebra. See entry for licenses and changes.
section Part63CollarAlgebra
namespace SuperPolyChar2.Part63
open Finset

set_option maxHeartbeats 4000000 in
noncomputable def halfWeight (n d : ℕ) : ℝ := max 0 ((n : ℝ) / 2 - d)

set_option maxHeartbeats 4000000 in
theorem halfWeight_sub_reflect {n d : ℕ} (hd : d ≤ n) :
    halfWeight n d - halfWeight n (n - d) = (n : ℝ) / 2 - d := by
  unfold halfWeight
  rw [Nat.cast_sub hd]
  by_cases h : (0 : ℝ) ≤ (n : ℝ) / 2 - d
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

set_option maxHeartbeats 4000000 in
theorem sum_halfWeight_complement (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ range (n+1), halfWeight n d * (f d - f (n-d))) =
    ∑ d ∈ range (n+1), ((n : ℝ)/2 - d) * f d := by
  have hrev : (∑ d ∈ range (n+1), halfWeight n d * f (n-d)) =
      ∑ d ∈ range (n+1), halfWeight n (n-d) * f d := by
    apply sum_bij (fun d _ => n-d)
    · intro d hd
      simp only [mem_range] at *
      omega
    · intro a ha b hb hab
      simp only [mem_range] at ha hb
      omega
    · intro b hb
      simp only [mem_range] at hb
      exact ⟨n-b, mem_range.mpr (by omega), by omega⟩
    · intro d hd
      simp only [mem_range] at hd
      have h : n - (n-d) = d := by omega
      rw [h]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, hrev, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [← sub_mul, halfWeight_sub_reflect (by have := mem_range.mp hd; omega)]

set_option maxHeartbeats 4000000 in
def affineDiff (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x => f x - f (x + a)
set_option maxHeartbeats 4000000 in
def signedCube : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | a :: as, f => signedCube as (affineDiff a f)

set_option maxHeartbeats 4000000 in
theorem signedCube_zero (xs : List ℝ) :
    signedCube xs (fun _ => 0) = fun _ => 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have h : affineDiff a (fun _ => 0) = fun _ => 0 := by
      funext x
      simp [affineDiff]
    simp only [signedCube, h, ih]

set_option maxHeartbeats 4000000 in
theorem signedCube_affine (a b c d : ℝ) (xs : List ℝ) :
    signedCube (a :: b :: xs) (fun x => c*x+d) = fun _ => 0 := by
  have h : affineDiff b (affineDiff a (fun x => c*x+d)) = fun _ => 0 := by
    funext x
    unfold affineDiff
    ring
  simp only [signedCube, h, signedCube_zero]

end SuperPolyChar2.Part63

end Part63CollarAlgebra

-- Adapted for this bundle from SuperPolyChar2.Part63EulerSummation. See entry for licenses and changes.
section Part63EulerSummation
namespace SuperPolyChar2.Part63.EulerSummation

open Finset

noncomputable section

set_option maxHeartbeats 4000000 in
def coeff (H : ℕ → ℝ) : ℕ → ℝ
  | 0 => H 0
  | i+1 => H (i+1) - H i

set_option maxHeartbeats 4000000 in
def coeff₂ (H : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  coeff (fun a => coeff (H a) j) i

set_option maxHeartbeats 4000000 in
theorem coeff₂_succ_succ (H : ℕ → ℕ → ℝ) (i j : ℕ) :
    coeff₂ H (i+1) (j+1) =
      H (i+1) (j+1) - H (i+1) j - H i (j+1) + H i j := by
  simp only [coeff₂, coeff]
  ring

set_option maxHeartbeats 4000000 in
def diff (w : ℕ → ℝ) (i : ℕ) : ℝ := w i - w (i+1)

set_option maxHeartbeats 4000000 in
theorem sum_with_boundary (H w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), w i * coeff H i) =
      (∑ i ∈ range N, diff w i * H i) + w N * H N := by
  induction N with
  | zero => simp [coeff]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, coeff, diff]
    ring

set_option maxHeartbeats 4000000 in
theorem sum_identity (H w : ℕ → ℝ) {N : ℕ} (hw : w N = 0) :
    (∑ i ∈ range N, w i * coeff H i) = ∑ i ∈ range N, diff w i * H i := by
  have h := sum_with_boundary H w N
  rw [sum_range_succ, hw, zero_mul, zero_mul, add_zero, add_zero] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem sum_identity₂ (H : ℕ → ℕ → ℝ) (w v : ℕ → ℝ) {N M : ℕ}
    (hw : w N = 0) (hv : v M = 0) :
    (∑ i ∈ range N, ∑ j ∈ range M, w i * v j * coeff₂ H i j) =
      ∑ i ∈ range N, ∑ j ∈ range M, diff w i * diff v j * H i j := by
  calc
    _ = ∑ j ∈ range M, v j * (∑ i ∈ range N, w i * coeff (fun a => coeff (H a) j) i) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold coeff₂
      ring
    _ = ∑ i ∈ range N, diff w i * (∑ j ∈ range M, v j * coeff (H i) j) := by
      simp_rw [sum_identity _ w hw, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [sum_identity _ v hv, mul_sum, mul_assoc]

set_option maxHeartbeats 4000000 in
def cut (n k i : ℕ) : ℝ := if i ≤ k then halfWeight n i else 0

set_option maxHeartbeats 4000000 in
theorem cut_terminal {k N : ℕ} (n : ℕ) (hk : k < N) :
    cut n k N = 0 := ite_eq_right (Nat.not_le.mpr hk)

set_option maxHeartbeats 4000000 in
theorem diff_cut_of_lt {i k n : ℕ} (hk : 2*k ≤ n) (hi : i < k) :
    diff (cut n k) i = 1 := by
  have hn : 2*((i:ℝ)+1) ≤ n := by
    exact_mod_cast (show 2*(i+1) ≤ n by omega)
  unfold diff cut halfWeight
  rw [ite_eq_left (Nat.le_of_lt hi), ite_eq_left (Nat.succ_le_of_lt hi), Nat.cast_succ,
    max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

set_option maxHeartbeats 4000000 in
theorem diff_cut_last (n k : ℕ) : diff (cut n k) k = halfWeight n k := by
  simp [diff, cut]

set_option maxHeartbeats 4000000 in
theorem diff_cut_of_gt (n : ℕ) {i k : ℕ} (hi : k < i) :
    diff (cut n k) i = 0 := by
  simp [diff, cut, Nat.not_le.mpr hi, Nat.not_le.mpr (show k < i+1 by omega)]

set_option maxHeartbeats 4000000 in
theorem diff_cut_bounds {n k : ℕ} (hk : 2*k ≤ n) (i : ℕ) :
    0 ≤ diff (cut n k) i ∧ diff (cut n k) i ≤ n := by
  rcases lt_trichotomy i k with hi|hi|hi
  · rw [diff_cut_of_lt hk hi]
    exact ⟨zero_le_one, by exact_mod_cast (show 1 ≤ n by omega)⟩
  · subst i
    rw [diff_cut_last]
    exact ⟨le_max_left _ _, max_le (by positivity) (by
      have : (0:ℝ) ≤ n := by positivity
      have : (0:ℝ) ≤ k := by positivity
      linarith)⟩
  · rw [diff_cut_of_gt _ hi]
    exact ⟨le_rfl, by positivity⟩

set_option maxHeartbeats 4000000 in
theorem sum_half (H : ℕ → ℝ) {k n : ℕ} (hk : 2*k ≤ n) :
    (∑ i ∈ range (k+1), halfWeight n i * coeff H i) =
      (∑ i ∈ range k, H i) + halfWeight n k * H k := by
  rw [sum_with_boundary]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := diff_cut_of_lt hk (mem_range.mp hi)
  have hi' := mem_range.mp hi
  simp only [diff, cut, ite_eq_left (Nat.le_of_lt hi'), ite_eq_left (Nat.succ_le_of_lt hi')] at h
  rw [diff, h, one_mul]

set_option maxHeartbeats 4000000 in
theorem sum_half₂ (H : ℕ → ℕ → ℝ) {k n : ℕ} (hk : 2*k ≤ n) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (k+1),
      halfWeight n i * halfWeight n j * coeff₂ H i j) =
      (∑ i ∈ range k, ((∑ j ∈ range k, H i j) + halfWeight n k * H i k)) +
      halfWeight n k * ((∑ j ∈ range k, H k j) + halfWeight n k * H k k) := by
  have hrow (j : ℕ) :
      (∑ i ∈ range (k+1), halfWeight n i * halfWeight n j * coeff₂ H i j) =
      (∑ i ∈ range k, halfWeight n j * coeff (H i) j) +
        halfWeight n k * (halfWeight n j * coeff (H k) j) := by
    calc
      _ = halfWeight n j * (∑ i ∈ range (k+1),
          halfWeight n i * coeff (fun a => coeff (H a) j) i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold coeff₂
        ring
      _ = _ := by
        rw [sum_half _ hk, mul_add, mul_sum]
        ring
  rw [sum_comm]
  simp_rw [hrow]
  rw [sum_add_distrib, sum_comm, ← mul_sum]
  simp_rw [sum_half _ hk]

set_option maxHeartbeats 4000000 in
private theorem local_tail {A R x : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hx : 0 ≤ x) (hxA : x ≤ A) (u : ℝ) {k d : ℕ} (hd : x = 1 ∨ k ≤ d) :
    |x * u - u| * R ^ k ≤ (A+1) * (|u| * R ^ d) := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  rcases hd with h|h
  · rw [h, one_mul, sub_self, abs_zero, zero_mul]
    positivity
  · rw [show x * u - u = (x - 1) * u by ring, abs_mul, mul_assoc]
    refine mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) ?_ (by positivity)
      (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR h) (abs_nonneg _)

set_option maxHeartbeats 4000000 in
theorem sum_cut_tail (H : ℕ → ℝ) {n k N : ℕ} (hk : 2*k ≤ n) (hN : k < N)
    {R : ℝ} (hR : 1 ≤ R) :
    |(∑ i ∈ range N, cut n k i * coeff H i) - ∑ i ∈ range N, H i| * R^k ≤
      ((n : ℝ)+1) * ∑ i ∈ range N, |H i| * R^i := by
  rw [sum_identity H _ (cut_terminal n hN), ← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (pow_nonneg (le_trans zero_le_one hR) k)) ?_
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨h₀,h₁⟩ := diff_cut_bounds hk i
  refine local_tail (by positivity) hR h₀ h₁ (H i) ?_
  rcases lt_or_ge i k with hi|hi
  · exact Or.inl (diff_cut_of_lt hk hi)
  · exact Or.inr hi

set_option maxHeartbeats 4000000 in
theorem sum_cut_tail₂ (H : ℕ → ℕ → ℝ) {n k N : ℕ} (hk : 2*k ≤ n) (hN : k < N)
    {R : ℝ} (hR : 1 ≤ R) :
    |(∑ i ∈ range N, ∑ j ∈ range N, cut n k i * cut n k j * coeff₂ H i j) -
      ∑ i ∈ range N, ∑ j ∈ range N, H i j| * R^k ≤
      ((n : ℝ)^2+1) * ∑ i ∈ range N, ∑ j ∈ range N, |H i j| * R^(i+j) := by
  rw [sum_identity₂ H _ _ (cut_terminal n hN) (cut_terminal n hN), ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have hs (T : ℕ → ℕ → ℝ) :
      |∑ i ∈ range N, ∑ j ∈ range N, T i j| ≤
      ∑ i ∈ range N, ∑ j ∈ range N, |T i j| :=
    le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  refine le_trans (mul_le_mul_of_nonneg_right (hs _)
    (pow_nonneg (le_trans zero_le_one hR) k)) ?_
  simp_rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  obtain ⟨hi₀,hi₁⟩ := diff_cut_bounds hk i
  obtain ⟨hj₀,hj₁⟩ := diff_cut_bounds hk j
  have hprod : diff (cut n k) i * diff (cut n k) j ≤ (n : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul hi₁ hj₁ hj₀ (by positivity)
  refine local_tail (sq_nonneg _) hR (mul_nonneg hi₀ hj₀) hprod (H i j) ?_
  rcases lt_or_ge (i+j) k with h|h
  · left
    rw [diff_cut_of_lt hk (show i < k by omega),
      diff_cut_of_lt hk (show j < k by omega), one_mul]
  · exact Or.inr h

end
end SuperPolyChar2.Part63.EulerSummation

end Part63EulerSummation

-- Adapted for this bundle from SuperPolyChar2.Part63LimitAssembly. See entry for licenses and changes.
section Part63LimitAssembly
namespace SuperPolyChar2.Part63
open Filter
open scoped Topology

set_option maxHeartbeats 4000000 in
theorem tendsto_of_compact_collar {M : ℕ → ℝ} {compact : ℕ → ℕ → ℝ} {c : ℝ}
    (hcompact : ∀ k : ℕ, Tendsto (compact k) atTop (𝓝 c))
    (hcollar : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      ∀ᶠ n : ℕ in atTop, dist (M n) (compact k n) < ε) :
    Tendsto M atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := hcollar (ε/2) (by linarith)
  have hl := Metric.tendsto_nhds.mp (hcompact k) (ε/2) (by linarith)
  filter_upwards [hk,hl] with n hn hn'
  have hh := dist_triangle (M n) (compact k n) c
  linarith

set_option maxHeartbeats 4000000 in
theorem uniform_of_compact_collar {H : Type*} {admissible : ℕ → H → Prop}
    {M : ℕ → H → ℝ} {compact : ℕ → ℕ → H → ℝ} {c : ℝ}
    (hcompact : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (compact k n h) c < ε)
    (hcollar : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (M n h) (compact k n h) < ε) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (M n h) c < ε := by
  intro ε hε
  obtain ⟨k,hk⟩ := hcollar (ε/2) (by linarith)
  have hl := hcompact k (ε/2) (by linarith)
  filter_upwards [hk,hl] with n hn hn' h hadm
  have ht := dist_triangle (M n h) (compact k n h) c
  linarith only [ht, hn h hadm, hn' h hadm]

set_option maxHeartbeats 4000000 in
theorem uniform_count_positive {H : Type*} {admissible : ℕ → H → Prop}
    {count : ℕ → H → ℕ} {scale : ℕ → H → ℝ}
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h →
      dist ((count n h : ℝ)*scale n h) 1 < 1/2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h, admissible n h → 0 < count n h := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hclose
  refine ⟨N, fun n hn h hh => Nat.pos_of_ne_zero ?_⟩
  intro hc
  have hf := hN n hn h hh
  rw [hc, Nat.cast_zero, zero_mul, dist_comm, Real.dist_eq] at hf
  norm_num at hf

end SuperPolyChar2.Part63

end Part63LimitAssembly

-- Adapted for this bundle from SuperPolyChar2.Part63S86SmoothCollarLimit. See entry for licenses and changes.
section Part63S86SmoothCollarLimit
namespace SuperPolyChar2.Part63

open Filter
open scoped Topology

set_option maxHeartbeats 4000000 in
noncomputable def smoothCollarExponent : ℝ := 3/2 - Real.sqrt 2

set_option maxHeartbeats 4000000 in
theorem smoothCollarExponent_pos : 0 < smoothCollarExponent := by
  unfold smoothCollarExponent
  by_contra! hh
  have hprod : 0 ≤ (Real.sqrt 2 - 3/2) * (Real.sqrt 2 + 3/2) := by
    apply mul_nonneg
    · linarith only [hh]
    · positivity
  nlinarith only [hprod, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

set_option maxHeartbeats 4000000 in
noncomputable def smoothCollarRate (x : ℝ) : ℝ := Real.log x / x ^ smoothCollarExponent

set_option maxHeartbeats 4000000 in
theorem smoothCollarRate_tendsto : Tendsto smoothCollarRate atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop smoothCollarExponent_pos).tendsto_div_nhds_zero

set_option maxHeartbeats 4000000 in
theorem uniform_from_smooth_compact_collar {H : Type*} {admissible : ℕ → H → Prop}
    {M : ℕ → H → ℝ} {compact : ℝ → ℕ → H → ℝ} {c C : ℝ}
    (hcompact : ∀ x, 20000 < x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (compact x n h) c < ε)
    (hcollar : ∀ x, 20000 < x → ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h →
      dist (M n h) (compact x n h) ≤ C * smoothCollarRate x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h, admissible n h → dist (M n h) c < ε := by
  intro ε hε
  have hc : Tendsto (fun x => C * smoothCollarRate x) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul smoothCollarRate_tendsto
  obtain ⟨y, hy⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hc (ε/2) (by linarith only [hε]))
  let x := max 20001 y
  have hx : (20000:ℝ) < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb := hy x (le_max_right _ _)
  rw [Real.dist_eq, sub_zero] at hb
  have hsmall : C * smoothCollarRate x < ε/2 := (le_abs_self _).trans_lt hb
  filter_upwards [hcompact x hx (ε/2) (by linarith only [hε]), hcollar x hx] with n ha hb' h hh
  have ht := dist_triangle (M n h) (compact x n h) c
  linarith only [ht, ha h hh, hb' h hh, hsmall]

end SuperPolyChar2.Part63

end Part63S86SmoothCollarLimit

-- Adapted for this bundle from SuperPolyChar2.Part52ProductEnvelope. See entry for licenses and changes.
section Part52ProductEnvelope
namespace SuperPolyChar2.Part52ProductEnvelope

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def upper {ι : Type*} (s : Finset ι) (U : ι → ℝ) : ℝ :=
  ∏ j ∈ s, U j

set_option maxHeartbeats 4000000 in
noncomputable def gap {ι : Type*} (s : Finset ι) (L U : ι → ℝ) : ℝ :=
  ∑ j ∈ s, (U j-L j)*∏ i ∈ s.erase j, U i

set_option maxHeartbeats 4000000 in
theorem bracket {ι : Type*} (s : Finset ι) (L I U : ι → ℝ)
    (I0 : ∀ j ∈ s, 0≤ I j) (Ile : ∀ j ∈ s, I j≤ U j)
    (Lle : ∀ j ∈ s, L j≤ I j) :
    upper s U-gap s L U ≤ (∏ j ∈ s,I j) ∧ (∏ j ∈ s,I j) ≤ upper s U := by
  classical
  have top : (∏ j ∈ s,I j) ≤ upper s U := prod_le_prod₀ I0 Ile
  refine ⟨?_,top⟩
  clear top
  induction s using Finset.induction_on with
  | empty => simp [upper,gap]
  | @insert j s jn ih =>
    have I0' (i) (hi : i∈ s) := I0 i (mem_insert_of_mem hi)
    have Ile' (i) (hi : i∈ s) := Ile i (mem_insert_of_mem hi)
    have Lle' (i) (hi : i∈ s) := Lle i (mem_insert_of_mem hi)
    have hl := ih I0' Ile' Lle'
    have ti : (∏ i ∈ s,I i)≤ upper s U := prod_le_prod₀ I0' Ile'
    have pi : 0≤∏ i ∈ s,I i := prod_nonneg I0'
    have uj : 0≤ U j := (I0 _ (mem_insert_self _ _)).trans (Ile _ (mem_insert_self _ _))
    have di : 0≤ U j-I j := sub_nonneg.mpr (Ile _ (mem_insert_self _ _))
    have dl : U j-I j≤ U j-L j := sub_le_sub_left (Lle _ (mem_insert_self _ _)) _
    have tail : (∑ i ∈ s, (U i-L i)*(∏ l ∈ (insert j s).erase i,U l)) =
        U j*gap s L U := by
      unfold gap
      rw [mul_sum]
      apply sum_congr rfl
      intro i him
      have hij : i≠j := fun eq => jn (eq ▸ him)
      rw [erase_insert_of_ne hij.symm,prod_insert (by intro hh; exact jn (mem_of_mem_erase hh))]
      ring
    have G : gap (insert j s) L U = (U j-L j)*upper s U+U j*gap s L U := by
      unfold gap at ⊢
      rw [sum_insert jn,erase_insert jn,tail]
      rfl
    rw [G,upper,prod_insert jn,prod_insert jn]
    change U j*upper s U-((U j-L j)*upper s U+U j*gap s L U) ≤ I j*(∏ i ∈ s,I i)
    have a : U j*(upper s U-(∏ i ∈ s,I i)) ≤ U j*gap s L U :=
      mul_le_mul_of_nonneg_left (sub_le_comm.mp hl) uj
    have b : (U j-I j)*(∏ i ∈ s,I i)≤(U j-L j)*upper s U :=
      (mul_le_mul_of_nonneg_left ti di).trans (mul_le_mul_of_nonneg_right dl (pi.trans ti))
    nlinarith only [a,b]

set_option maxHeartbeats 4000000 in
theorem log_product_bracket {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hhalf : ∀ i∈ s, p i≤1/2) :
    Real.exp (-(∑ i ∈ s,p i)-2*(∑ i ∈ s,(p i)^2)) ≤
      (∏ i ∈ s, (1-p i)) ∧
    (∏ i ∈ s,(1-p i)) ≤ Real.exp (-(∑ i ∈ s,p i)) := by
  have pos (i) (hi : i∈ s) : 0<1-p i := by linarith [hhalf i hi]
  have low (i) (hi : i∈ s) :
      -p i - 2*(p i)^2 ≤ Real.log (1-p i) := by
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr (pos i hi))
    rw [Real.log_inv] at H
    have E : (1-p i)⁻¹-1=p i/(1-p i) := by
      field_simp [(pos i hi).ne']; ring
    rw [E] at H
    have M : p i/(1-p i)≤ p i+2*(p i)^2 := by
      apply (div_le_iff₀ (pos i hi)).mpr
      nlinarith only [mul_nonneg (sq_nonneg (p i)) (sub_nonneg.mpr (hhalf i hi))]
    linarith only [M,H]
  have high (i) (hi : i∈ s) : Real.log (1-p i)≤-p i := by
    linarith only [Real.log_le_sub_one_of_pos (pos i hi)]
  have P : Real.exp (∑ i ∈ s,Real.log (1-p i)) = ∏ i ∈ s,(1-p i) := by
    rw [Real.exp_sum]
    exact prod_congr rfl (fun i hi => Real.exp_log (pos i hi))
  rw [←P]
  constructor
  · apply Real.exp_le_exp.mpr
    simpa only [sum_sub_distrib,sum_neg_distrib,←mul_sum] using sum_le_sum low
  · apply Real.exp_le_exp.mpr
    simpa only [sum_neg_distrib] using sum_le_sum high

set_option maxHeartbeats 4000000 in
theorem model_density_scale {ι : Type*} (s : Finset ι) (p : ι → ℝ) {z B C : ℝ}
    (zp : 0< z) (hh : ∀ i∈ s, p i≤1/2)
    (lo : Real.log z-B ≤ ∑ i ∈ s,p i) (hi : (∑ i ∈ s,p i) ≤ Real.log z+B)
    (sq : (∑ i ∈ s,(p i)^2)≤ C) :
    Real.exp (-(B+2*C))/z ≤ (∏ i ∈ s, (1-p i)) ∧
      (∏ i ∈ s,(1-p i)) ≤ Real.exp B/z := by
  obtain ⟨lower,upper⟩ := log_product_bracket s p hh
  constructor
  · apply le_trans _ lower
    rw [div_eq_mul_inv,←Real.exp_log zp,←Real.exp_neg,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hi,sq]
  · apply upper.trans
    rw [div_eq_mul_inv,←Real.exp_log zp,←Real.exp_neg,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [lo]

set_option maxHeartbeats 4000000 in
private theorem partial_binomial (v l : ℕ) :
    ∑ j ∈ range (l+1), (-1:ℝ)^j * (v+1).choose j = (-1:ℝ)^l * v.choose l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

set_option maxHeartbeats 4000000 in
private theorem even_sign (k : ℕ) : (-1:ℝ)^(2*k+2) = 1 := by
  rw [pow_add,pow_mul]
  norm_num

set_option maxHeartbeats 4000000 in
private theorem odd_sign (k : ℕ) : (-1:ℝ)^(2*k+1) = -1 := by
  rw [pow_add,pow_mul]
  norm_num

set_option maxHeartbeats 4000000 in
theorem bonferroni_bin (v k : ℕ) :
    let lower := ∑ j ∈ range (2*k+2), (-1:ℝ)^j*(v.choose j:ℝ)
    let upper := ∑ j ∈ range (2*k+3), (-1:ℝ)^j*(v.choose j:ℝ)
    lower ≤ (if v=0 then (1:ℝ) else 0) ∧
      (if v=0 then (1:ℝ) else 0) ≤ upper ∧
      upper-lower = (v.choose (2*k+2):ℝ) := by
  have gap : (∑ j ∈ range (2*k+3), (-1:ℝ)^j*(v.choose j:ℝ)) -
      (∑ j ∈ range (2*k+2), (-1:ℝ)^j*(v.choose j:ℝ)) = (v.choose (2*k+2):ℝ) := by
    rw [show 2*k+3=(2*k+2)+1 by omega, sum_range_succ,even_sign,one_mul]
    ring
  refine ⟨?_,?_,gap⟩
  · cases v with
    | zero => rw [show 2*k+2=(2*k+1)+1 by omega, sum_range_succ']; simp
    | succ v =>
      rw [show 2*k+2=(2*k+1)+1 by omega, partial_binomial,odd_sign]
      simp only [Nat.succ_ne_zero,ite_false,neg_one_mul,neg_nonpos]
      positivity
  · cases v with
    | zero => rw [show 2*k+3=(2*k+2)+1 by omega, sum_range_succ']; simp
    | succ v =>
      rw [show 2*k+3=(2*k+2)+1 by omega, partial_binomial,even_sign,one_mul]
      simp only [Nat.succ_ne_zero, ite_false]
      positivity

set_option maxHeartbeats 4000000 in
theorem reduced_local_density_scale {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {z B C : ℝ} (zp : 0< z) (x0 : ∀ i∈ s, 0≤ x i) (xmax : ∀ i∈ s, x i≤1/4)
    (lo : Real.log z-B≤∑ i ∈ s,x i) (hi : (∑ i ∈ s,x i)≤ Real.log z+B)
    (sq : (∑ i ∈ s,(x i)^2)≤ C) :
    Real.exp (-(B+6*C))/z ≤ (∏ i ∈ s, (1-x i/(1-x i))) ∧
      (∏ i ∈ s, (1-x i/(1-x i))) ≤ Real.exp (B+2*C)/z := by
  let y (i : ι) := x i/(1-x i)
  have denom (i) (hi : i∈ s) : 0<1-x i := by linarith [xmax i hi]
  have expr (i) (hi : i∈ s) : y i - x i = (x i)^2/(1-x i) := by
    dsimp [y]
    field_simp [(denom i hi).ne']; ring
  have lower (i) (hi : i∈ s) : x i≤ y i := by
    have H := div_nonneg (sq_nonneg (x i)) (denom i hi).le
    linarith only [H,expr i hi]
  have upper' (i) (hi : i∈ s) : y i≤(4/3:ℝ)*x i := by
    dsimp [y]
    apply (div_le_iff₀ (denom i hi)).mpr
    nlinarith [mul_nonneg (x0 i hi) (sub_nonneg.mpr (xmax i hi))]
  have diff (i) (hi : i∈ s) : y i≤ x i+2*(x i)^2 := by
    have H : (x i)^2/(1-x i)≤2*(x i)^2 := by
      apply (div_le_iff₀ (denom i hi)).mpr
      nlinarith [mul_nonneg (sq_nonneg (x i)) (sub_nonneg.mpr (xmax i hi))]
    linarith only [expr i hi,H]
  have half (i) (hi : i∈ s) : y i≤1/2 := by linarith [upper' i hi,xmax i hi]
  have sy (i) (hi : i∈ s) : (y i)^2≤2*(x i)^2 := by
    have yy := pow_le_pow_left₀ ((x0 i hi).trans (lower i hi)) (upper' i hi) 2
    nlinarith only [yy,sq_nonneg (x i)]
  have L : Real.log z-(B+2*C)≤ ∑ i ∈ s,y i := by
    have c0 := (sum_nonneg (fun i _ => sq_nonneg (x i))).trans sq
    linarith only [c0,lo,sum_le_sum lower]
  have H : (∑ i ∈ s,y i)≤ Real.log z+(B+2*C) := by
    have hd := sum_le_sum diff
    rw [sum_add_distrib,←mul_sum] at hd
    linarith only [hd,hi,sq]
  have M : (∑ i ∈ s,(y i)^2)≤2*C := by
    have hm := sum_le_sum sy
    rw [←mul_sum] at hm
    linarith only [hm,sq]
  have model := model_density_scale s y zp half L H M
  have eq : -(B+2*C+2*(2*C)) = -(B+6*C) := by ring
  rw [eq] at model
  exact model

set_option maxHeartbeats 4000000 in
theorem relative_gap {ι : Type*} (s : Finset ι) (L V U ε : ι → ℝ)
    (V0 : ∀ j∈ s, 0≤ V j) (Lle : ∀ j∈ s, L j≤ V j)
    (Uge : ∀ j∈ s, V j≤ U j) (ε0 : ∀ j∈ s, 0≤ε j)
    (δ : ∀ j∈ s, U j-L j≤ε j*V j) :
    upper s U ≤ (∏ j∈ s,V j)*Real.exp (∑ j∈ s,ε j) ∧
      gap s L U ≤ (∏ j∈ s,V j)*Real.exp (∑ j∈ s,ε j)*(∑ j∈ s,ε j) := by
  classical
  have ub (j) (hj : j∈ s) : U j≤ V j*Real.exp (ε j) := by
    have eq : V j * (ε j + 1) = ε j*V j+V j := by ring
    calc
      _ ≤ ε j*V j+V j := by linarith only [δ j hj,Lle j hj]
      _ = V j*(ε j+1) := eq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (V0 j hj)
  have AU : upper s U ≤ (∏ j∈ s,V j)*Real.exp (∑ j∈ s,ε j) := by
    rw [Real.exp_sum,←prod_mul_distrib]
    exact prod_le_prod₀ (fun j hj => (V0 j hj).trans (Uge j hj)) ub
  refine ⟨AU,?_⟩
  have g : gap s L U≤ upper s U*(∑ j∈ s,ε j) := by
    unfold gap
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have e : U j-L j≤ε j*U j :=
      (δ j hj).trans (mul_le_mul_of_nonneg_left (Uge j hj) (ε0 j hj))
    have non : 0≤∏ i∈ s.erase j,U i := prod_nonneg (fun i hi =>
      (V0 i (mem_of_mem_erase hi)).trans (Uge i (mem_of_mem_erase hi)))
    calc
      _ ≤ (ε j*U j)*(∏ i∈ s.erase j,U i) := mul_le_mul_of_nonneg_right e non
      _ = upper s U*ε j := by
        rw [show (ε j*U j)*(∏ i∈ s.erase j,U i) =
          ((∏ i∈ s.erase j,U i)*U j)*ε j by ring,prod_erase_mul s U hj]
        rfl
  exact g.trans (mul_le_mul_of_nonneg_right AU (sum_nonneg ε0))

set_option maxHeartbeats 4000000 in
theorem lower_as_replacements {ι : Type*} (s : Finset ι) (L U : ι→ℝ) :
    upper s U - gap s L U =
      upper s U - ∑ j∈ s,(upper s U-upper s (fun i => if i=j then L i else U i)) := by
  classical
  unfold gap
  congr 1
  apply sum_congr rfl
  intro j hj
  let R (i : ι) := if i=j then L i else U i
  have same : (∏ i∈ s.erase j,R i) = ∏ i∈ s.erase j,U i := by
    apply prod_congr rfl
    intro i hi
    exact ite_eq_right (ne_of_mem_erase hi)
  change _ = upper s U-upper s R
  unfold upper
  rw [←prod_erase_mul s U hj,←prod_erase_mul s R hj,same]
  simp only [R,ite_true]
  ring

end SuperPolyChar2.Part52ProductEnvelope

end Part52ProductEnvelope

-- Adapted for this bundle from SuperPolyChar2.Part52BinExpansion. See entry for licenses and changes.
section Part52BinExpansion
namespace SuperPolyChar2.Part52BinExpansion

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem sum_powerset_disjoint {ι : Type*} [DecidableEq ι] (S T : Finset ι) (disj : Disjoint S T)
    (f : Finset ι→ℝ) :
    (∑ W∈(S∪T).powerset, f W) =
      ∑ U∈ S.powerset, ∑ V∈ T.powerset, f (U∪V) := by
  classical
  rw [←sum_product']
  refine sum_bij' (fun W _ => (W∩S,W∩T)) (fun uv _ => uv.1∪uv.2) ?_ ?_ ?_ ?_ ?_
  · intro W _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro uv hv
    obtain ⟨hu,hv⟩ := mem_product.mp hv
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hu) (mem_powerset.mp hv))
  · intro W hW
    have sub := mem_powerset.mp hW
    ext i
    simp only [mem_union,mem_inter]
    exact ⟨fun H => H.elim And.left And.left,fun hi => by
      rcases mem_union.mp (sub hi) with h|h
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨hi,h⟩⟩
  · rintro ⟨U,V⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    have us := mem_powerset.mp hu
    have vs := mem_powerset.mp hv
    apply Prod.ext
    · ext i
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hui|hvi,hsi⟩
        · exact hui
        · exact (disjoint_left.mp disj hsi (vs hvi)).elim
      · intro hui
        exact ⟨Or.inl hui,us hui⟩
    · ext i
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hui|hvi,hti⟩
        · exact (disjoint_left.mp disj (us hui) hti).elim
        · exact hvi
      · intro hvi
        exact ⟨Or.inr hvi,vs hvi⟩
  · intro W hW
    have sub := mem_powerset.mp hW
    congr 1
    ext i
    simp only [mem_union,mem_inter]
    exact ⟨fun hi => by
      rcases mem_union.mp (sub hi) with h|h
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨hi,h⟩,
      fun H => H.elim And.left And.left⟩

set_option maxHeartbeats 4000000 in
theorem expand_bins {ι κ : Type*} [DecidableEq ι] (J : Finset κ) (S : κ→Finset ι)
    (disj : ∀ i∈ J, ∀ j∈ J, i≠j → Disjoint (S i) (S j))
    (f : κ→Finset ι→ℝ) :
    (∏ j∈ J, ∑ U∈(S j).powerset,f j U) =
      ∑ A∈(J.biUnion S).powerset, ∏ j∈ J,f j (A∩S j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have subdisj (i) (hi : i∈ J) :
        Disjoint (S j) (S i) :=
      disj j (mem_insert_self _ _) i (mem_insert_of_mem hi) (fun e => hj (e ▸ hi))
    have unionDisj : Disjoint (S j) (J.biUnion S) := by
      apply disjoint_left.mpr
      intro P hP hh
      obtain ⟨i,hi,hS⟩ := mem_biUnion.mp hh
      exact disjoint_left.mp (subdisj i hi) hP hS
    rw [prod_insert hj, ih (fun i hi l hl hne =>
      disj i (mem_insert_of_mem hi) l (mem_insert_of_mem hl) hne),biUnion_insert,
      sum_powerset_disjoint _ _ unionDisj, sum_mul]
    apply sum_congr rfl
    intro U hU
    have us := mem_powerset.mp hU
    rw [mul_sum]
    apply sum_congr rfl
    intro V hV
    have vs := mem_powerset.mp hV
    have eqj : (U∪V)∩S j=U := by
      ext P
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hu|hv,hj'⟩
        · exact hu
        · exact (disjoint_left.mp unionDisj hj' (vs hv)).elim
      · intro hu
        exact ⟨Or.inl hu,us hu⟩
    have eqi (i) (hi : i∈ J) : (U∪V)∩S i=V∩S i := by
      ext P
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hu|hv,hii⟩
        · exact (disjoint_left.mp (subdisj i hi) (us hu) hii).elim
        · exact ⟨hv,hii⟩
      · rintro ⟨hv,hii⟩
        exact ⟨Or.inr hv,hii⟩
    rw [prod_insert hj,eqj,prod_congr rfl (fun i hi => congrArg (f i) (eqi i hi))]

set_option maxHeartbeats 4000000 in
theorem alternating_event_expansion {ι : Type*} [DecidableEq ι] (s active : Finset ι) (k : ℕ) :
    (∑ j∈ range k,(-1:ℝ)^j*((s∩active).card.choose j:ℝ)) =
      ∑ A∈ s.powerset, if A.card< k ∧ A⊆ active then (-1:ℝ)^A.card else 0 := by
  classical
  let F := s.powerset.filter (fun A => A.card< k ∧ A⊆ active)
  have map (A : Finset ι) (hA : A∈ F) : A.card ∈ range k :=
    mem_range.mpr (mem_filter.mp hA).2.1
  rw [←sum_filter]
  change _ = ∑ A∈ F,(-1:ℝ)^A.card
  rw [←sum_fiberwise_of_maps_to (t:=range k) map]
  apply sum_congr rfl
  intro j hj
  have E : F.filter (fun A => A.card=j)=(s∩active).powersetCard j := by
    ext A
    simp only [F,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,_,ha⟩,hd⟩
      exact ⟨subset_inter hs ha,hd⟩
    · rintro ⟨hsa,hd⟩
      exact ⟨⟨hsa.trans inter_subset_left,hd ▸ mem_range.mp hj,hsa.trans inter_subset_right⟩,hd⟩
  rw [E]
  calc
    _ = ∑ _A∈(s∩active).powersetCard j,(-1:ℝ)^j := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro A hA
      rw [(mem_powersetCard.mp hA).2]

set_option maxHeartbeats 4000000 in
theorem expand_bin_events {ι κ : Type*} [DecidableEq ι] (J : Finset κ) (S : κ→Finset ι)
    (disj : ∀ i∈ J, ∀ j∈ J, i≠j → Disjoint (S i) (S j))
    (f : κ→Finset ι→ℝ) (active : Finset ι) :
    (∏ j∈ J, ∑ U∈(S j).powerset, if U⊆ active then f j U else 0) =
      ∑ A∈(J.biUnion S).powerset,
        if A⊆ active then (∏ j∈ J,f j (A∩S j)) else 0 := by
  classical
  rw [expand_bins J S disj]
  apply sum_congr rfl
  intro A hA
  by_cases ha : A⊆ active
  · rw [ite_eq_left ha]
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_left (inter_subset_left.trans ha)]
  · rw [ite_eq_right ha]
    obtain ⟨x,hx,hna⟩ := Set.not_subset.mp ha
    have hx' : x∈ J.biUnion S := (mem_powerset.mp hA) hx
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx'
    apply prod_eq_zero hi
    rw [ite_eq_right]
    intro hh
    exact hna (hh (mem_inter.mpr ⟨hx,hxi⟩))

set_option maxHeartbeats 4000000 in
theorem expand_bin_moments {ι κ : Type*} [DecidableEq ι] (J : Finset κ) (S : κ→Finset ι)
    (disj : ∀ i∈ J, ∀ j∈ J, i≠j → Disjoint (S i) (S j))
    (f : κ→Finset ι→ℝ) (p : ι→ℝ) :
    (∏ j∈ J, ∑ U∈(S j).powerset, f j U*(∏ i∈ U,p i)) =
      ∑ A∈(J.biUnion S).powerset,
        (∏ j∈ J,f j (A∩S j))*(∏ i∈ A,p i) := by
  classical
  rw [expand_bins J S disj]
  apply sum_congr rfl
  intro A ha
  rw [prod_mul_distrib]
  congr 1
  have cover : J.biUnion (fun j => A∩S j)=A := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,hh⟩ := mem_biUnion.mp hi
      exact (mem_inter.mp hh).1
    · intro hi
      obtain ⟨j,hj,hs⟩ := mem_biUnion.mp ((mem_powerset.mp ha) hi)
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hi,hs⟩⟩
  rw [←prod_biUnion (fun i hi j hj hne =>
    (disj i hi j hj hne).mono inter_subset_right inter_subset_right),cover]

end SuperPolyChar2.Part52BinExpansion

end Part52BinExpansion

-- Adapted for this bundle from SuperPolyChar2.Part53ConductorFilter. See entry for licenses and changes.
section Part53ConductorFilter
namespace SuperPolyChar2.Part53ConductorFilter
open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem translation_vanish {G : Type*} [Group G] [Fintype G]
    (f : G→ℂ) (g : G) (z : ℂ) (hn : z≠1)
    (e : ∀ x, f (x*g)=z*f x) :
    ∑ x, f x = 0 := by
  have h : (∑ x, f x) = z*(∑ x, f x) := by
    rw [mul_sum]
    simp_rw [←e]
    exact (Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)).symm
  have h' : (z-1)*(∑ x, f x)=0 := by
    rw [sub_mul,one_mul,←h,sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hn)

end SuperPolyChar2.Part53ConductorFilter

end Part53ConductorFilter

-- Adapted for this bundle from SuperPolyChar2.Part53ExceptionalGate. See entry for licenses and changes.
section Part53ExceptionalGate
namespace SuperPolyChar2.Part53ExceptionalGate

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem half_lower {x y : ℝ} (h : x^2+y^2<1) :
    -(1/2:ℝ) ≤ (1-x)/((1-x)^2+y^2)-1 := by
  have X : x<1 := by nlinarith [sq_nonneg y, sq_nonneg (x-1)]
  have D : 0<(1-x)^2+y^2 := by positivity
  have B : (1/2:ℝ)*((1-x)^2+y^2) ≤ 1-x := by nlinarith
  linarith only [(le_div_iff₀ D).mpr B]

set_option maxHeartbeats 4000000 in
theorem near_axis {s x y : ℝ} (sp : 0< s)
    (hx : s≤1-x) (HX : 1-x≤(102/100:ℝ)*s) (hy : |y|≤ s/4) :
    (9/10:ℝ)/s-1 ≤ (1-x)/((1-x)^2+y^2)-1 := by
  have D : 0<(1-x)^2+y^2 := by
    have X : 0<1-x := sp.trans_le hx
    positivity
  rw [sub_le_sub_iff_right]
  apply (div_le_div_iff₀ sp D).mpr
  have XX := pow_le_pow_left₀ (show 0≤1-x by linarith) HX 2
  have YY := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at YY
  have SX := mul_le_mul_of_nonneg_right hx sp.le
  nlinarith only [XX,YY,SX,sq_nonneg s]

set_option maxHeartbeats 4000000 in
theorem rotated_principal {s R c : ℝ} (sp : 0< s)
    (hR : R=1-s) (Rlo : (999/1000:ℝ)≤ R) (hc : s^2/10≤ c) :
    ((1-R^2)/(s^2+R*c)-1)/2 ≤ (92/100:ℝ)/s := by
  have cp : 0≤ c := (by positivity : 0≤ s^2/10).trans hc
  have Rp : 0≤ R := by linarith
  have D : 0< s^2+R*c := by positivity
  have HD : (10999/10000:ℝ)*s^2≤ s^2+R*c := by
    have H := mul_le_mul Rlo hc (by positivity : 0≤ s^2/10) Rp
    nlinarith only [H]
  have HN : 1-R^2≤2*s := by rw [hR]; nlinarith [sq_nonneg s]
  have B : (1-R^2)*s ≤ (184/100:ℝ)*(s^2+R*c) := by
    nlinarith only [mul_le_mul_of_nonneg_right HN sp.le,HD,sq_nonneg s]
  have F := (div_le_div_iff₀ D sp).mpr B
  have ep : (184/100:ℝ)/s=2*((92/100:ℝ)/s) := by ring
  rw [ep] at F
  linarith only [F]

set_option maxHeartbeats 4000000 in
theorem two_roots_impossible {D s v w : ℝ} (D1 : 1≤ D)
    (hs : s=1/(1000*D))
    (hv : (9/10:ℝ)/s-1≤ v) (hw : (9/10:ℝ)/s-1≤ w)
    (pole : v+w≤1/s+6*D+1) : False := by
  have d0 : D≠0 := by linarith
  have h : 1/s=1000*D := by rw [hs]; field_simp
  have ev : (9/10:ℝ)/s=(9/10:ℝ)*(1/s) := by ring
  rw [ev,h] at hv hw
  rw [h] at pole
  linarith only [D1,hv,hw,pole]

set_option maxHeartbeats 4000000 in
theorem wide_root_impossible {D s v : ℝ} (D1 : 1≤ D)
    (hs : s=1/(1000*D))
    (hv : (99/100:ℝ)/s-1≤ v)
    (pole : 4*v≤3/s+(92/100:ℝ)/s+3*D+1) : False := by
  have d0 : D≠0 := by linarith
  have h : 1/s=1000*D := by rw [hs]; field_simp
  simp only [div_eq_mul_inv,one_mul] at h hv pole
  rw [h] at hv pole
  linarith only [D1,hv,pole]

variable {I : Type*} [Fintype I]

set_option maxHeartbeats 4000000 in
theorem fourth_mass (a : I→ℝ) {r : ℝ}
    (non : ∀ j, 0≤ a j) (sup : ∀ j, a j≤ r) (mass : ∑ j, (a j)^2≤1) :
    ∑ j, (a j)^4≤ r^2 := by
  calc
    _ ≤ ∑ j, r^2 * (a j)^2 := by
      apply sum_le_sum
      intro j _
      rw [show (a j)^4=(a j)^2*(a j)^2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (non j) (sup j) _) (by positivity)
    _ = r^2*(∑ j,(a j)^2) := by rw [mul_sum]
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left mass (sq_nonneg r)

end SuperPolyChar2.Part53ExceptionalGate

end Part53ExceptionalGate

-- Adapted for this bundle from SuperPolyChar2.Part39aWitnessVariance. See entry for licenses and changes.
section Part39aWitnessVariance
open scoped BigOperators
open Finset

namespace SuperPolyChar2.Part39a

set_option maxHeartbeats 4000000 in
noncomputable def wAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

variable {α ι : Type*} [Fintype α] [Fintype ι]

set_option maxHeartbeats 4000000 in
private theorem mean_const [Nonempty α] (c : ℝ) : wAvg (fun _ : α => c) = c := by
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp [wAvg, nsmul_eq_mul, hp.ne']

set_option maxHeartbeats 4000000 in
private theorem mean_add (f g : α → ℝ) :
    wAvg (fun x => f x + g x) = wAvg f + wAvg g := by
  simp [wAvg, Finset.sum_add_distrib, add_div]

set_option maxHeartbeats 4000000 in
private theorem mean_sub (f g : α → ℝ) :
    wAvg (fun x => f x - g x) = wAvg f - wAvg g := by
  simp [wAvg, Finset.sum_sub_distrib, sub_div]

set_option maxHeartbeats 4000000 in
private theorem mean_scale (c : ℝ) (f : α → ℝ) :
    wAvg (fun x => c * f x) = c * wAvg f := by
  unfold wAvg
  rw [← Finset.mul_sum]
  ring

set_option maxHeartbeats 4000000 in
private theorem mean_sum (g : ι → α → ℝ) :
    wAvg (fun x => ∑ i, g i x) = ∑ i, wAvg (g i) := by
  unfold wAvg
  rw [Finset.sum_comm, Finset.sum_div]

variable [Nonempty α]

set_option maxHeartbeats 4000000 in
private theorem mean_sq_corr_le (f R : α → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |wAvg (fun x => R x * f x)| ≤ Real.sqrt (wAvg (fun x => R x ^ 2)) := by
  classical
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hf' : ∑ x, (f x) ^ 2 ≤ (Fintype.card α : ℝ) := by
    calc
      _ ≤ ∑ _x : α, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [← sq_abs]
        nlinarith [hf x, abs_nonneg (f x)]
      _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) R f
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_left hf'
    (Finset.sum_nonneg fun x _ => sq_nonneg (R x)))
  have hs : (wAvg (fun x => R x * f x)) ^ 2 ≤ wAvg (fun x => R x ^ 2) := by
    unfold wAvg
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hp) hp]
    nlinarith only [mul_le_mul_of_nonneg_right hcs' hp.le]
  have hn : 0 ≤ wAvg (fun x => R x ^ 2) := le_trans (sq_nonneg _) hs
  nlinarith only [hs, sq_abs (wAvg (fun x => R x * f x)),
    Real.sq_sqrt hn, Real.sqrt_nonneg (wAvg (fun x => R x ^ 2))]

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
private theorem centered_moment (Y : ι → α → ℝ) {u : ℝ}
    (hm : ∀ i, wAvg (Y i) = u) (i j : ι) :
    wAvg (fun x => (Y i x - u) * (Y j x - u)) =
      wAvg (fun x => Y i x * Y j x) - u ^ 2 := by
  have he : (fun x => (Y i x - u) * (Y j x - u)) =
      (fun x => ((Y i x * Y j x - u * Y i x) - u * Y j x) + u ^ 2) := by
    funext x
    ring
  rw [he, mean_add, mean_sub, mean_sub, mean_scale, mean_scale, mean_const, hm i, hm j]
  ring

set_option maxHeartbeats 4000000 in
theorem witness_sum_variance (Y : ι → α → ℝ) {u V : ℝ}
    (hm : ∀ i, wAvg (Y i) = u)
    (hmix : ∀ i j, i ≠ j → wAvg (fun x => Y i x * Y j x) = u ^ 2)
    (hdiag : ∀ i, wAvg (fun x => Y i x ^ 2) ≤ V) :
    wAvg (fun x => (∑ i, (Y i x - u)) ^ 2) ≤ (Fintype.card ι : ℝ) * V := by
  classical
  have he : (fun x => (∑ i, (Y i x - u)) ^ 2) =
      (fun x => ∑ i, ∑ j, (Y i x - u) * (Y j x - u)) := by
    funext x
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he, mean_sum]
  calc
    _ ≤ ∑ _i : ι, V := Finset.sum_le_sum fun i _ => by
      rw [mean_sum, Finset.sum_eq_single i, centered_moment Y hm i i]
      · have hd := hdiag i
        simp only [sq] at hd
        linarith only [hd, sq_nonneg u]
      · intro j _ hji
        rw [centered_moment Y hm, hmix i j (Ne.symm hji), sub_self]
      · simp
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
theorem abs_mean_le_of_witness_moments [Nonempty ι]
    (Y : ι → α → ℝ) (f : α → ℝ) {u V B : ℝ} (hu : 0 < u)
    (hm : ∀ i, wAvg (Y i) = u)
    (hmix : ∀ i j, i ≠ j → wAvg (fun x => Y i x * Y j x) = u ^ 2)
    (hdiag : ∀ i, wAvg (fun x => Y i x ^ 2) ≤ V)
    (hf : ∀ x, |f x| ≤ 1)
    (hweighted : ∀ i, |wAvg (fun x => Y i x * f x)| ≤ B) :
    |wAvg f| ≤ B / u + Real.sqrt (V / ((Fintype.card ι : ℝ) * u ^ 2)) := by
  classical
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι)
  have hNu : 0 < N * u := mul_pos hN hu
  let R : α → ℝ := fun x => (N*u)⁻¹ * ∑ i, (Y i x - u)
  have hvar : wAvg (fun x => R x ^ 2) ≤ V / (N * u ^ 2) := by
    simp only [R, mul_pow]
    rw [mean_scale]
    have hb := mul_le_mul_of_nonneg_left (witness_sum_variance Y hm hmix hdiag)
      (sq_nonneg ((N*u)⁻¹))
    refine hb.trans_eq ?_
    change ((N*u)⁻¹)^2 * (N*V) = V / (N*u^2)
    field_simp
  have herr := (mean_sq_corr_le f R hf).trans (Real.sqrt_le_sqrt hvar)
  have he : (fun x => (N*u)⁻¹ * ∑ i, Y i x * f x) = (fun x => f x + R x * f x) := by
    funext x
    simp only [R, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul]
    change _ = f x + ((N*u)⁻¹ * ((∑ i, Y i x) - N*u)) * f x
    field_simp
    ring
  have hb : |∑ i, wAvg (fun x => Y i x * f x)| ≤ N * B := by
    calc
      _ ≤ ∑ i, |wAvg (fun x => Y i x * f x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => hweighted i
      _ = _ := by simp [N, nsmul_eq_mul]
  have hsum : |wAvg f + wAvg (fun x => R x * f x)| ≤ B / u := by
    rw [← mean_add, ← he, mean_scale, mean_sum, abs_mul, abs_of_pos (inv_pos.mpr hNu)]
    refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hNu.le)).trans_eq ?_
    field_simp
  calc
    |wAvg f| = |(wAvg f + wAvg (fun x => R x * f x)) - wAvg (fun x => R x * f x)| := by
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hsum herr)

end SuperPolyChar2.Part39a

end Part39aWitnessVariance

-- Adapted for this bundle from SuperPolyChar2.Part56NativeKummerPrimitive. See entry for licenses and changes.
section Part56NativeKummerPrimitive
namespace SuperPolyChar2.Part56NativeKummerPrimitive

open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
noncomputable def symPair (a b c d : K[X]) : Fin 3 → K[X] :=
  ![a*c,a*d+b*c,b*d]

set_option maxHeartbeats 4000000 in
noncomputable def output (W : WeierstrassCurve K) (v : Fin 3 → K[X]) :
    Fin 3 → K[X] :=
  fun i => ((W.map (C : K →+* K[X])).addSubMap i).eval v

set_option maxHeartbeats 4000000 in
private theorem coprime_prime_exclusion {p a b : K[X]} (hp : Prime p) (h : IsCoprime a b)
    (ha : p ∣ a) (hb : p ∣ b) : False := by
  obtain ⟨u,v,e⟩ := h
  have H : p ∣ (1:K[X]) := e ▸ dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  exact hp.not_isUnit (isUnit_of_dvd_one H)

set_option maxHeartbeats 4000000 in
theorem symPair_no_common_prime (a b c d : K[X]) (h : IsCoprime a b)
    (j : IsCoprime c d) {p : K[X]} (hp : Prime p) :
    ¬ ∀ i, p ∣ symPair a b c d i := by
  intro H
  have ac : p ∣ a*c := H 0
  have bd : p ∣ b*d := H 2
  have mid : p ∣ a*d+b*c := H 1
  rcases hp.dvd_mul.mp ac with ha|hc
  · have hb : ¬ p ∣ b := fun hb => coprime_prime_exclusion hp h ha hb
    have hd := (hp.dvd_mul.mp bd).resolve_left hb
    have bcp : p ∣ b*c := by
      simpa only [add_sub_cancel_left] using dvd_sub mid (dvd_mul_of_dvd_left ha d)
    have hc' := (hp.dvd_mul.mp bcp).resolve_left hb
    exact coprime_prime_exclusion hp j hc' hd
  · have hd : ¬ p ∣ d := fun hd => coprime_prime_exclusion hp j hc hd
    have hb := (hp.dvd_mul.mp bd).resolve_right hd
    have adp : p ∣ a*d := by
      simpa only [add_sub_cancel_right] using dvd_sub mid (dvd_mul_of_dvd_right hc b)
    have ha := (hp.dvd_mul.mp adp).resolve_right hd
    exact coprime_prime_exclusion hp h ha hb

set_option maxHeartbeats 4000000 in
theorem output_prime_pullback (W : WeierstrassCurve K) [W.IsElliptic]
    (v : Fin 3 → K[X]) {p : K[X]} (hp : Prime p)
    (H : ∀ i, p ∣ output W v i) : ∀ i, p ∣ v i := by
  intro i
  let W' := W.map (C : K →+* K[X])
  have E := WeierstrassCurve.addSubMapCoeff_condition W' v i
  have d : p ∣ (v i)^4 := by
    rw [←E]
    exact dvd_sum (fun j _ => dvd_mul_of_dvd_right (H j) _)
  exact hp.dvd_of_dvd_pow d

set_option maxHeartbeats 4000000 in
theorem output_symPair_no_common_prime (W : WeierstrassCurve K) [W.IsElliptic]
    (a b c d : K[X]) (h : IsCoprime a b) (j : IsCoprime c d)
    {p : K[X]} (hp : Prime p) :
    ¬ ∀ i, p ∣ output W (symPair a b c d) i :=
  fun H => symPair_no_common_prime a b c d h j hp (output_prime_pullback W _ hp H)

set_option maxHeartbeats 4000000 in
def pairDegree (a b : K[X]) : ℕ := max a.natDegree b.natDegree

set_option maxHeartbeats 4000000 in
def tripleDegree (v : Fin 3 → K[X]) : ℕ :=
  max (v 0).natDegree (max (v 1).natDegree (v 2).natDegree)

set_option maxHeartbeats 4000000 in
private theorem pair_has_max {a b : K[X]} (h : a ≠ 0 ∨ b ≠ 0) :
    (a ≠ 0 ∧ a.natDegree=pairDegree a b) ∨
      (b ≠ 0 ∧ b.natDegree=pairDegree a b) := by
  by_cases a0 : a=0
  · have bn := h.resolve_left (not_not_intro a0)
    exact Or.inr ⟨bn,by simp [pairDegree,a0]⟩
  · by_cases b0 : b=0
    · exact Or.inl ⟨a0,by simp [pairDegree,b0]⟩
    · rcases le_total a.natDegree b.natDegree with e|e
      · exact Or.inr ⟨b0,(max_eq_right e).symm⟩
      · exact Or.inl ⟨a0,(max_eq_left e).symm⟩

set_option maxHeartbeats 4000000 in
private theorem leading_sum (a b : K[X]) {n : ℕ} (ha : a.natDegree=n)
    (hb : b=0 ∨ b.natDegree< n) : (a+b).natDegree=n := by
  rcases hb with h|h
  · simpa [h] using ha
  · rw [natDegree_add_eq_left_of_natDegree_lt (ha ▸ h),ha]

set_option maxHeartbeats 4000000 in
theorem symPair_degree (a b c d : K[X]) (h : a ≠ 0 ∨ b ≠ 0) (j : c ≠ 0 ∨ d ≠ 0) :
    tripleDegree (symPair a b c d) = pairDegree a b + pairDegree c d := by
  let n := pairDegree a b
  let m := pairDegree c d
  have A : a.natDegree≤ n := le_max_left _ _
  have B : b.natDegree≤ n := le_max_right _ _
  have C : c.natDegree≤ m := le_max_left _ _
  have D : d.natDegree≤ m := le_max_right _ _
  change max (a*c).natDegree (max (a*d+b*c).natDegree (b*d).natDegree)=n+m
  apply le_antisymm
  · exact max_le (natDegree_mul_le_of_le A C)
      (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le_of_le A D) (natDegree_mul_le_of_le B C)))
        (natDegree_mul_le_of_le B D))
  · rcases pair_has_max h with ⟨a0,e⟩|⟨b0,e⟩ <;>
      rcases pair_has_max j with ⟨c0,g⟩|⟨d0,g⟩
    · have H : (a*c).natDegree=n+m := by rw [natDegree_mul a0 c0,e,g]
      rw [←H]
      exact le_max_left _ _
    · by_cases bTop : b ≠ 0 ∧ b.natDegree=n
      · have H : (b*d).natDegree=n+m := by rw [natDegree_mul bTop.1 d0,bTop.2,g]
        rw [←H]
        exact (le_max_right _ _).trans (le_max_right _ _)
      · have ad : (a*d).natDegree=n+m := by rw [natDegree_mul a0 d0,e,g]
        have bc : b*c=0 ∨ (b*c).natDegree< n+m := by
          by_cases bn : b=0
          · simp [bn]
          · have bl : b.natDegree< n := lt_of_le_of_ne B (fun eq => bTop ⟨bn,eq⟩)
            exact Or.inr (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le bl C))
        rw [←leading_sum _ _ ad bc]
        exact (le_max_left _ _).trans (le_max_right _ _)
    · by_cases aTop : a ≠ 0 ∧ a.natDegree=n
      · have H : (a*c).natDegree=n+m := by rw [natDegree_mul aTop.1 c0,aTop.2,g]
        rw [←H]
        exact le_max_left _ _
      · have bc : (b*c).natDegree=n+m := by rw [natDegree_mul b0 c0,e,g]
        have ad : a*d=0 ∨ (a*d).natDegree< n+m := by
          by_cases an : a=0
          · simp [an]
          · have al : a.natDegree< n := lt_of_le_of_ne A (fun eq => aTop ⟨an,eq⟩)
            exact Or.inr (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le al D))
        have E := leading_sum _ _ bc ad
        rw [add_comm] at E
        rw [←E]
        exact (le_max_left _ _).trans (le_max_right _ _)
    · have H : (b*d).natDegree=n+m := by rw [natDegree_mul b0 d0,e,g]
      rw [←H]
      exact (le_max_right _ _).trans (le_max_right _ _)

set_option maxHeartbeats 4000000 in
def ordinaryCurve (c : K) : WeierstrassCurve K := ⟨1,0,0,0,c⟩

section CharTwo

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem ordinary_output (c : K) (v : Fin 3 → K[X]) :
    output (ordinaryCurve c) v =
      ![(v 0)^2+C c*(v 2)^2,(v 0)*(v 2),(v 1)^2] := by
  have h2 : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  have h4 : (4:K[X])=0 := by linear_combination 2*h2
  funext i
  fin_cases i <;> simp [output,ordinaryCurve,WeierstrassCurve.map,WeierstrassCurve.addSubMap,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,
    h2,h4,CharTwo.neg_eq,sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
theorem ordinary_output_degree (c : K) (hc : c ≠ 0) (v : Fin 3 → K[X]) :
    tripleDegree (output (ordinaryCurve c) v)=2*tripleDegree v := by
  let a := v 0
  let b := v 1
  let d := v 2
  let n := max a.natDegree (max b.natDegree d.natDegree)
  have A : a.natDegree≤ n := le_max_left _ _
  have B : b.natDegree≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have D : d.natDegree≤ n := (le_max_right _ _).trans (le_max_right _ _)
  rw [ordinary_output]
  change max (a^2+C c*d^2).natDegree (max (a*d).natDegree (b^2).natDegree)=2*n
  have da : (a^2).natDegree=2*a.natDegree := natDegree_pow a 2
  have db : (b^2).natDegree=2*b.natDegree := natDegree_pow b 2
  have dd : (C c*d^2).natDegree=2*d.natDegree := by rw [natDegree_C_mul hc,natDegree_pow]
  apply le_antisymm
  · refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (max_le ?_ ?_)
    · omega
    · omega
    · exact natDegree_mul_le_of_le A D |>.trans (by omega)
    · omega
  · by_cases n0 : n=0
    · simp [n0]
    · by_cases bn : b.natDegree=n
      · have H : (b^2).natDegree = 2*n := by rw [db,bn]
        rw [←H]
        exact (le_max_right _ _).trans (le_max_right _ _)
      · have bLt := lt_of_le_of_ne B bn
        by_cases nad : a.natDegree=d.natDegree
        · have e : a.natDegree=n := by
            dsimp [n] at bLt ⊢
            omega
          have a0 : a≠0 := fun h => n0 (by simpa [h] using e.symm)
          have d0 : d≠0 := fun h => n0 (by simpa [h] using e.symm.trans nad)
          have h : (a*d).natDegree=2*n := by rw [natDegree_mul a0 d0,←nad,e]; omega
          rw [←h]
          exact (le_max_left _ _).trans (le_max_right _ _)
        · rcases lt_or_gt_of_ne nad with ad|da'
          · have dn : d.natDegree=n := by dsimp [n] at bLt ⊢; omega
            have H : (a^2).natDegree<(C c*d^2).natDegree := by rw [da,dd]; omega
            have E : (a^2+C c*d^2).natDegree=2*n := by
              rw [add_comm,natDegree_add_eq_left_of_natDegree_lt H,dd,dn]
            rw [←E]
            exact le_max_left _ _
          · have an : a.natDegree=n := by dsimp [n] at bLt ⊢; omega
            have H : (C c*d^2).natDegree<(a^2).natDegree := by rw [da,dd]; omega
            have E : (a^2+C c*d^2).natDegree=2*n := by
              rw [natDegree_add_eq_left_of_natDegree_lt H,da,an]
            rw [←E]
            exact le_max_left _ _

end CharTwo

end SuperPolyChar2.Part56NativeKummerPrimitive

end Part56NativeKummerPrimitive

-- Adapted for this bundle from SuperPolyChar2.Part56NativeKummerScalar. See entry for licenses and changes.
section Part56NativeKummerScalar
namespace SuperPolyChar2.Part56NativeKummerScalar

open Polynomial Part56NativeKummerPrimitive
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra (RatFunc K) L]

set_option maxHeartbeats 4000000 in
def Primitive (v : Fin 3 → K[X]) : Prop :=
  ∀ p : K[X], Prime p → ¬∀ i, p ∣ v i

set_option maxHeartbeats 4000000 in
private theorem isUnit_of_dvd_primitive {v : Fin 3 → K[X]} (h : Primitive v)
    {M : K[X]} (M0 : M ≠ 0) (div : ∀ i, M∣v i) : IsUnit M := by
  by_contra n
  obtain ⟨P,pi,pd⟩ := WfDvdMonoid.exists_irreducible_factor n M0
  exact h P pi.prime (fun i => pd.trans (div i))

set_option maxHeartbeats 4000000 in
private theorem degree_units_mul (U a : K[X]) (h : IsUnit U) :
    (U*a).natDegree=a.natDegree := by
  by_cases a0 : a=0
  · simp [a0]
  · rw [natDegree_mul h.ne_zero a0,natDegree_eq_zero_of_isUnit h,zero_add]

set_option maxHeartbeats 4000000 in
theorem degree_eq_of_primitive_cleared
    (f g : Fin 3 → K[X]) (hf : Primitive f) (hg : Primitive g)
    {U V : K[X]} (U0 : U≠0) (V0 : V≠0) (cop : IsCoprime U V)
    (eq : ∀ i, V*f i=U*g i) :
    tripleDegree f=tripleDegree g := by
  have Ud : ∀ i, U∣f i := fun i => cop.dvd_of_dvd_mul_left (eq i ▸ dvd_mul_right U (g i))
  have Vd : ∀ i, V∣g i := fun i => cop.symm.dvd_of_dvd_mul_left ((eq i).symm ▸ dvd_mul_right V (f i))
  have u := isUnit_of_dvd_primitive hf U0 Ud
  have v := isUnit_of_dvd_primitive hg V0 Vd
  have coord i : (f i).natDegree=(g i).natDegree := by
    rw [← degree_units_mul V _ v,eq,degree_units_mul U _ u]
  simp only [tripleDegree,coord]

set_option maxHeartbeats 4000000 in
theorem degree_eq_of_primitive_proportional
    (f g : Fin 3 → K[X]) (hf : Primitive f) (hg : Primitive g)
    (s : RatFunc K) (s0 : s≠0)
    (eq : ∀ i, algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (f i)) =
      algebraMap (RatFunc K) L s *
        algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (g i))) :
    tripleDegree f=tripleDegree g := by
  let E := algebraMap K[X] (RatFunc K)
  let I := algebraMap (RatFunc K) L
  have eqF (i) : E (f i) = s * E (g i) := by
    apply I.injective
    simpa only [map_mul] using eq i
  refine degree_eq_of_primitive_cleared f g hf hg
    (RatFunc.num_ne_zero s0) (RatFunc.denom_ne_zero s) (RatFunc.isCoprime_num_denom s) ?_
  intro i
  apply RatFunc.algebraMap_injective K
  change E (s.denom*f i)=E (s.num*g i)
  have d0 : E s.denom ≠ 0 := fun h => RatFunc.denom_ne_zero s (RatFunc.algebraMap_injective K (h.trans (map_zero E).symm))
  have H : E s.denom*s=E s.num := by
    calc _ = E s.denom * (E s.num / E s.denom) :=
           congrArg (fun x => E s.denom*x) (RatFunc.num_div_denom s).symm
         _ = _ := by field_simp
  rw [map_mul,map_mul,eqF,←mul_assoc,H]

set_option maxHeartbeats 4000000 in
theorem degree_eq_of_primitive_proportional_extension
    (f g : Fin 3 → K[X]) (hf : Primitive f) (hg : Primitive g)
    (s : L) (s0 : s≠0)
    (eq : ∀ i, algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (f i)) =
      s * algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (g i))) :
    tripleDegree f=tripleDegree g := by
  let E := algebraMap K[X] (RatFunc K)
  let I := algebraMap (RatFunc K) L
  have ex : ∃ i, g i ≠ 0 := by
    by_contra! h
    exact hg X prime_X (fun i => (h i) ▸ dvd_zero _)
  obtain ⟨i,gi⟩ := ex
  let w := E (f i)/E (g i)
  have d0 : I (E (g i)) ≠ 0 := fun h => gi
    (RatFunc.algebraMap_injective K (I.injective (h.trans (map_zero I).symm) |>.trans (map_zero E).symm))
  have F : I w=s := by
    unfold w
    rw [map_div₀ I,eq i,mul_div_cancel_right₀ _ d0]
  have w0 : w≠0 := fun h => s0 (by rw [←F,h,map_zero])
  apply degree_eq_of_primitive_proportional (L:=L) f g hf hg w w0
  intro j
  rw [show algebraMap (RatFunc K) L w=s from F]
  exact eq j

set_option maxHeartbeats 4000000 in
private theorem coprime_nonzero_pair {a b : K[X]} (h : IsCoprime a b) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra! H
  obtain ⟨u,v,e⟩ := h
  simp [H.1,H.2] at e

set_option maxHeartbeats 4000000 in
theorem baseField_parallelogram_of_projective_identity [CharP K 2]
    (c : K) (hc : c ≠ 0) [(ordinaryCurve c).IsElliptic]
    (a b d e ap bp am bm : K[X])
    (h : IsCoprime a b) (j : IsCoprime d e)
    (hp : IsCoprime ap bp) (hm : IsCoprime am bm)
    (s : L) (s0 : s≠0)
    (eq : ∀ i,
       algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
         (output (ordinaryCurve c) (symPair a b d e) i)) =
       s * algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
         (symPair ap bp am bm i))) :
    pairDegree ap bp+pairDegree am bm=2*(pairDegree a b+pairDegree d e) := by
  have hf : Primitive (output (ordinaryCurve c) (symPair a b d e)) :=
    fun _ hx => output_symPair_no_common_prime _ _ _ _ _ h j hx
  have hg : Primitive (symPair ap bp am bm) :=
    fun _ hx => symPair_no_common_prime _ _ _ _ hp hm hx
  have H := degree_eq_of_primitive_proportional_extension _ _ hf hg s s0 eq
  rw [ordinary_output_degree c hc,
    symPair_degree a b d e (coprime_nonzero_pair h) (coprime_nonzero_pair j),
    symPair_degree ap bp am bm (coprime_nonzero_pair hp) (coprime_nonzero_pair hm)] at H
  exact H.symm

end SuperPolyChar2.Part56NativeKummerScalar

end Part56NativeKummerScalar


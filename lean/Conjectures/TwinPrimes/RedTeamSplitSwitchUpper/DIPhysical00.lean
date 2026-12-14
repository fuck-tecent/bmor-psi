import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.DITail.SquareTail
section
namespace Erdos287.DITail

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
theorem square_reciprocal_tail (H : ℕ) (hH : 0 < H) :
    (∑' h : {h : ℤ // H < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) ≤ 2 / H := by
  apply Real.tsum_le_of_sum_le (fun _ ↦ by positivity)
  intro S
  let M := max H (S.sup (fun h ↦ h.val.natAbs))
  have hmaps : ∀ h ∈ S, h.val.natAbs ∈ Ioc H M := by
    intro h hh
    exact mem_Ioc.mpr ⟨h.property, (le_sup (f := fun h ↦ h.val.natAbs) hh).trans (le_max_right _ _)⟩
  have hfiber (n : ℕ) : (S.filter (fun h ↦ h.val.natAbs = n)).card ≤ 2 := by
    calc
      _ ≤ ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card := by
        apply card_le_card_of_injOn (fun h ↦ h.val)
        · intro h hh
          have hab := (mem_filter.mp hh).2
          have he : h.val.natAbs = ((n : ℤ)).natAbs := by simpa using hab
          rcases Int.natAbs_eq_natAbs_iff.mp he with he | he <;> simp [he]
        · exact fun _ _ _ _ hh ↦ Subtype.ext hh
      _ ≤ 2 := card_le_two
  calc
    _ = ∑ h ∈ S, ((h.val.natAbs : ℝ) ^ 2)⁻¹ := by
      apply sum_congr rfl
      intro h hh
      simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    _ = ∑ n ∈ Ioc H M, ∑ _h ∈ S with _h.val.natAbs = n, ((n : ℝ) ^ 2)⁻¹ :=
      (sum_fiberwise_of_maps_to' hmaps (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)).symm
    _ ≤ ∑ n ∈ Ioc H M, 2 * ((n : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum
      intro n hn
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber n) (by positivity)
    _ = 2 * (∑ n ∈ Ioc H M, ((n : ℝ) ^ 2)⁻¹) := (mul_sum _ _ _).symm
    _ ≤ 2 * ((H : ℝ)⁻¹ - (M : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hH.ne' (le_max_left _ _)) (by norm_num)
    _ ≤ 2 / H := by
      rw [div_eq_mul_inv]
      nlinarith [show 0 ≤ (M : ℝ)⁻¹ by positivity]

set_option maxHeartbeats 2600000 in
theorem real_square_reciprocal_tail {T : ℝ} (hT : 2 ≤ T) :
    (∑' h : {h : ℤ // ⌊T⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) ≤ 4 / T := by
  have hfloor : 1 ≤ ⌊T⌋₊ := (Nat.one_le_floor_iff T).mpr (by linarith)
  have hT0 : 0 < T := by linarith
  have hfloorR : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast hfloor
  have hhalf : T / 2 ≤ (⌊T⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one T
    linarith
  calc
    _ ≤ 2 / (⌊T⌋₊ : ℝ) := square_reciprocal_tail _ hfloor
    _ ≤ 4 / T := by
      apply (div_le_div_iff₀ hfloorR hT0).mpr
      linarith

end

end Erdos287.DITail
end

-- Adapted from Erdos287.Poisson.Schwartz
section
noncomputable section

open MeasureTheory

open scoped SchwartzMap FourierTransform

namespace Erdos287.Poisson

set_option maxHeartbeats 2600000 in
def dilate (f : 𝓢(ℝ, ℂ)) (q : ℝ) (hq : q ≠ 0) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 q hq)) f

set_option maxHeartbeats 2600000 in
@[simp] theorem dilate_apply (f : 𝓢(ℝ, ℂ)) (q : ℝ) (hq : q ≠ 0) (x : ℝ) :
    dilate f q hq x = f (q * x) := by
  simp [dilate, mul_comm]

set_option maxHeartbeats 2600000 in
def translate (f : 𝓢(ℝ, ℂ)) (a : ℝ) : 𝓢(ℝ, ℂ) :=
  f.compSubConstCLM ℂ (-a)

set_option maxHeartbeats 2600000 in
@[simp] theorem translate_apply (f : 𝓢(ℝ, ℂ)) (a x : ℝ) :
    translate f a x = f (a + x) := by simp [translate, add_comm]

set_option maxHeartbeats 2600000 in
def affine (f : 𝓢(ℝ, ℂ)) (a q : ℝ) (hq : q ≠ 0) : 𝓢(ℝ, ℂ) :=
  dilate (translate f a) q hq

set_option maxHeartbeats 2600000 in
@[simp] theorem affine_apply (f : 𝓢(ℝ, ℂ)) (a q : ℝ) (hq : q ≠ 0) (x : ℝ) :
    affine f a q hq x = f (a + q * x) := by simp [affine]

set_option maxHeartbeats 2600000 in
theorem summable_norm_int (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ ↦ ‖f n‖) := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).norm_left.comp_tendsto Int.tendsto_coe_cofinite)

set_option maxHeartbeats 2600000 in
theorem summable_norm_affine (f : 𝓢(ℝ, ℂ)) (a q : ℝ) (hq : q ≠ 0) :
    Summable (fun n : ℤ ↦ ‖f (a + q * n)‖) := by
  simpa only [affine_apply] using summable_norm_int (affine f a q hq)

set_option maxHeartbeats 2600000 in
theorem fourier_dilate (f : 𝓢(ℝ, ℂ)) {q : ℝ} (hq : 0 < q) (w : ℝ) :
    𝓕 (dilate f q hq.ne') w = q⁻¹ • (𝓕 f) (w / q) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : q * x * (w / q) = x * w := by field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(q * x * (w / q))) • f (q * x) := by
      simp only [dilate_apply, hphase]
    _ = |q⁻¹| • ∫ x : ℝ, Real.fourierChar (-(x * (w / q))) • f x :=
      MeasureTheory.Measure.integral_comp_mul_left
        (fun x : ℝ ↦ Real.fourierChar (-(x * (w / q))) • f x) q
    _ = _ := by rw [abs_of_pos (inv_pos.mpr hq)]

set_option maxHeartbeats 2600000 in
theorem summable_norm_frequency (f : 𝓢(ℝ, ℂ)) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    Summable (fun h : ℤ ↦
      ‖(𝓕 f) ((h : ℝ) / q) * fourier h (a / q : UnitAddCircle)‖) := by
  simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one, zero_add,
    inv_mul_eq_div] using summable_norm_affine (𝓕 f) 0 q⁻¹ (inv_ne_zero hq.ne')

set_option maxHeartbeats 2600000 in
theorem tsum_affine (f : 𝓢(ℝ, ℂ)) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    (∑' n : ℤ, f (a + q * n)) =
      q⁻¹ • ∑' h : ℤ,
        (𝓕 f) ((h : ℝ) / q) * fourier h (a / q : UnitAddCircle) := by
  have harg (n : ℤ) : q * (a / q + (n : ℝ)) = a + q * n := by
    field_simp
  calc
    _ = ∑' n : ℤ, dilate f q hq.ne' (a / q + n) := by simp only [dilate_apply, harg]
    _ = ∑' h : ℤ, 𝓕 (dilate f q hq.ne') h * fourier h (a / q : UnitAddCircle) :=
      (dilate f q hq.ne').tsum_eq_tsum_fourier (a / q)
    _ = _ := by simp_rw [fourier_dilate f hq, smul_mul_assoc, tsum_const_smul'']

set_option maxHeartbeats 2600000 in
def rescale (f : 𝓢(ℝ, ℂ)) (M : ℝ) (hM : M ≠ 0) : 𝓢(ℝ, ℂ) :=
  dilate f M⁻¹ (inv_ne_zero hM)

set_option maxHeartbeats 2600000 in
@[simp] theorem rescale_apply (f : 𝓢(ℝ, ℂ)) (M : ℝ) (hM : M ≠ 0) (x : ℝ) :
    rescale f M hM x = f (x / M) := by simp [rescale, inv_mul_eq_div]

set_option maxHeartbeats 2600000 in
theorem fourier_rescale (f : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (rescale f M hM.ne') w = M • (𝓕 f) (M * w) := by
  simpa only [rescale, inv_inv, div_inv_eq_mul, mul_comm] using
    fourier_dilate f (inv_pos.mpr hM) w

end Erdos287.Poisson
end

-- Adapted from Erdos287.DIZeroFrequency.DivisorMean
section
namespace Erdos287.DIZeroFrequency

noncomputable section

open Finset

open WeightedBV

set_option maxHeartbeats 2600000 in
theorem sum_orderedDivisor_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor (k + 1) n : ℝ)) ≤
      x * (1 + Real.log x) ^ k := by
  have he : (∑ n ∈ Ioc 0 ⌊x⌋₊, orderedDivisor (k + 1) n) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, orderedDivisor k n * (⌊x⌋₊ / n) := by
    change (∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.zeta ^ (k + 1)) n) = _
    rw [pow_succ]
    exact ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum _ _
  calc
    _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor k n : ℝ) * (⌊x⌋₊ / n : ℕ) := by
      exact_mod_cast he
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, x * ((orderedDivisor k n : ℝ) / n) := by
      apply sum_le_sum
      intro n hn
      have hh : ((⌊x⌋₊ / n : ℕ) : ℝ) ≤ x / n :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity))
      calc
        _ ≤ (orderedDivisor k n : ℝ) * (x / n) :=
          mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
        _ = _ := by ring
    _ = x * (∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor k n : ℝ) / n) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_orderedDivisor_div_le_real k hx) (by linarith)

set_option maxHeartbeats 2600000 in
theorem sum_divisor_sq_le_real {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2) ≤ x * (1 + Real.log x) ^ 3 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor 4 n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast divisor_pow_le_ordered 2 (mem_Ioc.mp hn).1
    _ ≤ _ := sum_orderedDivisor_le_real 3 hx

set_option maxHeartbeats 2600000 in
theorem divisor_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact card_mul_le

set_option maxHeartbeats 2600000 in
theorem gcd_sq_le_divisor_sum (n v : ℕ) (hn : 0 < n) :
    (n.gcd v : ℝ) ^ 2 ≤ ∑ d ∈ n.divisors with d ∣ v, (d : ℝ) ^ 2 := by
  have hg : n.gcd v ∈ n.divisors.filter (· ∣ v) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_left _ _, hn.ne'⟩, Nat.gcd_dvd_right _ _⟩
  exact single_le_sum (fun _ _ ↦ sq_nonneg _) hg

set_option maxHeartbeats 2600000 in
theorem sum_multiples_eq (N d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N with d ∣ n, f n) = ∑ m ∈ Ioc 0 (N / d), f (d * m) := by
  classical
  apply sum_bij (fun n _ ↦ n / d)
  · intro n hn
    have hn' := mem_filter.mp hn
    have hnI := mem_Ioc.mp hn'.1
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hn'.2) hd,
      Nat.div_le_div_right hnI.2⟩
  · intro n hn m hm he
    have hnD := (mem_filter.mp hn).2
    have hmD := (mem_filter.mp hm).2
    exact (Nat.mul_div_cancel' hnD).symm.trans
      ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' hmD))
  · intro m hm
    have hm' := mem_Ioc.mp hm
    refine ⟨d * m, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hm'.1, ?_⟩,
      dvd_mul_right _ _⟩, ?_⟩
    · simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hm'.2
    · exact Nat.mul_div_cancel_left m hd
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

set_option maxHeartbeats 2600000 in
theorem sum_divisor_sq_multiples_le (d : ℕ) (hd : 0 < d) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊ with d ∣ n, (n.divisors.card : ℝ) ^ 2) ≤
      (d.divisors.card : ℝ) ^ 2 * (x / d) * (1 + Real.log x) ^ 3 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  by_cases hdx : (d : ℝ) ≤ x
  · have hxd : 1 ≤ x / d := (le_div_iff₀ hdR).mpr (by simpa using hdx)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdiv : x / d ≤ x := (div_le_self (by linarith) hd1)
    calc
      _ = ∑ m ∈ Ioc 0 (⌊x⌋₊ / d), ((d * m).divisors.card : ℝ) ^ 2 := sum_multiples_eq _ _ hd _
      _ ≤ ∑ m ∈ Ioc 0 (⌊x⌋₊ / d),
          (d.divisors.card : ℝ) ^ 2 * (m.divisors.card : ℝ) ^ 2 := by
        apply sum_le_sum
        intro m _
        rw [← mul_pow]
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        exact_mod_cast divisor_card_mul_le d m
      _ = (d.divisors.card : ℝ) ^ 2 *
          (∑ m ∈ Ioc 0 ⌊x / d⌋₊, (m.divisors.card : ℝ) ^ 2) := by
        rw [Nat.floor_div_natCast, mul_sum]
      _ ≤ (d.divisors.card : ℝ) ^ 2 * ((x / d) * (1 + Real.log (x / d)) ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_divisor_sq_le_real hxd) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hxd])
        exact add_le_add (le_refl 1) (Real.log_le_log (by positivity) hdiv)
  · have he : (Ioc 0 ⌊x⌋₊).filter (d ∣ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hn' := mem_filter.mp hn
      have hnI := mem_Ioc.mp hn'.1
      have hdn : d ≤ n := Nat.le_of_dvd hnI.1 hn'.2
      have hnx : (n : ℝ) ≤ x := (show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) from by exact_mod_cast hnI.2).trans (Nat.floor_le (by linarith))
      exact hdx ((by exact_mod_cast hdn : (d : ℝ) ≤ n).trans hnx)
    rw [he, sum_empty]
    positivity

set_option maxHeartbeats 2600000 in
private def divisorWeighted : ArithmeticFunction ℝ where
  toFun n := (n : ℝ) * (n.divisors.card : ℝ) ^ 2
  map_zero' := by simp

set_option maxHeartbeats 2600000 in
theorem sum_divisor_incidence_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ v ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2) ≤
      x ^ 2 * (1 + Real.log x) ^ 3 := by
  have he := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum divisorWeighted ⌊x⌋₊
  rw [show (∑ v ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2) =
      ∑ v ∈ Ioc 0 ⌊x⌋₊, (divisorWeighted * ArithmeticFunction.zeta) v by
      apply sum_congr rfl; intro v _; rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl,
    he]
  calc
    _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, x * (d.divisors.card : ℝ) ^ 2 := by
      apply sum_le_sum
      intro d hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have hh : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / d :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hdR.le)
      change (d : ℝ) * (d.divisors.card : ℝ) ^ 2 * (⌊x⌋₊ / d : ℕ) ≤ _
      calc
        _ ≤ (d : ℝ) * (d.divisors.card : ℝ) ^ 2 * (x / d) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by field_simp
    _ = x * (∑ d ∈ Ioc 0 ⌊x⌋₊, (d.divisors.card : ℝ) ^ 2) := (mul_sum _ _ _).symm
    _ ≤ x * (x * (1 + Real.log x) ^ 3) :=
      mul_le_mul_of_nonneg_left (sum_divisor_sq_le_real hx) (by linarith)
    _ = _ := by ring

set_option maxHeartbeats 2600000 in
theorem sum_gcd_sq_divisor_sq_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∑ v ∈ Ioc 0 ⌊x⌋₊, ∑ n ∈ Ioc 0 ⌊y⌋₊,
      (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) ≤
      y * x ^ 2 * (1 + Real.log y) ^ 3 * (1 + Real.log x) ^ 3 := by
  have hlog : 0 ≤ 1 + Real.log y := by linarith [Real.log_nonneg hy]
  have hpoint (v : ℕ) (hv : 0 < v) :
      (∑ n ∈ Ioc 0 ⌊y⌋₊, (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) ≤
        (y * (1 + Real.log y) ^ 3) *
          ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 ⌊y⌋₊, ∑ d ∈ v.divisors,
          if d ∣ n then (d : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 else 0 := by
        apply sum_le_sum
        intro n hn
        have hh := mul_le_mul_of_nonneg_right (gcd_sq_le_divisor_sum v n hv)
          (sq_nonneg (n.divisors.card : ℝ))
        simpa only [Nat.gcd_comm v n, sum_mul, sum_filter, ite_mul, zero_mul] using hh
      _ = ∑ d ∈ v.divisors, (d : ℝ) ^ 2 *
          (∑ n ∈ Ioc 0 ⌊y⌋₊ with d ∣ n, (n.divisors.card : ℝ) ^ 2) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        rw [mul_sum, sum_filter]
      _ ≤ ∑ d ∈ v.divisors, (d : ℝ) ^ 2 *
          ((d.divisors.card : ℝ) ^ 2 * (y / d) * (1 + Real.log y) ^ 3) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left
          (sum_divisor_sq_multiples_le d (Nat.pos_of_mem_divisors hd) hy) (sq_nonneg _)
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d hd
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
        field_simp
  calc
    _ ≤ ∑ v ∈ Ioc 0 ⌊x⌋₊, (y * (1 + Real.log y) ^ 3) *
        ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2 :=
      sum_le_sum (fun v hv ↦ hpoint v (mem_Ioc.mp hv).1)
    _ = (y * (1 + Real.log y) ^ 3) *
        (∑ v ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2) :=
      (mul_sum _ _ _).symm
    _ ≤ (y * (1 + Real.log y) ^ 3) * (x ^ 2 * (1 + Real.log x) ^ 3) :=
      mul_le_mul_of_nonneg_left (sum_divisor_incidence_le hx) (by positivity)
    _ = _ := by ring

end

end Erdos287.DIZeroFrequency
end

-- Adapted from Erdos287.Poisson.Arithmetic
section
noncomputable section

open scoped SchwartzMap FourierTransform

namespace Erdos287.Poisson

set_option maxHeartbeats 2600000 in
def progression (f : 𝓢(ℝ, ℂ)) (q : ℕ) (a : ℤ) : ℂ :=
  ∑' n : ℤ, if n ≡ a [ZMOD q] then f n else 0

set_option maxHeartbeats 2600000 in
theorem summable_norm_progression (f : 𝓢(ℝ, ℂ)) (q : ℕ) (a : ℤ) :
    Summable (fun n : ℤ ↦ ‖if n ≡ a [ZMOD q] then f n else 0‖) := by
  apply (summable_norm_int f).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro n
  split_ifs <;> simp

set_option maxHeartbeats 2600000 in
theorem progression_eq_tsum_affine (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    progression f q a = ∑' z : ℤ, f ((a : ℝ) + (q : ℝ) * z) := by
  classical
  let F : ℤ → ℂ := fun n ↦ if n ≡ a [ZMOD q] then f n else 0
  let g : ℤ → ℂ := fun z ↦ f ((a : ℝ) + (q : ℝ) * z)
  let i : Function.support g → ℤ := fun z ↦ a + (q : ℤ) * z.val
  have hi : Function.Injective i := by
    intro z z' hz
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel hz)
  have hF : Function.support F ⊆ Set.range i := by
    intro n hn
    have hn' : n ≡ a [ZMOD q] ∧ f n ≠ 0 := by
      simpa only [F, Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] using hn
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hn'.1.symm
    have he : a + (q : ℤ) * z = n := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = n := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [g, Function.mem_support, heR] using hn'.2
    exact ⟨⟨z, hg⟩, he⟩
  have hFg (z : Function.support g) : F (i z) = g z := by
    have hc : i z ≡ a [ZMOD q] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by dsimp [i]; ring⟩
    simp only [F, hc, ite_eq_left, i, Int.cast_add, Int.cast_mul, Int.cast_natCast, g]
  exact tsum_eq_tsum_of_ne_zero_bij i hi hF hFg

set_option maxHeartbeats 2600000 in
theorem progression_poisson (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    progression f q a = (q : ℝ)⁻¹ • ∑' h : ℤ,
      (𝓕 f) ((h : ℝ) / (q : ℝ)) * fourier h ((a : ℝ) / (q : ℝ) : UnitAddCircle) := by
  rw [progression_eq_tsum_affine f hq a]
  exact tsum_affine f a (by exact_mod_cast hq)

end Erdos287.Poisson
end

-- Adapted from Erdos287.Poisson.Labels
section
noncomputable section

open scoped SchwartzMap FourierTransform

namespace Erdos287.Poisson

set_option maxHeartbeats 2600000 in
def labelPhase (q : ℕ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) (h : ℤ) : ℂ :=
  ∑ a ∈ R, w a * fourier h ((a.val : ℝ) / (q : ℝ) : UnitAddCircle)

set_option maxHeartbeats 2600000 in
def labelCount (f : 𝓢(ℝ, ℂ)) (q : ℕ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) : ℂ := by
  classical
  exact ∑' n : ℤ, if (n : ZMod q) ∈ R then w (n : ZMod q) * f n else 0

set_option maxHeartbeats 2600000 in
theorem label_indicator_eq_sum {q : ℕ} [NeZero q]
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) (f : ℝ → ℂ) (n : ℤ) :
    (if (n : ZMod q) ∈ R then w (n : ZMod q) * f n else 0) =
      ∑ a ∈ R, if n ≡ (a.val : ℤ) [ZMOD q] then w a * f n else 0 := by
  classical
  have he (a : ZMod q) : n ≡ (a.val : ℤ) [ZMOD q] ↔ (n : ZMod q) = a := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [he]
  simp

set_option maxHeartbeats 2600000 in
theorem summable_label_term (f : 𝓢(ℝ, ℂ)) (q : ℕ) (a : ZMod q) (w : ZMod q → ℂ) :
    Summable (fun n : ℤ ↦ if n ≡ (a.val : ℤ) [ZMOD q] then w a * f n else 0) := by
  simpa only [mul_ite, mul_zero] using
    ((summable_norm_progression f q (a.val : ℤ)).of_norm.mul_left (w a))

set_option maxHeartbeats 2600000 in
theorem labelCount_eq_sum_progression (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    labelCount f q R w = ∑ a ∈ R, w a * progression f q (a.val : ℤ) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  unfold labelCount
  simp_rw [label_indicator_eq_sum R w f]
  rw [Summable.tsum_finsetSum (fun a _ ↦ summable_label_term f q a w)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [progression, ← tsum_mul_left, mul_ite, mul_zero]

set_option maxHeartbeats 2600000 in
theorem labelCount_poisson (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    labelCount f q R w = (q : ℝ)⁻¹ • ∑' h : ℤ,
      (𝓕 f) ((h : ℝ) / (q : ℝ)) * labelPhase q R w h := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs (a : ZMod q) : Summable (fun h : ℤ ↦
      w a * ((𝓕 f) ((h : ℝ) / (q : ℝ)) *
        fourier h ((a.val : ℝ) / (q : ℝ) : UnitAddCircle))) :=
    (summable_norm_frequency f a.val hqR).of_norm.mul_left (w a)
  have he := Summable.tsum_finsetSum (s := R) (fun a _ ↦ hs a)
  rw [labelCount_eq_sum_progression f hq]
  simp_rw [progression_poisson f hq, mul_smul_comm, ← Finset.smul_sum,
    ← tsum_mul_left]
  congr 1
  simp only [Int.cast_natCast]
  rw [← he]
  apply tsum_congr
  intro h
  simp only [labelPhase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

set_option maxHeartbeats 2600000 in
@[simp] theorem labelPhase_zero (q : ℕ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    labelPhase q R w 0 = ∑ a ∈ R, w a := by simp [labelPhase]

end Erdos287.Poisson
end

-- Adapted from Erdos287.DICutoff
section
namespace Erdos287.DICutoff

noncomputable section

open Set MeasureTheory

open scoped ContDiff BigOperators

set_option maxHeartbeats 2600000 in
def phi (r : ℕ) (t : ℝ) : ℝ :=
  KernelIntegrals.averagedCutoff r (2 - 2 * t) *
    KernelIntegrals.averagedCutoff r (t - 4)

set_option maxHeartbeats 2600000 in
theorem phi_bounds (r : ℕ) (t : ℝ) : 0 ≤ phi r t ∧ phi r t ≤ 1 := by
  have ha := KernelIntegrals.averagedCutoff_bounds r (2 - 2 * t)
  have hb := KernelIntegrals.averagedCutoff_bounds r (t - 4)
  exact ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 (by norm_num)).trans_eq (by ring)⟩

set_option maxHeartbeats 2600000 in
theorem phi_contDiff (r : ℕ) : ContDiff ℝ ∞ (phi r) := by
  exact ((KernelIntegrals.averagedCutoff_contDiff r).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    ((KernelIntegrals.averagedCutoff_contDiff r).comp (contDiff_id.sub contDiff_const))

set_option maxHeartbeats 2600000 in
theorem phi_eq_one {r : ℕ} {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 4) : phi r t = 1 := by
  rw [phi, KernelIntegrals.averagedCutoff_eq_one (by linarith [ht.1]),
    KernelIntegrals.averagedCutoff_eq_one (by linarith [ht.2]), one_mul]

set_option maxHeartbeats 2600000 in
theorem phi_eq_zero_left {r : ℕ} {t : ℝ} (ht : t ≤ 1 / 2) : phi r t = 0 := by
  rw [phi, KernelIntegrals.averagedCutoff_eq_zero (by linarith), zero_mul]

set_option maxHeartbeats 2600000 in
theorem phi_eq_zero_right {r : ℕ} {t : ℝ} (ht : 5 ≤ t) : phi r t = 0 := by
  rw [phi, KernelIntegrals.averagedCutoff_eq_zero (r := r) (x := t - 4) (by linarith), mul_zero]

set_option maxHeartbeats 2600000 in
theorem support_phi_subset (r : ℕ) : Function.support (phi r) ⊆ Icc (1 / 2 : ℝ) 5 := by
  intro t ht
  constructor
  · by_contra h
    exact ht (phi_eq_zero_left (le_of_lt (lt_of_not_ge h)))
  · by_contra h
    exact ht (phi_eq_zero_right (le_of_lt (lt_of_not_ge h)))

set_option maxHeartbeats 2600000 in
theorem tsupport_phi_subset (r : ℕ) : tsupport (phi r) ⊆ Icc (1 / 2 : ℝ) 5 :=
  closure_minimal (support_phi_subset r) isClosed_Icc

set_option maxHeartbeats 2600000 in
theorem phi_hasCompactSupport (r : ℕ) : HasCompactSupport (phi r) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_phi_subset r)

set_option maxHeartbeats 2600000 in
private theorem left_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (x : ℝ) :
    |iteratedDeriv j (fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) x| ≤
      (8 * (r + 1 : ℝ)) ^ j := by
  have heq : (fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) =
      (fun t ↦ (fun s ↦ KernelIntegrals.averagedCutoff r (s + 2)) ((-2) * t)) := by
    funext t; congr 1; ring
  have hc : ContDiff ℝ j (fun s ↦ KernelIntegrals.averagedCutoff r (s + 2)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp
      (contDiff_id.add contDiff_const)).of_le (by simp)
  rw [heq, iteratedDeriv_comp_const_mul hc]
  simp only [iteratedDeriv_comp_add_const, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (2 : ℝ) ^ j * (4 * (r : ℝ) + 4) ^ j :=
      mul_le_mul_of_nonneg_left (KernelIntegrals.averagedCutoff_derivative_bound r j hj _) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

set_option maxHeartbeats 2600000 in
private theorem right_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (x : ℝ) :
    |iteratedDeriv j (fun t ↦ KernelIntegrals.averagedCutoff r (t - 4)) x| ≤
      (8 * (r + 1 : ℝ)) ^ j := by
  rw [iteratedDeriv_comp_sub_const]
  exact (KernelIntegrals.averagedCutoff_derivative_bound r j hj _).trans
    (pow_le_pow_left₀ (by positivity) (by nlinarith) j)

set_option maxHeartbeats 2600000 in
theorem phi_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (x : ℝ) :
    |iteratedDeriv j (phi r) x| ≤ (16 * (r + 1 : ℝ)) ^ j := by
  have hl : ContDiff ℝ j (fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).of_le (by simp)
  have hr : ContDiff ℝ j (fun t ↦ KernelIntegrals.averagedCutoff r (t - 4)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp
      (contDiff_id.sub contDiff_const)).of_le (by simp)
  change |iteratedDeriv j ((fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) *
    (fun t ↦ KernelIntegrals.averagedCutoff r (t - 4))) x| ≤ _
  rw [iteratedDeriv_mul hl.contDiffAt hr.contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        |(j.choose i : ℝ) *
          iteratedDeriv i (fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) x *
          iteratedDeriv (j - i) (fun t ↦ KernelIntegrals.averagedCutoff r (t - 4)) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (8 * (r + 1 : ℝ)) ^ i * (8 * (r + 1 : ℝ)) ^ (j - i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (left_derivative_bound r i (hij.trans hj) x) (Nat.cast_nonneg _))
        (right_derivative_bound r (j - i) (by omega) x) (abs_nonneg _) (by positivity)
    _ = (16 * (r + 1 : ℝ)) ^ j := by
      rw [show 16 * (r + 1 : ℝ) = 8 * (r + 1 : ℝ) + 8 * (r + 1 : ℝ) by ring, add_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring

set_option maxHeartbeats 2600000 in
theorem phi_integral_le_five (r : ℕ) : ∫ t, phi r t ≤ 5 := by
  have hz : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 5 → phi r t = 0 := by
    intro t ht
    by_cases hl : t < 0
    · exact phi_eq_zero_left (by linarith)
    · exact phi_eq_zero_right (by by_contra hh; exact ht ⟨by linarith, by linarith⟩)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hb := norm_setIntegral_le_of_norm_le_const_ae (f := phi r)
    (C := 1) (show volume (Icc (0 : ℝ) 5) < ⊤ by simp)
    (Filter.Eventually.of_forall (fun t ↦ show ‖phi r t‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg (phi_bounds r t).1]
      exact (phi_bounds r t).2))
  have hb' : ‖∫ t in Icc (0 : ℝ) 5, phi r t‖ ≤ 5 := by simpa using hb
  exact (le_abs_self _).trans hb'

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def schwartzPhi (r : ℕ) : 𝓢(ℝ, ℂ) :=
  ((phi_hasCompactSupport r).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (phi_contDiff r))

set_option maxHeartbeats 2600000 in
@[simp] theorem schwartzPhi_apply (r : ℕ) (t : ℝ) :
    schwartzPhi r t = (phi r t : ℂ) := rfl

set_option maxHeartbeats 2600000 in
theorem schwartzPhi_fourier_bound (r : ℕ) (t : ℝ) : ‖𝓕 (schwartzPhi r) t‖ ≤ 5 := by
  have hb := Real.norm_fourier_le_integral_norm (schwartzPhi r : ℝ → ℂ) t
  have he : (fun x ↦ ‖schwartzPhi r x‖) = phi r := by
    funext x
    simp only [schwartzPhi_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (phi_bounds r x).1]
  exact hb.trans (by rw [he]; exact phi_integral_le_five r)

set_option maxHeartbeats 2600000 in
def order : ℕ := 10 ^ 20

end

end Erdos287.DICutoff
end

-- Adapted from Erdos287.DICutoff.Fourier
section
namespace Erdos287.DICutoff

noncomputable section

open MeasureTheory Set

open scoped ContDiff SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
private theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt.ofReal_comp).deriv

set_option maxHeartbeats 2600000 in
theorem schwartzPhi_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (t : ℝ) :
    ‖iteratedDeriv j (schwartzPhi r : ℝ → ℂ) t‖ ≤ (16 * (r + 1 : ℝ)) ^ j := by
  change ‖iteratedDeriv j (fun x ↦ (phi r x : ℂ)) t‖ ≤ _
  rw [iteratedDeriv_ofReal (phi_contDiff r)]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using phi_derivative_bound r j hj t

set_option maxHeartbeats 2600000 in
theorem phi_derivative_zero_outside (r j : ℕ) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 5) :
    iteratedDeriv j (phi r) t = 0 := by
  have ht' : t ∉ tsupport (phi r) := by
    intro hh
    have hi := tsupport_phi_subset r hh
    exact ht ⟨by linarith [hi.1], hi.2⟩
  have hz : iteratedFDeriv ℝ j (phi r) t = 0 :=
    Function.notMem_support.mp (fun hh ↦ ht' (support_iteratedFDeriv_subset j hh))
  rw [iteratedDeriv_eq_iteratedFDeriv, hz]
  rfl

set_option maxHeartbeats 2600000 in
theorem schwartzPhi_derivative_integrable (r j : ℕ) :
    Integrable (iteratedDeriv j (schwartzPhi r : ℝ → ℂ)) := by
  apply ((schwartzPhi r).smooth ⊤ |>.continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport
  rw [iteratedDeriv_eq_equiv_comp]
  exact (((phi_hasCompactSupport r).comp_left Complex.ofReal_zero).iteratedFDeriv j).comp_left (map_zero _)

set_option maxHeartbeats 2600000 in
theorem schwartzPhi_derivative_l1_bound (r j : ℕ) (hj : j ≤ r + 1) :
    (∫ t, ‖iteratedDeriv j (schwartzPhi r : ℝ → ℂ) t‖) ≤
      5 * (16 * (r + 1 : ℝ)) ^ j := by
  have hz : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 5 →
      ‖iteratedDeriv j (schwartzPhi r : ℝ → ℂ) t‖ = 0 := by
    intro t ht
    change ‖iteratedDeriv j (fun x ↦ (phi r x : ℂ)) t‖ = 0
    rw [iteratedDeriv_ofReal (phi_contDiff r)]
    simp only [phi_derivative_zero_outside r j ht, Complex.ofReal_zero, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _t in Icc (0 : ℝ) 5, (16 * (r + 1 : ℝ)) ^ j := by
      apply setIntegral_mono_on (schwartzPhi_derivative_integrable r j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      exact fun t _ ↦ schwartzPhi_derivative_bound r j hj t
    _ = _ := by simp

set_option maxHeartbeats 2600000 in
theorem schwartzPhi_fourier_weighted_bound (r j : ℕ) (hj : j ≤ r + 1) (t : ℝ) :
    |t| ^ j * ‖𝓕 (schwartzPhi r) t‖ ≤ 5 * (16 * (r + 1 : ℝ)) ^ j := by
  have hphase : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hder : (2 * Real.pi * |t|) ^ j * ‖𝓕 (schwartzPhi r) t‖ =
      ‖𝓕 (iteratedDeriv j (schwartzPhi r : ℝ → ℂ)) t‖ := by
    rw [Real.fourier_iteratedDeriv
      ((schwartzPhi r).smooth ⊤ : ContDiff ℝ (⊤ : ℕ∞) _)
      (fun n _ ↦ schwartzPhi_derivative_integrable r n) (by simp), norm_smul, norm_pow]
    simp [abs_of_nonneg Real.pi_nonneg, mul_assoc, SchwartzMap.fourier_coe]
  calc
    _ ≤ (2 * Real.pi * |t|) ^ j * ‖𝓕 (schwartzPhi r) t‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      nlinarith [abs_nonneg t]
    _ = _ := hder
    _ ≤ ∫ x, ‖iteratedDeriv j (schwartzPhi r : ℝ → ℂ) x‖ :=
      Real.norm_fourier_le_integral_norm _ _
    _ ≤ _ := schwartzPhi_derivative_l1_bound r j hj

set_option maxHeartbeats 2600000 in
theorem schwartzPhi_fourier_decay (r j : ℕ) (hj : j ≤ r + 1) {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (schwartzPhi r) t‖ ≤ 5 * (16 * (r + 1 : ℝ) / |t|) ^ j := by
  have htj : 0 < |t| ^ j := pow_pos (abs_pos.mpr ht) _
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ htj).mpr
  simpa only [mul_comm _ (|t| ^ j)] using schwartzPhi_fourier_weighted_bound r j hj t

end

end Erdos287.DICutoff
end

-- Adapted from Erdos287.DIZeroFrequency.Ramanujan
section
namespace Erdos287.DIZeroFrequency

noncomputable section

open Kloosterman

set_option maxHeartbeats 2600000 in
private theorem prime_power_ramanujan (p : ℕ) [Fact p.Prime] (k : ℕ) (d : ℤ) :
    ‖completeKloosterman (p ^ k) 0 d‖ ≤ ((p ^ k).gcd d.natAbs : ℝ) := by
  have hp : p.Prime := Fact.out
  induction k generalizing d with
  | zero =>
    have he := localGlobal_completeKloosterman_congr_modulus _ _ (pow_zero p) 0 d
    simp only [Int.cast_zero] at he
    rw [he, completeKloosterman_modulus_one]
    simp
  | succ k ih =>
    by_cases hd : (p : ℤ) ∣ d
    · obtain ⟨d', rfl⟩ := hd
      have hh := localGlobal_prime_power_descent_norm p k 0 d'
      simp only [mul_zero, Int.cast_zero] at hh
      calc
        _ ≤ (p : ℝ) * ‖completeKloosterman (p ^ k) 0 d'‖ := hh
        _ ≤ (p : ℝ) * ((p ^ k).gcd d'.natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left (ih d') (Nat.cast_nonneg _)
        _ = _ := by
          rw [pow_succ', Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left,
            Nat.cast_mul]
    · cases k with
      | zero =>
        have he := localGlobal_completeKloosterman_congr_modulus _ _ (pow_one p) 0 d
        simp only [Int.cast_zero] at he
        rw [he, completeKloosterman_prime_zero_left p d hd]
        simp only [norm_neg, norm_one]
        have hg : (1 : ℝ) ≤ (p.gcd d.natAbs : ℝ) := by
          exact_mod_cast Nat.gcd_pos_of_pos_left d.natAbs hp.pos
        simpa only [Nat.zero_add, pow_one] using hg
      | succ k =>
        have hh := completeKloosterman_prime_power_vanish_left p k 0 d (dvd_zero _) hd
        have he := localGlobal_completeKloosterman_congr_modulus _ _ (pow_succ' p (k + 1)) 0 d
        simp only [Int.cast_zero] at he hh
        rw [he, hh, norm_zero]
        positivity

set_option maxHeartbeats 2600000 in
theorem complete_ramanujan_bound (q : ℕ) [NeZero q] (d : ℤ) :
    ‖completeKloosterman q 0 d‖ ≤ (q.gcd d.natAbs : ℝ) := by
  have hall : ∀ (q : ℕ) (_ : NeZero q) (d : ℤ),
      ‖completeKloosterman q 0 d‖ ≤ (q.gcd d.natAbs : ℝ) := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_
    · intro hq
      exact False.elim (hq.out rfl)
    · intro p k hp hq d
      let : Fact p.Prime := ⟨hp⟩
      exact prime_power_ramanujan p k d
    · intro m n hm hn hmn hmBound hnBound hq d
      let : NeZero m := ⟨by omega⟩
      let : NeZero n := ⟨by omega⟩
      have htwist := localGlobal_bezout_coprime m n hmn
      have hh := completeKloosterman_crt m n hmn 0 d
      simp only [Int.cast_zero, zero_mul] at hh
      rw [hh, norm_mul]
      have hleft := hmBound inferInstance (d * m.gcdB n)
      have hright := hnBound inferInstance (d * m.gcdA n)
      have heL : m.gcd (d * m.gcdB n).natAbs = m.gcd d.natAbs := by
        rw [Int.natAbs_mul]
        exact htwist.1.symm.gcd_mul_right_cancel_right _
      have heR : n.gcd (d * m.gcdA n).natAbs = n.gcd d.natAbs := by
        rw [Int.natAbs_mul]
        exact htwist.2.symm.gcd_mul_right_cancel_right _
      rw [heL] at hleft
      rw [heR] at hright
      rw [localGlobal_gcd_coprime_mul m n _ hmn, Nat.cast_mul]
      exact mul_le_mul hleft hright (norm_nonneg _) (Nat.cast_nonneg _)
  exact hall q inferInstance d

set_option maxHeartbeats 2600000 in
theorem ramanujan_mul_unit (q : ℕ) [NeZero q] (b : ZMod q) (u : (ZMod q)ˣ) :
    Kloosterman.sum q 0 (b * (u : ZMod q)) = Kloosterman.sum q 0 b := by
  simpa only [zero_mul] using (Kloosterman.sum_mul_unit q 0 b u).symm

set_option maxHeartbeats 2600000 in
theorem ramanujan_inverse_bound (q : ℕ) [NeZero q] (n : ℤ) (u : (ZMod q)ˣ) :
    ‖Kloosterman.sum q 0 ((n : ZMod q) * (↑u⁻¹ : ZMod q))‖ ≤
      (q.gcd n.natAbs : ℝ) := by
  have he := Kloosterman.sum_intCast q 0 n
  simp only [Int.cast_zero] at he
  rw [ramanujan_mul_unit, he]
  exact complete_ramanujan_bound q n

set_option maxHeartbeats 2600000 in
theorem ramanujan_raw_inverse_bound (q : ℕ) [NeZero q] (n : ℤ) (u : ℕ)
    (hu : u.Coprime q) :
    ‖Kloosterman.sum q 0 ((n : ZMod q) * (u : ZMod q)⁻¹)‖ ≤
      (q.gcd n.natAbs : ℝ) := by
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime u q).mpr hu
  rw [← hv, ZMod.inv_coe_unit]
  exact ramanujan_inverse_bound q n v

set_option maxHeartbeats 2600000 in
theorem gcd_mul_le (n v c : ℕ) (hv : 0 < v) (hc : 0 < c) :
    n.gcd (v * c) ≤ n.gcd v * n.gcd c := by
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right n hv)
    (Nat.gcd_pos_of_pos_right n hc)) (gcd_mul_dvd_mul_gcd n v c)

end

end Erdos287.DIZeroFrequency
end

-- Adapted from Erdos287.DIPoisson
section
namespace Erdos287.DIPoisson

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

variable {q : ℕ} [NeZero q]

set_option maxHeartbeats 2600000 in
theorem kloosterman_norm_le_modulus (a b : ZMod q) : ‖Kloosterman.sum q a b‖ ≤ q := by
  have hc : Fintype.card ((ZMod q)ˣ) ≤ q := by
    simpa only [ZMod.card] using
      Fintype.card_le_of_injective (fun u : (ZMod q)ˣ => (u : ZMod q)) Units.val_injective
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, ‖ZMod.stdAddChar (a * (u : ZMod q) + b * (↑u⁻¹ : ZMod q))‖ :=
      norm_sum_le _ _
    _ = Fintype.card ((ZMod q)ˣ) := by simp only [Kloosterman.stdAddChar_norm, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
    _ ≤ _ := by exact_mod_cast hc

set_option maxHeartbeats 2600000 in
theorem fourier_residue (h : ℤ) (a : ZMod q) :
    fourier h ((a.val : ℝ) / (q : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((h : ZMod q) * a) := by
  have heq : ((h * (a.val : ℤ) : ℤ) : ZMod q) = (h : ZMod q) * a := by simp
  rw [← heq, ZMod.stdAddChar_coe, fourier_coe_apply]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 2600000 in
theorem labelPhase_reciprocal (b h : ℤ) :
    Poisson.labelPhase q univ (Kloosterman.reciprocalPhase q b) h =
      Kloosterman.sum q (h : ZMod q) (b : ZMod q) := by
  rw [Kloosterman.sum_intCast]
  simp only [Poisson.labelPhase, Kloosterman.completeKloosterman, fourier_residue]
  apply sum_congr rfl
  intro a ha
  exact mul_comm _ _

set_option maxHeartbeats 2600000 in
def reciprocalCount (f : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q] (b : ℤ) : ℂ :=
  ∑' d : ℤ, Kloosterman.reciprocalPhase q b (d : ZMod q) * f d

set_option maxHeartbeats 2600000 in
theorem reciprocalCount_eq_labelCount (f : 𝓢(ℝ, ℂ)) (b : ℤ) :
    reciprocalCount f q b = Poisson.labelCount f q univ (Kloosterman.reciprocalPhase q b) := by
  simp only [reciprocalCount, Poisson.labelCount, mem_univ, ite_true]

set_option maxHeartbeats 2600000 in
theorem reciprocalCount_poisson (f : 𝓢(ℝ, ℂ)) (b : ℤ) :
    reciprocalCount f q b = (q : ℝ)⁻¹ • ∑' h : ℤ,
      (𝓕 f) ((h : ℝ) / (q : ℝ)) * Kloosterman.sum q (h : ZMod q) (b : ZMod q) := by
  rw [reciprocalCount_eq_labelCount, Poisson.labelCount_poisson f (NeZero.pos q)]
  simp_rw [labelPhase_reciprocal]

set_option maxHeartbeats 2600000 in
theorem rescaled_reciprocal_poisson (f : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (b : ZMod q) :
    (∑' d : ℤ, if IsUnit (d : ZMod q) then
      ZMod.stdAddChar (b * (d : ZMod q)⁻¹) * f ((d : ℝ) / D) else 0) =
      (D / (q : ℝ)) • ∑' h : ℤ, (𝓕 f) ((D / (q : ℝ)) * h) *
        Kloosterman.sum q (h : ZMod q) b := by
  have h := reciprocalCount_poisson (q := q) (Poisson.rescale f D hD.ne') (b.val : ℤ)
  simp only [reciprocalCount, Kloosterman.reciprocalPhase, Int.cast_natCast,
    ZMod.natCast_zmod_val, Poisson.rescale_apply, ite_mul, zero_mul,
    Poisson.fourier_rescale f hD, smul_mul_assoc, tsum_const_smul'', smul_smul] at h
  have heq : (q : ℝ)⁻¹ * D = D / q := by ring
  rw [heq] at h
  rw [h]
  refine congrArg (fun z : ℂ => (D / (q : ℝ)) • z) ?_
  apply tsum_congr
  intro k
  rw [show D * ((k : ℝ) / (q : ℝ)) = D / (q : ℝ) * (k : ℝ) by ring]

set_option maxHeartbeats 2600000 in
theorem summable_norm_rescaled_frequency (f : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (b : ZMod q) :
    Summable (fun h : ℤ => ‖(𝓕 f) ((D / (q : ℝ)) * h) *
      Kloosterman.sum q (h : ZMod q) b‖) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hs : Summable (fun h : ℤ => ‖(𝓕 f) ((D / (q : ℝ)) * h)‖) := by
    simpa only [zero_add] using Poisson.summable_norm_affine (𝓕 f) 0 (D / (q : ℝ))
      (div_pos hD hq).ne'
  apply (hs.mul_right (q : ℝ)).of_nonneg_of_le (fun h => norm_nonneg _) (fun h => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (kloosterman_norm_le_modulus _ _) (norm_nonneg _)

end

end Erdos287.DIPoisson
end

-- Adapted from Erdos287.DIZeroFrequency.IntervalGcd
section
namespace Erdos287.DIZeroFrequency

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
theorem gcd_le_divisor_sum (n c : ℕ) (hn : 0 < n) :
    (n.gcd c : ℝ) ≤ ∑ d ∈ n.divisors with d ∣ c, (d : ℝ) := by
  have hg : n.gcd c ∈ n.divisors.filter (· ∣ c) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_left _ _, hn.ne'⟩, Nat.gcd_dvd_right _ _⟩
  exact single_le_sum (f := fun d : ℕ ↦ (d : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hg

set_option maxHeartbeats 2600000 in
theorem card_multiples_le (S : Finset ℕ) (d : ℕ) (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ c ∈ S, 0 < c ∧ (c : ℝ) ≤ T) :
    ((S.filter (d ∣ ·)).card : ℝ) ≤ T / d := by
  have hcard : (S.filter (d ∣ ·)).card ≤ ⌊T / d⌋₊ := by
    calc
      _ ≤ (Icc 1 ⌊T / d⌋₊).card := by
        apply card_le_card_of_injOn (fun c : ℕ ↦ c / d)
        · intro c hc
          have hcS := hS c (mem_filter.mp hc).1
          have hdc := (mem_filter.mp hc).2
          apply mem_Icc.mpr
          constructor
          · exact Nat.div_pos (Nat.le_of_dvd hcS.1 hdc) hd
          · apply Nat.le_floor
            have heq : ((c / d : ℕ) : ℝ) = c / d := Nat.cast_div hdc (by exact_mod_cast hd.ne')
            rw [heq]
            exact div_le_div_of_nonneg_right hcS.2 (Nat.cast_nonneg _)
        · intro c hc e he hce
          have hcD := (mem_filter.mp hc).2
          have heD := (mem_filter.mp he).2
          dsimp only at hce
          calc
            c = d * (c / d) := (Nat.mul_div_cancel' hcD).symm
            _ = d * (e / d) := by rw [hce]
            _ = e := Nat.mul_div_cancel' heD
      _ ≤ _ := by simp
  exact (by exact_mod_cast hcard : ((S.filter (d ∣ ·)).card : ℝ) ≤ ⌊T / d⌋₊).trans
    (Nat.floor_le (div_nonneg hT (Nat.cast_nonneg _)))

set_option maxHeartbeats 2600000 in
theorem sum_gcd_div_le (S : Finset ℕ) {C : ℝ} (hC : 0 < C)
    (hS : ∀ c ∈ S, 0 < c ∧ C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C)
    (n : ℕ) (hn : 0 < n) :
    (∑ c ∈ S, (n.gcd c : ℝ) / c) ≤ 10 * n.divisors.card := by
  have hinner (d : ℕ) (hd : 0 < d) :
      (∑ c ∈ S with d ∣ c, (d : ℝ) / c) ≤ 10 := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    calc
      _ ≤ ∑ _c ∈ S with d ∣ _c, 2 * (d : ℝ) / C := by
        apply sum_le_sum
        intro c hc
        have hc' := hS c (mem_filter.mp hc).1
        have hcR : (0 : ℝ) < c := by exact_mod_cast hc'.1
        apply (div_le_div_iff₀ hcR hC).mpr
        nlinarith [mul_le_mul_of_nonneg_left hc'.2.1 hdR.le]
      _ = ((S.filter (d ∣ ·)).card : ℝ) * (2 * (d : ℝ) / C) := by simp
      _ ≤ (5 * C / d) * (2 * (d : ℝ) / C) :=
        mul_le_mul_of_nonneg_right
          (card_multiples_le S d hd (by positivity) (fun c hc ↦ ⟨(hS c hc).1, (hS c hc).2.2⟩))
          (by positivity)
      _ = 10 := by field_simp; ring
  calc
    _ ≤ ∑ c ∈ S, ∑ d ∈ n.divisors, if d ∣ c then (d : ℝ) / c else 0 := by
      apply sum_le_sum
      intro c hc
      have hh := div_le_div_of_nonneg_right (gcd_le_divisor_sum n c hn) (Nat.cast_nonneg c)
      simpa only [sum_div, sum_filter, ite_div, zero_div] using hh
    _ = ∑ d ∈ n.divisors, ∑ c ∈ S with d ∣ c, (d : ℝ) / c := by
      simp_rw [sum_filter]
      exact sum_comm
    _ ≤ ∑ _d ∈ n.divisors, (10 : ℝ) :=
      sum_le_sum (fun d hd ↦ hinner d (Nat.pos_of_mem_divisors hd))
    _ = _ := by simp; ring

end

end Erdos287.DIZeroFrequency
end

-- Adapted from Erdos287.DIPoisson.Block
section
namespace Erdos287.DIPoisson

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

open scoped Classical

set_option maxHeartbeats 2600000 in
def cellModulus (v c : ℕ+) : ℕ := (v * c : ℕ+)

set_option maxHeartbeats 2600000 in
instance cellModulus_neZero (v c : ℕ+) : NeZero (cellModulus v c) :=
  ⟨(v * c).ne_zero⟩

set_option maxHeartbeats 2600000 in
def cellCount (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (n : ℤ) : ℂ :=
  if (u : ℕ).Coprime (cellModulus v c) then
    g ((c : ℝ) / C) * ∑' d : ℤ, if IsUnit (d : ZMod (cellModulus v c)) then
      ZMod.stdAddChar ((n : ZMod (cellModulus v c)) * (u : ZMod (cellModulus v c))⁻¹ *
        (d : ZMod (cellModulus v c))⁻¹) * f ((d : ℝ) / D) else 0
  else 0

set_option maxHeartbeats 2600000 in
def cellFrequency (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (n h : ℤ) : ℂ :=
  if (u : ℕ).Coprime (cellModulus v c) then
    g ((c : ℝ) / C) * ((D / (cellModulus v c : ℝ)) •
      ((𝓕 f) ((D / (cellModulus v c : ℝ)) * h) *
        Kloosterman.sum (cellModulus v c) (h : ZMod (cellModulus v c))
          ((n : ZMod (cellModulus v c)) * (u : ZMod (cellModulus v c))⁻¹)))
  else 0

set_option maxHeartbeats 2600000 in
theorem cellCount_poisson (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D)
    (C : ℝ) (u v c : ℕ+) (n : ℤ) :
    cellCount f g D C u v c n = ∑' h : ℤ, cellFrequency f g D C u v c n h := by
  by_cases hcop : (u : ℕ).Coprime (cellModulus v c)
  · simp only [cellCount, cellFrequency, if_pos hcop]
    rw [rescaled_reciprocal_poisson f hD, ← tsum_const_smul'', ← tsum_mul_left]
  · simp only [cellCount, cellFrequency, if_neg hcop, tsum_zero]

set_option maxHeartbeats 2600000 in
theorem summable_norm_cellFrequency (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D)
    (C : ℝ) (u v c : ℕ+) (n : ℤ) :
    Summable (fun h : ℤ => ‖cellFrequency f g D C u v c n h‖) := by
  by_cases hcop : (u : ℕ).Coprime (cellModulus v c)
  · have hs := ((summable_norm_rescaled_frequency f hD
        ((n : ZMod (cellModulus v c)) * (u : ZMod (cellModulus v c))⁻¹)).of_norm.const_smul
          (D / (cellModulus v c : ℝ))).mul_left (g ((c : ℝ) / C))
    simpa only [cellFrequency, if_pos hcop] using hs.norm
  · simp only [cellFrequency, if_neg hcop, norm_zero]
    exact summable_zero

set_option maxHeartbeats 2600000 in
abbrev CellIndex := (ℕ+ × ℕ+) × (ℤ × ℕ+)

set_option maxHeartbeats 2600000 in
def blockCells (U V : Finset ℕ+) (F : Finset ℤ) (C : Finset ℕ+) : Finset CellIndex :=
  (U ×ˢ V) ×ˢ (F ×ˢ C)

set_option maxHeartbeats 2600000 in
def blockCount (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+) (F : Finset ℤ)
    (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℂ :=
  ∑ a ∈ blockCells U V F Cs,
    B a.1.1 a.1.2 a.2.1 * cellCount f g D C a.1.1 a.1.2 a.2.2 a.2.1

set_option maxHeartbeats 2600000 in
def blockFrequency (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+) (F : Finset ℤ)
    (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑ a ∈ blockCells U V F Cs,
    B a.1.1 a.1.2 a.2.1 * cellFrequency f g D C a.1.1 a.1.2 a.2.2 a.2.1 h

set_option maxHeartbeats 2600000 in
theorem blockCount_poisson (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    blockCount f g D C U V F Cs B = ∑' h : ℤ, blockFrequency f g D C U V F Cs B h := by
  rw [blockCount]
  simp_rw [cellCount_poisson f g hD]
  unfold blockFrequency
  rw [Summable.tsum_finsetSum (s := blockCells U V F Cs) (fun (a : CellIndex) ha =>
    (summable_norm_cellFrequency f g hD C a.1.1 a.1.2 a.2.2 a.2.1).of_norm.mul_left
      (B a.1.1 a.1.2 a.2.1))]
  simp_rw [tsum_mul_left]

set_option maxHeartbeats 2600000 in
theorem summable_norm_blockFrequency (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    Summable (fun h : ℤ => ‖blockFrequency f g D C U V F Cs B h‖) := by
  exact (summable_sum (s := blockCells U V F Cs) (fun a ha =>
    (summable_norm_cellFrequency f g hD C a.1.1 a.1.2 a.2.2 a.2.1).of_norm.mul_left
      (B a.1.1 a.1.2 a.2.1))).norm

end

end Erdos287.DIPoisson
end

-- Adapted from Erdos287.DIZeroFrequency.Block
section
namespace Erdos287.DIZeroFrequency

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def zeroTerm (r : ℕ) (D C : ℝ) (u v c : ℕ+) (n : ℤ) : ℂ :=
  if (u : ℕ).Coprime ((v * c : ℕ+) : ℕ) then
    (DICutoff.phi r ((c : ℕ) / C) : ℂ) *
      ((D / ((v * c : ℕ+) : ℕ) : ℝ) : ℂ) *
      ((𝓕 (DICutoff.schwartzPhi r)) 0 *
        Kloosterman.sum ((v * c : ℕ+) : ℕ) 0
          ((n : ZMod ((v * c : ℕ+) : ℕ)) * (u : ZMod ((v * c : ℕ+) : ℕ))⁻¹))
  else 0

set_option maxHeartbeats 2600000 in
theorem card_pnat_le (S : Finset ℕ+) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ u ∈ S, ((u : ℕ) : ℝ) ≤ T) : (S.card : ℝ) ≤ T := by
  have hh := card_multiples_le (S.image (fun u : ℕ+ ↦ (u : ℕ))) 1 (by decide) hT
    (fun u hu ↦ by
      obtain ⟨v, hv, he⟩ := mem_image.mp hu
      rw [← he]
      exact ⟨v.pos, hS v hv⟩)
  have hcard : (S.image (fun u : ℕ+ ↦ (u : ℕ))).card = S.card :=
    card_image_iff.mpr (fun _ _ _ _ h ↦ Subtype.ext h)
  simpa only [one_dvd, filter_true, hcard, Nat.cast_one, div_one] using hh

end

end Erdos287.DIZeroFrequency
end

-- Adapted from Erdos287.DITail.Cell
section
namespace Erdos287.DITail

noncomputable section

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem cellFrequency_norm_le (r : ℕ) {D : ℝ} (hD : 0 ≤ D) (C : ℝ)
    (u v c : ℕ+) (n h : ℤ) :
    ‖DIPoisson.cellFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C u v c n h‖ ≤
      D * ‖(𝓕 (DICutoff.schwartzPhi r))
        ((D / (DIPoisson.cellModulus v c : ℝ)) * h)‖ := by
  have hq : (0 : ℝ) < DIPoisson.cellModulus v c := by exact_mod_cast NeZero.pos (DIPoisson.cellModulus v c)
  unfold DIPoisson.cellFrequency
  split_ifs with hcop
  · rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD hq.le), norm_mul]
    have hc : ‖DICutoff.schwartzPhi r ((c : ℝ) / C)‖ ≤ 1 := by
      simp only [DICutoff.schwartzPhi_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (DICutoff.phi_bounds r _).1]
      exact (DICutoff.phi_bounds r _).2
    calc
      _ ≤ 1 * ((D / (DIPoisson.cellModulus v c : ℝ)) *
          (‖(𝓕 (DICutoff.schwartzPhi r)) ((D / (DIPoisson.cellModulus v c : ℝ)) * h)‖ *
            (DIPoisson.cellModulus v c : ℝ))) := by
        apply mul_le_mul hc _ (by positivity) (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hD hq.le)
        exact mul_le_mul_of_nonneg_left (DIPoisson.kloosterman_norm_le_modulus _ _) (norm_nonneg _)
      _ = _ := by field_simp
  · simp only [norm_zero]
    positivity

set_option maxHeartbeats 2600000 in
theorem scaled_fourier_tail_bound (r j : ℕ) (hj : j ≤ r + 1) (hj2 : 2 ≤ j)
    {D q H Y : ℝ} (hD : 0 < D) (hq : 0 < q) (hH : 0 < H) (hY : 0 ≤ Y)
    (hqD : q / D ≤ H * Y) {t : ℝ} (ht : H < |t|) :
    ‖(𝓕 (DICutoff.schwartzPhi r)) ((D / q) * t)‖ ≤
      5 * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * (t ^ 2)⁻¹ := by
  have ht0 : t ≠ 0 := abs_pos.mp (hH.trans ht)
  have hta : 0 < |t| := abs_pos.mpr ht0
  have hs : (D / q) * t ≠ 0 := mul_ne_zero (div_ne_zero hD.ne' hq.ne') ht0
  have hf := DICutoff.schwartzPhi_fourier_decay r j hj hs
  have hab : |(D / q) * t| = (D / q) * |t| := by rw [abs_mul, abs_of_pos (div_pos hD hq)]
  have he : (16 * (r + 1 : ℝ)) / |(D / q) * t| =
      (16 * (r + 1 : ℝ)) * ((q / D) / |t|) := by
    rw [hab]
    field_simp
  rw [he, mul_pow] at hf
  have hratio : H / |t| ≤ 1 := (div_le_one hta).mpr ht.le
  have hpow : (H / |t|) ^ j ≤ (H / |t|) ^ 2 :=
    pow_le_pow_of_le_one (div_nonneg hH.le hta.le) hratio hj2
  calc
    _ ≤ 5 * ((16 * (r + 1 : ℝ)) ^ j * ((q / D) / |t|) ^ j) := hf
    _ ≤ 5 * ((16 * (r + 1 : ℝ)) ^ j * ((H * Y) / |t|) ^ j) := by
      gcongr
    _ = 5 * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * (H / |t|) ^ j := by
      rw [mul_div_assoc, mul_pow]
      ring
    _ ≤ 5 * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * (H / |t|) ^ 2 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [div_pow, sq_abs]; ring

set_option maxHeartbeats 2600000 in
theorem cellFrequency_tail_bound (r j : ℕ) (hj : j ≤ r + 1) (hj2 : 2 ≤ j)
    {D H Y : ℝ} (hD : 0 < D) (hH : 0 < H) (hY : 0 ≤ Y) (C : ℝ)
    (u v c : ℕ+) (n h : ℤ)
    (hqD : (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y) (hh : H < |(h : ℝ)|) :
    ‖DIPoisson.cellFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C u v c n h‖ ≤
      5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * ((h : ℝ) ^ 2)⁻¹ := by
  have hq : (0 : ℝ) < DIPoisson.cellModulus v c := by exact_mod_cast NeZero.pos (DIPoisson.cellModulus v c)
  calc
    _ ≤ D * ‖(𝓕 (DICutoff.schwartzPhi r)) ((D / (DIPoisson.cellModulus v c : ℝ)) * h)‖ :=
      cellFrequency_norm_le r hD.le C u v c n h
    _ ≤ D * (5 * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * ((h : ℝ) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (scaled_fourier_tail_bound r j hj hj2 hD hq hH hY hqD hh) hD.le
    _ = _ := by ring

end

end Erdos287.DITail
end

-- Adapted from Erdos287.DIPoisson.Truncation
section
namespace Erdos287.DIPoisson

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

open scoped Classical

set_option maxHeartbeats 2600000 in
def finiteFrequencies (H : ℕ) : Finset ℤ := Icc (-(H : ℤ)) H

set_option maxHeartbeats 2600000 in
@[simp] theorem mem_finiteFrequencies (H : ℕ) (h : ℤ) :
    h ∈ finiteFrequencies H ↔ h.natAbs ≤ H := by
  rw [finiteFrequencies, mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]

set_option maxHeartbeats 2600000 in
theorem blockCount_truncated (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (H : ℕ) :
    blockCount f g D C U V F Cs B =
      (∑ h ∈ finiteFrequencies H, blockFrequency f g D C U V F Cs B h) +
        ∑' h : {h : ℤ // H < h.natAbs}, blockFrequency f g D C U V F Cs B h.val := by
  rw [blockCount_poisson f g hD]
  let e : {h : ℤ // h ∉ finiteFrequencies H} ≃ {h : ℤ // H < h.natAbs} :=
    Equiv.subtypeEquivRight (fun h => by rw [mem_finiteFrequencies, not_le])
  have htail := e.tsum_eq (fun h => blockFrequency f g D C U V F Cs B h.val)
  change (∑' h : {h : ℤ // h ∉ finiteFrequencies H}, blockFrequency f g D C U V F Cs B h.val) =
    ∑' h : {h : ℤ // H < h.natAbs}, blockFrequency f g D C U V F Cs B h.val at htail
  have hsum := ((summable_norm_blockFrequency f g hD C U V F Cs B).of_norm.sum_add_tsum_subtype_compl
    (finiteFrequencies H)).symm
  rwa [htail] at hsum

set_option maxHeartbeats 2600000 in
theorem blockCount_truncation_error (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (H : ℕ) :
    blockCount f g D C U V F Cs B -
        (∑ h ∈ finiteFrequencies H, blockFrequency f g D C U V F Cs B h) =
      ∑' h : {h : ℤ // H < h.natAbs}, blockFrequency f g D C U V F Cs B h.val := by
  rw [blockCount_truncated f g hD C U V F Cs B H, add_sub_cancel_left]

set_option maxHeartbeats 2600000 in
theorem blockCount_truncation_norm_le (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (H : ℕ) :
    ‖blockCount f g D C U V F Cs B -
        (∑ h ∈ finiteFrequencies H, blockFrequency f g D C U V F Cs B h)‖ ≤
      ∑' h : {h : ℤ // H < h.natAbs}, ‖blockFrequency f g D C U V F Cs B h.val‖ := by
  rw [blockCount_truncation_error f g hD C U V F Cs B H]
  exact norm_tsum_le_tsum_norm
    ((summable_norm_blockFrequency f g hD C U V F Cs B).subtype (fun h => H < h.natAbs))

end

end Erdos287.DIPoisson
end

-- Adapted from Erdos287.DITail.Block
section
namespace Erdos287.DITail

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def cellL1 (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℝ :=
  ∑ a ∈ DIPoisson.blockCells Us Vs F Cs, ‖B a.1.1 a.1.2 a.2.1‖

set_option maxHeartbeats 2600000 in
theorem block_tail_bound (r j : ℕ) (hj : j ≤ r + 1) (hj2 : 2 ≤ j)
    {D H Y : ℝ} (hD : 0 < D) (hH : 2 ≤ H) (hY : 0 ≤ Y) (C : ℝ)
    (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ)
    (hqD : ∀ v ∈ Vs, ∀ c ∈ Cs, (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs F Cs B - ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      20 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H * cellL1 Us Vs F Cs B := by
  let K := 5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * cellL1 Us Vs F Cs B
  have hL : 0 ≤ cellL1 Us Vs F Cs B := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹ := by
    have hh : H < |(h.val : ℝ)| := by
      have hh' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt (by linarith)).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh'
    unfold DIPoisson.blockFrequency
    calc
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1 * DIPoisson.cellFrequency
            (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
            D C a.1.1 a.1.2 a.2.2 a.2.1 h.val‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1‖ *
            (5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * ((h.val : ℝ) ^ 2)⁻¹) := by
        apply sum_le_sum
        intro a ha
        have ha' := mem_product.mp ha
        have hav := (mem_product.mp ha'.1).2
        have hac := (mem_product.mp ha'.2).2
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (cellFrequency_tail_bound r j hj hj2 hD (by linarith) hY C _ _ _ _ _
            (hqD _ hav _ hac) hh) (norm_nonneg _)
      _ = _ := by rw [← sum_mul]; dsimp [K, cellL1]; ring
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs},
        ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h.val‖ :=
      DIPoisson.blockCount_truncation_norm_le _ _ hD C Us Vs F Cs B ⌊H⌋₊
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      (DIPoisson.summable_norm_blockFrequency _ _ hD C Us Vs F Cs B |>.subtype _).tsum_le_tsum
        hpoint (hs.mul_left K)
    _ = K * (∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) := tsum_mul_left
    _ ≤ K * (4 / H) := mul_le_mul_of_nonneg_left (real_square_reciprocal_tail hH) hK
    _ = _ := by dsimp [K]; field_simp; ring

end

end Erdos287.DITail
end

-- Adapted from Erdos287.DITail.Coefficients
section
namespace Erdos287.DITail

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
def coefficientMass (Us Vs : Finset ℕ+) (F : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℝ :=
  ∑ u ∈ Us, ∑ v ∈ Vs, ∑ n ∈ F, ‖B u v n‖ ^ 2

set_option maxHeartbeats 2600000 in
def coefficientL1 (Us Vs : Finset ℕ+) (F : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℝ :=
  ∑ u ∈ Us, ∑ v ∈ Vs, ∑ n ∈ F, ‖B u v n‖

set_option maxHeartbeats 2600000 in
theorem coefficientMass_nonneg (Us Vs : Finset ℕ+) (F : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    0 ≤ coefficientMass Us Vs F B :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

set_option maxHeartbeats 2600000 in
theorem cellL1_eq (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    cellL1 Us Vs F Cs B = (Cs.card : ℝ) * coefficientL1 Us Vs F B := by
  simp only [cellL1, DIPoisson.blockCells, sum_product, coefficientL1,
    sum_const, nsmul_eq_mul, mul_sum]

set_option maxHeartbeats 2600000 in
theorem coefficientL1_le (Us Vs : Finset ℕ+) (F : Finset ℤ)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) {X : ℝ} (hX : 1 ≤ X)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * X)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * X) (hF : (F.card : ℝ) ≤ 2 * X) :
    coefficientL1 Us Vs F B ≤ 3 * X ^ 2 * Real.sqrt (coefficientMass Us Vs F B) := by
  let J := Us ×ˢ (Vs ×ˢ F)
  let A : ℕ+ × (ℕ+ × ℤ) → ℝ := fun p ↦ ‖B p.1 p.2.1 p.2.2‖
  have hmass : (∑ p ∈ J, A p ^ 2) = coefficientMass Us Vs F B := by
    simp only [J, A, sum_product, coefficientMass]
  have hl1 : (∑ p ∈ J, A p) = coefficientL1 Us Vs F B := by
    simp only [J, A, sum_product, coefficientL1]
  have hU := DIZeroFrequency.card_pnat_le Us (by linarith : 0 ≤ 2 * X) hUs
  have hV := DIZeroFrequency.card_pnat_le Vs (by linarith : 0 ≤ 2 * X) hVs
  have hcard : (J.card : ℝ) ≤ 8 * X ^ 3 := by
    simp only [J, card_product, Nat.cast_mul]
    calc
      _ ≤ (2 * X) * ((2 * X) * (2 * X)) := by gcongr
      _ = _ := by ring
  have hlarge : 8 * X ^ 3 ≤ (3 * X ^ 2) ^ 2 := by
    have hp := pow_le_pow_right₀ hX (show 3 ≤ 4 by omega)
    nlinarith [pow_nonneg (by linarith : 0 ≤ X) 3]
  have hcauchy := sum_mul_sq_le_sq_mul_sq J (fun _ ↦ (1 : ℝ)) A
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hmass, hl1] at hcauchy
  have hsq : coefficientL1 Us Vs F B ^ 2 ≤
      (3 * X ^ 2 * Real.sqrt (coefficientMass Us Vs F B)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (coefficientMass_nonneg Us Vs F B)]
    exact hcauchy.trans (mul_le_mul_of_nonneg_right (hcard.trans hlarge) (coefficientMass_nonneg Us Vs F B))
  exact (sq_le_sq₀ (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity)).mp hsq

end

end Erdos287.DITail
end

-- Adapted from Erdos287.DITail.Physical
section
namespace Erdos287.DITail

noncomputable section

open Finset

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def omega : ℝ := 1 / (10 : ℝ) ^ 18

end

end Erdos287.DITail
end

import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Reflection
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Tail

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def root (z : ℝ≥0∞) := z^(1/2:ℝ)

def eventField (k m : ℕ) (c L U s : ℝ) : (Fin (k+1) → ℝ) → ℝ≥0∞ :=
  if Odd (k+1+m) then
    ((above c) ∩ {x | HardFloor.hasCentralSubset x L U}).indicator
      (fun _ ↦ ENNReal.ofReal (s^(k+1))) else fun _ ↦ 0

def squareField (k : ℕ) (c a : ℝ) (f : ℝ → ℝ) : (Fin (k+1) → ℝ) → ℝ≥0∞ :=
  (above c).indicator (fun x ↦ ENNReal.ofReal (a^(k+1)*(diff f x)^2))

def eventTerm (k m : ℕ) (c R L U s : ℝ) := rankMass R (eventField k m c L U s)

def squareTerm (k : ℕ) (c R a : ℝ) (f : ℝ → ℝ) := rankMass R (squareField k c a f)

def eventSum (m : ℕ) (c R L U s : ℝ) := ∑' k, eventTerm k m c R L U s

def squareMass (c R a : ℝ) (f : ℝ → ℝ) := ∑' k, squareTerm k c R a f

def floorTotal (c R : ℝ) (f : ℝ → ℝ) := ∑' k, floorMass k c R f

theorem eventField_measurable (k m : ℕ) (c L U s : ℝ) : Measurable (eventField k m c L U s) := by
  unfold eventField
  split
  · exact measurable_const.indicator ((above_measurable _ _).inter (HardFloor.hasCentralSubset_measurable L U))
  · exact measurable_const

theorem squareField_measurable (k : ℕ) (c a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (squareField k c a f) :=
  (ENNReal.measurable_ofReal.comp (measurable_const.mul ((diff_measurable hf).pow_const 2))).indicator
    (above_measurable _ _)

theorem cauchy_enn {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x, root (F x)*root (G x) ∂μ) ≤ root (∫⁻ x, F x ∂μ)*root (∫⁻ x, G x ∂μ) :=
  ENNReal.lintegral_mul_norm_pow_le hF.aemeasurable hG.aemeasurable (by norm_num) (by norm_num) (by norm_num)

theorem cauchy_sequence (A B : ℕ → ℝ≥0∞) :
    (∑' k, root (A k)*root (B k)) ≤ root (∑' k, A k)*root (∑' k, B k) := by
  simpa only [lintegral_count] using cauchy_enn (μ := Measure.count) (F := A) (G := B)
    (measurable_of_countable _) (measurable_of_countable _)

theorem root_mul (x y : ℝ≥0∞) : root (x*y) = root x * root y :=
  ENNReal.mul_rpow_of_nonneg x y (by norm_num)

theorem root_square (x : ℝ≥0∞) : root (x^2) = x := by
  rw [root, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem root_self_mul (x : ℝ≥0∞) : root x * root x = x := by
  rw [← root_mul, ← sq, root_square]

theorem field_cauchy (k m : ℕ) {R c L U s a : ℝ} (hs : 0 ≤ s) (_ha : 0 ≤ a) (hsa : s*a=1)
    {f : ℝ → ℝ} (hf : reflects m R f) (hc : Function.support f ⊆ Icc L U)
    (x : Fin (k+1) → ℝ) (hx : ∑ i, x i = R) :
    (above c).indicator (fun v ↦ ENNReal.ofReal |diff f v|) x ≤
      root (eventField k m c L U s x) * root (squareField k c a f x) := by
  by_cases h : x ∈ above c
  · rw [Set.indicator_of_mem h]
    by_cases hn : Odd (k+1+m)
    · by_cases hh : HardFloor.hasCentralSubset x L U
      · have hmem : x ∈ above c ∩ {v | HardFloor.hasCentralSubset v L U} := ⟨h,hh⟩
        rw [eventField, ite_eq_left hn,Set.indicator_of_mem hmem, squareField,Set.indicator_of_mem h,
          ← root_mul, ← ENNReal.ofReal_mul (pow_nonneg hs _)]
        have he : s^(k+1)*(a^(k+1)*(diff f x)^2) = |diff f x|^2 := by
          rw [← mul_assoc, ← mul_pow, hsa,one_pow,one_mul,sq_abs]
        rw [he,ENNReal.ofReal_pow (abs_nonneg _),root_square]
      · rw [HardFloor.diff_zero_of_no_subset hh hc,abs_zero,ENNReal.ofReal_zero]
        exact zero_le
    · have hn' : ¬ Odd (Fintype.card (Fin (k+1))+m) := by simpa using hn
      rw [diff_reflect_zero hf x hx hn',abs_zero,ENNReal.ofReal_zero]
      exact zero_le
  · rw [Set.indicator_of_notMem h]
    exact zero_le

theorem rank_cauchy {k : ℕ} {R : ℝ} {F G : (Fin (k+1) → ℝ) → ℝ≥0∞}
    (hm : Measurable F) (hn : Measurable G) :
    rankMass R (fun x ↦ root (F x)*root (G x)) ≤ root (rankMass R F)*root (rankMass R G) := by
  have he (x : Fin (k+1) → ℝ) :
      divided (fun x ↦ root (F x)*root (G x)) x = root (divided F x)*root (divided G x) := by
    let d := ENNReal.ofReal (1/((↑(k+1).factorial:ℝ)*∏ i, x i))
    change d * _ = root (d*F x)*root (d*G x)
    rw [root_mul,root_mul]
    calc
      _ = (root d*root d)*(root (F x)*root (G x)) := by rw [root_self_mul]
      _ = _ := by ac_rfl
  unfold rankMass slice
  simp only [he]
  exact cauchy_enn ((divided_measurable hm).comp (coord_measurable R))
    ((divided_measurable hn).comp (coord_measurable R))

theorem floorMass_cauchy (k m : ℕ) {c R L U s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hsa : s*a=1) {f : ℝ → ℝ} (hm : Measurable f) (hf : reflects m R f)
    (hc : Function.support f ⊆ Icc L U) :
    floorMass k c R f ≤ root (eventTerm k m c R L U s)*root (squareTerm k c R a f) := by
  apply le_trans _ (rank_cauchy (R := R) (eventField_measurable _ _ _ _ _ _) (squareField_measurable _ _ _ hm))
  apply setLIntegral_mono' (simplex_measurable _ _)
  intro u _
  apply mul_le_mul_right
  exact field_cauchy k m hs ha hsa hf hc (coord R u) (coord_sum _ _)

theorem floorTotal_cauchy (m : ℕ) {c R L U s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hsa : s*a=1) {f : ℝ → ℝ} (hm : Measurable f) (hf : reflects m R f)
    (hc : Function.support f ⊆ Icc L U) :
    floorTotal c R f ≤ root (eventSum m c R L U s)*root (squareMass c R a f) := by
  apply le_trans _ (cauchy_sequence _ _)
  exact tsum_le_tsum (fun k ↦ floorMass_cauchy k m hs ha hsa hm hf hc)

theorem floorTotal_original {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ 1 f) :
    (floorTotal 0 R f).toReal = ∑' k, variation R f k := by
  simp only [floorTotal, floorMass_unrestricted, variation_eq_mass _ _ hf.continuous.measurable]
  apply ENNReal.tsum_toReal_eq
  intro k
  exact ((finite_iff_integrable k R hf.continuous.measurable).mpr (density_integrable_of_contDiff k hR hf)).ne

end AquilaSpline

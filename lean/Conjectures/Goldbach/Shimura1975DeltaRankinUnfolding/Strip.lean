import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Base
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Split
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Geometry

noncomputable section
namespace DeltaRankin
open Complex MeasureTheory DRMeasure UpperHalfPlane MordellHecke
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Real MatrixGroups ModularForm ComplexConjugate

def A (z : ℍ) : ℝ := ‖ModularForm.discriminant z‖^2
def avg (y : ℝ) := ∫ x in Set.Ico (0:ℝ) 1, A (upperHalfPlaneAt (x,y))
def V (z : ℍ) := (z.im:ℂ)^12 * (A z:ℂ)
def W (s : ℂ) (z : ℍ) := (z.im:ℂ)^s * V z

lemma Ac : Continuous A := by
  have h : Continuous ModularForm.discriminant := (ModularFormClass.holo CuspForm.discriminant).continuous
  exact h.norm.pow 2
lemma vinv : IsModInv V := by
  have he : V = petersson 12 ModularForm.discriminant ModularForm.discriminant := by
    funext z
    rw [V,A,petersson, ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,mul_comm]
    norm_num
  rw [he]
  intro g z
  exact SlashInvariantFormClass.petersson_smul (Γ := 𝒮ℒ) (f := CuspForm.discriminant)
    (f' := CuspForm.discriminant) (g := Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g,rfl⟩
lemma wc (s : ℂ) : Continuous (W s) := by
  have h : Continuous (fun z : ℍ => (z.im:ℂ)) := continuous_ofReal.comp continuous_im
  exact (h.cpow continuous_const (fun z => ofReal_mem_slitPlane.mpr z.im_pos)).mul
    ((h.pow 12).mul (continuous_ofReal.comp Ac))
lemma wp (s : ℂ) (z : ℍ) : W s ((1:ℝ) +ᵥ z) = W s z := by
  unfold W
  rw [periodic_of_isModInv vinv, UpperHalfPlane.vadd_im]

lemma parse (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => a n^2 * Real.exp (-π * (4*(n:ℝ)) * y)) (↑(avg y):ℂ) := by
  have h := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp (h := 1) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
    (ModularFormClass.holo CuspForm.discriminant)
    (ModularFormClass.bdd_at_infty CuspForm.discriminant) hy
  rw [inv_one,one_mul,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc] at h
  have he (x : ℝ) : upperHalfPlaneAt (x,y) =
      (⟨(x:ℂ) + y * UpperHalfPlane.I,by simpa using hy⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simpa using upperHalfPlaneAt_coe (x := x) hy
  unfold avg A
  simp_rw [he]
  refine (Complex.hasSum_ofReal.mpr h).congr_fun fun n => ?_
  rw [ofReal_mul, ← sq]
  congr 3
  <;> ring

def M (s : ℂ) := (π:ℂ)^(-(s+11)) * Gamma (s+11) * ((4:ℂ)^(s+11))⁻¹
def Y (s : ℂ) (y : ℝ) := (y:ℂ)^(s+11-1)
lemma avgInt {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y => Y s y * (avg y:ℂ)) (Set.Ioi 0) ∧
    (∫ y in Set.Ioi (0:ℝ), Y s y * (avg y:ℂ)) = M s * series s := by
  have hp (n : ℕ) : a n^2 = 0 ∨ 0 < 4*(n:ℝ) := by
    cases n
    · simp
    · right; positivity
  have hh : Summable fun n : ℕ => ‖a n^2‖ / (4*(n:ℝ))^(s+11).re := by
    refine ((summ (s+11).re (by simp; linarith)).mul_left (((4:ℝ)^(s+11).re)⁻¹)).congr fun n => ?_
    rw [norm_pow, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have h := mellinPi (s := s+11) (F := fun y => (avg y:ℂ)) hp (by simp; linarith) parse hh
  refine ⟨h.1,h.2.trans ?_⟩
  rw [M, series,mul_assoc _ (((4:ℂ)^(s+11))⁻¹)]
  apply congrArg (((π:ℂ)^(-(s+11)) * Gamma (s+11)) * ·)
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [ofReal_mul,mul_cpow_ofReal_nonneg (by norm_num) (by positivity), ofReal_natCast,coef]
  push_cast
  ring

lemma horizontal (s : ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ((y^2)⁻¹:ℝ) • W s (upperHalfPlaneAt (x,y)) =
    Y s y * (A (upperHalfPlaneAt (x,y)):ℂ) := by
  rw [W,V, upperHalfPlaneAt_im (p := (x,y)) hy, Y, Complex.real_smul, ofReal_inv, ofReal_pow]
  have hy' : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [cpow_sub _ _ hy',cpow_add _ _ hy',cpow_one,show (11:ℂ)=((11:ℕ):ℂ) by norm_num,cpow_natCast]
  field_simp
  <;> ring

lemma avgNorm (s : ℂ) {y : ℝ} (hy : 0 < y) :
    ∫ x in Set.Ico (0:ℝ) 1, ‖((y^2)⁻¹:ℝ) • W s (upperHalfPlaneAt (x,y))‖ =
      ‖Y s y * (avg y:ℂ)‖ := by
  have h (x) : 0 ≤ A (upperHalfPlaneAt (x,y)) := sq_nonneg _
  have h0 : 0 ≤ avg y := integral_nonneg h
  simp_rw [horizontal s hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h _),
    Real.norm_of_nonneg h0, integral_const_mul]
  rfl

lemma fint (f : ℍ → ℂ) (hc : Continuous f)
    (hi : IntegrableOn (fun y : ℝ => ∫ x in Set.Ico (0:ℝ) 1,
      ‖((y^2)⁻¹:ℝ) • f (upperHalfPlaneAt (x,y))‖) (Set.Ioi 0)) :
    IntegrableOn f unitHorocycleStrip := by
  rw [integrableOn_iff_euclid measurableSet_strip, image_strip]
  have hR : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0) =
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  unfold IntegrableOn
  rw [hR]
  have hm : Measurable (fun p : ℝ × ℝ => f (upperHalfPlaneAt p)) :=
    hc.measurable.comp upper_half_plane_at_measurable
  have hme : Measurable (fun p : ℝ × ℝ => ((p.2^2)⁻¹:ℝ) • f (upperHalfPlaneAt p)) :=
    (measurable_snd.pow_const 2).inv.smul hm
  refine (integrable_prod_iff' hme.aestronglyMeasurable).mpr ⟨?_,hi⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change IntegrableOn (fun x : ℝ => ((y^2)⁻¹:ℝ) • f (upperHalfPlaneAt (x,y))) (Set.Ico 0 1)
  simp_rw [upper_half_plane_at_mk _ (show 0 < y from hy)]
  have ht : Continuous (fun x : ℝ => ((y^2)⁻¹:ℝ) • f (halfPlanePoint x y hy)) :=
    (hc.comp (continuous_half_plane_row hy)).const_smul ((y^2)⁻¹:ℝ)
  exact ht.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

lemma stripInt {s : ℂ} (hs : 1 < s.re) : IntegrableOn (W s) unitHorocycleStrip := by
  apply fint _ (wc s)
  exact IntegrableOn.congr_fun (avgInt hs).1.integrable.norm
    (fun y hy => (avgNorm s hy).symm) measurableSet_Ioi

lemma stripEq {s : ℂ} (hs : 1 < s.re) :
    (∫ z in unitHorocycleStrip, W s z) = M s * series s := by
  rw [integral_strip_eq (stripInt hs),← (avgInt hs).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc, ← integral_smul]
  simp_rw [horizontal s hy, integral_const_mul, integral_complex_ofReal]
  rfl

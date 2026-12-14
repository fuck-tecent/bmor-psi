import Conjectures.Tfc.Remark11ExplicitOptimizer.TraceLimit
import Conjectures.Tfc.Remark11ExplicitOptimizer.TraceBound
import Conjectures.Tfc.Remark11ExplicitOptimizer.TraceVariation

/-!
# Euclidean and spherical Riesz energies

For every bounded measurable multiplier of the bubble source, the
same positive constant converts the spherical energy into a Euclidean
pairing. The constant will cancel in the comparison.
-/

noncomputable section
open MeasureTheory Filter TfcRemark11SphereAux
open scoped Topology
open TfcTf000.SphericalTests TfcTf000.PotentialComparison TfcTf000.GroundVariation
open RemarkTrace (E cut upper)

namespace TfcTf000.PotentialComparison
variable {P : Parameters} {b : ℝ} {v : Profile P.N}

theorem stereo_meas (N : ℕ) (b : ℝ) : Measurable (stereo (N := N) b) := by
  have ht : Continuous (fun x : Space N => b • x) := by fun_prop
  exact (show Continuous (stereo (N := N) b) from
    (continuous_omegaFun.comp ht).subtype_mk _).measurable

private theorem pair_int_bdd (hP : P.IsAdmissible) (hv : AdmissibleFunction P v)
    {f : Profile P.N} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (coulombPairIntegrand P (absPow P.p v*f) (absPow P.p v*f))
      ((lebesgue P.N).prod (lebesgue P.N)) := by
  let μ := (lebesgue P.N).prod (lebesgue P.N)
  have ht := hv.coulomb_integrable hP
  have h₁ := ht.mul_bdd (hf.comp measurable_fst).aestronglyMeasurable
    (ae_of_all μ fun z => (Real.norm_eq_abs _).trans_le (hM z.1))
  have h₂ := h₁.mul_bdd (hf.comp measurable_snd).aestronglyMeasurable
    (ae_of_all μ fun z => (Real.norm_eq_abs _).trans_le (hM z.2))
  apply h₂.congr
  filter_upwards with z
  simp only [Function.comp_apply,coulombPairIntegrand,Pi.mul_apply]
  ring

def conversion (P : Parameters) (b c : ℝ) (v : Profile P.N) :=
  rieszConstant P.N P.alpha * c^2 * row P.N P.alpha / b^(P.alpha-P.N) *
    massL2 v * massL2 v

theorem conversion_nonneg (hP : P.IsAdmissible) (hb : 0 < b) (c : ℝ) (v : Profile P.N) :
    0 ≤ conversion P b c v := by
  have hr := (spherical_eigen hP.1 hP.alpha_pos hP.alpha_lt_N).1
  have hk := rieszConstant_pos hP.alpha_pos hP.alpha_lt_N
  have hm := massL2_nonneg v
  unfold conversion
  positivity

theorem transfer_pair (hP : P.IsAdmissible) (hb : 0 < b) {a c : ℝ}
    (hv : AdmissibleFunction P v)
    (h₂ : ∀ x, |v x|^2 = a*(OmegaFun P.N (b • x))^P.N*height (stereo b x))
    (hp : ∀ x, |v x|^P.p = c * (OmegaFun P.N (b • x))^((P.alpha-P.N)/2) * |v x|^2)
    {F : Sphere P.N → ℝ} (hm : Measurable F) {M : ℝ} (hM : ∀ y, |F y| ≤ M) :
    pair P v (fun x => F (stereo b x)) =
      conversion P b c v * E P.alpha (fun y => height y*F y) := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  let := probability P.N
  let f := fun x => F (stereo b x)
  let A := act (prob P.N) (normalized P.alpha) (fun y => height y*F y)
  let L := rieszConstant P.N P.alpha * c^2 * row P.N P.alpha / b^(P.alpha-P.N) * massL2 v
  have hi := pair_int_bdd (f := fun x => F (stereo b x)) hP hv (hm.comp (stereo_meas P.N b)) (fun x => hM (stereo b x))
  have hA : Measurable A := by
    have h : Measurable (fun z : Sphere P.N × Sphere P.N =>
        normalized P.alpha z.1 z.2*(height z.2*F z.2)) :=
      (chord_meas _ _).mul (((height_meas _).mul hm).comp measurable_snd)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hs := square_image hP.1 hb h₂ (fun y => F y*A y) (hm.mul hA)
  have he : conversion P b c v * E P.alpha (fun y => height y*F y) =
      L*∫ x, |v x|^2*(F (stereo b x)*A (stereo b x)) := by
    rw [hs,conversion,E,mul_assoc _ (massL2 v) (∫ y, _ ∂prob P.N)]
    simp only [L,A,mul_assoc]
  rw [he,← integral_const_mul,pair,coulombPair,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  have ht := transfer_action (f := f) hP hb h₂ hp hm (ae_of_all _ fun _ => rfl) x
  change |v x|^P.p * (∫ y, rieszKernel P.N P.alpha (x-y)*(|v y|^P.p*f y)) =
    L * |v x|^2 * A (stereo b x) at ht
  change (∫ y, (|v x|^P.p*f x)*(rieszKernel P.N P.alpha (x-y)*(|v y|^P.p*f y))) =
    L * (|v x|^2*(f x*A (stereo b x)))
  rw [integral_const_mul]
  linear_combination f x * ht

private theorem coord_bound (i : Fin (P.N+1)) (y : Sphere P.N) : |coord P.N i y| ≤ 1 := by
  have h : (∑ j, coord P.N j y^2) = 1 := by
    change (∑ j, y.val j ^ 2) = 1
    rw [← norm_sq_euc,show ‖y.val‖ = 1 by simpa only [Metric.mem_sphere,dist_zero_right] using y.2,
      one_pow]
  have ht := (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => coord P.N j y ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq h
  nlinarith [sq_abs (coord P.N i y)]

theorem pair_one_eq (hP : P.IsAdmissible) (hv : AdmissibleFunction P v) :
    pair P v 1 = interaction P v := by
  rw [hv.interaction_eq_coulombPair hP,pair,mul_one]

open TfcOptimizer (axisCoord)
theorem trace_lower_step (hP : P.IsAdmissible) (hb : 0 < b) {a c : ℝ}
    (hv : AdmissibleFunction P v)
    (h₂ : ∀ x, |v x|^2 = a*(OmegaFun P.N (b • x))^P.N*height (stereo b x))
    (hp : ∀ x, |v x|^P.p = c * (OmegaFun P.N (b • x))^((P.alpha-P.N)/2) * |v x|^2)
    {F : Sphere P.N → ℝ} (hm : Measurable F) {M : ℝ} (hM : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hf : (∫ y, height y*F y ∂prob P.N) ≤ 1)
    (hz : (∫ y, (1-coord P.N (Fin.last P.N) y)*(height y*F y) ∂prob P.N) ≤
       1-1/((P.N:ℝ)+1)) :
    cut P.N P.alpha * pair P v (fun x => F (stereo b x)) -
      (cut P.N P.alpha-upper P.N P.alpha) * interaction P v ≤
      ∑ i, pair P v (fun x => axisCoord P.N b i x * F (stereo b x)) := by
  let H := fun y => height y * F y
  let R := conversion P b c v
  have hH (y) : 0 ≤ H y ∧ H y ≤ 2*M := by
    obtain ⟨hl,hu⟩ := abs_le.mp (coord_bound (P := P) (Fin.last P.N) y)
    unfold H height
    exact ⟨mul_nonneg (by linarith) (hM y).1,
      mul_le_mul (by linarith) (hM y).2 (hM y).1 (by norm_num)⟩
  have hlo := RemarkTrace.trace_bound hP.1 hP.alpha_pos hP.alpha_lt_N H
    ((height_meas _).mul hm) (fun y => (abs_of_nonneg (hH y).1).trans_le (hH y).2)
    (integral_nonneg fun y => (hH y).1) hf hz
  have h0 : interaction P v = R * E (N := P.N) P.alpha height := by
    rw [← pair_one_eq hP hv]
    have h := transfer_pair (F := fun _ => 1) hP hb hv h₂ hp measurable_const
      (fun _ => le_rfl)
    simpa only [mul_one,Pi.one_def] using h
  have h₁ := transfer_pair (F := F) hP hb hv h₂ hp hm
    (fun y => (abs_of_nonneg (hM y).1).trans_le (hM y).2)
  have hi (i : Fin (P.N+1)) : pair P v (fun x => axisCoord P.N b i x * F (stereo b x)) =
      R * E P.alpha (fun y => coord P.N i y * H y) := by
    have h := transfer_pair (F := fun y => coord P.N i y*F y) hP hb hv h₂ hp
      ((coord P.N i).continuous.measurable.mul hm) (M := M) (fun y => by
        rw [abs_mul,abs_of_nonneg (hM y).1]
        exact (mul_le_of_le_one_left (hM y).1 (coord_bound (P := P) i y)).trans (hM y).2)
    rw [show (fun y => height y*(coord P.N i y*F y)) = (fun y => coord P.N i y * H y) from
      funext fun y => mul_left_comm _ _ _] at h
    exact h
  rw [h₁,h0]
  simp_rw [hi]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left hlo (conversion_nonneg hP hb c v)
  rw [mul_sub,mul_left_comm R (cut P.N P.alpha),mul_left_comm R (cut P.N P.alpha-upper P.N P.alpha)] at h
  exact h

theorem trace_lower {u : Profile P.N}
    (hP : P.IsAdmissible) (hb : 0 < b) {a c : ℝ}
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v) (hv' : ∀ x, 0 < |v x|)
    (h₂ : ∀ x, |v x|^2 = a*(OmegaFun P.N (b • x))^P.N*height (stereo b x))
    (hp : ∀ x, |v x|^P.p = c * (OmegaFun P.N (b • x))^((P.alpha-P.N)/2) * |v x|^2)
    (F : ℕ → Sphere P.N → ℝ) (hm : ∀ j, Measurable (F j))
    (hM : ∀ j y, 0 ≤ F j y ∧ F j y ≤ (j:ℝ))
    (he : ∀ j, ∀ᵐ x ∂lebesgue P.N, F j (stereo b x) = min (|u x|^P.p/|v x|^P.p) (j:ℝ))
    (hw : ∀ j, (∫ y, height y*F j y ∂prob P.N) ≤ 1 ∧
      (∫ y, (1-coord P.N (Fin.last P.N) y)*(height y*F j y) ∂prob P.N) ≤
       1-1/((P.N:ℝ)+1)) :
    cut P.N P.alpha * interaction P u - (cut P.N P.alpha-upper P.N P.alpha) * interaction P v ≤
      ∑ i, pair P u (axisCoord P.N b i) := by
  let g : ℕ → Profile P.N := fun j x => F j (stereo b x)
  have h₀ : Tendsto (fun j => pair P v (g j)) atTop (𝓝 (interaction P u)) := by
    have h := pair_clip_limit hP hu hv hv' (k := 1) measurable_const
      (fun _ => by simp) g he
    rw [pair_one_eq hP hu] at h
    simpa only [Pi.one_apply,one_mul] using h
  have h₁ : Tendsto (fun j => ∑ i, pair P v (fun x => axisCoord P.N b i x * g j x)) atTop
      (𝓝 (∑ i, pair P u (axisCoord P.N b i))) := by
    apply tendsto_finsetSum
    intro i _
    exact pair_clip_limit hP hu hv hv' (TfcOptimizer.axis_meas b i) (TfcOptimizer.axis_bd b i) g he
  exact le_of_tendsto_of_tendsto
    ((h₀.const_mul (cut P.N P.alpha)).sub_const ((cut P.N P.alpha-upper P.N P.alpha)*interaction P v))
    h₁ (Eventually.of_forall fun j => trace_lower_step hP hb hv h₂ hp (hm j) (hM j) (hw j).1 (hw j).2)

end TfcTf000.PotentialComparison

import Conjectures.Tfc.Tf052.Prior45CollisionOrth
import Conjectures.Tfc.Tf052.Prior45TransferForms
import Conjectures.Tfc.Tf052.Prior45Plane
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
variable {N : ℕ} {m C δ ε : ℝ} {f g W : Profile N}

private theorem trialCross (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (wf : Integrable (fun x => W x*f x^2) volume)
    (wg : Integrable (fun x => W x*g x^2) volume) :
    Integrable (fun x => W x*f x*g x) volume := by
  refine (wf.norm.add wg.norm).mono' ?_ ?_
  · have eq : (fun x => W x*f x*g x) = fun x => (W x*f x^2/f x)*g x := by
      funext x
      by_cases h : f x = 0
      · simp [h]
      field_simp
    rw [eq]
    exact ((wf.aemeasurable.div hf.aestronglyMeasurable.aemeasurable).mul
      hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow]
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith [sq_nonneg (|f x|-|g x|)]

private theorem trialLin {X : Type} [MeasurableSpace X] {μ : Measure X} {F G H : X → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) (hH : Integrable H μ) (s t r : ℝ) :
    Integrable (fun x=>s*F x+t*G x+r*H x) μ ∧
    (∫ x,s*F x+t*G x+r*H x ∂μ) = s*(∫ x,F x ∂μ)+t*(∫ x,G x ∂μ)+r*(∫ x,H x ∂μ) := by
  have h1 := hF.const_mul s
  have h2 := hG.const_mul t
  have h3 := hH.const_mul r
  refine ⟨(h1.add h2).add h3,?_⟩
  rw [integral_add (f:=fun x=>s*F x+t*G x) (h1.add h2) h3, integral_add h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul]

theorem trialPoly (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (wf : Integrable (fun x => W x*f x^2) volume)
    (wg : Integrable (fun x => W x*g x^2) volume)
    (wc : (∫ x,W x*f x*g x)=0)
    (ef : (∫ x,W x*f x^2)=criticalForm f-2*δ)
    (eg : (∫ x,W x*g x^2)=criticalForm g) (u v : ℝ) :
    Integrable (fun x => W x*(u*f x+v*g x)^2) volume ∧
    (∫ x,W x*(u*f x+v*g x)^2)=u^2*(criticalForm f-2*δ)+v^2*criticalForm g := by
  have eq (x : Space N) : W x*(u*f x+v*g x)^2 =
      u^2*(W x*f x^2)+2*u*v*(W x*f x*g x)+v^2*(W x*g x^2) := by ring
  simp only [eq]
  have pr := trialLin wf (trialCross hf hg wf wg) wg (u^2) (2*u*v) (v^2)
  rw [wc,ef,eg,mul_zero,add_zero] at pr
  exact pr

theorem trialCost {V : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ac : a*C ≤ 1/2)
    (hf : MemLp f 2 volume) (wf : Integrable (fun x => W x*f x^2) volume)
    (cv : Continuous V) (lb : ∀ r : ℝ, 0 ≤ r → -C ≤ V r)
    (ub : ∀ᵐ x ∂volume, V ‖x‖ ≤ W x+ε/4) :
    Integrable (fun x=>V ‖x‖*f x^2) volume ∧
    massL2 f/2 ≤ (∫ x,f x^2/(1/(1+a*V ‖x‖))) ∧
    (∫ x,f x^2/(1/(1+a*V ‖x‖))) ≤
      massL2 f + a*((∫ x,W x*f x^2)+ε/4*massL2 f) := by
  have h1 := hf.integrable_sq.const_mul (-C)
  have h2 : Integrable (fun x=> W x*f x^2+ε/4*f x^2) volume :=
    wf.add (hf.integrable_sq.const_mul (ε/4))
  have lo : ∀ᵐ x ∂volume, -C*f x^2 ≤ V ‖x‖*f x^2 := by
    filter_upwards with x
    exact mul_le_mul_of_nonneg_right (lb _ (norm_nonneg _)) (sq_nonneg _)
  have hi : ∀ᵐ x ∂volume, V ‖x‖*f x^2 ≤ W x*f x^2+ε/4*f x^2 := by
    filter_upwards [ub] with x hx
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hv : Integrable (fun x=>V ‖x‖*f x^2) volume := by
    refine (h1.norm.add h2.norm).mono' ?_ ?_
    · exact ((cv.comp continuous_norm).aestronglyMeasurable.mul hf.integrable_sq.aestronglyMeasurable)
    filter_upwards [lo,hi] with x hx hy
    simp only [Pi.add_apply,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (-C*f x^2), abs_nonneg (W x*f x^2+ε/4*f x^2)],
      by linarith [le_abs_self (W x*f x^2+ε/4*f x^2),abs_nonneg (-C*f x^2)]⟩
  have hlo := integral_mono_ae h1 hv lo
  have hhi := integral_mono_ae hv h2 hi
  rw [integral_const_mul] at hlo
  rw [integral_add wf (hf.integrable_sq.const_mul (ε/4)),integral_const_mul] at hhi
  have eq : (∫ x,f x^2) = massL2 f := by simp only [massL2,lebesgue,sq_abs]
  rw [eq] at hlo hhi
  rw [(formIdentity (V:=V) hf hv a).2]
  refine ⟨hv,?_,add_le_add_right (mul_le_mul_of_nonneg_left hhi ha.le) _⟩
  have pos : 0 ≤ massL2 f := by rw [←eq]; exact integral_nonneg (fun _=>sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hlo ha.le,mul_le_mul_of_nonneg_right ac pos]
end TF45

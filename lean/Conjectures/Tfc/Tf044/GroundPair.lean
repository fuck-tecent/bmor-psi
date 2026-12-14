import Conjectures.Tfc.Tf044.Ground
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF44
variable {N : ℕ} {m α : ℝ} {f h : Profile N} {v : ℝ → ℝ}


def P (N : ℕ) (α : ℝ) (v : ℝ → ℝ) := pairIntegrand (rieszKernel N α) (pull N v) (pull N v)

lemma symmK (x y : Space N) (α : ℝ) : rieszKernel N α (y-x) = rieszKernel N α (x-y) := by
  rw [← neg_sub]
  simp only [rieszKernel,rieszKernelWithOrigin,neg_eq_zero,norm_neg]

lemma boundP (ha : 0 < α) (han : α < N) (p : Space N × Space N) :
    ‖P N α v p‖ ≤ diag N α v p + diag N α v p.swap := by
  rcases p with ⟨x,y⟩
  let K := rieszKernel N α (x-y)*pot N y*pot N x
  have hk : 0 ≤ K := mul_nonneg (mul_nonneg (rieszKernel_nonneg ha han _) (potNN _)) (potNN _)
  simp only [P,pairIntegrand,diag,pull,Prod.swap_prod_mk,Real.norm_eq_abs,symmK x y]
  rw [abs_le]
  have h1 := mul_nonneg hk (sq_nonneg (v (Real.log ‖x‖) + v (Real.log ‖y‖)))
  have h2 := mul_nonneg hk (sq_nonneg (v (Real.log ‖x‖) - v (Real.log ‖y‖)))
  unfold K at h1 h2
  constructor <;> linarith only [h1,h2]

lemma jumpEq : (fun p => rieszConstant N α * jump N α v p) =
    (fun p => diag N α v p + diag N α v p.swap - 2*P N α v p) := by
  ext ⟨x,y⟩
  simp only [jump,diag,P,pairIntegrand,pull,Prod.swap_prod_mk,symmK x y]
  by_cases h : x-y = 0
  · simp [sub_eq_zero.mp h]
  rw [rieszKernel,rieszKernelWithOrigin,ite_eq_right h]
  ring

lemma groundPair (hn : 1 ≤ N) (hv : Measurable v) (hr : Rows N α)
    (hm : Integrable (fun x => ‖x‖^α*(pull N v x)^2) volume) (ha : 0 < α) (han : α < N) :
    Integrable (P N α v) (dv N) ∧ Integrable (jump N α v) (dv N) ∧
    pairEnergy (rieszKernel N α) (pull N v) (pull N v) =
      kappa N α*(∫ x, ‖x‖^α*(pull N v x)^2)-rieszConstant N α/2*(∫ p,jump N α v p ∂dv N) := by
  obtain ⟨hi,he⟩ := diagInt hn hv hr hm ha han
  have hs : Integrable (fun p => diag N α v p.swap) (dv N) := hi.swap
  have hsum : Integrable (fun p => diag N α v p + diag N α v p.swap) (dv N) := hi.add hs
  have hp : Integrable (P N α v) (dv N) := by
    apply hsum.mono' _ (.of_forall (boundP ha han))
    exact ((((pullMeas hv).comp measurable_fst).mul ((rieszKernel_measurable N α).comp
      (measurable_fst.sub measurable_snd))).mul ((pullMeas hv).comp measurable_snd)).aestronglyMeasurable
  have hj : Integrable (jump N α v) (dv N) := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (rieszConstant_pos ha han).ne') _).mp
    rw [jumpEq]
    exact hsum.sub (hp.const_mul _)
  have es : (∫ p,diag N α v p.swap ∂dv N) = ∫ p,diag N α v p ∂dv N := integral_prod_swap _
  have e := congrArg (fun H => ∫ p,H p ∂dv N) (jumpEq (N:=N) (v:=v) (α:=α))
  dsimp only at e
  rw [integral_const_mul,integral_sub hsum (hp.const_mul _),integral_add hi hs,es,he,
      integral_const_mul] at e
  refine ⟨hp,hj,?_⟩
  change (∫ p, P N α v p ∂dv N) = _
  linarith only [e]
end TF44

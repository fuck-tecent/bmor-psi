import Conjectures.Tfc.Tf052.Prior45Radial
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation

noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero N11
namespace TF45
variable {N : ℕ} {w : ℝ → ℝ} {a : ℝ} {T : N11.Op N}

def ρ (w : ℝ → ℝ) (x : N11.H N) (y : Space N) := Real.sqrt (w ‖y‖)*x.val y

theorem rho_mem (hw : Wt N a w) (x : N11.H N) : MemLp (ρ w x) 2 volume := by
  refine (Lp.memLp x.val).of_le_mul (c:=Real.sqrt (w 0))
    ((C11.measurable hw).sqrt.aestronglyMeasurable.mul (Lp.memLp x.val).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [ρ,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hw.anti.antitoneOn
    (Set.mem_Ici.mpr le_rfl) (norm_nonneg y) (norm_nonneg y))) (abs_nonneg _)

theorem rho_inner (hw : Wt N a w) (x y : N11.H N) :
    Integrable (fun z => ρ w x z*ρ w y z/w ‖z‖) volume ∧
    (∫ z, ρ w x z*ρ w y z/w ‖z‖)=inner ℝ x y := by
  have eq (z : Space N) : ρ w x z*ρ w y z/w ‖z‖ = x.val z*y.val z := by
    have hp := hw.pos _ (show ‖z‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _)
    unfold ρ
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt hp.le,mul_div_cancel_left₀ _ hp.ne']
  simp only [eq]
  refine ⟨(Lp.memLp x.val).integrable_mul (Lp.memLp y.val),?_⟩
  change _ = inner ℝ x.val y.val
  simp only [L2.inner_def,Real.inner_apply]

theorem rho_int (hw : Wt N a w) (x : N11.H N) :
    Integrable (fun z => (ρ w x z)^2/w ‖z‖) volume := by
  simpa only [sq] using (rho_inner hw x x).1

theorem rho_norm (hw : Wt N a w) (x : N11.H N) :
    (∫ z, (ρ w x z)^2/w ‖z‖)=‖x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq,sq] using (rho_inner hw x x).2

theorem rho_lin (w : ℝ → ℝ) (x y : N11.H N) (c d : ℝ) :
    ρ w (c • x+d • y) =ᵐ[volume] fun z => c*ρ w x z+d*ρ w y z := by
  filter_upwards [Lp.coeFn_add (c • x.val) (d • y.val),Lp.coeFn_smul c x.val,
    Lp.coeFn_smul d y.val] with z hz hx hy
  change Real.sqrt (w ‖z‖)*((c • x.val+d • y.val) z) = _
  rw [hz,Pi.add_apply,hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  unfold ρ
  ring

theorem rho_onto (hw : Wt N a w) {f : Profile N} (hm : AEMeasurable f volume)
    (hr : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖)
    (hi : Integrable (fun x => f x^2/w ‖x‖) volume) : ∃ x:N11.H N, ρ w x =ᵐ[volume] f := by
  let g := fun x => f x/Real.sqrt (w ‖x‖)
  have hg : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq (hm.div (C11.measurable hw).sqrt.aemeasurable).aestronglyMeasurable).mpr ?_
    apply hi.congr
    filter_upwards with z
    rw [Pi.div_apply,div_pow, Real.sq_sqrt (hw.pos _ (norm_nonneg z)).le]
  obtain ⟨F,hF⟩ := hr
  have he : hg.toLp g ∈ N11.H N := by
    refine ⟨fun r => F r/Real.sqrt (w r),?_⟩
    filter_upwards [hg.coeFn_toLp,hF] with x hx hx'
    rw [hx]; unfold g; rw [hx']
  refine ⟨⟨_,he⟩,?_⟩
  filter_upwards [hg.coeFn_toLp] with z hz
  change Real.sqrt (w ‖z‖)*(hg.toLp g z) = _
  rw [hz]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg z))).ne'

theorem rho_pair (hw : Wt N a w) (ht : Acts a w T) (x y : N11.H N) :
    Integrable (pairIntegrand (rieszKernel N a) (ρ w x) (ρ w y)) (volume.prod volume) ∧
    pairEnergy (rieszKernel N a) (ρ w x) (ρ w y) = inner ℝ x (T y) := by
  obtain ⟨S,hS,-⟩ := C11.make hw
  have hi : Integrable (pairIntegrand (rieszKernel N a) (ρ w x) (ρ w y)) (volume.prod volume) := by
    apply (S.bilinear y.val x.val).congr
    filter_upwards with z
    change S.A z.1 z.2 * x.val z.1 * y.val z.2 = _
    rw [hS]
    change Real.sqrt (w ‖z.1‖)*rieszKernel N a (z.1-z.2)*Real.sqrt (w ‖z.2‖) *
      x.val z.1 * y.val z.2 = _
    unfold pairIntegrand ρ
    ring
  refine ⟨hi,?_⟩
  change _ = inner ℝ x.val (T y).val
  rw [pairEnergy, lebesgue, integral_prod _ hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht.act y] with z hz
  rw [Real.inner_apply,hz,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold pairIntegrand ρ
  ring
end TF45

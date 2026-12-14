import Conjectures.Tfc.Tf042.Obstruction
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF44
variable {N : ℕ} {m α : ℝ} {f h : Profile N} {v : ℝ → ℝ}

abbrev dv (N : ℕ) := (volume : Measure (Space N)).prod (volume : Measure (Space N))
def kappa (N : ℕ) (α : ℝ) := 2^(-α)*Real.Gamma (((N:ℝ)/2-α)/2)/Real.Gamma (((N:ℝ)/2+α)/2)
def pot (N : ℕ) (x : Space N) := ‖x‖^(-((N:ℝ)/2))
def pull (N : ℕ) (v : ℝ → ℝ) : Profile N := fun x => pot N x*v (Real.log ‖x‖)
def jump (N : ℕ) (α : ℝ) (v : ℝ → ℝ) (p : Space N × Space N) :=
  ‖p.1-p.2‖^(α-(N:ℝ))*pot N p.1*pot N p.2*(v (Real.log ‖p.1‖)-v (Real.log ‖p.2‖))^2
def diag (N : ℕ) (α : ℝ) (v : ℝ → ℝ) (p : Space N × Space N) :=
  rieszKernel N α (p.1-p.2)*pot N p.2*pot N p.1*v (Real.log ‖p.1‖)^2

def Rows (N : ℕ) (α : ℝ) : Prop := ∀ x : Space N, x≠0 →
  Integrable (fun y => rieszKernel N α (x-y)*pot N y) volume ∧
  (∫ y,rieszKernel N α (x-y)*pot N y) = kappa N α*‖x‖^(α-(N:ℝ)/2)

lemma potMeas (N : ℕ) : Measurable (pot N) := by unfold pot; fun_prop
lemma potNN (x : Space N) : 0 ≤ pot N x := Real.rpow_nonneg (norm_nonneg _) _
lemma pullMeas (hv : Measurable v) : Measurable (pull N v) :=
  (potMeas N).mul (hv.comp measurable_norm.log)
lemma jumpMeas (hv : Measurable v) : Measurable (jump N α v) := by
  unfold jump pot
  fun_prop
lemma jumpNN (p : Space N × Space N) : 0 ≤ jump N α v p := by
  unfold jump pot
  positivity

set_option maxHeartbeats 800000 in
lemma diagInt (hn : 1 ≤ N) (hv : Measurable v) (hr : Rows N α) (hm : Integrable
    (fun x => ‖x‖^α*(pull N v x)^2) volume) (ha : 0 < α) (han : α < N) :
    Integrable (diag N α v) (dv N) ∧ (∫ p, diag N α v p ∂dv N) =
      kappa N α*(∫ x, ‖x‖^α*(pull N v x)^2) := by
  let _ : NeZero N := ⟨by omega⟩
  have hd : Measurable (diag N α v) := by
    unfold diag
    exact ((((rieszKernel_measurable N α).comp (measurable_fst.sub measurable_snd)).mul
      ((potMeas N).comp measurable_snd)).mul ((potMeas N).comp measurable_fst)).mul
        ((hv.comp measurable_fst.norm.log).pow_const _)
  have aux : ∀ᵐ x : Space N ∂volume, Integrable (fun y => diag N α v (x,y)) volume ∧
      (∫ y, diag N α v (x,y)) = kappa N α*(‖x‖^α*(pull N v x)^2) := by
    filter_upwards [volume.ae_ne (0:Space N)] with x hx
    obtain ⟨hi,he⟩ := hr x hx
    refine ⟨(hi.mul_const (pot N x)).mul_const (v (Real.log ‖x‖)^2),?_⟩
    simp only [diag]
    rw [integral_mul_const,integral_mul_const,he]
    have hp := norm_pos_iff.mpr hx
    unfold pull pot
    rw [show α-(N:ℝ)/2 = α + -((N:ℝ)/2) by ring, Real.rpow_add hp]
    ring
  have hi : Integrable (diag N α v) (dv N) := by
    refine (integrable_prod_iff hd.aestronglyMeasurable).mpr ⟨aux.mono fun _ h => h.1,?_⟩
    refine (hm.const_mul (kappa N α)).congr ?_
    filter_upwards [aux] with x hx
    rw [← hx.2]
    apply integral_congr_ae
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (mul_nonneg (mul_nonneg (rieszKernel_nonneg ha han _) (potNN _))
      (potNN _)) (sq_nonneg _)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,← integral_const_mul]
  exact integral_congr_ae (aux.mono fun _ hx => hx.2)
end TF44

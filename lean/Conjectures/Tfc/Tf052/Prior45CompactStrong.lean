import Conjectures.Tfc.Tf052.Prior45CompactTail

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45
variable {N : ℕ}

theorem normLimit {h : ℕ → Profile N} {f : Profile N} (hf : MemLp f 2 volume)
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, (∫ x,(h i x)^2) = 1)
    (hle : 1 ≤ massL2 f)
    (hw : Tendsto (fun n => ∫ x, f x * h n x) atTop (𝓝 (∫ x, f x * f x))) :
    Tendsto (fun j => eLpNorm (h j - f) 2 volume) atTop (𝓝 0) := by
  let F := hf.toLp f
  let H := fun i => (hm i).toLp (h i)
  have hs (g : Profile N) (hg : MemLp g 2 volume) :
      ‖hg.toLp g‖^2 = ∫ x, (g x)^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,sq]
  have he (i : ℕ) : ‖F - H i‖^2 ≤ 2 * (∫ x, f x*f x) - 2 * (∫ x, f x*h i x) := by
    have hi : inner ℝ F (H i) = ∫ x, f x * h i x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, (hm i).coeFn_toLp] with x hx hy
      rw [Real.inner_apply,show F x = f x from hx,show H i x = h i x from hy]
    rw [norm_sub_sq_real,hi,show ‖F‖^2 = _ from hs f hf,show ‖H i‖^2 = _ from hs _ (hm i),hu]
    have hle0 : 1 ≤ ∫ x, (f x)^2 := by simpa only [massL2,sq_abs,lebesgue] using hle
    simp only [sq] at hle0 ⊢
    linarith
  have ht : Tendsto (fun n => ‖F - H n‖^2) atTop (𝓝 0) := by
    have hzero := tendsto_const_nhds (x:=2 * (∫ x, f x * f x)) |>.sub (hw.const_mul 2)
    rw [sub_self] at hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun i => sq_nonneg _) he
  have ht' := ENNReal.tendsto_ofReal ht.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,ENNReal.ofReal_zero] at ht'
  apply ht'.congr'
  refine Eventually.of_forall fun i => ?_
  change ENNReal.ofReal ‖F - H i‖ = eLpNorm (h i - f) 2 volume
  rw [eLpNorm_sub_comm,← Lp.eNorm_toLp (hf.sub (hm i)),MemLp.toLp_sub]
  exact ofReal_norm _
end TF45

import Conjectures.Tfc.Route256.ExistenceBounds
namespace GroundTilt
open MeasureTheory RedRadius
theorem pair_comm {f g : X → ℝ} (hf : MemLp f tHLS μ) (hg : MemLp g tHLS μ) : pair f g = pair g f := by
  rw [pair_eq_prod hf hg,pair_eq_prod hg hf,← integral_prod_swap (fun z : X × X => K (z.1-z.2)*(g z.1*f z.2))]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [Prod.swap]
  have he : K (z.2-z.1) = K (z.1-z.2) := by
    unfold K
    rw [norm_sub_rev z.2 z.1]
    simp only [sub_eq_zero,eq_comm]
  rw [he,mul_comm (g z.2)]
theorem pair_add_left {f g h : X → ℝ} (hf : MemLp f tHLS μ) (hg : MemLp g tHLS μ) (hh : MemLp h tHLS μ) :
    pair (f+g) h = pair f h + pair g h := by
  rw [pair_eq_prod (hf.add hg) hh,pair_eq_prod hf hh,pair_eq_prod hg hh,←integral_add (hls_spec hf hh).1 (hls_spec hg hh).1]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.add_apply]
  ring
theorem pair_scale_left (a : ℝ) (f g : X → ℝ) : pair (fun x => a*f x) g = a*pair f g := by
  unfold pair
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_assoc _ _ _
theorem pair_quadratic {f g : X → ℝ} (hf : MemLp f tHLS μ) (hg : MemLp g tHLS μ) (a : ℝ) :
    let s := fun x => a*g x
    pair (f+s) (f+s) = pair f f + 2*a*pair g f + a^2*pair g g := by
  let s := fun x => a*g x
  have hs : MemLp s tHLS μ := hg.const_mul a
  change pair (f+s) (f+s) = _
  rw [pair_add_left hf hs (hf.add hs),pair_comm hf (hf.add hs),pair_comm hs (hf.add hs),pair_add_left hf hs hf,pair_add_left hf hs hs,pair_comm hf hs]
  dsimp only [s]
  rw [pair_scale_left,pair_scale_left,pair_comm hg hs]
  dsimp only [s]
  rw [pair_scale_left]
  ring
end GroundTilt

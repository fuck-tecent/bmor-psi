import Conjectures.Tfc.Tf047.RootsBase
import Conjectures.Tfc.Tf047.PeakLimit

open TfcTf000 MeasureTheory Filter Topology
namespace TF47

theorem State.lawLimit {N : ℕ} {s : Family N (4/3) 4} {C : ℕ → ℝ}
    (a : State s C) (hq : ∀ i,s.q i=4) (x : ℕ → Space N) {y : ℝ}
    (ty : Tendsto (fun i => a.ρ i (x i)) atTop (𝓝 y)) :
    Tendsto (fun i => ∫ z, rieszKernel N (s.α i) (x i-z)*a.ρ i z) atTop (𝓝 (law y)) := by
  have hn (i : ℕ) : s.n i = 3 := by rw [Family.n,hq]; norm_num
  have hθ : Tendsto s.θ atTop (𝓝 (1/2)) := by
    have h := (((s.ta.div_const (N:ℝ)).const_add 1).mul_const 3).sub_const 2
    rw [zero_div] at h
    convert h.const_mul (1/2) using 1
    · funext i
      rw [s.theta_formula,hn]
      ring
    · norm_num
  have h := a.sharpLimit.mul ((hθ.mul ty.sqrt).add ((hθ.const_sub 1).mul (ty.pow 2)))
  rw [one_mul,show (1:ℝ)/2*Real.sqrt y+(1-1/2)*y^2=law y by unfold law;ring] at h
  refine h.congr (fun i => ?_)
  rw [a.eq,hn,g,show (2:ℝ)/(4/3)-1=1/2 by norm_num,
    show (3:ℝ)-1=2 by norm_num,← Real.sqrt_eq_rpow,Real.rpow_two]

end TF47

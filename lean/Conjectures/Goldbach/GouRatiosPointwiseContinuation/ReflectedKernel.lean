import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainParity
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.DiskBounds
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.LocalMixedZero
open scoped Topology Classical
open Complex Set Metric Filter
open GouMainAnalytic GouMainParity GouReciprocalKernel
namespace GouReflectedKernel
noncomputable section

def coefficient (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  signedH q a b*Z q (2-a-b)*Z q (s+t)*GouEulerStrip.A q (1-b) (1-a) s t

def kernel (q:ℕ) (s t:ℂ) : ℂ :=
  Z q (2-s-t)*Z q (s+t)*GouEulerStrip.A q (1-t) (1-s) s t/(finiteEuler q 1)^2

theorem Z_diff {q:ℕ} {z:ℂ} (hz:z≠1) : DifferentiableAt ℂ (Z q) z :=
  (differentiableAt_riemannZeta hz).mul (finiteEuler_diff q z)

theorem signedH_curve_diff (q:ℕ) [NeZero q] {a b:ℂ→ℂ} {z:ℂ}
    (ha:DifferentiableAt ℂ a z) (hb:DifferentiableAt ℂ b z)
    (ha0:0<(a z).re) (ha1:(a z).re<1) (hb0:0<(b z).re) (hb1:(b z).re<1) :
    DifferentiableAt ℂ (fun z=>signedH q (a z) (b z)) z := by
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hXa (e:ℕ) := (X_diff q e hq (a z) ha0 ha1).comp z ha
  have hXb (e:ℕ) := (X_diff q e hq (b z) hb0 hb1).comp z hb
  exact (((hXa 0).const_mul _).mul (hXb 0)).sub (((hXa 1).const_mul _).mul (hXb 1))

theorem coefficient_curve_diff (q:ℕ) [NeZero q] {η:ℝ} (hη:0<η) (hη1:η≤1/16)
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/2+3*η/4≤(a z).re ∧ (a z).re≤1/2+5*η/4)
    (hbR:∀z∈U,1/2+3*η/4≤(b z).re ∧ (b z).re≤1/2+5*η/4)
    (s t:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η) :
    DifferentiableOn ℂ (fun z=>coefficient q (a z) (b z) s t) U := by
  have hH : DifferentiableOn ℂ (fun z=>signedH q (a z) (b z)) U := by
    intro z hz
    exact (signedH_curve_diff q (ha.differentiableAt (hU.mem_nhds hz)) (hb.differentiableAt (hU.mem_nhds hz))
      (by linarith [(haR z hz).1]) (by linarith [(haR z hz).2])
      (by linarith [(hbR z hz).1]) (by linarith [(hbR z hz).2])).differentiableWithinAt
  have hZ : DifferentiableOn ℂ (fun z=>Z q (2-a z-b z)) U := by
    intro z hz
    have hn : 2-a z-b z≠1 := by
      intro he
      have hh:=congrArg Complex.re he
      norm_num only [Complex.sub_re,Complex.one_re] at hh
      have htwo : (2:ℂ).re=2 := by norm_num
      rw [htwo] at hh
      linarith [(haR z hz).1,(hbR z hz).1]
    exact (Z_diff hn).comp_differentiableWithinAt z
      (((differentiableWithinAt_const 2).sub (ha z hz)).sub (hb z hz))
  have hA : DifferentiableOn ℂ (fun z=>GouEulerStrip.A q (1-b z) (1-a z) s t) U := by
    apply GouEulerStrip.A_diff q hU ((differentiableOn_const 1).sub hb) ((differentiableOn_const 1).sub ha)
    · intro z hz
      simp only [Pi.sub_apply,Complex.add_re,Complex.sub_re,Complex.one_re,ht]
      linarith [(hbR z hz).2]
    · intro z hz
      simp only [Pi.sub_apply,Complex.add_re,Complex.sub_re,Complex.one_re,hs]
      linarith [(haR z hz).2]
    · rw [Complex.add_re,hs,ht]; linarith
  exact (((hH.mul hZ).mul_const (Z q (s+t))).mul hA)

theorem reflected_piece_eq (q:ℕ) [NeZero q] (s t u v:ℂ) :
    signedH q (s+u) (t+v)*Z q (2-(s+u)-(t+v))*B q (1-(t+v)) (1-(s+u)) s t=
      coefficient q (s+u) (t+v) s t*invZetaQ q (1-u)*invZetaQ q (1-v) := by
  unfold B coefficient
  rw [show 1-(t+v)+t=1-v by ring,show 1-(s+u)+s=1-u by ring]
  ring


theorem reflected_mixed_hasDerivAt (q:ℕ) [NeZero q] {η:ℝ} (hη:0<η) (hη1:η≤1/16)
    (s t:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η) :
    HasDerivAt (fun v:ℂ=>deriv (fun u:ℂ=>
      signedH q (s+u) (t+v)*Z q (2-(s+u)-(t+v))*B q (1-(t+v)) (1-(s+u)) s t) 0)
      (signedH q s t*kernel q s t) 0 := by
  let F := fun u v:ℂ=>coefficient q (s+u) (t+v) s t
  have hFu : ∀ᶠ v:ℂ in 𝓝 0,DifferentiableAt ℂ (fun u=>F u v) 0 := by
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with v hv
    have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
    have hd : DifferentiableOn ℂ (fun u:ℂ=>F u v) (ball 0 (η/4)) := by
      apply coefficient_curve_diff q hη hη1 isOpen_ball
        ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
      · intro u hu
        exact (GouDiskBounds.shift_geometry hη hη1 hs (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le).2.1
      · intro u hu
        exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).2.1
      · exact hs
      · exact ht
    exact hd.differentiableAt (ball_mem_nhds _ (by positivity))
  have hFv : DifferentiableAt ℂ (fun v:ℂ=>F 0 v) 0 := by
    have hd : DifferentiableOn ℂ (fun v:ℂ=>F 0 v) (ball 0 (η/4)) := by
      apply coefficient_curve_diff q hη hη1 isOpen_ball
        (differentiableOn_const (s+0)) ((differentiableOn_const t).add differentiableOn_id)
      · intro v hv
        exact (GouDiskBounds.shift_geometry hη hη1 hs (by simp; positivity : ‖(0:ℂ)‖≤η/4)).2.1
      · intro v hv
        exact (GouDiskBounds.shift_geometry hη hη1 ht (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le).2.1
      · exact hs
      · exact ht
    exact hd.differentiableAt (ball_mem_nhds _ (by positivity))
  have hh:=GouLocalMixedZero.reflected_hasDerivAt q F hFu hFv
  simp_rw [reflected_piece_eq]
  convert hh using 1
  dsimp [F,coefficient,kernel]
  simp only [add_zero]
  ring

end
end GouReflectedKernel

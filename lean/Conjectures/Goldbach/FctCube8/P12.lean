import Conjectures.Goldbach.FctCube8.P11
import Conjectures.Goldbach.FctCube8.P10
import Conjectures.Goldbach.FctCube8.P07

/- C31End7 -/
section Bundled_C31End7

namespace FctCube8.C31.Test
open FctCube8.Bruin03.Cross Code FctCube8.K12

namespace End7

theorem hb : (g (f b))^3=2 := by rw [←map_pow,←map_pow,b_cube,map_ofNat,map_ofNat]
theorem ht : (g t)^2=g (f b)-1 := by rw [←map_pow,t_sq,map_sub,map_one,map_sub,map_one]
theorem hw : w0^2=g (f b)-(g (f b))^2+2*(g t) := by
  rw [w0_sq]
  simp only [FctCube8.K12.D0,map_add,map_sub,map_pow,map_mul,map_ofNat]

noncomputable def φ : Twelve →+* K12F := hom12 (g (f b)) (g t) w0 hb ht hw

theorem converted : a7.map φ=global7 := by
  unfold a7 φ global7 family7
  rw [coded_map]

theorem root_OK : (W7 (g (f b)) (g t) w0)^2=D7 (g (f b)) (g t) := by
  have h := congrArg φ root7_code
  simpa only [φ,W7,D7,map_pow,map_mul,map_sub,map_add,map_neg,map_ofNat,map_one,
    hom_b,hom_t,hom_w] using h

theorem discriminant_OK :
    discriminant global7.pencil global7.γ =
    target7 (g (f b)) (g t) (W7 (g (f b)) (g t) w0) ((global7.γ*global7.pencil.D^2)^2) := by
  have h := congrArg (Quart.map φ) discr7_code
  rw [map_discriminant,map_target7,map_pow,map_mul,map_pow] at h
  change discriminant (a7.map φ).pencil (a7.map φ).γ =
    target7 (φ b₀) (φ t₀) (W7 (φ b₀) (φ t₀) (φ w₀)) (((a7.map φ).γ*(a7.map φ).pencil.D^2)^2) at h
  rw [converted] at h
  simpa only [φ,hom_b,hom_t,hom_w] using h

end End7

theorem sound7 : global7.Sound 1 := by
  rw [←End7.converted]
  exact sound_map _ good7

theorem lifted_discr7 (x y : ℤ) (h : Lifted7 x y) :
    IsSquare (global7.pencil.discr global7.γ (x:K12F) (y:K12F)) := by
  have hh := (h K12F (g (f b)) (g t) _ End7.hb End7.ht End7.root_OK).2.2
  rw [←at_discriminant,End7.discriminant_OK,at_target7]
  exact (IsSquare.sq _).mul hh

end FctCube8.C31.Test

end Bundled_C31End7

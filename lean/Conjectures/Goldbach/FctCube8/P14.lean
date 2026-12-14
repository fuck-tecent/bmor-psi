import Conjectures.Goldbach.FctCube8.P13
import Conjectures.Goldbach.FctCube8.P10
import Conjectures.Goldbach.FctCube8.P07
import Conjectures.Goldbach.FctCube8.P12

/- C31End9 -/
section Bundled_C31End9

namespace FctCube8.C31.Test
open FctCube8.Bruin03.Cross Code FctCube8.K12

namespace End9

theorem hb : (g (f b))^3=2 := by rw [←map_pow,←map_pow,b_cube,map_ofNat,map_ofNat]
theorem ht : (g t)^2=g (f b)-1 := by rw [←map_pow,t_sq,map_sub,map_one,map_sub,map_one]
theorem hw : w0^2=g (f b)-(g (f b))^2+2*(g t) := by
  rw [w0_sq]
  simp only [FctCube8.K12.D0,map_add,map_sub,map_pow,map_mul,map_ofNat]

noncomputable def φ : Twelve →+* K12F := hom12 (g (f b)) (g t) w0 hb ht hw

theorem converted : a9.map φ=global9 := by
  unfold a9 φ global9 family9
  rw [coded_map]

private theorem root_map {R : Type} [CommRing R] (F : Twelve →+* R) :
    (W9 (F b₀) (F t₀) (F w₀))^2 = D9 (F b₀) (F t₀) := by
  simpa only [W9,D9,map_pow,map_mul,map_sub,map_add,map_neg,map_ofNat,map_one]
    using congrArg F root9_code

theorem root_OK : (W9 (g (f b)) (g t) w0)^2=D9 (g (f b)) (g t) := by
  have h := root_map φ
  rw [show φ b₀ = g (f b) from hom_b, show φ t₀ = g t from hom_t,
    show φ w₀ = w0 from hom_w] at h
  exact h

theorem discriminant_OK :
    discriminant global9.pencil global9.γ =
    target9 (g (f b)) (g t) (W9 (g (f b)) (g t) w0) ((global9.γ*global9.pencil.D^2)^2) := by
  have h := congrArg (Quart.map φ) discr9_code
  rw [map_discriminant,map_target9,map_pow,map_mul,map_pow] at h
  change discriminant (a9.map φ).pencil (a9.map φ).γ =
    target9 (φ b₀) (φ t₀) (W9 (φ b₀) (φ t₀) (φ w₀)) (((a9.map φ).γ*(a9.map φ).pencil.D^2)^2) at h
  rw [converted] at h
  simpa only [φ,hom_b,hom_t,hom_w] using h

end End9

theorem sound9 : global9.Sound 9 := by
  rw [←End9.converted]
  exact sound_map _ good9

theorem lifted_discr9 (x y : ℤ) (h : Lifted9 x y) :
    IsSquare (global9.pencil.discr global9.γ (3*(x:K12F)) (y:K12F)) := by
  have hh := (h K12F (g (f b)) (g t) _ End9.hb End9.ht End9.root_OK).2.2
  rw [←at_discriminant,End9.discriminant_OK,at_target9]
  exact (IsSquare.sq _).mul hh

end FctCube8.C31.Test

end Bundled_C31End9

/- C31RankEndpoint -/
section Bundled_C31RankEndpoint

namespace FctCube8.C31.Test
open FctCube8.K12 FctCube8.Bruin03.Cross
open FctCube8.C5.E7 (curve)

variable [DecidableEq K12F]

theorem class2003_of_ranks
    (hr7 : Module.Finite ℤ (curve (Tower.gamma7 (g (f b)) (g t) w0)).Point ∧
      Module.finrank ℤ (curve (Tower.gamma7 (g (f b)) (g t) w0)).Point ≤ 4)
    (hr9 : Module.Finite ℤ (curve (Tower.gamma9 (g (f b)) (g t) w0)).Point ∧
      Module.finrank ℤ (curve (Tower.gamma9 (g (f b)) (g t) w0)).Point ≤ 4) :
    FctCube8.Class2003 := by
  apply classification_discs
  · apply discs7 sound7 lifted_discr7
    rw [show global7.γ = Tower.gamma7 (g (f b)) (g t) w0 from gamma7_eq _ _ _]
    exact hr7
  · apply discs9 sound9 lifted_discr9
    rw [show global9.γ = Tower.gamma9 (g (f b)) (g t) w0 from gamma9_eq _ _ _]
    exact hr9

end FctCube8.C31.Test

end Bundled_C31RankEndpoint

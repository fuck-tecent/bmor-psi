import Conjectures.ArxivProblems.MaxwellThree.Part021

section

noncomputable section

namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chargeMap_fderiv_ne (s h : ℝ) (z : Plane) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h z.1 z.2 i ≠ 0) : fderiv ℝ (chargeMap s h) z ≠ 0 := by
  let l := coordinates s h z.1 z.2
  let r := radii s h z.1 z.2
  let X := dx s z.1
  let Y := dy h z.2
  have hr i : r i ≠ 0 := (radii_pos_of_chamber s h z hh hl i).ne'
  intro e
  have H (u v : ℝ) := charge_differential s h z.1 z.2 u v hh hl
  have zv (u v : ℝ) := chargeMap_fderiv s h z.1 z.2 u v hl hr
  simp only [e,zero_apply] at zv
  have f (u v : ℝ) := congrArg Prod.fst (zv u v)
  have g (u v : ℝ) := congrArg Prod.snd (zv u v)
  dsimp only [Prod.fst_zero,Prod.snd_zero] at f g
  have a := (H 1 0).1
  have b := (H 0 1).2
  simp only [← f,← g,mul_zero,mul_one,add_zero,zero_add] at a b
  have trace (i : Fin 3) : l i/r i*X i*X i+l i/r i*Y i*Y i=l i := by
    have id : r i=X i^2+Y i^2 := radii_eq .. 
    field_simp [hr i]; linear_combination -l i*id
  have m := (bary_moments s h z hh).1
  change ∑ i, l i=1 at m
  change 0=3*(∑ i, l i/r i*X i*X i)-1 at a
  change 0=3*(∑ i, l i/r i*Y i*Y i)-1 at b
  simp only [Fin.sum_univ_three] at a b m
  linarith only [a,b,m,trace 0,trace 1,trace 2]

end MaxwellCausticExtremum.Chart

end
end

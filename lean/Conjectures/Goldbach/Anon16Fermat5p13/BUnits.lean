import Conjectures.Goldbach.Anon16Fermat5p13.BDigits

noncomputable section
namespace F513Real.Digits

theorem unit1 : ∃ u : Rˣ, Digit 1 (u:R) := by
  let x : R := 1-7*lam+11*lam^2-6*lam^3+1*lam^4
  let y : R := -12+7*lam-1*lam^2
  have he : x*y=1 := by
    unfold x y
    linear_combination (-1) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 1 x
  refine mk_digit (by decide) _ 6 (by decide) (-1*lam) (11-6*lam+1*lam^2) ?_
  unfold x
  norm_num
  ring

theorem unit2 : ∃ u : Rˣ, Digit 2 (u:R) := by
  let x : R := 1417183-9565231*lam+17425770*lam^2-12596685*lam^3+3895200*lam^4-430031*lam^5
  let y : R := -324+2288*lam-4652*lam^2+4001*lam^3-1540*lam^4+200*lam^5
  have he : x*y=1 := by
    unfold x y
    linear_combination (-35320561+240575269*lam-446403211*lam^2+323207140*lam^3-86006200*lam^4) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 2 x
  refine mk_digit (by decide) _ 11 (by decide) (109014-735787*lam+1340443*lam^2) (-12596685+3895200*lam-430031*lam^2) ?_
  unfold x
  norm_num
  ring

theorem unit3 : ∃ u : Rˣ, Digit 3 (u:R) := by
  let x : R := 14-78*lam+78*lam^2-27*lam^3+3*lam^4
  let y : R := -25+78*lam-78*lam^2+27*lam^3-3*lam^4
  have he : x*y=1 := by
    unfold x y
    linear_combination (-27+45*lam-9*lam^2) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 3 x
  refine mk_digit (by decide) _ 12 (by decide) (1-6*lam+6*lam^2-3*lam^3) (3) ?_
  unfold x
  norm_num
  ring

theorem unit4 : ∃ u : Rˣ, Digit 4 (u:R) := by
  let x : R := -1758795+11866621*lam-21615997*lam^2+15624960*lam^3-4831498*lam^4+533391*lam^5
  let y : R := 87049-508469*lam+629369*lam^2-314743*lam^3+69988*lam^4-5760*lam^5
  have he : x*y=1 := by
    unfold x y
    linear_combination (-11777026612+65812369584*lam-68465108533*lam^2+25220079708*lam^3-3072332160*lam^4) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 4 x
  refine mk_digit (by decide) _ 4 (by decide) (-135292+912817*lam-1662769*lam^2+1201920*lam^3-371654*lam^4) (533391) ?_
  unfold x
  norm_num
  ring

theorem unit5 : ∃ u : Rˣ, Digit 5 (u:R) := by
  let x : R := 378-2548*lam+4628*lam^2-3315*lam^3+1001*lam^4-106*lam^5
  let y : R := 1145-3198*lam+3146*lam^2-1417*lam^3+299*lam^4-24*lam^5
  have he : x*y=1 := by
    unfold x y
    linear_combination (33293-84357*lam+69303*lam^2-22646*lam^3+2544*lam^4) * lam_eq
  refine ⟨⟨x,y,he,by rw [mul_comm,he]⟩,?_⟩
  change Digit 5 x
  refine mk_digit (by decide) _ 11 (by decide) (29-196*lam+356*lam^2-255*lam^3+77*lam^4-9*lam^5) (0) ?_
  unfold x
  norm_num
  ring

end F513Real.Digits

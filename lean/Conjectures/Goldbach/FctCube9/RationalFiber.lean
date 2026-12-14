import Conjectures.Goldbach.FctCube9.RationalEnd
import Conjectures.Goldbach.FctCube9.C9CubicFiber

namespace FctCube9.Rational

theorem proved_fiber : Fiber := by
  intro d U w Y hd hw hc he
  exact FctCube9.PureCubic.sqrt_fiber hd hw hc he

theorem elliptic_rational {d : ℤ} (hd : Cases d) {X Y : ℚ} (he : E (d:ℚ) X Y) :
    d=1 ∧ X=3 ∧ (Y=6 ∨ Y= -6) := by
  obtain ⟨rfl,rfl⟩ := classify_E proved_fiber hd he
  refine ⟨rfl,rfl,?_⟩
  unfold E at he
  norm_num at he
  have hf : (Y-6)*(Y+6)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h|h
  · exact .inl (by linarith)
  · exact .inr (by linarith)


end FctCube9.Rational

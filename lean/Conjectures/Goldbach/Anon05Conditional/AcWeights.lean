import Conjectures.Goldbach.Anon05Conditional.AcBase
import Conjectures.Goldbach.Anon05Sign.AsTwist
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
open As05
namespace Ac05


lemma restrict_B (f : Fn) (h : B f) :
    B (fun z => if Squarefree z then f z else 0) := by
  refine ⟨by simp,fun z => ?_,?_⟩
  · dsimp only
    split
    · exact h.2.1 _
    · simp
  intro x y hx hy hxy
  dsimp only
  rw [h.2.2 x y hx hy hxy]
  by_cases ha : Squarefree x <;> by_cases hb : Squarefree y <;>
    simp [ha,hb,hxy.isRelPrime,squarefree_mul_iff]

theorem MB : B M := restrict_B _ Lf_B
theorem WB : B W := restrict_B _ Uf_B

theorem MU : U M 0 := by
  exact Or.inr ⟨by decide,fun z hz => by simp [M,hz.squarefree,Lf_unit hz]⟩

theorem twist_eq (X : ℝ) (χ : Fn) (m : ℤ) (t : ℝ) :
    B2.twistLoss X M 0 χ m t = B2.twistLoss X Lf 0 χ m t := by
  unfold B2.twistLoss
  congr 1
  apply tsum_congr
  intro z
  split
  next hz => rw [M,ite_eq_left hz.1.squarefree]
  next => rfl

theorem dist_eq (X : ℝ) : D X (log X) X X M 0 = D X (log X) X X Lf 0 := by
  simp only [D,losses,twist_eq]

end Ac05

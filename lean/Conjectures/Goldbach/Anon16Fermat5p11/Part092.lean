import Conjectures.Goldbach.Anon16Fermat5p11.Part086
import Conjectures.Goldbach.Anon16Fermat5p11.Part076

noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField
local instance hirGlobal : Fact (Irreducible F511Half.f) := F511Quintic.hir

theorem representatives_real {A V : ℚ[X]} (hA : A.Monic) (hl : 1 ≤ A.natDegree)
    (hd : A.natDegree ≤ 2) (hv : A ∣ f-V^2)
    (he : EvenValuation (AdjoinRoot.mk f ((-1)^A.natDegree*A))) :
    ∃ e : O, candidates theta e ∧ ∃ z : K,
      AdjoinRoot.mk f ((-1)^A.natDegree*A) = (e:K) * z ^ 2 := by
  by_cases hx : AdjoinRoot.mk f ((-1)^A.natDegree*A) = 0
  · exact ⟨1, Or.inl rfl, 0, by rw [hx,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]⟩
  exact representatives hx he (allowed_real hA hl hd hv)

theorem square_real {x : ℚ} (hx : 0 < x) (he : EvenValuation ((x:K)-B)) :
    IsSquare ((x:K)-B) :=
  square_of_positive he (fun P _ => positive_real hx P)

end F511Quintic

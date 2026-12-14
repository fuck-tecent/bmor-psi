import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part014Character
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part051Equations
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part054Power
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part057Image
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part058Descent
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part059Descent
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part064Light

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs
section

/-! Algebraic groups and scale facts used for the character reduction. -/

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Groups

private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := regular_id'.pow n
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩

theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable

end OAI.NumberTheory.Transcendence.Exponential.Displacement

end

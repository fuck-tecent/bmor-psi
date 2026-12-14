import Mathlib
namespace FiWeil
noncomputable section
open Polynomial Module IntermediateField
open scoped Classical IntermediateField

lemma norm_pb {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (b : PowerBasis F L) (f : F[X]) :
    Algebra.norm F (aeval b.gen f) = (minpoly F b.gen).resultant f := by
  let E := AlgebraicClosure F
  let P := minpoly F b.gen
  let φ := algebraMap F E
  have hm : P.Monic := minpoly.monic (IsIntegral.of_finite _ _)
  have hs : P.Separable := Algebra.IsSeparable.isSeparable F _
  have hn : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  apply φ.injective
  change algebraMap F E (Algebra.norm F (aeval b.gen f)) = φ (P.resultant f)
  rw [Algebra.norm_eq_prod_embeddings, ← resultant_map_map]
  have he := resultant_eq_prod_eval (P.map φ) (f.map φ) f.natDegree
    natDegree_map_le (IsAlgClosed.splits _)
  rw [hn, (hm.map φ).leadingCoeff, one_pow, one_mul] at he
  rw [he]
  rw [Fintype.prod_equiv b.liftEquiv' (fun σ : L →ₐ[F] E => σ (aeval b.gen f))
    (fun x => (f.map φ).eval x.val) (by
      intro σ
      rw [PowerBasis.liftEquiv'_apply_coe, ← eval₂_eq_eval_map]
      exact (aeval_algHom_apply σ b.gen f).symm)]
  change (∏ x : {y // y ∈ P.aroots E}, (f.map φ).eval x.val) = _
  rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots (show (P.map φ).Separable from hs.map))]
  <;> intros <;> rfl

lemma norm_eval {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (x : L) (f : F[X]) :
    Algebra.norm F (aeval x f) =
      (minpoly F x).resultant f ^ (finrank F L / (minpoly F x).natDegree) := by
  have hx : IsIntegral F x := IsIntegral.of_finite _ _
  let S := F⟮x⟯
  let b := adjoin.powerBasis hx
  have he : aeval x f = algebraMap S L (aeval b.gen f) := by
    change _ = (IntermediateField.val S) (aeval b.gen f)
    rw [← aeval_algHom_apply]
    rfl
  have hd : finrank F L / (minpoly F x).natDegree = finrank S L := by
    rw [← finrank_mul_finrank F S L, ← adjoin.finrank hx]
    exact Nat.mul_div_cancel_left _ (Module.finrank_pos)
  rw [hd, he, ← Algebra.norm_norm (S := S), Algebra.norm_algebraMap, map_pow, norm_pb b f]
  have hmin : minpoly F b.gen = minpoly F x := by rw [show b.gen = AdjoinSimple.gen F x from rfl, IntermediateField.minpoly_gen]
  rw [hmin]
end
end FiWeil

import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctLine
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctMarks
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part030Normalization
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Order.Filter.FilterProduct

noncomputable section
namespace Goldbach.Octic
open OAI.NumberTheory.Vojta.Unbounded.Four
open IntermediateField

variable {F : Type} [Field F] [Algebra K F]
variable {x y z : F}

private theorem alg_of_dep (h : ¬ AlgebraicIndependent K ![x,y]) (hx : Nonconstant x) :
    IsAlgebraic K⟮x⟯ y := by
  by_contra t
  have ty : Transcendental (Algebra.adjoin K {x}) y :=
    transcendental_adjoin_iff.mp t
  let f : Unit → F := fun _ => x
  have ai : AlgebraicIndependent K f :=
    algebraicIndependent_unique_type_iff.mpr hx.transcendental
  have rf : Set.range f = {x} := Set.range_const
  have ind := (ai.option_iff_transcendental y).mpr (by rwa [rf])
  let g : Fin 2 → Option Unit := ![some (), none]
  have ig : Function.Injective g := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [g]
  apply h
  convert ind.comp g ig using 1
  funext i
  fin_cases i <;> rfl

private theorem parameter (h : ¬ AlgebraicIndependent K ![x,y])
    (nc : Nonconstant x ∨ Nonconstant y) :
    ∃ t : F, Nonconstant t ∧ IsAlgebraic K⟮t⟯ x ∧ IsAlgebraic K⟮t⟯ y := by
  have alg (t : F) : IsAlgebraic K⟮t⟯ t :=
    isAlgebraic_algebraMap (⟨t, mem_adjoin_simple_self K t⟩ : K⟮t⟯)
  by_cases hx : Nonconstant x
  · exact ⟨x,hx,alg x,alg_of_dep h hx⟩
  refine ⟨y,nc.resolve_left hx,?_,alg y⟩
  obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
  rw [IsScalarTower.algebraMap_apply K K⟮y⟯ F]
  exact isAlgebraic_algebraMap _

theorem is_curve {m : ℕ} (hm : 0 < m) (e : x^m + y^m + z^m = 1)
    (h : ¬ AlgebraicIndependent K ![-(x^m),-(y^m)])
    (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z)
    (gen : adjoin K (Set.range ![1,x,y,z]) = ⊤) :
    IsCurve F := by
  have nc' : Nonconstant (-(x^m)) ∨ Nonconstant (-(y^m)) := by
    simp only [nonconstant_iff_transcendental, Transcendental] at nc ⊢
    by_contra! bad
    have a : IsAlgebraic K (x^m) := by simpa using bad.1.neg
    have b : IsAlgebraic K (y^m) := by simpa using bad.2.neg
    have c : IsAlgebraic K (z^m) := by rw [eq_sub_of_add_eq' e]; exact isAlgebraic_one.sub (a.add b)
    exact nc.elim (fun ht => ht (a.of_pow hm))
      (fun H => H.elim (fun ht => ht (b.of_pow hm)) (fun ht => ht (c.of_pow hm)))
  obtain ⟨t,ht,ax,ay⟩ := parameter h nc'
  have a : IsAlgebraic K⟮t⟯ (x^m) := by simpa using ax.neg
  have b : IsAlgebraic K⟮t⟯ (y^m) := by simpa using ay.neg
  have c : IsAlgebraic K⟮t⟯ (z^m) := by rw [eq_sub_of_add_eq' e]; exact isAlgebraic_one.sub (a.add b)
  refine ⟨t,ht,?_⟩
  have gen' : adjoin K⟮t⟯ (Set.range ![1,x,y,z]) = ⊤ := adjoin_eq_top_of_adjoin_eq_top K gen
  have fin : FiniteDimensional K⟮t⟯ (adjoin K⟮t⟯ (Set.range ![1,x,y,z])) := by
    have : Finite (Set.range ![1,x,y,z]) := Set.finite_range _
    refine finiteDimensional_adjoin fun u hu => IsAlgebraic.isIntegral ?_
    obtain ⟨i,rfl⟩ := hu
    fin_cases i
    · exact isAlgebraic_one
    · exact a.of_pow hm
    · exact b.of_pow hm
    · exact c.of_pow hm
  rw [gen'] at fin
  exact Module.Finite.equiv (IntermediateField.topEquiv : (⊤ : IntermediateField K⟮t⟯ F) ≃ₐ[K⟮t⟯] F).toLinearEquiv

end Goldbach.Octic

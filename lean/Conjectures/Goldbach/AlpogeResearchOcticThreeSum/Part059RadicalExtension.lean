import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part004Basic
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part063HomogeneousEvaluation
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Set.Card.Arithmetic
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part000DivisorBounds
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part008Fiber
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part026MarkCount
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part036ProjectiveInvariance
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part042HeightProperties
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part057BelyiPolynomial

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.Preimages
section

/-!
# Counting preimages on the line

For the fixed-curve argument (Main 5253ff). Start with an arbitrary
nonconstant function x on the curve. Postcompose with a marked Belyi
polynomial f whose finite preimage of 0, 1 contains the desired finite
list and has size at most deg f + 1. Adding ∞ gives a list of values
of x we can feed to the weak Hurwitz inequality for x. We obtain the
needed bound on extra marks, without needing linear equivalence of
canonical divisors or the full Hurwitz formula.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Polynomial

private theorem prepare (s : Finset (Option K)) :
    ∃ (f : K[X]) (t : Finset (Option K)),
      0 < f.natDegree ∧ s ⊆ t ∧ t.card ≤ f.natDegree + 2 ∧
      ∀ a, a ∈ t ↔ Option.map (fun x => f.eval x) a ∈ ({some 0, some 1, none} : Set _) := by
  classical
  obtain ⟨f, hf, t, hsub, hcard, h⟩ := exists_belyi_small s.eraseNone
  refine ⟨f, t.insertNone, hf, ?_, ?_, ?_⟩
  · rintro (_ | a) ha
    · simp
    · simpa using (hsub (by simpa using ha : a ∈ s.eraseNone))
  · simpa using Nat.add_le_add_right hcard 1
  · rintro (_ | a) <;> simp [h]

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]

theorem counted_pullback {x : F} (hx : Nonconstant x)
    (h₂ : ∀ a, (fiber x a).ncard ≤ fdeg x)
    {S : Set (Place F)} (hS : S.Finite) :
    ∃ f : K[X], 0 < f.natDegree ∧
      let U : Set (Place F) := {P | Option.map (fun t => f.eval t) (P.value x) ∈
        ({some 0, some 1, none} : Set _)}
      S ⊆ U ∧
      (U.ncard : ℤ) ≤ (f.natDegree : ℤ) * fdeg x - (2 * (genus F : ℤ) - 2) := by
  classical
  obtain ⟨s, hs⟩ := hurwitz hx
  obtain ⟨f, t, hf, ht, ht', ht''⟩ := prepare
    (s ∪ hS.toFinset.image (fun P => P.value x))
  refine ⟨f, hf, ?_⟩
  intro U
  refine ⟨fun P hP => (ht'' _).mp (ht (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hP)))), ?_⟩
  have hle : s ⊆ t := Finset.Subset.trans Finset.subset_union_left ht
  replace hs := hs.trans (Finset.sum_le_sum_of_subset_of_nonneg hle fun a _ _ =>
    sub_nonneg.mpr (Int.ofNat_le.mpr (h₂ _)))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hmul := Nat.mul_le_mul_right (fdeg x) ht'
  replace hmul := Int.ofNat_le.mpr hmul
  push_cast at hmul
  have he : U = ⋃ a ∈ t, fiber x a := by ext; simp [fiber, U, ht'']
  apply le_trans (b := ∑ a ∈ t, ((fiber x a).ncard : ℤ))
  · rw [he]
    exact_mod_cast t.set_ncard_biUnion_le (fiber x)
  · linear_combination hs + hmul

end OAI.NumberTheory.Vojta.Unbounded.Four

end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.MarkedTriple
section

/-!
# Marked triple for the sufficiency proof

Turn the numerical bound of `Sufficiency.Preimages` into the needed divisor statement.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Polynomial

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]

private def abc (x : F) := ![-x, x - 1, 1]

private theorem lineDiv_abc {x : F} (hx : x - 1 ≠ 0) :
    lineDiv (abc x) = poles x := by
  ext P
  have lo := neg_ord_le_lineDiv (abc x) P
  have hi := exists_neg_ord_eq_lineDiv (abc x) P
  have ord := P.min_ord_sub_le hx
  rw [poles_apply]
  simp [abc, Fin.forall_fin_succ, Fin.exists_fin_succ] at lo hi ord ⊢
  omega

private theorem marks_abc {x : F} (hx : x ≠ 0) (hy : x - 1 ≠ 0) :
    marks (abc x) =
      {P | P.value x ∈ ({some 0, some 1, none} : Set _)} := by
  ext P
  rw [mem_marks_iff, lineDiv_abc hy, poles_apply]
  simp [abc, Fin.exists_fin_succ, P.value_eq_iff_van,
    P.van_iff hx, P.van_iff hy]
  omega

theorem exists_marked_triple {ι : Type} [Finite ι] [Nonempty ι] (z : ι → F) :
    ∃ (t : Fin 3 → F) (V : Divisor F),
      (∀ i, t i ≠ 0) ∧ ∑ i, t i = 0 ∧ 0 ≤ V ∧ marks t ⊆ marks z ∪ V.support ∧
      2 * (genus F : ℤ) - 2 + (marks z).ncard ≤ deg (lineDiv t) - deg V := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨f, hf, h⟩ := counted_pullback hx hx.ncard_fiber_le (marks_finite z)
  have hy := hx.aeval hf
  have hy1 : aeval x f - 1 ≠ 0 := by simpa using (hy.sub_algebraMap 1).ne_zero
  have eq := marks_abc hy.ne_zero hy1
  simp only [Place.value_aeval _ x hf] at eq
  rw [← eq] at h
  obtain ⟨hs, hc⟩ := h
  have hm := marks_finite (abc (aeval x f))
  have he := hm.sdiff (t := marks z)
  refine ⟨abc (aeval x f), reduced he.toFinset, ?_, ?_, reduced_nonneg _, ?_, ?_⟩
  · simp [abc, Fin.forall_fin_succ, hy.ne_zero, hy1]
  · simp [abc, Fin.sum_univ_three, add_assoc]
  · rw [support_reduced, Set.Finite.coe_toFinset, Set.union_sdiff_cancel hs]
  · rw [deg_reduced, ← Set.ncard_eq_toFinset_card _ he, Set.cast_ncard_sdiff hs hm,
      lineDiv_abc hy1, deg_poles, fdeg_aeval, Nat.cast_mul]
    omega

end OAI.NumberTheory.Vojta.Unbounded.Four

end

-- OAI.NumberTheory.Vojta.Unbounded.Four.EvaluationField
section

/-! # Field of evaluation -/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {ι : Type}

lemma hgt_eq {E : Num} [NumberField E] [Finite ι] {x : ι → K} (h : ∀ i, x i ∈ E) :
    hgt x = tupleHeight (fun i => (⟨x i, h i⟩ : E)) := by
  rw [tupleHeight_eq]
  exact OAI.NumberTheory.Transcendence.Arith.projectiveHeight_map E.val (fun i => ⟨x i, h i⟩)

lemma rad_nonneg (E : Num) [NumberField E] (x : ι → K) : 0 ≤ rad E x := by
  unfold rad
  split
  · exact radical_nonneg _
  · exact le_refl _

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.RadicalExtension
section

/-! # Radical under extension -/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

lemma rad_anti {ι : Type} [Finite ι] {E F : Num} [NumberField E] [NumberField F]
    (hle : E ≤ F) {x : ι → K} (hmem : ∀ i, x i ∈ E) (hx : ∀ i, x i ≠ 0) :
    rad F x ≤ rad E x := by
  rw [rad_eq (fun i => hle (hmem i)), rad_eq hmem]
  apply radical_map_le (IntermediateField.inclusion hle).toRingHom
    (a := fun i => ⟨x i, hmem i⟩)
  intro i hi
  exact hx i (congrArg Subtype.val hi)

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end

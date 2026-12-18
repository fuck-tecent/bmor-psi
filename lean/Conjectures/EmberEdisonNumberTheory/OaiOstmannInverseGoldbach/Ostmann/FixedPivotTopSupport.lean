import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TopPrimeSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTwoCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalQuadraticTerm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap

theorem original_quadratic_residue_argument (M s w : ℕ) (V U : Finset ℕ) :
    divisorQuadraticScalar (quadraticInverseResidue M) V U *
      (w : ZMod U.toList.prod) ^ 2 * (s : ZMod U.toList.prod) =
      -((s : ZMod U.toList.prod) * (V.toList.prod : ZMod U.toList.prod) *
        (w : ZMod U.toList.prod) ^ 2 * (M : ZMod U.toList.prod)⁻¹) := by
  unfold divisorQuadraticScalar quadraticInverseResidue
  ring

theorem original_quadratic_real_phase (h₀ θ : ℝ) (q s v w : ℕ) :
    realAdditivePhase ((h₀ + θ) * v * (w : ℝ) ^ 2 / q) ^ s =
      realAdditivePhase ((h₀ + θ) * s * v * (w : ℝ) ^ 2 / q) := by
  rw [← realAdditivePhase_nat_mul]
  congr 1
  ring

theorem original_quadratic_density_term (M s w : ℕ) (V U : Finset ℕ)
    [NeZero U.toList.prod] (g : ZMod U.toList.prod → ℂ) (h₀ θ R : ℝ)
    (Φ : 𝓢(ℝ, ℂ)) :
    quadraticDensityTerm g (divisorQuadraticScalar (quadraticInverseResidue M) V U)
      (h₀ + θ) Φ R V.toList.prod s w =
      g (-((s : ZMod U.toList.prod) * (V.toList.prod : ZMod U.toList.prod) *
          (w : ZMod U.toList.prod) ^ 2 * (M : ZMod U.toList.prod)⁻¹)) *
        realAdditivePhase ((h₀ + θ) * s * V.toList.prod * (w : ℝ) ^ 2 / U.toList.prod) *
        Φ ((s : ℝ) * V.toList.prod * (w : ℝ) ^ 2 / (R * U.toList.prod)) := by
  rw [quadraticDensityTerm, original_quadratic_residue_argument, original_quadratic_real_phase]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentIntervalSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem fullAtomTransferWeight_inserted_pivot_bounds {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (lo hi : I → ℕ)
    (childBound pivotBound : ℕ → ℕ) (leaf : ScheduleAtomState role → ℤ → ℂ)
    (n : ℕ) (p : I) (hp : role p = .pivot n) (M : ℕ)
    (l : CopyScheduleH role n → ℕ) (u : CopyScheduleY role n → ℕ) (t : FrequencyTree ℤ n)
    (hw : fullAtomTransferWeight role childBound pivotBound (atomIntervalRanges role lo hi) leaf n
      (scheduledInsertedAtoms role n M l u) t ≠ 0) : lo p ≤ M ∧ M ≤ hi p := by
  let v := scheduledPartitionEquiv role n (.inl ⟨p, hp⟩)
  have hr : atomInterval role lo hi n v ∈ atomIntervalRanges role lo hi n :=
    List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
  have hh := (atomInterval_holds_iff role lo hi n v _).mp
    (fullAtomTransferWeight_top_range role childBound pivotBound _ leaf n _ t hw _ hr)
  dsimp only [v] at hh
  rw [scheduledInsertedAtoms_pivot] at hh
  simpa only [scheduledPartitionEquiv_pivot, copyScheduleOrigin_positive] using hh

theorem constituentTransferWeight_copied_intervals {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (lo hi : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (leaf : ScheduleAtomState role → ℤ → ℂ)
    (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a b : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (ha : constituentTransferWeight role size n P Q childBound pivotBound
      (atomIntervalRanges role lo hi) leaf hist u M a ≠ 0)
    (hb : constituentTransferWeight role size n P Q childBound pivotBound
      (atomIntervalRanges role lo hi) leaf hist u M b ≠ 0) :
    ∀ c ∈ atomIntervalRanges role lo hi (n + 1),
      c.Holds (copiedConstituentAtomValues role size n P u a.1 b.1) := by
  have hL := constituentTransferWeight_full_ne_zero role size n P Q childBound pivotBound
    (atomIntervalRanges role lo hi) leaf hist u M a ha
  have hR := constituentTransferWeight_full_ne_zero role size n P Q childBound pivotBound
    (atomIntervalRanges role lo hi) leaf hist u M b hb
  exact fullAtomTransferWeight_copied_intervals role lo hi childBound pivotBound leaf n M _ _ _
    (hist a.2) (hist b.2) hL hR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentAtomProductBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem constituentTransferWeight_atom_product_bounds {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (lo hi : I → ℕ)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (hw : constituentTransferWeight role size n P Q childBound pivotBound
      (atomIntervalRanges role lo hi) leaf hist u M a ≠ 0) :
    (∏ h : CopyScheduleH role n, lo (copyScheduleOrigin n h.val)) ≤
      (∏ h, (a.1 h : ℕ)) ∧
    (∏ h, (a.1 h : ℕ)) ≤
      ∏ h : CopyScheduleH role n, hi (copyScheduleOrigin n h.val) := by
  have hf := constituentTransferWeight_full_ne_zero role size n P Q childBound pivotBound
    (atomIntervalRanges role lo hi) leaf hist u M a hw
  have hr := (atomIntervalRanges_holds_iff role lo hi n _).mp
    (fun r hr => fullAtomTransferWeight_top_range role childBound pivotBound
      (atomIntervalRanges role lo hi) leaf n _ (hist a.2) hf r hr)
  have hh (h : CopyScheduleH role n) :
      lo (copyScheduleOrigin n h.val) ≤
        ∏ k, (a.1 (constituentH role size n h k) : ℕ) ∧
      (∏ k, (a.1 (constituentH role size n h k) : ℕ)) ≤ hi (copyScheduleOrigin n h.val) := by
    simpa only [scheduledInsertedAtoms_H] using hr ⟨h.val, h.property.1⟩
  rw [← constituentH_product role size n (fun h => (a.1 h : ℕ))]
  exact ⟨Finset.prod_le_prod (fun h _ => (hh h).1),
    Finset.prod_le_prod (fun h _ => (hh h).2)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FullAtomProductBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem fullAtomTransferWeight_inserted_H_product_bounds {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (childBound pivotBound : ℕ → ℕ) (lo hi : I → ℕ)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (t : FrequencyTree ℤ n)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ) (M : ℕ)
    (hw : fullAtomTransferWeight role childBound pivotBound (atomIntervalRanges role lo hi) leaf n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, l (constituentH role size n h k))
        (fun y => ∏ k, u (constituentY role size n y k))) t ≠ 0) :
    (∏ h : CopyScheduleH role n, lo (copyScheduleOrigin n h.val)) ≤ (∏ h, l h) ∧
      (∏ h, l h) ≤ ∏ h : CopyScheduleH role n, hi (copyScheduleOrigin n h.val) := by
  have hr := (atomIntervalRanges_holds_iff role lo hi n _).mp
    (fun r hr => fullAtomTransferWeight_top_range role childBound pivotBound
      (atomIntervalRanges role lo hi) leaf n _ t hw r hr)
  have hh (h : CopyScheduleH role n) :
      lo (copyScheduleOrigin n h.val) ≤ ∏ k, l (constituentH role size n h k) ∧
      (∏ k, l (constituentH role size n h k)) ≤ hi (copyScheduleOrigin n h.val) := by
    simpa only [scheduledInsertedAtoms_H] using hr ⟨h.val, h.property.1⟩
  rw [← constituentH_product role size n l]
  exact ⟨Finset.prod_le_prod (fun h _ => (hh h).1),
    Finset.prod_le_prod (fun h _ => (hh h).2)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentHProductLower.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

def ConstituentHProductLower {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (Z : ℝ) : Prop :=
  ∀ (M : ℕ) (t : FrequencyTree ℤ n)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ),
    fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, l (constituentH role size n h k))
        (fun y => ∏ k, u (constituentY role size n y k))) t ≠ 0 →
      Z ≤ ∏ h, (l h : ℝ)

theorem constituentHProductLower_of_atom_intervals {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (childBound pivotBound : ℕ → ℕ) (lo hi : I → ℕ)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (Z : ℝ)
    (hZ : Z ≤ ∏ h : CopyScheduleH role n, (lo (copyScheduleOrigin n h.val) : ℝ)) :
    ConstituentHProductLower role size n childBound pivotBound
      (atomIntervalRanges role lo hi) leaf Z := by
  intro M t l u hw
  apply hZ.trans
  exact_mod_cast (fullAtomTransferWeight_inserted_H_product_bounds role size n
    childBound pivotBound lo hi leaf t l u M hw).1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SignedAtomSchedule.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


def signedAtomRole {I : Type*} (role : I → CopyScheduleRole) :
    Bool × I → CopyScheduleRole := fun i => if i.1 then role i.2 else .outside

noncomputable def signedAtomCharacter {I : Type*} (size : I → ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) :
    (Σ i : Bool × I, Fin (size i.2)) → ∀ p : ℕ, DirichletCharacter ℂ p :=
  fun i p => if i.1.1 then χ p else (χ p)⁻¹

theorem signedAtomCharacter_active {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (i : Σ j : Bool × I, Fin (size j.2))
    (hi : signedAtomRole role i.1 ≠ .outside) : signedAtomCharacter size χ i = χ := by
  rcases i with ⟨⟨b, i⟩, k⟩
  cases b with
  | false => exact False.elim (hi rfl)
  | true => rfl


theorem signedAtomCharacter_matching {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH
      (fun i : Σ j : Bool × I, Fin (size j.2) => signedAtomRole role i.1) n))
    (h : CopyScheduleH
      (fun i : Σ j : Bool × I, Fin (size j.2) => signedAtomRole role i.1) n) :
    signedAtomCharacter size χ (copyScheduleOrigin n (e h).val) =
      signedAtomCharacter size χ (copyScheduleOrigin n h.val) :=
  scheduled_active_characters_invariant _ _ χ
    (signedAtomCharacter_active role size χ) n e h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialWordCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def initialWordSize {C : Type*} (k : ℕ) (s : C → ℕ) : Option C → ℕ
  | none => k
  | some c => s c

def positiveWordConstituentEquiv {C : Type*} (k : ℕ) (s : C → ℕ) :
    (Σ a : Option C, Fin (initialWordSize k s a)) ≃ (Fin k ⊕ (Σ c, Fin (s c))) where
  toFun := fun ⟨a, i⟩ => match a with
    | none => Sum.inl i
    | some c => Sum.inr ⟨c, i⟩
  invFun := fun z => match z with
    | Sum.inl i => ⟨none, i⟩
    | Sum.inr ⟨c, i⟩ => ⟨some c, i⟩
  left_inv := by rintro ⟨a, i⟩; cases a <;> rfl
  right_inv := by rintro (i | ⟨c, i⟩) <;> rfl

def signedConstituentEquiv {I : Type*} (size : I → ℕ) :
    (Σ a : Bool × I, Fin (size a.2)) ≃
      ((Σ i, Fin (size i)) ⊕ (Σ i, Fin (size i))) where
  toFun := fun ⟨⟨b, i⟩, j⟩ => if b then Sum.inl ⟨i, j⟩ else Sum.inr ⟨i, j⟩
  invFun := fun z => match z with
    | Sum.inl ⟨i, j⟩ => ⟨⟨true, i⟩, j⟩
    | Sum.inr ⟨i, j⟩ => ⟨⟨false, i⟩, j⟩
  left_inv := by rintro ⟨⟨b, i⟩, j⟩; cases b <;> rfl
  right_inv := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rfl

def positiveWordTupleEquiv {C : Type*} (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) :
    (Σ a : Option C, Fin (initialWordSize k s a)) ≃ Fin (k + m) :=
  (positiveWordConstituentEquiv k s).trans
    ((Equiv.sumCongr (Equiv.refl _) cell).trans finSumFinEquiv)

def initialWordTupleEquiv {C : Type*} (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) :
    (Σ a : Bool × Option C, Fin (initialWordSize k s a.2)) ≃
      Fin ((k + m) + (k + m)) :=
  (signedConstituentEquiv (initialWordSize k s)).trans
    ((Equiv.sumCongr (positiveWordTupleEquiv k m s cell)
      (positiveWordTupleEquiv k m s cell)).trans finSumFinEquiv)

theorem initialWordTupleEquiv_positive {C : Type*} (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m)
    (a : Option C) (i : Fin (initialWordSize k s a)) :
    initialWordTupleEquiv k m s cell ⟨⟨true, a⟩, i⟩ =
      (positiveWordTupleEquiv k m s cell ⟨a, i⟩).castAdd (k + m) := rfl

theorem initialWordTupleEquiv_negative {C : Type*} (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m)
    (a : Option C) (i : Fin (initialWordSize k s a)) :
    initialWordTupleEquiv k m s cell ⟨⟨false, a⟩, i⟩ =
      (positiveWordTupleEquiv k m s cell ⟨a, i⟩).natAdd (k + m) := rfl

theorem initialWordTupleEquiv_character {C : Type*} (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (i : Σ a : Bool × Option C, Fin (initialWordSize k s a.2)) :
    wordCopyCharacter k m χ (initialWordTupleEquiv k m s cell i) =
      signedAtomCharacter (initialWordSize k s) χ i := by
  rcases i with ⟨⟨b, a⟩, i⟩
  cases b with
  | false =>
      rw [initialWordTupleEquiv_negative]
      simp only [wordCopyCharacter, Fin.append_right]
      rfl

  | true =>
      rw [initialWordTupleEquiv_positive]
      simp only [wordCopyCharacter, Fin.append_left]
      rfl

theorem wordCopyEquiv_positive_word {A : Type*} (k m : ℕ)
    (y : Fin ((k + m) + (k + m)) → A) (i : Fin k) :
    ((wordCopyEquiv A k m).symm y).1.1 i = y ((i.castAdd m).castAdd (k + m)) := by
  have h := congrFun ((wordCopyEquiv A k m).apply_symm_apply y)
    ((i.castAdd m).castAdd (k + m))
  change Fin.append (Fin.append _ _) (Fin.append _ _) _ = _ at h
  simp only [Fin.append_left] at h
  exact h

theorem wordCopyEquiv_negative_word {A : Type*} (k m : ℕ)
    (y : Fin ((k + m) + (k + m)) → A) (i : Fin k) :
    ((wordCopyEquiv A k m).symm y).2.1 i = y ((i.castAdd m).natAdd (k + m)) := by
  have h := congrFun ((wordCopyEquiv A k m).apply_symm_apply y)
    ((i.castAdd m).natAdd (k + m))
  change Fin.append (Fin.append _ _) (Fin.append _ _) _ = _ at h
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

theorem initialWordTuple_positive_word {A C : Type*} (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) (y : Fin ((k + m) + (k + m)) → A)
    (i : Fin k) :
    ((wordCopyEquiv A k m).symm y).1.1 i =
      y (initialWordTupleEquiv k m s cell ⟨(true, none), i⟩) :=
  wordCopyEquiv_positive_word k m y i

theorem initialWordTuple_negative_word {A C : Type*} (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) (y : Fin ((k + m) + (k + m)) → A)
    (i : Fin k) :
    ((wordCopyEquiv A k m).symm y).2.1 i =
      y (initialWordTupleEquiv k m s cell ⟨(false, none), i⟩) :=
  wordCopyEquiv_negative_word k m y i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentPairFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

noncomputable def constituentPrimePairChecks (K : Type*) [Fintype K] :
    List (TopPrimeCondition (Option K)) := atomPairChecks (fun i : K => [some i])

theorem constituentPrimePairChecks_hasVariable (K : Type*) [Fintype K] :
    ∀ c ∈ constituentPrimePairChecks K, c.HasVariable := by
  apply atomPairChecks_hasVariable
  intro i j hi
  simp only [List.mem_singleton, reduceCtorEq] at hi

theorem constituentPrimePairChecks_iff {K : Type*} [Fintype K]
    (M : ℕ) (x : K → ℕ) :
    (∀ c ∈ constituentPrimePairChecks K, c.Holds (fixedPivotPrimeValues M x)) ↔
      Pairwise (fun i j => (x i).Coprime (x j)) := by
  simpa only [constituentPrimePairChecks, List.map_singleton, List.prod_singleton,
    fixedPivotPrimeValues] using
      (atomPairChecks_iff (fun i : K => [some i]) (fixedPivotPrimeValues M x))

theorem finiteEdgeWeight_mul_unary {K : Type*} [Fintype K]
    (E : K → K → ℕ → ℕ → ℂ) (η ν : K → ℕ → ℂ) (x : K → ℕ) :
    (∏ i, η i (x i)) * finiteEdgeWeight E ν x =
      finiteEdgeWeight E (fun i p => η i p * ν i p) x := by
  simp only [finiteEdgeWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

noncomputable def constituentCounterpartMask {H Y : Type*}
    (Q : H → Finset ℕ) (e : Equiv.Perm H) : H ⊕ Y → ℕ → ℂ
  | .inl h, p => if p ∈ Q (e.symm h) then 1 else 0
  | .inr _, _ => 1

theorem constituentCounterpartMask_norm {H Y : Type*}
    (Q : H → Finset ℕ) (e : Equiv.Perm H) (i : H ⊕ Y) (p : ℕ) :
    ‖constituentCounterpartMask Q e i p‖ ≤ 1 := by
  cases i <;> simp only [constituentCounterpartMask]
  · split_ifs <;> norm_num
  · norm_num

theorem constituentCounterpartMask_prod {H Y : Type*} [Fintype H] [Fintype Y]
    (Q : H → Finset ℕ) (e : Equiv.Perm H) (x : H ⊕ Y → ℕ) :
    (∏ i, constituentCounterpartMask Q e i (x i)) =
      ((∏ h, if x (.inl h) ∈ Q (e.symm h) then (1 : ℝ) else 0) : ℂ) := by
  rw [Fintype.prod_sum_type]
  simp only [constituentCounterpartMask, Finset.prod_const_one, mul_one,
    Complex.ofReal_one]

section
variable {I : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ)

noncomputable def constituentMatchedUnary (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))
    (Q : (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) → Finset ℕ) (M : ℕ) (t t' : FrequencyTree ℤ n) : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → ℕ → ℂ :=
  let g := scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n
  let ν := scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) (fun _ => χ) κ pivot n t
  let ω := scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) (fun _ => χ) κ pivot n t'
  let σ := Equiv.sumCongr e (Equiv.refl (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))
  fun i p => constituentCounterpartMask Q e i p *
    (externalPivotUnary (fun _ => χ) g ν M i p *
      conj (externalPivotUnary (fun _ => χ) g ω M (σ.symm i) p))

noncomputable def constituentMatchedGraph (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → ℤ :=
  let g := scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n
  graphDifference (retainedInternalGraph g)
    (transportGraph (Equiv.sumCongr e (Equiv.refl (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) (retainedInternalGraph g))

omit [Fintype I] in
theorem constituentMatchedUnary_norm (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
    (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) (Q : (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) → Finset ℕ) (M : ℕ)
    (t t' : FrequencyTree ℤ n) (i : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) (p : ℕ) :
    ‖constituentMatchedUnary role size χ κ pivot n e Q M t t' i p‖ ≤ 1 := by
  have hh (s : FrequencyTree ℤ n) (i : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) :
      ‖externalPivotUnary (fun _ => χ) (scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n)
        (scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) (fun _ => χ) κ pivot n s) M i p‖ ≤ 1 :=
    externalPivotUnary_norm_le_one _ _ _ M
      (scheduledRetainedUnary_norm ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) (fun _ => χ) κ pivot hκ n s) i p
  unfold constituentMatchedUnary
  rw [norm_mul, norm_mul, Complex.norm_conj]
  calc
    _ ≤ 1 * (1 * 1) := mul_le_mul (constituentCounterpartMask_norm Q e i p)
      (mul_le_mul (hh t i) (hh t' _) (norm_nonneg _) (by norm_num))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = 1 := by norm_num

theorem constituentMaskedPair_fourier (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t t' : FrequencyTree ℤ n)
    (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) (Q : (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) → Finset ℕ) (M : ℕ) (x : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → P) :
    let leaf := fun τ (v : ℤ) => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
      normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)
    let core := constituentCharacterCore role size (fun _ => χ) κ pivot n P hP
      childBound pivotBound ranges leaf (fun z : FrequencyTree ℤ n => z) (fun y => x (.inr y)) M
    ((∏ h, if (x (.inl h) : ℕ) ∈ Q (e.symm h) then (1 : ℝ) else 0) : ℂ) *
      (core ((fun h => x (.inl h)), t) * conj (core ((fun h => x (.inl (e h))), t'))) =
    if ∀ c ∈ constituentPrimePairChecks ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)), c.Holds (fixedPivotPrimeValues M (fun i => (x i : ℕ))) then
      finiteEdgeWeight (dirichletGraphEdge (fun _ => χ) (constituentMatchedGraph role size pivot n e))
        (constituentMatchedUnary role size χ κ pivot n e Q M t t') (fun i => (x i : ℕ)) *
      (groupedFullCoprimeFourierWeight role n (insertedConstituentWord role size n)
        childBound pivotBound ranges ψ X lo hi t (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
      conj (groupedFullCoprimeFourierWeight role n
        (fun v => (insertedConstituentWord role size n v).map (insertedConstituentPerm role size n e))
        childBound pivotBound ranges ψ X lo hi t' (fixedPivotPrimeValues M (fun i => (x i : ℕ)))))
    else 0 := by
  dsimp only
  simp only [constituentPrimePairChecks_iff]
  have hx : Sum.elim (fun h => (x (.inl h) : ℕ)) (fun y => (x (.inr y) : ℕ)) =
      (fun i => (x i : ℕ)) := by funext i; cases i <;> rfl
  have hv : insertedConstituentValues role size n M (fun h => (x (.inl h) : ℕ))
      (fun y => (x (.inr y) : ℕ)) = fixedPivotPrimeValues M (fun i => (x i : ℕ)) := by
    funext i; rcases i with _ | (h | y) <;> rfl
  have hp := constituentCharacterCore_pair_fourier role size χ κ pivot n P hP
    childBound pivotBound ranges ψ X lo hi (fun z : FrequencyTree ℤ n => z)
    (fun y => x (.inr y)) M (fun h => x (.inl h)) e t t'
  simp only [hx, hv] at hp
  trans (∏ h, if (x (.inl h) : ℕ) ∈ Q (e.symm h) then (1 : ℝ) else 0 : ℂ) *
    (if Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) then
      (groupedFullCoprimeFourierWeight role n (insertedConstituentWord role size n)
        childBound pivotBound ranges ψ X lo hi t (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
      conj (groupedFullCoprimeFourierWeight role n
        (fun v => (insertedConstituentWord role size n v).map (insertedConstituentPerm role size n e))
        childBound pivotBound ranges ψ X lo hi t' (fixedPivotPrimeValues M (fun i => (x i : ℕ))))) *
      finiteEdgeWeight (dirichletGraphEdge (fun _ => χ) (constituentMatchedGraph role size pivot n e))
        (fun i p => externalPivotUnary (fun _ => χ)
          (scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n)
          (scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) (fun _ => χ) κ pivot n t) M i p *
          conj (externalPivotUnary (fun _ => χ)
            (scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n)
            (scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) (fun _ => χ) κ pivot n t') M
            ((Equiv.sumCongr e (Equiv.refl (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))).symm i) p)) (fun i => (x i : ℕ))
    else 0)
  · congr 1
  split_ifs
  · rw [← constituentCounterpartMask_prod Q e (fun i => (x i : ℕ))]
    unfold constituentMatchedGraph constituentMatchedUnary
    conv_rhs => rw [← finiteEdgeWeight_mul_unary]
    ring
  · simp only [mul_zero]

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledMatchedEdges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def scheduledMatchedGraph {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role n)) :
    (CopyScheduleH role n ⊕ CopyScheduleY role n) →
      (CopyScheduleH role n ⊕ CopyScheduleY role n) → ℤ :=
  let g := retainedInternalGraph (scheduledRetainedGraph role initialCompleteGraph pivot n)
  graphDifference g (transportGraph (Equiv.sumCongr e (Equiv.refl _)) g)

theorem constituentMatchedGraph_eq {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (pivot : ℕ → (Σ i, Fin (size i))) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ j, Fin (size j) => role i.1) n)) :
    constituentMatchedGraph role size pivot n e =
      scheduledMatchedGraph (fun i : Σ j, Fin (size j) => role i.1) pivot n e := rfl

theorem scheduledMatchedGraph_self {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role n))
    (x : CopyScheduleH role n ⊕ CopyScheduleY role n) :
    scheduledMatchedGraph role pivot n e x x = 0 := by
  simp only [scheduledMatchedGraph, graphDifference, transportGraph, retainedInternalGraph,
    scheduledRetainedGraph_diagonal, sub_self]

theorem scheduledMatchedGraph_outside {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role n))
    (a b : CopyScheduleY role n) :
    scheduledMatchedGraph role pivot n e (.inr a) (.inr b) = 0 := by
  simp only [scheduledMatchedGraph, graphDifference, transportGraph,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_symm,
    Equiv.refl_apply, sub_self]

noncomputable def scheduledPastAnchor {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (a : I) (j : Fin (n + 1)) (ha : role a = .anchor j) (b : Bool) :
    CopyScheduleY role (n + 1) :=
  ⟨copyScheduleAnchor (n + 1) j b a,
    copyScheduleSurvives_anchor role a j ha (n + 1) j.isLt b, by
      rw [copyScheduleRole_anchor role a j ha (n + 1) j.isLt b]
      exact ⟨rfl, rfl⟩⟩


theorem scheduledMatchedGraph_anchor_word {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role (n + 1)))
    (a i i' : I) (j : Fin (n + 1)) (ha : role a = .anchor j) (b : Bool)
    (hap : ∀ k < n + 1, a ≠ pivot k) (hai : a ≠ i) (hai' : a ≠ i')
    (t t' : Fin (n + 1) → Bool) (h : CopyScheduleH role (n + 1))
    (hh : h.val = copySchedulePath (n + 1) t i)
    (hh' : (e.symm h).val = copySchedulePath (n + 1) t' i') :
    scheduledMatchedGraph role pivot (n + 1) e
      (.inr (scheduledPastAnchor role n a j ha b)) (.inl h) =
      anchorIncoming (fun _ => 1) t j b - anchorIncoming (fun _ => 1) t' j b := by
  change copyScheduleGraph initialCompleteGraph pivot (n + 1)
      (copyScheduleAnchor (n + 1) j b a) h.val -
    copyScheduleGraph initialCompleteGraph pivot (n + 1)
      (copyScheduleAnchor (n + 1) j b a) (e.symm h).val = _
  rw [hh, hh', copyScheduleGraph_anchor_to_path, copyScheduleGraph_anchor_to_path]
  · exact fun k hk => initialCompleteGraph_of_ne (hap k hk)
  · exact initialCompleteGraph_of_ne hai'
  · exact fun k hk => initialCompleteGraph_of_ne (hap k hk)
  · exact initialCompleteGraph_of_ne hai

theorem scheduledMatchedGraph_word_anchor {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role (n + 1)))
    (a i i' : I) (j : Fin (n + 1)) (ha : role a = .anchor j) (b : Bool)
    (hip : ∀ k < n + 1, i ≠ pivot k) (hi'p : ∀ k < n + 1, i' ≠ pivot k)
    (hia : i ≠ a) (hi'a : i' ≠ a)
    (t t' : Fin (n + 1) → Bool) (h : CopyScheduleH role (n + 1))
    (hh : h.val = copySchedulePath (n + 1) t i)
    (hh' : (e.symm h).val = copySchedulePath (n + 1) t' i') :
    scheduledMatchedGraph role pivot (n + 1) e
      (.inl h) (.inr (scheduledPastAnchor role n a j ha b)) =
      finalCopyParity t - finalCopyParity t' := by
  change copyScheduleGraph initialCompleteGraph pivot (n + 1)
      h.val (copyScheduleAnchor (n + 1) j b a) -
    copyScheduleGraph initialCompleteGraph pivot (n + 1)
      (e.symm h).val (copyScheduleAnchor (n + 1) j b a) = _
  rw [hh, hh', copyScheduleGraph_path_to_anchor, copyScheduleGraph_path_to_anchor]
  · exact fun k hk => initialCompleteGraph_of_ne (hi'p k hk)
  · exact initialCompleteGraph_of_ne hi'a
  · exact j.isLt
  · exact fun k hk => initialCompleteGraph_of_ne (hip k hk)
  · exact initialCompleteGraph_of_ne hia
  · exact j.isLt


theorem scheduledMatchedGraph_changed_code {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role (n + 1)))
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (i i' : I) (hi : role i = .word) (hi' : role i' = .word)
    (t t' : Fin (n + 1) → Bool) (h : CopyScheduleH role (n + 1))
    (hh : h.val = copySchedulePath (n + 1) t i)
    (hh' : (e.symm h).val = copySchedulePath (n + 1) t' i')
    (hparity : finalCopyParity t = finalCopyParity t')
    (hcode : finiteAnchorCode (fun _ => 1) t ≠ finiteAnchorCode (fun _ => 1) t') :
    ∃ (j : Fin (n + 1)) (b : Bool),
      let a := scheduledPastAnchor role n (anchor j) j (ha j) b
      let G := scheduledMatchedGraph role pivot (n + 1) e
      (G (.inr a) (.inl h) = 2 ∨ G (.inr a) (.inl h) = -2) ∧
        G (.inl h) (.inr a) = 0 := by
  obtain ⟨j, b, hj⟩ := distinct_anchor_code_entry (fun _ => 1) t t' hcode
  have hs (u : Fin (n + 1) → Bool) : finalCopyParity u = 1 ∨ finalCopyParity u = -1 :=
    copyPathParity_sign (finiteCopyPath u) (n + 1)
  have hsign (u : Fin (n + 1) → Bool) :
      anchorCodeEntry (fun _ => 1) u j b = 1 ∨
        anchorCodeEntry (fun _ => 1) u j b = -1 :=
    anchorCodeEntry_sign (fun _ => 1) (fun _ => Or.inl rfl) u j b
  have hf : anchorIncoming (fun _ => 1) t j b - anchorIncoming (fun _ => 1) t' j b = 2 ∨
      anchorIncoming (fun _ => 1) t j b - anchorIncoming (fun _ => 1) t' j b = -2 := by
    rcases changed_anchor_code_one_sided _ _ _ _ (hs t) (hs t')
      (hsign t) (hsign t') hj with hx | hx
    · exact hx.1
    · have hz : finalCopyParity t - finalCopyParity t' = 0 := sub_eq_zero.mpr hparity
      rcases hx.2 with hx | hx <;> omega
  have hap : ∀ k < n + 1, anchor j ≠ pivot k := by
    intro k hk he
    have he' := congrArg role he
    rw [ha j, hp k hk] at he'
    cases he'
  have hai : anchor j ≠ i := by
    intro he
    have he' := congrArg role he
    rw [ha j, hi] at he'
    cases he'
  have hai' : anchor j ≠ i' := by
    intro he
    have he' := congrArg role he
    rw [ha j, hi'] at he'
    cases he'
  have hip : ∀ k < n + 1, i ≠ pivot k := by
    intro k hk he
    have he' := congrArg role he
    rw [hi, hp k hk] at he'
    cases he'
  have hi'p : ∀ k < n + 1, i' ≠ pivot k := by
    intro k hk he
    have he' := congrArg role he
    rw [hi', hp k hk] at he'
    cases he'
  refine ⟨j, b, ?_⟩
  dsimp only
  rw [scheduledMatchedGraph_anchor_word role pivot n e (anchor j) i i' j (ha j) b
    hap hai hai' t t' h hh hh',
    scheduledMatchedGraph_word_anchor role pivot n e (anchor j) i i' j (ha j) b
      hip hi'p hai.symm hai'.symm t t' h hh hh']
  exact ⟨hf, sub_eq_zero.mpr hparity⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFinalInteraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def scheduledPairMatching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e f : FinalParityReassignments n m) : Equiv.Perm (CopyScheduleH role (n + 1)) :=
  (scheduledFinalPerm role n m word f).symm.trans (scheduledFinalPerm role n m word e)


theorem scheduled_final_pair_interaction {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (h : CopyScheduleH role (n + 1)) (j : Fin (n + 1)) (b : Bool),
      let a := scheduledPastAnchor role n (anchor j) j (ha j) b
      let G := scheduledMatchedGraph role pivot (n + 1) (scheduledPairMatching role n m word e f)
      (G (.inr a) (.inl h) = 2 ∨ G (.inr a) (.inl h) = -2) ∧
        G (.inl h) (.inr a) = 0 := by
  obtain ⟨x, hx⟩ := distinct_reassignments_change_code (fun _ => 1)
    (fun _ => Or.inl rfl) e f hef
  let h := scheduledWordH role (n + 1) (parityPathValue (paritySlotPerm e x).1)
    (word (paritySlotPerm e x).2)
  have he : scheduledFinalPerm role n m word e
      (scheduledWordH role (n + 1) (parityPathValue x.1) (word x.2)) = h :=
    scheduledFinalPerm_word role n m word e x
  have hf : (scheduledPairMatching role n m word e f).symm h =
      scheduledWordH role (n + 1) (parityPathValue (paritySlotPerm f x).1)
        (word (paritySlotPerm f x).2) := by
    change scheduledFinalPerm role n m word f ((scheduledFinalPerm role n m word e).symm h) = _
    rw [← he, Equiv.symm_apply_apply]
    exact scheduledFinalPerm_word role n m word f x
  have hpath : ((scheduledPairMatching role n m word e f).symm h).val =
      copySchedulePath (n + 1) (parityPathValue (paritySlotPerm f x).1)
        (word (paritySlotPerm f x).2).val := by
    rw [hf]
    rfl
  have hparity := (paritySlotPerm_preserves_parity e x).trans
    (paritySlotPerm_preserves_parity f x).symm
  obtain ⟨j, b, hj⟩ := scheduledMatchedGraph_changed_code role pivot n
    (scheduledPairMatching role n m word e f) anchor ha hp
    (word (paritySlotPerm e x).2).val (word (paritySlotPerm f x).2).val
    (word (paritySlotPerm e x).2).property (word (paritySlotPerm f x).2).property
    (parityPathValue (paritySlotPerm e x).1) (parityPathValue (paritySlotPerm f x).1)
    h rfl hpath hparity hx
  exact ⟨h, j, b, hj⟩


theorem scheduledPairMatching_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e f : FinalParityReassignments n m) (h : CopyScheduleH role (n + 1)) :
    copyScheduleOrigin (n + 1) (scheduledPairMatching role n m word e f h).val =
      copyScheduleOrigin (n + 1) h.val := by
  change copyScheduleOrigin (n + 1)
    (scheduledFinalPerm role n m word e ((scheduledFinalPerm role n m word f).symm h)).val = _
  rw [scheduledFinalPerm_origin]
  have hh := scheduledFinalPerm_origin role n m word f
    ((scheduledFinalPerm role n m word f).symm h)
  rw [Equiv.apply_symm_apply] at hh
  exact hh.symm

theorem scheduled_final_pair_nonprincipal {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (χ : (CopyScheduleH role (n + 1) ⊕ CopyScheduleY role (n + 1)) →
      ∀ p : ℕ, DirichletCharacter ℂ p)
    (Q : (CopyScheduleH role (n + 1) ⊕ CopyScheduleY role (n + 1)) → Finset ℕ)
    (hsquare : ∀ j b q, q ∈ Q (.inr (scheduledPastAnchor role n (anchor j) j (ha j) b)) →
      χ (.inr (scheduledPastAnchor role n (anchor j) j (ha j) b)) q ^ 2 ≠ 1)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (a v : CopyScheduleH role (n + 1) ⊕ CopyScheduleY role (n + 1)),
      a ≠ v ∧
      (∀ q ∈ Q a, χ a q ^
        scheduledMatchedGraph role pivot (n + 1) (scheduledPairMatching role n m word e f) a v ≠ 1) ∧
      scheduledMatchedGraph role pivot (n + 1) (scheduledPairMatching role n m word e f) v a = 0 := by
  obtain ⟨h, j, b, hfwd, hrev⟩ := scheduled_final_pair_interaction role pivot n m word
    anchor ha hp e f hef
  exact ⟨.inr (scheduledPastAnchor role n (anchor j) j (ha j) b), .inl h,
    (by simp), (fun q hq => signed_square_nonprincipal _ (hsquare j b q hq) _ hfwd), hrev⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def ExpandedUnfixedCoordinates {I V : Type*} (role : I → CopyScheduleRole)
    (depth n : ℕ)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable (Option V) depth)) : Prop :=
  ∀ i, (∀ k, copyScheduleRole role n i.val ≠ .pivot k) →
    ∀ v ∈ current i, ∃ a : V, v = .inl (some a)

theorem reverseExpandedUnfixedCoordinates {I V : Type*} (role : I → CopyScheduleRole)
    (depth n : ℕ) (b : Bool) (pivot : ExpandedScheduledVariable (Option V) depth)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable (Option V) depth))
    (hc : ExpandedUnfixedCoordinates role depth (n + 1) current) :
    ExpandedUnfixedCoordinates role depth n (reverseCopyLabelMap role n b [pivot] current) := by
  intro i hi v hv
  unfold reverseCopyLabelMap at hv
  split_ifs at hv with hcopy herase
  · apply hc _ _ v hv
    intro k hk
    change (copyScheduleRole role n i.val).afterCopy b = .pivot k at hk
    exact hi k ((CopyScheduleRole.afterCopy_eq_pivot _ b k).mp hk).2
  · have he := herase
    cases hr : copyScheduleRole role n i.val <;>
      simp only [hr, CopyScheduleRole.erasedAt, Bool.false_eq_true] at he
    rename_i k
    exact False.elim (hi k hr)
  · apply hc _ ?_ v hv
    intro k hk
    exact hi k hk

theorem inserted_root_unfixed_coordinates {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) :
    ExpandedUnfixedCoordinates role n n
      (fun i => (insertedConstituentWord role size n i).map Sum.inl) := by
  intro i hi v hv
  obtain ⟨a, rfl⟩ := (scheduledPartitionEquiv role n).surjective i
  rcases a with p | h | y
  · exact False.elim (hi n (copyScheduleRole_positive role p.val n p.property n))
  · simp only [insertedConstituentWord, Equiv.symm_apply_apply, List.mem_map, List.mem_ofFn] at hv
    obtain ⟨z, ⟨k, rfl⟩, rfl⟩ := hv
    exact ⟨.inl (constituentH role size n h k), rfl⟩
  · simp only [insertedConstituentWord, Equiv.symm_apply_apply, List.mem_map, List.mem_ofFn] at hv
    obtain ⟨z, ⟨k, rfl⟩, rfl⟩ := hv
    exact ⟨.inr (constituentY role size n y k), rfl⟩

theorem mem_expandedOriginalWord_iff {V : Type*} {depth : ℕ}
    (w : List (ExpandedScheduledVariable V depth)) (v : V) :
    v ∈ expandedOriginalWord w ↔ Sum.inl v ∈ w := by
  induction w with
  | nil => simp [expandedOriginalWord]
  | cons a w ih => cases a <;> simp [expandedOriginalWord, ih]

theorem expandedYPrimeCoordinates_ne_none {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth n : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable (Option V) depth))
    (hc : ExpandedUnfixedCoordinates role depth (n + 1) current) :
    ∀ v ∈ expandedYPrimeCoordinates role depth n current, v ≠ none := by
  intro v hv he
  subst v
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hv
  have hm := (mem_expandedOriginalWord_iff _ none).mp hi
  obtain ⟨a, ha⟩ := hc ⟨.inr i.val, i.property⟩
    (fun k => copyScheduleY_not_pivot role n i k) _ hm
  cases ha

def WordPrimeDecoration.Coordinates {V : Type*} (p : V → Prop) :
    {n : ℕ} → WordPrimeDecoration V n → Prop
  | 0, .leaf => True
  | _ + 1, .node xs l r => (∀ v ∈ xs, p v) ∧ l.Coordinates p ∧ r.Coordinates p

theorem expandedSchedulePrimes_unfixed {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth n : ℕ) (path : List Bool)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable (Option V) depth))
    (hc : ExpandedUnfixedCoordinates role depth n current) :
    (expandedSchedulePrimes role depth n path current).Coordinates (· ≠ none) := by
  induction n generalizing path with
  | zero => trivial
  | succ n ih =>
    exact ⟨expandedYPrimeCoordinates_ne_none role depth n current hc,
      ih (true :: path) _ (reverseExpandedUnfixedCoordinates role depth n true _ current hc),
      ih (false :: path) _ (reverseExpandedUnfixedCoordinates role depth n false _ current hc)⟩

theorem WordPrimeDecoration.checks_coordinates {V σ : Type*} {n : ℕ}
    (D : WordPrimeDecoration V n) (p : V → Prop) (hD : D.Coordinates p)
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    ∀ g ∈ D.checks template t ht env, p g.coordinate := by
  induction template generalizing env with
  | leaf word => cases D; simp [checks]
  | @node n d l r ihl ihr =>
    cases D with
    | node xs L R =>
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
        exact hD.1 v hv
      · rcases List.mem_append.mp hg with hg | hg
        · exact ihl L hD.2.1 t.2.1 ht.2.1 _ g hg
        · exact ihr R hD.2.2 t.2.2 ht.2.2 _ g hg

theorem WordPrimeDecoration.checkAt_unfixed {V σ : Type*} {n : ℕ}
    (D : WordPrimeDecoration (Option V) n) (hD : D.Coordinates (· ≠ none))
    (template : WordTransferTemplate σ n) (t : FrequencyTree ℤ n)
    (ht : NonzeroInternalFrequencies n t) (i : Fin D.count) :
    ∃ v, (D.checkAt template t ht i).coordinate = some v := by
  have h := D.checks_coordinates (· ≠ none) hD template t ht .prime
    _ (D.checkAt_mem template t ht i)
  cases he : (D.checkAt template t ht i).coordinate with
  | none => exact False.elim (h he)
  | some v => exact ⟨v, rfl⟩

theorem insertedSchedulePrimes_unfixed {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) :
    (expandedSchedulePrimes role n n []
      (fun i => (insertedConstituentWord role size n i).map Sum.inl)).Coordinates (· ≠ none) :=
  expandedSchedulePrimes_unfixed role n n [] _ (inserted_root_unfixed_coordinates role size n)

theorem inserted_permuted_root_unfixed_coordinates {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)) :
    ExpandedUnfixedCoordinates role n n (fun i =>
      ((insertedConstituentWord role size n i).map
        (insertedConstituentPerm role size n e)).map Sum.inl) := by
  intro i hi v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
  have hroot := inserted_root_unfixed_coordinates role size n i hi (.inl z)
    (List.mem_map.mpr ⟨z, hz, rfl⟩)
  obtain ⟨a, ha⟩ := hroot
  have hza : z = some a := Sum.inl.inj ha
  subst z
  exact ⟨_, rfl⟩

theorem insertedPermutedSchedulePrimes_unfixed {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)) :
    (expandedSchedulePrimes role n n [] (fun i =>
      ((insertedConstituentWord role size n i).map
        (insertedConstituentPerm role size n e)).map Sum.inl)).Coordinates (· ≠ none) :=
  expandedSchedulePrimes_unfixed role n n [] _
    (inserted_permuted_root_unfixed_coordinates role size n e)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotPairSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem word_prime_pair_checks_fixed_pivot_bound
    {A : Type*} [Fintype A] [Nonempty A] {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (D D' : WordPrimeDecoration (Option (K)) n)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Option (K)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (hD : D.Coordinates (· ≠ none)) (hD' : D'.Coordinates (· ≠ none))
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (μ : K → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V R : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ i a, μ i a ≤ β)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (hsmall : ∀ a, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < prime a)
    (hsmall' : ∀ a, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < prime a)
    (W : (K → A) → ℂ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hW : ∀ x, ‖W x‖ ≤ C)
    (hvalid : ∀ x, W x ≠ 0 → ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Option (K)) n)) n
      (template.state (expandedPrimeNatValues n (fixedPivotPrimeValues M (fun i => prime (x i))))) t)
    (hvalid' : ∀ x, W x ≠ 0 → ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Option (K)) n)) n
      (template'.state (expandedPrimeNatValues n (fixedPivotPrimeValues M (fun i => prime (x i))))) t')
    (hcancel : ‖∑ x, (finiteProductPrior μ x : ℂ) * W x‖ ≤ δ) :
    ‖∑ x, (finiteProductPrior μ x : ℂ) *
      (if (∀ g ∈ D.checks template t ht .prime,
          g.Holds (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))) (fixedPivotPrimeValues M (fun i => prime (x i)))) ∧
        (∀ g ∈ D'.checks template' t' ht' .prime,
          g.Holds (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))) (fixedPivotPrimeValues M (fun i => prime (x i))))
        then W x else 0)‖ ≤
      δ + C * ((D.count + D'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
  choose coord hcoord using D.checkAt_unfixed hD template t ht
  choose coord' hcoord' using D'.checkAt_unfixed hD' template' t' ht'
  let good := fun x : K → A => ∀ g ∈ D.checks template t ht .prime,
    g.Holds (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))) (fixedPivotPrimeValues M (fun i => prime (x i)))
  let W₁ := fun x => if good x then W x else 0
  let E := C * (D.count : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β)
  have hE : 0 ≤ E := by
    apply mul_nonneg
    · positivity
    · exact add_nonneg hα (mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hV.le) hβ)
  have hfirst : ‖∑ x, (finiteProductPrior μ x : ℂ) * W₁ x‖ ≤ δ + E :=
    word_prime_checks_fixed_pivot_bound prime hpInj hprime D template t ht coord hcoord B hB hwords M μ hμ hmass
      α β V R hα hβ hV hR hM hmax hpmax hlower hupper hfreq hsmall W C δ hC hδ hW hvalid hcancel
  have hW₁ (x) : ‖W₁ x‖ ≤ C := by
    dsimp only [W₁]
    split_ifs
    · exact hW x
    · simpa only [norm_zero] using hC
  have hWne (x) (hx : W₁ x ≠ 0) : W x ≠ 0 := by
    intro hw
    apply hx
    simp only [W₁, hw, ite_self]
  have hsecond := word_prime_checks_fixed_pivot_bound prime hpInj hprime D' template' t' ht' coord' hcoord' B hB hwords' M
    μ hμ hmass α β V R hα hβ hV hR hM hmax hpmax hlower hupper hfreq' hsmall'
    W₁ C (δ + E) hC (add_nonneg hδ hE) hW₁ (fun x hx => hvalid' x (hWne x hx)) hfirst
  have he (x : K → A) :
      (if ∀ g ∈ D'.checks template' t' ht' .prime,
        g.Holds (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))) (fixedPivotPrimeValues M (fun i => prime (x i)))
        then W₁ x else 0) =
      (if (∀ g ∈ D.checks template t ht .prime,
          g.Holds (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))) (fixedPivotPrimeValues M (fun i => prime (x i)))) ∧
        (∀ g ∈ D'.checks template' t' ht' .prime,
          g.Holds (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))) (fixedPivotPrimeValues M (fun i => prime (x i))))
        then W x else 0) := by
    dsimp only [W₁, good]
    split_ifs <;> simp_all
  simp_rw [he] at hsecond
  apply hsecond.trans_eq
  dsimp only [E]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotCoefficientPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap

theorem fixed_pivot_prime_coefficient_pair_bound
    {A : Type*} [Fintype A] [Nonempty A] {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (C C' : WordPrimeDecoration (Option (K)) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Option (K)) n) n)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Option (K)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (hC : C.Coordinates (· ≠ none)) (hC' : C'.Coordinates (· ≠ none))
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (p p' : WordFourierParameters n)
    (μ : K → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V R : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ i a, μ i a ≤ β)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (hsmall : ∀ a, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < prime a)
    (hsmall' : ∀ a, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < prime a)
    (G : (Option (K) → ℕ) → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hcancel : ‖∑ x, (finiteProductPrior μ x : ℂ) *
      (G (fixedPivotPrimeValues M (fun i => prime (x i))) *
        (p.unitRangedCoefficient U D template t ht
          (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))) *
        conj (p'.unitRangedCoefficient U' D' template' t' ht'
          (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))))))‖ ≤ δ) :
    ‖∑ x, (finiteProductPrior μ x : ℂ) *
      (G (fixedPivotPrimeValues M (fun i => prime (x i))) *
        (p.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => prime (x i))) *
        conj (p'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => prime (x i))))))‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n)) *
        ((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
  let a := fun x : K → A => expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ))
  let f := fun x => p.unitRangedCoefficient U D template t ht (a x)
  let f' := fun x => p'.unitRangedCoefficient U' D' template' t' ht' (a x)
  let W := fun x => G (fixedPivotPrimeValues M (fun i => prime (x i))) * (f x * conj (f' x))
  let N := (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) *
    (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n)
  have hp0 : 0 ≤ (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) :=
    pow_nonneg ((norm_nonneg (p.profile 0)).trans (p.profile.norm_le_seminorm ℝ 0)) _
  have hp'0 : 0 ≤ (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n) :=
    pow_nonneg ((norm_nonneg (p'.profile 0)).trans (p'.profile.norm_le_seminorm ℝ 0)) _
  have hN : 0 ≤ N := mul_nonneg hp0 hp'0
  have hW (x) : ‖W x‖ ≤ N := by
    dsimp only [W]
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hff : ‖f x‖ * ‖f' x‖ ≤ N := mul_le_mul
      (p.unitRangedCoefficient_norm U D template t ht (a x))
      (p'.unitRangedCoefficient_norm U' D' template' t' ht' (a x)) (norm_nonneg _) hp0
    exact (mul_le_mul (hG _) hff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by norm_num)).trans_eq (one_mul N)
  have hv (x) (hx : W x ≠ 0) : ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Option (K)) n)) n
      (template.state (expandedPrimeNatValues n (fixedPivotPrimeValues M (fun i => prime (x i))))) t := by
    apply p.unitRangedCoefficient_valid U D template t ht
    rw [expandedPrimeNatValues_cast]
    intro hf
    apply hx
    simp only [W, f, a, hf, zero_mul, mul_zero]
  have hv' (x) (hx : W x ≠ 0) : ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Option (K)) n)) n
      (template'.state (expandedPrimeNatValues n (fixedPivotPrimeValues M (fun i => prime (x i))))) t' := by
    apply p'.unitRangedCoefficient_valid U' D' template' t' ht'
    rw [expandedPrimeNatValues_cast]
    intro hf
    apply hx
    simp only [W, f', a, hf, map_zero, mul_zero]
  have hh := word_prime_pair_checks_fixed_pivot_bound prime hpInj hprime C C' template template' t t' ht ht' hC hC'
    B hB hwords hwords' μ hμ hmass α β V R hα hβ hV hR M hM hmax hpmax hlower hupper
    hfreq hfreq' hsmall hsmall' W N δ hN hδ hW hv hv' hcancel
  have he (x : K → A) :
      (if (∀ g ∈ C.checks template t ht .prime, g.Holds (a x) (fixedPivotPrimeValues M (fun i => prime (x i)))) ∧
        (∀ g ∈ C'.checks template' t' ht' .prime, g.Holds (a x) (fixedPivotPrimeValues M (fun i => prime (x i))))
        then W x else 0) =
      G (fixedPivotPrimeValues M (fun i => prime (x i))) *
        (p.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => prime (x i))) *
          conj (p'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => prime (x i))))) := by
    unfold WordFourierParameters.primeUnitRangedCoefficient
    simp only [W, f, f', a]
    split_ifs <;> simp_all
  change ‖∑ x, (finiteProductPrior μ x : ℂ) *
    (if (∀ g ∈ C.checks template t ht .prime, g.Holds (a x) (fixedPivotPrimeValues M (fun i => prime (x i)))) ∧
      (∀ g ∈ C'.checks template' t' ht' .prime, g.Holds (a x) (fixedPivotPrimeValues M (fun i => prime (x i))))
      then W x else 0)‖ ≤ _ at hh
  simp only [he] at hh
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotUnitPair.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators ComplexConjugate Classical


theorem fixed_pivot_unit_ranged_original_pair_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) {n : ℕ}
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Option V) n) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Option V) n) n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hU : U.WordsBounded B) (hU' : U'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : Option V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : Option V → Option V → ℤ)
    (unary : Option V → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph (some a) (some a) = 0 ∧ graph (some b) (some b) = 0) (hreverse : graph (some b) (some a) = 0)
    (P : Finset ℕ) (Q : V → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hprime : ∀ q ∈ Q a, q.Prime)
    (hnonprincipal : ∀ q ∈ Q a, χ (some a) q ^ graph (some a) (some b) ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q a, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q a, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (M : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound template template' D D' t t' hn hn' B f f' A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    ‖∑ x : V → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
        (f.unitRangedCoefficient U D template t hn (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => (x j : ℕ)) i : ℤ))) *
          conj (f'.unitRangedCoefficient U' D' template' t' hn' (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => (x j : ℕ)) i : ℤ))))))‖ ≤ δ := by
  apply fixed_pivot_original_harmonic_pair_bound a b hab M P Q hQP (fun i => (hQmass i).ne')
    (fun x => finiteEdgeWeight (dirichletGraphEdge χ graph) unary x *
      (f.unitRangedCoefficient U D template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
        conj (f'.unitRangedCoefficient U' D' template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ)))))) δ hδ
  intro outside
  have hs := selected_unit_ranged_expanded_word_pair_bound (some a) (some b) (fun h => hab (Option.some.inj h)) template template' U U' D D' t t' hn hn' B hB
    hwords hwords' hD hD' hU hU' hz hz' f f' χ graph unary hunary hself hreverse (Q b) (Q a) hprime
    hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ
    (hQmass b) (hQmass a) Bq hBq outside
  exact (sq_le_sq₀ (norm_nonneg _) hδ).mp (hs.trans hnum)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotPrimeOriginal.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap

theorem fixed_pivot_prime_original_pair_bound {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (a b : K) (hab : a ≠ b)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Option (K)) n) n)
    (C C' : WordPrimeDecoration (Option (K)) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Option (K)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (hC : C.Coordinates (· ≠ none)) (hC' : C'.Coordinates (· ≠ none))
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hU : U.WordsBounded B) (hU' : U'.WordsBounded B)
    (f f' : WordFourierParameters n)
    (χ : Option (K) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : Option (K) → Option (K) → ℤ)
    (unary : Option (K) → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph (some a) (some a) = 0 ∧ graph (some b) (some b) = 0) (hreverse : graph (some b) (some a) = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, χ (some a) q ^ graph (some a) (some b) ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound template template' D D' t t' ht ht' B f f'
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    ‖∑ x : K → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
        (f.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
          conj (f'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => (x i : ℕ))))))‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 f.profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 f'.profile) ^ (2 ^ n)) *
        ((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * α) := by
  let : Nonempty P := hP.to_subtype
  obtain ⟨p₀, hp₀⟩ := hP
  have hz : ∀ s ∈ allFrequencyList n t, s ≠ 0 := by
    intro s hs
    exact Int.natAbs_pos.mp (hsmall p₀ hp₀ s hs).1
  have hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0 := by
    intro s hs
    exact Int.natAbs_pos.mp (hsmall' p₀ hp₀ s hs).1
  have hbase := fixed_pivot_unit_ranged_original_pair_bound a b hab template template'
    U U' D D' t t' ht ht' B hB hwords hwords' hD hD' hU hU' hz hz' f f' χ graph unary hunary
    hself hreverse P Q hQP hQmass (fun q hq => hprime q (hQP a hq)) hnonprincipal
    A E hA hMA (fun q hq s hs => (hsmall q (hQP a hq) s hs).2)
    (fun q hq s hs => (hsmall' q (hQP a hq) s hs).2)
    hlow hhigh lower hlower hlowerQ Bq hBq M δ hδ hnum
  exact fixed_pivot_prime_coefficient_pair_bound (fun p : P => (p : ℕ)) Subtype.val_injective
    (fun p => hprime p p.property) C C' U U' D D' template template' t t' ht ht' hC hC'
    B hB hwords hwords' f f' (fun i => primeSubsetPrior P (Q i))
    (fun i p => primeSubsetPrior_nonneg P (Q i) p)
    (fun i => primeSubsetPrior_mass P (Q i) (hQP i) (hQmass i).ne')
    α α V R hα hα hV hR M hM hmax hmax
    (fun p => hlowerP p p.property) (fun p => hupperP p p.property) hfreq hfreq'
    (fun p => hsmall p p.property) (fun p => hsmall' p p.property)
    (finiteEdgeWeight (dirichletGraphEdge χ graph) unary)
    (fun x => finiteEdgeWeight_norm _ _ x (dirichletGraphEdge_norm χ graph) hunary)
    δ hδ (by
      simp only [finiteProductPrior]
      convert hbase using 1)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotTopSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap

theorem fixed_pivot_top_prime_coefficient_pair_bound
    {A J : Type*} [Fintype A] [Nonempty A] [Fintype J] {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (checks : J → TopPrimeCondition (K))
    (C C' : WordPrimeDecoration (Option (K)) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Option (K)) n) n)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Option (K)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (p p' : WordFourierParameters n)
    (μ : K → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hbound : ∀ j, (checks j).Bounded R)
    (M : ℕ) (G : (Option (K) → ℕ) → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hcancel : ‖∑ x, (finiteProductPrior μ x : ℂ) *
      (G (fixedPivotPrimeValues M (fun i => prime (x i))) *
        (p.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => prime (x i))) *
        conj (p'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => prime (x i))))))‖ ≤ δ) :
    ‖∑ x, (finiteProductPrior μ x : ℂ) *
      (if ∀ j, (checks j).Holds (fun i => prime (x i)) then
        G (fixedPivotPrimeValues M (fun i => prime (x i))) *
          (p.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => prime (x i))) *
          conj (p'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => prime (x i)))))
        else 0)‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n)) *
        (Fintype.card J : ℝ) * (α + Real.log R / V * α) := by
  let B := (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) *
    (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n)
  have hp0 : 0 ≤ (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) :=
    pow_nonneg ((norm_nonneg (p.profile 0)).trans (p.profile.norm_le_seminorm ℝ 0)) _
  have hp'0 : 0 ≤ (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n) :=
    pow_nonneg ((norm_nonneg (p'.profile 0)).trans (p'.profile.norm_le_seminorm ℝ 0)) _
  apply finite_top_prime_support_bound prime hpInj hprime checks μ hμ hmass α V R
    hα hV hR hmax hlower hupper hbound _ B δ (mul_nonneg hp0 hp'0) hδ _ hcancel
  intro x
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have hprod := mul_le_mul
    (p.primeUnitRangedCoefficient_norm C U D template t ht (fixedPivotPrimeValues M (fun i => prime (x i))))
    (p'.primeUnitRangedCoefficient_norm C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => prime (x i))))
    (norm_nonneg _) hp0
  exact (mul_le_mul (hG _) hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by norm_num)).trans_eq (one_mul B)

end Ostmann

end OAI

end

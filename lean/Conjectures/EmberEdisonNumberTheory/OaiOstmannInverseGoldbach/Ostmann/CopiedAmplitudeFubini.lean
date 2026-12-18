import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RegularResidueNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FullAtomTransferWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholeShellGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOriginalGiantWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Mathlib.Logic.Equiv.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordRangeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ModularCompensatedPrecision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RegularDiagonalCancellation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def externalRegularLocal {p : ℕ} [Fact p.Prime]
    (active : Bool) (a : (ZMod p)ˣ) (g : ZMod p → ℂ)
    (z : ZMod p × (ZMod p)ˣ) : ℝ :=
  if z.1 = 0 then 0 else
    if active then ‖g ((a : ZMod p) * (z.1 * (z.2 : ZMod p))⁻¹)‖ ^ 2 else 1

theorem externalRegularLocal_sum_first {p : ℕ} [Fact p.Prime]
    (active : Bool) (a : (ZMod p)ˣ) (g : ZMod p → ℂ)
    (hg : g 0 = 0) (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) = p)
    (v : (ZMod p)ˣ) :
    (∑ x : ZMod p, externalRegularLocal active a g (x, v)) =
      if active then (p : ℝ) else Fintype.card (ZMod p)ˣ := by
  rw [← sum_units_eq_sum_of_zero
    (fun x => externalRegularLocal active a g (x, v)) (by simp [externalRegularLocal])]
  cases active
  · simp [externalRegularLocal, Units.ne_zero]
  · have hs := sum_regular_local_norm (a * v⁻¹) g hg
    rw [henergy] at hs
    simp only [↓reduceIte]
    convert hs using 1
    apply Finset.sum_congr rfl
    intro u _
    simp only [externalRegularLocal, Units.ne_zero, ↓reduceIte]
    simp only [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc]

theorem externalRegularLocal_average {p : ℕ} [Fact p.Prime]
    (active : Bool) (a : (ZMod p)ˣ) (g : ZMod p → ℂ)
    (hg : g 0 = 0) (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) = p) :
    (Fintype.card (ZMod p × (ZMod p)ˣ) : ℝ)⁻¹ *
      (∑ z, externalRegularLocal active a g z) =
        if active then 1 else 1 - (p : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu : (0 : ℝ) < Fintype.card (ZMod p)ˣ := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [externalRegularLocal_sum_first active a g hg henergy]
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  cases active
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one] at *
    field_simp
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp


theorem crt_external_regular_cancellation {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (active : I → Bool) (a : ∀ i, (ZMod (p i))ˣ) (g : ∀ i, ZMod (p i) → ℂ)
    (hg : ∀ i, g i 0 = 0) (henergy : ∀ i, (∑ x : ZMod (p i), ‖g i x‖ ^ 2) = p i) :
    (Fintype.card (ZMod (∏ i, p i) × (ZMod (∏ i, p i))ˣ) : ℝ)⁻¹ *
      (∑ z, ∏ i, externalRegularLocal (active i) (a i) (g i) (crtExternalPairEquiv p hc z i)) =
    ∏ i, if active i then 1 else 1 - (p i : ℝ)⁻¹ := by
  rw [crt_external_pair_average p hc (fun i => externalRegularLocal (active i) (a i) (g i))]
  apply Finset.prod_congr rfl
  intro i _
  exact externalRegularLocal_average (active i) (a i) (g i) (hg i) (henergy i)

theorem external_regular_cancellation_factor_le_one {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) :
    (∏ i, if active i then (1 : ℝ) else 1 - (p i : ℝ)⁻¹) ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro i _
    have hp : (1 : ℝ) ≤ p i := by exact_mod_cast (Fact.out : (p i).Prime).one_le
    split
    · norm_num
    · exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr hp)
  · intro i _
    split
    · exact le_rfl
    · have hinv : (0 : ℝ) ≤ (p i : ℝ)⁻¹ := by positivity
      linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AdaptivePivotSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def adaptivePivotResidueSplit (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1))
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hj : past.length < 2 ^ n - 1) : ArithmeticResidueSplit (R ^ (k + 2)) where
  frequencies := D.frequencies ⟨past.length, hj⟩
  frequency_ne_zero := hs _
  frequency_dvd := (hsR _).trans (dvd_pow_self R (by omega))
  leftFactor := (adaptivePivotCoefficients n (R ^ (k + 2)) D total past).1
  rightFactor := (adaptivePivotCoefficients n (R ^ (k + 2)) D total past).2
  parentProduct := splitPrefixParent n total past

noncomputable def adaptivePivotData (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1))
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ) :
    Option (ArithmeticSplitData (R ^ (k + 2))) :=
  if hj : past.length < 2 ^ n - 1 then
    (adaptivePivotResidueSplit n R k D hs hsR total past hj).toData
  else none

theorem adaptivePivotData_frequencies (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1))
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hj : past.length < 2 ^ n - 1) (d : ArithmeticSplitData (R ^ (k + 2)))
    (hd : adaptivePivotData n R k D hs hsR total past = some d) :
    d.hasFrequencies (D.frequencies ⟨past.length, hj⟩) := by
  rw [adaptivePivotData, dite_eq_left hj] at hd
  exact ArithmeticResidueSplit.toData_frequencies _ _ hd

theorem SampledPivotHistory.matches_actual {n Q : ℕ} (a : SampledPivotHistory n Q)
    (j : ℕ) (hj : j ≤ 2 ^ n - 1) :
    a.matches (treeLeafProduct n a.residue) ((actualSplitValues n a.residue).take j).reverse := by
  constructor
  · rfl
  · simp only [List.length_reverse, List.length_take, actualSplitValues_length,
      min_eq_left hj]


theorem adaptivePivotData_actual_test (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.valid D)
    (j : ℕ) (hj : j < 2 ^ n - 1) :
    singleArithmeticSplitTest
      (adaptivePivotData n R k D hs hsR (treeLeafProduct n a.residue)
        ((actualSplitValues n a.residue).take j).reverse)
      ((actualSplitValues n a.residue).getD j 1) := by
  let total := treeLeafProduct n a.residue
  let past := ((actualSplitValues n a.residue).take j).reverse
  have hlen : past.length = j := by
    simp only [past, List.length_reverse, List.length_take, actualSplitValues_length,
      min_eq_left (Nat.le_of_lt hj)]
  have hj' : past.length < 2 ^ n - 1 := by omega
  let d := adaptivePivotResidueSplit n R k D hs hsR total past hj'
  change singleArithmeticSplitTest (adaptivePivotData n R k D hs hsR total past) _
  rw [adaptivePivotData, dite_eq_left hj', singleArithmeticSplitTest_toData]
  change d.support _
  let i : Fin (2 ^ n - 1) := ⟨past.length, hj'⟩
  let c := (actualChildProducts n a.residue).getD j (1, 1)
  have hc := actualChildProducts_from_prefix n a.residue j hj
  have hcL : c.1 = (actualSplitValues n a.residue).getD j 1 := congrArg Prod.fst hc
  have hcP : splitPrefixParent n total past = c.1 * c.2 := by
    rw [show c = ((actualSplitValues n a.residue).getD j 1,
      splitPrefixParent n total past / (actualSplitValues n a.residue).getD j 1) from hc]
    dsimp only
    rw [mul_comm, div_mul_cancel]
  have hcoeff := adaptivePivotCoefficients_reduce n R k D hdepth hs hsR a ha
    total past (a.matches_actual j (Nat.le_of_lt hj)) hj'
  have hci := treeIntegerResidues_child (R ^ (k + 2)) n a.bulk a.residue a.compatible j
  have hL : (c.1 : ZMod (R ^ (k + 2))) = a.leftProduct i := by
    simpa only [c, SampledPivotHistory.leftProduct, i, hlen] using hci.1
  have hR : (c.2 : ZMod (R ^ (k + 2))) = a.rightProduct i := by
    simpa only [c, SampledPivotHistory.rightProduct, i, hlen] using hci.2
  apply d.support_of_reduced_integer_data _
    (D.leftCoefficient a.pivots i) (D.rightCoefficient a.pivots i)
    (a.leftProduct i) (a.rightProduct i) (a.pivots i)
    (ZMod.unitsMap d.frequency_dvd c.1) (ZMod.unitsMap d.frequency_dvd c.2)
  · exact hcoeff.1
  · exact hcoeff.2
  · change ZMod.unitsMap d.frequency_dvd (splitPrefixParent n total past) = _
    rw [hcP, map_mul]
  · rw [← hcL]
  · change ZMod.castHom d.frequency_dvd _ (c.1 : ZMod (R ^ (k + 2))) = _
    rw [hL, map_intCast]
  · change ZMod.castHom d.frequency_dvd _ (c.2 : ZMod (R ^ (k + 2))) = _
    rw [hR, map_intCast]
  · exact (ha.2 i).1
  · exact (ha.2 i).2
  · exact ha.1 i

theorem adaptivePivotData_actual_support (n R k : ℕ) [NeZero (R ^ (k + 2))]
    (D : PivotDependencyScheme (2 ^ n - 1))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.valid D) :
    singleArithmeticLeafSupport n (adaptivePivotData n R k D hs hsR) a.residue = 1 := by
  apply singleArithmeticLeafSupport_eq_one_of_actual_tests
  exact adaptivePivotData_actual_test n R k D hdepth hs hsR a ha

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FullCopiedWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

theorem scheduleAtomLeft_copied {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ)
    (u : CopyScheduleY role n → ℕ) (l r : CopyScheduleH role n → ℕ) :
    scheduleAtomLeft role ⟨n + 1, scheduledCopiedAssignment role n u l r⟩ = ∏ h, l h := rfl

theorem scheduleAtomRight_copied {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ)
    (u : CopyScheduleY role n → ℕ) (l r : CopyScheduleH role n → ℕ) :
    scheduleAtomRight role ⟨n + 1, scheduledCopiedAssignment role n u l r⟩ = ∏ h, r h := rfl


theorem fullAtomTransferWeight_copied {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (n : ℕ)
    (u : CopyScheduleY role n → ℕ) (l r : CopyScheduleH role n → ℕ)
    (s : ℤ) (t t' : FrequencyTree ℤ n) (P : ℕ)
    (hP : ValidTransferNode (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, scheduledCopiedAssignment role n u l r⟩
      s (frequencyRoot n t) (frequencyRoot n t') P) :
    fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
        (scheduledCopiedAssignment role n u l r) (s, t, t') =
      if fullAtomRootGuard role ranges n (scheduledCopiedAssignment role n u l r) P s then
        fullAtomTransferWeight role childBound pivotBound ranges leaf n
          (scheduledInsertedAtoms role n P l u) t *
        conj (fullAtomTransferWeight role childBound pivotBound ranges leaf n
          (scheduledInsertedAtoms role n P r u) t') else 0 := by
  rw [fullAtomTransferWeight_node role childBound pivotBound ranges leaf n _ _ P hP,
    reverseCopiedAtoms_eq_inserted, reverseCopiedAtoms_eq_inserted]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledInputPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def scheduledInputLabels {I : Type*} (role : I → CopyScheduleRole)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (P : Fin r → ℕ) (L : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ) :
    {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → ℕ :=
  fun i => Sum.elim P (Sum.elim L U) ((enumeratedPartitionEquiv role n r e).symm i)

theorem scheduledInputPrimeFact {I : Type*} (role : I → CopyScheduleRole)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (P : Fin r → ℕ) (L : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [hp : ∀ i, Fact (P i).Prime] [hl : ∀ i, Fact (L i).Prime] [hu : ∀ i, Fact (U i).Prime] :
    ∀ i, Fact (scheduledInputLabels role n r e P L U i).Prime := by
  intro i
  unfold scheduledInputLabels
  rcases (enumeratedPartitionEquiv role n r e).symm i with p | h | y
  · exact hp p
  · exact hl h
  · exact hu y

@[simp] theorem scheduledInputLabels_apply {I : Type*} (role : I → CopyScheduleRole)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (P : Fin r → ℕ) (L : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    (i : Fin r ⊕ (CopyScheduleH role n ⊕ CopyScheduleY role n)) :
    scheduledInputLabels role n r e P L U (enumeratedPartitionEquiv role n r e i) =
      Sum.elim P (Sum.elim L U) i := by
  simp only [scheduledInputLabels, Equiv.symm_apply_apply]


theorem scheduledInputPhase_factor {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n) (t : FrequencyTree ℤ n)
    (P : Fin r → ℕ) (L : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [∀ i, Fact (P i).Prime] [∀ i, Fact (L i).Prime] [∀ i, Fact (U i).Prime]
    (center : ∀ p : ℕ, ZMod p)
    (hc : Pairwise (fun i j => (Sum.elim P (Sum.elim L U) i).Coprime
      (Sum.elim P (Sum.elim L U) j)))
    (hfreq : ∀ i, ∀ s ∈ allFrequencyList n t, (s : ZMod (P i)) ≠ 0) :
    letI := scheduledInputPrimeFact role n r e P L U
    scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t
      (scheduledInputLabels role n r e P L U) center =
      groupedResidueRow P (fun i => χ (e i).val (P i)) (fun i => κ (e i).val (P i))
        (fun i => center (P i)) (∏ y, U y) (fun _ => 1)
        (positiveIntegerPivotKey (∏ i, P i) (groupedPivotProduct_pos P)
          (∏ h, L h) (frequencyRoot n t)) *
      retainedPrimePhase L U center (fun h => χ (copyScheduleOrigin n h.val))
        (fun y => χ (copyScheduleOrigin n y.val)) (scheduledRetainedGraph role initialCompleteGraph pivot n)
        (fun h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t h.val (L h))
        (fun y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t y.val (U y))
        (∏ i, P i) (frequencyRoot n t) := by
  let := scheduledInputPrimeFact role n r e P L U
  let E := enumeratedPartitionEquiv role n r e
  let p : Fin r ⊕ (CopyScheduleH role n ⊕ CopyScheduleY role n) → ℕ := Sum.elim P (Sum.elim L U)
  let hp : ∀ i, Fact (p i).Prime := by
    intro i
    rcases i with i | h | y
    · exact inferInstanceAs (Fact (P i).Prime)
    · exact inferInstanceAs (Fact (L h).Prime)
    · exact inferInstanceAs (Fact (U y).Prime)
  let hpR : ∀ i, Fact (p (.inr i)).Prime := fun i => hp (.inr i)
  let ν := fun i => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
    n t (E i).val (p i)
  let g := fun i j => copyScheduleGraph initialCompleteGraph pivot n (E i).val (E j).val
  have hν (i : Fin r) : ν (.inl i) = κ (e i).val (p (.inl i)) *
      χ (copyScheduleOrigin n (E (.inl i)).val) (p (.inl i))
        ((frequencyRoot n t : ℤ) : ZMod (p (.inl i))) ^ (-(1 : ℤ)) := by
    change copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
      n t (copySchedulePositive n (e i).val) (P i) = _
    rw [copyScheduleUnary_pivot role χ κ pivot hpivot (e i).val n (e i).property
      (P i) n le_rfl t (hfreq i)]
    simp only [regularUnary, E, enumeratedPartitionEquiv_pivot, copyScheduleOrigin_positive, p, Sum.elim_inl]
    rfl
  have hrow (i : Fin r) (j) (hji : j ≠ .inl i) : g (.inl i) j = 1 := by
    apply scheduledRegularRow_pivot role pivot hpivot (e i).val n (e i).property n le_rfl
    · exact (E j).property
    · intro he
      exact hji (E.injective (Subtype.ext he))
  have hself (i : Fin r) : g (.inl i) (.inl i) = 0 :=
    copyScheduleGraph_diagonal initialCompleteGraph pivot initialCompleteGraph_self n _
  have hcolumn (i : CopyScheduleH role n ⊕ CopyScheduleY role n) (k : Fin r) :
      g (.inr i) (.inl k) =
        scheduledRetainedGraph role initialCompleteGraph pivot n (some i) none := by
    dsimp only [g, E]
    rw [enumeratedPartitionEquiv_rest, enumeratedPartitionEquiv_pivot]
    exact (scheduledRetainedGraph_pivot_column role pivot hpivot n (e k).val (e k).property i).symm
  have hrest (i j : CopyScheduleH role n ⊕ CopyScheduleY role n) :
      g (.inr i) (.inr j) =
        scheduledRetainedGraph role initialCompleteGraph pivot n (some i) (some j) := by
    cases i <;> cases j <;> rfl
  have he := directedPrimePhase_factor_grouped p
    (fun i => χ (copyScheduleOrigin n (E i).val) (p i))
    (fun i => center (p i)) ν g (scheduledRetainedGraph role initialCompleteGraph pivot n)
    (fun i => κ (e i).val (P i)) (fun _ => 1) (∏ h, L h) (∏ y, U y) (frequencyRoot n t)
    hc (by simp only [p, Sum.elim_inr, Fintype.prod_sum_type, Sum.elim_inl])
    (fun i => hfreq i _ (frequencyRoot_mem_allFrequencyList n t)) hν hself hrow hcolumn hrest
  have hr := directedPrimePhase_equiv E.symm p
    (fun i => χ (copyScheduleOrigin n (E i).val) (p i)) (fun i => center (p i)) ν g
    (frequencyRoot n t)
  have hχ : (fun i => χ (copyScheduleOrigin n (E (E.symm i)).val) (p (E.symm i))) =
      (fun i => χ (copyScheduleOrigin n i.val) (p (E.symm i))) := by
    funext i
    rw [E.apply_symm_apply]
  have hu : (fun i => ν (E.symm i)) =
      (fun i => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n t i.val (p (E.symm i))) := by
    funext i
    dsimp only [ν]
    rw [E.apply_symm_apply]
  have hg : (fun i j => g (E.symm i) (E.symm j)) =
      (fun i j => copyScheduleGraph initialCompleteGraph pivot n i.val j.val) := by
    funext i j
    dsimp only [g]
    rw [E.apply_symm_apply, E.apply_symm_apply]
  rw [hχ, hu, hg] at hr
  have hr' : scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ)
      n t (scheduledInputLabels role n r e P L U) center =
      directedPrimePhase p (fun i => χ (copyScheduleOrigin n (E i).val) (p i))
        (fun i => center (p i)) ν g (frequencyRoot n t) := hr
  rw [hr']
  rw [retainedGroupedPhase_split (fun i => p (.inr i))
    (fun i => χ (copyScheduleOrigin n (E (.inr i)).val)) center] at he
  simpa only [E, p, ν, g, enumeratedPartitionEquiv_pivot, enumeratedPartitionEquiv_rest,
    copyScheduleOrigin_positive, Sum.elim_inl, Sum.elim_inr] using he


theorem pivot_retained_pairwise {r : ℕ} {H Y : Type*} [Fintype H] [Fintype Y]
    (P : Fin r → ℕ) (L : H → ℕ) (U : Y → ℕ)
    (hP : Pairwise (fun i j => (P i).Coprime (P j)))
    (hLU : Pairwise (fun i j => (Sum.elim L U i).Coprime (Sum.elim L U j)))
    (hM : (∏ i, P i).Coprime ((∏ h, L h) * ∏ y, U y)) :
    Pairwise (fun i j => (Sum.elim P (Sum.elim L U) i).Coprime
      (Sum.elim P (Sum.elim L U) j)) := by
  have hM' : (∏ i, P i).Coprime (∏ j : H ⊕ Y, Sum.elim L U j) := by
    simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] using hM
  have hcross (i : Fin r) (j : H ⊕ Y) : (P i).Coprime (Sum.elim L U j) :=
    Nat.coprime_fintype_prod_right_iff.mp (Nat.coprime_fintype_prod_left_iff.mp hM' i) j
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · exact hP (fun he => hij (congrArg Sum.inl he))
  · exact hcross i j
  · exact (hcross j i).symm
  · exact hLU (fun he => hij (congrArg Sum.inr he))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeTupleSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem pivot_retained_pairwise_iff {H Y : Type*} [Fintype H] [Fintype Y]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {r : ℕ} (x : Fin r → P)
    (L : H → ℕ) (U : Y → ℕ) :
    Pairwise (fun i j =>
      (Sum.elim (fun k => (x k : ℕ)) (Sum.elim L U) i).Coprime
        (Sum.elim (fun k => (x k : ℕ)) (Sum.elim L U) j)) ↔
      Function.Injective x ∧
      Pairwise (fun i j => (Sum.elim L U i).Coprime (Sum.elim L U j)) ∧
      (∏ k, (x k : ℕ)).Coprime ((∏ h, L h) * ∏ y, U y) := by
  constructor
  · intro h
    have hi : Function.Injective x := by
      intro i j he
      by_contra hij
      have hc := h (show Sum.inl i ≠ Sum.inl j from fun he => hij (Sum.inl.inj he))
      change (x i : ℕ).Coprime (x j : ℕ) at hc
      rw [he] at hc
      have hone : (x j : ℕ) = 1 := by simpa only [Nat.coprime_self] using hc
      exact (hP _ (x j).property).ne_one hone
    have hb : Pairwise (fun i j => (Sum.elim L U i).Coprime (Sum.elim L U j)) := by
      intro i j hij
      exact h (show Sum.inr i ≠ Sum.inr j from fun he => hij (Sum.inr.inj he))
    have hm : (∏ k, (x k : ℕ)).Coprime (∏ j : H ⊕ Y, Sum.elim L U j) := by
      apply Nat.coprime_fintype_prod_left_iff.mpr
      intro i
      apply Nat.coprime_fintype_prod_right_iff.mpr
      intro j
      exact h (show Sum.inl i ≠ Sum.inr j from by
        intro he
        cases he)
    exact ⟨hi, hb, by simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] using hm⟩
  · rintro ⟨hi, hb, hm⟩
    apply pivot_retained_pairwise (fun k => (x k : ℕ)) L U _ hb hm
    intro i j hij
    apply (hP _ (x i).property).coprime_iff_not_dvd.mpr
    intro hd
    have he : (x i : ℕ) = (x j : ℕ) :=
      ((Nat.dvd_prime (hP _ (x j).property)).mp hd).resolve_left (hP _ (x i).property).ne_one
    exact hij (hi (Subtype.ext he))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CompensatedAdaptiveCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def SampledPivotHistory.compensatedValid {n Q : ℕ} (a : SampledPivotHistory n Q)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ) : Prop :=
  D.compensatedEquations U a.leftProduct a.rightProduct a.pivots ∧
    ∀ j, IsCoprime (D.leftCoefficient a.pivots j) (D.frequencies j).root ∧
      IsCoprime (D.rightCoefficient a.pivots j) (D.frequencies j).root


noncomputable def compensatedAdaptiveCoefficients (n Q : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (total : (ZMod Q)ˣ) (past : List (ZMod Q)ˣ) : ZMod Q × ZMod Q :=
  if hj : past.length < 2 ^ n - 1 then
    if h : ∃ a : SampledPivotHistory n Q, a.compensatedValid D U ∧ a.matches total past then
      let a := Classical.choose h
      (D.leftCoefficient a.pivots ⟨past.length, hj⟩,
        D.rightCoefficient a.pivots ⟨past.length, hj⟩)
    else (0, 0)
  else (0, 0)

theorem compensatedAdaptiveCoefficients_witness (n Q : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (total : (ZMod Q)ˣ) (past : List (ZMod Q)ˣ)
    (hj : past.length < 2 ^ n - 1)
    (hex : ∃ a : SampledPivotHistory n Q, a.compensatedValid D U ∧ a.matches total past) :
    ∃ a : SampledPivotHistory n Q, a.compensatedValid D U ∧ a.matches total past ∧
      compensatedAdaptiveCoefficients n Q D U total past =
        ((D.leftCoefficient a.pivots ⟨past.length, hj⟩ : ZMod Q),
          (D.rightCoefficient a.pivots ⟨past.length, hj⟩ : ZMod Q)) := by
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
  simp only [compensatedAdaptiveCoefficients, dite_eq_left hj, dite_eq_left hex]


theorem compensatedAdaptiveCoefficients_reduce (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.compensatedValid D U)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hm : a.matches total past) (hj : past.length < 2 ^ n - 1) :
    let j : Fin (2 ^ n - 1) := ⟨past.length, hj⟩
    let hd : (D.frequencies j).root.natAbs ∣ R ^ (k + 2) :=
      (hsR j).trans (dvd_pow_self R (by omega))
    ZMod.castHom hd (ZMod (D.frequencies j).root.natAbs)
        (compensatedAdaptiveCoefficients n (R ^ (k + 2)) D U total past).1 =
        D.leftCoefficient a.pivots j ∧
      ZMod.castHom hd (ZMod (D.frequencies j).root.natAbs)
        (compensatedAdaptiveCoefficients n (R ^ (k + 2)) D U total past).2 =
        D.rightCoefficient a.pivots j := by
  dsimp only
  obtain ⟨b, hb, hbm, hcoeff⟩ := compensatedAdaptiveCoefficients_witness n (R ^ (k + 2)) D U total past hj
    ⟨a, ha, hm⟩
  have hprod (i : Fin (2 ^ n - 1)) (hi : i.val < past.length) :=
    b.prefix_products a total past hbm hm (Nat.le_of_lt hj) i hi
  have hL (i : Fin (2 ^ n - 1)) (hi : i.val < past.length) :
      b.leftProduct i ≡ a.leftProduct i [ZMOD (R : ℤ) ^ (k + 2)] := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp (hprod i hi).1
    simpa only [Nat.cast_pow] using h
  have hR (i : Fin (2 ^ n - 1)) (hi : i.val < past.length) :
      b.rightProduct i ≡ a.rightProduct i [ZMOD (R : ℤ) ^ (k + 2)] := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp (hprod i hi).2
    simpa only [Nat.cast_pow] using h
  have h := D.compensated_coefficients_prefix_precision R k U hU ⟨past.length, hj⟩ hdepth hs hsR
    b.leftProduct b.rightProduct b.pivots a.leftProduct a.rightProduct a.pivots hb.1 ha.1 hL hR
  rw [hcoeff]
  simp only [map_intCast]
  exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mpr h.1,
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr h.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CompensatedAdaptiveSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def compensatedAdaptiveResidueSplit (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hj : past.length < 2 ^ n - 1) : ArithmeticResidueSplit (R ^ (k + 2)) where
  frequencies := D.frequencies ⟨past.length, hj⟩
  frequency_ne_zero := hs _
  frequency_dvd := (hsR _).trans (dvd_pow_self R (by omega))
  leftFactor := (compensatedAdaptiveCoefficients n (R ^ (k + 2)) D U total past).1
  rightFactor := (compensatedAdaptiveCoefficients n (R ^ (k + 2)) D U total past).2
  parentProduct := splitPrefixParent n total past

noncomputable def compensatedAdaptiveData (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ) :
    Option (ArithmeticSplitData (R ^ (k + 2))) :=
  if hj : past.length < 2 ^ n - 1 then
    (compensatedAdaptiveResidueSplit n R k D U hs hsR total past hj).toData
  else none

theorem compensatedAdaptiveData_frequencies (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hj : past.length < 2 ^ n - 1) (d : ArithmeticSplitData (R ^ (k + 2)))
    (hd : compensatedAdaptiveData n R k D U hs hsR total past = some d) :
    d.hasFrequencies (D.frequencies ⟨past.length, hj⟩) := by
  rw [compensatedAdaptiveData, dite_eq_left hj] at hd
  exact ArithmeticResidueSplit.toData_frequencies _ _ hd


theorem compensatedAdaptiveData_actual_test (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.compensatedValid D U)
    (j : ℕ) (hj : j < 2 ^ n - 1) :
    singleArithmeticSplitTest
      (compensatedAdaptiveData n R k D U hs hsR (treeLeafProduct n a.residue)
        ((actualSplitValues n a.residue).take j).reverse)
      ((actualSplitValues n a.residue).getD j 1) := by
  let total := treeLeafProduct n a.residue
  let past := ((actualSplitValues n a.residue).take j).reverse
  have hlen : past.length = j := by
    simp only [past, List.length_reverse, List.length_take, actualSplitValues_length,
      min_eq_left (Nat.le_of_lt hj)]
  have hj' : past.length < 2 ^ n - 1 := by omega
  let d := compensatedAdaptiveResidueSplit n R k D U hs hsR total past hj'
  change singleArithmeticSplitTest (compensatedAdaptiveData n R k D U hs hsR total past) _
  rw [compensatedAdaptiveData, dite_eq_left hj', singleArithmeticSplitTest_toData]
  change d.support _
  let i : Fin (2 ^ n - 1) := ⟨past.length, hj'⟩
  let c := (actualChildProducts n a.residue).getD j (1, 1)
  have hc := actualChildProducts_from_prefix n a.residue j hj
  have hcL : c.1 = (actualSplitValues n a.residue).getD j 1 := congrArg Prod.fst hc
  have hcP : splitPrefixParent n total past = c.1 * c.2 := by
    rw [show c = ((actualSplitValues n a.residue).getD j 1,
      splitPrefixParent n total past / (actualSplitValues n a.residue).getD j 1) from hc]
    dsimp only
    rw [mul_comm, div_mul_cancel]
  have hcoeff := compensatedAdaptiveCoefficients_reduce n R k D U hU hdepth hs hsR a ha
    total past (a.matches_actual j (Nat.le_of_lt hj)) hj'
  have hci := treeIntegerResidues_child (R ^ (k + 2)) n a.bulk a.residue a.compatible j
  have hL : (c.1 : ZMod (R ^ (k + 2))) = a.leftProduct i := by
    simpa only [c, SampledPivotHistory.leftProduct, i, hlen] using hci.1
  have hR : (c.2 : ZMod (R ^ (k + 2))) = a.rightProduct i := by
    simpa only [c, SampledPivotHistory.rightProduct, i, hlen] using hci.2
  apply d.support_of_reduced_integer_data _
    (D.leftCoefficient a.pivots i) (D.rightCoefficient a.pivots i)
    (a.leftProduct i) (a.rightProduct i) (U i * a.pivots i)
    (ZMod.unitsMap d.frequency_dvd c.1) (ZMod.unitsMap d.frequency_dvd c.2)
  · exact hcoeff.1
  · exact hcoeff.2
  · change ZMod.unitsMap d.frequency_dvd (splitPrefixParent n total past) = _
    rw [hcP, map_mul]
  · rw [← hcL]
  · change ZMod.castHom d.frequency_dvd _ (c.1 : ZMod (R ^ (k + 2))) = _
    rw [hL, map_intCast]
  · change ZMod.castHom d.frequency_dvd _ (c.2 : ZMod (R ^ (k + 2))) = _
    rw [hR, map_intCast]
  · exact (ha.2 i).1
  · exact (ha.2 i).2
  · change (D.frequencies i).left * D.leftCoefficient a.pivots i * a.rightProduct i -
        (D.frequencies i).right * D.rightCoefficient a.pivots i * a.leftProduct i =
          (D.frequencies i).root * (U i * a.pivots i)
    simpa only [mul_assoc] using ha.1 i

theorem compensatedAdaptiveData_actual_support (n R k : ℕ) [NeZero (R ^ (k + 2))]
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.compensatedValid D U) :
    singleArithmeticLeafSupport n (compensatedAdaptiveData n R k D U hs hsR) a.residue = 1 := by
  apply singleArithmeticLeafSupport_eq_one_of_actual_tests
  exact compensatedAdaptiveData_actual_test n R k D U hU hdepth hs hsR a ha

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryRealEvaluation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann.HistoryFormula
open scoped Classical BigOperators

@[simp] theorem realEval_prime {σ : Type*} (i : σ) (x : σ → ℝ) :
    (prime i).realEval x = x i := by
  simp only [realEval, cleared, ClearedHistoryValue.ofVariable, MvPolynomial.eval₂_X,
    Int.cast_one, div_one]

@[simp] theorem realEval_external {σ : Type*} (a : ℤ) (x : σ → ℝ) :
    (external a).realEval x = a := by
  simp only [realEval, cleared, ClearedHistoryValue.constant, MvPolynomial.eval₂_C,
    Int.coe_castRingHom, Int.cast_one, div_one]

@[simp] theorem realEval_product {σ : Type*} (l r : HistoryFormula σ) (x : σ → ℝ) :
    (product l r).realEval x = l.realEval x * r.realEval x := by
  simp only [realEval, cleared, ClearedHistoryValue.prod, Fintype.prod_bool,
    Bool.false_eq_true, ite_false, ite_true, MvPolynomial.eval₂_mul, Int.cast_mul]
  ring

@[simp] theorem realEval_solve {σ : Type*} (l r : HistoryFormula σ) (v w s : ℤ)
    (hs : s ≠ 0) (x : σ → ℝ) :
    (solve l r v w s hs).realEval x = (v * r.realEval x - w * l.realEval x) / s := by
  have hL : (l.cleared.denominator : ℝ) ≠ 0 := Int.cast_ne_zero.mpr l.cleared.denominator_ne_zero
  have hR : (r.cleared.denominator : ℝ) ≠ 0 := Int.cast_ne_zero.mpr r.cleared.denominator_ne_zero
  have hS : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs
  simp only [realEval, cleared, ClearedHistoryValue.pivot, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Int.coe_castRingHom, Int.cast_mul]
  field_simp

theorem realEval_bind {σ τ : Type*} (F : HistoryFormula σ) (f : σ → HistoryFormula τ)
    (x : τ → ℝ) : (F.bind f).realEval x = F.realEval (fun i => (f i).realEval x) := by
  induction F with
  | prime i => simp only [bind, realEval_prime]
  | external z => simp only [bind, realEval_external]
  | product l r hl hr => simp only [bind, realEval_product, hl, hr]
  | solve l r v w s hs hl hr => simp only [bind, realEval_solve, hl, hr]

theorem realEval_listProduct {σ : Type*} (fs : List (HistoryFormula σ)) (x : σ → ℝ) :
    (listProduct fs).realEval x = (fs.map (fun F => F.realEval x)).prod := by
  induction fs with
  | nil => simp [listProduct]
  | cons f fs ih => simp only [listProduct, realEval_product, List.map_cons, List.prod_cons, ih]

end Ostmann.HistoryFormula

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledRolePrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def scheduledRolePrior {I A : Type*} (role : I → CopyScheduleRole)
    (μ : I → A → ℝ) (n : ℕ)
    (i : {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i}) (a : A) : ℝ :=
  μ (copyScheduleOrigin n i.val) a

theorem scheduledRolePrior_nonneg {I A : Type*} (role : I → CopyScheduleRole)
    (μ : I → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (n : ℕ)
    (i : {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i}) (a : A) :
    0 ≤ scheduledRolePrior role μ n i a := hμ _ _

theorem scheduledRolePrior_mass {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (μ : I → A → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1) (n : ℕ) :
    (∑ x : ({i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → A),
      ∏ i, scheduledRolePrior role μ n i (x i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp only [scheduledRolePrior, hμ, Finset.prod_const_one]

theorem scheduledRolePrior_copied {I A : Type*} (role : I → CopyScheduleRole)
    (μ : I → A → ℝ) (n : ℕ)
    (i : (Bool × CopyScheduleH role n) ⊕ CopyScheduleY role n) (a : A) :
    scheduledRolePrior role μ (n + 1) (scheduledOutputVertex role n i) a =
      match i with
      | .inl (_, h) => μ (copyScheduleOrigin n h.val) a
      | .inr y => μ (copyScheduleOrigin n y.val) a := by
  rcases i with ⟨b, h⟩ | y <;> rfl


theorem scheduledRolePrior_copied_product {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (μ : I → A → ℝ) (n : ℕ)
    (u : CopyScheduleY role n → A) (l r : CopyScheduleH role n → A) :
    (∏ i, scheduledRolePrior role μ (n + 1) i (scheduledCopiedAssignment role n u l r i)) =
      (∏ y, μ (copyScheduleOrigin n y.val) (u y)) *
      (∏ h, μ (copyScheduleOrigin n h.val) (l h)) *
      (∏ h, μ (copyScheduleOrigin n h.val) (r h)) := by
  rw [scheduledCopiedAssignment_prior]
  simp only [scheduledRolePrior_copied]


theorem scheduledHarmonicPrior_mass {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (P : Finset ℕ) (Q : I → Finset ℕ)
    (hQP : ∀ i, Q i ⊆ P) (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0) (n : ℕ) :
    (∑ x : ({i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → P),
      ∏ i, scheduledRolePrior role (fun j => primeSubsetPrior P (Q j)) n i (x i)) = 1 :=
  scheduledRolePrior_mass role _ (fun i => primeSubsetPrior_mass P (Q i) (hQP i) (hQ i)) n

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFinalPermutation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def scheduledWordH {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (t : Fin n → Bool) (i : {i : I // role i = .word}) :
    CopyScheduleH role n :=
  ⟨copySchedulePath n t i.val, copyScheduleSurvives_path role i.val i.property n t,
    by rw [copyScheduleRole_path role i.val i.property n t]; rfl⟩

theorem scheduledWordH_injective {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :
    Function.Injective (fun x : (Fin n → Bool) × {i : I // role i = .word} =>
      scheduledWordH role n x.1 x.2) := by
  intro x y h
  have he : (x.1, x.2.val) = (y.1, y.2.val) :=
    copySchedulePath_injective n (congrArg Subtype.val h)
  exact Prod.ext (congrArg (fun z : (Fin n → Bool) × I => z.1) he)
    (Subtype.ext (congrArg (fun z : (Fin n → Bool) × I => z.2) he))

noncomputable def scheduledWordHEquiv {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :
    ((Fin n → Bool) × {i : I // role i = .word}) ≃
      {h : CopyScheduleH role n // copyScheduleRole role n h.val = .word} :=
  Equiv.ofBijective (fun x => ⟨scheduledWordH role n x.1 x.2,
    copyScheduleRole_path role x.2.val x.2.property n x.1⟩) (by
      constructor
      · intro x y h
        exact scheduledWordH_injective role n (congrArg Subtype.val h)
      · intro h
        obtain ⟨t, i, hi, he⟩ := surviving_word_is_path role n h.val.val h.val.property.1 h.property
        refine ⟨(t, ⟨i, hi⟩), ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        exact he.symm)

noncomputable def scheduledParityCoordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) :
    (ParityPathSum n × Fin m) ≃
      {h : CopyScheduleH role (n + 1) // copyScheduleRole role (n + 1) h.val = .word} :=
  ((parityPathSumEquiv n).prodCongr word).trans (scheduledWordHEquiv role (n + 1))


noncomputable def scheduledFinalPerm {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) : Equiv.Perm (CopyScheduleH role (n + 1)) :=
  ((scheduledParityCoordinates role n m word).permCongr (paritySlotPerm e)).subtypeCongr
    (Equiv.refl _)

theorem scheduledFinalPerm_word {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) (x : ParityPathSum n × Fin m) :
    scheduledFinalPerm role n m word e
      (scheduledWordH role (n + 1) (parityPathValue x.1) (word x.2)) =
    scheduledWordH role (n + 1) (parityPathValue (paritySlotPerm e x).1)
      (word (paritySlotPerm e x).2) := by
  have hx : (scheduledParityCoordinates role n m word x).val =
      scheduledWordH role (n + 1) (parityPathValue x.1) (word x.2) := rfl
  rw [← hx]
  unfold scheduledFinalPerm
  rw [Equiv.Perm.subtypeCongr.left_apply_subtype]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem scheduledFinalPerm_other {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) (h : CopyScheduleH role (n + 1))
    (hh : copyScheduleRole role (n + 1) h.val ≠ .word) :
    scheduledFinalPerm role n m word e h = h := by
  unfold scheduledFinalPerm
  simp only [Equiv.Perm.subtypeCongr.apply, dite_eq_right hh, Equiv.refl_apply]

theorem scheduledFinalPerm_injective {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) :
    Function.Injective (scheduledFinalPerm role n m word) := by
  intro e f hef
  apply paritySlotPerm_injective
  apply Equiv.ext
  intro x
  have hx := congrArg (fun g => g (scheduledWordH role (n + 1)
    (parityPathValue x.1) (word x.2))) hef
  rw [scheduledFinalPerm_word, scheduledFinalPerm_word] at hx
  have he : (parityPathValue (paritySlotPerm e x).1, word (paritySlotPerm e x).2) =
      (parityPathValue (paritySlotPerm f x).1, word (paritySlotPerm f x).2) :=
    scheduledWordH_injective role (n + 1) hx
  exact Prod.ext (parityPathValue_injective n (congrArg Prod.fst he))
    (word.injective (congrArg Prod.snd he))

theorem scheduledFinalPerm_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) (h : CopyScheduleH role (n + 1)) :
    copyScheduleOrigin (n + 1) (scheduledFinalPerm role n m word e h).val =
      copyScheduleOrigin (n + 1) h.val := by
  by_cases hw : copyScheduleRole role (n + 1) h.val = .word
  · obtain ⟨x, hx⟩ := (scheduledParityCoordinates role n m word).surjective ⟨h, hw⟩
    have he : scheduledWordH role (n + 1) (parityPathValue x.1) (word x.2) = h :=
      congrArg Subtype.val hx
    rw [← he, scheduledFinalPerm_word]
    simp only [scheduledWordH, copyScheduleOrigin_path, paritySlotPerm_preserves_position]
  · rw [scheduledFinalPerm_other role n m word e h hw]


theorem scheduledFinalPerm_product_prior {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (x : CopyScheduleH role (n + 1) → A) :
    (∏ h, μ (copyScheduleOrigin (n + 1) h.val)
      (x (scheduledFinalPerm role n m word e h))) =
    ∏ h, μ (copyScheduleOrigin (n + 1) h.val) (x h) := by
  calc
    _ = ∏ h, μ (copyScheduleOrigin (n + 1)
        (scheduledFinalPerm role n m word e h).val)
        (x (scheduledFinalPerm role n m word e h)) := by
      apply Finset.prod_congr rfl
      intro h _
      rw [scheduledFinalPerm_origin]
    _ = _ := Equiv.prod_comp (scheduledFinalPerm role n m word e)
      (fun h => μ (copyScheduleOrigin (n + 1) h.val) (x h))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledBulkMatchingCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def scheduledPathEnumeration (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Fintype.equivOfCardEq (by simp)

abbrev ScheduledNonbulkH {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :=
  {h : CopyScheduleH role n // copyScheduleRole role n h.val ≠ .word}

noncomputable def scheduledBulkCoordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) :
    (Fin (2 ^ n) × Fin m) ≃
      {h : CopyScheduleH role n // copyScheduleRole role n h.val = .word} :=
  ((scheduledPathEnumeration n).prodCongr word).trans (scheduledWordHEquiv role n)

noncomputable def scheduledSplitHCoordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) :
    (Fin (2 ^ n) × Fin m) ⊕ ScheduledNonbulkH role n ≃ CopyScheduleH role n :=
  ((scheduledBulkCoordinates role n m word).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun h : CopyScheduleH role n => copyScheduleRole role n h.val = .word))

noncomputable def scheduledBulkLabel {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (h : CopyScheduleH role n) : Bool :=
  decide (copyScheduleRole role n h.val = .word)

theorem scheduledBulkLabel_coordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (x : (Fin (2 ^ n) × Fin m) ⊕ ScheduledNonbulkH role n) :
    scheduledBulkLabel role n (scheduledSplitHCoordinates role n m word x) = sumSide x := by
  cases x with
  | inl b =>
    change decide (copyScheduleRole role n (scheduledBulkCoordinates role n m word b).val.val = .word) = true
    exact decide_eq_true (scheduledBulkCoordinates role n m word b).property
  | inr h =>
    change decide (copyScheduleRole role n h.val.val = .word) = false
    exact decide_eq_false h.property

noncomputable def scheduledSeparatedMatching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n)) :
    PartitionMatching (@sumSide (Fin (2 ^ n) × Fin m) (ScheduledNonbulkH role n))
      (@sumSide (Fin (2 ^ n) × Fin m) (ScheduledNonbulkH role n)) :=
  ⟨((scheduledSplitHCoordinates role n m word).trans e.val).trans
      (scheduledSplitHCoordinates role n m word).symm, by
    intro x
    have h := e.property (scheduledSplitHCoordinates role n m word x)
    change sumSide ((scheduledSplitHCoordinates role n m word).symm
      (e.val (scheduledSplitHCoordinates role n m word x))) = sumSide x
    rw [← scheduledBulkLabel_coordinates role n m word
      ((scheduledSplitHCoordinates role n m word).symm (e.val (scheduledSplitHCoordinates role n m word x))),
      Equiv.apply_symm_apply, h, scheduledBulkLabel_coordinates]
    ⟩

theorem scheduledSeparatedMatching_injective {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) :
    Function.Injective (scheduledSeparatedMatching role n m word) := by
  intro e f h
  apply Subtype.ext
  apply Equiv.ext
  intro a
  obtain ⟨x, rfl⟩ := (scheduledSplitHCoordinates role n m word).surjective a
  have he := congrArg (fun e => scheduledSplitHCoordinates role n m word (e.val x)) h
  simpa only [scheduledSeparatedMatching, Equiv.trans_apply, Equiv.apply_symm_apply] using he

def BadScheduledMatching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n)) : Prop :=
  BadBulkArrangement (separatedMatchingLeft (scheduledSeparatedMatching role n m word e))

theorem bad_scheduled_matching_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (hm : 0 < m) :
    (Fintype.card {e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n) //
      BadScheduledMatching role n m word e} : ℝ) ≤
      (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) * (m.factorial : ℝ) ^ (2 ^ n) *
        Real.exp ((m : ℝ) * (2 ^ n : ℕ) * (Real.log (2 ^ n : ℕ) + 1) / 4) *
          (Fintype.card (ScheduledNonbulkH role n)).factorial := by
  have hc := Fintype.card_le_of_injective
    (fun e : {e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n) //
      BadScheduledMatching role n m word e} =>
      (⟨scheduledSeparatedMatching role n m word e.val, e.property⟩ :
        {e : PartitionMatching (@sumSide (Fin (2 ^ n) × Fin m) (ScheduledNonbulkH role n))
          (@sumSide (Fin (2 ^ n) × Fin m) (ScheduledNonbulkH role n)) //
          BadBulkArrangement (separatedMatchingLeft e)}))
    (fun _ _ h => Subtype.ext (scheduledSeparatedMatching_injective role n m word (congrArg Subtype.val h)))
  exact (Nat.cast_le.mpr hc).trans
    (bad_separated_matching_bound (N := ScheduledNonbulkH role n) (Nat.one_le_pow n 2 (by decide)) hm)

noncomputable def scheduledBadMatchingSet {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) : Finset (Equiv.Perm (CopyScheduleH role n)) :=
  Finset.univ.image (fun e : {e : PartitionMatching (scheduledBulkLabel role n)
    (scheduledBulkLabel role n) // BadScheduledMatching role n m word e} => e.val.val)

theorem scheduledBadMatchingSet_card_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (hm : 0 < m) :
    ((scheduledBadMatchingSet role n m word).card : ℝ) ≤
      (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) * (m.factorial : ℝ) ^ (2 ^ n) *
        Real.exp ((m : ℝ) * (2 ^ n : ℕ) * (Real.log (2 ^ n : ℕ) + 1) / 4) *
          (Fintype.card (ScheduledNonbulkH role n)).factorial := by
  apply le_trans _ (bad_scheduled_matching_bound role n m word hm)
  exact_mod_cast Finset.card_image_le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SurvivingSlotCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem copyScheduleAtoms_succ_card {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) :
    Fintype.card (CopyScheduleAtoms role (n + 1)) =
      2 * Fintype.card (CopyScheduleH role n) + Fintype.card (CopyScheduleY role n) := by
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] using
    Fintype.card_congr (copyScheduleSurvivorEquiv role n)

theorem copyScheduleAtoms_partition_card {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) :
    Fintype.card (CopyScheduleAtoms role n) =
      Fintype.card (CurrentPivotConstituent role n) +
        (Fintype.card (CopyScheduleH role n) + Fintype.card (CopyScheduleY role n)) := by
  simpa only [Fintype.card_sum] using (Fintype.card_congr (scheduledPartitionEquiv role n)).symm

theorem copyScheduleAtoms_card_sharp {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) :
    Fintype.card (CopyScheduleAtoms role n) ≤ 2 ^ n * Fintype.card I := by
  induction n with
  | zero => simp only [copyScheduleAtoms_zero_card, pow_zero, one_mul, le_refl]
  | succ n ih =>
    have hp := copyScheduleAtoms_partition_card role n
    rw [copyScheduleAtoms_succ_card, pow_succ]
    calc
      _ ≤ 2 * (2 ^ n * Fintype.card I) := by omega
      _ = _ := by ring

theorem copyScheduleH_card_sharp {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) :
    Fintype.card (CopyScheduleH role n) ≤ 2 ^ n * Fintype.card I := by
  have h := copyScheduleAtoms_partition_card role n
  exact (show Fintype.card (CopyScheduleH role n) ≤
    Fintype.card (CopyScheduleAtoms role n) by omega).trans (copyScheduleAtoms_card_sharp role n)

theorem scheduledNonbulkH_card_sharp {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) :
    Fintype.card (ScheduledNonbulkH role n) ≤
      2 ^ n * Fintype.card {i : I // role i ≠ .word} := by
  have hsplit : 2 ^ n * m + Fintype.card (ScheduledNonbulkH role n) =
      Fintype.card (CopyScheduleH role n) := by
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (scheduledSplitHCoordinates role n m word)
  have hword : Fintype.card {i : I // role i = .word} = m := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr word).symm
  have hcard : Fintype.card I = m + Fintype.card {i : I // role i ≠ .word} := by
    have he := Fintype.card_subtype_compl (fun i : I => role i = .word)
    have hle := Fintype.card_subtype_le (fun i : I => role i = .word)
    rw [hword] at he hle
    have he' : Fintype.card {i : I // role i ≠ .word} = Fintype.card I - m := by
      simpa only [ne_eq] using he
    rw [he']
    omega
  have hb := copyScheduleH_card_sharp role n
  rw [hcard, Nat.mul_add] at hb
  omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ModularAdaptiveCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def SampledPivotHistory.modularValid {n Q : ℕ} (a : SampledPivotHistory n Q)
    (D : PivotDependencyScheme (2 ^ n - 1)) (R k : ℕ)
    (U : Fin (2 ^ n - 1) → ℤ) : Prop :=
  D.modularCompensatedEquations R k U a.leftProduct a.rightProduct a.pivots ∧
    ∀ j, IsCoprime (D.leftCoefficient a.pivots j) (D.frequencies j).root ∧
      IsCoprime (D.rightCoefficient a.pivots j) (D.frequencies j).root


noncomputable def modularAdaptiveCoefficients (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ) : ZMod (R ^ (k + 2)) × ZMod (R ^ (k + 2)) :=
  if hj : past.length < 2 ^ n - 1 then
    if h : ∃ a : SampledPivotHistory n (R ^ (k + 2)), a.modularValid D R k U ∧ a.matches total past then
      let a := Classical.choose h
      (D.leftCoefficient a.pivots ⟨past.length, hj⟩,
        D.rightCoefficient a.pivots ⟨past.length, hj⟩)
    else (0, 0)
  else (0, 0)

theorem modularAdaptiveCoefficients_witness (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hj : past.length < 2 ^ n - 1)
    (hex : ∃ a : SampledPivotHistory n (R ^ (k + 2)), a.modularValid D R k U ∧ a.matches total past) :
    ∃ a : SampledPivotHistory n (R ^ (k + 2)), a.modularValid D R k U ∧ a.matches total past ∧
      modularAdaptiveCoefficients n R k D U total past =
        ((D.leftCoefficient a.pivots ⟨past.length, hj⟩ : ZMod (R ^ (k + 2))),
          (D.rightCoefficient a.pivots ⟨past.length, hj⟩ : ZMod (R ^ (k + 2)))) := by
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
  simp only [modularAdaptiveCoefficients, dite_eq_left hj, dite_eq_left hex]


theorem modularAdaptiveCoefficients_reduce (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.modularValid D R k U)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hm : a.matches total past) (hj : past.length < 2 ^ n - 1) :
    let j : Fin (2 ^ n - 1) := ⟨past.length, hj⟩
    let hd : (D.frequencies j).root.natAbs ∣ R ^ (k + 2) :=
      (hsR j).trans (dvd_pow_self R (by omega))
    ZMod.castHom hd (ZMod (D.frequencies j).root.natAbs)
        (modularAdaptiveCoefficients n R k D U total past).1 =
        D.leftCoefficient a.pivots j ∧
      ZMod.castHom hd (ZMod (D.frequencies j).root.natAbs)
        (modularAdaptiveCoefficients n R k D U total past).2 =
        D.rightCoefficient a.pivots j := by
  dsimp only
  obtain ⟨b, hb, hbm, hcoeff⟩ := modularAdaptiveCoefficients_witness n R k D U total past hj
    ⟨a, ha, hm⟩
  have hprod (i : Fin (2 ^ n - 1)) (hi : i.val < past.length) :=
    b.prefix_products a total past hbm hm (Nat.le_of_lt hj) i hi
  have hL (i : Fin (2 ^ n - 1)) (hi : i.val < past.length) :
      b.leftProduct i ≡ a.leftProduct i [ZMOD (R : ℤ) ^ (k + 2)] := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp (hprod i hi).1
    simpa only [Nat.cast_pow] using h
  have hR (i : Fin (2 ^ n - 1)) (hi : i.val < past.length) :
      b.rightProduct i ≡ a.rightProduct i [ZMOD (R : ℤ) ^ (k + 2)] := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp (hprod i hi).2
    simpa only [Nat.cast_pow] using h
  have h := D.modular_compensated_coefficients_prefix_precision R k U hU ⟨past.length, hj⟩ hdepth hs hsR
    b.leftProduct b.rightProduct b.pivots a.leftProduct a.rightProduct a.pivots hb.1 ha.1 hL hR
  rw [hcoeff]
  simp only [map_intCast]
  exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mpr h.1,
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr h.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ModularAdaptiveSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def modularAdaptiveResidueSplit (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hj : past.length < 2 ^ n - 1) : ArithmeticResidueSplit (R ^ (k + 2)) where
  frequencies := D.frequencies ⟨past.length, hj⟩
  frequency_ne_zero := hs _
  frequency_dvd := (hsR _).trans (dvd_pow_self R (by omega))
  leftFactor := (modularAdaptiveCoefficients n R k D U total past).1
  rightFactor := (modularAdaptiveCoefficients n R k D U total past).2
  parentProduct := splitPrefixParent n total past

noncomputable def modularAdaptiveData (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ) :
    Option (ArithmeticSplitData (R ^ (k + 2))) :=
  if hj : past.length < 2 ^ n - 1 then
    (modularAdaptiveResidueSplit n R k D U hs hsR total past hj).toData
  else none

theorem modularAdaptiveData_frequencies (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hj : past.length < 2 ^ n - 1) (d : ArithmeticSplitData (R ^ (k + 2)))
    (hd : modularAdaptiveData n R k D U hs hsR total past = some d) :
    d.hasFrequencies (D.frequencies ⟨past.length, hj⟩) := by
  rw [modularAdaptiveData, dite_eq_left hj] at hd
  exact ArithmeticResidueSplit.toData_frequencies _ _ hd


theorem modularAdaptiveData_actual_test (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.modularValid D R k U)
    (j : ℕ) (hj : j < 2 ^ n - 1) :
    singleArithmeticSplitTest
      (modularAdaptiveData n R k D U hs hsR (treeLeafProduct n a.residue)
        ((actualSplitValues n a.residue).take j).reverse)
      ((actualSplitValues n a.residue).getD j 1) := by
  let total := treeLeafProduct n a.residue
  let past := ((actualSplitValues n a.residue).take j).reverse
  have hlen : past.length = j := by
    simp only [past, List.length_reverse, List.length_take, actualSplitValues_length,
      min_eq_left (Nat.le_of_lt hj)]
  have hj' : past.length < 2 ^ n - 1 := by omega
  let d := modularAdaptiveResidueSplit n R k D U hs hsR total past hj'
  change singleArithmeticSplitTest (modularAdaptiveData n R k D U hs hsR total past) _
  rw [modularAdaptiveData, dite_eq_left hj', singleArithmeticSplitTest_toData]
  change d.support _
  let i : Fin (2 ^ n - 1) := ⟨past.length, hj'⟩
  let c := (actualChildProducts n a.residue).getD j (1, 1)
  have hc := actualChildProducts_from_prefix n a.residue j hj
  have hcL : c.1 = (actualSplitValues n a.residue).getD j 1 := congrArg Prod.fst hc
  have hcP : splitPrefixParent n total past = c.1 * c.2 := by
    rw [show c = ((actualSplitValues n a.residue).getD j 1,
      splitPrefixParent n total past / (actualSplitValues n a.residue).getD j 1) from hc]
    dsimp only
    rw [mul_comm, div_mul_cancel]
  have hcoeff := modularAdaptiveCoefficients_reduce n R k D U hU hdepth hs hsR a ha
    total past (a.matches_actual j (Nat.le_of_lt hj)) hj'
  have hci := treeIntegerResidues_child (R ^ (k + 2)) n a.bulk a.residue a.compatible j
  have hL : (c.1 : ZMod (R ^ (k + 2))) = a.leftProduct i := by
    simpa only [c, SampledPivotHistory.leftProduct, i, hlen] using hci.1
  have hR : (c.2 : ZMod (R ^ (k + 2))) = a.rightProduct i := by
    simpa only [c, SampledPivotHistory.rightProduct, i, hlen] using hci.2
  let N := (D.frequencies i).left * D.leftCoefficient a.pivots i * a.rightProduct i -
    (D.frequencies i).right * D.rightCoefficient a.pivots i * a.leftProduct i
  have hd : (D.frequencies i).root ∣ N := by
    have hm := (ha.1 i).of_dvd
      ((Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (hsR i))).trans
        (dvd_pow_self (R : ℤ) (by have := hdepth i; omega)))
    exact hm.dvd_iff.mpr (dvd_mul_right _ _ |>.trans (dvd_mul_right _ _))
  apply d.support_of_reduced_integer_data _
    (D.leftCoefficient a.pivots i) (D.rightCoefficient a.pivots i)
    (a.leftProduct i) (a.rightProduct i) (N / (D.frequencies i).root)
    (ZMod.unitsMap d.frequency_dvd c.1) (ZMod.unitsMap d.frequency_dvd c.2)
  · exact hcoeff.1
  · exact hcoeff.2
  · change ZMod.unitsMap d.frequency_dvd (splitPrefixParent n total past) = _
    rw [hcP, map_mul]
  · rw [← hcL]
  · change ZMod.castHom d.frequency_dvd _ (c.1 : ZMod (R ^ (k + 2))) = _
    rw [hL, map_intCast]
  · change ZMod.castHom d.frequency_dvd _ (c.2 : ZMod (R ^ (k + 2))) = _
    rw [hR, map_intCast]
  · exact (ha.2 i).1
  · exact (ha.2 i).2
  · exact (Int.mul_ediv_cancel' hd).symm

theorem modularAdaptiveData_actual_support (n R k : ℕ) [NeZero (R ^ (k + 2))]
    (D : PivotDependencyScheme (2 ^ n - 1)) (U : Fin (2 ^ n - 1) → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.modularValid D R k U) :
    singleArithmeticLeafSupport n (modularAdaptiveData n R k D U hs hsR) a.residue = 1 := by
  apply singleArithmeticLeafSupport_eq_one_of_actual_tests
  exact modularAdaptiveData_actual_test n R k D U hU hdepth hs hsR a ha

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCopiedSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem retainedPairwise_parts {H Y : Type*} [Fintype H] [Fintype Y]
    (L : H → ℕ) (U : Y → ℕ)
    (h : Pairwise (fun i j => (Sum.elim L U i).Coprime (Sum.elim L U j))) :
    Pairwise (fun i j => (L i).Coprime (L j)) ∧
      Pairwise (fun i j => (U i).Coprime (U j)) ∧
      (∏ i, L i).Coprime (∏ j, U j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact h (show Sum.inl i ≠ Sum.inl j from fun he => hij (Sum.inl.inj he))
  · intro i j hij
    exact h (show Sum.inr i ≠ Sum.inr j from fun he => hij (Sum.inr.inj he))
  · apply Nat.coprime_fintype_prod_left_iff.mpr
    intro i
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro j
    exact h (show Sum.inl i ≠ Sum.inr j from by intro he; cases he)


theorem scheduledCopiedAssignment_pairwise_branch {I : Type*}
    (role : I → CopyScheduleRole) (n : ℕ)
    (L R : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    (h : Pairwise (fun i j =>
      (scheduledCopiedAssignment role n U L R i).Coprime
        (scheduledCopiedAssignment role n U L R j))) (b : Bool) :
    Pairwise (fun i j =>
      (Sum.elim (if b then L else R) U i).Coprime (Sum.elim (if b then L else R) U j)) := by
  let f : CopyScheduleH role n ⊕ CopyScheduleY role n → _ :=
    fun i => scheduledOutputVertex role n (match i with
      | .inl a => .inl (b, a)
      | .inr y => .inr y)
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg (copyScheduleSurvivorEquiv role n) hij
    dsimp only [f, scheduledOutputVertex] at he
    simp only [Equiv.apply_symm_apply] at he
    cases i with
    | inl a =>
      cases j with
      | inl a' => exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl.inj he))
      | inr y => cases he
    | inr y =>
      cases j with
      | inl a => cases he
      | inr y' => exact congrArg Sum.inr (Sum.inr.inj he)
  have he (i) : scheduledCopiedAssignment role n U L R (f i) =
      Sum.elim (if b then L else R) U i := by
    cases i with
    | inl a => cases b <;> simp only [f, Bool.false_eq_true, ite_false, ite_true,
        scheduledCopiedAssignment_left, scheduledCopiedAssignment_right, Sum.elim_inl]
    | inr y => exact scheduledCopiedAssignment_outside role n U L R y
  intro i j hij
  rw [← he i, ← he j]
  exact h (hf.ne hij)


theorem scheduledCopiedAssignment_support {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ)
    (L R : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (M B K V : ℕ) (v w s : ℤ) (hMpos : 0 < M) (hs : s ≠ 0)
    (hrel : v * (∏ h, R h) - w * (∏ h, L h) = s * M)
    (hv : v.natAbs ≤ B) (hw : w.natAbs ≤ B)
    (hLbound : (∏ h, L h) ≤ K) (hRbound : (∏ h, R h) ≤ K)
    (hscale : 2 * B * K ≤ V * M)
    (hL : Pairwise (fun i j => (Sum.elim L U i).Coprime (Sum.elim L U j)))
    (hR : Pairwise (fun i j => (Sum.elim R U i).Coprime (Sum.elim R U j)))
    (hML : M.Coprime ((∏ h, L h) * ∏ y, U y))
    (hMR : M.Coprime ((∏ h, R h) * ∏ y, U y))
    (hlargeL : ∀ h, V < L h) (hlargeR : ∀ h, V < R h) (hlargeU : ∀ y, V < U y) :
    let q := scheduledCopiedAssignment role n U L R
    s.natAbs ≤ V ∧ Pairwise (fun i j => (q i).Coprime (q j)) ∧
      (∀ i, M.Coprime (q i)) ∧ (∀ i, (q i).Coprime s.natAbs) := by
  obtain ⟨hLL, hUU, hLU⟩ := retainedPairwise_parts L U hL
  obtain ⟨hRR, _, hRU⟩ := retainedPairwise_parts R U hR
  obtain ⟨hsV, hpair, hM, hunit⟩ := transfer_copied_support_of_ranges L R U M B K V v w s
    hMpos hs hrel hv hw hLbound hRbound hscale hLL hRR hUU hLU hRU
    (Nat.coprime_mul_iff_right.mp hML).1 (Nat.coprime_mul_iff_right.mp hMR).1
    (Nat.coprime_mul_iff_right.mp hML).2 hlargeL hlargeR hlargeU
  have he (i) : scheduledCopiedAssignment role n U L R i =
      transferredLabels L R U (copyScheduleSurvivorEquiv role n i) := by
    unfold scheduledCopiedAssignment
    generalize copyScheduleSurvivorEquiv role n i = j
    rcases j with ⟨b, h⟩ | y
    · cases b <;> rfl
    · rfl
  refine ⟨hsV, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [he]
    exact hpair ((copyScheduleSurvivorEquiv role n).injective.ne hij)
  · intro i
    rw [he]
    exact hM _
  · intro i
    rw [he]
    have hc := (ZMod.coe_int_isUnit_iff_isCoprime s _).mp (hunit (copyScheduleSurvivorEquiv role n i))
    have hg := Int.isCoprime_iff_gcd_eq_one.mp hc
    change Nat.gcd (transferredLabels L R U (copyScheduleSurvivorEquiv role n i)) s.natAbs = 1 at hg
    exact hg

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CopiedAmplitudeFubini.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem copiedFrequency_sum {D : Type*} [Fintype D] (S : Finset ℤ)
    (F : ℤ → D → D → ℂ) :
    (∑ a : S × (D × D), F a.1 a.2.1 a.2.2) = ∑ s ∈ S, ∑ d, ∑ e, F s d e := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort S (fun s => ∑ d, ∑ e, F s d e)

theorem copied_prior_sum_reorder {H D : Type*} [Fintype H] [Fintype D]
    (S : Finset ℤ) (w : H → ℂ) (F : ℤ → H → D → H → D → ℂ) :
    (∑ l, w l * ∑ r, w r * ∑ s ∈ S, ∑ d, ∑ e, F s l d r e) =
      ∑ s ∈ S, ∑ l, ∑ d, ∑ r, ∑ e, w l * (w r * F s l d r e) := by
  symm
  calc
    _ = ∑ l, ∑ s ∈ S, ∑ d, ∑ r, ∑ e, w l * (w r * F s l d r e) := Finset.sum_comm
    _ = ∑ l, ∑ r, ∑ s ∈ S, ∑ d, ∑ e, w l * (w r * F s l d r e) := by
      apply Finset.sum_congr rfl
      intro l _
      calc
        _ = ∑ s ∈ S, ∑ r, ∑ d, ∑ e, w l * (w r * F s l d r e) := by
          apply Finset.sum_congr rfl
          intro s _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

end Ostmann

end OAI

end

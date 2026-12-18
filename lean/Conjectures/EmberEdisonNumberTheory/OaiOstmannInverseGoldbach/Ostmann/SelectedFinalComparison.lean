import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IntervalArithmeticStep
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.VariableTransferIteration
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedBulkCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandSizeFiniteInequality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RangedComplexityBudget
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledArithmeticIteration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def scheduledConstituentAmplitude {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (lo hi : I → ℕ) (V pivotBound : ℕ → ℕ)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (center : ∀ p : ℕ, ZMod p) (j : ℕ) : ℂ :=
  constituentPrimeGuardedAmplitude role size χ κ pivot j P hP Q V pivotBound
    (atomIntervalRanges role lo hi) leaf (scheduledFrequencyHistory V j) center

noncomputable def scheduledConstituentDiagonal {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (lo hi : I → ℕ) (V pivotBound : ℕ → ℕ)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (center : ∀ p : ℕ, ZMod p)
    (p : I) (j : ℕ) : ℝ :=
  ∑ u, (∏ y, primeSubsetPrior P (Q (copyScheduleOrigin j y.val)) (u y)) *
    ∑ M ∈ Finset.Icc (lo p) (hi p),
      (constituentPivotDiagonal role size χ κ pivot j P hP Q V pivotBound
        (atomIntervalRanges role lo hi) leaf (scheduledFrequencyHistory V j) center u M).re


theorem scheduled_constituent_interval_step {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (hpivot : ∀ k, role (pivot k).1 = .pivot k)
    (j : ℕ) (p : I) (hp : role p = .pivot j) (hu : ∀ i, role i = .pivot j → i = p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hκ : ∀ i q, q ∈ P → ‖κ i q‖ ≤ 1)
    (hQP : ∀ i, Q i ⊆ P) (hQ : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹) ≠ 0)
    (lo hi : I → ℕ) (cellLo cellHi : (Σ i, Fin (size i)) → ℕ)
    (hcell : ∀ i q, q ∈ Q i → cellLo i ≤ q ∧ q ≤ cellHi i)
    (V pivotBound : ℕ → ℕ) (hV : Monotone V)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (center : ∀ p : ℕ, ZMod p)
    (hpLo : 0 < lo p) (hpHi : hi p ≤ pivotBound j)
    (hcellLo : lo p ≤ ∏ t : Fin (size p), cellLo ⟨p, t⟩)
    (hcellHi : (∏ t : Fin (size p), cellHi ⟨p, t⟩) ≤ hi p)
    (hzero : ∀ x, fullAtomTransferWeight role V pivotBound
      (atomIntervalRanges role lo hi) leaf 0 x (0 : ℤ) = 0)
    (hgap : 2 * pivotBound j * V j <
      ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) j, cellLo (copyScheduleOrigin j h.val))
    (hscale : 2 * V j *
      (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) j, cellHi (copyScheduleOrigin j h.val))
        ≤ V (j + 1) * lo p)
    (hlarge : ∀ q ∈ P, V (j + 1) < q)
    (loss : ℝ) (hcost : (((size p).factorial : ℝ) *
      ∏ i : Fin (size p), (∑ q ∈ Q ⟨p, i⟩, (q : ℝ)⁻¹)⁻¹) ≤ Real.exp loss) :
    Real.exp (-loss) * ‖scheduledConstituentAmplitude role size χ κ pivot P hP Q lo hi
      V pivotBound leaf center j‖ ^ 2 ≤
      scheduledConstituentDiagonal role size χ κ pivot P hP Q lo hi V pivotBound leaf center p j +
        ‖scheduledConstituentAmplitude role size χ κ pivot P hP Q lo hi V pivotBound leaf center (j + 1)‖ := by
  apply constituentPrimeGuardedAmplitude_interval_step role size χ κ pivot hpivot j p hp hu P hP Q
    hκ hQP hQ lo hi cellLo cellHi hcell V pivotBound leaf (scheduledFrequencyHistory V j)
    center _ (V (j + 1)) hpLo hpHi hcellLo hcellHi
  · exact scheduledFrequencyHistory_root_bound V j
  · exact hzero
  · intro d s hs q hq
    exact (scheduledFrequencyHistory_all_bound V hV j d s hs).trans_lt
      ((hV (Nat.le_succ j)).trans_lt (hlarge q hq))
  · exact le_rfl
  · exact hgap
  · exact hscale
  · exact hlarge
  · exact hcost


theorem scheduled_constituent_iteration {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (hpivot : ∀ j, role (pivot j).1 = .pivot j)
    (k : ℕ) (p : ℕ → I)
    (hp : ∀ j < k, role (p j) = .pivot j)
    (hu : ∀ j < k, ∀ i, role i = .pivot j → i = p j)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hκ : ∀ i q, q ∈ P → ‖κ i q‖ ≤ 1)
    (hQP : ∀ i, Q i ⊆ P) (hQ : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹) ≠ 0)
    (lo hi : I → ℕ) (cellLo cellHi : (Σ i, Fin (size i)) → ℕ)
    (hcell : ∀ i q, q ∈ Q i → cellLo i ≤ q ∧ q ≤ cellHi i)
    (V pivotBound : ℕ → ℕ) (hV : Monotone V)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (center : ∀ p : ℕ, ZMod p)
    (hpLo : ∀ j < k, 0 < lo (p j))
    (hpHi : ∀ j < k, hi (p j) ≤ pivotBound j)
    (hcellLo : ∀ j < k, lo (p j) ≤ ∏ t : Fin (size (p j)), cellLo ⟨p j, t⟩)
    (hcellHi : ∀ j < k, (∏ t : Fin (size (p j)), cellHi ⟨p j, t⟩) ≤ hi (p j))
    (hzero : ∀ x, fullAtomTransferWeight role V pivotBound
      (atomIntervalRanges role lo hi) leaf 0 x (0 : ℤ) = 0)
    (hgap : ∀ j < k, 2 * pivotBound j * V j <
      ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) j, cellLo (copyScheduleOrigin j h.val))
    (hscale : ∀ j < k, 2 * V j *
      (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) j, cellHi (copyScheduleOrigin j h.val))
        ≤ V (j + 1) * lo (p j))
    (hlarge : ∀ q ∈ P, V k < q)
    (loss : ℕ → ℝ) (hloss : ∀ j < k, 0 ≤ loss j)
    (hcost : ∀ j < k, (((size (p j)).factorial : ℝ) *
      ∏ i : Fin (size (p j)), (∑ q ∈ Q ⟨p j, i⟩, (q : ℝ)⁻¹)⁻¹) ≤ Real.exp (loss j))
    (B₀ m : ℝ) (hm : 0 ≤ m)
    (hbudget : ∑ j ∈ Finset.range k, (loss j + Real.log 2) ≤ m)
    (hinit : Real.exp (-B₀ * m) ≤
      ‖scheduledConstituentAmplitude role size χ κ pivot P hP Q lo hi V pivotBound leaf center 0‖)
    (hdiag : ∀ j < k, scheduledConstituentDiagonal role size χ κ pivot P hP Q lo hi
      V pivotBound leaf center (p j) j ≤
        Real.exp (-(2 * (B₀ + 1) + 3) * (2 : ℝ) ^ j * m)) :
    Real.exp (-(B₀ + 1) * (2 : ℝ) ^ k * m) ≤
      ‖scheduledConstituentAmplitude role size χ κ pivot P hP Q lo hi V pivotBound leaf center k‖ := by
  apply variable_transfer_iteration k
    (scheduledConstituentAmplitude role size χ κ pivot P hP Q lo hi V pivotBound leaf center)
    (fun j => scheduledConstituentDiagonal role size χ κ pivot P hP Q lo hi
      V pivotBound leaf center (p j) j) loss B₀ m hm hloss hbudget hinit hdiag
    (fun j hj => ?_) k le_rfl
  exact scheduled_constituent_interval_step role size χ κ pivot hpivot j (p j) (hp j hj)
    (hu j hj) P hP Q hκ hQP hQ lo hi cellLo cellHi hcell V pivotBound hV leaf center
    (hpLo j hj) (hpHi j hj) (hcellLo j hj) (hcellHi j hj) hzero (hgap j hj) (hscale j hj)
    (fun q hq => (hV (by omega : j + 1 ≤ k)).trans_lt (hlarge q hq)) (loss j) (hcost j hj)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinitePivotSchedule.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem scheduledRegularRow_pivot_finite {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (i : I) (k : ℕ) (hi : role i = .pivot k)
    (n : ℕ) (hn : n ≤ k) (hpivot : ∀ j ≤ n, role (pivot j) = .pivot j) :
    ScheduledRegularRow role initialCompleteGraph pivot n (copySchedulePositive n i) 1 := by
  induction n with
  | zero =>
    intro j _ hji
    exact initialCompleteGraph_of_ne hji.symm
  | succ n ih =>
    have hnk : n < k := by omega
    have hpn := hpivot n (Nat.le_succ n)
    have hc : (copyScheduleRole role n (copySchedulePositive n i)).copiedAt n = true := by
      rw [copyScheduleRole_positive role i k hi]
      simpa [CopyScheduleRole.copiedAt] using hnk
    have hp := copyScheduleSurvives_positive role (pivot n) n hpn n le_rfl
    have hne : copySchedulePositive n (pivot n) ≠ copySchedulePositive n i := by
      intro he
      have h := congrArg (copyScheduleRole role n) he
      rw [copyScheduleRole_positive role (pivot n) n hpn, copyScheduleRole_positive role i k hi] at h
      have : n = k := CopyScheduleRole.pivot.inj h
      omega
    exact scheduledRegularRow_copy role initialCompleteGraph pivot n _ _
      (ih (by omega) (fun j hj => hpivot j (hj.trans (Nat.le_succ n)))) hc hp hne true

theorem copyScheduleUnary_pivot_finite {I : Type*} (role : I → CopyScheduleRole)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (κ : I → ℕ → ℂ)
    (pivot : ℕ → I) (i : I) (k : ℕ) (hi : role i = .pivot k) (p : ℕ) [Fact p.Prime]
    (n : ℕ) (hn : n ≤ k) (hpivot : ∀ j ≤ n, role (pivot j) = .pivot j)
    (t : FrequencyTree ℤ n)
    (hfreq : ∀ s ∈ allFrequencyList n t, (s : ZMod p) ≠ 0) :
    copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t
        (copySchedulePositive n i) p =
      regularUnary (χ i p) (κ i p) 1 ((frequencyRoot n t : ℤ) : ZMod p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpn := hpivot n (Nat.le_succ n)
    have hpast : ∀ j ≤ n, role (pivot j) = .pivot j :=
      fun j hj => hpivot j (hj.trans (Nat.le_succ n))
    have hfreqL : ∀ s ∈ allFrequencyList n t.2.1, (s : ZMod p) ≠ 0 := by
      intro s hs
      exact hfreq s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))
    have hg : copyScheduleGraph initialCompleteGraph pivot n (copySchedulePositive n i)
        (copySchedulePositive n (pivot n)) = 1 := by
      apply scheduledRegularRow_pivot_finite role pivot i k hi n (by omega) hpast
      · exact copyScheduleSurvives_positive role (pivot n) n hpn n le_rfl
      · intro he
        have hr := congrArg (copyScheduleRole role n) he
        rw [copyScheduleRole_positive role (pivot n) n hpn,
          copyScheduleRole_positive role i k hi] at hr
        have := CopyScheduleRole.pivot.inj hr
        omega
    change copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t.2.1
        (copySchedulePositive n i) p *
      χ (copyScheduleOrigin n (copySchedulePositive n i)) p
        (((frequencyRoot n t.2.1 : ℤ) : ZMod p) * (t.1 : ZMod p)⁻¹) ^
        copyScheduleGraph initialCompleteGraph pivot n (copySchedulePositive n i)
          (copySchedulePositive n (pivot n)) = _
    rw [ih (by omega) hpast t.2.1 hfreqL, copyScheduleOrigin_positive, hg]
    simpa only [regularCopiedMultiplier, ite_true, transferCopySign, one_mul,
      div_eq_mul_inv, frequencyRoot] using
      regularUnary_left (χ i p) (κ i p) 1
        ((frequencyRoot n t.2.1 : ℤ) : ZMod p) (t.1 : ZMod p)
        (hfreqL _ (frequencyRoot_mem_allFrequencyList n t.2.1))

theorem scheduledRetainedGraph_pivot_column_finite {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (hpivot : role (pivot n) = .pivot n)
    (p : I) (hp : role p = .pivot n) (i : CopyScheduleH role n ⊕ CopyScheduleY role n) :
    scheduledRetainedGraph role initialCompleteGraph pivot n (some i) none =
      copyScheduleGraph initialCompleteGraph pivot n
        (Sum.elim Subtype.val Subtype.val i) (copySchedulePositive n p) := by
  cases i with
  | inl i =>
    apply copyScheduleGraph_pivot_common_column role pivot n (pivot n) p hpivot hp n le_rfl i.val i.property.1
    intro he
    have hc := i.property.2
    rw [he] at hc
    simp [CopyScheduleRole.copiedAt] at hc
  | inr i =>
    apply copyScheduleGraph_pivot_common_column role pivot n (pivot n) p hpivot hp n le_rfl i.val i.property.1
    intro he
    have hc := i.property.2.2
    rw [he] at hc
    simp [CopyScheduleRole.erasedAt] at hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteScheduledPhase.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical

theorem scheduledInputPhase_factor_finite {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (hpivot : ∀ k ≤ n, role (pivot k) = .pivot k) (e : Fin r ≃ CurrentPivotConstituent role n) (t : FrequencyTree ℤ n)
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
    rw [copyScheduleUnary_pivot_finite role χ κ pivot (e i).val n (e i).property
      (P i) n le_rfl hpivot t (hfreq i)]
    simp only [regularUnary, E, enumeratedPartitionEquiv_pivot, copyScheduleOrigin_positive, p, Sum.elim_inl]
    rfl
  have hrow (i : Fin r) (j) (hji : j ≠ .inl i) : g (.inl i) j = 1 := by
    apply scheduledRegularRow_pivot_finite role pivot (e i).val n (e i).property n le_rfl hpivot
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
    exact (scheduledRetainedGraph_pivot_column_finite role pivot n (hpivot n le_rfl) (e k).val (e k).property i).symm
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


theorem sampledScheduledPhase_factor_finite {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (hpivot : ∀ k ≤ n, role (pivot k) = .pivot k) (e : Fin r ≃ CurrentPivotConstituent role n) (t : FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : Fin r → P) (hx : Function.Injective x)
    (L : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [∀ h, Fact (L h).Prime] [∀ y, Fact (U y).Prime]
    (center : ∀ p : ℕ, ZMod p)
    (hLU : Pairwise (fun i j => (Sum.elim L U i).Coprime (Sum.elim L U j)))
    (hM : (∏ i, (x i : ℕ)).Coprime ((∏ h, L h) * ∏ y, U y))
    (hfreq : ∀ i, ∀ s ∈ allFrequencyList n t, (s : ZMod (x i : ℕ)) ≠ 0) :
    sampledScheduledPhase role χ κ pivot n r e t P hP x L U center =
      primeTupleResidueRow P hP (fun i => χ (e i).val)
        (fun i p => κ (e i).val p) center (∏ y, U y) (fun _ => 1) x
        (primeTuplePivotKey P hP x (∏ h, L h) (frequencyRoot n t)) *
      retainedPrimePhase L U center (fun h => χ (copyScheduleOrigin n h.val))
        (fun y => χ (copyScheduleOrigin n y.val)) (scheduledRetainedGraph role initialCompleteGraph pivot n)
        (fun h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t h.val (L h))
        (fun y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t y.val (U y))
        (∏ i, (x i : ℕ)) (frequencyRoot n t) := by
  let : ∀ i, Fact (x i : ℕ).Prime := fun i => ⟨hP _ (x i).property⟩
  let := scheduledInputPrimeFact role n r e (fun i => (x i : ℕ)) L U
  have hcp : Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) := by
    intro i j hij
    apply (hP _ (x i).property).coprime_iff_not_dvd.mpr
    intro hd
    have he : (x i : ℕ) = (x j : ℕ) :=
      ((Nat.dvd_prime (hP _ (x j).property)).mp hd).resolve_left (hP _ (x i).property).ne_one
    exact hij (hx (Subtype.ext he))
  have h := scheduledInputPhase_factor_finite role χ κ pivot n r hpivot e t
    (fun i => (x i : ℕ)) L U center (pivot_retained_pairwise _ L U hcp hLU hM) hfreq
  simpa only [sampledScheduledPhase, primeTupleResidueRow, primeTuplePivotKey] using h

set_option maxHeartbeats 2000000 in
theorem scheduledCurrentAmplitude_eq_grouped_finite {I A Z : Type*}
    [Fintype I] [Fintype A] [Fintype Z]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (hpivot : ∀ k ≤ n, role (pivot k) = .pivot k) (e : Fin r ≃ CurrentPivotConstituent role n) (hist : A → FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : Fin r → Finset ℕ) (S : Finset (Fin r → P))
    (hS : ∀ x ∈ S, Function.Injective x)
    (L : A → CopyScheduleH role n → ℕ) (U : Z → CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ z y, Fact (U z y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : Z → ℕ → A → ℂ) (μ : Z → ℝ)
    (hsupport : ∀ z x, x ∈ S → ∀ a, W z (∏ i, (x i : ℕ)) a ≠ 0 →
      Pairwise (fun i j => (Sum.elim (L a) (U z) i).Coprime (Sum.elim (L a) (U z) j)) ∧
      (∏ i, (x i : ℕ)).Coprime ((∏ h, L a h) * ∏ y, U z y) ∧
      ∀ i, ∀ s ∈ allFrequencyList n (hist a), (s : ZMod (x i : ℕ)) ≠ 0) :
    scheduledCurrentAmplitude role χ κ pivot n r e hist P hP Q S L U center W μ =
    groupedDirectedAmplitude P hP Q S (fun i => χ (e i).val)
      (fun i p => κ (e i).val p) (fun _ => 1) L U center
      (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
      (scheduledRetainedGraph role initialCompleteGraph pivot n)
      (fun _z a h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n (hist a) h.val (L a h))
      (fun z a y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        n (hist a) y.val (U z y)) (fun a => frequencyRoot n (hist a)) W μ := by
  unfold scheduledCurrentAmplitude groupedDirectedAmplitude
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases hW : W z (∏ i, (x i : ℕ)) a = 0
  · simp only [hW, retainedWeightedCoefficient, zero_mul, mul_zero]
  obtain ⟨hc, hM, hf⟩ := hsupport z x hx a hW
  rw [sampledScheduledPhase_factor_finite role χ κ pivot n r hpivot e (hist a) P hP x
    (hS x hx) (L a) (U z) center hc hM hf]
  unfold retainedWeightedCoefficient
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailGoodPrimeCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def tailCellExceptionalPrimes (A B : Set ℕ) (N lo hi Q : ℕ) : Finset ℕ :=
  collisionExceptionalPrimes (Nat.primesLE Q) (tailSupport A N)
    (fun p => Finset.range p \ tailSupport A N p)
    (fun p => residueMass (summandTail A lo hi)
      (fun _ => 1 / ((summandTail A lo hi).card : ℝ)) p)
    (fun p => fiberMass (summandTail B lo hi)
      (fun _ => 1 / ((summandTail B lo hi).card : ℝ)) (negativeResidue p))

theorem EventuallyPrimeSumset.tail_good_prime_cells_at
    (P0 : PublishedProgressionInput) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ a : ℝ, 0 < a ∧ ∃ H : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∀ target : ℝ, H ≤ target →
      target + 64 * tailDefectBudget a C L + 2 ≤ Real.log (tailCollisionCutoff L : ℝ) →
      ∃ j : ℕ, target ≤ j ∧ (j : ℝ) ≤ target + 64 * tailDefectBudget a C L + 1 ∧
        1 / (4 * ((j : ℝ) + 1)) ≤
          ∑ p ∈ primeLogCellSet 1 0 j ((j : ℝ) + 1) \
            tailCellExceptionalPrimes A B N (summandTailCutoff L) hi (tailCollisionCutoff L),
            (p : ℝ)⁻¹ ∧
        (∀ p ∈ primeLogCellSet 1 0 j ((j : ℝ) + 1) \
            tailCellExceptionalPrimes A B N (summandTailCutoff L) hi (tailCollisionCutoff L),
          (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
            ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3) := by
  obtain ⟨a, ha, hlarge⟩ := exists_large_summand_tails hsize hA hB h
  obtain ⟨H, hchoose⟩ := P0.collision_cell_near
  refine ⟨a, ha, H, ?_⟩
  filter_upwards [hlarge, eventual_tailCollisionCutoff N] with L hlarge hcut
  intro hi hhi
  obtain ⟨hsa, hsb, _, _, _⟩ := hlarge hi hhi
  let Q := tailCollisionCutoff L
  let P := Nat.primesLE Q
  let S := tailSupport A N
  let T := fun p => Finset.range p \ tailSupport A N p
  let μ := fun p => residueMass (summandTail A (summandTailCutoff L) hi)
    (fun _ => 1 / ((summandTail A (summandTailCutoff L) hi).card : ℝ)) p
  let ν := fun p => fiberMass (summandTail B (summandTailCutoff L) hi)
    (fun _ => 1 / ((summandTail B (summandTailCutoff L) hi).card : ℝ)) (negativeResidue p)
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hS : ∀ p ∈ P, (S p).Nonempty := fun p hp =>
    tailSupport_nonempty hA N p (hprime p hp).pos
  have hT : ∀ p ∈ P, (T p).Nonempty := fun p hp =>
    tailSupport_complement_nonempty hB (hprime p hp).pos (hN p (hprime p hp))
  have hcard : ∀ p ∈ P, (S p).card + (T p).card = p :=
    fun p _ => tailSupport_card_add_complement A N p
  have hbudget : (∑ p ∈ P, Real.log (p : ℝ) *
      collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ tailDefectBudget a C L := by
    apply uniform_tail_collision_bound hA hB N (summandTailCutoff L) hi a L C
      ha hcut.1 hcut.2.1 hhi hcut.2.2
      (fun p hp => hN p (Nat.prime_of_mem_primesLE hp))
    · simpa only [positiveSummandTail_card] using hsa
    · simpa only [negativeSummandTail_card] using hsb
    · exact hM
  have hE : 0 ≤ tailDefectBudget a C L := le_trans
    (Finset.sum_nonneg fun p hp => mul_nonneg (Real.log_natCast_nonneg p)
      (collisionDefect_nonneg _ _ _ _ (hS p hp) (hT p hp) (hcard p hp).le)) hbudget
  intro target htarget hupper
  have hQ1 := (tailCollisionCutoff_bounds L hcut.1 hcut.2.1).1
  apply hchoose P S T μ ν (tailDefectBudget a C L) target hE htarget
    hprime hS hT hcard hbudget
  intro j hjlo hjhi p hp
  obtain ⟨hpprime, _, hplog⟩ := mem_primeLogCellSet_iff.mp hp
  have hlog : Real.log (p : ℝ) ≤ Real.log (Q : ℝ) := by
    change Real.log (p : ℝ) ≤ Real.log (tailCollisionCutoff L : ℝ)
    linarith [hplog.2]
  have hpQ : (p : ℝ) ≤ Q :=
    (Real.log_le_log_iff (by exact_mod_cast hpprime.pos)
      (by exact_mod_cast hQ1)).mp hlog
  exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpQ, hpprime⟩

theorem EventuallyPrimeSumset.tail_good_prime_cells
    (P0 : PublishedProgressionInput) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ N : ℕ, ∃ a : ℝ, 0 < a ∧ ∃ H : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∀ target : ℝ, H ≤ target →
      target + 64 * tailDefectBudget a C L + 2 ≤ Real.log (tailCollisionCutoff L : ℝ) →
      ∃ j : ℕ, target ≤ j ∧ (j : ℝ) ≤ target + 64 * tailDefectBudget a C L + 1 ∧
        1 / (4 * ((j : ℝ) + 1)) ≤
          ∑ p ∈ primeLogCellSet 1 0 j ((j : ℝ) + 1) \
            tailCellExceptionalPrimes A B N (summandTailCutoff L) hi (tailCollisionCutoff L),
            (p : ℝ)⁻¹ ∧
        (∀ p ∈ primeLogCellSet 1 0 j ((j : ℝ) + 1) \
            tailCellExceptionalPrimes A B N (summandTailCutoff L) hi (tailCollisionCutoff L),
          (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
            ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3) := by
  obtain ⟨N, hN⟩ := h.disjoint_tail_residues
  obtain ⟨a, ha, hrest⟩ := h.tail_good_prime_cells_at P0 hsize hA hB N hN C hM
  exact ⟨N, a, ha, hrest⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailCellWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem eventual_tail_cell_window (a C H : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ X target : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ X → X ≤ Real.exp L →
      Real.exp ((1 / 100 : ℝ) * L) ≤ target →
      target ≤ Real.exp ((11 / 1000 : ℝ) * L) →
      H ≤ target ∧
      target + 64 * tailDefectBudget a C X + 2 ≤ Real.log (tailCollisionCutoff X : ℝ) ∧
      target + 64 * tailDefectBudget a C X + 1 ≤ Real.exp (L / 2) := by
  let D := 256 * C + 256 * Real.log 2 + 128 * Real.log 4 / a + Real.log 2 + 2
  let K := 1290 + |D|
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg D]
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (eventual_tailCollisionCutoff 0)
  have ht (b : ℝ) (hb : 0 < b) : Tendsto (fun L : ℝ => Real.exp (b * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)
  filter_upwards [arithmetic_exponent_absorption (11 / 1000) (4 / 100) 0 K (1 / 2) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    arithmetic_exponent_absorption (11 / 1000) (1 / 2) 0 K 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    (ht (4 / 100) (by norm_num)).eventually (eventually_ge_atTop X₀),
    (ht (1 / 100) (by norm_num)).eventually (eventually_ge_atTop H),
    eventually_ge_atTop (1 : ℝ)] with L hgap hlarge hX0 hH hL
  intro X target hXlo hXhi htlo hthi
  have hcut := hX₀ X (hX0.trans hXlo)
  have hlogX : Real.log X ≤ L := by
    have h := Real.log_le_log (by linarith [hcut.1] : 0 < X) hXhi
    rwa [Real.log_exp] at h
  have htail := (tailCollisionCutoff_bounds X hcut.1 hcut.2.1).2.2
  have hlinear : 1285 * L + D ≤ K * L := by
    have hD := le_abs_self D
    have hDL := mul_le_mul_of_nonneg_left hL (abs_nonneg D)
    dsimp [K]
    nlinarith only [hD, hDL, hL]
  have hprod : Real.exp ((11 / 1000 : ℝ) * L) ≤
      K * L * Real.exp ((11 / 1000 : ℝ) * L) := by
    have hKL : 1 ≤ K * L := hL.trans (le_mul_of_one_le_left (by linarith) hK)
    exact le_mul_of_one_le_left (Real.exp_nonneg _) hKL
  have hbound : target + 64 * tailDefectBudget a C X + 2 +
      5 * Real.log X + Real.log 2 ≤ K * L + K * L * Real.exp ((11 / 1000 : ℝ) * L) := by
    calc
      _ = target + 1285 * Real.log X + D := by dsimp [tailDefectBudget, D]; ring
      _ ≤ Real.exp ((11 / 1000 : ℝ) * L) + 1285 * L + D := by linarith
      _ ≤ _ := by linarith only [hlinear, hprod]
  simp only [pow_one, zero_mul, Real.exp_zero] at hgap hlarge
  refine ⟨hH.trans htlo, ?_, ?_⟩
  · nlinarith only [hbound, hgap, htail, hXlo]
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hcut.1
    have hexp : Real.exp ((1 / 2 : ℝ) * L) = Real.exp (L / 2) := by congr 1; ring
    rw [hexp] at hlarge
    nlinarith only [hbound, hlarge, hlog2, hlogX0]

theorem eventual_selected_cell_upper (a C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ X target : ℝ, 0 < X → X ≤ Real.exp L →
      target ≤ Real.exp ((105 / 10000 : ℝ) * L) →
      target + 64 * tailDefectBudget a C X + 2 ≤ Real.exp ((11 / 1000 : ℝ) * L) := by
  let D := 256 * C + 256 * Real.log 2 + 128 * Real.log 4 / a + 2
  let K := 1282 + |D|
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg D]
  filter_upwards [arithmetic_exponent_absorption (105 / 10000) (11 / 1000) 0 K 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hrate hL
  intro X target hX hXhi htarget
  have hlogX : Real.log X ≤ L := by
    have h := Real.log_le_log hX hXhi
    rwa [Real.log_exp] at h
  have hlinear : 1280 * L + D ≤ K * L := by
    have hD := le_abs_self D
    have hDL := mul_le_mul_of_nonneg_left hL (abs_nonneg D)
    dsimp [K]
    nlinarith only [hD, hDL, hL]
  have hprod : Real.exp ((105 / 10000 : ℝ) * L) ≤
      K * L * Real.exp ((105 / 10000 : ℝ) * L) :=
    le_mul_of_one_le_left (Real.exp_nonneg _)
      (hL.trans (le_mul_of_one_le_left (by linarith) hK))
  have hbound : target + 64 * tailDefectBudget a C X + 2 ≤
      K * L + K * L * Real.exp ((105 / 10000 : ℝ) * L) := by
    calc
      _ = target + 1280 * Real.log X + D := by dsimp [D, tailDefectBudget]; ring
      _ ≤ Real.exp ((105 / 10000 : ℝ) * L) + 1280 * L + D := by linarith
      _ ≤ _ := by linarith only [hlinear, hprod]
  simp only [pow_one, one_mul, zero_mul, Real.exp_zero] at hrate
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedTailCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.selected_tail_cells_at
    (P0 : PublishedProgressionInput) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ X : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ X → X ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp X →
      ∀ target : ℝ, Real.exp ((1 / 100 : ℝ) * L) ≤ target →
        target ≤ Real.exp ((105 / 10000 : ℝ) * L) →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∃ j : ℕ, target ≤ j ∧ (j : ℝ) ≤ target + 64 * tailDefectBudget a C X + 1 ∧
        (j : ℝ) + 1 ≤ Real.exp ((11 / 1000 : ℝ) * L) ∧
        let Q := (primeLogCellSet 1 0 j ((j : ℝ) + 1) \
          tailCellExceptionalPrimes A B N (summandTailCutoff X) hi (tailCollisionCutoff X)) \ D
        Real.exp (-(2 * L)) ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) ∧
        0 < (∑ p ∈ Q, (p : ℝ)⁻¹) ∧
        (∑ p ∈ Q, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * L) ∧
        (∀ p ∈ Q, p.Prime ∧ Real.exp (j : ℝ) < p ∧
          (p : ℝ) ≤ Real.exp ((j : ℝ) + 1) ∧
          (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
          ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3) := by
  obtain ⟨a, ha, H, hcells⟩ := h.tail_good_prime_cells_at P0 hsize hA hB N hN C hM
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hcells
  have ht : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  refine ⟨a, ha, ?_⟩
  filter_upwards [eventual_tail_cell_window a C H, eventual_selected_cell_upper a C,
    selected_cell_after_finite_deletion,
    ht.eventually (eventually_ge_atTop X₀), eventually_ge_atTop (0 : ℝ)] with L hwindow hrange hmass hlarge hL
  intro X hXlo hXhi hi hhi target htlo hthi D hD
  have hthi' : target ≤ Real.exp ((11 / 1000 : ℝ) * L) := hthi.trans
    (Real.exp_le_exp.mpr (by nlinarith only [hL]))
  obtain ⟨hH, hcut, hsmall⟩ := hwindow X target hXlo hXhi htlo hthi'
  obtain ⟨j, hjlo, hjhi, hjmass, hjbalanced⟩ :=
    hX₀ X (hlarge.trans hXlo) hi hhi target hH hcut
  have hjrange : (j : ℝ) + 1 ≤ Real.exp ((11 / 1000 : ℝ) * L) := by
    have hx : 0 < X := (Real.exp_pos _).trans_le hXlo
    have hr := hrange X target hx hXhi hthi
    linarith
  let S := primeLogCellSet 1 0 j ((j : ℝ) + 1) \
    tailCellExceptionalPrimes A B N (summandTailCutoff X) hi (tailCollisionCutoff X)
  have hjlower : Real.exp ((39 / 10000 : ℝ) * L) ≤ j := by
    apply le_trans _ (htlo.trans hjlo)
    apply Real.exp_le_exp.mpr
    nlinarith only [hL]
  have hjupper : (j : ℝ) ≤ Real.exp (L / 2) := hjhi.trans hsmall
  have hS : S ⊆ primeLogCellSet 1 0 j ((j : ℝ) + 1) := Finset.sdiff_subset
  obtain ⟨hm, hmpos, hnorm⟩ := hmass j S D hjlower hjupper hS hjmass hD
  refine ⟨j, hjlo, hjhi, hjrange, hm, hmpos, hnorm, ?_⟩
  intro p hp
  have hpS := (Finset.mem_sdiff.mp hp).1
  have hpCell := hS hpS
  obtain ⟨hpp, _, hplo, hphi⟩ := mem_primeLogCellSet_iff.mp hpCell
  refine ⟨hpp, ?_, ?_, hjbalanced p hpS⟩
  · exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hpp.pos)).mp hplo
  · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpp.pos)).mp hphi

theorem EventuallyPrimeSumset.selected_tail_cells
    (P0 : PublishedProgressionInput) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ N : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      ∀ X : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ X → X ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp X →
      ∀ target : ℝ, Real.exp ((1 / 100 : ℝ) * L) ≤ target →
        target ≤ Real.exp ((105 / 10000 : ℝ) * L) →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∃ j : ℕ, target ≤ j ∧ (j : ℝ) ≤ target + 64 * tailDefectBudget a C X + 1 ∧
        (j : ℝ) + 1 ≤ Real.exp ((11 / 1000 : ℝ) * L) ∧
        let Q := (primeLogCellSet 1 0 j ((j : ℝ) + 1) \
          tailCellExceptionalPrimes A B N (summandTailCutoff X) hi (tailCollisionCutoff X)) \ D
        Real.exp (-(2 * L)) ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) ∧
        0 < (∑ p ∈ Q, (p : ℝ)⁻¹) ∧
        (∑ p ∈ Q, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * L) ∧
        (∀ p ∈ Q, p.Prime ∧ Real.exp (j : ℝ) < p ∧
          (p : ℝ) ≤ Real.exp ((j : ℝ) + 1) ∧
          (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
          ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3) := by
  obtain ⟨N, hN⟩ := h.disjoint_tail_residues
  obtain ⟨a, ha, hrest⟩ := h.selected_tail_cells_at P0 hsize hA hB N hN C hM
  exact ⟨N, a, ha, hrest⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedCompensationCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def selectedTailCellPrimes (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (primeLogCellSet 1 0 j ((j : ℝ) + 1) \
    tailCellExceptionalPrimes A B N (summandTailCutoff X) hi (tailCollisionCutoff X)) \ D

def SelectedSmallTailCell (A B : Set ℕ) (N : ℕ) (a C L X : ℝ)
    (hi : ℕ) (D : Finset ℕ) (target : ℝ) (j : ℕ) : Prop :=
  target ≤ j ∧ (j : ℝ) ≤ target + 64 * tailDefectBudget a C X + 1 ∧
    (j : ℝ) + 1 ≤ Real.exp ((11 / 1000 : ℝ) * L) ∧
    let Q := selectedTailCellPrimes A B N X hi D j
    Real.exp (-(2 * L)) ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) ∧
    0 < (∑ p ∈ Q, (p : ℝ)⁻¹) ∧
    (∑ p ∈ Q, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * L) ∧
    (∀ p ∈ Q, p.Prime ∧ Real.exp (j : ℝ) < p ∧
      (p : ℝ) ≤ Real.exp ((j : ℝ) + 1) ∧
      (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
      ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3)

theorem EventuallyPrimeSumset.selected_compensation_cells_at
    (P0 : PublishedProgressionInput) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ a : ℝ, 0 < a ∧ ∀ (k : ℕ), 0 < k →
      ∀ BD Bz : ℝ, 0 ≤ BD → 0 ≤ Bz →
      ∀ᶠ L : ℝ in atTop, ∀ X : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ X → X ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp X →
      ∀ J cb : ℝ, 16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J →
      J ≤ 32 * Real.exp ((1 / 100 : ℝ) * L) → 0 ≤ cb → cb ≤ J / 4 →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∃ (top : ℕ) (centers : List ℕ),
        SelectedSmallTailCell A B N a C L X hi D ((J - cb) / 6) top ∧
        List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j)
          centers (movingCompensationTargets J (movingCompensationGaps k BD Bz L)) := by
  obtain ⟨a, ha, hcells⟩ := h.selected_tail_cells_at P0 hsize hA hB N hN C hM
  refine ⟨a, ha, ?_⟩
  intro k hk BD Bz hBD hBz
  filter_upwards [hcells, eventual_protected_cell_target_range,
    eventual_prescribed_compensation_range k hk BD Bz hBD hBz]
    with L hcells htop hcomp
  intro X hXlo hXhi hi hhi J cb hJlo hJhi hcb0 hcb D hD
  have hchoose (target : ℝ) (hlo : Real.exp ((1 / 100 : ℝ) * L) ≤ target)
      (hupper : target ≤ Real.exp ((105 / 10000 : ℝ) * L)) :
      ∃ j, SelectedSmallTailCell A B N a C L X hi D target j :=
    hcells X hXlo hXhi hi hhi target hlo hupper D hD
  obtain ⟨htlo, hthi⟩ := htop J cb hJlo hJhi hcb0 hcb
  obtain ⟨top, htop⟩ := hchoose ((J - cb) / 6) htlo hthi
  have hex : ∀ w ∈ movingCompensationTargets J (movingCompensationGaps k BD Bz L),
      ∃ j, SelectedSmallTailCell A B N a C L X hi D (w / 4) j := by
    intro w hw
    obtain ⟨hlo, hupper⟩ := hcomp J hJlo hJhi w hw
    exact hchoose (w / 4) hlo hupper
  have hlist (ws : List ℝ)
      (hw : ∀ w ∈ ws, ∃ j, SelectedSmallTailCell A B N a C L X hi D (w / 4) j) :
      ∃ cs : List ℕ, List.Forall₂
        (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs ws := by
    induction ws with
    | nil => exact ⟨[], .nil⟩
    | cons w ws ih =>
      obtain ⟨j, hj⟩ := hw w (by simp)
      obtain ⟨cs, hcs⟩ := ih (fun x hx => hw x (by simp [hx]))
      exact ⟨j :: cs, .cons hj hcs⟩
  obtain ⟨centers, hcenters⟩ := hlist _ hex
  exact ⟨top, centers, htop, hcenters⟩

theorem EventuallyPrimeSumset.selected_compensation_cells
    (P0 : PublishedProgressionInput) (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ N : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ (k : ℕ), 0 < k →
      ∀ BD Bz : ℝ, 0 ≤ BD → 0 ≤ Bz →
      ∀ᶠ L : ℝ in atTop, ∀ X : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ X → X ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp X →
      ∀ J cb : ℝ, 16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J →
      J ≤ 32 * Real.exp ((1 / 100 : ℝ) * L) → 0 ≤ cb → cb ≤ J / 4 →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∃ (top : ℕ) (centers : List ℕ),
        SelectedSmallTailCell A B N a C L X hi D ((J - cb) / 6) top ∧
        List.Forall₂ (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j)
          centers (movingCompensationTargets J (movingCompensationGaps k BD Bz L)) := by
  obtain ⟨N, hN⟩ := h.disjoint_tail_residues
  obtain ⟨a, ha, hrest⟩ := h.selected_compensation_cells_at P0 hsize hA hB N hN C hM
  exact ⟨N, a, ha, hrest⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedCellGap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def tailCellLinearRate (a C : ℝ) : ℝ :=
  20 + |4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a|

theorem tailCellLinearRate_nonneg (a C : ℝ) : 0 ≤ tailCellLinearRate a C := by
  unfold tailCellLinearRate
  positivity

theorem tailDefectBudget_linear (a C L X : ℝ) (hL : 1 ≤ L)
    (hX : 0 < X) (hXupper : X ≤ Real.exp L) :
    tailDefectBudget a C X ≤ tailCellLinearRate a C * L := by
  have hlog : Real.log X ≤ L := by
    have h := Real.log_le_log hX hXupper
    rwa [Real.log_exp] at h
  have hc := le_abs_self (4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a)
  have hcl := mul_le_mul_of_nonneg_left hL
    (abs_nonneg (4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a))
  unfold tailDefectBudget tailCellLinearRate
  nlinarith only [hlog, hc, hcl]

theorem SelectedSmallTailCell.compensation_upper
    {A B : Set ℕ} {N hi j : ℕ} {a C L X w : ℝ} {D : Finset ℕ}
    (h : SelectedSmallTailCell A B N a C L X hi D (w / 4) j) :
    4 * ((j : ℝ) + 1) ≤ w + 256 * tailDefectBudget a C X + 8 := by
  have hh := h.2.1
  linarith

theorem selected_centers_lower {A B : Set ℕ} {N hi : ℕ}
    {a C L X : ℝ} {D : Finset ℕ} {centers : List ℕ} {targets : List ℝ}
    (h : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) centers targets) :
    List.Forall₂ (fun c w => w ≤ 4 * c) (centers.map (fun (j : ℕ) => (j : ℝ))) targets := by
  induction h with
  | nil => exact .nil
  | cons h hrest ih =>
    apply List.Forall₂.cons _ ih
    have hh := h.1
    dsimp only
    linarith

theorem selected_cell_diagonal_gap
    {A B : Set ℕ} {N hi top pivot : ℕ} {a C L X J cb w cg BD Bz : ℝ}
    {D : Finset ℕ} {centers : List ℕ} {targets : List ℝ} (k n : ℕ)
    (hL : 1 ≤ L) (hX : 0 < X) (hXupper : X ≤ Real.exp L)
    (hk : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (7 + 4 * centers.length : ℕ) ≤ L)
    (hcg : cg ≤ (91 / 100 : ℝ) * L)
    (htop : SelectedSmallTailCell A B N a C L X hi D ((J - cb) / 6) top)
    (hpivot : SelectedSmallTailCell A B N a C L X hi D (w / 4) pivot)
    (hcenters : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L X hi D (t / 4) j) centers targets)
    (hbalance : (2 ^ n : ℕ) * w = (2 ^ n : ℕ) * (J + targets.sum) -
      spectatorStepGap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ) (spectatorBulkCount k L)) :
    let small := movingSmallCellCenters (List.replicate 6 (top : ℝ))
      (centers.map (fun (j : ℕ) => (j : ℝ)))
    2 * cg + 1 + ((2 ^ n : ℕ) * 4) * ((pivot : ℝ) + 1) -
        ((∑ i, movingCellLower n small i) + (2 ^ n : ℕ) * (cb - 1)) ≤
      -spectatorStepGap (BD - 1) Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ)
        (spectatorBulkCount k L) := by
  intro small
  rw [movingCellLower_sum]
  have hr : (0 : ℝ) ≤ (2 ^ n : ℕ) := Nat.cast_nonneg _
  have htopSum : J ≤ (List.replicate 6 (top : ℝ)).sum + cb := by
    have hh := htop.1
    simp only [List.sum_replicate, nsmul_eq_mul]
    norm_num
    linarith
  have hlow := movingSmallCellCenters_lower_of_le J cb (List.replicate 6 (top : ℝ))
    (centers.map (fun (j : ℕ) => (j : ℝ))) targets htopSum (selected_centers_lower hcenters)
  simp only [List.length_replicate, List.length_map] at hlow
  apply moving_cell_diagonal_gap BD Bz ((k : ℝ) ^ 4) (2 ^ n : ℕ)
    (spectatorBulkCount k L) J targets.sum w ((pivot : ℝ) + 1) cb
    ((2 ^ n : ℕ) * (small.map (fun c => c - 1)).sum) cg
    (256 * tailDefectBudget a C X + 8) (7 + 4 * centers.length : ℕ)
    hr hbalance (by simpa only [add_assoc] using hpivot.compensation_upper)
  · have hlow' := mul_le_mul_of_nonneg_left hlow hr
    dsimp only [small]
    push_cast at hlow' ⊢
    nlinarith only [hlow']
  · apply moving_linear_cell_error_budget k n (256 * tailCellLinearRate a C + 9) L cg
      (256 * tailDefectBudget a C X + 8) (7 + 4 * centers.length : ℕ)
      (by linarith [tailCellLinearRate_nonneg a C]) (by linarith) hL hcg
    have hE := tailDefectBudget_linear a C L X hL hX hXupper
    nlinarith only [hE, hcount, hL]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialTotal.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators

theorem selected_compensation_centers_sum_bounds
    {A B : Set ℕ} {N hi : ℕ} {a C L Y : ℝ} {D : Finset ℕ}
    {centers : List ℕ} {targets : List ℝ}
    (h : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers targets) :
    targets.sum ≤ 4 * (centers.map (fun j : ℕ => (j : ℝ))).sum ∧
      4 * (centers.map (fun j : ℕ => (j : ℝ))).sum ≤
        targets.sum + 4 * centers.length * (64 * tailDefectBudget a C Y + 1) := by
  induction h with
  | nil => simp
  | @cons j w js ws hj hrest ih =>
    have hlo := hj.1
    have hhi := hj.2.1
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith only [hlo, hhi, ih.1, ih.2]

theorem selected_initial_total_error
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G cb cd Δ₀ BD Bz : ℝ}
    {D : Finset ℕ} {centers : List ℕ} (k : ℕ)
    (htop : SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd
        (Δ₀ + ∑ i : Fin k, spectatorStepGap BD Bz ((k : ℝ) ^ 4)
          ((2 : ℝ) ^ (i : ℕ)) (spectatorBulkCount k L)) - 2 * cb) / 6) top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y hi D (w / 4) j) centers
      (movingCompensationTargets
        (movingProtectedTarget k Y G cd
          (Δ₀ + ∑ i : Fin k, spectatorStepGap BD Bz ((k : ℝ) ^ 4)
            ((2 : ℝ) ^ (i : ℕ)) (spectatorBulkCount k L)))
        (movingCompensationGaps k BD Bz L))) :
    |2 * (G + cb + cd + 3 * top +
        2 * (centers.map (fun j : ℕ => (j : ℝ))).sum) - (Y + Δ₀)| ≤
      (6 + 4 * k) * (64 * tailDefectBudget a C Y + 1) := by
  let J := movingProtectedTarget k Y G cd
    (Δ₀ + ∑ i : Fin k, spectatorStepGap BD Bz ((k : ℝ) ^ 4)
      ((2 : ℝ) ^ (i : ℕ)) (spectatorBulkCount k L))
  have htotal := moving_protected_and_compensation_total k BD Bz L Y G cd Δ₀
  change 2 * G + 2 * cd + J +
    (movingCompensationTargets J (movingCompensationGaps k BD Bz L)).sum = Y + Δ₀ at htotal
  have hlen : centers.length = k := by
    have hh := hcenters.length_eq
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using hh
  have hsum := selected_compensation_centers_sum_bounds hcenters
  rw [hlen] at hsum
  have hlo := htop.1
  have hhi := htop.2.1
  change (J - 2 * cb) / 6 ≤ (top : ℝ) at hlo
  change (top : ℝ) ≤ (J - 2 * cb) / 6 + 64 * tailDefectBudget a C Y + 1 at hhi
  change (movingCompensationTargets J (movingCompensationGaps k BD Bz L)).sum ≤ _ ∧ _ at hsum
  have hnonneg : 0 ≤ 2 * (G + cb + cd + 3 * top +
      2 * (centers.map (fun j : ℕ => (j : ℝ))).sum) - (Y + Δ₀) := by
    linarith only [hlo, hsum.1, htotal]
  rw [abs_of_nonneg hnonneg]
  nlinarith only [hhi, hsum.2, htotal]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialSmallCellList.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

def initialSmallCellList (top : ℕ) (centers : List ℕ) : List ℕ :=
  List.replicate 3 top ++ centers.flatMap (fun j => [j, j])

theorem initialSmallCellList_length (top : ℕ) (centers : List ℕ) :
    (initialSmallCellList top centers).length = 3 + 2 * centers.length := by
  unfold initialSmallCellList
  induction centers with
  | nil => simp
  | cons j js ih => simp_all; omega

theorem initialSmallCellList_sum (top : ℕ) (centers : List ℕ) :
    ((initialSmallCellList top centers).map (fun j : ℕ => (j : ℝ))).sum =
      3 * (top : ℝ) + 2 * (centers.map (fun j : ℕ => (j : ℝ))).sum := by
  unfold initialSmallCellList
  induction centers with
  | nil => simp; ring
  | cons j js ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    linarith only [ih]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentGuardCost.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

theorem constituent_guard_cost_le_exp (n J U B : ℕ) (s S a b m : ℝ)
    (hs : 0 ≤ s) (hsS : s ≤ S) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hJ : (J : ℝ) ≤ a * (1 + m)) (hU : (U : ℝ) ≤ a * (1 + m) ^ 2)
    (hB : (B : ℝ) ≤ b * (1 + m)) :
    s ^ (2 ^ n) * s ^ (2 ^ n) * ((J : ℝ) * (B : ℝ) ^ (n + 1) + U) ≤
      Real.exp ((2 * (2 ^ n : ℕ) * S + a * (b ^ (n + 1) + 1)) * (1 + m) ^ (n + 2)) := by
  let t := 1 + m
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := by linarith
  have hS : 0 ≤ S := hs.trans hsS
  have htp : 1 ≤ t ^ (n + 2) := one_le_pow₀ ht
  have hpow : (B : ℝ) ^ (n + 1) ≤ b ^ (n + 1) * t ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg B) hB _
  have hpoly : (J : ℝ) * (B : ℝ) ^ (n + 1) + U ≤
      a * (b ^ (n + 1) + 1) * t ^ (n + 2) := by
    have hmul := mul_le_mul hJ hpow (by positivity) (by positivity : 0 ≤ a * t)
    have hU' := hU.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (show 2 ≤ n + 2 by omega)) ha)
    have hid : a * t * (b ^ (n + 1) * t ^ (n + 1)) =
        a * b ^ (n + 1) * t ^ (n + 2) := by rw [pow_succ t (n + 1)]; ring
    rw [hid] at hmul
    linarith
  have hse : s ≤ Real.exp S := hsS.trans (by linarith [Real.add_one_le_exp S])
  have hsp := pow_le_pow_left₀ hs hse (2 ^ n)
  rw [← Real.exp_nat_mul] at hsp
  have hss : s ^ (2 ^ n) * s ^ (2 ^ n) ≤
      Real.exp ((2 * (2 ^ n : ℕ) * S) * t ^ (n + 2)) := by
    calc
      _ ≤ Real.exp ((2 ^ n : ℕ) * S) * Real.exp ((2 ^ n : ℕ) * S) :=
        mul_le_mul hsp hsp (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (2 * (2 ^ n : ℕ) * S) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right (by positivity) htp)
  have hpE : (J : ℝ) * (B : ℝ) ^ (n + 1) + U ≤
      Real.exp (a * (b ^ (n + 1) + 1) * t ^ (n + 2)) :=
    hpoly.trans (by linarith [Real.add_one_le_exp (a * (b ^ (n + 1) + 1) * t ^ (n + 2))])
  calc
    _ ≤ Real.exp ((2 * (2 ^ n : ℕ) * S) * t ^ (n + 2)) *
        Real.exp (a * (b ^ (n + 1) + 1) * t ^ (n + 2)) :=
      mul_le_mul hss hpE (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedFinalPermutation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def selectedParityH {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    (ParityPathSum n × Fin m) ↪ CopyScheduleH role (n + 1) where
  toFun x := scheduledWordH role (n + 1) (parityPathValue x.1) ⟨bulk x.2, hbulk x.2⟩
  inj' := by
    intro x y h
    have he := @copySchedulePath_injective I (n + 1)
      (parityPathValue x.1, bulk x.2) (parityPathValue y.1, bulk y.2)
      (congrArg Subtype.val h)
    exact Prod.ext (parityPathValue_injective n (congrArg Prod.fst he))
      (bulk.injective (congrArg Prod.snd he))

noncomputable def selectedParityCoordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    (ParityPathSum n × Fin m) ≃
      {h : CopyScheduleH role (n + 1) // h ∈ Set.range (selectedParityH role n m bulk hbulk)} :=
  Equiv.ofInjective _ (selectedParityH role n m bulk hbulk).injective

noncomputable def selectedFinalPerm {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) : Equiv.Perm (CopyScheduleH role (n + 1)) :=
  ((selectedParityCoordinates role n m bulk hbulk).permCongr (paritySlotPerm e)).subtypeCongr
    (Equiv.refl _)

theorem selectedFinalPerm_bulk {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) (x : ParityPathSum n × Fin m) :
    selectedFinalPerm role n m bulk hbulk e (selectedParityH role n m bulk hbulk x) =
      selectedParityH role n m bulk hbulk (paritySlotPerm e x) := by
  have hx : (selectedParityCoordinates role n m bulk hbulk x).val =
      selectedParityH role n m bulk hbulk x := rfl
  rw [← hx]
  unfold selectedFinalPerm
  rw [Equiv.Perm.subtypeCongr.left_apply_subtype]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem selectedFinalPerm_other {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) (h : CopyScheduleH role (n + 1))
    (hh : h ∉ Set.range (selectedParityH role n m bulk hbulk)) :
    selectedFinalPerm role n m bulk hbulk e h = h := by
  unfold selectedFinalPerm
  simp only [Equiv.Perm.subtypeCongr.apply, dite_eq_right hh, Equiv.refl_apply]

@[simp] theorem selectedParityH_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (x : ParityPathSum n × Fin m) :
    copyScheduleOrigin (n + 1) (selectedParityH role n m bulk hbulk x).val = bulk x.2 :=
  copyScheduleOrigin_path (n + 1) _ _

theorem selectedFinalPerm_fixed_of_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) (h : CopyScheduleH role (n + 1))
    (hh : copyScheduleOrigin (n + 1) h.val ∉ Set.range bulk) :
    selectedFinalPerm role n m bulk hbulk e h = h := by
  apply selectedFinalPerm_other
  rintro ⟨x, hx⟩
  apply hh
  refine ⟨x.2, ?_⟩
  have ho := congrArg (fun h : CopyScheduleH role (n + 1) => copyScheduleOrigin (n + 1) h.val) hx
  simpa only [selectedParityH_origin] using ho

theorem selectedFinalPerm_injective {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    Function.Injective (selectedFinalPerm role n m bulk hbulk) := by
  intro e f hef
  apply paritySlotPerm_injective
  apply Equiv.ext
  intro x
  apply (selectedParityH role n m bulk hbulk).injective
  have hx := congrArg (fun g => g (selectedParityH role n m bulk hbulk x)) hef
  simpa only [selectedFinalPerm_bulk] using hx

theorem selectedFinalPerm_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) (h : CopyScheduleH role (n + 1)) :
    copyScheduleOrigin (n + 1) (selectedFinalPerm role n m bulk hbulk e h).val =
      copyScheduleOrigin (n + 1) h.val := by
  by_cases hh : h ∈ Set.range (selectedParityH role n m bulk hbulk)
  · obtain ⟨x, rfl⟩ := hh
    rw [selectedFinalPerm_bulk]
    change copyScheduleOrigin (n + 1) (copySchedulePath (n + 1)
      (parityPathValue (paritySlotPerm e x).1) (bulk (paritySlotPerm e x).2)) =
      copyScheduleOrigin (n + 1) (copySchedulePath (n + 1) (parityPathValue x.1) (bulk x.2))
    simp only [copyScheduleOrigin_path, paritySlotPerm_preserves_position]
  · rw [selectedFinalPerm_other role n m bulk hbulk e h hh]

theorem selectedFinalPerm_product_prior {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (x : CopyScheduleH role (n + 1) → A) :
    (∏ h, μ (copyScheduleOrigin (n + 1) h.val)
      (x (selectedFinalPerm role n m bulk hbulk e h))) =
    ∏ h, μ (copyScheduleOrigin (n + 1) h.val) (x h) := by
  calc
    _ = ∏ h, μ (copyScheduleOrigin (n + 1)
        (selectedFinalPerm role n m bulk hbulk e h).val)
        (x (selectedFinalPerm role n m bulk hbulk e h)) := by
      apply Finset.prod_congr rfl
      intro h _
      rw [selectedFinalPerm_origin]
    _ = _ := Equiv.prod_comp (selectedFinalPerm role n m bulk hbulk e)
      (fun h => μ (copyScheduleOrigin (n + 1) h.val) (x h))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedFullFinalPermutation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def selectedFullFinalPerm {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) : Equiv.Perm (CopyScheduleAtoms role (n + 1)) :=
  ((scheduleHSurvivorEquiv role (n + 1)).permCongr
    (selectedFinalPerm role n m bulk hbulk e)).subtypeCongr (Equiv.refl _)

theorem selectedFullFinalPerm_active {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) (h : CopyScheduleH role (n + 1)) :
    selectedFullFinalPerm role n m bulk hbulk e ⟨h.val, h.property.1⟩ =
      ⟨(selectedFinalPerm role n m bulk hbulk e h).val,
        (selectedFinalPerm role n m bulk hbulk e h).property.1⟩ := by
  have hh := Equiv.Perm.subtypeCongr.left_apply_subtype
    ((scheduleHSurvivorEquiv role (n + 1)).permCongr
      (selectedFinalPerm role n m bulk hbulk e)) (Equiv.refl _)
    (scheduleHSurvivorEquiv role (n + 1) h)
  exact hh

theorem selectedFullFinalPerm_inactive {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) (q : CopyScheduleAtoms role (n + 1))
    (hq : (copyScheduleRole role (n + 1) q.val).copiedAt (n + 1) ≠ true) :
    selectedFullFinalPerm role n m bulk hbulk e q = q := by
  unfold selectedFullFinalPerm
  simp only [Equiv.Perm.subtypeCongr.apply, dite_eq_right hq, Equiv.refl_apply]

theorem selectedFullFinalPerm_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) (q : CopyScheduleAtoms role (n + 1)) :
    copyScheduleOrigin (n + 1) (selectedFullFinalPerm role n m bulk hbulk e q).val =
      copyScheduleOrigin (n + 1) q.val := by
  by_cases hq : (copyScheduleRole role (n + 1) q.val).copiedAt (n + 1) = true
  · have he := selectedFullFinalPerm_active role n m bulk hbulk e ⟨q.val, q.property, hq⟩
    rw [he]
    exact selectedFinalPerm_origin role n m bulk hbulk e _
  · rw [selectedFullFinalPerm_inactive role n m bulk hbulk e q hq]

theorem selectedFullFinalPerm_product_prior {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (x : CopyScheduleAtoms role (n + 1) → A) :
    (∏ i, μ (copyScheduleOrigin (n + 1) i.val)
      (x (selectedFullFinalPerm role n m bulk hbulk e i))) =
    ∏ i, μ (copyScheduleOrigin (n + 1) i.val) (x i) := by
  calc
    _ = ∏ i, μ (copyScheduleOrigin (n + 1)
        (selectedFullFinalPerm role n m bulk hbulk e i).val)
        (x (selectedFullFinalPerm role n m bulk hbulk e i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [selectedFullFinalPerm_origin]
    _ = _ := Equiv.prod_comp (selectedFullFinalPerm role n m bulk hbulk e)
      (fun i => μ (copyScheduleOrigin (n + 1) i.val) (x i))

noncomputable def selectedFullSamplePerm {I A : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) :
    (CopyScheduleAtoms role (n + 1) → A) ≃ (CopyScheduleAtoms role (n + 1) → A) :=
  Equiv.arrowCongr (selectedFullFinalPerm role n m bulk hbulk e).symm (Equiv.refl A)

theorem selectedFullSamplePerm_mean {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (F : (CopyScheduleAtoms role (n + 1) → A) → ℂ) :
    (∑ x, ((∏ i, μ (copyScheduleOrigin (n + 1) i.val) (x i) : ℝ) : ℂ) *
      F (selectedFullSamplePerm role n m bulk hbulk e x)) =
    ∑ x, ((∏ i, μ (copyScheduleOrigin (n + 1) i.val) (x i) : ℝ) : ℂ) * F x := by
  have h := (selectedFullSamplePerm (A := A) role n m bulk hbulk e).sum_comp
    (fun x => ((∏ i, μ (copyScheduleOrigin (n + 1) i.val) (x i) : ℝ) : ℂ) * F x)
  refine Eq.trans ?_ h
  ·
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    exact congrArg (fun r : ℝ => (r : ℂ))
      (selectedFullFinalPerm_product_prior role n m bulk hbulk e μ x).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedFinalComparison.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem selectedPrimePrior_preserved {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (x : CopyScheduleAtoms role (n + 1) → A) :
    scheduledPrimePrior role (n + 1) μ (selectedFullSamplePerm role n m bulk hbulk e x) =
      scheduledPrimePrior role (n + 1) μ x :=
  selectedFullFinalPerm_product_prior role n m bulk hbulk e μ x

theorem selectedFullSamplePerm_energy {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (F : (CopyScheduleAtoms role (n + 1) → A) → ℂ) :
    (∑ x, scheduledPrimePrior role (n + 1) μ x *
      ‖F (selectedFullSamplePerm role n m bulk hbulk e x)‖ ^ 2) =
      ∑ x, scheduledPrimePrior role (n + 1) μ x * ‖F x‖ ^ 2 := by
  have h := (selectedFullSamplePerm (A := A) role n m bulk hbulk e).sum_comp
    (fun x => scheduledPrimePrior role (n + 1) μ x * ‖F x‖ ^ 2)
  simpa only [selectedPrimePrior_preserved] using h

theorem selected_full_final_comparison {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (μ : I → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hμmass : ∀ i, ∑ a, μ i a = 1)
    (F : (CopyScheduleAtoms role (n + 1) → A) → ℂ) (B E : ℝ) (hE : 0 ≤ E)
    (henergy : ∑ x, scheduledPrimePrior role (n + 1) μ x * ‖F x‖ ^ 2 ≤ B)
    (hpair : ∀ e f : FinalParityReassignments n m, e ≠ f →
      ‖∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) *
        (F (selectedFullSamplePerm role n m bulk hbulk e x) *
          star (F (selectedFullSamplePerm role n m bulk hbulk f x)))‖ ≤ E) :
    ‖∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) * F x‖ ^ 2 ≤
      B / (((Nat.factorial (2 ^ n)) ^ 2) ^ m : ℕ) + E := by
  have h := final_permutation_comparison n m (scheduledPrimePrior role (n + 1) μ)
    (fun x => Finset.prod_nonneg (fun i _ => hμ _ _)) 1 B E
    (scheduledPrimePrior_mass role (n + 1) μ hμmass).le hE
    (fun e x => F (selectedFullSamplePerm role n m bulk hbulk e x))
    (∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) * F x)
    (fun e => selectedFullSamplePerm_mean role n m bulk hbulk e μ F) (fun e f => ?_)
  · simpa only [one_mul] using h
  by_cases hef : e = f
  · subst f
    simp only [ite_true, Complex.star_def]
    rw [diagonal_pair_eq_energy (scheduledPrimePrior role (n + 1) μ)
      (fun x => Finset.prod_nonneg (fun i _ => hμ _ _)),
      selectedFullSamplePerm_energy]
    exact henergy
  · simpa only [hef, ite_false] using hpair e f hef


theorem selected_root_final_comparison {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (μ : I → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hμmass : ∀ i, ∑ a, μ i a = 1)
    (F : R → (CopyScheduleAtoms role (n + 1) → A) → ℂ) (B E : ℝ) (hE : 0 ≤ E)
    (henergy : ∑ s, ∑ x, scheduledPrimePrior role (n + 1) μ x * ‖F s x‖ ^ 2 ≤ B)
    (hpair : ∀ e f : FinalParityReassignments n m, e ≠ f →
      ‖∑ s, ∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) *
        (F s (selectedFullSamplePerm role n m bulk hbulk e x) *
          star (F s (selectedFullSamplePerm role n m bulk hbulk f x)))‖ ≤ E) :
    ‖∑ s, ∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) * F s x‖ ^ 2 ≤
      (Fintype.card R : ℝ) * (B / (((Nat.factorial (2 ^ n)) ^ 2) ^ m : ℕ) + E) := by
  let ν : R × (CopyScheduleAtoms role (n + 1) → A) → ℝ :=
    fun x => scheduledPrimePrior role (n + 1) μ x.2
  have hν (x) : 0 ≤ ν x := Finset.prod_nonneg (fun i _ => hμ _ _)
  have hmass : ∑ x, ν x = (Fintype.card R : ℝ) := by
    simp only [ν, Fintype.sum_prod_type, scheduledPrimePrior_mass role (n + 1) μ hμmass,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hmean (e : FinalParityReassignments n m) :
      (∑ x : R × (CopyScheduleAtoms role (n + 1) → A), (ν x : ℂ) *
        F x.1 (selectedFullSamplePerm role n m bulk hbulk e x.2)) =
        ∑ s, ∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) * F s x := by
    simp only [ν, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    exact selectedFullSamplePerm_mean role n m bulk hbulk e μ (F s)
  apply final_permutation_comparison n m ν hν (Fintype.card R) B E hmass.le hE
    (fun e x => F x.1 (selectedFullSamplePerm role n m bulk hbulk e x.2)) _ hmean
  intro e f
  by_cases hef : e = f
  · subst f
    simp only [ite_true, Complex.star_def]
    rw [diagonal_pair_eq_energy ν hν]
    simp only [ν, Fintype.sum_prod_type]
    simp_rw [selectedFullSamplePerm_energy]
    exact henergy
  · simpa only [hef, ite_false, ν, Fintype.sum_prod_type] using hpair e f hef

end Ostmann

end OAI

end

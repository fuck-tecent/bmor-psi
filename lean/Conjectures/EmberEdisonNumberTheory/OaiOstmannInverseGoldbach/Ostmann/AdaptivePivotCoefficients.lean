import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPivotPartition
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPrimePhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordRangeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLogLeaves
import Mathlib.Data.Nat.Factorization.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogCutoffPolynomial
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalPolynomialFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCutConjugations
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledGroupedPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem scheduledPrimePhase_factor_pivot {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (n : ℕ) (t : FrequencyTree ℤ n)
    (q : {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → ℕ)
    [∀ i, Fact (q i).Prime] (center : ∀ p : ℕ, ZMod p)
    (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hfreq : ∀ i : CurrentPivotConstituent role n, ∀ s ∈ allFrequencyList n t,
      (s : ZMod (q (scheduledPartitionEquiv role n (.inl i)))) ≠ 0) :
    let e := scheduledPartitionEquiv role n
    let p := fun i => q (e i)
    let v := frequencyRoot n t
    let H := ∏ h : CopyScheduleH role n, p (.inr (.inl h))
    let Y := ∏ y : CopyScheduleY role n, p (.inr (.inr y))
    scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t q center =
      groupedResidueRow (fun i => p (.inl i)) (fun i => χ i.val (p (.inl i)))
        (fun i => κ i.val (p (.inl i))) (fun i => center (p (.inl i))) Y (fun _ => 1)
        (positiveIntegerPivotKey (∏ i, p (.inl i))
          (groupedPivotProduct_pos (fun i => p (.inl i))) H v) *
      retainedGroupedPhase (fun i => p (.inr i))
        (fun i => χ (copyScheduleOrigin n (e (.inr i)).val) (p (.inr i)))
        (fun i => center (p (.inr i)))
        (fun i => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
          n t (e (.inr i)).val (p (.inr i)))
        (scheduledRetainedGraph role initialCompleteGraph pivot n) (∏ i, p (.inl i)) v := by
  dsimp only
  let e := scheduledPartitionEquiv role n
  let p := fun i => q (e i)
  let g := fun i j => copyScheduleGraph initialCompleteGraph pivot n (e i).val (e j).val
  let ν := fun i => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
    n t (e i).val (p i)
  have hcp : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact hc (fun he => hij (e.injective he))
  have hν (i : CurrentPivotConstituent role n) :
      ν (.inl i) = κ i.val (p (.inl i)) *
        χ (copyScheduleOrigin n (e (.inl i)).val) (p (.inl i))
          ((frequencyRoot n t : ℤ) : ZMod (p (.inl i))) ^ (- (1 : ℤ)) := by
    change copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
      n t (copySchedulePositive n i.val) (p (.inl i)) = _
    rw [copyScheduleUnary_pivot role χ κ pivot hpivot i.val n i.property
      (p (.inl i)) n le_rfl t (hfreq i)]
    simp only [regularUnary, e, scheduledPartitionEquiv_pivot, copyScheduleOrigin_positive]
  have hrow (i : CurrentPivotConstituent role n) (j) (hji : j ≠ .inl i) : g (.inl i) j = 1 := by
    apply scheduledRegularRow_pivot role pivot hpivot i.val n i.property n le_rfl
    · exact (e j).property
    · intro he
      have he' : e j = e (.inl i) := Subtype.ext he
      exact hji (e.injective he')
  have hself (i : CurrentPivotConstituent role n) : g (.inl i) (.inl i) = 0 :=
    copyScheduleGraph_diagonal initialCompleteGraph pivot initialCompleteGraph_self n _
  have hcolumn (i : CopyScheduleH role n ⊕ CopyScheduleY role n)
      (k : CurrentPivotConstituent role n) :
      g (.inr i) (.inl k) =
        scheduledRetainedGraph role initialCompleteGraph pivot n (some i) none := by
    dsimp only [g, e]
    rw [scheduledPartitionEquiv_rest, scheduledPartitionEquiv_pivot]
    exact (scheduledRetainedGraph_pivot_column role pivot hpivot n k.val k.property i).symm
  have hrest (i j : CopyScheduleH role n ⊕ CopyScheduleY role n) :
      g (.inr i) (.inr j) =
        scheduledRetainedGraph role initialCompleteGraph pivot n (some i) (some j) := by
    cases i <;> cases j <;> rfl
  have he := directedPrimePhase_factor_grouped p
    (fun i => χ (copyScheduleOrigin n (e i).val) (p i))
    (fun i => center (p i)) ν g (scheduledRetainedGraph role initialCompleteGraph pivot n)
    (fun i => κ i.val (p (.inl i))) (fun _ => 1)
    (∏ h : CopyScheduleH role n, p (.inr (.inl h)))
    (∏ y : CopyScheduleY role n, p (.inr (.inr y))) (frequencyRoot n t)
    hcp (by exact Fintype.prod_sum_type _) (fun i => hfreq i _ (frequencyRoot_mem_allFrequencyList n t))
    hν hself hrow hcolumn hrest
  have hreindex := directedPrimePhase_equiv e q
    (fun i => χ (copyScheduleOrigin n i.val) (q i)) (fun i => center (q i))
    (fun i => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t i.val (q i))
    (fun i j => copyScheduleGraph initialCompleteGraph pivot n i.val j.val) (frequencyRoot n t)
  unfold scheduledPrimePhase
  rw [← hreindex]
  simpa only [e, p, g, ν, scheduledPartitionEquiv_pivot, copyScheduleOrigin_positive] using he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/EnumeratedSchedulePhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def enumeratedPartitionEquiv {I : Type*} (role : I → CopyScheduleRole)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n) :
    Fin r ⊕ (CopyScheduleH role n ⊕ CopyScheduleY role n) ≃
      {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} :=
  (Equiv.sumCongr e (Equiv.refl _)).trans (scheduledPartitionEquiv role n)

@[simp] theorem enumeratedPartitionEquiv_pivot {I : Type*} (role : I → CopyScheduleRole)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n) (i : Fin r) :
    (enumeratedPartitionEquiv role n r e (.inl i)).val = copySchedulePositive n (e i).val := rfl

@[simp] theorem enumeratedPartitionEquiv_rest {I : Type*} (role : I → CopyScheduleRole)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (i : CopyScheduleH role n ⊕ CopyScheduleY role n) :
    (enumeratedPartitionEquiv role n r e (.inr i)).val = Sum.elim Subtype.val Subtype.val i := by
  cases i <;> rfl

theorem scheduledPrimePhase_factor_enumerated {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (n r : ℕ) (e₀ : Fin r ≃ CurrentPivotConstituent role n) (t : FrequencyTree ℤ n)
    (q : {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → ℕ)
    [∀ i, Fact (q i).Prime] (center : ∀ p : ℕ, ZMod p)
    (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hfreq : ∀ i : Fin r, ∀ s ∈ allFrequencyList n t,
      (s : ZMod (q (enumeratedPartitionEquiv role n r e₀ (.inl i)))) ≠ 0) :
    let e := enumeratedPartitionEquiv role n r e₀
    let p := fun i => q (e i)
    let v := frequencyRoot n t
    let H := ∏ h : CopyScheduleH role n, p (.inr (.inl h))
    let Y := ∏ y : CopyScheduleY role n, p (.inr (.inr y))
    scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t q center =
      groupedResidueRow (fun i => p (.inl i)) (fun i => χ (e₀ i).val (p (.inl i)))
        (fun i => κ (e₀ i).val (p (.inl i))) (fun i => center (p (.inl i))) Y (fun _ => 1)
        (positiveIntegerPivotKey (∏ i, p (.inl i))
          (groupedPivotProduct_pos (fun i => p (.inl i))) H v) *
      retainedPrimePhase (fun h => p (.inr (.inl h))) (fun y => p (.inr (.inr y))) center
        (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
        (scheduledRetainedGraph role initialCompleteGraph pivot n)
        (fun h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
          n t h.val (p (.inr (.inl h))))
        (fun y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
          n t y.val (p (.inr (.inr y)))) (∏ i, p (.inl i)) v := by
  dsimp only
  let e := enumeratedPartitionEquiv role n r e₀
  let p := fun i => q (e i)
  let g := fun i j => copyScheduleGraph initialCompleteGraph pivot n (e i).val (e j).val
  let ν := fun i => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
    n t (e i).val (p i)
  have hcp : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact hc (fun he => hij (e.injective he))
  have hν (i : Fin r) : ν (.inl i) = κ (e₀ i).val (p (.inl i)) *
      χ (copyScheduleOrigin n (e (.inl i)).val) (p (.inl i))
        ((frequencyRoot n t : ℤ) : ZMod (p (.inl i))) ^ (-(1 : ℤ)) := by
    change copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
      n t (copySchedulePositive n (e₀ i).val) (p (.inl i)) = _
    rw [copyScheduleUnary_pivot role χ κ pivot hpivot (e₀ i).val n (e₀ i).property
      (p (.inl i)) n le_rfl t (hfreq i)]
    simp only [regularUnary, e, enumeratedPartitionEquiv_pivot, copyScheduleOrigin_positive]
  have hrow (i : Fin r) (j) (hji : j ≠ .inl i) : g (.inl i) j = 1 := by
    apply scheduledRegularRow_pivot role pivot hpivot (e₀ i).val n (e₀ i).property n le_rfl
    · exact (e j).property
    · intro he
      exact hji (e.injective (Subtype.ext he))
  have hself (i : Fin r) : g (.inl i) (.inl i) = 0 :=
    copyScheduleGraph_diagonal initialCompleteGraph pivot initialCompleteGraph_self n _
  have hcolumn (i : CopyScheduleH role n ⊕ CopyScheduleY role n) (k : Fin r) :
      g (.inr i) (.inl k) =
        scheduledRetainedGraph role initialCompleteGraph pivot n (some i) none := by
    dsimp only [g, e]
    rw [enumeratedPartitionEquiv_rest, enumeratedPartitionEquiv_pivot]
    exact (scheduledRetainedGraph_pivot_column role pivot hpivot n (e₀ k).val (e₀ k).property i).symm
  have hrest (i j : CopyScheduleH role n ⊕ CopyScheduleY role n) :
      g (.inr i) (.inr j) =
        scheduledRetainedGraph role initialCompleteGraph pivot n (some i) (some j) := by
    cases i <;> cases j <;> rfl
  have he := directedPrimePhase_factor_grouped p
    (fun i => χ (copyScheduleOrigin n (e i).val) (p i))
    (fun i => center (p i)) ν g (scheduledRetainedGraph role initialCompleteGraph pivot n)
    (fun i => κ (e₀ i).val (p (.inl i))) (fun _ => 1)
    (∏ h : CopyScheduleH role n, p (.inr (.inl h)))
    (∏ y : CopyScheduleY role n, p (.inr (.inr y))) (frequencyRoot n t)
    hcp (Fintype.prod_sum_type _) (fun i => hfreq i _ (frequencyRoot_mem_allFrequencyList n t))
    hν hself hrow hcolumn hrest
  have hreindex := directedPrimePhase_equiv e q
    (fun i => χ (copyScheduleOrigin n i.val) (q i)) (fun i => center (q i))
    (fun i => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t i.val (q i))
    (fun i j => copyScheduleGraph initialCompleteGraph pivot n i.val j.val) (frequencyRoot n t)
  unfold scheduledPrimePhase
  rw [← hreindex]
  rw [retainedGroupedPhase_split (fun i => p (.inr i))
    (fun i => χ (copyScheduleOrigin n (e (.inr i)).val)) center] at he
  simpa only [e, p, g, ν, enumeratedPartitionEquiv_pivot, enumeratedPartitionEquiv_rest,
    copyScheduleOrigin_positive, Sum.elim_inl, Sum.elim_inr] using he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledPriorFubini.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def scheduledPartitionAssignment {I A : Type*}
    (role : I → CopyScheduleRole) (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (u : CopyScheduleY role n → A) (x : Fin r → A) (l : CopyScheduleH role n → A) :
    {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → A :=
  fun i => Sum.elim x (Sum.elim l u) ((enumeratedPartitionEquiv role n r e).symm i)

theorem scheduledPartitionAssignment_apply {I A : Type*}
    (role : I → CopyScheduleRole) (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (u : CopyScheduleY role n → A) (x : Fin r → A) (l : CopyScheduleH role n → A)
    (j : Fin r ⊕ (CopyScheduleH role n ⊕ CopyScheduleY role n)) :
    scheduledPartitionAssignment role n r e u x l (enumeratedPartitionEquiv role n r e j) =
      Sum.elim x (Sum.elim l u) j := by
  simp only [scheduledPartitionAssignment, Equiv.symm_apply_apply]

noncomputable def scheduledPartitionAssignmentEquiv {I A : Type*}
    (role : I → CopyScheduleRole) (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n) :
    ((CopyScheduleY role n → A) × ((Fin r → A) × (CopyScheduleH role n → A))) ≃
      ({i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → A) where
  toFun a := scheduledPartitionAssignment role n r e a.1 a.2.1 a.2.2
  invFun a := ((fun y => a (enumeratedPartitionEquiv role n r e (.inr (.inr y)))),
    (fun i => a (enumeratedPartitionEquiv role n r e (.inl i))),
    (fun h => a (enumeratedPartitionEquiv role n r e (.inr (.inl h)))))
  left_inv a := by
    apply Prod.ext
    · funext y
      exact scheduledPartitionAssignment_apply role n r e a.1 a.2.1 a.2.2 (.inr (.inr y))
    · apply Prod.ext
      · funext i
        exact scheduledPartitionAssignment_apply role n r e a.1 a.2.1 a.2.2 (.inl i)
      · funext h
        exact scheduledPartitionAssignment_apply role n r e a.1 a.2.1 a.2.2 (.inr (.inl h))
  right_inv a := by
    funext j
    obtain ⟨i, rfl⟩ := (enumeratedPartitionEquiv role n r e).surjective j
    dsimp only
    rw [scheduledPartitionAssignment_apply]
    rcases i with i | h | y <;> rfl


theorem scheduledPartitionAssignment_prior {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (μ : {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → A → ℝ)
    (u : CopyScheduleY role n → A) (x : Fin r → A) (l : CopyScheduleH role n → A) :
    (∏ i, μ i (scheduledPartitionAssignment role n r e u x l i)) =
      (∏ y, μ (enumeratedPartitionEquiv role n r e (.inr (.inr y))) (u y)) *
      (∏ i, μ (enumeratedPartitionEquiv role n r e (.inl i)) (x i)) *
      (∏ h, μ (enumeratedPartitionEquiv role n r e (.inr (.inl h))) (l h)) := by
  rw [← (enumeratedPartitionEquiv role n r e).prod_comp]
  simp only [scheduledPartitionAssignment_apply, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  ring


theorem scheduled_prior_fubini {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (μ : {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → A → ℝ)
    (F : ({i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → A) → ℂ) :
    (∑ a, ((∏ i, μ i (a i) : ℝ) : ℂ) * F a) =
      ∑ u : CopyScheduleY role n → A,
        ((∏ y, μ (enumeratedPartitionEquiv role n r e (.inr (.inr y))) (u y) : ℝ) : ℂ) *
        ∑ x : Fin r → A,
          ((∏ i, μ (enumeratedPartitionEquiv role n r e (.inl i)) (x i) : ℝ) : ℂ) *
          ∑ l : CopyScheduleH role n → A,
            ((∏ h, μ (enumeratedPartitionEquiv role n r e (.inr (.inl h))) (l h) : ℝ) : ℂ) *
              F (scheduledPartitionAssignment role n r e u x l) := by
  rw [← (scheduledPartitionAssignmentEquiv (A := A) role n r e).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change ((∏ i, μ i (scheduledPartitionAssignment role n r e u x l i) : ℝ) : ℂ) * _ = _
  rw [scheduledPartitionAssignment_prior]
  change _ * F (scheduledPartitionAssignment role n r e u x l) = _
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CopiedPriorFubini.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def scheduledCopiedAssignment {I A : Type*}
    (role : I → CopyScheduleRole) (n : ℕ)
    (u : CopyScheduleY role n → A) (l r : CopyScheduleH role n → A) :
    {i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i} → A :=
  fun i => match copyScheduleSurvivorEquiv role n i with
    | .inl (true, h) => l h
    | .inl (false, h) => r h
    | .inr y => u y

theorem scheduledCopiedAssignment_left {I A : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (u : CopyScheduleY role n → A) (l r : CopyScheduleH role n → A) (h : CopyScheduleH role n) :
    scheduledCopiedAssignment role n u l r (scheduledOutputVertex role n (.inl (true, h))) = l h := by
  simp only [scheduledCopiedAssignment, scheduledOutputVertex, Equiv.apply_symm_apply]

theorem scheduledCopiedAssignment_right {I A : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (u : CopyScheduleY role n → A) (l r : CopyScheduleH role n → A) (h : CopyScheduleH role n) :
    scheduledCopiedAssignment role n u l r (scheduledOutputVertex role n (.inl (false, h))) = r h := by
  simp only [scheduledCopiedAssignment, scheduledOutputVertex, Equiv.apply_symm_apply]

theorem scheduledCopiedAssignment_outside {I A : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (u : CopyScheduleY role n → A) (l r : CopyScheduleH role n → A) (y : CopyScheduleY role n) :
    scheduledCopiedAssignment role n u l r (scheduledOutputVertex role n (.inr y)) = u y := by
  simp only [scheduledCopiedAssignment, scheduledOutputVertex, Equiv.apply_symm_apply]

noncomputable def scheduledCopiedAssignmentEquiv {I A : Type*}
    (role : I → CopyScheduleRole) (n : ℕ) :
    ((CopyScheduleY role n → A) × ((CopyScheduleH role n → A) × (CopyScheduleH role n → A))) ≃
      ({i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i} → A) where
  toFun a := scheduledCopiedAssignment role n a.1 a.2.1 a.2.2
  invFun a := ((fun y => a (scheduledOutputVertex role n (.inr y))),
    (fun h => a (scheduledOutputVertex role n (.inl (true, h)))),
    (fun h => a (scheduledOutputVertex role n (.inl (false, h)))))
  left_inv a := by
    apply Prod.ext
    · funext y
      exact scheduledCopiedAssignment_outside role n a.1 a.2.1 a.2.2 y
    · apply Prod.ext
      · funext h
        exact scheduledCopiedAssignment_left role n a.1 a.2.1 a.2.2 h
      · funext h
        exact scheduledCopiedAssignment_right role n a.1 a.2.1 a.2.2 h
  right_inv a := by
    funext j
    obtain ⟨i, rfl⟩ := (copyScheduleSurvivorEquiv role n).symm.surjective j
    dsimp only
    rcases i with ⟨b, h⟩ | y
    · cases b
      · exact scheduledCopiedAssignment_right role n _ _ _ h
      · exact scheduledCopiedAssignment_left role n _ _ _ h
    · exact scheduledCopiedAssignment_outside role n _ _ _ y

theorem scheduledCopiedAssignment_prior {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ)
    (μ : {i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i} → A → ℝ)
    (u : CopyScheduleY role n → A) (l r : CopyScheduleH role n → A) :
    (∏ i, μ i (scheduledCopiedAssignment role n u l r i)) =
      (∏ y, μ (scheduledOutputVertex role n (.inr y)) (u y)) *
      (∏ h, μ (scheduledOutputVertex role n (.inl (true, h))) (l h)) *
      (∏ h, μ (scheduledOutputVertex role n (.inl (false, h))) (r h)) := by
  rw [← (copyScheduleSurvivorEquiv role n).symm.prod_comp]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
    scheduledOutputVertex, scheduledCopiedAssignment, Equiv.apply_symm_apply]
  ring


theorem copied_prior_fubini {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n : ℕ)
    (μ : {i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i} → A → ℝ)
    (F : ({i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i} → A) → ℂ) :
    (∑ a, ((∏ i, μ i (a i) : ℝ) : ℂ) * F a) =
      ∑ u : CopyScheduleY role n → A,
        ((∏ y, μ (scheduledOutputVertex role n (.inr y)) (u y) : ℝ) : ℂ) *
        ∑ l : CopyScheduleH role n → A,
          ((∏ h, μ (scheduledOutputVertex role n (.inl (true, h))) (l h) : ℝ) : ℂ) *
          ∑ r : CopyScheduleH role n → A,
            ((∏ h, μ (scheduledOutputVertex role n (.inl (false, h))) (r h) : ℝ) : ℂ) *
              F (scheduledCopiedAssignment role n u l r) := by
  rw [← (scheduledCopiedAssignmentEquiv (A := A) role n).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  change ((∏ i, μ i (scheduledCopiedAssignment role n u l r i) : ℝ) : ℂ) * _ = _
  rw [scheduledCopiedAssignment_prior]
  change _ * F (scheduledCopiedAssignment role n u l r) = _
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InsertedAtomAssignment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def scheduledInsertedAtoms {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (P : ℕ) (l : CopyScheduleH role n → ℕ) (u : CopyScheduleY role n → ℕ) :
    CopyScheduleAtoms role n → ℕ :=
  fun i => match (scheduledPartitionEquiv role n).symm i with
    | .inl _ => P
    | .inr (.inl h) => l h
    | .inr (.inr y) => u y

theorem scheduledInsertedAtoms_pivot {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (P : ℕ) (l : CopyScheduleH role n → ℕ) (u : CopyScheduleY role n → ℕ)
    (p : CurrentPivotConstituent role n) :
    scheduledInsertedAtoms role n P l u (scheduledPartitionEquiv role n (.inl p)) = P := by
  simp only [scheduledInsertedAtoms, Equiv.symm_apply_apply]

theorem scheduledInsertedAtoms_H {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (P : ℕ) (l : CopyScheduleH role n → ℕ) (u : CopyScheduleY role n → ℕ)
    (h : CopyScheduleH role n) :
    scheduledInsertedAtoms role n P l u ⟨h.val, h.property.1⟩ = l h := by
  change scheduledInsertedAtoms role n P l u (scheduledPartitionEquiv role n (.inr (.inl h))) = _
  simp only [scheduledInsertedAtoms, Equiv.symm_apply_apply]

theorem scheduledInsertedAtoms_Y {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (P : ℕ) (l : CopyScheduleH role n → ℕ) (u : CopyScheduleY role n → ℕ)
    (y : CopyScheduleY role n) :
    scheduledInsertedAtoms role n P l u ⟨y.val, y.property.1⟩ = u y := by
  change scheduledInsertedAtoms role n P l u (scheduledPartitionEquiv role n (.inr (.inr y))) = _
  simp only [scheduledInsertedAtoms, Equiv.symm_apply_apply]


theorem reverseCopiedAtoms_eq_inserted {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (P : ℕ)
    (u : CopyScheduleY role n → ℕ) (l r : CopyScheduleH role n → ℕ) :
    reverseCopyLabelMap role n b P (scheduledCopiedAssignment role n u l r) =
      scheduledInsertedAtoms role n P (if b then l else r) u := by
  funext i
  obtain ⟨j, rfl⟩ := (scheduledPartitionEquiv role n).surjective i
  rcases j with p | h | y
  · rw [reverseCopyLabelMap_erased role n b P _ _
      (copyScheduleRole_positive role p.val n p.property n), scheduledInsertedAtoms_pivot]
  · change reverseCopyLabelMap role n b P _ ⟨h.val, h.property.1⟩ = _
    apply (reverseCopyLabelMap_copied role n b P _ h).trans
    apply Eq.trans (show scheduledCopiedAssignment role n u l r
        (scheduledOutputVertex role n (.inl (b, h))) = (if b then l else r) h from ?_)
      (scheduledInsertedAtoms_H role n P (if b then l else r) u h).symm
    cases b
    · exact scheduledCopiedAssignment_right role n u l r h
    · exact scheduledCopiedAssignment_left role n u l r h
  · change reverseCopyLabelMap role n b P _ ⟨y.val, y.property.1⟩ = _
    exact (reverseCopyLabelMap_retained role n b P _ y).trans
      ((scheduledCopiedAssignment_outside role n u l r y).trans
        (scheduledInsertedAtoms_Y role n P (if b then l else r) u y).symm)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ReverseAtomSources.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


noncomputable def reverseAtomSource {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) : CopyScheduleAtoms role n → Option (CopyScheduleAtoms role (n + 1)) :=
  reverseCopyLabelMap role n b none some

theorem reverseAtomSource_pivot {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (p : CurrentPivotConstituent role n) :
    reverseAtomSource role n b (scheduledPartitionEquiv role n (.inl p)) = none :=
  reverseCopyLabelMap_erased role n b none some _
    (copyScheduleRole_positive role p.val n p.property n)

theorem reverseAtomSource_H {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (h : CopyScheduleH role n) :
    reverseAtomSource role n b (scheduledPartitionEquiv role n (.inr (.inl h))) =
      some ⟨.inl (b, h.val), h.property⟩ :=
  reverseCopyLabelMap_copied role n b none some h

theorem reverseAtomSource_Y {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (y : CopyScheduleY role n) :
    reverseAtomSource role n b (scheduledPartitionEquiv role n (.inr (.inr y))) =
      some ⟨.inr y.val, y.property⟩ :=
  reverseCopyLabelMap_retained role n b none some y


theorem reverseAtomSource_injective {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool)
    (hu : ∀ i j, role i = .pivot n → role j = .pivot n → i = j) :
    Function.Injective (reverseAtomSource role n b) := by
  intro v w hvw
  obtain ⟨v, rfl⟩ := (scheduledPartitionEquiv role n).surjective v
  obtain ⟨w, rfl⟩ := (scheduledPartitionEquiv role n).surjective w
  rcases v with p | h | y <;> rcases w with q | h' | y'
  · congr 2
    exact Subtype.ext (hu p.val q.val p.property q.property)
  · rw [reverseAtomSource_pivot, reverseAtomSource_H] at hvw
    cases hvw
  · rw [reverseAtomSource_pivot, reverseAtomSource_Y] at hvw
    cases hvw
  · rw [reverseAtomSource_H, reverseAtomSource_pivot] at hvw
    cases hvw
  · rw [reverseAtomSource_H, reverseAtomSource_H] at hvw
    have he : h = h' := Subtype.ext (congrArg Prod.snd
      (Sum.inl.inj (congrArg Subtype.val (Option.some.inj hvw))))
    rw [he]
  · rw [reverseAtomSource_H, reverseAtomSource_Y] at hvw
    have he := congrArg Subtype.val (Option.some.inj hvw)
    cases he
  · rw [reverseAtomSource_Y, reverseAtomSource_pivot] at hvw
    cases hvw
  · rw [reverseAtomSource_Y, reverseAtomSource_H] at hvw
    have he := congrArg Subtype.val (Option.some.inj hvw)
    cases he
  · rw [reverseAtomSource_Y, reverseAtomSource_Y] at hvw
    have he : y = y' := Subtype.ext (Sum.inr.inj (congrArg Subtype.val (Option.some.inj hvw)))
    rw [he]

theorem reverseCopyLabelMap_source {I A : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (P : A) (x : CopyScheduleAtoms role (n + 1) → A)
    (v : CopyScheduleAtoms role n) :
    reverseCopyLabelMap role n b P x v = (reverseAtomSource role n b v).elim P x := by
  unfold reverseAtomSource reverseCopyLabelMap
  split_ifs <;> rfl

theorem reverseCopyLabelMap_injective {I A : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool)
    (hu : ∀ i j, role i = .pivot n → role j = .pivot n → i = j)
    (P : A) (current : CopyScheduleAtoms role (n + 1) → A)
    (hc : Function.Injective current) (hP : ∀ v, current v ≠ P) :
    Function.Injective (reverseCopyLabelMap role n b P current) := by
  have hmap : Function.Injective (fun z : Option (CopyScheduleAtoms role (n + 1)) => z.elim P current) := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact False.elim (hP b h.symm)
    | some a =>
      cases b with
      | none => exact False.elim (hP a h)
      | some b => exact congrArg some (hc h)
  intro v w h
  apply reverseAtomSource_injective role n b hu
  apply hmap
  simpa only [← reverseCopyLabelMap_source] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AtomAncestorSources.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

def atomSourceExtend {B : Type*} (d : ℕ) : B ⊕ Fin d ↪ B ⊕ Fin (d + 1) where
  toFun
    | .inl b => .inl b
    | .inr j => .inr j.castSucc
  inj' := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · rename_i a b
      have hh : (Sum.inr a.castSucc : B ⊕ Fin (d + 1)) = .inr b.castSucc := h
      have he : a.castSucc = b.castSucc := Sum.inr.inj hh
      have hv : a.val = b.val := congrArg (fun j : Fin (d + 1) => j.val) he
      exact congrArg Sum.inr (Fin.ext hv)

theorem atomSourceExtend_ne_last {B : Type*} (d : ℕ) (a : B ⊕ Fin d) :
    atomSourceExtend d a ≠ .inr (Fin.last d) := by
  cases a with
  | inl b => intro h; cases h
  | inr j =>
    intro h
    have hv := congrArg Fin.val (Sum.inr.inj h)
    change j.val = d at hv
    exact Nat.ne_of_lt j.isLt hv

noncomputable def advanceAtomSources {I B : Type*} (role : I → CopyScheduleRole)
    (n d : ℕ) (b : Bool) (source : CopyScheduleAtoms role (n + 1) → B ⊕ Fin d) :
    CopyScheduleAtoms role n → B ⊕ Fin (d + 1) :=
  reverseCopyLabelMap role n b (.inr (Fin.last d)) (fun v => atomSourceExtend d (source v))

theorem advanceAtomSources_injective {I B : Type*} (role : I → CopyScheduleRole)
    (n d : ℕ) (b : Bool) (source : CopyScheduleAtoms role (n + 1) → B ⊕ Fin d)
    (hs : Function.Injective source)
    (hu : ∀ i j, role i = .pivot n → role j = .pivot n → i = j) :
    Function.Injective (advanceAtomSources role n d b source) :=
  reverseCopyLabelMap_injective role n b hu _ _ ((atomSourceExtend d).injective.comp hs)
    (fun v => atomSourceExtend_ne_last d (source v))

theorem reverseCopyLabelMap_map {I A B : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (P : A) (current : CopyScheduleAtoms role (n + 1) → A)
    (f : A → B) (v : CopyScheduleAtoms role n) :
    f (reverseCopyLabelMap role n b P current v) =
      reverseCopyLabelMap role n b (f P) (fun w => f (current w)) v := by
  unfold reverseCopyLabelMap
  split_ifs <;> rfl

theorem atomSourceExtend_eval {B A : Type*} (d : ℕ) (C : B → A) (p : Fin (d + 1) → A)
    (s : B ⊕ Fin d) :
    Sum.elim C p (atomSourceExtend d s) = Sum.elim C (fun j => p j.castSucc) s := by
  cases s <;> rfl


theorem advanceAtomSources_eval {I B A : Type*} (role : I → CopyScheduleRole)
    (n d : ℕ) (b : Bool) (source : CopyScheduleAtoms role (n + 1) → B ⊕ Fin d)
    (C : B → A) (p : Fin (d + 1) → A) (v : CopyScheduleAtoms role n) :
    Sum.elim C p (advanceAtomSources role n d b source v) =
      reverseCopyLabelMap role n b (p (Fin.last d))
        (fun w => Sum.elim C (fun j => p j.castSucc) (source w)) v := by
  unfold advanceAtomSources
  rw [reverseCopyLabelMap_map role n b (.inr (Fin.last d))
    (fun w => atomSourceExtend d (source w)) (Sum.elim C p) v]
  simp only [Sum.elim_inr, atomSourceExtend_eval]

noncomputable def atomAncestorSet {A B : Type*} [Fintype A] {d : ℕ}
    (source : A → B ⊕ Fin d) : Finset (Fin d) :=
  (Finset.univ.image source).toRight

noncomputable def atomFixedProduct {A B : Type*} [Fintype A] {d : ℕ}
    (source : A → B ⊕ Fin d) (C : B → ℤ) : ℤ :=
  ∏ b ∈ (Finset.univ.image source).toLeft, C b


theorem atomSource_product {A B : Type*} [Fintype A] {d : ℕ}
    (source : A → B ⊕ Fin d) (hs : Function.Injective source)
    (C : B → ℤ) (p : Fin d → ℤ) :
    (∏ a, Sum.elim C p (source a)) =
      ancestorCoefficient (atomFixedProduct source C) (atomAncestorSet source) p := by
  rw [← Finset.prod_image (fun a _ b _ h => hs h)]
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AtomSourceDescent.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def AtomSourceBefore {B : Type*} (d : ℕ) : B ⊕ ℕ → Prop
  | .inl _ => True
  | .inr j => j < d

theorem AtomSourceBefore.mono {B : Type*} {d e : ℕ} {s : B ⊕ ℕ}
    (h : AtomSourceBefore d s) (hde : d ≤ e) : AtomSourceBefore e s := by
  cases s with
  | inl _ => trivial
  | inr j => exact lt_of_lt_of_le h hde

noncomputable def advanceNatAtomSources {I B : Type*} (role : I → CopyScheduleRole)
    (n d : ℕ) (b : Bool) (source : CopyScheduleAtoms role (n + 1) → B ⊕ ℕ) :
    CopyScheduleAtoms role n → B ⊕ ℕ := reverseCopyLabelMap role n b (.inr d) source

theorem advanceNatAtomSources_before {I B : Type*} (role : I → CopyScheduleRole)
    (n d : ℕ) (b : Bool) (source : CopyScheduleAtoms role (n + 1) → B ⊕ ℕ)
    (hs : ∀ v, AtomSourceBefore d (source v)) :
    ∀ v, AtomSourceBefore (d + 1) (advanceNatAtomSources role n d b source v) := by
  intro v
  unfold advanceNatAtomSources reverseCopyLabelMap
  split_ifs
  · exact (hs _).mono (Nat.le_succ d)
  · exact Nat.lt_succ_self d
  · exact (hs _).mono (Nat.le_succ d)

theorem advanceNatAtomSources_injective {I B : Type*} (role : I → CopyScheduleRole)
    (n d : ℕ) (b : Bool) (source : CopyScheduleAtoms role (n + 1) → B ⊕ ℕ)
    (hinj : Function.Injective source) (hs : ∀ v, AtomSourceBefore d (source v))
    (hu : ∀ i j, role i = .pivot n → role j = .pivot n → i = j) :
    Function.Injective (advanceNatAtomSources role n d b source) := by
  apply reverseCopyLabelMap_injective role n b hu _ source hinj
  intro v hv
  have h := hs v
  rw [hv] at h
  exact Nat.lt_irrefl d h


noncomputable def descendAtomSources {I B : Type*} (role : I → CopyScheduleRole) :
    (h n d : ℕ) → (Fin h → Bool) → (CopyScheduleAtoms role (n + h) → B ⊕ ℕ) →
      CopyScheduleAtoms role n → B ⊕ ℕ
  | 0, _, _, _, source => source
  | h + 1, n, d, path, source =>
    descendAtomSources role h n (d + 1) (Fin.tail path)
      (advanceNatAtomSources role (n + h) d (path 0) source)

theorem descendAtomSources_before {I B : Type*} (role : I → CopyScheduleRole)
    (h n d : ℕ) (path : Fin h → Bool) (source : CopyScheduleAtoms role (n + h) → B ⊕ ℕ)
    (hs : ∀ v, AtomSourceBefore d (source v)) :
    ∀ v, AtomSourceBefore (d + h) (descendAtomSources role h n d path source v) := by
  induction h generalizing d with
  | zero => exact hs
  | succ h ih =>
    have hp := ih (d + 1) (Fin.tail path) _
      (advanceNatAtomSources_before role (n + h) d (path 0) source hs)
    intro v
    exact (hp v).mono (by omega)

theorem descendAtomSources_injective {I B : Type*} (role : I → CopyScheduleRole)
    (h n d : ℕ) (path : Fin h → Bool) (source : CopyScheduleAtoms role (n + h) → B ⊕ ℕ)
    (hinj : Function.Injective source) (hs : ∀ v, AtomSourceBefore d (source v))
    (hu : ∀ j < n + h, ∀ a b, role a = .pivot j → role b = .pivot j → a = b) :
    Function.Injective (descendAtomSources role h n d path source) := by
  induction h generalizing d with
  | zero => exact hinj
  | succ h ih =>
    exact ih (d + 1) (Fin.tail path) _
      (advanceNatAtomSources_injective role (n + h) d (path 0) source hinj hs (hu _ (by omega)))
      (advanceNatAtomSources_before role (n + h) d (path 0) source hs)
      (fun j hj => hu j (by omega))

noncomputable def descendAtomValues {I A : Type*} (role : I → CopyScheduleRole) :
    (h n d : ℕ) → (Fin h → Bool) → (ℕ → A) → (CopyScheduleAtoms role (n + h) → A) →
      CopyScheduleAtoms role n → A
  | 0, _, _, _, _, current => current
  | h + 1, n, d, path, p, current =>
    descendAtomValues role h n (d + 1) (Fin.tail path) p
      (reverseCopyLabelMap role (n + h) (path 0) (p d) current)


theorem descendAtomSources_eval {I B A : Type*} (role : I → CopyScheduleRole)
    (h n d : ℕ) (path : Fin h → Bool) (source : CopyScheduleAtoms role (n + h) → B ⊕ ℕ)
    (C : B → A) (p : ℕ → A) (v : CopyScheduleAtoms role n) :
    Sum.elim C p (descendAtomSources role h n d path source v) =
      descendAtomValues role h n d path p (fun w => Sum.elim C p (source w)) v := by
  induction h generalizing d with
  | zero => rfl
  | succ h ih =>
    change Sum.elim C p
      (descendAtomSources role h n (d + 1) (Fin.tail path)
        (advanceNatAtomSources role (n + h) d (path 0) source) v) = _
    rw [ih]
    congr 1
    funext w
    exact reverseCopyLabelMap_map role (n + h) (path 0) (.inr d) source (Sum.elim C p) w

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantLogMeasures.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped ENNReal

noncomputable def intervalDensityMeasure (u v : ℝ) (ρ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc u v)).withDensity (fun x => ENNReal.ofReal (ρ x))

theorem finite_intervalDensityMeasure (u v : ℝ) (ρ : ℝ → ℝ)
    (hρ : IntegrableOn ρ (Set.Ioc u v)) (hpos : ∀ x ∈ Set.Ioc u v, 0 ≤ ρ x) :
    IsFiniteMeasure (intervalDensityMeasure u v ρ) := by
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable hρ.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc hpos)).mpr hρ

theorem intervalDensityMeasure_integral (u v : ℝ) (ρ : ℝ → ℝ)
    (hρ : AEMeasurable ρ (volume.restrict (Set.Ioc u v)))
    (hpos : ∀ x ∈ Set.Ioc u v, 0 ≤ ρ x) (f : ℝ → ℂ) :
    (∫ x, f x ∂intervalDensityMeasure u v ρ) =
      ∫ x in Set.Ioc u v, f x * (ρ x : ℂ) := by
  unfold intervalDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [ENNReal.toReal_ofReal (hpos x hx), Complex.real_smul, mul_comm]

theorem intervalDensityMeasure_mass (u v : ℝ) (ρ : ℝ → ℝ)
    (hρ : IntegrableOn ρ (Set.Ioc u v)) (hpos : ∀ x ∈ Set.Ioc u v, 0 ≤ ρ x) :
    (intervalDensityMeasure u v ρ).real Set.univ = ∫ x in Set.Ioc u v, ρ x := by
  have hp : ∀ᵐ x ∂volume.restrict (Set.Ioc u v), 0 ≤ ρ x :=
    ae_restrict_of_forall_mem measurableSet_Ioc hpos
  rw [Measure.real, intervalDensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hρ hp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]

theorem measurable_selectedPrimeLogDensity (P : PublishedProgressionInput) (Q q a : ℕ) :
    Measurable (selectedPrimeLogDensity P Q q a) := by
  unfold selectedPrimeLogDensity primeLogDensity
  fun_prop

theorem selectedPrimeLogDensity_nonneg (P : PublishedProgressionInput) (Q q a : ℕ)
    (u v : ℝ) (hu : 0 ≤ u) (x : ℝ) (hx : x ∈ Set.Ioc u v) :
    0 ≤ selectedPrimeLogDensity P Q q a x :=
  (primeLogDensity_bounds _ _ _ (Nat.cast_nonneg _) (pageCoefficient_abs_le_one _ _)
    (pageBeta_le_one _) (hu.trans hx.1.le)).1

theorem selectedPrimeLogDensity_integrable (P : PublishedProgressionInput) (Q q a : ℕ)
    (u v : ℝ) (hu : 0 < u) : IntegrableOn (selectedPrimeLogDensity P Q q a) (Set.Ioc u v) :=
  (continuousOn_primeLogDensity _ _ _ hu).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

noncomputable def primeGiantMeasure (P : PublishedProgressionInput) (Q q a : ℕ)
    (u v : ℝ) : Measure ℝ := intervalDensityMeasure u v (selectedPrimeLogDensity P Q q a)

theorem finite_primeGiantMeasure (P : PublishedProgressionInput) (Q q a : ℕ)
    (u v : ℝ) (hu : 0 < u) : IsFiniteMeasure (primeGiantMeasure P Q q a u v) :=
  finite_intervalDensityMeasure u v _ (selectedPrimeLogDensity_integrable P Q q a u v hu)
    (selectedPrimeLogDensity_nonneg P Q q a u v hu.le)

theorem primeGiantMeasure_integral (P : PublishedProgressionInput) (Q q a : ℕ)
    (u v : ℝ) (hu : 0 ≤ u) (f : ℝ → ℂ) :
    (∫ x, f x ∂primeGiantMeasure P Q q a u v) =
      ∫ x in Set.Ioc u v, f x * (selectedPrimeLogDensity P Q q a x : ℂ) :=
  intervalDensityMeasure_integral u v _ (measurable_selectedPrimeLogDensity P Q q a).aemeasurable
    (selectedPrimeLogDensity_nonneg P Q q a u v hu) f

theorem primeGiantMeasure_mass_le_two (P : PublishedProgressionInput) (Q q a : ℕ)
    (hq : 1 ≤ q) (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) :
    (primeGiantMeasure P Q q a u v).real Set.univ ≤ 2 := by
  rw [primeGiantMeasure, intervalDensityMeasure_mass u v _
    (selectedPrimeLogDensity_integrable P Q q a u v (by linarith))
    (selectedPrimeLogDensity_nonneg P Q q a u v (by linarith))]
  apply (le_abs_self _).trans
  exact primeLogDensity_integral_abs_le_two _ _ _
    (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q))
    (pageCoefficient_abs_le_one _ _) (pageBeta_le_one _) hu huv hshort

noncomputable def integerGiantMeasure (q : ℕ) (G u v : ℝ) : Measure ℝ :=
  intervalDensityMeasure u v (integerLogDensity q G)

theorem finite_integerGiantMeasure (q : ℕ) (G u v : ℝ) :
    IsFiniteMeasure (integerGiantMeasure q G u v) :=
  finite_intervalDensityMeasure u v _
    ((continuous_integerLogDensity q G).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by intro x _; unfold integerLogDensity; positivity)

theorem integerGiantMeasure_integral (q : ℕ) (G u v : ℝ) (f : ℝ → ℂ) :
    (∫ x, f x ∂integerGiantMeasure q G u v) =
      ∫ x in Set.Ioc u v, f x * (integerLogDensity q G x : ℂ) :=
  intervalDensityMeasure_integral u v _ (continuous_integerLogDensity q G).measurable.aemeasurable
    (by intro x _; unfold integerLogDensity; positivity) f

theorem integerGiantMeasure_mass_le (q : ℕ) (hq : 0 < q) (J u v : ℝ)
    (huv : u ≤ v) (hshort : v ≤ u + 1) :
    (integerGiantMeasure q J u v).real Set.univ ≤ Real.exp (v - J) := by
  rw [integerGiantMeasure, intervalDensityMeasure_mass u v _
    ((continuous_integerLogDensity q J).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by intro x _; unfold integerLogDensity; positivity)]
  exact (le_abs_self _).trans (integerLogDensity_integral_abs_le q hq u v J huv hshort)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeLogCellMeasure.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory Filter
open scoped BigOperators ENNReal BoundedContinuousFunction

instance finite_primeLogAtom (p : ℕ) :
    IsFiniteMeasure (ENNReal.ofReal ((p : ℝ)⁻¹) • Measure.dirac (Real.log p)) :=
  (Measure.dirac (Real.log p)).smul_finite ENNReal.ofReal_ne_top

noncomputable def primeLogCellMeasure (q a : ℕ) (u v : ℝ) : Measure ℝ :=
  ∑ p ∈ primeLogCellSet q a u v, ENNReal.ofReal ((p : ℝ)⁻¹) • Measure.dirac (Real.log p)

instance finite_primeLogCellMeasure (q a : ℕ) (u v : ℝ) :
    IsFiniteMeasure (primeLogCellMeasure q a u v) := by
  unfold primeLogCellMeasure
  infer_instance

theorem primeLogCellMeasure_integral (q a : ℕ) (u v : ℝ) (f : ℝ →ᵇ ℂ) :
    (∫ t, f t ∂primeLogCellMeasure q a u v) =
      ∑ p ∈ primeLogCellSet q a u v, f (Real.log p) * ((p : ℝ)⁻¹ : ℂ) := by
  unfold primeLogCellMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul, mul_comm]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  · intro p _
    exact f.integrable _

theorem primeLogCellMeasure_mass (q a : ℕ) (u v : ℝ) :
    (primeLogCellMeasure q a u v).real Set.univ =
      ∑ p ∈ primeLogCellSet q a u v, (p : ℝ)⁻¹ := by
  have h := primeLogCellMeasure_integral q a u v (BoundedContinuousFunction.const ℝ (1 : ℂ))
  simp only [BoundedContinuousFunction.const_apply, integral_const, Complex.real_smul,
    mul_one, one_mul] at h
  exact_mod_cast h

theorem PublishedProgressionInput.primeLogCellMeasure_mass_eventually (P : PublishedProgressionInput) :
    ∀ᶠ u : ℝ in atTop, ∀ q a : ℕ, ∀ v : ℝ, v ≤ u + 1 →
      (primeLogCellMeasure q a u v).real Set.univ ≤ 2 := by
  filter_upwards [P.prime_log_cell_upper, eventually_ge_atTop (1 : ℝ)] with u hu hu1 q a v hv
  rw [primeLogCellMeasure_mass]
  apply (hu _ ?_).trans
  · exact (div_le_iff₀ (by linarith : 0 < u)).mpr (by linarith)
  · intro p hp
    simp only [primeLogCellSet, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_le_floor (Real.exp_le_exp.mpr hv))⟩,
      hp.2.1, by simp only [Nat.ModEq, Nat.mod_one]⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TwoGiantIntegralTransport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators
open MeasureTheory


theorem two_giant_integral_transport {A B X Y : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace X] [MeasurableSpace Y]
    (α : A → ℝ) (β : B → ℝ) (x : A → X) (y : B → Y)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) (H : X → Y → ℂ)
    (hβ : ∀ b, 0 ≤ β b) (δ ε : ℝ)
    (hH : ∀ b, Integrable (fun z => H z (y b)) μ)
    (hI : Integrable (fun z => ∫ t, H z t ∂ν) μ)
    (hleft : ∀ b, ‖(∑ a, (α a : ℂ) * H (x a) (y b)) - ∫ z, H z (y b) ∂μ‖ ≤ δ)
    (hright : ∀ᵐ z ∂μ, ‖(∑ b, (β b : ℂ) * H z (y b)) - ∫ t, H z t ∂ν‖ ≤ ε) :
    ‖(∑ b, (β b : ℂ) * ∑ a, (α a : ℂ) * H (x a) (y b)) -
      ∫ z, ∫ t, H z t ∂ν ∂μ‖ ≤ δ * (∑ b, β b) + ε * μ.real Set.univ := by
  let Z := ∑ b, (β b : ℂ) * ∫ z, H z (y b) ∂μ
  have h1 : ‖(∑ b, (β b : ℂ) * ∑ a, (α a : ℂ) * H (x a) (y b)) - Z‖ ≤
      δ * (∑ b, β b) := by
    dsimp only [Z]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ b, ‖(β b : ℂ) * ((∑ a, (α a : ℂ) * H (x a) (y b)) -
          ∫ z, H z (y b) ∂μ)‖ := norm_sum_le _ _
      _ ≤ ∑ b, β b * δ := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ b)]
        exact mul_le_mul_of_nonneg_left (hleft b) (hβ b)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hint : Integrable (fun z => ∑ b, (β b : ℂ) * H z (y b)) μ :=
    integrable_finsetSum _ (fun b _ => (hH b).const_mul _)
  have hZ : Z = ∫ z, ∑ b, (β b : ℂ) * H z (y b) ∂μ := by
    rw [integral_finsetSum _ (fun b _ => (hH b).const_mul _)]
    simp only [integral_const_mul, Z]
  have h2 : ‖Z - ∫ z, ∫ t, H z t ∂ν ∂μ‖ ≤ ε * μ.real Set.univ := by
    rw [hZ, ← integral_sub hint hI]
    exact norm_integral_le_of_norm_le_const hright
  exact (norm_sub_le_norm_sub_add_norm_sub _ Z _).trans (add_le_add h1 h2)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantDiscreteTransport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators Classical

noncomputable def primeResidueAtom (q a p : ℕ) : ℝ :=
  if p.Prime ∧ Nat.ModEq q p a then (p : ℝ)⁻¹ else 0

theorem primeResidueAtom_nonneg (q a p : ℕ) : 0 ≤ primeResidueAtom q a p := by
  unfold primeResidueAtom
  split_ifs <;> positivity

theorem complexPrimeInterval_subtype (q a : ℕ) (u v : ℝ) (f : ℝ → ℂ) :
    complexPrimeInterval q a u v f =
      ∑ p : Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
        (primeResidueAtom q a p : ℂ) * f (Real.log (p : ℕ)) := by
  rw [Finset.sum_coe_sort (Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊)
    (fun p : ℕ => (primeResidueAtom q a p : ℂ) * f (Real.log p))]
  unfold complexPrimeInterval primeResidueAtom
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp only [Complex.ofReal_zero, Complex.ofReal_inv, zero_mul, mul_comm]

theorem complexIntegerInterval_subtype (q a : ℕ) (u v G : ℝ) (f : ℝ → ℂ) :
    complexIntegerInterval q a u v G f =
      ∑ p : Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
        (integerResidueAtom q a G p : ℂ) * f (Real.log (p : ℕ)) := by
  rw [Finset.sum_coe_sort (Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊)
    (fun p : ℕ => (integerResidueAtom q a G p : ℂ) * f (Real.log p))]
  unfold complexIntegerInterval
  apply Finset.sum_congr rfl
  intro p _
  exact mul_comm _ _

theorem primeResidueAtom_subtype_mass (q a : ℕ) (u v : ℝ) :
    (∑ p : Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊, primeResidueAtom q a p) =
      reciprocalPrimeInterval q a (Real.exp u) (Real.exp v) := by
  rw [Finset.sum_coe_sort]
  rfl


theorem prime_pair_integral_transport (q a b : ℕ) (u v r s : ℝ)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ℝ → ℝ → ℂ) (hH : Measurable (Function.uncurry H))
    (K : ℝ) (hK : ∀ x y, ‖H x y‖ ≤ K) (δ ε : ℝ)
    (hleft : ∀ y, ‖complexPrimeInterval q a u v (fun x => H x y) - ∫ x, H x y ∂μ‖ ≤ δ)
    (hright : ∀ x, ‖complexPrimeInterval q b r s (H x) - ∫ y, H x y ∂ν‖ ≤ ε) :
    ‖complexPrimeInterval q b r s (fun y => complexPrimeInterval q a u v (fun x => H x y)) -
      ∫ x, ∫ y, H x y ∂ν ∂μ‖ ≤
      δ * reciprocalPrimeInterval q b (Real.exp r) (Real.exp s) + ε * μ.real Set.univ := by
  have hp : Integrable (Function.uncurry H) (μ.prod ν) :=
    ⟨hH.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun z => hK z.1 z.2)⟩
  have hs (y : ℝ) : Integrable (fun x => H x y) μ :=
    ⟨(hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun x => hK x y)⟩
  have h := two_giant_integral_transport
    (fun p : Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊ => primeResidueAtom q a p)
    (fun p : Finset.Ioc ⌊Real.exp r⌋₊ ⌊Real.exp s⌋₊ => primeResidueAtom q b p)
    (fun p => Real.log (p : ℕ)) (fun p => Real.log (p : ℕ)) μ ν H
    (fun p => primeResidueAtom_nonneg q b p) δ ε (fun p => hs (Real.log (p : ℕ)))
    hp.integral_prod_left (by intro p; simpa only [complexPrimeInterval_subtype] using hleft (Real.log (p : ℕ)))
    (Filter.Eventually.of_forall fun x => by simpa only [complexPrimeInterval_subtype] using hright x)
  simpa only [complexPrimeInterval_subtype, primeResidueAtom_subtype_mass] using h

theorem mixed_pair_integral_transport (q a b : ℕ) (u v r s G : ℝ)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ℝ → ℝ → ℂ) (hH : Measurable (Function.uncurry H))
    (K : ℝ) (hK : ∀ x y, ‖H x y‖ ≤ K) (δ ε : ℝ)
    (hleft : ∀ y, ‖complexIntegerInterval q a u v G (fun x => H x y) - ∫ x, H x y ∂μ‖ ≤ δ)
    (hright : ∀ x, ‖complexPrimeInterval q b r s (H x) - ∫ y, H x y ∂ν‖ ≤ ε) :
    ‖complexPrimeInterval q b r s (fun y => complexIntegerInterval q a u v G (fun x => H x y)) -
      ∫ x, ∫ y, H x y ∂ν ∂μ‖ ≤
      δ * reciprocalPrimeInterval q b (Real.exp r) (Real.exp s) + ε * μ.real Set.univ := by
  have hp : Integrable (Function.uncurry H) (μ.prod ν) :=
    ⟨hH.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun z => hK z.1 z.2)⟩
  have hs (y : ℝ) : Integrable (fun x => H x y) μ :=
    ⟨(hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun x => hK x y)⟩
  have h := two_giant_integral_transport
    (fun p : Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊ => integerResidueAtom q a G p)
    (fun p : Finset.Ioc ⌊Real.exp r⌋₊ ⌊Real.exp s⌋₊ => primeResidueAtom q b p)
    (fun p => Real.log (p : ℕ)) (fun p => Real.log (p : ℕ)) μ ν H
    (fun p => primeResidueAtom_nonneg q b p) δ ε (fun p => hs (Real.log (p : ℕ)))
    hp.integral_prod_left (by intro p; simpa only [complexIntegerInterval_subtype] using hleft (Real.log (p : ℕ)))
    (Filter.Eventually.of_forall fun x => by simpa only [complexPrimeInterval_subtype] using hright x)
  simpa only [complexPrimeInterval_subtype, complexIntegerInterval_subtype,
    primeResidueAtom_subtype_mass] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantCoprimeRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem weighted_coprime_removal_bound (P R : Finset ℕ) (ν μ : ℕ → ℝ)
    (hν : ∀ p ∈ P, 0 ≤ ν p) (hμ : ∀ r ∈ R, 0 ≤ μ r)
    (F : ℕ → ℕ → ℂ) (K : ℝ) (hF : ∀ p ∈ P, ∀ r ∈ R, ‖F p r‖ ≤ K) :
    ‖(∑ r ∈ R, (μ r : ℂ) * ∑ p ∈ P, (ν p : ℂ) * (if p.Coprime r then F p r else 0)) -
      ∑ r ∈ R, (μ r : ℂ) * ∑ p ∈ P, (ν p : ℂ) * F p r‖ ≤
      ∑ r ∈ R, μ r * (K * ∑ p ∈ P, if p.Coprime r then 0 else ν p) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ R, ‖(μ r : ℂ) * ∑ p ∈ P, (ν p : ℂ) * (if p.Coprime r then F p r else 0) -
        (μ r : ℂ) * ∑ p ∈ P, (ν p : ℂ) * F p r‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ r hr)]
      apply mul_le_mul_of_nonneg_left _ (hμ r hr)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      by_cases hc : p.Coprime r
      · rw [ite_eq_left hc, ite_eq_left hc, sub_self, norm_zero, mul_zero]
      · simp only [hc, ite_false, mul_zero, zero_sub, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (hν p hp)]
        exact (mul_le_mul_of_nonneg_left (hF p hp r hr) (hν p hp)).trans_eq (mul_comm _ _)

theorem weighted_prime_coprime_removal (P R : Finset ℕ) (ν μ : ℕ → ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hR : ∀ r ∈ R, r.Prime)
    (hν : ∀ p ∈ P, 0 ≤ ν p) (hμ : ∀ r ∈ R, 0 ≤ μ r)
    (α : ℝ) (hα : 0 ≤ α) (hmax : ∀ p ∈ P, ν p ≤ α)
    (F : ℕ → ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K) (hF : ∀ p ∈ P, ∀ r ∈ R, ‖F p r‖ ≤ K) :
    ‖(∑ r ∈ R, (μ r : ℂ) * ∑ p ∈ P, (ν p : ℂ) * (if p.Coprime r then F p r else 0)) -
      ∑ r ∈ R, (μ r : ℂ) * ∑ p ∈ P, (ν p : ℂ) * F p r‖ ≤ K * α * ∑ r ∈ R, μ r := by
  refine (weighted_coprime_removal_bound P R ν μ hν hμ F K hF).trans ?_
  calc
    _ ≤ ∑ r ∈ R, μ r * (K * α) := by
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (hμ r hr)
      apply mul_le_mul_of_nonneg_left _ hK
      have he : (∑ p ∈ P, if p.Coprime r then 0 else ν p) =
          ∑ p ∈ P, if p = r then ν p else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases he : p = r
        · have hc : ¬ p.Coprime r := fun hc => (Nat.coprime_primes (hP p hp) (hR r hr)).mp hc he
          rw [ite_eq_right hc, ite_eq_left he]
        · have hc := (Nat.coprime_primes (hP p hp) (hR r hr)).mpr he
          rw [ite_eq_left hc, ite_eq_right he]
      rw [he]
      by_cases hrP : r ∈ P
      · simpa [hrP] using hmax r hrP
      · simpa [hrP] using hα
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem integer_bad_coprime_mass (P : Finset ℕ) (ν : ℕ → ℝ)
    (N r : ℕ) (hr : r.Prime) (hpos : ∀ p ∈ P, 0 < p) (hN : ∀ p ∈ P, p ≤ N)
    (β : ℝ) (hβ : 0 ≤ β) (hmax : ∀ p ∈ P, ν p ≤ β) :
    (∑ p ∈ P, if p.Coprime r then 0 else ν p) ≤ β * (N / r : ℕ) := by
  have hs : P.filter (fun p => ¬ p.Coprime r) ⊆
      (Finset.range (N + 1)).filter (fun p => p ≠ 0 ∧ r ∣ p) := by
    intro p hp
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hN p hp; omega),
      Nat.ne_of_gt (hpos p hp), hr.dvd_iff_not_coprime.mpr (by simpa only [Nat.coprime_comm] using hc)⟩
  have hcard : (P.filter fun p => ¬ p.Coprime r).card ≤ N / r := by
    exact (Finset.card_le_card hs).trans_eq (Nat.card_multiples' N r)
  calc
    _ = ∑ p ∈ P.filter (fun p => ¬ p.Coprime r), ν p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hc : p.Coprime r <;> simp [hc]
    _ ≤ ∑ _p ∈ P.filter (fun p => ¬ p.Coprime r), β :=
      Finset.sum_le_sum fun p hp => hmax p (Finset.mem_filter.mp hp).1
    _ = ((P.filter fun p => ¬ p.Coprime r).card : ℝ) * β := by simp
    _ ≤ (N / r : ℕ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hβ
    _ = _ := mul_comm _ _

theorem weighted_integer_prime_coprime_removal (P R : Finset ℕ) (ν μ : ℕ → ℝ)
    (N : ℕ) (hR : ∀ r ∈ R, r.Prime) (hpos : ∀ p ∈ P, 0 < p) (hN : ∀ p ∈ P, p ≤ N)
    (hν : ∀ p ∈ P, 0 ≤ ν p) (hμ : ∀ r ∈ R, 0 ≤ μ r)
    (β : ℝ) (hβ : 0 ≤ β) (hmax : ∀ p ∈ P, ν p ≤ β)
    (F : ℕ → ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K) (hF : ∀ p ∈ P, ∀ r ∈ R, ‖F p r‖ ≤ K) :
    ‖(∑ r ∈ R, (μ r : ℂ) * ∑ p ∈ P, (ν p : ℂ) * (if p.Coprime r then F p r else 0)) -
      ∑ r ∈ R, (μ r : ℂ) * ∑ p ∈ P, (ν p : ℂ) * F p r‖ ≤
      K * β * N * ∑ r ∈ R, μ r / r := by
  refine (weighted_coprime_removal_bound P R ν μ hν hμ F K hF).trans ?_
  calc
    _ ≤ ∑ r ∈ R, μ r * (K * (β * ((N : ℝ) / r))) := by
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (hμ r hr)
      apply mul_le_mul_of_nonneg_left _ hK
      exact (integer_bad_coprime_mass P ν N r (hR r hr) hpos hN β hβ hmax).trans
        (mul_le_mul_of_nonneg_left Nat.cast_div_le hβ)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantReciprocalFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


noncomputable def giantReciprocalFactor (P : Polynomial ℝ) (G : ℝ) : ClippedPolynomialFactor :=
  reciprocalPolynomialFactor (Polynomial.C ((Real.exp (G - 1))⁻¹) * P) (Real.exp 2)
    (Real.one_le_exp (by norm_num))

theorem giantReciprocalFactor_budget (P : Polynomial ℝ) (G : ℝ) :
    2 * (giantReciprocalFactor P G).bound + (giantReciprocalFactor P G).lip *
      ((giantReciprocalFactor P G).hi - (giantReciprocalFactor P G).lo) = 1 + Real.exp 2 := by
  rw [giantReciprocalFactor, reciprocalPolynomialFactor_budget, add_comm]

theorem giantReciprocalFactor_value (P : Polynomial ℝ) (G x : ℝ)
    (hx : P.eval x ∈ Set.Icc (Real.exp (G - 1)) (Real.exp (G + 1))) :
    (Real.exp 1 : ℂ) * (giantReciprocalFactor P G).value x = (Real.exp G / P.eval x : ℝ) := by
  have hlo : 0 < Real.exp (G - 1) := Real.exp_pos _
  have hp : 0 < P.eval x := hlo.trans_le hx.1
  have hrange : P.eval x / Real.exp (G - 1) ∈ Set.Icc (1 : ℝ) (Real.exp 2) := by
    refine ⟨(one_le_div hlo).mpr hx.1, ?_⟩
    calc
      _ ≤ Real.exp (G + 1) / Real.exp (G - 1) := div_le_div_of_nonneg_right hx.2 hlo.le
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  rw [giantReciprocalFactor, reciprocalPolynomialFactor_original _ _ _ x
    (Real.exp (G - 1)) (P.eval x) hlo.ne' hp.ne'
    (by simp only [Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv, mul_comm]) hrange,
    ← Complex.ofReal_mul]
  apply congrArg (fun a : ℝ => (a : ℂ))
  rw [← mul_div_assoc, ← Real.exp_add, show 1 + (G - 1) = G by ring]


theorem giantReciprocalFactor_cutoff (P : Polynomial ℝ) (φ : ℝ → ℝ)
    (G B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (x : ℝ) :
    (logCutoffPolynomialFactor P φ G B D hB hD hφ hlip).value x *
      ((Real.exp 1 : ℂ) * (giantReciprocalFactor P G).value x) =
        (positiveLogCutoff φ G (P.eval x) : ℂ) * (Real.exp G / P.eval x : ℝ) := by
  rw [logCutoffPolynomialFactor_value P φ G B D hB hD hφ hlip hout x]
  by_cases hz : positiveLogCutoff φ G (P.eval x) = 0
  · simp only [hz, Complex.ofReal_zero, zero_mul]
  · have hx : 0 < P.eval x := by
      by_contra hn
      exact hz (by simp only [positiveLogCutoff, ite_eq_right hn])
    have hn : φ (Real.log (P.eval x) - G) ≠ 0 := by
      simpa only [positiveLogCutoff, ite_eq_left hx] using hz
    have hr : |Real.log (P.eval x) - G| < 1 := lt_of_not_ge (fun h => hn (hout _ h))
    have hbounds : P.eval x ∈ Set.Icc (Real.exp (G - 1)) (Real.exp (G + 1)) := by
      have h := abs_lt.mp hr
      constructor
      · rw [← Real.exp_log hx]
        exact Real.exp_le_exp.mpr (by linarith)
      · rw [← Real.exp_log hx]
        exact Real.exp_le_exp.mpr (by linarith)
    rw [giantReciprocalFactor_value P G x hbounds]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AdaptivePivotCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

structure SampledPivotHistory (n Q : ℕ) where
  bulk : TreeLeafTuple ℤ n
  residue : TreeLeafTuple (ZMod Q)ˣ n
  pivots : Fin (2 ^ n - 1) → ℤ
  compatible : treeIntegerResidues Q n bulk residue

def SampledPivotHistory.leftProduct {n Q : ℕ} (a : SampledPivotHistory n Q)
    (j : Fin (2 ^ n - 1)) : ℤ := ((actualChildProducts n a.bulk).getD j.val (1, 1)).1

def SampledPivotHistory.rightProduct {n Q : ℕ} (a : SampledPivotHistory n Q)
    (j : Fin (2 ^ n - 1)) : ℤ := ((actualChildProducts n a.bulk).getD j.val (1, 1)).2

def SampledPivotHistory.valid {n Q : ℕ} (a : SampledPivotHistory n Q)
    (D : PivotDependencyScheme (2 ^ n - 1)) : Prop :=
  D.equations a.leftProduct a.rightProduct a.pivots ∧
    ∀ j, IsCoprime (D.leftCoefficient a.pivots j) (D.frequencies j).root ∧
      IsCoprime (D.rightCoefficient a.pivots j) (D.frequencies j).root

def SampledPivotHistory.matches {n Q : ℕ} (a : SampledPivotHistory n Q)
    (total : (ZMod Q)ˣ) (past : List (ZMod Q)ˣ) : Prop :=
  treeLeafProduct n a.residue = total ∧
    ((actualSplitValues n a.residue).take past.length).reverse = past


noncomputable def adaptivePivotCoefficients (n Q : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1))
    (total : (ZMod Q)ˣ) (past : List (ZMod Q)ˣ) : ZMod Q × ZMod Q :=
  if hj : past.length < 2 ^ n - 1 then
    if h : ∃ a : SampledPivotHistory n Q, a.valid D ∧ a.matches total past then
      let a := Classical.choose h
      (D.leftCoefficient a.pivots ⟨past.length, hj⟩,
        D.rightCoefficient a.pivots ⟨past.length, hj⟩)
    else (0, 0)
  else (0, 0)

theorem adaptivePivotCoefficients_witness (n Q : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1))
    (total : (ZMod Q)ˣ) (past : List (ZMod Q)ˣ)
    (hj : past.length < 2 ^ n - 1)
    (hex : ∃ a : SampledPivotHistory n Q, a.valid D ∧ a.matches total past) :
    ∃ a : SampledPivotHistory n Q, a.valid D ∧ a.matches total past ∧
      adaptivePivotCoefficients n Q D total past =
        ((D.leftCoefficient a.pivots ⟨past.length, hj⟩ : ZMod Q),
          (D.rightCoefficient a.pivots ⟨past.length, hj⟩ : ZMod Q)) := by
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
  simp only [adaptivePivotCoefficients, dite_eq_left hj, dite_eq_left hex]


theorem SampledPivotHistory.prefix_products {n Q : ℕ}
    (a b : SampledPivotHistory n Q) (total : (ZMod Q)ˣ) (past : List (ZMod Q)ˣ)
    (ha : a.matches total past) (hb : b.matches total past)
    (hj : past.length ≤ 2 ^ n - 1) (i : Fin (2 ^ n - 1)) (hi : i.val < past.length) :
    (a.leftProduct i : ZMod Q) = b.leftProduct i ∧
      (a.rightProduct i : ZMod Q) = b.rightProduct i := by
  have hpre : (actualSplitValues n a.residue).take past.length =
      (actualSplitValues n b.residue).take past.length := by
    exact List.reverse_injective (ha.2.trans hb.2.symm)
  have hc := exposed_prefix_children_eq n a.residue b.residue past.length
    (ha.1.trans hb.1.symm) hpre i.val hi hj
  have hca := treeIntegerResidues_child Q n a.bulk a.residue a.compatible i.val
  have hcb := treeIntegerResidues_child Q n b.bulk b.residue b.compatible i.val
  refine ⟨?_, ?_⟩
  · exact hca.1.symm.trans ((congrArg (fun p => (p.1 : ZMod Q)) hc).trans hcb.1)
  · exact hca.2.symm.trans ((congrArg (fun p => (p.2 : ZMod Q)) hc).trans hcb.2)


theorem adaptivePivotCoefficients_reduce (n R k : ℕ)
    (D : PivotDependencyScheme (2 ^ n - 1))
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (a : SampledPivotHistory n (R ^ (k + 2))) (ha : a.valid D)
    (total : (ZMod (R ^ (k + 2)))ˣ) (past : List (ZMod (R ^ (k + 2)))ˣ)
    (hm : a.matches total past) (hj : past.length < 2 ^ n - 1) :
    let j : Fin (2 ^ n - 1) := ⟨past.length, hj⟩
    let hd : (D.frequencies j).root.natAbs ∣ R ^ (k + 2) :=
      (hsR j).trans (dvd_pow_self R (by omega))
    ZMod.castHom hd (ZMod (D.frequencies j).root.natAbs)
        (adaptivePivotCoefficients n (R ^ (k + 2)) D total past).1 =
        D.leftCoefficient a.pivots j ∧
      ZMod.castHom hd (ZMod (D.frequencies j).root.natAbs)
        (adaptivePivotCoefficients n (R ^ (k + 2)) D total past).2 =
        D.rightCoefficient a.pivots j := by
  dsimp only
  obtain ⟨b, hb, hbm, hcoeff⟩ := adaptivePivotCoefficients_witness n (R ^ (k + 2)) D total past hj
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
  have h := D.coefficients_prefix_precision R k ⟨past.length, hj⟩ hdepth hs hsR
    b.leftProduct b.rightProduct b.pivots a.leftProduct a.rightProduct a.pivots hb.1 ha.1 hL hR
  rw [hcoeff]
  simp only [map_intCast]
  exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mpr h.1,
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr h.2⟩

end Ostmann

end OAI

end

import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Mathlib.Logic.Equiv.Set
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPrimePhase
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatedCharacterCancellation
import Mathlib.Logic.Equiv.Fin.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DyadicCharacterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PermutedAdditiveCancellation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DiagonalRegularMultiplier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical


noncomputable def diagonalRegularMultiplier {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool)
    (s : ℤ) (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ)
    (z : ∀ i, ZMod (p i) × (ZMod (p i))ˣ) : ℝ :=
  if ∀ i, (z i).1 ≠ 0 then
    ∏ i, if active i then
      ‖g i ((s : ZMod (p i)) / (other i * (z i).1 * ((z i).2 : ZMod (p i))))‖ ^ 2 else 1
  else 0

noncomputable def diagonalRegularCoefficient {I : Type*} (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (s : ℤ) (other : ∀ i, ZMod (p i)) (hs : ∀ i, (s : ZMod (p i)) ≠ 0)
    (ho : ∀ i, other i ≠ 0) (i : I) : (ZMod (p i))ˣ :=
  Units.mk0 ((s : ZMod (p i)) / other i) (div_ne_zero (hs i) (ho i))

theorem diagonalRegularMultiplier_local {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool)
    (s : ℤ) (other : ∀ i, ZMod (p i)) (hs : ∀ i, (s : ZMod (p i)) ≠ 0)
    (ho : ∀ i, other i ≠ 0) (g : ∀ i, ZMod (p i) → ℂ)
    (z : ∀ i, ZMod (p i) × (ZMod (p i))ˣ) :
    diagonalRegularMultiplier p active s other g z =
      ∏ i, externalRegularLocal (active i) (diagonalRegularCoefficient p s other hs ho i) (g i) (z i) := by
  by_cases hz : ∀ i, (z i).1 ≠ 0
  · rw [diagonalRegularMultiplier, ite_eq_left hz]
    apply Finset.prod_congr rfl
    intro i _
    rw [externalRegularLocal, ite_eq_right (hz i)]
    cases active i
    · rfl
    · simp only [ite_true, diagonalRegularCoefficient, Units.val_mk0,
        div_eq_mul_inv, mul_inv_rev]
      apply congrArg (fun x : ZMod (p i) => ‖g i x‖ ^ 2)
      ring
  · rw [diagonalRegularMultiplier, ite_eq_right hz]
    obtain ⟨i, hi⟩ := not_forall.mp hz
    have hiz : (z i).1 = 0 := not_ne_iff.mp hi
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [externalRegularLocal, hiz, ite_true]


theorem diagonalRegularMultiplier_crt {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ℕ) [NeZero r] [NeZero ((∏ i, p i) * r)] (hcop : (∏ i, p i).Coprime r)
    (active : I → Bool) (s : ℤ) (other : ∀ i, ZMod (p i))
    (hs : ∀ i, (s : ZMod (p i)) ≠ 0) (ho : ∀ i, other i ≠ 0)
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, (∑ x : ZMod (p i), ‖g i x‖ ^ 2) = p i)
    (F : ZMod r × (ZMod r)ˣ → ℂ) :
    (Fintype.card (ZMod ((∏ i, p i) * r) × (ZMod ((∏ i, p i) * r))ˣ) : ℂ)⁻¹ *
      (∑ z, (diagonalRegularMultiplier p active s other g
        (crtExternalPairEquiv p hc (crtSplitExternalEquiv (∏ i, p i) r hcop z).1) : ℂ) *
          F (crtSplitExternalEquiv (∏ i, p i) r hcop z).2) =
      ((∏ i, if active i then (1 : ℝ) else 1 - (p i : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Fintype.card (ZMod r × (ZMod r)ˣ) : ℂ)⁻¹ * ∑ z, F z) := by
  simp_rw [diagonalRegularMultiplier_local p active s other hs ho g]
  exact crt_external_regular_with_remainder p hc r hcop active
    (diagonalRegularCoefficient p s other hs ho) g hg henergy F

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RegularGiantMultiplier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def naturalRegularMultiplier {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ) (XL XR : ℕ) : ℝ :=
  ∏ i, if active i then
    ‖g i ((s : ZMod (p i)) / (other i * (XL : ZMod (p i)) * (XR : ZMod (p i))))‖ ^ 2 else 1

noncomputable def guardedRegularMultiplier {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ) (XL XR : ℕ) : ℝ :=
  if ∀ i, (XL : ZMod (p i)) ≠ 0 ∧ (XR : ZMod (p i)) ≠ 0 then
    naturalRegularMultiplier p active s other g XL XR else 0

theorem guardedRegularMultiplier_modEq {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ) (XL XR YL YR M : ℕ)
    (hp : ∀ i, p i ∣ M) (hL : Nat.ModEq M XL YL) (hR : Nat.ModEq M XR YR) :
    guardedRegularMultiplier p active s other g XL XR = guardedRegularMultiplier p active s other g YL YR := by
  have hl (i : I) : (XL : ZMod (p i)) = (YL : ZMod (p i)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hL.of_dvd (hp i))
  have hr (i : I) : (XR : ZMod (p i)) = (YR : ZMod (p i)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hR.of_dvd (hp i))
  simp only [guardedRegularMultiplier, naturalRegularMultiplier, hl, hr]

theorem guardedRegularMultiplier_eq_diagonal {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ) (XL XR : ℕ)
    (z : ∀ i, ZMod (p i) × (ZMod (p i))ˣ)
    (hL : ∀ i, (XL : ZMod (p i)) = (z i).1)
    (hR : ∀ i, (XR : ZMod (p i)) = ((z i).2 : ZMod (p i))) :
    guardedRegularMultiplier p active s other g XL XR = diagonalRegularMultiplier p active s other g z := by
  have hu (i : I) : ((z i).2 : ZMod (p i)) ≠ 0 := Units.ne_zero _
  have hguard : (∀ i, (z i).1 ≠ 0 ∧ ((z i).2 : ZMod (p i)) ≠ 0) ↔ ∀ i, (z i).1 ≠ 0 :=
    ⟨fun h i => (h i).1, fun h i => ⟨h i, hu i⟩⟩
  simp only [guardedRegularMultiplier, naturalRegularMultiplier, hL, hR, diagonalRegularMultiplier]
  simp only [hguard]

theorem guardedRegularMultiplier_bound {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ)
    (B : I → ℝ) (hg : ∀ i x, ‖g i x‖ ≤ B i) (XL XR : ℕ) :
    0 ≤ guardedRegularMultiplier p active s other g XL XR ∧
      guardedRegularMultiplier p active s other g XL XR ≤ ∏ i, if active i then B i ^ 2 else 1 := by
  have hnonneg (x : I) : 0 ≤ if active x then B x ^ 2 else 1 := by split <;> positivity
  unfold guardedRegularMultiplier naturalRegularMultiplier
  split_ifs
  · constructor
    · apply Finset.prod_nonneg
      intro i _
      split <;> positivity
    · apply Finset.prod_le_prod₀
      · intro i _
        split <;> positivity
      · intro i _
        cases active i
        · exact le_rfl
        · exact pow_le_pow_left₀ (norm_nonneg _) (hg i _) 2
  · exact ⟨le_rfl, Finset.prod_nonneg (fun i _ => hnonneg i)⟩

theorem movingNaturalGiantUnits_root {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ)
    (h : movingNaturalGiantUnits value outside T XL XR) : movingLocalGiantUnits value outside T XL XR := by
  cases T with
  | leaf => exact h
  | node => exact h.1

theorem movingSupportedWeight_regular_multiplier {σ I : Type*} [Fintype I]
    (value : σ → ℕ) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (label : I → σ)
    (hp : ∀ i, value (label i) = p i) (hmem : ∀ i, label i ∈ T.regularSlots)
    (active : I → Bool) (s : ℤ) (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ)
    (XL XR : ℕ) (z : ℂ) :
    movingSupportedWeight value outside T XL XR z * (naturalRegularMultiplier p active s other g XL XR : ℂ) =
      movingSupportedWeight value outside T XL XR z * (guardedRegularMultiplier p active s other g XL XR : ℂ) := by
  by_cases hS : movingFullSupport value outside T XL XR
  · have hloc := movingNaturalGiantUnits_root value outside T XL XR hS.2
    have hguard (i : I) : (XL : ZMod (p i)) ≠ 0 ∧ (XR : ZMod (p i)) ≠ 0 := by
      have hd : p i ∣ MovingSlotReversal.naturalProduct value T.regularSlots := by
        rw [← hp i]
        exact List.dvd_prod (List.mem_map.mpr ⟨label i, hmem i, rfl⟩)
      have hdZ : (p i : ℤ) ∣ (MovingSlotReversal.naturalProduct value T.regularSlots : ℤ) := by exact_mod_cast hd
      have hleft := hloc.2.2.1.of_isCoprime_of_dvd_right hdZ
      have hright := hloc.2.2.2.1.of_isCoprime_of_dvd_right hdZ
      constructor
      · have hu : IsUnit (XL : ZMod (p i)) := by
          apply isCoprime_zero_right.mp
          simpa only [Int.cast_natCast, ZMod.natCast_self] using hleft.intCast (R := ZMod (p i))
        exact hu.ne_zero
      · have hu : IsUnit (XR : ZMod (p i)) := by
          apply isCoprime_zero_right.mp
          simpa only [Int.cast_natCast, ZMod.natCast_self] using hright.intCast (R := ZMod (p i))
        exact hu.ne_zero
    rw [guardedRegularMultiplier, ite_eq_left hguard]
  · simp only [movingSupportedWeight, ite_eq_right hS, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedPrimeFubini.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def selectedIndexEquiv {σ J : Type*} (slot : J ↪ σ) :
    J ⊕ {i : σ // i ∉ Set.range slot} ≃ σ :=
  (Equiv.sumCongr (Equiv.ofInjective slot slot.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range slot))

@[simp] theorem selectedIndexEquiv_inl {σ J : Type*} (slot : J ↪ σ) (j : J) :
    selectedIndexEquiv slot (.inl j) = slot j := rfl

@[simp] theorem selectedIndexEquiv_inr {σ J : Type*} (slot : J ↪ σ)
    (i : {i : σ // i ∉ Set.range slot}) : selectedIndexEquiv slot (.inr i) = i := rfl

noncomputable def joinBulkNonbulk {σ J A : Type*} (slot : J ↪ σ)
    (bulk : J → A) (nonbulk : {i : σ // i ∉ Set.range slot} → A) : σ → A :=
  Sum.elim bulk nonbulk ∘ (selectedIndexEquiv slot).symm

@[simp] theorem joinBulkNonbulk_bulk {σ J A : Type*} (slot : J ↪ σ)
    (bulk : J → A) (nonbulk : {i : σ // i ∉ Set.range slot} → A) (j : J) :
    joinBulkNonbulk slot bulk nonbulk (slot j) = bulk j := by
  change Sum.elim bulk nonbulk ((selectedIndexEquiv slot).symm (selectedIndexEquiv slot (.inl j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem joinBulkNonbulk_nonbulk {σ J A : Type*} (slot : J ↪ σ)
    (bulk : J → A) (nonbulk : {i : σ // i ∉ Set.range slot} → A)
    (i : {i : σ // i ∉ Set.range slot}) : joinBulkNonbulk slot bulk nonbulk i = nonbulk i := by
  change Sum.elim bulk nonbulk ((selectedIndexEquiv slot).symm (selectedIndexEquiv slot (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem finite_prior_selected_fubini {σ J A : Type*}
    [Fintype σ] [Fintype J] [Fintype A]
    (slot : J ↪ σ) (μ : σ → A → ℝ) (F : (σ → A) → ℂ) :
    (∑ x : σ → A, ((∏ i, μ i (x i) : ℝ) : ℂ) * F x) =
      ∑ y : {i : σ // i ∉ Set.range slot} → A,
        ((∏ i : {i : σ // i ∉ Set.range slot}, μ i (y i) : ℝ) : ℂ) *
          ∑ x : J → A, ((∏ j, μ (slot j) (x j) : ℝ) : ℂ) * F (joinBulkNonbulk slot x y) := by
  rw [← finite_prior_reindex (selectedIndexEquiv slot) μ F]
  let e := Equiv.sumArrowEquivProdArrow J {i : σ // i ∉ Set.range slot} A
  have he := e.symm.sum_comp (fun x =>
    ((∏ i, μ (selectedIndexEquiv slot i) (x i) : ℝ) : ℂ) *
      F (x ∘ (selectedIndexEquiv slot).symm))
  simp only [finite_univ_canonical] at he ⊢
  rw [← he]
  have hs := Fintype.sum_prod_type (fun x : (J → A) × ({i : σ // i ∉ Set.range slot} → A) =>
    ((∏ i, μ (selectedIndexEquiv slot i) (e.symm x i) : ℝ) : ℂ) *
      F (e.symm x ∘ (selectedIndexEquiv slot).symm))
  simp only [finite_univ_canonical] at hs
  rw [hs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hp := Fintype.prod_sum_type (fun i : J ⊕ {i : σ // i ∉ Set.range slot} =>
    μ (selectedIndexEquiv slot i) (e.symm (x, y) i))
  simp only [finite_univ_canonical] at hp
  rw [hp]
  simp only [selectedIndexEquiv_inl, selectedIndexEquiv_inr,
    e, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    Complex.ofReal_mul]
  change _ * F (joinBulkNonbulk slot x y) = _
  ring

theorem finite_prior_selected_majorant {σ J A : Type*}
    [Fintype σ] [Fintype J] [Fintype A]
    (slot : J ↪ σ) (μ : σ → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (F : (σ → A) → ℂ) (B : ({i : σ // i ∉ Set.range slot} → A) → ℝ)
    (hF : ∀ y : {i : σ // i ∉ Set.range slot} → A,
      (∀ i : {i : σ // i ∉ Set.range slot}, μ i (y i) ≠ 0) →
      ‖∑ x : J → A, ((∏ j, μ (slot j) (x j) : ℝ) : ℂ) * F (joinBulkNonbulk slot x y)‖ ≤ B y) :
    ‖∑ x : σ → A, ((∏ i, μ i (x i) : ℝ) : ℂ) * F x‖ ≤
      ∑ y : {i : σ // i ∉ Set.range slot} → A,
        (∏ i : {i : σ // i ∉ Set.range slot}, μ i (y i)) * B y := by
  rw [finite_prior_selected_fubini slot μ F]
  apply norm_sum_le_of_le
  intro y _
  by_cases hz : (∏ i : {i : σ // i ∉ Set.range slot}, μ i (y i)) = 0
  · simp only [hz, Complex.ofReal_zero, zero_mul, norm_zero, le_refl]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Finset.prod_nonneg fun (i : {i : σ // i ∉ Set.range slot}) _ => hμ i (y i))]
    exact mul_le_mul_of_nonneg_left (hF y (fun (i : {i : σ // i ∉ Set.range slot}) =>
      Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i)))
      (Finset.prod_nonneg fun (i : {i : σ // i ∉ Set.range slot}) _ => hμ i (y i))


theorem finite_prior_selected_bound {σ J A : Type*}
    [Fintype σ] [Fintype J] [Fintype A]
    (slot : J ↪ σ) (μ : σ → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1) (F : (σ → A) → ℂ) (B : ℝ)
    (hF : ∀ y : {i : σ // i ∉ Set.range slot} → A,
      (∀ i : {i : σ // i ∉ Set.range slot}, μ i (y i) ≠ 0) →
      ‖∑ x : J → A, ((∏ j, μ (slot j) (x j) : ℝ) : ℂ) * F (joinBulkNonbulk slot x y)‖ ≤ B) :
    ‖∑ x : σ → A, ((∏ i, μ i (x i) : ℝ) : ℂ) * F x‖ ≤ B := by
  rw [finite_prior_selected_fubini slot μ F]
  calc
    _ ≤ ∑ y : {i : σ // i ∉ Set.range slot} → A, (∏ i : {i : σ // i ∉ Set.range slot}, μ i (y i)) * B := by
      apply norm_sum_le_of_le
      intro y _
      by_cases hz : (∏ i : {i : σ // i ∉ Set.range slot}, μ i (y i)) = 0
      · simp only [hz, Complex.ofReal_zero, zero_mul, norm_zero, le_refl]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (Finset.prod_nonneg fun (i : {i : σ // i ∉ Set.range slot}) _ => hμ i (y i))]
        exact mul_le_mul_of_nonneg_left (hF y (fun (i : {i : σ // i ∉ Set.range slot}) =>
          Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i)))
          (Finset.prod_nonneg fun (i : {i : σ // i ∉ Set.range slot}) _ => hμ i (y i))
    _ = B := by
      rw [← Finset.sum_mul, ← Fintype.prod_sum]
      simp only [hmass, Finset.prod_const_one, one_mul]

theorem original_prime_selected_bound {σ J : Type*} [Fintype σ] [Fintype J]
    (P : Finset ℕ) (Q : σ → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (slot : J ↪ σ) (F : (σ → P) → ℂ) (B : ℝ)
    (hF : ∀ y : {i : σ // i ∉ Set.range slot} → P,
      (∀ i : {i : σ // i ∉ Set.range slot}, (y i : ℕ) ∈ Q i) →
      ‖∑ x : J → P, ((∏ j, primeSubsetPrior P (Q (slot j)) (x j) : ℝ) : ℂ) *
        F (joinBulkNonbulk slot x y)‖ ≤ B) :
    ‖∑ x : σ → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) * F x‖ ≤ B := by
  apply finite_prior_selected_bound slot (fun i => primeSubsetPrior P (Q i))
    (fun i p => primeSubsetPrior_nonneg P (Q i) p)
    (fun i => primeSubsetPrior_mass P (Q i) (hQP i) (hQ i)) F B
  intro y hy
  exact hF y (fun (i : {i : σ // i ∉ Set.range slot}) => primeSubsetPrior_support P (Q i) (y i) (hy i))

theorem original_prime_selected_majorant {σ J : Type*} [Fintype σ] [Fintype J]
    (P : Finset ℕ) (Q : σ → Finset ℕ) (slot : J ↪ σ) (F : (σ → P) → ℂ)
    (B : ({i : σ // i ∉ Set.range slot} → P) → ℝ)
    (hF : ∀ y : {i : σ // i ∉ Set.range slot} → P,
      (∀ i : {i : σ // i ∉ Set.range slot}, (y i : ℕ) ∈ Q i) →
      ‖∑ x : J → P, ((∏ j, primeSubsetPrior P (Q (slot j)) (x j) : ℝ) : ℂ) *
        F (joinBulkNonbulk slot x y)‖ ≤ B y) :
    ‖∑ x : σ → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) * F x‖ ≤
      ∑ y : {i : σ // i ∉ Set.range slot} → P,
        (∏ i : {i : σ // i ∉ Set.range slot}, primeSubsetPrior P (Q i) (y i)) * B y := by
  apply finite_prior_selected_majorant slot (fun i => primeSubsetPrior P (Q i))
    (fun i p => primeSubsetPrior_nonneg P (Q i) p) F B
  intro y hy
  exact hF y (fun (i : {i : σ // i ∉ Set.range slot}) =>
    primeSubsetPrior_support P (Q i) (y i) (hy i))

theorem joinBulkNonbulk_eq_extend {σ J A : Type*} (slot : J ↪ σ)
    (bulk : J → A) (nonbulk : {i : σ // i ∉ Set.range slot} → A)
    (base : σ → A) (hbase : ∀ i : {i : σ // i ∉ Set.range slot}, base i = nonbulk i) :
    joinBulkNonbulk slot bulk nonbulk = Function.extend slot bulk base := by
  funext i
  by_cases hi : ∃ j, slot j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [joinBulkNonbulk_bulk, slot.injective.extend_apply]
  · rw [show joinBulkNonbulk slot bulk nonbulk i = nonbulk ⟨i, hi⟩ from
        joinBulkNonbulk_nonbulk slot bulk nonbulk ⟨i, hi⟩,
      Function.extend_apply' _ base i hi, hbase ⟨i, hi⟩]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledInitialPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def initialSurvivorEquiv {I : Type*} (role : I → CopyScheduleRole) :
    I ≃ {i : CopyScheduleVertex I 0 // CopyScheduleSurvives role 0 i} where
  toFun i := ⟨i, trivial⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem initialSurvivorPrimeFact {I : Type*} (role : I → CopyScheduleRole)
    (p : I → ℕ) [hp : ∀ i, Fact (p i).Prime] :
    ∀ i : {j : CopyScheduleVertex I 0 // CopyScheduleSurvives role 0 j}, Fact (p i.val).Prime :=
  fun i => hp i.val

theorem scheduledPrimePhase_zero {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (center : ∀ p : ℕ, ZMod p) (v : ℤ) :
    letI := initialSurvivorPrimeFact role p
    scheduledPrimePhase role χ g pivot initial 0 v (fun i => p i.val) center =
      directedPrimePhase p (fun i => χ i (p i)) (fun i => center (p i))
        (fun i => initial i v (p i)) g v := by
  let := initialSurvivorPrimeFact role p
  unfold scheduledPrimePhase
  have he := directedPrimePhase_equiv (initialSurvivorEquiv role)
    (fun i => p i.val) (fun i => χ (copyScheduleOrigin 0 i.val) (p i.val))
    (fun i => center (p i.val))
    (fun i => copyScheduleUnary χ g pivot initial 0 v i.val (p i.val))
    (fun i j => copyScheduleGraph g pivot 0 i.val j.val) v
  exact he.symm


theorem tupleGraphPhase_eq_regular_directed {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, NeZero (p i)] (χ : ∀ i, DirichletCharacter ℂ (p i))
    (t : ∀ i, ZMod (p i)) (v : ℤ) :
    tupleGraphPhase p χ t v = directedPrimePhase p χ t
      (fun i => regularUnary (χ i) (primitiveGaussPhase (χ i)) 1 (v : ZMod (p i)))
      initialCompleteGraph v := by
  rw [tupleGraphPhase_eq_directed]
  have hg : (initialDirectedGraph : I → I → ℤ) = initialCompleteGraph := by
    funext i j
    rfl
  rw [hg]
  congr 1
  funext i
  simp only [regularUnary, zpow_neg_one, MulChar.inv_apply_eq_inv']

theorem tupleGraphPhase_eq_scheduled {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I)
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (center : ∀ p : ℕ, ZMod p)
    (hκ : ∀ i, κ i (p i) = primitiveGaussPhase (χ i (p i))) (v : ℤ) :
    letI := initialSurvivorPrimeFact role p
    tupleGraphPhase p (fun i => χ i (p i)) (fun i => center (p i)) v =
      scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        0 v (fun i => p i.val) center := by
  let := initialSurvivorPrimeFact role p
  rw [scheduledPrimePhase_zero, tupleGraphPhase_eq_regular_directed]
  congr 1
  funext i
  simp only [initialRegularUnary, hκ]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatedTuplePoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap Classical

noncomputable def characterTupleSum {I : Type*} [Fintype I] (p : I → ℕ)
    (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q) (t : ∀ q : ℕ, ZMod q)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) : ℂ :=
  ∑' a : ℤ, (∏ i, χ i (p i) ((a : ZMod (p i)) - t (p i))) * ψ ((a : ℝ) / X)

theorem repeated_tuple_short_period {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, (p i).Prime) (X H R : ℝ) (hR : 0 < R)
    (hsmall : ∀ i, H * R < p i) (hprod : (∏ i, (p i : ℝ)) ≤ X * R)
    (i j : I) (hij : i ≠ j) (heq : p i = p j) :
    H < X / (∏ r ∈ sampledPrimeSet p, r : ℕ) := by
  let P := sampledPrimeSet p
  have hP : ∀ q ∈ P, q.Prime := by
    intro q hq
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp l
  have hmem (l : I) : p l ∈ P := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
  have hcount : 2 ≤ primeSlotCount p (p i) := by
    have hh : ({i, j} : Finset I) ⊆ Finset.univ.filter (fun l => p l = p i) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp
      · simp [heq]
    have hc := Finset.card_le_card hh
    simpa only [Finset.card_pair hij, primeSlotCount] using hc
  have hperiod : (p i) * (∏ r ∈ P, r) ≤ ∏ l, p l :=
    repeated_prime_period_bound p (fun l => (hp l).one_lt.le) (hmem i) hcount
  have hpos : (0 : ℝ) < (∏ r ∈ P, r : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun r hr => (hP r hr).pos)
  have hupper : (p i : ℝ) * (∏ r ∈ P, r : ℕ) ≤ X * R := by
    have hh : (p i : ℝ) * (∏ r ∈ P, r : ℕ) ≤ (∏ l, p l : ℕ) := by exact_mod_cast hperiod
    exact hh.trans (by simpa only [Nat.cast_prod] using hprod)
  have hshort : H < X / (∏ r ∈ P, r : ℕ) := by
    rw [lt_div_iff₀ hpos]
    have hh := mul_lt_mul_of_pos_right (hsmall i) hpos
    have hr : (H * (∏ r ∈ P, r : ℕ)) * R < X * R := by nlinarith
    exact (mul_lt_mul_iff_left₀ hR).mp hr
  exact hshort

theorem repeated_tuple_singleton_zero {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q) (t : ∀ q : ℕ, ZMod q)
    (ψ : 𝓢(ℝ, ℂ)) (X H R : ℝ) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ i, H * R < p i) (hprod : (∏ i, (p i : ℝ)) ≤ X * R)
    (i j : I) (hij : i ≠ j) (heq : p i = p j)
    (k : I) (hk : ∀ l, p l = p k → l = k) (hχ : χ k (p k) ≠ 1) :
    characterTupleSum p χ t ψ X = 0 := by
  let P := sampledPrimeSet p
  have hP : ∀ q ∈ P, q.Prime := by
    intro q hq
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp l
  have hmem (l : I) : p l ∈ P := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
  let q : I → P := fun l => ⟨p l, hmem l⟩
  have hshort := repeated_tuple_short_period p hp X H R hR hsmall hprod i j hij heq
  have hshort' : H < X / (∏ r : P, (r : ℕ)) := by
    have he : (∏ r : P, (r : ℕ)) = ∏ r ∈ P, r := Finset.prod_coe_sort P (fun r : ℕ => r)
    rw [he]
    exact hshort
  exact grouped_singleton_poisson_zero P hP q χ t k
    (fun l h => hk l (congrArg Subtype.val h)) hχ ψ X H hX hshort' hsupp

theorem repeated_tuple_sum_bound {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q) (t : ∀ q : ℕ, ZMod q)
    (ψ : 𝓢(ℝ, ℂ)) (X H R : ℝ) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ i, H * R < p i) (hprod : (∏ i, (p i : ℝ)) ≤ X * R)
    (i j : I) (hij : i ≠ j) (heq : p i = p j) :
    ‖characterTupleSum p χ t ψ X‖ ≤ X * ‖𝓕 ψ 0‖ := by
  let P := sampledPrimeSet p
  have hP : ∀ q ∈ P, q.Prime := by
    intro q hq
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp l
  have hmem (l : I) : p l ∈ P := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
  let q : I → P := fun l => ⟨p l, hmem l⟩
  let v : P → ℕ := fun r => r
  let : ∀ r : P, NeZero (r : ℕ) := fun r => ⟨(hP r r.property).ne_zero⟩
  let : NeZero (∏ r : P, (r : ℕ)) :=
    ⟨(Finset.prod_pos (s := Finset.univ) (f := fun r : P => (r : ℕ))
      (fun r _ => (hP r r.property).pos)).ne'⟩
  have hc : Pairwise (fun a b : P => (a : ℕ).Coprime (b : ℕ)) :=
    fun a b hab => (Nat.coprime_primes (hP a a.property) (hP b b.property)).mpr
      (fun h => hab (Subtype.ext h))
  let F := tupleCRTFunction v hc (groupedSlotValue P q χ t)
  have hF (a : ZMod (∏ r : P, (r : ℕ))) : ‖F a‖ ≤ 1 := by
    dsimp [F, tupleCRTFunction, groupedSlotValue]
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun r _ => norm_nonneg _)
    intro r _
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun l _ => norm_nonneg _) (fun l _ => (χ l r).norm_le_one _)
  have hshort : H < X / (∏ r : P, (r : ℕ)) := by
    have hs := repeated_tuple_short_period p hp X H R hR hsmall hprod i j hij heq
    have he : (∏ r : P, (r : ℕ)) = ∏ r ∈ P, r := Finset.prod_coe_sort P (fun r : ℕ => r)
    rw [he]
    exact hs
  have hb := short_period_character_sum_bound F hF ψ X H hX hshort hsupp
  simpa only [F, tupleCRTFunction_intCast, groupedSlotValue_product, characterTupleSum] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordCopyCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def wordCopyEquiv (A : Type*) (k m : ℕ) :
    (((Fin k → A) × (Fin m → A)) × ((Fin k → A) × (Fin m → A))) ≃
      (Fin ((k + m) + (k + m)) → A) :=
  ((Fin.appendEquiv k m).prodCongr (Fin.appendEquiv k m)).trans
    (Fin.appendEquiv (k + m) (k + m))

theorem map_fin_append {A B : Type*} {k m : ℕ} (f : A → B)
    (x : Fin k → A) (y : Fin m → A) :
    Fin.append (f ∘ x) (f ∘ y) = f ∘ Fin.append x y := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin m ≃ Fin (k + m)).surjective i
  cases j with
  | inl j => simp only [finSumFinEquiv_apply_left, Fin.append_left, Function.comp_apply]
  | inr j => simp only [finSumFinEquiv_apply_right, Fin.append_right, Function.comp_apply]

theorem wordCopyEquiv_map {A B : Type*} {k m : ℕ} (f : A → B)
    (z : ((Fin k → A) × (Fin m → A)) × ((Fin k → A) × (Fin m → A))) :
    wordCopyEquiv B k m ((f ∘ z.1.1, f ∘ z.1.2), (f ∘ z.2.1, f ∘ z.2.2)) =
      f ∘ wordCopyEquiv A k m z := by
  change Fin.append (Fin.append (f ∘ z.1.1) (f ∘ z.1.2))
    (Fin.append (f ∘ z.2.1) (f ∘ z.2.2)) = f ∘ Fin.append (Fin.append z.1.1 z.1.2) (Fin.append z.2.1 z.2.2)
  rw [map_fin_append, map_fin_append, map_fin_append]

theorem productPrior_append {A : Type*} {k m : ℕ}
    (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ) (x : Fin k → A) (y : Fin m → A) :
    productPrior (Fin.append μ ν) (Fin.append x y) = productPrior μ x * productPrior ν y := by
  simp only [productPrior, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem wordCopyPrior {A : Type*} {k m : ℕ}
    (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (z : ((Fin k → A) × (Fin m → A)) × ((Fin k → A) × (Fin m → A))) :
    productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) (wordCopyEquiv A k m z) =
      jointWordPrior μ ν z.1 * jointWordPrior μ ν z.2 := by
  change productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν))
    (Fin.append (Fin.append z.1.1 z.1.2) (Fin.append z.2.1 z.2.2)) = _
  rw [productPrior_append, productPrior_append, productPrior_append]
  rfl

noncomputable def wordCopyCharacter (k m : ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) :
    Fin ((k + m) + (k + m)) → ∀ p : ℕ, DirichletCharacter ℂ p :=
  Fin.append (fun _ p => χ p) (fun _ p => (χ p)⁻¹)

theorem wordCopyCharacter_product {k m : ℕ}
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p) (a : ℤ)
    (z : ((Fin k → ℕ) × (Fin m → ℕ)) × ((Fin k → ℕ) × (Fin m → ℕ))) :
    (∏ i, wordCopyCharacter k m χ i (wordCopyEquiv ℕ k m z i)
      ((a : ZMod (wordCopyEquiv ℕ k m z i)) - t (wordCopyEquiv ℕ k m z i))) =
      ((∏ i, χ (z.1.1 i) ((a : ZMod (z.1.1 i)) - t (z.1.1 i))) *
        (∏ i, χ (z.1.2 i) ((a : ZMod (z.1.2 i)) - t (z.1.2 i)))) *
      conj ((∏ i, χ (z.2.1 i) ((a : ZMod (z.2.1 i)) - t (z.2.1 i))) *
        (∏ i, χ (z.2.2 i) ((a : ZMod (z.2.2 i)) - t (z.2.2 i)))) := by
  let f (p : ℕ) := χ p ((a : ZMod p) - t p)
  let u := wordCopyEquiv ℕ k m z
  have he : (∏ i, wordCopyCharacter k m χ i (u i) ((a : ZMod (u i)) - t (u i))) =
      ∏ i, Fin.append (fun _ : Fin (k + m) => f) (fun _ : Fin (k + m) => conj ∘ f) i (u i) := by
    apply Finset.prod_congr rfl
    intro i _
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [wordCopyCharacter, Fin.append_left]
      rfl
    · simp only [wordCopyCharacter, Fin.append_right]
      exact (MulChar.star_apply' (χ _) _).symm
  rw [he]
  change (∏ i, Fin.append (fun _ : Fin (k + m) => f) (fun _ : Fin (k + m) => conj ∘ f) i
    (Fin.append (Fin.append z.1.1 z.1.2) (Fin.append z.2.1 z.2.2) i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply, map_mul, map_prod]
  rfl

theorem wordCopyAmplitude {B : Type*} {k m : ℕ}
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p) (a : ℤ)
    (bin : (Fin k → ℕ) → B) (b : B)
    (z : ((Fin k → ℕ) × (Fin m → ℕ)) × ((Fin k → ℕ) × (Fin m → ℕ))) :
    jointWordAmplitude (fun _ p => χ p ((a : ZMod p) - t p))
        (fun _ p => χ p ((a : ZMod p) - t p)) bin b z.1 *
      conj (jointWordAmplitude (fun _ p => χ p ((a : ZMod p) - t p))
        (fun _ p => χ p ((a : ZMod p) - t p)) bin b z.2) =
      if bin z.1.1 = b ∧ bin z.2.1 = b then
        ∏ i, wordCopyCharacter k m χ i (wordCopyEquiv ℕ k m z i)
          ((a : ZMod (wordCopyEquiv ℕ k m z i)) - t (wordCopyEquiv ℕ k m z i))
      else 0 := by
  by_cases h₁ : bin z.1.1 = b <;> by_cases h₂ : bin z.2.1 = b
  · simp only [jointWordAmplitude, h₁, h₂, ite_true, and_self]
    exact (wordCopyCharacter_product χ t a z).symm
  · simp [jointWordAmplitude, h₁, h₂]
  · simp [jointWordAmplitude, h₁, h₂]
  · simp [jointWordAmplitude, h₁, h₂]

theorem wordCopyAmplitude_map {A B : Type*} {k m : ℕ} (v : A → ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p) (a : ℤ)
    (bin : (Fin k → A) → B) (b : B)
    (z : ((Fin k → A) × (Fin m → A)) × ((Fin k → A) × (Fin m → A))) :
    jointWordAmplitude (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p)))
        (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p))) bin b z.1 *
      conj (jointWordAmplitude (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p)))
        (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p))) bin b z.2) =
      if bin z.1.1 = b ∧ bin z.2.1 = b then
        ∏ i, wordCopyCharacter k m χ i (v (wordCopyEquiv A k m z i))
          ((a : ZMod (v (wordCopyEquiv A k m z i))) - t (v (wordCopyEquiv A k m z i)))
      else 0 := by
  by_cases h₁ : bin z.1.1 = b <;> by_cases h₂ : bin z.2.1 = b
  · simp only [jointWordAmplitude, h₁, h₂, ite_true, and_self]
    have hh := wordCopyCharacter_product χ t a
      ((v ∘ z.1.1, v ∘ z.1.2), (v ∘ z.2.1, v ∘ z.2.2))
    rw [wordCopyEquiv_map] at hh
    simpa only [Function.comp_apply] using hh.symm
  · simp [jointWordAmplitude, h₁, h₂]
  · simp [jointWordAmplitude, h₁, h₂]
  · simp [jointWordAmplitude, h₁, h₂]

theorem wordCopyCharacter_ne_one {k m : ℕ}
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (p : ℕ) (hχ : χ p ≠ 1)
    (i : Fin ((k + m) + (k + m))) : wordCopyCharacter k m χ i p ≠ 1 := by
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin (k + m) ⊕ Fin (k + m) ≃
    Fin ((k + m) + (k + m))).surjective i
  cases j with
  | inl j => simpa only [finSumFinEquiv_apply_left, wordCopyCharacter, Fin.append_left] using hχ
  | inr j => simpa only [finSumFinEquiv_apply_right, wordCopyCharacter, Fin.append_right,
      ne_eq, inv_eq_one] using hχ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordCharacterStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap ComplexConjugate Classical

theorem bounded_schwartz_mul_summable (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (F : ℤ → ℂ) (hF : ∀ a, ‖F a‖ ≤ 1) :
    Summable (fun a : ℤ => F a * ψ ((a : ℝ) / X)) := by
  have hs : Summable (fun a : ℤ => ‖ψ ((a : ℝ) / X)‖) := by
    simpa only [positiveDilate_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (positiveDilate ψ X⁻¹ (inv_pos.mpr hX))
  apply Summable.of_norm_bounded hs
  intro a
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hF a)

theorem characterTupleSum_re {I : Type*} [Fintype I] (p : I → ℕ)
    (χ : I → ∀ q : ℕ, DirichletCharacter ℂ q) (t : ∀ q : ℕ, ZMod q)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) (hψ : ∀ x, (ψ x).im = 0) :
    (characterTupleSum p χ t ψ X).re = ∑' a : ℤ, (ψ ((a : ℝ) / X)).re *
      (∏ i, χ i (p i) ((a : ZMod (p i)) - t (p i))).re := by
  have hs := bounded_schwartz_mul_summable ψ X hX
    (fun a => ∏ i, χ i (p i) ((a : ZMod (p i)) - t (p i)))
    (fun a => by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => (χ i (p i)).norm_le_one _))
  change Complex.reCLM (∑' a : ℤ, _ * ψ ((a : ℝ) / X)) = _
  rw [Complex.reCLM.map_tsum hs]
  apply tsum_congr
  intro a
  simp only [Complex.reCLM_apply, Complex.mul_re, hψ, mul_zero, sub_zero]
  ring

set_option maxHeartbeats 2000000 in
theorem wordCopyCorrelation_tsum {A B : Type*} {k m : ℕ} (v : A → ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) (hψ : ∀ x, (ψ x).im = 0)
    (bin : (Fin k → A) → B) (b : B)
    (z : ((Fin k → A) × (Fin m → A)) × ((Fin k → A) × (Fin m → A))) :
    (∑' a : ℤ, (ψ ((a : ℝ) / X)).re *
      (jointWordAmplitude (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p)))
          (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p))) bin b z.1 *
        conj (jointWordAmplitude (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p)))
          (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p))) bin b z.2)).re) =
      if bin z.1.1 = b ∧ bin z.2.1 = b then
        (characterTupleSum (v ∘ wordCopyEquiv A k m z) (wordCopyCharacter k m χ) t ψ X).re
      else 0 := by
  simp_rw [wordCopyAmplitude_map]
  by_cases hz : bin z.1.1 = b ∧ bin z.2.1 = b
  · simp only [hz]
    exact (characterTupleSum_re (v ∘ wordCopyEquiv A k m z)
      (wordCopyCharacter k m χ) t ψ X hX hψ).symm
  · simp [hz]

noncomputable def wordCharacterMean {A B : Type*} [Fintype A] {k m : ℕ}
    (v : A → ℕ) (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (bin : (Fin k → A) → B) (b : B) : ℂ :=
  ∑ x, if bin ((wordCopyEquiv A k m).symm x).1.1 = b ∧
      bin ((wordCopyEquiv A k m).symm x).2.1 = b then
    (productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x : ℂ) *
      characterTupleSum (v ∘ x) (wordCopyCharacter k m χ) t ψ X else 0

theorem word_statistic_eq_character_mean {A B : Type*} [Fintype A] {k m : ℕ}
    (v : A → ℕ) (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) (hψ : ∀ x, (ψ x).im = 0)
    (bin : (Fin k → A) → B) (b : B) :
    (∑' a : ℤ, wordStatisticTerm ψ X
      (fun a => binnedWordAverage μ (fun _ p => χ (v p) ((a : ZMod (v p)) - t (v p))) bin b)
      (fun i a => ∑ p, (ν i p : ℂ) * χ (v p) ((a : ZMod (v p)) - t (v p))) a) =
      (wordCharacterMean v μ ν χ t ψ X bin b).re := by
  rw [word_statistic_tsum_double_expansion ψ X hX μ ν]
  · conv_lhs =>
      enter [2, z, 2, z', 2]
      rw [wordCopyCorrelation_tsum v χ t ψ X hX hψ bin b (z, z')]
    unfold wordCharacterMean
    rw [← (wordCopyEquiv A k m).sum_comp]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro z' _
    rw [Equiv.symm_apply_apply, wordCopyPrior]
    by_cases h : bin z.1 = b ∧ bin z'.1 = b
    · simp [h, Complex.mul_re]
    · simp [h]
  · exact fun a i p => (χ (v p)).norm_le_one _
  · exact fun a i p => (χ (v p)).norm_le_one _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeWordInitialStatistic.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem prime_word_fixed_bin_statistic {B : Type*}
    (k nc : ℕ) (P : Finset ℕ) (Q : Fin k → Finset ℕ) (R : Fin nc → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hR : ∀ i, R i ⊆ P)
    (hQmass : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (hRmass : ∀ i, (∑ p ∈ R i, (p : ℝ)⁻¹) ≠ 0)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (E : Finset ℤ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (bin : (Fin k → P) → B) (b : B) (c ρ γ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hword : ∀ a ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((a : ZMod p) - t p)) bin b‖)
    (hcell : ∀ a ∈ E, ∀ i, γ ≤
      (∑ p : P, (primeSubsetPrior P (R i) p : ℂ) * χ p ((a : ZMod p) - t p)).re) :
    (E.card : ℝ) * (c * ρ ^ 2 * γ ^ (2 * nc)) ≤
      (wordCharacterMean Subtype.val (fun i => primeSubsetPrior P (Q i))
        (fun i => primeSubsetPrior P (R i)) χ t ψ X bin b).re := by
  let μ := fun i => primeSubsetPrior P (Q i)
  let ν := fun i => primeSubsetPrior P (R i)
  have hnorm (i : Fin nc) (a : ℤ) :
      ‖∑ p : P, (ν i p : ℂ) * χ p ((a : ZMod p) - t p)‖ ≤ 1 := by
    calc
      _ ≤ ∑ p : P, ‖(ν i p : ℂ) * χ p ((a : ZMod p) - t p)‖ := norm_sum_le _ _
      _ ≤ ∑ p : P, ν i p := by
        apply Finset.sum_le_sum
        intro p _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (primeSubsetPrior_nonneg _ _ _)]
        exact mul_le_of_le_one_right (primeSubsetPrior_nonneg _ _ _) ((χ p).norm_le_one _)
      _ = 1 := primeSubsetPrior_mass P (R i) (hR i) (hRmass i)
  have hG (a : ℤ) : ‖binnedWordAverage μ
      (fun _ p => χ p ((a : ZMod p) - t p)) bin b‖ ≤ 1 :=
    binnedWordAverage_norm_le_one μ _ bin b
      (fun i p => primeSubsetPrior_nonneg _ _ _)
      (fun i => primeSubsetPrior_mass P (Q i) (hQ i) (hQmass i))
      (fun i p => (χ p).norm_le_one _)
  have hl := wordStatistic_lower ψ X hX
    (fun a => binnedWordAverage μ (fun _ p => χ p ((a : ZMod p) - t p)) bin b)
    (fun i a => ∑ p : P, (ν i p : ℂ) * χ p ((a : ZMod p) - t p)) E
    hψ hG hnorm c ρ γ hρ hγ hcE hword
    (fun a ha i => (hcell a ha i).trans (Complex.re_le_norm _))
  rw [word_statistic_eq_character_mean Subtype.val μ ν χ t ψ X hX hreal bin b] at hl
  exact hl

theorem prime_word_fixed_bin_statistic_norm {B : Type*}
    (k nc : ℕ) (P : Finset ℕ) (Q : Fin k → Finset ℕ) (R : Fin nc → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hR : ∀ i, R i ⊆ P)
    (hQmass : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (hRmass : ∀ i, (∑ p ∈ R i, (p : ℝ)⁻¹) ≠ 0)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (E : Finset ℤ) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (bin : (Fin k → P) → B) (b : B) (c ρ γ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hword : ∀ a ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((a : ZMod p) - t p)) bin b‖)
    (hcell : ∀ a ∈ E, ∀ i, γ ≤
      ‖∑ p : P, (primeSubsetPrior P (R i) p : ℂ) * χ p ((a : ZMod p) - t p)‖) :
    (E.card : ℝ) * (c * ρ ^ 2 * γ ^ (2 * nc)) ≤
      (wordCharacterMean Subtype.val (fun i => primeSubsetPrior P (Q i))
        (fun i => primeSubsetPrior P (R i)) χ t ψ X bin b).re := by
  let μ := fun i => primeSubsetPrior P (Q i)
  let ν := fun i => primeSubsetPrior P (R i)
  have hnorm (i : Fin nc) (a : ℤ) :
      ‖∑ p : P, (ν i p : ℂ) * χ p ((a : ZMod p) - t p)‖ ≤ 1 := by
    calc
      _ ≤ ∑ p : P, ‖(ν i p : ℂ) * χ p ((a : ZMod p) - t p)‖ := norm_sum_le _ _
      _ ≤ ∑ p : P, ν i p := by
        apply Finset.sum_le_sum
        intro p _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (primeSubsetPrior_nonneg _ _ _)]
        exact mul_le_of_le_one_right (primeSubsetPrior_nonneg _ _ _) ((χ p).norm_le_one _)
      _ = 1 := primeSubsetPrior_mass P (R i) (hR i) (hRmass i)
  have hG (a : ℤ) : ‖binnedWordAverage μ
      (fun _ p => χ p ((a : ZMod p) - t p)) bin b‖ ≤ 1 :=
    binnedWordAverage_norm_le_one μ _ bin b
      (fun i p => primeSubsetPrior_nonneg _ _ _)
      (fun i => primeSubsetPrior_mass P (Q i) (hQ i) (hQmass i))
      (fun i p => (χ p).norm_le_one _)
  have hl := wordStatistic_lower ψ X hX
    (fun a => binnedWordAverage μ (fun _ p => χ p ((a : ZMod p) - t p)) bin b)
    (fun i a => ∑ p : P, (ν i p : ℂ) * χ p ((a : ZMod p) - t p)) E
    hψ hG hnorm c ρ γ hρ hγ hcE hword
    hcell
  rw [word_statistic_eq_character_mean Subtype.val μ ν χ t ψ X hX hreal bin b] at hl
  exact hl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FullAtomFourierEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem normalizedFourier_window_square_exp_le (ψ : 𝓢(ℝ, ℂ))
    (X M v lo hi Δ C K : ℝ) (hX : 0 < X)
    (hlo : Real.exp (Δ - C) ≤ lo)
    (hψ : SchwartzMap.seminorm ℝ 0 0 ψ ≤ Real.exp K) :
    ‖(if M / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile ψ v (M / X)‖ ^ 2 ≤
      Real.exp (-Δ + (C + 2 * K)) := by
  by_cases hm : M / X ∈ Set.Icc lo hi
  · have hMX : X * Real.exp (Δ - C) ≤ M := by
      simpa only [mul_comm] using (le_div_iff₀ hX).mp (hlo.trans hm.1)
    have hM : 0 < M := lt_of_lt_of_le (mul_pos hX (Real.exp_pos _)) hMX
    simp only [hm, ite_true, one_mul]
    rw [normalizedFourierProfile_original ψ X M v hX.ne' hM.ne']
    exact archimedeanLeafFactor_square_exp_le X M v 1 Δ C K ψ
      (by norm_num) (fun u => ((schwartz_profile_bounds ψ).1 u).trans hψ)
      (fun _ => ⟨hM, hMX⟩)
  · simp only [hm, ite_false, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (Real.exp_pos _).le


theorem fullAtomFourierWeight_square_exp_le {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi Δ C K : ℝ) (hX : 0 < X)
    (hlo : Real.exp (Δ - C) ≤ lo)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n) :
    ‖fullAtomTransferWeight role childBound pivotBound ranges
        (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
          normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X))
        n x t‖ ^ 2 ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) := by
  apply fullAtomTransferWeight_square_exp_le role childBound pivotBound ranges _ Δ (C + 2 * K)
  intro τ v
  exact normalizedFourier_window_square_exp_le (𝓕 ψ) X (scheduleAtomTotal role τ)
    v lo hi Δ C K hX hlo hψ

theorem groupedFullCoprimeFourierWeight_square_exp_le {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi Δ C K : ℝ) (hX : 0 < X)
    (hlo : Real.exp (Δ - C) ≤ lo)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (t : FrequencyTree ℤ n) (q : V → ℕ) :
    ‖groupedFullCoprimeFourierWeight role n words childBound pivotBound ranges ψ X lo hi t q‖ ^ 2 ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) := by
  rw [groupedFullCoprimeFourierWeight_atom]
  exact fullAtomFourierWeight_square_exp_le role childBound pivotBound ranges
    ψ X lo hi Δ C K hX hlo hψ n _ t

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FullWeightFrequencies.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem fullAtomTransferWeight_all_frequencies_ne_zero {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hw : fullAtomTransferWeight role childBound pivotBound ranges leaf n x t ≠ 0) :
    ∀ s ∈ allFrequencyList n t, s ≠ 0 := by
  induction n with
  | zero =>
    intro s hs
    have he : s = t := by simpa only [allFrequencyList, List.mem_singleton] using hs
    subst s
    intro ht
    subst t
    exact hw (hzero x)
  | succ n ih =>
    obtain ⟨hg, P, hP, _, _⟩ := fullAtomTransferWeight_support role childBound pivotBound ranges leaf
      (n + 1) x t hw
    have hr := ((fullAtomWeightGuard_node role childBound pivotBound ranges n x t P hP).mp hg).1
    rw [fullAtomTransferWeight_node role childBound pivotBound ranges leaf n x t P hP,
      ite_eq_left hr] at hw
    obtain ⟨hL, hR⟩ := mul_ne_zero_iff.mp hw
    have hR' : fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (reverseCopyLabelMap role n false P x) t.2.2 ≠ 0 := by
      intro hz
      exact hR (by rw [hz, map_zero])
    intro s hs
    rcases List.mem_cons.mp hs with he | hs
    · exact he ▸ hP.root_ne_zero
    · rcases List.mem_append.mp hs with hs | hs
      · exact ih _ t.2.1 hL s hs
      · exact ih _ t.2.2 hR' s hs


theorem fullAtomFourierWeight_zero_frequency {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hX : 0 < X) (hlo : 1 < X * lo)
    (x : CopyScheduleAtoms role 0 → ℕ) :
    fullAtomTransferWeight role childBound pivotBound ranges
      (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X))
      0 x (0 : ℤ) = 0 := by
  by_contra hw
  have hu := (fullAtomTransferWeight_top_support role childBound pivotBound ranges _ 0 x (0 : ℤ) hw).2
  have hx (i) : x i = 1 := by simpa only [frequencyRoot, Int.natAbs_zero, Nat.coprime_zero_right] using hu i
  have ht : scheduleAtomTotal role ⟨0, x⟩ = 1 := by
    simp only [scheduleAtomTotal, hx, Finset.prod_const_one]
  have hm : ¬ (scheduleAtomTotal role ⟨0, x⟩ : ℝ) / X ∈ Set.Icc lo hi := by
    intro hm
    have h := (le_div_iff₀ hX).mp hm.1
    rw [ht, Nat.cast_one] at h
    nlinarith
  apply hw
  unfold fullAtomTransferWeight
  split_ifs
  · simp only [recursiveTransferWeight, hm, ite_false, zero_mul]
  · rfl

theorem fullAtomFourierWeight_all_frequencies_ne_zero {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hX : 0 < X) (hlo : 1 < X * lo)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hw : fullAtomTransferWeight role childBound pivotBound ranges
      (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) n x t ≠ 0) :
    ∀ s ∈ allFrequencyList n t, s ≠ 0 := by
  exact fullAtomTransferWeight_all_frequencies_ne_zero role childBound pivotBound ranges _
    (fullAtomFourierWeight_zero_frequency role childBound pivotBound ranges ψ X lo hi hX hlo) n x t hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeDiagonalMatching.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

theorem pivotDiagonal_fintype_eq {A : Type*} (F G : Fintype A)
    (L : A → ℕ) (v : A → ℤ) (c : A → ℂ) :
    @pivotDiagonal A F L v c = @pivotDiagonal A G L v c := by
  cases Subsingleton.elim F G
  rfl

noncomputable def primePermutationCorrelation {H D : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (v : D → ℤ) (c : ((H → P) × D) → ℂ) : ℂ :=
  ∑ e : Equiv.Perm H, ∑ l : H → P, ∑ d : D, ∑ d' : D,
    if v d = v d' then c (l, d) * conj (c (l ∘ e.symm, d')) else 0

theorem primePermutationCorrelation_congr {H D : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (v : D → ℤ) (c c' : ((H → P) × D) → ℂ)
    (h : ∀ (e : Equiv.Perm H) l d d', v d = v d' →
      c (l, d) * conj (c (l ∘ e.symm, d')) = c' (l, d) * conj (c' (l ∘ e.symm, d'))) :
    primePermutationCorrelation P v c = primePermutationCorrelation P v c' := by
  unfold primePermutationCorrelation
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro d' _
  split_ifs with he
  · exact h e l d d' he
  · rfl

theorem prime_pivotDiagonal_matching {A H : Type*} [Fintype A] [Fintype H]
    (p : A → H → ℕ) (hp : ∀ a h, (p a h).Prime) (v : A → ℤ) (c : A → ℂ)
    (hinj : ∀ a, c a ≠ 0 → Function.Injective (p a))
    (hv : ∀ a, c a ≠ 0 → v a ≠ 0)
    (hsmall : ∀ a, c a ≠ 0 → ∀ h, (v a).natAbs < p a h) :
    pivotDiagonal (fun a => ∏ h, p a h) v c =
      ∑ a, ∑ b, ∑ e : Equiv.Perm H,
        if v a = v b ∧ ∀ h, p a h = p b (e h) then c a * conj (c b) else 0 := by
  unfold pivotDiagonal
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : c a = 0
  · simp [ha]
  by_cases hb : c b = 0
  · simp [hb]
  have he := pivot_zero_numerator_iff (∏ h, p a h) (∏ h, p b h)
    (Finset.prod_pos (fun h _ => (hp a h).pos)) (v a) (v b) (hv a ha) (hv b hb)
    (fun q hq hd => by
      obtain ⟨h, rfl⟩ := prime_dvd_prime_product (p a) (hp a) q hq hd
      exact hsmall a ha h)
    (fun q hq hd => by
      obtain ⟨h, rfl⟩ := prime_dvd_prime_product (p b) (hp b) q hq hd
      exact hsmall b hb h)
  simp only [he]
  by_cases hab : v a = v b
  · simp only [hab, and_true, true_and]
    exact prime_product_matching_sum (p a) (p b) (hp a) (hp b) (hinj a ha) (hinj b hb) _
  · simp [hab]

theorem prime_pivotDiagonal_permutations {H D : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (v : D → ℤ)
    (c : ((H → P) × D) → ℂ)
    (hinj : ∀ a, c a ≠ 0 → Function.Injective (fun h => (a.1 h : ℕ)))
    (hv : ∀ a, c a ≠ 0 → v a.2 ≠ 0)
    (hsmall : ∀ a, c a ≠ 0 → ∀ h, (v a.2).natAbs < (a.1 h : ℕ)) :
    pivotDiagonal (fun a => ∏ h, (a.1 h : ℕ)) (fun a => v a.2) c =
      ∑ e : Equiv.Perm H, ∑ l : H → P, ∑ d : D, ∑ d' : D,
        if v d = v d' then c (l, d) * conj (c (l ∘ e.symm, d')) else 0 := by
  rw [prime_pivotDiagonal_matching (fun a h => (a.1 h : ℕ))
    (fun a h => hP _ (a.1 h).property) (fun a => v a.2) c hinj hv hsmall]
  calc
    _ = ∑ e : Equiv.Perm H, ∑ a, ∑ b,
        if v a.2 = v b.2 ∧ ∀ h, (a.1 h : ℕ) = (b.1 (e h) : ℕ)
          then c a * conj (c b) else 0 := by
      calc
        _ = ∑ a, ∑ e : Equiv.Perm H, ∑ b,
            if v a.2 = v b.2 ∧ ∀ h, (a.1 h : ℕ) = (b.1 (e h) : ℕ)
              then c a * conj (c b) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro d _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d' _
      rw [Finset.sum_eq_single (l ∘ e.symm)]
      · simp
      · intro r _ hne
        have hn : ¬ ∀ h, (l h : ℕ) = (r (e h) : ℕ) := by
          intro he
          apply hne
          funext h
          apply Subtype.ext
          simpa only [e.apply_symm_apply, Function.comp_apply] using (he (e.symm h)).symm
        simp only [hn, and_false, ite_false]
      · simp

theorem prime_pivotDiagonal_eq_correlation {H D : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (v : D → ℤ)
    (c : ((H → P) × D) → ℂ)
    (hinj : ∀ a, c a ≠ 0 → Function.Injective (fun h => (a.1 h : ℕ)))
    (hv : ∀ a, c a ≠ 0 → v a.2 ≠ 0)
    (hsmall : ∀ a, c a ≠ 0 → ∀ h, (v a.2).natAbs < (a.1 h : ℕ)) :
    pivotDiagonal (fun a => ∏ h, (a.1 h : ℕ)) (fun a => v a.2) c =
      primePermutationCorrelation P v c :=
  prime_pivotDiagonal_permutations P hP v c hinj hv hsmall

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedAdditiveMatching.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

section

variable {H Y : Type*} [Fintype H] [Fintype Y]
variable (L : H → ℕ) (U : Y → ℕ)
variable [∀ h, Fact (L h).Prime] [∀ y, Fact (U y).Prime]

theorem retainedAdditiveBranch_equiv (e : Equiv.Perm H)
    (center : ∀ p : ℕ, ZMod p) (M : ℕ) (v : ℤ) :
    retainedAdditiveBranch (fun h => L (e h)) U center M v =
      retainedAdditiveBranch L U center M v := by
  unfold retainedAdditiveBranch
  simp_rw [tupleCofactor_equiv e L (fun h => (Fact.out : (L h).Prime).ne_zero), Equiv.prod_comp e L]
  rw [Equiv.prod_comp e (fun h => (ZMod.stdAddChar
    (center (L h) * ((v : ZMod (L h)) /
      ((M * (tupleCofactor L h * ∏ y, U y) : ℕ) : ZMod (L h)))) : ℂ))]

theorem retainedAdditiveBranch_norm (center : ∀ p : ℕ, ZMod p) (M : ℕ) (v : ℤ) :
    ‖retainedAdditiveBranch L U center M v‖ = 1 := by
  simp only [retainedAdditiveBranch, norm_mul, norm_prod,
    ZMod.stdAddChar_apply, Circle.norm_coe, Finset.prod_const_one, mul_one]

theorem retained_additive_matching_cancel (e : Equiv.Perm H)
    (center : ∀ p : ℕ, ZMod p) (M : ℕ) (v : ℤ) (W W' : ℂ) :
    (retainedAdditiveBranch L U center M v * W) *
      conj (retainedAdditiveBranch (fun h => L (e h)) U center M v * W') = W * conj W' := by
  rw [retainedAdditiveBranch_equiv, map_mul]
  have hn : retainedAdditiveBranch L U center M v *
      conj (retainedAdditiveBranch L U center M v) = 1 := by
    rw [Complex.mul_conj', retainedAdditiveBranch_norm]
    norm_num
  calc
    _ = (retainedAdditiveBranch L U center M v * conj (retainedAdditiveBranch L U center M v)) *
        (W * conj W') := by ring
    _ = _ := by rw [hn, one_mul]


theorem retainedPrimePhase_matching (e : Equiv.Perm H)
    (center : ∀ p : ℕ, ZMod p)
    (χH χH' : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY χY' : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b b' : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νH νH' : H → ℂ) (νY νY' : Y → ℂ) (M : ℕ) (v : ℤ) (W W' : ℂ) :
    (W * retainedPrimePhase L U center χH χY b νH νY M v) *
      conj (W' * retainedPrimePhase (fun h => L (e h)) U center χH' χY' b' νH' νY' M v) =
    (W * retainedCharacterBranch L U χH χY b νH νY M) *
      conj (W' * retainedCharacterBranch (fun h => L (e h)) U χH' χY' b' νH' νY' M) := by
  unfold retainedPrimePhase
  calc
    _ = (retainedAdditiveBranch L U center M v *
          (W * retainedCharacterBranch L U χH χY b νH νY M)) *
        conj (retainedAdditiveBranch (fun h => L (e h)) U center M v *
          (W' * retainedCharacterBranch (fun h => L (e h)) U χH' χY' b' νH' νY' M)) := by
      simp only [map_mul]
      ring
    _ = _ := retained_additive_matching_cancel L U e center M v _ _

end

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteMatchedPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem finite_enumeration_sum {A M : Type*} [AddCommMonoid M]
    (F G : Fintype A) (f : A → M) :
    Finset.sum (@Finset.univ A F) f = Finset.sum (@Finset.univ A G) f := by
  cases Subsingleton.elim F G
  rfl

theorem finite_matched_harmonic_prior {H : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (e : Equiv.Perm H) (x : H → P) :
    (∏ i, primeSubsetPrior P (Q i) (x (e i))) =
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (∏ i, (x i : ℝ))⁻¹ *
        ∏ i, (if (x i : ℕ) ∈ Q (e.symm i) then (1 : ℝ) else 0) := by
  have hi (i : H) : primeSubsetPrior P (Q i) (x (e i)) =
      (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹ * (x (e i) : ℝ)⁻¹ *
        (if (x (e i) : ℕ) ∈ Q (e.symm (e i)) then (1 : ℝ) else 0) := by
    simp only [primeSubsetPrior, e.symm_apply_apply]
    split_ifs <;> simp only [mul_one, mul_zero]
    ring
  simp_rw [hi]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp e (fun i => (x i : ℝ)⁻¹),
    Equiv.prod_comp e (fun i => if (x i : ℕ) ∈ Q (e.symm i) then (1 : ℝ) else 0),
    Finset.prod_inv_distrib]
  simp only [Finset.prod_inv_distrib]


theorem finite_matched_harmonic_correlation_eq {H : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (e : Equiv.Perm H)
    (μ : (H → P) → ℝ) (G : (H → P) → ℂ) (X : ℝ) (hX : X ≠ 0) :
    (∑ x, (μ x : ℂ) * (∏ i, primeSubsetPrior P (Q i) (x (e i)) : ℝ) * G x) =
      (((∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * X⁻¹ : ℝ) : ℂ) *
        ∑ x, (μ x : ℂ) * ((X / (∏ i, (x i : ℝ)) : ℝ) : ℂ) *
          ((∏ i, if (x i : ℕ) ∈ Q (e.symm i) then (1 : ℝ) else 0) : ℂ) * G x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [finite_matched_harmonic_prior]
  have he (C H R : ℝ) : C * H⁻¹ * R = (C * X⁻¹) * (X / H) * R := by
    rw [div_eq_mul_inv]
    calc
      _ = C * (X⁻¹ * X) * H⁻¹ * R := by rw [inv_mul_cancel₀ hX]; ring
      _ = _ := by ring
  rw [he]
  push_cast
  simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  ring

theorem finite_matched_harmonic_correlation_bound {H : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (e : Equiv.Perm H)
    (μ : (H → P) → ℝ) (G : (H → P) → ℂ) (X δ : ℝ) (hX : 0 < X)
    (hbound : ‖∑ x, (μ x : ℂ) * ((X / (∏ i, (x i : ℝ)) : ℝ) : ℂ) *
      ((∏ i, if (x i : ℕ) ∈ Q (e.symm i) then (1 : ℝ) else 0) : ℂ) * G x‖ ≤ δ) :
    ‖∑ x, (μ x : ℂ) * (∏ i, primeSubsetPrior P (Q i) (x (e i)) : ℝ) * G x‖ ≤
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * X⁻¹ * δ := by
  rw [finite_matched_harmonic_correlation_eq P Q e μ G X hX.ne', norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteReconstructedCoprimality.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators Classical

theorem finite_reconstructed_coprimality_bound
    {A I K : Type*} [Fintype A] [Nonempty A] [Fintype I] [Fintype K] [Nonempty K]
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (F : I → HistoryFormula (K)) (coord : I → K)
    (y : I → (K → A) → ℤ)
    (μ : K → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α V R : ℝ) (β : I → ℝ) (hα : 0 ≤ α) (hβ : ∀ j, 0 ≤ β j)
    (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ j a, μ (coord j) a ≤ β j)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hinputs : ∀ j, (F j).InputsBounded R)
    (W : (K → A) → ℂ) (B δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hW : ∀ x, ‖W x‖ ≤ B)
    (hvalid : ∀ x, W x ≠ 0 → ∀ j,
      (F j).value (fun i => (prime (x i) : ℚ)) = y j x ∧
      ¬prime (x (coord j)) ∣ (F j).cleared.denominator.natAbs)
    (hcancel : ‖∑ x, ((∏ i, μ i (x i) : ℝ) : ℂ) * W x‖ ≤ δ) :
    ‖∑ x, ((∏ i, μ i (x i) : ℝ) : ℂ) *
      (if ∀ j, (prime (x (coord j))).Coprime (y j x).natAbs then W x else 0)‖ ≤
      δ + B * ∑ j, ((F j).cost : ℝ) * (α + Real.log R / V * β j) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := K))
  let e : Fin (m + 1) ≃ K := (finCongr hm.symm).trans (Fintype.equivFin K).symm
  have hv (x : Fin (m + 1) → A) (hx : W (x ∘ e.symm) ≠ 0) (j : I) :
      ((F j).rename e.symm).value (fun i => (prime (x i) : ℚ)) = y j (x ∘ e.symm) ∧
      ¬prime (x (e.symm (coord j))) ∣ ((F j).rename e.symm).cleared.denominator.natAbs := by
    have h := hvalid (x ∘ e.symm) hx j
    simpa only [HistoryFormula.rename_value, HistoryFormula.rename_denominator,
      Function.comp_def] using h
  have hb : ‖∑ x : Fin (m + 1) → A, (productPrior (fun i => μ (e i)) x : ℂ) *
      W (x ∘ e.symm)‖ ≤ δ := by
    simp only [productPrior]
    apply Eq.trans_le (congrArg norm ?_) hcancel
    convert finite_prior_reindex e μ W using 1
    with_reducible exact finite_enumeration_sum _ _ _
  have hh := reconstructed_coprimality_bound prime hpInj hprime
    (fun j => (F j).rename e.symm) (fun j => e.symm (coord j))
    (fun j x => y j (x ∘ e.symm)) (fun i => μ (e i))
    (fun i a => hμ (e i) a) (fun i => hmass (e i))
    α V R β hα hβ hV hR (fun i a => hmax (e i) a)
    (by intro j a; simpa only [Equiv.apply_symm_apply] using hpmax j a)
    hlower hupper (fun j => (F j).rename_inputs e.symm R (hinputs j))
    (fun x => W (x ∘ e.symm)) B δ hB hδ (fun x => hW (x ∘ e.symm)) hv hb
  simp only [HistoryFormula.rename_cost, productPrior] at hh
  have he := finite_prior_reindex e μ (fun x =>
    if ∀ j, (prime (x (coord j))).Coprime (y j x).natAbs then W x else 0)
  simp only [Function.comp_apply] at he
  apply Eq.trans_le (congrArg norm ?_) hh
  symm
  convert he using 1
  with_reducible exact finite_enumeration_sum _ _ _

end Ostmann

end OAI

end

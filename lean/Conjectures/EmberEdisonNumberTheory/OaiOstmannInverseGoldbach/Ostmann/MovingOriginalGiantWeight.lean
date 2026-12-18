import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPeriodBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSignedSpectator
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingFullSmoothZero
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLogLeaves
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Integral.Prod

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRealResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def HistoryFormula.realEval {σ : Type*} (F : HistoryFormula σ) (x : σ → ℝ) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) x F.cleared.numerator / F.cleared.denominator

noncomputable def WordTransferGuard.archimedeanAt {σ : Type*}
    (g : WordTransferGuard σ) (x : σ → ℝ) : Prop :=
  1 ≤ g.pivot.realEval x ∧ g.pivot.realEval x ≤ g.pivotBound ∧
    ((2 * g.pivotBound * g.childBound + 1 : ℕ) : ℝ) ≤ g.rightProduct.realEval x


theorem WordTransferGuard.validAt_residue_archimedean {σ : Type*}
    (g : WordTransferGuard σ) (x : σ → ℤ) :
    g.ValidAt x ↔ g.residueAt x ∧ g.frequencyBounds ∧
      g.archimedeanAt (fun i => (x i : ℝ)) := by
  change g.ValidAt x ↔ g.residueAt x ∧ g.frequencyBounds ∧
    (1 ≤ g.pivot.realValue x ∧ g.pivot.realValue x ≤ g.pivotBound ∧
      ((2 * g.pivotBound * g.childBound + 1 : ℕ) : ℝ) ≤ g.rightProduct.realValue x)
  constructor
  · rintro ⟨hp, hr, hlo, hhi, hgap, hv, hw⟩
    exact ⟨⟨hp, hr⟩, ⟨hv, hw⟩, hlo, hhi, (g.gap_iff x ⟨hp, hr⟩).mp hgap⟩
  · rintro ⟨⟨hp, hr⟩, ⟨hv, hw⟩, hlo, hhi, hgap⟩
    exact ⟨hp, hr, hlo, hhi, (g.gap_iff x ⟨hp, hr⟩).mpr hgap, hv, hw⟩

theorem MovingFormulaNode.holds_residue_archimedean (f : MovingFormulaNode) (a : Bool → ℤ) :
    (f.guard.ValidAt a ∧ f.newGiant.IntegralAt a) ↔
      f.residueTests a ∧ f.guard.frequencyBounds ∧
        f.guard.archimedeanAt (fun i => (a i : ℝ)) := by
  rw [f.guard.validAt_residue_archimedean, f.residueTests_iff]
  tauto

noncomputable def movingResidueGate (nodes : List MovingFormulaNode) (a : Bool → ℤ) : Prop :=
  ∀ f ∈ nodes, f.residueTests a ∧ f.guard.frequencyBounds

noncomputable def movingArchimedeanGate (nodes : List MovingFormulaNode) (x : Bool → ℝ) : Prop :=
  ∀ f ∈ nodes, f.guard.archimedeanAt x


theorem movingFormulaNodes_residue_real (nodes : List MovingFormulaNode)
    (x a : Bool → ℤ) (hres : ∀ i, x i ≡ a i [ZMOD movingArithmeticPeriod nodes]) :
    (∀ f ∈ nodes, f.guard.ValidAt x ∧ f.newGiant.IntegralAt x) ↔
      movingResidueGate nodes a ∧ movingArchimedeanGate nodes (fun i => (x i : ℝ)) := by
  have hfres (f : MovingFormulaNode) (hf : f ∈ nodes) : f.residueTests x ↔ f.residueTests a :=
    f.residueTests_modEq x a (fun i => (hres i).of_dvd
      (by exact_mod_cast movingArithmeticPeriod_dvd nodes f hf))
  constructor
  · intro h
    constructor
    · intro f hf
      have hx := (f.holds_residue_archimedean x).mp (h f hf)
      exact ⟨(hfres f hf).mp hx.1, hx.2.1⟩
    · intro f hf
      exact ((f.holds_residue_archimedean x).mp (h f hf)).2.2
  · rintro ⟨hr, ha⟩ f hf
    exact (f.holds_residue_archimedean x).mpr
      ⟨(hfres f hf).mpr (hr f hf).1, (hr f hf).2, ha f hf⟩

def topGiantReal (XL XR : ℝ) (b : Bool) : ℝ := if b then XR else XL

noncomputable def WordTransferGuard.realPolynomials {σ : Type*}
    (g : WordTransferGuard σ) (a : σ → ℝ) (coord : σ) : Fin 3 → Polynomial ℝ :=
  ![formulaPolynomial g.pivot a coord - Polynomial.C 1,
    Polynomial.C (g.pivotBound : ℝ) - formulaPolynomial g.pivot a coord,
    formulaPolynomial g.rightProduct a coord -
      Polynomial.C ((2 * g.pivotBound * g.childBound + 1 : ℕ) : ℝ)]

theorem WordTransferGuard.archimedeanAt_polynomials {σ : Type*}
    (g : WordTransferGuard σ) (a : σ → ℝ) (coord : σ) (z : ℝ) :
    g.archimedeanAt (Function.update a coord z) ↔
      ∀ j, 0 ≤ (g.realPolynomials a coord j).eval z := by
  simp only [archimedeanAt, realPolynomials, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.forall_fin_zero,
    Polynomial.eval_sub, Polynomial.eval_C, formulaPolynomial, normalizedHistoryPolynomial_eval,
    HistoryFormula.realEval, sub_nonneg, and_true]

theorem WordTransferGuard.realPolynomials_degree {σ : Type*}
    (g : WordTransferGuard σ) (a : σ → ℝ) (coord : σ) (j : Fin 3) :
    (g.realPolynomials a coord j).natDegree ≤ max g.pivot.cost g.rightProduct.cost := by
  fin_cases j
  · apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, max_zero]
    exact (formulaPolynomial_degree _ _ _).trans (Nat.le_max_left _ _)
  · apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, zero_max]
    exact (formulaPolynomial_degree _ _ _).trans (Nat.le_max_left _ _)
  · apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, max_zero]
    exact (formulaPolynomial_degree _ _ _).trans (Nat.le_max_right _ _)

noncomputable def movingArchimedeanRootCuts (nodes : List MovingFormulaNode)
    (a : Bool → ℝ) (coord : Bool) : Finset ℝ :=
  nodes.toFinset.biUnion fun f => polynomialRootCuts (f.guard.realPolynomials a coord)

noncomputable def movingRealUpdate (a : Bool → ℝ) (coord : Bool) (z : ℝ) : Bool → ℝ :=
  @Function.update Bool (fun _ => ℝ) (fun x y => Classical.propDecidable (x = y)) a coord z

theorem movingArchimedeanRootCuts_mem (nodes : List MovingFormulaNode)
    (a : Bool → ℝ) (coord : Bool) (f : MovingFormulaNode) (hf : f ∈ nodes)
    (j : Fin 3) (r : ℝ) (hr : r ∈ (f.guard.realPolynomials a coord j).roots) :
    r ∈ movingArchimedeanRootCuts nodes a coord := by
  exact Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf,
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr hr⟩⟩

theorem movingArchimedeanGate_rootCell (nodes : List MovingFormulaNode)
    (a : Bool → ℝ) (coord : Bool) (S : Finset ℝ)
    (hS : movingArchimedeanRootCuts nodes a coord ⊆ S) (x y : ℝ)
    (hcode : rootCellCode S x = rootCellCode S y) :
    movingArchimedeanGate nodes (movingRealUpdate a coord x) ↔
      movingArchimedeanGate nodes (movingRealUpdate a coord y) := by
  apply forall_congr'
  intro f
  apply imp_congr_right
  intro hf
  dsimp only [movingRealUpdate]
  rw [f.guard.archimedeanAt_polynomials a coord x, f.guard.archimedeanAt_polynomials a coord y]
  apply forall_congr'
  intro j
  exact polynomial_nonneg_iff_of_root_cell _ S
    (fun r hr => hS (movingArchimedeanRootCuts_mem nodes a coord f hf j r hr)) hcode

theorem movingArithmeticSupport_residue_real {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    T.ArithmeticSupport value childBound pivotBound XL XR ↔
      movingResidueGate nodes (topGiantInput a b) ∧ movingArchimedeanGate nodes (topGiantReal XL XR) := by
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
  have hform := T.formulaNodes_iff value hvalue childBound pivotBound hf XL XR
    (.prime false) (.prime true) (topGiantInput XL XR) (by simp [topGiantInput]) (by simp [topGiantInput])
  rw [← hform]
  have hres : ∀ i, topGiantInput XL XR i ≡ topGiantInput a b i [ZMOD movingArithmeticPeriod nodes] := by
    intro i
    cases i
    · exact hL.of_dvd (by exact_mod_cast hM)
    · exact hR.of_dvd (by exact_mod_cast hM)
  have h := movingFormulaNodes_residue_real nodes (topGiantInput XL XR) (topGiantInput a b) hres
  have he : (fun i => (topGiantInput XL XR i : ℝ)) = topGiantReal XL XR := by
    funext i
    cases i <;> rfl
  simpa only [he] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingResidueFactorization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingResidueFlag (nodes : List MovingFormulaNode) (a : Bool → ℤ) : ℂ :=
  if movingResidueGate nodes a then 1 else 0

noncomputable def movingArchimedeanFlag (nodes : List MovingFormulaNode) (x : Bool → ℝ) : ℂ :=
  if movingArchimedeanGate nodes x then 1 else 0

noncomputable def movingSpectatorResidue {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (g : ∀ i, ZMod (q i) → ℂ)
    (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I) {n : ℕ} (T : MovingSlotData σ n)
    (a b : ℤ) : ℂ := ∏ i ∈ S, movingSignedSpectator value (g i) (D i) T a b

theorem movingArithmeticIndicator_residue_real {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    movingArithmeticIndicator value childBound pivotBound T XL XR =
      movingResidueFlag nodes (topGiantInput a b) * movingArchimedeanFlag nodes (topGiantReal XL XR) := by
  dsimp only
  have h := movingArithmeticSupport_residue_real value hvalue childBound pivotBound T hf XL XR a b M hM hL hR
  unfold movingArithmeticIndicator movingResidueFlag movingArchimedeanFlag
  by_cases hr : movingResidueGate
      (T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)) (topGiantInput a b) <;>
    by_cases ha : movingArchimedeanGate
      (T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)) (topGiantReal XL XR) <;>
    simp only [h, hr, ha, and_self, and_false, false_and, ite_true, ite_false, mul_one, mul_zero]


theorem moving_arithmetic_spectator_residue_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ) (g : ∀ i, ZMod (q i) → ℂ)
    (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    movingArithmeticIndicator value childBound pivotBound T XL XR *
        (∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR) =
      (movingResidueFlag nodes (topGiantInput a b) * movingArchimedeanFlag nodes (topGiantReal XL XR)) *
        movingSpectatorResidue q value g D S T a b := by
  dsimp only
  have hflag := movingArithmeticIndicator_residue_real value hvalue childBound pivotBound T hf XL XR a b M hM hL hR
  by_cases hs : T.ArithmeticSupport value childBound pivotBound XL XR
  · have hI := hs.integral value hvalue childBound pivotBound T XL XR
    have hspec : (∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR) =
        movingSpectatorResidue q value g D S T a b := by
      apply Finset.prod_congr rfl
      intro i hi
      exact movingSlotSpectator_eq_residue value hvalue (g i) (D i) T hf XL XR a b M hI (hMq i hi) hL hR
    rw [hspec, hflag]
  · have hz : movingArithmeticIndicator value childBound pivotBound T XL XR = 0 :=
      ite_eq_right hs
    rw [hz, zero_mul, ← hflag, hz, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWindowedSpectators.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingWindowedSpectatorWeight {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) : ℂ :=
  movingUnrestrictedWeight value (movingWindowLeaf value X lo hi (movingDataLeaf F))
    (movingDataExtra E) T XL XR * ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR

theorem movingWindowedSpectatorWeight_norm {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) :
    ‖movingWindowedSpectatorWeight q value F E X lo hi g D S T XL XR‖ ≤
      ‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n) := by
  rw [movingWindowedSpectatorWeight, norm_mul]
  have hscalar : ‖movingUnrestrictedWeight value
      (movingWindowLeaf value X lo hi (movingDataLeaf F)) (movingDataExtra E) T XL XR‖ ≤
      ‖movingDataWeight F E T‖ := by
    rw [movingUnrestrictedWeight_data_window]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (movingDataWeight F E T)
  exact mul_le_mul hscalar (movingSpectatorProduct_norm q value g D S B hB hg T XL XR)
    (norm_nonneg _) (norm_nonneg _)

theorem movingWindowedSpectatorWeight_cells {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR M XL YL : ℕ)
    (hM : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (roots : Finset ℝ)
    (hroots : movingWindowRootCuts value T Polynomial.X (Polynomial.C XR) X lo hi ⊆ roots)
    (hX : T.Integral value XL XR) (hY : T.Integral value YL XR)
    (hres : (XL : ℤ) ≡ (YL : ℤ) [ZMOD M])
    (hcode : rootCellCode roots (XL : ℝ) = rootCellCode roots (YL : ℝ)) :
    movingWindowedSpectatorWeight q value F E X lo hi g D S T XL XR =
      movingWindowedSpectatorWeight q value F E X lo hi g D S T YL XR := by
  unfold movingWindowedSpectatorWeight
  rw [movingUnrestrictedWeight_data_window, movingUnrestrictedWeight_data_window]
  have hwin := movingNaturalWindows_of_rootCell value hvalue T hf XR XL YL X lo hi roots hroots hcode hX hY
  simp only [hwin]
  rw [movingSpectatorProduct_modEq q value hvalue g D S T hf M XL XR YL hM hX hY hres]


theorem moving_complete_coefficient_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => (movingWindowLeaf value X lo hi (movingDataLeaf F) x s *
          movingFourierLeaf value ψ X x s) *
            ∏ i ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g i) (Dq i) x s)
        (movingSlotCutoff value childBound pivotBound
          (movingPhiExtra value childBound pivotBound (movingDataExtra E) φ G)) n ⟨n, T, XL, XR⟩ t =
      (movingArithmeticIndicator value childBound pivotBound T XL XR *
        movingWindowedSpectatorWeight q value F E X lo hi g Dq S T XL XR) *
          smoothPolynomialWeight (movingSmoothPolynomialFactors value T Polynomial.X (Polynomial.C XR)
            ψ X lo hi hlo hhi φ G B D hB hD hφ hlip) XL := by
  rw [moving_full_smooth_spectator_of_zero q value hvalue childBound pivotBound
    (movingDataLeaf F) (movingDataExtra E) g hg Dq S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    T t hT hf XL XR Polynomial.X (Polynomial.C XR) XL (by simp) (by simp)]
  rw [movingSlotWeight_indicator_factor value hvalue childBound pivotBound
    (movingWindowLeaf value X lo hi (movingDataLeaf F)) (movingDataExtra E) T t hT hf XL XR]
  unfold movingWindowedSpectatorWeight
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRealWindows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem MovingSlotData.leafPolynomials_real {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (L R : Polynomial ℝ) (z : ℝ) (i : TreeLeafIndex n) :
    (T.leafPolynomials value L R i).eval z = T.realLeafModuli value (L.eval z) (R.eval z) i := by
  induction T generalizing L R with
  | leaf => simp only [leafPolynomials, realLeafModuli, Polynomial.eval_mul, Polynomial.eval_C]
  | node s CL CR U left right ihL ihR =>
    cases i with
    | inl i =>
      simpa only [leafPolynomials, realLeafModuli, MovingSlotReversal.pivotPolynomial_eval] using
        ihL ((MovingSlotData.step s CL CR U left right false).pivotPolynomial value L R) L i
    | inr i =>
      simpa only [leafPolynomials, realLeafModuli, MovingSlotReversal.pivotPolynomial_eval] using
        ihR ((MovingSlotData.step s CL CR U left right false).pivotPolynomial value L R) R i

theorem MovingSlotData.realLeafModuli_nat {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (hI : T.Integral value XL XR) (i : TreeLeafIndex n) :
    T.realLeafModuli value XL XR i = (T.leafModuli value XL XR i : ℝ) := by
  have h := T.leafPolynomials_real value Polynomial.X (Polynomial.C XR) XL i
  rw [T.leafPolynomials_eval value hvalue hf XL XR hI _ _ _ (by simp) (by simp) i] at h
  simpa only [Polynomial.eval_X, Polynomial.eval_C] using h.symm

noncomputable def movingRealWindowFlag {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (X lo hi XL XR : ℝ) : ℂ :=
  if ∀ i, T.realLeafModuli value XL XR i / X ∈ Set.Icc lo hi then 1 else 0

theorem movingWindowedData_real_factor {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (XL XR : ℕ) (hI : T.Integral value XL XR) :
    movingUnrestrictedWeight value (movingWindowLeaf value X lo hi (movingDataLeaf F))
      (movingDataExtra E) T XL XR =
        movingRealWindowFlag value T X lo hi XL XR * movingDataWeight F E T := by
  rw [movingUnrestrictedWeight_data_window]
  simp only [movingRealWindowFlag, T.realLeafModuli_nat value hvalue hf XL XR hI]
  split_ifs <;> simp only [one_mul, zero_mul]


theorem moving_original_nonsmooth_residue_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    movingArithmeticIndicator value childBound pivotBound T XL XR *
        movingWindowedSpectatorWeight q value F E X lo hi g D S T XL XR =
      (movingResidueFlag nodes (topGiantInput a b) * movingSpectatorResidue q value g D S T a b) *
        (movingArchimedeanFlag nodes (topGiantReal XL XR) *
          movingRealWindowFlag value T X lo hi XL XR * movingDataWeight F E T) := by
  dsimp only
  have he : movingArithmeticIndicator value childBound pivotBound T XL XR *
        movingWindowedSpectatorWeight q value F E X lo hi g D S T XL XR =
      (movingArithmeticIndicator value childBound pivotBound T XL XR *
        ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR) *
        (movingRealWindowFlag value T X lo hi XL XR * movingDataWeight F E T) := by
    by_cases hs : T.ArithmeticSupport value childBound pivotBound XL XR
    · unfold movingWindowedSpectatorWeight
      rw [movingWindowedData_real_factor value hvalue F E X lo hi T hf XL XR
        (hs.integral value hvalue childBound pivotBound T XL XR)]
      ring
    · have hz : movingArithmeticIndicator value childBound pivotBound T XL XR = 0 := ite_eq_right hs
      rw [hz, zero_mul, zero_mul, zero_mul]
  rw [he, moving_arithmetic_spectator_residue_factor q value hvalue childBound pivotBound
    g D S T hf XL XR a b M hM hMq hL hR]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRootBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingNodeGuard_cost (CL CR : ℕ) (s v w : ℤ) (hs : s ≠ 0)
    (childBound pivotBound : ℕ) (L R : HistoryFormula Bool) :
    (movingNodeGuard CL CR s v w hs childBound pivotBound L R).pivot.cost = L.cost + R.cost + 6 ∧
    (movingNodeGuard CL CR s v w hs childBound pivotBound L R).rightProduct.cost = R.cost + 2 := by
  simp [movingNodeGuard, wordTransferGuard, wordTransferStep, movingNodeWord,
    HistoryPivotStep.formula, HistoryFormula.bind, HistoryFormula.listProduct, HistoryFormula.cost]
  omega

theorem MovingSlotData.formulaNodes_cost {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (L R : HistoryFormula Bool)
    (D : ℕ) (hL : L.cost ≤ D) (hR : R.cost ≤ D) :
    ∀ f ∈ T.formulaNodes value hvalue childBound pivotBound hf L R,
      max f.guard.pivot.cost f.guard.rightProduct.cost ≤ 2 ^ n * (D + 6) := by
  induction T generalizing L R D with
  | leaf => simp [formulaNodes]
  | @node n s CL CR u left right ihL ihR =>
    let step := MovingSlotData.step s CL CR u left right false
    let G := step.giantFormula value hf.1 (MovingSlotReversal.naturalProduct_ne_zero value hvalue u) L R
    have hG : G.cost ≤ 2 * D + 4 := by
      dsimp [G, MovingSlotReversal.giantFormula, HistoryFormula.cost]
      omega
    have hd : D ≤ 2 * D + 4 := by omega
    have hl := ihL hf.2.1 G L (2 * D + 4) hG (hL.trans hd)
    have hr := ihR hf.2.2 G R (2 * D + 4) hG (hR.trans hd)
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have he : 2 ^ n * (2 * D + 4 + 6) ≤ 2 ^ (n + 1) * (D + 6) := by
      rw [pow_succ]; nlinarith
    intro f hmem
    rcases List.mem_cons.mp hmem with h | h
    · subst f
      have hc := movingNodeGuard_cost (MovingSlotReversal.naturalProduct value CL)
        (MovingSlotReversal.naturalProduct value CR) s left.frequency right.frequency hf.1
        (childBound (n + 1)) (pivotBound (n + 1)) L R
      apply max_le
      · rw [hc.1]
        rw [pow_succ]
        nlinarith
      · rw [hc.2]
        rw [pow_succ]
        nlinarith
    · rcases List.mem_append.mp h with h | h
      · exact (hl f h).trans he
      · exact (hr f h).trans he


theorem movingTopRootCuts_card {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR : ℕ) :
    (movingTopRootCuts value hvalue childBound pivotBound T hf XR).card ≤
      (2 ^ n - 1) * (3 * (7 * 2 ^ n)) := by
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
  have hcost := T.formulaNodes_cost value hvalue childBound pivotBound hf
    (.prime false) (.prime true) 1 (by rfl) (by rfl)
  have hdegree (f : MovingFormulaNode) (hf : f ∈ nodes) (j : Fin 3) :
      (f.guard.polynomials (topGiantInput 0 XR) false j).natDegree ≤ 7 * 2 ^ n := by
    apply (f.guard.polynomials_degree _ _ j).trans
    simpa only [Nat.reduceAdd, mul_comm] using hcost f hf
  apply (movingArithmeticRootCuts_card nodes (topGiantInput 0 XR) false).trans
  calc
    _ ≤ ∑ _f ∈ nodes.toFinset, 3 * (7 * 2 ^ n) := by
      apply Finset.sum_le_sum
      intro f hf
      calc
        _ ≤ ∑ _j : Fin 3, 7 * 2 ^ n := Finset.sum_le_sum (fun j _ => hdegree f (List.mem_toFinset.mp hf) j)
        _ = _ := by simp
    _ = nodes.toFinset.card * (3 * (7 * 2 ^ n)) := by simp
    _ ≤ nodes.length * (3 * (7 * 2 ^ n)) := Nat.mul_le_mul_right _ (List.toFinset_card_le nodes)
    _ = _ := by rw [MovingSlotData.formulaNodes_length]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRealCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def movingRealPair (coord : Bool) (fixed z : ℝ) : Bool → ℝ :=
  if coord then topGiantReal fixed z else topGiantReal z fixed

theorem movingRealPair_update (coord : Bool) (fixed z : ℝ) :
    movingRealPair coord fixed z = movingRealUpdate (topGiantReal fixed fixed) coord z := by
  funext b
  cases coord <;> cases b <;> simp [movingRealPair, movingRealUpdate, topGiantReal]

noncomputable def movingCoordinateLeft (coord : Bool) (fixed : ℝ) : Polynomial ℝ :=
  if coord then Polynomial.C fixed else Polynomial.X

noncomputable def movingCoordinateRight (coord : Bool) (fixed : ℝ) : Polynomial ℝ :=
  if coord then Polynomial.X else Polynomial.C fixed

theorem movingCoordinate_eval (coord : Bool) (fixed z : ℝ) :
    (movingCoordinateLeft coord fixed).eval z = movingRealPair coord fixed z false ∧
    (movingCoordinateRight coord fixed).eval z = movingRealPair coord fixed z true := by
  cases coord <;> simp [movingCoordinateLeft, movingCoordinateRight, movingRealPair, topGiantReal]

noncomputable def movingRealGateWeight {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (X lo hi : ℝ)
    (x : Bool → ℝ) : ℂ :=
  movingArchimedeanFlag nodes x * movingRealWindowFlag value T X lo hi (x false) (x true)

theorem movingRealGateWeight_norm {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (X lo hi : ℝ)
    (x : Bool → ℝ) : ‖movingRealGateWeight value T nodes X lo hi x‖ ≤ 1 := by
  unfold movingRealGateWeight movingArchimedeanFlag movingRealWindowFlag
  split_ifs <;> norm_num

noncomputable def movingRealRootCuts {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (X lo hi : ℝ)
    (coord : Bool) (fixed : ℝ) : Finset ℝ :=
  movingArchimedeanRootCuts nodes (topGiantReal fixed fixed) coord ∪
    movingWindowRootCuts value T (movingCoordinateLeft coord fixed)
      (movingCoordinateRight coord fixed) X lo hi

theorem movingArchimedeanRootCuts_card (nodes : List MovingFormulaNode)
    (a : Bool → ℝ) (coord : Bool) :
    (movingArchimedeanRootCuts nodes a coord).card ≤
      ∑ f ∈ nodes.toFinset, ∑ j : Fin 3, (f.guard.realPolynomials a coord j).natDegree := by
  apply (Finset.card_biUnion_le).trans
  exact Finset.sum_le_sum fun f _ => polynomialRootCuts_card (f.guard.realPolynomials a coord)

theorem movingRealRootCuts_card {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (X lo hi : ℝ)
    (coord : Bool) (fixed : ℝ) :
    (movingRealRootCuts value T
      (T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true))
      X lo hi coord fixed).card ≤ (2 ^ n - 1) * (3 * (7 * 2 ^ n)) + 4 * 2 ^ n := by
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
  have hcost := T.formulaNodes_cost value hvalue childBound pivotBound hf
    (.prime false) (.prime true) 1 (by rfl) (by rfl)
  have ha : (movingArchimedeanRootCuts nodes (topGiantReal fixed fixed) coord).card ≤
      (2 ^ n - 1) * (3 * (7 * 2 ^ n)) := by
    apply (movingArchimedeanRootCuts_card nodes _ coord).trans
    calc
      _ ≤ ∑ _f ∈ nodes.toFinset, 3 * (7 * 2 ^ n) := by
        apply Finset.sum_le_sum
        intro f hf
        calc
          _ ≤ ∑ _j : Fin 3, 7 * 2 ^ n := by
            apply Finset.sum_le_sum
            intro j _
            apply (f.guard.realPolynomials_degree _ _ j).trans
            simpa only [Nat.reduceAdd, mul_comm] using hcost f (List.mem_toFinset.mp hf)
          _ = _ := by simp
      _ = nodes.toFinset.card * (3 * (7 * 2 ^ n)) := by simp
      _ ≤ nodes.length * (3 * (7 * 2 ^ n)) :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le nodes)
      _ = _ := by rw [MovingSlotData.formulaNodes_length]
  have hw := movingWindowRootCuts_card value T (movingCoordinateLeft coord fixed)
    (movingCoordinateRight coord fixed) X lo hi
    (by cases coord <;> simp [movingCoordinateLeft])
    (by cases coord <;> simp [movingCoordinateRight])
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hw)

theorem movingRealGateWeight_rootCell {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (X lo hi : ℝ)
    (coord : Bool) (fixed x y : ℝ) (S : Finset ℝ)
    (hS : movingRealRootCuts value T nodes X lo hi coord fixed ⊆ S)
    (hcode : rootCellCode S x = rootCellCode S y) :
    movingRealGateWeight value T nodes X lo hi (movingRealPair coord fixed x) =
      movingRealGateWeight value T nodes X lo hi (movingRealPair coord fixed y) := by
  have ha := movingArchimedeanGate_rootCell nodes (topGiantReal fixed fixed) coord S
    (fun r hr => hS (Finset.mem_union_left _ hr)) x y hcode
  rw [← movingRealPair_update, ← movingRealPair_update] at ha
  have hw := movingPolynomialWindows_of_rootCell value T (movingCoordinateLeft coord fixed)
    (movingCoordinateRight coord fixed) X lo hi x y S
    (fun r hr => hS (Finset.mem_union_right _ hr)) hcode
  have hev (z : ℝ) (i : TreeLeafIndex n) :
      (movingLeafNormalizedPolynomial value T (movingCoordinateLeft coord fixed)
        (movingCoordinateRight coord fixed) X i).eval z =
      T.realLeafModuli value (movingRealPair coord fixed z false)
        (movingRealPair coord fixed z true) i / X := by
    rw [movingLeafNormalizedPolynomial_eval, T.leafPolynomials_real]
    rw [(movingCoordinate_eval coord fixed z).1, (movingCoordinate_eval coord fixed z).2]
  simp only [hev] at hw
  unfold movingRealGateWeight movingArchimedeanFlag movingRealWindowFlag
  simp only [ha, hw]

theorem movingSpectatorResidue_norm {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (g : ∀ i, ZMod (q i) → ℂ)
    (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (B : I → ℝ)
    (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : MovingSlotData σ n) (a b : ℤ) :
    ‖movingSpectatorResidue q value g D S T a b‖ ≤ ∏ i ∈ S, B i ^ (2 ^ n) := by
  unfold movingSpectatorResidue
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i hi => movingSignedSpectator_norm value (g i) (D i) (B i) (hB i hi) (hg i hi) T a b)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCanonicalWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingResidueCoefficient {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (a b : ℕ) : ℂ :=
  (movingResidueFlag nodes (topGiantInput a b) * movingSpectatorResidue q value g D S T a b) *
    movingDataWeight F E T

theorem movingResidueCoefficient_norm {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (a b : ℕ) :
    ‖movingResidueCoefficient q value F E g D S T nodes a b‖ ≤
      ‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n) := by
  have hb := movingSpectatorResidue_norm q value g D S B hB hg T a b
  unfold movingResidueCoefficient movingResidueFlag
  split_ifs
  · rw [one_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · simp only [zero_mul, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i hi => pow_nonneg (hB i hi) _)

theorem moving_original_canonical_coefficient {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    movingArithmeticIndicator value childBound pivotBound T XL XR *
        movingWindowedSpectatorWeight q value F E X lo hi g D S T XL XR =
      movingResidueCoefficient q value F E g D S T nodes a b *
        movingRealGateWeight value T nodes X lo hi (topGiantReal XL XR) := by
  dsimp only
  rw [moving_original_nonsmooth_residue_factor q value hvalue childBound pivotBound F E
    X lo hi g D S T hf XL XR a b M hM hMq hL hR]
  simp only [movingResidueCoefficient, movingRealGateWeight, topGiantReal, Bool.false_eq_true,
    ite_false, ite_true]
  ring

theorem moving_canonical_prime_interval {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) (u v : ℝ) (f : ℝ → ℂ) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    complexPrimeInterval M a u v (fun y =>
      (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
        movingWindowedSpectatorWeight q value F E X lo hi g D S T ⌊Real.exp y⌋₊ XR) * f y) =
    complexPrimeInterval M a u v (fun y =>
      (movingResidueCoefficient q value F E g D S T nodes a b *
        movingRealGateWeight value T nodes X lo hi (topGiantReal (Real.exp y) XR)) * f y) := by
  dsimp only
  apply complexPrimeInterval_congr
  intro p hp hprime hpa
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  rw [Real.exp_log hp0, Nat.floor_natCast,
    moving_original_canonical_coefficient q value hvalue childBound pivotBound F E X lo hi
      g D S T hf p XR a b M hM hMq (Int.natCast_modEq_iff.mpr hpa) hR]

theorem moving_canonical_integer_interval {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) (u v G : ℝ) (f : ℝ → ℂ) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    complexIntegerInterval M a u v G (fun y =>
      (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
        movingWindowedSpectatorWeight q value F E X lo hi g D S T ⌊Real.exp y⌋₊ XR) * f y) =
    complexIntegerInterval M a u v G (fun y =>
      (movingResidueCoefficient q value F E g D S T nodes a b *
        movingRealGateWeight value T nodes X lo hi (topGiantReal (Real.exp y) XR)) * f y) := by
  dsimp only
  apply complexIntegerInterval_congr
  intro p hp hpa
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hp).1
    exact_mod_cast this
  rw [Real.exp_log hp0, Nat.floor_natCast,
    moving_original_canonical_coefficient q value hvalue childBound pivotBound F E X lo hi
      g D S T hf p XR a b M hM hMq (Int.natCast_modEq_iff.mpr hpa) hR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCanonicalComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators
open MeasureTheory

section
variable {σ I : Type*} (q : I → ℕ) [∀ i, Fact (q i).Prime]
  (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
  (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
  (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
  (X lo hi : ℝ) (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
  (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
  {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
  (XR a b M : ℕ)

include hB hg in
theorem moving_canonical_profile_bound (x : ℝ) : ‖(fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) x‖ ≤ (‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n)) := by
  rw [norm_mul]
  have hc := movingResidueCoefficient_norm q value F E g D S B hB hg T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b
  calc
    _ ≤ (‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n)) * 1 := mul_le_mul hc (movingRealGateWeight_norm value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi _)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun i hi => pow_nonneg (hB i hi) _))
    _ = _ := mul_one _

theorem moving_canonical_profile_cell (roots : Finset ℝ)
    (hS : movingRealRootCuts value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi false XR ⊆ roots)
    (x y : ℝ) (hcode : rootCellCode roots x = rootCellCode roots y) : (fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) x = (fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) y := by
  have he := movingRealGateWeight_rootCell value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi false XR x y roots hS hcode
  change (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x = (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) y at he
  exact congrArg ((movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * ·) he

include hB hg in

theorem PublishedProgressionInput.moving_canonical_prime_integral
    (P : PublishedProgressionInput)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) (Q : ℕ)
    (hQ : 2 ≤ Q) (hq : 1 ≤ M) (hqQ : M ≤ Q) (ha : a.Coprime M)
    (roots : Finset ℝ) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (hu : 1 ≤ s 0) (hshort : s N ≤ s 0 + 1)
    (hfree : ∀ j < N, ∀ r ∈ roots, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    (hS : movingRealRootCuts value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi false XR ⊆ roots)
    {k : ℕ} (W : Fin k → ClippedPolynomialFactor)
    (hroots : ∀ i r, r ∈ (W i).polynomial.derivative.roots → r ∈ roots) :
    ‖complexPrimeInterval M a (s 0) (s N) (fun y =>
        (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
          movingWindowedSpectatorWeight q value F E X lo hi g D S T ⌊Real.exp y⌋₊ XR) *
            smoothPolynomialWeight W (Real.exp y)) -
      ∫ y in Set.Ioc (s 0) (s N),
        (fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) (Real.exp y) * smoothPolynomialWeight W (Real.exp y) * (selectedPrimeLogDensity P Q M a y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N,
        (‖(fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) (Real.exp ((s j + s (j + 1)) / 2))‖ * smoothPolynomialBudget W *
          (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
            Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) +
          2 * (‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n)) * smoothPolynomialBudget W * Real.exp (-(s j))) := by
  rw [moving_canonical_prime_interval q value hvalue childBound pivotBound F E X lo hi
    g D S T hf XR a b M hM hMq hR]
  exact P.common_root_prime_integral roots s hs N hfree hQ hq hqQ ha hu hshort W hroots
    (fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) (‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n)) (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i hi => pow_nonneg (hB i hi) _))
    (moving_canonical_profile_bound q value hvalue childBound pivotBound F E X lo hi g D S B hB hg T hf XR a b)
    (moving_canonical_profile_cell q value hvalue childBound pivotBound F E X lo hi g D S T hf XR a b roots hS)

include hB hg in
theorem moving_canonical_integer_integral
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) (hq : 0 < M) (G : ℝ)
    (roots : Finset ℝ) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ)
    (hfree : ∀ j < N, ∀ r ∈ roots, r ∉ Set.Ioo (Real.exp (s j)) (Real.exp (s (j + 1))))
    (hS : movingRealRootCuts value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi false XR ⊆ roots)
    {k : ℕ} (W : Fin k → ClippedPolynomialFactor)
    (hroots : ∀ i r, r ∈ (W i).polynomial.derivative.roots → r ∈ roots) :
    ‖complexIntegerInterval M a (s 0) (s N) G (fun y =>
        (movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
          movingWindowedSpectatorWeight q value F E X lo hi g D S T ⌊Real.exp y⌋₊ XR) *
            smoothPolynomialWeight W (Real.exp y)) -
      ∫ y in Set.Ioc (s 0) (s N),
        (fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) (Real.exp y) * smoothPolynomialWeight W (Real.exp y) * (integerLogDensity M G y : ℂ)‖ ≤
      ∑ j ∈ Finset.range N,
        (‖(fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) (Real.exp ((s j + s (j + 1)) / 2))‖ * smoothPolynomialBudget W *
          (2 * Real.exp (-G)) + 2 * (‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n)) * smoothPolynomialBudget W * Real.exp (-G)) := by
  rw [moving_canonical_integer_interval q value hvalue childBound pivotBound F E X lo hi
    g D S T hf XR a b M hM hMq hR]
  exact common_root_integer_integral roots s hs N hfree M a hq G W hroots
    (fun x => (movingResidueCoefficient q value F E g D S T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) a b) * (fun x => movingRealGateWeight value T (T.formulaNodes value hvalue childBound pivotBound hf (HistoryFormula.prime false) (HistoryFormula.prime true)) X lo hi (topGiantReal x XR)) x) (‖movingDataWeight F E T‖ * ∏ i ∈ S, B i ^ (2 ^ n)) (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i hi => pow_nonneg (hB i hi) _))
    (moving_canonical_profile_bound q value hvalue childBound pivotBound F E X lo hi g D S B hB hg T hf XR a b)
    (moving_canonical_profile_cell q value hvalue childBound pivotBound F E X lo hi g D S T hf XR a b roots hS)

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRealSmooth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate SchwartzMap

theorem MovingSlotReversal.continuous_realPivot {σ : Type*}
    (value : σ → ℕ) (s : MovingSlotReversal σ) {A : Type*} [TopologicalSpace A]
    (L R : A → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => s.realPivot value (L x) (R x)) := by
  unfold realPivot
  exact ((continuous_const.mul hR).sub (continuous_const.mul hL)).div_const _

theorem MovingSlotData.continuous_realLeafModuli {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) {A : Type*} [TopologicalSpace A]
    (L R : A → ℝ) (hL : Continuous L) (hR : Continuous R) (i : TreeLeafIndex n) :
    Continuous (fun x => T.realLeafModuli value (L x) (R x) i) := by
  induction T generalizing L R with
  | leaf => exact (hL.mul hR).mul_const _
  | node s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).continuous_realPivot value L R hL hR
    cases i with
    | inl i => exact ihL _ L hp hL i
    | inr i => exact ihR _ R hp hR i

noncomputable def movingRealFourierWeight {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (L R : ℝ) : ℂ :=
  ∏ i : TreeLeafIndex n,
    let v := (fourierPolynomialFactor Polynomial.X ψ (T.leafFrequencies i) lo hi hlo hhi).value
      (T.realLeafModuli value L R i / X)
    if treeLeafTupleEquiv Bool n (transferConjugations n false) i then conj v else v

theorem movingFourierPolynomialFactors_real {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (z : ℝ) :
    smoothPolynomialWeight (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi) z =
      movingRealFourierWeight value T ψ X lo hi hlo hhi (L.eval z) (R.eval z) := by
  unfold smoothPolynomialWeight movingRealFourierWeight
  rw [← (movingLeafIndexEquiv n).prod_comp
    (fun j => (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi j).value z)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [movingFourierPolynomialFactors, Equiv.symm_apply_apply]
  split_ifs <;>
    simp only [ClippedPolynomialFactor.conjugate, ClippedPolynomialFactor.value,
      fourierPolynomialFactor, movingLeafNormalizedPolynomial_eval, T.leafPolynomials_real,
      Polynomial.eval_X]

theorem continuous_movingRealFourierWeight {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) {A : Type*} [TopologicalSpace A]
    (L R : A → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => movingRealFourierWeight value T ψ X lo hi hlo hhi (L x) (R x)) := by
  apply continuous_finsetProd
  intro i _
  have hc := (fourierPolynomialFactor Polynomial.X ψ (T.leafFrequencies i) lo hi hlo hhi).continuous_value.comp
    ((T.continuous_realLeafModuli value L R hL hR i).div_const X)
  dsimp only
  split_ifs
  · exact Complex.continuous_conj.comp hc
  · exact hc

theorem continuous_movingRealNodeCutoff {σ : Type*} (value : σ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) {A : Type*} [TopologicalSpace A]
    (L R : A → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => movingRealNodeCutoff value φ G T (L x) (R x)) := by
  have hp (g : ℝ) : Continuous (fun x => (positiveLogCutoff φ g x : ℂ)) := by
    have he (x : ℝ) := logCutoffPolynomialFactor_value Polynomial.X φ g B D hB hD hφ hlip hout x
    simp only [Polynomial.eval_X] at he
    exact ((logCutoffPolynomialFactor Polynomial.X φ g B D hB hD hφ hlip).continuous_value).congr he
  induction T generalizing L R with
  | leaf => exact continuous_const
  | @node n s CL CR u left right ihL ihR =>
    have hc := (MovingSlotData.step s CL CR u left right false).continuous_realPivot value L R hL hR
    exact (((hp (G (n + 1))).comp hc).mul (ihL _ L hc hL)).mul (ihR _ R hc hR)

noncomputable def movingRealSmoothWeight {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) : ℂ :=
  movingRealFourierWeight value T ψ X lo hi hlo hhi L R * movingRealNodeCutoff value φ G T L R

theorem movingSmoothPolynomialFactors_real {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0) (z : ℝ) :
    smoothPolynomialWeight (movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi
      φ G B D hB hD hφ hlip) z =
        movingRealSmoothWeight value T ψ X lo hi hlo hhi φ G (L.eval z) (R.eval z) := by
  rw [movingSmoothPolynomialFactors_value value T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout,
    movingFourierPolynomialFactors_real]
  rfl

theorem continuous_movingRealSmoothWeight {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {A : Type*} [TopologicalSpace A] (L R : A → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => movingRealSmoothWeight value T ψ X lo hi hlo hhi φ G (L x) (R x)) :=
  (continuous_movingRealFourierWeight value T ψ X lo hi hlo hhi L R hL hR).mul
    (continuous_movingRealNodeCutoff value φ G B D hB hD hφ hlip hout T L R hL hR)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRealKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate SchwartzMap
open MeasureTheory

theorem HistoryFormula.continuous_realEval {σ : Type*} (F : HistoryFormula σ) :
    Continuous F.realEval := by
  unfold realEval
  simp only [MvPolynomial.eval₂_eq_eval_map]
  exact (MvPolynomial.continuous_eval _).div_const _

theorem WordTransferGuard.isClosed_archimedeanAt {σ : Type*} (g : WordTransferGuard σ) :
    IsClosed {x | g.archimedeanAt x} :=
  (isClosed_le continuous_const g.pivot.continuous_realEval).inter
    ((isClosed_le g.pivot.continuous_realEval continuous_const).inter
      (isClosed_le continuous_const g.rightProduct.continuous_realEval))

theorem isClosed_movingArchimedeanGate (nodes : List MovingFormulaNode) :
    IsClosed {x | movingArchimedeanGate nodes x} := by
  induction nodes with
  | nil => simpa only [movingArchimedeanGate, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, Set.ofPred_true] using isClosed_univ
  | cons f nodes ih =>
    simpa only [movingArchimedeanGate, List.forall_mem_cons, Set.ofPred_and] using
      f.guard.isClosed_archimedeanAt.inter ih

theorem continuous_topGiantReal : Continuous (fun x : ℝ × ℝ => topGiantReal x.1 x.2) := by
  apply continuous_pi
  intro b
  cases b
  · exact continuous_fst
  · exact continuous_snd

theorem measurable_movingRealGateWeight {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (X lo hi : ℝ) :
    Measurable (fun x : ℝ × ℝ => movingRealGateWeight value T nodes X lo hi (topGiantReal x.1 x.2)) := by
  have ha : Measurable (fun x : ℝ × ℝ => movingArchimedeanFlag nodes (topGiantReal x.1 x.2)) := by
    apply Measurable.ite _ measurable_const measurable_const
    exact ((isClosed_movingArchimedeanGate nodes).preimage continuous_topGiantReal).measurableSet
  have hw : Measurable (fun x : ℝ × ℝ => movingRealWindowFlag value T X lo hi x.1 x.2) := by
    apply Measurable.ite _ measurable_const measurable_const
    have hc : IsClosed {x : ℝ × ℝ | ∀ i, T.realLeafModuli value x.1 x.2 i / X ∈ Set.Icc lo hi} := by
      simpa only [Set.ofPred_forall, Set.preimage] using isClosed_iInter (fun i : TreeLeafIndex n =>
        isClosed_Icc.preimage ((T.continuous_realLeafModuli value Prod.fst Prod.snd
          continuous_fst continuous_snd i).div_const X))
    exact hc.measurableSet
  exact ha.mul hw

theorem movingRealFourierWeight_norm {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (L R : ℝ) :
    ‖movingRealFourierWeight value T ψ X lo hi hlo hhi L R‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) := by
  have he : (SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) =
      ∏ _i : TreeLeafIndex n, SchwartzMap.seminorm ℝ 0 0 ψ := by
    simp only [Finset.prod_const, Finset.card_univ, card_treeLeafIndex]
  rw [he, movingRealFourierWeight, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have hb := (fourierPolynomialFactor Polynomial.X ψ (T.leafFrequencies i) lo hi hlo hhi).norm_value
    (T.realLeafModuli value L R i / X)
  change ‖(fourierPolynomialFactor Polynomial.X ψ (T.leafFrequencies i) lo hi hlo hhi).value
    (T.realLeafModuli value L R i / X)‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ at hb
  split_ifs
  · simpa only [Complex.norm_conj] using hb
  · exact hb

theorem movingRealNodeCutoff_norm {σ : Type*} (value : σ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, |φ x| ≤ B)
    {n : ℕ} (T : MovingSlotData σ n) (L R : ℝ) :
    ‖movingRealNodeCutoff value φ G T L R‖ ≤ B ^ (2 ^ n - 1) := by
  have hb (G x : ℝ) : ‖(positiveLogCutoff φ G x : ℂ)‖ ≤ B := by
    unfold positiveLogCutoff
    split_ifs
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hφ _
    · simpa only [Complex.ofReal_zero, norm_zero] using hB
  induction T generalizing L R with
  | leaf => simp [movingRealNodeCutoff]
  | @node n s CL CR u left right ihL ihR =>
    simp only [movingRealNodeCutoff, norm_mul]
    calc
      _ ≤ (B * B ^ (2 ^ n - 1)) * B ^ (2 ^ n - 1) := by
        apply mul_le_mul _ (ihR _ _) (norm_nonneg _) (mul_nonneg hB (pow_nonneg hB _))
        exact mul_le_mul (hb _ _) (ihL _ _) (norm_nonneg _) hB
      _ = B ^ (2 ^ (n + 1) - 1) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        have := Nat.one_le_two_pow (n := n)
        rw [pow_succ]
        omega

theorem movingRealSmoothWeight_norm {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, |φ x| ≤ B) (L R : ℝ) :
    ‖movingRealSmoothWeight value T ψ X lo hi hlo hhi φ G L R‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1) := by
  rw [movingRealSmoothWeight, norm_mul]
  exact mul_le_mul (movingRealFourierWeight_norm value T ψ X lo hi hlo hhi L R)
    (movingRealNodeCutoff_norm value φ G B hB hφ T L R) (norm_nonneg _)
    (pow_nonneg ((norm_nonneg (ψ 0)).trans (ψ.norm_le_seminorm ℝ 0)) _)

noncomputable def movingRealKernel {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) : ℂ :=
  movingRealGateWeight value T nodes X lo hi (topGiantReal L R) *
    movingRealSmoothWeight value T ψ X lo hi hlo hhi φ G L R

theorem measurable_movingRealKernel {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0) :
    Measurable (fun x : ℝ × ℝ => movingRealKernel value T nodes ψ X lo hi hlo hhi φ G x.1 x.2) :=
  (measurable_movingRealGateWeight value T nodes X lo hi).mul
    (continuous_movingRealSmoothWeight value T ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
      Prod.fst Prod.snd continuous_fst continuous_snd).measurable

theorem movingRealKernel_norm {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, |φ x| ≤ B) (L R : ℝ) :
    ‖movingRealKernel value T nodes ψ X lo hi hlo hhi φ G L R‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1) := by
  rw [movingRealKernel, norm_mul]
  exact (mul_le_mul_of_nonneg_right (movingRealGateWeight_norm value T nodes X lo hi _)
    (norm_nonneg _)).trans (by simpa only [one_mul] using
      movingRealSmoothWeight_norm value T ψ X lo hi hlo hhi φ G B hB hφ L R)

theorem integrable_movingRealKernel {σ A : Type*} [MeasurableSpace A]
    (value : σ → ℕ) {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (μ : Measure A) [IsFiniteMeasure μ]
    (L R : A → ℝ) (hL : Measurable L) (hR : Measurable R) :
    Integrable (fun x => movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (L x) (R x)) μ := by
  refine ⟨((measurable_movingRealKernel value T nodes ψ X lo hi hlo hhi φ G B D hB hD
    hφ hlip hout).comp (hL.prodMk hR)).aestronglyMeasurable, ?_⟩
  exact HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun x =>
    movingRealKernel_norm value T nodes ψ X lo hi hlo hhi φ G B hB hφ (L x) (R x))


theorem moving_recursive_real_kernel {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hf : T.Frequencies (· ≠ 0)) (XL XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => (movingWindowLeaf value X lo hi (movingDataLeaf F) x s *
          movingFourierLeaf value ψ X x s) *
            ∏ i ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g i) (Dq i) x s)
        (movingSlotCutoff value childBound pivotBound
          (movingPhiExtra value childBound pivotBound (movingDataExtra E) φ G)) n ⟨n, T, XL, XR⟩ t =
      movingResidueCoefficient q value F E g Dq S T nodes a b *
        movingRealKernel value T nodes ψ X lo hi hlo hhi φ G XL XR := by
  dsimp only
  rw [moving_complete_coefficient_factor q value hvalue childBound pivotBound F E g hg Dq S
    ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout T t hT hf XL XR,
    moving_original_canonical_coefficient q value hvalue childBound pivotBound F E X lo hi
      g Dq S T hf XL XR a b M hM hMq hL hR,
    movingSmoothPolynomialFactors_real value T Polynomial.X (Polynomial.C XR) ψ X lo hi hlo hhi
      φ G B D hB hD hφ hlip hout]
  simp only [Polynomial.eval_X, Polynomial.eval_C, movingRealKernel, mul_assoc]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalGiantWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap

noncomputable def movingOriginalGiantWeight {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (XL XR : ℕ) : ℂ :=
  recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
    (fun x s => (movingWindowLeaf value X lo hi (movingDataLeaf F) x s *
      movingFourierLeaf value ψ X x s) *
        ∏ i ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g i) (Dq i) x s)
    (movingSlotCutoff value childBound pivotBound
      (movingPhiExtra value childBound pivotBound (movingDataExtra E) φ G)) n ⟨n, T, XL, XR⟩ t

theorem movingOriginalGiantWeight_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hf : T.Frequencies (· ≠ 0)) (XL XR a b M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    movingOriginalGiantWeight q value childBound pivotBound F E g Dq S ψ X lo hi φ G T t XL XR =
      movingResidueCoefficient q value F E g Dq S T nodes a b *
        movingRealKernel value T nodes ψ X lo hi hlo hhi φ G XL XR :=
  moving_recursive_real_kernel q value hvalue childBound pivotBound F E g hg Dq S
    ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout T t hT hf XL XR a b M hM hMq hL hR

end Ostmann

end OAI

end

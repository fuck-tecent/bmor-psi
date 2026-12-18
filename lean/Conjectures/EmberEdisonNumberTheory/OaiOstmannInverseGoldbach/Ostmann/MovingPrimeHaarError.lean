import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeRowNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UniformFixedPivotHistoryEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalSeparatedBulkBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeBulk
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPairSquareLoss
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IntervalArithmeticStep
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAtomSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverages

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGuardedRow.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingGuardedRow {J : Type*} [Fintype J]
    (q : J → ℕ) (g : ∀ j, ZMod (q j) → ℂ) (D : ℕ) {M : ℕ} (t : Fin M) : ℂ :=
  if Pairwise (fun i j => (q i).Coprime (q j)) ∧ (∀ j, D.Coprime (q j)) then
    ∏ j, g j ((t.val : ZMod (q j)) * ((D * tupleCofactor q j : ℕ) : ZMod (q j))⁻¹)
  else 0


theorem movingGuardedRow_energy {J : Type*} [Fintype J]
    (q : J → ℕ) [∀ j, Fact (q j).Prime]
    (g : ∀ j, ZMod (q j) → ℂ) (D M : ℕ) (hM : (∏ j, q j) = M)
    (giant : J) (S : ∀ j, Finset (ZMod (q j)))
    (hg : ∀ x, ‖g giant x‖ ≤ 1)
    (hregular : ∀ j, j ≠ giant → g j = normalizedResidueTransform (S j))
    (hS : ∀ j, j ≠ giant → (S j).Nonempty)
    (hSp : ∀ j, j ≠ giant → (S j).card < q j) :
    (∑ t : Fin M, ‖movingGuardedRow q g D t‖ ^ 2) ≤ M := by
  by_cases h : Pairwise (fun i j => (q i).Coprime (q j)) ∧ (∀ j, D.Coprime (q j))
  · let : NeZero (∏ j, q j) := ⟨(Finset.prod_pos (fun j _ => (Fact.out : (q j).Prime).pos)).ne'⟩
    have he := moving_compensation_fourier_row_energy q h.1 giant g S hg hregular hS hSp D h.2
    rw [hM] at he
    simpa only [movingGuardedRow, ite_eq_left h, div_eq_mul_inv] using he
  · simp only [movingGuardedRow, ite_eq_right h, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, Nat.cast_nonneg]

theorem movingGuardedRow_grouped {J : Type*} [Fintype J]
    (q : J → ℕ) [∀ j, Fact (q j).Prime]
    (g : ∀ j, ZMod (q j) → ℂ) (D H : ℕ) (v : ℤ)
    (hc : Pairwise (fun i j => (q i).Coprime (q j))) (hD : ∀ j, D.Coprime (q j))
    (hH : H.Coprime (∏ j, q j)) :
    movingGuardedRow q g D (positiveIntegerPivotKey (∏ j, q j)
      (Finset.prod_pos (fun j _ => (Fact.out : (q j).Prime).pos)) H v) =
      movingRegularTransform q g (D * H) v := by
  rw [movingGuardedRow, ite_eq_left ⟨hc, hD⟩]
  have he := moving_regular_transform_grouped_key q g H D v hH
  simpa only [movingRegularTransform, Int.cast_natCast] using he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFullTransformTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance fullTransferSum_neZero {J H : Type*} (Q : J → ℕ) (L : H → ℕ)
    [∀ j, NeZero (Q j)] [∀ i, NeZero (L i)] (i : J ⊕ H) :
    NeZero (Sum.elim Q L i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance


theorem moving_full_transform_guarded {J H : Type*} [Fintype J] [Fintype H]
    (Q : J → ℕ) (L : H → ℕ) [∀ j, Fact (Q j).Prime] [∀ i, Fact (L i).Prime]
    (gQ : ∀ j, ZMod (Q j) → ℂ) (gL : ∀ i, ZMod (L i) → ℂ)
    (D M : ℕ) (hM : (∏ j, Q j) = M) (hMpos : 0 < M) (v : ℤ)
    (hQ : Pairwise (fun i j => (Q i).Coprime (Q j)))
    (hD : ∀ j, D.Coprime (Q j)) (hL : (∏ i, L i).Coprime M) :
    movingRegularTransform (Sum.elim Q L)
        (movingSumFactors Q L gQ gL) D v =
      movingGuardedRow Q gQ D (positiveIntegerPivotKey M hMpos (∏ i, L i) v) *
        movingRegularTransform L gL (M * D) v := by
  subst M
  rw [movingGuardedRow_grouped Q gQ D (∏ i, L i) v hQ hD hL]
  calc
    _ = movingRegularTransform Q gQ (D * ∏ i, L i) v *
        movingRegularTransform L gL (D * ∏ j, Q j) v := by
      convert moving_regular_transform_split Q L gQ gL D v using 1
      congr 1
      funext i
      cases i <;> rfl
    _ = _ := by rw [Nat.mul_comm (∏ j, Q j) D]


set_option maxHeartbeats 4000000 in
theorem smoothGiantPrior_full_transform_transfer
    {Y A J H : Type*} [Fintype Y] [Fintype A] [Fintype J] [Fintype H]
    (P I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPI : P ⊆ I)
    (hI : ∀ p ∈ I, 0 < p)
    (φ : ℝ → ℝ) (G : ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < smoothGiantMass P φ G)
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμmass : ∑ y, μ y = 1)
    (U : Y → ℕ) (hU : ∀ y, 0 < U y)
    (Q : Y → P → J → ℕ) [∀ y p j, Fact (Q y p j).Prime]
    (gQ : ∀ y p j, ZMod (Q y p j) → ℂ)
    (hQprod : ∀ y p, (∏ j, Q y p j) = (p : ℕ) * U y)
    (giant : J) (S : ∀ y p j, Finset (ZMod (Q y p j)))
    (hgQ : ∀ y p x, ‖gQ y p giant x‖ ≤ 1)
    (hregular : ∀ y p j, j ≠ giant → gQ y p j = normalizedResidueTransform (S y p j))
    (hS : ∀ y p j, j ≠ giant → (S y p j).Nonempty)
    (hSp : ∀ y p j, j ≠ giant → (S y p j).card < Q y p j)
    (L : Y → A → H → ℕ) [∀ y a i, Fact (L y a i).Prime]
    (gL : ∀ y a i, ZMod (L y a i) → ℂ)
    (hgL : ∀ y a i x, gL y a i (-x) = conj (gL y a i x))
    (D : Y → ℕ) (v : Y → A → ℤ) (W : Y → ℕ → A → ℂ)
    (hrowSupport : ∀ y (p : P) a, W y p a ≠ 0 →
      Pairwise (fun i j => (Q y p i).Coprime (Q y p j)) ∧
      ∀ j, (D y).Coprime (Q y p j))
    (hsupport : ∀ y p, p ∈ I → ∀ a, W y p a ≠ 0 →
      Pairwise (fun i j => (L y a i).Coprime (L y a j)) ∧
      (∏ i, L y a i).Coprime (p * U y) ∧ ∀ i, (D y).Coprime (L y a i))
    (N B V : ℕ)
    (hv : ∀ y p, p ∈ I → ∀ a, W y p a ≠ 0 → (v y a).natAbs ≤ N)
    (hL : ∀ y p, p ∈ I → ∀ a, W y p a ≠ 0 → (∏ i, L y a i) ≤ B)
    (hscale : ∀ y, μ y ≠ 0 → ∀ p, p ∈ I → 2 * N * B ≤ V * (p * U y))
    (hlarge : ∀ y a q, q.Prime → q ∣ ∏ i, L y a i → V < q) :
    Real.exp (-smoothGiantLogNormalizer P φ G) *
      ‖∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
        ∑ a, W y p a * movingRegularTransform (Sum.elim (Q y p) (L y a))
          (movingSumFactors (Q y p) (L y a) (gQ y p) (gL y a)) (D y) (v y a)‖ ^ 2 ≤
      (∑ y, μ y * (U y : ℝ) * ∑ p ∈ I, φ (Real.log p - G) *
        (pivotDiagonal (fun a => ∏ i, L y a i) (v y)
          (movingRegularCoefficient (L y) (gL y) (D y) (U y) (v y) (W y) p)).re) +
      ‖∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
        ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
          if validTransferredPivot I
              (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y) then
            let p := reconstructedPivot
              (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y)
            (φ (Real.log p - G) : ℂ) * W y p a * conj (W y p b) *
              movingRegularTransform (Sum.elim (L y a) (L y b))
                (movingSumFactors (L y a) (L y b) (gL y a) (gL y b)) (D y) s
          else 0‖ := by
  let c := fun y => movingRegularCoefficient (L y) (gL y) (D y) (U y) (v y) (W y)
  have hc (y : Y) (p : ℕ) (a : A) (h : c y p a ≠ 0) : W y p a ≠ 0 := by
    intro hz
    apply h
    simp only [c, movingRegularCoefficient, hz, zero_mul]
  have ht := smoothGiantPrior_transfer P I hP hPI hI φ G hφ hpos μ hμ hμmass U hU
    (fun y p => movingGuardedRow (Q y p) (gQ y p) (D y))
    (fun y p => by
      simpa only [Nat.cast_mul] using
        movingGuardedRow_energy (Q y p) (gQ y p) (D y) ((p : ℕ) * U y)
          (hQprod y p) giant (S y p) (hgQ y p) (hregular y p) (hS y p) (hSp y p))
    (fun y a => ∏ i, L y a i) v c
    (fun y p hp a h => (hsupport y p hp a (hc y p a h)).2.1) N B V
    (fun y p hp a h => hv y p hp a (hc y p a h))
    (fun y p hp a h => hL y p hp a (hc y p a h)) hscale
  have hsum : (∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
      ∑ a, movingGuardedRow (Q y p) (gQ y p) (D y)
        (positiveIntegerPivotKey ((p : ℕ) * U y)
          (Nat.mul_pos (hP p p.property).pos (hU y)) (∏ i, L y a i) (v y a)) * c y p a) =
      ∑ y, (μ y : ℂ) * ∑ p : P, (smoothGiantPrior P φ G p : ℂ) *
        ∑ a, W y p a * movingRegularTransform (Sum.elim (Q y p) (L y a))
          (movingSumFactors (Q y p) (L y a) (gQ y p) (gL y a)) (D y) (v y a) := by
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases hz : W y p a = 0
    · simp only [c, movingRegularCoefficient, hz, zero_mul, mul_zero]
    · have hs := hrowSupport y p a hz
      rw [moving_full_transform_guarded (Q y p) (L y a) (gQ y p) (gL y a)
        (D y) ((p : ℕ) * U y) (hQprod y p)
        (Nat.mul_pos (hP p p.property).pos (hU y)) (v y a) hs.1 hs.2
        (hsupport y p (hPI p.property) a hz).2.1]
      dsimp only [c, movingRegularCoefficient]
      ring
  rw [hsum] at ht
  have hoff (y : Y) :
      (∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
        if validTransferredPivot I
            (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y) then
          let p := reconstructedPivot
            (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y)
          (φ (Real.log p - G) : ℂ) * W y p a * conj (W y p b) *
            movingRegularTransform (Sum.elim (L y a) (L y b))
              (movingSumFactors (L y a) (L y b) (gL y a) (gL y b)) (D y) s
        else 0) =
      movingGiantOffDiagonal I V (U y) (fun a => ∏ i, L y a i) (v y)
        (fun p => φ (Real.log p - G))
        (fun p a => movingRegularCoefficient (L y) (gL y) (D y) (U y) (v y) (W y) p a) := by
    have h := movingGiantOffDiagonal_regular (L y) (gL y) (hgL y) I V (U y) (D y) (v y)
      (fun p => φ (Real.log p - G)) (W y) (hsupport y) (hlarge y)
    have hMD :
        movingGiantOffDiagonal I V (U y) (fun a => ∏ i, L y a i) (v y)
            (fun p => φ (Real.log p - G))
            (movingRegularCoefficient (L y) (gL y) (D y) (U y) (v y) (W y)) =
          movingGiantOffDiagonal I V (U y) (fun a => ∏ i, L y a i) (v y)
            (fun p => φ (Real.log p - G))
            (fun p a => movingRegularCoefficient (L y) (gL y) (D y) (U y) (v y) (W y) p a) := by
      refine congrArg (fun cc => movingGiantOffDiagonal I V (U y) (fun a => ∏ i, L y a i) (v y)
        (fun p => φ (Real.log p - G)) cc) ?_
      funext p
      funext a
      rfl
    calc
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        split_ifs
        · let p := reconstructedPivot
            (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y)
          have hFactors :
              movingSumFactors (L y a) (L y b) (gL y a) (gL y b) =
                (fun i => match i with | .inl j => gL y a j | .inr j => gL y b j) := by
            funext i
            cases i <;> rfl
          exact congrArg (fun factors =>
            (φ (Real.log p - G) : ℂ) * W y p a * conj (W y p b) *
              movingRegularTransform (Sum.elim (L y a) (L y b)) factors (D y) s) hFactors
        · rfl
      _ = _ := h.symm
      _ = _ := hMD
  have hnorm :
      (∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
        ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
          if validTransferredPivot I
              (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y) then
            let p := reconstructedPivot
              (v y a * (∏ i, L y b i) - v y b * (∏ i, L y a i)) (s * U y)
            (φ (Real.log p - G) : ℂ) * W y p a * conj (W y p b) *
              movingRegularTransform (Sum.elim (L y a) (L y b))
                (movingSumFactors (L y a) (L y b) (gL y a) (gL y b)) (D y) s
          else 0) =
      (∑ y, ((μ y * (U y : ℝ) : ℝ) : ℂ) *
        movingGiantOffDiagonal I V (U y) (fun a => ∏ i, L y a i) (v y)
          (fun p => φ (Real.log p - G))
          (fun p a => movingRegularCoefficient (L y) (gL y) (D y) (U y) (v y) (W y) p a)) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [hoff y]
  rw [hnorm]
  exact ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/NaturalHistoryEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem uniform_constituent_natural_history_energy (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K d ε : ℝ) (hd : 0 ≤ d) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop,
    ∀ {I : Type*} [Fintype I] (role : I → CopyScheduleRole) (size : I → ℕ)
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
      (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
      (p : I) (_hp : role p = .pivot n) (_hunique : ∀ j, role j = .pivot n → j = p)
      (X lo upper : ℝ) (M : ℕ)
      (P : Finset ℕ) (cells : (Σ a, Fin (size a)) → Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ naturalTransferCutoff (d * m) m n < p) →
      0 < X → 1 < X * lo → Real.exp (d * m - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      naturalTransferCutoff (d * m) m n ^ ((2 ^ (n + 1) - 1) * (n + 2)) ≤ 2 ^ h →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      constituentHistoryEnergy role size n P cells childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo upper)
        (scheduledFrequencyHistory (naturalTransferCutoff (d * m) m) n) M ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [uniform_constituent_natural_fixedPivot_energy n ψ C₀ K d ε hd hε hψ]
    with m hm
  intro I instI role size childBound pivotBound ranges i hi hu p hp hunique X lo upper M P cells
    hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  have he := hm role size childBound pivotBound ranges i hi hu X lo upper M P cells
    hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  have hf := constituent_fixedPivot_prior_fubini role size n M p hp hunique P
    (fun j => primeSubsetPrior P (cells (copyScheduleOrigin n j.val)))
    (fun j => primeSubsetPrior_mass P _ (hsub _) (hmass _))
    (fun t v => ‖fullAtomTransferWeight role childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo upper) n v
      (scheduledFrequencyHistory (naturalTransferCutoff (d * m) m) n t)‖ ^ 2)
  have hbound := (le_of_eq hf.symm).trans he
  simp only [enumeratedPartitionEquiv_rest, Sum.elim_inl, Sum.elim_inr] at hbound
  apply le_trans (le_of_eq ?_) hbound
  unfold constituentHistoryEnergy
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternLogSeparatedBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.movingPattern_log_separated_kernel_bound
    (P : PublishedProgressionInput) {B C Cell : Type*} [Fintype Cell]
    {N n m r₀ : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (hsmall : ∀ b, MovingLeafLengthLE n (small b) r₀)
    (base : Fin (N + 1) → ℕ) (childBound pivotBound : ℕ → ℕ)
    (j₀ : TreeLeafIndex n × Fin m)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)
    {tlog : ℕ} (logSlots : Fin tlog → List (Fin (N + 1))) (cb Dlog : ℝ)
    (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (rlog : ℕ) (hslots : ∀ j, (logSlots j).length ≤ rlog)
    (r : ℕ) [NeZero r]
    (p : Fin m → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (freq : ((TreeLeafIndex n × Fin m) → (ZMod r)ˣ) → ℂ)
    (spec : ∀ i, ((TreeLeafIndex n × Fin m) → (ZMod (p i))ˣ) → ℂ)
    (A : ℝ) (hA : 0 ≤ A) (hf : ∀ a, ‖freq a‖ ≤ A)
    (Q : ℕ) (hQ : 2 ≤ Q) (hMQ : (∏ i, bulkResidueModuli r p i) ≤ Q)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (primes : Finset ℕ) (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
    (hu : ∀ j c, 1 ≤ u j c) (huv : ∀ j c, u j c ≤ v j c)
    (hshort : ∀ j c, v j c ≤ u j c + 1)
    (hmassCell : ∀ j c (a : (ZMod (∏ i, bulkResidueModuli r p i))ˣ),
      ∑ q ∈ primeLogCellSet (∏ i, bulkResidueModuli r p i) a.val.val (u j c) (v j c),
        (q : ℝ)⁻¹ ≤ 2)
    (c₀ : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hP : ∀ j, primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ primes)
    (hsep : ∀ j (c d : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ), c ≠ d →
      ¬Nat.ModEq (∏ i, bulkResidueModuli r p i) c.2.val.val d.2.val.val ∨
        v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (deleted : (TreeLeafIndex n × Fin m) → Finset ℕ)
    (hdeleted : ∀ j, (∑ q ∈ primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ deleted j, (q : ℝ)⁻¹) ≠ 0)
    (δ : ℝ) (hδ : 0 ≤ δ) (H T : ℝ) (Bspec : Fin m → ℝ)
    (hBspec : ∀ i, 0 ≤ Bspec i) :
    let K := movingPatternLogIntegrand e tierB tierC t small slot perm pattern hB htier
      (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq
      φ G Bφ Dφ hBφ hDφ hφ hlip hout L U logSlots cb
    let W := (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
    let M := ∏ i, bulkResidueModuli r p i
    let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
    let label := fun (x : (TreeLeafIndex n × Fin m) → primes) j => primeCellLabel M
      (fun c : Cell × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    let a := fun z => freq (bulkResidueEquiv r p hc z).1 *
      ∏ i, spec i ((bulkResidueEquiv r p hc z).2 i)
    let err := fun c : (TreeLeafIndex n × Fin m) → Cell =>
      2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ j,
        bulkLogWeightedKernelPairBudget ψ V lo hi n
          (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 tlog rlog Bφ Dφ Dlog *
          bulkPrimeErrorFactor P Q (u j (c j))
    (∀ i, ‖(Fintype.card ((TreeLeafIndex n × Fin m) → (ZMod (p i))ˣ) : ℂ)⁻¹ *
      ∑ z, spec i z‖ ≤ δ) →
    (∀ i z, ‖spec i z‖ ≤ Bspec i) →
    (∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2) →
    (∀ j, Z j ≤ Real.exp H) →
    (∀ j q, q ∈ S j \ deleted j → Real.exp T ≤ (q : ℝ)) →
    ‖∑ x : (TreeLeafIndex n × Fin m) → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        (if Function.Injective x then a (fun j => (label x j).2) *
          K (fun j => Real.log (x j : ℕ)) else 0)‖ ≤
      (W * A) * 4 ^ Fintype.card (TreeLeafIndex n × Fin m) * δ ^ m +
        (∏ j, Z j) * ∑ c : (TreeLeafIndex n × Fin m) → Cell, ∑ z, ‖a z‖ * err c +
        (A * (∏ i, Bspec i) * W) * (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ^ 2 *
          Real.exp (H - T) +
        (A * (∏ i, Bspec i) * W) * ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ deleted j, (q : ℝ)⁻¹)) - 1) := by
  intro K W M S Z label a err hlocal hspec hmass hZ hlow
  have hW : 0 ≤ W := sq_nonneg _
  have hk : ∀ z, ‖K z‖ ≤ W := movingPatternLogIntegrand_norm e tierB tierC t small slot perm pattern hB htier
    (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq
    φ G Bφ Dφ hBφ hDφ hφ hlip hout L U logSlots cb
  have herr (c : (TreeLeafIndex n × Fin m) → Cell)
      (z : (TreeLeafIndex n × Fin m) → (ZMod M)ˣ) :
      ‖(∫ y, K y ∂Measure.pi (fun j => primeLogCellMeasure M (z j).val.val (u j (c j)) (v j (c j)))) -
        ∫ y, K y ∂Measure.pi (fun j => primeGiantMeasure P Q M (z j).val.val (u j (c j)) (v j (c j)))‖ ≤
        err c :=
    P.movingPatternLogIntegrand_comparison e tierB tierC t small slot perm pattern hB htier
      (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ
      hBφ hDφ hφ hlip hout L U logSlots cb hsmall Dlog hDlog hloglip rlog hslots hQ (fun _ => ∏ i, bulkResidueModuli r p i)
      (fun j => (z j).val.val) (fun j => u j (c j)) (fun j => v j (c j))
      (fun _ => Nat.pos_of_ne_zero (NeZero.ne _)) (fun _ => hMQ)
      (fun j => ZMod.val_coe_unit_coprime (z j)) (fun j => hu j (c j))
      (fun j => huv j (c j)) (fun j => hshort j (c j)) (fun j => hmassCell j (c j) (z j))
  have hn (x : (TreeLeafIndex n × Fin m) → primes) :
      ‖a (fun j => (label x j).2) * K (fun j => Real.log (x j : ℕ))‖ ≤ A * (∏ i, Bspec i) * W := by
    rw [norm_mul]
    apply mul_le_mul _ (hk _) (norm_nonneg _) (mul_nonneg hA (Finset.prod_nonneg fun i _ => hBspec i))
    change ‖freq _ * ∏ i, spec i _‖ ≤ _
    rw [norm_mul, norm_prod]
    exact mul_le_mul (hf _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hspec i _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hA
  have hb := @original_separated_bulk_bound (Fin m) (TreeLeafIndex n × Fin m) Cell
    inferInstance inferInstance inferInstance r inferInstance p inferInstance inferInstance hc primes u v
    (fun j c => lt_of_lt_of_le zero_lt_one (hu j c)) c₀ hP hsep deleted hdeleted
    K freq spec W A δ hW hA hδ hk hf (fun i => by
      simpa only [Fintype.card, finite_univ_canonical] using hlocal i) P Q hpage (fun c _ => err c) herr H T
    (A * (∏ i, Bspec i) * W)
    (mul_nonneg (mul_nonneg hA (Finset.prod_nonneg fun i _ => hBspec i)) hW)
  dsimp only at hb
  simpa only [a, label, S, Z, M, Fintype.card_fin, finite_univ_canonical] using hb hmass hZ hlow hn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternLogMixedPrimeSignedBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

section
variable {B C Cell : Type*} [Fintype Cell] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
  (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
  (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
  (pattern : Bool × MovingSampleIndex n → C)
  (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot)
  (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
  (base : Fin (N + 1) → ℕ) (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (hbase : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), (base i).Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
  (hr : R ^ (n + 1) ∣ (r : ℤ))
  (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
  (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
  (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ)
  (P : PublishedProgressionInput) (Q Qfreq : ℕ) (y : ℝ)
  (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
  (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (hV : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
  (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
  (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
  (hφout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)
  {tlog : ℕ} (logSlots : Fin tlog → List (Fin (N + 1))) (cb Dlog : ℝ)
  (hDlog : 0 ≤ Dlog)
  (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
  (rlog : ℕ) (hslots : ∀ j, (logSlots j).length ≤ rlog)

include hsmall hB htier hR hr hg hV hBφ hDφ hφ hlip hφout j₀ hDlog hloglip hslots in

theorem PublishedProgressionInput.movingPattern_log_mixed_prime_signed_bound
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (r₀ : ℕ) (hsmallLen : ∀ b, MovingLeafLengthLE n (small b) r₀)
    (hy : 0 ≤ y) (hQ : 2 ≤ Q) (hMQ : (∏ i, bulkResidueModuli r p i) ≤ Q)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
    (hu : ∀ j c, 1 ≤ u j c) (huv : ∀ j c, u j c ≤ v j c)
    (hshort : ∀ j c, v j c ≤ u j c + 1)
    (hmassCell : ∀ j c (a : (ZMod (∏ i, bulkResidueModuli r p i))ˣ),
      ∑ q ∈ primeLogCellSet (∏ i, bulkResidueModuli r p i) a.val.val (u j c) (v j c),
        (q : ℝ)⁻¹ ≤ 2)
    (c₀ : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hP : ∀ j, primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ primes)
    (hsep : ∀ j (c d : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ), c ≠ d →
      ¬Nat.ModEq (∏ i, bulkResidueModuli r p i) c.2.val.val d.2.val.val ∨
        v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (deleted : (TreeLeafIndex n × Fin m) → Finset ℕ)
    (hdeleted : ∀ j, (∑ q ∈ primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : Cell × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ deleted j, (q : ℝ)⁻¹) ≠ 0)
    (hdeletedBase : ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → base i ∈ deleted j)
    (hout : ∀ q ∈ outside, q.Prime) (hdeletedOut : ∀ j q, q ∈ outside → q ∈ deleted j)
    (Kspec : Fin m → ℝ) (hKspec : ∀ i, 0 ≤ Kspec i)
    (hgnorm : ∀ i z, ‖g i z‖ ≤ Kspec i)
    (δ : ℝ) (hδ : 0 ≤ δ) (H T : ℝ) :
    let data := movingPatternFinBulkData e n m t small slot perm pattern
    let freq := frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
      F E data childBound R r P Qfreq y
    let spec := fun i => frozenBulkSpectatorHaar base n m t
      (fun b => movingPatternFiniteSmall e n (small b)) (movingPatternFiniteSamples e n pattern)
      (twist i) perm (g i)
    let A := 2 * (‖movingDataWeight (F false) (E false) (data false)‖ *
      ‖movingDataWeight (F true) (E true) (data true)‖)
    let W := (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
    let M := ∏ i, bulkResidueModuli r p i
    let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
    let a := fun z => freq (bulkResidueEquiv r p hc z).1 *
      ∏ i, spec i ((bulkResidueEquiv r p hc z).2 i)
    let err := fun c : (TreeLeafIndex n × Fin m) → Cell =>
      2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ j,
        bulkLogWeightedKernelPairBudget ψ V lo hi n
          (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 tlog rlog Bφ Dφ Dlog *
          bulkPrimeErrorFactor P Q (u j (c j))
    (∀ i, ‖(Fintype.card ((TreeLeafIndex n × Fin m) → (ZMod (p i))ˣ) : ℂ)⁻¹ *
      ∑ z, spec i z‖ ≤ δ) →
    (∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2) →
    (∀ j, Z j ≤ Real.exp H) →
    (∀ j q, q ∈ S j \ deleted j → Real.exp T ≤ (q : ℝ)) →
    ‖∑ x : (TreeLeafIndex n × Fin m) → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        movingPatternLogPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
          childBound pivotBound hfreq F E outside R r p g twist P Qfreq y ψ X lo hi hlo hhi φ G L U logSlots cb x‖ ≤
      (W * A) * 4 ^ Fintype.card (TreeLeafIndex n × Fin m) * δ ^ m +
        (∏ j, Z j) * ∑ c : (TreeLeafIndex n × Fin m) → Cell, ∑ z, ‖a z‖ * err c +
        (A * (∏ i, Kspec i ^ (2 ^ (n + 1))) * W) *
          (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ^ 2 * Real.exp (H - T) +
        (A * (∏ i, Kspec i ^ (2 ^ (n + 1))) * W) *
          ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ deleted j, (q : ℝ)⁻¹)) - 1) := by
  intro data freq spec A W M S Z a err hlocal hmass hZ hlow
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hf (z) : ‖freq z‖ ≤ A :=
    frozenBulkFrequencyFactor_norm_le base (movingPatternBulkEmbedding e slot) outside
      F E data childBound R r P Qfreq y hy z
  have hspec (i) (z) : ‖spec i z‖ ≤ Kspec i ^ (2 ^ (n + 1)) :=
    frozenBulkSpectatorHaar_norm_le base n m t _ _ (twist i) perm (g i) (Kspec i)
      (hKspec i) (hgnorm i) z
  have heq := movingPatternLogPrimeBulkHaar_mean e tierB tierC t small slot perm pattern hsmall hB htier
    base primes hprimes hbase childBound pivotBound hfreq F E outside R r hR hr p hc g hg twist
    P Qfreq y j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U logSlots cb
    u v c₀ S deleted (fun _ => Finset.Subset.refl _) hdeletedBase hout hdeletedOut
  dsimp only at heq
  rw [heq]
  have hb := P.movingPattern_log_separated_kernel_bound e tierB tierC t small slot perm pattern hB htier
    hsmallLen base childBound pivotBound j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ
    hφ hlip hφout L U logSlots cb Dlog hDlog hloglip rlog hslots r p hc freq spec A hA hf Q hQ hMQ hpage primes u v hu huv hshort
    hmassCell c₀ hP hsep deleted hdeleted δ hδ H T (fun i => Kspec i ^ (2 ^ (n + 1)))
    (fun i => pow_nonneg (hKspec i) _)
  exact hb hlocal hspec hmass hZ hlow

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem movingReducedResidueWeight_norm {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (a b : ℤ) (z : ℂ) :
    ‖movingReducedResidueWeight value outside T a b z‖ ≤ ‖z‖ := by
  unfold movingReducedResidueWeight
  split_ifs <;> simp

theorem movingReducedPairResidueCoefficient_norm {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (B : I → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hg : ∀ i ∈ S, ∀ z, ‖g i z‖ ≤ B i)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode) (a b : ℕ) :
    ‖movingReducedPairResidueCoefficient q value outside F E g Dq S T nodes a b‖ ≤
      (‖movingDataWeight (F false) (E false) (T false)‖ * ∏ i ∈ S, B i ^ (2 ^ n)) *
      (‖movingDataWeight (F true) (E true) (T true)‖ * ∏ i ∈ S, B i ^ (2 ^ n)) := by
  unfold movingReducedPairResidueCoefficient
  rw [norm_mul, Complex.norm_conj]
  apply mul_le_mul
  · exact (movingReducedResidueWeight_norm value outside _ a b _).trans
      (movingResidueCoefficient_norm q value _ _ g _ S B hB hg _ _ a b)
  · exact (movingReducedResidueWeight_norm value outside _ a b _).trans
      (movingResidueCoefficient_norm q value _ _ g _ S B hB hg _ _ a b)
  · exact norm_nonneg _
  · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun i hi => pow_nonneg (hB i hi) _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedSupportedPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate SchwartzMap

noncomputable def movingOriginalSupportedPair {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (t : Bool → FrequencyTree ℤ n)
    (XL XR : ℕ) : ℂ :=
  movingSupportedWeight value outside (T false) XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (F false) (E false) g (Dq false) S
        ψ X lo hi φ G (T false) (t false) XL XR) *
    conj (movingSupportedWeight value outside (T true) XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (F true) (E true) g (Dq true) S
        ψ X lo hi φ G (T true) (t true) XL XR))

theorem movingOriginalSupportedPair_separated_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (hcover : ∀ p ∈ outside, ∃ i ∈ S, q i = p)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (t : Bool → FrequencyTree ℤ n)
    (hT : ∀ side, (T side).Follows (t side)) (hf : ∀ side, (T side).Frequencies (· ≠ 0))
    (hlevels : ∀ side, (T side).Levels tier) (hcoh : ∀ side, (T side).RegularCoherent)
    (hc : ∀ side, (T side).CompensationPrimeData value)
    (hsmall : ∀ side i, (T side).Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ side i, (T side).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (R : ℤ) (hR : ∀ side, (T side).frequencyProduct ∣ R)
    (hsmallR : ∀ i, IsCoprime (value i : ℤ) R)
    (hden : ∀ side i, i ∈ S → (T side).ModularDenominators value (q i))
    (Reg : ℕ)
    (hregular : ∀ side, MovingSlotReversal.naturalProduct value (T side).regularSlots = Reg)
    (M : ℕ) (hfrequency : R ^ (n + 1) ∣ (M : ℤ))
    (hsquare : ∀ side, ∀ o ∈ (T side).occurrences,
      ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hspectator : ∀ i ∈ S, (q i : ℤ) ∣ M)
    (XL XR : ℕ) (hXL : XL.Coprime Reg) (hXR : XR.Coprime Reg) :
    let hv := fun i => (hprime i).ne_zero
    let nodes := fun side => (T side).formulaNodes value hv childBound pivotBound (hf side)
      (.prime false) (.prime true)
    let c := movingSeparatedPairResidueCoefficient q value outside F E g Dq S T nodes R
    movingOriginalSupportedPair q value outside childBound pivotBound F E g Dq S ψ X lo hi φ G
        T t XL XR =
      if XL.Coprime XR then c (XL % M) (XR % M) *
        movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G XL XR else 0 := by
  let hv := fun i => (hprime i).ne_zero
  let nodes := fun side => (T side).formulaNodes value hv childBound pivotBound (hf side)
    (.prime false) (.prime true)
  let oldM := movingReducedPairModulus value hv outside childBound pivotBound T hf q S
  have ht := movingReducedPairModulus_tests value hv outside childBound pivotBound T hf q S
  have he := movingOriginalGiantWeight_reduced_pair_factor q tier value hprime hdisjoint outside
    childBound pivotBound F E g hg Dq S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    T t hT hf hlevels hcoh hc hsmall hfmod Reg hregular
    XL XR (XL % oldM) (XR % oldM) oldM ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XL oldM).symm)
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XR oldM).symm)
  have hback := movingReducedPairResidueCoefficient_modEq q value hv outside childBound pivotBound
    F E g Dq S T hf (XL % oldM) (XR % oldM) XL XR
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XL oldM))
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XR oldM))
  have hsep := movingReducedPairResidueCoefficient_eq_separated q tier value hprime hdisjoint outside
    childBound pivotBound F E g Dq S hcover (fun i _ => hg i) T hlevels hf hsmall hfmod R hR hsmallR
    (fun side => (hc side).distinct) hden XL XR
  have hforward := movingSeparatedPairResidueCoefficient_modEq q value outside F E g Dq S T nodes R hf hR
    XL XR (XL % M) (XR % M) M hfrequency hsquare hspectator
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XL M).symm)
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XR M).symm)
  change movingOriginalSupportedPair q value outside childBound pivotBound F E g Dq S
    ψ X lo hi φ G T t XL XR =
    if XL.Coprime XR ∧ XL.Coprime Reg ∧ XR.Coprime Reg then
      movingReducedPairResidueCoefficient q value outside F E g Dq S T nodes
        (XL % oldM) (XR % oldM) *
        movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G XL XR else 0 at he
  dsimp only at hsep ⊢
  rw [hback, hsep, hforward] at he
  by_cases hp : XL.Coprime XR
  · rw [ite_eq_left ⟨hp, hXL, hXR⟩] at he
    rw [ite_eq_left hp]
    exact he
  · rw [ite_eq_right (fun h => hp h.1)] at he
    rw [ite_eq_right hp]
    exact he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedRegularFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate SchwartzMap

theorem movingOriginalSupportedSeparatedRegular_modulus_factor {σ I J : Type*} [Fintype J] (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (hcover : ∀ p ∈ outside, ∃ i ∈ S, q i = p)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (Jleft Jright : ℝ) (diagonal : Bool)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (t : Bool → FrequencyTree ℤ n)
    (hT : ∀ side, (T side).Follows (t side)) (hf : ∀ side, (T side).Frequencies (· ≠ 0))
    (hlevels : ∀ side, (T side).Levels tier) (hcoh : ∀ side, (T side).RegularCoherent)
    (hc : ∀ side, (T side).CompensationPrimeData value)
    (hsmall : ∀ side i, (T side).Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ side i, (T side).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (R : ℤ) (hR : ∀ side, (T side).frequencyProduct ∣ R)
    (hsmallR : ∀ i, IsCoprime (value i : ℤ) R)
    (hden : ∀ side i, i ∈ S → (T side).ModularDenominators value (q i))
    (reg : J → ℕ) [∀ i, Fact (reg i).Prime]
    (hregular : ∀ side, MovingSlotReversal.naturalProduct value (T side).regularSlots = ∏ i, reg i)
    (active : J → Bool) (s : ℤ) (other : ∀ i, ZMod (reg i)) (greg : ∀ i, ZMod (reg i) → ℂ)
    (M : ℕ) (hfrequency : R ^ (n + 1) ∣ (M : ℤ))
    (hsquare : ∀ side, ∀ o ∈ (T side).occurrences,
      ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hspectator : ∀ i ∈ S, (q i : ℤ) ∣ M)
    (hregM : ∀ i, reg i ∣ M) (XL XR : ℕ) :
    let nodes := fun side => (T side).formulaNodes value (fun i => (hprime i).ne_zero)
      childBound pivotBound (hf side) (.prime false) (.prime true)
    let c := fun a b => movingSeparatedPairResidueCoefficient q value outside F E g Dq S T nodes R a b *
      (guardedRegularMultiplier reg active s other greg a b : ℂ)
    movingOriginalSupportedOuterPair q value outside childBound pivotBound F E g Dq S ψ X lo hi φ G
        Jleft Jright diagonal T t XL XR *
        (naturalRegularMultiplier reg active s other greg XL XR : ℂ) =
      if XL.Coprime XR then c (XL % M) (XR % M) *
        movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal XL XR else 0 := by
  dsimp only
  let hv := fun i => (hprime i).ne_zero
  let nodes := fun side => (T side).formulaNodes value hv childBound pivotBound (hf side)
    (.prime false) (.prime true)
  let oldM := movingReducedPairModulus value hv outside childBound pivotBound T hf q S
  have he := movingOriginalSupportedOuterPair_reduced_factor q tier value hprime hdisjoint outside
    childBound pivotBound F E g hg Dq S ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD
    hφ hlip hout diagonal T t hT hf hlevels hcoh hc hsmall hfmod (∏ i, reg i) hregular XL XR
  have hback := movingReducedPairResidueCoefficient_modEq q value hv outside childBound pivotBound
    F E g Dq S T hf (XL % oldM) (XR % oldM) XL XR
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XL oldM))
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XR oldM))
  have hsep := movingReducedPairResidueCoefficient_eq_separated q tier value hprime hdisjoint outside
    childBound pivotBound F E g Dq S hcover (fun i _ => hg i) T hlevels hf hsmall hfmod R hR hsmallR
    (fun side => (hc side).distinct) hden XL XR
  have hforward := movingSeparatedPairResidueCoefficient_modEq q value outside F E g Dq S T nodes R hf hR
    XL XR (XL % M) (XR % M) M hfrequency hsquare hspectator
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XL M).symm)
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XR M).symm)
  dsimp only at he hsep
  rw [hback, hsep, hforward] at he
  have hm := multiply_regular_after_support reg active s other greg XL XR _ _ _ he
  have hgmod := guardedRegularMultiplier_modEq reg active s other greg XL XR (XL % M) (XR % M) M
    hregM (Nat.mod_modEq XL M).symm (Nat.mod_modEq XR M).symm
  rw [hgmod] at hm
  exact hm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWeightedDiagonalMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingWeightedDiagonalKernel {σ I B : Type*} {n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (W : (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ)
    (y : B → σ) (a : MovingSampleSlots σ n × MovingSampleSlots σ n) : ℂ :=
  let H := fun b XL XR =>
    let T := buildMovingSlotData n (t b) (treeLeafMap (List.map y) n small)
      (treeLeafMap (List.map y) n bulk) (if b then a.2 else a.1)
    movingSupportedWeight value outside T XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (fun _ => f)
        (fun _ _ _ _ => 1) g Dq S ψ X lo hi φ G T (t b) XL XR)
  complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
    (H false ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
      star (H true ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
      W y x z))

noncomputable def movingWeightedDiagonalMean {σ I B : Type*}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (W : (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ) : ℂ :=
  ∑ y : B → σ, ((∏ b, ν b (y b) : ℝ) : ℂ) *
    complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
      (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
        g Dq S ψ X lo hi φ G n (t false) (treeLeafMap (List.map y) n small)
        (treeLeafMap (List.map y) n bulk) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
      star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
        g Dq S ψ X lo hi φ G n (t true) (treeLeafMap (List.map y) n small)
        (treeLeafMap (List.map y) n bulk) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
      W y x z))

theorem movingWeightedDiagonalMean_patterns {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (W : (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ)
    (N : Setoid (Bool × MovingSampleIndex n) → ℕ)
    (e : ∀ s : Setoid (Bool × MovingSampleIndex n), Fin (N s + 1) ≃ B ⊕ Quotient s) :
    let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
    movingWeightedDiagonalMean q value outside μ ν childBound pivotBound f g Dq S
      ψ X lo hi φ G n t small bulk W u v r w center =
    ∑ s : Setoid (Bool × MovingSampleIndex n), ∑ x : Fin (N s + 1) → σ,
      movingOriginalPatternWeight (e s) μ ν value n (fun i => Quotient.mk'' i)
        (fun x => movingWeightedDiagonalKernel q value outside childBound pivotBound f g Dq S
          ψ X lo hi φ G t small bulk W u v r w center
          (fun b => x ((e s).symm (.inl b)))
          ((movingSamplePairCoordinates σ n).symm
            (fun i => x ((e s).symm (.inr (Quotient.mk'' i)))))) x := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  let H := movingWeightedDiagonalKernel q value outside childBound pivotBound f g Dq S
    ψ X lo hi φ G t small bulk W u v r w center
  have hpair (y : B → σ) :
      complexPrimeInterval 1 0 r w (fun z => complexIntegerInterval 1 0 u v center (fun x =>
        (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (t false) (treeLeafMap (List.map y) n small)
          (treeLeafMap (List.map y) n bulk) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊ *
        star (movingOriginalSampleAverage q value outside μ childBound pivotBound (fun _ => f)
          g Dq S ψ X lo hi φ G n (t true) (treeLeafMap (List.map y) n small)
          (treeLeafMap (List.map y) n bulk) ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊)) *
        W y x z)) =
      ∑ s : Setoid (Bool × MovingSampleIndex n),
        ∑ a : {a : Quotient s → σ // Function.Injective a},
          (internalPatternWeight (fun i => Quotient.mk'' i)
            (fun i => μ (movingSampleTier i.2)) value a.val : ℂ) *
          H y ((movingSamplePairCoordinates σ n).symm (fun i => a.val (Quotient.mk'' i))) := by
    simp_rw [movingOriginalSampleAverage_compensated]
    exact movingCompensatedAverage_diagonal_patterns μ value n _ _ _ u v r w center
  unfold movingWeightedDiagonalMean
  simp_rw [hpair]
  exact moving_external_pattern_mean μ ν value n H N e

theorem movingWeightedDiagonalMean_zero_frequency {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (f : ℤ → ℂ) (hf : f 0 = 0)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (W : (B → σ) → ℝ → ℝ → ℂ) (u v r w center : ℝ)
    (side : Bool) (hzero : ¬ ∀ s ∈ allFrequencyList n (t side), s ≠ 0) :
    movingWeightedDiagonalMean q value outside μ ν childBound pivotBound f g Dq S
      ψ X lo hi φ G n t small bulk W u v r w center = 0 := by
  have hz := movingOriginalSampleAverage_zero_frequency q value outside μ childBound pivotBound
    (fun _ => f) (fun _ _ => hf) g Dq S ψ X lo hi φ G n (t side)
  unfold movingWeightedDiagonalMean
  cases side <;>
    simp_rw [hz _ _ _ _ hzero] <;>
    simp only [star_zero, zero_mul, mul_zero, complexPrimeInterval, complexIntegerInterval,
      Finset.sum_const_zero, ite_self]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWeightedDiagonalRelabel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingPatternExternalMultiplier {J : Type*} [Fintype J] {N : ℕ}
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (reg : J → Fin (N + 1)) (active : J → Bool)
    (other : (Fin (N + 1) → primes) → J → ℤ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ) (φ : ℝ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (x : Fin (N + 1) → primes) (z y : ℝ) : ℂ :=
  let q := fun j => (x (reg j) : ℕ)
  let _ : ∀ j, Fact (q j).Prime := fun j => ⟨hprimes _ (x (reg j)).property⟩
  (giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℂ) *
    (naturalRegularMultiplier q active sreg (fun j => (other x j : ZMod (q j)))
      (fun j => greg (q j)) ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℝ)

theorem movingWeightedDiagonalKernel_fin {B C J : Type*} [Fintype J] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (pattern : Bool × MovingSampleIndex n → C)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
    (g : ∀ i, ZMod (p i) → ℂ) (Dq : ∀ i, (ZMod (p i))ˣ)
    (reg : J → Fin (N + 1)) (active : J → Bool)
    (other : (Fin (N + 1) → primes) → J → ℤ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (sreg : ℤ)
    (f : ℤ → ℂ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (u v a b center : ℝ)
    (W : (B → primes) → ℝ → ℝ → ℂ)
    (x : Fin (N + 1) → primes)
    (hW : ∀ z y, W (fun j => x (e.symm (.inl j))) z y =
      movingPatternExternalMultiplier primes hprimes reg active other greg sreg φ
        Jleft Jright diagonal x z y) :
    movingWeightedDiagonalKernel p (fun q : primes => (q : ℕ)) outside
      childBound pivotBound f g Dq Finset.univ ψ X lo hi φ G t small
      (bulkSlotLeaves n m slot) W u v a b center
      (fun j => x (e.symm (.inl j)))
      ((movingSamplePairCoordinates primes n).symm
        (fun i => x (e.symm (.inr (pattern i))))) =
    movingOriginalPatternDiagonalObservable e t small slot pattern primes hprimes p g Dq
      reg active sreg other greg f outside childBound pivotBound
      ψ X lo hi φ G Jleft Jright diagonal u v a b center x := by
  have heval (side : Bool) :
      (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern side).map x =
      buildMovingSlotData n (t side)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n (bulkSlotLeaves n m slot))
        (movingPatternSamples primes n (fun i => x (e.symm (.inr (pattern i)))) side) := by
    have hbulk : movingPatternBulkLeaves n m slot (Equiv.refl _) =
        fun _ => bulkSlotLeaves n m slot := by
      funext b
      cases b <;> rfl
    rw [movingPatternFinBulkData, hbulk]
    exact movingPatternFinData_evaluate e t (fun _ => small)
      (fun _ => bulkSlotLeaves n m slot) pattern x side
  have hterm (side : Bool) (XL XR : ℕ) :
      let T := buildMovingSlotData n (t side)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n small)
        (treeLeafMap (List.map (fun j => x (e.symm (.inl j)))) n (bulkSlotLeaves n m slot))
        (movingPatternSamples primes n (fun i => x (e.symm (.inr (pattern i)))) side)
      movingSupportedWeight (fun q : primes => (q : ℕ)) outside T XL XR
        (movingOriginalGiantWeight p (fun q : primes => (q : ℕ)) childBound pivotBound
          (fun _ => f) (fun _ _ _ _ => 1) g Dq Finset.univ ψ X lo hi φ G T (t side) XL XR) =
      movingSupportedWeight (fun i => (x i : ℕ)) outside
        (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern side) XL XR
        (movingOriginalGiantWeight p (fun i => (x i : ℕ)) childBound pivotBound
          (fun _ => f) (fun _ _ _ _ => 1) g Dq Finset.univ ψ X lo hi φ G
          (movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern side)
          (t side) XL XR) := by
    dsimp only
    rw [← heval side, movingOriginalGiantWeight_map, movingSupportedWeight_map]
    rfl
  unfold movingOriginalPatternDiagonalObservable
  unfold movingWeightedDiagonalKernel
  dsimp only
  rw [← movingPatternSamples_pair]
  dsimp only
  apply congrArg (complexPrimeInterval 1 0 a b)
  funext y
  apply congrArg (complexIntegerInterval 1 0 u v center)
  funext z
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [hterm false, hterm true]
  rw [hW z y]
  unfold movingPatternExternalMultiplier movingOriginalSupportedOuterPair
  dsimp only
  exact (mul_assoc _ _ _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateExternalMultiplier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingTemplateExternalMultiplier
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n r m : ℕ)
    (active : MovingRegularSlot n r m → Bool) (outside : List ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (φ : ℝ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool)
    (x : MovingRegularSlot n r m → P) (z y : ℝ) : ℂ :=
  let q := fun i => (x i : ℕ)
  let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (x i).property⟩
  (giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℂ) *
    (naturalRegularMultiplier q active s
      (fun i => ((outside.prod * tupleCofactor q i : ℕ) : ZMod (q i)))
      (fun i => greg (q i)) ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℝ)

theorem movingTemplateExternalMultiplier_pattern {C : Type*} {N : ℕ}
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n r m : ℕ)
    (e : Fin (N + 1) ≃ MovingRegularSlot n r m ⊕ C)
    (active : MovingRegularSlot n r m → Bool) (outside : List ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (φ : ℝ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool)
    (x : Fin (N + 1) → P) (z y : ℝ) :
    movingTemplateExternalMultiplier P hP n r m active outside greg s φ Jleft Jright diagonal
      (fun i => x (e.symm (.inl i))) z y =
    movingPatternExternalMultiplier P hP
      (movingPatternRegularSlots e n m (movingTemplateSmall n r m) (movingTemplateBulk n r m)).get
      (fun i => active (movingPatternTemplateEquiv n r m e i))
      (fun x => movingRegularOther (fun j => (x j : ℕ)) outside
        (movingPatternRegularSlots e n m (movingTemplateSmall n r m) (movingTemplateBulk n r m)))
      greg s φ Jleft Jright diagonal x z y := by
  have h := movingTemplate_pattern_multiplier n r m e (fun i => (x i : ℕ))
    (fun i => hP _ (x i).property) active outside greg ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ s
  unfold movingTemplateExternalMultiplier movingPatternExternalMultiplier
  dsimp only
  exact congrArg (fun a : ℝ =>
    (giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℂ) * a) h.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingMaskedBulkAction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem selectedBulkPerm_active {B J : Type*} (slot : J ↪ B)
    (active : B → Bool) (hactive : ∀ j, active (slot j) = true)
    (e : Equiv.Perm J) (i : B) : active (selectedBulkPerm slot e i) = active i := by
  obtain ⟨j, rfl⟩ := (selectedIndexEquiv slot).surjective i
  cases j with
  | inl j => simp only [selectedIndexEquiv_inl, selectedBulkPerm_bulk, hactive]
  | inr j =>
    change active (selectedBulkPerm slot e j.val) = active j.val
    rw [selectedBulkPerm_nonbulk slot e j.val j.property]

theorem movingTemplateExternalMultiplier_bulk_action
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n r m : ℕ)
    (active : MovingRegularSlot n r m → Bool)
    (hactive : ∀ j, active (movingTemplateBulk n r m j) = true)
    (outside : List ℕ) (greg : ∀ q : ℕ, ZMod q → ℂ) (s : ℤ) (φ : ℝ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (x : MovingRegularSlot n r m → P) (z y : ℝ) :
    movingTemplateExternalMultiplier P hP n r m active outside greg s φ Jleft Jright diagonal
      (selectedBulkSample (movingTemplateBulk n r m) e x) z y =
    movingTemplateExternalMultiplier P hP n r m active outside greg s φ Jleft Jright diagonal x z y := by
  let E := (selectedBulkPerm (movingTemplateBulk n r m) e).symm
  let q := fun i => (x i : ℕ)
  let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (x i).property⟩
  let _ : ∀ i, Fact (q (E i)).Prime := fun i => ⟨hP _ (x (E i)).property⟩
  have ha : (fun i => active (E i)) = active := by
    funext i
    exact selectedBulkPerm_active (movingTemplateBulk n r m) active hactive e.symm i
  have h := naturalRegularMultiplier_equiv E q (fun i => hP _ (x i).property) active greg
    outside.prod ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ s
  dsimp only at h
  rw [ha] at h
  unfold movingTemplateExternalMultiplier
  dsimp only
  exact congrArg (fun a : ℝ =>
    (giantOuterWeight φ Jleft Jright diagonal ⌊Real.exp z⌋₊ ⌊Real.exp y⌋₊ : ℂ) * a) h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PrimeSquareFibers.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def primeSquareFiberEquiv (p : ℕ) [Fact p.Prime]
    (z : (ZMod p)ˣ × (ZMod p)ˣ) :
    {w : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ //
      primePairResidueReduction (dvd_pow_self p (by decide : 2 ≠ 0)) w = z} ≃
      SquareLiftPairs p (z.1 : ZMod p) (z.2 : ZMod p) where
  toFun w :=
    (⟨w.1.1, congrArg (fun t : (ZMod p)ˣ × (ZMod p)ˣ => (t.1 : ZMod p)) w.2⟩,
      ⟨w.1.2, congrArg (fun t : (ZMod p)ˣ × (ZMod p)ˣ => (t.2 : ZMod p)) w.2⟩)
  invFun v := by
    have hx : squareReduction p (v.1 : ZMod (p ^ 2)) ≠ 0 := by
      rw [v.1.property]
      exact Units.ne_zero z.1
    have hy : squareReduction p (v.2 : ZMod (p ^ 2)) ≠ 0 := by
      rw [v.2.property]
      exact Units.ne_zero z.2
    let ux := ((isUnit_square_iff (v.1 : ZMod (p ^ 2))).mpr hx).unit
    let uy := ((isUnit_square_iff (v.2 : ZMod (p ^ 2))).mpr hy).unit
    refine ⟨(ux, uy), ?_⟩
    apply Prod.ext <;> apply Units.ext
    · change squareReduction p (ux : ZMod (p ^ 2)) = (z.1 : ZMod p)
      rw [IsUnit.unit_spec]
      exact v.1.property
    · change squareReduction p (uy : ZMod (p ^ 2)) = (z.2 : ZMod p)
      rw [IsUnit.unit_spec]
      exact v.2.property
  left_inv w := by
    apply Subtype.ext
    apply Prod.ext <;> apply Units.ext <;> exact IsUnit.unit_spec _
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;> exact IsUnit.unit_spec _

noncomputable def primeSquareDecompose (p : ℕ) [Fact p.Prime] :
    ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) ≃
      Σ z : (ZMod p)ˣ × (ZMod p)ˣ, SquareLiftPairs p (z.1 : ZMod p) (z.2 : ZMod p) :=
  (Equiv.sigmaFiberEquiv
    (primePairResidueReduction (dvd_pow_self p (by decide : 2 ≠ 0)))).symm.trans
      (Equiv.sigmaCongrRight (primeSquareFiberEquiv p))

theorem primeSquare_average (p : ℕ) [Fact p.Prime]
    (F : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ → ℂ) :
    (Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ * (∑ z, F z) =
      (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℂ)⁻¹ *
        ∑ z : (ZMod p)ˣ × (ZMod p)ˣ, ((p : ℂ) ^ 2)⁻¹ *
          ∑ v : SquareLiftPairs p (z.1 : ZMod p) (z.2 : ZMod p),
            F ((primeSquareDecompose p).symm ⟨z, v⟩) := by
  let e := primeSquareDecompose p
  have hc : Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) =
      Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) * p ^ 2 := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [squareLiftPairs_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hs := e.symm.sum_comp F
  rw [Fintype.sum_sigma] at hs
  rw [← hs, hc, Nat.cast_mul, Nat.cast_pow, mul_inv_rev, ← Finset.mul_sum]
  ring

theorem primeSquareDecompose_symm_values (p : ℕ) [Fact p.Prime]
    (z : (ZMod p)ˣ × (ZMod p)ˣ) (v : SquareLiftPairs p (z.1 : ZMod p) (z.2 : ZMod p)) :
    ((((primeSquareDecompose p).symm ⟨z, v⟩).1 : ZMod (p ^ 2)),
      (((primeSquareDecompose p).symm ⟨z, v⟩).2 : ZMod (p ^ 2))) =
      (v.1.val, v.2.val) := by
  exact congrArg (fun w : SquareLiftPairs p (z.1 : ZMod p) (z.2 : ZMod p) =>
    (w.1.val, w.2.val)) ((primeSquareFiberEquiv p z).apply_symm_apply v)

theorem primeSquare_raw_average (p : ℕ) [Fact p.Prime]
    (F : ZMod (p ^ 2) → ZMod (p ^ 2) → ℂ) :
    (Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ, F z.1 z.2) =
      (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℂ)⁻¹ *
        ∑ z : (ZMod p)ˣ × (ZMod p)ˣ, ((p : ℂ) ^ 2)⁻¹ *
          ∑ v : SquareLiftPairs p (z.1 : ZMod p) (z.2 : ZMod p), F v.1.val v.2.val := by
  have h := primeSquare_average p
    (fun z : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ => F z.1 z.2)
  have he (z : (ZMod p)ˣ × (ZMod p)ˣ)
      (v : SquareLiftPairs p (z.1 : ZMod p) (z.2 : ZMod p)) :
      F ((primeSquareDecompose p).symm ⟨z, v⟩).1
          ((primeSquareDecompose p).symm ⟨z, v⟩).2 = F v.1.val v.2.val :=
    congrArg (fun a : ZMod (p ^ 2) × ZMod (p ^ 2) => F a.1 a.2)
      (primeSquareDecompose_symm_values p z v)
  simpa only [he] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeHaarError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingInternalPrimeAverage_base_norm_le {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    ‖(Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2)‖ ≤
      (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℝ)⁻¹ *
        ∑ z : (ZMod p)ˣ × (ZMod p)ˣ, ‖movingInternalBaseFactor value T p z.1 z.2‖ := by
  rw [primeSquare_raw_average p (movingInternalPairFactor value T p), norm_mul,
    norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ =>
    movingInternalPairFactor_normalized_fiber_norm_le value T p z.1 z.2)

theorem movingInternalPrimeAverage_base_error {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0)) :
    ‖(Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2) -
      (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℂ)⁻¹ *
        (∑ z : (ZMod p)ˣ × (ZMod p)ˣ, movingInternalBaseFactor value T p z.1 z.2)‖ ≤
      (2 * (2 ^ n - 1 : ℕ) / (p : ℝ)) *
        ((Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℝ)⁻¹ *
          ∑ z : (ZMod p)ˣ × (ZMod p)ˣ, ‖movingInternalBaseFactor value T p z.1 z.2‖) := by
  let c : ℂ := (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℂ)⁻¹
  let w : ℝ := (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℝ)⁻¹
  let K : ℝ := 2 * (2 ^ n - 1 : ℕ) / (p : ℝ)
  let H := fun z : (ZMod p)ˣ × (ZMod p)ˣ => ((p : ℂ) ^ 2)⁻¹ *
    ∑ v : SquareLiftPairs p z.1 (z.2 : ZMod p), movingInternalPairFactor value T p v.1.1 v.2.1
  let G := fun z : (ZMod p)ˣ × (ZMod p)ˣ => movingInternalBaseFactor value T p z.1 z.2
  have havg : (Fintype.card ((ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
      (∑ z : (ZMod (p ^ 2))ˣ × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2) =
      c * ∑ z, H z := by
    exact primeSquare_raw_average p (movingInternalPairFactor value T p)
  have he (z : (ZMod p)ˣ × (ZMod p)ˣ) : ‖H z - G z‖ ≤ K * ‖G z‖ :=
    movingInternalPairFactor_normalized_fiber_error tier value hprime hdisjoint T hlevels p hf
      z.1 z.2 (Units.ne_zero z.2)
  have hc : ‖c‖ = w := by simp only [c, w, norm_inv, Complex.norm_natCast]
  have hw : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [havg]
  change ‖c * (∑ z, H z) - c * (∑ z, G z)‖ ≤ K * (w * ∑ z, ‖G z‖)
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hc]
  calc
    w * ‖∑ z, (H z - G z)‖ ≤ w * ∑ z, ‖H z - G z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ ≤ w * ∑ z, K * ‖G z‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => he z) hw
    _ = _ := by rw [← Finset.mul_sum]; ring

end Ostmann

end OAI

end

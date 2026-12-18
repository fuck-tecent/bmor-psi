import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterSlices
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FiniteArithmeticStep.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical

theorem scheduled_arithmetic_transfer_finite {I A Z : Type*}
    [Fintype I] [Fintype A] [Fintype Z]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (hpivot : ∀ k ≤ n, role (pivot k) = .pivot k) (e : Fin r ≃ CurrentPivotConstituent role n) (hist : A → FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hκ : ∀ i p, p ∈ P → ‖κ i p‖ ≤ 1)
    (Q : Fin r → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (S : Finset (Fin r → P)) (hS : ∀ x ∈ S, Function.Injective x)
    (T : Finset ℕ) (hT : ∀ M ∈ T, 0 < M) (hST : ∀ x ∈ S, (∏ i, (x i : ℕ)) ∈ T)
    (L : A → CopyScheduleH role n → ℕ) (U : Z → CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ z y, Fact (U z y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : Z → ℕ → A → ℂ) (μ : Z → ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hμsum : ∑ z, μ z ≤ 1)
    (B K V : ℕ)
    (hsupport : ∀ z M, M ∈ T → ∀ a, W z M a ≠ 0 →
      Pairwise (fun i j => (Sum.elim (L a) (U z) i).Coprime (Sum.elim (L a) (U z) j)) ∧
      M.Coprime ((∏ h, L a h) * ∏ y, U z y) ∧
      (frequencyRoot n (hist a)).natAbs ≤ B ∧ (∏ h, L a h) ≤ K)
    (hfreq : ∀ z x, x ∈ S → ∀ a, W z (∏ i, (x i : ℕ)) a ≠ 0 →
      ∀ i, ∀ s ∈ allFrequencyList n (hist a), (s : ZMod (x i : ℕ)) ≠ 0)
    (hscale : ∀ M ∈ T, 2 * B * K ≤ V * M)
    (hlargeL : ∀ a h, V < L a h) (hlargeU : ∀ z y, V < U z y)
    (d : ℝ) (hcost : ((r.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) ≤ Real.exp d) :
    Real.exp (-d) *
      ‖scheduledCurrentAmplitude role χ κ pivot n r e hist P hP Q S L U center W μ‖ ^ 2 ≤
      (∑ z, μ z * ∑ M ∈ T,
        (pivotDiagonal (fun a => ∏ h, L a h) (fun a => frequencyRoot n (hist a))
          (retainedWeightedCoefficient L (U z) center
            (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
            (scheduledRetainedGraph role initialCompleteGraph pivot n)
            (fun a h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
              n (hist a) h.val (L a h))
            (fun a y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
              n (hist a) y.val (U z y))
            (fun a => frequencyRoot n (hist a)) (W z) M)).re) +
      ‖∑ z, (μ z : ℂ) * scheduledNextAmplitude role χ initialCompleteGraph pivot
        (initialRegularUnary χ κ) n hist L (U z) center (W z) T V‖ := by
  have hcurrent := scheduledCurrentAmplitude_eq_grouped_finite role χ κ pivot n r hpivot e hist
    P hP Q S hS L U center W μ (by
      intro z x hx a ha
      have hs := hsupport z _ (hST x hx) a ha
      exact ⟨hs.1, hs.2.1, hfreq z x hx a ha⟩)
  rw [hcurrent]
  have ht := original_directed_transfer P hP Q hQP hQ S hS T hT hST
    (fun i => χ (e i).val) (fun i p => κ (e i).val p)
    (fun i p => hκ (e i).val p p.property) (fun _ => 1) L U center
    (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
    (scheduledRetainedGraph role initialCompleteGraph pivot n)
    (fun z a h => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
      n (hist a) h.val (L a h))
    (fun z a y => copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ)
      n (hist a) y.val (U z y)) (fun a => frequencyRoot n (hist a)) W μ hμ hμsum
    B K V hsupport hscale hlargeL hlargeU
    (fun y => scheduledRetainedGraph_diagonal role pivot n (some (.inr y))) d hcost
  simpa only [copiedWeightedAmplitude_eq_scheduledNextAmplitude] using ht

theorem constituentPrimeGuardedAmplitude_step_finite {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (hpivot : ∀ k ≤ n, role (pivot k).1 = .pivot k) (p : I) (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hκ : ∀ i q, q ∈ P → ‖κ i q‖ ≤ 1)
    (hQP : ∀ i, Q i ⊆ P) (hQ : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹) ≠ 0)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (center : ∀ p : ℕ, ZMod p) (K V : ℕ) (T : Finset ℕ)
    (hST : ∀ x : Fin (size p) → P, Function.Injective x → (∀ i, (x i : ℕ) ∈ Q ⟨p, i⟩) → (∏ i, (x i : ℕ)) ∈ T)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d s, s ∈ allFrequencyList n (hist d) → ∀ q ∈ P, s.natAbs < q)
    (hTpos : ∀ M ∈ T, 0 < M) (hTbound : ∀ M ∈ T, M ≤ pivotBound n)
    (hTfull : ∀ (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) d M, 0 < M → M ≤ pivotBound n →
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d) ≠ 0 → M ∈ T)
    (hcut : ∀ u, ∀ M ∈ T, ∀ a,
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      (frequencyRoot n (hist a.2)).natAbs ≤ childBound n ∧ (∏ h, (a.1 h : ℕ)) ≤ K)
    (hscale : ∀ M ∈ T, 2 * childBound n * K ≤ V * M)
    (hlarge : ∀ q ∈ P, V < q)
    (hgap : ∀ u, ∀ M ∈ T, ∀ a a',
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a' ≠ 0 →
      2 * pivotBound n * childBound n < ∏ h, (a'.1 h : ℕ))
    (hrange : ∀ u, ∀ M ∈ T, ∀ a a',
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a' ≠ 0 →
      ∀ b ∈ ranges (n + 1), b.Holds (copiedConstituentAtomValues role size n P u a.1 a'.1))
    (loss : ℝ) (hcost : (((size p).factorial : ℝ) *
      ∏ i : Fin (size p), (∑ q ∈ Q ⟨p, i⟩, (q : ℝ)⁻¹)⁻¹) ≤ Real.exp loss) :
    Real.exp (-loss) *
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist center‖ ^ 2 ≤
      (∑ u, (∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) *
        ∑ M ∈ T, (constituentPivotDiagonal role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist center u M).re) +
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
        childBound pivotBound ranges leaf (copiedConstituentHistory hist V) center‖ := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
    fun a h => ⟨hP _ (a.1 h).property⟩
  let : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
    fun u y => ⟨hP _ (u y).property⟩
  let μ (u : CopyScheduleY ρ n → P) :=
    ∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)
  have hμ (u) : 0 ≤ μ u := Finset.prod_nonneg (fun _ _ => primeSubsetPrior_nonneg _ _ _)
  have hμsum : ∑ u, μ u = 1 := by
    rw [← Fintype.prod_sum]
    have hm (y : CopyScheduleY ρ n) :
        (∑ q : P, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) q) = 1 :=
      primeSubsetPrior_mass P _ (hQP _) (hQ _)
    simp only [hm, Finset.prod_const_one]
  have ht := scheduled_arithmetic_transfer_finite ρ χ κ pivot n (size p) hpivot
    (pivotConstituentEquiv role size n p hp hu) (fun a => hist a.2) P hP hκ
    (fun k => Q ⟨p, k⟩) (fun k => hQP ⟨p, k⟩) (fun k => hQ ⟨p, k⟩)
    (supportedPivotTuples P (fun k => Q ⟨p, k⟩))
    (fun x hx => ((mem_supportedPivotTuples _ _ _).mp hx).1)
    T hTpos (fun x hx => hST x ((mem_supportedPivotTuples _ _ _).mp hx).1
      ((mem_supportedPivotTuples _ _ _).mp hx).2)
    (fun a h => (a.1 h : ℕ)) (fun u y => (u y : ℕ)) center
    (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist)
    μ hμ hμsum.le (childBound n) K V (by
      intro u M hM a ha
      have hs := constituentTransferWeight_support role size n p hp P Q childBound pivotBound ranges leaf hist u M a ha
      exact ⟨hs.1, hs.2.1, (hcut u M hM a ha).1, (hcut u M hM a ha).2⟩) (by
      intro u x _ a ha i s hs
      let : Fact (x i : ℕ).Prime := ⟨hP _ (x i).property⟩
      exact constituentTransferWeight_frequency_unit role size n P Q childBound pivotBound ranges leaf hist
        hzero u (∏ i, (x i : ℕ)) a ha (x i) s hs (hsmall a.2 s hs _ (x i).property))
    hscale (fun a h => hlarge _ (a.1 h).property) (fun u y => hlarge _ (u y).property) loss hcost
  have hc := constituentPrimeGuardedAmplitude_eq_supported_transfer role size χ κ pivot n p hp hu
    P hP Q childBound pivotBound ranges leaf hist center
  have hn := constituentPrimeGuardedAmplitude_next role size χ κ pivot n p hp P hP Q
    childBound pivotBound ranges leaf hist center K V T hTpos hTbound hTfull
    hcut hscale hlarge hgap hrange
  rw [← hc, ← hn] at ht
  exact ht

theorem constituentPrimeGuardedAmplitude_interval_step_finite {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (hpivot : ∀ k ≤ n, role (pivot k).1 = .pivot k) (p : I) (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hκ : ∀ i q, q ∈ P → ‖κ i q‖ ≤ 1)
    (hQP : ∀ i, Q i ⊆ P) (hQ : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹) ≠ 0)
    (lo hi : I → ℕ) (cellLo cellHi : (Σ i, Fin (size i)) → ℕ)
    (hcell : ∀ i q, q ∈ Q i → cellLo i ≤ q ∧ q ≤ cellHi i)
    (childBound pivotBound : ℕ → ℕ) (leaf : ScheduleAtomState role → ℤ → ℂ)
    (hist : D → FrequencyTree ℤ n) (center : ∀ p : ℕ, ZMod p) (K V : ℕ)
    (hpLo : 0 < lo p) (hpHi : hi p ≤ pivotBound n)
    (hcellLo : lo p ≤ ∏ k : Fin (size p), cellLo ⟨p, k⟩)
    (hcellHi : (∏ k : Fin (size p), cellHi ⟨p, k⟩) ≤ hi p)
    (hroot : ∀ d, (frequencyRoot n (hist d)).natAbs ≤ childBound n)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound
      (atomIntervalRanges role lo hi) leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d s, s ∈ allFrequencyList n (hist d) → ∀ q ∈ P, s.natAbs < q)
    (hK : (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
      cellHi (copyScheduleOrigin n h.val)) ≤ K)
    (hgap : 2 * pivotBound n * childBound n <
      ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n, cellLo (copyScheduleOrigin n h.val))
    (hscale : 2 * childBound n * K ≤ V * lo p) (hlarge : ∀ q ∈ P, V < q)
    (loss : ℝ) (hcost : (((size p).factorial : ℝ) *
      ∏ i : Fin (size p), (∑ q ∈ Q ⟨p, i⟩, (q : ℝ)⁻¹)⁻¹) ≤ Real.exp loss) :
    Real.exp (-loss) *
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q
        childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center‖ ^ 2 ≤
      (∑ u, (∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) *
        ∑ M ∈ Finset.Icc (lo p) (hi p), (constituentPivotDiagonal role size χ κ pivot n P hP Q
          childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center u M).re) +
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
        childBound pivotBound (atomIntervalRanges role lo hi) leaf (copiedConstituentHistory hist V) center‖ := by
  apply constituentPrimeGuardedAmplitude_step_finite role size χ κ pivot n hpivot p hp hu P hP Q
    hκ hQP hQ childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center K V
    (Finset.Icc (lo p) (hi p))
  · intro x _ hx
    apply Finset.mem_Icc.mpr
    exact ⟨hcellLo.trans (Finset.prod_le_prod (fun i _ => (hcell _ _ (hx i)).1)),
      (Finset.prod_le_prod (fun i _ => (hcell _ _ (hx i)).2)).trans hcellHi⟩
  · exact hzero
  · exact hsmall
  · intro M hM
    exact hpLo.trans_le (Finset.mem_Icc.mp hM).1
  · intro M hM
    exact (Finset.mem_Icc.mp hM).2.trans hpHi
  · intro u l d M _ _ hw
    exact Finset.mem_Icc.mpr (fullAtomTransferWeight_inserted_pivot_bounds role lo hi
      childBound pivotBound leaf n p hp M _ _ (hist d) hw)
  · intro u M _ a ha
    have hh := constituentTransferWeight_product_bounds role size n P Q childBound pivotBound
      (atomIntervalRanges role lo hi) leaf hist u M a ha cellLo cellHi hcell
    exact ⟨hroot a.2, hh.2.trans hK⟩
  · intro M hM
    exact hscale.trans (Nat.mul_le_mul_left V (Finset.mem_Icc.mp hM).1)
  · exact hlarge
  · intro u M _ a b _ hb
    have hh := constituentTransferWeight_product_bounds role size n P Q childBound pivotBound
      (atomIntervalRanges role lo hi) leaf hist u M b hb cellLo cellHi hcell
    exact hgap.trans_le hh.1
  · intro u M _ a b ha hb
    exact constituentTransferWeight_copied_intervals role size lo hi n P Q childBound pivotBound
      leaf hist u M a b ha hb
  · exact hcost

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FiniteArithmeticIteration.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical

theorem scheduled_constituent_interval_step_finite {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (j : ℕ) (hpivot : ∀ k ≤ j, role (pivot k).1 = .pivot k) (p : I) (hp : role p = .pivot j) (hu : ∀ i, role i = .pivot j → i = p)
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
  apply constituentPrimeGuardedAmplitude_interval_step_finite role size χ κ pivot j hpivot p hp hu P hP Q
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


theorem scheduled_constituent_iteration_finite {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (k : ℕ) (hpivot : ∀ j < k, role (pivot j).1 = .pivot j) (p : ℕ → I)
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
  exact scheduled_constituent_interval_step_finite role size χ κ pivot j
    (fun t ht => hpivot t (by omega)) (p j) (hp j hj)
    (hu j hj) P hP Q hκ hQP hQ lo hi cellLo cellHi hcell V pivotBound hV leaf center
    (hpLo j hj) (hpHi j hj) (hcellLo j hj) (hcellHi j hj) hzero (hgap j hj) (hscale j hj)
    (fun q hq => (hV (by omega : j + 1 ≤ k)).trans_lt (hlarge q hq)) (loss j) (hcost j hj)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FiniteAtomIntervalStep.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem constituentPrimeGuardedAmplitude_atom_interval_step {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (hpivot : ∀ k ≤ n, role (pivot k).1 = .pivot k) (p : I) (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hκ : ∀ i q, q ∈ P → ‖κ i q‖ ≤ 1)
    (hQP : ∀ i, Q i ⊆ P) (hQ : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹) ≠ 0)
    (lo hi : I → ℕ) (cellLo cellHi : (Σ i, Fin (size i)) → ℕ)
    (hcell : ∀ i q, q ∈ Q i → cellLo i ≤ q ∧ q ≤ cellHi i)
    (childBound pivotBound : ℕ → ℕ) (leaf : ScheduleAtomState role → ℤ → ℂ)
    (hist : D → FrequencyTree ℤ n) (center : ∀ p : ℕ, ZMod p) (K V : ℕ)
    (hpLo : 0 < lo p) (hpHi : hi p ≤ pivotBound n)
    (hcellLo : lo p ≤ ∏ k : Fin (size p), cellLo ⟨p, k⟩)
    (hcellHi : (∏ k : Fin (size p), cellHi ⟨p, k⟩) ≤ hi p)
    (hroot : ∀ d, (frequencyRoot n (hist d)).natAbs ≤ childBound n)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound
      (atomIntervalRanges role lo hi) leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d s, s ∈ allFrequencyList n (hist d) → ∀ q ∈ P, s.natAbs < q)
    (hK : (∏ h : CopyScheduleH role n, hi (copyScheduleOrigin n h.val)) ≤ K)
    (hgap : 2 * pivotBound n * childBound n <
      ∏ h : CopyScheduleH role n, lo (copyScheduleOrigin n h.val))
    (hscale : 2 * childBound n * K ≤ V * lo p) (hlarge : ∀ q ∈ P, V < q)
    (loss : ℝ) (hcost : (((size p).factorial : ℝ) *
      ∏ i : Fin (size p), (∑ q ∈ Q ⟨p, i⟩, (q : ℝ)⁻¹)⁻¹) ≤ Real.exp loss) :
    Real.exp (-loss) *
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q
        childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center‖ ^ 2 ≤
      (∑ u, (∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) *
        ∑ M ∈ Finset.Icc (lo p) (hi p), (constituentPivotDiagonal role size χ κ pivot n P hP Q
          childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center u M).re) +
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
        childBound pivotBound (atomIntervalRanges role lo hi) leaf (copiedConstituentHistory hist V) center‖ := by
  apply constituentPrimeGuardedAmplitude_step_finite role size χ κ pivot n hpivot p hp hu P hP Q
    hκ hQP hQ childBound pivotBound (atomIntervalRanges role lo hi) leaf hist center K V
    (Finset.Icc (lo p) (hi p))
  · intro x _ hx
    apply Finset.mem_Icc.mpr
    exact ⟨hcellLo.trans (Finset.prod_le_prod (fun i _ => (hcell _ _ (hx i)).1)),
      (Finset.prod_le_prod (fun i _ => (hcell _ _ (hx i)).2)).trans hcellHi⟩
  · exact hzero
  · exact hsmall
  · intro M hM
    exact hpLo.trans_le (Finset.mem_Icc.mp hM).1
  · intro M hM
    exact (Finset.mem_Icc.mp hM).2.trans hpHi
  · intro u l d M _ _ hw
    exact Finset.mem_Icc.mpr (fullAtomTransferWeight_inserted_pivot_bounds role lo hi
      childBound pivotBound leaf n p hp M _ _ (hist d) hw)
  · intro u M _ a ha
    have hh := constituentTransferWeight_atom_product_bounds role size n P Q childBound pivotBound
      lo hi leaf hist u M a ha
    exact ⟨hroot a.2, hh.2.trans hK⟩
  · intro M hM
    exact hscale.trans (Nat.mul_le_mul_left V (Finset.mem_Icc.mp hM).1)
  · exact hlarge
  · intro u M _ a b _ hb
    have hh := constituentTransferWeight_atom_product_bounds role size n P Q childBound pivotBound
      lo hi leaf hist u M b hb
    exact hgap.trans_le hh.1
  · intro u M _ a b ha hb
    exact constituentTransferWeight_copied_intervals role size lo hi n P Q childBound pivotBound
      leaf hist u M a b ha hb
  · exact hcost

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FiniteAtomIntervalIteration.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical

theorem scheduled_constituent_atom_interval_step {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (j : ℕ) (hpivot : ∀ k ≤ j, role (pivot k).1 = .pivot k) (p : I) (hp : role p = .pivot j) (hu : ∀ i, role i = .pivot j → i = p)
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
      ∏ h : CopyScheduleH role j, lo (copyScheduleOrigin j h.val))
    (hscale : 2 * V j *
      (∏ h : CopyScheduleH role j, hi (copyScheduleOrigin j h.val))
        ≤ V (j + 1) * lo p)
    (hlarge : ∀ q ∈ P, V (j + 1) < q)
    (loss : ℝ) (hcost : (((size p).factorial : ℝ) *
      ∏ i : Fin (size p), (∑ q ∈ Q ⟨p, i⟩, (q : ℝ)⁻¹)⁻¹) ≤ Real.exp loss) :
    Real.exp (-loss) * ‖scheduledConstituentAmplitude role size χ κ pivot P hP Q lo hi
      V pivotBound leaf center j‖ ^ 2 ≤
      scheduledConstituentDiagonal role size χ κ pivot P hP Q lo hi V pivotBound leaf center p j +
        ‖scheduledConstituentAmplitude role size χ κ pivot P hP Q lo hi V pivotBound leaf center (j + 1)‖ := by
  apply constituentPrimeGuardedAmplitude_atom_interval_step role size χ κ pivot j hpivot p hp hu P hP Q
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


theorem scheduled_constituent_atom_interval_iteration {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (k : ℕ) (hpivot : ∀ j < k, role (pivot j).1 = .pivot j) (p : ℕ → I)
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
      ∏ h : CopyScheduleH role j, lo (copyScheduleOrigin j h.val))
    (hscale : ∀ j < k, 2 * V j *
      (∏ h : CopyScheduleH role j, hi (copyScheduleOrigin j h.val))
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
  exact scheduled_constituent_atom_interval_step role size χ κ pivot j
    (fun t ht => hpivot t (by omega)) (p j) (hp j hj)
    (hu j hj) P hP Q hκ hQP hQ lo hi cellLo cellHi hcell V pivotBound hV leaf center
    (hpLo j hj) (hpHi j hj) (hcellLo j hj) (hcellHi j hj) hzero (hgap j hj) (hscale j hj)
    (fun q hq => (hV (by omega : j + 1 ≤ k)).trans_lt (hlarge q hq)) (loss j) (hcost j hj)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RestoredBulkSignedBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem restored_bulk_prime_bound {J C : Type*} [Fintype J] [Fintype C]
    (P : Finset ℕ) (M : ℕ) [NeZero M] (u v : J → C → ℝ)
    (hu : ∀ j c, 0 < u j c) (c₀ : C × (ZMod M)ˣ)
    (hP : ∀ j, primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ P)
    (hsep : ∀ j (c d : C × (ZMod M)ˣ), c ≠ d →
      ¬Nat.ModEq M c.2.val.val d.2.val.val ∨ v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (D : J → Finset ℕ)
    (hD : ∀ j, (∑ p ∈ primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ D j, (p : ℝ)⁻¹) ≠ 0)
    (K : BulkIntegrand J) (a : (J → (ZMod M)ˣ) → ℂ)
    (input : PublishedProgressionInput) (Q : ℕ) (err : (J → C) → (J → (ZMod M)ˣ) → ℝ)
    (herror : ∀ c z,
      ‖(∫ y, K y ∂Measure.pi (fun j => primeLogCellMeasure M (z j).val.val (u j (c j)) (v j (c j)))) -
        ∫ y, K y ∂Measure.pi (fun j => primeGiantMeasure input Q M
          (z j).val.val (u j (c j)) (v j (c j)))‖ ≤ err c z)
    (B : ℝ) :
    let S := fun j => primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ p ∈ S j \ D j, (p : ℝ)⁻¹)⁻¹
    let label := fun (x : J → P) j => primeCellLabel M
      (fun c : C × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    ‖∑ z, ∫ y, (K.constMul (a z)) y ∂Measure.pi (fun j => bulkCellMixture (Z j)
      (fun c => primeGiantMeasure input Q M (z j).val.val (u j c) (v j c)))‖ ≤ B →
    ‖∑ x : J → P,
      ((∏ j, (if (x j : ℕ) ∈ S j then Z j * (x j : ℝ)⁻¹ else 0) : ℝ) : ℂ) *
        (a (fun j => (label x j).2) * K (fun j => Real.log (x j : ℕ)))‖ ≤
      B + (∏ j, Z j) * ∑ c : J → C, ∑ z, ‖a z‖ * err c z := by
  dsimp only
  intro hmain
  let S := fun j => primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
    (fun c => u j c.1) (fun c => v j c.1)
  let Z := fun j => (∑ p ∈ S j \ D j, (p : ℝ)⁻¹)⁻¹
  have hZ (j : J) : 0 ≤ Z j := by dsimp only [Z]; positivity
  let μ := fun (c : J → C) (z : J → (ZMod M)ˣ) j =>
    primeLogCellMeasure M (z j).val.val (u j (c j)) (v j (c j))
  let ν := fun (c : J → C) (z : J → (ZMod M)ˣ) j =>
    primeGiantMeasure input Q M (z j).val.val (u j (c j)) (v j (c j))
  let _ : ∀ c z j, IsFiniteMeasure (ν c z j) := fun c z j =>
    finite_primeGiantMeasure input Q M (z j).val.val _ _ (hu j (c j))
  let _ : ∀ (z : J → (ZMod M)ˣ) j c,
      IsFiniteMeasure (primeGiantMeasure input Q M (z j).val.val (u j c) (v j c)) :=
    fun z j c => finite_primeGiantMeasure input Q M (z j).val.val _ _ (hu j c)
  have hm := bulk_residue_mixture_integral Z hZ
    (fun z j c => primeGiantMeasure input Q M (z j).val.val (u j c) (v j c))
    (fun z => K.constMul (a z))
  rw [hm] at hmain
  have he := restored_bulk_residue_expansion P M u v c₀ hP hsep D hD
    (fun _ z => K.constMul (a z))
  exact (congrArg norm he).symm.trans_le
    (bulk_weighted_cell_bound K a Z hZ μ ν err herror B hmain)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSeparatedPrimeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem bulk_separated_prime_bound {I J C : Type*}
    [Fintype I] [Fintype J] [Fintype C]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (primes : Finset ℕ) (u v : J → C → ℝ) (hu : ∀ j c, 0 < u j c)
    (c₀ : C × (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hP : ∀ j, primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : C × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ primes)
    (hsep : ∀ j (c d : C × (ZMod (∏ i, bulkResidueModuli r p i))ˣ), c ≠ d →
      ¬Nat.ModEq (∏ i, bulkResidueModuli r p i) c.2.val.val d.2.val.val ∨
        v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (D : J → Finset ℕ)
    (hD : ∀ j, (∑ q ∈ primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : C × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ D j, (q : ℝ)⁻¹) ≠ 0)
    (K : BulkIntegrand J) (F : (J → (ZMod r)ˣ) → ℂ)
    (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ)
    (W A δ : ℝ) (hW : 0 ≤ W) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hK : ∀ y, ‖K y‖ ≤ W) (hF : ∀ a, ‖F a‖ ≤ A)
    (hlocal : ∀ i, ‖(Fintype.card (J → (ZMod (p i))ˣ) : ℂ)⁻¹ * ∑ z, G i z‖ ≤ δ)
    (input : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero input Q) =
      pageAtModulus r (selectedPageZero input Q))
    (err : (J → C) → (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) → ℝ)
    (herror : ∀ c z,
      ‖(∫ y, K y ∂Measure.pi (fun j => primeLogCellMeasure (∏ i, bulkResidueModuli r p i)
        (z j).val.val (u j (c j)) (v j (c j)))) -
        ∫ y, K y ∂Measure.pi (fun j => primeGiantMeasure input Q (∏ i, bulkResidueModuli r p i)
          (z j).val.val (u j (c j)) (v j (c j)))‖ ≤ err c z) :
    let M := ∏ i, bulkResidueModuli r p i
    let S := fun j => primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ q ∈ S j \ D j, (q : ℝ)⁻¹)⁻¹
    let label := fun (x : J → primes) j => primeCellLabel M
      (fun c : C × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    let a := fun z => F (bulkResidueEquiv r p hc z).1 * ∏ i, G i ((bulkResidueEquiv r p hc z).2 i)
    (∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2) →
    ‖∑ x : J → primes,
      ((∏ j, (if (x j : ℕ) ∈ S j then Z j * (x j : ℝ)⁻¹ else 0) : ℝ) : ℂ) *
        (a (fun j => (label x j).2) * K (fun j => Real.log (x j : ℕ)))‖ ≤
      (W * A) * 4 ^ Fintype.card J * δ ^ Fintype.card I +
        (∏ j, Z j) * ∑ c : J → C, ∑ z, ‖a z‖ * err c z := by
  dsimp only
  intro hmass
  apply restored_bulk_prime_bound primes _ u v hu c₀ hP hsep D hD K
    (fun z => F (bulkResidueEquiv r p hc z).1 * ∏ i, G i ((bulkResidueEquiv r p hc z).2 i))
    input Q err herror ((W * A) * 4 ^ Fintype.card J * δ ^ Fintype.card I)
  exact bulk_separated_kernel_bound r p hc input Q hpage u v hu _
    (fun j => by positivity) hmass K F G W A δ hW hA hδ hK hF hlocal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkLogWeightedNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem BulkIntegrand.withLogCutoffs_norm_le {σ : Type*} [Fintype σ] {t : ℕ}
    (f : BulkIntegrand σ) (base : σ → ℝ) (S : Finset σ) (cb : ℝ)
    (slots : Fin t → List σ) (x : σ → ℝ) :
    ‖f.withLogCutoffs base S cb slots x‖ ≤ ‖f x‖ := by
  have hn : 0 ≤ ∏ j, bulkLogCutoffWeight (bulkLogValues base S x) cb (slots j) :=
    Finset.prod_nonneg (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).1)
  have hle : (∏ j, bulkLogCutoffWeight (bulkLogValues base S x) cb (slots j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).1)
      (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).2)
  change ‖((_ : ℝ) : ℂ) * f x‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenBulkFrequencyNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

section
variable {σ : Type*} (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m R : ℕ)
  [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree (S × S) n)
  (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
  (slot : (TreeLeafIndex n × Fin m) ↪ σ)
  (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
  (hslot : ∀ j, n ≤ tier (slot j))
  (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
  (ha : ∀ b, (a b).Levels tier)
  (hbase : ∀ i ∉ Set.range slot, IsCoprime (base i : ℤ) (R : ℤ))
  (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
  (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (hN : ∀ s ∈ S, s.natAbs ≤ N)
  (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
  (hm : 0 < m)

include hslot hsmall ha hbase hS hR hD hN hdiv hm in

theorem frozenBulkFrequencyFactor_mean_le
    (outside : List ℕ) (childBound : ℕ → ℕ) (input : PublishedProgressionInput)
    (Q : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    let T := fun b => buildMovingSlotData n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      (small b) (bulkSlotLeaves n m slot) (a b)
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
        (∑ z : TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ,
          ‖frozenBulkFrequencyFactor base slot outside F E T childBound R
            (R ^ (n - 1 + 2)) input Q Y z‖) ≤
      2 * ((‖movingDataWeight (F false) (E false) (T false)‖ *
        ‖movingDataWeight (F true) (E true) (T true)‖) *
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod) := by
  intro T
  apply le_trans _ (frequencyModelBulkPage_mean_le base tier S n m R t hS hR slot small a
    hslot hsmall ha hbase F E N D hD hN hdiv hm input Q Y hY)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro z _
  unfold frozenBulkFrequencyFactor
  split_ifs
  · rw [one_mul]
  · simpa only [zero_mul, norm_zero] using norm_nonneg
      (movingFrequencyCorePageAverage (Function.extend slot (fun j => (z j).val.val) base)
        F E T R (R ^ (n - 1 + 2)) input Q Y)

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenArithmeticNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

section
variable {σ I : Type*} [Fintype I] (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m R : ℕ)
  [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree (S × S) n)
  (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
  (slot : (TreeLeafIndex n × Fin m) ↪ σ)
  (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
  (hslot : ∀ j, n ≤ tier (slot j))
  (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
  (ha : ∀ b, (a b).Levels tier)
  (hbase : ∀ i ∉ Set.range slot, IsCoprime (base i : ℤ) (R : ℤ))
  (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
  (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (hN : ∀ s ∈ S, s.natAbs ≤ N)
  (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
  (hm : 0 < m)

include hslot hsmall ha hbase hS hR hD hN hdiv hm in

theorem frozenArithmetic_same_assignment_norm
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    [NeZero (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli (R ^ (n - 1 + 2)) p i).Coprime
      (bulkResidueModuli (R ^ (n - 1 + 2)) p j)))
    (hp : ∀ i, 3 ≤ p i)
    (hfreq : ∀ i b, movingGiantFrequencyUnits (p i) n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)))
    (hsmallp : ∀ i b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod (p i)) ≠ 0)
    (hasamples : ∀ i b, ((a b).values base).UnitsAt (p i))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, ∑ x : ZMod (p i), ‖g i x‖ ^ 2 ≤ (p i : ℝ))
    (twist : ∀ i, Bool → (ZMod (p i))ˣ)
    (outside : List ℕ) (childBound : ℕ → ℕ) (input : PublishedProgressionInput) (Q : ℕ)
    (Y : ℝ) (hY : 0 ≤ Y) (Ybulk : TreeLeafIndex n × Fin m → ℝ) (hYbulk : ∀ j, 0 ≤ Ybulk j) :
    let ts := fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)
    let T := fun b => buildMovingSlotData n (ts b) (small b) (bulkSlotLeaves n m slot) (a b)
    let Freq := frozenBulkFrequencyFactor base slot outside F E T childBound R
      (R ^ (n - 1 + 2)) input Q Y
    let Spec := fun i => frozenBulkSpectatorHaar base n m ts small a (twist i) (Equiv.refl _) (g i)
    (Fintype.card (TreeLeafIndex n × Fin m →
      (ZMod (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i))ˣ) : ℝ)⁻¹ *
      (∑ x : TreeLeafIndex n × Fin m →
          (ZMod (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i))ˣ,
        ‖(Freq (bulkResidueEquiv (R ^ (n - 1 + 2)) p hc x).1 *
          ∏ j, pageGiantWeight input Q (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i)
            (x j).val.val (Ybulk j)) *
          ∏ i, Spec i ((bulkResidueEquiv (R ^ (n - 1 + 2)) p hc x).2 i)‖) ≤
      (2 : ℝ) ^ (2 ^ n * m) *
        ((2 * ((‖movingDataWeight (F false) (E false) (T false)‖ *
          ‖movingDataWeight (F true) (E true) (T true)‖) *
          ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod)) *
        (3 : ℝ) ^ (2 ^ n * Fintype.card I)) := by
  intro ts T Freq Spec
  let B := 2 * ((‖movingDataWeight (F false) (E false) (T false)‖ *
    ‖movingDataWeight (F true) (E true) (T true)‖) *
    ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod)
  have hprob : 0 ≤ ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
    apply List.prod_nonneg
    intro c hc
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hc
    exact pairFrequencySupportBound_nonneg D f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFreq : (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
      ∑ z, ‖Freq z‖ ≤ B :=
    frozenBulkFrequencyFactor_mean_le base tier S n m R t hS hR slot small a hslot hsmall ha
      hbase F E N D hD hN hdiv hm outside childBound input Q Y hY
  have hSpec (i : I) : (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (p i))ˣ) : ℝ)⁻¹ *
      ∑ z, ‖Spec i z‖ ≤ (3 : ℝ) ^ (2 ^ n) :=
    frozenBulkSpectatorHaar_absolute_mean_le (hp i) base n m hm ts small a
      (hfreq i) (hsmallp i) (hasamples i) (twist i) (Equiv.refl _) (g i) (hg i) (henergy i)
  have h := bulk_residue_absolute_mean_le (I := I) (J := TreeLeafIndex n × Fin m)
    (R ^ (n - 1 + 2)) p hc input Q Ybulk hYbulk
    Freq Spec B hB (fun _ => (3 : ℝ) ^ (2 ^ n))
    (by
      simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at hFreq ⊢
      exact hFreq)
    (by
      intro i
      have hi := hSpec i
      simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at hi ⊢
      exact hi)
  simp only [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, ← pow_mul, B] at h
  simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at h ⊢
  exact h

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenUnitArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def frozenUnitArithmeticMean {σ I : Type*} [Fintype I]
    (base : σ → ℕ) (n m R : ℕ) [NeZero (R ^ (n - 1 + 2))]
    (ts : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List σ) n)
    (a : Bool → MovingSampleSlots σ n) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (outside : List ℕ) (childBound : ℕ → ℕ) (input : PublishedProgressionInput) (Q : ℕ)
    (Y : ℝ) (p : I → ℕ) [∀ i, Fact (p i).Prime]
    [NeZero (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli (R ^ (n - 1 + 2)) p i).Coprime
      (bulkResidueModuli (R ^ (n - 1 + 2)) p j)))
    (g : ∀ i, ZMod (p i) → ℂ) (twist : ∀ i, Bool → (ZMod (p i))ˣ)
    (Ybulk : TreeLeafIndex n × Fin m → ℝ) : ℝ :=
  let T := fun b => buildMovingSlotData n (ts b) (small b) (bulkSlotLeaves n m slot) (a b)
  let Freq := frozenBulkFrequencyFactor base slot outside F (fun _ _ _ _ _ => 1) T childBound R
    (R ^ (n - 1 + 2)) input Q Y
  let Spec := fun i => frozenBulkSpectatorHaar base n m ts small a (twist i) (Equiv.refl _) (g i)
  (Fintype.card (TreeLeafIndex n × Fin m →
    (ZMod (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i))ˣ) : ℝ)⁻¹ *
    ∑ x : TreeLeafIndex n × Fin m → (ZMod (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i))ˣ,
      ‖(Freq (bulkResidueEquiv (R ^ (n - 1 + 2)) p hc x).1 *
        ∏ j, pageGiantWeight input Q (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i)
          (x j).val.val (Ybulk j)) *
        ∏ i, Spec i ((bulkResidueEquiv (R ^ (n - 1 + 2)) p hc x).2 i)‖

theorem frozenUnitArithmeticMean_nonneg {σ I : Type*} [Fintype I]
    (base : σ → ℕ) (n m R : ℕ) [NeZero (R ^ (n - 1 + 2))]
    (ts : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List σ) n)
    (a : Bool → MovingSampleSlots σ n) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (outside : List ℕ) (childBound : ℕ → ℕ) (input : PublishedProgressionInput) (Q : ℕ)
    (Y : ℝ) (p : I → ℕ) [∀ i, Fact (p i).Prime]
    [NeZero (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli (R ^ (n - 1 + 2)) p i).Coprime
      (bulkResidueModuli (R ^ (n - 1 + 2)) p j)))
    (g : ∀ i, ZMod (p i) → ℂ) (twist : ∀ i, Bool → (ZMod (p i))ˣ)
    (Ybulk : TreeLeafIndex n × Fin m → ℝ) :
    0 ≤ frozenUnitArithmeticMean base n m R ts small a slot F outside childBound input Q Y
      p hc g twist Ybulk := by unfold frozenUnitArithmeticMean; positivity

theorem frozenUnitArithmeticMean_le {σ I : Type*} [Fintype I]
    (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m R N V : ℕ)
    [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0) (hN : ∀ s ∈ S, s.natAbs ≤ N)
    (hR : ∀ b (j : Fin (2 ^ n - 1)),
      (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
    (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
    (hslot : ∀ j, n ≤ tier (slot j))
    (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
    (ha : ∀ b, (a b).Levels tier)
    (hbase : ∀ i ∉ Set.range slot, IsCoprime (base i : ℤ) (R : ℤ))
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (hF : ∀ b s regular, ‖F b (.leaf s regular) s‖ ≤ if s.natAbs ≤ V then 1 else 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D) (hm : 0 < m)
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    [NeZero (∏ i, bulkResidueModuli (R ^ (n - 1 + 2)) p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli (R ^ (n - 1 + 2)) p i).Coprime
      (bulkResidueModuli (R ^ (n - 1 + 2)) p j))) (hp : ∀ i, 3 ≤ p i)
    (hfreq : ∀ i b, movingGiantFrequencyUnits (p i) n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)))
    (hsmallp : ∀ i b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod (p i)) ≠ 0)
    (hasamples : ∀ i b, ((a b).values base).UnitsAt (p i))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, ∑ x : ZMod (p i), ‖g i x‖ ^ 2 ≤ (p i : ℝ))
    (twist : ∀ i, Bool → (ZMod (p i))ˣ) (outside : List ℕ) (childBound : ℕ → ℕ)
    (input : PublishedProgressionInput) (Q : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (Ybulk : TreeLeafIndex n × Fin m → ℝ) (hYbulk : ∀ j, 0 ≤ Ybulk j) :
    frozenUnitArithmeticMean base n m R
      (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      small a slot F outside childBound input Q Y p hc g twist Ybulk ≤
      ((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * Fintype.card I)) *
        (frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
          ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod) := by
  have h := frozenArithmetic_same_assignment_norm base tier S n m R t hS hR slot small a
    hslot hsmall ha hbase F (fun _ _ _ _ _ => 1) N D hD hN hdiv hm p hc hp hfreq
    hsmallp hasamples g hg henergy twist outside childBound input Q Y hY Ybulk hYbulk
  have hamp := movingDataWeight_pair_unit_leaf_bound F V hF S n t small (bulkSlotLeaves n m slot) a
  have hprob : 0 ≤ ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
    apply List.prod_nonneg
    intro c hc
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hc
    exact pairFrequencySupportBound_nonneg D f
  have hbound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hamp hprob) (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity : (0 : ℝ) ≤ 3 ^ (2 ^ n * Fintype.card I)))
    (by positivity : (0 : ℝ) ≤ 2 ^ (2 ^ n * m))
  have h' : frozenUnitArithmeticMean base n m R
      (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      small a slot F outside childBound input Q Y p hc g twist Ybulk ≤ _ := h
  exact h'.trans (hbound.trans_eq (by ring))

theorem frozenUnitArithmeticMean_sum_le {σ I : Type*} [Fintype I]
    (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m N V : ℕ)
    (R : FrequencyTree (S × S) n → ℕ) [∀ t, NeZero (R t ^ (n - 1 + 2))]
    (hS : ∀ s ∈ S, s ≠ 0) (hN : ∀ s ∈ S, s.natAbs ≤ N)
    (hR : ∀ t b (j : Fin (2 ^ n - 1)),
      (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R t)
    (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
    (hslot : ∀ j, n ≤ tier (slot j))
    (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
    (ha : ∀ b, (a b).Levels tier)
    (hbase : ∀ t i, i ∉ Set.range slot → IsCoprime (base i : ℤ) (R t : ℤ))
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (hF : ∀ b s regular, ‖F b (.leaf s regular) s‖ ≤ if s.natAbs ≤ V then 1 else 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D) (hm : 0 < m)
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    [∀ t, NeZero (∏ i, bulkResidueModuli (R t ^ (n - 1 + 2)) p i)]
    (hc : ∀ t, Pairwise (fun i j => (bulkResidueModuli (R t ^ (n - 1 + 2)) p i).Coprime
      (bulkResidueModuli (R t ^ (n - 1 + 2)) p j))) (hp : ∀ i, 3 ≤ p i)
    (hfreq : ∀ t i b, movingGiantFrequencyUnits (p i) n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)))
    (hsmallp : ∀ i b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod (p i)) ≠ 0)
    (hasamples : ∀ i b, ((a b).values base).UnitsAt (p i))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, ∑ x : ZMod (p i), ‖g i x‖ ^ 2 ≤ (p i : ℝ))
    (twist : ∀ i, Bool → (ZMod (p i))ˣ) (outside : List ℕ) (childBound : ℕ → ℕ)
    (input : PublishedProgressionInput) (Q : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (Ybulk : TreeLeafIndex n × Fin m → ℝ) (hYbulk : ∀ j, 0 ≤ Ybulk j) :
    (∑ t : FrequencyTree (S × S) n, frozenUnitArithmeticMean base n m (R t)
      (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      small a slot F outside childBound input Q Y p (hc t) g twist Ybulk) ≤
      ((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * Fintype.card I)) *
        ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 * 2 ^ n)) := by
  let C : ℝ := (2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * Fintype.card I)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ t : FrequencyTree (S × S) n, C *
        (frequencyLeafWeight (pairedFrequencyLeaf S V) n t *
          ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod) := by
      apply Finset.sum_le_sum
      intro t _
      exact frozenUnitArithmeticMean_le base tier S n m (R t) N V t hS hN (hR t)
        slot small a hslot hsmall ha (hbase t) F hF D hD hdiv hm p (hc t) hp (hfreq t)
        hsmallp hasamples g hg henergy twist outside childBound input Q Y hY Ybulk hYbulk
    _ = C * ∑ t : FrequencyTree (S × S) n,
        frequencyTreeWeight (pairedFrequencyKernel S D) (pairedFrequencyLeaf S V) n t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [frequencyTreeWeight_eq_splitList]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (arithmetic_frequency_tree_sum_le S N V D hD (fun s hs => ⟨hS s hs, hN s hs⟩)
        (gcd_frequency_divisor_bound S N D (fun s hs => ⟨hS s hs, hN s hs⟩) hdiv) n) hC

theorem frozenUnitArithmetic_kernel_sum_le {σ I : Type*} [Fintype I]
    (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m N V : ℕ)
    (R : FrequencyTree (S × S) n → ℕ) [∀ t, NeZero (R t ^ (n - 1 + 2))]
    (hS : ∀ s ∈ S, s ≠ 0) (hN : ∀ s ∈ S, s.natAbs ≤ N)
    (hR : ∀ t b (j : Fin (2 ^ n - 1)),
      (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R t)
    (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
    (hslot : ∀ j, n ≤ tier (slot j))
    (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
    (ha : ∀ b, (a b).Levels tier)
    (hbase : ∀ t i, i ∉ Set.range slot → IsCoprime (base i : ℤ) (R t : ℤ))
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (hF : ∀ b s regular, ‖F b (.leaf s regular) s‖ ≤ if s.natAbs ≤ V then 1 else 0)
    (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D) (hm : 0 < m)
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    [∀ t, NeZero (∏ i, bulkResidueModuli (R t ^ (n - 1 + 2)) p i)]
    (hc : ∀ t, Pairwise (fun i j => (bulkResidueModuli (R t ^ (n - 1 + 2)) p i).Coprime
      (bulkResidueModuli (R t ^ (n - 1 + 2)) p j))) (hp : ∀ i, 3 ≤ p i)
    (hfreq : ∀ t i b, movingGiantFrequencyUnits (p i) n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t)))
    (hsmallp : ∀ i b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod (p i)) ≠ 0)
    (hasamples : ∀ i b, ((a b).values base).UnitsAt (p i))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, ∑ x : ZMod (p i), ‖g i x‖ ^ 2 ≤ (p i : ℝ))
    (twist : ∀ i, Bool → (ZMod (p i))ˣ) (outside : List ℕ) (childBound : ℕ → ℕ)
    (input : PublishedProgressionInput) (Q : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (Ybulk : TreeLeafIndex n × Fin m → ℝ) (hYbulk : ∀ j, 0 ≤ Ybulk j)
    (value : σ → ℝ) (pivotBound : ℕ → ℕ) (ψ : 𝓢(ℝ, ℂ))
    (X Δ hi : ℝ) (hΔ : 0 ≤ Δ) (hhi : Real.exp Δ ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ : ℝ) (hBφ : 0 ≤ Bφ)
    (hφ : ∀ x, |φ x| ≤ Bφ) (L₀ R₀ : ℝ) :
    (∑ t : FrequencyTree (S × S) n,
      ‖realValueKernelPair value childBound pivotBound
        (fun b => buildMovingSlotData n
          (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
          (small b) (bulkSlotLeaves n m slot) (a b))
        ψ X (Real.exp Δ) hi (Real.one_le_exp hΔ) hhi φ G L₀ R₀‖ *
      frozenUnitArithmeticMean base n m (R t)
        (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
        small a slot F outside childBound input Q Y p (hc t) g twist Ybulk) ≤
      (((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * Bφ ^ (2 ^ n - 1)) ^ 2 *
        Real.exp (-(2 ^ n : ℕ) * Δ)) *
      (((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * Fintype.card I)) *
        ((8 * D ^ 4 * (1 + Real.log N) ^ 3) ^ (2 ^ n - 1) * (2 * (V : ℝ)) ^ (2 * 2 ^ n))) := by
  let A := fun t : FrequencyTree (S × S) n => frozenUnitArithmeticMean base n m (R t)
    (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
    small a slot F outside childBound input Q Y p (hc t) g twist Ybulk
  let K := ((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * Bφ ^ (2 ^ n - 1)) ^ 2 *
    Real.exp (-(2 ^ n : ℕ) * Δ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ ∑ t : FrequencyTree (S × S) n, K * A t := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_right
        (realValueKernelPair_norm_exp value childBound pivotBound _ ψ X Δ hi hΔ hhi φ G Bφ hBφ hφ L₀ R₀)
        (frozenUnitArithmeticMean_nonneg base n m (R t) _ small a slot F outside childBound input Q Y
          p (hc t) g twist Ybulk)
    _ = K * ∑ t : FrequencyTree (S × S) n, A t := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (frozenUnitArithmeticMean_sum_le base tier S n m N V R hS hN hR slot small a hslot hsmall ha hbase
        F hF D hD hdiv hm p hc hp hfreq hsmallp hasamples g hg henergy twist outside childBound input Q Y hY
        Ybulk hYbulk) hK

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternNormKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

section
variable {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (base : Fin (N + 1) → ℝ) (childBound pivotBound : ℕ → ℕ)
    (j₀ : TreeLeafIndex n × Fin m)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)

theorem movingPatternBulkIntegrand_norm_window (z : (TreeLeafIndex n × Fin m) → ℝ) :
    ‖movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier base
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U z‖ ≤
      ((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) * Bφ ^ (2 ^ n - 1)) ^ 2 :=
  realValueKernelPair_norm_window
    (bulkLogValues base (selectedBulkSet (movingPatternBulkEmbedding e slot))
      (bulkCoordinateInsert base (movingPatternBulkEmbedding e slot) z))
    childBound pivotBound (movingPatternFinBulkData e n m t small slot perm pattern)
    ψ X lo hi hlo hhi φ G Bφ hBφ hφ L U

end
end Ostmann

end OAI

end

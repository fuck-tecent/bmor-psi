import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReconstructedPhaseWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAtomSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPrimePhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExpandedRangeReplay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TopPrimeSupport

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalDirectedTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def groupedDirectedAmplitude {A H Y Z : Type*}
    [Fintype A] [Fintype H] [Fintype Y] [Fintype Z]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (Q : Fin n → Finset ℕ) (S : Finset (Fin n → P))
    (χP : Fin n → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : Fin n → P → ℂ) (ε : Fin n → ℤ)
    (L : A → H → ℕ) (U : Z → Y → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ z y, Fact (U z y).Prime]
    (t : ∀ p : ℕ, ZMod p)
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (ν : Z → A → H → ℂ) (νY : Z → A → Y → ℂ) (v : A → ℤ)
    (W : Z → ℕ → A → ℂ) (μ : Z → ℝ) : ℂ :=
  ∑ z, (μ z : ℂ) * ∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
    ∑ a, primeTupleResidueRow P hP χP κ t (∏ y, U z y) ε x
      (primeTuplePivotKey P hP x (∏ h, L a h) (v a)) *
      retainedWeightedCoefficient L (U z) t χH χY b (ν z) (νY z) v (W z) (∏ i, (x i : ℕ)) a


theorem original_directed_transfer {A H Y Z : Type*}
    [Fintype A] [Fintype H] [Fintype Y] [Fintype Z]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (Q : Fin n → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (S : Finset (Fin n → P)) (hS : ∀ x ∈ S, Function.Injective x)
    (T : Finset ℕ) (hT : ∀ M ∈ T, 0 < M) (hST : ∀ x ∈ S, (∏ i, (x i : ℕ)) ∈ T)
    (χP : Fin n → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : Fin n → P → ℂ) (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (ε : Fin n → ℤ)
    (L : A → H → ℕ) (U : Z → Y → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ z y, Fact (U z y).Prime]
    (t : ∀ p : ℕ, ZMod p)
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (ν : Z → A → H → ℂ) (νY : Z → A → Y → ℂ) (v : A → ℤ)
    (W : Z → ℕ → A → ℂ) (μ : Z → ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hμsum : ∑ z, μ z ≤ 1)
    (B K V : ℕ)
    (hsupport : ∀ z M, M ∈ T → ∀ a, W z M a ≠ 0 →
      Pairwise (fun i j => (Sum.elim (L a) (U z) i).Coprime (Sum.elim (L a) (U z) j)) ∧
      M.Coprime ((∏ h, L a h) * ∏ y, U z y) ∧ (v a).natAbs ≤ B ∧ (∏ h, L a h) ≤ K)
    (hscale : ∀ M ∈ T, 2 * B * K ≤ V * M)
    (hlargeL : ∀ a h, V < L a h) (hlargeU : ∀ z y, V < U z y)
    (hb : ∀ y, b (some (.inr y)) (some (.inr y)) = 0)
    (d : ℝ) (hcost : ((n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) ≤ Real.exp d) :
    Real.exp (-d) *
      ‖groupedDirectedAmplitude P hP Q S χP κ ε L U t χH χY b ν νY v W μ‖ ^ 2 ≤
        (∑ z, μ z * ∑ M ∈ T,
          (pivotDiagonal (fun a => ∏ h, L a h) v
            (retainedWeightedCoefficient L (U z) t χH χY b (ν z) (νY z) v (W z) M)).re) +
        ‖∑ z, (μ z : ℂ) * copiedWeightedAmplitude L (U z) t χH χY b
          (ν z) (νY z) v (W z) T V‖ := by
  let c : Z → ℕ → A → ℂ := fun z =>
    retainedWeightedCoefficient L (U z) t χH χY b (ν z) (νY z) v (W z)
  have hW (z M a) (hc : c z M a ≠ 0) : W z M a ≠ 0 := by
    intro hz
    apply hc
    simp only [c, retainedWeightedCoefficient, hz, zero_mul]
  have hcop (z M) (hMT : M ∈ T) (a) (hc : c z M a ≠ 0) : (∏ h, L a h).Coprime M :=
    (Nat.coprime_mul_iff_right.mp (hsupport z M hMT a (hW z M a hc)).2.1).1.symm
  have hpos (z M) (_ : M ∈ T) (a) (_ : c z M a ≠ 0) : 0 < ∏ h, L a h :=
    Finset.prod_pos fun h _ => (Fact.out : (L a h).Prime).pos
  have hv (z M) (hMT : M ∈ T) (a) (hc : c z M a ≠ 0) : (v a).natAbs ≤ B :=
    (hsupport z M hMT a (hW z M a hc)).2.2.1
  have hL (z M) (hMT : M ∈ T) (a) (hc : c z M a ≠ 0) : (∏ h, L a h) ≤ K :=
    (hsupport z M hMT a (hW z M a hc)).2.2.2
  have ht := original_averaged_pivot_transfer P hP Q hQP hQ S hS T hT hST μ hμ hμsum
    (fun z => primeTupleResidueRow P hP χP κ t (∏ y, U z y) ε)
    (fun z x _ u => primeTupleResidueRow_norm_le_one P hP χP κ hκ t (∏ y, U z y) ε x u)
    (fun a => ∏ h, L a h) v c hcop hpos B K V hv hL hscale d hcost
  have hnext (z) : reconstructedOffDiagonal T V (fun a => ∏ h, L a h) v (c z) =
      copiedWeightedAmplitude L (U z) t χH χY b (ν z) (νY z) v (W z) T V :=
    reconstructedOffDiagonal_eq_copiedWeightedAmplitude L (U z) t χH χY b
      (ν z) (νY z) v (W z) T B K V hT (hsupport z) hscale hlargeL (hlargeU z) hb
  simpa only [hnext, groupedDirectedAmplitude, c] using ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCurrentAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def sampledScheduledPhase {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (e : Fin r ≃ CurrentPivotConstituent role n) (t : FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : Fin r → P)
    (L : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [∀ h, Fact (L h).Prime] [∀ y, Fact (U y).Prime]
    (center : ∀ p : ℕ, ZMod p) : ℂ := by
  letI : ∀ i, Fact (x i : ℕ).Prime := fun i => ⟨hP _ (x i).property⟩
  letI := scheduledInputPrimeFact role n r e (fun i => (x i : ℕ)) L U
  exact scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t
    (scheduledInputLabels role n r e (fun i => (x i : ℕ)) L U) center

theorem sampledScheduledPhase_factor {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n) (t : FrequencyTree ℤ n)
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
  have h := scheduledInputPhase_factor role χ κ pivot hpivot n r e t
    (fun i => (x i : ℕ)) L U center (pivot_retained_pairwise _ L U hcp hLU hM) hfreq
  simpa only [sampledScheduledPhase, primeTupleResidueRow, primeTuplePivotKey] using h

noncomputable def scheduledCurrentAmplitude {I A Z : Type*}
    [Fintype I] [Fintype A] [Fintype Z]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (e : Fin r ≃ CurrentPivotConstituent role n) (hist : A → FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : Fin r → Finset ℕ) (S : Finset (Fin r → P))
    (L : A → CopyScheduleH role n → ℕ) (U : Z → CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ z y, Fact (U z y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : Z → ℕ → A → ℂ) (μ : Z → ℝ) : ℂ :=
  ∑ z, (μ z : ℂ) * ∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
    ∑ a, W z (∏ i, (x i : ℕ)) a *
      sampledScheduledPhase role χ κ pivot n r e (hist a) P hP x (L a) (U z) center


set_option maxHeartbeats 1200000 in
theorem scheduledCurrentAmplitude_eq_grouped {I A Z : Type*}
    [Fintype I] [Fintype A] [Fintype Z]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n) (hist : A → FrequencyTree ℤ n)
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
  refine Finset.sum_congr rfl fun z _ => congrArg (fun value : ℂ => (μ z : ℂ) * value) ?_
  refine Finset.sum_congr rfl fun x hx =>
    congrArg (fun value : ℂ => (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) * value) ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hW : W z (∏ i, (x i : ℕ)) a = 0
  · simp only [hW, retainedWeightedCoefficient, zero_mul, mul_zero]
  obtain ⟨hc, hM, hf⟩ := hsupport z x hx a hW
  rw [sampledScheduledPhase_factor role χ κ pivot hpivot n r e (hist a) P hP x
    (hS x hx) (L a) (U z) center hc hM hf]
  unfold retainedWeightedCoefficient
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledSamplePhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem scheduledPrimePhase_congr_labels {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (n : ℕ) (t : FrequencyTree ℤ n)
    (p q : CopyScheduleAtoms role n → ℕ) [∀ i, Fact (p i).Prime] [∀ i, Fact (q i).Prime]
    (center : ∀ p : ℕ, ZMod p) (h : p = q) :
    scheduledPrimePhase role χ g pivot initial n t p center =
      scheduledPrimePhase role χ g pivot initial n t q center := by
  subst q
  rfl

noncomputable def scheduledSamplePhase {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n : ℕ) (t : FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (q : CopyScheduleAtoms role n → P)
    (center : ∀ p : ℕ, ZMod p) : ℂ := by
  letI : ∀ i, Fact (q i : ℕ).Prime := fun i => ⟨hP _ (q i).property⟩
  exact scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ)
    n t (fun i => (q i : ℕ)) center


theorem scheduledSamplePhase_partition {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (e : Fin r ≃ CurrentPivotConstituent role n) (t : FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (u : CopyScheduleY role n → P) (x : Fin r → P) (l : CopyScheduleH role n → P)
    (center : ∀ p : ℕ, ZMod p) :
    letI : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
    letI : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
    scheduledSamplePhase role χ κ pivot n t P hP
        (scheduledPartitionAssignment role n r e u x l) center =
      sampledScheduledPhase role χ κ pivot n r e t P hP x
        (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) center := by
  let : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
  let : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  let : ∀ k, Fact (x k : ℕ).Prime := fun k => ⟨hP _ (x k).property⟩
  let := scheduledInputPrimeFact role n r e (fun k => (x k : ℕ))
    (fun h => (l h : ℕ)) (fun y => (u y : ℕ))
  let : ∀ i, Fact ((scheduledPartitionAssignment (A := P) role n r e u x l i : P) : ℕ).Prime :=
    fun i => ⟨hP _ (scheduledPartitionAssignment role n r e u x l i).property⟩
  unfold scheduledSamplePhase sampledScheduledPhase
  apply scheduledPrimePhase_congr_labels
  exact scheduledPartitionAssignment_map role n r e (fun q : P => (q : ℕ)) u x l

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentOriginalAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def constituentOriginalAmplitude {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (center : ∀ p : ℕ, ZMod p) : ℂ :=
  ∑ q : SurvivingConstituent role size n → P,
    ((∏ i, scheduledRolePrior (fun i : Σ a, Fin (size a) => role i.1)
      (fun j => primeSubsetPrior P (Q j)) n i (q i) : ℝ) : ℂ) *
    ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (fun v => ((scheduleConstituentWord role size n v).map (fun i => (q i : ℕ))).prod)
      (hist d) * scheduledSamplePhase (fun i : Σ a, Fin (size a) => role i.1)
        χ κ pivot n (hist d) P hP q center

noncomputable def constituentCurrentWeight {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) : ℂ :=
  ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (a.1 h) : ℝ) : ℂ) *
    fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, (a.1 (constituentH role size n h k) : ℕ))
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist a.2)


theorem constituentOriginalAmplitude_eq_current {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (p : I) (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (center : ∀ p : ℕ, ZMod p) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    letI : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
      fun a h => ⟨hP _ (a.1 h).property⟩
    letI : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
      fun u y => ⟨hP _ (u y).property⟩
    constituentOriginalAmplitude role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist center =
      scheduledCurrentAmplitude ρ χ κ pivot n (size p) (pivotConstituentEquiv role size n p hp hu)
        (fun a => hist a.2) P hP (fun k => Q ⟨p, k⟩) Finset.univ
        (fun a h => (a.1 h : ℕ)) (fun u y => (u y : ℕ)) center
        (constituentCurrentWeight role size n P Q childBound pivotBound ranges leaf hist)
        (fun u => ∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
    fun a h => ⟨hP _ (a.1 h).property⟩
  let : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
    fun u y => ⟨hP _ (u y).property⟩
  have hF := constituent_weighted_prior_fubini role size n p hp hu P
    (scheduledRolePrior ρ (fun j => primeSubsetPrior P (Q j)) n)
    childBound pivotBound ranges leaf hist
    (fun q d => scheduledSamplePhase ρ χ κ pivot n (hist d) P hP q center)
  change constituentOriginalAmplitude role size χ κ pivot n P hP Q
    childBound pivotBound ranges leaf hist center = _ at hF
  refine hF.trans ?_
  simp only [scheduledRolePrior, enumeratedPartitionEquiv_pivot,
    enumeratedPartitionEquiv_rest, copyScheduleOrigin_positive, Sum.elim_inl, Sum.elim_inr]
  unfold scheduledCurrentAmplitude constituentCurrentWeight productPrior
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  dsimp only [ρ]
  rw [scheduledSamplePhase_partition]
  have hq (k) : Q (pivotConstituentEquiv role size n p hp hu k).val = Q ⟨p, k⟩ := rfl
  simp_rw [hq]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCopiedAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem scheduledCopiedAssignment_map {I A B : Type*}
    (role : I → CopyScheduleRole) (n : ℕ) (f : A → B)
    (u : CopyScheduleY role n → A) (l r : CopyScheduleH role n → A) :
    (fun i => f (scheduledCopiedAssignment role n u l r i)) =
      scheduledCopiedAssignment role n (f ∘ u) (f ∘ l) (f ∘ r) := by
  funext i
  obtain ⟨j, rfl⟩ := (copyScheduleSurvivorEquiv role n).symm.surjective i
  rcases j with ⟨b, h⟩ | y
  · cases b <;> rfl
  · rfl


set_option maxHeartbeats 1200000 in
theorem constituentOriginalAmplitude_copied {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ (n + 1))
    (center : ∀ p : ℕ, ZMod p) :
    constituentOriginalAmplitude role size χ κ pivot (n + 1) P hP Q
      childBound pivotBound ranges leaf hist center =
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    ∑ u : CopyScheduleY ρ n → P,
      ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y) : ℝ) : ℂ) *
      ∑ l : CopyScheduleH ρ n → P,
        ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h) : ℝ) : ℂ) *
        ∑ r : CopyScheduleH ρ n → P,
          ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (r h) : ℝ) : ℂ) *
          ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
            (scheduledCopiedAssignment role n
              (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))
              (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
              (fun h => ∏ k, (r (constituentH role size n h k) : ℕ))) (hist d) *
            scheduledSamplePhase ρ χ κ pivot (n + 1) (hist d) P hP
              (scheduledCopiedAssignment ρ n u l r) center := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  have hF := copied_prior_fubini ρ n
    (scheduledRolePrior ρ (fun j => primeSubsetPrior P (Q j)) (n + 1))
    (fun q => ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
      (fun v => ((scheduleConstituentWord role size (n + 1) v).map (fun i => (q i : ℕ))).prod)
      (hist d) * scheduledSamplePhase ρ χ κ pivot (n + 1) (hist d) P hP q center)
  change constituentOriginalAmplitude role size χ κ pivot (n + 1) P hP Q
    childBound pivotBound ranges leaf hist center = _ at hF
  refine hF.trans ?_
  simp only [scheduledRolePrior_copied]
  refine Finset.sum_congr rfl fun u _ =>
    congrArg (fun value : ℂ =>
      ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y) : ℝ) : ℂ) * value) ?_
  refine Finset.sum_congr rfl fun l _ =>
    congrArg (fun value : ℂ =>
      ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h) : ℝ) : ℂ) * value) ?_
  refine Finset.sum_congr rfl fun r _ =>
    congrArg (fun value : ℂ =>
      ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (r h) : ℝ) : ℂ) * value) ?_
  have hmap := scheduledCopiedAssignment_map ρ n (fun q : P => (q : ℕ)) u l r
  have hg := constituent_copied_assignment role size n
    (fun y => (u y : ℕ)) (fun h => (l h : ℕ)) (fun h => (r h : ℕ))
  have hg' : (fun v => ((scheduleConstituentWord role size (n + 1) v).map
      (fun i => ((scheduledCopiedAssignment (A := P) ρ n u l r i : P) : ℕ))).prod) =
      scheduledCopiedAssignment role n
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))
        (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
        (fun h => ∏ k, (r (constituentH role size n h k) : ℕ)) := by
    rw [hmap]
    exact hg
  rw [hg']

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCopiedSamplePhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem scheduledSamplePhase_copied {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (u : CopyScheduleY role n → P) (l r : CopyScheduleH role n → P)
    (center : ∀ p : ℕ, ZMod p) :
    letI : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
    letI : ∀ h, Fact (r h : ℕ).Prime := fun h => ⟨hP _ (r h).property⟩
    letI : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
    letI := transferredPrimeFact (fun h => (l h : ℕ)) (fun h => (r h : ℕ)) (fun y => (u y : ℕ))
    scheduledPrimePhase role χ initialCompleteGraph pivot (initialRegularUnary χ κ) (n + 1) t
      (fun i => transferredLabels (fun h => (l h : ℕ)) (fun h => (r h : ℕ)) (fun y => (u y : ℕ))
        (copyScheduleSurvivorEquiv role n i)) center =
    scheduledSamplePhase role χ κ pivot (n + 1) t P hP (scheduledCopiedAssignment role n u l r) center := by
  let : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
  let : ∀ h, Fact (r h : ℕ).Prime := fun h => ⟨hP _ (r h).property⟩
  let : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  let := transferredPrimeFact (fun h => (l h : ℕ)) (fun h => (r h : ℕ)) (fun y => (u y : ℕ))
  let : ∀ i, Fact ((scheduledCopiedAssignment role n u l r i : P) : ℕ).Prime :=
    fun i => ⟨hP _ (scheduledCopiedAssignment role n u l r i).property⟩
  unfold scheduledSamplePhase
  apply scheduledPrimePhase_congr_labels
  funext i
  unfold scheduledCopiedAssignment
  generalize copyScheduleSurvivorEquiv role n i = j
  rcases j with ⟨b, h⟩ | y
  · cases b <;> rfl
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeGuardedAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem scheduledPartitionAssignment_pairwise_iff {I A : Type*}
    (role : I → CopyScheduleRole) (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (f : A → ℕ) (u : CopyScheduleY role n → A) (x : Fin r → A) (l : CopyScheduleH role n → A) :
    Pairwise (fun i j => (f (scheduledPartitionAssignment role n r e u x l i)).Coprime
      (f (scheduledPartitionAssignment role n r e u x l j))) ↔
      Pairwise (fun i j => (f (Sum.elim x (Sum.elim l u) i)).Coprime
        (f (Sum.elim x (Sum.elim l u) j))) := by
  have he : Pairwise (fun i j =>
      (f (scheduledPartitionAssignment role n r e u x l (enumeratedPartitionEquiv role n r e i))).Coprime
      (f (scheduledPartitionAssignment role n r e u x l (enumeratedPartitionEquiv role n r e j)))) ↔
      Pairwise (fun i j => (f (scheduledPartitionAssignment role n r e u x l i)).Coprime
        (f (scheduledPartitionAssignment role n r e u x l j))) :=
    (enumeratedPartitionEquiv role n r e).bijective.pairwise_comp_iff
      (r := fun i j => (f (scheduledPartitionAssignment role n r e u x l i)).Coprime
        (f (scheduledPartitionAssignment role n r e u x l j)))
  simpa only [scheduledPartitionAssignment_apply] using he.symm

noncomputable def primeGuardedCurrentAmplitude {I A Z : Type*}
    [Fintype I] [Fintype A] [Fintype Z]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (e : Fin r ≃ CurrentPivotConstituent role n) (hist : A → FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : Fin r → Finset ℕ)
    (L : A → CopyScheduleH role n → ℕ) (U : Z → CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ z y, Fact (U z y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : Z → ℕ → A → ℂ) (μ : Z → ℝ) : ℂ :=
  ∑ z, (μ z : ℂ) * ∑ x : Fin r → P,
    (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
    ∑ a, if Pairwise (fun i j =>
        (Sum.elim (fun k => (x k : ℕ)) (Sum.elim (L a) (U z)) i).Coprime
          (Sum.elim (fun k => (x k : ℕ)) (Sum.elim (L a) (U z)) j)) then
      W z (∏ i, (x i : ℕ)) a *
        sampledScheduledPhase role χ κ pivot n r e (hist a) P hP x (L a) (U z) center
    else 0


theorem primeGuardedCurrentAmplitude_eq_restricted {I A Z : Type*}
    [Fintype I] [Fintype A] [Fintype Z]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (e : Fin r ≃ CurrentPivotConstituent role n) (hist : A → FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : Fin r → Finset ℕ)
    (L : A → CopyScheduleH role n → ℕ) (U : Z → CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ z y, Fact (U z y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : Z → ℕ → A → ℂ) (μ : Z → ℝ)
    (hM : ∀ z (x : Fin r → P) a, W z (∏ i, (x i : ℕ)) a ≠ 0 →
      (∏ i, (x i : ℕ)).Coprime ((∏ h, L a h) * ∏ y, U z y)) :
    primeGuardedCurrentAmplitude role χ κ pivot n r e hist P hP Q L U center W μ =
      scheduledCurrentAmplitude role χ κ pivot n r e hist P hP Q
        (Finset.univ.filter Function.Injective) L U center
        (fun z M a => if Pairwise (fun i j =>
          (Sum.elim (L a) (U z) i).Coprime (Sum.elim (L a) (U z) j)) then W z M a else 0) μ := by
  unfold primeGuardedCurrentAmplitude scheduledCurrentAmplitude
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Function.Injective x
  · simp only [hx, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases hw : W z (∏ i, (x i : ℕ)) a = 0
    · simp only [hw, zero_mul, ite_self]
    · by_cases hb : Pairwise (fun i j => (Sum.elim (L a) (U z) i).Coprime (Sum.elim (L a) (U z) j))
      · have hf := (pivot_retained_pairwise_iff P hP x (L a) (U z)).mpr ⟨hx, hb, hM z x a hw⟩
        simp only [hf, hb, ite_true]
      · have hf : ¬ Pairwise (fun i j =>
            (Sum.elim (fun k => (x k : ℕ)) (Sum.elim (L a) (U z)) i).Coprime
              (Sum.elim (fun k => (x k : ℕ)) (Sum.elim (L a) (U z)) j)) :=
          fun h => hb ((pivot_retained_pairwise_iff P hP x (L a) (U z)).mp h).2.1
        simp only [hf, hb, ite_false, zero_mul]
  · simp only [hx, ite_false]
    have hz : (∑ a, if Pairwise (fun i j =>
        (Sum.elim (fun k => (x k : ℕ)) (Sum.elim (L a) (U z)) i).Coprime
          (Sum.elim (fun k => (x k : ℕ)) (Sum.elim (L a) (U z)) j)) then
        W z (∏ i, (x i : ℕ)) a *
          sampledScheduledPhase role χ κ pivot n r e (hist a) P hP x (L a) (U z) center else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [pivot_retained_pairwise_iff P hP x (L a) (U z)]
      simp only [hx, false_and, ite_false]
    rw [hz, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCopiedAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical


noncomputable def scheduledNextAmplitude {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (n : ℕ) (hist : A → FrequencyTree ℤ n)
    (L : A → CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ y, Fact (U y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : ℕ → A → ℂ) (T : Finset ℕ) (V : ℕ) : ℂ :=
  ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ a',
    let N := frequencyRoot n (hist a) * (∏ h, L a' h) -
      frequencyRoot n (hist a') * (∏ h, L a h)
    let M := reconstructedPivot N s
    if validTransferredPivot T N s then
      letI := transferredPrimeFact (L a) (L a') U
      W M a * conj (W M a') *
        scheduledPrimePhase role χ g pivot initial (n + 1) (s, hist a, hist a')
          (fun j => transferredLabels (L a) (L a') U (copyScheduleSurvivorEquiv role n j)) center
    else 0

theorem copiedWeightedAmplitude_eq_scheduledNextAmplitude {I A : Type*}
    [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (n : ℕ) (hist : A → FrequencyTree ℤ n)
    (L : A → CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ y, Fact (U y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : ℕ → A → ℂ) (T : Finset ℕ) (V : ℕ) :
    copiedWeightedAmplitude L U center
      (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
      (scheduledRetainedGraph role g pivot n)
      (fun a h => copyScheduleUnary χ g pivot initial n (hist a) h.val (L a h))
      (fun a y => copyScheduleUnary χ g pivot initial n (hist a) y.val (U y))
      (fun a => frequencyRoot n (hist a)) W T V =
    scheduledNextAmplitude role χ g pivot initial n hist L U center W T V := by
  unfold copiedWeightedAmplitude scheduledNextAmplitude
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  dsimp only
  split_ifs
  · rw [copiedDirectedPhase_scheduled role χ g pivot initial n (s, hist a, hist a')]
  · rfl


theorem reconstructedOffDiagonal_eq_scheduledNextAmplitude {I A : Type*}
    [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (n : ℕ) (hist : A → FrequencyTree ℤ n)
    (L : A → CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ y, Fact (U y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : ℕ → A → ℂ) (T : Finset ℕ) (B K V : ℕ)
    (hT : ∀ M ∈ T, 0 < M)
    (hsupport : ∀ M ∈ T, ∀ a, W M a ≠ 0 →
      Pairwise (fun i j => (Sum.elim (L a) U i).Coprime (Sum.elim (L a) U j)) ∧
      M.Coprime ((∏ h, L a h) * ∏ y, U y) ∧
      (frequencyRoot n (hist a)).natAbs ≤ B ∧ (∏ h, L a h) ≤ K)
    (hscale : ∀ M ∈ T, 2 * B * K ≤ V * M)
    (hlargeL : ∀ a h, V < L a h) (hlargeU : ∀ y, V < U y)
    (hg : ∀ y, g y y = 0) :
    reconstructedOffDiagonal T V (fun a => ∏ h, L a h) (fun a => frequencyRoot n (hist a))
      (retainedWeightedCoefficient L U center
        (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
        (scheduledRetainedGraph role g pivot n)
        (fun a h => copyScheduleUnary χ g pivot initial n (hist a) h.val (L a h))
        (fun a y => copyScheduleUnary χ g pivot initial n (hist a) y.val (U y))
        (fun a => frequencyRoot n (hist a)) W) =
    scheduledNextAmplitude role χ g pivot initial n hist L U center W T V := by
  rw [reconstructedOffDiagonal_eq_copiedWeightedAmplitude L U center
    (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
    (scheduledRetainedGraph role g pivot n)
    (fun a h => copyScheduleUnary χ g pivot initial n (hist a) h.val (L a h))
    (fun a y => copyScheduleUnary χ g pivot initial n (hist a) y.val (U y))
    (fun a => frequencyRoot n (hist a)) W T B K V hT hsupport hscale hlargeL hlargeU]
  · exact copiedWeightedAmplitude_eq_scheduledNextAmplitude role χ g pivot initial n hist L U center W T V
  · intro y
    exact copyScheduleGraph_diagonal g pivot hg n y.val

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledArithmeticTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem scheduled_arithmetic_transfer {I A Z : Type*}
    [Fintype I] [Fintype A] [Fintype Z]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n) (hist : A → FrequencyTree ℤ n)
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
  have hcurrent := scheduledCurrentAmplitude_eq_grouped role χ κ pivot hpivot n r e hist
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

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/MatchedRetainedPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

def retainedInternalGraph {I : Type*} (b : Option I → Option I → ℤ) (i j : I) : ℤ :=
  b (some i) (some j)

noncomputable def externalPivotUnary {I : Type*}
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option I → Option I → ℤ) (ν : I → ℕ → ℂ) (M : ℕ)
    (i : I) (p : ℕ) : ℂ :=
  ν i p * χ i p (M : ZMod p) ^ b (some i) none

noncomputable def externalPivotCenter (M : ℕ) (t : ∀ p : ℕ, ZMod p) (p : ℕ) : ZMod p :=
  (M : ZMod p)⁻¹ * t p

theorem externalPivotUnary_norm_le_one {I : Type*}
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option I → Option I → ℤ) (ν : I → ℕ → ℂ) (M : ℕ)
    (hν : ∀ i p, ‖ν i p‖ ≤ 1) (i : I) (p : ℕ) :
    ‖externalPivotUnary χ b ν M i p‖ ≤ 1 := by
  rw [externalPivotUnary, norm_mul]
  exact (mul_le_mul (hν i p) (character_zpow_norm_le_one _ _ _)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)


theorem retainedGroupedPhase_eq_directed {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (t : ∀ p : ℕ, ZMod p) (ν : I → ℕ → ℂ)
    (b : Option I → Option I → ℤ) (M : ℕ) (v : ℤ) :
    retainedGroupedPhase p (fun i => χ i (p i)) (fun i => t (p i))
        (fun i => ν i (p i)) b M v =
      directedPrimePhase p (fun i => χ i (p i)) (fun i => externalPivotCenter M t (p i))
        (fun i => externalPivotUnary χ b ν M i (p i)) (retainedInternalGraph b) v := by
  have ha (i : I) : t (p i) * (((M * tupleCofactor p i : ℕ) : ZMod (p i))⁻¹ * (v : ZMod (p i))) =
      externalPivotCenter M t (p i) * ((tupleCofactor p i : ZMod (p i))⁻¹ * (v : ZMod (p i))) := by
    simp only [externalPivotCenter, Nat.cast_mul, mul_inv_rev]
    ring
  unfold retainedGroupedPhase directedPrimePhase
  apply Finset.prod_congr rfl
  intro i _
  rw [ha]
  simp only [retainedGraphRow, externalPivotUnary, retainedInternalGraph]
  ring


theorem matched_retained_phase_quotient {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (χ : J → ∀ p : ℕ, DirichletCharacter ℂ p)
    (p : J → ℕ) [∀ j, Fact (p j).Prime] (t : ∀ p : ℕ, ZMod p)
    (ν : I → ℕ → ℂ) (ω : J → ℕ → ℂ)
    (b : Option I → Option I → ℤ) (c : Option J → Option J → ℤ) (M : ℕ) (v : ℤ)
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (hb : ∀ i, b (some i) (some i) = 0) (hcdiag : ∀ j, c (some j) (some j) = 0) :
    retainedGroupedPhase (fun i => p (e i)) (fun i => χ (e i) (p (e i)))
        (fun i => t (p (e i))) (fun i => ν i (p (e i))) b M v *
      conj (retainedGroupedPhase p (fun j => χ j (p j)) (fun j => t (p j))
        (fun j => ω j (p j)) c M v) =
      finiteEdgeWeight
        (dirichletGraphEdge χ
          (graphDifference (transportGraph e (retainedInternalGraph b)) (retainedInternalGraph c)))
        (fun j x => externalPivotUnary (fun i => χ (e i)) b ν M (e.symm j) x *
          conj (externalPivotUnary χ c ω M j x)) p := by
  rw [retainedGroupedPhase_eq_directed (fun i => p (e i)) (fun i => χ (e i)) t ν b M v,
    retainedGroupedPhase_eq_directed p χ t ω c M v]
  exact matched_directed_phase_quotient e χ p (fun j => (Fact.out : (p j).Prime).ne_zero)
    (externalPivotCenter M t) (externalPivotUnary (fun i => χ (e i)) b ν M)
    (externalPivotUnary χ c ω M) (retainedInternalGraph b) (retainedInternalGraph c) v hc hb hcdiag

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedCharacterGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

theorem retainedCharacterBranch_eq_edge {H Y : Type*} [Fintype H] [Fintype Y]
    (L : H → ℕ) (U : Y → ℕ) [∀ h, Fact (L h).Prime] [∀ y, Fact (U y).Prime]
    (χ : H ⊕ Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (ν : H ⊕ Y → ℕ → ℂ) (M : ℕ) :
    retainedCharacterBranch L U (fun h => χ (.inl h)) (fun y => χ (.inr y)) b
      (fun h => ν (.inl h) (L h)) (fun y => ν (.inr y) (U y)) M =
    finiteEdgeWeight (dirichletGraphEdge χ (retainedInternalGraph b))
      (externalPivotUnary χ b ν M) (Sum.elim L U) := by
  simp only [retainedCharacterBranch, finiteEdgeWeight, Fintype.prod_sum_type,
    externalPivotUnary, retainedInternalGraph, retainedGraphRow, dirichletGraphEdge,
    Sum.elim_inl, Sum.elim_inr, mul_assoc]
  congr 1

theorem finiteEdgeWeight_common_transport {V : Type*} [Fintype V]
    (e : Equiv.Perm V) (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : V → V → ℤ) (ν : V → ℕ → ℂ) (p : V → ℕ) :
    finiteEdgeWeight (dirichletGraphEdge (fun _ => χ) b) ν (p ∘ e) =
      finiteEdgeWeight (dirichletGraphEdge (fun _ => χ) (transportGraph e b))
        (fun i => ν (e.symm i)) p := by
  simpa only [finiteEdgeWeight, Function.comp_def, transportGraph, dirichletGraphEdge, Equiv.symm_apply_apply] using
    finiteEdgeWeight_equiv e (dirichletGraphEdge (fun _ => χ) (transportGraph e b))
      (fun i => ν (e.symm i)) p

theorem retainedCharacterBranch_common_matching {H Y : Type*} [Fintype H] [Fintype Y]
    (L : H → ℕ) (U : Y → ℕ) [∀ h, Fact (L h).Prime] [∀ y, Fact (U y).Prime]
    (e : Equiv.Perm H) (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (b c : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (ν ω : H ⊕ Y → ℕ → ℂ) (M : ℕ)
    (hp : Pairwise (fun i j => (Sum.elim L U i).Coprime (Sum.elim L U j)))
    (hb : ∀ i, b (some i) (some i) = 0) (hc : ∀ i, c (some i) (some i) = 0) :
    let : ∀ h, Fact ((L ∘ e) h).Prime := fun h => inferInstanceAs (Fact (L (e h)).Prime)
    let σ := Equiv.sumCongr e (Equiv.refl Y)
    retainedCharacterBranch L U (fun _ => χ) (fun _ => χ) b
      (fun h => ν (.inl h) (L h)) (fun y => ν (.inr y) (U y)) M *
      conj (retainedCharacterBranch (L ∘ e) U (fun _ => χ) (fun _ => χ) c
        (fun h => ω (.inl h) (L (e h))) (fun y => ω (.inr y) (U y)) M) =
    finiteEdgeWeight (dirichletGraphEdge (fun _ => χ)
      (graphDifference (retainedInternalGraph b) (transportGraph σ (retainedInternalGraph c))))
      (fun i x => externalPivotUnary (fun _ => χ) b ν M i x *
        conj (externalPivotUnary (fun _ => χ) c ω M (σ.symm i) x)) (Sum.elim L U) := by
  let : ∀ h, Fact ((L ∘ e) h).Prime := fun h => inferInstanceAs (Fact (L (e h)).Prime)
  dsimp only
  let σ := Equiv.sumCongr e (Equiv.refl Y)
  rw [retainedCharacterBranch_eq_edge L U (fun _ => χ) b ν M]
  have hr := retainedCharacterBranch_eq_edge (L ∘ e) U (fun _ => χ) c ω M
  simp only [Function.comp_apply] at hr
  rw [hr]
  have he : Sum.elim (L ∘ e) U = Sum.elim L U ∘ σ := by
    funext i
    cases i <;> rfl
  rw [he, finiteEdgeWeight_common_transport σ χ]
  exact dirichlet_graph_quotient (fun _ => χ) (retainedInternalGraph b)
    (transportGraph σ (retainedInternalGraph c)) _ _ _ hp hb (fun i => hc (σ.symm i))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedInvariantCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem finiteEdgeWeight_invariant_transport {V : Type*} [Fintype V]
    (e : Equiv.Perm V) (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p)
    (hχ : ∀ i, χ (e i) = χ i) (b : V → V → ℤ) (ν : V → ℕ → ℂ) (p : V → ℕ) :
    finiteEdgeWeight (dirichletGraphEdge χ b) ν (p ∘ e) =
      finiteEdgeWeight (dirichletGraphEdge χ (transportGraph e b))
        (fun i => ν (e.symm i)) p := by
  simpa only [finiteEdgeWeight, Function.comp_def, transportGraph, dirichletGraphEdge,
    Equiv.symm_apply_apply, hχ] using
      finiteEdgeWeight_equiv e (dirichletGraphEdge χ (transportGraph e b))
        (fun i => ν (e.symm i)) p

theorem retainedCharacterBranch_invariant_matching {H Y : Type*} [Fintype H] [Fintype Y]
    (L : H → ℕ) (U : Y → ℕ) [∀ h, Fact (L h).Prime] [∀ y, Fact (U y).Prime]
    (e : Equiv.Perm H) (χ : H ⊕ Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (hχ : ∀ h, χ (.inl (e h)) = χ (.inl h))
    (b c : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (ν ω : H ⊕ Y → ℕ → ℂ) (M : ℕ)
    (hp : Pairwise (fun i j => (Sum.elim L U i).Coprime (Sum.elim L U j)))
    (hb : ∀ i, b (some i) (some i) = 0) (hc : ∀ i, c (some i) (some i) = 0) :
    let : ∀ h, Fact ((L ∘ e) h).Prime := fun h => inferInstanceAs (Fact (L (e h)).Prime)
    let σ := Equiv.sumCongr e (Equiv.refl Y)
    retainedCharacterBranch L U (fun h => χ (.inl h)) (fun y => χ (.inr y)) b
      (fun h => ν (.inl h) (L h)) (fun y => ν (.inr y) (U y)) M *
      conj (retainedCharacterBranch (L ∘ e) U (fun h => χ (.inl h)) (fun y => χ (.inr y)) c
        (fun h => ω (.inl h) (L (e h))) (fun y => ω (.inr y) (U y)) M) =
    finiteEdgeWeight (dirichletGraphEdge χ
      (graphDifference (retainedInternalGraph b) (transportGraph σ (retainedInternalGraph c))))
      (fun i x => externalPivotUnary χ b ν M i x *
        conj (externalPivotUnary χ c ω M (σ.symm i) x)) (Sum.elim L U) := by
  let : ∀ h, Fact ((L ∘ e) h).Prime := fun h => inferInstanceAs (Fact (L (e h)).Prime)
  dsimp only
  let σ := Equiv.sumCongr e (Equiv.refl Y)
  have hσ (i) : χ (σ i) = χ i := by cases i with
    | inl h => exact hχ h
    | inr y => rfl
  rw [retainedCharacterBranch_eq_edge L U χ b ν M]
  have hr := retainedCharacterBranch_eq_edge (L ∘ e) U χ c ω M
  simp only [Function.comp_apply] at hr
  rw [hr]
  have he : Sum.elim (L ∘ e) U = Sum.elim L U ∘ σ := by
    funext i
    cases i <;> rfl
  rw [he, finiteEdgeWeight_invariant_transport σ χ hσ]
  exact dirichlet_graph_quotient χ (retainedInternalGraph b)
    (transportGraph σ (retainedInternalGraph c)) _ _ _ hp hb (fun i => hc (σ.symm i))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DirectedPhaseQuotient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem directedPrimePhase_invariant_pair {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (e : Equiv.Perm I)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ i, χ (e i) = χ i)
    (center : ∀ p : ℕ, ZMod p) (ν ω : I → ℕ → ℂ)
    (b c : I → I → ℤ) (v : ℤ)
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (hb : ∀ i, b i i = 0) (hcdiag : ∀ i, c i i = 0) :
    let : ∀ i, NeZero (p i) := fun i => ⟨hp i⟩
    let : ∀ i, NeZero (p (e i)) := fun i => ⟨hp (e i)⟩
    directedPrimePhase p (fun i => χ i (p i)) (fun i => center (p i))
        (fun i => ν i (p i)) b v *
      conj (directedPrimePhase (fun i => p (e i)) (fun i => χ i (p (e i)))
        (fun i => center (p (e i))) (fun i => ω i (p (e i))) c v) =
      finiteEdgeWeight (dirichletGraphEdge χ (graphDifference b (transportGraph e c)))
        (fun i q => ν i q * conj (ω (e.symm i) q)) p := by
  let : ∀ i, NeZero (p i) := fun i => ⟨hp i⟩
  let : ∀ i, NeZero (p (e i)) := fun i => ⟨hp (e i)⟩
  dsimp only
  rw [directedPrimePhase_split χ p hp center ν b v,
    directedPrimePhase_split χ (fun i => p (e i)) (fun i => hp (e i)) center ω c v]
  rw [primeTupleAdditivePhase_equiv e p hp]
  have hunit : primeTupleAdditivePhase p hp center v *
      conj (primeTupleAdditivePhase p hp center v) = 1 := by
    rw [Complex.mul_conj', primeTupleAdditivePhase_norm]
    norm_num
  rw [map_mul]
  calc
    _ = finiteEdgeWeight (dirichletGraphEdge χ b) ν p *
        conj (finiteEdgeWeight (dirichletGraphEdge χ c) ω (fun i => p (e i))) := by
      calc
        _ = (primeTupleAdditivePhase p hp center v * conj (primeTupleAdditivePhase p hp center v)) *
            (finiteEdgeWeight (dirichletGraphEdge χ b) ν p *
              conj (finiteEdgeWeight (dirichletGraphEdge χ c) ω (fun i => p (e i)))) := by ring
        _ = _ := by rw [hunit, one_mul]
    _ = _ := by
      have he := finiteEdgeWeight_invariant_transport e χ hχ c ω p
      dsimp only [Function.comp_def] at he
      rw [he]
      exact dirichlet_graph_quotient χ b (transportGraph e c) ν (fun i => ω (e.symm i)) p hc hb
        (fun i => hcdiag (e.symm i))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FullAtomRangeSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem fullAtomTransferWeight_top_range {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (n : ℕ)
    (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hw : fullAtomTransferWeight role childBound pivotBound ranges leaf n x t ≠ 0)
    (r : ScheduleAtomRange role n) (hr : r ∈ ranges n) : r.Holds x := by
  have hg := (fullAtomTransferWeight_support role childBound pivotBound ranges leaf n x t hw).1.2.2
  cases n with
  | zero => exact hg r hr
  | succ n => exact hg.1 r hr

noncomputable def pivotIntervalTest {I : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (p : CurrentPivotConstituent role n) (lo hi : ℕ) : ScheduleAtomRange role n where
  atoms := [scheduledPartitionEquiv role n (.inl p)]
  lower := lo
  upper := hi

theorem fullAtomTransferWeight_pivot_interval {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (n : ℕ) (t : FrequencyTree ℤ n)
    (p : CurrentPivotConstituent role n) (lo hi M : ℕ)
    (l : CopyScheduleH role n → ℕ) (u : CopyScheduleY role n → ℕ)
    (hr : pivotIntervalTest role n p lo hi ∈ ranges n)
    (hw : fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (scheduledInsertedAtoms role n M l u) t ≠ 0) : M ∈ Finset.Icc lo hi := by
  have hg := fullAtomTransferWeight_top_range role childBound pivotBound ranges leaf n _ t hw _ hr
  have hh : (M : ℝ) ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
    simpa only [pivotIntervalTest, ScheduleAtomRange.Holds, List.map_singleton,
      List.prod_singleton, scheduledInsertedAtoms_pivot] using hg
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotPrimeChecks.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def fixedPivotPrimeValues {V : Type*} (M : ℕ) (p : V → ℕ) : Option V → ℕ
  | none => M
  | some i => p i

theorem word_prime_checks_fixed_pivot_bound
    {A : Type*} [Fintype A] [Nonempty A] {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (D : WordPrimeDecoration (Option (K)) n)
    (template : WordTransferTemplate (ExpandedScheduledVariable (Option (K)) n) n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (coord : Fin D.count → K)
    (hcoord : ∀ i, (D.checkAt template t ht i).coordinate = some (coord i))
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (M : ℕ)
    (μ : K → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V R : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V) (hR : 3 ≤ R)
    (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ i a, μ i a ≤ β)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hsmall : ∀ a, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < prime a)
    (W : (K → A) → ℂ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hW : ∀ x, ‖W x‖ ≤ C)
    (hvalid : ∀ x, W x ≠ 0 → ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Option (K)) n)) n
      (template.state (expandedPrimeNatValues n (fixedPivotPrimeValues M (fun i => prime (x i))))) t)
    (hcancel : ‖∑ x, (finiteProductPrior μ x : ℂ) * W x‖ ≤ δ) :
    ‖∑ x, (finiteProductPrior μ x : ℂ) *
      (if ∀ g ∈ D.checks template t ht .prime,
          g.Holds (expandedPrimeValues n (fun i => (fixedPivotPrimeValues M (fun j => prime (x j)) i : ℤ)))
            (fixedPivotPrimeValues M (fun i => prime (x i))) then W x else 0)‖ ≤
      δ + C * (D.count : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
  let G := D.checkAt template t ht
  let F := fun i => (G i).formula.fixedOriginalPrimes (M : ℤ)
  let q := fun x : K → A => fixedPivotPrimeValues M (fun i => prime (x i))
  let a := fun x => expandedPrimeValues n (fun i => (q x i : ℤ))
  let y := fun i x => (G i).formula.integerValue (a x)
  have hmem i := D.checkAt_mem template t ht i
  have hinputs i : (F i).InputsBounded R := by
    apply (G i).formula.fixedOriginalPrimes_inputs (M : ℤ) R (by linarith)
      (by simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M)] using hM)
    exact template.pivot_inputsBounded t ht R (by linarith) hfreq .prime (fun _ => trivial)
      _ (D.check_formula_mem template t ht .prime _ (hmem i))
  have hv (x : K → A) (hw : W x ≠ 0) (i : Fin D.count) :
      (F i).value (fun k => (prime (x k) : ℚ)) = y i x ∧
        ¬prime (x (coord i)) ∣ (F i).cleared.denominator.natAbs := by
    constructor
    · have hi := D.check_integer_value template t ht
        (expandedPrimeNatValues n (q x)) (hvalid x hw) _ (hmem i)
      rw [expandedPrimeNatValues_cast] at hi
      have hq : (fun k => (expandedPrimeNatValues n (q x) k : ℚ)) =
          (fun k => (a x k : ℚ)) := by
        funext k
        cases k <;> rfl
      rw [hq] at hi
      have he := (G i).formula.fixedOriginalPrimes_value (M : ℤ) (fun k => (prime (x k) : ℤ))
      apply he.trans
      have hcast : (fun k => (q x k : ℤ)) =
          (fun k => match k with | none => (M : ℤ) | some j => (prime (x j) : ℤ)) := by
        funext k
        cases k <;> rfl
      change (G i).formula.value (fun k => (a x k : ℚ)) = (y i x : ℚ) at hi
      dsimp only [a] at hi
      rw [hcast] at hi
      exact hi
    · have hd := D.check_denominator template t ht B hB hwords _ (hmem i)
      have hdN : (G i).formula.cleared.denominator.natAbs ∣ wordTransferFullPeriod n t B := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
      have hp := prime_coprime_wordTransferFullPeriod n t B (prime (x (coord i)))
        (hprime _) (hsmall _)
      change ¬prime (x (coord i)) ∣ ((G i).formula.fixedOriginalPrimes (M : ℤ)).cleared.denominator.natAbs
      rw [HistoryFormula.fixedOriginalPrimes_denominator]
      exact (hprime _).coprime_iff_not_dvd.mp (hp.of_dvd_right hdN)
  have hh := finite_reconstructed_coprimality_bound prime hpInj hprime F coord y μ hμ hmass
    α V R (fun _ => β) hα (fun _ => hβ) hV hR hmax
    (fun i a => hpmax (coord i) a) hlower hupper hinputs W C δ hC hδ hW hv hcancel
  have he (x : K → A) :
      (∀ i, (prime (x (coord i))).Coprime (y i x).natAbs) ↔
        ∀ g ∈ D.checks template t ht .prime, g.Holds (a x) (q x) := by
    rw [← D.checkAt_all template t ht (a x) (q x)]
    apply forall_congr'
    intro i
    change (prime (x (coord i))).Coprime (y i x).natAbs ↔
      (q x ((G i).coordinate)).Coprime (y i x).natAbs
    rw [hcoord]
    rfl
  simp_rw [he] at hh
  apply hh.trans
  apply add_le_add le_rfl
  have hnonneg : 0 ≤ α + Real.log R / V * β :=
    (add_nonneg) hα (mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hV.le) hβ)
  have hs : (∑ i : Fin D.count, ((F i).cost : ℝ) * (α + Real.log R / V * β)) ≤
      (D.count : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
    calc
      _ ≤ ∑ _i : Fin D.count, (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ hnonneg
        exact_mod_cast (show (F i).cost ≤ B ^ (n + 1) by
          rw [HistoryFormula.fixedOriginalPrimes_cost]
          exact D.check_cost template t ht B hB hwords _ (hmem i))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  exact (mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotTwoCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def fixedPivotOutside {V : Type*} (a b : V) (M : ℕ)
    (outside : OtherVertices a b → ℕ) : OtherVertices (some a) (some b) → ℕ :=
  fun i => match h : i.val with
  | none => M
  | some v => outside ⟨v, fun hv => i.property.1 (h.trans (congrArg some hv)),
      fun hv => i.property.2 (h.trans (congrArg some hv))⟩

theorem fixedPivotPrimeValues_twoCoordinates {V : Type*} (a b : V) (hab : a ≠ b)
    (M : ℕ) (outside : OtherVertices a b → ℕ) (q p : ℕ) :
    fixedPivotPrimeValues M (twoCoordinateAssignment a b hab outside q p) =
      twoCoordinateAssignment (some a) (some b) (fun h => hab (Option.some.inj h))
        (fixedPivotOutside a b M outside) q p := by
  funext i
  cases i with
  | none =>
    have hn : (none : Option V) ≠ some a ∧ (none : Option V) ≠ some b := by simp
    simpa only [fixedPivotPrimeValues, fixedPivotOutside] using
      (twoCoordinateAssignment_other (some a) (some b) _
        (fixedPivotOutside a b M outside) q p ⟨none, hn⟩).symm
  | some v =>
    by_cases ha : v = a
    · subst v
      simp only [fixedPivotPrimeValues, twoCoordinateAssignment_short]
    by_cases hb : v = b
    · subst v
      simp only [fixedPivotPrimeValues, twoCoordinateAssignment_long]
    have hs : some v ≠ some a ∧ some v ≠ some b :=
      ⟨fun h => ha (Option.some.inj h), fun h => hb (Option.some.inj h)⟩
    have h1 := twoCoordinateAssignment_other a b hab outside q p ⟨v, ha, hb⟩
    have h2 := twoCoordinateAssignment_other (some a) (some b) (fun h => hab (Option.some.inj h))
      (fixedPivotOutside a b M outside) q p ⟨some v, hs⟩
    simpa only [fixedPivotPrimeValues, fixedPivotOutside] using h1.trans h2.symm

theorem fixed_pivot_original_harmonic_pair_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) (M : ℕ) (P : Finset ℕ) (Q : V → Finset ℕ)
    (hQP : ∀ v, Q v ⊆ P) (hQmass : ∀ v, (∑ q ∈ Q v, (q : ℝ)⁻¹) ≠ 0)
    (F : (Option V → ℕ) → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsection : ∀ outside : OtherVertices (some a) (some b) → ℕ,
      ‖∑ p : Q b, (primeSubsetPrior (Q b) (Q b) p : ℂ) *
        ∑ q : Q a, (primeSubsetPrior (Q a) (Q a) q : ℂ) *
          F (twoCoordinateAssignment (some a) (some b)
            (fun h => hab (Option.some.inj h)) outside (q : ℕ) (p : ℕ))‖ ≤ δ) :
    ‖∑ x : V → P, ((∏ v, primeSubsetPrior P (Q v) (x v) : ℝ) : ℂ) *
      F (fixedPivotPrimeValues M (fun v => (x v : ℕ)))‖ ≤ δ := by
  apply original_harmonic_pair_bound a b hab P Q hQP hQmass
    (fun x => F (fixedPivotPrimeValues M x)) δ hδ
  intro outside
  simp_rw [fixedPivotPrimeValues_twoCoordinates]
  exact hsection (fixedPivotOutside a b M (fun i => (outside i : ℕ)))

end Ostmann

end OAI

end

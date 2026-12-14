import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiAbsoluteDefectFiniteBernoulliSieve.AbsoluteDefectTruncationComparison

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

/-!
The public statement pins the `Decidable` instance of its `ite`s to
`Classical.propDecidable`, while the helper definitions use the instance selected by
typeclass search. The two `ite`s are propositionally equal but not definitionally equal,
so the proof transports each expression before applying `finite_upper_sieve`.
-/

/-- The value of an `ite` on `ℝ` depends only on its proposition. -/
private theorem ite_real_eq_propDecidable (p : Prop) (inst : Decidable p) :
    @ite ℝ p inst 1 0 = @ite ℝ p (Classical.propDecidable p) 1 0 :=
  match inst with
  | isTrue hp =>
      (ite_eq_left (h := Decidable.isTrue hp) (α := ℝ) (t := 1) (e := 0) hp).trans
        (ite_eq_left (h := Classical.propDecidable p) (α := ℝ) (t := 1) (e := 0) hp).symm
  | isFalse hp =>
      (ite_eq_right (h := Decidable.isFalse hp) (α := ℝ) (t := 1) (e := 0) hp).trans
        (ite_eq_right (h := Classical.propDecidable p) (α := ℝ) (t := 1) (e := 0) hp).symm

theorem Conjectures.EmberEdisonNumberTheory.OaiAbsoluteDefectFiniteBernoulliSieve :
    (∀ (ι Ω : Type) [Fintype ι] (s : Finset Ω) (w : Ω → ℝ)
      (E : ι → Ω → Prop) (v : ι → ℝ) (r : ℕ),
      (∀ x ∈ s, 0 ≤ w x) → (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      let events := (Finset.univ : Finset ι)
      let intersectMass := fun t : Finset ι => s.sum (fun x =>
        w x * @ite ℝ (∀ i ∈ t, E i x) (Classical.propDecidable _) 1 0)
      let modelMass := fun t : Finset ι => t.prod v
      s.sum (fun x => w x * @ite ℝ (∀ i ∈ events, ¬ E i x) (Classical.propDecidable _) 1 0) ≤
        events.prod (fun i => 1 - v i) + (events.powersetCard (2 * r + 1)).sum modelMass +
          (Finset.range (2 * r + 1)).sum (fun k =>
            (events.powersetCard k).sum (fun t => |intersectMass t - modelMass t|))) := by
  intro ι Ω _ s w E v r hw hv
  dsimp
  have hsurv :
      OAI.OrdinaryCorrelations.SourceBonferroni.survivalMass s w (Finset.univ : Finset ι) E =
        Finset.sum s (fun x =>
          w x * @ite ℝ (∀ i ∈ (Finset.univ : Finset ι), ¬ E i x) (Classical.propDecidable _) 1 0) := by
    unfold OAI.OrdinaryCorrelations.SourceBonferroni.survivalMass
    apply Finset.sum_congr rfl
    intro x _
    have hj : OAI.OrdinaryCorrelations.SourceBonferroni.survives (Finset.univ : Finset ι) E x =
        @ite ℝ (∀ i ∈ (Finset.univ : Finset ι), ¬ E i x) (Classical.propDecidable _) 1 0 := by
      unfold OAI.OrdinaryCorrelations.SourceBonferroni.survives
      rw [ite_real_eq_propDecidable]
    simpa only [hj]
  have hinter (t : Finset ι) :
      OAI.OrdinaryCorrelations.SourceBonferroni.intersectionMass s w E t =
        Finset.sum s (fun x =>
          w x * @ite ℝ (∀ i ∈ t, E i x) (Classical.propDecidable _) 1 0) := by
    unfold OAI.OrdinaryCorrelations.SourceBonferroni.intersectionMass
    apply Finset.sum_congr rfl
    intro x _
    have hj : OAI.OrdinaryCorrelations.SourceBonferroni.joint E t x =
        @ite ℝ (∀ i ∈ t, E i x) (Classical.propDecidable _) 1 0 := by
      unfold OAI.OrdinaryCorrelations.SourceBonferroni.joint
      rw [ite_real_eq_propDecidable]
    simpa only [hj]
  have hprod (t : Finset ι) : Finset.prod t (fun i => v i) = t.prod v := by
    apply Finset.prod_congr rfl
    intro i _
    rfl
  have helem :
      OAI.OrdinaryCorrelations.SourceBonferroni.elementary (Finset.univ : Finset ι) v (2 * r + 1) =
        Finset.sum ((Finset.univ : Finset ι).powersetCard (2 * r + 1))
          (fun t : Finset ι => t.prod v) := by
    unfold OAI.OrdinaryCorrelations.SourceBonferroni.elementary
    apply Finset.sum_congr rfl
    intro t _
    exact hprod t
  have h := OAI.OrdinaryCorrelations.SourceBonferroni.finite_upper_sieve s w hw E v hv r
  rw [hsurv, helem] at h
  simp_rw [hinter, hprod] at h
  exact h

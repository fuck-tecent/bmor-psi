import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTwoCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentBlockProducts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAtomSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseMellinCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InsertedAtomSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem insertedAtoms_pivot_coprime {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (p : I) (hp : role p = .pivot n)
    (M : ℕ) (l : CopyScheduleH role n → ℕ) (u : CopyScheduleY role n → ℕ)
    (hpair : Pairwise (fun i j => (scheduledInsertedAtoms role n M l u i).Coprime
      (scheduledInsertedAtoms role n M l u j))) :
    M.Coprime ((∏ h, l h) * ∏ y, u y) := by
  have hL : M.Coprime (∏ h, l h) := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro h
    have hc := hpair (show scheduledPartitionEquiv role n (.inl ⟨p, hp⟩) ≠
        scheduledPartitionEquiv role n (.inr (.inl h)) from
      by
        intro he
        have hh := (scheduledPartitionEquiv role n).injective he
        cases hh)
    change (scheduledInsertedAtoms role n M l u (scheduledPartitionEquiv role n (.inl ⟨p, hp⟩))).Coprime
      (scheduledInsertedAtoms role n M l u ⟨h.val, h.property.1⟩) at hc
    rwa [scheduledInsertedAtoms_pivot, scheduledInsertedAtoms_H] at hc
  have hU : M.Coprime (∏ y, u y) := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro y
    have hc := hpair (show scheduledPartitionEquiv role n (.inl ⟨p, hp⟩) ≠
        scheduledPartitionEquiv role n (.inr (.inr y)) from
      by
        intro he
        have hh := (scheduledPartitionEquiv role n).injective he
        cases hh)
    change (scheduledInsertedAtoms role n M l u (scheduledPartitionEquiv role n (.inl ⟨p, hp⟩))).Coprime
      (scheduledInsertedAtoms role n M l u ⟨y.val, y.property.1⟩) at hc
    rwa [scheduledInsertedAtoms_pivot, scheduledInsertedAtoms_Y] at hc
  exact hL.mul_right hU

theorem constituentCurrentWeight_pivot_coprime {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (p : I) (hp : role p = .pivot n)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (hw : constituentCurrentWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0) :
    M.Coprime ((∏ h, (a.1 h : ℕ)) * ∏ y, (u y : ℕ)) := by
  have hf := (mul_ne_zero_iff.mp hw).2
  have hs := (fullAtomTransferWeight_top_support role childBound pivotBound ranges leaf n _ (hist a.2) hf).1
  have hc := insertedAtoms_pivot_coprime role n p hp M
    (fun h => ∏ k, (a.1 (constituentH role size n h k) : ℕ))
    (fun y => ∏ k, (u (constituentY role size n y k) : ℕ)) hs
  rwa [constituentH_product role size n (fun h => (a.1 h : ℕ)),
    constituentY_product role size n (fun y => (u y : ℕ))] at hc

theorem constituentCurrentWeight_pivot_frequency_unit {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (p : I) (hp : role p = .pivot n)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (hw : constituentCurrentWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0) :
    M.Coprime (frequencyRoot n (hist a.2)).natAbs := by
  have hf := (mul_ne_zero_iff.mp hw).2
  have hs := (fullAtomTransferWeight_top_support role childBound pivotBound ranges leaf n _ (hist a.2) hf).2
  have hc := hs (scheduledPartitionEquiv role n (.inl ⟨p, hp⟩))
  rwa [scheduledInsertedAtoms_pivot] at hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentTransferWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


noncomputable def constituentTransferWeight {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) : ℂ :=
  if Pairwise (fun i j =>
      (Sum.elim (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) j)) then
    constituentCurrentWeight role size n P Q childBound pivotBound ranges leaf hist u M a
  else 0


theorem constituentTransferWeight_support {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (p : I) (hp : role p = .pivot n)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (hw : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0) :
    Pairwise (fun i j =>
      (Sum.elim (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) j)) ∧
      M.Coprime ((∏ h, (a.1 h : ℕ)) * ∏ y, (u y : ℕ)) ∧
      M.Coprime (frequencyRoot n (hist a.2)).natAbs := by
  unfold constituentTransferWeight at hw
  split_ifs at hw with hg
  · exact ⟨hg,
      constituentCurrentWeight_pivot_coprime role size n p hp P Q childBound pivotBound ranges leaf hist u M a hw,
      constituentCurrentWeight_pivot_frequency_unit role size n p hp P Q childBound pivotBound ranges leaf hist u M a hw⟩
  · exact False.elim (hw rfl)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCopiedWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

noncomputable def copiedConstituentAtomValues {I : Type*}
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (P : Finset ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) :
    CopyScheduleAtoms role (n + 1) → ℕ :=
  scheduledCopiedAssignment role n
    (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))
    (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
    (fun h => ∏ k, (r (constituentH role size n h k) : ℕ))


theorem constituentTransferWeight_product {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (s : ℤ) (t t' : FrequencyTree ℤ n) (M : ℕ)
    (hP : ValidTransferNode (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩
      s (frequencyRoot n t) (frequencyRoot n t') M)
    (hroot : fullAtomRootGuard role ranges n (copiedConstituentAtomValues role size n P u l r) M s)
    (hL : Pairwise (fun i j =>
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) j)))
    (hR : Pairwise (fun i j =>
      (Sum.elim (fun h => (r h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (r h : ℕ)) (fun y => (u y : ℕ)) j))) :
    constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) *
      conj (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t')) =
    (((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
       (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (r h)) : ℝ) : ℂ) *
      fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
        (copiedConstituentAtomValues role size n P u l r) (s, t, t') := by
  unfold constituentTransferWeight
  simp only [hL, hR, ite_true]
  unfold constituentCurrentWeight
  change _ = _ * fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
    (scheduledCopiedAssignment role n
      (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))
      (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
      (fun h => ∏ k, (r (constituentH role size n h k) : ℕ))) (s, t, t')
  unfold copiedConstituentAtomValues at hroot
  rw [fullAtomTransferWeight_copied role childBound pivotBound ranges leaf n _ _ _ s t t' M hP,
    ite_eq_left hroot]
  simp only [id_eq, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCopiedSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem copiedConstituentAtomValues_left {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (P : Finset ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) :
    scheduleAtomLeft role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ =
      ∏ h, (l h : ℕ) := by
  unfold copiedConstituentAtomValues
  rw [scheduleAtomLeft_copied, constituentH_product role size n (fun h => (l h : ℕ))]

theorem copiedConstituentAtomValues_right {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (P : Finset ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) :
    scheduleAtomRight role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ =
      ∏ h, (r h : ℕ) := by
  unfold copiedConstituentAtomValues
  rw [scheduleAtomRight_copied, constituentH_product role size n (fun h => (r h : ℕ))]


theorem constituentTransferWeight_copied_support {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (p : I) (hp : role p = .pivot n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (s : ℤ) (t t' : FrequencyTree ℤ n) (M K V : ℕ)
    (hl : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) ≠ 0)
    (hr : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t') ≠ 0)
    (hs : s ≠ 0) (hMpos : 0 < M) (hMbound : M ≤ pivotBound n)
    (hrel : frequencyRoot n t * (∏ h, (r h : ℕ)) -
      frequencyRoot n t' * (∏ h, (l h : ℕ)) = s * M)
    (ht : (frequencyRoot n t).natAbs ≤ childBound n)
    (ht' : (frequencyRoot n t').natAbs ≤ childBound n)
    (hlK : (∏ h, (l h : ℕ)) ≤ K) (hrK : (∏ h, (r h : ℕ)) ≤ K)
    (hscale : 2 * childBound n * K ≤ V * M)
    (hlarge : ∀ q ∈ P, V < q)
    (hgap : 2 * pivotBound n * childBound n < ∏ h, (r h : ℕ))
    (hrange : ∀ a ∈ ranges (n + 1), a.Holds (copiedConstituentAtomValues role size n P u l r)) :
    ValidTransferNode (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩
      s (frequencyRoot n t) (frequencyRoot n t') M ∧
    fullAtomRootGuard role ranges n (copiedConstituentAtomValues role size n P u l r) M s ∧
    Pairwise (fun i j =>
      ((scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r i : P) : ℕ).Coprime
        ((scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r j : P) : ℕ)) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
  let : ∀ h, Fact (r h : ℕ).Prime := fun h => ⟨hP _ (r h).property⟩
  let : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  obtain ⟨hL, hML, _⟩ := constituentTransferWeight_support role size n p hp P Q
    childBound pivotBound ranges leaf id u M (l, t) hl
  obtain ⟨hR, hMR, hMw⟩ := constituentTransferWeight_support role size n p hp P Q
    childBound pivotBound ranges leaf id u M (r, t') hr
  obtain ⟨_, hpair, hM, hfreq⟩ := scheduledCopiedAssignment_support ρ n
    (fun h => (l h : ℕ)) (fun h => (r h : ℕ)) (fun y => (u y : ℕ))
    M (childBound n) K V (frequencyRoot n t) (frequencyRoot n t') s hMpos hs hrel
    ht ht' hlK hrK hscale hL hR hML hMR
    (fun h => hlarge _ (l h).property) (fun h => hlarge _ (r h).property)
    (fun y => hlarge _ (u y).property)
  have hRU : (∏ h, (r h : ℕ)).Coprime s.natAbs := by
    apply Nat.coprime_fintype_prod_left_iff.mpr
    intro h
    simpa only [scheduledCopiedAssignment_right] using
      hfreq (scheduledOutputVertex ρ n (.inl (false, h)))
  have hleft := copiedConstituentAtomValues_left role size n P u l r
  have hright := copiedConstituentAtomValues_right role size n P u l r
  have hnode : ValidTransferNode (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩
      s (frequencyRoot n t) (frequencyRoot n t') M := by
    refine ⟨hs, ?_, ?_, hMpos, hMbound, ht, ht', ?_, hMw⟩
    · change IsCoprime s (scheduleAtomRight role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ : ℤ)
      rw [hright]
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      change Nat.gcd s.natAbs (∏ h, (r h : ℕ)) = 1
      exact hRU.symm
    · change frequencyRoot n t * (scheduleAtomRight role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ : ℤ) -
        frequencyRoot n t' * (scheduleAtomLeft role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ : ℤ) = s * M
      rwa [hleft, hright]
    · change 2 * pivotBound n * childBound n < scheduleAtomRight role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩
      rwa [hright]
  have hwords := constituent_copied_assignment role size n
    (fun y => (u y : ℕ)) (fun h => (l h : ℕ)) (fun h => (r h : ℕ))
  have hguard := constituent_fullAtomRootGuard role size ranges n
    (scheduledCopiedAssignment ρ n (fun y => (u y : ℕ)) (fun h => (l h : ℕ)) (fun h => (r h : ℕ)))
    M s hpair hM hfreq (by rw [hwords]; exact hrange)
  have hmap := scheduledCopiedAssignment_map ρ n (fun q : P => (q : ℕ)) u l r
  refine ⟨hnode, ?_, ?_⟩
  · rwa [hwords] at hguard
  · change Pairwise (fun i j =>
      ((fun i => ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ)) i).Coprime
        ((fun i => ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ)) j))
    rw [hmap]
    exact hpair

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentGuardedProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

theorem constituentTransferWeight_product_guarded {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (p : I) (hp : role p = .pivot n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (s : ℤ) (t t' : FrequencyTree ℤ n) (M K V : ℕ)
    (hs : s ≠ 0) (hMpos : 0 < M) (hMbound : M ≤ pivotBound n)
    (hrel : frequencyRoot n t * (∏ h, (r h : ℕ)) -
      frequencyRoot n t' * (∏ h, (l h : ℕ)) = s * M)
    (hcutL : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) ≠ 0 →
      (frequencyRoot n t).natAbs ≤ childBound n ∧ (∏ h, (l h : ℕ)) ≤ K)
    (hcutR : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t') ≠ 0 →
      (frequencyRoot n t').natAbs ≤ childBound n ∧ (∏ h, (r h : ℕ)) ≤ K)
    (hscale : 2 * childBound n * K ≤ V * M)
    (hlarge : ∀ q ∈ P, V < q)
    (hgap : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t') ≠ 0 →
      2 * pivotBound n * childBound n < ∏ h, (r h : ℕ))
    (hrange : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t') ≠ 0 →
      ∀ a ∈ ranges (n + 1), a.Holds (copiedConstituentAtomValues role size n P u l r)) :
    constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) *
      conj (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t')) =
    (((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
       (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (r h)) : ℝ) : ℂ) *
      (if Pairwise (fun i j =>
        ((scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r i : P) : ℕ).Coprime
          ((scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r j : P) : ℕ)) then
        fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
          (copiedConstituentAtomValues role size n P u l r) (s, t, t') else 0) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  have hbranches (hq : Pairwise (fun i j =>
      ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ).Coprime
        ((scheduledCopiedAssignment ρ n u l r j : P) : ℕ))) :
      Pairwise (fun i j => (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) j)) ∧
      Pairwise (fun i j => (Sum.elim (fun h => (r h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (r h : ℕ)) (fun y => (u y : ℕ)) j)) := by
    have hm := scheduledCopiedAssignment_map ρ n (fun q : P => (q : ℕ)) u l r
    change Pairwise (fun i j =>
      ((fun i => ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ)) i).Coprime
        ((fun i => ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ)) j)) at hq
    rw [hm] at hq
    exact ⟨scheduledCopiedAssignment_pairwise_branch ρ n _ _ _ hq true,
      scheduledCopiedAssignment_pairwise_branch ρ n _ _ _ hq false⟩
  by_cases hprod : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) *
      conj (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t')) = 0
  · by_cases hq : Pairwise (fun i j =>
        ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ).Coprime
          ((scheduledCopiedAssignment ρ n u l r j : P) : ℕ))
    · rw [ite_eq_left hq]
      by_cases hw : fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
          (copiedConstituentAtomValues role size n P u l r) (s, t, t') = 0
      · rw [hw, mul_zero, hprod]
      · have hrel' : frequencyRoot n t *
            (scheduleAtomRight role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ : ℤ) -
            frequencyRoot n t' *
            (scheduleAtomLeft role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ : ℤ) = s * M := by
          rwa [copiedConstituentAtomValues_right, copiedConstituentAtomValues_left]
        obtain ⟨hn, hg⟩ := fullAtomTransferWeight_forced_node role childBound pivotBound ranges leaf
          n (copiedConstituentAtomValues role size n P u l r) s t t' M hs hrel' hw
        obtain ⟨hL, hR⟩ := hbranches hq
        exact constituentTransferWeight_product role size n P Q childBound pivotBound ranges leaf
          u l r s t t' M hn hg hL hR
    · rw [ite_eq_right hq, mul_zero, hprod]
  · obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hprod
    have hr' : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t') ≠ 0 := by
      intro hz
      exact hr (by rw [hz, map_zero])
    obtain ⟨hn, hg, hq⟩ := constituentTransferWeight_copied_support role size n p hp P hP Q
      childBound pivotBound ranges leaf u l r s t t' M K V hl hr' hs hMpos hMbound hrel
      (hcutL hl).1 (hcutR hr').1 (hcutL hl).2 (hcutR hr').2 hscale hlarge
      (hgap hl hr') (hrange hl hr')
    rw [ite_eq_left hq]
    obtain ⟨hL, hR⟩ := hbranches hq
    exact constituentTransferWeight_product role size n P Q childBound pivotBound ranges leaf
      u l r s t t' M hn hg hL hR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SpectatorBulkComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def SpectatorDiagram.bulkValue {p n m : ℕ} [Fact p.Prime]
    (d : SpectatorDiagram p n) (g : ZMod p → ℂ)
    (x : TreeLeafIndex n × Fin m → (ZMod p)ˣ) : ℂ :=
  indexedRationalAmplitude g d.D d.tree d.XL d.XR d.conjugations (bulkBlockProduct x)

theorem spectator_bulk_comparison {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (n m : ℕ) (hm : 0 < m)
    (e : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
    (hgood : 4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
      3 * Fintype.card (TreeLeafIndex (n + 2)))
    (g : ZMod p → ℂ) (hg : g 0 = 0) (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hflat : MixedFourierBound g ε)
    (d₁ d₂ : SpectatorDiagram p (n + 2)) (cL cR : TreeLeafIndex n → Bool)
    (hconj : ∀ q, quartetBlockEquiv Bool n d₁.conjugations q =
      ((cL q, !(cL q)), (cR q, !(cR q)))) :
    ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ) : ℂ)⁻¹ *
      (∑ x : TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ,
        d₁.bulkValue g x * conj (d₂.bulkValue g (x ∘ e.symm)))‖ ^ 2 ≤
      quartetTreeConstant n * (ε ^ 2 + Real.sqrt (3 / (p : ℝ))) := by
  have h := (arrangement_tree_bulk_comparison hp g hg henergy ε hε hflat n m hm e hgood
    d₁.D d₂.D d₁.tree d₂.tree d₁.XL d₁.XR d₂.XL d₂.XR d₁.conjugations d₂.conjugations
    cL cR hconj).trans (quartetTree_error_le hp n ε hε hε1)
  simpa only [bulkPairCorrelation, SpectatorDiagram.bulkValue, finite_univ_canonical,
    Fintype.card_eq_nat_card] using h

theorem exists_uniform_spectator_bulk_bound (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ (m : ℕ), 0 < m →
      ∀ e : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m),
      4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      ∀ g : ZMod p → ℂ, g 0 = 0 → (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ) →
      MixedFourierBound g ε →
      ∀ (d₁ d₂ : SpectatorDiagram p (n + 2)) (cL cR : TreeLeafIndex n → Bool),
      (∀ q, quartetBlockEquiv Bool n d₁.conjugations q = ((cL q, !(cL q)), (cR q, !(cR q)))) →
      ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ) : ℂ)⁻¹ *
        (∑ x : TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ,
          d₁.bulkValue g x * conj (d₂.bulkValue g (x ∘ e.symm)))‖ ≤ δ := by
  obtain ⟨ε, hε, hε1, N, hN, hnum⟩ :=
    exists_quartet_small_parameters (quartetTreeConstant n) δ (quartetTreeConstant_pos n) hδ
  refine ⟨ε, hε, N, hN, ?_⟩
  intro p hpFact hp m hm e hgood g hg henergy hflat d₁ d₂ cL cR hconj
  have h := (spectator_bulk_comparison (hN.trans hp) n m hm e hgood g hg henergy
    ε hε.le hε1 hflat d₁ d₂ cL cR hconj).trans (hnum p hp)
  exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mp h

theorem product_uniform_mean_complex {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Fintype (A i)] (F : ∀ i, A i → ℂ) :
    (Fintype.card (∀ i, A i) : ℂ)⁻¹ * (∑ x : ∀ i, A i, ∏ i, F i (x i)) =
      ∏ i, (Fintype.card (A i) : ℂ)⁻¹ * ∑ a, F i a := by
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

theorem spectator_bulk_product_bound {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (n m : ℕ)
    (e : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
    (g : ∀ i, ZMod (p i) → ℂ) (d₁ d₂ : ∀ i, SpectatorDiagram (p i) (n + 2))
    (δ : ℝ) (_hδ : 0 ≤ δ)
    (hlocal : ∀ i,
      ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod (p i))ˣ) : ℂ)⁻¹ *
        (∑ x : TreeLeafIndex (n + 2) × Fin m → (ZMod (p i))ˣ,
          (d₁ i).bulkValue (g i) x * conj ((d₂ i).bulkValue (g i) (x ∘ e.symm)))‖ ≤ δ) :
    ‖(Fintype.card (∀ i, TreeLeafIndex (n + 2) × Fin m → (ZMod (p i))ˣ) : ℂ)⁻¹ *
      (∑ x : ∀ i, TreeLeafIndex (n + 2) × Fin m → (ZMod (p i))ˣ,
        ∏ i, (d₁ i).bulkValue (g i) (x i) * conj ((d₂ i).bulkValue (g i) (x i ∘ e.symm)))‖ ≤
      δ ^ Fintype.card I := by
  have he := product_uniform_mean_complex (fun (i : I)
    (x : TreeLeafIndex (n + 2) × Fin m → (ZMod (p i))ˣ) =>
      (d₁ i).bulkValue (g i) x * conj ((d₂ i).bulkValue (g i) (x ∘ e.symm)))
  rw [he, norm_prod]
  calc
    _ ≤ ∏ _i : I, δ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hlocal i)
    _ = _ := by simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/NormalizedSpectatorComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem normalizedResidueTransform_mixed_le {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hlo : (1 / 3 : ℝ) ≤ residueDensity S)
    (hhi : residueDensity S ≤ 2 / 3) (β ε : ℝ)
    (hprincipal : 3 / Real.sqrt (p : ℝ) ≤ ε) (hβ : 2 * β ≤ ε)
    (hbias : ∀ (χ : MulChar (ZMod p) ℂ), χ ≠ 1 → ∀ a : ZMod p,
      ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x)‖ ≤ β) :
    MixedFourierBound (normalizedResidueTransform S) ε := by
  have h := normalizedResidueTransform_mixedBound S hlo hhi β hbias
  intro χ a
  exact (h χ a).trans (max_le hprincipal hβ)

theorem normalized_spectator_bulk_comparison {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (n m : ℕ) (hm : 0 < m)
    (e : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
    (hgood : 4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
      3 * Fintype.card (TreeLeafIndex (n + 2)))
    (S : Finset (ZMod p)) (hlo : (1 / 3 : ℝ) ≤ residueDensity S)
    (hhi : residueDensity S ≤ 2 / 3) (hS : S.Nonempty) (hSp : S.card < p)
    (β ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hprincipal : 3 / Real.sqrt (p : ℝ) ≤ ε) (hβ : 2 * β ≤ ε)
    (hbias : ∀ (χ : MulChar (ZMod p) ℂ), χ ≠ 1 → ∀ a : ZMod p,
      ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x)‖ ≤ β)
    (d₁ d₂ : SpectatorDiagram p (n + 2)) (cL cR : TreeLeafIndex n → Bool)
    (hconj : ∀ q, quartetBlockEquiv Bool n d₁.conjugations q =
      ((cL q, !(cL q)), (cR q, !(cR q)))) :
    ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ) : ℂ)⁻¹ *
      (∑ x : TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ,
        d₁.bulkValue (normalizedResidueTransform S) x *
          conj (d₂.bulkValue (normalizedResidueTransform S) (x ∘ e.symm)))‖ ^ 2 ≤
      quartetTreeConstant n * (ε ^ 2 + Real.sqrt (3 / (p : ℝ))) := by
  exact spectator_bulk_comparison hp n m hm e hgood (normalizedResidueTransform S)
    (normalizedResidueTransform_zero S) (normalizedResidueTransform_energy S hS hSp).le
    ε hε hε1 (normalizedResidueTransform_mixed_le S hlo hhi β ε hprincipal hβ hbias)
    d₁ d₂ cL cR hconj

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentNextSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem fullAtomTransferWeight_copied_validPivot {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (s : ℤ) (t t' : FrequencyTree ℤ n) (T : Finset ℕ)
    (hT : ∀ M, 0 < M → M ≤ pivotBound n →
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) t ≠ 0 → M ∈ T)
    (hw : fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
      (copiedConstituentAtomValues role size n P u l r) (s, t, t') ≠ 0) :
    validTransferredPivot T
      (frequencyRoot n t * (∏ h, (r h : ℕ)) - frequencyRoot n t' * (∏ h, (l h : ℕ))) s := by
  obtain ⟨hg, M, hM, _, _⟩ := fullAtomTransferWeight_support role childBound pivotBound ranges leaf
    (n + 1) (copiedConstituentAtomValues role size n P u l r) (s, t, t') hw
  have hroot := ((fullAtomWeightGuard_node role childBound pivotBound ranges n
    (copiedConstituentAtomValues role size n P u l r) (s, t, t') M hM).mp hg).1
  have hchild := hw
  unfold copiedConstituentAtomValues at hchild hroot
  rw [fullAtomTransferWeight_copied role childBound pivotBound ranges leaf n _ _ _ s t t' M hM,
    ite_eq_left hroot] at hchild
  apply validTransferredPivot_of_eq T _ s hM.root_ne_zero M hM.pivot_pos
    (hT M hM.pivot_pos hM.pivot_bound (mul_ne_zero_iff.mp hchild).1)
  have hr := hM.relation
  change frequencyRoot n t *
      (scheduleAtomRight role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ : ℤ) -
      frequencyRoot n t' *
      (scheduleAtomLeft role ⟨n + 1, copiedConstituentAtomValues role size n P u l r⟩ : ℤ) = s * M at hr
  rwa [copiedConstituentAtomValues_left, copiedConstituentAtomValues_right] at hr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentReconstructedProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

theorem constituentTransferWeight_reconstructed_product {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (p : I) (hp : role p = .pivot n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (s : ℤ) (t t' : FrequencyTree ℤ n) (K V : ℕ) (T : Finset ℕ)
    (hTpos : ∀ M ∈ T, 0 < M) (hTbound : ∀ M ∈ T, M ≤ pivotBound n)
    (hTfull : ∀ M, 0 < M → M ≤ pivotBound n →
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) t ≠ 0 → M ∈ T)
    (hcutL : ∀ M ∈ T,
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) ≠ 0 →
      (frequencyRoot n t).natAbs ≤ childBound n ∧ (∏ h, (l h : ℕ)) ≤ K)
    (hcutR : ∀ M ∈ T,
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t') ≠ 0 →
      (frequencyRoot n t').natAbs ≤ childBound n ∧ (∏ h, (r h : ℕ)) ≤ K)
    (hscale : ∀ M ∈ T, 2 * childBound n * K ≤ V * M)
    (hlarge : ∀ q ∈ P, V < q)
    (hgap : ∀ M ∈ T,
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t') ≠ 0 →
      2 * pivotBound n * childBound n < ∏ h, (r h : ℕ))
    (hrange : ∀ M ∈ T,
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t') ≠ 0 →
      ∀ a ∈ ranges (n + 1), a.Holds (copiedConstituentAtomValues role size n P u l r)) :
    let N := frequencyRoot n t * (∏ h, (r h : ℕ)) - frequencyRoot n t' * (∏ h, (l h : ℕ))
    let M := reconstructedPivot N s
    (if validTransferredPivot T N s then
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, t) *
        conj (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, t'))
      else 0) =
    (((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
       (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (r h)) : ℝ) : ℂ) *
      (if Pairwise (fun i j =>
        ((scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r i : P) : ℕ).Coprime
          ((scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1) n u l r j : P) : ℕ)) then
        fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
          (copiedConstituentAtomValues role size n P u l r) (s, t, t') else 0) := by
  dsimp only
  by_cases hvalid : validTransferredPivot T
      (frequencyRoot n t * (∏ h, (r h : ℕ)) - frequencyRoot n t' * (∏ h, (l h : ℕ))) s
  · rw [ite_eq_left hvalid]
    exact constituentTransferWeight_product_guarded role size n p hp P hP Q
      childBound pivotBound ranges leaf u l r s t t' _ K V hvalid.1
      (hTpos _ hvalid.2.2.2) (hTbound _ hvalid.2.2.2)
      (validTransferredPivot_equation T _ s hvalid)
      (hcutL _ hvalid.2.2.2) (hcutR _ hvalid.2.2.2)
      (hscale _ hvalid.2.2.2) hlarge (hgap _ hvalid.2.2.2) (hrange _ hvalid.2.2.2)
  · rw [ite_eq_right hvalid]
    have hz : fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
        (copiedConstituentAtomValues role size n P u l r) (s, t, t') = 0 := by
      by_contra hn
      exact hvalid (fullAtomTransferWeight_copied_validPivot role size n P childBound pivotBound ranges leaf
        u l r s t t' T hTfull hn)
    simp only [hz, ite_self, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentScheduledNext.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical ComplexConjugate

theorem constituentScheduledNextAmplitude_eq {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (p : I) (hp : role p = .pivot n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (center : ∀ p : ℕ, ZMod p) (K V : ℕ) (T : Finset ℕ)
    (hTpos : ∀ M ∈ T, 0 < M) (hTbound : ∀ M ∈ T, M ≤ pivotBound n)
    (hTfull : ∀ (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) d M, 0 < M → M ≤ pivotBound n →
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d) ≠ 0 → M ∈ T)
    (hcut : ∀ M ∈ T, ∀ a,
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      (frequencyRoot n (hist a.2)).natAbs ≤ childBound n ∧ (∏ h, (a.1 h : ℕ)) ≤ K)
    (hscale : ∀ M ∈ T, 2 * childBound n * K ≤ V * M)
    (hlarge : ∀ q ∈ P, V < q)
    (hgap : ∀ M ∈ T, ∀ a a',
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a' ≠ 0 →
      2 * pivotBound n * childBound n < ∏ h, (a'.1 h : ℕ))
    (hrange : ∀ M ∈ T, ∀ a a',
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a' ≠ 0 →
      ∀ b ∈ ranges (n + 1), b.Holds (copiedConstituentAtomValues role size n P u a.1 a'.1)) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    letI : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
      fun a h => ⟨hP _ (a.1 h).property⟩
    letI : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
    scheduledNextAmplitude ρ χ initialCompleteGraph pivot (initialRegularUnary χ κ)
      n (fun a => hist a.2) (fun a h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) center
      (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u) T V =
    ∑ s ∈ transferFrequencyRange V, ∑ l, ∑ d, ∑ r, ∑ d',
      (((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
        (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (r h)) : ℝ) : ℂ) *
      fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
        (copiedConstituentAtomValues role size n P u l r) (s, hist d, hist d') *
      (if Pairwise (fun i j =>
        ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ).Coprime
          ((scheduledCopiedAssignment ρ n u l r j : P) : ℕ)) then
        scheduledSamplePhase ρ χ κ pivot (n + 1) (s, hist d, hist d') P hP
          (scheduledCopiedAssignment ρ n u l r) center else 0) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
    fun a h => ⟨hP _ (a.1 h).property⟩
  let : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  unfold scheduledNextAmplitude
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro d' _
  have hc := constituentTransferWeight_reconstructed_product role size n p hp P hP Q
    childBound pivotBound ranges leaf u l r s (hist d) (hist d') K V T hTpos hTbound
    (hTfull l d) (fun M hM => hcut M hM (l, d)) (fun M hM => hcut M hM (r, d'))
    hscale hlarge (fun M hM => hgap M hM (l, d) (r, d'))
    (fun M hM => hrange M hM (l, d) (r, d'))
  have hphase := scheduledSamplePhase_copied ρ χ κ pivot n (s, hist d, hist d') P hP u l r center
  calc
    _ = (if validTransferredPivot T
          (frequencyRoot n (hist d) * (∏ h, (r h : ℕ)) -
           frequencyRoot n (hist d') * (∏ h, (l h : ℕ))) s then
          constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u
            (reconstructedPivot (frequencyRoot n (hist d) * (∏ h, (r h : ℕ)) -
              frequencyRoot n (hist d') * (∏ h, (l h : ℕ))) s) (l, d) *
          conj (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u
            (reconstructedPivot (frequencyRoot n (hist d) * (∏ h, (r h : ℕ)) -
              frequencyRoot n (hist d') * (∏ h, (l h : ℕ))) s) (r, d')) else 0) *
        scheduledSamplePhase ρ χ κ pivot (n + 1) (s, hist d, hist d') P hP
          (scheduledCopiedAssignment ρ n u l r) center := by
      split_ifs
      · rw [hphase]
      · simp only [zero_mul]
    _ = _ := by
      have hwl (M) : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M (l, d) =
          constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (l, hist d) := rfl
      have hwr (M) : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M (r, d') =
          constituentTransferWeight role size n P Q childBound pivotBound ranges leaf id u M (r, hist d') := rfl
      simp_rw [hwl, hwr]
      rw [hc]
      split_ifs <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentPrimeGuardedAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def constituentPrimeGuardedAmplitude {I D : Type*} [Fintype I] [Fintype D]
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
      (hist d) * (if Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ)) then
        scheduledSamplePhase (fun i : Σ a, Fin (size a) => role i.1)
          χ κ pivot n (hist d) P hP q center else 0)


theorem constituentPrimeGuardedAmplitude_eq_current {I D : Type*} [Fintype I] [Fintype D]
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
    constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist center =
      primeGuardedCurrentAmplitude ρ χ κ pivot n (size p) (pivotConstituentEquiv role size n p hp hu)
        (fun a => hist a.2) P hP (fun k => Q ⟨p, k⟩)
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
    (fun q d => if Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ)) then
      scheduledSamplePhase ρ χ κ pivot n (hist d) P hP q center else 0)
  change constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q
    childBound pivotBound ranges leaf hist center = _ at hF
  refine hF.trans ?_
  simp only [scheduledRolePrior, enumeratedPartitionEquiv_pivot,
    enumeratedPartitionEquiv_rest, copyScheduleOrigin_positive, Sum.elim_inl, Sum.elim_inr]
  unfold primeGuardedCurrentAmplitude constituentCurrentWeight productPrior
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
  have hsum (j : Fin (size p) ⊕ (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n ⊕
      CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n)) :
      ((Sum.elim x (Sum.elim l u) j : P) : ℕ) =
        Sum.elim (fun k => (x k : ℕ)) (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ))) j := by
    rcases j with k | h | y <;> rfl
  have hg : (Pairwise (fun i j =>
      ((scheduledPartitionAssignment (fun i : Σ a, Fin (size a) => role i.1)
        n (size p) (pivotConstituentEquiv role size n p hp hu) u x l i : P) : ℕ).Coprime
      ((scheduledPartitionAssignment (fun i : Σ a, Fin (size a) => role i.1)
        n (size p) (pivotConstituentEquiv role size n p hp hu) u x l j : P) : ℕ))) ↔
      Pairwise (fun i j =>
        (Sum.elim (fun k => (x k : ℕ)) (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ))) i).Coprime
        (Sum.elim (fun k => (x k : ℕ)) (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ))) j)) := by
    have hh := scheduledPartitionAssignment_pairwise_iff (fun i : Σ a, Fin (size a) => role i.1)
      n (size p) (pivotConstituentEquiv role size n p hp hu) (fun q : P => (q : ℕ)) u x l
    simpa only [hsum] using hh
  rw [scheduledSamplePhase_partition]
  have hq (k) : Q (pivotConstituentEquiv role size n p hp hu k).val = Q ⟨p, k⟩ := rfl
  simp_rw [hq]
  split_ifs with hA hB hB
  · ring
  · exact False.elim (hB (hg.mp hA))
  · exact False.elim (hA (hg.mpr hB))
  · ring


theorem constituentPrimeGuardedAmplitude_eq_transfer {I D : Type*} [Fintype I] [Fintype D]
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
    constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist center =
      scheduledCurrentAmplitude ρ χ κ pivot n (size p) (pivotConstituentEquiv role size n p hp hu)
        (fun a => hist a.2) P hP (fun k => Q ⟨p, k⟩) (Finset.univ.filter Function.Injective)
        (fun a h => (a.1 h : ℕ)) (fun u y => (u y : ℕ)) center
        (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist)
        (fun u => ∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
    fun a h => ⟨hP _ (a.1 h).property⟩
  let : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
    fun u y => ⟨hP _ (u y).property⟩
  have he := constituentPrimeGuardedAmplitude_eq_current role size χ κ pivot n p hp hu
    P hP Q childBound pivotBound ranges leaf hist center
  refine he.trans ?_
  apply primeGuardedCurrentAmplitude_eq_restricted
  intro u x a hw
  exact constituentCurrentWeight_pivot_coprime role size n p hp P Q childBound pivotBound ranges
    leaf hist u (∏ i, (x i : ℕ)) a hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentGuardedCopiedAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


private theorem copied_prior_fubini_weighted {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n : ℕ) (μ : I → A → ℝ)
    (F : ({i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i} → A) → ℂ) :
    (∑ a, ((∏ i, scheduledRolePrior role μ (n + 1) i (a i) : ℝ) : ℂ) * F a) =
      ∑ u : CopyScheduleY role n → A,
        ((∏ y, μ (copyScheduleOrigin n y.val) (u y) : ℝ) : ℂ) *
        ∑ l : CopyScheduleH role n → A,
          ((∏ h, μ (copyScheduleOrigin n h.val) (l h) : ℝ) : ℂ) *
          ∑ r : CopyScheduleH role n → A,
            ((∏ h, μ (copyScheduleOrigin n h.val) (r h) : ℝ) : ℂ) *
            F (scheduledCopiedAssignment role n u l r) := by
  rw [copied_prior_fubini role n (scheduledRolePrior role μ (n + 1)) F]
  simp only [scheduledRolePrior_copied]

private theorem copied_weighted_sum_congr {Y H : Type*} [Fintype Y] [Fintype H]
    (wY : Y → ℂ) (wH : H → ℂ) (G G' : Y → H → H → ℂ)
    (hG : ∀ u l r, G u l r = G' u l r) :
    (∑ u, wY u * ∑ l, wH l * ∑ r, wH r * G u l r) =
      ∑ u, wY u * ∑ l, wH l * ∑ r, wH r * G' u l r := by
  refine Finset.sum_congr rfl fun u _ => ?_
  refine congrArg (fun value : ℂ => wY u * value) ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  refine congrArg (fun value : ℂ => wH l * value) ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg (fun value : ℂ => wH r * value) (hG u l r)

private theorem constituent_copied_assignment_sum {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (P : Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ (n + 1))
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (l r : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (φ : D → ℂ) :
    (∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
      (fun v => ((scheduleConstituentWord role size (n + 1) v).map
        (fun i => ((scheduledCopiedAssignment (fun i : Σ a, Fin (size a) => role i.1)
          n u l r i : P) : ℕ))).prod) (hist d) * φ d) =
    ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
      (scheduledCopiedAssignment role n
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))
        (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
        (fun h => ∏ k, (r (constituentH role size n h k) : ℕ))) (hist d) * φ d := by
  have hmap := scheduledCopiedAssignment_map (fun i : Σ a, Fin (size a) => role i.1) n
    (fun q : P => (q : ℕ)) u l r
  have hg := constituent_copied_assignment role size n
    (fun y => (u y : ℕ)) (fun h => (l h : ℕ)) (fun h => (r h : ℕ))
  have hg' : (fun v => ((scheduleConstituentWord role size (n + 1) v).map
      (fun i => ((scheduledCopiedAssignment (A := P) (fun i : Σ a, Fin (size a) => role i.1)
        n u l r i : P) : ℕ))).prod) =
      scheduledCopiedAssignment role n
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))
        (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
        (fun h => ∏ k, (r (constituentH role size n h k) : ℕ)) := by
    rw [hmap]
    exact hg
  refine Finset.sum_congr rfl fun d _ => ?_
  exact congrArg (fun C : CopyScheduleAtoms role (n + 1) → ℕ =>
    fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1) C (hist d) * φ d) hg'

set_option maxHeartbeats 1800000 in
theorem constituentPrimeGuardedAmplitude_copied {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ (n + 1))
    (center : ∀ p : ℕ, ZMod p) :
    constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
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
            (if Pairwise (fun i j =>
                ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ).Coprime
                  ((scheduledCopiedAssignment ρ n u l r j : P) : ℕ)) then
              scheduledSamplePhase ρ χ κ pivot (n + 1) (hist d) P hP
                (scheduledCopiedAssignment ρ n u l r) center else 0) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let F : ({i : CopyScheduleVertex (Σ a, Fin (size a)) (n + 1) //
      CopyScheduleSurvives ρ (n + 1) i} → P) → ℂ := fun q =>
    ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
      (fun v => ((scheduleConstituentWord role size (n + 1) v).map (fun i => (q i : ℕ))).prod)
      (hist d) * (if Pairwise (fun i j => (q i : ℕ).Coprime (q j : ℕ)) then
        scheduledSamplePhase ρ χ κ pivot (n + 1) (hist d) P hP q center else 0)
  let wY : (CopyScheduleY ρ n → P) → ℂ := fun x =>
    ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (x y) : ℝ) : ℂ)
  let wH : (CopyScheduleH ρ n → P) → ℂ := fun x =>
    ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (x h) : ℝ) : ℂ)
  let G : (CopyScheduleY ρ n → P) → (CopyScheduleH ρ n → P) → (CopyScheduleH ρ n → P) → ℂ :=
    fun u l r => F (scheduledCopiedAssignment ρ n u l r)
  let φ : (CopyScheduleY ρ n → P) → (CopyScheduleH ρ n → P) → (CopyScheduleH ρ n → P) →
      D → ℂ := fun u l r d => (if Pairwise (fun i j =>
        ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ).Coprime
          ((scheduledCopiedAssignment ρ n u l r j : P) : ℕ)) then
      scheduledSamplePhase ρ χ κ pivot (n + 1) (hist d) P hP
        (scheduledCopiedAssignment ρ n u l r) center else 0)
  let G' : (CopyScheduleY ρ n → P) → (CopyScheduleH ρ n → P) → (CopyScheduleH ρ n → P) → ℂ :=
    fun u l r => ∑ d, fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
      (scheduledCopiedAssignment role n
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))
        (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
        (fun h => ∏ k, (r (constituentH role size n h k) : ℕ))) (hist d) * φ u l r d
  have hF : constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
      childBound pivotBound ranges leaf hist center =
      ∑ u, wY u * ∑ l, wH l * ∑ r, wH r * G u l r :=
    copied_prior_fubini_weighted ρ n (fun j => primeSubsetPrior P (Q j)) F
  have hG (u : CopyScheduleY ρ n → P) (l r : CopyScheduleH ρ n → P) :
      F (scheduledCopiedAssignment ρ n u l r) = G' u l r :=
    constituent_copied_assignment_sum role size n P childBound pivotBound ranges leaf hist
      u l r (φ u l r)
  have hW : (∑ u, wY u * ∑ l, wH l * ∑ r, wH r * G u l r) =
      ∑ u, wY u * ∑ l, wH l * ∑ r, wH r * G' u l r :=
    copied_weighted_sum_congr wY wH G G' fun u l r => hG u l r
  refine hF.trans (hW.trans ?_)
  exact rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentGuardedNext.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def copiedConstituentHistory {D : Type*} {n : ℕ}
    (hist : D → FrequencyTree ℤ n) (V : ℕ) :
    (transferFrequencyRange V) × (D × D) → FrequencyTree ℤ (n + 1) :=
  fun a => (a.1.val, hist a.2.1, hist a.2.2)

theorem constituentPrimeGuardedAmplitude_next {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (p : I) (hp : role p = .pivot n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (center : ∀ p : ℕ, ZMod p) (K V : ℕ) (T : Finset ℕ)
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
      ∀ b ∈ ranges (n + 1), b.Holds (copiedConstituentAtomValues role size n P u a.1 a'.1)) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    letI : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
      fun a h => ⟨hP _ (a.1 h).property⟩
    letI : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
      fun u y => ⟨hP _ (u y).property⟩
    constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
      childBound pivotBound ranges leaf (copiedConstituentHistory hist V) center =
      ∑ u, ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y) : ℝ) : ℂ) *
        scheduledNextAmplitude ρ χ initialCompleteGraph pivot (initialRegularUnary χ κ)
          n (fun a => hist a.2) (fun a h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) center
          (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u) T V := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
    fun a h => ⟨hP _ (a.1 h).property⟩
  let : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
    fun u y => ⟨hP _ (u y).property⟩
  rw [constituentPrimeGuardedAmplitude_copied]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  rw [constituentScheduledNextAmplitude_eq role size χ κ pivot n p hp P hP Q
    childBound pivotBound ranges leaf hist u center K V T hTpos hTbound
    (hTfull u) (hcut u) hscale hlarge (hgap u) (hrange u)]
  let w (l : CopyScheduleH ρ n → P) : ℂ :=
    ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h) : ℝ) : ℂ)
  let F (s : ℤ) (l : CopyScheduleH ρ n → P) (d : D)
      (r : CopyScheduleH ρ n → P) (d' : D) : ℂ :=
    fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
      (copiedConstituentAtomValues role size n P u l r) (s, hist d, hist d') *
      (if Pairwise (fun i j =>
        ((scheduledCopiedAssignment ρ n u l r i : P) : ℕ).Coprime
          ((scheduledCopiedAssignment ρ n u l r j : P) : ℕ)) then
        scheduledSamplePhase ρ χ κ pivot (n + 1) (s, hist d, hist d') P hP
          (scheduledCopiedAssignment ρ n u l r) center else 0)
  simp only [Complex.ofReal_mul, mul_assoc]
  change (∑ l, w l * ∑ r, w r *
    ∑ a : (transferFrequencyRange V) × (D × D), F a.1.val l a.2.1 r a.2.2) =
    ∑ s ∈ transferFrequencyRange V, ∑ l, ∑ d, ∑ r, ∑ d', w l * (w r * F s l d r d')
  have hs (l r : CopyScheduleH ρ n → P) :=
    copiedFrequency_sum (transferFrequencyRange V) (fun s d d' => F s l d r d')
  simp_rw [hs]
  exact copied_prior_sum_reorder (transferFrequencyRange V) w F

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFrequencyHistory.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def ScheduledFrequencyIndex (V : ℕ → ℕ) : ℕ → Type
  | 0 => transferFrequencyRange (V 0)
  | n + 1 => (transferFrequencyRange (V (n + 1))) ×
      (ScheduledFrequencyIndex V n × ScheduledFrequencyIndex V n)

instance scheduledFrequencyIndexFintype (V : ℕ → ℕ) (n : ℕ) :
    Fintype (ScheduledFrequencyIndex V n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (transferFrequencyRange (V 0)))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((transferFrequencyRange (V (n + 1))) ×
      (ScheduledFrequencyIndex V n × ScheduledFrequencyIndex V n)))

noncomputable def scheduledFrequencyHistory (V : ℕ → ℕ) :
    (n : ℕ) → ScheduledFrequencyIndex V n → FrequencyTree ℤ n
  | 0, a => a.val
  | n + 1, a => (a.1.val, scheduledFrequencyHistory V n a.2.1, scheduledFrequencyHistory V n a.2.2)

theorem scheduledFrequencyHistory_succ (V : ℕ → ℕ) (n : ℕ) :
    scheduledFrequencyHistory V (n + 1) =
      copiedConstituentHistory (scheduledFrequencyHistory V n) (V (n + 1)) := rfl

theorem scheduledFrequencyHistory_root_bound (V : ℕ → ℕ) (n : ℕ)
    (a : ScheduledFrequencyIndex V n) :
    (frequencyRoot n (scheduledFrequencyHistory V n a)).natAbs ≤ V n := by
  cases n with
  | zero => exact (mem_transferFrequencyRange _ _).mp a.property
  | succ n => exact (mem_transferFrequencyRange _ _).mp a.1.property

theorem scheduledFrequencyHistory_all_bound (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (a : ScheduledFrequencyIndex V n) (s : ℤ)
    (hs : s ∈ allFrequencyList n (scheduledFrequencyHistory V n a)) : s.natAbs ≤ V n := by
  induction n with
  | zero =>
    have he : s = a.val := by simpa only [allFrequencyList, scheduledFrequencyHistory, List.mem_singleton] using hs
    subst s
    exact scheduledFrequencyHistory_root_bound V 0 a
  | succ n ih =>
    rcases List.mem_cons.mp hs with he | hc
    · subst s
      exact scheduledFrequencyHistory_root_bound V (n + 1) a
    · rcases List.mem_append.mp hc with hL | hR
      · exact (ih a.2.1 hL).trans (hV (Nat.le_succ n))
      · exact (ih a.2.2 hR).trans (hV (Nat.le_succ n))

theorem scheduledFrequencyHistory_injective (V : ℕ → ℕ) (n : ℕ) :
    Function.Injective (scheduledFrequencyHistory V n) := by
  induction n with
  | zero => exact Subtype.val_injective
  | succ n ih =>
    intro a b he
    have hr : a.1 = b.1 := Subtype.ext (congrArg Prod.fst he)
    have hl := ih (congrArg (fun x : FrequencyTree ℤ (n + 1) => x.2.1) he)
    have hright := ih (congrArg (fun x : FrequencyTree ℤ (n + 1) => x.2.2) he)
    exact Prod.ext hr (Prod.ext hl hright)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFrequencyBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem transferErrorScale_monotone (Δ m : ℝ) (hΔ : 0 ≤ Δ) : Monotone (transferErrorScale Δ m) := by
  apply monotone_nat_of_le_succ
  intro n
  have h2 : 0 ≤ (2 : ℝ) ^ n * Δ := mul_nonneg (by positivity) hΔ
  have h4 : 0 ≤ (4 : ℝ) ^ n * Real.sqrt m := mul_nonneg (by positivity) (Real.sqrt_nonneg m)
  simp only [transferErrorScale, pow_succ]
  nlinarith

theorem naturalTransferCutoff_monotone (Δ m : ℝ) (hΔ : 0 ≤ Δ) :
    Monotone (naturalTransferCutoff Δ m) := by
  intro a b hab
  exact Nat.floor_le_floor (Real.exp_le_exp.mpr (transferErrorScale_monotone Δ m hΔ hab))

theorem transferFrequencyRange_mono : Monotone transferFrequencyRange := by
  intro a b hab s hs
  exact (mem_transferFrequencyRange b s).mpr (((mem_transferFrequencyRange a s).mp hs).trans hab)

theorem scheduledFrequencyIndex_card_le (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ) :
    Fintype.card (ScheduledFrequencyIndex V n) ≤
      (transferFrequencyRange (V n)).card ^ (2 ^ (n + 1) - 1) := by
  induction n with
  | zero =>
    have he : ScheduledFrequencyIndex V 0 ≃ transferFrequencyRange (V 0) := Equiv.refl _
    have hc := Fintype.card_congr he
    simpa only [Fintype.card_coe, Nat.zero_add, pow_one, Nat.reducePow, Nat.reduceSub] using hc.le
  | succ n ih =>
    have hc := Finset.card_le_card (transferFrequencyRange_mono (hV (Nat.le_succ n)))
    have hh := ih.trans (Nat.pow_le_pow_left hc (2 ^ (n + 1) - 1))
    have he : ScheduledFrequencyIndex V (n + 1) ≃
        (transferFrequencyRange (V (n + 1))) × (ScheduledFrequencyIndex V n × ScheduledFrequencyIndex V n) :=
      Equiv.refl _
    have hcard := Fintype.card_congr he
    simp only [Fintype.card_prod, Fintype.card_coe] at hcard
    rw [hcard]
    calc
      _ ≤ (transferFrequencyRange (V (n + 1))).card *
          ((transferFrequencyRange (V (n + 1))).card ^ (2 ^ (n + 1) - 1) *
           (transferFrequencyRange (V (n + 1))).card ^ (2 ^ (n + 1) - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hh)
      _ = _ := by
        rw [← pow_add, ← pow_succ']
        congr 1
        have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        rw [pow_succ]
        omega

theorem scheduledFrequencyIndex_pair_card_bound (V : ℕ → ℕ) (hV : Monotone V)
    (n : ℕ) (C m : ℝ) (hS : ((transferFrequencyRange (V n)).card : ℝ) ≤ Real.exp (C * m)) :
    (Fintype.card (ScheduledFrequencyIndex V n) : ℝ) ^ 2 ≤
      Real.exp ((2 * (2 ^ (n + 1) - 1 : ℕ) : ℝ) * C * m) := by
  have hc : Fintype.card (ScheduledFrequencyIndex V n) ≤
      Fintype.card (FrequencyTree (transferFrequencyRange (V n)) n) := by
    rw [card_frequencyTree, Fintype.card_coe]
    exact scheduledFrequencyIndex_card_le V hV n
  exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) 2).trans
    (frequency_history_pair_card_bound (transferFrequencyRange (V n)) n C m hS)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledHistoryEmbedding.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

def frequencyTreeInFinset (S : Finset ℤ) : (n : ℕ) → (t : FrequencyTree ℤ n) →
    (∀ s ∈ allFrequencyList n t, s ∈ S) → FrequencyTree S n
  | 0, t, h => ⟨t, h t (by simp [allFrequencyList])⟩
  | n + 1, t, h =>
    (⟨t.1, h t.1 (List.mem_cons_self ..)⟩,
      frequencyTreeInFinset S n t.2.1
        (fun s hs => h s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))),
      frequencyTreeInFinset S n t.2.2
        (fun s hs => h s (List.mem_cons_of_mem _ (List.mem_append_right _ hs))))

theorem frequencyTreeInFinset_map (S : Finset ℤ) (n : ℕ) (t : FrequencyTree ℤ n)
    (h : ∀ s ∈ allFrequencyList n t, s ∈ S) :
    frequencyTreeMap Subtype.val n (frequencyTreeInFinset S n t h) = t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨s, l, r⟩
    change (s, frequencyTreeMap Subtype.val n (frequencyTreeInFinset S n l _),
      frequencyTreeMap Subtype.val n (frequencyTreeInFinset S n r _)) = (s, l, r)
    exact congrArg₂ (fun l r => (s, l, r)) (ih _ _) (ih _ _)

abbrev NonzeroScheduledHistory (V : ℕ → ℕ) (n : ℕ) :=
  {a : ScheduledFrequencyIndex V n //
    ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0}

noncomputable instance nonzeroScheduledHistoryFintype (V : ℕ → ℕ) (n : ℕ) :
    Fintype (NonzeroScheduledHistory V n) := by
  infer_instance

noncomputable def scheduledHistoryEmbedding (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ) :
    NonzeroScheduledHistory V n ↪ FrequencyTree ((transferFrequencyRange (V n)).erase 0) n where
  toFun a := frequencyTreeInFinset _ n (scheduledFrequencyHistory V n a.val) (by
    intro s hs
    exact Finset.mem_erase.mpr ⟨a.property s hs,
      (mem_transferFrequencyRange _ _).mpr (scheduledFrequencyHistory_all_bound V hV n a.val s hs)⟩)
  inj' := by
    intro a b h
    apply Subtype.ext
    apply scheduledFrequencyHistory_injective V n
    have hh := congrArg (frequencyTreeMap Subtype.val n) h
    simpa only [frequencyTreeInFinset_map] using hh

theorem scheduledHistoryEmbedding_map (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (a : NonzeroScheduledHistory V n) :
    frequencyTreeMap Subtype.val n (scheduledHistoryEmbedding V hV n a) =
      scheduledFrequencyHistory V n a.val :=
  frequencyTreeInFinset_map _ _ _ _

theorem scheduledFrequencyHistory_leaf_cutoff (V : ℕ → ℕ) (n : ℕ)
    (a : ScheduledFrequencyIndex V n) :
    frequencyLeafWeight (fun v : ℤ => if v.natAbs ≤ V 0 then (1 : ℝ) else 0)
      n (scheduledFrequencyHistory V n a) = 1 := by
  induction n with
  | zero =>
    exact ite_eq_left (scheduledFrequencyHistory_root_bound V 0 a)
  | succ n ih =>
    change frequencyLeafWeight _ n (scheduledFrequencyHistory V n a.2.1) *
      frequencyLeafWeight _ n (scheduledFrequencyHistory V n a.2.2) = 1
    rw [ih, ih, mul_one]

theorem scheduledHistoryEmbedding_leaf_cutoff (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (a : NonzeroScheduledHistory V n) :
    frequencyLeafWeight (singleFrequencyLeaf ((transferFrequencyRange (V n)).erase 0) (V 0))
      n (scheduledHistoryEmbedding V hV n a) = 1 := by
  have h := scheduledFrequencyHistory_leaf_cutoff V n a.val
  rw [← scheduledHistoryEmbedding_map V hV n a, frequencyLeafWeight_map] at h
  exact h


theorem scheduled_history_sum_le (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (F : FrequencyTree ℤ n → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hzero : ∀ a : ScheduledFrequencyIndex V n,
      ¬(∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0) →
        F (scheduledFrequencyHistory V n a) = 0) :
    (∑ a, F (scheduledFrequencyHistory V n a)) ≤
      ∑ t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n,
        if frequencyLeafWeight (singleFrequencyLeaf ((transferFrequencyRange (V n)).erase 0)
          (V 0)) n t = 1 then F (frequencyTreeMap Subtype.val n t) else 0 := by
  let p := fun a : ScheduledFrequencyIndex V n =>
    ∀ s ∈ allFrequencyList n (scheduledFrequencyHistory V n a), s ≠ 0
  have hz : (∑ a : {a // ¬p a}, F (scheduledFrequencyHistory V n a.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact hzero a.val a.property
  have hs := Fintype.sum_subtype_add_sum_subtype p
    (fun a => F (scheduledFrequencyHistory V n a))
  rw [hz, add_zero] at hs
  rw [← hs]
  let e := scheduledHistoryEmbedding V hV n
  let G := fun t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n =>
    if frequencyLeafWeight (singleFrequencyLeaf ((transferFrequencyRange (V n)).erase 0)
      (V 0)) n t = 1 then F (frequencyTreeMap Subtype.val n t) else 0
  have he (a : NonzeroScheduledHistory V n) : G (e a) = F (scheduledFrequencyHistory V n a.val) := by
    dsimp only [G, e]
    rw [scheduledHistoryEmbedding_leaf_cutoff, ite_eq_left rfl, scheduledHistoryEmbedding_map]
  change (∑ a : NonzeroScheduledHistory V n, F (scheduledFrequencyHistory V n a.val)) ≤ ∑ t, G t
  simp_rw [← he]
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intro t _ _
    dsimp only [G]
    split_ifs
    · exact hF _
    · exact le_rfl)

end Ostmann

end OAI

end

import Conjectures.Erdos.P1057.Part073

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
  (j : Fin (n + 1))
  (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
  (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s)
  (hPs : ∀ (g : ↥groupsᶜ) p, p ∈ P g.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
  (hdis : ∀ (g : ↥groupsᶜ) (h : Fin M), Disjoint (P g.val) (P (reindex.symm h).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_edge_target :
    let cut := fun g => C ev.1.val (reindex.symm g).val
    let step := k (n - j.val) ev.1.val
    fullActiveEdgeEventTarget (fun g (p : P (reindex.symm g).val) => p.val)
      (fun g => physicalFullSharedIndices (cut g)) B
      (fun _ => PhysicalAuxLabels (fun g => P (reindex.symm g).val) cut)
      (physicalFullEdgeDelta cut (step * (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)))
      (physicalFullEdgeD cut) s.2
      (physicalRootEffectiveEdgeEvent groups reindex patterns C k j s ev hPs hPb hdis) =
    (physicalMixedCoefficientTarget cut step ev.2.1 s ev.2.2).2 := by
  intro cut step
  let key := physicalRootEdgeKey groups reindex patterns C k j s ev
  let cuts := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C z.2.1.val (reindex.symm g).val
  let prefixes := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      physicalSharedPrefix z.2.2.1
  let steps := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - z.1.val) z.2.1.val
  have ht := physical_mixed_effective_big_target hPs hPb hdis cuts prefixes steps B
    (some (.inr key) : Option (Fin (n + 2) ⊕ _)) s.2 ⟨ev.2.1, ev.2.2.2.2⟩
  exact ht
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_local_coefficient_transport
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (θ : ℝ) (β : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val))
    (j : Fin (n + 1)) (H : (g : Fin M) → Finset (P (reindex.symm g).val))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
    (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s) :
    let key : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) :=
      (j, ev.1, s.1.2, ev.2.2.1)
    let cuts := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C z.2.1.val (reindex.symm g).val
    let prefixes := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      physicalSharedPrefix z.2.2.1
    let steps := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - z.1.val) z.2.1.val
    let effective := physicalMixedEffectiveBigEventEquiv hPs hPb hdis cuts prefixes steps B
      (some (.inr key) : Option (Fin (n + 2) ⊕ _)) s.2 ⟨ev.2.1, ev.2.2.2.2⟩
    let target := physicalMixedCoefficientTarget (cuts key) (steps key) ev.2.1 s ev.2.2
    physicalRootMixedLocalPhase groups reindex patterns C hC k V ζ K θ β ρ hPs hPb hdis
      (some (.inr j)) H s ev =
      physicalFullGlobalEdgePhase (cuts key)
        (steps key * (physicalSharedProduct (prefixes key) : ℕ)) H
        (fun _ aux => physicalAuxMass (fun g => V (reindex.symm g).val) (cuts key) aux)
        (fun g p => β g p / V (reindex.symm g).val) ρ (fun g => V (reindex.symm g).val)
        s.2 effective *
      physicalActiveCoefficient (cuts key) (cuts key) (cuts key) 0
        (physicalRootKeyCoefficient groups reindex patterns C hC ζ k K θ key)
        (fun g => (s.2 g).1) (fun g => (target.2 g).1) ev.2.1 := by
  dsimp only [physicalRootMixedLocalPhase, physicalMixedBigEventPullback,
    physicalMixedBigEventTag, physicalMixedBigEventProjection, physicalRootPlannedLocalPhase,
    physicalRootEffectiveLocalPhase]
  rw [physicalFullCombinedPhase]
  erw [physical_mixed_effective_key_coefficient]
  rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ledger_phase_at_target {P : Type*} [DecidableEq P]
    (n : P → ℕ) (Δ D : ℤ) (t B : ℕ) (target : Fin t → P) (H : Finset P)
    (μ : P → ℝ) (ρ V : ℝ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s)
    (hw : unrestrictedBoundedEventWeight n Δ D μ ρ V t B s e ≠ 0)
    (ht : (unrestrictedBoundedEventTarget n Δ D t B s e).1 = target) :
    globalBirthBoundedEdgePhase n Δ D t B target H s
      e.1 e.2.1 e.2.2.1 e.2.2.2 =
      if ∀ i, e.2.2.2 i ∉ H then 1 else 0 := by
  have hout : (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) e.1 e.2.1 e.2.2.1).1 ≤ B := by
    by_contra h
    exact hw (by simp only [unrestrictedBoundedEventWeight, h, and_false, if_false])
  have ht' : unrestrictedEdgeTarget s.2.2 Sigma.fst e.2.1 e.2.2.1 e.2.2.2 = target := by
    simpa only [unrestrictedBoundedEventTarget, dif_pos hout] using ht
  simp only [globalBirthBoundedEdgePhase, ht', true_and]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_ledger_phase_at_target
    {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
    (Δ D : ∀ c, A c → Fin N → ℤ)
    (target : (g : Fin N) → Fin (S g)ᶜ.card → P g)
    (H : (g : Fin N) → Finset (P g))
    (ω : ∀ c, A c → ℝ) (μ : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x)
    (hw : fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e ≠ 0)
    (ht : ∀ g,
      ((productActiveMemorySplit S B (fullActiveEdgeEventTarget n S B A Δ D x e)).2 g).1 =
        target g) :
    fullEdgeLedgerPhase n S B A Δ D target H x e =
      if ∀ g i, (e.2 g).2.2.2 i ∉ H g then 1 else 0 := by
  have he (g : Fin N) :
      globalBirthBoundedEdgePhase (n g)
        (Δ (productActiveMemorySplit S B x).1 e.1 g)
        (D (productActiveMemorySplit S B x).1 e.1 g) (S g)ᶜ.card B (target g) (H g)
        ((productActiveMemorySplit S B x).2 g)
        (e.2 g).1 (e.2 g).2.1 (e.2 g).2.2.1 (e.2 g).2.2.2 =
      if ∀ i, (e.2 g).2.2.2 i ∉ H g then 1 else 0 := by
    apply bounded_ledger_phase_at_target _ _ _ _ _ _ _ (μ g) ρ (V g)
      _ _ (full_edge_ledger_local_weight_ne_zero n S B A Δ D ω μ ρ V x e hw g)
    simpa only [fullActiveEdgeEventTarget, Equiv.apply_symm_apply,
      unrestrictedJointEventTarget] using ht g
  unfold fullEdgeLedgerPhase
  simp_rw [he]
  by_cases h : ∀ g i, (e.2 g).2.2.2 i ∉ H g
  · simp only [if_pos h, if_pos (h _), prod_const_one]
  · rw [if_neg h]
    obtain ⟨g, hg⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ g) (if_neg hg)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (H : (g : Fin N) → Finset (P g))
  (q qR : (g : Fin N) → BoundedOrderedTuple
    (UnrestrictedResidueParticle (fun p : P g => p.val)) B)
  (ω : ∀ _c : SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_phase_at_target
    (hw : fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e ≠ 0)
    (ht : fullActiveEdgeEventTarget (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C)
      (physicalFullMemoryState C L q) e = physicalFullMemoryState C R qR) :
    physicalFullEdgePhase C k L R H q e =
      if physicalListAdmissible C e.1 L R ∧ (∀ g i, (e.2 g).2.2.2 i ∉ H g)
      then 1 else 0 := by
  by_cases ha : physicalListAdmissible C e.1 L R
  · simp only [physicalFullEdgePhase, ha, true_and]
    apply full_ledger_phase_at_target _ _ _ _ _ _ _ _ ω μ ρ V _ e hw
    intro g
    rw [ht, physical_full_memory_state_unshared, physical_full_memory_state_unshared]
  · simp only [physicalFullEdgePhase, ha, false_and, if_false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_endpoint_phase_at_target
    (hw : fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e ≠ 0)
    (ht : fullActiveEdgeEventTarget (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C)
      (physicalFullMemoryState C L q) e = physicalFullMemoryState C R qR) :
    physicalFullEndpointPhase C k L H q ω μ ρ V e =
      if physicalListAdmissible C e.1 L R ∧ (∀ g i, (e.2 g).2.2.2 i ∉ H g)
      then 1 else 0 := by
  unfold physicalFullEndpointPhase
  rw [if_neg hw, sum_eq_single R]
  · exact physical_full_edge_phase_at_target C k L R H q qR ω μ ρ V e hw ht
  · intro T _ hTR
    by_contra hn
    have hy := physical_full_edge_target_of_nonzero C k L T H q ω μ ρ V e hw hn
    exact hTR (physical_full_state_labels_of_eq C T R _ _ (hy.symm.trans ht))
  · simp only [mem_univ, not_true_eq_false, false_implies]
end Physical
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ)
  (H : (g : Fin N) → Finset (P g))
  (ω : ∀ _c : SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_global_phase_at_target
    (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (e : PhysicalFullEdgeEvent C k x)
    (hw : fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V x e ≠ 0)
    (R : PhysicalMarkLists P J ell)
    (qR : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : P g => p.val)) B)
    (ht : fullActiveEdgeEventTarget (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) x e = physicalFullMemoryState C R qR) :
    physicalFullGlobalEdgePhase C k H ω μ ρ V x e =
      if physicalListAdmissible C e.1 (physicalFullStateLabels C x hx) R ∧
        (∀ g i, (e.2 g).2.2.2 i ∉ H g) then 1 else 0 := by
  have hencoded (L : PhysicalMarkLists P J ell)
      (q : (g : Fin N) → BoundedOrderedTuple
        (UnrestrictedResidueParticle (fun p : P g => p.val)) B)
      (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
      (hw : fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
        (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
        (physicalFullMemoryState C L q) e ≠ 0)
      (ht : fullActiveEdgeEventTarget (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
        (physicalFullEdgeDelta C k) (physicalFullEdgeD C)
        (physicalFullMemoryState C L q) e = physicalFullMemoryState C R qR) :
      physicalFullGlobalEdgePhase C k H ω μ ρ V (physicalFullMemoryState C L q) e =
        if physicalListAdmissible C e.1 L R ∧ (∀ g i, (e.2 g).2.2.2 i ∉ H g)
        then 1 else 0 := by
    rw [physical_full_global_edge_phase_encode]
    exact physical_full_endpoint_phase_at_target C k L R H q qR ω μ ρ V e hw ht
  have he := hencoded (physicalFullStateLabels C x hx) (fun g => (x g).2)
  rw [physical_full_state_encode_labels C x hx] at he
  exact he e hw ht
end Physical
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_compatible_of_full_memory_state_shared
    {G : Type*} {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
    (C : G → Finset (Fin J)) (L R : PhysicalMarkLists P J ell)
    (q r : ∀ g, BoundedOrderedTuple (Z g) B)
    (hshared :
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (physicalFullMemoryState C L q)).1 =
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (physicalFullMemoryState C R r)).1) :
    physicalSharedCompatible C L R := by
  classical
  intro g s hs
  let j := (physicalFullSlotIndex (ell := ell) (C g)).symm (Sum.inl s)
  have hj : j ∈ physicalFullSharedIndices (C g) := by
    apply (physical_full_slot_index_shared_iff (C g) j).mp
    rw [show physicalFullSlotIndex (C g) j = Sum.inl s from
      (physicalFullSlotIndex (C g)).apply_symm_apply _]
    exact (physical_mem_shared_slots_iff (C g) _).mpr ⟨s, hs, rfl⟩
  have he := congrFun (congrFun hshared g)
    ((physicalFullSharedIndices (C g)).equivFin ⟨j, hj⟩)
  change L g (physicalFullSlotIndex (C g)
      (((physicalFullSharedIndices (C g)).equivFin.symm
        ((physicalFullSharedIndices (C g)).equivFin ⟨j, hj⟩)).val)) =
    R g (physicalFullSlotIndex (C g)
      (((physicalFullSharedIndices (C g)).equivFin.symm
        ((physicalFullSharedIndices (C g)).equivFin ⟨j, hj⟩)).val)) at he
  simpa only [Equiv.symm_apply_apply, j, Equiv.apply_symm_apply] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_event_target_shared_compatible
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (k : ℤ)
    (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (e : PhysicalFullEdgeEvent C k x)
    (hy : FullActiveInjective (fullActiveEdgeEventTarget
      (fun g (p : P g) => p.val) (fun g => physicalFullSharedIndices (C g)) B
      (fun _ => PhysicalAuxLabels P C) (physicalFullEdgeDelta C k)
      (physicalFullEdgeD C) x e)) :
    physicalSharedCompatible C (physicalFullStateLabels C x hx)
      (physicalFullStateLabels C (fullActiveEdgeEventTarget
        (fun g (p : P g) => p.val) (fun g => physicalFullSharedIndices (C g)) B
        (fun _ => PhysicalAuxLabels P C) (physicalFullEdgeDelta C k)
        (physicalFullEdgeD C) x e) hy) := by
  apply physical_shared_compatible_of_full_memory_state_shared C _ _
    (fun g => (x g).2)
    (fun g => (fullActiveEdgeEventTarget
      (fun g (p : P g) => p.val) (fun g => physicalFullSharedIndices (C g)) B
      (fun _ => PhysicalAuxLabels P C) (physicalFullEdgeDelta C k)
      (physicalFullEdgeD C) x e g).2)
  rw [physical_full_state_encode_labels, physical_full_state_encode_labels]
  exact (fullActiveEdgeEventTarget_shared _ _ _ _ _ _ x e).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_weighted_global_active_coefficient
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (k : ℤ)
    (ω : ∀ _c : SharedActiveLabels (fun g => P g)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
    (μ : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (ζ : ℝ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (x : PhysicalFullBoundedState P J ell B) (e : PhysicalFullEdgeEvent C k x) :
    let y := fullActiveEdgeEventTarget (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) x e
    let W := fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V x e
    let source : RepeatedBigLists P J ell :=
      fun g j => (x g).1 ((physicalFullSlotIndex (C g)).symm j)
    let target : RepeatedBigLists P J ell :=
      fun g j => (y g).1 ((physicalFullSlotIndex (C g)).symm j)
    let coeff := physicalActiveCoefficient C C C ζ K (fun g => (x g).1) (fun g => (y g).1) e.1
    (W : ℂ) * (physicalFullGlobalEdgePhase C k (fun _ => ∅) ω μ ρ V x e * coeff) =
      (W : ℂ) * ((if repeatedBigAuxAvoids C e.1 source ∧ repeatedBigAuxAvoids C e.1 target
        then (1 : ℂ) else 0) * coeff) := by
  intro y W source target coeff
  by_cases hw : W = 0
  · simp only [hw, Complex.ofReal_zero, zero_mul]
  · by_cases hx : FullActiveInjective x
    · by_cases hy : FullActiveInjective y
      · have ht : y = physicalFullMemoryState C (physicalFullStateLabels C y hy)
            (fun g => (y g).2) := (physical_full_state_encode_labels C y hy).symm
        have hs := physical_full_event_target_shared_compatible C k x hx e hy
        have hp := physical_full_global_phase_at_target C k (fun _ => ∅) ω μ ρ V
          x hx e hw (physicalFullStateLabels C y hy) (fun g => (y g).2) ht
        have hs' : physicalSharedCompatible C (physicalFullStateLabels C x hx)
            (physicalFullStateLabels C y hy) := hs
        have hgate : physicalListAdmissible C e.1 (physicalFullStateLabels C x hx)
            (physicalFullStateLabels C y hy) ↔
            repeatedBigAuxAvoids C e.1 source ∧ repeatedBigAuxAvoids C e.1 target :=
          ⟨fun h => h.2, fun h => ⟨hs', h⟩⟩
        have hnone : ∀ g i, (e.2 g).2.2.2 i ∉ (∅ : Finset (P g)) :=
          fun _ _ => Finset.notMem_empty _
        have hp' : physicalFullGlobalEdgePhase C k (fun _ => ∅) ω μ ρ V x e =
            if repeatedBigAuxAvoids C e.1 source ∧ repeatedBigAuxAvoids C e.1 target
              then (1 : ℂ) else 0 := by
          simpa only [hnone, not_false_eq_true, forall_true_iff, and_true, hgate] using hp
        rw [hp']
      · have hc : coeff = 0 := by
          dsimp only [coeff]
          unfold physicalActiveCoefficient
          change (∀ g, Function.Injective (x g).1) at hx
          change ¬ (∀ g, Function.Injective (y g).1) at hy
          rw [dif_pos hx, dif_neg hy]
        simp only [hc, mul_zero]
    · have hc : coeff = 0 := by
        dsimp only [coeff]
        unfold physicalActiveCoefficient
        change ¬ (∀ g, Function.Injective (x g).1) at hx
        rw [dif_neg hx]
      simp only [hc, mul_zero]
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_weighted_empty_coefficient
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (θ : ℝ) (β : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val))
    (j : Fin (n + 1))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
    (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s) :
    let cut := fun g => C ev.1.val (reindex.symm g).val
    let target := physicalMixedCoefficientTarget cut (k (n - j.val) ev.1.val) ev.2.1 s ev.2.2
    let W := physicalRootEffectiveEdgeWeight groups reindex patterns C k j s ev hPs hPb hdis V β ρ
    (W : ℂ) * physicalRootMixedLocalPhase groups reindex patterns C hC k V ζ K θ β ρ
      hPs hPb hdis (some (.inr j)) (fun _ => ∅) s ev =
      (W : ℂ) * ((if repeatedBigAuxAvoids cut ev.2.1 (physicalMixedRepeatedLabels cut s.2) ∧
        repeatedBigAuxAvoids cut ev.2.1 (physicalMixedRepeatedLabels cut target.2)
        then (1 : ℂ) else 0) *
      physicalActiveCoefficient cut cut cut 0
        (physicalRootKeyCoefficient groups reindex patterns C hC ζ k K θ
          (physicalRootEdgeKey groups reindex patterns C k j s ev))
        (fun g => (s.2 g).1) (fun g => (target.2 g).1) ev.2.1) := by
  intro cut target W
  have ht := physical_root_effective_edge_target groups reindex patterns C k j s ev hPs hPb hdis
  have ha := physical_root_effective_edge_auxiliary groups reindex patterns C k j s ev hPs hPb hdis
  have hw := physical_weighted_global_active_coefficient cut
    (k (n - j.val) ev.1.val * (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ))
    (fun _ aux => physicalAuxMass (fun g => V (reindex.symm g).val) cut aux)
    (fun g p => β g p / V (reindex.symm g).val) ρ (fun g => V (reindex.symm g).val) 0
    (physicalRootKeyCoefficient groups reindex patterns C hC ζ k K θ
      (physicalRootEdgeKey groups reindex patterns C k j s ev)) s.2
    (physicalRootEffectiveEdgeEvent groups reindex patterns C k j s ev hPs hPb hdis)
  dsimp only at hw ht
  rw [ht, ha] at hw
  rw [physical_root_mixed_local_coefficient_transport]
  exact hw
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_coupled_fourier_coefficient
    {G I : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (small : G → Prop) (C : I → G → Finset (Fin J))
    (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (ζ θ : ℝ) (t : ℕ) (i : I)
    (Ls Rs : PhysicalMarkLists (fun g : {g // small g} => P g.val) J ell)
    (aSmall : PhysicalAuxLabels (fun g : {g // small g} => P g.val)
      (fun g => C i g.val))
    (Lb Rb : PhysicalMarkLists (fun g : {g // ¬small g} => P g.val) J ell)
    (aBig : PhysicalAuxLabels (fun g : {g // ¬small g} => P g.val)
      (fun g => C i g.val)) :
    let L := (physicalMarkGroupSplit small P J ell).symm (Ls, Lb)
    let R := (physicalMarkGroupSplit small P J ell).symm (Rs, Rb)
    let a := (physicalAuxGroupSplit small P J (C i)).symm (aSmall, aBig)
    physicalCoupledBigCoefficient small (C i) ζ
      (physicalLocalFourierCoefficient C k K θ t i) Ls Rs aSmall Lb Rb aBig =
      K t i L R a * physicalPhase ζ (physicalD (C i) L a) *
        physicalReturnPhase θ (k t i * (physicalD (C i) L a : ℕ)) := by
  dsimp only
  let L := (physicalMarkGroupSplit small P J ell).symm (Ls, Lb)
  let a := (physicalAuxGroupSplit small P J (C i)).symm (aSmall, aBig)
  have hL := (physicalMarkGroupSplit small P J ell).apply_symm_apply (Ls, Lb)
  have ha := (physicalAuxGroupSplit small P J (C i)).apply_symm_apply (aSmall, aBig)
  have hLs : (fun g : {g // small g} => L g.val) = Ls := congrArg Prod.fst hL
  have hLb : (fun g : {g // ¬small g} => L g.val) = Lb := congrArg Prod.snd hL
  have has : (fun g : {g // small g} => a g.val) = aSmall := congrArg Prod.fst ha
  have hab : (fun g : {g // ¬small g} => a g.val) = aBig := congrArg Prod.snd ha
  have hD := physical_D_group_split small (C i) a L
  rw [hLs, hLb, has, hab] at hD
  change _ = K t i L _ a * physicalPhase ζ (physicalD (C i) L a) * _
  unfold physicalCoupledBigCoefficient physicalLocalFourierCoefficient
  change K t i L _ a * physicalReturnPhase θ (k t i * (physicalD (C i) L a : ℕ)) *
    physicalPhase ζ _ = _
  rw [← hD]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_reindexed_coupled_fourier_coefficient
    {G H I : Type*} [Fintype G] [Fintype H]
    {P : G → Finset ℕ} {J ell B : ℕ}
    (small : G → Prop) (reindex : {g // ¬small g} ≃ H)
    (C : I → G → Finset (Fin J)) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (ζ θ : ℝ) (t : ℕ) (i : I) (hC : ∀ g, small g → C i g = ∅)
    (Ls Rs : PhysicalMarkLists (fun g : {g // small g} => P g.val) J ell)
    (aSmall : PhysicalAuxLabels (fun g : {g // small g} => P g.val)
      (fun g => C i g.val))
    (Lb Rb : PhysicalMarkLists (fun g => P (reindex.symm g).val) J ell)
    (aBig : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
      (fun g => C i (reindex.symm g).val))
    {Z : H → Type*} (memory : ∀ g, BoundedOrderedTuple (Z g) B) :
    let Cb := fun g => C i (reindex.symm g).val
    let Lold := (physicalMarkGroupReindex reindex (fun g => P g.val) J ell).symm Lb
    let Rold := (physicalMarkGroupReindex reindex (fun g => P g.val) J ell).symm Rb
    let aold := (physicalAuxGroupReindex reindex (fun g => P g.val) J
      (fun g => C i g.val)).symm aBig
    let L := (physicalMarkGroupSplit small P J ell).symm (Ls, Lold)
    let R := (physicalMarkGroupSplit small P J ell).symm (Rs, Rold)
    let a := (physicalAuxGroupSplit small P J (C i)).symm (aSmall, aold)
    let cp := (productActiveMemorySplit (fun g => physicalFullSharedIndices (Cb g)) B
      (physicalFullMemoryState Cb Lb memory)).1
    let d := physicalSharedPrefix Ls
    physicalGroupReindexedCoefficient reindex (fun g => C i g.val)
      (physicalCoupledBigCoefficient small (C i) ζ
        (physicalLocalFourierCoefficient C k K θ t i) Ls Rs aSmall) Lb Rb aBig =
      K t i L R a * physicalPhase ζ (physicalMixedSharedD Cb d cp aBig) *
        physicalReturnPhase θ
          (physicalMixedBigStep Cb (k t i) cp aBig * (physicalSharedProduct d : ℕ)) := by
  dsimp only
  let Lold := (physicalMarkGroupReindex reindex (fun g => P g.val) J ell).symm Lb
  let aold := (physicalAuxGroupReindex reindex (fun g => P g.val) J
    (fun g => C i g.val)).symm aBig
  let L := (physicalMarkGroupSplit small P J ell).symm (Ls, Lold)
  let a := (physicalAuxGroupSplit small P J (C i)).symm (aSmall, aold)
  have hL := (physicalMarkGroupSplit small P J ell).apply_symm_apply (Ls, Lold)
  have ha := (physicalAuxGroupSplit small P J (C i)).apply_symm_apply (aSmall, aold)
  have hLs : (fun g : {g // small g} => L g.val) = Ls := congrArg Prod.fst hL
  have hLb : (fun g : {g // ¬small g} => L g.val) = Lold := congrArg Prod.snd hL
  have hab : (fun g : {g // ¬small g} => a g.val) = aold := congrArg Prod.snd ha
  have hD := physical_mixed_shared_D_reindexed small reindex (C i) hC a L memory
  rw [hLs, hLb, hab] at hD
  simp only [Lold, aold, Equiv.apply_symm_apply] at hD
  unfold physicalGroupReindexedCoefficient
  rw [physical_coupled_fourier_coefficient, physical_mixed_step_factor, hD]
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_key_mixed_coefficient
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
    (key : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)))
    (Lb Rb : PhysicalMarkLists (fun g => P (reindex.symm g).val) J ell)
    (aBig : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
      (fun g => C key.2.1.val (reindex.symm g).val))
    {Z : Fin M → Type*} (memory : ∀ g, BoundedOrderedTuple (Z g) B) :
    let i := key.2.1.val
    let t := n - key.1.val
    let Cb := fun g => C i (reindex.symm g).val
    let Lold := (physicalMarkGroupReindex reindex (fun g => P g.val) J ell).symm Lb
    let Rold := (physicalMarkGroupReindex reindex (fun g => P g.val) J ell).symm Rb
    let aold := (physicalAuxGroupReindex reindex (fun g => P g.val) J
      (fun g => C i g.val)).symm aBig
    let L := (physicalMarkGroupSplit (fun g => g ∈ groupsᶜ) P J ell).symm
      (key.2.2.1, Lold)
    let R := (physicalMarkGroupSplit (fun g => g ∈ groupsᶜ) P J ell).symm
      (key.2.2.2, Rold)
    let a := (physicalAuxGroupSplit (fun g => g ∈ groupsᶜ) P J (C i)).symm
      (physicalEmptyAuxLabels (fun g : ↥groupsᶜ => C i g.val) (hC key.2.1), aold)
    let cp := (productActiveMemorySplit (fun g => physicalFullSharedIndices (Cb g)) B
      (physicalFullMemoryState Cb Lb memory)).1
    let d := physicalSharedPrefix key.2.2.1
    physicalRootKeyCoefficient groups reindex patterns C hC ζ k K θ key Lb Rb aBig =
      K t i L R a * physicalPhase (ζ t i) (physicalMixedSharedD Cb d cp aBig) *
        physicalReturnPhase θ
          (physicalMixedBigStep Cb (k t i) cp aBig * (physicalSharedProduct d : ℕ)) := by
  have h := physical_reindexed_coupled_fourier_coefficient (fun g => g ∈ groupsᶜ)
    reindex C k K (ζ (n - key.1.val) key.2.1.val) θ (n - key.1.val) key.2.1.val
    (fun g hg => hC key.2.1 ⟨g, hg⟩) key.2.2.1 key.2.2.2
    (physicalEmptyAuxLabels (fun g : ↥groupsᶜ => C key.2.1.val g.val) (hC key.2.1))
    Lb Rb aBig memory
  dsimp only [physicalRootKeyCoefficient] at h ⊢
  convert h using 1
  congr <;> exact Subsingleton.elim _ _
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_key_product_coefficient
    {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
    (key : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)))
    (Lb Rb : PhysicalMarkLists (fun g => P (reindex.symm g).val) J ell)
    (aBig : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
      (fun g => C key.2.1.val (reindex.symm g).val)) :
    let i := key.2.1.val
    let t := n - key.1.val
    let Cb := fun g => C i (reindex.symm g).val
    let Lold := (physicalMarkGroupReindex reindex (fun g => P g.val) J ell).symm Lb
    let Rold := (physicalMarkGroupReindex reindex (fun g => P g.val) J ell).symm Rb
    let aold := (physicalAuxGroupReindex reindex (fun g => P g.val) J
      (fun g => C i g.val)).symm aBig
    let L := (physicalMarkGroupSplit (fun g => g ∈ groupsᶜ) P J ell).symm
      (key.2.2.1, Lold)
    let R := (physicalMarkGroupSplit (fun g => g ∈ groupsᶜ) P J ell).symm
      (key.2.2.2, Rold)
    let a := (physicalAuxGroupSplit (fun g => g ∈ groupsᶜ) P J (C i)).symm
      (physicalEmptyAuxLabels (fun g : ↥groupsᶜ => C i g.val) (hC key.2.1), aold)
    let ds := physicalSharedProduct (physicalSharedPrefix key.2.2.1)
    physicalRootKeyCoefficient groups reindex patterns C hC ζ k K θ key Lb Rb aBig =
      K t i L R a * physicalPhase (ζ t i) (ds * physicalD Cb Lb aBig) *
        physicalReturnPhase θ
          (k t i * (ds * physicalD Cb Lb aBig : ℕ)) := by
  let memory : ∀ _g : Fin M, BoundedOrderedTuple Unit 0 :=
    fun _ => ⟨0, fun j => Fin.elim0 j⟩
  have h := physical_root_key_mixed_coefficient groups reindex patterns C hC ζ k K θ
    key Lb Rb aBig memory
  dsimp only at h ⊢
  simpa only [physical_mixed_step_factor, physical_mixed_shared_D_at_state] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalPrimeFlatEmbedding {G H : Type*} {J ell : ℕ} (e : H ↪ G) :
    RepeatedBigFlatIndex H J ell ↪ RepeatedBigFlatIndex G J ell :=
  e.sigmaMap (fun _ => Function.Embedding.refl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_aux_cut_map {G H : Type*} [DecidableEq G] [DecidableEq H]
    {J ell : ℕ} (e : H ↪ G) (A B : Finset (RepeatedBigFlatIndex H J ell)) (g : H) :
    repeatedBigAuxCut (A.map (physicalPrimeFlatEmbedding e))
      (B.map (physicalPrimeFlatEmbedding e)) (e g) = repeatedBigAuxCut A B g := by
  ext j
  rw [mem_repeatedBigAuxCut, mem_repeatedBigAuxCut, ← map_union]
  change physicalPrimeFlatEmbedding e ⟨g,Sum.inl j⟩ ∈ (A ∪ B).map (physicalPrimeFlatEmbedding e) ↔ _
  exact mem_map' _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_aux_cut_map_outside {G H : Type*} [DecidableEq G] [DecidableEq H]
    {J ell : ℕ} (e : H ↪ G) (A B : Finset (RepeatedBigFlatIndex H J ell))
    (g : G) (hg : g ∉ Set.range e) :
    repeatedBigAuxCut (A.map (physicalPrimeFlatEmbedding e))
      (B.map (physicalPrimeFlatEmbedding e)) g = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  rw [mem_repeatedBigAuxCut, ← map_union] at hj
  obtain ⟨x, _, hx⟩ := mem_map.mp hj
  exact hg ⟨x.1, congrArg Sigma.fst hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_probe_sigma_map {G H : Type*} [DecidableEq G] [DecidableEq H]
    {J ell : ℕ} (e : H ↪ G) (probes : G → Finset (Fin J)) (r : Finset H) :
    (r.sigma (repeatedBigPrimeProbeSlots (ell := ell) (fun g => probes (e g)))).map
      (physicalPrimeFlatEmbedding e) =
        (r.map e).sigma (repeatedBigPrimeProbeSlots (ell := ell) probes) := by
  ext x
  rcases x with ⟨g,s⟩
  constructor
  · intro hx
    obtain ⟨⟨a,t⟩, hat, hx⟩ := mem_map.mp hx
    have he : e a = g := congrArg Sigma.fst hx
    subst g
    have ht : t = s := congrArg (fun x : RepeatedBigFlatIndex G J ell => x.2) hx
    subst s
    exact mem_sigma.mpr ⟨mem_map.mpr ⟨a,(mem_sigma.mp hat).1,rfl⟩,(mem_sigma.mp hat).2⟩
  · intro hx
    obtain ⟨hg,hs⟩ := mem_sigma.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hg
    exact mem_map.mpr ⟨⟨a,s⟩,mem_sigma.mpr ⟨ha,hs⟩,rfl⟩
end Bounty
end
section
open Finset
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_labels_reindex
    {I T : Type*} [Fintype I] [Fintype T]
    (e : I ≃ T) (P : T → Finset ℕ) (x : ∀ j, P j) :
    (∏ i, (x (e i)).val) = ∏ j, (x j).val :=
  e.prod_comp (fun j => (x j).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_weight_reindex
    {I T : Type*} [Fintype I] [Fintype T]
    (e : I ≃ T) (P : T → Finset ℕ) (V : T → ℝ) (x : ∀ j, P j) :
    finiteProductWeight (physicalLabelLaw (P := fun i => P (e i)) (fun i => V (e i)))
      (fun i => x (e i)) = finiteProductWeight (physicalLabelLaw (P := P) V) x := by
  change (∏ i, physicalLabelLaw V (e i) (x (e i))) = ∏ j, physicalLabelLaw V j (x j)
  exact e.prod_comp (fun j => physicalLabelLaw V j (x j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_cell_mass_reindex
    {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    (e : I ≃ T) (P : T → Finset ℕ) (V : T → ℝ) (h : ℝ) (d : ℤ) :
    finiteCellMass
      (finiteProductWeight (physicalLabelLaw (P := fun i => P (e i)) (fun i => V (e i))))
      (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) d =
    finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
      (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d := by
  unfold finiteCellMass
  rw [← (Equiv.piCongrLeft (fun j => ↥(P j)) e).symm.sum_comp]
  apply sum_congr rfl
  intro x _
  change (if upperLogCell h (Real.log (∏ i, (x (e i)).val : ℕ)) = d then
    finiteProductWeight (physicalLabelLaw (P := fun i => P (e i)) (fun i => V (e i)))
      (fun i => x (e i)) else 0) = _
  rw [prime_product_labels_reindex, prime_product_weight_reindex]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_retained_cells_reindex
    {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    (e : I ≃ T) (P : T → Finset ℕ) (V : T → ℝ) (h ξ : ℝ) :
    primeProductRetainedCells (fun i => P (e i)) (fun i => V (e i)) h ξ =
      primeProductRetainedCells P V h ξ := by
  have hocc :
      finiteOccupiedCells (fun x : (∀ i, P (e i)) =>
        upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) =
      finiteOccupiedCells (fun x : (∀ j, P j) =>
        upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) := by
    ext d
    simp only [finiteOccupiedCells, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Equiv.piCongrLeft (fun j => ↥(P j)) e x, ?_⟩
      rw [← prime_product_labels_reindex e P]
      simpa only [Equiv.piCongrLeft_apply_apply] using hx
    · rintro ⟨x, hx⟩
      exact ⟨fun i => x (e i), by simpa only [prime_product_labels_reindex] using hx⟩
  unfold primeProductRetainedCells finiteRetainedCells
  simp only [hocc, prime_product_cell_mass_reindex]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_ideal_kernel_reindex
    {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    (e : I ≃ T) (P : T → Finset ℕ) (V : T → ℝ)
    (Q : ℕ) (h : ℝ) (kept : Finset ℤ) (x y : ∀ j, P j) :
    primeProductIdealKernel (fun i => P (e i)) (fun i => V (e i)) Q h kept
      (fun i => x (e i)) (fun i => y (e i)) =
      primeProductIdealKernel P V Q h kept x y := by
  unfold primeProductIdealKernel finiteCellFrameKernel finiteMeasureFrameKernel
  simp only [prime_product_labels_reindex, prime_product_cell_mass_reindex]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_retained_kernel_reindex
    {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    (e : I ≃ T) (P : T → Finset ℕ) (V : T → ℝ)
    (Q : ℕ) (h ξ : ℝ) (x y : ∀ j, P j) :
    primeProductIdealKernel (fun i => P (e i)) (fun i => V (e i)) Q h
      (primeProductRetainedCells (fun i => P (e i)) (fun i => V (e i)) h ξ)
      (fun i => x (e i)) (fun i => y (e i)) =
      primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ) x y := by
  rw [prime_product_retained_cells_reindex, prime_product_ideal_kernel_reindex]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_flat_map_avoids_tail
    {H G : Type*} [DecidableEq H] [DecidableEq G] {J ell : ℕ}
    (f : H ↪ G) (A B : Finset (RepeatedBigFlatIndex H J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex H J ell) ∉ A ∪ B) :
    ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉
      A.map (physicalPrimeFlatEmbedding f) ∪ B.map (physicalPrimeFlatEmbedding f) := by
  intro g j hj
  rw [← map_union] at hj
  rcases mem_map.mp hj with ⟨⟨g', s⟩, hs, he⟩
  have he' : s = Sum.inr j := congrArg (fun i : RepeatedBigFlatIndex G J ell => i.2) he
  subst s
  exact hU g' j hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimeAuxPullback
    {H G : Type*} [DecidableEq H] [DecidableEq G] {J ell : ℕ}
    (f : H ↪ G) (P : G → Finset ℕ) (A B : Finset (RepeatedBigFlatIndex H J ell))
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut
      (A.map (physicalPrimeFlatEmbedding f)) (B.map (physicalPrimeFlatEmbedding f)))) :
    PhysicalAuxLabels (fun g => P (f g)) (repeatedBigAuxCut A B) :=
  fun g j => aux (f g) ⟨j.val, by rw [repeated_big_aux_cut_map]; exact j.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_aux_pullback_split
    {H G : Type*} [DecidableEq H] [DecidableEq G] {J ell : ℕ}
    (f : H ↪ G) (P : G → Finset ℕ) (A B : Finset (RepeatedBigFlatIndex H J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex H J ell) ∉ A ∪ B)
    (hAB : Disjoint A B)
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut
      (A.map (physicalPrimeFlatEmbedding f)) (B.map (physicalPrimeFlatEmbedding f)))) :
    repeatedBigAuxSplitEquiv (fun g => P (f g)) A B hU hAB
      (physicalPrimeAuxPullback f P A B aux) =
    (fun i => (repeatedBigAuxSplitEquiv P (A.map (physicalPrimeFlatEmbedding f))
      (B.map (physicalPrimeFlatEmbedding f)) (physical_prime_flat_map_avoids_tail f A B hU)
      ((disjoint_map _).mpr hAB) aux).1 (Finset.equivMap (physicalPrimeFlatEmbedding f) A i),
     fun i => (repeatedBigAuxSplitEquiv P (A.map (physicalPrimeFlatEmbedding f))
      (B.map (physicalPrimeFlatEmbedding f)) (physical_prime_flat_map_avoids_tail f A B hU)
      ((disjoint_map _).mpr hAB) aux).2 (Finset.equivMap (physicalPrimeFlatEmbedding f) B i)) := by
  apply Prod.ext
  · funext i
    rcases i with ⟨⟨g, j | j⟩, hi⟩
    · rfl
    · exact False.elim (hU g j (mem_union_left B hi))
  · funext i
    rcases i with ⟨⟨g, j | j⟩, hi⟩
    · rfl
    · exact False.elim (hU g j (mem_union_right A hi))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_coefficient_map
    {H G : Type*} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G]
    {J ell : ℕ} (f : H ↪ G) (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex H J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex H J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h ξ : ℝ)
    (source target : RepeatedBigLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut
      (A.map (physicalPrimeFlatEmbedding f)) (B.map (physicalPrimeFlatEmbedding f)))) :
    repeatedBigPrimeCoefficient (fun g => P (f g)) (fun g => V (f g)) A B hU hAB Q h
      (primeProductRetainedCells (fun i : A => P (f i.val.1)) (fun i => V (f i.val.1)) h ξ)
      (primeProductRetainedCells (fun i : B => P (f i.val.1)) (fun i => V (f i.val.1)) h ξ)
      (fun g => source (f g)) (fun g => target (f g)) (physicalPrimeAuxPullback f P A B aux) =
    repeatedBigPrimeCoefficient P V
      (A.map (physicalPrimeFlatEmbedding f)) (B.map (physicalPrimeFlatEmbedding f))
      (physical_prime_flat_map_avoids_tail f A B hU) ((disjoint_map _).mpr hAB) Q h
      (primeProductRetainedCells
        (fun i : A.map (physicalPrimeFlatEmbedding f) => P i.val.1) (fun i => V i.val.1) h ξ)
      (primeProductRetainedCells
        (fun i : B.map (physicalPrimeFlatEmbedding f) => P i.val.1) (fun i => V i.val.1) h ξ)
      source target aux := by
  unfold repeatedBigPrimeCoefficient
  erw [physical_prime_aux_pullback_split]
  apply congrArg₂ (fun x y : ℂ => x * y)
  · exact prime_product_retained_kernel_reindex
      (Finset.equivMap (physicalPrimeFlatEmbedding f) A)
      (fun i => P i.val.1) (fun i => V i.val.1) Q h ξ
      (repeatedBigAuxSplitEquiv P (A.map (physicalPrimeFlatEmbedding f))
        (B.map (physicalPrimeFlatEmbedding f)) (physical_prime_flat_map_avoids_tail f A B hU)
        ((disjoint_map _).mpr hAB) aux).1
      (finiteCoordinateRestrict (A.map (physicalPrimeFlatEmbedding f))
        (repeatedBigFlatEquiv P J ell target))
  · exact prime_product_retained_kernel_reindex
      (Finset.equivMap (physicalPrimeFlatEmbedding f) B)
      (fun i => P i.val.1) (fun i => V i.val.1) Q h ξ
      (repeatedBigAuxSplitEquiv P (A.map (physicalPrimeFlatEmbedding f))
        (B.map (physicalPrimeFlatEmbedding f)) (physical_prime_flat_map_avoids_tail f A B hU)
        ((disjoint_map _).mpr hAB) aux).2
      (finiteCoordinateRestrict (B.map (physicalPrimeFlatEmbedding f))
        (repeatedBigFlatEquiv P J ell source))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_nonempty_subset_map {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (e : X ↪ Y) {U A : Finset X} (hA : A ∈ cleanNonemptySubsets U) :
    A.map e ∈ cleanNonemptySubsets (U.map e) := by
  rw [clean_mem_nonempty_subsets] at hA ⊢
  exact ⟨fun h => hA.1 ((map_eq_empty.mp h)), map_subset_map.mpr hA.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimePatternPairMap {G H : Type*} [DecidableEq G] [DecidableEq H]
    {J ell : ℕ} (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H)
    (ab : RepeatedBigPrimePatternPair (ell := ell) (fun g => probes (e g)) r t) :
    RepeatedBigPrimePatternPair (ell := ell) probes (r.map e) (t.map e) :=
  (⟨ab.1.val.map (physicalPrimeFlatEmbedding e), by
      rw [← repeated_big_probe_sigma_map]
      exact clean_nonempty_subset_map (physicalPrimeFlatEmbedding e) ab.1.property⟩,
   ⟨ab.2.val.map (physicalPrimeFlatEmbedding e), by
      rw [← repeated_big_probe_sigma_map]
      exact clean_nonempty_subset_map (physicalPrimeFlatEmbedding e) ab.2.property⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimePatternMap {G H : Type*} [DecidableEq G] [DecidableEq H]
    {J ell : ℕ} (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H) :
    RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (e g)) r t →
      RepeatedBigPrimePatternIndex (ell := ell) probes (r.map e) (t.map e)
  | .inl u => .inl u
  | .inr ab => .inr (repeatedBigPrimePatternPairMap e probes r t ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_map_weight
    {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
    (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H)
    (i : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (e g)) r t) :
    repeatedBigPrimePatternWeight probes (r.map e) (t.map e)
      (repeatedBigPrimePatternMap e probes r t i) =
        repeatedBigPrimePatternWeight (fun g => probes (e g)) r t i := by
  cases i <;> simp [repeatedBigPrimePatternMap, repeatedBigPrimePatternPairMap, repeatedBigPrimePatternWeight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_map_cut
    {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
    (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H)
    (i : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (e g)) r t) (g : H) :
    repeatedBigPrimePatternCut probes (r.map e) (t.map e)
      (repeatedBigPrimePatternMap e probes r t i) (e g) =
        repeatedBigPrimePatternCut (fun g => probes (e g)) r t i g := by
  cases i with
  | inl u => rfl
  | inr ab => exact repeated_big_aux_cut_map e ab.1.val ab.2.val g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_map_cut_outside
    {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
    (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H)
    (i : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (e g)) r t)
    (g : G) (hg : g ∉ Set.range e) :
    repeatedBigPrimePatternCut probes (r.map e) (t.map e)
      (repeatedBigPrimePatternMap e probes r t i) g = ∅ := by
  cases i with
  | inl u => rfl
  | inr ab => exact repeated_big_aux_cut_map_outside e ab.1.val ab.2.val g hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_map_injective
    {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
    (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H) :
    Function.Injective (repeatedBigPrimePatternMap (ell := ell) e probes r t) := by
  intro i j hij
  cases i with
  | inl u =>
    cases j with
    | inl v => exact congrArg Sum.inl (Subsingleton.elim u v)
    | inr ab => simp [repeatedBigPrimePatternMap] at hij
  | inr ab =>
    cases j with
    | inl u => simp [repeatedBigPrimePatternMap] at hij
    | inr cd =>
      apply congrArg Sum.inr
      have he := Sum.inr.inj hij
      apply Prod.ext
      · apply Subtype.ext
        exact map_injective (physicalPrimeFlatEmbedding e) (congrArg (fun x => x.1.val) he)
      · apply Subtype.ext
        exact map_injective (physicalPrimeFlatEmbedding e) (congrArg (fun x => x.2.val) he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_map_surjective
    {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
    (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H) :
    Function.Surjective (repeatedBigPrimePatternMap (ell := ell) e probes r t) := by
  intro i
  cases i with
  | inl u => exact ⟨.inl u,rfl⟩
  | inr ab =>
    have ha := (clean_mem_nonempty_subsets _ _).mp ab.1.property
    have hb := (clean_mem_nonempty_subsets _ _).mp ab.2.property
    have ha' : ab.1.val ⊆ (r.sigma (repeatedBigPrimeProbeSlots (ell := ell)
        (fun g => probes (e g)))).map (physicalPrimeFlatEmbedding e) := by
      simpa only [repeated_big_probe_sigma_map] using ha.2
    have hb' : ab.2.val ⊆ (t.sigma (repeatedBigPrimeProbeSlots (ell := ell)
        (fun g => probes (e g)))).map (physicalPrimeFlatEmbedding e) := by
      simpa only [repeated_big_probe_sigma_map] using hb.2
    obtain ⟨A,hA,hAe⟩ := subset_map_iff.mp ha'
    obtain ⟨B,hB,hBe⟩ := subset_map_iff.mp hb'
    have hAn : A ≠ ∅ := by intro h; exact ha.1 (by simp [hAe,h])
    have hBn : B ≠ ∅ := by intro h; exact hb.1 (by simp [hBe,h])
    refine ⟨.inr (⟨A,(clean_mem_nonempty_subsets _ _).mpr ⟨hAn,hA⟩⟩,
      ⟨B,(clean_mem_nonempty_subsets _ _).mpr ⟨hBn,hB⟩⟩),?_⟩
    apply congrArg Sum.inr
    apply Prod.ext
    · exact Subtype.ext hAe.symm
    · exact Subtype.ext hBe.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimePatternEquiv
    {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
    (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H) :
    RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (e g)) r t ≃
      RepeatedBigPrimePatternIndex (ell := ell) probes (r.map e) (t.map e) :=
  Equiv.ofBijective (repeatedBigPrimePatternMap e probes r t)
    ⟨repeated_big_prime_pattern_map_injective e probes r t,
      repeated_big_prime_pattern_map_surjective e probes r t⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_equiv_apply
    {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
    (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H)
    (i : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (e g)) r t) :
    repeatedBigPrimePatternEquiv e probes r t i = repeatedBigPrimePatternMap e probes r t i := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_equiv_symm_cut
    {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
    (e : H ↪ G) (probes : G → Finset (Fin J)) (r t : Finset H)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map e) (t.map e)) (g : H) :
    repeatedBigPrimePatternCut (fun g => probes (e g)) r t
      ((repeatedBigPrimePatternEquiv e probes r t).symm i) g =
        repeatedBigPrimePatternCut probes (r.map e) (t.map e) i (e g) := by
  have h := repeated_big_prime_pattern_map_cut e probes r t
    ((repeatedBigPrimePatternEquiv e probes r t).symm i) g
  rw [← repeated_big_prime_pattern_equiv_apply, Equiv.apply_symm_apply] at h
  exact h.symm
end Bounty
end
section
open scoped Classical
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimePatternAuxPullback
    {H G : Type*} [DecidableEq H] [DecidableEq G] {J ell : ℕ}
    (f : H ↪ G) (P : G → Finset ℕ) (probes : G → Finset (Fin J))
    (r t : Finset H)
    (i : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (f g)) r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes (r.map f) (t.map f)
      (repeatedBigPrimePatternMap f probes r t i))) :
    PhysicalAuxLabels (fun g => P (f g))
      (repeatedBigPrimePatternCut (fun g => probes (f g)) r t i) :=
  fun g j => aux (f g) ⟨j.val, by rw [repeated_big_prime_pattern_map_cut]; exact j.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_kernel_map
    {H G : Type*} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G]
    {J ell : ℕ} (f : H ↪ G) (P : G → Finset ℕ) (V : G → ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset H) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (f g)) r t)
    (source target : RepeatedBigLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes (r.map f) (t.map f)
      (repeatedBigPrimePatternMap f probes r t i))) :
    repeatedBigPrimePatternKernel (fun g => P (f g)) (fun g => V (f g))
      (fun g => probes (f g)) r t hrt Q h
      (fun U : Finset (RepeatedBigFlatIndex H J ell) =>
        primeProductRetainedCells (fun j : U => P (f j.val.1)) (fun j => V (f j.val.1)) h ξ)
      i (fun g => source (f g)) (fun g => target (f g))
      (physicalPrimePatternAuxPullback f P probes r t i aux) =
    repeatedBigPrimePatternKernel P V probes (r.map f) (t.map f) ((Finset.disjoint_map f).mpr hrt)
      Q h (fun U : Finset (RepeatedBigFlatIndex G J ell) =>
        primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ)
      (repeatedBigPrimePatternMap f probes r t i) source target aux := by
  cases i with
  | inl u => rfl
  | inr ab =>
    have hv := repeated_big_prime_pattern_pair_valid (fun g => probes (f g)) r t hrt ab
    exact repeated_big_prime_coefficient_map f P V ab.1.val ab.2.val
      (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 Q h ξ source target aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_kernel_map
    {H G : Type*} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G]
    {J ell : ℕ} (f : H ↪ G) (P : G → Finset ℕ) (V : G → ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset H) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (f g)) r t)
    (L R : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes (r.map f) (t.map f)
      (repeatedBigPrimePatternMap f probes r t i))) :
    physicalRootPrimeKernel (fun g => P (f g)) (fun g => V (f g))
      (fun g => probes (f g)) r t hrt Q h ξ i (fun g => L (f g)) (fun g => R (f g))
      (physicalPrimePatternAuxPullback f P probes r t i aux) =
    physicalRootPrimeKernel P V probes (r.map f) (t.map f) ((Finset.disjoint_map f).mpr hrt)
      Q h ξ (repeatedBigPrimePatternMap f probes r t i) L R aux := by
  unfold physicalRootPrimeKernel
  rw [repeated_big_prime_pattern_map_weight]
  exact congrArg (fun z => repeatedBigPrimePatternWeight (fun g => probes (f g)) r t i * z)
    (repeated_big_prime_pattern_kernel_map f P V probes r t hrt Q h ξ i
      (fun g s => L g s) (fun g s => R g s) aux)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_kernel_equiv
    {H G : Type*} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G]
    {J ell : ℕ} (f : H ↪ G) (P : G → Finset ℕ) (V : G → ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset H) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
    (L R : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes (r.map f) (t.map f) i)) :
    physicalRootPrimeKernel P V probes (r.map f) (t.map f) ((Finset.disjoint_map f).mpr hrt)
      Q h ξ i L R aux =
    physicalRootPrimeKernel (fun g => P (f g)) (fun g => V (f g))
      (fun g => probes (f g)) r t hrt Q h ξ
      ((repeatedBigPrimePatternEquiv f probes r t).symm i)
      (fun g => L (f g)) (fun g => R (f g))
      (fun g j => aux (f g) ⟨j.val, by
        rw [← repeated_big_prime_pattern_equiv_symm_cut]
        exact j.property⟩) := by
  obtain ⟨i, rfl⟩ := repeated_big_prime_pattern_map_surjective f probes r t i
  have hinv : (repeatedBigPrimePatternEquiv f probes r t).symm
      (repeatedBigPrimePatternMap f probes r t i) = i :=
    (repeatedBigPrimePatternEquiv f probes r t).symm_apply_apply i
  have hc
      (u v : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (f g)) r t)
      (huv : u = v)
      (au : PhysicalAuxLabels (fun g => P (f g))
        (repeatedBigPrimePatternCut (fun g => probes (f g)) r t u))
      (av : PhysicalAuxLabels (fun g => P (f g))
        (repeatedBigPrimePatternCut (fun g => probes (f g)) r t v))
      (ha : ∀ g (x : ↥(repeatedBigPrimePatternCut (fun g => probes (f g)) r t u g)),
        au g x = av g ⟨x.val, by rw [← huv]; exact x.property⟩) :
      physicalRootPrimeKernel (fun g => P (f g)) (fun g => V (f g))
        (fun g => probes (f g)) r t hrt Q h ξ u (fun g => L (f g)) (fun g => R (f g)) au =
      physicalRootPrimeKernel (fun g => P (f g)) (fun g => V (f g))
        (fun g => probes (f g)) r t hrt Q h ξ v (fun g => L (f g)) (fun g => R (f g)) av := by
    subst v
    apply congrArg (fun a => physicalRootPrimeKernel (fun g => P (f g)) (fun g => V (f g))
      (fun g => probes (f g)) r t hrt Q h ξ u (fun g => L (f g)) (fun g => R (f g)) a)
    funext g x
    exact ha g x
  refine (physical_root_prime_kernel_map f P V probes r t hrt Q h ξ i L R aux).symm.trans
    (hc i _ hinv.symm _ _ ?_)
  intro g x
  rfl
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_merged_mark_reindex
    {G H : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (small : G → Prop) (e : {g // ¬small g} ≃ H)
    (Ls : PhysicalMarkLists (fun g : {g // small g} => P g.val) J ell)
    (Lb : PhysicalMarkLists (fun g => P (e.symm g).val) J ell) :
    (fun g => ((physicalMarkGroupSplit small P J ell).symm
      (Ls, (physicalMarkGroupReindex e (fun g => P g.val) J ell).symm Lb))
        (e.symm g).val) = Lb := by
  have h := congrArg Prod.snd ((physicalMarkGroupSplit small P J ell).apply_symm_apply
    (Ls, (physicalMarkGroupReindex e (fun g => P g.val) J ell).symm Lb))
  funext g
  exact (congrFun h (e.symm g)).trans
    (congrFun ((physicalMarkGroupReindex e (fun g => P g.val) J ell).apply_symm_apply Lb) g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_merged_aux_reindex
    {G H : Type*} {P : G → Finset ℕ} {J : ℕ}
    (small : G → Prop) (e : {g // ¬small g} ≃ H) (C : G → Finset (Fin J))
    (as : PhysicalAuxLabels (fun g : {g // small g} => P g.val) (fun g => C g.val))
    (ab : PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C (e.symm g).val)) :
    (fun g => ((physicalAuxGroupSplit small P J C).symm
      (as, (physicalAuxGroupReindex e (fun g => P g.val) J (fun g => C g.val)).symm ab))
        (e.symm g).val) = ab := by
  have h := congrArg Prod.snd ((physicalAuxGroupSplit small P J C).apply_symm_apply
    (as, (physicalAuxGroupReindex e (fun g => P g.val) J (fun g => C g.val)).symm ab))
  funext g
  exact (congrFun h (e.symm g)).trans
    (congrFun ((physicalAuxGroupReindex e (fun g => P g.val) J
      (fun g => C g.val)).apply_symm_apply ab) g)
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalReindexedBigEmbedding {G H : Type*}
    (small : G → Prop) (e : {g // ¬small g} ≃ H) : H ↪ G :=
  ⟨fun h => (e.symm h).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_kernel_merged_equiv
    {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ)
    (small : G → Prop) (e : {g // ¬small g} ≃ H)
    (probes : G → Finset (Fin J)) (r t : Finset H) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map (physicalReindexedBigEmbedding small e)) (t.map (physicalReindexedBigEmbedding small e)))
    (Ls Rs : PhysicalMarkLists (fun g : {g // small g} => P g.val) J ell)
    (Lb Rb : PhysicalMarkLists (fun g => P (e.symm g).val) J ell)
    (aSmall : PhysicalAuxLabels (fun g : {g // small g} => P g.val)
      (fun g => repeatedBigPrimePatternCut probes
        (r.map (physicalReindexedBigEmbedding small e)) (t.map (physicalReindexedBigEmbedding small e)) i g.val))
    (aBig : PhysicalAuxLabels (fun g => P (e.symm g).val)
      (fun g => repeatedBigPrimePatternCut probes
        (r.map (physicalReindexedBigEmbedding small e)) (t.map (physicalReindexedBigEmbedding small e)) i
          (e.symm g).val)) :
    let f := physicalReindexedBigEmbedding small e
    let C := repeatedBigPrimePatternCut probes (r.map f) (t.map f) i
    let L := (physicalMarkGroupSplit small P J ell).symm
      (Ls, (physicalMarkGroupReindex e (fun g => P g.val) J ell).symm Lb)
    let R := (physicalMarkGroupSplit small P J ell).symm
      (Rs, (physicalMarkGroupReindex e (fun g => P g.val) J ell).symm Rb)
    let a := (physicalAuxGroupSplit small P J C).symm
      (aSmall, (physicalAuxGroupReindex e (fun g => P g.val) J (fun g => C g.val)).symm aBig)
    physicalRootPrimeKernel P V probes (r.map f) (t.map f) ((Finset.disjoint_map f).mpr hrt)
      Q h ξ i L R a =
    physicalRootPrimeKernel (fun g => P (e.symm g).val) (fun g => V (e.symm g).val)
      (fun g => probes (e.symm g).val) r t hrt Q h ξ
      ((repeatedBigPrimePatternEquiv f probes r t).symm i) Lb Rb
      (fun g j => aBig g ⟨j.val, by
        change j.val ∈ repeatedBigPrimePatternCut probes (r.map f) (t.map f) i (f g)
        rw [← repeated_big_prime_pattern_equiv_symm_cut]
        exact j.property⟩) := by
  dsimp only
  let f := physicalReindexedBigEmbedding small e
  let C := repeatedBigPrimePatternCut probes (r.map f) (t.map f) i
  let L := (physicalMarkGroupSplit small P J ell).symm
    (Ls, (physicalMarkGroupReindex e (fun g => P g.val) J ell).symm Lb)
  let R := (physicalMarkGroupSplit small P J ell).symm
    (Rs, (physicalMarkGroupReindex e (fun g => P g.val) J ell).symm Rb)
  let a := (physicalAuxGroupSplit small P J C).symm
    (aSmall, (physicalAuxGroupReindex e (fun g => P g.val) J (fun g => C g.val)).symm aBig)
  have hm := physical_root_prime_kernel_equiv f P V probes r t hrt Q h ξ i L R a
  have hL : (fun g => L (f g)) = Lb := physical_merged_mark_reindex small e Ls Lb
  have hR : (fun g => R (f g)) = Rb := physical_merged_mark_reindex small e Rs Rb
  rw [hL, hR] at hm
  rw [hm]
  congr 1
  funext g j
  exact congrFun (congrFun (physical_merged_aux_reindex small e C aSmall aBig) g)
    ⟨j.val, by
      change j.val ∈ repeatedBigPrimePatternCut probes (r.map f) (t.map f) i (f g)
      rw [← repeated_big_prime_pattern_equiv_symm_cut]
      exact j.property⟩
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_key_coefficient
    {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (patterns : Finset I)
    (iota : I → RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
      (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex)))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ,
      repeatedBigPrimePatternCut probes
        (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (iota i.val) g.val = ∅)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ) (θ : ℝ)
    (key : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)))
    (Lb Rb : PhysicalMarkLists (fun g => P (reindex.symm g).val) J ell)
    (aBig : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
      (fun g => repeatedBigPrimePatternCut probes
        (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (iota key.2.1.val) (reindex.symm g).val)) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let C := fun i => repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota i)
    let K := fun (time : ℕ) (i : I) (L R : PhysicalMarkLists P J ell)
      (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) L R aux
    let i := key.2.1.val
    let time := n - key.1.val
    let smallPattern := (repeatedBigPrimePatternEquiv f probes r t).symm (iota i)
    let aRestricted : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
      (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t smallPattern) :=
      fun g j => aBig g ⟨j.val, by
        change j.val ∈ repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota i) (f g)
        rw [← repeated_big_prime_pattern_equiv_symm_cut]
        exact j.property⟩
    let kernel := fun L R => physicalRootPrimeKernel
      (fun g => P (reindex.symm g).val) (fun g => V (reindex.symm g).val)
      (fun g => probes (reindex.symm g).val) r t hrt Q h ξ smallPattern L R aRestricted
    let ds := physicalSharedProduct (physicalSharedPrefix key.2.2.1)
    physicalRootKeyCoefficient groups reindex patterns C hC ζ k K θ key Lb Rb aBig =
      (if time % 2 = 0 then (starRingEnd ℂ) (kernel Rb Lb) else kernel Lb Rb) *
        physicalPhase (ζ time i) (ds * physicalD (fun g => C i (reindex.symm g).val) Lb aBig) *
        physicalReturnPhase θ
          (k time i * (ds * physicalD (fun g => C i (reindex.symm g).val) Lb aBig : ℕ)) := by
  dsimp only
  rw [physical_root_key_product_coefficient]
  let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
  let C := fun i => repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota i)
  let aSmall : PhysicalAuxLabels (fun g : ↥groupsᶜ => P g.val)
      (fun g => C key.2.1.val g.val) := physicalEmptyAuxLabels
    (fun g : ↥groupsᶜ => C key.2.1.val g.val) (hC key.2.1)
  have ho := physical_root_prime_kernel_merged_equiv P V (fun g => g ∈ groupsᶜ) reindex
    probes r t hrt Q h ξ (iota key.2.1.val) key.2.2.1 key.2.2.2 Lb Rb aSmall aBig
  have he := physical_root_prime_kernel_merged_equiv P V (fun g => g ∈ groupsᶜ) reindex
    probes r t hrt Q h ξ (iota key.2.1.val) key.2.2.2 key.2.2.1 Rb Lb aSmall aBig
  split_ifs
  · erw [he]
  · erw [ho]
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_active_coefficient_residual
    {S : Type} [Fintype S] {N J ell B : ℕ}
    {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell →
      PhysicalAuxLabels P C → ℂ)
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) :
    let source := physicalMixedRepeatedLabels C s.2
    let targetState := physicalMixedCoefficientTarget C k a s e
    let target := physicalMixedRepeatedLabels C targetState.2
    let ds := physicalSharedProduct (physicalSharedPrefix s.1.2)
    (if repeatedBigAuxAvoids C a source ∧ repeatedBigAuxAvoids C a target
      then (1 : ℂ) else 0) *
      physicalActiveCoefficient C C C 0
        (fun L R aux => K (fun g j => L g j) (fun g j => R g j) aux *
          physicalPhase ζ (ds * physicalD C L aux) *
          physicalReturnPhase θ (k * (ds * physicalD C L aux : ℕ)))
        (fun g => (s.2 g).1) (fun g => (targetState.2 g).1) a =
      K source target a * physicalMixedFullResidualPhase C ζ θ k
        cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) a s e := by
  dsimp only
  let y := physicalMixedCoefficientTarget C k a s e
  by_cases hs : ∀ g, Function.Injective (s.2 g).1
  · by_cases ht : ∀ g, Function.Injective (y.2 g).1
    · let L := physicalActiveMarkLabels C (fun g => (s.2 g).1) hs
      have hstate : physicalFullMemoryState C L (fun g => (s.2 g).2) = s.2 := by
        funext g
        apply Prod.ext
        · funext j
          change (s.2 g).1 ((physicalFullSlotIndex (C g)).symm
            (physicalFullSlotIndex (C g) j)) = (s.2 g).1 j
          rw [Equiv.symm_apply_apply]
        · rfl
      have hD := physical_mixed_shared_D_at_state C (physicalSharedPrefix s.1.2)
        L (fun g => (s.2 g).2) a
      rw [hstate] at hD
      have hsource : (fun g j => L g j) = physicalMixedRepeatedLabels C s.2 := rfl
      have htarget : (fun g j =>
          physicalActiveMarkLabels C (fun g => (y.2 g).1) ht g j) =
          physicalMixedRepeatedLabels C y.2 := rfl
      change _ = K (physicalMixedRepeatedLabels C s.2) (physicalMixedRepeatedLabels C y.2) a * _
      unfold physicalActiveCoefficient
      rw [dif_pos hs, dif_pos ht, physical_phase_zero_frequency, mul_one]
      change _ * (K (fun g j => L g j) _ a * _ * _) = _
      rw [hsource, htarget, ← hD]
      unfold physicalMixedFullResidualPhase
      dsimp only
      rw [physical_mixed_step_factor]
      have hsg : cleanMixedSourceGate s = 1 := if_pos hs
      have htg : cleanMixedTargetGate (fun _ => ∅) y = 1 :=
        if_pos ⟨ht, fun _ _ => Finset.notMem_empty _⟩
      change _ = K _ _ a * (if _ then (starRingEnd ℂ) (cleanMixedSourceGate s) * _ * _ *
        cleanMixedTargetGate (fun _ => ∅) y else 0)
      rw [hsg, htg, map_one, one_mul, mul_one]
      split_ifs <;> simp only [one_mul, zero_mul, mul_zero, mul_assoc]
    · have htg : cleanMixedTargetGate (fun _ => ∅) y = 0 :=
        if_neg (fun h => ht h.1)
      unfold physicalActiveCoefficient
      rw [dif_pos hs, dif_neg ht, mul_zero]
      unfold physicalMixedFullResidualPhase
      dsimp only
      change 0 = _ * (if _ then _ * _ * _ * cleanMixedTargetGate (fun _ => ∅) y else 0)
      rw [htg]
      split_ifs <;> simp only [mul_zero]
  · have hsg : cleanMixedSourceGate s = 0 := if_neg hs
    unfold physicalActiveCoefficient
    rw [dif_neg hs, mul_zero]
    unfold physicalMixedFullResidualPhase
    dsimp only
    rw [hsg, map_zero, zero_mul, zero_mul, zero_mul]
    split_ifs <;> simp only [mul_zero]
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_weighted_local_residual
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (patterns : Finset I)
    (iota : I → RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
      (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex)))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ,
      repeatedBigPrimePatternCut probes
        (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (iota i.val) g.val = ∅)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ) (θ : ℝ)
    (β : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val)) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let C := fun i => repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota i)
    let K := fun (time : ℕ) (i : I) (L R : PhysicalMarkLists P J ell)
      (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) L R aux
    ∀ (j : Fin (n + 1))
      (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
      (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s),
    let cut := fun g => C ev.1.val (reindex.symm g).val
    let target := physicalMixedCoefficientTarget cut (k (n - j.val) ev.1.val) ev.2.1 s ev.2.2
    let W := physicalRootEffectiveEdgeWeight groups reindex patterns C k j s ev hPs hPb hdis V β ρ
    let time := n - j.val
    let smallPattern := (repeatedBigPrimePatternEquiv f probes r t).symm (iota ev.1.val)
    let restrictedAux : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
        (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t smallPattern) :=
      fun g a => ev.2.1 g ⟨a.val, by
        change a.val ∈ repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota ev.1.val) (f g)
        rw [← repeated_big_prime_pattern_equiv_symm_cut]
        exact a.property⟩
    let source := physicalMixedRepeatedLabels cut s.2
    let targetLabels := physicalMixedRepeatedLabels cut target.2
    let kernel := fun L R =>
      repeatedBigPrimePatternWeight (fun g => probes (reindex.symm g).val) r t smallPattern *
      repeatedBigPrimePatternKernel (fun g => P (reindex.symm g).val)
        (fun g => V (reindex.symm g).val) (fun g => probes (reindex.symm g).val)
        r t hrt Q h (fun U : Finset (RepeatedBigFlatIndex (Fin M) J ell) =>
          primeProductRetainedCells (fun a : U => P (reindex.symm a.val.1).val)
            (fun a => V (reindex.symm a.val.1).val) h ξ)
        smallPattern L R restrictedAux
    let signedKernel := if time % 2 = 0 then (starRingEnd ℂ) (kernel targetLabels source)
      else kernel source targetLabels
    (W : ℂ) * physicalRootMixedLocalPhase groups reindex patterns C hC k V ζ K θ β ρ
      hPs hPb hdis (some (.inr j)) (fun _ => ∅) s ev =
      (W : ℂ) * (signedKernel *
        physicalMixedFullResidualPhase cut (ζ time ev.1.val) θ (k time ev.1.val)
          cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) ev.2.1 s ev.2.2) := by
  intro f C K j s ev cut target W
    time smallPattern restrictedAux source targetLabels kernel signedKernel
  let key := physicalRootEdgeKey groups reindex patterns C k j s ev
  have hw := physical_root_mixed_weighted_empty_coefficient groups reindex patterns C hC
    k V ζ K θ β ρ hPs hPb hdis j s ev
  let kernelAll := fun (L R : RepeatedBigLists (fun g => P (reindex.symm g).val) J ell)
      (aux : PhysicalAuxLabels (fun g => P (reindex.symm g).val) cut) =>
    let aRestricted : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
        (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t smallPattern) :=
      fun g a => aux g ⟨a.val, by
        change a.val ∈ repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota ev.1.val) (f g)
        rw [← repeated_big_prime_pattern_equiv_symm_cut]
        exact a.property⟩
    let value := fun L R =>
      repeatedBigPrimePatternWeight (fun g => probes (reindex.symm g).val) r t smallPattern *
      repeatedBigPrimePatternKernel (fun g => P (reindex.symm g).val)
        (fun g => V (reindex.symm g).val) (fun g => probes (reindex.symm g).val)
        r t hrt Q h (fun U : Finset (RepeatedBigFlatIndex (Fin M) J ell) =>
          primeProductRetainedCells (fun a : U => P (reindex.symm a.val.1).val)
            (fun a => V (reindex.symm a.val.1).val) h ξ)
        smallPattern L R aRestricted
    if time % 2 = 0 then (starRingEnd ℂ) (value R L) else value L R
  have hk : physicalRootKeyCoefficient groups reindex patterns C hC ζ k K θ key =
      fun L R aux => kernelAll (fun g a => L g a) (fun g a => R g a) aux *
        physicalPhase (ζ time ev.1.val)
          (physicalSharedProduct (physicalSharedPrefix s.1.2) * physicalD cut L aux) *
        physicalReturnPhase θ (k time ev.1.val *
          (physicalSharedProduct (physicalSharedPrefix s.1.2) * physicalD cut L aux : ℕ)) := by
    funext L R aux
    exact physical_root_prime_key_coefficient groups reindex V probes r t hrt Q h ξ
      patterns iota hC ζ k θ key L R aux
  dsimp only at hw
  rw [hk] at hw
  have hr := physical_mixed_active_coefficient_residual cut
    (ζ time ev.1.val) θ (k time ev.1.val) kernelAll ev.2.1 s ev.2.2
  dsimp only at hr
  rw [hr] at hw
  exact hw
end Bounty
end
section
open scoped Classical
namespace Bounty
section Effective
variable {S K V : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : K → Fin N → Finset (Fin J)) (d : K → PhysicalSharedLists Ps J)
  (k : K → ℤ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_big_weight
    (ω : ∀ key, SharedActiveLabels (fun g => P g)
      (fun g => physicalFullSharedIndices (ell := ell) (C key g)) →
        PhysicalAuxLabels P (C key) → ℝ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
    (key : K) (x : PhysicalFullBoundedState P J ell B)
    (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key))
      (some (.inr key) : Option (V ⊕ K)) x) :
    fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C key g)) B
      (fun _ => PhysicalAuxLabels P (C key))
      (physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
      (physicalFullEdgeD (C key)) (ω key) μ ρ Vb x
      (physicalMixedEffectiveBigEventEquiv hPs hP hdis C d k B
        (some (.inr key) : Option (V ⊕ K)) x e) =
    fullActiveEdgeEventWeight (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (C key g)) B
      (fun _ => PhysicalAuxLabels P (C key))
      (physicalMixedEdgeDelta (C key) (k key) (d key))
      (physicalMixedEdgeD (C key) (d key)) (ω key) μ ρ Vb x e :=
  full_active_parameter_weight _ _ B _ _ _ _ _
    (funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C key) (d key) (k key) c a g)
    (fun c a g p =>
      physical_mixed_dilation_divisibility hPs hP hdis (C key) (d key) c a g p)
    (ω key) μ ρ Vb x e
end Effective
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Action
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
end Action
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_word_weight_effective
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (k : ℕ → I → ℤ) (V : Fin N → ℝ) (q : ℝ)
    (β : (g : Fin M) → P (reindex.symm g).val → ℝ)
    (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val))
    (j : Fin (n + 1))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
    (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s) :
    let shared := fun (i : patterns) g =>
      physicalFullSharedIndices (ell := ell) (C i.val (reindex.symm g).val)
    let aux := fun (i : patterns) =>
      PhysicalAuxLabels (fun g => P (reindex.symm g).val) (fun g => C i.val (reindex.symm g).val)
    let Δ := fun (j : Fin (n + 1)) (i : patterns) =>
      physicalMixedEdgeDelta (Ps := fun g : ↥groupsᶜ => P g.val)
        (P := fun g => P (reindex.symm g).val)
        (ell := ell) (fun g => C i.val (reindex.symm g).val) (k (n-j.val) i.val)
    let D := fun (_ : Fin (n + 1)) (i : patterns) =>
      physicalMixedEdgeD (Ps := fun g : ↥groupsᶜ => P g.val)
        (P := fun g => P (reindex.symm g).val)
        (ell := ell) (fun g => C i.val (reindex.symm g).val)
    let kbig := fun (j : Fin (n + 1)) (i : patterns) =>
      physicalMixedBigStep (P := fun g => P (reindex.symm g).val) (ell := ell)
        (fun g => C i.val (reindex.symm g).val) (k (n-j.val) i.val)
    let weights := fun (i : patterns)
        (_ : SharedActiveLabels (fun g => P (reindex.symm g).val) (shared i)) a =>
      physicalAuxMass (fun g => V (reindex.symm g).val) (fun g => C i.val (reindex.symm g).val) a
    let key : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) :=
      (j, ev.1, s.1.2, ev.2.2.1)
    let cuts := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C z.2.1.val (reindex.symm g).val
    let prefixes := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      physicalSharedPrefix z.2.2.1
    let steps := fun z : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n-z.1.val) z.2.1.val
    let effective := physicalMixedEffectiveBigEventEquiv hPs hPb hdis cuts prefixes steps B
      (some (.inr key) : Option (Fin (n + 2) ⊕ _)) s.2 ⟨ev.2.1, ev.2.2.2.2⟩
    let W := fullActiveEdgeEventWeight (fun g (p : P (reindex.symm g).val) => p.val)
      (fun g => physicalFullSharedIndices (cuts key g)) B
      (fun _ => PhysicalAuxLabels (fun g => P (reindex.symm g).val) (cuts key))
      (physicalFullEdgeDelta (cuts key) (steps key * (physicalSharedProduct (prefixes key) : ℕ)))
      (physicalFullEdgeD (cuts key)) (weights ev.1)
      (fun g p => β g p / V (reindex.symm g).val) ρ
      (fun g => V (reindex.symm g).val) s.2 effective
    physicalMixedWordWeight
      (Ps := fun g : ↥groupsᶜ => P g.val) (J := J) (ell := ell)
      (fun g (p : P (reindex.symm g).val) => p.val) shared B aux Δ D kbig
      weights (fun g p => β g p / V (reindex.symm g).val) retention ρ
      (fun g => V (reindex.symm g).val) (fun g : ↥groupsᶜ => V g.val) (fun _ => q)
      (some (.inr j)) s ev =
    physicalMixedSmallWeight (V := Fin (n + 2))
      (fun g (p : P (reindex.symm g).val) => p.val) shared B aux Δ D kbig
      (fun g : ↥groupsᶜ => V g.val) (fun _ => q) (some (.inr j)) s ev * W := by
  intro shared aux Δ D kbig weights key cuts prefixes steps effective W
  have hf := physical_mixed_word_edge_weight_factor
    (Ps := fun g : ↥groupsᶜ => P g.val) (J := J) (ell := ell)
    (fun g (p : P (reindex.symm g).val) => p.val) shared B aux Δ D kbig
    (fun g : ↥groupsᶜ => V g.val) (fun _ => q)
    weights (fun g p => β g p / V (reindex.symm g).val) retention ρ
    (fun g => V (reindex.symm g).val) j s ev
  apply hf.trans
  congr 1
  exact (physical_mixed_effective_big_weight hPs hPb hdis cuts prefixes steps B
    (fun z _ a => physicalAuxMass (fun g => V (reindex.symm g).val) (cuts z) a)
    (fun g p => β g p / V (reindex.symm g).val) ρ
    (fun g => V (reindex.symm g).val) key s.2
    (show FullPermutationMixedEvent _ _ B _ _ _
      (some (.inr key) : Option (Fin (n + 2) ⊕ _)) s.2 from
        ⟨ev.2.1, ev.2.2.2.2⟩)).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (β : (g : Fin M) → P (reindex.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootOriginalWeight :=
  physicalMixedWordWeight (Ps := fun g : ↥groupsᶜ => P g.val) (ell := ell)
    (fun g (p : P (reindex.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (reindex.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (reindex.symm g).val)
      (fun g => C i.val (reindex.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta
      (fun g => C i.val (reindex.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD
      (fun g => C i.val (reindex.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep
      (fun g => C i.val (reindex.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ a => physicalAuxMass (fun g => V (reindex.symm g).val)
      (fun g => C i.val (reindex.symm g).val) a)
    (fun g p => β g p / V (reindex.symm g).val) retention ρ
    (fun g => V (reindex.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootOriginalSmallWeight :=
  physicalMixedSmallWeight (Ps := fun g : ↥groupsᶜ => P g.val) (ell := ell) (V := Fin (n + 2))
    (fun g (p : P (reindex.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (reindex.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (reindex.symm g).val)
      (fun g => C i.val (reindex.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta
      (fun g => C i.val (reindex.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD
      (fun g => C i.val (reindex.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep
      (fun g => C i.val (reindex.symm g).val) (k (n - j.val) i.val))
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
variable [∀ g (p : P (reindex.symm g).val), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootOriginalRow
    (phase : ∀ tag s, PhysicalRootMixedEvent groups reindex patterns C k tag s → ℂ) :=
  physicalMixedWordRow
    (fun g (p : P (reindex.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (reindex.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (reindex.symm g).val)
      (fun g => C i.val (reindex.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta
      (fun g => C i.val (reindex.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD
      (fun g => C i.val (reindex.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep
      (fun g => C i.val (reindex.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ a => physicalAuxMass (fun g => V (reindex.symm g).val)
      (fun g => C i.val (reindex.symm g).val) a)
    (fun g p => β g p / V (reindex.symm g).val) retention ρ
    (fun g => V (reindex.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) phase
variable (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g (p : P (reindex.symm g).val), NeZero p.val] in
theorem physical_root_original_edge_weight_factor
    (j : Fin (n + 1))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
    (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s) :
    physicalRootOriginalWeight groups reindex patterns C k V q β retention ρ
      (some (.inr j)) s ev =
    physicalRootOriginalSmallWeight groups reindex patterns C k V q (some (.inr j)) s ev *
      physicalRootEffectiveEdgeWeight groups reindex patterns C k j s ev hPs hPb hdis V β ρ :=
  physical_root_mixed_word_weight_effective groups reindex patterns C k V q β retention ρ
    hPs hPb hdis j s ev
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_original_edge_row_congr
    (φ ψ : ∀ tag s, PhysicalRootMixedEvent groups reindex patterns C k tag s → ℂ)
    (j : Fin (n + 1))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
    (hphase : ∀ ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s,
      (physicalRootEffectiveEdgeWeight groups reindex patterns C k j s ev hPs hPb hdis V β ρ : ℂ) *
        φ (some (.inr j)) s ev =
      (physicalRootEffectiveEdgeWeight groups reindex patterns C k j s ev hPs hPb hdis V β ρ : ℂ) *
        ψ (some (.inr j)) s ev)
    (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ) :
    physicalRootOriginalRow groups reindex patterns C k V q β retention ρ φ (some (.inr j)) F s =
    physicalRootOriginalRow groups reindex patterns C k V q β retention ρ ψ (some (.inr j)) F s := by
  unfold physicalRootOriginalRow physicalMixedWordRow finiteLocalPhasedRow
  apply Finset.sum_congr rfl
  intro ev _
  change (physicalRootOriginalWeight groups reindex patterns C k V q β retention ρ
      (some (.inr j)) s ev : ℂ) * φ (some (.inr j)) s ev * _ =
    (physicalRootOriginalWeight groups reindex patterns C k V q β retention ρ
      (some (.inr j)) s ev : ℂ) * ψ (some (.inr j)) s ev * _
  rw [physical_root_original_edge_weight_factor groups reindex patterns C k V q β retention ρ
    hPs hPb hdis j s ev]
  simp only [Complex.ofReal_mul, mul_assoc]
  rw [← mul_assoc _ (φ (some (.inr j)) s ev), hphase ev,
    mul_assoc _ (ψ (some (.inr j)) s ev)]
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPrimeRowPhase
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (patterns : Finset I)
    (iota : I → RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
      (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex)))
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ) (θ : ℝ) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let C := fun i => repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota i)
    ∀ tag s, PhysicalRootMixedEvent (P := P) (ell := ell) (n := n) (B := B)
      groups reindex patterns C k tag s → ℂ := by
  intro f C tag s ev
  cases tag with
  | none => exact 1
  | some tag =>
    cases tag with
    | inl v => exact 1
    | inr j =>
      exact
        let cut := fun g => C ev.1.val (reindex.symm g).val
        let target := physicalMixedCoefficientTarget cut (k (n - j.val) ev.1.val) ev.2.1 s ev.2.2
        let time := n - j.val
        let smallPattern := (repeatedBigPrimePatternEquiv f probes r t).symm (iota ev.1.val)
        let restrictedAux : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
            (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t smallPattern) :=
          fun g a => ev.2.1 g ⟨a.val, by
            change a.val ∈ repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota ev.1.val) (f g)
            rw [← repeated_big_prime_pattern_equiv_symm_cut]
            exact a.property⟩
        let source := physicalMixedRepeatedLabels cut s.2
        let targetLabels := physicalMixedRepeatedLabels cut target.2
        let kernel := fun L R =>
          repeatedBigPrimePatternWeight (fun g => probes (reindex.symm g).val) r t smallPattern *
          repeatedBigPrimePatternKernel (fun g => P (reindex.symm g).val)
            (fun g => V (reindex.symm g).val) (fun g => probes (reindex.symm g).val)
            r t hrt Q h (fun U : Finset (RepeatedBigFlatIndex (Fin M) J ell) =>
              primeProductRetainedCells (fun a : U => P (reindex.symm a.val.1).val)
                (fun a => V (reindex.symm a.val.1).val) h ξ)
            smallPattern L R restrictedAux
        let signedKernel := if time % 2 = 0 then (starRingEnd ℂ) (kernel targetLabels source)
          else kernel source targetLabels
        signedKernel * physicalMixedFullResidualPhase cut (ζ time ev.1.val) θ (k time ev.1.val)
          cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) ev.2.1 s ev.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_row_phase_weighted
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (patterns : Finset I)
    (iota : I → RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
      (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex)))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ,
      repeatedBigPrimePatternCut probes
        (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (iota i.val) g.val = ∅)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ) (θ : ℝ)
    (β : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val)) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let C := fun i => repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota i)
    let K := fun (time : ℕ) (i : I) (L R : PhysicalMarkLists P J ell)
      (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) L R aux
    ∀ (j : Fin (n + 1))
      (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex)
      (ev : PhysicalRootMixedEvent groups reindex patterns C k (some (.inr j)) s),
    let W := physicalRootEffectiveEdgeWeight groups reindex patterns C k j s ev hPs hPb hdis V β ρ
    (W : ℂ) * physicalRootMixedLocalPhase groups reindex patterns C hC k V ζ K θ β ρ
      hPs hPb hdis (some (.inr j)) (fun _ => ∅) s ev =
    (W : ℂ) * physicalRootPrimeRowPhase groups reindex V probes r t hrt Q h ξ patterns iota
      ζ k θ (some (.inr j)) s ev := by
  intro f C K j s ev W
  exact physical_root_prime_weighted_local_residual groups reindex V probes r t hrt Q h ξ
    patterns iota hC ζ k θ β ρ hPs hPb hdis j s ev
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_edge_row_phase
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (patterns : Finset I)
    (iota : I → RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
      (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex)))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ,
      repeatedBigPrimePatternCut probes
        (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (iota i.val) g.val = ∅)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ) (θ : ℝ)
    (β : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val))
    [∀ g (p : P (reindex.symm g).val), NeZero p.val]
    (q : ℝ) (retention : Fin (n + 2) → ℝ) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let C := fun i => repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota i)
    let K := fun (time : ℕ) (i : I) (L R : PhysicalMarkLists P J ell)
      (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) L R aux
    ∀ (decoration : ∀ tag s, PhysicalRootMixedEvent groups reindex patterns C k tag s → ℂ)
      (j : Fin (n + 1))
      (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ)
      (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex),
    physicalRootOriginalRow groups reindex patterns C k V q β retention ρ
      (fun tag y ev => physicalRootMixedLocalPhase groups reindex patterns C hC k V ζ K θ β ρ
        hPs hPb hdis tag (fun _ => ∅) y ev * decoration tag y ev) (some (.inr j)) F s =
    physicalRootOriginalRow groups reindex patterns C k V q β retention ρ
      (fun tag y ev => physicalRootPrimeRowPhase groups reindex V probes r t hrt Q h ξ
        patterns iota ζ k θ tag y ev * decoration tag y ev) (some (.inr j)) F s := by
  intro f C K decoration j F s
  apply physical_root_original_edge_row_congr groups reindex patterns C k V q β retention ρ
    hPs hPb hdis
  intro ev
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (fun z => z * decoration (some (.inr j)) s ev)
    (physical_root_prime_row_phase_weighted groups reindex V probes r t hrt Q h ξ
      patterns iota hC ζ k θ β ρ hPs hPb hdis j s ev)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_original_edge_row_eq_actions
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
    (V : Fin N → ℝ) (q : ℝ) (β : (g : Fin M) → P (reindex.symm g).val → ℝ)
    (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
    [∀ g (p : P (reindex.symm g).val), NeZero p.val]
    (φ : ∀ tag s, PhysicalRootMixedEvent (P := P) (ell := ell) (n := n) (B := B)
      groups reindex patterns C k tag s → ℂ)
    (baseline : (g : Fin M) → P (reindex.symm g).val → ℝ)
    (hμ : ∀ g p, β g p / V (reindex.symm g).val =
      tiltedPhysicalBirthLaw (P := fun g => P (reindex.symm g).val)
        (fun g => V (reindex.symm g).val) g (baseline g) p)
    (j : Fin (n + 1))
    (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B)
      groups reindex → ℂ)
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B)
      groups reindex) :
    physicalRootOriginalRow groups reindex patterns C k V q β retention ρ φ
      (some (.inr j)) F s =
    ∑ i : patterns,
      physicalMixedCoefficientAction (fun g => C i.val (reindex.symm g).val)
        (k (n-j.val) i.val) (fun g => V (reindex.symm g).val) baseline ρ
        (fun a : ↥groupsᶜ => V a.val) q (fun _ => ∅)
        (fun a y ev => φ (some (.inr j)) y ⟨i,a,ev⟩) F s := by
  unfold physicalRootOriginalRow
  rw [physical_mixed_word_row_edge]
  have hμfun : (fun g p => β g p / V (reindex.symm g).val) =
      (fun g => tiltedPhysicalBirthLaw (P := fun g => P (reindex.symm g).val)
        (fun g => V (reindex.symm g).val) g
        (baseline g)) := by
    funext g p
    exact hμ g p
  rw [hμfun]
  simp only [physicalMixedCoefficientAction, Finset.notMem_empty, not_false_eq_true,
    forall_true_iff, if_true]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_tilted_birth_law {G : Type*} {P : G → Finset ℕ}
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) :
    ∀ g (p : P g), ((p.val : ℝ)*baseline g p)⁻¹ / V g =
      tiltedPhysicalBirthLaw V g (baseline g) p := by
  intro g p
  unfold tiltedPhysicalBirthLaw physicalLabelLaw
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_edge_row_eq_actions
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (patterns : Finset I)
    (iota : I → RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
      (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex)))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ,
      repeatedBigPrimePatternCut probes
        (r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex))
        (iota i.val) g.val = ∅)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ) (θ : ℝ)
    (baseline : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val))
    [∀ g (p : P (reindex.symm g).val), NeZero p.val]
    (q : ℝ) (retention : Fin (n + 2) → ℝ) :
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let C := fun i => repeatedBigPrimePatternCut probes (r.map f) (t.map f) (iota i)
    let K := fun (time : ℕ) (i : I) (L R : PhysicalMarkLists P J ell)
      (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ (iota i) L R aux
    ∀ (decoration : ∀ tag s, PhysicalRootMixedEvent groups reindex patterns C k tag s → ℂ)
      (j : Fin (n + 1))
      (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ)
      (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex),
    physicalRootOriginalRow groups reindex patterns C k V q β retention ρ
      (fun tag y ev => physicalRootMixedLocalPhase groups reindex patterns C hC k V ζ K θ β ρ
        hPs hPb hdis tag (fun _ => ∅) y ev * decoration tag y ev) (some (.inr j)) F s =
    ∑ i : patterns,
      physicalMixedCoefficientAction (fun g => C i.val (reindex.symm g).val)
        (k (n-j.val) i.val) (fun g => V (reindex.symm g).val) baseline ρ
        (fun a : ↥groupsᶜ => V a.val) q (fun _ => ∅)
        (fun a y ev => physicalRootPrimeRowPhase groups reindex V probes r t hrt Q h ξ
          patterns iota ζ k θ (some (.inr j)) y ⟨i,a,ev⟩ *
          decoration (some (.inr j)) y ⟨i,a,ev⟩) F s := by
  intro β f C K decoration j F s
  exact (physical_root_prime_edge_row_phase groups reindex V probes r t hrt Q h ξ
    patterns iota hC ζ k θ β ρ hPs hPb hdis q retention decoration j F s).trans
      (physical_root_original_edge_row_eq_actions groups reindex patterns C k V q β retention ρ
        (fun tag y ev => physicalRootPrimeRowPhase groups reindex V probes r t hrt Q h ξ
          patterns iota ζ k θ tag y ev * decoration tag y ev)
        baseline (physical_root_tilted_birth_law (P := fun g => P (reindex.symm g).val)
          (fun g => V (reindex.symm g).val) baseline) j F s)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPrimeFullPatternEquiv
    {N M J ell : ℕ} (groups : Finset (Fin N))
    (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (probes : Fin N → Finset (Fin J)) (r t : Finset (Fin M)) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (reindex.symm g).val) r t ≃
      ↥(univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))) := by
  intro f
  let e := repeatedBigPrimePatternEquiv (ell := ell) f probes r t
  exact
    { toFun := fun i => ⟨e i, mem_univ _⟩
      invFun := fun i => e.symm i.val
      left_inv := fun i => e.symm_apply_apply i
      right_inv := fun i => Subtype.ext (e.apply_symm_apply i.val) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_full_pattern_cut
    {N M J ell : ℕ} (groups : Finset (Fin N))
    (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (probes : Fin N → Finset (Fin J)) (r t : Finset (Fin M))
    (i : RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (reindex.symm g).val) r t) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    (fun g => repeatedBigPrimePatternCut probes (r.map f) (t.map f)
      (physicalRootPrimeFullPatternEquiv groups reindex probes r t i).val (reindex.symm g).val) =
      repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t i := by
  intro f
  funext g
  exact repeated_big_prime_pattern_map_cut f probes r t i g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_full_pattern_small_cut
    {N M J ell : ℕ} (groups : Finset (Fin N))
    (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (probes : Fin N → Finset (Fin J)) (r t : Finset (Fin M)) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    ∀ (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
      (g : ↥groupsᶜ), repeatedBigPrimePatternCut probes (r.map f) (t.map f) i g.val = ∅ := by
  intro f i g
  have hg : g.val ∉ Set.range f := by
    rintro ⟨j, hj⟩
    apply (reindex.symm j).property
    change f j ∈ groupsᶜ
    rw [hj]
    exact g.property
  have h := repeated_big_prime_pattern_map_cut_outside f probes r t
    ((repeatedBigPrimePatternEquiv f probes r t).symm i) g.val hg
  rw [← repeated_big_prime_pattern_equiv_apply, Equiv.apply_symm_apply] at h
  exact h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aux_index_value_congr
    {I G : Type} {P : G → Finset ℕ} {J : ℕ}
    (cuts : I → G → Finset (Fin J))
    (F : ∀ i, PhysicalAuxLabels P (cuts i) → ℂ)
    {i j : I} (hij : i = j)
    (a : PhysicalAuxLabels P (cuts i)) (b : PhysicalAuxLabels P (cuts j))
    (hab : ∀ g (x : cuts i g), a g x = b g ⟨x.val, by rw [← hij]; exact x.property⟩) :
    F i a = F j b := by
  subst j
  apply congrArg (F i)
  funext g x
  exact hab g x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_baseForm_prime_phase
    {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ) (j : Fin (n + 1))
    (i : RepeatedBigPrimePatternIndex (ell := ell)
      (fun g => probes (reindex.symm g).val) r t) :
    let emb := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let index := physicalRootPrimeFullPatternEquiv (ell := ell) groups reindex probes r t
    let oldCut := fun g => repeatedBigPrimePatternCut probes (r.map emb) (t.map emb)
      (index i).val (reindex.symm g).val
    let baseFormCut := repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t i
    let hcut : oldCut = baseFormCut := physical_root_prime_full_pattern_cut groups reindex probes r t i
    let kernel := fun L R (a : PhysicalAuxLabels (fun g => P (reindex.symm g).val) baseFormCut) =>
      let value := fun L R =>
        repeatedBigPrimePatternWeight (fun g => probes (reindex.symm g).val) r t i *
        repeatedBigPrimePatternKernel (fun g => P (reindex.symm g).val)
          (fun g => V (reindex.symm g).val) (fun g => probes (reindex.symm g).val)
          r t hrt Q h (fun U : Finset (RepeatedBigFlatIndex (Fin M) J ell) =>
            primeProductRetainedCells (fun z : U => P (reindex.symm z.val.1).val)
              (fun z => V (reindex.symm z.val.1).val) h ξ) i L R a
      if (n - j.val) % 2 = 0 then (starRingEnd ℂ) (value R L) else value L R
    ∀ (decoration : ∀ a
      (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex),
      PhysicalMixedCoefficientEvent oldCut (k (n - j.val)) a s → ℂ),
    physicalMixedPhaseCutTransport hcut (k (n - j.val))
      (fun a s e => physicalRootPrimeRowPhase (P := P) (ell := ell) (n := n) (B := B)
        groups reindex V probes r t hrt Q h ξ univ id
        (fun time _ => ζ time) (fun time _ => k time) θ (some (.inr j)) s ⟨index i, a, e⟩ *
        decoration a s e) =
    fun a s e =>
      kernel (physicalMixedRepeatedLabels baseFormCut s.2)
        (physicalMixedRepeatedLabels baseFormCut
          (physicalMixedCoefficientTarget baseFormCut (k (n - j.val)) a s e).2) a *
      physicalMixedFullResidualPhase baseFormCut (ζ (n - j.val)) θ (k (n - j.val))
        cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) a s e *
      physicalMixedPhaseCutTransport hcut (k (n - j.val)) decoration a s e := by
  intro emb index oldCut baseFormCut hcut kernel decoration
  let base := fun (p : RepeatedBigPrimePatternIndex (ell := ell)
      (fun g => probes (reindex.symm g).val) r t) L R
      (a : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
        (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t p)) =>
    repeatedBigPrimePatternWeight (fun g => probes (reindex.symm g).val) r t p *
    repeatedBigPrimePatternKernel (fun g => P (reindex.symm g).val)
      (fun g => V (reindex.symm g).val) (fun g => probes (reindex.symm g).val)
      r t hrt Q h (fun U : Finset (RepeatedBigFlatIndex (Fin M) J ell) =>
        primeProductRetainedCells (fun z : U => P (reindex.symm z.val.1).val)
          (fun z => V (reindex.symm z.val.1).val) h ξ) p L R a
  have hphase :
      (fun a s e => physicalRootPrimeRowPhase (P := P) (ell := ell) (n := n) (B := B)
        groups reindex V probes r t hrt Q h ξ univ id
        (fun time _ => ζ time) (fun time _ => k time) θ (some (.inr j)) s ⟨index i, a, e⟩ *
        decoration a s e) =
      (fun a s e => kernel (physicalMixedRepeatedLabels oldCut s.2)
        (physicalMixedRepeatedLabels oldCut
          (physicalMixedCoefficientTarget oldCut (k (n - j.val)) a s e).2)
        (physicalAuxCutTransport hcut a) *
        physicalMixedFullResidualPhase oldCut (ζ (n - j.val)) θ (k (n - j.val))
          cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) a s e * decoration a s e) := by
    funext a s e
    let p := (repeatedBigPrimePatternEquiv emb probes r t).symm (index i).val
    have hp : p = i := (repeatedBigPrimePatternEquiv emb probes r t).symm_apply_apply i
    let a' : PhysicalAuxLabels (fun g => P (reindex.symm g).val)
        (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t p) :=
      fun g x => a g ⟨x.val, by
        change x.val ∈ repeatedBigPrimePatternCut probes (r.map emb) (t.map emb) (index i).val (emb g)
        rw [← repeated_big_prime_pattern_equiv_symm_cut]
        exact x.property⟩
    have hb (L R : RepeatedBigLists (fun g => P (reindex.symm g).val) J ell) :
        base p L R a' = base i L R (physicalAuxCutTransport hcut a) := by
      apply aux_index_value_congr
        (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t)
        (fun p a => base p L R a) hp a' (physicalAuxCutTransport hcut a)
      intro g x
      rw [physical_aux_cut_transport_apply]
    let L := physicalMixedRepeatedLabels oldCut s.2
    let R := physicalMixedRepeatedLabels oldCut
      (physicalMixedCoefficientTarget oldCut (k (n - j.val)) a s e).2
    have hsigned :
        (if (n - j.val) % 2 = 0 then (starRingEnd ℂ) (base p R L a') else base p L R a') =
        kernel L R (physicalAuxCutTransport hcut a) := by
      dsimp only [kernel]
      split_ifs
      · exact congrArg (starRingEnd ℂ) (hb R L)
      · exact hb L R
    exact congrArg (fun z => z *
      physicalMixedFullResidualPhase oldCut (ζ (n - j.val)) θ (k (n - j.val))
        cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) a s e * decoration a s e) hsigned
  exact (congrArg (physicalMixedPhaseCutTransport hcut (k (n - j.val))) hphase).trans
    (physical_mixed_phase_cut_transport_kernel_residual hcut kernel (ζ (n - j.val)) θ
      (k (n - j.val)) cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) decoration)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
end
end

import Conjectures.Erdos.P1057.Part064

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open scoped Classical
namespace Bounty
section Factor
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ z : PhysicalPrime P, NeZero z.2.val] in
theorem physical_root_effective_phase_factor
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalEffectivePlannedBigPath (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) :
    physicalRootEffectivePhase groups e patterns C hC k pl V q ζ K r θ β ρ x path =
    physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalGroupResidueVector r) pl.1 pl.2 x path *
    physicalRootEffectiveRemainder groups e patterns C hC k pl V ζ K θ β ρ x path := by
  unfold physicalRootEffectivePhase physicalRootEffectiveRemainder
  dsimp only
  ring
end Factor
end Bounty
end
section
open scoped Classical
namespace Bounty
section Geometry
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalRootMixedState :=
  PhysicalMixedWordState (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell)
    (M := fun _ : Fin M => J + ell) (fun g (p : P (e.symm g).val) => p.val) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalRootMixedEvent (tag : Option (Fin (n + 2) ⊕ Fin (n + 1)))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e) :=
  PhysicalMixedWordEvent (Ps := fun s : ↥groupsᶜ => P s.val) (ell := ell)
    (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) tag s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedTarget (tag : Option (Fin (n + 2) ⊕ Fin (n + 1)))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (event : PhysicalRootMixedEvent groups e patterns C k tag s) :=
  physicalMixedWordTarget (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val)) tag s event
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalRootMixedPath
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e) :=
  FiniteEventPath (PhysicalRootMixedEvent groups e patterns C k)
    (physicalRootMixedTarget groups e patterns C k) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalRootPlannedPath (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :=
  PhysicalMixedPlannedBigPath (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedPackingEquiv
    (r : PhysicalResidues (fun s : ↥groupsᶜ => P s.val))
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :=
  physicalMixedPathPackingEquiv (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) r L x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlannedEffectiveEquiv
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :=
  physicalMixedEffectiveBigPathEquiv
    (Ps := fun s : ↥groupsᶜ => P s.val) (P := fun g : Fin M => P (e.symm g).val)
    (J := J) (ell := ell) hPs hPb hdis
    (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val)
    (fun key => physicalSharedPrefix key.2.2.1)
    (fun key => k (n - key.1.val) key.2.1.val) B
    (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2) x
end Geometry
end Bounty
end
section
open Finset Classical
namespace Bounty
section Sum
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
end Sum
end Bounty
end
section
open scoped Classical
namespace Bounty
section Factor
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlannedRemainder
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalRootPlannedPath groups e patterns C k pl x) : ℂ :=
  physicalRootEffectiveRemainder groups e patterns C hC k pl V ζ K θ β ρ x
    (physicalRootPlannedEffectiveEquiv groups e patterns C k hPs hPb hdis pl x path)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ z : PhysicalPrime P, NeZero z.2.val] in
theorem physical_root_planned_phase_factor
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalRootPlannedPath groups e patterns C k pl x) :
    physicalRootEffectivePhase groups e patterns C hC k pl V q ζ K r θ β ρ x
      (physicalRootPlannedEffectiveEquiv groups e patterns C k hPs hPb hdis pl x path) =
    (physicalMixedPlanSmallFactor (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalGroupResidueVector r) pl.1 pl.2 x path : ℂ) *
    physicalRootPlannedRemainder groups e patterns C hC k pl V ζ K θ β ρ hPs hPb hdis x path := by
  have h := physical_mixed_plan_small_factor_effective (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B hPs hPb hdis
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physicalGroupResidueVector r) pl.1 pl.2 x path
  rw [physical_root_effective_phase_factor]
  exact congrArg (fun z : ℂ => z * physicalRootPlannedRemainder groups e patterns C hC k pl V ζ K θ β ρ hPs hPb hdis x path) h.symm
end Factor
end Bounty
end
section
open scoped Classical
namespace Bounty
section Phase
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedPhase
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s) : ℂ :=
  let z := physicalRootMixedPackingEquiv groups e patterns C k s.1.1 s.1.2 s.2 path
  physicalRootPlannedRemainder groups e patterns C hC k (s.1.2, z.1)
    V ζ K θ β ρ hPs hPb hdis s.2 z.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ z : PhysicalPrime P, NeZero z.2.val] in
theorem physical_root_mixed_phase_pack
    (r0 : PhysicalResidues (fun t : ↥groupsᶜ => P t.val))
    (L : PhysicalMarkLists (fun t : ↥groupsᶜ => P t.val) J ell)
    (sp : PhysicalMixedSmallPlan (Ps := (fun t : ↥groupsᶜ => P t.val)) (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalRootPlannedPath groups e patterns C k (L, sp) x) :
    physicalRootMixedPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis ((r0, L), x)
      ((physicalRootMixedPackingEquiv groups e patterns C k r0 L x).symm ⟨sp, path⟩) =
    physicalRootPlannedRemainder groups e patterns C hC k (L, sp)
      V ζ K θ β ρ hPs hPb hdis x path := by
  unfold physicalRootMixedPhase
  have h := (physicalRootMixedPackingEquiv groups e patterns C k r0 L x).apply_symm_apply ⟨sp, path⟩
  exact congrArg (fun z : Σ sp : PhysicalMixedSmallPlan
      (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))),
      PhysicalRootPlannedPath groups e patterns C k (L, sp) x =>
    physicalRootPlannedRemainder groups e patterns C hC k (L, z.1)
      V ζ K θ β ρ hPs hPb hdis x z.2) h
end Phase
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedAction
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  physicalMixedWordPathAction (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physicalRootMixedPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis)
    (fun s => f s.2) ((physicalGroupResidueVector r, L), x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_action_eq_plan_sum
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  physicalRootMixedAction groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis f L x =
  ∑ sp : PhysicalMixedSmallPlan (Ps := (fun s : ↥groupsᶜ => P s.val)) (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))),
    physicalRootEffectivePathSum groups e patterns C hC k (L, sp) V q ζ K r θ β retention ρ f x := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  unfold physicalRootMixedAction
  dsimp only
  erw [physical_mixed_paths_eq_original_big_paths]
  apply sum_congr rfl
  intro sp _
  rw [physical_root_effective_eq_planned_action groups e patterns C hC k (L, sp)
    V q ζ K r θ β retention ρ hPs hPb hdis f x]
  unfold physicalMixedPlannedBigAction fullPermutationMixedPathAction finiteEventPathAction
  apply sum_congr rfl
  intro path _
  dsimp only
  have hp := physical_root_mixed_phase_pack groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis
    (physicalGroupResidueVector r) L sp x path
  have ht := physical_mixed_planned_big_terminal (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (physicalGroupResidueVector r) L sp x path
  have hf := physical_root_planned_phase_factor groups e patterns C hC k (L, sp)
    V q ζ K r θ β ρ hPs hPb hdis x path
  erw [hp, ht, hf]
  dsimp only [physicalMixedPlannedBigTerminal]
  ring
end Action
end Bounty
end
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem direct_filtered_rows_weighted_fiber
    {D K X : Type*} (E : K → X → Type*) [∀ k x, Fintype (E k x)]
    (target : ∀ k x, E k x → X) (phase : ∀ k x, E k x → ℂ)
    (weight : ∀ k x, E k x → ℝ) (allowed : D → ∀ k x, E k x → Prop)
    (S : Finset D) (w : D → ℂ) (ks : List K) (F : X → ℂ) (x : X) :
    (∑ d ∈ S, w d * finiteOperatorListAction
      (finiteLocalPhasedRow E target
        (fun k x e => if allowed d k x e then phase k x e else 0) weight) ks F x) =
    finiteEventPathAction E target weight ks
      (fun x p => (∑ d ∈ S, if finiteEventPathAllowed E target (allowed d) ks x p
        then w d else 0) * finiteEventLocalPhase E target phase ks x p) F x := by
  simp_rw [finite_phased_rows_eq_event_paths]
  unfold finiteEventPathAction
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [finite_event_local_phase_filter]
  split_ifs <;> ring
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → P g → ℝ) (V : Fin N → ℝ) (ρ : ℝ)
  (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) →
      PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_direct_selected_history_rows
    (d : PhysicalSelectedData P ell C)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hencode : ∀ i, PhysicalMarkRowEncoding C
      (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
    (steps : ℕ)
    (F : FullMixedLedgerState (fun g (p : P g) => p.val)
      (M := fun _ => J + ell) B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    let _ : ∀ i x, Fintype (PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
      C k (physicalSelectedFineTag n i) x) :=
      fun i x => physicalFullLedgerEventFintype C k (physicalSelectedFineTag n i) x
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C d.1 d.2.1 d.2.2.1 d.2.2.2 k β V ρ hV ω retention)
      steps (F ∘ physicalBoundedMarkEncode (cut steps)) s =
    finiteOperatorListAction
      (finiteLocalPhasedRow
        (fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
          C k (physicalSelectedFineTag n i))
        (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
        (fun i x e => if physicalSelectedFineTraceTest C d.1 d.2.1 d.2.2.1 d.2.2.2 cut i
            (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut i x e)
          then physicalFullLedgerEventPhase C k ω β ρ V (physicalSelectedFineTag n i) x e
          else 0)
        (fun i => physicalFullLedgerEventWeight C k ω β retention ρ V
          (physicalSelectedFineTag n i)))
      (List.range steps) F (physicalBoundedMarkEncode (cut 0) s) := by
  let _ : ∀ i x, Fintype (PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
      C k (physicalSelectedFineTag n i) x) :=
    fun i x => physicalFullLedgerEventFintype C k (physicalSelectedFineTag n i) x
  rw [physical_selected_fine_history_intertwines C d.1 d.2.1 d.2.2.1 d.2.2.2
    k β V ρ hV ω retention hP hdis cut hencode steps F]
  dsimp only [Function.comp_apply]
  rw [finite_row_composition_eq_operator_list]
  congr 1
  funext i F x
  unfold physicalSelectedFineFullRow physicalFullObservedRow fullMixedObservedRow
    finiteLocalPhasedRow
  apply Finset.sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _
    unfold physicalSelectedFineTraceTest physicalFullTraceObservation
      physicalFullLedgerEventPhase physicalFullLedgerEventWeight physicalFullLedgerEventTarget
    dsimp only
    split_ifs <;> simp only [mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_direct_selected_weighted_fiber
    (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hencode : ∀ i, PhysicalMarkRowEncoding C
      (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
    (steps : ℕ)
    (F : FullMixedLedgerState (fun g (p : P g) => p.val)
      (M := fun _ => J + ell) B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    let _ : ∀ i x, Fintype (PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
      C k (physicalSelectedFineTag n i) x) :=
      fun i x => physicalFullLedgerEventFintype C k (physicalSelectedFineTag n i) x
    (∑ d ∈ S, w d * finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C d.1 d.2.1 d.2.2.1 d.2.2.2 k β V ρ hV ω retention)
      steps (F ∘ physicalBoundedMarkEncode (cut steps)) s) =
    finiteEventPathAction
      (fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
        C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventWeight C k ω β retention ρ V (physicalSelectedFineTag n i))
      (List.range steps)
      (fun x p => (∑ d ∈ S,
        if finiteEventPathAllowed
          (fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
            C k (physicalSelectedFineTag n i))
          (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
          (fun i x e => physicalSelectedFineTraceTest C d.1 d.2.1 d.2.2.1 d.2.2.2 cut i
            (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut i x e))
          (List.range steps) x p then w d else 0) *
        finiteEventLocalPhase
          (fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
            C k (physicalSelectedFineTag n i))
          (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
          (fun i => physicalFullLedgerEventPhase C k ω β ρ V (physicalSelectedFineTag n i))
          (List.range steps) x p)
      F (physicalBoundedMarkEncode (cut 0) s) := by
  let _ : ∀ i x, Fintype (PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
      C k (physicalSelectedFineTag n i) x) :=
    fun i x => physicalFullLedgerEventFintype C k (physicalSelectedFineTag n i) x
  simp_rw [physical_direct_selected_history_rows C k β V ρ hV ω retention cut
    _ hP hdis hencode steps F s]
  exact direct_filtered_rows_weighted_fiber _ _ _ _ _ S w (List.range steps) F _
end Physical
section Normalization
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J))
  [Fintype (PhysicalSelectedData P ell C)]
  (k : Fin n → ℤ)
  (a : PhysicalSelectedData P ell C → Fin (n + 1) → ℤ)
  (hstep : ∀ d, ∀ j : Fin n, a d j.succ = a d j.castSucc +
    k j * (physicalD (C j)
      (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc)) (d.1 j) : ℤ))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ d : PhysicalSelectedData P ell C,
    ∀ j : Fin n, ∀ g s, ¬ ((d.2.1 j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → P g → ℝ) (V : Fin N → ℝ) (ρ : ℝ)
  (hV : ∀ g, V g ≠ 0) (q : Fin (n + 1) → ℝ) (hρ : ρ ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep hP hdis hk hρ in
theorem physical_direct_weighted_normalization
    (w : PhysicalSelectedData P ell C → ℂ) :
    (∑ d : PhysicalSelectedData P ell C,
      (if ∀ j : Fin n, physicalListAdmissible (C j) (d.1 j)
        (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
        (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ)) then (1 : ℂ) else 0) *
      (∏ i ∈ range (2 * n + 1), physicalSelectedCoarseScalar C
        d.1 d.2.1 d.2.2.1 (fun j _ aux => physicalAuxMass V (C j) aux) i) *
      w d *
      (ghostPhaseCappedHistory
        (fun p : PhysicalPrime P => fun j => globalBirthFiniteActivity
          (physicalGroupBareFiniteActivity d.2.1 p.1) j p.2)
        (fun p => physicalResidueAbsoluteHit (a d) p.1 p.2)
        (fun _ j => 1 - q (globalBirthFiniteIndex n j))
        (fun p => β p.1 p.2) (fun p => V p.1) (fun _ => B) (fun _ => B) n : ℂ)) =
    ∑ L : PhysicalMarkLists P J ell,
      ((∏ g, ∏ s : PhysicalSlots J ell, β g (L g s) / V g : ℝ) : ℂ) *
      (∑ d : PhysicalSelectedData P ell C, w d *
        finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
          (physicalSelectedFineRow C d.1 d.2.1 d.2.2.1 d.2.2.2 k β V ρ hV
            (fun j _ aux => physicalAuxMass V (C j) aux) q)
          (4 * n + 1) physicalEmptyMemoryTerminal (physicalInitialMarkState B L)) := by
  rw [physical_selected_initial_pairing C k β V ρ hV
    (fun j _ aux => physicalAuxMass V (C j) aux) q univ w
    (fun L => ((∏ g, ∏ s : PhysicalSlots J ell, β g (L g s) / V g : ℝ) : ℂ))
    physicalEmptyMemoryTerminal]
  apply Finset.sum_congr rfl
  intro d _
  have hn := physical_selected_fine_normalization_unrestricted C d.1 k d.2.1 (a d)
    d.2.2.1 d.2.2.2 (hstep d) hP hdis (hk d) β V ρ hV B
    (fun j _ aux => physicalAuxMass V (C j) aux) q hρ
  linear_combination -(w d) * hn
end Normalization
end Bounty
open Finset Classical
namespace Bounty
section Selection
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_direct_selector_eq_record_phase
    (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
    (x : FullMixedLedgerState (fun g (p : P g) => p.val) (M := fun _ => J + ell) B)
    (p : FiniteEventPath
      (fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
        C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (List.range (4 * n + 1)) x) :
    (∑ d ∈ S, if finiteEventPathAllowed
      (fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
        C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (fun i x e => physicalSelectedFineTraceTest C d.1 d.2.1 d.2.2.1 d.2.2.2 cut i
        (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut i x e))
      (List.range (4 * n + 1)) x p then w d else 0) =
    physicalSelectedDataRecordPhase C cut S w
      (finiteEventPathObservations
        (fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B)
          C k (physicalSelectedFineTag n i))
        (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
        (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut)
        (List.range (4 * n + 1)) x p) := by
  unfold physicalSelectedDataRecordPhase physicalSelectedDataRecordTest
  apply Finset.sum_congr rfl
  intro d _
  rw [finite_event_path_observations_forall₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_direct_record_phase_at
    [Fintype (PhysicalSelectedData P ell C)]
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
    (d : PhysicalSelectedData P ell C)
    (hd : physicalSelectedDataRecordTest C cut d r)
    (w : PhysicalSelectedData P ell C → ℂ) :
    physicalSelectedDataRecordPhase C cut univ w r = w d := by
  unfold physicalSelectedDataRecordPhase
  rw [Finset.sum_eq_single d]
  · rw [if_pos hd]
  · intro b _ hb
    apply if_neg
    intro h
    exact hb (physical_selected_data_record_unique C cut r h hd)
  · intro h
    exact (h (mem_univ d)).elim
end Selection
section Original
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) →
      PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (retention : Fin (n + 1) → ℝ)
  (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_direct_original_selector_collapse
    [Fintype (PhysicalSelectedData P ell C)]
    (cut : ℕ → Fin N → Finset (Fin J))
    (hencode : ∀ i, PhysicalMarkRowEncoding C
      (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
    (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalOriginalFineWeight C k ω β retention ρ V x p = 0 ∨
      ∃ d : PhysicalSelectedData P ell C,
        physicalSelectedDataRecordTest C cut d (physicalOriginalFineRecord C k cut x p) ∧
        (∀ e, physicalSelectedDataRecordTest C cut e (physicalOriginalFineRecord C k cut x p) → e = d) ∧
        ∀ w : PhysicalSelectedData P ell C → ℂ,
          physicalSelectedDataRecordPhase C cut univ w (physicalOriginalFineRecord C k cut x p) = w d := by
  by_cases hp : physicalOriginalFineWeight C k ω β retention ρ V x p = 0
  · exact Or.inl hp
  · right
    obtain ⟨o, t, hcoh, hlen, ho, ht⟩ :=
      physical_original_fine_trace_coherent C k ω β retention ρ V cut hencode x hx p hp
    obtain ⟨d, hd, _⟩ := physical_coherent_fine_history_has_selection C o t hcoh
    have htest : physicalSelectedDataRecordTest C cut d
        (physicalOriginalFineRecord C k cut x p) :=
      (physical_selected_record_iff_decoded C cut o t
        (physicalOriginalFineRecord C k cut x p) hlen ho ht d).mpr hd
    refine ⟨d, htest, ?_, ?_⟩
    · intro e he
      exact physical_selected_data_record_unique C cut _ he htest
    · intro w
      exact physical_direct_record_phase_at C cut _ d htest w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_direct_original_weighted_phase
    [Fintype (PhysicalSelectedData P ell C)]
    (cut : ℕ → Fin N → Finset (Fin J))
    (hencode : ∀ i, PhysicalMarkRowEncoding C
      (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
    (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x)
    (w : PhysicalSelectedData P ell C → ℂ) (z : ℂ)
    (hvalue : ∀ d, physicalSelectedDataRecordTest C cut d
      (physicalOriginalFineRecord C k cut x p) → w d = z) :
    physicalOriginalFineWeight C k ω β retention ρ V x p *
      physicalSelectedDataRecordPhase C cut univ w (physicalOriginalFineRecord C k cut x p) =
    physicalOriginalFineWeight C k ω β retention ρ V x p * z := by
  rcases physical_direct_original_selector_collapse C k ω β retention ρ V
    cut hencode x hx p with hz | ⟨d, hd, _, hw⟩
  · rw [hz, zero_mul, zero_mul]
  · rw [hw w, hvalue d hd]
end Original
end Bounty
open scoped Classical
namespace Bounty
section Weighted
variable {S : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (Cs : Fin n → S → Finset (Fin J)) (Vs : S → ℝ) (q : ℝ)
  (ds : PhysicalGroupSelectedData Ps ell Cs)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hcut : ∀ j : Fin n, cut (4 * j.val + 2) = C j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hcut in
theorem physical_direct_small_raw_phase
    (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
    (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (r : PhysicalResidues Ps) (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x)
    (hp : physicalOriginalFineWeight C k ω β retention ρ V x p ≠ 0) :
    let E := FullPermutationMixedEvent (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
    let target := fullPermutationMixedEventTarget (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
    let steps := (List.range (4 * n + 1)).map (physicalSelectedFineTag n)
    deterministicLedgerPhase E target (physicalFullSmallUpdate C k cut)
          (physicalFullSmallPhase C k cut Cs Vs q ds) steps r x p =
      deterministicLedgerPhase E target (physicalFullSmallRawUpdate C k)
          (physicalFullSmallRawPhase C k Cs Vs q ds) steps r x p := by
  dsimp only
  let E := FullPermutationMixedEvent (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let target := fullPermutationMixedEventTarget (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let history := fullMixedLedgerUpdate (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let steps := (List.range (4 * n + 1)).map (physicalSelectedFineTag n)
  let lift := (finiteLedgerEventPathEquiv E target history steps (fullActiveInitialLedger x) x).symm p
  have hphase : finiteEventLocalPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (physicalFullLedgerEventPhase C k ω β ρ V) steps (fullActiveInitialLedger x, x) lift ≠ 0 :=
    (mul_ne_zero_iff.mp hp).2
  have h := physical_small_ledger_raw_on_support C k Cs Vs q ds cut hcut ω β ρ V
    steps r (fullActiveInitialLedger x, x) lift hx hphase
  have hd := deterministic_ledger_phase_forget E target history
    (physicalFullSmallUpdate C k cut) (physicalFullSmallPhase C k cut Cs Vs q ds)
    steps (fullActiveInitialLedger x) r x lift
  have hr := deterministic_ledger_phase_forget E target history
    (physicalFullSmallRawUpdate C k) (physicalFullSmallRawPhase C k Cs Vs q ds)
    steps (fullActiveInitialLedger x) r x lift
  simp only [lift, Equiv.apply_symm_apply] at hd hr
  exact hd.symm.trans (h.trans hr)
end Weighted
end Bounty
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_direct_weighted_effective_complete
    [Fintype (PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))]
    (V : Fin N → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (r : PhysicalGroupResidues P groupsᶜ)
    (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
    (ω : ∀ j, SharedActiveLabels (fun g => ↥(P (e.symm g).val))
      (fun g => physicalFullSharedIndices (ell := ell)
        (C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)) →
      PhysicalAuxLabels (fun g => P (e.symm g).val)
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val) → ℝ)
    (β : (g : Fin M) → ↥(P (e.symm g).val) → ℝ)
    (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
    (cut : ℕ → Fin M → Finset (Fin J))
    (hencode : ∀ i, PhysicalMarkRowEncoding
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
      (physicalSelectedFineTag (n + 1) i) (cut i) (cut (i + 1)))
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) (hx : FullActiveInjective x)
    (path : FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell)
        (C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val)
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      (fun j => physicalFullEdgeDelta
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
        (physicalRootPlanMultiplier groups patterns C hC k pl j))
      (fun j => physicalFullEdgeD
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x) :
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
    let kn := physicalRootPlanMultiplier groups patterns C hC k pl
    let record := physicalOriginalFineRecord Cn kn cut x path
    let weight := physicalOriginalFineWeight Cn kn ω β retention ρ (fun g => V (e.symm g).val) x path
    weight * physicalSelectedDataRecordPhase Cn cut Finset.univ
      (physicalRootNumberedCompleteWeight groups e patterns C hC V q ζ k K r θ pl) record =
      weight * physicalEffectivePlanSmallFactor
        (fun (i : patterns) g => C i.val (e.symm g).val)
        (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
        (fun g : ↥groupsᶜ => V g.val) (fun _ => q)
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
        (physicalGroupResidueVector r) pl.1 pl.2 x
        (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x path) *
      physicalEffectivePlanCoefficientPhase
        (fun (i : patterns) g => C i.val (e.symm g).val)
        (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
        (fun _ => 0) (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
        pl.1 pl.2 x (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x path) := by
  let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
  let kn := physicalRootPlanMultiplier groups patterns C hC k pl
  let Cs := fun j (g : ↥groupsᶜ) => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val g.val
  let ds := physicalRootSmallPlanSmallData groups patterns C hC pl
  let Kb := fun j => physicalGroupReindexedCoefficient e
    (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val g.val)
    (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ pl j)
  by_cases hp : physicalOriginalFineWeight Cn kn ω β retention ρ (fun g => V (e.symm g).val) x path = 0
  · dsimp only
    rw [hp, zero_mul, zero_mul, zero_mul]
  · obtain ⟨o, t, hcoh, hlen, ho, ht⟩ :=
      physical_original_fine_trace_coherent Cn kn ω β retention ρ (fun g => V (e.symm g).val)
        cut hencode x hx path hp
    have hcut : ∀ j : Fin (n + 1), cut (4 * j.val + 2) = Cn j := by
      intro j
      have h := hencode (4 * j.val + 2)
      rw [physical_fine_tag_edge] at h
      exact h.1
    dsimp only
    rw [mul_assoc]
    apply physical_direct_original_weighted_phase Cn kn ω β retention ρ (fun g => V (e.symm g).val)
      cut hencode x hx path
    intro d hd
    have hdd := (physical_selected_record_iff_decoded Cn cut o t
      (physicalOriginalFineRecord Cn kn cut x path) hlen ho ht d).mp hd
    unfold physicalRootNumberedCompleteWeight
    apply congrArg₂ (fun a b : ℂ => a * b)
    · rw [physical_root_numbered_small_weight_cumulative groups e patterns C hC k pl V hq r]
      rw [physical_coherent_selected_cumulative_offset Cn kn cut o t
        (physicalOriginalFineRecord Cn kn cut x path) hcoh hlen ho ht d hdd]
      have hs := physical_original_small_ledger Cn kn cut Cs (fun g => V g.val) q ds
        (physicalGroupResidueVector r) x path
      have hr := physical_direct_small_raw_phase Cn kn Cs (fun g => V g.val) q ds cut hcut
        ω β retention ρ (fun g => V (e.symm g).val) (physicalGroupResidueVector r) x hx path hp
      have he := physical_root_effective_small_factor groups e patterns C hC k pl V q r x path
      exact hs.symm.trans (hr.trans he.symm)
    · have ha : ∀ j, o (4 * j.val + 2) = .inr (some ⟨j, d.1 j⟩) :=
        fun j => (((physical_selected_data_test_iff_four Cn d o t).mp hdd).2.2.1 j).1
      have hc := physical_coherent_selected_coefficient Cn o t hcoh (fun _ => 0) Kb d.1 ha d hdd
      have hr := physical_record_coefficient_decoded Cn cut (fun _ => 0) Kb o t
        (physicalOriginalFineRecord Cn kn cut x path) hlen ho ht d.1 ha
      have hp1 := physical_original_record_coefficient_phase Cn kn cut (fun _ => 0) Kb x path
      have hp2 := physical_original_coefficient_full_phase Cn kn cut (fun _ => 0) Kb x path
      have he := physical_root_effective_coefficient groups e patterns C hC k pl ζ K θ cut hencode x path
      exact hc.trans (hr.symm.trans (hp1.trans (hp2.trans he.symm)))
end Root
end Bounty
open Finset Classical
namespace Bounty
section Numbered
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  [Fintype (PhysicalSelectedData (fun g => P (e.symm g).val) ell
    (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val))]
  (β : PhysicalPrime P → ℝ)
  (hB : (physicalPrimeGroups P groups).card ≤ B)
include hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_numbered_integrand_sum_coarse :
    let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
      fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
    let Pn := fun g => P (e.symm g).val
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val
    let Vn := fun g => V (e.symm g).val
    (∑ d : PhysicalSelectedData Pn ell Cn,
      let db := (physicalSelectedGroupReindex e (fun g => P g.val)
        (fun j (g : {g // g ∉ groupsᶜ}) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm d
      let old := physicalRootSmallPlanPath groups patterns C hC p db
      physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ old.1 old.2) =
    (physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell : ℂ) *
    ∑ d : PhysicalSelectedData Pn ell Cn,
      (if ∀ j : Fin (n + 1), physicalListAdmissible (Cn j) (d.1 j)
        (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
        (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ)) then (1 : ℂ) else 0) *
      (∏ i ∈ range (2 * (n + 1) + 1), physicalSelectedCoarseScalar Cn
        d.1 d.2.1 d.2.2.1 (fun j _ aux => physicalAuxMass Vn (Cn j) aux) i) *
      physicalRootNumberedCompleteWeight groups e patterns C hC V q ζ k K r θ p d *
      (ghostPhaseCappedHistory
        (fun z : PhysicalPrime Pn => fun j => globalBirthFiniteActivity
          (physicalGroupBareFiniteActivity d.2.1 z.1) j z.2)
        (fun z => physicalResidueAbsoluteHit
          (physicalRootNumberedPlanOffset groups e patterns C hC k p d) z.1 z.2)
        (fun _ j => 1 - physicalEndpointSchedule q (n + 1)
          (globalBirthFiniteIndex (n + 1) j).val)
        (fun z => β ⟨(e.symm z.1).val, z.2⟩) (fun z => V (e.symm z.1).val)
        (fun _ => B) (fun _ => B) (n + 1) : ℂ) := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  dsimp only
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro d _
  rw [physical_root_plan_integrand_selected]
  have hm := physical_selected_memory_product_reindex e
    (fun j (g : {g // g ∉ groupsᶜ}) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
    (fun g : {g // g ∉ groupsᶜ} => V g.val) (fun _ => 0)
    (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ p)
    ((physicalSelectedGroupReindex e (fun g => P g.val)
      (fun j (g : {g // g ∉ groupsᶜ}) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm d)
  simp only [Equiv.apply_symm_apply] at hm
  have hc := physical_root_numbered_big_capped_history groups e patterns C hC p
    ((physicalSelectedGroupReindex e (fun g => P g.val)
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm d)
    q k β V B hB
  simp only [physicalRootNumberedBigData, Equiv.apply_symm_apply] at hc
  rw [← hm, physical_selected_memory_product_unrestricted, hc,
    physicalRootNumberedCompleteWeight]
  dsimp only [physicalRootNumberedPlanOffset]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_numbered_integrand_sum_selected_rows
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (hρ : ρ ≠ 0) :
    let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
      fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
    let Pn := fun g => P (e.symm g).val
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val
    let Vn := fun g => V (e.symm g).val
    let βn := fun (g : Fin M) (z : Pn g) => β ⟨(e.symm g).val, z⟩
    (∑ d : PhysicalSelectedData Pn ell Cn,
      let db := (physicalSelectedGroupReindex e (fun g => P g.val)
        (fun j (g : {g // g ∉ groupsᶜ}) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm d
      let old := physicalRootSmallPlanPath groups patterns C hC p db
      physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ old.1 old.2) =
    (physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell : ℂ) *
    ∑ L : PhysicalMarkLists Pn J ell,
      ((∏ g, ∏ s : PhysicalSlots J ell, βn g (L g s) / Vn g : ℝ) : ℂ) *
      (∑ d : PhysicalSelectedData Pn ell Cn,
        physicalRootNumberedCompleteWeight groups e patterns C hC V q ζ k K r θ p d *
        finiteRowComposition (S := fun _ => PhysicalBoundedMarkState Pn J ell B)
          (physicalSelectedFineRow Cn d.1 d.2.1 d.2.2.1 d.2.2.2
            (physicalRootPlanMultiplier groups patterns C hC k p) βn Vn ρ
            (fun g => hV (e.symm g).val)
            (fun j _ aux => physicalAuxMass Vn (Cn j) aux)
            (fun j => physicalEndpointSchedule q (n + 1) j.val))
          (4 * (n + 1) + 1) physicalEmptyMemoryTerminal (physicalInitialMarkState B L)) := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  dsimp only
  rw [physical_root_numbered_integrand_sum_coarse groups e patterns C hC V q ζ k K r θ p β hB]
  congr 1
  exact physical_direct_weighted_normalization
    (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
    (physicalRootPlanMultiplier groups patterns C hC k p)
    (physicalRootNumberedPlanOffset groups e patterns C hC k p)
    (physical_root_numbered_plan_offset_step groups e patterns C hC k p)
    (fun g => hP (e.symm g).val) (physical_numbered_big_pools_disjoint groups e hdis)
    (fun d j g s => physical_root_plan_multiplier_not_dvd groups patterns C hC k p e
      hP hdis hk j g (d.2.1 j.castSucc g s))
    (fun g z => β ⟨(e.symm g).val, z⟩) (fun g => V (e.symm g).val) ρ
    (fun g => hV (e.symm g).val) (fun j => physicalEndpointSchedule q (n + 1) j.val)
    hρ (physicalRootNumberedCompleteWeight groups e patterns C hC V q ζ k K r θ p)
end Numbered
end Bounty
open Finset Classical
namespace Bounty
section Paths
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (w : PhysicalSelectedData P ell C → ℂ)
  [Fintype (PhysicalSelectedData P ell C)]
 theorem physical_direct_selected_rows_eq_weighted_moment
    (hV : ∀ g, V g ≠ 0)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
    (f : PhysicalFullBoundedState P J ell B → ℂ)
    (L : PhysicalMarkLists P J ell)
    (memory : ∀ g, BoundedOrderedTuple (UnrestrictedResidueParticle (fun p : P g => p.val)) B) :
    let x := physicalFullMemoryState (cut 0) L memory
    (∑ d : PhysicalSelectedData P ell C, w d *
      finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedFineRow C d.1 d.2.1 d.2.2.1 d.2.2.2 k β V ρ hV ω q)
        (4 * n + 1) ((fun s => f s.2) ∘ physicalBoundedMarkEncode (cut (4 * n + 1)))
        (L, fullActiveInitialLedger x, memory)) =
      physicalOriginalWeightedMoment C k ω β q ρ V cut w f x := by
  intro x
  let _ : ∀ t s, Fintype (PhysicalFullLedgerEvent (I := Fin (n + 1)) (P := P) (ell := ell) (B := B) C k t s) :=
    fun t s => physicalFullLedgerEventFintype C k t s
  rw [physical_direct_selected_weighted_fiber C k β V ρ hV ω q cut univ w hP hdis hencode]
  simp_rw [physical_direct_selector_eq_record_phase]
  rw [finite_event_path_action_map (PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B) C k)
    (physicalFullLedgerEventTarget C k) (physicalSelectedFineTag n)
    (physicalFullLedgerEventWeight C k ω β q ρ V)]
  rw [physical_original_weighted_moment_eq_trace_action]
  change _ = finiteEventPathAction (PhysicalFullLedgerEvent C k)
    (physicalFullLedgerEventTarget C k) (physicalFullLedgerEventWeight C k ω β q ρ V)
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
    (physicalFullRecordedTracePhase C k ω β ρ V (physicalSelectedFineTag n) cut (4 * n + 1)
      (fun _ => []) (fun r _ => physicalSelectedDataRecordPhase C cut univ w r))
    (fun s => f s.2) (fullActiveInitialLedger x, x)
  congr 1
  funext s p
  rw [finite_event_path_map_local_phase]
  simp only [Equiv.apply_symm_apply]
  unfold physicalFullRecordedTracePhase
  rw [finite_recorded_schedule_phase_factor]
  simp only [List.nil_append]
  exact mul_comm _ _
 theorem physical_direct_initial_rows_eq_weighted_moment
    (hV : ∀ g, V g ≠ 0)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
    (L : PhysicalMarkLists P J ell) :
    (∑ d : PhysicalSelectedData P ell C, w d *
      finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedFineRow C d.1 d.2.1 d.2.2.1 d.2.2.2 k β V ρ hV ω q)
        (4 * n + 1) physicalEmptyMemoryTerminal (physicalInitialMarkState B L)) =
      physicalOriginalWeightedMoment C k ω β q ρ V cut w fullMemoryVacuum
        (physicalFullMemoryState (cut 0) L
          (fun g => fullEmptyBoundedMemory (UnrestrictedResidueParticle (fun p : P g => p.val)) B)) := by
  have h := physical_direct_selected_rows_eq_weighted_moment C k ω β q ρ V cut w
    hV hP hdis hencode fullMemoryVacuum L
    (fun g => fullEmptyBoundedMemory (UnrestrictedResidueParticle (fun p : P g => p.val)) B)
  dsimp only at h
  simp only [Function.comp_def, physical_full_vacuum_terminal_encode] at h
  simpa only [physical_full_initial_ledger, physicalInitialMarkState, fullEmptyBoundedMemory] using h
end Paths
end Bounty
open Finset Classical
namespace Bounty
section Numbered
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_direct_integrand_sum_eq_weighted_moment
    {B : ℕ}
    [Fintype (PhysicalRootSmallPlanBigData groups patterns C hC p)]
    [Fintype (PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val))]
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (β : PhysicalPrime P → ℝ) (ρ : ℝ)
    (hV : ∀ g, V g ≠ 0) (hρ : ρ ≠ 0)
    (hB : (physicalPrimeGroups P groups).card ≤ B)
    (cut : ℕ → Fin M → Finset (Fin J))
    (hencode : ∀ i, PhysicalMarkRowEncoding
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
      (physicalSelectedFineTag (n + 1) i) (cut i) (cut (i + 1))) :
    let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
      fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
    let Pn := fun g => P (e.symm g).val
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val
    let Vn := fun g => V (e.symm g).val
    let βn := fun (g : Fin M) (z : Pn g) => β ⟨(e.symm g).val, z⟩
    (∑ db : PhysicalRootSmallPlanBigData groups patterns C hC p,
      let old := physicalRootSmallPlanPath groups patterns C hC p db
      physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ old.1 old.2) =
    (physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell : ℂ) *
    ∑ L : PhysicalMarkLists Pn J ell,
      ((∏ g, ∏ s : PhysicalSlots J ell, βn g (L g s) / Vn g : ℝ) : ℂ) *
      physicalOriginalWeightedMoment Cn (physicalRootPlanMultiplier groups patterns C hC k p)
        (fun j _ aux => physicalAuxMass Vn (Cn j) aux) βn
        (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ Vn cut
        (physicalRootNumberedCompleteWeight groups e patterns C hC V q ζ k K r θ p)
        fullMemoryVacuum
        (physicalFullMemoryState (cut 0) L
          (fun g => fullEmptyBoundedMemory (UnrestrictedResidueParticle (fun z : Pn g => z.val)) B)) := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  dsimp only
  rw [← (physicalSelectedGroupReindex e (fun g => P g.val)
    (fun j (g : {g // g ∉ groupsᶜ}) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm.sum_comp
      (fun db => let old := physicalRootSmallPlanPath groups patterns C hC p db
        physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ old.1 old.2)]
  rw [physical_root_numbered_integrand_sum_selected_rows groups e patterns C hC V q ζ k K r θ p β hB
    hP hdis hk ρ hV hρ]
  congr 1
  apply sum_congr rfl
  intro L _
  congr 1
  exact physical_direct_initial_rows_eq_weighted_moment
    (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
    (physicalRootPlanMultiplier groups patterns C hC k p)
    (fun j _ aux => physicalAuxMass (fun g => V (e.symm g).val)
      (fun g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val) aux)
    (fun g z => β ⟨(e.symm g).val, z⟩)
    (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ (fun g => V (e.symm g).val) cut
    (physicalRootNumberedCompleteWeight groups e patterns C hC V q ζ k K r θ p)
    (fun g => hV (e.symm g).val) (fun g => hP (e.symm g).val)
    (physical_numbered_big_pools_disjoint groups e hdis) hencode L
end Numbered
end Bounty
open scoped Classical
namespace Bounty
section Integrand
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_direct_effective_integrand
    [∀ z : PhysicalPrime P, NeZero z.2.val]
    [Fintype (PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))]
    (hq : 0 ≤ q) (cut : ℕ → Fin M → Finset (Fin J))
    (hencode : ∀ i, PhysicalMarkRowEncoding
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
      (physicalSelectedFineTag (n + 1) i) (cut i) (cut (i + 1)))
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (hx : FullActiveInjective x)
    (path : FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell)
        (C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val)
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      (fun j => physicalFullEdgeDelta
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
        (physicalRootPlanMultiplier groups patterns C hC k pl j))
      (fun j => physicalFullEdgeD
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x) :
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
    let kn := physicalRootPlanMultiplier groups patterns C hC k pl
    (physicalOriginalFineWeight Cn kn (fun j _ aux => physicalAuxMass (fun g => V (e.symm g).val) (Cn j) aux)
      β retention ρ (fun g => V (e.symm g).val) x path *
      physicalSelectedDataRecordPhase Cn cut Finset.univ
        (physicalRootNumberedCompleteWeight groups e patterns C hC V q ζ k K r θ pl)
        (physicalOriginalFineRecord Cn kn cut x path)) *
      f (physicalFullPathTerminal Cn kn ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x path) =
    physicalRootEffectiveIntegrand groups e patterns C hC k pl V q ζ K r θ β retention ρ f x
      (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x path) := by
  let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
  let kn := physicalRootPlanMultiplier groups patterns C hC k pl
  have h := physical_root_direct_weighted_effective_complete groups e patterns C hC k pl V hq r ζ K θ
    (fun j _ aux => physicalAuxMass (fun g => V (e.symm g).val) (Cn j) aux) β retention ρ cut hencode x hx path
  have hw := physical_root_effective_signed_weight groups e patterns C hC k pl V β retention ρ x path
  have ht := physical_root_effective_terminal groups e patterns C hC k pl x path
  dsimp only
  unfold physicalRootEffectiveIntegrand
  rw [hw, ht]
  exact congrArg (fun z => z * f (physicalFullPathTerminal Cn kn ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x path)) h
end Integrand
end Bounty
open scoped Classical
namespace Bounty
section Sum
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_direct_moment_eq_effective_path_sum
    [Fintype (PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))]
    (hq : 0 ≤ q) (cut : ℕ → Fin M → Finset (Fin J))
    (hencode : ∀ i, PhysicalMarkRowEncoding
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
      (physicalSelectedFineTag (n + 1) i) (cut i) (cut (i + 1)))
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (hx : FullActiveInjective x) :
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
  let kn := physicalRootPlanMultiplier groups patterns C hC k pl
  physicalOriginalWeightedMoment Cn kn
    (fun j _ aux => physicalAuxMass (fun g => V (e.symm g).val) (Cn j) aux) β retention ρ (fun g => V (e.symm g).val) cut
    (physicalRootNumberedCompleteWeight groups e patterns C hC V q ζ k K r θ pl) f x =
  physicalRootEffectivePathSum groups e patterns C hC k pl V q ζ K r θ β retention ρ f x := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
  let kn := physicalRootPlanMultiplier groups patterns C hC k pl
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 2))
    (fun g (p : P (e.symm g).val) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (Cn j g)) B
    (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
    (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j))
  let _ := finiteEventPathFintype (FullPermutationMixedEvent (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (Cn j g)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
      (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j))) (fullPermutationMixedEventTarget (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (Cn j g)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
      (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j))) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x
  let _ : Fintype (PhysicalEffectivePlannedBigPath (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) :=
    Fintype.ofEquiv (FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (Cn j g)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
      (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x)
      (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x)
  unfold physicalOriginalWeightedMoment physicalRootEffectivePathSum
  dsimp only
  refine Eq.trans ?_ ((physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x).sum_comp
    (physicalRootEffectiveIntegrand groups e patterns C hC k pl V q ζ K r θ β retention ρ f x))
  apply Finset.sum_congr rfl
  intro path _
  exact physical_root_direct_effective_integrand groups e patterns C hC k pl V q ζ K r θ β retention ρ
    hq cut hencode f x hx path
end Sum
end Bounty
section
open Finset Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedScalar : ℂ :=
  (physicalStateMass (fun s : ↥groupsᶜ => V s.val) J ell : ℂ) *
  ∑ Ls : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell,
    ∑ Lb : PhysicalMarkLists (fun g => P (e.symm g).val) J ell,
      ((∏ g, ∏ s : PhysicalSlots J ell,
        β ⟨(e.symm g).val, Lb g s⟩ / V (e.symm g).val : ℝ) : ℂ) *
      physicalRootMixedAction (n := n) groups e patterns C hC k V q ζ K r θ
        (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩) (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ
        (fun (s : ↥groupsᶜ) => hP s.val) (fun (g : Fin M) => hP (e.symm g).val)
        (physical_root_group_pools_disjoint groups e hdis)
        fullMemoryVacuum Ls (physicalFullMemoryState (fun _ => ∅) Lb
          (fun g => fullEmptyBoundedMemory (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_compact_small_plan_eq_mixed_scalar
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (hV : ∀ g, V g ≠ 0) (hρ : ρ ≠ 0)
    (hB : (physicalPrimeGroups P groups).card ≤ B) (hq : 0 ≤ q) :
    physicalRootSmallPlanSum (n := n) groups patterns C hC V q ζ k K β B r θ =
      physicalRootMixedScalar (n := n) (B := B) groups e patterns C hC V q ζ k K r θ β ρ hP hdis := by
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  let _ : ∀ p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns, Fintype (PhysicalRootSmallPlanBigData groups patterns C hC p) :=
    fun p => physicalGroupSelectedDataFintype
      (P := fun g : {g // g ∉ groupsᶜ} => P g.val)
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
  let _ : ∀ p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns, Fintype (PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)) :=
    fun p => physicalSelectedDataFintype
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
  have hf : ∀ p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns,
      (∑ db : PhysicalRootSmallPlanBigData groups patterns C hC p,
        physicalRootSmallPlanIntegrand groups patterns C hC V q ζ k K β B r θ p db) =
      (physicalStateMass (fun s : ↥groupsᶜ => V s.val) J ell : ℂ) * ∑ Lb : PhysicalMarkLists (fun g => P (e.symm g).val) J ell,
        ((∏ g, ∏ s : PhysicalSlots J ell,
        β ⟨(e.symm g).val, Lb g s⟩ / V (e.symm g).val : ℝ) : ℂ) * physicalRootEffectivePathSum groups e patterns C hC k p V q ζ K r θ
        (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩) (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ
        fullMemoryVacuum (physicalFullMemoryState (fun _ => ∅) Lb
          (fun g => fullEmptyBoundedMemory (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)) := by
    intro p
    unfold physicalRootSmallPlanIntegrand
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val
    let cut := physicalSelectedFineCut Cn
    have hencode := physical_selected_fine_cut_encoding Cn
    rw [physical_root_direct_integrand_sum_eq_weighted_moment groups e patterns C hC V q ζ k K r θ p
      hP hdis hk β ρ hV hρ hB cut hencode]
    simp only [cut, physical_selected_fine_cut_zero]
    congr 1
    apply sum_congr rfl
    intro L _
    congr 1
    exact physical_root_direct_moment_eq_effective_path_sum groups e patterns C hC k p V q ζ K r θ
      (fun g z => β ⟨(e.symm g).val, z⟩)
      (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ hq cut hencode fullMemoryVacuum
      (physicalFullMemoryState (fun _ => ∅) L
        (fun g => fullEmptyBoundedMemory
          (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B))
      (physical_full_state_injective (fun _ => ∅) L
        (fun g => fullEmptyBoundedMemory
          (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B))
  rw [physical_root_small_plan_sigma]
  simp_rw [hf]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  unfold physicalRootMixedScalar
  congr 1
  apply sum_congr rfl
  intro Ls _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro Lb _
  rw [← Finset.mul_sum]
  congr 1
  exact (physical_root_mixed_action_eq_plan_sum (n := n) groups e patterns C hC k V q ζ K r θ
    (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩)
    (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ
    (fun (s : ↥groupsᶜ) => hP s.val) (fun (g : Fin M) => hP (e.symm g).val)
    (physical_root_group_pools_disjoint groups e hdis)
    fullMemoryVacuum Ls (physicalFullMemoryState (fun _ => ∅) Lb
      (fun g => fullEmptyBoundedMemory
        (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_small_plan_eq_mixed_scalar
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (hV : ∀ g, V g ≠ 0) (hρ : ρ ≠ 0)
    (hB : (physicalPrimeGroups P groups).card ≤ B) (hq : 0 ≤ q) :
    physicalRootSmallPlanSum (n := n) groups patterns C hC V q ζ k K β B r θ =
      physicalRootMixedScalar (n := n) (B := B) groups e patterns C hC V q ζ k K r θ β ρ hP hdis := by
  exact physical_root_compact_small_plan_eq_mixed_scalar groups e patterns C hC
    V q ζ k K r θ β ρ hP hdis hk hV hρ hB hq
end Scalar
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_mixed_action
    {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (q : ℝ) (hq : 0 ≤ q) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (hV : ∀ g, 0 < V g) (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (b : PhysicalPrime P → ℝ)
    (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
      b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a ≠ 0)
    (B : ℕ) (hB : (physicalPrimeGroups P groups).card ≤ B) :
    physicalRootResidueModel V patterns C q ζ k K n =
      (∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) *
      ∑ r : PhysicalGroupResidues P groupsᶜ,
        (∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ)) *
        ∫ θ : ℝ in (0 : ℝ)..1,
        physicalRootMixedScalar (n := n) (B := B) groups e patterns C hC V q ζ k K r θ
          (fun a => ((a.2.val : ℝ) * b a)⁻¹) 1 hP hdis := by
  rw [physical_root_residue_model_small_plan groups V patterns C hC q ζ k K hV hP hdis hk b hb hb0 B hB]
  apply congrArg (fun z : ℂ => ((∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) : ℂ) * z)
  apply sum_congr rfl
  intro r _
  apply congrArg (fun z : ℂ =>
    ((∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) * z)
  apply congrArg (fun f : ℝ → ℂ => ∫ θ : ℝ in (0 : ℝ)..1, f θ)
  funext θ
  exact physical_root_small_plan_eq_mixed_scalar groups e patterns C hC V q ζ k K r θ
    (fun a => ((a.2.val : ℝ) * b a)⁻¹) 1 hP hdis hk (fun g => ne_of_gt (hV g))
    one_ne_zero hB hq
end Bounty
end
end
section
namespace OAI.ApplicationAudit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonprincipal_LFunction_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (z : ℂ)
    (hz : (23 : ℝ) / 24 < z.re) : χ.LFunction z ≠ 0 := by
  exact LFunction_ne_zero_of_half_lt_re q χ z (by linarith) (Or.inl hχ)
end OAI.ApplicationAudit
end
section
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_zero_free : PrimitiveZeroFreeRightOf (23 / 24) := by
  intro χ s hs
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact OAI.ApplicationAudit.nonprincipal_LFunction_ne_zero χ.character χ.nontrivial s hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_twistedPsi_power_saving
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : OAI.Ostmann.PrimitiveComplexCharacter) (x : ℝ),
      2 ≤ x → ‖twistedPsi χ.character x‖ ≤
        C * x ^ ((95 : ℝ) / 96) * Real.log ((χ.modulus : ℝ) * x) :=
  Bounty.primitive_twistedPsi_power_saving_23_24 hZ
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_power_error_le_character_scale_linear {q x : ℝ}
    (hq : 1 ≤ q) (hx : 2 ≤ x) :
    2 * Real.sqrt x * Real.log x ≤
      2 * x ^ ((95 : ℝ) / 96) * Real.log (q * x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : Real.log x ≤ Real.log (q * x) :=
    Real.log_le_log hx0 (by nlinarith)
  have hsqrt : Real.sqrt x ≤ x ^ ((95 : ℝ) / 96) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_twistedTheta_power_saving_linear_log
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : OAI.Ostmann.PrimitiveComplexCharacter) (x : ℝ),
      2 ≤ x → ‖twistedTheta χ.character x‖ ≤
        C * x ^ ((95 : ℝ) / 96) * Real.log ((χ.modulus : ℝ) * x) := by
  obtain ⟨C, hC, hbound⟩ := primitive_twistedPsi_power_saving hZ
  refine ⟨C + 2, by linarith, ?_⟩
  intro χ x hx
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have he := prime_power_error_le_character_scale_linear hq hx
  have ht := norm_twistedTheta_le χ.character (by linarith : 1 ≤ x) (hbound χ x hx)
  nlinarith
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_character_shell_scale_le {q x C : ℝ}
    (hq : 1 ≤ q) (hx : 2 ≤ x) (hC : 0 ≤ C) :
    2 * (1 / (x * Real.log x)) *
      (C * (2 * x) ^ ((95 : ℝ) / 96) * Real.log (q * (2 * x))) ≤
    8 * C * x ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hltwo : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hp : (2 : ℝ) ^ ((95 : ℝ) / 96) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hxpow : x ^ ((95 : ℝ) / 96) = x * x ^ (-(1 : ℝ) / 96) := by
    calc
      _ = x ^ ((1 : ℝ) + (-(1 : ℝ) / 96)) := by norm_num
      _ = x ^ (1 : ℝ) * x ^ (-(1 : ℝ) / 96) := Real.rpow_add hx0 _ _
      _ = _ := by rw [Real.rpow_one]
  have hl : Real.log (q * (2 * x)) ≤ 2 * (Real.log x + Real.log q) := by
    rw [Real.log_mul hq0.ne' (by positivity), Real.log_mul (by norm_num) hx0.ne']
    linarith
  have hratio : Real.log (q * (2 * x)) / Real.log x ≤
      2 * (1 + Real.log q / Real.log x) := by
    apply (div_le_iff₀ hlx).mpr
    calc
      _ ≤ 2 * (Real.log x + Real.log q) := hl
      _ = _ := by field_simp
  have hr0 : 0 ≤ Real.log (q * (2 * x)) / Real.log x := by
    apply div_nonneg _ hlx.le
    exact Real.log_nonneg (by nlinarith)
  calc
    _ = (2 * C * (2 : ℝ) ^ ((95 : ℝ) / 96) * x ^ (-(1 : ℝ) / 96)) *
        (Real.log (q * (2 * x)) / Real.log x) := by
      rw [Real.mul_rpow (by norm_num) hx0.le, hxpow]
      field_simp
    _ ≤ (2 * C * 2 * x ^ (-(1 : ℝ) / 96)) *
        (2 * (1 + Real.log q / Real.log x)) := by
      have hfirst : 2 * C * (2 : ℝ) ^ ((95 : ℝ) / 96) * x ^ (-(1 : ℝ) / 96) ≤
          2 * C * 2 * x ^ (-(1 : ℝ) / 96) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
          (Real.rpow_nonneg hx0.le _)
      exact mul_le_mul hfirst hratio hr0 (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_partial_dyadic_shell_bound {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ℝ, 2 ≤ z → ‖twistedTheta χ z‖ ≤
      C * z ^ ((95 : ℝ) / 96) * Real.log ((q : ℝ) * z))
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * x) :
    ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
      (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
      8 * C * x ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let B := C * (2 * x) ^ ((95 : ℝ) / 96) * Real.log ((q : ℝ) * (2 * x))
  have hB : 0 ≤ B := by
    have hl : 0 ≤ Real.log ((q : ℝ) * (2 * x)) := Real.log_nonneg (by nlinarith)
    positivity
  have hm : 2 ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    norm_num
    exact hx
  have hprefix : ∀ k ∈ Finset.Icc ⌊x⌋₊ ⌊y⌋₊, ‖twistedTheta χ k‖ ≤ B := by
    intro k hk
    obtain ⟨hmk, hkn⟩ := Finset.mem_Icc.mp hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hm.trans hmk
    have hkx : (k : ℝ) ≤ 2 * x := ((Nat.le_floor_iff hy0).mp hkn).trans hy
    have hl : 0 ≤ Real.log ((q : ℝ) * k) := Real.log_nonneg (by nlinarith)
    apply (hbound k hk2).trans
    dsimp [B]
    gcongr
  exact (norm_reciprocal_prime_sum_real_Ioc_le χ hx hB hprefix).trans
    (reciprocal_character_shell_scale_le hq1 hx hC)
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_character_profile_doubling {q x : ℝ} (hq : 1 ≤ q) (hx : 2 ≤ x) :
    (2 * x) ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log (2 * x)) ≤
      (2 : ℝ) ^ (-(1 : ℝ) / 96) *
        (x ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlogs : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hx0 (by linarith)
  have hratio : Real.log q / Real.log (2 * x) ≤ Real.log q / Real.log x :=
    div_le_div_of_nonneg_left hlq hlx hlogs
  rw [Real.mul_rpow (by norm_num) hx0.le]
  calc
    _ ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 96) * x ^ (-(1 : ℝ) / 96)) *
        (1 + Real.log q / Real.log x) := by gcongr
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_interval_bound_of_theta {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ℝ, 2 ≤ z → ‖twistedTheta χ z‖ ≤
      C * z ^ ((95 : ℝ) / 96) * Real.log ((q : ℝ) * z))
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
      (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
      (8 * C / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 96))) *
        x ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log x) := by
  classical
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have htail := norm_sum_real_Ioc_le_of_dyadic_bound
    (fun p : ℕ => if p.Prime then (1 / (p : ℝ)) • χ (p : ZMod q) else 0)
    (fun a : ℝ => a ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log a))
    (K := 8 * C) (r := (2 : ℝ) ^ (-(1 : ℝ) / 96)) (by positivity)
    (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    (by
      intro a ha
      have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
      have ha0 : 0 ≤ a := by linarith
      positivity)
    (fun a ha => reciprocal_character_profile_doubling hq1 ha)
    (by
      intro a b ha hab hb
      rw [← Finset.sum_filter]
      simpa only [mul_assoc] using
        reciprocal_prime_partial_dyadic_shell_bound χ hq hC hbound ha hab hb)
    hx hxy
  rw [← Finset.sum_filter] at htail
  simpa only [mul_assoc] using htail
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_induction_error_absorbed {q x : ℝ}
    (hq : 1 ≤ q) (hx : 2 ≤ x) :
    2 * Real.log q / x ≤
      4 * x ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hr : 0 < x ^ (-(1 : ℝ) / 96) := Real.rpow_pos_of_pos hx0 _
  have hp : x ^ ((95 : ℝ) / 96) = x * x ^ (-(1 : ℝ) / 96) := by
    calc
      _ = x ^ ((1 : ℝ) + (-(1 : ℝ) / 96)) := by norm_num
      _ = _ := by rw [Real.rpow_add hx0, Real.rpow_one]
  have hlog : Real.log x ≤ 2 * (x * x ^ (-(1 : ℝ) / 96)) := by
    have hh := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 95 / 96)
    rw [hp] at hh
    have hxp : 0 ≤ x * x ^ (-(1 : ℝ) / 96) := by positivity
    linarith
  have hratio : Real.log x / x ≤ 2 * x ^ (-(1 : ℝ) / 96) :=
    (div_le_iff₀ hx0).mpr (by nlinarith [hlog])
  calc
    2 * Real.log q / x =
        (2 * (Real.log q / Real.log x)) * (Real.log x / x) := by
      field_simp
    _ ≤ (2 * (Real.log q / Real.log x)) * (2 * x ^ (-(1 : ℝ) / 96)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ _ := by nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_reciprocal_prime_sum_sub_primitive_le_decay {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {a : ℝ} (ha : 2 ≤ a) (haS : ∀ p ∈ S, a ≤ (p : ℝ)) :
    ‖(∑ p ∈ S, (1 / (p : ℝ)) • χ (p : ZMod q)) -
      ∑ p ∈ S, (1 / (p : ℝ)) •
        χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      4 * a ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log a) := by
  exact (norm_reciprocal_prime_sum_sub_primitive_le_two_log hq χ S hS
    (by linarith : 0 < a) haS).trans
      (reciprocal_prime_induction_error_absorbed (by exact_mod_cast hq) ha)
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_interval_bound_of_zero_free
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ x y : ℝ, 2 ≤ x → x ≤ y →
          ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
            (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
            C * x ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log x) := by
  classical
  obtain ⟨A, hA, htheta⟩ := primitive_twistedTheta_power_saving_linear_log hZ
  let D := 8 * A / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 96))
  have hr : (2 : ℝ) ^ (-(1 : ℝ) / 96) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D + 4, by positivity, ?_⟩
  intro q hq χ hχ x y hx hxy
  let : NeZero q := ⟨hq.ne'⟩
  have hd : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hdq : χ.conductor ≤ q := Nat.le_of_dvd hq χ.conductor_dvd_level
  have hprimitive : χ.primitiveCharacter ≠ 1 := by
    intro he
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, he, map_one]
  let ψ : OAI.Ostmann.PrimitiveComplexCharacter :=
    ⟨χ.conductor, hd, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, hprimitive⟩
  have hp := reciprocal_prime_interval_bound_of_theta χ.primitiveCharacter hd hA.le
    (fun z hz => htheta ψ z hz) hx hxy
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hd0 : (0 : ℝ) < χ.conductor := by exact_mod_cast hd
  have hlogs : Real.log (χ.conductor : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hd0 (by exact_mod_cast hdq)
  have hp' : ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
        (1 / (p : ℝ)) • χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      D * x ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log x) := by
    apply hp.trans
    change D * x ^ (-(1 : ℝ) / 96) * (1 + Real.log χ.conductor / Real.log x) ≤ _
    gcongr
  have he := norm_reciprocal_prime_sum_sub_primitive_le_decay hq χ
    ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.mp hp).2) hx (fun p hp => by
      have hm := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      exact ((Nat.floor_lt hx0.le).mp hm).le)
  calc
    _ = ‖((∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) • χ (p : ZMod q)) -
        (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) • χ.primitiveCharacter (p : ZMod χ.conductor))) +
        (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) • χ.primitiveCharacter (p : ZMod χ.conductor))‖ := by
      rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add he hp')
    _ = _ := by ring
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_character_profile_antitone {a x Q : ℝ}
    (ha : 2 ≤ a) (hax : a ≤ x) (hQ : 1 ≤ Q) :
    x ^ (-(1 : ℝ) / 96) * (1 + Real.log Q / Real.log x) ≤
      a ^ (-(1 : ℝ) / 96) * (1 + Real.log Q / Real.log a) := by
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlog : Real.log a ≤ Real.log x := Real.log_le_log ha0 hax
  have hlx : 0 < Real.log x := hla.trans_le hlog
  have hQlog : 0 ≤ Real.log Q := Real.log_nonneg hQ
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_nonpos ha0 hax (by norm_num)
  · have h := div_le_div_of_nonneg_left hQlog hla hlog
    linarith
  · positivity
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_band_product_interval_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b c U V : ℝ, 2 ≤ a → 0 ≤ b → 0 < c → 0 ≤ U → 0 ≤ V →
        ‖∑ p ∈ (primeBand a b).filter
            (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V),
          (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
            C * a ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_prime_interval_bound_of_zero_free hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ a b c U V ha hb hc hU hV
  rw [primeBand_product_interval (by linarith : 0 ≤ a) hb hc hU hV]
  let x := max a (U / c)
  let y := min b (V / c)
  have hax : a ≤ x := le_max_left _ _
  have hx : 2 ≤ x := ha.trans hax
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hxy : x ≤ y
  · have h := hbound q hq χ hχ x y hx hxy
    change ‖∑ p ∈ primeBand x y, (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤ _ at h
    apply h.trans
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (reciprocal_character_profile_antitone ha hax hqR) hC.le
  · change ‖∑ p ∈ primeBand x y, (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤ _
    rw [primeBand_eq_empty_of_upper_le (le_of_not_ge hxy), Finset.sum_empty, norm_zero]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
    have hla : 0 < Real.log a := Real.log_pos (by linarith)
    positivity
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_product_interval_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b c U V : ℝ, 2 ≤ a → 0 ≤ b → 0 < c → 0 ≤ U → 0 ≤ V →
        ‖∑ p ∈ (primeBand a b).filter
            (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V),
          χ (p : ZMod q)‖ ≤
            2 * b * C * a ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_prime_band_product_interval_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ a b c U V ha hb hc hU hV
  have haq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have haa : 0 < Real.log a := Real.log_pos (by linarith)
  have ha0 : 0 ≤ a := by linarith
  have hB : 0 ≤ C * a ^ (-(1 : ℝ) / 96) * (1 + Real.log q / Real.log a) := by
    positivity
  have h := ordinary_sum_le_of_reciprocal_prefix
    ((primeBand a b).filter (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V))
    (fun p => χ (p : ZMod q)) hb hB
    (fun p hp => ((mem_primeBand_iff ha0 hb p).mp (mem_filter.mp hp).1).1.pos)
    (fun p hp => ((mem_primeBand_iff ha0 hb p).mp (mem_filter.mp hp).1).2.2)
    (fun k => by
      rw [primeBand_product_filter_prefix ha0 hb]
      exact hbound q hq χ hχ a (min b (k : ℝ)) c U V ha
        (le_min hb (Nat.cast_nonneg k)) hc hU hV)
  convert h using 1
  ring
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_product_relative_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b c U V : ℝ, 2 ≤ a → 0 ≤ b → 0 < c → 0 ≤ U → 0 ≤ V →
        ‖∑ p ∈ (primeBand a b).filter
            (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V), χ (p : ZMod q)‖ ≤
          2 * (V / c) * C * a ^ (-(1 : ℝ) / 96) *
            (1 + Real.log q / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_interval_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ a b c U V ha hb hc hU hV
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have halog : 0 < Real.log a := Real.log_pos (by linarith)
  rw [primeBand_product_clip_upper (by linarith) hb hc hU hV]
  apply (hbound q hq χ hχ a (min b (V / c)) c U V ha
    (le_min hb (div_nonneg hV hc.le)) hc hU hV).trans
  gcongr
  exact min_le_right _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_product_coprime_relative_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b c U V : ℝ, 2 ≤ a → 0 ≤ b → 0 < c → 0 ≤ U → 0 ≤ V →
      ∀ m : ℕ, m ≠ 0 →
        ‖∑ p ∈ ((primeBand a b).filter
            (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V)).filter
              (fun p => p.Coprime m), χ (p : ZMod q)‖ ≤
          (V / c) * (2 * C * a ^ (-(1 : ℝ) / 96) *
            (1 + Real.log q / Real.log a) + (m.primeFactors.card : ℝ) / a) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_relative_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ a b c U V ha hb hc hU hV m hm
  let S := (primeBand a b).filter
    (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b :=
    (mem_primeBand_iff (by linarith) hb p).mp (mem_filter.mp hp).1
  have hupper (p : ℕ) (hp : p ∈ S) : (p : ℝ) ≤ V / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using (mem_filter.mp hp).2.2
  have herr := prime_sum_filter_coprime_relative_error S (fun p hp => (hS p hp).1)
    (fun p => χ (p : ZMod q)) (fun p _ => χ.norm_le_one _)
    (by linarith : 0 < a) (div_nonneg hV hc.le)
    (fun p hp => (hS p hp).2.1.le) hupper hm
  apply herr.trans
  apply le_trans (add_le_add (hbound q hq χ hχ a b c U V ha hb hc hU hV) le_rfl)
  exact le_of_eq (by ring)
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_coprime_relative_profile_bound {c L C : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hC : 0 ≤ C)
    {f m : ℕ} (hf : 0 < f) (hfL : (f : ℝ) ≤ Real.exp L)
    (hm : m ≠ 0) (hmL : (m : ℝ) ≤ Real.exp L) :
    2 * C * (Real.exp (c * L)) ^ (-(1 : ℝ) / 96) *
        (1 + Real.log (f : ℝ) / Real.log (Real.exp (c * L))) +
          (m.primeFactors.card : ℝ) / Real.exp (c * L) ≤
      (2 * C * (1 + 1 / c)) * Real.exp (-(c / 96) * L) +
        (1 / Real.log 2) * L * Real.exp (-c * L) := by
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hflog : Real.log (f : ℝ) ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log hf0 hfL
  have hmlog : Real.log (m : ℝ) ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log hm0 hmL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (m.primeFactors.card : ℝ) ≤ L / Real.log 2 :=
    (primeFactors_card_le_log_div_log_two (Nat.pos_of_ne_zero hm)).trans
      (div_le_div_of_nonneg_right hmlog hlog2.le)
  have hquot : Real.log (f : ℝ) / (c * L) ≤ 1 / c := by
    apply (div_le_iff₀ (mul_pos hc hL)).mpr
    calc
      Real.log (f : ℝ) ≤ L := hflog
      _ = (1 / c) * (c * L) := by field_simp
  rw [Real.log_exp, ← Real.exp_mul]
  have hexp : c * L * (-(1 : ℝ) / 96) = -(c / 96) * L := by ring
  rw [hexp]
  calc
    _ ≤ 2 * C * Real.exp (-(c / 96) * L) * (1 + 1 / c) +
        (L / Real.log 2) / Real.exp (c * L) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hquot) (by positivity)
      · exact div_le_div_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = _ := by simp only [neg_mul, Real.exp_neg]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_band_coprime_relative_power_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ b t U V : ℝ, 0 ≤ b → 0 < t → 0 ≤ U → 0 ≤ V →
      ∀ m : ℕ, m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ p ∈ ((primeBand (Real.exp (c * L)) b).filter
          (fun p : ℕ => U < t * (p : ℝ) ∧ t * (p : ℝ) ≤ V)).filter
            (fun p => p.Coprime m), χ (p : ZMod f)‖ ≤
          (V / t) * L ^ (-B) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_coprime_relative_bound hZ
  have hlarge : ∀ᶠ L : ℝ in atTop, (2 : ℝ) ≤ Real.exp (c * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually_ge_atTop 2
  filter_upwards [eventually_linear_exponential_profile_le_rpow
    (div_pos hc (by norm_num : (0 : ℝ) < 96)) hc
    (2 * C * (1 + 1 / c)) (1 / Real.log 2) B,
    hlarge, eventually_gt_atTop (0 : ℝ)] with L hdecay hlarge hL
  intro f hf hfL χ hχ b t U V hb ht hU hV m hm hmL
  apply (hbound f hf χ hχ (Real.exp (c * L)) b t U V hlarge hb ht hU hV m hm).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hV ht.le)
  exact (prime_coprime_relative_profile_bound hc hL hC.le hf hfL hm hmL).trans hdecay
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_profile_exponential {c : ℝ} (hc : 0 < c) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      C * Real.exp (-(c / 96) * L) + D * L * Real.exp (-c * L) ≤
        Real.exp (-(c / 192) * L) := by
  have hsmall : 0 < c / 192 := div_pos hc (by norm_num)
  have hlarge : 0 < 191 * c / 192 := by positivity
  filter_upwards [eventually_linear_exponential_profile_le_rpow hsmall hlarge C D 0] with L hL
  simp only [neg_zero, Real.rpow_zero] at hL
  have hx : Real.exp (-(c / 192) * L) * Real.exp (-(c / 192) * L) =
      Real.exp (-(c / 96) * L) := by rw [← Real.exp_add]; congr 1; ring
  have hy : Real.exp (-(191 * c / 192) * L) * Real.exp (-(c / 192) * L) =
      Real.exp (-c * L) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (C * Real.exp (-(c / 192) * L) +
        D * L * Real.exp (-(191 * c / 192) * L)) * Real.exp (-(c / 192) * L) := by
      rw [add_mul, mul_assoc C, mul_assoc (D * L), hx, hy]
    _ ≤ 1 * Real.exp (-(c / 192) * L) :=
      mul_le_mul_of_nonneg_right hL (Real.exp_nonneg _)
    _ = _ := one_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_band_coprime_relative_exponential_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ b t U V : ℝ, 0 ≤ b → 0 < t → 0 ≤ U → 0 ≤ V →
      ∀ m : ℕ, m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ p ∈ ((primeBand (Real.exp (c * L)) b).filter
          (fun p : ℕ => U < t * (p : ℝ) ∧ t * (p : ℝ) ≤ V)).filter
            (fun p => p.Coprime m), χ (p : ZMod f)‖ ≤
          (V / t) * Real.exp (-(c / 192) * L) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_coprime_relative_bound hZ
  have hlarge : ∀ᶠ L : ℝ in atTop, (2 : ℝ) ≤ Real.exp (c * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually_ge_atTop 2
  filter_upwards [eventually_prime_profile_exponential hc
    (2 * C * (1 + 1 / c)) (1 / Real.log 2),
    hlarge, eventually_gt_atTop (0 : ℝ)] with L hdecay hlarge hL
  intro f hf hfL χ hχ b t U V hb ht hU hV m hm hmL
  apply (hbound f hf χ hχ (Real.exp (c * L)) b t U V hlarge hb ht hU hV m hm).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hV ht.le)
  exact (prime_coprime_relative_profile_bound hc hL hC.le hf hfL hm hmL).trans hdecay
end Bounty.WeakZeroFree
open Finset Filter
open scoped Topology BigOperators
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_wide_ambient_prime_cancellation
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    ∀ᶠ y : ℝ in atTop, ∀ L : ℕ, 0 < L →
      Real.log (L : ℝ) ≤ y ^ δ * Real.log (5 * y) →
      ∀ χ : DirichletCharacter ℂ L, χ ≠ 1 →
      ‖∑ p ∈ primeBand (y / 4) (5 * y), χ (p : ZMod L)‖ ≤
        y ^ ((95 : ℝ) / 96 + 2 * δ + σ) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_interval_bound hZ
  let A : ℝ := 20 * C / (4 : ℝ) ^ (-(1 : ℝ) / 96)
  filter_upwards [eventually_log_natLog_le_rpow δ hδ,
    eventually_const_le_mul_rpow hσ (show (0 : ℝ) < 1 by norm_num) A,
    eventually_ge_atTop (4 * Real.exp 1), eventually_ge_atTop (8 : ℝ)]
    with y hlog hA hyexp hy8
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have ha2 : 2 ≤ y / 4 := by linarith
  have ha0 : 0 < y / 4 := by positivity
  have hb0 : 0 ≤ 5 * y := by positivity
  have hden : 1 ≤ Real.log (y / 4) := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (y / 4) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have hden0 : 0 < Real.log (y / 4) := by linarith
  have hpow : 1 ≤ y ^ (2 * δ) := Real.one_le_rpow hy1 (by linarith)
  intro L hL hLlog χ hχ
  have hL0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hLpow : Real.log (L : ℝ) ≤ y ^ (2 * δ) := by
    simpa only [two_mul] using (hlog L hLlog).1
  have hfrac : Real.log (L : ℝ) / Real.log (y / 4) ≤ y ^ (2 * δ) := by
    apply le_trans _ hLpow
    apply (div_le_iff₀ hden0).mpr
    exact le_mul_of_one_le_right hL0 hden
  have hfactor : 1 + Real.log (L : ℝ) / Real.log (y / 4) ≤ 2 * y ^ (2 * δ) := by linarith
  have hfilter : (primeBand (y / 4) (5 * y)).filter
      (fun p : ℕ => (0 : ℝ) < 1 * (p : ℝ) ∧ 1 * (p : ℝ) ≤ 5 * y) =
      primeBand (y / 4) (5 * y) := by
    apply filter_eq_self.mpr
    intro p hp
    have hp' := (mem_primeBand_iff ha0.le hb0 p).mp hp
    simpa only [one_mul] using And.intro (show (0 : ℝ) < p by exact_mod_cast hp'.1.pos) hp'.2.2
  have hbasic := hbound L hL χ hχ (y / 4) (5 * y) 1 0 (5 * y)
    ha2 hb0 (by norm_num) (by norm_num) hb0
  rw [hfilter] at hbasic
  calc
    _ ≤ 2 * (5 * y) * C * (y / 4) ^ (-(1 : ℝ) / 96) *
        (1 + Real.log (L : ℝ) / Real.log (y / 4)) := hbasic
    _ ≤ 2 * (5 * y) * C * (y / 4) ^ (-(1 : ℝ) / 96) * (2 * y ^ (2 * δ)) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = A * y ^ ((95 : ℝ) / 96 + 2 * δ) := by
      rw [Real.div_rpow hy0.le (by norm_num)]
      have h31 : y ^ ((95 : ℝ) / 96) = y * y ^ (-(1 : ℝ) / 96) := by
        rw [show (95 : ℝ) / 96 = 1 + (-(1 : ℝ) / 96) by norm_num, Real.rpow_add hy0, Real.rpow_one]
      rw [Real.rpow_add hy0, h31]
      dsimp only [A]
      ring
    _ ≤ y ^ σ * y ^ ((95 : ℝ) / 96 + 2 * δ) :=
      mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hA) (by positivity)
    _ = y ^ ((95 : ℝ) / 96 + 2 * δ + σ) := by
      rw [← Real.rpow_add hy0]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wideAmbientPrimeCancellation_of_zero_free
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) : WideAmbientPrimeCancellationAt (95 / 96) := by
  intro δ hδ _ σ hσ
  exact eventually_wide_ambient_prime_cancellation hZ hδ hσ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_wide_smooth_primes_and_zero_free
    (hS : WideSmoothShiftedPrimeSupply) (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) := by
  exact target_of_wide_smooth_supply_and_cancellation (by norm_num : (95 : ℝ) / 96 < 1)
    hS (wideAmbientPrimeCancellation_of_zero_free hZ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_candidate_prime_mass_and_zero_free
    (hM : CandidateShiftedPrimeMassSupply) (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_wide_smooth_primes_and_zero_free (wide_smooth_supply_of_candidate_prime_mass hM) hZ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_prime_exponential_cancellation
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
      ∀ (a R : ℕ), a ≠ 0 → R ≠ 0 →
        ‖∑ p ∈ ((candidateQBand (c*L) 0).filter
          (fun p => p*R ∈ arithmeticProductWindow a (Real.exp L))).filter
            (fun p => p.Coprime m), χ (p : ZMod f)‖ ≤
          ((16*Real.exp L) / ((a*R : ℕ) : ℝ)) * Real.exp (-(c/192)*L) := by
  filter_upwards [eventually_prime_band_coprime_relative_exponential_bound hZ hc] with L hL
  intro f hf hfL χ hχ m hm hmL a R ha hR
  rw [candidate_Q_zero_product_window_eq c L ha]
  exact hL f hf hfL χ hχ (Real.exp ((6/5 : ℝ)*(c*L))) ((a*R : ℕ) : ℝ)
    (Real.exp L) (16*Real.exp L) (Real.exp_pos _).le
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hR)))
    (Real.exp_pos L).le (by positivity) m hm hmL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_character_exponential_cancellation
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
      ∀ (r jStar : ℕ) (hr : 0 < r), 0 < jStar →
      ∀ a : ℕ, a ≠ 0 →
        ‖∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
          (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ ≤
          ((16*Real.exp L) / (a : ℝ)) * Real.exp (-(c/192)*L) * candidateQRestHarmonicMass c L r jStar hr := by
  filter_upwards [eventually_candidate_Q_prime_exponential_cancellation hZ hc] with L hL
  intro f hf hfL χ hχ m hm hmL r jStar hr hj a ha
  apply candidate_Q_character_bound_of_prime_bound c L r jStar hr hj
    (arithmeticProductWindow a (Real.exp L)) χ m ((16*Real.exp L)/(a : ℝ)) (Real.exp (-(c/192)*L))
    (by positivity) (Real.exp_nonneg _)
  intro y
  have hb := hL f hf hfL χ hχ m hm hmL a
    (orderedSlotProduct (candidateQRestChoices c L r jStar hr) y) ha
    (candidate_Q_rest_product_nonzero c L r jStar hr y)
  simpa only [Nat.cast_mul, div_mul_eq_div_div] using hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_character_exponential_cancellation
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ), 0 ≤ q →
      ∀ (r jStar : ℕ) (hr : 0 < r), 0 < jStar →
      ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => u.Coprime m),
          (candidateCoefficient c L q r jStar u : ℂ) * χ (u : ZMod f)‖ ≤
          (16*Real.exp L) * Real.exp (-(c/192)*L) * candidateOneMarkedHarmonicMass c L q *
            candidateQRestHarmonicMass c L r jStar hr := by
  filter_upwards [eventually_candidate_character_coprime_convolution hc,
    eventually_candidate_Q_character_exponential_cancellation hZ hc,
    eventually_ge_atTop (0 : ℝ)] with L hconv hQ hL
  intro q hq r jStar hr hj f hf hfL χ hχ m hm hmL
  let R : ℝ := candidateQRestHarmonicMass c L r jStar hr
  let C : ℝ := (16*Real.exp L) * Real.exp (-(c/192)*L) * R
  have hR : 0 ≤ R := candidate_Q_rest_harmonic_nonneg c L r jStar hr
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have htest := hconv q r jStar f m χ (fun _ => 1)
  simp only [mul_one] at htest
  rw [htest]
  calc
    _ ≤ ∑ a ∈ (candidateSmallPSet c L (16*Real.exp L + 1)).filter (fun a => a.Coprime m),
        ‖(candidatePWeight c L q a : ℂ) * χ (a : ZMod f) *
          ∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
            (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ (candidateSmallPSet c L (16*Real.exp L + 1)).filter (fun a => a.Coprime m),
        (candidatePWeight c L q a / (a : ℝ)) * C := by
      apply sum_le_sum
      intro a ha
      have hWa := candidate_P_weight_nonneg c L hq a
      have ha0 : a ≠ 0 := candidate_small_P_set_nonzero (mem_filter.mp ha).1
      have hi := hQ f hf hfL χ hχ m hm hmL r jStar hr hj a ha0
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hWa]
      calc
        _ ≤ candidatePWeight c L q a *
            ‖∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
              (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_of_le_one_right hWa (χ.norm_le_one _)
        _ ≤ candidatePWeight c L q a *
            (((16*Real.exp L)/(a : ℝ)) * Real.exp (-(c/192)*L) * R) :=
          mul_le_mul_of_nonneg_left hi hWa
        _ = _ := by dsimp only [C]; ring
    _ ≤ ∑ a ∈ candidateSmallPSet c L (16*Real.exp L + 1),
        (candidatePWeight c L q a / (a : ℝ)) * C := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro a _ _
      exact mul_nonneg (div_nonneg (candidate_P_weight_nonneg c L hq a) (Nat.cast_nonneg a)) hC
    _ = (∑ a ∈ candidateSmallPSet c L (16*Real.exp L + 1),
        candidatePWeight c L q a / (a : ℝ)) * C := (sum_mul _ _ _).symm
    _ ≤ candidateOneMarkedHarmonicMass c L q * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact candidate_full_P_harmonic_sum_le_total (mul_nonneg hc.le hL) hq
    _ = _ := by dsimp only [C, R]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_character_relative_exponential_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) :
    ∃ J : ℕ, ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => u.Coprime m),
          (candidateCoefficient c L q r jStar u : ℂ) * χ (u : ZMod f)‖ ≤
          candidateCoefficientWindowMass c L q r jStar * Real.exp (-(c/384)*L) := by
  obtain ⟨V, hV, hrest⟩ := exists_candidate_Q_rest_harmonic_upper hc r hr
  obtain ⟨K, hK, J, hlower⟩ :=
    exists_candidate_coefficient_window_mass_lower hc hr hq0 hq1 hcenter
  have hsmall := eventually_linear_exponential_profile_le_rpow
    (div_pos hc (by norm_num : (0 : ℝ) < 384))
    (div_pos hc (by norm_num : (0 : ℝ) < 384)) 0 ((16*V)/K) 0
  simp only [zero_mul, zero_add, neg_zero, Real.rpow_zero] at hsmall
  refine ⟨J, ?_⟩
  filter_upwards [eventually_candidate_character_exponential_cancellation hZ hc,
    hrest, hlower, hsmall, eventually_candidate_one_marked_mass_ge_one hc hq0 hq1.le,
    eventually_gt_atTop (0 : ℝ)] with L hcancel hrestL hlowerL hsmallL hPone hL
  intro jStar hj f hf hfL χ hχ m hm hmL
  have hj0 : 0 < jStar := (Nat.zero_le J).trans_lt hj
  have hP : 0 ≤ candidateOneMarkedHarmonicMass c L q := zero_le_one.trans hPone
  have hQ : 0 ≤ candidateQHarmonicMass c L r jStar := by
    apply tsum_nonneg
    intro n
    exact div_nonneg (candidate_Q_weight_nonneg c L r jStar n) (Nat.cast_nonneg n)
  have hexp : Real.exp (-(c/384)*L) * Real.exp (-(c/384)*L) =
      Real.exp (-(c/192)*L) := by rw [← Real.exp_add]; congr 1; ring
  have hdecay : ((16*V)/K) * L * Real.exp (-(c/192)*L) ≤ Real.exp (-(c/384)*L) := by
    calc
      _ = (((16*V)/K) * L * Real.exp (-(c/384)*L)) * Real.exp (-(c/384)*L) := by
        rw [mul_assoc (((16*V)/K)*L), hexp]
      _ ≤ 1 * Real.exp (-(c/384)*L) :=
        mul_le_mul_of_nonneg_right hsmallL (Real.exp_nonneg _)
      _ = _ := one_mul _
  calc
    _ ≤ (16*Real.exp L) * Real.exp (-(c/192)*L) * candidateOneMarkedHarmonicMass c L q *
        candidateQRestHarmonicMass c L r jStar hr :=
      hcancel q hq0 r jStar hr hj0 f hf hfL χ hχ m hm hmL
    _ ≤ (16*Real.exp L) * Real.exp (-(c/192)*L) * candidateOneMarkedHarmonicMass c L q *
        (V * candidateQHarmonicMass c L r jStar) :=
      mul_le_mul_of_nonneg_left (hrestL jStar hj0) (by positivity)
    _ = (((16*V)/K) * L * Real.exp (-(c/192)*L)) *
        (K * (Real.exp L/L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar) := by
      field_simp
    _ ≤ Real.exp (-(c/384)*L) *
        (K * (Real.exp L/L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar) :=
      mul_le_mul_of_nonneg_right hdecay (by positivity)
    _ ≤ Real.exp (-(c/384)*L) * candidateCoefficientWindowMass c L q r jStar :=
      mul_le_mul_of_nonneg_left (hlowerL jStar hj) (Real.exp_nonneg _)
    _ = _ := mul_comm _ _
end Bounty.WeakZeroFree
end

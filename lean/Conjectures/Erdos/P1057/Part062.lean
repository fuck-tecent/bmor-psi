import Conjectures.Erdos.P1057.Part061

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped Classical
namespace Bounty
section Enriched
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
end Enriched
end Bounty
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIRetainedHarmonicCorrelation (Z : ℝ) (k : ℤ) (M H : Finset ℕ)
    (α : ℕ → ℂ) (W : ℕ → ℝ) (B : ℕ → ℂ) (ρ : ℝ)
    (χ : DirichletCharacter ℂ (2*k.natAbs)) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  let M₀ := M.filter (fun m => α m ≠ 0)
  let Zs := Icc 0 (M₀.sup id * H.sup id)
  ∑ z ∈ typeIIActiveCrossZ Z k Zs,
    ((typeIIHarmonicDyadic ((z:ℝ)/Z)/(z:ℝ) : ℝ):ℂ) *
      typeIICrossPairCoefficient M₀ H (fun m => α m * χ (m : ZMod (2*k.natAbs))) W B ρ
        (2*Real.pi*ξ 0) (2*Real.pi*ξ 1) (2*Real.pi*ξ 2) z ((z:ℤ)+k).toNat
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalRootSmallPlan :=
  PhysicalMarkLists (fun g : ↥groupsᶜ => P g.val) J ell ×
    PhysicalMixedSmallPlan (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootSmallPlanPattern
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns) :
    Fin (n + 1) → patterns :=
  ((physicalSmallSelectedPlanEquiv
    (fun (i : patterns) (g : ↥groupsᶜ) => C i.val g.val) hC).symm p).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalRootSmallPlanBigData
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns) :=
  PhysicalGroupSelectedData (fun g : {g // g ∉ groupsᶜ} => P g.val) ell
    (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootSmallPlanPath
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) :
    PhysicalMarkLists P J ell ×
      (Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :=
  (physicalPathSmallPlanEquiv (fun g => g ∈ groupsᶜ) patterns C hC).symm ⟨p, db⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedPathIntegrand
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (β : PhysicalPrime P → ℝ) (B : ℕ) (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) : ℂ :=
  (((physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell *
      ∏ j ∈ range (n + 1), physicalCompletionMass (fun g : ↥groupsᶜ => V g.val)
        (fun g => C (finitePathLabels p j).2.2.1.val g.val) ell : ℝ) : ℂ) *
    physicalMemoryFourierWalkScalar V patterns C ζ k K (finitePathLabels p)
      (finitePathMarks L p) (n + 1) θ *
    physicalGroupFiniteVertexWeight groupsᶜ C q k L p r *
    physicalGroupFiniteCappedHistory groups C q k β V B L p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootSmallPlanIntegrand
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (β : PhysicalPrime P → ℝ) (B : ℕ) (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) : ℂ :=
  let old := physicalRootSmallPlanPath groups patterns C hC p db
  physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ old.1 old.2
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIRestrict_nonzero_phase_mellin_sum (M : Finset ℕ) (α : ℕ → ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (ν u : ℝ) :
    (∑ n ∈ M.filter (fun n => (typeIIRestrict M α n : ℂ) ≠ 0),
      (typeIIRestrict M α n : ℂ)*χ (n : ZMod q)*typeIIPhase ν n*harmonicMellinWeight u n) =
      ∑ n ∈ M, (α n : ℂ)*χ (n : ZMod q)*typeIIPhase ν n*harmonicMellinWeight u n := by
  simpa only [mul_assoc] using typeIIRestrict_nonzero_sum M α
    (fun n => χ (n : ZMod q)*typeIIPhase ν n*harmonicMellinWeight u n)
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateHalfFixedSlotComponentBounds : Prop :=
  ∀ (c : ℝ) (r : ℕ), 0<c → 6≤r →
    (11/5 : ℝ)*(r : ℝ)*c=1 →
    ∀ (κ b : ℝ) (N : ℕ), 0<κ → κ≤1/50 → 0<b → b<1/2-κ → 0<N →
      (∀ i : Fin N, ∃ J : ℕ, ∀ jStar : ℕ, J<jStar →
        ∃ S₀ : ℝ, 0≤S₀ ∧ ∀ S : ℝ, S₀≤S → ∀ᶠ L : ℝ in atTop,
          |ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L (1/2) r jStar) (reciprocalGrid b (1/2-κ) N i) L S
            (Real.exp (reciprocalGrid b (1/2-κ) N i*L))
            (Real.exp (reciprocalGrid b (1/2-κ) N ((i : ℕ)+1)*L))| ≤
              candidateCoefficientWindowMass c L (1/2) r jStar*L^(-2 : ℝ)) ∧
      (∃ J : ℕ, ∀ jStar : ℕ, J<jStar →
        ∃ S₀ : ℝ, 0≤S₀ ∧ ∀ S : ℝ, S₀≤S → ∀ᶠ L : ℝ in atTop,
          |ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L (1/2) r jStar) κ L S| ≤
              candidateCoefficientWindowMass c L (1/2) r jStar*L^(-2 : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_half_fixed_slot_replacement_of_component_bounds
    (hlarge : CandidateHalfFixedSlotComponentBounds) : CandidateHalfFixedSlotReplacement := by
  intro c r hc hr hcenter κ b N hκ hκmax hb hbq hN
  obtain ⟨hrough,hprime⟩ := hlarge c r hc hr hcenter κ b N hκ hκmax hb hbq hN
  let P : Option (Fin N) → ℝ → ℕ → ℝ → Prop := fun i S j L =>
    match i with
    | none => |ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L (1/2) r j) κ L S| ≤ candidateCoefficientWindowMass c L (1/2) r j*L^(-2 : ℝ)
    | some i => |ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L (1/2) r j) (reciprocalGrid b (1/2-κ) N i) L S
        (Real.exp (reciprocalGrid b (1/2-κ) N i*L))
        (Real.exp (reciprocalGrid b (1/2-κ) N ((i : ℕ)+1)*L))| ≤
          candidateCoefficientWindowMass c L (1/2) r j*L^(-2 : ℝ)
  have hall : ∀ i, ∃ J : ℕ, ∀ j : ℕ, J < j →
      ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop, P i S j L := by
    intro i
    cases i with
    | none => exact hprime
    | some i => exact hrough i
  obtain ⟨J, hJ⟩ := finite_fixed_slot_component_thresholds P hall
  refine ⟨J, ?_⟩
  intro j hj
  obtain ⟨S, hS, hbound⟩ := hJ j hj
  refine ⟨S, hS, ?_⟩
  have hev := hbound S le_rfl
  exact eventually_candidate_ambient_error_of_component_bounds
    (fun i => hev.mono (fun L hL => hL (some i)))
    (hev.mono (fun L hL => hL none))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_candidate_half_fixed_slot_components
    (hZ : PrimitiveZeroFreeHalfPlane) (hR : CandidateHalfFixedSlotComponentBounds) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_candidate_half_fixed_slot_replacement hZ
    (candidate_half_fixed_slot_replacement_of_component_bounds hR)
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Fine
end Bounty
end
section
open scoped Classical
namespace Bounty
section Cast
variable {S I V K : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : K → I → ℤ) (B : ℕ)
  (ks : List (Option (V ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalEffectivePlanPathCastEquiv
    {a b : PhysicalMarkLists Ps J ell ×
      PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks}
    (h : a = b) (x : PhysicalFullBoundedState P J ell B) :
    PhysicalEffectivePlannedBigPath C k B ks a.1 a.2 x ≃
      PhysicalEffectivePlannedBigPath C k B ks b.1 b.2 x :=
  Equiv.cast (congrArg (fun a => PhysicalEffectivePlannedBigPath C k B ks a.1 a.2 x) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_effective_small_factor_plan_cast
    (Vs : S → ℝ) (qedge : K → ℝ) (r : PhysicalResidues Ps)
    {a b : PhysicalMarkLists Ps J ell ×
      PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks}
    (h : a = b) (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks a.1 a.2 x) :
    physicalEffectivePlanSmallFactor C k B Vs qedge ks r b.1 b.2 x
        (physicalEffectivePlanPathCastEquiv C k B ks h x p) =
      physicalEffectivePlanSmallFactor C k B Vs qedge ks r a.1 a.2 x p := by
  cases h
  rfl
end Cast
end Bounty
end
section
open scoped Classical
namespace Bounty
section Path
variable {I H V : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : I → ℤ) (ζ : I → ℝ)
  (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (f : H → I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullKeyPathEquiv (steps : List (Option (V ⊕ H)))
    (x : PhysicalFullBoundedState P J ell B) :=
  fullPermutationKeyPathEquiv (fun g (p : P g) => p.val)
    (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
    (fun i _ => PhysicalAuxLabels P (C i))
    (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) f steps x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_key_coefficient_path
    (steps : List (Option (V ⊕ H))) (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
      (fun i _ => PhysicalAuxLabels P (C (f i)))
      (fun i => physicalFullEdgeDelta (C (f i)) (k (f i)))
      (fun i => physicalFullEdgeD (C (f i))) steps x) :
    finiteEventLocalPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
        (fun i _ => PhysicalAuxLabels P (C i))
        (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
        (fun i _ => PhysicalAuxLabels P (C i))
        (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)))
      (physicalFullKeyCoefficientPhase C k ζ K) (steps.map (Option.map (Sum.map id f))) x
      (physicalFullKeyPathEquiv C k f steps x p) =
    finiteEventLocalPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
        (fun i _ => PhysicalAuxLabels P (C (f i)))
        (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
        (fun i _ => PhysicalAuxLabels P (C (f i)))
        (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))))
      (physicalFullKeyCoefficientPhase (fun i => C (f i)) (fun i => k (f i))
        (fun i => ζ (f i)) (fun i => K (f i))) steps x p := by
  have h := full_permutation_key_local_phase (fun g (p : P g) => p.val)
    (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
    (fun i _ => PhysicalAuxLabels P (C i))
    (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) f
    (physicalFullKeyCoefficientPhase C k ζ K) steps x p
  have hp : (fun (tag : Option (V ⊕ H)) (x : PhysicalFullBoundedState P J ell B)
      (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
        (fun i _ => PhysicalAuxLabels P (C (f i)))
        (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))) tag x) =>
      physicalFullKeyCoefficientPhase C k ζ K (tag.map (Sum.map id f)) x
        (fullPermutationKeyEventEquiv (fun g (p : P g) => p.val)
          (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
          (fun i _ => PhysicalAuxLabels P (C i))
          (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) f tag x e)) =
      physicalFullKeyCoefficientPhase (fun i => C (f i)) (fun i => k (f i))
        (fun i => ζ (f i)) (fun i => K (f i)) := by
    funext tag x e
    exact (by
      cases tag with
      | none => rfl
      | some tag => cases tag <;> rfl
    )
  erw [hp] at h
  exact h
end Path
end Bounty
end
section
open scoped Classical
namespace Bounty
section Cut
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hencode in
theorem physical_encoded_edge_cuts (j : Fin n) :
    cut (4 * j.val + 2) = C j ∧ cut (4 * j.val + 3) = C j := by
  have h := hencode (4 * j.val + 2)
  rw [physical_fine_tag_edge] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hencode in
theorem physical_full_coefficient_phase_edge_cut
    (ζ : Fin n → ℝ)
    (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
    (steps : List (Option (Fin (n + 1) ⊕ Fin n)))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) :
    finiteEventLocalPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (physicalFullCoefficientPhase C k cut ζ K) steps x p =
    finiteEventLocalPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (physicalFullKeyCoefficientPhase C k ζ K) steps x p := by
  have hφ : physicalFullCoefficientPhase (P := P) (ell := ell) (B := B) C k cut ζ K =
      physicalFullKeyCoefficientPhase C k ζ K := by
    funext tag x e
    exact physical_full_coefficient_edge_cut C k cut
      (fun j => (physical_encoded_edge_cuts C cut hencode j).1)
      (fun j => (physical_encoded_edge_cuts C cut hencode j).2) ζ K tag x e
  rw [hφ]
end Cut
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_normalized_full_box_precision
    {r c E : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (F : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → Real.log Y ≤ c*L →
      ∀ (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ) (D₀ A₀ B₀ C₀ : ℝ),
      0 ≤ D₀ → 0 ≤ A₀ → 0 ≤ B₀ → 0 ≤ C₀ → D₀*A₀*B₀*C₀ ≤ L^E →
      (∀ d ∈ D, 0 < d) → (∀ a ∈ A, 0 < a) →
      (∀ b ∈ B, 0 < b) → (∀ z ∈ C, 0 < z) →
      (∀ d ∈ D, ‖δ d‖ ≤ D₀) → (∀ a ∈ A, ‖α a‖ ≤ A₀) →
      (∀ b ∈ B, ‖β b‖ ≤ B₀) → (∀ z ∈ C, ‖γ z‖ ≤ C₀) →
      (∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ C,
        Y/128 ≤ ((d*a*b*z : ℕ) : ℝ) ∧
          ((d*a*b*z : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ T w : ℝ, 0 ≤ T → T ≤ L*Y →
      (∀ u, ‖u‖ ≤ L^r → (∫ s in Set.Icc (-T) T,
        ‖(∑ d ∈ D, δ d * harmonicMellinWeight (s+w+2*Real.pi*u) d) *
          (∑ a ∈ A, α a * harmonicMellinWeight (s+w+2*Real.pi*u) a) *
          (∑ b ∈ B, β b * harmonicMellinWeight (s+w+2*Real.pi*u) b) *
          (∑ z ∈ C, γ z * harmonicMellinWeight (s+w+2*Real.pi*u) z)‖^2) ≤
            L^(-(F+1))) →
      (∫ s in Set.Icc (-T) T,
        ‖∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ z ∈ C,
          (δ d * α a * β b * γ z) *
            ((harmonicCommonCutoff (((d*a*b*z : ℕ) : ℝ) / Y) /
              ((d*a*b*z : ℕ) : ℝ) : ℝ) : ℂ) *
            physicalMellinPhase (s+w) ((d*a*b*z : ℕ) : ℝ)‖^2) ≤ L^(-F) := by
  let M : ℝ := ∫ u, ‖harmonicWindowLogFourier u‖
  filter_upwards [eventually_harmonic_four_box_shifted_mean_square (E := E) hc,
    eventually_schwartz_squared_tail_polynomial harmonicWindowLogFourier hr
      1 (2*E+17) (F+1) (by norm_num),
    eventually_ge_atTop (2+2*M^2), eventually_gt_atTop (0 : ℝ)]
    with L hmean htail hconstant hL
  intro Y hY hlogY D A B C δ α β γ D₀ A₀ B₀ C₀
    hD₀ hA₀ hB₀ hC₀ hprod hD hA hB hC hδ hα hβ hγ hgeom T w hT hTY hcentral
  have hb := harmonic_normalized_full_box_energy (zero_lt_one.trans_le hY)
    (-T) T (L^r) (L^(2*E+17)) (L^(-(F+1))) w
    D A B C δ α β γ hD hA hB hC (by
      intro u
      simpa only [add_assoc] using hmean Y hY hlogY D A B C δ α β γ D₀ A₀ B₀ C₀
        hD₀ hA₀ hB₀ hC₀ hprod hD hA hB hC hδ hα hβ hγ hgeom
        T (w+2*Real.pi*u) hT hTY) hcentral
  have hm : (∫ u in {u : ℝ | ‖u‖ ≤ L^r}, ‖harmonicWindowLogFourier u‖) ≤ M :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun u => norm_nonneg (harmonicWindowLogFourier u)))
      harmonic_window_log_fourier_integrable.norm
  have hm0 : 0 ≤ ∫ u in {u : ℝ | ‖u‖ ≤ L^r}, ‖harmonicWindowLogFourier u‖ :=
    integral_nonneg (fun u => norm_nonneg _)
  have hmass := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 hm 2)
    (Real.rpow_nonneg hL.le (-(F+1)))
  simp only [one_mul] at htail
  apply hb.trans
  calc
    _ ≤ 2*L^(-(F+1)) + 2*M^2*L^(-(F+1)) := by nlinarith only [htail,hmass]
    _ = (2+2*M^2)*L^(-(F+1)) := by ring
    _ ≤ L*L^(-(F+1)) := mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg hL.le _)
    _ = L^(-F) := by
      rw [show -F = 1 + -(F+1) by ring, Real.rpow_add hL, Real.rpow_one]
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_cell_local_scale {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (J : ℕ) (K q W : ℝ) (hq : 0 ≤ q) (hW : 0 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S)
        (A B : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
        B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes) → B.Nonempty →
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (ζ : ℝ),
        (∃ x : (∀ i : A, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
            physicalPhase ζ (∏ i, (x i).val) ≠ 0) →
        (∃ y : (∀ i : B, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
            physicalPhase ζ (∏ i, (y i).val) ≠ 0) →
      ∀ (k : ℤ), k ≠ 0 → |(k : ℝ)| ≤ L^K →
        let HA := Real.exp (((d : ℝ)-1)*h)
        let HB := Real.exp (((e : ℝ)-1)*h)
        let H := |(k : ℝ)| *HA*HB/L^q
        L^W ≤ H ∧ H ≤ Real.exp ((b/2)*L) := by
  filter_upwards [eventually_candidate_occupied_cell_scale hc
      (show 0 < b/8 by positivity) J (q+W),
    eventually_rpow_le_exp_linear K (show 0 < b/4 by positivity),
    eventually_ge_atTop (1 : ℝ)] with L hcell hpoly hL
  intro S hS P ell probes r t A B hA hAne hB hBne Q h hh hh1 d e χ ψ ζ hXA hXB k hk hkK
  let HA := Real.exp (((d : ℝ)-1)*h)
  let HB := Real.exp (((e : ℝ)-1)*h)
  change L^W ≤ |(k : ℝ)| *HA*HB/L^q ∧ |(k : ℝ)| *HA*HB/L^q ≤ Real.exp ((b/2)*L)
  obtain ⟨hAl, hAu⟩ : L^(q+W) ≤ HA ∧ HA ≤ Real.exp ((b/8)*L) :=
    hcell S hS ell probes r A hA hAne Q h hh hh1 d χ ζ hXA
  obtain ⟨hBl, hBu⟩ : L^(q+W) ≤ HB ∧ HB ≤ Real.exp ((b/8)*L) :=
    hcell S hS ell probes t B hB hBne Q h hh hh1 e ψ ζ hXB
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : 0 < L^q := Real.rpow_pos_of_pos hL0 q
  have hp1 : 1 ≤ L^q := Real.one_le_rpow hL hq
  have hHA0 : 0 ≤ HA := (Real.exp_pos _).le
  have hHB0 : 0 ≤ HB := (Real.exp_pos _).le
  have hnum0 : 0 ≤ |(k : ℝ)| *HA*HB :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hHA0) hHB0
  have hHB1 : 1 ≤ HB := (Real.one_le_rpow hL (add_nonneg hq hW)).trans hBl
  have hk1 : 1 ≤ |(k : ℝ)| := by
    have hz : (0 : ℤ) < |k| := abs_pos.mpr hk
    have hi : (1 : ℤ) ≤ |k| := by omega
    exact_mod_cast hi
  constructor
  · apply (le_div_iff₀ hp).mpr
    calc
      L^W*L^q = L^(q+W) := by
        rw [← Real.rpow_add hL0]
        congr 1
        ring
      _ = 1*L^(q+W)*1 := by ring
      _ ≤ |(k : ℝ)| *HA*HB := by gcongr
  · have hkexp : |(k : ℝ)| ≤ Real.exp ((b/4)*L) := hkK.trans hpoly
    calc
      _ ≤ |(k : ℝ)| *HA*HB := div_le_self hnum0 hp1
      _ ≤ Real.exp ((b/4)*L)*Real.exp ((b/8)*L)*Real.exp ((b/8)*L) := by gcongr
      _ = Real.exp ((b/2)*L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
end Bounty
end
section
open Finset Filter MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_cell_local_energy_decay {c : ℝ}
    (hc : 0 < c) (J : ℕ) (D E K : ℝ) (hK : 0 ≤ K) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S)
        (A B : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
        B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes) → B.Nonempty →
      ∀ (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex S J ell) ∉ A ∪ B)
        (hAB : Disjoint A B) (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^K →
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (a b v Y Z : ℝ)
        (F₀ G₀ : ℤ → ℂ), 0 < Y →
      let HA := Real.exp (((d : ℝ)-1)*h)
      let HB := Real.exp (((e : ℝ)-1)*h)
      (∑ n ∈ harmonicCommonSupport Y,
        ‖harmonicCellSource Y Z a (2*Real.pi*v) F₀ n‖^2) ≤ Y*L^E →
      (∑ n ∈ harmonicCommonSupport Y,
        ‖harmonicCellTarget Y b G₀ n‖^2) ≤ Y*L^E →
      ((∃ x : (∀ i : A, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
            physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0) →
        (∃ y : (∀ i : B, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
            physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (y i).val) ≠ 0) →
        ∀ (s : ℕ), 0 < s → (s : ℝ) ≤ L^(K+q) → ∀ u : ℤ,
        (∫ x in Set.Icc
          ((u : ℝ)/s-1/(|(k : ℝ)| *(HA*HB)/L^q))
          ((u : ℝ)/s+1/(|(k : ℝ)| *(HA*HB)/L^q)),
          ‖finiteFourierSum (harmonicCommonSupport Y)
            (harmonicCellSource Y Z a (2*Real.pi*v) F₀) x‖^2)
        ≤ Y*L^(-((2*D+E+2)+2*q+K+1))) →
      ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
        (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
          ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ
              (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
            (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
              (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)) *
          physicalPhase (-(a+b+2*Real.pi*v)) (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
          harmonicCellPairing Y Z a b (2*Real.pi*v)
            (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F₀ G₀‖
        ≤ Y*L^(-D) := by
  obtain ⟨q, hq, hminor⟩ := exists_candidate_actual_cell_mellin_minor hc J (D+E+1)
  obtain ⟨_, _, hatom⟩ := exists_candidate_subset_atom_inputs hc J
  refine ⟨q, hq, ?_⟩
  filter_upwards [hminor, hatom,
    eventually_candidate_subset_product_range hc (ε := 1) (by norm_num) J,
    eventually_candidate_occupied_cell_scale hc (ε := 1) (by norm_num) J q,
    eventually_ge_atTop (5 : ℝ)] with L hm hmass hrange hcell hL
  intro S hS P V ell probes r t A B hA hAne hB hBne hU hAB k hk hkB Q h hh hh1
    d e χ ψ a b v Y Z F₀ G₀ hY HA HB hf hg hlocal
  let ζ := -(a+b+2*Real.pi*v)
  let f := fun x => (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x)
  let g := fun y => (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y)
  let bA := fun x => f x * physicalPhase ζ (∏ i, (x i).val)
  let bB := fun y => g y * physicalPhase ζ (∏ i, (y i).val)
  have hposA (x : ∀ i : A, P i.val.1) : 0 < ∏ i, (x i).val := by
    have hp := (Real.exp_pos _).trans_le (hrange S hS ell probes r A hA hAne x).1
    exact_mod_cast hp
  have hposB (y : ∀ i : B, P i.val.1) : 0 < ∏ i, (y i).val := by
    have hp := (Real.exp_pos _).trans_le (hrange S hS ell probes t B hB hBne y).1
    exact_mod_cast hp
  have htest (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
      bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
        bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 =
      (f (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
        g (repeatedBigAuxSplitEquiv P A B hU hAB aux).2) *
        physicalPhase ζ (physicalFreeFactor (repeatedBigAuxCut A B) aux) :=
    physical_aux_mellin_test_split P A B hU hAB f g hposA hposB ζ aux
  change ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
    (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
      (f (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
        g (repeatedBigAuxSplitEquiv P A B hU hAB aux).2) *
      physicalPhase ζ (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
      harmonicCellPairing Y Z a b (2*Real.pi*v)
        (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F₀ G₀‖ ≤ Y*L^(-D)
  have heq :
      (∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
        (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
          bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
          bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 *
          harmonicCellPairing Y Z a b (2*Real.pi*v)
            (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F₀ G₀) =
      (∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
        (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
          (f (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
            g (repeatedBigAuxSplitEquiv P A B hU hAB aux).2) *
          physicalPhase ζ (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
          harmonicCellPairing Y Z a b (2*Real.pi*v)
            (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F₀ G₀) := by
    apply sum_congr rfl
    intro aux _
    rw [mul_assoc (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ), htest]
    ring
  rw [← heq]
  have hnonneg : 0 ≤ Y*L^(-D) := mul_nonneg hY.le (Real.rpow_nonneg (by linarith) _)
  by_cases hx : ∃ x, bA x ≠ 0
  · by_cases hy : ∃ y, bB y ≠ 0
    · have hHA : L^q ≤ HA := (hcell S hS ell probes r A hA hAne Q h hh hh1 d χ ζ hx).1
      have hHB : L^q ≤ HB := (hcell S hS ell probes t B hB hBne Q h hh hh1 e ψ ζ hy).1
      have hq1 : 1 ≤ L^q := Real.one_le_rpow (by linarith) hq
      have hscale : L^q ≤ HA*HB := by
        calc L^q ≤ HA := hHA
             _ = HA*1 := by ring
             _ ≤ HA*HB := mul_le_mul_of_nonneg_left (hq1.trans hHB) (Real.exp_pos _).le
      have hminor' : ∀ θ, θ ∉ productMajorArcSet k L q HA HB →
          ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ‖ ≤ L^(-(D+E+1)) := by
        intro θ hθ
        rw [physical_aux_mellin_multiplier_split P V A B hU hAB k f g hposA hposB ζ θ]
        exact hm S hS ell probes r t A B hA hAne hB hBne hU hAB k Q h hh d e χ ψ a b v θ hθ
      simpa only [physicalFreeFactor] using
        harmonic_cell_aux_local_energy_decay P V A B hU hAB k bA bB
          (hmass S hS).1 (fun _ => rfl)
          (prime_cell_phased_conjugate_norm _ h d χ ζ)
          (prime_cell_phased_conjugate_norm _ h e ψ ζ)
          Z a b (2*Real.pi*v) F₀ G₀ hk hL hq hK hkB
          (Real.exp_pos _) (Real.exp_pos _) hY hscale hf hg hminor' (hlocal hx hy)
    · push Not at hy
      simpa only [hy, mul_zero, zero_mul, sum_const_zero, norm_zero] using hnonneg
  · push Not at hx
    simpa only [hx, mul_zero, zero_mul, sum_const_zero, norm_zero] using hnonneg
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_big_slot_cell_lower {c : ℝ} (hc : 0 < c) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      ∀ (ell : ℕ) (A : Finset (RepeatedBigFlatIndex S J ell)),
        (∃ i : A, i.val.1.val ∈ candidateBigPIndices c L) →
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d : ℤ) (χ : BoundedPrimitiveCharacter Q) (ζ : ℝ),
        (∃ x : (∀ i : A, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
            physicalPhase ζ (∏ i, (x i).val) ≠ 0) →
        Real.exp (L^(3/10 : ℝ)-1) ≤ Real.exp (((d : ℝ)-1)*h) := by
  obtain ⟨_, _, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  obtain ⟨_, _, _, _, hbig⟩ := eventually_candidate_P_groups
    (α := (3/10 : ℝ)) (β := (2/5 : ℝ)) hc (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hpool, hbig] with L hp hb
  intro S hS P ell A hi Q h hh hh1 d χ ζ hx
  obtain ⟨i, hi⟩ := hi
  obtain ⟨x, hx⟩ := hx
  have hprime (j : A) : (x j).val.Prime :=
    ((hp.2.2.2.2.2 j.val.1.val (hS j.val.1.property)).2.2 (x j).val (x j).property).1
  have hiBig : Real.exp (L^(3/10 : ℝ)) < ((x i).val : ℝ) :=
    ((hb.2.2.2 i.val.1.val hi).2.2 (x i).val (x i).property).2.1
  have hsingle : (x i).val ≤ ∏ j : A, (x j).val :=
    single_le_prod' (fun j _ => (hprime j).one_le) (mem_univ i)
  have hprod : Real.exp (L^(3/10 : ℝ)) ≤ ((∏ j : A, (x j).val : ℕ) : ℝ) :=
    hiBig.le.trans (by exact_mod_cast hsingle)
  have hpos : 0 < ∏ j : A, (x j).val := by
    have hp0 := (Real.exp_pos _).trans_le hprod
    exact_mod_cast hp0
  have hcell := (prime_cell_phased_conjugate_range
    (fun i : A => P i.val.1) hh d χ ζ x hpos hx).2
  apply le_of_mul_le_mul_left (a := Real.exp 1)
  · calc
      Real.exp 1 * Real.exp (L^(3/10 : ℝ)-1) = Real.exp (L^(3/10 : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp ((d : ℝ)*h) := hprod.trans hcell
      _ = Real.exp h * Real.exp (((d : ℝ)-1)*h) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh1) (Real.exp_pos _).le
  · exact Real.exp_pos 1
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
variable (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
end Fine
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {N J ell m B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : ↥(P g)), NeZero p.val]
  (C : Fin m → Fin N → Finset (Fin J)) (k : Fin m → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (m + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin m → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
end Physical
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateB0HarmonicCorrelation (c L q : ℝ) (r jStar : ℕ)
    (P : Finset ℕ) (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (ν Z : ℝ) (k : ℤ)
    (M : Finset ℕ) (α : ℕ → ℂ) (χ : DirichletCharacter ℂ (2*k.natAbs))
    (ζ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  typeIIRetainedHarmonicCorrelation Z k M (candidateRetainedAllocationSupport c L r jStar P take) α
    (fun n => markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) q
      (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p:ℝ)) (fun _ => 1) (n:ℤ))
    (fun h => candidateRemainingComplexCoefficient c L r jStar take twist
      (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) h))
    (2*Real.pi*ν) χ ζ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_B0_retained_eq_separated (c L q : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (ν : ℝ) :
    candidateB0RetainedCoefficient c L q r jStar take twist ν =
      typeIISeparatedH
        (fun n => markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) q
          (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p:ℝ)) (fun _ => 1) (n:ℤ))
        (fun h => candidateRemainingComplexCoefficient c L r jStar take twist
          (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) h))
        (2*Real.pi*ν) := by
  rw [candidate_B0_retained_eq_phase]
  funext h
  simp only [candidateRetainedComplexCoefficient, typeIISeparatedH, mul_assoc]
end Bounty
section
open Finset Filter MeasureTheory Real
open scoped Topology
namespace ThirdTypeIICompact
open Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def phase (x : Fin 3 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∏ i, (x i : ℂ) ^ (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def weight (A L U V E Z : ℝ) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (∏ i, ((![U,U,Z] i : ℝ) : ℂ) ^ (-((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I)) *
    typeIIPulledFourier A (L^88) (U/(2*(k:ℝ)*E)) (Z/((k:ℝ)*U*V)) (1/(U*V)) ξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cutoff (L V E : ℝ) (k : ℤ) (x : Fin 3 → ℝ) : ℝ :=
  typeIIEMajorant (L^88) (((x 1-x 0)/(2*(k:ℝ)))/E) *
    typeIINMajorant (((x 1-x 0)*x 2/((k:ℝ)*x 0*x 1)+1/x 0)/V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_mul_phase_eq (A L U V E Z : ℝ) (k : ℤ)
    (x : Fin 3 → ℝ) (hU : 0 < U) (hZ : 0 < Z) (hx : ∀ i, 0 < x i)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    weight A L U V E Z k ξ * phase x ξ =
      typeIIPulledFourierIntegrand A (L^88) (U/(2*(k:ℝ)*E))
        (Z/((k:ℝ)*U*V)) (1/(U*V)) (typeIILogCoordinates x ![U,U,Z]) ξ := by
  have hs : ∀ i, 0 < (![U,U,Z] i : ℝ) := by intro i; fin_cases i <;> assumption
  rw [typeIIPulledFourierIntegrand, typeII_pulled_logarithmic_phase_separation x _ hx hs]
  unfold weight phase
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_coupled_cutoff_separation {A K D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V E Z : ℝ) (k : ℤ), 0 < U → 0 < V → 0 < Z → k ≠ 0 →
      E = U*L^(-K) → 1 ≤ U*V → Z ≤ 24*U^2*V*L^88/E →
      ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
      (∀ i, typeIILogCoordinates x ![U,U,Z] i ∈ Set.Icc (-A) A) →
      ‖(cutoff L V E k x : ℂ) -
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ L^F},
          weight A L U V E Z k ξ * phase x ξ‖ ≤ L^(-D) := by
  have ha : 0 ≤ typeIIScaleEnvelopeExponent K (K+89) := by
    unfold typeIIScaleEnvelopeExponent
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨F, hF, hcut⟩ := typeII_pulled_fourier_exists_power_cutoff hA ha hD
  refine ⟨F, hF, ?_⟩
  filter_upwards [hcut, eventually_ge_atTop (24:ℝ)] with L hcut hL
  intro U V E Z k hU hV hZ hk hE hUV hZbound x hx hbox
  have hp := typeII_localized_parameter_envelope hL hU hV hZ.le hk hE hUV hZbound
  have hb := hcut (typeIIScaleParameters L U V E Z k) hp (typeIILogCoordinates x ![U,U,Z])
  have hxvec : ![x 0,x 1,x 2] = x := by ext i; fin_cases i <;> rfl
  have he := typeII_scale_log_cutoff_eq_majorants (L := L) (E := E) (k := (k:ℝ))
    (hx 0) (hx 1) (hx 2) hU hV hZ (by exact_mod_cast hk)
    (by simpa only [hxvec] using hbox)
  simp only [hxvec] at he
  change ‖(typeIIPulledCutoff A (L^88) (U/(2*(k:ℝ)*E))
    (Z/((k:ℝ)*U*V)) (1/(U*V)) (typeIILogCoordinates x ![U,U,Z]) : ℂ) -
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ L^F},
      typeIIPulledFourierIntegrand A (L^88) (U/(2*(k:ℝ)*E))
        (Z/((k:ℝ)*U*V)) (1/(U*V)) (typeIILogCoordinates x ![U,U,Z]) ξ‖ ≤ L^(-D) at hb
  rw [he] at hb
  simpa only [cutoff, ← weight_mul_phase_eq A L U V E Z k x hU hZ hx] using hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrable_weight_mul_phase (A L U V E Z : ℝ) (k : ℤ)
    (x : Fin 3 → ℝ) (hU : 0 < U) (hZ : 0 < Z) (hx : ∀ i, 0 < x i) :
    Integrable (fun ξ => weight A L U V E Z k ξ * phase x ξ) := by
  simpa only [weight_mul_phase_eq A L U V E Z k x hU hZ hx] using
    typeII_pulled_fourier_integrand_integrable A (L^88) (U/(2*(k:ℝ)*E))
      (Z/((k:ℝ)*U*V)) (1/(U*V)) (typeIILogCoordinates x ![U,U,Z])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cutoff_error {ι : Type*} (S : Finset ι) (ω : ι → ℂ)
    (x : ι → Fin 3 → ℝ) (A L U V E Z : ℝ) (k : ℤ)
    (T : Set (EuclideanSpace ℝ (Fin 3))) (ε : ℝ) (hU : 0 < U) (hZ : 0 < Z)
    (hx : ∀ i ∈ S, ω i ≠ 0 → ∀ j, 0 < x i j)
    (herr : ∀ i ∈ S, ω i ≠ 0 →
      ‖(cutoff L V E k (x i) : ℂ) -
        ∫ ξ in T, weight A L U V E Z k ξ * phase (x i) ξ‖ ≤ ε) :
    ‖(∑ i ∈ S, ω i * (cutoff L V E k (x i) : ℂ)) -
      ∫ ξ in T, weight A L U V E Z k ξ * ∑ i ∈ S, ω i * phase (x i) ξ‖ ≤
      ε * ∑ i ∈ S, ‖ω i‖ := by
  have hi (i : ι) (h : i ∈ S) : IntegrableOn
      (fun ξ => ω i * (weight A L U V E Z k ξ * phase (x i) ξ)) T := by
    by_cases hz : ω i = 0
    · simp only [hz, zero_mul]
      exact integrableOn_zero
    · exact ((integrable_weight_mul_phase A L U V E Z k (x i) hU hZ (hx i h hz)).const_mul _).integrableOn
  have hs : (fun ξ => weight A L U V E Z k ξ * ∑ i ∈ S, ω i * phase (x i) ξ) =
      fun ξ => ∑ i ∈ S, ω i * (weight A L U V E Z k ξ * phase (x i) ξ) := by
    funext ξ
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hs, integral_finsetSum S hi]
  simp_rw [integral_const_mul]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, ‖ω i * (cutoff L V E k (x i) : ℂ) -
        ω i * ∫ ξ in T, weight A L U V E Z k ξ * phase (x i) ξ‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, ε * ‖ω i‖ := by
      apply sum_le_sum
      intro i h
      by_cases hz : ω i = 0
      · simp only [hz, zero_mul, sub_zero, norm_zero, mul_zero, le_refl]
      · rw [← mul_sub, norm_mul, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (herr i h hz) (norm_nonneg _)
    _ = _ := (mul_sum ..).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finite_coupled_cutoff_separation {A K D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V E Z : ℝ) (k : ℤ), 0 < U → 0 < V → 0 < Z → k ≠ 0 →
      E = U*L^(-K) → 1 ≤ U*V → Z ≤ 24*U^2*V*L^88/E →
      ∀ {ι : Type} (S : Finset ι) (ω : ι → ℂ) (x : ι → Fin 3 → ℝ),
      (∀ i ∈ S, ω i ≠ 0 → (∀ j, 0 < x i j) ∧
        (∀ j, typeIILogCoordinates (x i) ![U,U,Z] j ∈ Set.Icc (-A) A)) →
      ‖(∑ i ∈ S, ω i * (cutoff L V E k (x i) : ℂ)) -
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ L^F},
          weight A L U V E Z k ξ * ∑ i ∈ S, ω i * phase (x i) ξ‖ ≤
        L^(-D) * ∑ i ∈ S, ‖ω i‖ := by
  obtain ⟨F, hF, hcut⟩ := exists_coupled_cutoff_separation (K := K) hA hD
  refine ⟨F, hF, ?_⟩
  filter_upwards [hcut] with L hcut
  intro U V E Z k hU hV hZ hk hE hUV hZbound ι S ω x hx
  exact finite_cutoff_error S ω x A L U V E Z k _ _ hU hZ
    (fun i hi hn => (hx i hi hn).1)
    (fun i hi hn => hcut U V E Z k hU hV hZ hk hE hUV hZbound (x i)
      (hx i hi hn).1 (hx i hi hn).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_norm (A L U V E Z : ℝ) (k : ℤ) (hU : 0 < U) (hZ : 0 < Z)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖weight A L U V E Z k ξ‖ =
      ‖typeIIPulledFourier A (L^88) (U/(2*(k:ℝ)*E)) (Z/((k:ℝ)*U*V)) (1/(U*V)) ξ‖ := by
  have hs : ∀ i, 0 < (![U,U,Z] i : ℝ) := by intro i; fin_cases i <;> assumption
  have hp : ‖∏ i, ((![U,U,Z] i : ℝ) : ℂ) ^
      (-((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [norm_prod]
    apply prod_eq_one
    intro i _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hs i)]
    simp
  rw [weight, norm_mul, hp, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_weight_l1_bound {A K : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V E Z : ℝ) (k : ℤ), 0 < U → 0 < V → 0 < Z → k ≠ 0 →
      E = U*L^(-K) → 1 ≤ U*V → Z ≤ 24*U^2*V*L^88/E →
      (∫ ξ : EuclideanSpace ℝ (Fin 3), ‖weight A L U V E Z k ξ‖) ≤ L^C := by
  have ha : 0 ≤ typeIIScaleEnvelopeExponent K (K+89) := by
    unfold typeIIScaleEnvelopeExponent
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hb⟩ := typeII_pulled_fourier_polynomial_l1_cost hA ha
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (24:ℝ)] with L hb hL
  intro U V E Z k hU hV hZ hk hE hUV hZbound
  have hp := typeII_localized_parameter_envelope hL hU hV hZ.le hk hE hUV hZbound
  simp_rw [weight_norm A L U V E Z k hU hZ]
  exact hb (typeIIScaleParameters L U V E Z k) hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_weight_le (A L U V E Z : ℝ) (k : ℤ)
    (hU : 0 < U) (hZ : 0 < Z) (T : Set (EuclideanSpace ℝ (Fin 3)))
    (hT : MeasurableSet T) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ ξ ∈ T, ‖f ξ‖ ≤ R) :
    ‖∫ ξ in T, weight A L U V E Z k ξ * f ξ‖ ≤
      (∫ ξ : EuclideanSpace ℝ (Fin 3), ‖weight A L U V E Z k ξ‖) * R := by
  have hi : Integrable (fun ξ => ‖weight A L U V E Z k ξ‖) := by
    simp_rw [weight_norm A L U V E Z k hU hZ]
    exact (typeII_pulled_fourier_integrable A (L^88) (U/(2*(k:ℝ)*E))
      (Z/((k:ℝ)*U*V)) (1/(U*V))).norm
  calc
    _ ≤ ∫ ξ in T, ‖weight A L U V E Z k ξ‖ * R := by
      apply norm_integral_le_of_norm_le (hi.mul_const R).integrableOn
      filter_upwards [ae_restrict_mem hT] with ξ hξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf ξ hξ) (norm_nonneg _)
    _ = (∫ ξ in T, ‖weight A L U V E Z k ξ‖) * R := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (setIntegral_le_integral hi (Eventually.of_forall (fun _ => norm_nonneg _))) hR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finite_cutoff_bound {A K : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D → ∃ F : ℝ, 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V E Z : ℝ) (k : ℤ), 0 < U → 0 < V → 0 < Z → k ≠ 0 →
      E = U*L^(-K) → 1 ≤ U*V → Z ≤ 24*U^2*V*L^88/E →
      ∀ {ι : Type} (S : Finset ι) (ω : ι → ℂ) (x : ι → Fin 3 → ℝ),
      (∀ i ∈ S, ω i ≠ 0 → (∀ j, 0 < x i j) ∧
        (∀ j, typeIILogCoordinates (x i) ![U,U,Z] j ∈ Set.Icc (-A) A)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ≤ L^F →
        ‖∑ i ∈ S, ω i * phase (x i) ξ‖ ≤ R) →
      ‖∑ i ∈ S, ω i * (cutoff L V E k (x i) : ℂ)‖ ≤
        L^(-D) * ∑ i ∈ S, ‖ω i‖ + L^C * R := by
  obtain ⟨C, hC, hcost⟩ := exists_weight_l1_bound (K := K) hA
  refine ⟨C, hC, ?_⟩
  intro D hD
  obtain ⟨F, hF, hcut⟩ := exists_finite_coupled_cutoff_separation (K := K) hA hD
  refine ⟨F, hF, ?_⟩
  filter_upwards [hcost, hcut] with L hcost hcut
  intro U V E Z k hU hV hZ hk hE hUV hZbound ι S ω x hx R hR hf
  have he := hcut U V E Z k hU hV hZ hk hE hUV hZbound S ω x hx
  let t := ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ L^F},
    weight A L U V E Z k ξ * ∑ i ∈ S, ω i * phase (x i) ξ
  have ht : ‖t‖ ≤ L^C * R :=
    (integral_weight_le A L U V E Z k hU hZ _
      (isClosed_le continuous_norm continuous_const).measurableSet _ hR hf).trans
      (mul_le_mul_of_nonneg_right (hcost U V E Z k hU hV hZ hk hE hUV hZbound) hR)
  calc
    _ = ‖((∑ i ∈ S, ω i * (cutoff L V E k (x i) : ℂ))-t)+t‖ := by rw [sub_add_cancel]
    _ ≤ ‖(∑ i ∈ S, ω i * (cutoff L V E k (x i) : ℂ))-t‖+‖t‖ := norm_add_le _ _
    _ ≤ _ := add_le_add he ht
end ThirdTypeIICompact
end
section
open Finset Filter MeasureTheory Real
open scoped Topology ComplexConjugate
namespace ThirdTypeIIEnergy
open Bounty ThirdTypeIICompact
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coordinates (y : TypeIIShiftIndex) : Fin 3 → ℝ :=
  ![(y.2.1.1:ℝ),(y.2.2.1:ℝ),(y.1.2:ℝ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def amplitude (Z : ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d)
    (α aH : ℕ → ℂ) (y : TypeIIShiftIndex) : ℂ :=
  (typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) * typeIICrossCharacterAmplitude χ α aH y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dyadic_character_bound (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D → ∃ F : ℝ, 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V E Z : ℝ) (k : ℤ), 0 < U → 0 < V → 0 < Z → k ≠ 0 →
      E = U*L^(-K) → 1 ≤ U*V → Z ≤ 24*U^2*V*L^88/E →
      ∀ (M H Zs : Finset ℕ) (α aH : ℕ → ℂ)
        (χ : DirichletCharacter ℂ (2*k.natAbs)),
      (∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) →
      (∀ z ∈ Zs, 0 < z ∧ 0 < (z:ℤ)+k) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ≤ L^F →
        ‖∑ y ∈ typeIICrossSlice M H Zs k,
          amplitude Z χ α aH y * phase (coordinates y) ξ‖ ≤ R) →
      ‖∑ y ∈ typeIICrossSlice M H Zs k,
        (typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) *
          typeIIRealShiftWeight
            (fun e n => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V)) α aH y *
          χ (y.2.1.1 : ZMod (2*k.natAbs)) * conj (χ (y.2.2.1 : ZMod (2*k.natAbs)))‖ ≤
        L^(-D) * (∑ z ∈ Zs, factorizationAbsoluteMass M H α aH z *
          factorizationAbsoluteMass M H α aH ((z:ℤ)+k).toNat) + L^C * R := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_finite_cutoff_bound (A := 1) (K := K) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro D hD
  obtain ⟨F, hF, hbound⟩ := hbound D hD
  refine ⟨F, hF, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with L hbound hL
  intro U V E Z k hU hV hZ hk hE hUV hZbound M H Zs α aH χ hM hpos R hR hphase
  have hMpos : ∀ m ∈ M, 0 < m := by
    intro m hm
    exact_mod_cast hU.trans_le (hM m hm).1
  have hgeom : ∀ y ∈ typeIICrossSlice M H Zs k, amplitude Z χ α aH y ≠ 0 →
      (∀ i, 0 < coordinates y i) ∧
      (∀ i, typeIILogCoordinates (coordinates y) ![U,U,Z] i ∈ Set.Icc (-1) 1) := by
    intro y hy hn
    obtain ⟨hks, hpairs⟩ := mem_product.mp (mem_filter.mp hy).1
    obtain ⟨hm, hm'⟩ := mem_product.mp hpairs
    have hmy := hM _ (mem_product.mp hm).1
    have hm'y := hM _ (mem_product.mp hm').1
    have hzy := (hpos _ (mem_product.mp hks).2).1
    have hψ : typeIISmoothDyadic ((y.1.2:ℝ)/Z) ≠ 0 := by
      intro hz
      exact hn (by simp only [amplitude, hz, Complex.ofReal_zero, zero_mul])
    constructor
    · intro i
      fin_cases i
      · exact hU.trans_le hmy.1
      · exact hU.trans_le hm'y.1
      · change (0:ℝ) < (y.1.2:ℝ)
        exact_mod_cast hzy
    · intro i
      fin_cases i
      · exact typeII_factor_two_log_box hU hmy
      · exact typeII_factor_two_log_box hU hm'y
      · exact typeII_smooth_dyadic_log_box hψ
  have hb := hbound U V E Z k hU hV hZ hk hE hUV hZbound
    (typeIICrossSlice M H Zs k) (amplitude Z χ α aH) coordinates hgeom R hR hphase
  have hsum :
      (∑ y ∈ typeIICrossSlice M H Zs k,
        amplitude Z χ α aH y * (cutoff L V E k (coordinates y):ℂ)) =
      ∑ y ∈ typeIICrossSlice M H Zs k,
        (typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) *
          typeIIRealShiftWeight
            (fun e n => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V)) α aH y *
          χ (y.2.1.1 : ZMod (2*k.natAbs)) * conj (χ (y.2.2.1 : ZMod (2*k.natAbs))) := by
    apply sum_congr rfl
    intro y hy
    have hky : y.1.1 = k := mem_singleton.mp (mem_product.mp (mem_product.mp (mem_filter.mp hy).1).1).1
    dsimp only [amplitude, cutoff, coordinates, typeIIRealShiftWeight,
      typeIICrossCharacterAmplitude, typeIIRealE, typeIIRealN]
    rw [hky]
    push_cast
    ring
  rw [hsum] at hb
  apply hb.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith : 0 ≤ L) _)
  exact typeII_cross_character_absolute_mass_le M H Zs k Z typeIISmoothDyadic α aH χ
    hMpos hk (fun z _ => by rw [abs_of_nonneg (typeII_smooth_dyadic_bounds _).1]; exact (typeII_smooth_dyadic_bounds _).2) hpos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem localized_factorization_mass (M H Zs : Finset ℕ) (α aH : ℕ → ℂ)
    (k : ℤ) (Z : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ m ∈ M, ‖α m‖ ≤ A)
    (haH : ∀ h ∈ H, h ≠ 0 → ‖aH h‖ ≤ B*(h.divisors.card:ℝ))
    (hpos : ∀ z ∈ Zs, 0 < z ∧ 0 < (z:ℤ)+k)
    (hloc : ∀ z ∈ Zs, (z:ℝ) ≤ 2*Z) (hk : |(k:ℝ)| ≤ Z) :
    (∑ z ∈ Zs, factorizationAbsoluteMass M H α aH z *
      factorizationAbsoluteMass M H α aH ((z:ℤ)+k).toNat) ≤
      (A*B)^2*(⌈3*Z⌉₊:ℝ)*(1+log (⌈3*Z⌉₊:ℝ))^15 := by
  have hZ : 0 ≤ Z := (abs_nonneg (k:ℝ)).trans hk
  have hN : ∀ z ∈ Zs, z ≤ ⌈3*Z⌉₊ ∧ ((z:ℤ)+k).toNat ≤ ⌈3*Z⌉₊ := by
    intro z hz
    have hc : 3*Z ≤ (⌈3*Z⌉₊:ℝ) := Nat.le_ceil _
    have hzR := hloc z hz
    have hkR := (abs_le.mp hk).2
    constructor
    · exact_mod_cast (show (z:ℝ) ≤ (⌈3*Z⌉₊:ℝ) by linarith)
    · have hi : (z:ℤ)+k ≤ (⌈3*Z⌉₊:ℤ) := by
        exact_mod_cast (show (((z:ℤ)+k:ℤ):ℝ) ≤ (⌈3*Z⌉₊:ℝ) by push_cast; linarith)
      omega
  exact factorization_absolute_cross_moment Zs (fun z => z)
    (fun z => ((z:ℤ)+k).toNat) ⌈3*Z⌉₊ M H α aH hA hB hα haH
    (by intro x _ y _ h; exact h)
    (by
      intro x hx y hy h
      have := (hpos x hx).2
      have := (hpos y hy).2
      change ((x:ℤ)+k).toNat = ((y:ℤ)+k).toNat at h
      omega)
    (fun z hz => Nat.ne_of_gt (hpos z hz).1)
    (by intro z hz; have := (hpos z hz).2; omega)
    (fun z hz => (hN z hz).1) (fun z hz => (hN z hz).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dyadic_power_bound (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B D : ℝ, ∃ F : ℝ, 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V E Z : ℝ) (k : ℤ), 0 < U → 0 < V → 1 ≤ Z → k ≠ 0 →
      E = U*L^(-K) → 1 ≤ U*V → Z ≤ 24*U^2*V*L^88/E →
      log Z ≤ 3*L → |(k:ℝ)| ≤ Z →
      ∀ (M H Zs : Finset ℕ) (α aH : ℕ → ℂ)
        (χ : DirichletCharacter ℂ (2*k.natAbs)),
      (∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) →
      (∀ z ∈ Zs, 0 < z ∧ 0 < (z:ℤ)+k) → (∀ z ∈ Zs, (z:ℝ) ≤ 2*Z) →
      (∀ m ∈ M, ‖α m‖ ≤ L^A) →
      (∀ h ∈ H, h ≠ 0 → ‖aH h‖ ≤ L^B*(h.divisors.card:ℝ)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ≤ L^F →
        ‖∑ y ∈ typeIICrossSlice M H Zs k,
          amplitude Z χ α aH y * phase (coordinates y) ξ‖ ≤ R) →
      ‖∑ y ∈ typeIICrossSlice M H Zs k,
        (typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) *
          typeIIRealShiftWeight
            (fun e n => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V)) α aH y *
          χ (y.2.1.1 : ZMod (2*k.natAbs)) * conj (χ (y.2.2.1 : ZMod (2*k.natAbs)))‖ ≤
        Z*L^(-D) + L^C * R := by
  obtain ⟨C, hC, hbound⟩ := exists_dyadic_character_bound K
  refine ⟨C, hC, ?_⟩
  intro A B D
  let T := max 0 (D+2*(A+B)+16)
  obtain ⟨F, hF, hbound⟩ := hbound T (le_max_left _ _)
  refine ⟨F, hF, ?_⟩
  filter_upwards [hbound, eventually_localized_divisor_moment_cost (by norm_num : (0:ℝ) ≤ 3),
    eventually_ge_atTop (1:ℝ)] with L hbound hcost hL
  intro U V E Z k hU hV hZ hk hE hUV hZupper hlog hksize
    M H Zs α aH χ hM hpos hloc hα haH R hR hphase
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hb := hbound U V E Z k hU hV hZ0 hk hE hUV hZupper M H Zs α aH χ hM hpos R hR hphase
  have hm := localized_factorization_mass M H Zs α aH k Z
    (rpow_nonneg hL0.le A) (rpow_nonneg hL0.le B) hα haH hpos hloc hksize
  have hp : (L^A*L^B)^2 = L^(2*(A+B)) := by
    rw [← rpow_add hL0, ← rpow_mul_natCast hL0.le]
    congr 1
    ring
  have hm' : (∑ z ∈ Zs, factorizationAbsoluteMass M H α aH z *
      factorizationAbsoluteMass M H α aH ((z:ℤ)+k).toNat) ≤ Z*L^(2*(A+B)+16) := by
    calc
      _ ≤ (L^A*L^B)^2*(⌈3*Z⌉₊:ℝ)*(1+log (⌈3*Z⌉₊:ℝ))^15 := hm
      _ = L^(2*(A+B))*((⌈3*Z⌉₊:ℝ)*(1+log (⌈3*Z⌉₊:ℝ))^15) := by rw [hp]; ring
      _ ≤ L^(2*(A+B))*(Z*L^(16:ℝ)) :=
        mul_le_mul_of_nonneg_left (hcost Z hZ hlog) (rpow_nonneg hL0.le _)
      _ = _ := by rw [rpow_add hL0]; ring
  have he : L^(-T)*(Z*L^(2*(A+B)+16)) ≤ Z*L^(-D) := by
    calc
      _ = Z*L^(-T+(2*(A+B)+16)) := by rw [rpow_add hL0 (-T) (2*(A+B)+16)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL
        (by have := le_max_right 0 (D+2*(A+B)+16); dsimp only [T]; linarith)) hZ0.le
  exact hb.trans (add_le_add ((mul_le_mul_of_nonneg_left hm' (rpow_nonneg hL0.le _)).trans he) le_rfl)
end ThirdTypeIIEnergy
end
section
open Finset
open scoped ComplexConjugate
namespace CompactTypeIIHarmonic
open Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_sum_eq_harmonic
    (Z : ℝ) (k : ℤ) (M H Zs : Finset ℕ)
    (α : ℕ → ℂ) (W : ℕ → ℝ) (B : ℕ → ℂ) (ρ : ℝ)
    (χ : DirichletCharacter ℂ (2*k.natAbs))
    (hM : ∀ m ∈ M, 0 < m) (hk : k ≠ 0) (hZ : 0 < Z)
    (hpos : ∀ z ∈ Zs, 0 < z ∧ 0 < (z : ℤ)+k)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    (∑ y ∈ typeIICrossSlice M H Zs k,
      ((typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) *
        typeIICrossCharacterAmplitude χ α (typeIISeparatedH W B ρ) y) *
      (∏ i, ((![(y.2.1.1:ℝ),(y.2.2.1:ℝ),(y.1.2:ℝ)] : Fin 3 → ℝ) i : ℂ) ^
        (((2*Real.pi*ξ i : ℝ):ℂ)*Complex.I))) =
    (Z : ℂ) * ∑ z ∈ Zs,
      ((typeIIHarmonicDyadic ((z:ℝ)/Z)/(z:ℝ):ℝ):ℂ) *
        typeIICrossPairCoefficient M H
          (fun m => α m*χ (m : ZMod (2*k.natAbs))) W B ρ
          (2*Real.pi*ξ 0) (2*Real.pi*ξ 1) (2*Real.pi*ξ 2) z
          ((z:ℤ)+k).toNat := by
  classical
  calc
    _ = ∑ y ∈ typeIICrossSlice M H Zs k,
        ((typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) *
          typeIICrossCharacterAmplitude χ α (typeIISeparatedH W B ρ) y) *
        typeIICrossFourierPowers y ξ := by
      apply sum_congr rfl
      intro y hy
      have hy' := mem_product.mp (mem_filter.mp hy).1
      have hm := (mem_product.mp (mem_product.mp hy'.2).1).1
      have hm' := (mem_product.mp (mem_product.mp hy'.2).2).1
      have hz := (mem_product.mp hy'.1).2
      rw [typeII_cross_fourier_powers_eq y (hM _ hm) (hM _ hm') (hpos _ hz).1 ξ]
    _ = ∑ z ∈ Zs, (typeIISmoothDyadic ((z:ℝ)/Z):ℂ) *
        typeIICrossPairCoefficient M H
          (fun m => α m*χ (m : ZMod (2*k.natAbs))) W B ρ
          (2*Real.pi*ξ 0) (2*Real.pi*ξ 1) (2*Real.pi*ξ 2) z
          ((z:ℤ)+k).toNat := by
      rw [typeII_cross_slice_sum_singletons M H Zs k _ hM hk]
      apply sum_congr rfl
      intro z hz
      rw [← typeII_cross_slice_singleton_eq_cross_pair_coefficient M H k z
        ((z:ℤ)+k).toNat (fun m => α m*χ (m : ZMod (2*k.natAbs))) W B ρ
        (2*Real.pi*ξ 0) (2*Real.pi*ξ 1) (2*Real.pi*ξ 2) hM hk
        (Int.toNat_of_nonneg (hpos z hz).2.le).symm, mul_sum]
      apply sum_congr rfl
      intro y hy
      have hzy : y.1.2 = z := mem_singleton.mp
        (mem_product.mp (mem_product.mp (mem_filter.mp hy).1).1).2
      simp only [typeIICrossCharacterAmplitude, typeIICrossFourierPowers, hzy, map_mul]
      ring
    _ = _ := by
      rw [typeII_finite_harmonic_normalization Zs hZ typeIISmoothDyadic
        _ (fun z hz => (hpos z hz).1)]
      rfl
end CompactTypeIIHarmonic
end
section
open Finset Filter MeasureTheory Real
open scoped Topology ComplexConjugate
namespace ThirdTypeIIHarmonic
open Bounty ThirdTypeIICompact ThirdTypeIIEnergy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dyadic_harmonic_bound (K a b D : ℝ) :
    ∃ Q F : ℝ, 0 < Q ∧ 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V E Z : ℝ) (k : ℤ), 0 < U → 0 < V → 1 ≤ Z → k ≠ 0 →
      E = U*L^(-K) → 1 ≤ U*V → Z ≤ 24*U^2*V*L^88/E →
      log Z ≤ 3*L → |(k:ℝ)| ≤ Z →
      ∀ (M H Zs : Finset ℕ) (α : ℕ → ℂ) (W : ℕ → ℝ) (B : ℕ → ℂ) (ρ : ℝ)
        (χ : DirichletCharacter ℂ (2*k.natAbs)),
      (∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) →
      (∀ z ∈ Zs, 0 < z ∧ 0 < (z:ℤ)+k) → (∀ z ∈ Zs, (z:ℝ) ≤ 2*Z) →
      (∀ m ∈ M, ‖α m‖ ≤ L^a) →
      (∀ h ∈ H, h ≠ 0 → ‖typeIISeparatedH W B ρ h‖ ≤ L^b*(h.divisors.card:ℝ)) →
      (∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ≤ L^F →
        ‖∑ z ∈ Zs, ((typeIIHarmonicDyadic ((z:ℝ)/Z)/(z:ℝ):ℝ):ℂ) *
          typeIICrossPairCoefficient M H (fun m => α m*χ (m : ZMod (2*k.natAbs))) W B ρ
            (2*Real.pi*ξ 0) (2*Real.pi*ξ 1) (2*Real.pi*ξ 2) z ((z:ℤ)+k).toNat‖ ≤ L^(-Q)) →
      ‖∑ y ∈ typeIICrossSlice M H Zs k,
        (typeIISmoothDyadic ((y.1.2:ℝ)/Z):ℂ) *
          typeIIRealShiftWeight
            (fun e n => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V))
            α (typeIISeparatedH W B ρ) y *
          χ (y.2.1.1 : ZMod (2*k.natAbs)) * conj (χ (y.2.2.1 : ZMod (2*k.natAbs)))‖ ≤
        Z*L^(-D) := by
  obtain ⟨C, hC, hbound⟩ := exists_dyadic_power_bound K
  obtain ⟨F, hF, hbound⟩ := hbound a b (D+1)
  let Q := max 1 (C+D+1)
  refine ⟨Q, F, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hF, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (2:ℝ)] with L hbound hL
  intro U V E Z k hU hV hZ hk hE hUV hZupper hlog hksize
    M H Zs α W B ρ χ hM hpos hloc hα haH hcorr
  have hL0 : 0 < L := by linarith
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hMpos : ∀ m ∈ M, 0 < m := by
    intro m hm
    exact_mod_cast hU.trans_le (hM m hm).1
  have hphase : ∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ≤ L^F →
      ‖∑ y ∈ typeIICrossSlice M H Zs k,
        amplitude Z χ α (typeIISeparatedH W B ρ) y * phase (coordinates y) ξ‖ ≤ Z*L^(-Q) := by
    intro ξ hξ
    have he := CompactTypeIIHarmonic.phase_sum_eq_harmonic Z k M H Zs α W B ρ χ hMpos hk hZ0 hpos ξ
    change (∑ y ∈ typeIICrossSlice M H Zs k,
      amplitude Z χ α (typeIISeparatedH W B ρ) y * phase (coordinates y) ξ) = _ at he
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ0]
    exact mul_le_mul_of_nonneg_left (hcorr ξ hξ) hZ0.le
  have hb := hbound U V E Z k hU hV hZ hk hE hUV hZupper hlog hksize
    M H Zs α (typeIISeparatedH W B ρ) χ hM hpos hloc hα haH (Z*L^(-Q)) (by positivity) hphase
  have hexp : C-Q ≤ -(D+1) := by
    have := le_max_right 1 (C+D+1)
    dsimp only [Q]
    linarith
  have hp : L^C*(Z*L^(-Q)) ≤ Z*L^(-(D+1)) := by
    calc
      _ = Z*L^(C-Q) := by rw [sub_eq_add_neg, rpow_add hL0 C (-Q)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith) hexp) hZ0.le
  have hsum : Z*L^(-(D+1))+Z*L^(-(D+1)) ≤ Z*L^(-D) := by
    rw [show -(D+1) = -D-1 by ring, rpow_sub hL0, rpow_one]
    calc
      _ = (2/L)*(Z*L^(-D)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hL0).mpr hL)
  exact hb.trans ((add_le_add le_rfl hp).trans hsum)
end ThirdTypeIIHarmonic
end
section
open Finset
open scoped ComplexConjugate
namespace CompactTypeIINormalization
open Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_family_bound {n : ℕ} [NeZero n] {ι : Type*}
    (J : Finset ι) (S : DirichletCharacter ℂ n → ι → ℂ) (δ : ι → ℝ)
    (hS : ∀ χ, ∀ j ∈ J, ‖S χ j‖ ≤ δ j) :
    ‖(1/(n.totient:ℂ)) * ∑ χ, ∑ j ∈ J, S χ j‖ ≤ ∑ j ∈ J, δ j := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ n) = n.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
  have hφ : (0:ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc
    _ ≤ (1/(n.totient:ℝ)) * ∑ _χ : DirichletCharacter ℂ n, ∑ j ∈ J, δ j := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro χ _
      exact (norm_sum_le _ _).trans (sum_le_sum (hS χ))
    _ = ∑ j ∈ J, δ j := by simp [hcard, ne_of_gt hφ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_slice_bound
    (L U V E : ℝ) (k : ℤ) (M H Zs : Finset ℕ) (α aH : ℕ → ℂ)
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hE : 0 < E)
    (hUV : 4 ≤ U*V) (hk : k ≠ 0)
    (hM : ∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U))
    (δ : ℕ → ℝ)
    (hδ : ∀ χ : DirichletCharacter ℂ (2*k.natAbs),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ‖∑ y ∈ typeIICrossSlice M H Zs k,
        (typeIISmoothDyadic ((y.1.2:ℝ)/typeIISmoothDyadicScale U V E j):ℂ) *
          typeIIRealShiftWeight
            (fun e n => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V)) α aH y *
          χ (y.2.1.1 : ZMod (2*k.natAbs)) * conj (χ (y.2.2.1 : ZMod (2*k.natAbs)))‖ ≤ δ j) :
    ‖typeIIRealCharacterSlice M H Zs k
      (fun e n => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V)) α aH‖ ≤
      ∑ j ∈ range (typeIISmoothDyadicCount L), δ j := by
  classical
  let : NeZero (2*k.natAbs) := ⟨by
    simpa only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Int.natAbs_eq_zero] using hk⟩
  rw [typeIIRealCharacterSlice, dite_eq_right hk]
  unfold typeIIRealCharacterAverage
  simp_rw [typeII_majorant_character_dyadic_partition L U V E k M H Zs α aH
    _ hL hU hV hE hUV hM]
  exact normalized_family_bound _ _ δ hδ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_interval_norm_le (N : ℕ) (f : ℤ → ℂ) (δ : ℝ)
    (hzero : f 0 = 0)
    (hbound : ∀ k ∈ Icc (-(N:ℤ)) (N:ℤ), k ≠ 0 → ‖f k‖ ≤ δ) :
    ‖∑ k ∈ Icc (-(N:ℤ)) (N:ℤ), f k‖ ≤ (2*(N:ℝ))*δ := by
  classical
  have heq : (∑ k ∈ Icc (-(N:ℤ)) (N:ℤ), f k) =
      ∑ k ∈ (Icc (-(N:ℤ)) (N:ℤ)).filter (fun k => k ≠ 0), f k := by
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hk : k = 0 <;> simp [hk, hzero]
  rw [heq]
  calc
    _ ≤ ∑ _k ∈ (Icc (-(N:ℤ)) (N:ℤ)).filter (fun k => k ≠ 0), δ := by
      apply (norm_sum_le _ _).trans
      exact sum_le_sum (fun k hk => hbound k (mem_filter.mp hk).1 (mem_filter.mp hk).2)
    _ = (2*(N:ℝ))*δ := by simp [signed_interval_nonzero_card]
end CompactTypeIINormalization
end
section
open Finset Filter Real
open scoped ComplexConjugate
namespace CompactTypeIIOffDiagonal
open Bounty CompactTypeIINormalization
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_off_diagonal_harmonic_bound (K a b T : ℝ) :
    ∃ Q F : ℝ, 0 < Q ∧ 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V E Wrough : ℝ) (N : ℕ), 0 < U → 0 < V → E = U*L^(-K) →
      4 ≤ U*V → max 1 (N:ℝ) ≤ typeIISmoothDyadicScale U V E 0 →
      log (24*U^2*V*L^88/E) ≤ 3*L →
      (2*U)/(2*(E/(2*L^88))) ≤ (N:ℝ) → (N:ℝ) ≤ Wrough → 2 ≤ Wrough →
      ∀ (M H : Finset ℕ) (α : ℕ → ℂ) (W : ℕ → ℝ) (B : ℕ → ℂ) (ρ : ℝ),
      (∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) → (∀ h ∈ H, 0 < h) →
      (∀ m ∈ M, ‖α m‖ ≤ L^a) →
      (∀ h ∈ H, h ≠ 0 → ‖typeIISeparatedH W B ρ h‖ ≤ L^b*(h.divisors.card:ℝ)) →
      (∀ m ∈ M, α m ≠ 0 → ∀ p ∈ m.primeFactors, Wrough < (p:ℝ)) →
      (∀ k ∈ Icc (-(N:ℤ)) (N:ℤ), k ≠ 0 →
        ∀ j ∈ range (typeIISmoothDyadicCount L),
        ∀ χ : DirichletCharacter ℂ (2*k.natAbs),
        ∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ≤ L^F →
        let M₀ := M.filter (fun m => α m ≠ 0)
        let Z := typeIISmoothDyadicScale U V E j
        let Zs := typeIIActiveCrossZ Z k (Icc 0 (M₀.sup id * H.sup id))
        ‖∑ z ∈ Zs, ((typeIIHarmonicDyadic ((z:ℝ)/Z)/(z:ℝ):ℝ):ℂ) *
          typeIICrossPairCoefficient M₀ H (fun m => α m*χ (m : ZMod (2*k.natAbs))) W B ρ
            (2*Real.pi*ξ 0) (2*Real.pi*ξ 1) (2*Real.pi*ξ 2) z ((z:ℤ)+k).toNat‖ ≤ L^(-Q)) →
      typeIIOffDiagonalEnergy (Icc ⌈E/(2*L^88)⌉₊ ⌊2*E⌋₊)
        (Icc ⌈V/2⌉₊ ⌊3*V⌋₊) M H
        (fun e n => typeIIEMajorant (L^88) ((e:ℝ)/E) * typeIINMajorant ((n:ℝ)/V))
        α (typeIISeparatedH W B ρ) ≤
      (2*(N:ℝ)) * (∑ j ∈ range (typeIISmoothDyadicCount L), typeIISmoothDyadicScale U V E j) * L^(-T) := by
  classical
  obtain ⟨Q, F, hQ, hF, hbound⟩ := ThirdTypeIIHarmonic.exists_dyadic_harmonic_bound K a b T
  refine ⟨Q, F, hQ, hF, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with L hbound hL
  intro U V E Wrough N hU hV hE hUV hbase hlog hN hNW hWr M H α W B ρ
    hM hH hα haH hrough hcorr
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hE0 : 0 < E := by rw [hE]; positivity
  let M₀ := M.filter (fun m => α m ≠ 0)
  let Zs := Icc 0 (M₀.sup id * H.sup id)
  let η := fun e n : ℝ => typeIIEMajorant (L^88) (e/E) * typeIINMajorant (n/V)
  let aH := typeIISeparatedH W B ρ
  have hM₀ : ∀ m ∈ M₀, (m:ℝ) ∈ Set.Icc U (2*U) := by
    intro m hm
    exact hM m (mem_filter.mp hm).1
  have hslices : ∀ k ∈ Icc (-(N:ℤ)) (N:ℤ), k ≠ 0 →
      ‖typeIIRealCharacterSlice M₀ H Zs k η α aH‖ ≤
        ∑ j ∈ range (typeIISmoothDyadicCount L), typeIISmoothDyadicScale U V E j * L^(-T) := by
    intro k hk hk0
    apply character_slice_bound L U V E k M₀ H Zs α aH hL0 hU hV hE0 hUV hk0 hM₀
    intro χ j hj
    let Z := typeIISmoothDyadicScale U V E j
    have hZ0 : 0 < Z := typeII_smooth_dyadic_scale_pos hU hV hE0 j
    have hZmono : typeIISmoothDyadicScale U V E 0 ≤ Z :=
      typeII_smooth_dyadic_scale_mono_zero hU hV hE0 j
    have hZ1 : 1 ≤ Z := (le_trans (le_max_left _ _) hbase).trans hZmono
    have hZN : (N:ℝ) ≤ Z := (le_trans (le_max_right _ _) hbase).trans hZmono
    have hZupper : Z ≤ 24*U^2*V*L^88/E :=
      typeII_smooth_dyadic_scale_le hL hU hV hE0 (mem_range.mp hj)
    have hZlog : log Z ≤ 3*L := (Real.log_le_log hZ0 hZupper).trans hlog
    have hksize : |(k:ℝ)| ≤ Z := by
      have hi : |k| ≤ (N:ℤ) := abs_le.mpr (mem_Icc.mp hk)
      have hr : |(k:ℝ)| ≤ (N:ℝ) := by exact_mod_cast hi
      exact hr.trans hZN
    have hb := hbound U V E Z k hU hV hZ1 hk0 hE (by linarith) hZupper hZlog hksize
      M₀ H (typeIIActiveCrossZ Z k Zs) α W B ρ χ hM₀
      (fun z hz => ⟨(mem_filter.mp hz).2.1, (mem_filter.mp hz).2.2.1⟩)
      (fun z hz => (mem_filter.mp hz).2.2.2)
      (fun m hm => hα m (mem_filter.mp hm).1) haH
      (hcorr k hk hk0 j hj χ)
    have heq := typeII_smooth_cross_sum_active_support M₀ H Zs k Z
      (fun y => typeIIRealShiftWeight η α aH y *
        χ (y.2.1.1 : ZMod (2*k.natAbs)) * conj (χ (y.2.2.1 : ZMod (2*k.natAbs)))) hZ0 hH
    simp only [← mul_assoc] at heq
    rw [heq]
    exact hb
  have hMpos : ∀ m ∈ M, 0 < m := by
    intro m hm
    exact_mod_cast hU.trans_le (hM m hm).1
  rw [typeII_majorant_off_diagonal_bounded M H α aH hL0 hE0 hV hMpos
    (fun m hm => (hM m hm).2) hN hNW hWr hrough, ← Complex.re_sum]
  apply (Complex.re_le_norm _).trans
  have hs := signed_interval_norm_le N (fun k => typeIIRealCharacterSlice M₀ H Zs k η α aH)
    (∑ j ∈ range (typeIISmoothDyadicCount L), typeIISmoothDyadicScale U V E j * L^(-T))
    (by simp [typeIIRealCharacterSlice]) hslices
  simpa only [← sum_mul, mul_assoc] using hs
end CompactTypeIIOffDiagonal
end
section
open Finset Filter Real
namespace ThirdTypeIICandidate
open Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_B0_bound_of_harmonic {c b A D : ℝ}
    (hc : 0 < c) (hb : 0 < b) {r : ℕ} (hr : 6 ≤ r) :
    ∃ Kmin : ℝ, 0 < Kmin ∧ ∀ K : ℝ, Kmin ≤ K →
      ∃ Q F : ℝ, 0 < Q ∧ 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (jStar : ℕ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool),
      take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar (by omega) hj)) = false →
      ∀ (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (ν R U V : ℝ),
      Real.exp (b*L) ≤ U → U ≤ Real.exp L → Real.exp (b*L) ≤ V → V ≤ Real.exp L →
      2*U*V ≤ R*Real.exp L → ∀ (P M N : Finset ℕ) (α β : ℕ → ℂ),
      (∀ p ∈ P, 0 < p) → (∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) →
      (∀ n ∈ N, (n:ℝ) ∈ Set.Icc V (2*V)) →
      (∀ m, m ∉ M → α m = 0) → (∀ n, n ∉ N → β n = 0) →
      (∀ m ∈ M, ‖α m‖ ≤ L^A) → (∀ n ∈ N, ‖β n‖ ≤ L^A) →
      (∀ m ∈ M, α m ≠ 0 → ∀ p ∈ m.primeFactors, Real.exp (Real.sqrt L) < (p:ℝ)) →
      (∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K:ℤ)) (typeIIAdmissibleDeterminantBound L K),
        k ≠ 0 → ∀ j ∈ range (typeIISmoothDyadicCount L),
        ∀ χ : DirichletCharacter ℂ (2*k.natAbs), ∀ ζ : EuclideanSpace ℝ (Fin 3), ‖ζ‖ ≤ L^F →
        ‖candidateB0HarmonicCorrelation c L (1/2) r jStar P take
          (candidateAllocationFourierTwist c L r jStar take ξ) ν
          (typeIISmoothDyadicScale U V (U*L^(-K)) j) k M α χ ζ‖ ≤ L^(-Q)) →
      ‖candidateRetainedAllocationIntegrand c L (1/2) r jStar (Real.log (U*L^(-K))) P take
        (candidateBoxFiniteTest L (U*L^(-K)) (Icc 1 ⌊R*Real.exp L⌋₊)
          (fun u => typeIIMellinPhase ν u * ∑ m ∈ (2*u+1).divisors, α m*β ((2*u+1)/m))) ξ‖ ≤
        (2*U*V*L^(-D/2)) * ‖activeAllocationFourierWeight (candidateAllocationRadius r)
          (candidateAllocationActive c L r jStar) take ξ‖ := by
  classical
  obtain ⟨aE, aH, haE, haH, hcoeff⟩ := exists_candidate_B0_polynomial_bounds hc hr
  obtain ⟨Kmin, hKmin, hdiag⟩ := exists_typeII_actual_diagonal_saving
    (C := 2) (by norm_num) aE A A aH D
  refine ⟨Kmin, hKmin, ?_⟩
  intro K hK
  have hK0 : 0 ≤ K := hKmin.le.trans hK
  obtain ⟨Q, F, hQ, hF, hoff⟩ := CompactTypeIIOffDiagonal.exists_off_diagonal_harmonic_bound
    K A aH (D+K+2*aE+2*A+177)
  refine ⟨Q, F, hQ, hF, ?_⟩
  filter_upwards [hcoeff, hdiag, hoff, eventually_typeII_actual_dyadic_geometry hb hK0,
    eventually_ge_atTop (576:ℝ)] with L hcoeff hdiag hoff hgeo hL
  intro jStar hj take hkeep ξ ν R U V hUlo hUhi hVlo hVhi hR
    P M N α β hP hM hN hαsupport hβsupport hα hβ hrough hcorr
  have hL0 : 0 < L := by linarith
  obtain ⟨hU, hV, hE, hUV, hlogUV, hdet, hbase, hlog, hbound, hWr⟩ :=
    hgeo U V (U*L^(-K)) hUlo hUhi hVlo hVhi rfl
  have hH : ∀ h ∈ candidateRetainedAllocationSupport c L r jStar P take, 0 < h :=
    fun h hh => candidate_retained_allocation_support_pos c L r jStar P take hP hh
  obtain ⟨htaken, hretained⟩ := hcoeff jStar hj take hkeep ξ ν
  have hd := hdiag K U V M (candidateRetainedAllocationSupport c L r jStar P take) α
    (candidateB0RetainedCoefficient c L (1/2) r jStar take
      (candidateAllocationFourierTwist c L r jStar take ξ) ν)
    hK hU hV (by linarith) hlogUV
    (fun m hm => Nat.cast_pos.mp (hU.trans_le (hM m hm).1))
    (fun m hm => (hM m hm).2) hH hα (fun h hh => hretained h (hH h hh))
  have he := hoff U V (U*L^(-K)) (Real.exp (Real.sqrt L))
    (typeIIAdmissibleDeterminantBound L K) hU hV rfl hUV hbase hlog hdet hbound hWr
    M (candidateRetainedAllocationSupport c L r jStar P take) α
    (fun n => markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) (1/2)
      (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p:ℝ)) (fun _ => 1) (n:ℤ))
    (fun h => candidateRemainingComplexCoefficient c L r jStar take
      (candidateAllocationFourierTwist c L r jStar take ξ)
      (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) h))
    (2*Real.pi*ν) hM hH hα
    (by
      intro h hh hn
      rw [← candidate_B0_retained_eq_separated]
      exact hretained h (hH h hh)) hrough hcorr
  rw [← candidate_B0_retained_eq_separated] at he
  have herr := typeII_actual_dyadic_error_saving (aE := aE) (A := A) (D := D)
    (T := D+K+2*aE+2*A+177) hL hK0 hU hV (E := U*L^(-K)) rfl (le_refl _)
  have hfactor : 0 ≤ 2*(U*L^(-K))*V*(L^aE)^2*(L^A)^2 := by positivity
  have ho := (mul_le_mul_of_nonneg_left he hfactor).trans herr
  have hs := candidate_retained_box_smooth_cauchy c L r jStar P M N take ξ
    (U*L^(-K)) ν R U V (L^aE) (L^A) α β hL0 hE hU hV hP
    (fun m hm => (hM m hm).2) hN hR hαsupport hβsupport
    (fun e he => htaken e (candidate_taken_product_support_pos c L r jStar take
      (mem_filter.mp he).1)) hβ
  dsimp only at hd hs
  have hs' := hs.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ (U*V)^2*L^(-D) + (U*V)^2*L^(-D) by
      rw [mul_add]
      exact add_le_add hd ho) (sq_nonneg _))
  have hpow : (L^(-D/2))^2 = L^(-D) := by
    rw [← Real.rpow_mul_natCast hL0.le]
    congr 1
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply hs'.trans
  simp only [mul_pow, hpow]
  nlinarith [sq_nonneg ‖activeAllocationFourierWeight (candidateAllocationRadius r)
    (candidateAllocationActive c L r jStar) take ξ‖, Real.rpow_nonneg hL0.le (-D)]
end ThirdTypeIICandidate
end
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_B0_bound_of_harmonic {c b A D : ℝ}
    (hc : 0 < c) (hb : 0 < b) {r : ℕ} (hr : 6 ≤ r) :
    ∃ Kmin : ℝ, 0 < Kmin ∧ ∀ K : ℝ, Kmin ≤ K →
      ∃ Q F : ℝ, 0 < Q ∧ 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (jStar : ℕ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool),
      take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar (by omega) hj)) = false →
      ∀ (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (ν R U V : ℝ),
      Real.exp (b*L) ≤ U → U ≤ Real.exp L → Real.exp (b*L) ≤ V → V ≤ Real.exp L →
      2*U*V ≤ R*Real.exp L → ∀ (P M N : Finset ℕ) (α β : ℕ → ℂ),
      (∀ p ∈ P, 0 < p) → (∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) →
      (∀ n ∈ N, (n:ℝ) ∈ Set.Icc V (2*V)) →
      (∀ m, m ∉ M → α m = 0) → (∀ n, n ∉ N → β n = 0) →
      (∀ m ∈ M, ‖α m‖ ≤ L^A) → (∀ n ∈ N, ‖β n‖ ≤ L^A) →
      (∀ m ∈ M, α m ≠ 0 → ∀ p ∈ m.primeFactors, Real.exp (Real.sqrt L) < (p:ℝ)) →
      (∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K:ℤ)) (typeIIAdmissibleDeterminantBound L K),
        k ≠ 0 → ∀ j ∈ range (typeIISmoothDyadicCount L),
        ∀ χ : DirichletCharacter ℂ (2*k.natAbs), ∀ ζ : EuclideanSpace ℝ (Fin 3), ‖ζ‖ ≤ L^F →
        ‖candidateB0HarmonicCorrelation c L (1/2) r jStar P take
          (candidateAllocationFourierTwist c L r jStar take ξ) ν
          (typeIISmoothDyadicScale U V (U*L^(-K)) j) k M α χ ζ‖ ≤ L^(-Q)) →
      ‖candidateRetainedAllocationIntegrand c L (1/2) r jStar (Real.log (U*L^(-K))) P take
        (candidateBoxFiniteTest L (U*L^(-K)) (Icc 1 ⌊R*Real.exp L⌋₊)
          (fun u => typeIIMellinPhase ν u * ∑ m ∈ (2*u+1).divisors, α m*β ((2*u+1)/m))) ξ‖ ≤
        (2*U*V*L^(-D/2)) * ‖activeAllocationFourierWeight (candidateAllocationRadius r)
          (candidateAllocationActive c L r jStar) take ξ‖ := by
  exact ThirdTypeIICandidate.exists_candidate_B0_bound_of_harmonic (A := A) (D := D) hc hb hr
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_path_integrand_factor
    {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (β : PhysicalPrime P → ℝ) (B : ℕ) (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ L p =
      (physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell : ℂ) *
      physicalBareWalkScalar (fun g : ↥groupsᶜ => V g.val) patterns
        (fun i g => C i g.val) (fun _ _ => 0) (fun _ _ _ _ _ => 1)
        (fun j => physicalRestrictedEdge (fun g => g ∈ groupsᶜ) patterns C (finitePathLabels p j))
        (fun j g => finitePathMarks L p j g.val) (n + 1) *
      (∏ j ∈ range (n + 1), physicalMemoryLabeledScalar (fun g : {g // g ∉ groupsᶜ} => V g.val)
        patterns (fun i g => C i g.val) (fun _ => 0)
        (physicalFixedEdgeBigCoefficient (fun g => g ∈ groupsᶜ) patterns C
          (ζ ((n + 1) - 1 - j)) (physicalLocalFourierCoefficient C k K θ ((n + 1) - 1 - j))
          (finitePathLabels p j) (finitePathMarks L p j) (finitePathMarks L p (j + 1)))
        (physicalRestrictedEdge (fun g => g ∉ groupsᶜ) patterns C (finitePathLabels p j))
        (fun g => finitePathMarks L p j g.val) (fun g => finitePathMarks L p (j + 1) g.val)) *
      physicalGroupFiniteVertexWeight groupsᶜ C q k L p r *
      physicalGroupFiniteCappedHistory groups C q k β V B L p := by
  unfold physicalRootMixedPathIntegrand
  rw [← physical_group_path_mass_subtype_factors V groupsᶜ
    (fun j => C (finitePathLabels p j).2.2.1.val) ell (n + 1)]
  rw [physical_group_fourier_fixed_path_factor]
end Bounty
end
section
open scoped Classical
namespace Bounty
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootSmallPlanSmallData
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns) :
    PhysicalGroupSelectedData (fun g : ↥groupsᶜ => P g.val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val) :=
  ((physicalSmallSelectedPlanEquiv
    (fun (i : patterns) (g : ↥groupsᶜ) => C i.val g.val) hC).symm p).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_small_plan_path_selected
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) :
    physicalRootSmallPlanPath groups patterns C hC p db =
      (physicalPathSelectedEquiv patterns C).symm
        ⟨physicalRootSmallPlanPattern groups patterns C hC p,
          (physicalGroupSelectedSplit (fun g => g ∈ groupsᶜ)
            (fun j => C (physicalRootSmallPlanPattern groups patterns C hC p j).val)).symm
              (physicalRootSmallPlanSmallData groups patterns C hC p, db)⟩ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_small_plan_selected_coordinates
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) :
    physicalPathSelectedEquiv patterns C (physicalRootSmallPlanPath groups patterns C hC p db) =
        ⟨physicalRootSmallPlanPattern groups patterns C hC p,
          (physicalGroupSelectedSplit (fun g => g ∈ groupsᶜ)
            (fun j => C (physicalRootSmallPlanPattern groups patterns C hC p j).val)).symm
              (physicalRootSmallPlanSmallData groups patterns C hC p, db)⟩ := by
  rw [physical_root_small_plan_path_selected, Equiv.apply_symm_apply]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Sum
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (groups : Finset (Fin N)) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (β : PhysicalPrime P → ℝ) (B : ℕ) (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootSmallPlanSumCore
    (F : PhysicalMarkLists P J ell →
      (Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) → ℂ) : ℂ := by
  let := physicalLabeledPathFintype (P := P) (ell := ell) (n := n + 1) patterns C
  let e := physicalPathSmallPlanEquiv (P := P) (ell := ell) (n := n + 1)
    (fun g => g ∈ groupsᶜ) patterns C hC
  let := Fintype.ofEquiv _ e
  exact ∑ x, F (e.symm x).1 (e.symm x).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootSmallPlanSum : ℂ :=
  physicalRootSmallPlanSumCore (n := n) groups patterns C hC
    (physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ a : PhysicalPrime P, NeZero a.2.val] in
theorem physical_root_small_plan_sum_core
    (F : PhysicalMarkLists P J ell →
      (Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) → ℂ) :
    let := physicalLabeledPathFintype (P := P) (ell := ell) (n := n + 1) patterns C
    (∑ L : PhysicalMarkLists P J ell,
      ∑ p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell, F L p) =
      physicalRootSmallPlanSumCore groups patterns C hC F := by
  let := physicalLabeledPathFintype (P := P) (ell := ell) (n := n + 1) patterns C
  let e := physicalPathSmallPlanEquiv (P := P) (ell := ell) (n := n + 1)
    (fun g => g ∈ groupsᶜ) patterns C hC
  let := Fintype.ofEquiv _ e
  have he := e.symm.sum_comp (fun x => F x.1 x.2)
  simpa only [physicalRootSmallPlanSumCore, Fintype.sum_prod_type] using! he.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_sum_eq_small_plan :
    let := physicalLabeledPathFintype (P := P) (ell := ell) (n := n + 1) patterns C
    (∑ L : PhysicalMarkLists P J ell,
      ∑ p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
        physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ L p) =
      physicalRootSmallPlanSum (n := n) groups patterns C hC V q ζ k K β B r θ := by
  exact physical_root_small_plan_sum_core groups patterns C hC
    (physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ)
end Sum
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedBigPrimeEquiv
    {N : ℕ} (P : Fin N → Finset ℕ) (groups : Finset (Fin N)) :
    PhysicalPrime (fun g : {g // g ∉ groupsᶜ} => P g.val) ≃ ↥(physicalPrimeGroups P groups) where
  toFun p := ⟨⟨p.1.val, p.2⟩, by
    have hg : p.1.val ∈ groups := by simpa using p.1.property
    simp [physicalPrimeGroups, hg]⟩
  invFun p := ⟨⟨p.val.1, by
    have hg : p.val.1 ∈ groups := by simpa [physicalPrimeGroups] using p.property
    simpa using hg⟩, p.val.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBigPrimeNumbering
    {N M : ℕ} (P : Fin N → Finset ℕ) (groups : Finset (Fin N))
    (e : {g // g ∉ groupsᶜ} ≃ Fin M) :
    PhysicalPrime (fun h => P (e.symm h).val) ≃ ↥(physicalPrimeGroups P groups) :=
  (physicalPrimeReindex e (fun g => P g.val)).trans (physicalSelectedBigPrimeEquiv P groups)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev physicalNumberedBigPrimeNonzero
    {N M : ℕ} {P : Fin N → Finset ℕ} [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M) :
    ∀ z : PhysicalPrime (fun h => P (e.symm h).val), NeZero z.2.val :=
  fun z => inferInstanceAs (NeZero (⟨(e.symm z.1).val, z.2⟩ : PhysicalPrime P).2.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_capped_history_numbered
    {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (q : ℝ) (k : ℕ → I → ℤ)
    (β : PhysicalPrime P → ℝ) (V : Fin N → ℝ) (B : ℕ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (hB : (physicalPrimeGroups P groups).card ≤ B) :
    let := physicalNumberedBigPrimeNonzero (P := P) groups e
    physicalGroupFiniteCappedHistory groups C q k β V B L p =
    ghostPhaseCappedHistory
      (fun z : PhysicalPrime (fun h => P (e.symm h).val) => fun j =>
        globalBirthFiniteActivity
          (physicalGroupBareFiniteActivity (physicalPathSelectedEquiv patterns C (L, p)).2.2.1
            (e.symm z.1).val) j z.2)
      (fun z => physicalResidueAbsoluteHit (physicalPathSelectedOffset C k L p) (e.symm z.1).val z.2)
      (fun _ j => 1 - physicalEndpointSchedule q (n + 1) (globalBirthFiniteIndex (n + 1) j).val)
      (fun z => β ⟨(e.symm z.1).val, z.2⟩) (fun z => V (e.symm z.1).val)
      (fun _ => B) (fun _ => B) (n + 1) := by
  let := physicalNumberedBigPrimeNonzero (P := P) groups e
  unfold physicalGroupFiniteCappedHistory
  exact (ghost_phase_inactive_capped_history_reindex (physicalBigPrimeNumbering P groups e)
    (fun a : ↥(physicalPrimeGroups P groups) => fun j => globalBirthFiniteActivity
      (physicalGroupBareFiniteActivity (physicalPathSelectedEquiv patterns C (L, p)).2.2.1 a.val.1) j a.val.2)
    (fun a => physicalResidueAbsoluteHit (physicalPathSelectedOffset C k L p) a.val.1 a.val.2)
    (fun _ j => 1 - physicalEndpointSchedule q (n + 1) (globalBirthFiniteIndex (n + 1) j).val)
    (fun a => β a.val) (fun a => V a.val.1) B (n + 1) (by simpa using hB)).symm
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateHalfActiveBlockBounds : Prop :=
  ∀ (c : ℝ) (r : ℕ), 0<c → 6≤r → (11/5 : ℝ)*(r : ℝ)*c=1 →
    ∀ D : ℝ, 0≤D →
    ∀ (κ b : ℝ) (N : ℕ), 0<κ → κ≤1/50 → 0<b → b<1/2-κ → 0<N →
      (∀ z : Fin N, ∃ J : ℕ, ∀ jStar : ℕ, J<jStar →
        ∃ S₀ : ℝ, 0≤S₀ ∧ ∀ S : ℝ, S₀≤S → ∀ᶠ L : ℝ in atTop,
        ∀ i ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        ∀ j ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) (candidateCoefficient c L (1/2) r jStar)
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) i)
            (ambientRoughIntervalTypeIIAlpha (reciprocalGrid b (1/2-κ) N z) L S
              (reciprocalGrid b (1/2-κ) N z) (reciprocalGrid b (1/2-κ) N ((z : ℕ)+1))))
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) j)
            (ambientRoughTypeIIBeta (Real.exp (reciprocalGrid b (1/2-κ) N z*L))
              (Real.exp (reciprocalGrid b (1/2-κ) N ((z : ℕ)+1)*L))))
        B ≠ 0 → |B| ≤ Real.exp L * L^(-D) ) ∧
      (∃ J : ℕ, ∀ jStar : ℕ, J<jStar →
        ∃ S₀ : ℝ, 0≤S₀ ∧ ∀ S : ℝ, S₀≤S → ∀ᶠ L : ℝ in atTop,
        ∀ proxy : Bool, ∀ i ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        ∀ j ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) (candidateCoefficient c L (1/2) r jStar)
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) i) (ambientPrimeTypeIIAlpha κ L S))
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) j)
            (if proxy then ambientProxyTypeIIBeta κ L S else ambientPrimeTypeIIBeta κ L))
        B ≠ 0 → |B| ≤ Real.exp L * L^(-D) )
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_half_components_of_active_blocks
    (hB : CandidateHalfActiveBlockBounds) : CandidateHalfFixedSlotComponentBounds := by
  intro c r hc hr hcenter κ b N hκ hκmax hb hbq hN
  obtain ⟨D, hD, Jmass, hmass⟩ := exists_candidate_ambient_error_from_blocks hc
    (by omega : 0<r) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1) hcenter
  obtain ⟨hrough, hprime⟩ := hB c r hc hr hcenter D hD κ b N hκ hκmax hb hbq hN
  constructor
  · intro z
    obtain ⟨Jblock, hblock⟩ := hrough z
    refine ⟨max Jmass Jblock, ?_⟩
    intro jStar hj
    have hjmass := (le_max_left Jmass Jblock).trans_lt hj
    have hjblock := (le_max_right Jmass Jblock).trans_lt hj
    obtain ⟨S₀, hS₀, hS⟩ := hblock jStar hjblock
    refine ⟨S₀, hS₀, ?_⟩
    intro S hSge
    filter_upwards [hmass jStar hjmass,hS S hSge] with L hm hblocks
    exact hm.1 _ S _ _ hblocks
  · obtain ⟨Jblock, hblock⟩ := hprime
    refine ⟨max Jmass Jblock, ?_⟩
    intro jStar hj
    have hjmass := (le_max_left Jmass Jblock).trans_lt hj
    have hjblock := (le_max_right Jmass Jblock).trans_lt hj
    obtain ⟨S₀, hS₀, hS⟩ := hblock jStar hjblock
    refine ⟨S₀, hS₀, ?_⟩
    intro S hSge
    filter_upwards [hmass jStar hjmass,hS S hSge] with L hm hblocks
    exact hm.2 κ S hblocks
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_candidate_half_active_blocks
    (hZ : PrimitiveZeroFreeHalfPlane) (hB : CandidateHalfActiveBlockBounds) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_candidate_half_fixed_slot_components hZ
    (candidate_half_components_of_active_blocks hB)
end Bounty
end
section
open scoped Classical
namespace Bounty
section Coefficient
variable {S I V K : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : K → I → ℤ) (B : ℕ)
  (ζ : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) → ℝ)
  (coeff : ∀ key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K),
    PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C key.2.1) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalEffectivePlanCoefficientPhase
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks L pl x) : ℂ :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => C key.2.1
  let kb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) =>
    k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  finiteEventLocalPhase
    (FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels P (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key))
      (fun key => physicalFullEdgeD (Cb key)))
    (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels P (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key))
      (fun key => physicalFullEdgeD (Cb key)))
    (physicalFullKeyCoefficientPhase Cb kb ζ coeff)
    (physicalMixedBigSteps ks L pl) x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_effective_coefficient_plan_cast
    (ks : List (Option (V ⊕ K)))
    {a b : PhysicalMarkLists Ps J ell ×
      PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks}
    (h : a = b) (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks a.1 a.2 x) :
    physicalEffectivePlanCoefficientPhase C k B ζ coeff ks b.1 b.2 x
        (physicalEffectivePlanPathCastEquiv C k B ks h x p) =
      physicalEffectivePlanCoefficientPhase C k B ζ coeff ks a.1 a.2 x p := by
  cases h
  rfl
end Coefficient
end Bounty
end
section
open scoped Classical
namespace Bounty
section History
variable {I H V : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : I → ℤ)
  (f : H → I)
variable
  (ω : ∀ i, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C i g)) → PhysicalAuxLabels P (C i) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (W : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_key_history_phase
    (tag : Option (V ⊕ H)) (L : ∀ g, Finset (P g))
    (x : PhysicalFullBoundedState P J ell B)
    (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
      (fun i _ => PhysicalAuxLabels P (C (f i)))
      (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))) tag x) :
    physicalFullLedgerEventPhase C k ω β ρ W (tag.map (Sum.map id f)) (L, x)
      (fullPermutationKeyEventEquiv (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i _ => PhysicalAuxLabels P (C i))
      (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) f tag x e) =
    physicalFullLedgerEventPhase (fun i => C (f i)) (fun i => k (f i))
      (fun i => ω (f i)) β ρ W tag (L, x) e := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
end History
end Bounty
end
section
open scoped Classical
namespace Bounty
section Terminal
variable {I K : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullPathTerminal
    (steps : List (Option (I ⊕ K))) (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) :=
  finiteEventPathTerminal (FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
    (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))) steps x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_terminal_schedule_cast
    {steps steps' : List (Option (I ⊕ K))} (h : steps = steps')
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) :
    physicalFullPathTerminal C k steps' x
      (cast (congrArg (fun ks => FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ks x) h) p) =
    physicalFullPathTerminal C k steps x p := by
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_key_path_terminal {H : Type} (f : H → K)
    (steps : List (Option (I ⊕ H))) (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C (f j) g)) B
      (fun j _ => PhysicalAuxLabels P (C (f j)))
      (fun j => physicalFullEdgeDelta (C (f j)) (k (f j))) (fun j => physicalFullEdgeD (C (f j))) steps x) :
    physicalFullPathTerminal C k (steps.map (Option.map (Sum.map id f))) x
      (physicalFullKeyPathEquiv C k f steps x p) =
    physicalFullPathTerminal (fun j => C (f j)) (fun j => k (f j)) steps x p :=
  full_permutation_key_path_terminal (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) f steps x p
end Terminal
end Bounty
end
section
open scoped Classical
namespace Bounty
section Coefficient
variable {S I V K : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : K → I → ℤ) (B : ℕ)
  (ω : ∀ key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K),
    SharedActiveLabels (fun g => P g)
      (fun g => physicalFullSharedIndices (ell := ell) (C key.2.1 g)) →
    PhysicalAuxLabels P (C key.2.1) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (retention : V → ℝ) (ρ : ℝ) (W : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalEffectivePlanSignedWeight
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks L pl x) : ℂ :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => C key.2.1
  let kb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) =>
    k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  physicalFullSignedWeight Cb kb ω β retention ρ W (physicalMixedBigSteps ks L pl) x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_effective_signed_weight_plan_cast
    (ks : List (Option (V ⊕ K)))
    {a b : PhysicalMarkLists Ps J ell ×
      PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks}
    (h : a = b) (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks a.1 a.2 x) :
    physicalEffectivePlanSignedWeight C k B ω β retention ρ W ks b.1 b.2 x
        (physicalEffectivePlanPathCastEquiv C k B ks h x p) =
      physicalEffectivePlanSignedWeight C k B ω β retention ρ W ks a.1 a.2 x p := by
  cases h
  rfl
end Coefficient
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_big_cell_local_scale {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (J : ℕ) (K q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S)
        (A B : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
        B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes) → B.Nonempty →
        (∃ i : A, i.val.1.val ∈ candidateBigPIndices c L) →
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (ζ : ℝ),
        (∃ x : (∀ i : A, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
            physicalPhase ζ (∏ i, (x i).val) ≠ 0) →
        (∃ y : (∀ i : B, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
            physicalPhase ζ (∏ i, (y i).val) ≠ 0) →
      ∀ (k : ℤ), k ≠ 0 → |(k : ℝ)| ≤ L^K →
      ∀ Psmall : ℝ, Psmall ≤ Real.exp (L^(1/5 : ℝ)) →
        let HA := Real.exp (((d : ℝ)-1)*h)
        let HB := Real.exp (((e : ℝ)-1)*h)
        let H := |(k : ℝ)| *HA*HB/L^q
        4096*Psmall*L ≤ H ∧ H ≤ Real.exp ((b/2)*L) := by
  filter_upwards [eventually_candidate_big_slot_cell_lower hc J,
    eventually_small_prime_scale_le_big (q+1),
    eventually_candidate_occupied_cell_scale hc (ε := 1) (by norm_num) J 0,
    eventually_candidate_cell_local_scale hc hb J K q 0 hq (le_refl 0),
    eventually_ge_atTop (1 : ℝ)] with L hbig hsmall hcell hlocal hL
  intro S hS P ell probes r t A B hA hAne hB hBne hAbig Q h hh hh1
    d e χ ψ ζ hx hy k hk hkK Psmall hPsmall
  let HA := Real.exp (((d : ℝ)-1)*h)
  let HB := Real.exp (((e : ℝ)-1)*h)
  change 4096*Psmall*L ≤ |(k : ℝ)| *HA*HB/L^q ∧
    |(k : ℝ)| *HA*HB/L^q ≤ Real.exp ((b/2)*L)
  have hHA : 4096*Real.exp (L^(1/5 : ℝ))*L^(q+1) ≤ HA :=
    hsmall.trans (hbig S hS ell A hAbig Q h hh hh1 d χ ζ hx)
  have hHB : 1 ≤ HB := by
    simpa only [Real.rpow_zero] using
      (hcell S hS ell probes t B hB hBne Q h hh hh1 e ψ ζ hy).1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hk1 : 1 ≤ |(k : ℝ)| := by
    have hz : (0 : ℤ) < |k| := abs_pos.mpr hk
    have hi : (1 : ℤ) ≤ |k| := by omega
    exact_mod_cast hi
  refine ⟨?_, (hlocal S hS ell probes r t A B hA hAne hB hBne Q h hh hh1
    d e χ ψ ζ hx hy k hk hkK).2⟩
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 q)).mpr
  calc
    4096*Psmall*L*L^q = 4096*Psmall*L^(q+1) := by
      rw [Real.rpow_add hL0, Real.rpow_one]
      ring
    _ ≤ 4096*Real.exp (L^(1/5 : ℝ))*L^(q+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPsmall (by norm_num))
        (Real.rpow_nonneg hL0.le _)
    _ = 1*(4096*Real.exp (L^(1/5 : ℝ))*L^(q+1))*1 := by ring
    _ ≤ |(k : ℝ)| *HA*HB := by gcongr
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rational_normalized_full_box_precision
    {ρ c E : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) (F : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ qRat : ℕ, 0 < qRat → ∀ k : ℤ,
      ∀ Y : ℝ, 1 ≤ Y → Real.log Y ≤ c*L →
      ∀ (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ) (D₀ A₀ B₀ C₀ : ℝ),
      0 ≤ D₀ → 0 ≤ A₀ → 0 ≤ B₀ → 0 ≤ C₀ → D₀*A₀*B₀*C₀ ≤ L^E →
      (∀ d ∈ D, 0 < d) → (∀ a ∈ A, 0 < a) →
      (∀ b ∈ B, 0 < b) → (∀ z ∈ C, 0 < z) →
      (∀ d ∈ D, d.Coprime qRat) → (∀ a ∈ A, a.Coprime qRat) →
      (∀ b ∈ B, b.Coprime qRat) →
      (∀ d ∈ D, ‖δ d‖ ≤ D₀) → (∀ a ∈ A, ‖α a‖ ≤ A₀) →
      (∀ b ∈ B, ‖β b‖ ≤ B₀) → (∀ z ∈ C, ‖γ z‖ ≤ C₀) →
      (∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ C,
        Y/128 ≤ ((d*a*b*z : ℕ) : ℝ) ∧
          ((d*a*b*z : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ T w : ℝ, 0 ≤ T → T ≤ L*Y →
      (∀ d ∈ qRat.divisors, ∀ ψ : AddChar (Additive (ZMod (qRat/d))ˣ) ℂ,
        ∀ u : ℝ, ‖u‖ ≤ L^ρ → (∫ s in Set.Icc (-T) T,
          ‖(∑ n ∈ D, (δ n*unitAddCharDirichlet ψ (n : ZMod (qRat/d)))*
              harmonicMellinWeight (s+w+2*Real.pi*u) n) *
            (∑ n ∈ A, (α n*unitAddCharDirichlet ψ (n : ZMod (qRat/d)))*
              harmonicMellinWeight (s+w+2*Real.pi*u) n) *
            (∑ n ∈ B, (β n*unitAddCharDirichlet ψ (n : ZMod (qRat/d)))*
              harmonicMellinWeight (s+w+2*Real.pi*u) n) *
            (∑ n ∈ C, (γ n*rationalResidualGcdMultiplier qRat d ψ n)*
              harmonicMellinWeight (s+w+2*Real.pi*u) n)‖^2) ≤ L^(-(F+1))) →
      (∫ s in Set.Icc (-T) T,
        ‖rationalFourBoxKernelSum qRat k D A B C δ α β γ
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (s+w) (n : ℝ))‖^2) ≤ (qRat : ℝ)^3*L^(-F) := by
  filter_upwards [eventually_harmonic_normalized_full_box_precision (E := E) hρ hc F,
    eventually_gt_atTop (0 : ℝ)] with L hcutoff hL
  intro qRat hqRat k Y hY hlogY D A B C δ α β γ D₀ A₀ B₀ C₀
    hD₀ hA₀ hB₀ hC₀ hprod hD hA hB hC hDcop hAcop hBcop hδ hα hβ hγ
    hgeom T w hT hTY hcentral
  have htwist (x y : ℂ) (K : ℝ) (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ 1) :
      ‖x*y‖ ≤ K := by
    calc
      _ = ‖x‖*‖y‖ := norm_mul x y
      _ ≤ ‖x‖*1 := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
      _ = ‖x‖ := mul_one _
      _ ≤ K := hx
  apply rational_box_kernel_energy_le hqRat k D A B C δ α β γ
    (fun s n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
      physicalMellinPhase (s+w) (n : ℝ)) hDcop hAcop hBcop
    (fun _ => by unfold physicalMellinPhase; fun_prop)
    (-T) T (L^(-F)) (Real.rpow_nonneg hL.le _)
  intro d hd ψ
  have hbound := hcutoff Y hY hlogY D A B C
    (fun n => δ n*unitAddCharDirichlet ψ (n : ZMod (qRat/d)))
    (fun n => α n*unitAddCharDirichlet ψ (n : ZMod (qRat/d)))
    (fun n => β n*unitAddCharDirichlet ψ (n : ZMod (qRat/d)))
    (fun n => γ n*rationalResidualGcdMultiplier qRat d ψ n)
    D₀ A₀ B₀ C₀ hD₀ hA₀ hB₀ hC₀ hprod hD hA hB hC
    (fun n hn => htwist _ _ _ (hδ n hn) ((unitAddCharDirichlet ψ).norm_le_one _))
    (fun n hn => htwist _ _ _ (hα n hn) ((unitAddCharDirichlet ψ).norm_le_one _))
    (fun n hn => htwist _ _ _ (hβ n hn) ((unitAddCharDirichlet ψ).norm_le_one _))
    (fun n hn => htwist _ _ _ (hγ n hn) (rational_residual_gcd_multiplier_norm_le qRat d ψ n))
    hgeom T w hT hTY (hcentral d hd ψ)
  simpa only [fourBoxKernelSum, mul_assoc] using hbound
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {N J ell m B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : ↥(P g)), NeZero p.val]
  (C : Fin m → Fin N → Finset (Fin J)) (k : Fin m → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (m + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin m → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
end Physical
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {N J ell m B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : ↥(P g)), NeZero p.val]
  (C : Fin m → Fin N → Finset (Fin J)) (k : Fin m → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (m + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin m → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
end Physical
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_selected_inverse_big_marks
    {G : Type*} {P : G → Finset ℕ} {J ell n : ℕ} (small : G → Prop)
    (C : Fin n → G → Finset (Fin J))
    (ds : PhysicalGroupSelectedData (fun g : {g // small g} => P g.val) ell (fun j g => C j g.val))
    (db : PhysicalGroupSelectedData (fun g : {g // ¬small g} => P g.val) ell (fun j g => C j g.val)) :
    (fun j (g : {g // ¬small g}) =>
      ((physicalGroupSelectedSplit small C).symm (ds, db)).2.1 j g.val) = db.2.1 := by
  have h := congrArg (fun d => d.2.2.1)
    ((physicalGroupSelectedSplit small C).apply_symm_apply (ds, db))
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_small_plan_big_marks
    {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) :
    (fun j (g : {g // g ∉ groupsᶜ}) =>
      (physicalPathSelectedEquiv patterns C (physicalRootSmallPlanPath groups patterns C hC p db)).2.2.1
        j g.val) = db.2.1 := by
  rw [physical_root_small_plan_selected_coordinates]
  exact physical_group_selected_inverse_big_marks _ _ _ _
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_small_plan
    {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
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
        physicalRootSmallPlanSum (n := n) groups patterns C hC V q ζ k K
          (fun a => ((a.2.val : ℝ) * b a)⁻¹) B r θ := by
  let := physicalLabeledPathFintype (P := P) (ell := ell) (n := n + 1) patterns C
  rw [physical_root_residue_model_mixed_fourier groups V patterns C q ζ k K hV hP hdis hk b hb hb0 B hB]
  apply congrArg (fun z : ℂ => ((∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) : ℂ) * z)
  apply sum_congr rfl
  intro r _
  apply congrArg (fun z : ℂ =>
    ((∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) * z)
  apply congrArg (fun f : ℝ → ℂ => ∫ θ : ℝ in (0 : ℝ)..1, f θ)
  funext θ
  exact physical_root_mixed_sum_eq_small_plan (I := I) (P := P) (J := J) (ell := ell) (n := n) groups patterns C hC V q ζ k K
    (fun a => ((a.2.val : ℝ) * b a)⁻¹) B r θ
end Bounty
end
section
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
end

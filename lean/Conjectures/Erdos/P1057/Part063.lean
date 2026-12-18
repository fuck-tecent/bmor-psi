import Conjectures.Erdos.P1057.Part062

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_harmonic_eq_saturated_endpoints {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (hr : 0 < r)
      (hj : jStar ∈ candidateQIndices c L) (X : ℝ)
      (take : Fin ((candidateQIndices c L).card*r) → Bool)
      (hkeep : take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar hr hj)) = false)
      (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (σ : ℝ),
    (∀ p ∈ candidateRoughBand c L jStar,
      twist (candidateRoughSlot c L r jStar hr hj) p = typeIIPhase σ p) →
    ∀ (Z : ℝ) (k : ℤ) (M : Finset ℕ) (α : ℕ → ℂ) (ν : ℝ)
      (χ : DirichletCharacter ℂ (2*k.natAbs)) (ξ : EuclideanSpace ℝ (Fin 3)),
    |(k : ℝ)| ≤ Z → 3*Z < X →
    (∀ m ∈ M, 0 < m) → (∀ m, m ∉ M → α m = 0) →
    (∀ m ∈ M, α m ≠ 0 → Disjoint m.primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
    let H := candidateRetainedAllocationSupport c L r jStar (candidateSmallPSet c L X) take
    let M₀ := M.filter (fun m => α m ≠ 0)
    let Zs := typeIIActiveCrossZ Z k (Icc 0 (M₀.sup id * H.sup id))
    let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
    let W : ℕ → ℝ := fun n => markedDivisorWeight (candidatePIndices c L)
      (candidatePBand (c*L)) q (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1) (n : ℤ)
    let cr := candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist
    let F₀ := invariantTripleEndpoint P
      (fun m => α m * χ (m : ZMod (2*k.natAbs)) * typeIIPhase ((2*Real.pi*ν)-2*Real.pi*ξ 1) m)
      (fun p => if p ∈ candidateRoughBand c L jStar then typeIIPhase (-σ) p else 0)
      (fun s => conj (cr s))
    let G₀ := invariantTripleEndpoint P
      (fun m => α m * χ (m : ZMod (2*k.natAbs)) * typeIIPhase (2*Real.pi*ξ 0+(2*Real.pi*ν)) m)
      (fun p => if p ∈ candidateRoughBand c L jStar then typeIIPhase (-σ) p else 0)
      (fun s => conj (cr s))
    candidateB0HarmonicCorrelation c L q r jStar (candidateSmallPSet c L X) take twist
      ν Z k M α χ ξ =
      ∑ z ∈ Zs, ((typeIIHarmonicDyadic ((z : ℝ)/Z)/(z : ℝ) : ℝ) : ℂ) *
        (typeIIPhase ((2*Real.pi*ν)+2*Real.pi*ξ 2) z * typeIIPhase (-(2*Real.pi*ν)) ((z : ℤ)+k).toNat *
          conj (F₀ z) * G₀ ((z : ℤ)+k).toNat * (W z : ℂ) * (W ((z : ℤ)+k).toNat : ℂ)) := by
  classical
  filter_upwards [eventually_candidate_cross_pair_eq_saturated_endpoints hc] with L hL
  intro q r jStar hr hj X take hkeep twist σ hphase Z k M α ν χ ξ hk hX hM hα hfree
  dsimp only
  unfold candidateB0HarmonicCorrelation typeIIRetainedHarmonicCorrelation
  dsimp only
  apply sum_congr rfl
  intro z hz
  have hzpos := (mem_filter.mp hz).2.1
  have hwpos := (mem_filter.mp hz).2.2.1
  obtain ⟨hzX, hwX⟩ := active_cross_endpoints_lt_cutoff hz hk hX
  have hsupport : ∀ m, m ∉ M.filter (fun m => α m ≠ 0) → α m = 0 := by
    intro m hm
    by_cases hmM : m ∈ M
    · by_contra hne
      exact hm (mem_filter.mpr ⟨hmM, hne⟩)
    · exact hα m hmM
  rw [hL q r jStar hr hj X take hkeep twist σ hphase
    (M.filter (fun m => α m ≠ 0)) α (2*k.natAbs) χ (2*Real.pi*ν)
    (2*Real.pi*ξ 0) (2*Real.pi*ξ 1) (2*Real.pi*ξ 2) z ((z : ℤ)+k).toNat
    hzpos (Int.pos_iff_toNat_pos.mp hwpos) hzX hwX
    (fun m hm => hM m (mem_filter.mp hm).1)
    (fun m hm => hfree m (mem_filter.mp hm).1 (mem_filter.mp hm).2) hsupport]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_typeII_nonzero_factors (T : Finset ℕ) (μ α β : ℕ → ℝ)
    (hne : shiftedTypeIIBilinear T μ α β ≠ 0) :
    ∃ v ∈ shiftedFactorPairs T, α v.1 ≠ 0 ∧ β v.2 ≠ 0 := by
  obtain ⟨v,hv,hterm⟩ := exists_ne_zero_of_sum_ne_zero hne
  refine ⟨v,hv,?_,?_⟩
  · intro hzero
    exact hterm (by rw [hzero,mul_zero,zero_mul])
  · intro hzero
    exact hterm (by rw [hzero,mul_zero])
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_finite_mixed_bound_of_saturated_harmonic_range {c b A D Bwin : ℝ} (R : ℝ) (hRcoarse : 1 ≤ R)
    (hc : 0 < c) (hb : 0 < b) (hBwin : 0 ≤ Bwin) {r : ℕ} (hr : 6 ≤ r) :
    ∃ Kmin : ℝ, 0 < Kmin ∧ ∀ K : ℝ, Kmin ≤ K →
      ∃ Q F : ℝ, 0 < Q ∧ 0 < F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (jStar : ℕ), jStar ∈ candidateQIndices c L →
      ∀ (U V T : ℝ) (M N : Finset ℕ) (α β : ℕ → ℂ),
      exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      2*U*V ≤ R*exp L →
      (∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) →
      (∀ n ∈ N, (n:ℝ) ∈ Set.Icc V (2*V)) →
      (∀ m, m ∉ M → α m = 0) → (∀ n, n ∉ N → β n = 0) →
      (∀ m ∈ M, ‖α m‖ ≤ L^A) → (∀ n ∈ N, ‖β n‖ ≤ L^A) →
      (∀ m ∈ M, α m ≠ 0 → ∀ p ∈ m.primeFactors, exp (sqrt L) < (p:ℝ)) →
      (∀ ν : ℝ, ‖ν‖ ≤ T →
        ∀ take : Fin ((candidateQIndices c L).card*r) → Bool,
        (∀ i, candidateAllocationActive c L r jStar i = false → take i = false) →
        ∀ ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ,
        (∀ i, ‖ξ i‖ ≤ L) →
        ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K:ℤ)) (typeIIAdmissibleDeterminantBound L K),
        k ≠ 0 → ∀ j ∈ range (typeIISmoothDyadicCount L),
        ∀ χ : DirichletCharacter ℂ (2*k.natAbs), ∀ ζ : EuclideanSpace ℝ (Fin 3), ‖ζ‖ ≤ L^F →
        ‖candidateB0HarmonicCorrelation c L (1/2) r jStar
          (candidateSmallPSet c L (exp (4*L))) take
          (candidateAllocationFourierTwist c L r jStar take ξ) ν
          (typeIISmoothDyadicScale U V (U*L^(-K)) j) k M α χ ζ‖ ≤ L^(-Q)) →
      ‖∫ ν in {ν : ℝ | ‖ν‖ ≤ T},
        candidateFiniteMixedMellinIntegrand c L (1/2) r jStar (U*L^(-K)) Bwin R
          (Icc 1 ⌊R*exp L⌋₊) (fun u m => α m*β ((2*u+1)/m)) ν‖ ≤ exp L*L^(-D) := by
  classical
  obtain ⟨Cf, hCf, hvariation⟩ := exists_candidate_mixed_fourier_variation_bound hc hBwin r
  obtain ⟨Kmin, hKmin, hpoint⟩ :=
    exists_candidate_B0_bound_of_harmonic (A := A) (D := 2*(D+Cf+2)) hc hb hr
  refine ⟨Kmin, hKmin, ?_⟩
  intro K hK
  obtain ⟨Q, F, hQ, hF, hpoint⟩ := hpoint K hK
  refine ⟨Q, F, hQ, hF, ?_⟩
  filter_upwards [hpoint, hvariation,
    eventually_coarse_retained_Psupport_enlarge R hc (by norm_num : (1 : ℝ) < 4),
    eventually_ge_atTop (max 1 R)] with L hpoint hvariation henlarge hL
  intro jStar hj U V T M N α β hUlo hUhi hVlo hVhi hcoarse
    hM hN hαsupport hβsupport hα hβ hrough hcorr
  have hRnonneg : 0 ≤ R := by linarith
  have hL1 : 1 ≤ L := (le_max_left 1 R).trans hL
  have hLR : R ≤ L := (le_max_right 1 R).trans hL
  have hL0 : 0 < L := by linarith [hL1]
  have hU : 0 < U := (exp_pos _).trans_le hUlo
  have hV : 0 < V := (exp_pos _).trans_le hVlo
  have hscalar : 0 ≤ 2*U*V*L^(-(2*(D+Cf+2))/2) := by positivity
  have hi := candidate_finite_mixed_mellin_norm_le_box_variation
    c L (1/2) r jStar (U*L^(-K)) Bwin R (Icc 1 ⌊R*exp L⌋₊)
    (fun u m => α m*β ((2*u+1)/m)) T hscalar (by
      intro ν hν take htake ξ hξ
      have hinactive : candidateAllocationActive c L r jStar
          ((candidateAllocationOrder c L r).symm
            (candidateRoughSlot c L r jStar (by omega) hj)) = false := by
        simp only [candidateAllocationActive, Equiv.apply_symm_apply, candidateRoughSlot,
          and_self, not_true_eq_false, decide_false]
      have hs := hpoint jStar hj take (htake _ hinactive) ξ ν R U V
        hUlo hUhi hVlo hVhi hcoarse
        (candidateSmallPSet c L (exp (4*L))) M N α β
        (fun p hp => Nat.pos_of_ne_zero (candidate_small_P_set_nonzero hp))
        hM hN hαsupport hβsupport hα hβ hrough (hcorr ν hν take htake ξ hξ)
      have heq := henlarge (1/2) r jStar (log (U*L^(-K))) (U*L^(-K))
        (Icc 1 ⌊R*exp L⌋₊)
        (fun u => typeIIMellinPhase ν u * ∑ m ∈ (2*u+1).divisors, α m*β ((2*u+1)/m))
        (by
          intro u hu
          exact (Nat.cast_le.mpr (mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))) take ξ
      rw [← heq] at hs
      simpa only [candidateFiniteCoarseMellinTest, typeIIMellinPhase] using hs)
  have hexp : -(2*(D+Cf+2))/2+Cf = -D-2 := by ring
  have hpow : L^(-D-2)*L^(2 : ℝ) = L^(-D) := by
    rw [← rpow_add hL0]
    congr 1
    ring
  have hR : R ≤ L^(2 : ℝ) := by
    rw [rpow_two]
    nlinarith [hL1,hLR]
  calc
    _ ≤ (2*U*V*L^(-(2*(D+Cf+2))/2))*
        candidateMixedFourierVariation c L r jStar Bwin L T := hi
    _ ≤ (2*U*V*L^(-(2*(D+Cf+2))/2))*L^Cf :=
      mul_le_mul_of_nonneg_left (hvariation jStar L T) hscalar
    _ = (2*U*V)*L^(-D-2) := by
      rw [mul_assoc, ← rpow_add hL0, hexp]
    _ ≤ (R*exp L)*L^(-D-2) :=
      mul_le_mul_of_nonneg_right hcoarse (rpow_nonneg hL0.le _)
    _ ≤ (L^2*exp L)*L^(-D-2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (exp_pos L).le)
        (rpow_nonneg hL0.le _)
    _ = exp L*L^(-D) := by
      rw [← hpow]
      ring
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
open scoped Classical
namespace Bounty
section Coefficient
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlanBigCoefficient (j : Fin (n + 1))
    (Lb Rb : PhysicalMarkLists (fun g : {g // g ∉ groupsᶜ} => P g.val) J ell)
    (ab : PhysicalAuxLabels (fun g : {g // g ∉ groupsᶜ} => P g.val)
      (fun g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)) : ℂ :=
  let ds := physicalRootSmallPlanSmallData groups patterns C hC p
  let i := (physicalRootSmallPlanPattern groups patterns C hC p j).val
  physicalCoupledBigCoefficient (fun g => g ∈ groupsᶜ) (C i) (ζ (n - j.val) i)
    (physicalLocalFourierCoefficient C k K θ (n - j.val) i)
    (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
    (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ)) (ds.1 j) Lb Rb ab
end Coefficient
end Bounty
end
section
open scoped Classical
namespace Bounty
section Coordinates
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (db : PhysicalRootSmallPlanBigData groups patterns C hC p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_path_mark_coordinate (j : Fin (n + 2)) :
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    let d := (physicalGroupSelectedSplit (fun g => g ∈ groupsᶜ)
      (fun j => C (physicalRootSmallPlanPattern groups patterns C hC p j).val)).symm
      (physicalRootSmallPlanSmallData groups patterns C hC p, db)
    finitePathMarks old.1 old.2 j.val = d.2.1 j := by
  dsimp only
  rw [physical_root_small_plan_path_selected]
  exact congrFun (physical_selected_inverse_finite_path_marks patterns C
    (physicalRootSmallPlanPattern groups patterns C hC p) _) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_path_edge_coordinate (j : Fin (n + 1)) :
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    let d := (physicalGroupSelectedSplit (fun g => g ∈ groupsᶜ)
      (fun j => C (physicalRootSmallPlanPattern groups patterns C hC p j).val)).symm
      (physicalRootSmallPlanSmallData groups patterns C hC p, db)
    finitePathLabels old.2 j.val =
      (d.2.2.1 j, d.2.2.2 j, ⟨physicalRootSmallPlanPattern groups patterns C hC p j, d.1 j⟩) := by
  dsimp only
  rw [physical_root_small_plan_path_selected]
  simp only [finitePathLabels, dif_pos j.isLt, physical_path_selected_inverse_step]
end Coordinates
end Bounty
end
section
open scoped Classical
namespace Bounty
section Path
variable {I H V : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : I → ℤ)
  (f : H → I)
variable
  (ω : ∀ i, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C i g)) → PhysicalAuxLabels P (C i) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (W : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_key_history_path
    (steps : List (Option (V ⊕ H))) (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
      (fun i _ => PhysicalAuxLabels P (C (f i)))
      (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))) steps x) :
    physicalFullHistoryPhase C k ω β ρ W (steps.map (Option.map (Sum.map id f))) x
      (physicalFullKeyPathEquiv C k f steps x p) =
    physicalFullHistoryPhase (fun i => C (f i)) (fun i => k (f i))
      (fun i => ω (f i)) β ρ W steps x p := by
  have h := full_permutation_key_ledger_phase (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i _ => PhysicalAuxLabels P (C i))
      (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) f
    (fullMixedLedgerUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i _ => PhysicalAuxLabels P (C i))
      (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)))
    (fun tag L x e => physicalFullLedgerEventPhase C k ω β ρ W tag (L, x) e)
    steps (fullActiveInitialLedger x) x p
  have hu : (fun (tag : Option (V ⊕ H)) (L : ∀ g, Finset (P g))
      (x : PhysicalFullBoundedState P J ell B)
      (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
      (fun i _ => PhysicalAuxLabels P (C (f i)))
      (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))) tag x) =>
      fullMixedLedgerUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i _ => PhysicalAuxLabels P (C i))
      (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) (tag.map (Sum.map id f)) L x
        (fullPermutationKeyEventEquiv (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i _ => PhysicalAuxLabels P (C i))
      (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) f tag x e)) =
    fullMixedLedgerUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
      (fun i _ => PhysicalAuxLabels P (C (f i)))
      (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))) := by
    funext tag L x e
    exact (by
      cases tag with
      | none => rfl
      | some tag => cases tag <;> rfl
    )
  have hp : (fun (tag : Option (V ⊕ H)) (L : ∀ g, Finset (P g))
      (x : PhysicalFullBoundedState P J ell B)
      (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
      (fun i _ => PhysicalAuxLabels P (C (f i)))
      (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))) tag x) =>
      physicalFullLedgerEventPhase C k ω β ρ W (tag.map (Sum.map id f)) (L, x)
        (fullPermutationKeyEventEquiv (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i _ => PhysicalAuxLabels P (C i))
      (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) f tag x e)) =
    (fun tag L x e => physicalFullLedgerEventPhase (fun i => C (f i)) (fun i => k (f i))
      (fun i => ω (f i)) β ρ W tag (L, x) e) := by
    funext tag L x e
    exact physical_full_key_history_phase C k f ω β ρ W tag L x e
  erw [hu, hp] at h
  exact h
end Path
end Bounty
end
section
open scoped Classical
namespace Bounty
section Coefficient
variable {S I V K : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : K → I → ℤ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalEffectivePlanTerminal
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks L pl x) :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => C key.2.1
  let kb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) =>
    k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  physicalFullPathTerminal Cb kb (physicalMixedBigSteps ks L pl) x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_effective_terminal_plan_cast
    (ks : List (Option (V ⊕ K)))
    {a b : PhysicalMarkLists Ps J ell ×
      PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks}
    (h : a = b) (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks a.1 a.2 x) :
    physicalEffectivePlanTerminal C k B ks b.1 b.2 x
        (physicalEffectivePlanPathCastEquiv C k B ks h x p) =
      physicalEffectivePlanTerminal C k B ks a.1 a.2 x p := by
  cases h
  rfl
end Coefficient
end Bounty
end
section
open Finset Classical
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
theorem physical_root_small_plan_sigma :
  let _ := physicalMixedSmallPlanFintype (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  let _ : ∀ p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns, Fintype (PhysicalRootSmallPlanBigData groups patterns C hC p) :=
    fun p => physicalGroupSelectedDataFintype
      (P := fun g : {g // g ∉ groupsᶜ} => P g.val)
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
  physicalRootSmallPlanSum (n := n) groups patterns C hC V q ζ k K β B r θ =
  ∑ p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns, ∑ db : PhysicalRootSmallPlanBigData groups patterns C hC p,
    physicalRootSmallPlanIntegrand groups patterns C hC V q ζ k K β B r θ p db := by
  let _ := physicalMixedSmallPlanFintype (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  let _ : ∀ p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns, Fintype (PhysicalRootSmallPlanBigData groups patterns C hC p) :=
    fun p => physicalGroupSelectedDataFintype
      (P := fun g : {g // g ∉ groupsᶜ} => P g.val)
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
  unfold physicalRootSmallPlanSum physicalRootSmallPlanSumCore
  dsimp only
  rw [← Fintype.sum_sigma']
  apply sum_congr
  · exact congrArg (fun inst : Fintype _ => @Finset.univ _ inst) (Subsingleton.elim _ _)
  · intro p _
    rfl
end Sum
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
variable [Fintype (PhysicalSelectedData P ell C)]
end Physical
end Bounty
end
section
open scoped Classical
namespace Bounty
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (db : PhysicalRootSmallPlanBigData groups patterns C hC p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootNumberedBigData :
    PhysicalSelectedData (fun h => P (e.symm h).val) ell
      (fun j h => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm h).val) :=
  physicalSelectedGroupReindex e (fun g => P g.val)
    (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val) db
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_numbered_big_activity (g : Fin M) :
    physicalGroupBareFiniteActivity
      (physicalPathSelectedEquiv patterns C (physicalRootSmallPlanPath groups patterns C hC p db)).2.2.1
      (e.symm g).val =
    physicalGroupBareFiniteActivity
      (physicalRootNumberedBigData groups e patterns C hC p db).2.1 g := by
  funext j z
  have hm := congrFun (congrFun (physical_root_small_plan_big_marks groups patterns C hC p db) j) (e.symm g)
  change physicalGroupPhaseActivity _ _ _ = physicalGroupPhaseActivity _ _ _
  unfold physicalGroupPhaseActivity physicalGroupMarks physicalGroupMarkEmbedding
  rw [hm]
  rfl
variable [∀ a : PhysicalPrime P, NeZero a.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_numbered_big_capped_history
    (q : ℝ) (k : ℕ → I → ℤ) (β : PhysicalPrime P → ℝ) (V : Fin N → ℝ)
    (B : ℕ) (hB : (physicalPrimeGroups P groups).card ≤ B) :
    let := physicalNumberedBigPrimeNonzero (P := P) groups e
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    physicalGroupFiniteCappedHistory groups C q k β V B old.1 old.2 =
      ghostPhaseCappedHistory
        (fun z : PhysicalPrime (fun h => P (e.symm h).val) => fun j =>
          globalBirthFiniteActivity
            (physicalGroupBareFiniteActivity
              (physicalRootNumberedBigData groups e patterns C hC p db).2.1 z.1) j z.2)
        (fun z => physicalResidueAbsoluteHit
          (P := fun h => P (e.symm h).val)
          (physicalPathSelectedOffset C k old.1 old.2) z.1 z.2)
        (fun _ j => 1 - physicalEndpointSchedule q (n + 1) (globalBirthFiniteIndex (n + 1) j).val)
        (fun z => β ⟨(e.symm z.1).val, z.2⟩) (fun z => V (e.symm z.1).val)
        (fun _ => B) (fun _ => B) (n + 1) := by
  let := physicalNumberedBigPrimeNonzero (P := P) groups e
  dsimp only
  rw [physical_group_capped_history_numbered groups e patterns C q k β V B _ _ hB]
  have ha : (fun z : PhysicalPrime (fun h => P (e.symm h).val) => fun j =>
      globalBirthFiniteActivity
        (physicalGroupBareFiniteActivity
          (physicalPathSelectedEquiv patterns C (physicalRootSmallPlanPath groups patterns C hC p db)).2.2.1
          (e.symm z.1).val) j z.2) =
      (fun z : PhysicalPrime (fun h => P (e.symm h).val) => fun j =>
        globalBirthFiniteActivity
          (physicalGroupBareFiniteActivity
            (physicalRootNumberedBigData groups e patterns C hC p db).2.1 z.1) j z.2) := by
    funext z j
    rw [physical_root_numbered_big_activity groups e patterns C hC p db]
  rw [ha]
  rfl
end Bounty
end
section
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_active_dyadic_bounds {aMin vMax : ℝ}
    (haMin : 0 < aMin) (hvMax : vMax < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (γ S a v : ℝ), aMin ≤ a → v ≤ vMax →
      ∀ (T : Finset ℕ) (μ : ℕ → ℝ) (H i j : ℕ),
      shiftedTypeIIBilinear T μ
        (typeIIRestrict (dyadicNatBucket (Icc 1 H) i) (ambientRoughIntervalTypeIIAlpha γ L S a v))
        (typeIIRestrict (dyadicNatBucket (Icc 1 H) j)
          (ambientRoughTypeIIBeta (Real.exp (a*L)) (Real.exp (v*L)))) ≠ 0 →
      Real.exp ((min ((1-vMax)/2) (aMin/2))*L) ≤ originalDyadicBase i ∧ originalDyadicBase i ≤ Real.exp L ∧
      Real.exp ((min ((1-vMax)/2) (aMin/2))*L) ≤ originalDyadicBase j ∧ originalDyadicBase j ≤ Real.exp L := by
  filter_upwards [eventually_exponential_dyadic_base_bounds (a := 1-vMax) (b := 1-aMin)
      (C := (33 : ℝ)) (by linarith) (by linarith) (by norm_num),
    eventually_exponential_dyadic_base_bounds (a := aMin) (b := vMax)
      (C := (1 : ℝ)) haMin hvMax (by norm_num),eventually_ge_atTop (0 : ℝ)]
    with L hmBase hnBase hL
  intro γ S a v ha hv T μ H i j hne
  obtain ⟨w,_,hwm,hwn⟩ := shifted_typeII_nonzero_factors T μ _ _ hne
  obtain ⟨hmi,hα⟩ := (typeIIRestrict_ne_zero_iff _ _ _).mp hwm
  obtain ⟨hnj,hβ⟩ := (typeIIRestrict_ne_zero_iff _ _ _).mp hwn
  have hmrange := ambient_rough_interval_typeII_support γ L S a v hα
  have hnmem := (ambient_rough_typeII_beta_properties (Real.exp (a*L)) (Real.exp (v*L)) w.2).2 hβ
  have hnrange := (mem_primeBand_iff (Real.exp_pos _).le (Real.exp_pos _).le w.2).mp hnmem.1
  have hmlo : Real.exp ((1-vMax)*L) ≤ (w.1 : ℝ) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL)).trans hmrange.2.2.1
  have hmhi : (w.1 : ℝ) ≤ 33*Real.exp ((1-aMin)*L) :=
    hmrange.2.2.2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL)) (by norm_num))
  have hnlo : Real.exp (aMin*L) ≤ (w.2 : ℝ) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hL)).trans hnrange.2.1.le
  have hnhi : (w.2 : ℝ) ≤ 1*Real.exp (vMax*L) := by
    simpa only [one_mul] using hnrange.2.2.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv hL))
  have hmb := original_dyadic_member_bounds H i w.1 hmi
  have hnb := original_dyadic_member_bounds H j w.2 hnj
  obtain ⟨hmlo',hmhi'⟩ := hmBase _ _ hmlo hmhi hmb.1 hmb.2
  obtain ⟨hnlo',hnhi'⟩ := hnBase _ _ hnlo hnhi hnb.1 hnb.2
  refine ⟨?_,hmhi',?_,hnhi'⟩
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) hL)).trans hmlo'
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) hL)).trans hnlo'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_active_dyadic_bounds :
    ∀ᶠ L : ℝ in atTop, ∀ (κ S : ℝ), 0 ≤ κ → κ ≤ 1/50 →
      ∀ (proxy : Bool) (T : Finset ℕ) (μ : ℕ → ℝ) (H i j : ℕ),
      shiftedTypeIIBilinear T μ
        (typeIIRestrict (dyadicNatBucket (Icc 1 H) i) (ambientPrimeTypeIIAlpha κ L S))
        (typeIIRestrict (dyadicNatBucket (Icc 1 H) j)
          (if proxy then ambientProxyTypeIIBeta κ L S else ambientPrimeTypeIIBeta κ L)) ≠ 0 →
      Real.exp ((1/5 : ℝ)*L) ≤ originalDyadicBase i ∧ originalDyadicBase i ≤ Real.exp L ∧
      Real.exp ((1/5 : ℝ)*L) ≤ originalDyadicBase j ∧ originalDyadicBase j ≤ Real.exp L := by
  filter_upwards [eventually_exponential_dyadic_base_bounds (a := (2/5 : ℝ)) (b := (3/5 : ℝ))
    (C := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num),eventually_ge_atTop (0 : ℝ)]
    with L hBase hL
  intro κ S hκ hκmax proxy T μ H i j hne
  obtain ⟨w,_,hwm,hwn⟩ := shifted_typeII_nonzero_factors T μ _ _ hne
  obtain ⟨hmi,hα⟩ := (typeIIRestrict_ne_zero_iff _ _ _).mp hwm
  obtain ⟨hnj,hβ⟩ := (typeIIRestrict_ne_zero_iff _ _ _).mp hwn
  have hmrange := (ambient_balanced_typeII_support κ L S).1 hα
  have hnrange : w.2 ∈ ambientBalancedTypeIIRange κ L := by
    cases proxy with
    | false => exact (ambient_balanced_typeII_support κ L S).2.1 hβ
    | true => exact (ambient_balanced_typeII_support κ L S).2.2 hβ
  have hrange (n : ℕ) (hn : n ∈ ambientBalancedTypeIIRange κ L) :
      Real.exp ((2/5 : ℝ)*L) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1*Real.exp ((3/5 : ℝ)*L) := by
    obtain ⟨hlo,hhi⟩ := (mem_ambientBalancedTypeIIRange κ L n).mp hn
    constructor
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL)).trans hlo
    · simpa only [one_mul] using hhi.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL))
  have hmr := hrange w.1 hmrange
  have hnr := hrange w.2 hnrange
  have hmb := original_dyadic_member_bounds H i w.1 hmi
  have hnb := original_dyadic_member_bounds H j w.2 hnj
  have hm := hBase _ _ hmr.1 hmr.2 hmb.1 hmb.2
  have hn := hBase _ _ hnr.1 hnr.2 hnb.1 hnb.2
  norm_num at hm hn
  exact ⟨hm.1,hm.2,hn.1,hn.2⟩
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_active_dyadic_product_bounds {L : ℝ} (hL : 0 ≤ L)
    (μ α β : ℕ → ℝ) (H i j : ℕ)
    (hne : shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ
      (typeIIRestrict (dyadicNatBucket (Icc 1 H) i) α)
      (typeIIRestrict (dyadicNatBucket (Icc 1 H) j) β) ≠ 0) :
    Real.exp L / 4 ≤ originalDyadicBase i * originalDyadicBase j ∧
      originalDyadicBase i * originalDyadicBase j ≤ 33*Real.exp L := by
  obtain ⟨w, hw, hα, hβ⟩ := shifted_typeII_nonzero_factors _ μ _ _ hne
  have hmi := ((typeIIRestrict_ne_zero_iff _ _ _).mp hα).1
  have hnj := ((typeIIRestrict_ne_zero_iff _ _ _).mp hβ).1
  have hm := original_dyadic_member_bounds H i w.1 hmi
  have hn := original_dyadic_member_bounds H j w.2 hnj
  have hi := (originalDyadicBase_pos i).le
  have hj := (originalDyadicBase_pos j).le
  have hd := shifted_factor_pair_properties _ hw
  have hp := shifted_wide_window_factor_bound hL hd.2.2.1
  rw [← hd.2.2.2, Nat.cast_mul] at hp
  have hlo := mul_le_mul hm.1 hn.1 hj (Nat.cast_nonneg w.1)
  have hhi := mul_le_mul hm.2 hn.2 (Nat.cast_nonneg w.2) (by positivity : 0 ≤ 2*originalDyadicBase i)
  constructor <;> nlinarith [hp.1,hp.2]
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_original_real_bilinear_bound_of_saturated_harmonic {c b : ℝ}
    (hc : 0<c) (hb : 0<b) {r : ℕ} (hr : 6≤r) :
    ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∀ D : ℝ,
      ∃ Bwin T : ℝ, 1≤Bwin ∧ 0<T ∧ ∃ Kmin : ℝ, 0<Kmin ∧
      ∀ K : ℝ, Kmin≤K → ∃ Q F : ℝ, 0<Q ∧ 0<F ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (U V : ℝ) (M N : Finset ℕ) (α β : ℕ → ℝ),
      exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      2*U*V ≤ 66*exp L →
      (∀ m ∈ M, (m:ℝ) ∈ Set.Icc U (2*U)) →
      (∀ n ∈ N, (n:ℝ) ∈ Set.Icc V (2*V)) →
      (∀ m, m ∉ M → α m = 0) → (∀ n, n ∉ N → β n = 0) →
      (∀ m, |α m| ≤ 1) → (∀ n, |β n| ≤ 1) →
      (∀ m, α m ≠ 0 → ∀ p ∈ m.primeFactors, exp (sqrt L) < (p:ℝ)) →
      (∀ ν : ℝ, ‖ν‖ ≤ L^T →
        ∀ take : Fin ((candidateQIndices c L).card*r) → Bool,
        (∀ i, candidateAllocationActive c L r jStar i = false → take i = false) →
        ∀ ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ,
        (∀ i, ‖ξ i‖ ≤ L) →
        ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K:ℤ)) (typeIIAdmissibleDeterminantBound L K),
        k ≠ 0 → ∀ j ∈ range (typeIISmoothDyadicCount L),
        ∀ χ : DirichletCharacter ℂ (2*k.natAbs), ∀ ζ : EuclideanSpace ℝ (Fin 3), ‖ζ‖ ≤ L^F →
        ‖candidateB0HarmonicCorrelation c L (1/2) r jStar
          (candidateSmallPSet c L (exp (4*L))) take
          (candidateAllocationFourierTwist c L r jStar take ξ) ν
          (typeIISmoothDyadicScale U V (U*L^(-K)) j) k M (fun m => (α m : ℂ)) χ ζ‖ ≤ L^(-Q)) →
      |shiftedTypeIIBilinear (arithmeticProductWindow 1 (exp L))
        (candidateCoefficient c L (1/2) r jStar) α β| ≤ exp L*L^(-D) := by
  obtain ⟨J, hJ⟩ := exists_candidate_original_finite_mixed_mellin_reduction hc (half_pos hb)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
    66 (by norm_num) hr
  refine ⟨J, ?_⟩
  intro jStar hj D
  obtain ⟨Bwin, hBwin, T, hT, hred⟩ := hJ jStar hj 0 (D+1)
  obtain ⟨Kmin, hKmin, hpoint⟩ := exists_candidate_finite_mixed_bound_of_saturated_harmonic_range
    (A := 0) (D := D+1) (Bwin := Bwin) 66 (by norm_num) hc hb (by linarith) hr
  refine ⟨Bwin, T, hBwin, hT, Kmin, hKmin, ?_⟩
  intro K hK
  have hK0 : 0 ≤ K := hKmin.le.trans hK
  obtain ⟨Q, F, hQ, hF, hpoint⟩ := hpoint K hK
  refine ⟨Q, F, hQ, hF, ?_⟩
  filter_upwards [hred,hpoint,eventually_original_mellin_scale_geometry_range hb hK0
      (by norm_num : (0 : ℝ) < 66),eventually_fixed_candidateQ_prefix hc jStar,
    eventually_ge_atTop (2 : ℝ)] with L hred hpoint hgeo hprefix hL
  intro U V M N α β hUlo hUhi hVlo hVhi hcoarse hM hN hαsupp hβsupp hα hβ hrough hcorr
  have hL0 : 0 < L := by linarith
  have hjQ := hprefix (mem_Icc.mpr ⟨Nat.zero_le jStar,le_rfl⟩)
  have hE := hgeo U V hUlo hVlo hcoarse
  let G : ℕ → ℕ → ℂ := fun u m => (α m : ℂ)*(β ((2*u+1)/m) : ℂ)
  have hG : ∀ u, ∀ m ∈ (2*u+1).divisors, ‖G u m‖ ≤ L^(0 : ℝ) := by
    intro u m hm
    dsimp only [G]
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,rpow_zero]
    exact (mul_le_mul (hα m) (hβ ((2*u+1)/m)) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hGrough : ∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors,
      ¬(∀ p ∈ m.primeFactors, exp (sqrt L) ≤ (p : ℝ)) → G u m = 0 := by
    intro u hu m hm hnot
    have hz : α m = 0 := by
      by_contra hn
      exact hnot (fun p hp => (hrough m hn p hp).le)
    simp only [G,hz,Complex.ofReal_zero,zero_mul]
  have hS : ∀ u ∈ Icc 1 ⌊66*exp L⌋₊, 0 < u ∧ (u : ℝ) ≤ 66*exp L := by
    intro u hu
    exact ⟨(mem_Icc.mp hu).1,(Nat.cast_le.mpr (mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))⟩
  have hSW : arithmeticProductWindow 1 (exp L) ⊆ Icc 1 ⌊66*exp L⌋₊ := by
    intro u hu
    have hw := (mem_arithmeticProductWindow_iff one_ne_zero (exp L)).mp hu
    simp only [one_mul] at hw
    have hu0 : 0 < u := by exact_mod_cast ((exp_pos L).trans hw.1)
    exact mem_Icc.mpr ⟨hu0,Nat.le_floor (by nlinarith [hw.2,exp_pos L])⟩
  have herr := (hred (U*L^(-K)) (Icc 1 ⌊66*exp L⌋₊) G hS hSW hE.1 hE.2 hG hGrough).2
  have hi := hpoint jStar hjQ U V (L^T) M N (fun m => (α m : ℂ)) (fun n => (β n : ℂ))
    hUlo hUhi hVlo hVhi hcoarse hM hN
    (by intro m hm; simp only [hαsupp m hm,Complex.ofReal_zero])
    (by intro n hn; simp only [hβsupp n hn,Complex.ofReal_zero])
    (by intro m hm; simpa only [Complex.norm_real,Real.norm_eq_abs,rpow_zero] using hα m)
    (by intro n hn; simpa only [Complex.norm_real,Real.norm_eq_abs,rpow_zero] using hβ n)
    (by intro m hm hn; exact hrough m (by simpa only [ne_eq,Complex.ofReal_eq_zero] using hn)) hcorr
  rw [← shifted_typeII_bilinear_complex_divisor_sum] at herr
  let z : ℂ := (shiftedTypeIIBilinear (arithmeticProductWindow 1 (exp L))
    (candidateCoefficient c L (1/2) r jStar) α β : ℂ)
  let w : ℂ := ∫ ν in {ν : ℝ | ‖ν‖ ≤ L^T},
    candidateFiniteMixedMellinIntegrand c L (1/2) r jStar (U*L^(-K)) Bwin 66
      (Icc 1 ⌊66*exp L⌋₊) G ν
  have hbnd : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z-w) w
  have hfinal := hbnd.trans (add_le_add herr hi)
  have hid : exp L*L^(-(D+1))+exp L*L^(-(D+1)) ≤ exp L*L^(-D) := by
    calc
      _ = (2/L)*(exp L*L^(-D)) := by
        rw [show -(D+1) = -D+(-1) by ring,rpow_add hL0,rpow_neg_one]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hL0).mpr hL)
  simpa only [z,Complex.norm_real,Real.norm_eq_abs] using hfinal.trans hid
end Bounty
end
section
open Filter
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_plan_memory_product
    {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (V : Fin N → ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) :
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    (∏ j ∈ range (n + 1), physicalMemoryLabeledScalar (fun g : {g // g ∉ groupsᶜ} => V g.val)
      patterns (fun i g => C i g.val) (fun _ => 0)
      (physicalFixedEdgeBigCoefficient (fun g => g ∈ groupsᶜ) patterns C
        (ζ ((n + 1) - 1 - j)) (physicalLocalFourierCoefficient C k K θ ((n + 1) - 1 - j))
        (finitePathLabels old.2 j) (finitePathMarks old.1 old.2 j)
        (finitePathMarks old.1 old.2 (j + 1)))
      (physicalRestrictedEdge (fun g => g ∉ groupsᶜ) patterns C (finitePathLabels old.2 j))
      (fun g => finitePathMarks old.1 old.2 j g.val)
      (fun g => finitePathMarks old.1 old.2 (j + 1) g.val)) =
    physicalSelectedMemoryProduct
      (fun j (g : {g // g ∉ groupsᶜ}) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
      (fun g : {g // g ∉ groupsᶜ} => V g.val) (fun _ => 0)
      (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ p) db := by
  dsimp only
  rw [← Fin.prod_univ_eq_prod_range, physicalSelectedMemoryProduct]
  apply prod_congr rfl
  intro j _
  have hs := physical_root_path_mark_coordinate groups patterns C hC p db j.castSucc
  have ht := physical_root_path_mark_coordinate groups patterns C hC p db j.succ
  dsimp only [Fin.val_castSucc, Fin.val_succ] at hs ht
  rw [hs, ht, physical_root_path_edge_coordinate]
  simp only [physical_phase_zero_frequency, mul_one, Nat.add_sub_cancel]
  have h := physical_selected_split_memory_labeled (fun g => g ∈ groupsᶜ) patterns C
      (physicalRootSmallPlanPattern groups patterns C hC p)
      (physicalRootSmallPlanSmallData groups patterns C hC p) db V (ζ (n - j.val))
      (physicalLocalFourierCoefficient C k K θ (n - j.val)) j
  simp only [physicalRootPlanBigCoefficient, ← Nat.card_eq_fintype_card] at h ⊢
  convert h using 1
  · exact physical_memory_labeled_scalar_instances _ _ _ _ _ _ _ _ _ _ _ _
  · congr 1
    split_ifs
    · congr 2
      exact physical_aux_mass_instances _ _ _ _ _
    · rfl
end Bounty
end
section
open scoped Classical
namespace Bounty
section Coordinates
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (db : PhysicalRootSmallPlanBigData groups patterns C hC p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_path_small_marks (j : Fin (n + 2)) :
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    (fun g : ↥groupsᶜ => finitePathMarks old.1 old.2 j.val g.val) =
      (physicalRootSmallPlanSmallData groups patterns C hC p).2.1 j := by
  dsimp only
  rw [physical_root_path_mark_coordinate]
  exact congrArg (fun d => d.1.2.1 j)
    ((physicalGroupSelectedSplit (fun g => g ∈ groupsᶜ)
      (fun j => C (physicalRootSmallPlanPattern groups patterns C hC p j).val)).apply_symm_apply
      (physicalRootSmallPlanSmallData groups patterns C hC p, db))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_path_small_edge (j : Fin (n + 1)) :
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    let ds := physicalRootSmallPlanSmallData groups patterns C hC p
    physicalRestrictedEdge (fun g => g ∈ groupsᶜ) patterns C (old.2 j).1 =
      (ds.2.2.1 j, ds.2.2.2 j, ⟨physicalRootSmallPlanPattern groups patterns C hC p j, ds.1 j⟩) := by
  dsimp only
  have he := physical_root_path_edge_coordinate groups patterns C hC p db j
  simp only [finitePathLabels, dif_pos j.isLt] at he
  rw [he]
  let ds := physicalRootSmallPlanSmallData groups patterns C hC p
  let d := (physicalGroupSelectedSplit (fun g => g ∈ groupsᶜ)
    (fun j => C (physicalRootSmallPlanPattern groups patterns C hC p j).val)).symm (ds, db)
  have hs := congrArg Prod.fst
    ((physicalGroupSelectedSplit (fun g => g ∈ groupsᶜ)
      (fun j => C (physicalRootSmallPlanPattern groups patterns C hC p j).val)).apply_symm_apply (ds, db))
  have hσ : (fun g : ↥groupsᶜ => d.2.2.1 j g.val) = ds.2.2.1 j :=
    congrArg (fun d => d.2.2.1 j) hs
  have hτ : (fun g : ↥groupsᶜ => d.2.2.2 j g.val) = ds.2.2.2 j :=
    congrArg (fun d => d.2.2.2 j) hs
  have ha : (fun g : ↥groupsᶜ => d.1 j g.val) = ds.1 j := congrArg (fun d => d.1 j) hs
  change (((fun g : ↥groupsᶜ => d.2.2.1 j g.val), (fun g : ↥groupsᶜ => d.2.2.2 j g.val),
    ⟨physicalRootSmallPlanPattern groups patterns C hC p j, (fun g : ↥groupsᶜ => d.1 j g.val)⟩) :
    PhysicalEdgeLabels (fun g : ↥groupsᶜ => P g.val) J ell patterns (fun i g => C i g.val)) = _
  rw [hσ, hτ, ha]
end Coordinates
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
open scoped Classical
namespace Bounty
section Key
variable {I H V : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : I → ℤ)
  (f : H → I)
variable
  (ω : ∀ i, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C i g)) → PhysicalAuxLabels P (C i) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (W : Fin N → ℝ)
  (retention : V → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_key_signed_weight
    (steps : List (Option (V ⊕ H))) (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C (f i) g)) B
      (fun i _ => PhysicalAuxLabels P (C (f i)))
      (fun i => physicalFullEdgeDelta (C (f i)) (k (f i))) (fun i => physicalFullEdgeD (C (f i))) steps x) :
    physicalFullSignedWeight C k ω β retention ρ W (steps.map (Option.map (Sum.map id f))) x
      (physicalFullKeyPathEquiv C k f steps x p) =
    physicalFullSignedWeight (fun i => C (f i)) (fun i => k (f i))
      (fun i => ω (f i)) β retention ρ W steps x p := by
  have hw := full_permutation_key_path_weight (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i _ => PhysicalAuxLabels P (C i))
      (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) f
    ω (fun g p => β g p / W g) retention ρ W steps x p
  have hh := physical_full_key_history_path C k f ω β ρ W steps x p
  exact congrArg₂ (fun (w : ℝ) (h : ℂ) => (w : ℂ) * h) hw hh
end Key
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_original_filtered_prime_integral_precision_with_residual_multiplier_log_radius
    (hZ : PrimitiveZeroFreeHalfPlane) {c q cLog d A aLong : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (T : ℕ) (Tmod Sshift Cmod Sfreq : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ ρ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) → (∀ n, ‖ρ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p)*harmonicMellinWeight u p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*χQ (n : ZMod qQ)*harmonicMellinWeight u n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
              χM (n : ZMod qM)*typeIIPhase ν n*harmonicMellinWeight u n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n) n*
              harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hres⟩ := exists_candidate_selected_residual_power_bound hc hq0 hq1 T
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  refine ⟨C,hC,?_⟩
  intro B
  let X := max 0 ((A+2*(C+B)+23)/2)
  have hAs0 : 0 ≤ X := le_max_left _ _
  have hX : (A+2*(C+B)+23)/2 ≤ X := le_max_right _ _
  have hAs : A+2*(C+B)+21 ≤ 2*X := by linarith
  have hH : A+2*(C+B)+23 ≤ 2*X := by linarith
  obtain ⟨B0,hB0,hmain⟩ := exists_ambient_prime_four_factor_integral_decay_log_radius
    (a := (1/10 : ℝ)) (beta := (1/5 : ℝ)) (Et := C+B) hZ
    (by norm_num) (by norm_num) (by norm_num) hcLog hd hBcoeff hAs0 haLong
    hAs hH Tmod Sshift Cmod Sfreq
  let Bsave := (A+B0+2*(C+B)+7)/2
  have hsave : A+B0+2*(C+B)+7 ≤ 2*Bsave := by dsimp [Bsave]; linarith
  refine ⟨max 0 (max (max B0 Sfreq) Cmod+Bsave+5), le_max_left _ _, ?_⟩
  intro S hS0
  have hS : 0 ≤ S := (le_max_left _ _).trans hS0
  have hprecision : max (max B0 Sfreq) Cmod+Bsave+5 ≤ S := (le_max_right _ _).trans hS0
  filter_upwards [hmain Bsave hsave S hS hprecision,hres,hsmall,eventually_gt_atTop (0 : ℝ)]
    with L hdecay hresL hsmallL hL
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ρ ht hb hκ hρ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog
  obtain ⟨hsprime,hPlo,hPhi,hcoeff⟩ := hsmallL g hg s P hs hne hsp
  have hT := hresL B r jStar hr hj take hkeep ξ tmarks umarks big b κ
    (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n) ht hb hκ
    (fun n => by
      rw [norm_mul]
      exact (mul_le_mul (character_typeIIPhase_norm_le χT τT n) (hρ n)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hbound := hdecay s hsprime
    (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
      (χP (p.val : ZMod qP)*typeIIPhase τP p.val))
    Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp
    (hcoeff (fun n => χP (n : ZMod qP)*typeIIPhase τP n)
      (fun n _ => character_typeIIPhase_norm_le χP τP n))
    lo hi F (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
      tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n))
    UM UT (L^(C+B)) hUM hUT (Real.rpow_nonneg hL.le _) le_rfl
    (fun n _ => hT n) hMband hFband
    κM ν qM χM hκM hκmax hqM hν UQ Alo Blo σ qQ χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog
  have hQeq (u : ℝ) :
      (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase σ n*χQ (n : ZMod qQ)*harmonicMellinWeight u n) =
      ∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        harmonicMellinWeight (u+σ) n*χQ (n : ZMod qQ) := by
    apply sum_congr rfl
    intro n _
    rw [mul_right_comm,typeIIPhase_harmonic_mellin_shift]
  have hMeq (u : ℝ) :
      (∑ n ∈ Ioc lo hi, (ambientPrimeTypeIIAlpha κM L S n : ℂ)*
        χM (n : ZMod qM)*typeIIPhase ν n*harmonicMellinWeight u n) =
      ∑ n ∈ Ioc lo hi, ambientPrimeMellinCoefficient κM L S ν χM n*harmonicMellinWeight u n := by
    apply sum_congr rfl
    intro n hn
    rw [ambient_prime_original_phase_coefficient κM L S ν χM
      ((Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1)]
  have hPeq (u : ℝ) := prime_reciprocal_polynomial_eq_harmonic_sum s
    (fun n : ℕ => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
      (χP (n : ZMod qP)*typeIIPhase τP n)) u
  simpa only [typeIIRestrict_nonzero_phase_mellin_sum,hPeq,hQeq,hMeq] using hbound
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_original_filtered_rough_integral_precision_with_residual_multiplier_log_radius
    (hZ : PrimitiveZeroFreeHalfPlane) {c q cLog d A aLong γrough vMax : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1)
    (T : ℕ) (Tmod Sshift Cmod Sfreq : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ ρ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) → (∀ n, ‖ρ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p)*harmonicMellinWeight u p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*χQ (n : ZMod qQ)*harmonicMellinWeight u n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
              χM (n : ZMod qM)*typeIIPhase ν n*harmonicMellinWeight u n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n) n*
              harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hres⟩ := exists_candidate_selected_residual_power_bound hc hq0 hq1 T
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  refine ⟨C,hC,?_⟩
  intro B
  let X := max 0 ((A+2*(C+B)+23)/2)
  have hAs0 : 0 ≤ X := le_max_left _ _
  have hX : (A+2*(C+B)+23)/2 ≤ X := le_max_right _ _
  have hAs : A+2*(C+B)+21 ≤ 2*X := by linarith
  have hH : A+2*(C+B)+23 ≤ 2*X := by linarith
  obtain ⟨B0,hB0,hmain⟩ := exists_ambient_rough_four_factor_integral_decay_log_radius
    (a := (1/10 : ℝ)) (beta := (1/5 : ℝ)) (Et := C+B) hZ
    (by norm_num) (by norm_num) (by norm_num) hcLog hd hBcoeff hAs0 haLong hγ hv
    hAs hH Tmod Sshift Cmod Sfreq
  let Bsave := (A+B0+2*(C+B)+7)/2
  have hsave : A+B0+2*(C+B)+7 ≤ 2*Bsave := by dsimp [Bsave]; linarith
  refine ⟨max 0 (max (max B0 Sfreq) Cmod+Bsave+5), le_max_left _ _, ?_⟩
  intro S hS0
  have hS : 0 ≤ S := (le_max_left _ _).trans hS0
  have hprecision : max (max B0 Sfreq) Cmod+Bsave+5 ≤ S := (le_max_right _ _).trans hS0
  filter_upwards [hmain Bsave hsave S hS hprecision,hres,hsmall,eventually_gt_atTop (0 : ℝ)]
    with L hdecay hresL hsmallL hL
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ρ ht hb hκ hρ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog
  obtain ⟨hsprime,hPlo,hPhi,hcoeff⟩ := hsmallL g hg s P hs hne hsp
  have hT := hresL B r jStar hr hj take hkeep ξ tmarks umarks big b κ
    (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n) ht hb hκ
    (fun n => by
      rw [norm_mul]
      exact (mul_le_mul (character_typeIIPhase_norm_le χT τT n) (hρ n)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hbound := hdecay s hsprime
    (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
      (χP (p.val : ZMod qP)*typeIIPhase τP p.val))
    Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp
    (hcoeff (fun n => χP (n : ZMod qP)*typeIIPhase τP n)
      (fun n _ => character_typeIIPhase_norm_le χP τP n))
    lo hi F (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
      tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n))
    UM UT (L^(C+B)) hUM hUT (Real.rpow_nonneg hL.le _) le_rfl
    (fun n _ => hT n) hMband hFband
    aM v ν qM χM hvM hqM hν UQ Alo Blo σ qQ χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog
  have hQeq (u : ℝ) :
      (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase σ n*χQ (n : ZMod qQ)*harmonicMellinWeight u n) =
      ∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        harmonicMellinWeight (u+σ) n*χQ (n : ZMod qQ) := by
    apply sum_congr rfl
    intro n _
    rw [mul_right_comm,typeIIPhase_harmonic_mellin_shift]
  have hMeq (u : ℝ) :
      (∑ n ∈ Ioc lo hi, (ambientRoughIntervalTypeIIAlpha γrough L S aM v n : ℂ)*
        χM (n : ZMod qM)*typeIIPhase ν n*harmonicMellinWeight u n) =
      ∑ n ∈ Ioc lo hi, ambientRoughMellinCoefficient γrough L S aM v ν χM n*harmonicMellinWeight u n := by
    apply sum_congr rfl
    intro n hn
    rw [ambient_rough_original_phase_coefficient γrough L S aM v ν χM
      ((Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1)]
  have hPeq (u : ℝ) := prime_reciprocal_polynomial_eq_harmonic_sum s
    (fun n : ℕ => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
      (χP (n : ZMod qP)*typeIIPhase τP n)) u
  simpa only [typeIIRestrict_nonzero_phase_mellin_sum,hPeq,hQeq,hMeq] using hbound
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ v vmin : ℝ)
  (V η : Fin N → ℝ) (β : ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
end Physical
end Bounty
end
section
open Finset Classical MeasureTheory
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
  (initial : (g : Fin N) → Finset ↥(P g))
  (code : BirthForestCode (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (θ : (Fin (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : ((g : Fin N) × ↥(P g)) → ℤ)
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
variable [Fintype (PhysicalSelectedData P ell C)]
end Physical
end Bounty
end
section
open scoped Classical
namespace Bounty
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlanMultiplier (j : Fin (n + 1)) : ℤ :=
  k (n - j.val) (physicalRootSmallPlanPattern groups patterns C hC p j).val *
    (physicalSharedProduct (physicalSharedPrefix
      (physicalPermuteLabels ((physicalRootSmallPlanSmallData groups patterns C hC p).2.2.1 j)
        ((physicalRootSmallPlanSmallData groups patterns C hC p).2.1 j.castSucc))) : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_small_plan_path_pattern
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) (j : Fin (n + 1)) :
    ((physicalRootSmallPlanPath groups patterns C hC p db).2 j).1.2.2.1 =
      physicalRootSmallPlanPattern groups patterns C hC p j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_plan_offset_step
    (e : {g // g ∉ groupsᶜ} ≃ Fin M)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) (j : Fin (n + 1)) :
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    let dn := physicalRootNumberedBigData groups e patterns C hC p db
    physicalPathSelectedOffset C k old.1 old.2 j.succ =
      physicalPathSelectedOffset C k old.1 old.2 j.castSucc +
      physicalRootPlanMultiplier groups patterns C hC k p j *
        (physicalD (fun g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
          (physicalPermuteLabels (dn.2.2.1 j) (dn.2.1 j.castSucc)) (dn.1 j) : ℤ) := by
  dsimp only
  have ho := physical_path_selected_offset_step C k
    (physicalRootSmallPlanPath groups patterns C hC p db).1
    (physicalRootSmallPlanPath groups patterns C hC p db).2 j
  rw [physical_root_small_plan_selected_coordinates] at ho
  dsimp only [physicalPathSelectedMultiplier] at ho
  rw [physical_root_small_plan_path_pattern] at ho
  have hsplit := physical_selected_group_inverse_D (fun g => g ∈ groupsᶜ)
    (fun j => C (physicalRootSmallPlanPattern groups patterns C hC p j).val)
    (physicalRootSmallPlanSmallData groups patterns C hC p) db j
  dsimp only at hsplit
  rw [hsplit] at ho
  have hempty := physical_D_empty_cut
    (fun g : ↥groupsᶜ => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
    (fun g => hC (physicalRootSmallPlanPattern groups patterns C hC p j) g)
    ((physicalRootSmallPlanSmallData groups patterns C hC p).1 j)
    (physicalPermuteLabels ((physicalRootSmallPlanSmallData groups patterns C hC p).2.2.1 j)
      ((physicalRootSmallPlanSmallData groups patterns C hC p).2.1 j.castSucc))
  have hfin : @Subtype.fintype (Fin N) (fun g => g ∈ groupsᶜ)
      (fun g => Classical.propDecidable (g ∈ groupsᶜ)) (Fin.fintype N) =
      Finset.Subtype.fintype groupsᶜ := Subsingleton.elim _ _
  rw [hfin, hempty] at ho
  have hd := physical_selected_group_reindexed_D e
    (fun g : {g // g ∉ groupsᶜ} => P g.val)
    (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val) db j
  dsimp only at hd
  dsimp only [physicalRootNumberedBigData]
  rw [hd]
  have hbig : @Subtype.fintype (Fin N) (fun g => g ∉ groupsᶜ)
      (fun g => @instDecidableNot (g ∈ groupsᶜ) (Classical.propDecidable (g ∈ groupsᶜ)))
      (Fin.fintype N) =
      @Subtype.fintype (Fin N) (fun g => g ∉ groupsᶜ)
        (fun g => @instDecidableNot (g ∈ groupsᶜ) (Finset.decidableMem g groupsᶜ))
        (Fin.fintype N) := Subsingleton.elim _ _
  rw [hbig] at ho
  simpa only [physicalRootPlanMultiplier, Nat.cast_mul, mul_assoc] using ho
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_plan_multiplier_not_dvd
    (e : {g // g ∉ groupsᶜ} ≃ Fin M)
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (j : Fin (n + 1)) (g : Fin M) (a : ↥(P (e.symm g).val)) :
    ¬ (a.val : ℤ) ∣ physicalRootPlanMultiplier groups patterns C hC k p j := by
  have hd : ∀ s : ↥groupsᶜ, ∀ g : Fin M, Disjoint (P s.val) (P (e.symm g).val) := by
    intro s g
    apply hdis
    intro he
    apply (e.symm g).property
    simpa only [← he] using s.property
  apply physical_big_prime_not_dvd_effective_multiplier
    (fun s => hP s.val) (fun g => hP (e.symm g).val) hd
    (physicalSharedPrefix
      (physicalPermuteLabels ((physicalRootSmallPlanSmallData groups patterns C hC p).2.2.1 j)
        ((physicalRootSmallPlanSmallData groups patterns C hC p).2.1 j.castSucc)))
  exact hk (n - j.val) (by omega) _ (physicalRootSmallPlanPattern groups patterns C hC p j).property
    (e.symm g).val a.val a.property
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_dyadic_coefficient_properties {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S a v : ℝ) (H i j n : ℕ),
      |typeIIRestrict (dyadicNatBucket (Icc 1 H) i) (ambientRoughIntervalTypeIIAlpha γ L S a v) n| ≤ 1 ∧
      |typeIIRestrict (dyadicNatBucket (Icc 1 H) j)
        (ambientRoughTypeIIBeta (Real.exp (a*L)) (Real.exp (v*L))) n| ≤ 1 ∧
      (typeIIRestrict (dyadicNatBucket (Icc 1 H) i) (ambientRoughIntervalTypeIIAlpha γ L S a v) n ≠ 0 →
        ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)) := by
  filter_upwards [eventually_rough_typeII_restriction_properties hγ] with L hprop
  intro S a v H i j n
  have ha (m : ℕ) := hprop S (ambientRoughCofactorRange L a v) m
  refine ⟨typeIIRestrict_abs_le zero_le_one (fun m _ => (ha m).1) n,
    typeIIRestrict_abs_le zero_le_one
      (fun m _ => (ambient_rough_typeII_beta_properties (Real.exp (a*L)) (Real.exp (v*L)) m).1) n, ?_⟩
  intro hn
  exact ((ha n).2 ((typeIIRestrict_ne_zero_iff _ _ _).mp hn).2).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_dyadic_coefficient_properties (S : ℝ) (hS : 0 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 → ∀ (proxy : Bool) (H i j n : ℕ),
      |typeIIRestrict (dyadicNatBucket (Icc 1 H) i) (ambientPrimeTypeIIAlpha κ L S) n| ≤ 1 ∧
      |typeIIRestrict (dyadicNatBucket (Icc 1 H) j)
        (if proxy then ambientProxyTypeIIBeta κ L S else ambientPrimeTypeIIBeta κ L) n| ≤ 1 ∧
      (typeIIRestrict (dyadicNatBucket (Icc 1 H) i) (ambientPrimeTypeIIAlpha κ L S) n ≠ 0 →
        ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)) := by
  filter_upwards [eventually_balanced_typeII_coefficient_properties S hS] with L hprop
  intro κ hκ hκmax proxy H i j n
  have ha := hprop κ hκ hκmax
  refine ⟨typeIIRestrict_abs_le zero_le_one (fun m _ => (ha m).1) n, ?_, ?_⟩
  · apply typeIIRestrict_abs_le zero_le_one
    intro m hm
    cases proxy with
    | false => exact (ha m).2.1
    | true => exact (ha m).2.2.1
  · intro hn
    exact ((ha n).2.2.2 ((typeIIRestrict_ne_zero_iff _ _ _).mp hn).2).2
end Bounty
end
section
open Finset Classical
namespace Bounty
section Trace
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
  [Fintype (PhysicalSelectedData P ell C)]
end Trace
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Integrand
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (k : ℕ → I → ℤ)
  (r : PhysicalGroupResidues P groupsᶜ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPlanSmallWeight
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) : ℂ :=
  let old := physicalRootSmallPlanPath groups patterns C hC p db
  physicalBareWalkScalar (fun g : ↥groupsᶜ => V g.val) patterns
    (fun i g => C i g.val) (fun _ _ => 0) (fun _ _ _ _ _ => 1)
    (fun j => physicalRestrictedEdge (fun g => g ∈ groupsᶜ) patterns C (finitePathLabels old.2 j))
    (fun j g => finitePathMarks old.1 old.2 j g.val) (n + 1) *
    (physicalGroupFiniteVertexWeight groupsᶜ C q k old.1 old.2 r : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_plan_integrand_selected
    (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (β : PhysicalPrime P → ℝ) (B : ℕ) (θ : ℝ)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) :
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ old.1 old.2 =
      (physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell : ℂ) *
      physicalRootPlanSmallWeight groups patterns C hC V q k r p db *
      physicalSelectedMemoryProduct
        (fun j (g : {g // g ∉ groupsᶜ}) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
        (fun g : {g // g ∉ groupsᶜ} => V g.val) (fun _ => 0)
        (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ p) db *
      (physicalGroupFiniteCappedHistory groups C q k β V B old.1 old.2 : ℂ) := by
  dsimp only
  rw [physical_root_mixed_path_integrand_factor,
    physical_root_plan_memory_product, physicalRootPlanSmallWeight]
  ring
end Integrand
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
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_filtered_prime_integral_precision_log_radius
    (hZ : PrimitiveZeroFreeHalfPlane) {c q cLog d A aLong : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      ∀ (qRat dRat : ℕ), 0 < qRat → 0 < dRat → dRat ∣ qRat →
      (qRat : ℝ) ≤ L^Rmod →
      ∀ ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ,
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*harmonicMellinWeight u p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight u n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
              rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*harmonicMellinWeight u n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*rationalResidualGcdMultiplier qRat dRat ψ n) n*
              harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_original_filtered_prime_integral_precision_with_residual_multiplier_log_radius
    (A := A) hZ hc hq0 hq1 hcLog hd haLong T (Tmod+Rmod) Sshift (Cmod+Rmod) Sfreq
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,eventually_gt_atTop (0 : ℝ)] with L hdecay hL
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ
  have hquot : 0 < qRat/dRat := Nat.div_pos (Nat.le_of_dvd hqRat0 hdvd) hdRat
  exact @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ
    (rationalResidualGcdMultiplier qRat dRat ψ) ht hb hκ
    (rational_residual_gcd_multiplier_norm_le qRat dRat ψ) g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp (qP*(qRat/dRat)) qT
    (rationalProductCharacter qRat dRat χP ψ) χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν (qM*(qRat/dRat)) ⟨mul_ne_zero (NeZero.ne qM) hquot.ne'⟩
    (rationalProductCharacter qRat dRat χM ψ) hκM hκmax
    (rational_product_modulus_power_bound hL hqM hqRat) hν UQ Alo Blo σ (qQ*(qRat/dRat)) ⟨mul_ne_zero (NeZero.ne qQ) hquot.ne'⟩
    (rationalProductCharacter qRat dRat χQ ψ) hUQ hQA hAB hBQ
    (rational_product_modulus_power_bound hL hqQ hqRat) hσ hmeanScale hresScale hlog
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_filtered_rough_integral_precision_log_radius
    (hZ : PrimitiveZeroFreeHalfPlane) {c q cLog d A aLong γrough vMax : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      ∀ (qRat dRat : ℕ), 0 < qRat → 0 < dRat → dRat ∣ qRat →
      (qRat : ℝ) ≤ L^Rmod →
      ∀ ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ,
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*harmonicMellinWeight u p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight u n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
              rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*harmonicMellinWeight u n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*rationalResidualGcdMultiplier qRat dRat ψ n) n*
              harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_original_filtered_rough_integral_precision_with_residual_multiplier_log_radius
    (A := A) hZ hc hq0 hq1 hcLog hd haLong hγ hv T (Tmod+Rmod) Sshift (Cmod+Rmod) Sfreq
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,eventually_gt_atTop (0 : ℝ)] with L hdecay hL
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ
  have hquot : 0 < qRat/dRat := Nat.div_pos (Nat.le_of_dvd hqRat0 hdvd) hdRat
  exact @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ
    (rationalResidualGcdMultiplier qRat dRat ψ) ht hb hκ
    (rational_residual_gcd_multiplier_norm_le qRat dRat ψ) g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp (qP*(qRat/dRat)) qT
    (rationalProductCharacter qRat dRat χP ψ) χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν (qM*(qRat/dRat)) ⟨mul_ne_zero (NeZero.ne qM) hquot.ne'⟩
    (rationalProductCharacter qRat dRat χM ψ) hvM
    (rational_product_modulus_power_bound hL hqM hqRat) hν UQ Alo Blo σ (qQ*(qRat/dRat)) ⟨mul_ne_zero (NeZero.ne qQ) hquot.ne'⟩
    (rationalProductCharacter qRat dRat χQ ψ) hUQ hQA hAB hBQ
    (rational_product_modulus_power_bound hL hqQ hqRat) hσ hmeanScale hresScale hlog
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ v vmin : ℝ)
  (V η : Fin N → ℝ) (β : ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
variable [Fintype (PhysicalSelectedData P ell C)]
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
  (initial : (g : Fin N) → Finset ↥(P g))
  (code : BirthForestCode (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (θ : (Fin (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : ((g : Fin N) × ↥(P g)) → ℤ)
end Physical
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ v vmin : ℝ)
  (V η : Fin N → ℝ) (β : ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
end Physical
end Bounty
end
section
open Finset Classical MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_rough_block_harmonic_reduction {c γ a v : ℝ} (hc : 0<c) (hγ : 0<γ) (ha : 0<a) (hv : v<1) {r : ℕ} (hr : 6≤r) :
    ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∀ D : ℝ,
      ∃ T : ℝ, 0<T ∧ ∃ Kmin : ℝ, 0<Kmin ∧
      ∀ K : ℝ, Kmin≤K → ∃ Q F : ℝ, 0<Q ∧ 0<F ∧
      ∀ S : ℝ, 0≤S → ∀ᶠ L : ℝ in atTop, ∀ i j : ℕ,
      let H := ⌊33*exp L⌋₊
      let M := dyadicNatBucket (Icc 1 H) i
      let N := dyadicNatBucket (Icc 1 H) j
      let α := typeIIRestrict M (ambientRoughIntervalTypeIIAlpha γ L S a v)
      let β := typeIIRestrict N (ambientRoughTypeIIBeta (exp (a*L)) (exp (v*L)))
      let U := originalDyadicBase i
      let V := originalDyadicBase j
      shiftedTypeIIBilinear (arithmeticProductWindow 1 (exp L))
        (candidateCoefficient c L (1/2) r jStar) α β ≠ 0 →
      (∀ ν : ℝ, ‖ν‖ ≤ L^T →
        ∀ take : Fin ((candidateQIndices c L).card*r) → Bool,
        (∀ i, candidateAllocationActive c L r jStar i = false → take i = false) →
        ∀ ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ,
        (∀ i, ‖ξ i‖ ≤ L) →
        ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K:ℤ)) (typeIIAdmissibleDeterminantBound L K),
        k ≠ 0 → ∀ j ∈ range (typeIISmoothDyadicCount L),
        ∀ χ : DirichletCharacter ℂ (2*k.natAbs), ∀ ζ : EuclideanSpace ℝ (Fin 3), ‖ζ‖ ≤ L^F →
        ‖candidateB0HarmonicCorrelation c L (1/2) r jStar
          (candidateSmallPSet c L (exp (4*L))) take
          (candidateAllocationFourierTwist c L r jStar take ξ) ν
          (typeIISmoothDyadicScale U V (U*L^(-K)) j) k M (fun m => (α m : ℂ)) χ ζ‖ ≤ L^(-Q)) →
      |shiftedTypeIIBilinear (arithmeticProductWindow 1 (exp L))
        (candidateCoefficient c L (1/2) r jStar) α β| ≤ exp L*L^(-D) := by
  let b := min ((1-v)/2) (a/2)
  have hb : 0<b := lt_min (by linarith) (by linarith)
  obtain ⟨J, hJ⟩ := exists_original_real_bilinear_bound_of_saturated_harmonic hc hb hr
  refine ⟨J, ?_⟩
  intro jStar hj D
  obtain ⟨Bwin, T, hBwin, hT, Kmin, hKmin, hbound⟩ := hJ jStar hj D
  refine ⟨T, hT, Kmin, hKmin, ?_⟩
  intro K hK
  obtain ⟨Q, F, hQ, hF, hbound⟩ := hbound K hK
  refine ⟨Q, F, hQ, hF, ?_⟩
  intro S hS
  filter_upwards [hbound,eventually_ambient_rough_active_dyadic_bounds ha hv,
    eventually_ambient_rough_dyadic_coefficient_properties hγ,eventually_ge_atTop (0 : ℝ)]
    with L hbound hsizes hprops hL
  intro i j
  dsimp only
  intro hne hcorr
  let H := ⌊33*exp L⌋₊
  have hsize := hsizes γ S a v le_rfl le_rfl
    (arithmeticProductWindow 1 (exp L)) (candidateCoefficient c L (1/2) r jStar) H i j hne
  have hp := (original_active_dyadic_product_bounds hL
    (candidateCoefficient c L (1/2) r jStar) (ambientRoughIntervalTypeIIAlpha γ L S a v) (ambientRoughTypeIIBeta (exp (a*L)) (exp (v*L))) H i j hne).2
  have hcoarse : 2*originalDyadicBase i*originalDyadicBase j ≤ 66*exp L := by nlinarith
  exact hbound _ _ _ _ _ _ hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2 hcoarse
    (fun m hm => original_dyadic_member_bounds H i m hm)
    (fun n hn => original_dyadic_member_bounds H j n hn)
    (fun m hm => if_neg hm) (fun n hn => if_neg hn)
    (fun n => (hprops S a v H i j n).1) (fun n => (hprops S a v H i j n).2.1)
    (fun n => (hprops S a v H i j n).2.2) hcorr
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_prime_block_harmonic_reduction {c : ℝ} (hc : 0<c) {r : ℕ} (hr : 6≤r) :
    ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∀ D : ℝ,
      ∃ T : ℝ, 0<T ∧ ∃ Kmin : ℝ, 0<Kmin ∧
      ∀ K : ℝ, Kmin≤K → ∃ Q F : ℝ, 0<Q ∧ 0<F ∧
      ∀ S : ℝ, 0≤S → ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0≤κ → κ≤1/50 → ∀ proxy : Bool, ∀ i j : ℕ,
      let H := ⌊33*exp L⌋₊
      let M := dyadicNatBucket (Icc 1 H) i
      let N := dyadicNatBucket (Icc 1 H) j
      let α := typeIIRestrict M (ambientPrimeTypeIIAlpha κ L S)
      let β := typeIIRestrict N (if proxy then ambientProxyTypeIIBeta κ L S else ambientPrimeTypeIIBeta κ L)
      let U := originalDyadicBase i
      let V := originalDyadicBase j
      shiftedTypeIIBilinear (arithmeticProductWindow 1 (exp L))
        (candidateCoefficient c L (1/2) r jStar) α β ≠ 0 →
      (∀ ν : ℝ, ‖ν‖ ≤ L^T →
        ∀ take : Fin ((candidateQIndices c L).card*r) → Bool,
        (∀ i, candidateAllocationActive c L r jStar i = false → take i = false) →
        ∀ ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ,
        (∀ i, ‖ξ i‖ ≤ L) →
        ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K:ℤ)) (typeIIAdmissibleDeterminantBound L K),
        k ≠ 0 → ∀ j ∈ range (typeIISmoothDyadicCount L),
        ∀ χ : DirichletCharacter ℂ (2*k.natAbs), ∀ ζ : EuclideanSpace ℝ (Fin 3), ‖ζ‖ ≤ L^F →
        ‖candidateB0HarmonicCorrelation c L (1/2) r jStar
          (candidateSmallPSet c L (exp (4*L))) take
          (candidateAllocationFourierTwist c L r jStar take ξ) ν
          (typeIISmoothDyadicScale U V (U*L^(-K)) j) k M (fun m => (α m : ℂ)) χ ζ‖ ≤ L^(-Q)) →
      |shiftedTypeIIBilinear (arithmeticProductWindow 1 (exp L))
        (candidateCoefficient c L (1/2) r jStar) α β| ≤ exp L*L^(-D) := by
  let b : ℝ := 1/5
  have hb : 0<b := by norm_num [b]
  obtain ⟨J, hJ⟩ := exists_original_real_bilinear_bound_of_saturated_harmonic hc hb hr
  refine ⟨J, ?_⟩
  intro jStar hj D
  obtain ⟨Bwin, T, hBwin, hT, Kmin, hKmin, hbound⟩ := hJ jStar hj D
  refine ⟨T, hT, Kmin, hKmin, ?_⟩
  intro K hK
  obtain ⟨Q, F, hQ, hF, hbound⟩ := hbound K hK
  refine ⟨Q, F, hQ, hF, ?_⟩
  intro S hS
  filter_upwards [hbound,eventually_ambient_prime_active_dyadic_bounds,
    eventually_ambient_prime_dyadic_coefficient_properties S hS,eventually_ge_atTop (0 : ℝ)]
    with L hbound hsizes hprops hL
  intro κ hκ hκmax proxy i j
  dsimp only
  intro hne hcorr
  let H := ⌊33*exp L⌋₊
  have hsize := hsizes κ S hκ hκmax proxy
    (arithmeticProductWindow 1 (exp L)) (candidateCoefficient c L (1/2) r jStar) H i j hne
  have hp := (original_active_dyadic_product_bounds hL
    (candidateCoefficient c L (1/2) r jStar) (ambientPrimeTypeIIAlpha κ L S) (if proxy then ambientProxyTypeIIBeta κ L S else ambientPrimeTypeIIBeta κ L) H i j hne).2
  have hcoarse : 2*originalDyadicBase i*originalDyadicBase j ≤ 66*exp L := by nlinarith
  exact hbound _ _ _ _ _ _ hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2 hcoarse
    (fun m hm => original_dyadic_member_bounds H i m hm)
    (fun n hn => original_dyadic_member_bounds H j n hn)
    (fun m hm => if_neg hm) (fun n hn => if_neg hn)
    (fun n => (hprops κ hκ hκmax proxy H i j n).1) (fun n => (hprops κ hκ hκmax proxy H i j n).2.1)
    (fun n => (hprops κ hκ hκmax proxy H i j n).2.2) hcorr
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_vacuum_terminal_encode
    {N J ell B : ℕ} {P : Fin N → Finset ℕ} (cut : Fin N → Finset (Fin J)) :
    (fun t : PhysicalBoundedMarkState P J ell B =>
      fullMemoryVacuum (physicalBoundedMarkEncode cut t).2) = physicalEmptyMemoryTerminal := by
  funext t
  simp only [fullMemoryVacuum, physicalBoundedMarkEncode, physicalFullMemoryState,
    physicalEmptyMemoryTerminal]
  split_ifs with h <;> simp [h]
  simpa only [Fin.ext_iff, Fin.val_zero] using not_forall.mp h
section Pairing
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
  [Fintype (PhysicalSelectedData P ell C)]
  (hV : ∀ g, V g ≠ 0)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
end Pairing
end Bounty
end
section
open scoped Classical
namespace Bounty
section Offset
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootNumberedPlanOffset
    (dn : PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)) :
    Fin (n + 2) → ℤ :=
  let db := (physicalSelectedGroupReindex e (fun g => P g.val)
    (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm dn
  let old := physicalRootSmallPlanPath groups patterns C hC p db
  physicalPathSelectedOffset C k old.1 old.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_numbered_plan_offset_step
    (dn : PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val))
    (j : Fin (n + 1)) :
    physicalRootNumberedPlanOffset groups e patterns C hC k p dn j.succ =
      physicalRootNumberedPlanOffset groups e patterns C hC k p dn j.castSucc +
      physicalRootPlanMultiplier groups patterns C hC k p j *
        (physicalD (fun g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
          (physicalPermuteLabels (dn.2.2.1 j) (dn.2.1 j.castSucc)) (dn.1 j) : ℤ) := by
  have h := physical_root_plan_offset_step groups patterns C hC k p e
    ((physicalSelectedGroupReindex e (fun g => P g.val)
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm dn) j
  simpa only [physicalRootNumberedPlanOffset, physicalRootNumberedBigData,
    Equiv.apply_symm_apply] using h
end Offset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_numbered_big_pools_disjoint
    {N M : ℕ} {P : Fin N → Finset ℕ} (groups : Finset (Fin N))
    (e : {g // g ∉ groupsᶜ} ≃ Fin M)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) :
    Pairwise (fun g h => Disjoint (P (e.symm g).val) (P (e.symm h).val)) := by
  intro a b hab
  apply hdis
  intro h
  exact hab (e.symm.injective (Subtype.ext h))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedSmallWeight
    {S : Type*} [Fintype S] {Ps : S → Finset ℕ} {J ell n : ℕ}
    (Cs : Fin n → S → Finset (Fin J)) (Vs : S → ℝ) (q : ℝ)
    (r : PhysicalResidues Ps) (a : Fin (n + 1) → ℤ)
    (d : PhysicalGroupSelectedData Ps ell Cs) : ℂ :=
  ∏ j : Fin n, (Nat.card (PhysicalPermutations S J ell) : ℂ)⁻¹ *
    (Nat.card (PhysicalPermutations S J ell) : ℂ)⁻¹ *
    physicalBarePatternScalar Vs (Cs j) 0 (fun _ _ _ => 1) (d.1 j)
      (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
      (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ)) *
    ((physicalResidueVertexWeight (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
        (Real.sqrt q) (physicalTranslateResidues r (a j.castSucc)) *
      physicalResidueVertexWeight (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ))
        (Real.sqrt q) (physicalTranslateResidues r (a j.succ)) : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_small_weight_selected
    {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ z : PhysicalPrime P, NeZero z.2.val]
    (groups : Finset (Fin N)) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (V : Fin N → ℝ) {q : ℝ} (hq : 0 ≤ q) (k : ℕ → I → ℤ)
    (r : PhysicalGroupResidues P groupsᶜ)
    (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (db : PhysicalRootSmallPlanBigData groups patterns C hC p) :
    let old := physicalRootSmallPlanPath groups patterns C hC p db
    physicalRootPlanSmallWeight groups patterns C hC V q k r p db =
      physicalSelectedSmallWeight
        (fun j (g : ↥groupsᶜ) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
        (fun g => V g.val) q (physicalGroupResidueVector r)
        (physicalPathSelectedOffset C k old.1 old.2)
        (physicalRootSmallPlanSmallData groups patterns C hC p) := by
  dsimp only
  rw [physicalRootPlanSmallWeight, physical_small_vertex_walk_edges groupsᶜ patterns C V hq k]
  unfold physicalSelectedSmallWeight
  apply prod_congr rfl
  intro j _
  have he := physical_root_path_small_edge groups patterns C hC p db j
  have hσ := congrArg Prod.fst he
  have hτ := congrArg (fun a => a.2.1) he
  dsimp only [physicalRestrictedEdge] at hσ hτ
  have hL := physical_root_path_small_marks groups patterns C hC p db j.castSucc
  have hR := physical_root_path_small_marks groups patterns C hC p db j.succ
  dsimp only [Fin.val_castSucc, Fin.val_succ] at hL hR
  rw [he, hL, hR]
  rw [physical_permute_group_restrict, physical_permute_group_restrict]
  rw [hσ, hτ, hL, hR]
  simp only [physicalBareLabeledScalar, ← Nat.card_eq_fintype_card]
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
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_shifted_filtered_prime_integral_precision_log_radius
    (hZ : PrimitiveZeroFreeHalfPlane) {c q cLog d A aLong : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      ∀ (qRat dRat : ℕ), 0 < qRat → 0 < dRat → dRat ∣ qRat →
      (qRat : ℝ) ≤ L^Rmod →
      ∀ ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*harmonicMellinWeight (u+w) p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight (u+w) n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
              rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*harmonicMellinWeight (u+w) n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*rationalResidualGcdMultiplier qRat dRat ψ n) n*
              harmonicMellinWeight (u+w) n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_rational_filtered_prime_integral_precision_log_radius
    (A := A) hZ hc hq0 hq1 hcLog hd haLong T Tmod (max Sshift W+1) Cmod
      (max Sfreq W+1) Rmod
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,eventually_add_frequency_power_bound Sfreq W,
    eventually_add_frequency_power_bound Sshift W] with L hdecay hfreq hshift
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ w hw
  have hresult := @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
    g hg s Y P R hs hne hY hYlo hYhi hR hRY hsp qP qT χP χT (τP+w) (τT+w)
    lo hi F UM UT hUM hUT hMband hFband κM (ν+w) qM hqMInst χM hκM hκmax hqM
    (hfreq ν w hν hw) UQ Alo Blo (σ+w) qQ hqQInst χQ hUQ hQA hAB hBQ hqQ
    (hshift σ w hσ hw) hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ
  have hP (u : ℝ) :
      (∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*
          typeIIPhase (τP+w) p)*harmonicMellinWeight u p) =
      ∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*
          typeIIPhase τP p)*harmonicMellinWeight (u+w) p := by
    apply sum_congr rfl
    intro p _
    simpa only [mul_assoc,mul_one] using rational_phase_harmonic_common_shift
      ((1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))) 1 τP u w p
  have hQ (u : ℝ) :
      (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase (σ+w) n*rationalProductCharacter qRat dRat χQ ψ
          (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight u n) =
      ∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ
          (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    simpa only [one_mul] using rational_phase_harmonic_common_shift 1
      (rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))) σ u w n
  have hM (u : ℝ) :
      (∑ n ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
        (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
          rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*
          typeIIPhase (ν+w) n*harmonicMellinWeight u n) =
      ∑ n ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
        (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
          rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*
          typeIIPhase ν n*harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    simpa only [mul_one] using rational_phase_harmonic_common_shift
      ((typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))) 1 ν u w n
  have hT (u : ℝ) :
      (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase (τT+w) n*
          rationalResidualGcdMultiplier qRat dRat ψ n) n*harmonicMellinWeight u n) =
      ∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*
          rationalResidualGcdMultiplier qRat dRat ψ n) n*harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    unfold candidateSelectedResidualCoefficient
    dsimp only
    rw [typeIIPhase_add, ← typeIIPhase_harmonic_mellin_shift w u n]
    ring
  simpa only [hP,hQ,hM,hT] using hresult
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_shifted_filtered_rough_integral_precision_log_radius
    (hZ : PrimitiveZeroFreeHalfPlane) {c q cLog d A aLong γrough vMax : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      ∀ (qRat dRat : ℕ), 0 < qRat → 0 < dRat → dRat ∣ qRat →
      (qRat : ℝ) ≤ L^Rmod →
      ∀ ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*harmonicMellinWeight (u+w) p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight (u+w) n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
              rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*harmonicMellinWeight (u+w) n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*rationalResidualGcdMultiplier qRat dRat ψ n) n*
              harmonicMellinWeight (u+w) n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_rational_filtered_rough_integral_precision_log_radius
    (A := A) hZ hc hq0 hq1 hcLog hd haLong hγ hv
    T Tmod (max Sshift W+1) Cmod (max Sfreq W+1) Rmod
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS, eventually_add_frequency_power_bound Sshift W,
    eventually_add_frequency_power_bound Sfreq W] with L hdecay hshift hfreq
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ w hw
  have hraw := @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
    g hg s Y P R hs hne hY hYlo hYhi hR hRY hsp
    qP qT χP χT (τP+w) (τT+w) lo hi F UM UT hUM hUT hMband hFband
    aM v (ν+w) qM hqMInst χM hvM hqM (hfreq ν w hν hw)
    UQ Alo Blo (σ+w) qQ hqQInst χQ hUQ hQA hAB hBQ hqQ (hshift σ w hσ hw)
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ
  have heP (u : ℝ) :
      (∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase (τP+w) p)*
          harmonicMellinWeight u p) =
      ∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*
          harmonicMellinWeight (u+w) p := by
    apply sum_congr rfl
    intro p _
    simpa only [mul_one, mul_assoc] using rational_phase_harmonic_common_shift
      ((1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))) 1 τP u w p
  have heQ (u : ℝ) :
      (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase (σ+w) n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*
          harmonicMellinWeight u n) =
      ∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*
          harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    simpa only [one_mul] using rational_phase_harmonic_common_shift 1
      (rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))) σ u w n
  have heM (u : ℝ) :
      (∑ n ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
        (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
          rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase (ν+w) n*
            harmonicMellinWeight u n) =
      ∑ n ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
        (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
          rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*
            harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    simpa only [mul_one] using rational_phase_harmonic_common_shift
      ((typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
        rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))) 1 ν u w n
  have heT (u : ℝ) :
      (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase (τT+w) n*
          rationalResidualGcdMultiplier qRat dRat ψ n) n*harmonicMellinWeight u n) =
      ∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*
          rationalResidualGcdMultiplier qRat dRat ψ n) n*harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    unfold candidateSelectedResidualCoefficient
    dsimp only
    rw [typeIIPhase_add, ← typeIIPhase_harmonic_mellin_shift w u n]
    ring
  simpa only [heP, heQ, heM, heT] using hraw
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ v vmin : ℝ)
  (V η : Fin N → ℝ) (β : ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
variable [Fintype (PhysicalSelectedData P ell C)]
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
  (initial : (g : Fin N) → Finset ↥(P g))
  (code : BirthForestCode (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (θ : (Fin (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedBirthAddress
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : ((g : Fin N) × ↥(P g)) → ℤ)
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ v vmin : ℝ)
  (V η : Fin N → ℝ) (β : ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
variable [Fintype (PhysicalSelectedData P ell C)]
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_numbered_plan_offset_cumulative
    (d : PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)) :
    physicalRootNumberedPlanOffset groups e patterns C hC k p d =
      physicalSelectedCumulativeOffset
        (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
        (physicalRootPlanMultiplier groups patterns C hC k p) d := by
  funext j
  induction j using Fin.induction with
  | zero =>
    rw [physicalSelectedCumulativeOffset, Fin.partialSum_zero]
    exact physical_path_selected_offset_zero C k _ _
  | succ j ih =>
    rw [physical_root_numbered_plan_offset_step, ih,
      physicalSelectedCumulativeOffset, Fin.partialSum_succ]
end Root
end Bounty
end
end

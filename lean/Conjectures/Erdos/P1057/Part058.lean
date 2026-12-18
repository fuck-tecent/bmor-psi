import Conjectures.Erdos.P1057.Part057

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hencode in
theorem physical_original_fine_trace_coherent
    (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x)
    (hp : (finiteEventPathWeight (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ω (fun g p => β g p / V g) retention ρ V)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p : ℂ) *
      fullMixedLedgerInducedPhase (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
        fullActiveInitialLedger (finiteEventLocalPhase (PhysicalFullLedgerEvent C k)
          (physicalFullLedgerEventTarget C k) (physicalFullLedgerEventPhase C k ω β ρ V)
          ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))) x p ≠ 0) :
    let lift : FiniteEventPath (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x, x) :=
      (finiteLedgerEventPathEquiv (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))) (fullMixedLedgerUpdate (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x) x).symm p
    let pos := (finiteEventPathMapEquiv (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (physicalSelectedFineTag n) (List.range (4 * n + 1)) (fullActiveInitialLedger x, x)).symm lift
    let r := finiteEventPathObservations (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut)
      (List.range (4 * n + 1)) (fullActiveInitialLedger x, x) pos
    ∃ (o : ℕ → PhysicalMarkObservation P ell C) (t : ℕ → PhysicalBoundedMarkState P J ell B),
      PhysicalFineHistoryCoherent C o t ∧ r.length = 4 * n + 1 ∧
      (∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.1 = o i) ∧
      (∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.2 =
        physicalBoundedMarkEncode (cut (i + 1)) (t i)) := by
  let lift : FiniteEventPath (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x, x) :=
    (finiteLedgerEventPathEquiv (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))) (fullMixedLedgerUpdate (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x) x).symm p
  let pos := (finiteEventPathMapEquiv (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
    (physicalSelectedFineTag n) (List.range (4 * n + 1)) (fullActiveInitialLedger x, x)).symm lift
  have hphase := (mul_ne_zero_iff.mp hp).2
  have hpos : finiteEventLocalPhase (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventPhase C k ω β ρ V (physicalSelectedFineTag n i))
      (List.range (4 * n + 1)) (fullActiveInitialLedger x, x) pos ≠ 0 := by
    intro hz
    apply hphase
    have hmap := finite_event_path_map_local_phase (PhysicalFullLedgerEvent C k)
      (physicalFullLedgerEventTarget C k) (physicalFullLedgerEventPhase C k ω β ρ V)
      (physicalSelectedFineTag n) (List.range (4 * n + 1)) (fullActiveInitialLedger x, x) pos
    change finiteEventLocalPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (physicalFullLedgerEventPhase C k ω β ρ V)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x, x) lift = 0
    simpa only [pos, Equiv.apply_symm_apply] using hmap.symm.trans hz
  exact physical_fine_trace_coherent C k ω β ρ V cut hencode
    (fullActiveInitialLedger x, x) hx pos hpos
end Fine
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_balanced_prime_proxy_bound {c q a : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ σ : ℝ,
      ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 →
      ∀ jStar : ℕ, J0 < jStar → ∀ (F : Finset (ℕ × ℕ))
        (u : ℕ × ℕ → ℕ) (Y Z : ℕ → ℝ),
        (∀ v ∈ F, balancedPairWindow κ L v) →
        (∀ v ∈ F, v.1*v.2 = 2*u v+1) →
        (∀ v ∈ F, Real.exp (a*L) ≤ Y v.1 ∧ Real.exp (a*L) ≤ Z v.2) →
        (∑ v ∈ F, candidateCoefficient c L q r jStar (u v)*
          primeCellProxy L σ (Y v.1) v.1*primeCellProxy L σ (Z v.2) v.2) ≤
          C*(κ+1/L)*candidateCoefficientWindowMass c L q r jStar/L := by
  classical
  obtain ⟨Cb, hCb, J0, hbalanced⟩ :=
    exists_candidate_balanced_normalized_pair_bound hc hr hq0 hq1 hcenter
  obtain ⟨Cp, hCp, hproxy⟩ := exists_prime_cell_proxy_uniform_bound ha
  refine ⟨Cp^2*Cb, by positivity, J0, ?_⟩
  intro σ
  filter_upwards [hbalanced, hproxy σ, eventually_gt_atTop (0 : ℝ)] with L hb hp hL
  intro κ hκ hκup jStar hj F u Y Z hwindow hproduct hbase
  let A := fun v : ℕ × ℕ => candidateCoefficient c L q r jStar (u v)
  let f := fun v : ℕ × ℕ => primeCellProxy L σ (Y v.1) v.1
  let g := fun v : ℕ × ℕ => primeCellProxy L σ (Z v.2) v.2
  let V := ∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ))
  let T := F.filter (fun v => f v ≠ 0 ∧ g v ≠ 0)
  have hV : 0 < V := finite_prime_avoidance_product_pos _ (fun _ hp => (mem_filter.mp hp).2)
  have hTF : T ⊆ F := filter_subset _ _
  have hrough : ∀ v ∈ T, ∀ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), ¬p ∣ v.1*v.2 := by
    intro v hv p hpm hpd
    have hfg := (mem_filter.mp hv).2
    have hpp : p.Prime := (mem_filter.mp hpm).2
    rcases hpp.dvd_mul.mp hpd with hpx | hpy
    · exact prime_cell_proxy_avoids_small_primes hfg.1 p hpm hpx
    · exact prime_cell_proxy_avoids_small_primes hfg.2 p hpm hpy
  have hsum : (∑ v ∈ F, A v*f v*g v) = ∑ v ∈ T, A v*f v*g v := by
    symm
    apply sum_subset hTF
    intro v hv hnot
    have hh : ¬(f v ≠ 0 ∧ g v ≠ 0) := fun h => hnot (mem_filter.mpr ⟨hv, h⟩)
    by_cases hf : f v = 0
    · simp only [hf, mul_zero, zero_mul]
    · have hg : g v = 0 := by by_contra hg; exact hh ⟨hf, hg⟩
      simp only [hg, mul_zero]
  have hweights := sum_nonneg_pair_coefficient_bound T A f g
    (K := Cp/(L*V)) (by positivity)
    (fun v _ => candidate_coefficient_nonneg c L hq0 r jStar (u v))
    (fun v hv => (hp (Y v.1) (hbase v (hTF hv)).1 v.1).2.2)
    (fun v _ => prime_cell_proxy_nonneg L σ (Z v.2) v.2)
    (fun v hv => (hp (Z v.2) (hbase v (hTF hv)).2 v.2).2.2)
  have hnorm := hb κ hκ hκup jStar hj T u
    (fun v hv => hwindow v (hTF hv)) (fun v hv => hproduct v (hTF hv)) hrough
  change (∑ v ∈ F, A v*f v*g v) ≤ _
  rw [hsum]
  calc
    _ ≤ (Cp/(L*V))^2*(∑ v ∈ T, A v) := hweights
    _ = Cp^2*((∑ v ∈ T, A v)/(L^2*V^2)) := by ring
    _ ≤ Cp^2*(Cb*(κ+1/L)*candidateCoefficientWindowMass c L q r jStar/L) :=
      mul_le_mul_of_nonneg_left hnorm (sq_nonneg Cp)
    _ = _ := by ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Active
variable {N J ell : ℕ} {P : Fin N → Finset ℕ}
  (before after C : Fin N → Finset (Fin J)) (ζ : ℝ)
  (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalActiveMarkLabels
    (a : (g : Fin N) → Fin (J + ell) → ↥(P g))
    (ha : ∀ g, Function.Injective (a g)) : PhysicalMarkLists P J ell :=
  fun g => ⟨a g ∘ (physicalFullSlotIndex (before g)).symm,
    (ha g).comp (physicalFullSlotIndex (before g)).symm.injective⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalActiveCoefficient
    (s t : (g : Fin N) → Fin (J + ell) → ↥(P g)) (a : PhysicalAuxLabels P C) : ℂ :=
  if hs : ∀ g, Function.Injective (s g) then
    if ht : ∀ g, Function.Injective (t g) then
      K (physicalActiveMarkLabels before s hs) (physicalActiveMarkLabels after t ht) a *
        physicalPhase ζ (physicalD C (physicalActiveMarkLabels before s hs) a)
    else 0
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_active_mark_labels_encode (L : PhysicalMarkLists P J ell) :
    physicalActiveMarkLabels before
      (fun g i => L g (physicalFullSlotIndex (before g) i))
      (fun g => (L g).injective.comp (physicalFullSlotIndex (before g)).injective) = L := by
  funext g
  apply Function.Embedding.ext
  intro i
  exact congrArg (L g) ((physicalFullSlotIndex (before g)).apply_symm_apply i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_active_coefficient_encode
    (L R : PhysicalMarkLists P J ell) (a : PhysicalAuxLabels P C) :
    physicalActiveCoefficient before after C ζ K
      (fun g i => L g (physicalFullSlotIndex (before g) i))
      (fun g i => R g (physicalFullSlotIndex (after g) i)) a =
      K L R a * physicalPhase ζ (physicalD C L a) := by
  have hL : ∀ g, Function.Injective (fun i => L g (physicalFullSlotIndex (before g) i)) :=
    fun g => (L g).injective.comp (physicalFullSlotIndex (before g)).injective
  have hR : ∀ g, Function.Injective (fun i => R g (physicalFullSlotIndex (after g) i)) :=
    fun g => (R g).injective.comp (physicalFullSlotIndex (after g)).injective
  simp only [physicalActiveCoefficient, dif_pos hL, dif_pos hR,
    physical_active_mark_labels_encode]
end Active
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedPrimeBandPairs (T : Finset ℕ) (A B : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (shiftedFactorPairs T).filter (fun v => v.1 ∈ primeBand A B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedBalancedPairs (T : Finset ℕ) (κ L : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (shiftedFactorPairs T).filter (balancedPairWindow κ L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientRoughProxyError (T : Finset ℕ) (μ : ℕ → ℝ)
    (γ L S A B : ℝ) : ℝ :=
  ∑ v ∈ shiftedPrimeBandPairs T A B, μ (shiftedPairIndex v)*
    (roughTestIndicator γ L v.2-roughTestLogarithmicProxy γ L S v.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientPrimeProxyError (T : Finset ℕ) (μ : ℕ → ℝ)
    (κ L S : ℝ) : ℝ := by
  classical
  exact ∑ v ∈ shiftedBalancedPairs T κ L, μ (shiftedPairIndex v)*
    ((if v.1.Prime then 1 else 0 : ℝ)*(if v.2.Prime then 1 else 0 : ℝ)-
      primeLogarithmicProxy L S v.1*primeLogarithmicProxy L S v.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_prime_band_pair_data (T : Finset ℕ) (A B : ℝ)
    {v : ℕ × ℕ} (hv : v ∈ shiftedPrimeBandPairs T A B) :
    shiftedPairIndex v ∈ T ∧ v.1 ∈ primeBand A B ∧ v.1*v.2=2*shiftedPairIndex v+1 := by
  classical
  have h := shifted_factor_pair_properties T (mem_filter.mp hv).1
  exact ⟨h.2.2.1,(mem_filter.mp hv).2,h.2.2.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_balanced_pair_data (T : Finset ℕ) (κ L : ℝ)
    {v : ℕ × ℕ} (hv : v ∈ shiftedBalancedPairs T κ L) :
    shiftedPairIndex v ∈ T ∧ balancedPairWindow κ L v ∧ v.1*v.2=2*shiftedPairIndex v+1 := by
  classical
  have h := shifted_factor_pair_properties T (mem_filter.mp hv).1
  exact ⟨h.2.2.1,(mem_filter.mp hv).2,h.2.2.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_rough_test_sum_eq_proxy_add_error (T : Finset ℕ) (μ : ℕ → ℝ)
    (γ L S A B : ℝ) :
    (∑ v ∈ shiftedPrimeBandPairs T A B, μ (shiftedPairIndex v)*roughTestIndicator γ L v.2) =
      (∑ v ∈ shiftedPrimeBandPairs T A B, μ (shiftedPairIndex v)*roughTestLogarithmicProxy γ L S v.2)+
      ambientRoughProxyError T μ γ L S A B := by
  unfold ambientRoughProxyError
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_prime_test_sum_eq_proxy_add_error (T : Finset ℕ) (μ : ℕ → ℝ)
    (κ L S : ℝ) :
    (∑ v ∈ shiftedBalancedPairs T κ L, μ (shiftedPairIndex v)*
      (if v.1.Prime then 1 else 0 : ℝ)*(if v.2.Prime then 1 else 0 : ℝ)) =
      (∑ v ∈ shiftedBalancedPairs T κ L, μ (shiftedPairIndex v)*
        primeLogarithmicProxy L S v.1*primeLogarithmicProxy L S v.2)+
      ambientPrimeProxyError T μ κ L S := by
  classical
  unfold ambientPrimeProxyError
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  ring
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory Filter
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_actual_dyadic_error_saving {L K aE A D T U V E : ℝ}
    (hL : 576 ≤ L) (hK : 0 ≤ K) (hU : 0 < U) (hV : 0 < V)
    (hE : E = U*L^(-K)) (hT : D+K+2*aE+2*A+177 ≤ T) :
    (2*E*V*(L^aE)^2*(L^A)^2) *
      ((2*(typeIIAdmissibleDeterminantBound L K : ℝ)) *
        (∑ j ∈ range (typeIISmoothDyadicCount L), typeIISmoothDyadicScale U V E j) * L^(-T)) ≤
      (U*V)^2*L^(-D) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hE0 : 0 < E := by rw [hE]; positivity
  have hp : 1 ≤ L^(K+88) := one_le_rpow hL1 (by linarith)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2*L^(K+88) by positivity)
  have hB : (typeIIAdmissibleDeterminantBound L K : ℝ) ≤ 3*L^(K+88) := by
    change (⌈2*L^(K+88)⌉₊ : ℝ) ≤ _
    linarith
  have hsum := typeII_smooth_dyadic_scale_sum_le hL1 hU hV hE0
  let s : ℝ := (K+88)+88+aE*2+A*2+(-T)
  calc
    _ ≤ (2*E*V*(L^aE)^2*(L^A)^2) *
        ((2*(3*L^(K+88))) * (48*U^2*V*L^88/E) * L^(-T)) := by
      gcongr
      exact sum_nonneg (fun j _ => (typeII_smooth_dyadic_scale_pos hU hV hE0 j).le)
    _ = 576*(U*V)^2*L^s := by
      have hs (a : ℝ) : L^(a*2) = (L^a)^2 := by
        simpa only [Nat.cast_ofNat] using rpow_mul_natCast hL0.le a 2
      simp only [s, rpow_add hL0, hs, rpow_ofNat]
      field_simp
      ring
    _ ≤ L*(U*V)^2*L^s := by
      gcongr
    _ = (U*V)^2*L^(1+s) := by
      rw [rpow_add hL0 1 s, rpow_one]
      ring
    _ ≤ (U*V)^2*L^(-D) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply rpow_le_rpow_of_exponent_le hL1
      dsimp only [s]
      linarith
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
end Owner
end Bounty
end
section
open Finset Filter Real
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_cross_scale_below_cutoff {b K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ U V E Z : ℝ,
      exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      E = U*L^(-K) → 0 < Z → Z ≤ 24*U^2*V*L^88/E →
      3*Z < exp (4*L) := by
  filter_upwards [eventually_typeII_actual_dyadic_geometry hb hK,
    eventually_ge_atTop (log 3+1)] with L hgeo hL
  intro U V E Z hUlo hUhi hVlo hVhi hE hZ hZupper
  obtain ⟨hU, hV, hE0, _, _, _, _, hlog, _⟩ :=
    hgeo U V E hUlo hUhi hVlo hVhi hE
  have hlogZ : log Z ≤ 3*L := (log_le_log hZ hZupper).trans hlog
  have hZexp : Z ≤ exp (3*L) := by
    calc
      Z = exp (log Z) := (exp_log hZ).symm
      _ ≤ exp (3*L) := exp_le_exp.mpr hlogZ
  have hthree : 3 < exp L := (log_lt_iff_lt_exp (by norm_num)).mp (by linarith)
  calc
    3*Z ≤ 3*exp (3*L) := mul_le_mul_of_nonneg_left hZexp (by norm_num)
    _ < exp L*exp (3*L) := mul_lt_mul_of_pos_right hthree (exp_pos _)
    _ = exp (4*L) := by rw [← exp_add]; congr 1; ring
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_mellin_scale_geometry_range {b K R : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hR : 0 < R) :
    ∀ᶠ L : ℝ in atTop, ∀ U V : ℝ,
      exp (b*L) ≤ U → exp (b*L) ≤ V → 2*U*V ≤ R*exp L →
      1 ≤ U*L^(-K) ∧ log (U*L^(-K)) ≤ (1-b/2)*L := by
  have hgrowth := eventually_mul_rpow_log_add_le_rpow
    (a := (0:ℝ)) (b := (1:ℝ)) (c := b)
    (by norm_num) (by norm_num) hb K 0
  have hconstant := eventually_mul_rpow_log_add_le_rpow
    (a := (0:ℝ)) (b := (1:ℝ)) (c := b/2)
    (by norm_num) (by norm_num) (by positivity) 0 (log R)
  filter_upwards [hgrowth, hconstant, eventually_ge_atTop (1:ℝ)] with L hgrowth hconstant hL
  simp only [rpow_zero, rpow_one, mul_one, zero_mul, zero_add, add_zero] at hgrowth hconstant
  intro U V hUlo hVlo hcoarse
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hU : 0 < U := (exp_pos _).trans_le hUlo
  have hV : 0 < V := (exp_pos _).trans_le hVlo
  have hE : 0 < U*L^(-K) := by positivity
  have hlogUlo : b*L ≤ log U := by simpa only [log_exp] using log_le_log (exp_pos _) hUlo
  have hlogVlo : b*L ≤ log V := by simpa only [log_exp] using log_le_log (exp_pos _) hVlo
  have hUV : U*V ≤ R*exp L := by nlinarith [mul_pos hU hV]
  have hlogUV := log_le_log (mul_pos hU hV) hUV
  rw [log_mul hU.ne' hV.ne', log_mul hR.ne' (exp_ne_zero _), log_exp] at hlogUV
  have hlogE : log (U*L^(-K)) = log U-K*log L := by
    rw [log_mul hU.ne' (rpow_pos_of_pos hL0 _).ne', log_rpow hL0]
    ring
  have hnonneg : 0 ≤ log (U*L^(-K)) := by rw [hlogE]; linarith
  constructor
  · rw [← exp_log hE]
    exact one_le_exp_iff.mpr hnonneg
  · rw [hlogE]
    have hcost : 0 ≤ K*log L := mul_nonneg hK (log_nonneg hL)
    nlinarith
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem determinant_bound_le_three_rpow_public {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 ≤ K) :
    (typeIIAdmissibleDeterminantBound L K : ℝ) ≤ 3*L^(K+88) := by
  have hp : 1 ≤ L^(K+88) := one_le_rpow hL (by linarith)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2*L^(K+88) by positivity)
  change (⌈2*L^(K+88)⌉₊ : ℝ) ≤ _
  linarith
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_finite_vertex_weight_edges
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ} {patterns : Finset I}
    (groups : Finset (Fin N)) (C : I → Fin N → Finset (Fin J))
    {q : ℝ} (hq : 0 ≤ q) (k : ℕ → I → ℤ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (r : PhysicalGroupResidues P groups) :
    physicalGroupFiniteVertexWeight groups C q k L p r =
      ∏ j : Fin (n + 1),
        physicalResidueVertexWeight
          (fun g : ↥groups => physicalPermuteLabels (p j).1.1
            (finitePathMarks L p j.val) g.val) (Real.sqrt q)
          (physicalTranslateResidues (physicalGroupResidueVector r)
            (physicalPathSelectedOffset C k L p j.castSucc)) *
        physicalResidueVertexWeight
          (fun g : ↥groups => physicalPermuteLabels (p j).1.2.1
            (finitePathMarks L p (j.val + 1)) g.val) (Real.sqrt q)
          (physicalTranslateResidues (physicalGroupResidueVector r)
            (physicalPathSelectedOffset C k L p j.succ)) := by
  unfold physicalGroupFiniteVertexWeight
  rw [← physical_residue_permuted_endpoint_product
    (fun j (g : ↥groups) => finitePathMarks L p j g.val)
    (fun j => physicalTranslateResidues (physicalGroupResidueVector r)
      (physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) j))
    (fun j (g : ↥groups) => (finitePathLabels p j).1 g.val)
    (fun j (g : ↥groups) => (finitePathLabels p j).2.1 g.val) hq n]
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro j _
  simp only [finitePathLabels, dif_pos j.isLt]
  rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J : ℕ}
  (C : G → Finset (Fin J))
  (aux : PhysicalAuxLabels P C)
include G sharedInstance1 P J C aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_factor_exp_bound
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp B) :
    (physicalFreeFactor C aux : ℝ) ≤ Real.exp (B*((J*Fintype.card G : ℕ) : ℝ)) := by
  have hcard : ∀ g, (C g).card ≤ J := fun g =>
    (card_le_card (subset_univ (C g))).trans_eq (by simp)
  have hinner (g : G) : (∏ j : C g, ((aux g j).val : ℝ)) ≤ Real.exp (B*J) := by
    calc
      _ ≤ ∏ _j : C g, Real.exp B := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hp g _ (aux g j).property)
      _ = Real.exp (B*(C g).card) := by
        rw [← Real.exp_sum]
        simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        congr 1
        ring
      _ ≤ Real.exp (B*J) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard g) hB)
  calc
    _ = ∏ g, ∏ j : C g, ((aux g j).val : ℝ) := by
      simp only [physicalFreeFactor, Nat.cast_prod]
    _ ≤ ∏ _g : G, Real.exp (B*J) := prod_le_prod₀
      (fun g _ => prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (fun g _ => hinner g)
    _ = _ := by
      rw [← Real.exp_sum]
      simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_harmonic_ceiling_log_bound
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    {B Z U : ℝ} (hB : 0 ≤ B) (hZ : 0 < Z)
    (hp : ∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp B)
    (hprod : 1 ≤ Z*(physicalFreeFactor C aux : ℝ)) (hZU : Z ≤ Real.exp U) :
    Real.log (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ) ≤
      Real.log 4 + U + B*((J*Fintype.card G : ℕ) : ℝ) := by
  have hd : 0 < physicalFreeFactor C aux :=
    prod_pos (fun g _ => prod_pos (fun j _ => (hprime g _ (aux g j).property).pos))
  simpa only [mul_assoc] using harmonic_ceiling_log_from_scales hZ
    (by exact_mod_cast hd) hprod hZU (physical_free_factor_exp_bound C aux hB hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_harmonic_log_bound_of_original_cutoff
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    {B Z L : ℝ} (hB : 0 ≤ B) (hZ : 0 < Z)
    (hp : ∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp B)
    (hprod : 1 ≤ Z*(physicalFreeFactor C aux : ℝ))
    (hcut : 3*Z < Real.exp (4*L)) :
    Real.log (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ) ≤
      Real.log 4 + 4*L + B*((J*Fintype.card G : ℕ) : ℝ) := by
  apply physical_harmonic_ceiling_log_bound C aux hprime hB hZ hp hprod
  linarith
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_energy_scalar_polynomial {A s L N Y : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hL : 1 ≤ L)
    (hcost : 16*(5+Real.log 4+A)^15 ≤ L)
    (hN : 1 ≤ N) (hratio : N/Y ≤ 8)
    (hlog : Real.log N ≤ Real.log 4+4*L+A*L^s*Real.log L) :
    2*(N/Y)*(1+Real.log N)^15 ≤ L^(15*(max 1 s+1)+1) := by
  let p : ℝ := max 1 s+1
  let C : ℝ := 5+Real.log 4+A
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hm0 : 0 ≤ max 1 s := hs.trans (le_max_right _ _)
  have hp0 : 0 ≤ p := add_nonneg hm0 zero_le_one
  have h1 : 1 ≤ L^p := Real.one_le_rpow hL hp0
  have hlin : L ≤ L^p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show (1 : ℝ) ≤ p by dsimp [p]; linarith)
  have hpow : L^s*Real.log L ≤ L^p := by
    calc
      _ ≤ L^s*L := mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) (Real.rpow_nonneg hL0.le s)
      _ = L^(s+1) := by rw [Real.rpow_add hL0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by dsimp [p]; linarith [le_max_right (1 : ℝ) s])
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h4 : 4*L ≤ 4*L^p := mul_le_mul_of_nonneg_left hlin (by norm_num)
  have hc : Real.log 4 ≤ Real.log 4*L^p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hlog4
  have ha : A*L^s*Real.log L ≤ A*L^p := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow hA
  have hsum : 1+Real.log N ≤ C*L^p := by dsimp [C]; nlinarith
  have hnonneg : 0 ≤ 1+Real.log N := add_nonneg zero_le_one (Real.log_nonneg hN)
  have hpower : (L^p)^15 = L^(15*p) := by
    rw [← Real.rpow_mul_natCast hL0.le]
    congr 1
    ring
  calc
    _ ≤ 16*(1+Real.log N)^15 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hnonneg _)
    _ ≤ 16*(C*L^p)^15 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hnonneg hsum 15) (by norm_num)
    _ = (16*C^15)*L^(15*p) := by rw [mul_pow, hpower]; ring
    _ ≤ L*L^(15*p) := mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hL0.le _)
    _ = _ := by
      change L*L^(15*p) = L^(15*p+1)
      rw [Real.rpow_add hL0, Real.rpow_one]
      exact mul_comm _ _
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_split_memory_labeled
    {I G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
    (small : G → Prop) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (pattern : Fin n → patterns)
    (ds : PhysicalGroupSelectedData (fun g : {g // small g} => P g.val) ell
      (fun j g => C (pattern j).val g.val))
    (db : PhysicalGroupSelectedData (fun g : {g // ¬small g} => P g.val) ell
      (fun j g => C (pattern j).val g.val))
    (V : G → ℝ) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (j : Fin n) :
    let d := (physicalGroupSelectedSplit small (fun j => C (pattern j).val)).symm (ds, db)
    let a : PhysicalEdgeLabels P J ell patterns C := (d.2.2.1 j, d.2.2.2 j, ⟨pattern j, d.1 j⟩)
    physicalMemoryLabeledScalar (fun g : {g // ¬small g} => V g.val) patterns
      (fun i g => C i g.val) (fun _ => 0)
      (physicalFixedEdgeBigCoefficient small patterns C ζ K a (d.2.1 j.castSucc) (d.2.1 j.succ))
      (physicalRestrictedEdge (fun g => ¬small g) patterns C a)
      (fun g => d.2.1 j.castSucc g.val) (fun g => d.2.1 j.succ g.val) =
    (Fintype.card (PhysicalPermutations {g // ¬small g} J ell) : ℂ)⁻¹ *
      (Fintype.card (PhysicalPermutations {g // ¬small g} J ell) : ℂ)⁻¹ *
      (if physicalListAdmissible (fun g => C (pattern j).val g.val) (db.1 j)
        (physicalPermuteLabels (db.2.2.1 j) (db.2.1 j.castSucc))
        (physicalPermuteLabels (db.2.2.2 j) (db.2.1 j.succ)) then
        (physicalAuxMass (fun g : {g // ¬small g} => V g.val)
          (fun g => C (pattern j).val g.val) (db.1 j) : ℂ) *
        physicalCoupledBigCoefficient small (C (pattern j).val) (ζ (pattern j).val) (K (pattern j).val)
          (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
          (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ)) (ds.1 j)
          (physicalPermuteLabels (db.2.2.1 j) (db.2.1 j.castSucc))
          (physicalPermuteLabels (db.2.2.2 j) (db.2.1 j.succ)) (db.1 j)
        else 0) := by
  dsimp only
  let d := (physicalGroupSelectedSplit small (fun j => C (pattern j).val)).symm (ds, db)
  have hb := congrArg Prod.snd
    ((physicalGroupSelectedSplit small (fun j => C (pattern j).val)).apply_symm_apply (ds, db))
  have hbl (i) : (fun g : {g // ¬small g} => d.2.1 i g.val) = db.2.1 i :=
    congrArg (fun x => x.2.1 i) hb
  have hbs : (fun g : {g // ¬small g} => d.2.2.1 j g.val) = db.2.2.1 j :=
    congrArg (fun x => x.2.2.1 j) hb
  have hbt : (fun g : {g // ¬small g} => d.2.2.2 j g.val) = db.2.2.2 j :=
    congrArg (fun x => x.2.2.2 j) hb
  have hba : (fun g : {g // ¬small g} => d.1 j g.val) = db.1 j :=
    congrArg (fun x => x.1 j) hb
  simp only [physicalMemoryLabeledScalar, physicalRestrictedEdge,
    physical_phase_zero_frequency, mul_one]
  change _ = _
  rw [hbl, hbl, hbs, hbt, hba]
  rw [physical_selected_split_fixed_coefficient]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_positive_harmonic_replacement_error
    {G : Type*} [Fintype G] [dG : DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    {v : ℝ} (hv : 0 < v) (hV : ∀ g, v ≤ V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) {Z : ℝ} (hZ : 0 < Z) (k : ℤ) (hk : |(k : ℝ)| ≤ Z)
    {Pmin ε : ℝ} (hPmin : 0 < Pmin) (hε : 0 ≤ ε)
    (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (pool : Finset ℕ) (hpool : ∀ g, P g ⊆ pool) (α β γ α' β' γ' : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ n, ‖γ n‖ ≤ C)
    (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ n, ‖γ' n‖ ≤ C)
    (herror : ∀ n ∈ harmonicPositiveSupport Z k (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux),
      let cut := repeatedBigPrimePatternCut probes r t i
      let δ : ℤ := k*(physicalFreeFactor cut aux : ℤ)
      let H := repeatedBigPrimePatternBound probes r t Q ξ i
      (∑ g, (J-(cut g).card : ℕ) *
        (Real.log n.natAbs / Real.log 2 + Real.log (n+δ).natAbs / Real.log 2 + J) /
          (V g*Pmin)) * (H+H/(1/2 : ℝ)^(2*∑ g : G, (J-(cut g).card))) ≤ ε) :
    let cut := repeatedBigPrimePatternCut probes r t i
    let d := physicalFreeFactor cut aux
    let N := ⌈3*Z*(d : ℝ)⌉₊
    let Y := Z*(d : ℝ)/2
    let M := (markedDivisorBound (1/2) v (ell+J))^Fintype.card G
    let energy := 2*((N : ℝ)/Y)*(1+Real.log N)^15
    let H := repeatedBigPrimePatternBound probes r t Q ξ i
    ‖physicalPositiveHarmonicDifference P V probes r t hrt Q h ξ i aux a b Z k pool α β γ α' β' γ'‖ ≤
      (M*M*(A*B*C)^2*energy)*ε +
      (2*M*M*(A*B*C)^2*energy*H)*(∑ p ∈ physicalFreePrimeSet cut aux, 1/(p : ℝ)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  let cut := repeatedBigPrimePatternCut probes r t i
  let d := physicalFreeFactor cut aux
  let δ : ℤ := k*(d : ℤ)
  let N := ⌈3*Z*(d : ℝ)⌉₊
  let S := harmonicPositiveSupport Z k d
  let θ := fun n : ℤ => (typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)
  let F := fun n : ℤ => θ n/(n : ℂ)*star (invariantTripleEndpoint pool α β γ n.natAbs)*
    invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs
  have hd : 0 < d := prod_pos (fun g _ => prod_pos (fun u _ => (hprime g _ (aux g u).property).pos))
  have hs := harmonic_positive_error_parameters hZ k hd hk
  have hshared := physical_prime_harmonic_pair_error P V probes hprime hdis hv hV hMass
    r t hrt Q h ξ hξ i aux a b hPmin hε hp pool α β γ α' β' γ' hA hB hC
    hα hβ hγ hα' hβ' hγ' S δ N (fun n hn => (hs.2 n hn).1)
    (fun n hn => (hs.2 n hn).2.1) hs.1 (by norm_num : (0 : ℝ) ≤ 2)
    (fun n hn => (hs.2 n hn).2.2.1) θ (fun n hn => (hs.2 n hn).2.2.2) herror
  have haux := physical_prime_aux_harmonic_error P V probes hprime hv hV r t hrt Q h ξ hξ
    i aux a b k pool hpool α β γ α' β' γ' hA hB hC hα hβ hγ hα' hβ' hγ' S N
    (fun n hn => (hs.2 n hn).1)
    (fun n hn => ⟨(hs.2 n hn).2.1.1.le, (hs.2 n hn).2.1.2⟩)
    hs.1 (by norm_num : (0 : ℝ) ≤ 2) (fun n hn => (hs.2 n hn).2.2.1)
    θ (fun n hn => (hs.2 n hn).2.2.2)
  have hdec := physical_prime_harmonic_decomposition P V probes r t hrt Q h ξ i aux a b S δ F
  apply (congrArg norm hdec).trans_le
  apply ((norm_add_le _ _).trans (add_le_add hshared haux)).trans_eq
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFreePositiveHarmonicMain {G : Type*} [Fintype G] [DecidableEq G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ) : ℂ :=
  let cut := repeatedBigPrimePatternCut probes r t i
  let d := physicalFreeFactor cut aux
  let δ : ℤ := k*(d : ℤ)
  let marks := fun g => ell+(cut g).card
  let W := fun n : ℤ => markedDivisorWeight univ P (1/2) V marks n
  let S := harmonicPositiveSupport Z k d
  let F := fun n : ℤ => ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ)) *
    star (invariantTripleEndpoint pool α β γ n.natAbs) *
    invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs
  ∑ n ∈ S, F n * ((W n.natAbs * W (n+δ).natAbs : ℝ) : ℂ) *
    groupMarkedAverage P marks (n.natAbs : ℤ) (fun u =>
      groupMarkedAverage P marks ((n+δ).natAbs : ℤ)
        (physicalFreePrimePairCoefficient P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_positive_harmonic_difference_eq_main {G : Type*} [Fintype G] [DecidableEq G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ) :
    let cut := repeatedBigPrimePatternCut probes r t i
    let d := physicalFreeFactor cut aux
    let δ : ℤ := k*(d : ℤ)
    physicalPositiveHarmonicDifference P V probes r t hrt Q h ξ i aux a b Z k pool α β γ α' β' γ' =
      (∑ n ∈ harmonicPositiveSupport Z k d,
        ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ)) *
          star (invariantTripleEndpoint pool α β γ n.natAbs) *
          invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs *
          physicalFullPairCorrelation P cut V (1/2) n.natAbs (n+δ).natAbs
            (physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs)) -
      physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ i aux a b Z k pool α β γ α' β' γ' := rfl
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicCommonSupport (Y : ℝ) : Finset ℤ :=
  Icc ⌈Y/8⌉ ⌊4*Real.exp 2*Y⌋
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_harmonic_common_support {Y : ℝ} {n : ℤ} :
    n ∈ harmonicCommonSupport Y ↔ Y/8 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4*Real.exp 2*Y := by
  simp only [harmonicCommonSupport, mem_Icc, Int.ceil_le, Int.le_floor]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_support_positive {Y : ℝ} (hY : 0 < Y) {n : ℤ}
    (hn : n ∈ harmonicCommonSupport Y) : 0 < n := by
  have hnr : (0 : ℝ) < n := (div_pos hY (by norm_num)).trans_le
    (mem_harmonic_common_support.mp hn).1
  exact_mod_cast hnr
section
variable
  {Z H : ℝ}
  (hZ : 0 < Z)
  (hH : 0 < H)
  {d : ℕ}
  (hHd : H ≤ (d : ℝ))
  (hdH : (d : ℝ) ≤ Real.exp 2*H)
include Z H hZ hH d hHd hdH
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_positive_support_subset_common  (k : ℤ) :
    harmonicPositiveSupport Z k d ⊆ harmonicCommonSupport (Z*H) := by
  intro n hn
  have hs := mem_harmonic_positive_support hn
  apply mem_harmonic_common_support.mpr
  have hY : 0 < Z*H := mul_pos hZ hH
  have hlow := mul_le_mul_of_nonneg_left hHd hZ.le
  have hupp := mul_le_mul_of_nonneg_left hdH hZ.le
  have he : 0 < Real.exp 2 := Real.exp_pos _
  constructor <;> nlinarith [hs.2.1, hs.2.2.1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_nonzero_mem_positive_support
    {k n : ℤ} (hk : |(k : ℝ)| ≤ Z/4)
    (hψ : typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) ≠ 0) :
    n ∈ harmonicPositiveSupport Z k d := by
  have hd : (0 : ℝ) < d := hH.trans_le hHd
  have hZd : 0 < Z*(d : ℝ) := mul_pos hZ hd
  have hs := typeII_harmonic_dyadic_support hψ
  have hlo := (lt_div_iff₀ hZd).mp hs.1
  have hhi := (div_lt_iff₀ hZd).mp hs.2
  have hw := harmonic_common_window_of_scale hZ hH hHd hdH hk hψ
  have hn0 : 0 < n := by
    have hnr : (0 : ℝ) < n := (div_pos (mul_pos hZ hH) (by norm_num)).trans hw.1.1
    exact_mod_cast hnr
  have hshift : 0 < n+k*(d : ℤ) := by
    have hz : (0 : ℝ) < (n+k*(d : ℤ) : ℤ) :=
      (div_pos (mul_pos hZ hH) (by norm_num)).trans hw.2.1
    exact_mod_cast hz
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Int.le_floor.mpr (by simpa only [mul_assoc] using hhi.le)⟩,
    by linarith, hshift⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_sum_common_support
    {k : ℤ} (hk : |(k : ℝ)| ≤ Z/4) (c : ℤ → ℂ) :
    (∑ n ∈ harmonicPositiveSupport Z k d,
      (typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)*c n) =
    ∑ n ∈ harmonicCommonSupport (Z*H),
      (typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)*c n := by
  apply sum_subset (harmonic_positive_support_subset_common hZ hH hHd hdH k)
  intro n _ hn
  have hz : typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) = 0 := by
    by_contra hne
    exact hn (harmonic_nonzero_mem_positive_support hZ hH hHd hdH hk hne)
  rw [hz, Complex.ofReal_zero, zero_mul]
end
end Bounty
end
section
open MeasureTheory
open scoped FourierTransform ContDiff
namespace Bounty
end Bounty
end
section
open MeasureTheory
open scoped FourierTransform ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicWindowLogCutoff (u : ℝ) : ℂ :=
  (harmonicCommonCutoff (Real.exp u) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_window_log_cutoff_contDiff : ContDiff ℝ ∞ harmonicWindowLogCutoff := by
  apply Complex.ofRealCLM.contDiff.comp
  exact harmonic_common_cutoff_contDiff.comp Real.contDiff_exp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_window_log_cutoff_support {u : ℝ} (hu : harmonicWindowLogCutoff u ≠ 0) :
    u ∈ Set.Icc (-Real.log 8) (Real.log 4 + 2) := by
  have hcut : harmonicCommonCutoff (Real.exp u) ≠ 0 := by
    intro hz
    apply hu
    simp only [harmonicWindowLogCutoff, hz, Complex.ofReal_zero]
  have hs := harmonic_common_cutoff_support hcut
  have hlo := Real.log_lt_log (by norm_num : (0 : ℝ) < 1/8) hs.1
  have hhi := Real.log_lt_log (Real.exp_pos u) hs.2
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0),
    Real.log_one, zero_sub, Real.log_exp] at hlo
  rw [Real.log_exp, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_ne_zero 2),
    Real.log_exp] at hhi
  exact ⟨hlo.le, hhi.le⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_window_log_cutoff_hasCompactSupport : HasCompactSupport harmonicWindowLogCutoff := by
  apply HasCompactSupport.intro (K := Set.Icc (-Real.log 8) (Real.log 4 + 2)) isCompact_Icc
  intro u hu
  by_contra hne
  exact hu (harmonic_window_log_cutoff_support hne)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicWindowLogSchwartz : SchwartzMap ℝ ℂ :=
  harmonic_window_log_cutoff_hasCompactSupport.toSchwartzMap harmonic_window_log_cutoff_contDiff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicWindowLogFourier : SchwartzMap ℝ ℂ := 𝓕 harmonicWindowLogSchwartz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_window_log_fourier_integrable : Integrable harmonicWindowLogFourier :=
  harmonicWindowLogFourier.integrable
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_window_log_fourier_inversion (u : ℝ) :
    harmonicWindowLogCutoff u = ∫ v : ℝ,
      Complex.exp ((2*Real.pi*v*u : ℝ)*Complex.I) * harmonicWindowLogFourier v := by
  have hi := congrArg (fun f : SchwartzMap ℝ ℂ => f u)
    (FourierPair.fourierInv_fourier_eq (E := SchwartzMap ℝ ℂ)
      (F := SchwartzMap ℝ ℂ) harmonicWindowLogSchwartz)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  change (∫ v : ℝ, Complex.exp ((2*Real.pi*inner ℝ v u : ℝ)*Complex.I) •
    harmonicWindowLogFourier v) = harmonicWindowLogCutoff u at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring
end Bounty
end
section
open MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_central_integral_decay (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (Y R : ℝ) (G : ℝ → ℂ), 0 < Y →
      (∀ v : ℝ, ‖v‖ ≤ R → ‖G v‖ ≤ Y*L^(-(D+1))) →
      ‖(Y : ℂ)⁻¹ * ∫ v in {v : ℝ | ‖v‖ ≤ R}, harmonicLogFourier v * G v‖ ≤ L^(-D) := by
  filter_upwards [eventually_ge_atTop (max 1 (∫ v : ℝ, ‖harmonicLogFourier v‖))]
    with L hL
  intro Y R G hY hG
  have hL0 : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hmass := (le_max_right _ _).trans hL
  have hs : MeasurableSet {v : ℝ | ‖v‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hGe : ∀ᵐ v ∂volume.restrict {v : ℝ | ‖v‖ ≤ R}, ‖G v‖ ≤ Y*L^(-(D+1)) :=
    (ae_restrict_mem hs).mono (fun v hv => hG v hv)
  refine (normalized_harmonic_central_bound hY
    (Real.rpow_pos_of_pos hL0 _).le _ G hGe).trans ?_
  calc
    _ ≤ L * L^(-(D+1)) := mul_le_mul_of_nonneg_right hmass
      (Real.rpow_pos_of_pos hL0 _).le
    _ = L^(-D) := by
      calc
        _ = L^(1 : ℝ) * L^(-(D+1)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
end Bounty
end
section
open Finset
namespace Bounty
section Energy
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_selected_initial_pairing
    (a : PhysicalMarkLists P J ell → ℂ)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    (∑ M : PhysicalMarkLists P J ell, a M *
      (∑ d ∈ S, w d *
        finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
          (physicalSelectedFineRow C d.1 d.2.1 d.2.2.1 d.2.2.2 k β V ρ hV ω retention)
          (4 * n + 1) F (physicalInitialMarkState B M))) =
    ∑ d ∈ S, a (d.2.1 0) * (w d *
      finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedFineRow C d.1 d.2.1 d.2.2.1 d.2.2.2 k β V ρ hV ω retention)
        (4 * n + 1) F (physicalInitialMarkState B (d.2.1 0))) := by
  apply finite_selected_source_pairing
  intro d hd M
  have h := physical_selected_fine_initial_mark_indicator C d.1 d.2.1 d.2.2.1 d.2.2.2
    k β V ρ hV ω retention F M
  split_ifs with hM
  · simpa only [if_pos hM] using h
  · simpa only [if_neg hM] using h
end Energy
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Normalization
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
  (b : PhysicalPrime P → ℝ)
  (hb : ∀ a, b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
  (hb0 : ∀ a, b a ≠ 0)
include hP hdis hk hb hb0
end Normalization
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Finite
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) {patterns : Finset I} (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (k : ℕ → I → ℤ) (b : PhysicalPrime P → ℝ)
  (L : PhysicalMarkLists P J ell)
  (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
end Finite
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Record
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J))
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalObservedCoefficient (j : Fin n)
    (o : PhysicalMarkObservation P ell C)
    (s t : (g : Fin N) → Fin (J + ell) → ↥(P g)) : ℂ :=
  if h : ∃ a : PhysicalAuxLabels P (C j), o = .inr (some ⟨j, a⟩) then
    physicalActiveCoefficient (cut (4 * j.val + 2)) (cut (4 * j.val + 3))
      (C j) (ζ j) (K j) s t h.choose
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_observed_coefficient_aux (j : Fin n) (a : PhysicalAuxLabels P (C j))
    (s t : (g : Fin N) → Fin (J + ell) → ↥(P g)) :
    physicalObservedCoefficient C cut ζ K j (.inr (some ⟨j, a⟩)) s t =
      physicalActiveCoefficient (cut (4 * j.val + 2)) (cut (4 * j.val + 3))
        (C j) (ζ j) (K j) s t a := by
  have h : ∃ b : PhysicalAuxLabels P (C j),
      (Sum.inr (some ⟨j, a⟩) : PhysicalMarkObservation P ell C) = .inr (some ⟨j, b⟩) := ⟨a, rfl⟩
  unfold physicalObservedCoefficient
  rw [dif_pos h]
  have he : h.choose = a := by
    exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (Sum.inr.inj h.choose_spec))).2).symm
  rw [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRecordCoefficient
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C)) : ℂ :=
  ∏ j : Fin n,
    match r[4 * j.val + 1]?, r[4 * j.val + 2]? with
    | some s, some t => physicalObservedCoefficient C cut ζ K j t.2.1
        (fun g => (s.2.2.2 g).1) (fun g => (t.2.2.2 g).1)
    | _, _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_record_coefficient_decoded
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B)
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
    (hlen : r.length = 4 * n + 1)
    (ho : ∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.1 = o i)
    (ht : ∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.2 =
      physicalBoundedMarkEncode (cut (i + 1)) (t i))
    (a : ∀ j, PhysicalAuxLabels P (C j))
    (ha : ∀ j, o (4 * j.val + 2) = .inr (some ⟨j, a j⟩)) :
    physicalRecordCoefficient C cut ζ K r =
      ∏ j : Fin n, K j (t (4 * j.val + 1)).1 (t (4 * j.val + 2)).1 (a j) *
        physicalPhase (ζ j) (physicalD (C j) (t (4 * j.val + 1)).1 (a j)) := by
  unfold physicalRecordCoefficient
  apply prod_congr rfl
  intro j _
  have h1 : 4 * j.val + 1 < r.length := by omega
  have h2 : 4 * j.val + 2 < r.length := by omega
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  change physicalObservedCoefficient C cut ζ K j (r.get ⟨_, h2⟩).2.1
    (fun g => ((r.get ⟨_, h1⟩).2.2.2 g).1)
    (fun g => ((r.get ⟨_, h2⟩).2.2.2 g).1) = _
  rw [ho _ h2, ha j, physical_observed_coefficient_aux, ht _ h1, ht _ h2]
  exact physical_active_coefficient_encode _ _ _ _ _ _ _ _
end Record
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_root_term_partial_memory_normalization
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (hp : physicalRootNormalizablePath V patterns C ζ k K L p)
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ j : Fin (n + 1), ∀ g s,
      ¬ (((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).val : ℤ) ∣
        physicalPathSelectedMultiplier C k p j)
    (b : PhysicalPrime P → ℝ)
    (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
      b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a ≠ 0) :
    (physicalStateMass V J ell : ℂ) * physicalFiniteReturnScalar V patterns C ζ k K n L p *
      (physicalFiniteVertexExpectation C q k n L p : ℂ) =
    (physicalGroupPathMass V groupsᶜ
      (fun j => C (finitePathLabels p j).2.2.1.val) ell (n + 1) : ℂ) *
      physicalMemoryWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L p) (n + 1) *
      (poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val)
        (physicalPrimeGroups P groupsᶜ) (range (n + 2))
        (fun a => (range (n + 2)).filter (fun j => a ∈ physicalMarkedPrimes (finitePathMarks L p j)))
        (fun a j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
          (n + 1) j : ZMod a.2.val))
        (fun j => 1 - physicalEndpointSchedule q (n + 1) j) : ℝ) *
      (∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) *
      (∏ a ∈ physicalPrimeGroups P groups,
        ghostPhaseRunHistory (fun j => decide (a ∈ physicalMarkedPrimes (finitePathMarks L p j)))
          (fun j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
            (n + 1) j : ZMod a.2.val))
          (fun j => 1 - physicalEndpointSchedule q (n + 1) j)
          ((a.2.val : ℝ) * b a)⁻¹ (V a.1) (n + 1) : ℝ) := by
  obtain ⟨r, hr⟩ := hp.2
  have hn := physical_finite_path_new_marks V patterns C ζ k K L p hp.1 r hr hP hdis hk
  rw [physical_root_normalizable_return_eq_walk V patterns C ζ k K L p hp]
  exact physical_partial_memory_walk_normalization groups V patterns C ζ K
    (finitePathLabels p) (finitePathMarks L p) (n + 1) _ _ b
    (fun j hj g _ => hn j hj g) hb hb0
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Groups
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (small : G → Prop) (C : G → Finset (Fin J))
    (hC : ∀ g, small g → C g = ∅) (ζ : ℝ)
end Groups
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_balanced_logarithmic_prime_proxy_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ J : ℕ, ∀ S : ℝ, 0 ≤ S →
      ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 →
      ∀ jStar : ℕ, J < jStar → ∀ (F : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        (∀ v ∈ F, balancedPairWindow κ L v) →
        (∀ v ∈ F, v.1*v.2=2*u v+1) →
        (∑ v ∈ F, candidateCoefficient c L q r jStar (u v)*
          primeLogarithmicProxy L S v.1*primeLogarithmicProxy L S v.2) ≤
          C*(κ+1/L)*candidateCoefficientWindowMass c L q r jStar/L := by
  obtain ⟨C,hC,J,hbound⟩ := exists_candidate_balanced_prime_proxy_bound
    hc hr hq0 hq1 hcenter (by norm_num : (0:ℝ)<1/5)
  refine ⟨C,hC,J,?_⟩
  intro S hS
  filter_upwards [hbound S,eventually_ge_atTop (5:ℝ)] with L hb hL
  intro κ hκ hκup jStar hj F u hF hprod
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hδ : 0 < L^(-S) := by positivity
  have hδ1 : L^(-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hsmall : L^(-S) ≤ (2/5:ℝ)*L/2 := by linarith
  let Y : ℕ → ℝ := fun n => logarithmicCellBase (L^(-S)) (logarithmicCellIndex (L^(-S)) n)
  have hbase (n : ℕ) (hn : Real.exp (((1/2:ℝ)-2*κ)*L) ≤ (n:ℝ)) :
      Real.exp ((1/5:ℝ)*L) ≤ Y n := by
    have hlow : Real.exp ((2/5:ℝ)*L) ≤ (n:ℝ) := by
      apply le_trans _ hn
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
    simpa only [show (2/5:ℝ)/2=1/5 by norm_num] using
      logarithmic_cell_base_lower hδ hsmall hlow
  have hh := hb κ hκ hκup jStar hj F u Y Y hF hprod
    (fun v hv => ⟨hbase v.1 (hF v hv).1,hbase v.2 (hF v hv).2.2.1⟩)
  exact hh
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientBuchstabUnbalancedTest (T : Finset ℕ) (μ : ℕ → ℝ)
    (b q L : ℝ) (N : ℕ) : ℝ :=
  ∑ i : Fin N, ∑ v ∈ shiftedPrimeBandPairs T (exp (reciprocalGrid b q N i*L))
    (exp (reciprocalGrid b q N ((i : ℕ)+1)*L)),
      μ (shiftedPairIndex v)*roughTestIndicator (reciprocalGrid b q N i) L v.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientBuchstabBalancedTest (T : Finset ℕ) (μ : ℕ → ℝ)
    (κ L : ℝ) : ℝ :=
  ∑ v ∈ shiftedBalancedPairs T κ L, μ (shiftedPairIndex v)*
    (if v.1.Prime then 1 else 0 : ℝ)*(if v.2.Prime then 1 else 0 : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientBuchstabUnbalancedProxy (T : Finset ℕ) (μ : ℕ → ℝ)
    (b q L S : ℝ) (N : ℕ) : ℝ :=
  ∑ i : Fin N, ∑ v ∈ shiftedPrimeBandPairs T (exp (reciprocalGrid b q N i*L))
    (exp (reciprocalGrid b q N ((i : ℕ)+1)*L)),
      μ (shiftedPairIndex v)*roughTestLogarithmicProxy (reciprocalGrid b q N i) L S v.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientBuchstabBalancedProxy (T : Finset ℕ) (μ : ℕ → ℝ)
    (κ L S : ℝ) : ℝ :=
  ∑ v ∈ shiftedBalancedPairs T κ L, μ (shiftedPairIndex v)*
    primeLogarithmicProxy L S v.1*primeLogarithmicProxy L S v.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientBuchstabMeshError (T : Finset ℕ) (μ : ℕ → ℝ)
    (b q κ L S : ℝ) (N : ℕ) : ℝ :=
  (∑ i : Fin N, ambientRoughProxyError T μ (reciprocalGrid b q N i) L S
    (exp (reciprocalGrid b q N i*L)) (exp (reciprocalGrid b q N ((i : ℕ)+1)*L)))+
    ambientPrimeProxyError T μ κ L S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_mesh_bin_subset_ambient {T : Finset ℕ}
    (hT : ∀ u ∈ T, 0 < u) (b q L : ℝ) (N i : ℕ) :
    shiftedBuchstabMeshBin T b q L N i ⊆
      shiftedPrimeBandPairs T (exp (reciprocalGrid b q N i*L))
        (exp (reciprocalGrid b q N (i+1)*L)) := by
  intro v hv
  have hm := mem_shifted_buchstab_mesh_bin.mp hv
  apply mem_filter.mpr
  exact ⟨shifted_buchstab_pairs_subset_factor_pairs T _ hT
    (mem_shifted_buchstab_unbalanced_pairs.mp hm.1).1, hm.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_balanced_subset_ambient {T : Finset ℕ}
    (hT : ∀ u ∈ T, 0 < u) {b q κ L : ℝ}
    (hwindow : ∀ v ∈ shiftedBuchstabBalancedPairs T b q L, balancedPairWindow κ L v) :
    shiftedBuchstabBalancedPairs T b q L ⊆ shiftedBalancedPairs T κ L := by
  classical
  intro v hv
  apply mem_filter.mpr
  exact ⟨shifted_buchstab_pairs_subset_factor_pairs T _ hT
    (mem_shifted_buchstab_balanced_pairs.mp hv).1, hwindow v hv⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_buchstab_tests_eq_proxy_add_error (T : Finset ℕ) (μ : ℕ → ℝ)
    (b q κ L S : ℝ) (N : ℕ) :
    ambientBuchstabUnbalancedTest T μ b q L N+ambientBuchstabBalancedTest T μ κ L =
      ambientBuchstabUnbalancedProxy T μ b q L S N+ambientBuchstabBalancedProxy T μ κ L S+
        ambientBuchstabMeshError T μ b q κ L S N := by
  unfold ambientBuchstabUnbalancedTest ambientBuchstabBalancedTest
    ambientBuchstabUnbalancedProxy ambientBuchstabBalancedProxy ambientBuchstabMeshError
  simp_rw [ambient_rough_test_sum_eq_proxy_add_error T μ _ L S]
  rw [sum_add_distrib, ambient_prime_test_sum_eq_proxy_add_error T μ κ L S]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_shifted_ambient_mesh_test_upper (T : Finset ℕ) (μ : ℕ → ℝ)
    {b q κ L : ℝ} (hbq : b ≤ q) (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N)
    (hT : ∀ u ∈ T, 0 < u) (hμ : ∀ u ∈ T, 0 ≤ μ u)
    (hbal : ∀ v ∈ shiftedBuchstabBalancedPairs T b q L,
      v.2.Prime ∧ balancedPairWindow κ L v) :
    (∑ u ∈ shiftedRoughSet T (exp (b*L)), μ u) ≤
      (∑ u ∈ (shiftedRoughSet T (exp (b*L))).filter (fun u => (2*u+1).Prime), μ u)+
      ambientBuchstabUnbalancedTest T μ b q L N+ambientBuchstabBalancedTest T μ κ L := by
  have hU : (∑ i : Fin N, ∑ v ∈ shiftedBuchstabMeshBin T b q L N i, μ (shiftedPairIndex v)) ≤
      ambientBuchstabUnbalancedTest T μ b q L N := by
    apply sum_le_sum
    intro i hi
    apply shifted_buchstab_mesh_bin_le_ambient_rough_test hT _ μ
      (shifted_buchstab_mesh_bin_subset_ambient hT b q L N i)
    intro v hv
    exact hμ _ (shifted_prime_band_pair_data T _ _ hv).1
  have hB := shifted_buchstab_balanced_le_ambient_prime_test hT
    (shiftedBalancedPairs T κ L) μ
    (shifted_buchstab_balanced_subset_ambient hT (fun v hv => (hbal v hv).2))
    (fun v hv => hμ _ (shifted_balanced_pair_data T κ L hv).1)
    (fun v hv => (hbal v hv).1)
  change (∑ v ∈ shiftedBuchstabBalancedPairs T b q L, μ (shiftedPairIndex v)) ≤
    ∑ v ∈ shiftedBalancedPairs T κ L, μ (shiftedPairIndex v)*
      ((if v.1.Prime then 1 else 0)*(if v.2.Prime then 1 else 0)) at hB
  simp only [← mul_assoc] at hB
  have h := weighted_shifted_buchstab_mesh_identity T μ hbq hL hN hT
  change (∑ v ∈ shiftedBuchstabBalancedPairs T b q L, μ (shiftedPairIndex v)) ≤
    ambientBuchstabBalancedTest T μ κ L at hB
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_shifted_ambient_mesh_prime_lower {κ b : ℝ}
    (hκ : 0 < κ) (hκmax : κ ≤ 1/50) (hb : b ≤ (1/2 : ℝ)-κ)
    {N : ℕ} (hN : 0 < N) :
    ∀ᶠ L : ℝ in atTop, ∀ (μ : ℕ → ℝ) (S : ℝ),
      (∀ u ∈ arithmeticProductWindow 1 (exp L), 0 ≤ μ u) →
      (∑ u ∈ shiftedRoughSet (arithmeticProductWindow 1 (exp L)) (exp (b*L)), μ u)-
        ambientBuchstabUnbalancedProxy (arithmeticProductWindow 1 (exp L)) μ b ((1/2 : ℝ)-κ) L S N-
        ambientBuchstabBalancedProxy (arithmeticProductWindow 1 (exp L)) μ κ L S-
        ambientBuchstabMeshError (arithmeticProductWindow 1 (exp L)) μ b ((1/2 : ℝ)-κ) κ L S N ≤
      ∑ u ∈ (shiftedRoughSet (arithmeticProductWindow 1 (exp L)) (exp (b*L))).filter
        (fun u => (2*u+1).Prime), μ u := by
  filter_upwards [eventually_shifted_buchstab_balanced_prime hκ hκmax,
    eventually_ge_atTop (0 : ℝ)] with L hbalanced hL
  intro μ S hμ
  have hT : ∀ u ∈ arithmeticProductWindow 1 (exp L), 0 < u :=
    fun u hu => arithmetic_product_window_one_pos L hu
  have hbal : ∀ v ∈ shiftedBuchstabBalancedPairs (arithmeticProductWindow 1 (exp L))
      b ((1/2 : ℝ)-κ) L, v.2.Prime ∧ balancedPairWindow κ L v := by
    intro v hv
    have hh := mem_shifted_buchstab_balanced_pairs.mp hv
    exact hbalanced (exp (b*L)) v hh.1 hh.2.le
  have h := weighted_shifted_ambient_mesh_test_upper
    (arithmeticProductWindow 1 (exp L)) μ hb hL hN hT hμ hbal
  have heq := ambient_buchstab_tests_eq_proxy_add_error
    (arithmeticProductWindow 1 (exp L)) μ b ((1/2 : ℝ)-κ) κ L S N
  linarith
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_pair_index_of_dvd {p u : ℕ} (hd : p ∣ 2*u+1) :
    shiftedPairIndex (p,(2*u+1)/p) = u := by
  unfold shiftedPairIndex
  dsimp only
  rw [Nat.mul_div_cancel' hd]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_shifted_factor_pairs {M : Type*} [AddCommMonoid M]
    (T : Finset ℕ) (F : ℕ × ℕ → M) :
    (∑ v ∈ shiftedFactorPairs T, F v) =
      ∑ u ∈ T, ∑ p ∈ (2*u+1).divisors, F (p,(2*u+1)/p) := by
  classical
  have hprod (u : ℕ) (v : ℕ × ℕ)
      (hv : v ∈ (2*u+1).divisors.image (fun p => (p,(2*u+1)/p))) :
      v.1*v.2 = 2*u+1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hp).1
  have hd : Set.PairwiseDisjoint (↑T) (fun u =>
      (2*u+1).divisors.image (fun p => (p,(2*u+1)/p))) := by
    intro u hu w hw huw
    apply disjoint_left.mpr
    intro v hvu hvw
    have h1 := hprod u v hvu
    have h2 := hprod w v hvw
    exact huw (by omega)
  unfold shiftedFactorPairs
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro u hu
  rw [sum_image]
  intro p hp q hq hpq
  exact congrArg Prod.fst hpq
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Events
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMixedWordState :=
  PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMixedWordEdge (k : K) (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :=
  Σ i : I, Σ a : A i,
    PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n (shared i) B
      (fun d c => Δ k i d c a) (fun d c => D k i d c a)) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PhysicalMixedWordEvent : Option (V ⊕ K) →
    PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → Type _
  | none, _ => PhysicalPermutations S J ell × FullActiveSlotPermutations M
  | some (.inl _), s => CoupledGhostEvent M B s.2
  | some (.inr k), s => PhysicalMixedWordEdge n shared B A Δ D k s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalMixedWordEventFintype
    [Fintype I] [∀ i, Fintype (A i)] [∀ g p, NeZero (n g p)]
    (tag : Option (V ⊕ K)) (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :
    Fintype (PhysicalMixedWordEvent n shared B A Δ D tag s) := by
  cases tag with
  | none => dsimp [PhysicalMixedWordEvent]; infer_instance
  | some tag =>
    cases tag <;> dsimp [PhysicalMixedWordEvent, PhysicalMixedWordEdge] <;> infer_instance
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordTarget (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :
    PhysicalMixedWordEvent n shared B A Δ D tag s → PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B :=
  match tag with
  | none => fun e => ((s.1.1, physicalPermuteLabels e.1 s.1.2), fullActivePermutation e.2 s.2)
  | some (.inl _) => fun e => (s.1, coupledGhostJointEventTarget M B s.2 e)
  | some (.inr k) => fun e =>
      physicalSmallBigTarget _
        (physicalSmallBigFullTarget n (shared e.1) B
          (fun d c => Δ k e.1 d c e.2.1) (fun d c => D k e.1 d c e.2.1))
        (fun x => kbig k e.1 (productActiveMemorySplit (shared e.1) B x).1 e.2.1) s e.2.2
variable (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordWeight (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :
    PhysicalMixedWordEvent n shared B A Δ D tag s → ℝ :=
  match tag with
  | none => fun e => (Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ *
      fullActivePermutationWeight M e.2
  | some (.inl j) => fun e => coupledGhostJointEventWeight
      (fun g => physicalGhostRetention (n g) (qghost j) ρ)
      (fun g => physicalGhostTermination (n g) (qghost j) ρ)
      (fun g => physicalGhostBirth (n g) (qghost j) ρ (Vb g))
      (fun g => unrestrictedResidueWeight (μ g)) M B s.2 e
  | some (.inr k) => fun e =>
      ω e.1 (productActiveMemorySplit (shared e.1) B s.2).1 e.2.1 *
      physicalSmallBigPositiveWeight Vs (qedge k) _
        (physicalSmallBigFullWeight n (shared e.1) B
          (fun d c => Δ k e.1 d c e.2.1) (fun d c => D k e.1 d c e.2.1) μ ρ Vb)
        (fun x => kbig k e.1 (productActiveMemorySplit (shared e.1) B x).1 e.2.1) s e.2.2
end Events
end Bounty
end
section
open Finset MeasureTheory Filter
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
end Owner
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_harmonic_scale_inputs {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ U V : ℝ,
      Real.exp (b*L) ≤ U → U ≤ Real.exp L → Real.exp (b*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ)) (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
      0 < Z ∧ Z ≤ 24*U^2*V*L^88/(U*L^(-K)) ∧ |(k : ℝ)| ≤ Z ∧ 3*Z < Real.exp (4*L) := by
  filter_upwards [eventually_typeII_actual_dyadic_geometry hb hK,
    eventually_candidate_cross_scale_below_cutoff hb hK,eventually_ge_atTop (1 : ℝ)]
    with L hgeo hcut hL
  intro U V hUlo hUhi hVlo hVhi k hk j hj
  obtain ⟨hU,hV,hE,_,_,_,hscale,_⟩ := hgeo U V (U*L^(-K)) hUlo hUhi hVlo hVhi rfl
  have hpos := typeII_smooth_dyadic_scale_pos hU hV hE j
  have hupper := typeII_smooth_dyadic_scale_le hL hU hV hE (mem_range.mp hj)
  have hk' : |(k : ℝ)| ≤ (typeIIAdmissibleDeterminantBound L K : ℝ) := by
    apply abs_le.mpr
    have hh := mem_Icc.mp hk
    constructor
    · exact_mod_cast hh.1
    · exact_mod_cast hh.2
  refine ⟨hpos,hupper,?_,?_⟩
  · exact hk'.trans ((le_max_right _ _).trans
      (hscale.trans (typeII_smooth_dyadic_scale_mono_zero hU hV hE j)))
  · exact hcut U V (U*L^(-K)) _ hUlo hUhi hVlo hVhi rfl hpos hupper
end Bounty
end
section
open Finset Filter Real
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_harmonic_modulus_bound {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ k ∈ Icc
      (-(typeIIAdmissibleDeterminantBound L K : ℤ)) (typeIIAdmissibleDeterminantBound L K : ℤ),
      ((2*k.natAbs : ℕ) : ℝ) ≤ L^(K+89) := by
  filter_upwards [eventually_ge_atTop (6 : ℝ)] with L hL
  intro k hk
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hkNat : k.natAbs ≤ typeIIAdmissibleDeterminantBound L K := by
    have hh := mem_Icc.mp hk
    omega
  have hB := determinant_bound_le_three_rpow_public hL1 hK
  calc
    _ = 2*(k.natAbs : ℝ) := by push_cast; rfl
    _ ≤ 2*(3*L^(K+88)) := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hkNat).trans hB) (by norm_num)
    _ = 6*L^(K+88) := by ring
    _ ≤ L*L^(K+88) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = L^(K+89) := by
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_endpoint_phase_bounds (T F : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (ν : ℝ) (ζ : EuclideanSpace ℝ (Fin 3)),
      ‖ν‖ ≤ L^T → ‖ζ‖ ≤ L^F →
      |2*Real.pi*ν| ≤ L^(max T F+1) ∧
      ∀ i : Fin 3,
        |2*Real.pi*ν+2*Real.pi*ζ i| ≤ L^(max T F+1) ∧
        |2*Real.pi*ν-2*Real.pi*ζ i| ≤ L^(max T F+1) := by
  filter_upwards [eventually_ge_atTop (max 1 (4*Real.pi))] with L hL
  intro ν ζ hν hζ
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hLpi : 4*Real.pi ≤ L := (le_max_right _ _).trans hL
  have hν' : |ν| ≤ L^(max T F) := by
    have hn : |ν| ≤ L^T := by simpa only [Real.norm_eq_abs] using hν
    exact hn.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hζ' (i : Fin 3) : |ζ i| ≤ L^(max T F) := by
    have hz : |ζ i| ≤ ‖ζ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
    exact hz.trans (hζ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)))
  have hpi : 0 ≤ 2*Real.pi := by positivity
  have hcap : (4*Real.pi)*L^(max T F) ≤ L^(max T F+1) := by
    calc
      _ ≤ L*L^(max T F) := mul_le_mul_of_nonneg_right hLpi (by positivity)
      _ = _ := by rw [Real.rpow_add hL0,Real.rpow_one]; ring
  have hνbound : |2*Real.pi*ν| ≤ (2*Real.pi)*L^(max T F) := by
    rw [abs_mul,abs_of_nonneg hpi]
    exact mul_le_mul_of_nonneg_left hν' hpi
  refine ⟨(hνbound.trans ?_).trans hcap, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
  · intro i
    have hzbound : |2*Real.pi*ζ i| ≤ (2*Real.pi)*L^(max T F) := by
      rw [abs_mul,abs_of_nonneg hpi]
      exact mul_le_mul_of_nonneg_left (hζ' i) hpi
    constructor
    · exact ((abs_add_le _ _).trans (by linarith [hνbound,hzbound])).trans hcap
    · exact ((abs_sub _ _).trans (by linarith [hνbound,hzbound])).trans hcap
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_harmonic_energy_polynomial {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [Fintype G] (P : G → Finset ℕ) (J : ℕ)
      (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C),
      (∀ g p, p ∈ P g → p.Prime) →
      (∀ g p, p ∈ P g → Real.log (p : ℝ) ≤ L^s) →
      (J*Fintype.card G : ℕ) ≤ A*Real.log L →
      ∀ Z : ℝ, 0 < Z → 1 ≤ Z*(physicalFreeFactor C aux : ℝ) →
      3*Z < Real.exp (4*L) →
      2*((⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ)/(Z*(physicalFreeFactor C aux : ℝ)/2))*
        (1+Real.log (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ))^15 ≤
        L^(15*(max 1 s+1)+1) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (16*(5+Real.log 4+A)^15)] with L hL hcost
  intro G _ P J C aux hprime hplog hslots Z hZ hprod hcut
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : ∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp (L^s) := by
    intro g p hp
    apply (Real.log_le_iff_le_exp (by exact_mod_cast (hprime g p hp).pos)).mp
    exact hplog g p hp
  have hlog := physical_harmonic_log_bound_of_original_cutoff C aux hprime
    (Real.rpow_nonneg hL0.le _) hZ hp hprod hcut
  have hslot : L^s*((J*Fintype.card G : ℕ) : ℝ) ≤ A*L^s*Real.log L := by
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hslots (Real.rpow_nonneg hL0.le s)
  have hlog' : Real.log (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ) ≤
      Real.log 4+4*L+A*L^s*Real.log L := by linarith
  have hN : 1 ≤ (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ) := by
    have hh : 1 ≤ 3*Z*(physicalFreeFactor C aux : ℝ) := by nlinarith [hprod]
    exact hh.trans (Nat.le_ceil _)
  have hr : (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ)/(Z*(physicalFreeFactor C aux : ℝ)/2) ≤ 8 := by
    simpa only [mul_assoc] using (harmonic_ceiling_scale_bounds hprod).2.1
  exact harmonic_energy_scalar_polynomial hA hs hL hcost hN hr hlog'
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_scaled_log_sublinear {A s ε : ℝ}
    (hA : 0 ≤ A) (hs : s < 1) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, A*L^s*Real.log L ≤ ε*L := by
  have hsmall := ((isLittleO_log_rpow_atTop (sub_pos.mpr hs)).const_mul_left A).bound hε
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with L hb hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hn : A*Real.log L ≤ ε*L^(1-s) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA (Real.log_nonneg hL)),
      abs_of_nonneg (Real.rpow_nonneg hL0.le (1-s))] using hb
  calc
    _ = L^s*(A*Real.log L) := by ring
    _ ≤ L^s*(ε*L^(1-s)) := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hL0.le s)
    _ = ε*(L^s*L^(1-s)) := by ring
    _ = ε*L := by
      rw [← Real.rpow_add hL0]
      have he : s+(1-s) = (1 : ℝ) := by ring
      rw [he, Real.rpow_one]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_vertex_walk_edges
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J)) (V : Fin N → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (k : ℕ → I → ℤ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (r : PhysicalGroupResidues P groups) :
    physicalBareWalkScalar (fun g : ↥groups => V g.val) patterns
      (fun i g => C i g.val) (fun _ _ => 0) (fun _ _ _ _ _ => 1)
      (fun j => physicalRestrictedEdge (fun g => g ∈ groups) patterns C (finitePathLabels p j))
      (fun j g => finitePathMarks L p j g.val) (n + 1) *
      (physicalGroupFiniteVertexWeight groups C q k L p r : ℂ) =
    ∏ j : Fin (n + 1),
      physicalBareLabeledScalar (fun g : ↥groups => V g.val) patterns
        (fun i g => C i g.val) (fun _ => 0) (fun _ _ _ _ => 1)
        (physicalRestrictedEdge (fun g => g ∈ groups) patterns C (p j).1)
        (fun g => finitePathMarks L p j.val g.val)
        (fun g => finitePathMarks L p (j.val + 1) g.val) *
      ((physicalResidueVertexWeight
          (fun g : ↥groups => physicalPermuteLabels (p j).1.1
            (finitePathMarks L p j.val) g.val) (Real.sqrt q)
          (physicalTranslateResidues (physicalGroupResidueVector r)
            (physicalPathSelectedOffset C k L p j.castSucc)) *
        physicalResidueVertexWeight
          (fun g : ↥groups => physicalPermuteLabels (p j).1.2.1
            (finitePathMarks L p (j.val + 1)) g.val) (Real.sqrt q)
          (physicalTranslateResidues (physicalGroupResidueVector r)
            (physicalPathSelectedOffset C k L p j.succ)) : ℝ) : ℂ) := by
  rw [physical_group_finite_vertex_weight_edges groups C hq k L p r]
  rw [Complex.ofReal_prod, physicalBareWalkScalar, ← Fin.prod_univ_eq_prod_range,
    ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  simp only [finitePathLabels, dif_pos j.isLt]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Record
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalActiveDisplacement (j : Fin n)
    (s : (g : Fin N) → Fin (J + ell) → ↥(P g)) (a : PhysicalAuxLabels P (C j)) : ℤ :=
  if hs : ∀ g, Function.Injective (s g) then
    k j * (physicalD (C j) (physicalActiveMarkLabels (cut (4 * j.val + 2)) s hs) a : ℤ)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalObservedDisplacement (j : Fin n)
    (o : PhysicalMarkObservation P ell C)
    (s : (g : Fin N) → Fin (J + ell) → ↥(P g)) : ℤ :=
  if h : ∃ a : PhysicalAuxLabels P (C j), o = .inr (some ⟨j, a⟩) then
    physicalActiveDisplacement C k cut j s h.choose
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRecordDisplacement
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C)) (j : Fin n) : ℤ :=
  match r[4 * j.val + 1]?, r[4 * j.val + 2]? with
  | some s, some t => physicalObservedDisplacement C k cut j t.2.1
      (fun g => (s.2.2.2 g).1)
  | _, _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_observed_displacement_aux (j : Fin n) (a : PhysicalAuxLabels P (C j))
    (s : (g : Fin N) → Fin (J + ell) → ↥(P g)) :
    physicalObservedDisplacement C k cut j (.inr (some ⟨j, a⟩)) s =
      physicalActiveDisplacement C k cut j s a := by
  have h : ∃ b : PhysicalAuxLabels P (C j),
      (Sum.inr (some ⟨j, a⟩) : PhysicalMarkObservation P ell C) = .inr (some ⟨j, b⟩) := ⟨a, rfl⟩
  unfold physicalObservedDisplacement
  rw [dif_pos h]
  have he : h.choose = a := by
    exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (Sum.inr.inj h.choose_spec))).2).symm
  rw [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_active_displacement_encode (j : Fin n)
    (L : PhysicalMarkLists P J ell) (a : PhysicalAuxLabels P (C j)) :
    physicalActiveDisplacement C k cut j
      (fun g i => L g (physicalFullSlotIndex (cut (4 * j.val + 2) g) i)) a =
      k j * (physicalD (C j) L a : ℤ) := by
  have hL : ∀ g, Function.Injective
      (fun i => L g (physicalFullSlotIndex (cut (4 * j.val + 2) g) i)) :=
    fun g => (L g).injective.comp (physicalFullSlotIndex (cut (4 * j.val + 2) g)).injective
  simp only [physicalActiveDisplacement, dif_pos hL, physical_active_mark_labels_encode]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_record_displacement_decoded
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B)
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
    (hlen : r.length = 4 * n + 1)
    (ho : ∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.1 = o i)
    (ht : ∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.2 =
      physicalBoundedMarkEncode (cut (i + 1)) (t i))
    (a : ∀ j, PhysicalAuxLabels P (C j))
    (ha : ∀ j, o (4 * j.val + 2) = .inr (some ⟨j, a j⟩)) (j : Fin n) :
    physicalRecordDisplacement C k cut r j =
      k j * (physicalD (C j) (t (4 * j.val + 1)).1 (a j) : ℤ) := by
  have h1 : 4 * j.val + 1 < r.length := by omega
  have h2 : 4 * j.val + 2 < r.length := by omega
  unfold physicalRecordDisplacement
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  change physicalObservedDisplacement C k cut j (r.get ⟨_, h2⟩).2.1
    (fun g => ((r.get ⟨_, h1⟩).2.2.2 g).1) = _
  rw [ho _ h2, ha j, physical_observed_displacement_aux, ht _ h1]
  exact physical_active_displacement_encode C k cut j _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_coherent_selected_cumulative_offset
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B)
    (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
    (h : PhysicalFineHistoryCoherent C o t) (hlen : r.length = 4 * n + 1)
    (ho : ∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.1 = o i)
    (ht : ∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.2 =
      physicalBoundedMarkEncode (cut (i + 1)) (t i))
    (d : PhysicalSelectedData P ell C) (hd : physicalSelectedDataTest C d o t) :
    physicalSelectedCumulativeOffset C k d = Fin.partialSum (physicalRecordDisplacement C k cut r) := by
  unfold physicalSelectedCumulativeOffset
  congr 1
  funext j
  have ha : ∀ j, o (4 * j.val + 2) = .inr (some ⟨j, d.1 j⟩) :=
    fun j => (((physical_selected_data_test_iff_four C d o t).mp hd).2.2.1 j).1
  rw [physical_record_displacement_decoded C k cut o t r hlen ho ht d.1 ha j,
    physical_coherent_selected_source_marks C o t h d hd j]
end Record
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phase_star (a : ℝ) (n : ℕ) :
    star (physicalPhase a n) = physicalPhase (-a) n :=
  (physical_phase_reverse a n).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPhasedHarmonicCutoff (a b Z : ℝ) (k : ℤ) (d : ℕ) (n : ℤ) : ℂ :=
  (typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ) *
    physicalPhase a n.natAbs * physicalPhase b (n+k*(d : ℤ)).natAbs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phased_harmonic_cutoff_norm (a b Z : ℝ) (k : ℤ) (d : ℕ) (n : ℤ) :
    ‖physicalPhasedHarmonicCutoff a b Z k d n‖ =
      ‖(typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)‖ := by
  simp only [physicalPhasedHarmonicCutoff, norm_mul, physical_phase_norm, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phased_harmonic_cutoff_bound (a b Z : ℝ) (k : ℤ) (d : ℕ) (n : ℤ) :
    ‖physicalPhasedHarmonicCutoff a b Z k d n‖ ≤ 2 := by
  rw [physical_phased_harmonic_cutoff_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (typeII_harmonic_dyadic_bounds _).1]
  exact (typeII_harmonic_dyadic_bounds _).2
end Bounty
end
section
open Finset MeasureTheory Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_mellin_tail_power {r : ℝ} (hr : 0 < r) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℝ, 0 ≤ B → B ≤ L^C →
      (∫ v in {v : ℝ | L^r < ‖v‖}, ‖harmonicLogFourier v‖)*B ≤ L^(-D) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((C+D+1)/r)
  have hMr : C+D+1 < r*(M : ℝ) := by
    have hh := (div_lt_iff₀ hr).mp hM
    simpa only [mul_comm] using hh
  obtain ⟨K, hK, htail⟩ := harmonic_log_fourier_rapid_tail M
  filter_upwards [eventually_ge_atTop (max 1 K)] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hKL : K ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  intro B hB hBC
  calc
    _ ≤ (K*(L^r)^(-(M : ℝ)))*L^C :=
      mul_le_mul (htail (L^r) (one_le_rpow hL1 hr.le)) hBC hB (by positivity)
    _ ≤ (L*(L^r)^(-(M : ℝ)))*L^C := by gcongr
    _ = L^(1-r*(M : ℝ)+C) := by
      nth_rw 1 [← rpow_one L]
      rw [← rpow_mul hL0.le, ← rpow_add hL0, ← rpow_add hL0]
      congr 1
      ring
    _ ≤ L^(-D) := rpow_le_rpow_of_exponent_le hL1 (by linarith)
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_energy_le {Y : ℝ} (hY : 0 < Y)
    (S : Finset ℤ) (δ : ℤ) (F : ℕ → ℂ) :
    (∑ n ∈ S, ‖(harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) : ℂ)*F (n+δ).natAbs‖^2) ≤
      ∑ m ∈ Icc 1 ⌈4*exp 2*Y⌉₊, ‖F m‖^2 := by
  classical
  let T := S.filter (fun n => harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) ≠ 0)
  have hpos : ∀ n ∈ T, 0 < n+δ ∧ n+δ ≤ (⌈4*exp 2*Y⌉₊ : ℤ) := by
    intro n hn
    have hs := harmonic_common_cutoff_scaled_support hY (mem_filter.mp hn).2
    have hl : (0 : ℝ) < (n+δ : ℤ) := (div_pos hY (by norm_num)).trans hs.1
    have hu : ((n+δ : ℤ) : ℝ) ≤ (⌈4*exp 2*Y⌉₊ : ℝ) := hs.2.le.trans (Nat.le_ceil _)
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  calc
    _ = ∑ n ∈ T, ‖(harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) : ℂ)*F (n+δ).natAbs‖^2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hnt
      have hz : harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) = 0 := by
        by_contra hne
        exact hnt (mem_filter.mpr ⟨hn,hne⟩)
      simp only [hz, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ ∑ n ∈ T, ‖F (n+δ).natAbs‖^2 := by
      apply sum_le_sum
      intro n hn
      have hc := harmonic_common_cutoff_bounds (((n+δ : ℤ) : ℝ)/Y)
      have hb : ‖(harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) : ℂ)*F (n+δ).natAbs‖ ≤
          ‖F (n+δ).natAbs‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hc.2
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = ∑ m ∈ T.image (fun n => (n+δ).natAbs), ‖F m‖^2 :=
      sum_shift_natAbs T δ (fun m => ‖F m‖^2) (fun n hn => (hpos n hn).1.le)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        have h := shifted_natAbs_image_bounds T δ ⌈4*exp 2*Y⌉₊ hpos m hm
        exact mem_Icc.mpr ⟨h.1,h.2⟩
      · intro m hm hnot
        exact sq_nonneg _
end Bounty
end
section
open MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_harmonic_common_natural_support {Y : ℝ} (hY : 0 < Y) {n : ℕ} :
    n ∈ (harmonicCommonSupport Y).image Int.natAbs ↔
      Y/8 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4*Real.exp 2*Y := by
  constructor
  · intro hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have hmp := harmonic_common_support_positive hY hm
    have he : (m.natAbs : ℝ) = (m : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hmp.le)
    rw [he]
    exact mem_harmonic_common_support.mp hm
  · intro hn
    refine mem_image.mpr ⟨(n : ℤ), ?_, ?_⟩
    · apply mem_harmonic_common_support.mpr
      simpa only [Int.cast_natCast] using hn
    · simp only [Int.natAbs_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_natural_support_bound {Y : ℝ} (hY : 0 < Y)
    {n : ℕ} (hn : n ∈ (harmonicCommonSupport Y).image Int.natAbs) :
    0 < n ∧ n ≤ ⌈4*Real.exp 2*Y⌉₊ := by
  have hs := (mem_harmonic_common_natural_support hY).mp hn
  constructor
  · have hp : (0 : ℝ) < n := lt_of_lt_of_le (by positivity : 0 < Y/8) hs.1
    exact_mod_cast hp
  · have hb := hs.2.trans (Nat.le_ceil (4*Real.exp 2*Y))
    exact_mod_cast hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_zero_outside_natural {Y : ℝ} (hY : 0 < Y)
    {n : ℕ} (hn : n ∉ (harmonicCommonSupport Y).image Int.natAbs) :
    harmonicCommonCutoff ((n : ℝ)/Y) = 0 := by
  by_contra hne
  have hs := harmonic_common_cutoff_scaled_support hY hne
  exact hn ((mem_harmonic_common_natural_support hY).mpr ⟨hs.1.le,hs.2.le⟩)
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_window_cutoff_mellin_representation {t : ℝ} (ht : 0 < t) :
    (harmonicCommonCutoff t : ℂ) = ∫ v : ℝ,
      harmonicWindowLogFourier v*physicalMellinPhase (2*Real.pi*v) t := by
  have he := harmonic_window_log_fourier_inversion (Real.log t)
  simp only [harmonicWindowLogCutoff, Real.exp_log ht] at he
  rw [he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => mul_comm _ _)
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_schwartz_tail_polynomial (f : SchwartzMap ℝ ℂ) {r : ℝ} (hr : 0 < r)
    (K C D : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      (∫ u in {u : ℝ | L^r < ‖u‖}, ‖f u‖)*K*L^C ≤ L^(-D) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((C+D+1)/r)
  have hMr : C+D+1 < r*(M : ℝ) := by
    have hh := (div_lt_iff₀ hr).mp hM
    simpa only [mul_comm] using hh
  obtain ⟨A, hA, htail⟩ := schwartz_norm_rapid_tail f M
  filter_upwards [eventually_ge_atTop (max 1 (A*K))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hAK : A*K ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  calc
    _ ≤ (A*(L^r)^(-(M : ℝ)))*K*L^C := by
      gcongr
      exact htail (L^r) (one_le_rpow hL1 hr.le)
    _ = (A*K)*(L^r)^(-(M : ℝ))*L^C := by ring
    _ ≤ L*(L^r)^(-(M : ℝ))*L^C := by gcongr
    _ = L^(1-r*(M : ℝ)+C) := by
      nth_rw 1 [← rpow_one L]
      rw [← rpow_mul hL0.le, ← rpow_add hL0, ← rpow_add hL0]
      congr 1
      ring
    _ ≤ L^(-D) := rpow_le_rpow_of_exponent_le hL1 (by linarith)
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
section Energy
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
end Energy
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Normalization
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
  (b : PhysicalPrime P → ℝ)
  (hb : ∀ a, b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
  (hb0 : ∀ a, b a ≠ 0)
include hP hdis hk hb hb0
end Normalization
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Normalization
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (L : PhysicalMarkLists P J ell)
  (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
end Normalization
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalOriginalFineWeight
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) : ℂ :=
    (finiteEventPathWeight (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ω (fun g p => β g p / V g) retention ρ V)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p : ℂ) *
      fullMixedLedgerInducedPhase (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
        fullActiveInitialLedger (finiteEventLocalPhase (PhysicalFullLedgerEvent C k)
          (physicalFullLedgerEventTarget C k) (physicalFullLedgerEventPhase C k ω β ρ V)
          ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))) x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalOriginalFineRecord
    (cut : ℕ → Fin N → Finset (Fin J))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C) :=
    let lift : FiniteEventPath (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x, x) :=
      (finiteLedgerEventPathEquiv (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))) (fullMixedLedgerUpdate (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x) x).symm p
    let pos := (finiteEventPathMapEquiv (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (physicalSelectedFineTag n) (List.range (4 * n + 1)) (fullActiveInitialLedger x, x)).symm lift
    let r := finiteEventPathObservations (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut)
      (List.range (4 * n + 1)) (fullActiveInitialLedger x, x) pos
    r
end Fine
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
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
noncomputable def shiftedTypeIIBilinear (T : Finset ℕ) (μ α β : ℕ → ℝ) : ℝ :=
  ∑ v ∈ shiftedFactorPairs T, μ (shiftedPairIndex v) * α v.1 * β v.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIRestrict (F : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ F then f n else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIRestrict_ne_zero_iff (F : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    typeIIRestrict F f n ≠ 0 ↔ n ∈ F ∧ f n ≠ 0 := by
  by_cases hn : n ∈ F <;> simp [typeIIRestrict, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIRestrict_support_subset (F : Finset ℕ) (f : ℕ → ℝ) :
    Function.support (typeIIRestrict F f) ⊆ (F : Set ℕ) := by
  intro n hn
  exact ((typeIIRestrict_ne_zero_iff F f n).mp hn).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_typeII_bilinear_complex_cast (T : Finset ℕ) (μ α β : ℕ → ℝ) :
    (shiftedTypeIIBilinear T μ α β : ℂ) =
      ∑ v ∈ shiftedFactorPairs T, (μ (shiftedPairIndex v) : ℂ) * (α v.1 : ℂ) * (β v.2 : ℂ) := by
  simp only [shiftedTypeIIBilinear, Complex.ofReal_sum, Complex.ofReal_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIRestrict_abs_le {F : Finset ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ n ∈ F, |f n| ≤ C) (n : ℕ) :
    |typeIIRestrict F f n| ≤ C := by
  by_cases hn : n ∈ F
  · simpa only [typeIIRestrict, if_pos hn] using hf n hn
  · simpa only [typeIIRestrict, if_neg hn, abs_zero] using hC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_factor_pairs_swap (T : Finset ℕ) (v : ℕ × ℕ) :
    v.swap ∈ shiftedFactorPairs T ↔ v ∈ shiftedFactorPairs T := by
  simp only [mem_shifted_factor_pairs_iff, Prod.fst_swap, Prod.snd_swap, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_typeII_bilinear_swap (T : Finset ℕ) (μ α β : ℕ → ℝ) :
    shiftedTypeIIBilinear T μ α β = shiftedTypeIIBilinear T μ β α := by
  classical
  unfold shiftedTypeIIBilinear
  refine sum_bij' (fun v _ => v.swap) (fun v _ => v.swap) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact (shifted_factor_pairs_swap T v).mpr hv
  · intro v hv
    exact (shifted_factor_pairs_swap T v).mpr hv
  · intro v _
    exact Prod.swap_swap v
  · intro v _
    exact Prod.swap_swap v
  · intro v _
    simp only [shiftedPairIndex, Prod.fst_swap, Prod.snd_swap, mul_comm v.2 v.1]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_factor_pairs_coordinate_bounds (T : Finset ℕ) (H : ℕ)
    (hT : ∀ u ∈ T, 2*u+1 ≤ H) {v : ℕ × ℕ} (hv : v ∈ shiftedFactorPairs T) :
    v.1 ∈ Icc 1 H ∧ v.2 ∈ Icc 1 H := by
  obtain ⟨h1,h2,hu,hprod⟩ := shifted_factor_pair_properties T hv
  have hb : v.1*v.2 ≤ H := hprod ▸ hT (shiftedPairIndex v) hu
  exact ⟨mem_Icc.mpr ⟨h1,(Nat.le_mul_of_pos_right v.1 h2).trans hb⟩,
    mem_Icc.mpr ⟨h2,(Nat.le_mul_of_pos_left v.2 h1).trans hb⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientRoughTypeIIBeta (A B : ℝ) : ℕ → ℝ :=
  typeIIRestrict (primeBand A B) (fun _ => 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientBalancedTypeIIRange (κ L : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Real.exp (((1/2 : ℝ)+2*κ)*L)⌋₊).filter
    (fun n => Real.exp (((1/2 : ℝ)-2*κ)*L) ≤ (n : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_ambientBalancedTypeIIRange (κ L : ℝ) (n : ℕ) :
    n ∈ ambientBalancedTypeIIRange κ L ↔
      Real.exp (((1/2 : ℝ)-2*κ)*L) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ Real.exp (((1/2 : ℝ)+2*κ)*L) := by
  classical
  simp only [ambientBalancedTypeIIRange, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_,hupper⟩,hlower⟩
    exact ⟨hlower,(Nat.le_floor_iff (Real.exp_pos _).le).mp hupper⟩
  · rintro ⟨hlower,hupper⟩
    exact ⟨⟨Nat.cast_pos.mp ((Real.exp_pos _).trans_le hlower), Nat.le_floor hupper⟩,hlower⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_wide_window_factor_bound {L : ℝ} (hL : 0 ≤ L) {u : ℕ}
    (hu : u ∈ arithmeticProductWindow 1 (Real.exp L)) :
    Real.exp L ≤ ((2*u+1 : ℕ) : ℝ) ∧ ((2*u+1 : ℕ) : ℝ) ≤ 33*Real.exp L := by
  obtain ⟨hlo,hhi⟩ := (mem_arithmeticProductWindow_iff one_ne_zero (Real.exp L)).mp hu
  simp only [one_mul] at hlo hhi
  have hE := Real.one_le_exp hL
  push_cast
  constructor <;> nlinarith [Real.exp_pos L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_wide_window_nat_factor_bound {L : ℝ} (hL : 0 ≤ L) {u : ℕ}
    (hu : u ∈ arithmeticProductWindow 1 (Real.exp L)) :
    2*u+1 ≤ ⌊33*Real.exp L⌋₊ := Nat.le_floor (shifted_wide_window_factor_bound hL hu).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_pair_window_iff_typeII_ranges {κ L : ℝ} (hL : 0 ≤ L)
    {v : ℕ × ℕ} (hv : v ∈ shiftedFactorPairs (arithmeticProductWindow 1 (Real.exp L))) :
    balancedPairWindow κ L v ↔
      v.1 ∈ ambientBalancedTypeIIRange κ L ∧ v.2 ∈ ambientBalancedTypeIIRange κ L := by
  have hdata := shifted_factor_pair_properties _ hv
  have hprod := shifted_wide_window_factor_bound hL hdata.2.2.1
  rw [← hdata.2.2.2] at hprod
  simp only [balancedPairWindow, mem_ambientBalancedTypeIIRange]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientPrimeTypeIIAlpha (κ L S : ℝ) : ℕ → ℝ :=
  typeIIRestrict (ambientBalancedTypeIIRange κ L)
    (fun n => (if n.Prime then 1 else 0 : ℝ) - primeLogarithmicProxy L S n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientPrimeTypeIIBeta (κ L : ℝ) : ℕ → ℝ :=
  typeIIRestrict (ambientBalancedTypeIIRange κ L) (fun n => if n.Prime then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientProxyTypeIIBeta (κ L S : ℝ) : ℕ → ℝ :=
  typeIIRestrict (ambientBalancedTypeIIRange κ L) (primeLogarithmicProxy L S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_prime_proxy_error_eq_typeII {κ L : ℝ} (hL : 0 ≤ L)
    (μ : ℕ → ℝ) (S : ℝ) :
    ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L)) μ κ L S =
      shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ
        (ambientPrimeTypeIIAlpha κ L S) (ambientPrimeTypeIIBeta κ L) +
      shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ
        (ambientPrimeTypeIIAlpha κ L S) (ambientProxyTypeIIBeta κ L S) := by
  classical
  rw [shifted_typeII_bilinear_swap _ μ (ambientPrimeTypeIIAlpha κ L S)
    (ambientProxyTypeIIBeta κ L S)]
  unfold ambientPrimeProxyError shiftedBalancedPairs shiftedTypeIIBilinear
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  rw [balanced_pair_window_iff_typeII_ranges hL hv]
  unfold ambientPrimeTypeIIAlpha ambientPrimeTypeIIBeta ambientProxyTypeIIBeta typeIIRestrict
  by_cases hm : v.1 ∈ ambientBalancedTypeIIRange κ L <;>
    by_cases hn : v.2 ∈ ambientBalancedTypeIIRange κ L <;>
    simp only [hm,hn,and_self,and_false,false_and,if_true,if_false,mul_zero,zero_mul,add_zero]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_discrepancy_rough_support {γ L S : ℝ}
    (hcut : Real.sqrt L ≤ γ*L) {n : ℕ}
    (hn : roughTestIndicator γ L n - roughTestLogarithmicProxy γ L S n ≠ 0) :
    ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ) := by
  classical
  by_cases ht : exponentialRoughTest γ L n
  · intro p hp
    exact (Real.exp_le_exp.mpr hcut).trans_lt (ht p hp)
  · have hproxy : roughTestLogarithmicProxy γ L S n ≠ 0 := by
      intro hz
      exact hn (by simp only [roughTestIndicator, if_neg ht, hz, sub_self])
    exact rough_test_logarithmic_proxy_support hproxy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_test_discrepancy_rough_support {L S : ℝ} {n : ℕ}
    (hnlarge : Real.exp (Real.sqrt L) < (n : ℝ))
    (hn : (if n.Prime then 1 else 0 : ℝ) - primeLogarithmicProxy L S n ≠ 0) :
    ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ) := by
  classical
  by_cases hp : n.Prime
  · rw [hp.primeFactors]
    intro p hp'
    simpa only [mem_singleton.mp hp'] using hnlarge
  · have hproxy : primeLogarithmicProxy L S n ≠ 0 := by
      intro hz
      exact hn (by simp only [if_neg hp, hz, sub_self])
    exact (mem_filter.mp (prime_cell_proxy_ne_zero_mem hproxy)).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_typeII_restriction_properties {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : ℝ) (F : Finset ℕ) (n : ℕ),
      |typeIIRestrict F (fun m => roughTestIndicator γ L m - roughTestLogarithmicProxy γ L S m) n| ≤ 1 ∧
      (typeIIRestrict F (fun m => roughTestIndicator γ L m - roughTestLogarithmicProxy γ L S m) n ≠ 0 →
        n ∈ F ∧ ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)) := by
  filter_upwards [eventually_rough_test_proxy_cutoff hγ,
    eventually_rough_test_logarithmic_proxy_bounds hγ] with L hcut hbound
  intro S F n
  refine ⟨typeIIRestrict_abs_le zero_le_one (fun m _ => (hbound S m).2.2) n, ?_⟩
  intro hn
  obtain ⟨hnF,hnd⟩ := (typeIIRestrict_ne_zero_iff F _ n).mp hn
  exact ⟨hnF, rough_test_discrepancy_rough_support hcut hnd⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_rough_typeII_beta_properties (A B : ℝ) (n : ℕ) :
    |ambientRoughTypeIIBeta A B n| ≤ 1 ∧
      (ambientRoughTypeIIBeta A B n ≠ 0 → n ∈ primeBand A B ∧ n.Prime) := by
  refine ⟨typeIIRestrict_abs_le zero_le_one (by intros; norm_num) n, ?_⟩
  intro hn
  have hmem := ((typeIIRestrict_ne_zero_iff (primeBand A B) _ n).mp hn).1
  exact ⟨hmem,(mem_filter.mp hmem).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_prime_typeII_beta_abs_le (κ L : ℝ) (n : ℕ) :
    |ambientPrimeTypeIIBeta κ L n| ≤ 1 := by
  apply typeIIRestrict_abs_le zero_le_one
  intro m _
  split <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_balanced_typeII_coefficient_properties (S : ℝ) (hS : 0 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 → ∀ n : ℕ,
      |ambientPrimeTypeIIAlpha κ L S n| ≤ 1 ∧
      |ambientPrimeTypeIIBeta κ L n| ≤ 1 ∧
      |ambientProxyTypeIIBeta κ L S n| ≤ 1 ∧
      (ambientPrimeTypeIIAlpha κ L S n ≠ 0 →
        n ∈ ambientBalancedTypeIIRange κ L ∧
        ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := exists_prime_logarithmic_proxy_uniform_bound
    (by norm_num : (0 : ℝ) < 1/5)
  filter_upwards [hbound S hS,
    eventually_sqrt_le_dyadic_scale (by norm_num : (0 : ℝ) < 1/5) 0,
    eventually_gt_atTop (0 : ℝ)] with L hb hsqrt hL
  intro κ hκ hκmax n
  simp only [pow_zero, div_one] at hsqrt
  have hsize (m : ℕ) (hm : m ∈ ambientBalancedTypeIIRange κ L) :
      Real.exp ((1/5 : ℝ)*L) ≤ (m : ℝ) ∧ Real.exp (Real.sqrt L) < (m : ℝ) := by
    have hlo := ((mem_ambientBalancedTypeIIRange κ L m).mp hm).1
    have hexp : (1/5 : ℝ)*L < ((1/2 : ℝ)-2*κ)*L := by nlinarith
    exact ⟨(Real.exp_le_exp.mpr hexp.le).trans hlo,
      (Real.exp_lt_exp.mpr (hsqrt.trans_lt hexp)).trans_le hlo⟩
  refine ⟨typeIIRestrict_abs_le zero_le_one (fun m hm => (hb m (hsize m hm).1).2.2.2) n,
    ambient_prime_typeII_beta_abs_le κ L n, ?_, ?_⟩
  · apply typeIIRestrict_abs_le zero_le_one
    intro m hm
    have h := hb m (hsize m hm).1
    simpa only [abs_of_nonneg h.1] using h.2.1
  · intro hn
    obtain ⟨hnF,hnd⟩ := (typeIIRestrict_ne_zero_iff _ _ n).mp hn
    exact ⟨hnF, prime_test_discrepancy_rough_support (hsize n hnF).2 hnd⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientRoughCofactorRange (L a v : ℝ) : Finset ℕ :=
  (Icc 1 ⌊33*Real.exp L⌋₊).filter (fun m =>
    Real.exp ((1-v)*L) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 33*Real.exp ((1-a)*L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientRoughIntervalTypeIIAlpha (γ L S a v : ℝ) : ℕ → ℝ :=
  typeIIRestrict (ambientRoughCofactorRange L a v)
    (fun m => roughTestIndicator γ L m - roughTestLogarithmicProxy γ L S m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_rough_cofactor_range_eq_Icc (L a v : ℝ) :
    ambientRoughCofactorRange L a v =
      Icc (max 1 ⌈Real.exp ((1-v)*L)⌉₊)
        (min ⌊33*Real.exp L⌋₊ ⌊33*Real.exp ((1-a)*L)⌋₊) := by
  ext n
  simp only [ambientRoughCofactorRange, mem_filter, mem_Icc, max_le_iff, le_min_iff,
    Nat.ceil_le, Nat.le_floor_iff (by positivity : 0 ≤ 33*Real.exp ((1-a)*L))]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_balanced_typeII_range_eq_Icc (κ L : ℝ) :
    ambientBalancedTypeIIRange κ L =
      Icc (max 1 ⌈Real.exp (((1/2 : ℝ)-2*κ)*L)⌉₊) ⌊Real.exp (((1/2 : ℝ)+2*κ)*L)⌋₊ := by
  ext n
  simp only [ambientBalancedTypeIIRange, mem_filter, mem_Icc, max_le_iff, Nat.ceil_le]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_prime_band_cofactor_range {L a v : ℝ} (hL : 0 ≤ L)
    {w : ℕ × ℕ} (hw : w ∈ shiftedPrimeBandPairs (arithmeticProductWindow 1 (Real.exp L))
      (Real.exp (a*L)) (Real.exp (v*L))) :
    w.2 ∈ ambientRoughCofactorRange L a v := by
  have hdata := shifted_prime_band_pair_data _ _ _ hw
  have hfac := (mem_filter.mp hw).1
  have hcoords := shifted_factor_pairs_coordinate_bounds
    (arithmeticProductWindow 1 (Real.exp L)) ⌊33*Real.exp L⌋₊
    (fun _ hu => shifted_wide_window_nat_factor_bound hL hu) hfac
  have hband := (mem_primeBand_iff (Real.exp_pos (a*L)).le
    (Real.exp_pos (v*L)).le w.1).mp hdata.2.1
  have hprod := shifted_wide_window_factor_bound hL hdata.1
  rw [← hdata.2.2, Nat.cast_mul] at hprod
  refine mem_filter.mpr ⟨hcoords.2, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ (Real.exp_pos (v*L))).mp
    calc
      Real.exp ((1-v)*L) * Real.exp (v*L) = Real.exp L := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ (w.1 : ℝ) * (w.2 : ℝ) := hprod.1
      _ ≤ (w.2 : ℝ) * Real.exp (v*L) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hband.2.2 (Nat.cast_nonneg w.2)
  · apply (mul_le_mul_iff_right₀ (Real.exp_pos (a*L))).mp
    calc
      Real.exp (a*L) * (w.2 : ℝ) ≤ (w.1 : ℝ) * (w.2 : ℝ) :=
        mul_le_mul_of_nonneg_right hband.2.1.le (Nat.cast_nonneg w.2)
      _ ≤ 33*Real.exp L := hprod.2
      _ = Real.exp (a*L) * (33*Real.exp ((1-a)*L)) := by
        have he : Real.exp (a*L) * Real.exp ((1-a)*L) = Real.exp L := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← he]
        ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_rough_proxy_error_eq_interval_typeII {L : ℝ} (hL : 0 ≤ L)
    (μ : ℕ → ℝ) (γ S a v : ℝ) :
    ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L)) μ γ L S
      (Real.exp (a*L)) (Real.exp (v*L)) =
      shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ
        (ambientRoughIntervalTypeIIAlpha γ L S a v)
        (ambientRoughTypeIIBeta (Real.exp (a*L)) (Real.exp (v*L))) := by
  classical
  rw [shifted_typeII_bilinear_swap]
  unfold ambientRoughProxyError shiftedPrimeBandPairs shiftedTypeIIBilinear
  rw [sum_filter]
  apply sum_congr rfl
  intro w hw
  by_cases hp : w.1 ∈ primeBand (Real.exp (a*L)) (Real.exp (v*L))
  · have hm := shifted_prime_band_cofactor_range hL (mem_filter.mpr ⟨hw,hp⟩)
    simp only [if_pos hp, ambientRoughIntervalTypeIIAlpha, ambientRoughTypeIIBeta,
      typeIIRestrict, if_pos hm, mul_one]
  · simp only [if_neg hp, ambientRoughIntervalTypeIIAlpha, ambientRoughTypeIIBeta,
      typeIIRestrict, mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_rough_interval_typeII_support (γ L S a v : ℝ) :
    Function.support (ambientRoughIntervalTypeIIAlpha γ L S a v) ⊆
      {m : ℕ | 1 ≤ m ∧ m ≤ ⌊33*Real.exp L⌋₊ ∧
        Real.exp ((1-v)*L) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 33*Real.exp ((1-a)*L)} := by
  intro m hm
  have h := ((typeIIRestrict_ne_zero_iff _ _ m).mp hm).1
  exact ⟨(mem_Icc.mp (mem_filter.mp h).1).1, (mem_Icc.mp (mem_filter.mp h).1).2,
    (mem_filter.mp h).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_balanced_typeII_support (κ L S : ℝ) :
    Function.support (ambientPrimeTypeIIAlpha κ L S) ⊆ (ambientBalancedTypeIIRange κ L : Set ℕ) ∧
    Function.support (ambientPrimeTypeIIBeta κ L) ⊆ (ambientBalancedTypeIIRange κ L : Set ℕ) ∧
    Function.support (ambientProxyTypeIIBeta κ L S) ⊆ (ambientBalancedTypeIIRange κ L : Set ℕ) :=
  ⟨typeIIRestrict_support_subset _ _, typeIIRestrict_support_subset _ _, typeIIRestrict_support_subset _ _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_interval_typeII_properties {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S a v : ℝ) (m : ℕ),
      |ambientRoughIntervalTypeIIAlpha γ L S a v m| ≤ 1 ∧
      (ambientRoughIntervalTypeIIAlpha γ L S a v m ≠ 0 →
        m ∈ ambientRoughCofactorRange L a v ∧
        ∀ p ∈ m.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)) := by
  filter_upwards [eventually_rough_typeII_restriction_properties hγ] with L hL
  intro S a v m
  exact hL S (ambientRoughCofactorRange L a v) m
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Rows
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  [Fintype I] {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
  (phase : ∀ tag s, PhysicalMixedWordEvent (ell := ell) n shared B A Δ D tag s → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordRow :=
  let _ : ∀ tag s, Fintype (PhysicalMixedWordEvent (ell := ell) (V := V) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype (ell := ell) (V := V) n shared B A Δ D
  finiteLocalPhasedRow (PhysicalMixedWordEvent (ell := ell) (V := V) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig) phase
    (physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge)
end Rows
end Bounty
end
end

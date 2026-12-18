import Conjectures.Erdos.P1057.Part070

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
open Finset
open Finset
open Filter
open Finset Filter
open Filter
open Finset Filter
open Filter
open Finset Filter
open Finset Filter
open Finset
open Finset
open scoped Classical
open Finset
open scoped Classical
open Finset
open scoped Classical
open Finset
open scoped Classical
open Finset
open scoped Classical
open Finset Filter
open Finset Filter
open Finset Filter
open Finset Filter
open scoped Classical
open Finset Filter
open Finset Filter
open Finset
open scoped ComplexConjugate
open Finset
open scoped Classical InnerProductSpace
open Finset
open scoped Classical
open Finset
open scoped Classical
open Finset
open Finset
open scoped Classical
open Finset
open scoped Classical
open Finset
open scoped BigOperators InnerProductSpace
open Finset
open scoped Classical
open Finset
open scoped Classical InnerProductSpace
open Finset
open scoped Classical InnerProductSpace
open Finset MeasureTheory
open scoped Classical
open Finset MeasureTheory
open scoped Classical
open Finset MeasureTheory
open scoped Classical
open Finset
open scoped Classical
open Finset MeasureTheory
open Finset MeasureTheory
open scoped Classical
open Finset MeasureTheory
open scoped Classical
open MeasureTheory
open scoped Classical
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residual_split_envelope
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool)
    (hV : ∀ g, 0 < V g) (hZ : 0 < Z) (positions : Finset ℤ)
    (hclosure : physicalSignedHarmonicPositions (ell := ell) P probes r t Z k ⊆ positions)
    (radius : ℕ)
    (hstep : physicalOperatorStepBound P J ell
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (fun _ => k) ≤ radius)
    (s : Set ℝ) (hs : MeasurableSet s) (C : ℝ) (T E : ℝ → ℝ)
    (hT : IntegrableOn (fun v => ‖harmonicLogFourier v‖ * T v) s)
    (hE : IntegrableOn (fun v => ‖harmonicLogFourier v‖ * E v) sᶜ)
    (hcentral : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ, v ∈ s →
      ‖physicalMellinPairing V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
        (reachablePositions (physicalDyadicStarts j) radius)
        (physicalPositionMask positions (physicalDyadicSource j
          (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
        (physicalPositionMask positions
          (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
        ((2 : ℝ)^j) Z (2*Real.pi*v)‖ ≤ (2 : ℝ)^j * (C * T v))
    (htail : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ,
      ‖physicalMellinPairing V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
        (reachablePositions (physicalDyadicStarts j) radius)
        (physicalPositionMask positions (physicalDyadicSource j
          (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
        (physicalPositionMask positions
          (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
        ((2 : ℝ)^j) Z (2*Real.pi*v)‖ ≤ (2 : ℝ)^j * E v) :
    ‖physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k
      pool α β γ α' β' γ'‖ ≤
        ((positions.image (fun n => n.natAbs.log2)).card : ℝ) *
          (C * (∫ v in s, ‖harmonicLogFourier v‖ * T v) +
            ∫ v in sᶜ, ‖harmonicLogFourier v‖ * E v) := by
  have hTc : IntegrableOn (fun v => ‖harmonicLogFourier v‖ * (C * T v)) s := by
    apply (hT.const_mul C).congr
    exact Filter.Eventually.of_forall (fun v => by ring)
  have hprops := weighted_piecewise_mellin_properties hs
    (fun v => ‖harmonicLogFourier v‖) (fun v => C * T v) E hTc hE
  have hpair : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ,
      ‖physicalMellinPairing V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
        (reachablePositions (physicalDyadicStarts j) radius)
        (physicalPositionMask positions (physicalDyadicSource j
          (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
        (physicalPositionMask positions
          (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
        ((2 : ℝ)^j) Z (2*Real.pi*v)‖ ≤ (2 : ℝ)^j * (1 * s.piecewise (fun v => C * T v) E v) := by
    intro j hj
    filter_upwards [hcentral j hj, htail j hj] with v hc ht
    by_cases hv : v ∈ s
    · simpa [Set.piecewise, hv] using hc hv
    · simpa [Set.piecewise, hv] using ht
  have hp := physical_residual_common_envelope P V probes r t hrt Q h ξ a b Z k pool
    α β γ α' β' γ' hdis hprime hpool hV hZ positions hclosure radius hstep
    1 (s.piecewise (fun v => C * T v) E) hprops.1 hpair
  have he : (∫ v in s, ‖harmonicLogFourier v‖ * (C * T v)) =
      C * ∫ v in s, ‖harmonicLogFourier v‖ * T v := by
    calc
      _ = ∫ v in s, C * (‖harmonicLogFourier v‖ * T v) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun v => by ring)
      _ = _ := integral_const_mul C _
  simpa only [mul_one, hprops.2, he] using hp
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residual_finite_moment_envelope
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ n, ‖α n‖ ≤ A) (hβ : ∀ n, ‖β n‖ ≤ B) (hγ : ∀ n, ‖γ n‖ ≤ C)
    (hα' : ∀ n, ‖α' n‖ ≤ A) (hβ' : ∀ n, ‖β' n‖ ≤ B) (hγ' : ∀ n, ‖γ' n‖ ≤ C)
    (hZ : 0 < Z) (positions : Finset ℤ)
    (hclosure : physicalSignedHarmonicPositions (ell := ell) P probes r t Z k ⊆ positions)
    (R D : ℕ) (hR : 2 ≤ R) (hD : 0 < D)
    (hstep : physicalOperatorStepBound P J ell
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (fun _ => k) ≤ D)
    (hr : ∀ j ∈ positions.image (fun n => n.natAbs.log2), 2*R*D ≤ 2^j)
    (M : ℕ → ℝ) (B₀ U W : ℝ) (T E : ℝ → ℝ) (hB₀ : 0 ≤ B₀)
    (hM : ∀ j ∈ positions.image (fun n => n.natAbs.log2), 0 ≤ M j)
    (hT : ∀ᵐ v : ℝ, ‖v‖ ≤ W → 0 ≤ T v)
    (hsource : ∀ j ∈ positions.image (fun n => n.natAbs.log2),
      ∀ n ∈ physicalDyadicStarts j, ‖invariantTripleEndpoint pool α β γ n.natAbs‖ ≤ M j)
    (hblock : ∀ j ∈ positions.image (fun n => n.natAbs.log2),
      ((D : ℝ)*(M j)^2)^(1/(2*(R : ℝ))) ≤ B₀)
    (hmoment : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ, ‖v‖ ≤ W →
      (physicalRootMoment V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2)
        (fun e _ => if e % 2 = 0 then -(-(a+b)-2*Real.pi*v) else -(a+b)-2*Real.pi*v)
        (fun e _ => if e % 2 = 0 then -k else k)
        (fun e i x y aux => if e % 2 = 0 then
          (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
          else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux)
        (physicalDyadicStarts j) (2*R-1) D).re ≤ (T v)^(2*R))
    (hU : ∀ j ∈ positions.image (fun n => n.natAbs.log2),
      max 1 (2*(A*B*C*(1+Real.log (2^(j+1)+2*R*D : ℕ))^8)) ≤ U)
    (htail : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ,
      ‖physicalMellinPairing V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
        (reachablePositions (physicalDyadicStarts j) (2*R*D))
        (physicalPositionMask positions (physicalDyadicSource j
          (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
        (physicalPositionMask positions
          (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
        ((2 : ℝ)^j) Z (2*Real.pi*v)‖ ≤ (2 : ℝ)^j * E v)
    (hEnvelope : IntegrableOn (fun v => ‖harmonicLogFourier v‖ * T v) {v | ‖v‖ ≤ W})
    (hTailEnvelope : IntegrableOn (fun v => ‖harmonicLogFourier v‖ * E v) {v | ‖v‖ ≤ W}ᶜ) :
    ‖physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k
      pool α β γ α' β' γ'‖ ≤
      ((positions.image (fun n => n.natAbs.log2)).card : ℝ) *
        ((B₀ * Real.sqrt 3 * U^2) * (∫ v in {v : ℝ | ‖v‖ ≤ W}, ‖harmonicLogFourier v‖ * T v) +
          ∫ v in {v : ℝ | ‖v‖ ≤ W}ᶜ, ‖harmonicLogFourier v‖ * E v) := by
  have hstep' : physicalOperatorStepBound P J ell
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (fun _ => k) ≤ 2*R*D := by
    apply hstep.trans
    simpa only [one_mul] using Nat.mul_le_mul_right D (show 1 ≤ 2*R by omega)
  apply physical_residual_split_envelope P V probes r t hrt Q h ξ a b Z k pool
    α β γ α' β' γ' hdis hprime hpool hV hZ positions hclosure (2*R*D) hstep'
    {v | ‖v‖ ≤ W} ((isClosed_le continuous_norm continuous_const).measurableSet)
    (B₀ * Real.sqrt 3 * U^2) T E hEnvelope hTailEnvelope _ htail
  intro j hj
  filter_upwards [hT, hmoment j hj] with v hTv hmv
  intro hv
  have hp := physical_actual_dyadic_moment_bound P V probes r t hrt Q h ξ a b Z k pool
    α β γ α' β' γ' hdis hprime hpool hV hMass hA hB hC hα hβ hγ hα' hβ' hγ'
    positions j R D hR hD hstep (hr j hj) v (hM j hj) hB₀ (hTv hv) (hsource j hj) (hblock j hj) (hmv hv)
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (hTv hv)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB₀ (Real.sqrt_nonneg 3))
  exact pow_le_pow_left₀ (by positivity) (hU j hj) 2
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_index_upper {S : Finset ℤ} {A : ℝ}
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ Real.exp A) {j : ℕ}
    (hj : j ∈ S.image (fun n => n.natAbs.log2)) : (2 : ℝ)^j ≤ Real.exp A := by
  classical
  obtain ⟨n, hn, hj⟩ := mem_image.mp hj
  have hn0 := (hS n hn).1
  have hb := (Nat.log2_eq_iff (Int.natAbs_ne_zero.mpr (ne_of_gt hn0))).mp hj
  have he : (n.natAbs : ℝ) = n := by
    have hi : (n.natAbs : ℤ) = n := by rw [Int.natCast_natAbs, abs_of_pos hn0]
    calc
      (n.natAbs : ℝ) = ((n.natAbs : ℤ) : ℝ) := by simp
      _ = (n : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hi
  have hl : (2 : ℝ)^j ≤ (n.natAbs : ℝ) := by exact_mod_cast hb.1
  rw [he] at hl
  exact hl.trans (hS n hn).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_indices_card {S : Finset ℤ} {A : ℝ}
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ Real.exp A) :
    (S.image (fun n => n.natAbs.log2)).card ≤ Nat.floor (A/Real.log 2)+1 := by
  classical
  apply (card_le_card (t := range (Nat.floor (A/Real.log 2)+1)) ?_).trans
    (le_of_eq (card_range _))
  intro j hj
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^j)
    (physical_dyadic_index_upper hS hj)
  simpa only [Real.log_pow, Real.log_exp] using hl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_log_upper {j : ℕ} {A : ℝ}
    (hj : (2 : ℝ)^j ≤ Real.exp A) {n : ℤ}
    (hn : n ∈ physicalDyadicStarts j) :
    0 < n ∧ Real.log (n.natAbs : ℝ) ≤ Real.log 2 + A := by
  have hn' := mem_Ico.mp hn
  have hn0 : 0 < n := (by positivity : (0 : ℤ) < 2^j).trans_le hn'.1
  refine ⟨hn0, ?_⟩
  have he : (n.natAbs : ℝ) = n := by
    have hi : (n.natAbs : ℤ) = n := by rw [Int.natCast_natAbs, abs_of_pos hn0]
    calc
      (n.natAbs : ℝ) = ((n.natAbs : ℤ) : ℝ) := by simp
      _ = (n : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hi
  have hhi : (n.natAbs : ℝ) ≤ 2*Real.exp A := by
    rw [he]
    have hh : (n : ℝ) < (2 : ℝ)^(j+1) := by exact_mod_cast hn'.2
    rw [pow_succ] at hh
    nlinarith
  have hp : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn0.ne'
  have hl := Real.log_le_log hp hhi
  simpa only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero A),
    Real.log_exp] using hl
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_unit_allowance_le {L : ℝ} (hL : 1 ≤ L)
    (hconst : 2*(8 : ℝ)^8 ≤ L) (hlog : Real.log 3 ≤ L)
    (j radius : ℕ) (hr : radius ≤ 2^j) (hj : (2 : ℝ)^j ≤ Real.exp (6*L)) :
    max 1 (2*(1+Real.log (2^(j+1)+radius : ℕ))^8) ≤ L^9 := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hN1 : (1 : ℝ) ≤ (2^(j+1)+radius : ℕ) := by
    exact_mod_cast (Nat.succ_le_of_lt (show 0 < 2^(j+1)+radius by positivity))
  have hN : ((2^(j+1)+radius : ℕ) : ℝ) ≤ 3*Real.exp (6*L) := by
    have hr' : (radius : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast hr
    push_cast
    rw [pow_succ]
    linarith
  have hnlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hN1) hN
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hnlog
  have hbase0 : 0 ≤ 1+Real.log (2^(j+1)+radius : ℕ) := by
    linarith [Real.log_nonneg hN1]
  have hbase : 1+Real.log (2^(j+1)+radius : ℕ) ≤ 8*L := by linarith
  apply max_le
  · simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL 9)
  · calc
      2*(1+Real.log (2^(j+1)+radius : ℕ))^8 ≤ 2*(8*L)^8 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase 8) (by norm_num)
      _ = (2*(8 : ℝ)^8)*L^8 := by ring
      _ ≤ L*L^8 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hL0 _)
      _ = L^9 := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_card_le_sq {L : ℝ} (hL : 1 ≤ L)
    (hc : 6/Real.log 2+1 ≤ L) (S : Finset ℤ)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ Real.exp (6*L)) :
    ((S.image (fun n => n.natAbs.log2)).card : ℝ) ≤ L^2 := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hb : ((S.image (fun n => n.natAbs.log2)).card : ℝ) ≤
      (Nat.floor (6*L/Real.log 2) : ℝ)+1 := by
    exact_mod_cast physical_dyadic_indices_card hS
  have hf := Nat.floor_le (show 0 ≤ 6*L/Real.log 2 by positivity)
  calc
    _ ≤ 6*L/Real.log 2+1 := hb.trans (by linarith)
    _ = (6/Real.log 2)*L+1 := by ring
    _ ≤ (6/Real.log 2+1)*L := by nlinarith
    _ ≤ L*L := mul_le_mul_of_nonneg_right hc hL0
    _ = L^2 := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_prefactor_le {L U : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hN : (N : ℝ) ≤ L^2) (hU0 : 0 ≤ U) (hU : U ≤ L^9)
    (hcost : Real.exp 1*Real.sqrt 3 ≤ L) :
    (N : ℝ)*(Real.exp 1*Real.sqrt 3*U^2) ≤ L^21 := by
  have hinner := mul_le_mul hcost (pow_le_pow_left₀ hU0 hU 2) (sq_nonneg U) hL
  calc
    _ ≤ L^2*(L*(L^9)^2) :=
      mul_le_mul hN hinner (by positivity) (sq_nonneg L)
    _ = L^21 := by ring
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residual_polynomial_finite_moment
    {L : ℝ} (hL : 1 ≤ L) (hconst : 2*(8 : ℝ)^8 ≤ L)
    (hlog : Real.log 3 ≤ L) (hc : 6/Real.log 2+1 ≤ L)
    (hcost : Real.exp 1*Real.sqrt 3 ≤ L)
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (hα : ∀ n, ‖α n‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (hα' : ∀ n, ‖α' n‖ ≤ 1) (hβ' : ∀ n, ‖β' n‖ ≤ 1) (hγ' : ∀ n, ‖γ' n‖ ≤ 1)
    (hZ : 0 < Z) (positions : Finset ℤ)
    (hpositions : ∀ n ∈ positions, 0 < n ∧ (n : ℝ) ≤ Real.exp (6*L))
    (hclosure : physicalSignedHarmonicPositions (ell := ell) P probes r t Z k ⊆ positions)
    (R D : ℕ) (hR : 2 ≤ R) (hD : 0 < D)
    (hstep : physicalOperatorStepBound P J ell
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (fun _ => k) ≤ D)
    (hr : ∀ j ∈ positions.image (fun n => n.natAbs.log2), 2*R*D ≤ 2^j)
    (M : ℕ → ℝ) (W : ℝ) (T E : ℝ → ℝ)
    (hM : ∀ j ∈ positions.image (fun n => n.natAbs.log2), 0 ≤ M j)
    (hT : ∀ᵐ v : ℝ, ‖v‖ ≤ W → 0 ≤ T v)
    (hE : ∀ᵐ v : ℝ, 0 ≤ E v)
    (hsource : ∀ j ∈ positions.image (fun n => n.natAbs.log2),
      ∀ n ∈ physicalDyadicStarts j, ‖invariantTripleEndpoint pool α β γ n.natAbs‖ ≤ M j)
    (hblock : ∀ j ∈ positions.image (fun n => n.natAbs.log2),
      ((D : ℝ)*(M j)^2)^(1/(2*(R : ℝ))) ≤ Real.exp 1)
    (hmoment : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ, ‖v‖ ≤ W →
      (physicalRootMoment V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2)
        (fun e _ => if e % 2 = 0 then -(-(a+b)-2*Real.pi*v) else -(a+b)-2*Real.pi*v)
        (fun e _ => if e % 2 = 0 then -k else k)
        (fun e i x y aux => if e % 2 = 0 then
          (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
          else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux)
        (physicalDyadicStarts j) (2*R-1) D).re ≤ (T v)^(2*R))
    (htail : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ,
      ‖physicalMellinPairing V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
        (reachablePositions (physicalDyadicStarts j) (2*R*D))
        (physicalPositionMask positions (physicalDyadicSource j
          (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
        (physicalPositionMask positions
          (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
        ((2 : ℝ)^j) Z (2*Real.pi*v)‖ ≤ (2 : ℝ)^j * E v)
    (hEnvelope : IntegrableOn (fun v => ‖harmonicLogFourier v‖ * T v) {v | ‖v‖ ≤ W})
    (hTailEnvelope : IntegrableOn (fun v => ‖harmonicLogFourier v‖ * E v) {v | ‖v‖ ≤ W}ᶜ) :
    ‖physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k
      pool α β γ α' β' γ'‖ ≤
      L^21 * (∫ v in {v : ℝ | ‖v‖ ≤ W}, ‖harmonicLogFourier v‖ * T v) +
        L^2 * ∫ v in {v : ℝ | ‖v‖ ≤ W}ᶜ, ‖harmonicLogFourier v‖ * E v := by
  have hallow : ∀ j ∈ positions.image (fun n => n.natAbs.log2),
      max 1 (2*((1 : ℝ)*1*1*(1+Real.log (2^(j+1)+2*R*D : ℕ))^8)) ≤ L^9 := by
    intro j hj
    simpa only [one_mul] using physical_dyadic_unit_allowance_le hL hconst hlog j
      (2*R*D) (hr j hj) (physical_dyadic_index_upper hpositions hj)
  have hp := physical_residual_finite_moment_envelope P V probes r t hrt Q h ξ
    a b Z k pool α β γ α' β' γ' hdis hprime hpool hV hMass
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) hα hβ hγ hα' hβ' hγ' hZ positions hclosure
    R D hR hD hstep hr M (Real.exp 1) (L^9) W T E (le_of_lt (Real.exp_pos _))
    hM hT hsource hblock hmoment hallow htail hEnvelope hTailEnvelope
  have hcard := physical_dyadic_card_le_sq hL hc positions hpositions
  have hfactor := physical_raw_prefactor_le (zero_le_one.trans hL) hcard
    (pow_nonneg (zero_le_one.trans hL) 9) (le_refl (L^9)) hcost
  have hs : MeasurableSet {v : ℝ | ‖v‖ ≤ W} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hIntegral : 0 ≤ ∫ v in {v : ℝ | ‖v‖ ≤ W}, ‖harmonicLogFourier v‖ * T v := by
    apply integral_nonneg_of_ae
    filter_upwards [hT.filter_mono ae_restrict_le, ae_restrict_mem hs] with v hv hm
    exact mul_nonneg (norm_nonneg _) (hv hm)
  have hTailIntegral : 0 ≤ ∫ v in {v : ℝ | ‖v‖ ≤ W}ᶜ, ‖harmonicLogFourier v‖ * E v := by
    apply integral_nonneg_of_ae
    filter_upwards [hE.filter_mono ae_restrict_le] with v hv
    exact mul_nonneg (norm_nonneg _) hv
  apply hp.trans
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hfactor hIntegral)
    (mul_le_mul_of_nonneg_right hcard hTailIntegral)
end Bounty
open MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_residual_scalar_decay {r : ℝ} (hr : 0 < r) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      L^21 * (∫ v in {v : ℝ | ‖v‖ ≤ L^r}, ‖harmonicLogFourier v‖ * L^(-(D+23))) +
        L^2 * (∫ v in {v : ℝ | ‖v‖ ≤ L^r}ᶜ, ‖harmonicLogFourier v‖ * L^C) ≤ L^(-D) := by
  filter_upwards [eventually_harmonic_mellin_tail_power hr (C+2) (D+1),
    eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (∫ v : ℝ, ‖harmonicLogFourier v‖)]
    with L htail hL hmass
  have hL0 : 0 < L := by linarith
  have hcentral : (∫ v in {v : ℝ | ‖v‖ ≤ L^r}, ‖harmonicLogFourier v‖) ≤ L := by
    exact (setIntegral_le_integral harmonic_log_fourier_integrable.norm
      (Filter.Eventually.of_forall (fun v => norm_nonneg (harmonicLogFourier v)))).trans hmass
  have hc : L^21 * (∫ v in {v : ℝ | ‖v‖ ≤ L^r},
      ‖harmonicLogFourier v‖ * L^(-(D+23))) ≤ L^(-(D+1)) := by
    rw [integral_mul_const]
    calc
      _ ≤ L^21 * (L * L^(-(D+23))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcentral (Real.rpow_pos_of_pos hL0 _).le)
          (pow_nonneg hL0.le _)
      _ = L^(-(D+1)) := by
        calc
          _ = L^(21 : ℝ) * (L^(1 : ℝ) * L^(-(D+23))) := by
            rw [Real.rpow_ofNat, Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
            congr 1
            ring
  have heq : {v : ℝ | ‖v‖ ≤ L^r}ᶜ = {v : ℝ | L^r < ‖v‖} := by ext v; simp
  have ht : L^2 * (∫ v in {v : ℝ | ‖v‖ ≤ L^r}ᶜ,
      ‖harmonicLogFourier v‖ * L^C) ≤ L^(-(D+1)) := by
    rw [heq, integral_mul_const]
    convert htail (L^(C+2)) (Real.rpow_pos_of_pos hL0 _).le le_rfl using 1
    rw [Real.rpow_add hL0, Real.rpow_ofNat]
    ring
  calc
    _ ≤ L^(-(D+1)) + L^(-(D+1)) := add_le_add hc ht
    _ = 2 * L^(-(D+1)) := by ring
    _ ≤ L * L^(-(D+1)) :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hL0 _).le
    _ = L^(-D) := by
      calc
        _ = L^(1 : ℝ) * L^(-(D+1)) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hL0]
          congr 1
          ring
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_kernel_schur_norm {X : Type*} [Fintype X]
    (K : X → X → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ x, ∑ y, ‖K x y‖ ≤ A)
    (hcol : ∀ y, ∑ x, ‖K x y‖ ≤ A) (f : EuclideanSpace ℂ X) :
    ‖finiteKernelOperator K f‖ ≤ A*‖f‖ := by
  have h := constant_measure_schur univ K (μ := 1) zero_le_one
    (fun x _ => hrow x) (fun y _ => hcol y) f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg f))).mp
  simpa only [EuclideanSpace.norm_sq_eq, finite_kernel_operator_apply, one_mul, mul_pow] using h
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_hilbert_schur_bound {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G] [DecidableEq G] (P : G → Finset ℕ)
      (J : ℕ) (V : G → ℝ), (∀ g, v ≤ V g) →
      (∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g) →
      ∀ (I : Type) (patterns : Finset I) (C : I → G → Finset (Fin J))
        (ζ : I → ℝ) (k : I → ℤ)
        (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
        (B : I → ℝ),
        (∀ i ∈ patterns, ∀ g, (C i g).card ≤ m) →
        (∀ i ∈ patterns, 0 ≤ B i) →
        (∀ i ∈ patterns, ∀ a b aux, ‖K i a b aux‖ ≤ B i) →
        ∀ (positions : Finset ℤ) (f : EuclideanSpace ℂ (physicalCutoff P J ell positions)),
        ‖physicalHilbertOperator V patterns C q ζ k K positions f‖ ≤
          ((∑ i ∈ patterns, B i)*A^(Fintype.card G))*‖f‖ := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_operator_bounds hq0 hq1 hv ell m
  refine ⟨A, hA, ?_⟩
  intro G _ _ P J V hV hMass I patterns C ζ k K B hC hB hK positions f
  apply finite_kernel_schur_norm _
    (mul_nonneg (sum_nonneg hB) (pow_nonneg (zero_le_one.trans hA) _))
  · intro x
    rw [sum_coe_sort (physicalCutoff P J ell positions)
      (fun y => ‖physicalSymmetricKernel (fun a b => ∑ i ∈ patterns,
        physicalPatternKernel V (C i) q (ζ i) (k i) (K i) a b) x.val y‖)]
    exact (hbound G P J V hV hMass I patterns C ζ k K B hC hB hK x.val
      (physicalCutoff P J ell positions)).1
  · intro y
    rw [sum_coe_sort (physicalCutoff P J ell positions)
      (fun x => ‖physicalSymmetricKernel (fun a b => ∑ i ∈ patterns,
        physicalPatternKernel V (C i) q (ζ i) (k i) (K i) a b) x y.val‖)]
    exact (hbound G P J V hV hMass I patterns C ζ k K B hC hB hK y.val
      (physicalCutoff P J ell positions)).2
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_hilbert_polynomial {c q x : ℝ}
    (hc : 0 < c) (hq : 0 ≤ q) (hx : 0 ≤ x) (J ell : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (probes : S → Finset (Fin J)) (r t : Finset S) (hrt : Disjoint r t)
        (Q : ℕ) (h ξ : ℝ), (Q : ℝ) ≤ L^q → L^(-x) ≤ ξ →
      let P := fun g : S => candidatePBand (c*L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ ζ : RepeatedBigPrimePatternIndex (ell := ell) probes r t → ℝ,
      ∀ k : RepeatedBigPrimePatternIndex (ell := ell) probes r t → ℤ,
      ∀ (positions : Finset ℤ) (f : EuclideanSpace ℂ (physicalCutoff P J ell positions)),
      ‖physicalHilbertOperator V univ (repeatedBigPrimePatternCut probes r t) (1/2) ζ k
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ) positions f‖ ≤ L^E*‖f‖ := by
  obtain ⟨v, A₀, hv, hA₀, hinput⟩ := exists_candidate_shared_error_inputs hc J
  obtain ⟨v₁, A₁, _, hA₁, hcount⟩ := exists_candidate_shared_error_inputs hc 1
  obtain ⟨A, hA, hschur⟩ := exists_physical_hilbert_schur_bound
    (q := (1/2 : ℝ)) (by norm_num) (by norm_num) hv ell J
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨(A₀*Real.log 2+1+(4*q+2*x))+(A₁*Real.log A), by positivity, ?_⟩
  filter_upwards [hinput, hcount, eventually_ge_atTop (2 : ℝ)] with L hinput hcount hL
  intro S hS probes r t hrt Q h ξ hQ hξ P V ζ k positions f
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hξ0 : 0 < ξ := (Real.rpow_pos_of_pos hL0 (-x)).trans_le hξ
  have hslots : ((J*Fintype.card S : ℕ) : ℝ) ≤ A₀*Real.log L := by
    simpa only [Fintype.card_coe] using (hinput S hS).1
  have hcard : (Fintype.card S : ℝ) ≤ A₁*Real.log L := by
    simpa only [Nat.one_mul, Fintype.card_coe] using (hcount S hS).1
  have hp := harmonic_pattern_card_power (ell := ell) probes r t hrt hL hA₀ hslots
  have hK : ∀ i ∈ (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t)),
      ∀ a b aux, ‖physicalRootPrimeKernel P V probes r t hrt Q h ξ i a b aux‖ ≤ L^(4*q+2*x) := by
    intro i _ a b aux
    have hi := repeated_big_prime_pattern_kernel_norm_le P V probes r t hrt Q h ξ hξ0 i
      (fun g s => a g s) (fun g s => b g s) aux
    rw [physicalRootPrimeKernel, norm_mul, repeated_big_prime_pattern_weight_norm, one_mul]
    exact hi.trans (harmonic_pattern_bound_power probes r t hL1 hq hx Q hQ hξ i)
  have hs := hschur S P J V (fun g => ((hinput S hS).2 g).1) (fun _ => rfl)
    (RepeatedBigPrimePatternIndex (ell := ell) probes r t) univ
    (repeatedBigPrimePatternCut probes r t) ζ k
    (physicalRootPrimeKernel P V probes r t hrt Q h ξ) (fun _ => L^(4*q+2*x))
    (fun i _ g => by simpa only [Fintype.card_fin] using (card_le_univ (repeatedBigPrimePatternCut probes r t i g))) (fun _ _ => Real.rpow_nonneg hL0.le _) hK positions f
  have hpow : A^(Fintype.card S) ≤ L^(A₁*Real.log A) := by
    calc
      _ = Real.exp (Real.log A*(Fintype.card S : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hA)]
      _ ≤ Real.exp (Real.log A*(A₁*Real.log L)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcard hlogA)
      _ = _ := by rw [Real.rpow_def_of_pos hL0]; congr 1; ring
  have hsum : (∑ _i : RepeatedBigPrimePatternIndex (ell := ell) probes r t, L^(4*q+2*x)) ≤
      L^(A₀*Real.log 2+1+(4*q+2*x)) := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    calc
      _ ≤ L^(A₀*Real.log 2+1)*L^(4*q+2*x) :=
        mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL0.le _)
      _ = _ := (Real.rpow_add hL0 _ _).symm
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  calc
    _ ≤ L^(A₀*Real.log 2+1+(4*q+2*x))*L^(A₁*Real.log A) :=
      mul_le_mul hsum hpow (pow_nonneg (zero_le_one.trans hA) _) (Real.rpow_nonneg hL0.le _)
    _ = _ := (Real.rpow_add hL0 _ _).symm
end Bounty
open Finset
open scoped Classical InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_dyadic_absolute_bound
    {G I : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (pool : Finset ℕ) (hpool : ∀ g, P g ⊆ pool) (α β γ α' β' γ' : ℕ → ℂ)
    {A B C₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C₀)
    (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ r, ‖γ' r‖ ≤ C₀)
    (S : Finset ℤ) (j radius : ℕ) (hr : radius ≤ 2^j) (a c Z v H : ℝ) (hH : 0 ≤ H)
    (hop : ∀ f : EuclideanSpace ℂ (physicalCutoff P J ell
        (reachablePositions (physicalDyadicStarts j) radius)),
      ‖physicalHilbertOperator V patterns C q (fun i => ζ i-v) k K
        (reachablePositions (physicalDyadicStarts j) radius) f‖ ≤ H*‖f‖) :
    let f := physicalPositionMask S (physicalDyadicSource j
      (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))
    let g := physicalPositionMask S
      (fun n => physicalPhase c n.natAbs * positiveInvariantEndpoint pool α' β' γ' n)
    let U := max 1 (2*(A*B*C₀*(1+Real.log (2^(j+1)+radius : ℕ))^8))
    ‖physicalMellinPairing V patterns C q ζ k K
      (reachablePositions (physicalDyadicStarts j) radius) f g ((2 : ℝ)^j) Z v‖ ≤
      (2 : ℝ)^j*(H*U^2) := by
  dsimp only
  let positions := reachablePositions (physicalDyadicStarts j) radius
  let F := physicalEndpointVector P V J ell q positions
    (physicalMellinSource ((2 : ℝ)^j) Z v
      (physicalPositionMask S (physicalDyadicSource j
        (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))))
  let G₀ := physicalEndpointVector P V J ell q positions
    (physicalPositionMask S
      (fun n => physicalPhase c n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
  let E := A*B*C₀*Real.sqrt (2^(j+1)+radius : ℕ)*(1+Real.log (2^(j+1)+radius : ℕ))^8
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hs : ‖F‖ ≤ E := physical_raw_mellin_source_endpoint_norm P hP hprime V hV hMass
    pool hpool α β γ hA hB hC hα hβ hγ J ell hq0 hq1 S j radius hr a Z v
  have ht : ‖G₀‖ ≤ E := physical_raw_target_endpoint_norm P hP hprime V hV hMass
    pool hpool α' β' γ' hA hB hC hα' hβ' hγ' J ell hq0 hq1 S j radius hr c
  have henergy := physical_dyadic_endpoint_energy_sq j radius hr hA hB hC
  change ‖inner ℂ F (physicalHilbertOperator V patterns C q (fun i => ζ i-v) k K positions G₀)‖ ≤ _
  calc
    _ ≤ ‖F‖*‖physicalHilbertOperator V patterns C q (fun i => ζ i-v) k K positions G₀‖ :=
      norm_inner_le_norm _ _
    _ ≤ E*(H*E) := mul_le_mul hs
      ((hop G₀).trans (mul_le_mul_of_nonneg_left ht hH)) (norm_nonneg _) hE
    _ = H*E^2 := by ring
    _ ≤ H*((2 : ℝ)^j*(max 1 (2*(A*B*C₀*(1+Real.log (2^(j+1)+radius : ℕ))^8)))^2) :=
      mul_le_mul_of_nonneg_left henergy hH
    _ = _ := by ring
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_dyadic_absolute_envelope {c q x : ℝ}
    (hc : 0 < c) (hq : 0 ≤ q) (hx : 0 ≤ x) (J ell : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (probes : S → Finset (Fin J)) (r t : Finset S) (hrt : Disjoint r t)
        (Q : ℕ) (h ξ : ℝ), (Q : ℝ) ≤ L^q → L^(-x) ≤ ξ →
      let P := fun g : S => candidatePBand (c*L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (pool : Finset ℕ), (∀ g, P g ⊆ pool) →
      ∀ (α β γ α' β' γ' : ℕ → ℂ),
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      (∀ n, ‖α' n‖ ≤ 1) → (∀ n, ‖β' n‖ ≤ 1) → (∀ n, ‖γ' n‖ ≤ 1) →
      ∀ (positions : Finset ℤ) (i radius : ℕ), radius ≤ 2^i →
      (2 : ℝ)^i ≤ Real.exp (6*L) →
      ∀ (ζ a a' Z v : ℝ) (k : ℤ),
      ‖physicalMellinPairing (ell := ell) V univ (repeatedBigPrimePatternCut probes r t) (1/2)
        (fun _ => ζ) (fun _ => k) (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
        (reachablePositions (physicalDyadicStarts i) radius)
        (physicalPositionMask positions (physicalDyadicSource i
          (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n)))
        (physicalPositionMask positions
          (fun n => physicalPhase a' n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
        ((2 : ℝ)^i) Z (2*Real.pi*v)‖ ≤ (2 : ℝ)^i*L^E := by
  obtain ⟨E₀, hE₀, hop⟩ := exists_candidate_hilbert_polynomial hc hq hx J ell
  obtain ⟨v₀, A, hv₀, _, hinput⟩ := exists_candidate_shared_error_inputs hc J
  refine ⟨E₀+18, by linarith, ?_⟩
  filter_upwards [hop, hinput, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2*(8 : ℝ)^8), eventually_ge_atTop (Real.log 3)]
    with L hop hinput hL hconst hlog
  intro S hS probes r t hrt Q h ξ hQ hξ P V pool hpool α β γ α' β' γ'
    hα hβ hγ hα' hβ' hγ' positions i radius hr hi ζ a a' Z v k
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hdis : Pairwise (fun g h => Disjoint (P g) (P h)) := by
    intro g g' hgg'
    exact pairwise_disjoint_dyadicPrimeBand (mul_nonneg hc.le hL0.le)
      (by norm_num : (0 : ℝ) ≤ 3/2) (by norm_num : (9/5 : ℝ) ≤ 2*(3/2))
      (Subtype.val_injective.ne hgg')
  have hprime : ∀ g p, p ∈ P g → p.Prime := by
    intro g p hp
    exact ((hinput S hS).2 g).2 p hp |>.1
  have hV : ∀ g, 0 < V g := fun g => hv₀.trans_le ((hinput S hS).2 g).1
  have hb := physical_raw_dyadic_absolute_bound (ell := ell) P hdis hprime V hV (fun _ => rfl)
    univ (repeatedBigPrimePatternCut probes r t) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) (fun _ => ζ) (fun _ => k)
    (physicalRootPrimeKernel P V probes r t hrt Q h ξ) pool hpool α β γ α' β' γ'
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    hα hβ hγ hα' hβ' hγ' positions i radius hr a a' Z (2*Real.pi*v) (L^E₀)
    (Real.rpow_nonneg hL0.le _)
    (hop S hS probes r t hrt Q h ξ hQ hξ (fun _ => ζ-2*Real.pi*v) (fun _ => k) _)
  dsimp only at hb
  simp only [one_mul] at hb
  have hU := physical_dyadic_unit_allowance_le hL hconst hlog i radius hr hi
  apply hb.trans
  calc
    _ ≤ (2 : ℝ)^i*(L^E₀*(L^9)^2) := by gcongr
    _ = (2 : ℝ)^i*L^(E₀+18) := by
      rw [show (L^9)^2 = L^18 by ring, ← Real.rpow_natCast L 18, ← Real.rpow_add hL0]
      norm_num
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_rough_exp {W : ℝ} (hW : 1 < W)
    (pool : Finset ℕ) (α β γ : ℕ → ℂ) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (hαrough : ∀ m, ¬ (∀ p : ℕ, p ∈ m.primeFactors → W ≤ (p : ℝ)) → α m = 0)
    (hβrough : ∀ m, ¬ (∀ p : ℕ, p ∈ m.primeFactors → W ≤ (p : ℝ)) → β m = 0)
    {n : ℕ} (hn : n ≠ 0) :
    ‖invariantTripleEndpoint pool α β γ n‖ ≤
      A*B*C*Real.exp (2*(Real.log 2*Real.log n/Real.log W)) := by
  have hb := endpoint_triple_convolution_rough_exp hW α β γ hA hB hC
    hα hβ hγ hαrough hβrough (primePoolFreePart_ne_zero pool hn)
  apply hb.trans
  have hpos : (0 : ℝ) < primePoolFreePart pool n := by
    exact_mod_cast Nat.pos_of_ne_zero (primePoolFreePart_ne_zero pool hn)
  have hle : (primePoolFreePart pool n : ℝ) ≤ n := by
    exact_mod_cast (Nat.div_le_self n (primePoolPart pool n))
  have hlog := Real.log_le_log hpos hle
  have hlogW : 0 ≤ Real.log W := (Real.log_pos hW).le
  gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_sqrt_bound {L C : ℝ} (hL : 0 < L)
    (pool : Finset ℕ) (α β γ : ℕ → ℂ)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ p, ‖β p‖ ≤ 1) (hγ : ∀ r, ‖γ r‖ ≤ 1)
    (hαrough : ∀ m, ¬ (∀ p : ℕ, p ∈ m.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → α m = 0)
    (hβrough : ∀ m, ¬ (∀ p : ℕ, p ∈ m.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → β m = 0)
    {n : ℕ} (hn : n ≠ 0) (hlog : Real.log n ≤ C*L) :
    ‖invariantTripleEndpoint pool α β γ n‖ ≤ Real.exp ((2*Real.log 2*C)*Real.sqrt L) := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hb := invariant_triple_endpoint_rough_exp (Real.one_lt_exp_iff.mpr hs)
    pool α β γ zero_le_one zero_le_one zero_le_one hα hβ hγ hαrough hβrough hn
  simp only [one_mul, Real.log_exp] at hb
  apply hb.trans
  apply Real.exp_le_exp.mpr
  have hratio : Real.log n/Real.sqrt L ≤ C*Real.sqrt L := by
    apply (div_le_iff₀ hs).mpr
    calc
      Real.log n ≤ C*L := hlog
      _ = C*Real.sqrt L*Real.sqrt L := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hL.le]
  have hh := mul_le_mul_of_nonneg_left hratio (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [← mul_div_assoc] at hh
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_dyadic_sqrt_bound {L a : ℝ} (hL : 0 < L)
    (hlogL : Real.log 2 ≤ L) (pool : Finset ℕ) (α β γ : ℕ → ℂ)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ p, ‖β p‖ ≤ 1) (hγ : ∀ r, ‖γ r‖ ≤ 1)
    (hαrough : ∀ m, ¬ (∀ p : ℕ, p ∈ m.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → α m = 0)
    (hβrough : ∀ m, ¬ (∀ p : ℕ, p ∈ m.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → β m = 0)
    {j : ℕ} (hj : (2 : ℝ)^j ≤ Real.exp (a*L)) {n : ℤ}
    (hn : n ∈ physicalDyadicStarts j) :
    ‖invariantTripleEndpoint pool α β γ n.natAbs‖ ≤
      Real.exp ((2*Real.log 2*(a+1))*Real.sqrt L) := by
  obtain ⟨hn0, hlog⟩ := physical_dyadic_log_upper hj hn
  apply invariant_triple_endpoint_sqrt_bound hL pool α β γ hα hβ hγ hαrough hβrough
    (Int.natAbs_ne_zero.mpr hn0.ne')
  linarith
end Bounty
open Finset Filter MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_residual_of_central_moment {c b K q x η : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K)
    (hq : 0 ≤ q) (hx : 0 ≤ x) (hη : 0 < η) (J ell : ℕ) (F : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (probes : S → Finset (Fin J)) (r t : Finset S)
        (hrt : Disjoint r t) (Q : ℕ) (h ξ a a' : ℝ),
      (Q : ℝ) ≤ L^q → L^(-x) ≤ ξ →
      ∀ U W : ℝ, Real.exp (b*L) ≤ U → U ≤ Real.exp L →
        Real.exp (b*L) ≤ W → W ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      let P := fun g : S => candidatePBand (c*L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1/(p : ℝ)
      let Z := typeIISmoothDyadicScale U W (U*L^(-K)) j
      let R := Nat.ceil (L^(13/25 : ℝ))
      let D := max 1 (physicalOperatorStepBound P J ell
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (fun _ => k))
      let positions := physicalSignedHarmonicPositions (ell := ell) P probes r t Z k
      ∀ (pool : Finset ℕ), (∀ g, P g ⊆ pool) →
      ∀ (α β γ α' β' γ' : ℕ → ℂ),
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      (∀ n, ‖α' n‖ ≤ 1) → (∀ n, ‖β' n‖ ≤ 1) → (∀ n, ‖γ' n‖ ≤ 1) →
      (∀ n, ¬ (∀ p : ℕ, p ∈ n.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → α n = 0) →
      (∀ n, ¬ (∀ p : ℕ, p ∈ n.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → β n = 0) →
      (∀ i ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ, ‖v‖ ≤ L^η →
        (physicalRootMoment V
          (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
          (repeatedBigPrimePatternCut probes r t) (1/2)
          (fun e _ => if e % 2 = 0 then -(-(a+a')-2*Real.pi*v) else -(a+a')-2*Real.pi*v)
          (fun e _ => if e % 2 = 0 then -k else k)
          (fun e i x y aux => if e % 2 = 0 then
            (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
            else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux)
          (physicalDyadicStarts i) (2*R-1) D).re ≤ (L^(-(F+23)))^(2*R)) →
      ‖physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ
        a a' Z k pool α β γ α' β' γ'‖ ≤
        L^(-F) := by
  obtain ⟨E, _, hop⟩ := exists_candidate_dyadic_absolute_envelope hc hq hx J ell
  obtain ⟨v₀, A, hv₀, _, hinput⟩ := exists_candidate_shared_error_inputs hc J
  filter_upwards [hinput, hop, eventually_physical_residual_scalar_decay hη E F,
    eventually_actual_raw_dyadic_radius hc hb hK J,
    eventually_actual_raw_block_cost hc hK J,
    eventually_actual_harmonic_positions_bounds hc hb hK J,
    eventually_actual_harmonic_scale_inputs hb hK,
    eventually_raw_moment_at_least_two,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*(8 : ℝ)^8),
    eventually_ge_atTop (Real.log 3), eventually_ge_atTop (6/Real.log 2+1),
    eventually_ge_atTop (Real.exp 1*Real.sqrt 3), eventually_ge_atTop (Real.log 2)]
    with L hinput hop hdecay hradius hblock hpositions hscale hR hL hconst hlog hcard hcost hlog2
  intro S hS probes r t hrt Q h ξ a a' hQ hξ U W hUlo hUhi hWlo hWhi k hk j hj
    P V Z R D positions pool hpool α β γ α' β' γ' hα hβ hγ hα' hβ' hγ'
    hαrough hβrough hmoment
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hdis : Pairwise (fun g h => Disjoint (P g) (P h)) := by
    intro g g' hgg'
    exact pairwise_disjoint_dyadicPrimeBand (mul_nonneg hc.le hL0.le)
      (by norm_num : (0 : ℝ) ≤ 3/2) (by norm_num : (9/5 : ℝ) ≤ 2*(3/2))
      (Subtype.val_injective.ne hgg')
  have hprime : ∀ g p, p ∈ P g → p.Prime := by
    intro g p hp
    exact ((hinput S hS).2 g).2 p hp |>.1
  have hV : ∀ g, 0 < V g := fun g => hv₀.trans_le ((hinput S hS).2 g).1
  have hpos : ∀ n ∈ positions, 0 < n ∧ (n : ℝ) ≤ Real.exp (6*L) :=
    hpositions S hS ell probes r t U W hUlo hUhi hWlo hWhi k hk j hj
  have hD : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hZ : 0 < Z := (hscale U W hUlo hUhi hWlo hWhi k hk j hj).1
  apply le_trans (physical_residual_polynomial_finite_moment hL hconst hlog hcard hcost
    P V probes r t hrt Q h ξ a a' Z k pool α β γ α' β' γ'
    hdis hprime hpool hV (fun _ => rfl) hα hβ hγ hα' hβ' hγ' hZ positions hpos
    (Subset.refl _) R D hR hD (le_max_right _ _)
    (hradius S hS ell probes r t U W hUlo hUhi hWlo hWhi k hk j hj)
    (fun _ => Real.exp ((14*Real.log 2)*Real.sqrt L)) (L^η)
    (fun _ => L^(-(F+23))) (fun _ => L^E)
    (fun _ _ => (Real.exp_pos _).le)
    (Eventually.of_forall (fun _ _ => (Real.rpow_pos_of_pos hL0 _).le))
    (Eventually.of_forall (fun _ => (Real.rpow_pos_of_pos hL0 _).le))
    ?_ (fun _ _ => hblock S hS ell probes r t k hk) hmoment ?_
    (harmonic_log_fourier_integrable.norm.mul_const _).integrableOn
    (harmonic_log_fourier_integrable.norm.mul_const _).integrableOn) hdecay
  · intro i hi n hn
    have he : 2*Real.log 2*((6 : ℝ)+1) = 14*Real.log 2 := by ring
    simpa only [he] using invariant_triple_endpoint_dyadic_sqrt_bound hL0 hlog2
      pool α β γ hα hβ hγ hαrough hβrough (physical_dyadic_index_upper hpos hi) hn
  · intro i hi
    apply Eventually.of_forall
    intro v
    exact hop S hS probes r t hrt Q h ξ hQ hξ pool hpool
      α β γ α' β' γ' hα hβ hγ hα' hβ' hγ' positions i (2*R*D)
      (hradius S hS ell probes r t U W hUlo hUhi hWlo hWhi k hk j hj i hi)
      (physical_dyadic_index_upper hpos hi) (-(a+a')) (-a) a' Z v k
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalCentralHarmonicMoment
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ a a' Z : ℝ) (k : ℤ)
    (L η F : ℝ) : Prop :=
  let R := Nat.ceil (L^(13/25 : ℝ))
  let D := max 1 (physicalOperatorStepBound P J ell
    (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
    (repeatedBigPrimePatternCut probes r t) (fun _ => k))
  let positions := physicalSignedHarmonicPositions (ell := ell) P probes r t Z k
  ∀ i ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ, ‖v‖ ≤ L^η →
    (physicalRootMoment V
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (1/2)
      (fun e _ => if e % 2 = 0 then -(-(a+a')-2*Real.pi*v) else -(a+a')-2*Real.pi*v)
      (fun e _ => if e % 2 = 0 then -k else k)
      (fun e i x y aux => if e % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
        else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux)
      (physicalDyadicStarts i) (2*R-1) D).re ≤ (L^(-(F+23)))^(2*R)
end Bounty
open Finset
open scoped Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_harmonic_isolation :
    (∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())),
        (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux : ℂ) *
          physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inl ()) aux a b Z k pool α β γ α' β' γ') =
      physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k pool α β γ α' β' γ' -
      (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t i),
        (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t i) aux : ℂ) *
          physicalPositiveHarmonicDifference P V probes r t hrt Q h ξ i aux a b Z k pool α β γ α' β' γ') -
      (∑ ab : RepeatedBigPrimePatternPair (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inr ab)),
        (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inr ab)) aux : ℂ) *
          physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inr ab) aux a b Z k pool α β γ α' β' γ') := by
  rw [physical_harmonic_residual_decomposition]
  ring
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_auxiliary_average
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J)) (r t : Finset G)
    (F : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) → ℂ)
    (aux0 : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ()))) :
    (∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())),
      (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux : ℂ) * F aux) =
      F aux0 := by
  have : Subsingleton (PhysicalAuxLabels P
      (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ()))) := by
    change Subsingleton (PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    infer_instance
  let : Unique (PhysicalAuxLabels P
      (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ()))) :=
    ⟨⟨aux0⟩, fun _ => Subsingleton.elim _ _⟩
  rw [Fintype.sum_unique]
  change (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux0 : ℂ) * F aux0 = F aux0
  have hm : physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux0 = 1 := by
    exact physical_aux_mass_empty V aux0
  simp only [hm, Complex.ofReal_one, one_mul]
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_group_marked_average_const {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (n : ℤ) (c : ℂ) :
    (markedDivisorWeight univ P q V t n : ℂ) *
      groupMarkedAverage P t n (fun _ => c) =
        (markedDivisorWeight univ P q V t n : ℂ) * c := by
  rw [← weighted_group_marked_sum_eq_average]
  simp only [weightedGroupMarkedSum, sum_const, card_univ, nsmul_eq_mul,
    marked_divisor_weight_eq_fiber_mass, Nat.card_eq_fintype_card]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_group_marked_pair_average_const {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (n m : ℤ) (c : ℂ) :
    (markedDivisorWeight univ P q V t n : ℂ) *
      (markedDivisorWeight univ P q V t m : ℂ) *
      groupMarkedAverage P t n (fun _ => groupMarkedAverage P t m (fun _ => c)) =
        (markedDivisorWeight univ P q V t n : ℂ) *
          (markedDivisorWeight univ P q V t m : ℂ) * c := by
  calc
    _ = (markedDivisorWeight univ P q V t m : ℂ) *
        ((markedDivisorWeight univ P q V t n : ℂ) *
          groupMarkedAverage P t n (fun _ => groupMarkedAverage P t m (fun _ => c))) := by ring
    _ = (markedDivisorWeight univ P q V t m : ℂ) *
        ((markedDivisorWeight univ P q V t n : ℂ) * groupMarkedAverage P t m (fun _ => c)) := by
      rw [weighted_group_marked_average_const]
    _ = (markedDivisorWeight univ P q V t n : ℂ) *
        ((markedDivisorWeight univ P q V t m : ℂ) * groupMarkedAverage P t m (fun _ => c)) := by ring
    _ = _ := by rw [weighted_group_marked_average_const]; ring
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_group_marked_average
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())))
    (a b : ℝ) (w z : ℕ) :
    groupMarkedAverage P (fun _ => ell) (w : ℤ) (fun u =>
      groupMarkedAverage P (fun _ => ell) (z : ℤ)
        (physicalFreePrimePairCoefficient P V probes r t hrt Q h ξ (.inl ()) aux a b w z u)) =
    groupMarkedAverage P (fun _ => ell) (w : ℤ) (fun _ =>
      groupMarkedAverage P (fun _ => ell) (z : ℤ)
        (fun _ => physicalPhase a w * physicalPhase b z)) := by
  apply congrArg (groupMarkedAverage P (fun _ => ell) (w : ℤ))
  funext u
  apply congrArg (groupMarkedAverage P (fun _ => ell) (z : ℤ))
  funext v
  exact (by
    have hd : physicalFreeFactor (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux = 1 :=
      physical_free_factor_empty aux
    change 1 * 1 * physicalPhase a w * physicalPhase b z *
      physicalPhase (-(a+b))
        (physicalFreeFactor (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux) = _
    rw [hd]
    have he : physicalPhase (-(a+b)) 1 = 1 := by simp [physicalPhase]
    rw [he]
    ring
  )
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_harmonic_main_eq_marked_sum
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())))
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ) :
    physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inl ()) aux
      a b Z k pool α β γ α' β' γ' =
      ∑ n ∈ harmonicPositiveSupport Z k 1,
        ((typeIIHarmonicDyadic ((n : ℝ)/Z) : ℂ)/(n : ℂ)) *
          star (invariantTripleEndpoint pool α β γ n.natAbs) *
          invariantTripleEndpoint pool α' β' γ' (n+k).natAbs *
          ((markedDivisorWeight univ P (1/2) V (fun _ => ell) (n.natAbs : ℤ) *
            markedDivisorWeight univ P (1/2) V (fun _ => ell) ((n+k).natAbs : ℤ) : ℝ) : ℂ) *
          (physicalPhase a n.natAbs * physicalPhase b (n+k).natAbs) := by
  have hd : physicalFreeFactor (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux = 1 :=
    physical_free_factor_empty aux
  unfold physicalFreePositiveHarmonicMain
  dsimp only
  rw [hd]
  simp only [repeatedBigPrimePatternCut, card_empty, Nat.add_zero,
    Nat.cast_one, mul_one]
  apply sum_congr rfl
  intro n _hn
  rw [physical_raw_group_marked_average P V probes r t hrt Q h ξ aux a b n.natAbs (n+k).natAbs]
  simp only [Complex.ofReal_mul]
  simpa only [mul_assoc] using congrArg
    (fun z => (((typeIIHarmonicDyadic ((n : ℝ)/Z) : ℂ)/(n : ℂ)) *
      star (invariantTripleEndpoint pool α β γ n.natAbs) *
      invariantTripleEndpoint pool α' β' γ' (n+k).natAbs) * z)
    (weighted_group_marked_pair_average_const P (1/2) V (fun _ => ell)
      (n.natAbs : ℤ) ((n+k).natAbs : ℤ) (physicalPhase a n.natAbs * physicalPhase b (n+k).natAbs))
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_harmonic_cast_summand (Z : ℝ) (F : ℕ → ℂ)
    {n : ℤ} (hn : 0 ≤ n) :
    ((typeIIHarmonicDyadic ((n : ℝ)/Z) : ℂ)/(n : ℂ)) * F n.natAbs =
      ((typeIIHarmonicDyadic ((n.natAbs : ℝ)/Z) : ℂ)/(n.natAbs : ℂ)) * F n.natAbs := by
  have he : (n.natAbs : ℤ) = n := by
    simpa only [abs_of_nonneg hn] using Int.natCast_natAbs n
  have hr := congrArg (fun z : ℤ => (z : ℝ)) he
  have hc := congrArg (fun z : ℤ => (z : ℂ)) he
  simp only [Int.cast_natCast] at hr hc
  rw [hr, hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_harmonic_sum_eq_active {Z : ℝ} (hZ : 0 < Z) (k : ℤ)
    (B : ℕ) (F : ℕ → ℂ)
    (hbound : ∀ n ∈ harmonicPositiveSupport Z k 1, F n.natAbs ≠ 0 → n.natAbs ≤ B) :
    (∑ n ∈ harmonicPositiveSupport Z k 1,
      ((typeIIHarmonicDyadic ((n : ℝ)/Z) : ℂ)/(n : ℂ)) * F n.natAbs) =
      ∑ z ∈ typeIIActiveCrossZ Z k (Icc 0 B),
        ((typeIIHarmonicDyadic ((z : ℝ)/Z) : ℂ)/(z : ℂ)) * F z := by
  classical
  apply sum_bij_ne_zero (fun n _ _ => n.natAbs)
  · intro n hn hne
    have hs := mem_harmonic_positive_support hn
    have he : (n.natAbs : ℤ) = n := by
      simpa only [abs_of_nonneg hs.1.le] using Int.natCast_natAbs n
    have hr := congrArg (fun z : ℤ => (z : ℝ)) he
    simp only [Int.cast_natCast] at hr
    have hF : F n.natAbs ≠ 0 := by
      intro hz
      exact hne (by rw [hz, mul_zero])
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, hbound n hn hF⟩, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · have hp : (0 : ℤ) < (n.natAbs : ℤ) := by simpa only [he] using hs.1
      exact_mod_cast hp
    · simpa only [he, Nat.cast_one, mul_one] using hs.2.2.2
    · simpa only [hr, Nat.cast_one, mul_one] using hs.2.2.1
  · intro n hn _ m hm _ he
    have hn0 := (mem_harmonic_positive_support hn).1.le
    have hm0 := (mem_harmonic_positive_support hm).1.le
    have hcast := congrArg (fun z : ℕ => (z : ℤ)) he
    simpa only [Int.natCast_natAbs, abs_of_nonneg hn0, abs_of_nonneg hm0] using hcast
  · intro z hz hne
    obtain ⟨hzB, hzpos, hwpos, hzupper⟩ := mem_filter.mp hz
    have hpsi : typeIIHarmonicDyadic ((z : ℝ)/Z) ≠ 0 := by
      intro hzero
      exact hne (by simp only [hzero, Complex.ofReal_zero, zero_div, zero_mul])
    have hs := typeII_harmonic_dyadic_support hpsi
    have hlo : Z/2 < (z : ℝ) := by
      have hh := (lt_div_iff₀ hZ).mp hs.1
      linarith
    have hzH : (z : ℤ) ∈ harmonicPositiveSupport Z k 1 := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ?_, ?_⟩
      · apply Int.le_floor.mpr
        simpa only [Int.cast_natCast, Nat.cast_one, mul_one] using hzupper
      · simpa only [Int.cast_natCast, Nat.cast_one, mul_one] using hlo
      · simpa only [Nat.cast_one, mul_one] using hwpos
    refine ⟨(z : ℤ), hzH, ?_, by simp⟩
    simpa only [Int.cast_natCast, Int.natAbs_natCast] using hne
  · intro n hn _
    exact positive_harmonic_cast_summand Z F (mem_harmonic_positive_support hn).1.le
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cross_pair_nonzero_bounds
    (M H : Finset ℕ) (A : ℕ → ℂ) (W : ℕ → ℝ) (B : ℕ → ℂ)
    (ρ ξ₁ ξ₂ ξ₃ : ℝ) (z w : ℕ)
    (hne : typeIICrossPairCoefficient M H A W B ρ ξ₁ ξ₂ ξ₃ z w ≠ 0) :
    z ≤ M.sup id * H.sup id ∧ w ≤ M.sup id * H.sup id := by
  classical
  unfold typeIICrossPairCoefficient at hne
  obtain ⟨m, hm, hne⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨h', hh', hne⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨m', hm', hne⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨h, hh, hne⟩ := exists_ne_zero_of_sum_ne_zero hne
  have he : m'*h=z ∧ m*h'=w := by
    by_contra hz
    exact hne (if_neg hz)
  constructor
  · rw [← he.1]
    exact Nat.mul_le_mul (le_sup (f := id) hm') (le_sup (f := id) hh)
  · rw [← he.2]
    exact Nat.mul_le_mul (le_sup (f := id) hm) (le_sup (f := id) hh')
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phase_eq_typeIIPhase (a : ℝ) (n : ℕ) :
    physicalPhase a n = typeIIPhase a n := by
  unfold physicalPhase typeIIPhase
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRawNaturalCoefficient
    {G : Type*} [Fintype G] (P : G → Finset ℕ) (V : G → ℝ) (ell : ℕ)
    (a b : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ) (z : ℕ) : ℂ :=
  typeIIPhase a z * typeIIPhase b ((z : ℤ)+k).toNat *
    star (invariantTripleEndpoint pool α β γ z) *
    invariantTripleEndpoint pool α' β' γ' ((z : ℤ)+k).toNat *
    (markedDivisorWeight univ P (1/2) V (fun _ => ell) (z : ℤ) : ℂ) *
    (markedDivisorWeight univ P (1/2) V (fun _ => ell) (((z : ℤ)+k).toNat : ℤ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_harmonic_main_eq_natural_sum
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())))
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hZ : 0 < Z) (B : ℕ)
    (hbound : ∀ n ∈ harmonicPositiveSupport Z k 1,
      physicalRawNaturalCoefficient P V ell a b k pool α β γ α' β' γ' n.natAbs ≠ 0 → n.natAbs ≤ B) :
    physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inl ()) aux
      a b Z k pool α β γ α' β' γ' =
      ∑ z ∈ typeIIActiveCrossZ Z k (Icc 0 B),
        ((typeIIHarmonicDyadic ((z : ℝ)/Z) : ℂ)/(z : ℂ)) *
          physicalRawNaturalCoefficient P V ell a b k pool α β γ α' β' γ' z := by
  rw [physical_raw_harmonic_main_eq_marked_sum]
  trans ∑ n ∈ harmonicPositiveSupport Z k 1,
    ((typeIIHarmonicDyadic ((n : ℝ)/Z) : ℂ)/(n : ℂ)) *
      physicalRawNaturalCoefficient P V ell a b k pool α β γ α' β' γ' n.natAbs
  · apply sum_congr rfl
    intro n hn
    have hs := mem_harmonic_positive_support hn
    have hncast : (n.natAbs : ℤ) = n := by
      simpa only [abs_of_nonneg hs.1.le] using Int.natCast_natAbs n
    have htpos : 0 ≤ n+k := by simpa only [Nat.cast_one, mul_one] using hs.2.2.2.le
    have htnat : ((n.natAbs : ℤ)+k).toNat = (n+k).natAbs := by
      rw [hncast]
      have he : (((n+k).toNat : ℕ) : ℤ) = ((n+k).natAbs : ℤ) := by
        rw [Int.toNat_of_nonneg htpos, Int.natCast_natAbs, abs_of_nonneg htpos]
      exact_mod_cast he
    simp only [physicalRawNaturalCoefficient, htnat, physical_phase_eq_typeIIPhase,
      Complex.ofReal_mul]
    ring
  · exact positive_harmonic_sum_eq_active hZ k B _ hbound
end Bounty
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_raw_harmonic_eq_b0 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (r jStar : ℕ) (hr : 0 < r)
      (hj : jStar ∈ candidateQIndices c L) (X : ℝ)
      (take : Fin ((candidateQIndices c L).card*r) → Bool)
      (hkeep : take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar hr hj)) = false)
      (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (σ : ℝ),
    (∀ p ∈ candidateRoughBand c L jStar,
      twist (candidateRoughSlot c L r jStar hr hj) p = typeIIPhase σ p) →
    ∀ (Z : ℝ) (k : ℤ) (M : Finset ℕ) (α : ℕ → ℂ) (ν : ℝ)
      (χ : DirichletCharacter ℂ (2*k.natAbs)) (ζ : EuclideanSpace ℝ (Fin 3)),
    0 < Z → |(k : ℝ)| ≤ Z → 3*Z < X →
    (∀ m ∈ M, 0 < m) → (∀ m, m ∉ M → α m = 0) →
    (∀ m ∈ M, α m ≠ 0 → Disjoint m.primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
    let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
    let V := fun g : candidatePIndices c L => ∑ p ∈ P g, 1/(p : ℝ)
    let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
    let cr := candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist
    let α₀ := fun m => α m * χ (m : ZMod (2*k.natAbs)) *
      typeIIPhase ((2*Real.pi*ν)-2*Real.pi*ζ 1) m
    let β₀ := fun p => if p ∈ candidateRoughBand c L jStar then typeIIPhase (-σ) p else 0
    let γ₀ := fun s => conj (cr s)
    let α₁ := fun m => α m * χ (m : ZMod (2*k.natAbs)) *
      typeIIPhase (2*Real.pi*ζ 0+(2*Real.pi*ν)) m
    ∀ (J : ℕ) (probes : candidatePIndices c L → Finset (Fin J))
      (rP tP : Finset (candidatePIndices c L)) (hrt : Disjoint rP tP)
      (Q : ℕ) (h ξ : ℝ)
      (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := 1) probes rP tP (.inl ()))),
    physicalFreePositiveHarmonicMain P V probes rP tP hrt Q h ξ (.inl ()) aux
      ((2*Real.pi*ν)+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) Z k pool α₀ β₀ γ₀ α₁ β₀ γ₀ =
      candidateB0HarmonicCorrelation c L (1/2) r jStar (candidateSmallPSet c L X)
        take twist ν Z k M α χ ζ := by
  filter_upwards [eventually_candidate_harmonic_eq_saturated_endpoints hc,
    eventually_candidate_cross_pair_eq_saturated_endpoints hc] with L hsum hpoint
  intro r jStar hr hj X take hkeep twist σ hphase Z k M α ν χ ζ hZ hk hX hM hα hfree
    P V pool cr α₀ β₀ γ₀ α₁ J probes rP tP hrt Q h ξ aux
  let M₀ := M.filter (fun m => α m ≠ 0)
  let H := candidateRetainedAllocationSupport c L r jStar (candidateSmallPSet c L X) take
  have hM₀ : ∀ m ∈ M₀, 0 < m := fun m hm => hM m (mem_filter.mp hm).1
  have hfree₀ : ∀ m ∈ M₀, Disjoint m.primeFactors pool :=
    fun m hm => hfree m (mem_filter.mp hm).1 (mem_filter.mp hm).2
  have hα₀ : ∀ m, m ∉ M₀ → α m = 0 := by
    intro m hm
    by_cases hmM : m ∈ M
    · by_contra hn
      exact hm (mem_filter.mpr ⟨hmM, hn⟩)
    · exact hα m hmM
  have hW (n : ℤ) := marked_divisor_weight_subtype (candidatePIndices c L)
    (candidatePBand (c*L)) (1/2) (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ))
    (fun _ => 1) n
  have hbound : ∀ n ∈ harmonicPositiveSupport Z k 1,
      physicalRawNaturalCoefficient P V 1 ((2*Real.pi*ν)+2*Real.pi*ζ 2)
        (-(2*Real.pi*ν)) k pool α₀ β₀ γ₀ α₁ β₀ γ₀ n.natAbs ≠ 0 →
      n.natAbs ≤ M₀.sup id * H.sup id := by
    intro n hn hne
    have hs := mem_harmonic_positive_support hn
    have hncast : (n.natAbs : ℤ) = n := by
      simpa only [abs_of_nonneg hs.1.le] using Int.natCast_natAbs n
    have hnr := congrArg (fun z : ℤ => (z : ℝ)) hncast
    simp only [Int.cast_natCast] at hnr
    have hnp : 0 < n.natAbs := by
      have hh : (0 : ℤ) < (n.natAbs : ℤ) := by simpa only [hncast] using hs.1
      exact_mod_cast hh
    have hwp : 0 < (n.natAbs : ℤ)+k := by
      simpa only [hncast, Nat.cast_one, mul_one] using hs.2.2.2
    have hwt : (((n.natAbs : ℤ)+k).toNat : ℤ) = n+k := by
      rw [Int.toNat_of_nonneg hwp.le, hncast]
    have hwr := congrArg (fun z : ℤ => (z : ℝ)) hwt
    simp only [Int.cast_natCast, Int.cast_add] at hwr
    have hnupper : (n.natAbs : ℝ) ≤ 2*Z := by
      simpa only [hnr, Nat.cast_one, mul_one] using hs.2.2.1
    have hwupper : (((n.natAbs : ℤ)+k).toNat : ℝ) ≤ 3*Z := by
      rw [hwr]
      have hkupper := (le_abs_self (k : ℝ)).trans hk
      linarith
    have he := hpoint (1/2) r jStar hr hj X take hkeep twist σ hphase M₀ α
      (2*k.natAbs) χ (2*Real.pi*ν) (2*Real.pi*ζ 0) (2*Real.pi*ζ 1) (2*Real.pi*ζ 2)
      n.natAbs ((n.natAbs : ℤ)+k).toNat hnp (Int.pos_iff_toNat_pos.mp hwp)
      (by linarith) (hwupper.trans_lt hX) hM₀ hfree₀ hα₀
    have hcp : typeIICrossPairCoefficient M₀ H (fun m => α m * χ (m : ZMod (2*k.natAbs)))
        (fun n => markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) (1/2)
          (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1) (n : ℤ))
        (fun s => candidateRemainingComplexCoefficient c L r jStar take twist (primePoolFreePart pool s))
        (2*Real.pi*ν) (2*Real.pi*ζ 0) (2*Real.pi*ζ 1) (2*Real.pi*ζ 2)
        n.natAbs ((n.natAbs : ℤ)+k).toNat ≠ 0 := by
      intro hz
      apply hne
      have he' := he.symm.trans hz
      simpa only [physicalRawNaturalCoefficient, P, V, pool, cr, α₀, β₀, γ₀, α₁,
        hW, starRingEnd_apply] using he'
    exact (finite_cross_pair_nonzero_bounds M₀ H _ _ _ _ _ _ _ _ _ hcp).1
  rw [physical_raw_harmonic_main_eq_natural_sum P V probes rP tP hrt Q h ξ aux
    _ _ Z k pool α₀ β₀ γ₀ α₁ β₀ γ₀ hZ (M₀.sup id * H.sup id) hbound]
  symm
  simpa only [physicalRawNaturalCoefficient, P, V, pool, cr, α₀, β₀, γ₀, α₁, M₀, H,
    hW, starRingEnd_apply, Complex.ofReal_div, Complex.ofReal_natCast] using
    hsum (1/2) r jStar hr hj X take hkeep twist σ hphase Z k M α ν χ ζ hk hX hM hα hfree
end Bounty
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_raw_average_eq_b0 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (r jStar : ℕ) (hr : 0 < r)
      (hj : jStar ∈ candidateQIndices c L) (X : ℝ)
      (take : Fin ((candidateQIndices c L).card*r) → Bool)
      (hkeep : take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar hr hj)) = false)
      (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (σ : ℝ),
    (∀ p ∈ candidateRoughBand c L jStar,
      twist (candidateRoughSlot c L r jStar hr hj) p = typeIIPhase σ p) →
    ∀ (Z : ℝ) (k : ℤ) (M : Finset ℕ) (α : ℕ → ℂ) (ν : ℝ)
      (χ : DirichletCharacter ℂ (2*k.natAbs)) (ζ : EuclideanSpace ℝ (Fin 3)),
    0 < Z → |(k : ℝ)| ≤ Z → 3*Z < X →
    (∀ m ∈ M, 0 < m) → (∀ m, m ∉ M → α m = 0) →
    (∀ m ∈ M, α m ≠ 0 → Disjoint m.primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
    let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
    let V := fun g : candidatePIndices c L => ∑ p ∈ P g, 1/(p : ℝ)
    let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
    let cr := candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist
    let α₀ := fun m => α m * χ (m : ZMod (2*k.natAbs)) *
      typeIIPhase ((2*Real.pi*ν)-2*Real.pi*ζ 1) m
    let β₀ := fun p => if p ∈ candidateRoughBand c L jStar then typeIIPhase (-σ) p else 0
    let γ₀ := fun s => conj (cr s)
    let α₁ := fun m => α m * χ (m : ZMod (2*k.natAbs)) *
      typeIIPhase (2*Real.pi*ζ 0+(2*Real.pi*ν)) m
    ∀ (J : ℕ) (probes : candidatePIndices c L → Finset (Fin J))
      (rP tP : Finset (candidatePIndices c L)) (hrt : Disjoint rP tP)
      (Q : ℕ) (h ξ : ℝ),
    (∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := 1) probes rP tP (.inl ())),
      (physicalAuxMass V (repeatedBigPrimePatternCut (ell := 1) probes rP tP (.inl ())) aux : ℂ) *
        physicalFreePositiveHarmonicMain P V probes rP tP hrt Q h ξ (.inl ()) aux
          ((2*Real.pi*ν)+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) Z k pool α₀ β₀ γ₀ α₁ β₀ γ₀) =
      candidateB0HarmonicCorrelation c L (1/2) r jStar (candidateSmallPSet c L X)
        take twist ν Z k M α χ ζ := by
  filter_upwards [eventually_candidate_raw_harmonic_eq_b0 hc] with L hL
  intro r jStar hr hj X take hkeep twist σ hphase Z k M α ν χ ζ hZ hk hX hM hα hfree
    P V pool cr α₀ β₀ γ₀ α₁ J probes rP tP hrt Q h ξ
  let aux0 : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := 1) probes rP tP (.inl ())) :=
    fun _ j => False.elim (by simpa only [repeatedBigPrimePatternCut, notMem_empty] using j.property)
  rw [physical_raw_auxiliary_average P V probes rP tP _ aux0]
  exact hL r jStar hr hj X take hkeep twist σ hphase Z k M α ν χ ζ hZ hk hX hM hα hfree
    J probes rP tP hrt Q h ξ aux0
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_harmonic_two_term_bound
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (Rbound ECbound : ℝ)
    (hR : ‖physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ
      a b Z k pool α β γ α' β' γ'‖ ≤ Rbound)
    (hEC : ‖(∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t i),
          (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t i) aux : ℂ) *
            physicalPositiveHarmonicDifference P V probes r t hrt Q h ξ i aux
              a b Z k pool α β γ α' β' γ') +
      (∑ ab : RepeatedBigPrimePatternPair (ell := ell) probes r t,
        ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inr ab)),
          (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inr ab)) aux : ℂ) *
            physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inr ab) aux
              a b Z k pool α β γ α' β' γ')‖ ≤ ECbound) :
    ‖∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())),
      (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux : ℂ) *
        physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inl ()) aux
          a b Z k pool α β γ α' β' γ'‖ ≤ Rbound + ECbound := by
  rw [physical_raw_harmonic_isolation, sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add hR hEC)
end Bounty
open Finset Filter MeasureTheory
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_prime_b0_decay_of_central_moment
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24)) {c bWindow : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow) :
    ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar →
      ∀ Kdet : ℝ, 0 ≤ Kdet → ∀ (D : ℝ) (J : ℕ) (B C R T F η : ℝ),
      0 ≤ B → 0 < η →
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (rQ : ℕ) (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (_hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (lo hi : ℕ) (κM : ℝ), 0 ≤ κM → κM ≤ 1/50 →
      ∀ (ν : ℝ) (ζ : EuclideanSpace ℝ (Fin 3)), ‖ν‖ ≤ L^T → ‖ζ‖ ≤ L^F →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ))
          (typeIIAdmissibleDeterminantBound L Kdet : ℤ), k ≠ 0 →
      ∀ (χ : DirichletCharacter ℂ (2*k.natAbs)) j, j ∈ range (typeIISmoothDyadicCount L) →
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (probes : candidatePIndices c L → Finset (Fin J)) (r t : Finset (candidatePIndices c L))
        (hrt : Disjoint r t), (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices c L) →
      ∀ Q : ℕ, (Q : ℝ) ≤ L^R →
      physicalCentralHarmonicMoment (ell := 1) P mass probes r t hrt Q (L^(-B)) (L^(-C))
        (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) Z k L η (D+1) →
      ‖candidateB0HarmonicCorrelation c L (1/2) rQ jStar
        (candidateSmallPSet c L (Real.exp (4*L))) take
        (candidateAllocationFourierTwist c L rQ jStar take ξ) ν Z k (Ioc lo hi)
        (fun m => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) m : ℂ)) χ ζ‖ ≤ L^(-D) := by
  obtain ⟨J₀,hbase⟩ := exists_actual_prime_comparison_harmonic_decay_uniform_window hZeta hc hb
  refine ⟨J₀,?_⟩
  intro jStar hjStar Kdet hKdet D J B C R T F η hB hη
  obtain ⟨S₀,hS₀,hcmp⟩ := hbase jStar hjStar Kdet hKdet (D+1) J 1 B C R (Kdet+89)
    0 0 (Kdet+89) (max T F+1) (max T F+1) (by decide) hB (by linarith)
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hcmp S hS,
    eventually_actual_residual_of_central_moment hc hb hKdet (le_max_right R 0) (le_max_right C 0)
      hη J 1 (D+1),
    eventually_candidate_raw_average_eq_b0 hc,
    eventually_actual_harmonic_scale_inputs hb hKdet,
    eventually_actual_prime_source_factor_properties hc S (hS₀.trans hS),
    eventually_actual_remaining_factor_properties hc,
    eventually_balanced_typeII_coefficient_properties S (hS₀.trans hS),
    eventually_ambient_prime_endpoint_group_free hc S (hS₀.trans hS),
    eventually_original_harmonic_modulus_bound hKdet,
    eventually_original_endpoint_phase_bounds T F,
    eventually_ge_atTop (2 : ℝ)]
    with L hcmp hres hraw hscale hfactor hremain hrough hfree hmod hphase hL
  intro rQ hrQ hj take hkeep ξ lo hi κM hκM hκmax ν ζ hν hζ U V hUlo hUhi hVlo hVhi
    k hk hk0 χ j hjd Z P mass probes r t hrt hbig Q hQ hmoment
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let : NeZero (2*k.natAbs) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hk0))⟩
  let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
  let αM := fun m => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) m : ℂ)
  let α₀ := fun m => αM m*χ (m : ZMod (2*k.natAbs))*typeIIPhase (2*Real.pi*ν-2*Real.pi*ζ 1) m
  let α₁ := fun m => αM m*χ (m : ZMod (2*k.natAbs))*typeIIPhase (2*Real.pi*ζ 0+2*Real.pi*ν) m
  let β := fun n => if n ∈ candidateRoughBand c L jStar then (1 : ℂ) else 0
  let γ := fun n => conj (candidateResidualPrimeCoefficient c L rQ jStar hrQ hj take hkeep
    (candidateAllocationFourierTwist c L rQ jStar take ξ) n)
  have hchar (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  have hph := hphase ν ζ hν hζ
  have hkfull : (k.natAbs : ℝ) ≤ L^(Kdet+89) := by
    have hm := hmod k hk
    push_cast at hm
    nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
  have hEC := hcmp rQ hrQ hj take hkeep ξ lo hi κM
    (2*Real.pi*ν-2*Real.pi*ζ 1) (2*Real.pi*ζ 0+2*Real.pi*ν) (2*k.natAbs) χ
    hκM hκmax (hmod k hk) (hph.2 1).2 (by simpa only [add_comm] using (hph.2 0).1)
    0 1 1 (by simp) (by simp) probes r t hrt hbig Q hQ
    U V hUlo hUhi hVlo hVhi k hk hk0 hkfull j hjd
    (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) (hph.2 2).1
  simp only [typeIIPhase_zero,hchar,mul_one] at hEC
  have hα₀ := hfactor κM hκM hκmax (Ioc lo hi) (2*k.natAbs) χ (2*Real.pi*ν-2*Real.pi*ζ 1)
  have hα₁ := hfactor κM hκM hκmax (Ioc lo hi) (2*k.natAbs) χ (2*Real.pi*ζ 0+2*Real.pi*ν)
  have hβγ := hremain rQ jStar hrQ hj take hkeep ξ (fun _ => 1) (by intro n; simp)
  have hαrough : ∀ n, ¬ (∀ p : ℕ, p ∈ n.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → α₀ n = 0 := by
    intro n hn
    have hz : ambientPrimeTypeIIAlpha κM L S n = 0 := by
      by_contra hne
      exact hn (fun p hp => (((hrough κM hκM hκmax n).2.2.2 hne).2 p hp).le)
    simp only [α₀,αM,typeIIRestrict,hz,ite_self,Complex.ofReal_zero,zero_mul]
  have hβrough : ∀ n, ¬ (∀ p : ℕ, p ∈ n.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → β n = 0 := by
    intro n hn
    have hout : n ∉ candidateRoughBand c L jStar := by
      intro hm
      exact hn (fun p hp => ((mem_filter.mp hm).2 p hp).le)
    exact if_neg hout
  have hQ' : (Q : ℝ) ≤ L^(max R 0) := hQ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hξ : L^(-(max C 0)) ≤ L^(-C) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_left _ _))
  have hR := hres (candidatePIndices c L) (subset_refl _) probes r t hrt Q (L^(-B)) (L^(-C))
    (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) hQ' hξ U V hUlo hUhi hVlo hVhi k hk j hjd
    pool (fun g p hp => mem_biUnion.mpr ⟨g.val,g.property,hp⟩) α₀ β γ α₁ β γ
    (by simpa only [α₀,αM,mul_assoc] using hα₀.1) hβγ.1 hβγ.2.2
    (by simpa only [α₁,αM,mul_assoc] using hα₁.1) hβγ.1 hβγ.2.2 hαrough hβrough hmoment
  have hsc := hscale U V hUlo hUhi hVlo hVhi k hk j hjd
  have htwist : ∀ p ∈ candidateRoughBand c L jStar,
      candidateAllocationFourierTwist c L rQ jStar take ξ
        (candidateRoughSlot c L rQ jStar hrQ hj) p = typeIIPhase 0 p := by
    intro p _
    rw [candidate_rough_slot_allocation_twist_eq_one c L rQ jStar hrQ hj take hkeep ξ p,typeIIPhase_zero]
  have heq := hraw rQ jStar hrQ hj (Real.exp (4*L)) take hkeep
    (candidateAllocationFourierTwist c L rQ jStar take ξ) 0 htwist Z k (Ioc lo hi) αM ν χ ζ
    hsc.1 hsc.2.2.1 hsc.2.2.2
    (fun m hm => (Nat.zero_le lo).trans_lt (mem_Ioc.mp hm).1)
    (by intro m hm; simp only [αM,typeIIRestrict,if_neg hm,Complex.ofReal_zero])
    (by
      intro m _ hm
      exact (hfree κM hκM hκmax m
        ((typeIIRestrict_complex_ne_zero_iff _ _ _).mp hm).2).2)
    J probes r t hrt Q (L^(-B)) (L^(-C))
  simp only [neg_zero,typeIIPhase_zero] at heq
  rw [← heq]
  have hbound := physical_raw_harmonic_two_term_bound P mass probes r t hrt Q (L^(-B)) (L^(-C))
    (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) Z k pool α₀ β γ α₁ β γ
    (L^(-(D+1))) (L^(-(D+1))) hR (by
      simpa only [α₀,α₁,αM,β,γ,pool,mul_assoc] using hEC)
  apply hbound.trans
  calc
    L^(-(D+1))+L^(-(D+1)) = 2*L^(-(D+1)) := by ring
    _ ≤ L*L^(-(D+1)) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L^(-D) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      ring
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateSelectedCentralMoments (c bWindow : ℝ) (rQ : ℕ) : Prop :=
  ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar →
    ∀ Kdet : ℝ, 0 ≤ Kdet → ∀ D T F : ℝ,
    ∃ (J : ℕ) (B C R η : ℝ), 0 ≤ B ∧ 0 < η ∧
    ∀ᶠ L : ℝ in atTop,
      ∀ (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (_hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (_ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (ν : ℝ) (ζ : EuclideanSpace ℝ (Fin 3)),
      ‖ν‖ ≤ L^T → ‖ζ‖ ≤ L^F →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ))
          (typeIIAdmissibleDeterminantBound L Kdet : ℤ), k ≠ 0 →
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∃ (probes : candidatePIndices c L → Finset (Fin J))
        (r t : Finset (candidatePIndices c L)) (hrt : Disjoint r t),
      (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices c L) ∧
      ∃ Q : ℕ, (Q : ℝ) ≤ L^R ∧
        physicalCentralHarmonicMoment (ell := 1) P mass probes r t hrt Q (L^(-B)) (L^(-C))
          (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) Z k L η (D+1)
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_prime_block_of_selected_central_moments
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24)) {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 6 ≤ r)
    (hmoment : CandidateSelectedCentralMoments c (1/5) r) :
    ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar → ∀ D : ℝ,
      ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 → ∀ proxy : Bool, ∀ i j : ℕ,
      let H := ⌊33*Real.exp L⌋₊
      let M := dyadicNatBucket (Icc 1 H) i
      let N := dyadicNatBucket (Icc 1 H) j
      let α := typeIIRestrict M (ambientPrimeTypeIIAlpha κ L S)
      let β := typeIIRestrict N (if proxy then ambientProxyTypeIIBeta κ L S else ambientPrimeTypeIIBeta κ L)
      let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L (1/2) r jStar) α β
      B ≠ 0 → |B| ≤ Real.exp L*L^(-D) := by
  obtain ⟨Jblock,hblock⟩ := exists_actual_prime_block_harmonic_reduction hc hr
  obtain ⟨Jb0,hb0⟩ := exists_actual_prime_b0_decay_of_central_moment hZeta hc (by norm_num : (0 : ℝ) < 1/5)
  obtain ⟨Jmoment,hmoment⟩ := hmoment
  refine ⟨max Jblock (max Jb0 Jmoment),?_⟩
  intro jStar hjStar D
  have hjblock := (le_max_left Jblock (max Jb0 Jmoment)).trans_lt hjStar
  have hjb0 := ((le_max_left Jb0 Jmoment).trans (le_max_right Jblock (max Jb0 Jmoment))).trans_lt hjStar
  have hjmoment := ((le_max_right Jb0 Jmoment).trans (le_max_right Jblock (max Jb0 Jmoment))).trans_lt hjStar
  obtain ⟨T,_hT,K,hK,hblock⟩ := hblock jStar hjblock D
  obtain ⟨Q,F,_hQ,_hF,hblock⟩ := hblock K le_rfl
  obtain ⟨J,B,C,R,η,hB,hη,hmoment⟩ := hmoment jStar hjmoment K hK.le Q T F
  obtain ⟨S₀,hS₀,hb0⟩ := hb0 jStar hjb0 K hK.le Q J B C R T F η hB hη
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hblock S (hS₀.trans hS),hb0 S hS,hmoment,
    eventually_ambient_prime_active_dyadic_bounds,eventually_fixed_candidateQ_prefix hc jStar]
    with L hblock hb0 hmoment hsizes hprefix
  intro κ hκ hκmax proxy i j
  dsimp only
  intro hne
  apply hblock κ hκ hκmax proxy i j hne
  intro ν hν take htake ξ _hξ k hk hk0 jd hjd χ ζ hζ
  have hr0 : 0 < r := by omega
  have hj : jStar ∈ candidateQIndices c L := hprefix (mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩)
  have hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr0 hj)) = false := by
    apply htake
    simp only [candidateAllocationActive,Equiv.apply_symm_apply,candidateRoughSlot,
      and_self,not_true_eq_false,decide_false]
  have hsize := hsizes κ S hκ hκmax proxy (arithmeticProductWindow 1 (Real.exp L))
    (candidateCoefficient c L (1/2) r jStar) ⌊33*Real.exp L⌋₊ i j hne
  obtain ⟨probes,rP,tP,hrt,hbig,q,hq,hmom⟩ := hmoment hr0 hj take hkeep ξ ν ζ hν hζ
    (originalDyadicBase i) (originalDyadicBase j) hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2
    k hk hk0 jd hjd
  have htest := hb0 r hr0 hj take hkeep ξ ((2 : ℕ)^i-1)
    (min ⌊33*Real.exp L⌋₊ ((2 : ℕ)^(i+1)-1)) κ hκ hκmax ν ζ hν hζ
    (originalDyadicBase i) (originalDyadicBase j) hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2
    k hk hk0 χ jd hjd probes rP tP hrt hbig q hq hmom
  simpa only [dyadicNatBucket_Icc_eq_Ioc] using htest
end Bounty.WeakZeroFree
open Finset Filter MeasureTheory
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_rough_b0_decay_of_central_moment
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24)) {c bWindow γrough vMax ρ : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow)
    (hγrough : 0 < γrough) (hvMax : vMax < 1) (hρ : 0 < ρ) :
    ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar →
      ∀ Kdet : ℝ, 0 ≤ Kdet → ∀ (D : ℝ) (J : ℕ) (B C R T F η : ℝ),
      0 ≤ B → 0 < η →
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (rQ : ℕ) (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (_hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (lo hi : ℕ) (aM vM : ℝ), vM ≤ vMax →
      ∀ (ν : ℝ) (ζ : EuclideanSpace ℝ (Fin 3)), ‖ν‖ ≤ L^T → ‖ζ‖ ≤ L^F →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ))
          (typeIIAdmissibleDeterminantBound L Kdet : ℤ), k ≠ 0 →
      ∀ (χ : DirichletCharacter ℂ (2*k.natAbs)) j, j ∈ range (typeIISmoothDyadicCount L) →
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (probes : candidatePIndices c L → Finset (Fin J)) (r t : Finset (candidatePIndices c L))
        (hrt : Disjoint r t), (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices c L) →
      ∀ Q : ℕ, (Q : ℝ) ≤ L^R →
      physicalCentralHarmonicMoment (ell := 1) P mass probes r t hrt Q (L^(-B)) (L^(-C))
        (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) Z k L η (D+1) →
      ‖candidateB0HarmonicCorrelation c L (1/2) rQ jStar
        (candidateSmallPSet c L (Real.exp (4*L))) take
        (candidateAllocationFourierTwist c L rQ jStar take ξ) ν Z k (Ioc lo hi)
        (fun m => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) m : ℂ)) χ ζ‖ ≤ L^(-D) := by
  obtain ⟨J₀,hbase⟩ := exists_actual_rough_comparison_harmonic_decay_uniform_window hZeta hc hb hγrough hvMax hρ
  refine ⟨J₀,?_⟩
  intro jStar hjStar Kdet hKdet D J B C R T F η hB hη
  obtain ⟨S₀,hS₀,hcmp⟩ := hbase jStar hjStar Kdet hKdet (D+1) J 1 B C R (Kdet+89)
    0 0 (Kdet+89) (max T F+1) (max T F+1) (by decide) hB (by linarith)
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hcmp S hS,
    eventually_actual_residual_of_central_moment hc hb hKdet (le_max_right R 0) (le_max_right C 0)
      hη J 1 (D+1),
    eventually_candidate_raw_average_eq_b0 hc,
    eventually_actual_harmonic_scale_inputs hb hKdet,
    eventually_actual_rough_source_factor_properties hc hγrough,
    eventually_actual_remaining_factor_properties hc,
    eventually_rough_typeII_restriction_properties hγrough,
    eventually_ambient_rough_endpoint_group_free hc hγrough,
    eventually_original_harmonic_modulus_bound hKdet,
    eventually_original_endpoint_phase_bounds T F,
    eventually_ge_atTop (2 : ℝ)]
    with L hcmp hres hraw hscale hfactor hremain hrough hfree hmod hphase hL
  intro rQ hrQ hj take hkeep ξ lo hi aM vM hvM ν ζ hν hζ U V hUlo hUhi hVlo hVhi
    k hk hk0 χ j hjd Z P mass probes r t hrt hbig Q hQ hmoment
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let : NeZero (2*k.natAbs) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hk0))⟩
  let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
  let αM := fun m => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) m : ℂ)
  let α₀ := fun m => αM m*χ (m : ZMod (2*k.natAbs))*typeIIPhase (2*Real.pi*ν-2*Real.pi*ζ 1) m
  let α₁ := fun m => αM m*χ (m : ZMod (2*k.natAbs))*typeIIPhase (2*Real.pi*ζ 0+2*Real.pi*ν) m
  let β := fun n => if n ∈ candidateRoughBand c L jStar then (1 : ℂ) else 0
  let γ := fun n => conj (candidateResidualPrimeCoefficient c L rQ jStar hrQ hj take hkeep
    (candidateAllocationFourierTwist c L rQ jStar take ξ) n)
  have hchar (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  have hph := hphase ν ζ hν hζ
  have hkfull : (k.natAbs : ℝ) ≤ L^(Kdet+89) := by
    have hm := hmod k hk
    push_cast at hm
    nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
  have hEC := hcmp rQ hrQ hj take hkeep ξ lo hi aM vM
    (2*Real.pi*ν-2*Real.pi*ζ 1) (2*Real.pi*ζ 0+2*Real.pi*ν) (2*k.natAbs) χ
    hvM (hmod k hk) (hph.2 1).2 (by simpa only [add_comm] using (hph.2 0).1)
    0 1 1 (by simp) (by simp) probes r t hrt hbig Q hQ
    U V hUlo hUhi hVlo hVhi k hk hk0 hkfull j hjd
    (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) (hph.2 2).1
  simp only [typeIIPhase_zero,hchar,mul_one] at hEC
  have hα₀ := hfactor S aM vM (Ioc lo hi) (2*k.natAbs) χ (2*Real.pi*ν-2*Real.pi*ζ 1)
  have hα₁ := hfactor S aM vM (Ioc lo hi) (2*k.natAbs) χ (2*Real.pi*ζ 0+2*Real.pi*ν)
  have hβγ := hremain rQ jStar hrQ hj take hkeep ξ (fun _ => 1) (by intro n; simp)
  have hαrough : ∀ n, ¬ (∀ p : ℕ, p ∈ n.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → α₀ n = 0 := by
    intro n hn
    have hz : ambientRoughIntervalTypeIIAlpha γrough L S aM vM n = 0 := by
      by_contra hne
      exact hn (fun p hp => (((hrough S (ambientRoughCofactorRange L aM vM) n).2 hne).2 p hp).le)
    simp only [α₀,αM,typeIIRestrict,hz,ite_self,Complex.ofReal_zero,zero_mul]
  have hβrough : ∀ n, ¬ (∀ p : ℕ, p ∈ n.primeFactors → Real.exp (Real.sqrt L) ≤ (p : ℝ)) → β n = 0 := by
    intro n hn
    have hout : n ∉ candidateRoughBand c L jStar := by
      intro hm
      exact hn (fun p hp => ((mem_filter.mp hm).2 p hp).le)
    exact if_neg hout
  have hQ' : (Q : ℝ) ≤ L^(max R 0) := hQ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hξ : L^(-(max C 0)) ≤ L^(-C) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_left _ _))
  have hR := hres (candidatePIndices c L) (subset_refl _) probes r t hrt Q (L^(-B)) (L^(-C))
    (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) hQ' hξ U V hUlo hUhi hVlo hVhi k hk j hjd
    pool (fun g p hp => mem_biUnion.mpr ⟨g.val,g.property,hp⟩) α₀ β γ α₁ β γ
    (by simpa only [α₀,αM,mul_assoc] using hα₀.1) hβγ.1 hβγ.2.2
    (by simpa only [α₁,αM,mul_assoc] using hα₁.1) hβγ.1 hβγ.2.2 hαrough hβrough hmoment
  have hsc := hscale U V hUlo hUhi hVlo hVhi k hk j hjd
  have htwist : ∀ p ∈ candidateRoughBand c L jStar,
      candidateAllocationFourierTwist c L rQ jStar take ξ
        (candidateRoughSlot c L rQ jStar hrQ hj) p = typeIIPhase 0 p := by
    intro p _
    rw [candidate_rough_slot_allocation_twist_eq_one c L rQ jStar hrQ hj take hkeep ξ p,typeIIPhase_zero]
  have heq := hraw rQ jStar hrQ hj (Real.exp (4*L)) take hkeep
    (candidateAllocationFourierTwist c L rQ jStar take ξ) 0 htwist Z k (Ioc lo hi) αM ν χ ζ
    hsc.1 hsc.2.2.1 hsc.2.2.2
    (fun m hm => (Nat.zero_le lo).trans_lt (mem_Ioc.mp hm).1)
    (by intro m hm; simp only [αM,typeIIRestrict,if_neg hm,Complex.ofReal_zero])
    (by
      intro m _ hm
      exact (hfree S aM vM m
        ((typeIIRestrict_complex_ne_zero_iff _ _ _).mp hm).2).2)
    J probes r t hrt Q (L^(-B)) (L^(-C))
  simp only [neg_zero,typeIIPhase_zero] at heq
  rw [← heq]
  have hbound := physical_raw_harmonic_two_term_bound P mass probes r t hrt Q (L^(-B)) (L^(-C))
    (2*Real.pi*ν+2*Real.pi*ζ 2) (-(2*Real.pi*ν)) Z k pool α₀ β γ α₁ β γ
    (L^(-(D+1))) (L^(-(D+1))) hR (by
      simpa only [α₀,α₁,αM,β,γ,pool,mul_assoc] using hEC)
  apply hbound.trans
  calc
    L^(-(D+1))+L^(-(D+1)) = 2*L^(-(D+1)) := by ring
    _ ≤ L*L^(-(D+1)) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L^(-D) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      ring
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_rough_block_of_selected_central_moments
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24)) {c γ a v : ℝ} (hc : 0 < c) (hγ : 0 < γ) (ha : 0 < a) (hv : v < 1) {r : ℕ} (hr : 6 ≤ r)
    (hmoment : CandidateSelectedCentralMoments c (min ((1-v)/2) (a/2)) r) :
    ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar → ∀ D : ℝ,
      ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ i j : ℕ,
      let H := ⌊33*Real.exp L⌋₊
      let M := dyadicNatBucket (Icc 1 H) i
      let N := dyadicNatBucket (Icc 1 H) j
      let α := typeIIRestrict M (ambientRoughIntervalTypeIIAlpha γ L S a v)
      let β := typeIIRestrict N (ambientRoughTypeIIBeta (Real.exp (a*L)) (Real.exp (v*L)))
      let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L (1/2) r jStar) α β
      B ≠ 0 → |B| ≤ Real.exp L*L^(-D) := by
  obtain ⟨Jblock,hblock⟩ := exists_actual_rough_block_harmonic_reduction hc hγ ha hv hr
  obtain ⟨Jb0,hb0⟩ := exists_actual_rough_b0_decay_of_central_moment hZeta hc
    (lt_min (by linarith : (0 : ℝ) < (1-v)/2) (by linarith : (0 : ℝ) < a/2)) hγ hv (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Jmoment,hmoment⟩ := hmoment
  refine ⟨max Jblock (max Jb0 Jmoment),?_⟩
  intro jStar hjStar D
  have hjblock := (le_max_left Jblock (max Jb0 Jmoment)).trans_lt hjStar
  have hjb0 := ((le_max_left Jb0 Jmoment).trans (le_max_right Jblock (max Jb0 Jmoment))).trans_lt hjStar
  have hjmoment := ((le_max_right Jb0 Jmoment).trans (le_max_right Jblock (max Jb0 Jmoment))).trans_lt hjStar
  obtain ⟨T,_hT,K,hK,hblock⟩ := hblock jStar hjblock D
  obtain ⟨Q,F,_hQ,_hF,hblock⟩ := hblock K le_rfl
  obtain ⟨J,B,C,R,η,hB,hη,hmoment⟩ := hmoment jStar hjmoment K hK.le Q T F
  obtain ⟨S₀,hS₀,hb0⟩ := hb0 jStar hjb0 K hK.le Q J B C R T F η hB hη
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hblock S (hS₀.trans hS),hb0 S hS,hmoment,
    eventually_ambient_rough_active_dyadic_bounds ha hv,eventually_fixed_candidateQ_prefix hc jStar]
    with L hblock hb0 hmoment hsizes hprefix
  intro i j
  dsimp only
  intro hne
  apply hblock i j hne
  intro ν hν take htake ξ _hξ k hk hk0 jd hjd χ ζ hζ
  have hr0 : 0 < r := by omega
  have hj : jStar ∈ candidateQIndices c L := hprefix (mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩)
  have hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr0 hj)) = false := by
    apply htake
    simp only [candidateAllocationActive,Equiv.apply_symm_apply,candidateRoughSlot,
      and_self,not_true_eq_false,decide_false]
  have hsize := hsizes γ S a v le_rfl le_rfl (arithmeticProductWindow 1 (Real.exp L))
    (candidateCoefficient c L (1/2) r jStar) ⌊33*Real.exp L⌋₊ i j hne
  obtain ⟨probes,rP,tP,hrt,hbig,q,hq,hmom⟩ := hmoment hr0 hj take hkeep ξ ν ζ hν hζ
    (originalDyadicBase i) (originalDyadicBase j) hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2
    k hk hk0 jd hjd
  have htest := hb0 r hr0 hj take hkeep ξ ((2 : ℕ)^i-1)
    (min ⌊33*Real.exp L⌋₊ ((2 : ℕ)^(i+1)-1)) a v le_rfl ν ζ hν hζ
    (originalDyadicBase i) (originalDyadicBase j) hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2
    k hk hk0 χ jd hjd probes rP tP hrt hbig q hq hmom
  simpa only [dyadicNatBucket_Icc_eq_Ioc] using htest
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_half_active_blocks_of_selected_central_moments
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24))
    (hmoment : ∀ (c : ℝ) (r : ℕ), 0 < c → 6 ≤ r → (11/5 : ℝ)*(r : ℝ)*c = 1 →
      ∀ bWindow : ℝ, 0 < bWindow → CandidateSelectedCentralMoments c bWindow r) :
    CandidateHalfActiveBlockBounds := by
  intro c r hc hr hcenter D _hD κ b N hκ hκmax hb hbq hN
  constructor
  · intro z
    let a := reciprocalGrid b (1/2-κ) N (z : ℕ)
    let v := reciprocalGrid b (1/2-κ) N ((z : ℕ)+1)
    have ha : 0 < a := hb.trans_le (reciprocal_grid_mem hbq.le hN z.isLt.le).1
    have hv : v < 1 := lt_of_le_of_lt
      (reciprocal_grid_mem hbq.le hN (Nat.succ_le_of_lt z.isLt)).2 (by linarith)
    have hwindow : 0 < min ((1-v)/2) (a/2) := lt_min (by linarith) (by linarith)
    obtain ⟨J,hblock⟩ := exists_actual_rough_block_of_selected_central_moments hZeta hc ha ha hv hr
      (hmoment c r hc hr hcenter _ hwindow)
    refine ⟨J,?_⟩
    intro jStar hj
    obtain ⟨S₀,hS₀,hblock⟩ := hblock jStar hj D
    refine ⟨S₀,hS₀,?_⟩
    intro S hS
    filter_upwards [hblock S hS] with L hblock
    intro i _hi j _hj
    exact hblock i j
  · obtain ⟨J,hblock⟩ := exists_actual_prime_block_of_selected_central_moments hZeta hc hr
      (hmoment c r hc hr hcenter (1/5) (by norm_num))
    refine ⟨J,?_⟩
    intro jStar hj
    obtain ⟨S₀,hS₀,hblock⟩ := hblock jStar hj D
    refine ⟨S₀,hS₀,?_⟩
    intro S hS
    filter_upwards [hblock S hS] with L hblock
    intro proxy i _hi j _hj
    exact hblock κ hκ.le hκmax proxy i j
end Bounty.WeakZeroFree
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_candidate_half_active_blocks_of_selected_central_moments
    (hmoment : ∀ (c : ℝ) (r : ℕ), 0 < c → 6 ≤ r → (11/5 : ℝ)*(r : ℝ)*c = 1 →
      ∀ bWindow : ℝ, 0 < bWindow → CandidateSelectedCentralMoments c bWindow r) :
    CandidateHalfActiveBlockBounds := by
  exact candidate_half_active_blocks_of_selected_central_moments actual_zero_free hmoment
end Bounty.WeakZeroFree
end
section
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_selected_central_moments
    (hmoment : ∀ (c : ℝ) (r : ℕ), 0 < c → 6 ≤ r → (11/5 : ℝ) * (r : ℝ) * c = 1 →
      ∀ bWindow : ℝ, 0 < bWindow → CandidateSelectedCentralMoments c bWindow r) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) := by
  exact target_of_actual_zero_free_and_candidate_half_active_blocks
    (actual_candidate_half_active_blocks_of_selected_central_moments hmoment)
end Bounty.WeakZeroFree
end
section
open scoped Topology BigOperators Classical
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_root_replacement
    {scale γ E B : ℝ} (hscale : 0 < scale) (hγ : 0 < γ)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (J ell : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices scale L →
      let P := fun g : S => candidatePBand (scale * L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1 / (p : ℝ)
      ∀ [∀ p : PhysicalPrime P, NeZero p.2.val]
        (I : Type) (patterns : Finset I) (cuts : I → S → Finset (Fin J))
        (bounds : I → ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
        (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
          PhysicalAuxLabels P (cuts i) → ℂ) (D N : ℕ) (z : ℤ),
      (∀ i ∈ patterns, 0 ≤ bounds i) → (∑ i ∈ patterns, bounds i) ≤ L ^ B →
      (∀ j i, i ∈ patterns → ∀ x y aux, ‖K j i x y aux‖ ≤ bounds i) →
      (∀ j < 2 * Nat.ceil (L ^ (13/25 : ℝ)),
        physicalOperatorStepBound P J ell patterns cuts (k j) ≤ D) →
      0 < N → γ * L ≤ Real.log (N : ℝ) →
      ‖physicalRootMoment V patterns cuts (1/2) ζ k K (Ico z (z + N))
          (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1) D -
        physicalRootResidueModel V patterns cuts (1/2) ζ k K
          (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1)‖ ≤
        Real.exp (-E * (2 * Nat.ceil (L ^ (13/25 : ℝ))) * Real.log L) := by
  obtain ⟨v, Vmax, hv, hVmax, hpools⟩ := exists_candidate_P_pool_bounds hscale
  have hC : 0 < (2 : ℝ) / (5 * Real.log 2) := by positivity
  filter_upwards [hpools, eventually_physical_root_replacement
    (a := (13/25 : ℝ)) (c := (1/10 : ℝ)) (d := (2/5 : ℝ))
    (C := (2 : ℝ) / (5 * Real.log 2)) (V := Vmax) (v := v)
    (E := E) (γ := γ) (B := B) (q := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hC hVmax hv hE hγ hB (by norm_num) (by norm_num) J ell J] with L hpools hreplace
  intro S hS P V inst I patterns cuts bounds ζ k K D N z hbounds hsum hK hcut hN hlog
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hpools.1
  have hceil : 0 < Nat.ceil (L ^ (13/25 : ℝ)) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL _)
  have hlen : 2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1 + 1 =
      2 * Nat.ceil (L ^ (13/25 : ℝ)) := by omega
  have hdata (g : S) := hpools.2.2.2.2.2 g.val (hS g.property)
  have hdis : Pairwise (fun g h : S => Disjoint (P g) (P h)) := by
    intro g h hgh
    exact hpools.2.2.2.2.1 (Subtype.val_injective.ne hgh)
  have hcard : (Fintype.card S : ℝ) ≤ (2 / (5 * Real.log 2)) * Real.log L := by
    have hs : (S.card : ℝ) ≤ ((candidatePIndices scale L).card : ℝ) := by
      exact_mod_cast card_le_card hS
    simpa only [Fintype.card_coe] using hs.trans hpools.2.2.2.1
  have h := hreplace S P V I patterns cuts bounds ζ k K
    (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1) D N z hlen hdis
    (fun g p hp => ((hdata g).2.2 p hp).1) hcard
    (fun g => (hdata g).1) (fun _ => rfl) (fun g => (hdata g).2.1)
    (fun g p hp => ((hdata g).2.2 p hp).2.1.le)
    (fun g p hp => ((hdata g).2.2 p hp).2.2)
    (fun i _ g => (card_le_univ (cuts i g)).trans_eq (Fintype.card_fin J))
    hbounds hsum hK (by simpa only [hlen] using hcut) hN hlog
  have hlenR : ((2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1 : ℕ) : ℝ) + 1 =
      2 * (Nat.ceil (L ^ (13/25 : ℝ)) : ℝ) := by exact_mod_cast hlen
  simpa only [hlenR] using h
end Bounty
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_reciprocal_atom_bound
    (p : ℕ) {L baseline V vmin : ℝ}
    (hvmin : 0 < vmin) (hV : vmin ≤ V) (hbase : 1 / 2 ≤ baseline)
    (hp : Real.exp (L ^ (3/10 : ℝ)) ≤ (p : ℝ)) :
    ((p : ℝ) * baseline)⁻¹ / V ≤
      (2 / vmin) * Real.exp (-(L ^ (3/10 : ℝ))) := by
  have hb0 : 0 ≤ baseline := by linarith
  have hden : Real.exp (L ^ (3/10 : ℝ)) * (1/2) * vmin ≤ (p : ℝ) * baseline * V := by
    calc
      _ ≤ (p : ℝ) * baseline * vmin := mul_le_mul_of_nonneg_right
        (mul_le_mul hp hbase (by norm_num) (Nat.cast_nonneg p)) hvmin.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (mul_nonneg (Nat.cast_nonneg p) hb0)
  calc
    _ = 1 / ((p : ℝ) * baseline * V) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 1 / (Real.exp (L ^ (3/10 : ℝ)) * (1/2) * vmin) :=
      one_div_le_one_div_of_le (by positivity) hden
    _ = _ := by
      rw [Real.exp_neg]
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_birth_rarity_envelope_bounds
    {L vmin vmax ρ v : ℝ} (hvmin : 0 < vmin) (hρ : 0 < ρ) (hv : 0 ≤ v) :
    let η := (2 / vmin) * Real.exp (-(L ^ (3/10 : ℝ)))
    let β := max (2 / vmin) (2 * vmax * v / (ρ * vmin)) *
      Real.exp (-(L ^ (3/10 : ℝ)))
    0 < η ∧ η ≤ β ∧ 0 < β ∧
      ∀ q V : ℝ, 0 ≤ q → q ≤ 1 → vmin ≤ V → V ≤ vmax →
        |(1 - q) * V / ρ| * η * v ≤ β := by
  intro η β
  have hη : 0 < η := mul_pos (div_pos (by norm_num) hvmin) (Real.exp_pos _)
  have hηβ : η ≤ β :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  refine ⟨hη, hηβ, hη.trans_le hηβ, ?_⟩
  intro q V hq0 hq1 hVmin hVmax
  have hV0 : 0 ≤ V := hvmin.le.trans hVmin
  have hfactor : (1 - q) * V / ρ ≤ vmax / ρ := by
    apply div_le_div_of_nonneg_right _ hρ.le
    calc
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right (by linarith) hV0
      _ ≤ vmax := by simpa only [one_mul] using hVmax
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hV0) hρ.le)]
  calc
    _ ≤ (vmax / ρ) * η * v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hη.le) hv
    _ = (2 * vmax * v / (ρ * vmin)) * Real.exp (-(L ^ (3/10 : ℝ))) := by
      dsimp only [η]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ β := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
end Bounty
open Filter
namespace Bounty
end Bounty
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_root_dyadic_log_lower {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ Z : ℝ, Real.exp (b * L) ≤ Z →
      ∀ i : ℕ, Z / 8 < (2 : ℝ) ^ i →
        (b / 2) * L ≤ Real.log ((2 : ℕ) ^ i : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 * Real.log 8 / b)] with L hL
  intro Z hZ i hi
  have hbudget : Real.log 8 ≤ (b / 2) * L := by
    have hh := (div_le_iff₀ hb).mp hL
    nlinarith
  have hpow : 0 < (2 : ℝ) ^ i := by positivity
  have hexp : Real.exp (b * L) ≤ 8 * (2 : ℝ) ^ i := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp, Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (ne_of_gt hpow)] at hlog
  push_cast
  linarith
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_root_dyadic_log {b K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type) [Fintype G] [DecidableEq G]
      (P : G → Finset ℕ) (J ell : ℕ) (probes : G → Finset (Fin J))
      (r t : Finset G), (∀ g p, p ∈ P g → p.Prime) →
      ∀ U W : ℝ, Real.exp (b*L) ≤ U → U ≤ Real.exp L →
        Real.exp (b*L) ≤ W → W ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ∀ i ∈ (physicalSignedHarmonicPositions (ell := ell) P probes r t
        (typeIISmoothDyadicScale U W (U*L^(-K)) j) k).image (fun n => n.natAbs.log2),
      (b/2)*L ≤ Real.log ((2 : ℕ)^i : ℝ) := by
  filter_upwards [eventually_root_dyadic_log_lower hb,
    eventually_typeII_harmonic_scale_lower hb hK,
    eventually_typeII_original_harmonic_shift_small hb hK] with L hlog hscale hshift
  intro G inst inst' P J ell probes r t hprime U W hUlo hUhi hWlo hWhi k hk j hj i hi
  have hZ := hscale U W hUlo hWlo j
  have hZlo : Real.exp (b*L) ≤ typeIISmoothDyadicScale U W (U*L^(-K)) j := by
    linarith [Real.exp_pos (b*L)]
  have hZpos : 0 < typeIISmoothDyadicScale U W (U*L^(-K)) j :=
    (Real.exp_pos _).trans_le hZlo
  exact hlog _ hZlo i (physical_signed_harmonic_dyadic_lower probes r t hprime hZpos k
    (hshift U W hUlo hUhi hWlo hWhi k hk j hj) hi)
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_signed_dyadic_replacement
    {scale b Kpow E B : ℝ} (hscale : 0 < scale) (hb : 0 < b)
    (hKpow : 0 ≤ Kpow) (hE : 0 ≤ E) (hB : 0 ≤ B) (J ell : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices scale L →
      let P := fun g : S => candidatePBand (scale * L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1 / (p : ℝ)
      ∀ [∀ p : PhysicalPrime P, NeZero p.2.val]
        (probes : S → Finset (Fin J)) (r t : Finset S),
      ∀ U W : ℝ, Real.exp (b*L) ≤ U → U ≤ Real.exp L →
        Real.exp (b*L) ≤ W → W ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kpow : ℤ))
        (typeIIAdmissibleDeterminantBound L Kpow : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ∀ i ∈ (physicalSignedHarmonicPositions (ell := ell) P probes r t
        (typeIISmoothDyadicScale U W (U*L^(-Kpow)) j) k).image (fun n => n.natAbs.log2),
      ∀ (I : Type) (patterns : Finset I) (cuts : I → S → Finset (Fin J))
        (bounds : I → ℝ) (ζ : I → ℝ)
        (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
          PhysicalAuxLabels P (cuts i) → ℂ),
      (∀ i ∈ patterns, 0 ≤ bounds i) → (∑ i ∈ patterns, bounds i) ≤ L ^ B →
      (∀ i, i ∈ patterns → ∀ x y aux, ‖K i x y aux‖ ≤ bounds i) →
      let ζt := fun e a => if e % 2 = 0 then -ζ a else ζ a
      let kt := fun e (_ : I) => if e % 2 = 0 then -k else k
      let Kt := fun e a x y aux => if e % 2 = 0 then (starRingEnd ℂ) (K a y x aux) else K a x y aux
      let D := max 1 (physicalOperatorStepBound P J ell patterns cuts (fun _ => k))
      ‖physicalRootMoment V patterns cuts (1/2) ζt kt Kt (physicalDyadicStarts i)
          (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1) D -
        physicalRootResidueModel V patterns cuts (1/2) ζt kt Kt
          (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1)‖ ≤
        Real.exp (-E * (2 * Nat.ceil (L ^ (13/25 : ℝ))) * Real.log L) := by
  filter_upwards [eventually_candidate_root_replacement hscale (by positivity : 0 < b/2) hE hB J ell,
    eventually_actual_root_dyadic_log hb hKpow] with L hreplace hlog
  intro S hS P V inst probes r t U W hUlo hUhi hWlo hWhi k hk j hj i hi
    I patterns cuts bounds ζ K hbounds hsum hK ζt kt Kt D
  have hprime (g : S) (p : ℕ) (hp : p ∈ P g) : p.Prime :=
    ((mem_dyadicPrimeBand_iff (scale*L) (3/2) (9/5) g.val p).mp hp).1
  have hiLog := hlog S P J ell probes r t hprime U W hUlo hUhi hWlo hWhi k hk j hj i hi
  have hKt : ∀ e a, a ∈ patterns → ∀ x y aux, ‖Kt e a x y aux‖ ≤ bounds a := by
    intro e a ha x y aux
    dsimp only [Kt]
    split_ifs
    · simpa only [starRingEnd_apply, norm_star] using hK a ha y x aux
    · exact hK a ha x y aux
  have hcut : ∀ e < 2 * Nat.ceil (L ^ (13/25 : ℝ)),
      physicalOperatorStepBound P J ell patterns cuts (kt e) ≤ D := by
    intro e _
    dsimp only [kt, D]
    by_cases he : e % 2 = 0
    · simp only [he, if_true, physical_operator_step_bound_neg]
      exact le_max_right _ _
    · simp only [he, if_false]
      exact le_max_right _ _
  have hstarts : Ico ((2 : ℤ)^i) ((2 : ℤ)^i + ((2^i : ℕ) : ℤ)) = physicalDyadicStarts i := by
    simp only [physicalDyadicStarts, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    congr 1
    ring
  have hiLogNat : (b/2)*L ≤ Real.log ((2^i : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hiLog
  have h := hreplace S hS I patterns cuts bounds ζt kt Kt D (2^i) ((2 : ℤ)^i)
    hbounds hsum hKt hcut (by positivity) hiLogNat
  simpa only [hstarts] using h
end Bounty
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_three_errors_power_budget {L F : ℝ} (hL : 3 ≤ L)
    {N : ℕ} (hN : 0 < N) :
    3 * L ^ (-(F + 1) * (N : ℝ)) ≤ (L ^ (-F)) ^ N := by
  have hL0 : 0 < L := by linarith
  have hLN : (3 : ℝ) ≤ L ^ N :=
    hL.trans (le_self_pow₀ (by linarith : 1 ≤ L) (Nat.ne_zero_of_lt hN))
  have hproduct : L ^ (-(F + 1) * (N : ℝ)) * L ^ (N : ℝ) = (L ^ (-F)) ^ N := by
    rw [← Real.rpow_add hL0, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  calc
    _ ≤ L ^ N * L ^ (-(F + 1) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hLN (Real.rpow_nonneg hL0.le _)
    _ = (L ^ (-F)) ^ N := by rw [mul_comm, ← Real.rpow_natCast, hproduct]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_central_moment_of_three_errors {L F : ℝ} (hL : 3 ≤ L)
    {N : ℕ} (hN : 0 < N) (moment model : ℂ)
    (hfinite : ‖moment - model‖ ≤ L ^ (-(F + 1) * (N : ℝ)))
    (hmodel : ‖model‖ ≤ 2 * L ^ (-(F + 1) * (N : ℝ))) :
    moment.re ≤ (L ^ (-F)) ^ N := by
  have hnorm : ‖moment‖ ≤ 3 * L ^ (-(F + 1) * (N : ℝ)) := by
    calc
      ‖moment‖ ≤ ‖moment - model‖ + ‖model‖ := norm_le_norm_sub_add _ _
      _ ≤ L ^ (-(F + 1) * (N : ℝ)) + 2 * L ^ (-(F + 1) * (N : ℝ)) :=
        (add_le_add) hfinite hmodel
      _ = _ := by ring
  exact (Complex.re_le_norm moment).trans (hnorm.trans (root_three_errors_power_budget hL hN))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_finite_error_as_power {L F : ℝ} (hL : 0 < L) (N : ℕ) :
    Real.exp (-F * (N : ℝ) * Real.log L) = L ^ (-F * (N : ℝ)) := by
  rw [Real.rpow_def_of_pos hL]
  congr 1
  ring
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end

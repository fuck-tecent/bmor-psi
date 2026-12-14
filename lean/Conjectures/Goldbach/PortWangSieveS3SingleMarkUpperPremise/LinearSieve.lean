import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers
import Mathlib
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Parameters
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Integrals
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Mass

section

/- Adapted from PortWangSieveS7ThirdBandSingleMarkUpper/Density.lean
(Goldbach-Proofs, subfish-zhou/goldbach-lean, revision f600e1b8, Apache-2.0).
The moving-domain estimate does not use a fixed upper endpoint, so extend
this specialization to 11/2. -/

section
namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve

open Topology

theorem upperRosserDensity_at_natCeil_of_allDepth3
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (S : BoundingSieve)
    {C K d Δ : ℝ} (hall : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (D : ℕ) (s : ℝ)
    (hD : 2 ≤ D) (hslo : 3 / 2 ≤ s) (_hshi : s ≤ 11/2)
    (hsSigma : s ≤ sourceSigma (D : ℝ) d)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hcut : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let m : ℕ := S.prodPrimes.primeFactors.card
  let N : ℕ := 2 * m + 1
  have hNodd : Odd N := by dsimp [N]; exact ⟨m, by omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hNodd]
    linarith
  have hSuzuki := hall N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hfinite := finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    H hH m (by linarith : 1 < s)
  have hVeq : suzukiVProduct S (z : ℝ) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold suzukiVProduct
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · intro hp
      exact ⟨hp, by simpa [z] using hcut p hp⟩
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith : 0 < s)]
      linarith
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact lt_of_lt_of_le (hcut p hp) hzD
  have hexact := upperRosserSuzukiExactBridge S D z (by omega) hlevel
    (by simpa [z] using hcut)
  dsimp only [N, m, z] at hSuzuki hexact ⊢
  rw [hVeq] at hSuzuki
  have hprod : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    rw [← hVeq]
    exact (suzukiVProduct_pos S (z : ℝ)).le
  calc
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
          suzukiActualT S
            (2 * S.prodPrimes.primeFactors.card + 1) D z := by
              simpa [z] using hexact
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (finiteSourceLayer 1 2
              (2 * S.prodPrimes.primeFactors.card + 1) s +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H
                (2 * S.prodPrimes.primeFactors.card + 1)
                (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          gcongr
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          have hf := hfinite
          dsimp [m] at hf
          nlinarith

theorem exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth3
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D → ∀ s : ℝ,
              3 / 2 ≤ s → s ≤ 11/2 → s ≤ sourceSigma (D : ℝ) d →
              2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
              (∀ p ∈ S.prodPrimes.primeFactors,
                p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
              S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
                AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
                  (suzukiContinuousUpperFactor s +
                    C * Real.exp (Real.sqrt K) *
                      errorEnvelope H
                        (2 * S.prodPrimes.primeFactors.card + 1)
                        (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  obtain ⟨C1min, hC1min, hall⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC, hdepth⟩ := hall C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC, ?_⟩
  intro S K hK hlocal D hD s hslo hshi hsSigma hz2 hcut
  exact upperRosserDensity_at_natCeil_of_allDepth3 H hH S
    (hdepth S K hK hlocal) D s hD hslo hshi hsSigma hz2 hcut

/-- The workbench's uniform upper density theorem specializes to the actual
    Rosser coefficients used here with multiplicative density `1/φ(d)`. -/
theorem rosser_upper_density3 {s ε : ℝ} (hs : 3 / 2 ≤ s) (hs' : s ≤ 11/2) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      oddTotientMass D (rosserArithmeticWeight P D true) ≤
        rosserDensityProduct P * (suzukiContinuousUpperFactor s + ε) := by
  classical
  obtain ⟨K, hK, hlocal⟩ := rosser_band_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth3
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hup⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hUB := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s) jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) ε hε)
  filter_upwards [hUB, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hUB hD hD₂
  intro P hp hcut
  let S := rosserBand P hp
  let V := rosserDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := hcut p (hf ▸ h)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    apply prod_congr rfl
    intro p h
    change 1 - GoldbachRoughFifth.progressionDensity p = _
    rw [GoldbachRoughFifth.progressionDensity_prime (hp p h).1]
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have h := hup S K hK (hlocal P hp) D hD₂ s hs hs' (hσ _ hD) hz hc
  have hp' := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (z := (z : ℝ))
    (fun p h => by exact_mod_cast hc p h)
  rw [← hp', he] at h
  have hmass := rosserBand_mainSum_eq_oddTotientMass P D true hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight S.prodPrimes D) = _ at hmass
  rw [hmass] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hUB _).2.le) hV)

end
end Dyadic2k.RI
end

end

section

/- Adapted from PortWangSieveS7ThirdBandSingleMarkUpper/Price.lean and
PortWangSieveS4S5S6SingleMarkUpperPremises (Goldbach-Proofs,
subfish-zhou/goldbach-lean, revision f600e1b8, Apache-2.0).
Recomputed on [9/100,25/128] with a longer polynomial, a third layer
remainder and a directed-rounding certificate. -/
section

/-!
A polynomial upper bound for the second term of the upper linear
sieve. The coordinate v = (t - 2) / t runs from 0 to at most 5/9.
-/
noncomputable section
namespace WangS3
open Set MeasureTheory

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def logCap (v : ℝ) := 2*v + 2/3*v^3 + 2/5*v^5 + 2/7*v^7 +
    2/9*v^9 + 2/11*v^11 + 2/13*v^13 + 1/5*v^15

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private def gap (v : ℝ) := logCap v - (Real.log (1+v) - Real.log (1-v))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem logCap_deriv (v : ℝ) :
    HasDerivAt logCap (2 + 2*v^2 + 2*v^4 + 2*v^6 + 2*v^8 +
    2*v^10 + 2*v^12 + 3*v^14) v := by
  have h := hasDerivAt_id' v
  unfold logCap
  convert ((((((((h.const_mul 2).add
    ((h.pow 3).const_mul (2/3))).add
    ((h.pow 5).const_mul (2/5))).add
    ((h.pow 7).const_mul (2/7))).add
    ((h.pow 9).const_mul (2/9))).add
    ((h.pow 11).const_mul (2/11))).add
    ((h.pow 13).const_mul (2/13))).add
    ((h.pow 15).const_mul (1/5))) using 1
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem gap_deriv {v : ℝ} (hv : v ∈ Icc (0:ℝ) (5/9)) :
    HasDerivAt gap (2 + 2*v^2 + 2*v^4 + 2*v^6 + 2*v^8 +
    2*v^10 + 2*v^12 + 3*v^14 - (1/(1+v) - (-1)/(1-v))) v := by
  have hp : 1+v ≠ 0 := by linarith [hv.1]
  have hm : 1-v ≠ 0 := by linarith [hv.2]
  have h := hasDerivAt_id' v
  exact (logCap_deriv v).sub (((h.const_add 1).log hp).sub ((h.const_sub 1).log hm))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem gap_deriv_nonneg {v : ℝ} (hv : v ∈ Icc (0:ℝ) (5/9)) : 0 ≤ deriv gap v := by
  rw [(gap_deriv hv).deriv]
  have hp : 0 < 1+v := by linarith [hv.1]
  have hm : 0 < 1-v := by linarith [hv.2]
  have h1 : 0 ≤ 1-3*v^2 := by nlinarith [hv.1,hv.2]
  have he : 2 + 2*v^2 + 2*v^4 + 2*v^6 + 2*v^8 +
    2*v^10 + 2*v^12 + 3*v^14 - (1/(1+v) - (-1)/(1-v)) =
      v^14 * (1-3*v^2) / ((1+v)*(1-v)) := by
    field_simp
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem logCap_bound {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 5/9) :
    Real.log (1+v) - Real.log (1-v) ≤ logCap v := by
  have h : MonotoneOn gap (Icc (0:ℝ) (5/9)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun _ hx => (gap_deriv hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (gap_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
    · exact fun _ hx => gap_deriv_nonneg (interior_subset hx)
  have h0 : gap 0 = 0 := by simp [gap, logCap]
  have hh := h (show 0 ∈ Icc (0:ℝ) (5/9) from ⟨le_rfl,by norm_num⟩) ⟨hv,hu⟩ hv
  rw [h0, gap, sub_nonneg] at hh
  exact hh

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def vCoord (t : ℝ) := (t-2)/t

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem coord_range {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 9/2) : 0 ≤ vCoord t ∧ vCoord t ≤ 5/9 := by
  have h : 0 < t := by linarith
  unfold vCoord
  exact ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).mpr (by linarith)⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem log_bound {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 9/2) : Real.log (t-1) ≤ logCap (vCoord t) := by
  obtain ⟨h₁,h₂⟩ := coord_range ht hu
  have h := logCap_bound h₁ h₂
  have hp : 0 < 1+vCoord t := by linarith
  have hm : 0 < 1-vCoord t := by linarith
  have h0 : 0 < t := by linarith
  rw [← Real.log_div hp.ne' hm.ne'] at h
  have he : (1+vCoord t)/(1-vCoord t) = t-1 := by
    rw [div_eq_iff hm.ne', vCoord]
    field_simp
    ring
  rwa [he] at h

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem log_ratio_upper {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y/x) ≤ ((y-x)*(x+y))/(2*x*y) := by
  have hy := hx.trans_le hxy
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg ((one_le_div hx).mpr hxy))
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hy hx)] at h
  exact h.trans_eq (by field_simp; ring)

end WangS3

end
end

section

/-! Polynomial primitive bounding the integral over the interval 3 ≤ s ≤ 5.5. -/
noncomputable section
namespace WangS3
open Set MeasureTheory

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def poly (v : ℝ) : ℝ :=
  (v^2 + 2/3*v^3 + 2/3*v^4 +
    8/15*v^5 + 23/45*v^6) +
  (46/105*v^7 + 44/105*v^8 + 352/945*v^9 +
    563/1575*v^10 + 1126/3465*v^11) +
  (3254/10395*v^12 + 13016/45045*v^13 + 88069/315315*v^14 +
    176138/675675*v^15 + 185147/720720*v^16) +
  (10891/45045*v^17 + 185147/810810*v^18 + 185147/855855*v^19 +
    185147/400400*v^20)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def polyD (v : ℝ) : ℝ :=
  (2*v + 2*v^2 + 8/3*v^3 +
    8/3*v^4 + 46/15*v^5) +
  (46/15*v^6 + 352/105*v^7 + 352/105*v^8 +
    1126/315*v^9 + 1126/315*v^10) +
  (13016/3465*v^11 + 13016/3465*v^12 + 176138/45045*v^13 +
    176138/45045*v^14 + 185147/45045*v^15) +
  (185147/45045*v^16 + 185147/45045*v^17 + 185147/45045*v^18 +
    185147/20020*v^19)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem subsum_deriv_0 (v : ℝ) :
    HasDerivAt (fun v : ℝ => v^2 + 2/3*v^3 + 2/3*v^4 +
    8/15*v^5 + 23/45*v^6) (2*v + 2*v^2 + 8/3*v^3 +
    8/3*v^4 + 46/15*v^5) v := by
  have h := hasDerivAt_id' v
  convert (((((h.pow 2).add
    ((h.pow 3).const_mul (2/3))).add
    ((h.pow 4).const_mul (2/3))).add
    ((h.pow 5).const_mul (8/15))).add
    ((h.pow 6).const_mul (23/45))) using 1
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem subsum_deriv_1 (v : ℝ) :
    HasDerivAt (fun v : ℝ => 46/105*v^7 + 44/105*v^8 + 352/945*v^9 +
    563/1575*v^10 + 1126/3465*v^11) (46/15*v^6 + 352/105*v^7 + 352/105*v^8 +
    1126/315*v^9 + 1126/315*v^10) v := by
  have h := hasDerivAt_id' v
  convert ((((((h.pow 7).const_mul (46/105)).add
    ((h.pow 8).const_mul (44/105))).add
    ((h.pow 9).const_mul (352/945))).add
    ((h.pow 10).const_mul (563/1575))).add
    ((h.pow 11).const_mul (1126/3465))) using 1
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem subsum_deriv_2 (v : ℝ) :
    HasDerivAt (fun v : ℝ => 3254/10395*v^12 + 13016/45045*v^13 + 88069/315315*v^14 +
    176138/675675*v^15 + 185147/720720*v^16) (13016/3465*v^11 + 13016/3465*v^12 + 176138/45045*v^13 +
    176138/45045*v^14 + 185147/45045*v^15) v := by
  have h := hasDerivAt_id' v
  convert ((((((h.pow 12).const_mul (3254/10395)).add
    ((h.pow 13).const_mul (13016/45045))).add
    ((h.pow 14).const_mul (88069/315315))).add
    ((h.pow 15).const_mul (176138/675675))).add
    ((h.pow 16).const_mul (185147/720720))) using 1
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem subsum_deriv_3 (v : ℝ) :
    HasDerivAt (fun v : ℝ => 10891/45045*v^17 + 185147/810810*v^18 + 185147/855855*v^19 +
    185147/400400*v^20) (185147/45045*v^16 + 185147/45045*v^17 + 185147/45045*v^18 +
    185147/20020*v^19) v := by
  have h := hasDerivAt_id' v
  convert (((((h.pow 17).const_mul (10891/45045)).add
    ((h.pow 18).const_mul (185147/810810))).add
    ((h.pow 19).const_mul (185147/855855))).add
    ((h.pow 20).const_mul (185147/400400))) using 1
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem poly_deriv (v : ℝ) : HasDerivAt poly (polyD v) v :=
  (((subsum_deriv_0 v).add (subsum_deriv_1 v)).add
    (subsum_deriv_2 v)).add (subsum_deriv_3 v)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cap_le_polyD {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 5/9) :
    logCap v ≤ polyD v * (1-v) := by
  have h : 0 ≤ 5/9-v := by linarith
  rw [← sub_nonneg, show polyD v * (1-v) - logCap v = 185147/20020*v^19*(5/9-v) by
    unfold polyD logCap; ring]
  positivity

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def majorant (t : ℝ) : ℝ := polyD (vCoord t) * ((1-vCoord t)/t)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem majorant_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => poly (vCoord x)) (majorant t) t := by
  have h := hasDerivAt_id' t
  have hv : HasDerivAt vCoord ((1-vCoord t)/t) t := by
    unfold vCoord
    convert ((h.sub_const 2).div h ht.ne') using 1
    field_simp
  exact (poly_deriv _).comp t hv

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem density_le {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 9/2) :
    Real.log (t-1)/t ≤ majorant t := by
  obtain ⟨hv,hv'⟩ := coord_range ht hu
  rw [majorant,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((log_bound ht hu).trans (cap_le_polyD hv hv')) (by linarith)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem integral_upper {s : ℝ} (hl : 3 ≤ s) (hu : s ≤ 11/2) :
    (∫ t in (2:ℝ)..(s-1), Real.log (t-1)/t) ≤ poly ((s-3)/(s-1)) := by
  have ht : 2 ≤ s-1 := by linarith
  have hmem {t : ℝ} (ht' : t ∈ uIcc 2 (s-1)) : 0 < t ∧ 0 < t-1 := by
    rw [uIcc_of_le ht] at ht'
    constructor <;> linarith only [ht'.1]
  have hf : IntervalIntegrable (fun t : ℝ => Real.log (t-1)/t) volume 2 (s-1) := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    obtain ⟨h₁,h₂⟩ := hmem h
    have hc : ContinuousAt (fun x : ℝ => x-1) t := by fun_prop
    exact ((hc.log h₂.ne').div (continuousAt_id' t) h₁.ne').continuousWithinAt
  have hg : IntervalIntegrable majorant volume 2 (s-1) := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    have ht' := (hmem h).1
    have hd : Continuous polyD := by unfold polyD; fun_prop
    have hv : ContinuousAt vCoord t := by
      exact ((continuousAt_id' t).sub continuousAt_const).div (continuousAt_id' t) ht'.ne'
    exact ((hd.continuousAt.comp hv).mul
      ((continuousAt_const.sub hv).div (continuousAt_id' t) ht'.ne')).continuousWithinAt
  have hi := intervalIntegral.integral_mono_on ht hf hg
    (fun _ h => density_le h.1 (by linarith only [h.2,hu]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ h => majorant_deriv (hmem h).1) hg] at hi
  rwa [show vCoord (s-1) = (s-3)/(s-1) by unfold vCoord; ring,
    show vCoord 2 = 0 by norm_num [vCoord],show poly 0 = 0 by norm_num [poly],sub_zero] at hi

end WangS3

end
end

end

section

/- Adapted from PortWangSieveS7ThirdBandSingleMarkUpper/Price.lean and
PortWangSieveS4S5S6SingleMarkUpperPremises (Goldbach-Proofs,
subfish-zhou/goldbach-lean, revision f600e1b8, Apache-2.0).
Recomputed on [9/100,25/128] with a longer polynomial, a third layer
remainder and a directed-rounding certificate. -/

/- Each contribution is rounded upwards to a multiple of 10⁻¹¹. -/
noncomputable section
namespace WangS3
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def logPrice (x y : ℝ) := (y-x)*(x+y)/(2*x*y)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def tail (s : ℝ) := max (s-5) 0 ^ 4 / 576
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def price (j : ℕ) : ℝ :=
  4 / ((9/100)*s j) * (1+poly ((s j-3)/(s j-1))+tail (s j)) * logPrice (a j) (b j)

namespace Grid

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def X (j : ℕ) := 294912+337*j
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def U (j : ℕ) := 239977472+210625*(1023-j)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def Y (j : ℕ) := U j+552960000
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def V (j : ℕ) := U j+368640000
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def Z (j : ℕ) := Y j-921600000
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def terms (u v : ℕ) : ℕ :=
  4313509200*v^20 + 4313509200*u^2*v^18 + 2875672800*u^3*v^17 +
    2875672800*u^4*v^16 + 2300538240*u^5*v^15 + 2204682480*u^6*v^14 +
    1889727840*u^7*v^13 + 1807565760*u^8*v^12 + 1606725120*u^9*v^11 +
    1541908368*u^10*v^10 + 1401734880*u^11*v^9 + 1350279840*u^12*v^8 +
    1246412160*u^13*v^7 + 1204783920*u^14*v^6 + 1124464992*u^15*v^5 +
    1108104795*u^16*v^4 + 1042922160*u^17*v^3 + 984982040*u^18*v^2 +
    933140880*u^19*v^1 + 1994588631*u^20
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def num (j : ℕ) := 1380352000000*(2*X j+337)*
  (terms (U j) (V j)*576*184320000^4+Z j^4*4313509200*V j^20)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def den (j : ℕ) := X j*(X j+337)*Y j*4313509200*V j^20*576*184320000^4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def roundUp (j : ℕ) := num j * 10^11 / den j + 1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def total : ℕ → ℕ
  | 0 => 0
  | n+1 => total n + roundUp n

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem exact_total : total 1024 = 969437819673 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem total_sum (n : ℕ) : total n = ∑ j ∈ range n, roundUp j := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem x_pos (j : ℕ) : 0 < X j := by unfold X; omega
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem y_lower {j : ℕ} (_hj : j < 1024) : 552960000 < Y j := by unfold Y U; omega
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem v_pos {j : ℕ} (_hj : j < 1024) : 0 < V j := by unfold V; omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem price_log (j : ℕ) : logPrice (a j) (b j) =
    (337*(2*(X j:ℝ)+337))/(2*X j*((X j:ℝ)+337)) := by
  have hx : 0 < (X j:ℝ) := by exact_mod_cast x_pos j
  have ha : a j = (X j:ℝ)/3276800 := by unfold a X; push_cast; ring
  have hb : b j = ((X j:ℝ)+337)/3276800 := by unfold b X; push_cast; ring
  rw [ha,hb,logPrice]
  field_simp
  ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem adjust {y : ℝ} (hy : 552960000 < y) :
    4 / ((9/100)*(y/184320000)) = 8192000000/y ∧
    (y/184320000-3)/(y/184320000-1) = (y-552960000)/(y-184320000) := by
  have h₁ : 0 < y := by linarith
  have h₂ : 0 < y-184320000 := by linarith
  have h₃ : 0 < y/184320000-1 := by linarith
  constructor <;> field_simp <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem price_fraction {j : ℕ} (hj : j < 1024) :
    4 / ((9/100)*s j) = 8192000000/(Y j:ℝ) ∧
    (s j-3)/(s j-1) = (U j:ℝ)/(V j:ℝ) := by
  have hy := y_lower hj
  have he : s j = (Y j:ℝ)/184320000 := by
    unfold s b Y U
    push_cast [Nat.cast_sub (show j ≤ 1023 by omega)]
    ring
  have hU : (U j:ℝ) = (Y j:ℝ)-552960000 := by
    unfold Y
    push_cast
    ring
  have hV : (V j:ℝ) = (Y j:ℝ)-184320000 := by
    unfold V Y
    push_cast
    ring
  rw [he,hU,hV]
  exact adjust (by exact_mod_cast hy)


set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem tail_eq {j : ℕ} (hj : j < 1024) :
    tail (s j) = ((Z j:ℝ)/184320000)^4/576 := by
  have he : s j = (Y j:ℝ)/184320000 := by
    unfold s b Y U
    push_cast [Nat.cast_sub (show j ≤ 1023 by omega)]
    ring
  unfold tail Z
  rw [he]
  by_cases hz : 921600000 ≤ Y j
  · have hy : (921600000:ℝ) ≤ (Y j:ℝ) := by exact_mod_cast hz
    rw [max_eq_left (by linarith : 0 ≤ (Y j:ℝ)/184320000-5),Nat.cast_sub hz]
    push_cast
    ring
  · have hy : (Y j:ℝ) < 921600000 := by exact_mod_cast lt_of_not_ge hz
    rw [max_eq_right (by linarith : (Y j:ℝ)/184320000-5 ≤ 0), Nat.sub_eq_zero_of_le (by omega)]
    norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem terms_cast (u v : ℕ) (hv : 0 < v) :
    1+poly ((u:ℝ)/v) = (terms u v:ℝ)/(4313509200*(v:ℝ)^20) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  unfold poly terms
  push_cast
  field_simp
  ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem rearrange {x y u v z : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) :
    8192000000/y * (u/(4313509200*v^20)+(z/184320000)^4/576) * ((337*(2*x+337))/(2*x*(x+337))) =
      1380352000000*(2*x+337)*(u*576*1154223326374133760000000000000000+z^4*4313509200*v^20)/
        (x*(x+337)*y*4313509200*v^20*576*1154223326374133760000000000000000) := by
  field_simp
  ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem price_eq {j : ℕ} (hj : j < 1024) :
    price j = (num j:ℝ)/(den j:ℝ) := by
  obtain ⟨he,hu⟩ := price_fraction hj
  rw [price,he,hu,terms_cast _ _ (v_pos hj),tail_eq hj,price_log,num,den]
  push_cast
  have hy : 0 < Y j := (by decide : 0 < 552960000).trans (y_lower hj)
  exact rearrange (Nat.cast_pos.mpr (x_pos j)) (Nat.cast_pos.mpr hy)
    (Nat.cast_pos.mpr (v_pos hj))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem price_le {j : ℕ} (hj : j < 1024) : price j ≤ (roundUp j:ℝ)/10^11 := by
  rw [price_eq hj]
  have hd : 0 < den j := by
    have hx := x_pos j
    have hy : 0 < Y j := (by decide : 0 < 552960000).trans (y_lower hj)
    have hv := v_pos hj
    unfold den
    positivity
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by norm_num)]
  have h : num j*10^11 < roundUp j * den j :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le

end Grid

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prices_total : (∑ j ∈ range 1024, price j) ≤ 9694379/1000000 := by
  refine (sum_le_sum (fun j hj => Grid.price_le (mem_range.mp hj))).trans ?_
  rw [← sum_div,← Nat.cast_sum,← Grid.total_sum,Grid.exact_total]
  norm_num

end WangS3

end

end

section

/-! Estimates for the third interval of the upper linear sieve. The weighted
delay identities and the first interval data are those of WangSieve.Certificate
in PortWangSieveS1BaseCountLowerPremise/Integrals.lean (Goldbach-Proofs,
Apache-2.0). The new estimates integrate three elementary majorants. -/
noncomputable section
namespace WangSieve.Certificate.DelayData
open MeasureTheory

variable {A : ℝ} {tm tp : ℝ → ℝ} (h : DelayData A tm tp)
include h

private lemma first_linear {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2) :
    1 - tm (2+x) ≤ A * (x/2) := by
  have he := h.minus_first (2+x) (by linarith) (by linarith)
  rw [show 2+x-1=1+x by ring] at he
  have hl : Real.log (1+x) ≤ x := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2+x by positivity)
  rw [he, mul_left_comm (2+x)]
  exact mul_le_mul_of_nonneg_left (hl.trans (by nlinarith [sq_nonneg x])) h.amp

private lemma quadratic_upper {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 2) :
    1 + tp (3+u) ≤ A * (baseKernel u + u^2/12) := by
  have hi : IntervalIntegrable (fun x : ℝ => x/2) volume 0 u :=
    (show Continuous (fun x : ℝ => x/2) by fun_prop).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on hu
    (intervalIntegrable_const.sub (h.minus_integrable hu)) (hi.const_mul A)
    (fun _ hx => h.first_linear hx.1 (hx.2.trans hl))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,integral_id] at hm
  apply le_of_mul_le_mul_left _ (show 0 < 3+u by positivity)
  rw [h.upper_eq hu, mul_left_comm (3+u),mul_add (3+u),baseKernel,
    mul_one_div_cancel (by positivity : 3+u ≠ 0)]
  refine (add_le_add le_rfl hm).trans ?_
  rw [← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [pow_nonneg hu 3]) h.amp

private lemma cubic_lower_factor {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 2) :
    (4+u) * (1 - tm (4+u)) ≤ A * (Real.log (3+u) + u^3/36) := by
  have hi : IntervalIntegrable (fun x : ℝ => x^2/12) volume 0 u :=
    (show Continuous (fun x : ℝ => x^2/12) by fun_prop).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on hu
    (intervalIntegrable_const.add (h.plus_integrable hu))
    (((baseKernel_integrable hu).add hi).const_mul A)
    (fun _ hx => h.quadratic_upper hx.1 (hx.2.trans hl))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (baseKernel_integrable hu) hi,baseKernel_integral hu,
    intervalIntegral.integral_div,integral_pow] at hm
  rw [h.lower_eq hu]
  exact (add_le_add le_rfl hm).trans_eq (by norm_num; ring)

private lemma delayed_majorant {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 4) :
    1 - tm (2+x) ≤ A * (density x + max (x-2) 0 ^ 3 / 144) := by
  by_cases hu : x ≤ 2
  · rw [max_eq_right (by linarith : x-2 ≤ 0)]
    have he := h.minus_first (2+x) (by linarith) (by linarith)
    rw [show 2+x-1=1+x by ring] at he
    rw [density,zero_pow (by decide : (3:ℕ) ≠ 0),zero_div,add_zero,← mul_div_assoc,
      le_div_iff₀ (by positivity),mul_comm (1-tm _),he]
  · have hu' : 0 ≤ x-2 := by linarith
    have hm := h.cubic_lower_factor hu' (by linarith)
    rw [show 4+(x-2)=2+x by ring,show 3+(x-2)=1+x by ring] at hm
    apply le_of_mul_le_mul_left _ (show 0 < 2+x by positivity)
    refine hm.trans ?_
    rw [max_eq_left hu',mul_left_comm (2+x),mul_add (2+x),density,
      mul_div_cancel₀ _ (by positivity : 2+x ≠ 0)]
    exact mul_le_mul_of_nonneg_left (by linarith only [pow_nonneg hu' 4]) h.amp

omit h in
private lemma remainder_integral {T : ℝ} (ht : 0 ≤ T) :
    (∫ x in (0:ℝ)..T, max (x-2) 0 ^ 3) = max (T-2) 0 ^ 4 / 4 := by
  have low {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
      (∫ t in (0:ℝ)..x, max (t-2) 0 ^ 3) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..x, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hx]
        intro t ht
        dsimp only
        rw [max_eq_right (by linarith only [ht.2,hx'] : t-2 ≤ 0)]
        norm_num
      _ = 0 := by simp
  by_cases hu : T ≤ 2
  · rw [low ht hu,max_eq_right (by linarith : T-2 ≤ 0)]
    norm_num
  have hu' : 2 ≤ T := le_of_not_ge hu
  have hcont : Continuous (fun x : ℝ => max (x-2) 0 ^ 3) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 2)
      (hcont.intervalIntegrable 2 T),low (by norm_num) le_rfl,zero_add,
    max_eq_left (by linarith : 0 ≤ T-2)]
  calc
    _ = ∫ x in (2:ℝ)..T, (x-2)^3 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hu']
      intro t ht
      dsimp only
      rw [max_eq_left (by linarith only [ht.1] : 0 ≤ t-2)]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^3) 2,integral_pow]
      norm_num

theorem upper_third {T : ℝ} (ht : 0 ≤ T) (hu : T ≤ 4) :
    (3+T) * (1+tp (3+T)) ≤ A * (1 + primitive T + max (T-2) 0 ^ 4 / 576) := by
  have hi : IntervalIntegrable (fun x : ℝ => max (x-2) 0 ^ 3 / 144) volume 0 T :=
    (show Continuous (fun x : ℝ => max (x-2) 0 ^ 3 / 144) by fun_prop).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const.sub (h.minus_integrable ht))
    (((density_integrable ht).add hi).const_mul A)
    (fun _ hx => h.delayed_majorant hx.1 (hx.2.trans hu))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (density_integrable ht) hi,intervalIntegral.integral_div,remainder_integral ht] at hm
  rw [h.upper_eq ht]
  exact (add_le_add le_rfl hm).trans_eq (by unfold primitive; ring)

end WangSieve.Certificate.DelayData
end

end

section

/- Adapted from PortWangSieveS7ThirdBandSingleMarkUpper/Rate.lean,
Goldbach-Proofs, revision f600e1b8, Apache-2.0. The third interval uses
the weighted delay identities cited in sieve.Suzuki and the new estimate
in crate.Remainder. -/
noncomputable section
namespace WangS3
open Finset Filter WangSieve
open Dyadic2k.RI (rosserSieveAmplitude_eq)
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def rate (x y t e : ℝ) : ℝ :=
  (densityLimit (9/100)+e) * ((Real.log (y/x)+e) *
    (Real.exp e * (suzukiContinuousUpperFactor t+e)))

theorem rate_continuous (x y t : ℝ) : Continuous (rate x y t) := by
  unfold rate
  fun_prop

theorem factor_pos {t : ℝ} (ht : 1 < t) : 0 < suzukiContinuousUpperFactor t :=
  by exact add_pos_of_pos_of_nonneg zero_lt_one (suzuki_delay.plus_nonneg t ht)

theorem rate_zero (x y t : ℝ) :
    rate x y t 0 = densityLimit (9/100) * suzukiContinuousUpperFactor t * Real.log (y/x) := by
  simp only [rate,add_zero,Real.exp_zero,one_mul]
  ring


open WangSieve.Certificate

lemma primitive_to_poly {t : ℝ} (hl : 3 ≤ t) (hu : t ≤ 11/2) :
    primitive (t-3) ≤ poly ((t-3)/(t-1)) := by
  have hi := intervalIntegral.integral_comp_add_left (a := 0) (b := t-3)
    (fun x : ℝ => Real.log (x-1)/x) 2
  simp only [show ∀ x : ℝ, 2+x-1=1+x by intro x; ring,add_zero,
    show 2+(t-3)=t-1 by ring] at hi
  unfold primitive density
  rw [hi]
  exact integral_upper hl hu

theorem third_factor {t : ℝ} (hl : 3 ≤ t) (hu : t ≤ 11/2) :
    densityLimit (9/100) * suzukiContinuousUpperFactor t ≤
      4/((9/100)*t) * (1+poly ((t-3)/(t-1))+tail t) := by
  have ht : 0 < t := by linarith
  have h := suzuki_delay.upper_third (T := t-3) (by linarith) (by linarith)
  rw [show 3+(t-3)=t by ring, show t-3-2=t-5 by ring] at h
  have he : suzukiContinuousUpperFactor t ≤
      suzukiLowerSieveAmplitude/t * (1+poly ((t-3)/(t-1))+tail t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ t,suzukiContinuousUpperFactor]
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (primitive_to_poly hl hu)) le_rfl) suzuki_delay.amp)
  have hp : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  refine (mul_le_mul_of_nonneg_left he hp.le).trans_eq ?_
  rw [rosserSieveAmplitude_eq,densityLimit,Real.exp_neg]
  field_simp
  ring

theorem cell_rate {j : ℕ} (hj : j < 1024) :
    rate (a j) (b j) (s j) 0 ≤ price j := by
  obtain ⟨hl,hu⟩ := s_bounds hj
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  have hs : 1 < s j := by linarith
  have hx : 0 < a j := by linarith
  have hp : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have h := third_factor (by linarith only [hl]) hu
  rw [rate_zero,price]
  exact mul_le_mul h (log_ratio_upper hx hb.le) (Real.log_nonneg ((one_le_div hx).mpr hb.le))
    ((mul_pos hp (factor_pos hs)).le.trans h)

def thirdRate (e : ℝ) := ∑ j ∈ range 1024, rate (a j) (b j) (s j) e
set_option maxRecDepth 16384 in
theorem third_zero : thirdRate 0 < 969438/100000 := by
  unfold thirdRate
  refine lt_of_le_of_lt ?_ (prices_total.trans_lt (by norm_num : (9694379:ℝ)/1000000 < 969438/100000))
  exact sum_le_sum fun j hj => cell_rate (mem_range.mp hj)


set_option maxRecDepth 16384 in
theorem eventually_rate_bounds :
    ∀ᶠ e : ℝ in 𝓝 (0:ℝ), thirdRate e ≤ 969438/100000 := by
  have hc : Continuous thirdRate := by
    unfold thirdRate
    exact continuous_finsetSum (range 1024) (fun j _ => rate_continuous (a j) (b j) (s j))
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds third_zero)] with e h
  exact h.le
end WangS3

end

end

section

/-! A uniform upper density estimate for one interval of marked primes. -/
noncomputable section
namespace WangS3
open Finset Filter WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open WangS4 (mark_mass_le marks upperWeight)
open WangS4.Ordinary (mark_sum_nonneg)
open scoped Topology

structure Cell (x y z t : ℝ) : Prop where
  low : 9/100 ≤ x
  order : x ≤ y
  cost : y + z ≤ 58249/100000
  min_s : 3/2 ≤ t
  max_s : t ≤ 11/2
  gap : 9/100 * t < z

namespace Ordinary

variable {x y z t η e : ℝ} {N k : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem rosser_estimate (h : Cell x y z t) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) ≤
        rosserDensityProduct (largeQ η N) * (suzukiContinuousUpperFactor t+e) := by
  have ht : 0 < t := by linarith [h.min_s]
  have hz : 0 < z := by linarith [h.gap]
  filter_upwards [band_cut (by norm_num : (0:ℝ) ≤ 9/100) ht h.gap,
    (floor_power_tendsto hz).eventually (rosser_upper_density3 h.min_s h.max_s he)]
      with N hc hr η
  exact hr _ (fun _ hp => band_gt hp) (hc η)

theorem rate_estimate (h : Cell x y z t) (he : 0 < e) (hη : η < 1/100000)
    (hN : 1 < N) (hu : N ≤ 2^k) (hs : SeedPair η e N aL aU)
    (hm : (∑ q ∈ marks N x y, phiWeight q) ≤ Real.log (y/x)+e)
    (hr : oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) ≤
      rosserDensityProduct (largeQ η N) * (suzukiContinuousUpperFactor t+e))
    (hd : densityRatio (9/100) N ≤ densityLimit (9/100) + e) :
    (N:ℝ) * oddTotientMass (WangS3.totalLevel k) (upperWeight η x y z N aU) ≤
      rate x y t e * base N := by
  have ht : 1 < t := by linarith [h.min_s]
  have hy : 0 ≤ y := by linarith [h.low,h.order]
  have hz : 0 ≤ z := by linarith [h.gap]
  have hη' : η ≤ 9/100 := by linarith
  have hm' := mark_sum_nonneg N x y
  have hU := (density_nonneg η N).trans hs.massV
  have hQ := density_band_nonneg η (9/100) N
  have ht' := (add_pos (factor_pos ht) he).le
  have h₁ := (mul_le_mul_of_nonneg_left hr hU).trans
    (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg hQ ht'))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hm').trans
    (mul_le_mul_of_nonneg_right hm (mul_nonneg (hU.trans hs.massU) (mul_nonneg hQ ht')))
  have hmass : oddTotientMass (WangS3.totalLevel k) (upperWeight η x y z N aU) ≤
      rosserDensityProduct (primeSet (9/100) N) *
        ((Real.log (y/x)+e) * (Real.exp e * (suzukiContinuousUpperFactor t+e))) := by
    rw [mass_identity hs.upper hη' hN hu h.low hy hz h.cost, ← density_split hN.le hη']
    exact h₂.trans_eq (by unfold largeQ; ring)
  refine (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ), ← densityRatio_eq hN, mul_right_comm (densityRatio _ _),rate]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (hm'.trans hm) (mul_nonneg (Real.exp_pos e).le ht')))
    (base_pos universal_half hN).le

def Controlled (η e x y z t : ℝ) (N : ℕ) : Prop :=
  ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
    (N:ℝ) * oddTotientMass (WangS3.totalLevel k) (upperWeight η x y z N aU) ≤
      rate x y t e * base N

theorem eventually_controlled (h : Cell x y z t) (he : 0 < e) (hη : η < 1/100000) :
    ∀ᶠ N : ℕ in atTop, Controlled η e x y z t N := by
  have hx : 0 < x := by linarith [h.low]
  filter_upwards [mark_mass_le hx h.order he,rosser_estimate h he,
    densityRatio_bounds (by norm_num : (0:ℝ) < 9/100) (by norm_num) he,
    eventually_gt_atTop 1] with N hm hr hd hN
  unfold Controlled
  intro k hu aL aU hs
  exact rate_estimate h he hη hN hu hs hm (hr η) hd.2

end Ordinary

theorem main_cell {j : ℕ} (hj : j < nGrid) : Cell (a j) (b j) (d j) (s j) := by
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  obtain ⟨hl,hu⟩ := s_bounds hj
  exact ⟨ha,hb.le,(bd j).le,by linarith only [hl],hu,s_gap j⟩

def OrdinaryBound (c η : ℝ) (N k : ℕ) (seed : ArithmeticFunction ℝ) : Prop :=
  (∑ j ∈ range nGrid, (N:ℝ) * oddTotientMass (totalLevel k)
    (upperWeight η (a j) (b j) (d j) N seed)) ≤ c * base N

set_option maxRecDepth 16384 in
theorem ordinary_of_rates {c : ℝ}
    (hc : (∑ j ∈ range nGrid, rate (a j) (b j) (s j) 0) < c) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ η : ℝ, 0 < η → η < 1/100000 →
      ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
        OrdinaryBound c η N k aU := by
  let g := fun e : ℝ => ∑ j ∈ range nGrid, rate (a j) (b j) (s j) e
  have hg : Continuous g :=
    continuous_finsetSum (range nGrid) (fun j _ => rate_continuous (a j) (b j) (s j))
  have hh : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), g e < c :=
    hg.continuousAt.eventually (gt_mem_nhds (show g 0 < c from hc))
  obtain ⟨r,hr,hc'⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨r/2,half_pos hr,?_⟩
  intro e he he' η _ hη
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos he]
    linarith only [hr,he']
  have hs : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range nGrid,
      Ordinary.Controlled η e (a j) (b j) (d j) (s j) N := by
    exact (eventually_all_finset _).mpr (fun j hj =>
      Ordinary.eventually_controlled (main_cell (mem_range.mp hj)) he hη)
  filter_upwards [hs,eventually_gt_atTop 1] with N hs hN k hu aL aU hp
  have h := mul_le_mul_of_nonneg_right (hc' hdist).le (base_pos universal_half hN).le
  dsimp only [g] at h
  rw [sum_mul] at h
  exact (sum_le_sum (fun j hj => hs j hj k hu aL aU hp)).trans h

end WangS3
end

end

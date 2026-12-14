import Conjectures.Goldbach.OaildTwinRough.Products
import Conjectures.Goldbach.OaildTwinRough.Scale
import Conjectures.EmberEdisonNumberTheory.SuzukiLowerRosserDensity

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

/- Adapted with a new level and parameter from Conjectures.Goldbach.RoughFifthMass. -/
-- Source API from subfish-zhou/goldbach-lean, Apache-2.0,
-- commit 9d4c3a4010d42aedd9e7231bf94386019cfffccc.

open Filter
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers


theorem uniform_error_half
    (H : Section13HatLayers) {β C K s : ℝ}
    (hH : Section13HatContract H β) (hC : 0 ≤ C) (hs : 0 < s)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ depth : ℕ,
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
          (Real.log D) ^ (-(1 / 2 : ℝ)) ∧
      C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
          (Real.log D) ^ (-(1 / 2 : ℝ)) < ρ := by
  have hlog : Tendsto (fun D : ℝ => Real.log D) atTop atTop := Real.tendsto_log_atTop
  have hratio : Tendsto (fun D : ℝ => s ^ (16 : ℝ) / Real.log D) atTop (𝓝 0) :=
    hlog.const_div_atTop (s ^ (16 : ℝ))
  have hbase : Tendsto (fun D : ℝ => 1 + s ^ (16 : ℝ) / Real.log D) atTop (𝓝 1) := by
    simpa using (hratio.const_add 1)
  have hperturb : Tendsto
      (fun D : ℝ => (1 + s ^ (16 : ℝ) / Real.log D) ^ s) atTop (𝓝 1) := by
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  have hsqrt : Tendsto (fun D : ℝ => Real.sqrt (Real.log D)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hdecay' : Tendsto (fun D : ℝ => 1 / Real.sqrt (Real.log D)) atTop (𝓝 0) :=
    hsqrt.const_div_atTop 1
  have hlog_nonneg : ∀ᶠ D : ℝ in atTop, 0 ≤ Real.log D :=
    (eventually_ge_atTop (1 : ℝ)).mono fun D hD => Real.log_nonneg hD
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    apply tendsto_congr' (hlog_nonneg.mono ?_) |>.mpr hdecay'
    intro D hD
    rw [Real.rpow_neg hD, ← Real.sqrt_eq_rpow]
    simp only [one_div]
  have hsign : ∀ sign : ErrorSign, Tendsto
      (fun D : ℝ =>
        C * Real.exp (Real.sqrt K) *
          ((1 + s ^ (16 : ℝ) / Real.log D) ^ s * s * H.T sign s) *
            (Real.log D) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    intro sign
    have hp := hperturb.mul_const s |>.mul_const (H.T sign s)
    have hp' := (hp.const_mul (C * Real.exp (Real.sqrt K))).mul hdecay
    simpa only [mul_zero] using hp'
  have hplus := (tendsto_order.1 (hsign .plus)).2 ρ hρ
  have hminus := (tendsto_order.1 (hsign .minus)).2 ρ hρ
  filter_upwards [hplus, hminus, eventually_gt_atTop (1 : ℝ)] with D hDp hDm hD
  intro depth
  have hE : 0 ≤ errorEnvelope H depth D 16 s :=
    errorEnvelope_nonneg H depth hD hs.le
      (hH.positive (ErrorSign.ofDepth depth) s hs).le
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD.le
  have hnonneg :
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
        (Real.log D) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hE)
      (Real.rpow_nonneg hlog0 _)
  refine ⟨hnonneg, ?_⟩
  rcases Nat.even_or_odd depth with heven | hodd
  · rw [errorEnvelope_even heven]
    simpa [Real.rpow_natCast, Section13HatLayers.T] using hDm
  · rw [errorEnvelope_odd hodd]
    simpa [Real.rpow_natCast, Section13HatLayers.T] using hDp

lemma firstFactor_pos : 0 < suzukiContinuousLowerFactor (2001 / 1000) := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract (by norm_num) (by norm_num),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num)]
  have hA : 0 < suzukiLowerSieveAmplitude := by
    unfold suzukiLowerSieveAmplitude
    have h : 0 ≤ ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3 :=
      tsum_nonneg suzuki_oddLayer_at_three_nonneg
    linarith
  have hL : 0 < Real.log ((2001 : ℝ) / 1000 - 1) := Real.log_pos (by norm_num)
  positivity

lemma fixedLowerDensity {K : ℝ} (hK : 2 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ S : BoundingSieve, HasDimensionOneLocalProductBound S K →
      2 ≤ ⌈(D : ℝ) ^ (1 / (2001 / 1000 : ℝ))⌉₊ →
      let z := ⌈(D : ℝ) ^ (1 / (2001 / 1000 : ℝ))⌉₊
      c * suzukiVProduct S (z : ℝ) ≤
        LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  let s : ℝ := 2001 / 1000
  let c := suzukiContinuousLowerFactor s / 2
  have hc : 0 < c := half_pos firstFactor_pos
  have hs : 0 < s := by norm_num [s]
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.1 (uniform_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := s)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) hs c hc)
  refine ⟨c, hc, max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S hlocal hz
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let depth := 2 * ((suzukiSupportedBelow S z).card + 1)
  have herror := (hE (D : ℝ) hDE depth).2
  have hmain := h S K hK hlocal D hD₂ s (by norm_num [s]) (hσ (D : ℝ) hDσ) hz
  have hprod := (suzukiVProduct_pos S (z : ℝ)).le
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤ _ at hmain
  change c * suzukiVProduct S (z : ℝ) ≤ _
  rw [mul_comm c]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hprod) hmain
  change suzukiContinuousLowerFactor s / 2 ≤ _
  dsimp only [c, depth, z] at herror
  linarith only [herror]


namespace TwinLocal
open Finset MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple

theorem short_interval_product_input :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ N : ℕ, ∀ he : Even N,
      HasDimensionOneLocalProductBound (centralSieve N he) K := by
  obtain ⟨J,hJ,hbound⟩ := TwinLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J,le_max_left ..,?_⟩
  intro N he a b ha hab
  let B := (primorial N).primeFactors.filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b)
  have hprime (q) (hq : q ∈ B) : q.Prime ∧ 2 < q := by
    have hm := (mem_filter.mp hq).1
    rw [primorial_factors] at hm
    obtain ⟨_, hp, _, hnd⟩ := mem_filter.mp hm
    have hne : q ≠ 2 := fun e => hnd (e ▸ even_iff_two_dvd.mp he)
    exact ⟨hp,by have := hp.two_le; omega⟩
  change (∏ p ∈ B, (1 - progressionDensity p)⁻¹) ≤ _
  calc
    _ = ∏ p ∈ B, (1-1/((p:ℝ)-1))⁻¹ := by
      apply prod_congr rfl
      intro p hp
      rw [progressionDensity_prime (hprime p hp).1]
    _ ≤ Real.log b / Real.log a * (1 + J / Real.log a) :=
      hbound B hprime a b ha hab (fun _ hq => (mem_filter.mp hq).2)
    _ ≤ _ := by
      have hla : 0 < Real.log a := Real.log_pos (by linarith)
      have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
      gcongr
      exact le_max_right _ _

theorem local_sieve_table (N : ℕ) (he : Even N) (D z : ℕ)
    (hcut : ∀ p ∈ (primorial N).primeFactors, p < z) :
    suzukiVProduct (centralSieve N he) (z:ℝ) = sieveDensity N ∧
    (centralSieve N he).mainSum (lowerRosserWeight (primorial N) D) =
      lowerRosserSetDensitySum (centralSieve N he).nu D
        (suzukiSupportedBelow (centralSieve N he) z) := by
  constructor
  · change (∏ p ∈ (primorial N).primeFactors.filter (fun p : ℕ => (p:ℝ) < z),
        (1-progressionDensity p)) = _
    rw [Finset.filter_eq_self.mpr (fun p hp => by exact_mod_cast hcut p hp), primorial_factors]
    exact prod_congr rfl (fun p hp => by rw [progressionDensity_prime (mem_filter.mp hp).2.1])
  · have hcar : suzukiSupportedBelow (centralSieve N he) z = (primorial N).primeFactors :=
      Finset.filter_eq_self.mpr hcut
    rw [hcar]
    exact mainSum_lowerRosserWeight_eq_setDensitySum (centralSieve N he) D

end TwinLocal

open TwinLocal MathlibNt.SieveTheory.LinearSieve

def P (N : ℕ) : ℕ := TwinLocal.primorial (cut N ^ 5)
def wt (N : ℕ) := lowerRosserWeight (P N) (level N)
def moduli (N : ℕ) := (P N).divisors.filter fun d =>
  d < level N ∧ LowerRosserAdmissible (level N) d

lemma P_squarefree (N : ℕ) : Squarefree (P N) := primorial_squarefree _

lemma P_bound {N p : ℕ} (hp : p ∈ (P N).primeFactors) : p ≤ cut N := by
  rw [P, primorial_factors] at hp
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp (mem_filter.mp hp).2.2.1

lemma P_coprime (N : ℕ) : (P N).Coprime 2 :=
  (primorial_coprime (cut N ^ 5)).of_dvd_right (dvd_pow (even_iff_two_dvd.mp (even_cut N)) (by decide))

lemma wt_support (N : ℕ) (d : ℕ) (hh : d ∉ moduli N) :
    wt N d = 0 := by
  simp only [moduli, mem_filter] at hh
  unfold wt lowerRosserWeight
  exact ite_eq_right hh

lemma wt_abs (N d : ℕ) : |wt N d| ≤ 1 := by
  unfold wt lowerRosserWeight
  split_ifs <;> norm_num

lemma density_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c / Real.log N ≤ ∑ q ∈ moduli N, wt N q * (q.totient:ℝ)⁻¹ := by
  obtain ⟨K,hK,hlocal⟩ := short_interval_product_input
  obtain ⟨k,hk,D₀,hmain⟩ := fixedLowerDensity hK
  obtain ⟨u,hu,hden⟩ := sieveDensity_invlog_lower
  refine ⟨k*u/2,by positivity,?_⟩
  filter_upwards [cut_estimates, level_tends.eventually (eventually_ge_atTop D₀),
    eventually_ge_atTop (2:ℕ)] with N hc hD hN
  let M := cut N ^ 5
  have hM : 6 ≤ M := le_trans (by norm_num : 6 ≤ (2:ℕ)^5)
    (Nat.pow_le_pow_left (cut_ge N) 5)
  have he : Even M := (even_cut N).pow_of_ne_zero (by decide)
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hM' : (1:ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hlog : Real.log M ≤ 2 * Real.log N := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < M) hc.2.2.2
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  let z := ⌈(level N:ℝ) ^ (1/(2001/1000:ℝ))⌉₊
  have hz : 2 ≤ z := (cut_ge N).trans hc.1.le
  obtain ⟨hprod,htab⟩ := local_sieve_table M he (level N) z
    (fun p hp => (P_bound (N:=N) hp).trans_lt hc.1)
  have hlo := hmain (level N) hD (centralSieve M he) (hlocal M he) hz
  have hsum : (∑ q ∈ moduli N, wt N q * (q.totient:ℝ)⁻¹) =
      (centralSieve M he).mainSum (lowerRosserWeight (TwinLocal.primorial M) (level N)) := by
    change _ = ∑ q ∈ (P N).divisors, wt N q * (q.totient:ℝ)⁻¹
    apply sum_subset (filter_subset _ _)
    intro q _ hn
    rw [wt_support N q hn, zero_mul]
  rw [hsum,htab]
  refine le_trans ?_ hlo
  change _ ≤ k * suzukiVProduct (centralSieve M he) (z:ℝ)
  rw [hprod]
  calc
    _ = k * (u / (2 * Real.log N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left hu.le
      (Real.log_pos hM') hlog).trans (hden M hM he)) hk.le

end
end Conjectures.Goldbach.OaildTwinRough_aux

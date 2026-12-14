import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxWeight

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from modules below under
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach

The uniform prime-box sieve main term.
Adapted from Goldbach-Proofs, PortWangSieveS7ThirdBandSingleMarkUpper/Rate.lean
(Apache-2.0). The first interval of the Suzuki estimate is sufficient here.
The original sieve formulas are from subfish-zhou/goldbach-lean, RoughFifthMass,
revision 9d4c3a4010d42aedd9e7231bf94386019cfffccc, Apache-2.0.
-/
noncomputable section
namespace ChenBox.Switch
open Finset Filter WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology

def price (T : Tier) (e : ℝ) :=
  (densityLimit z + e) * (Real.exp e * (suzukiContinuousUpperFactor T.t + e))

theorem price_zero (T : Tier) : price T 0 < T.c := by
  have h1 : 1 < T.t := by linarith [T.min_s]
  have ht := t_pos T
  have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract h1 T.max_s
  have hf : suzukiContinuousUpperFactor T.t = 2 * Real.exp Real.eulerMascheroniConstant / T.t := by
    rw [suzukiContinuousUpperFactor, eq_div_iff ht.ne']
    rw [rosserSieveAmplitude_eq] at he
    linarith only [he]
  refine lt_of_eq_of_lt ?_ T.margin
  rw [price, add_zero, add_zero, Real.exp_zero, one_mul, hf, densityLimit, Real.exp_neg]
  have hz : 0 < z := by norm_num [z]
  field_simp
  ring

theorem price_tolerance (T : Tier) : ∃ e : ℝ, 0 < e ∧ price T e ≤ T.c := by
  have hc : Continuous (price T) := by unfold price; fun_prop
  have he : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), price T e < T.c :=
    (hc.continuousAt.eventually (gt_mem_nhds (price_zero T))).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,hp,h⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and he).exists
  exact ⟨e,hp,h.le⟩

variable {k L : ℕ} {η e : ℝ} {s a : ArithmeticFunction ℝ}

theorem rosser_bound (T : Tier) (he : 0 < e) :
    ∀ᶠ L : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass (D T L) (rosserArithmeticWeight (band η z L) (D T L) true) ≤
        rosserDensityProduct (band η z L) * (suzukiContinuousUpperFactor T.t + e) := by
  filter_upwards [band_cut (by norm_num [z] : 0 ≤ z) (t_pos T) T.gap,
    (floor_power_tendsto (d_pos T)).eventually (rosser_upper_density7 T.min_s
      (by linarith [T.max_s]) he)] with L hc hr η
  exact hr _ (fun _ hp => band_gt hp) (hc η)

theorem mass_bound (T : Tier) (hL : 1 < L) (hu : L ≤ 2^k)
    (he : 0 < e) (hη : η ≤ z) (hs : SeedPair η e L a s)
    (hr : oddTotientMass (D T L) (rosserArithmeticWeight (band η z L) (D T L) true) ≤
      rosserDensityProduct (band η z L) * (suzukiContinuousUpperFactor T.t + e))
    (hd : densityRatio z L ≤ densityLimit z + e)
    (hc : price T e ≤ T.c) :
    oddTotientMass (level k) (W T η L s) ≤ T.c * sing L / Real.log L := by
  have h1 : 1 < T.t := by linarith [T.min_s]
  have hf : 0 < suzukiContinuousUpperFactor T.t := by
    unfold suzukiContinuousUpperFactor
    linarith only [suzuki_delay.plus_nonneg T.t h1]
  have hU := (density_nonneg η L).trans hs.massV
  have hQ := density_band_nonneg η z L
  have h₁ := (mul_le_mul_of_nonneg_left hr hU).trans
    (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg hQ (add_pos hf he).le))
  let Y := Real.exp e * (suzukiContinuousUpperFactor T.t + e)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hmass : oddTotientMass (level k) (W T η L s) ≤ rosserDensityProduct (primeSet z L) * Y := by
    rw [mass_identity T hu hs.upper, ← density_split hL.le hη]
    exact h₁.trans_eq (by unfold Y; ring)
  have hs' : 0 < sing L := by linarith [sing_half L]
  have hl : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  refine hmass.trans ((le_div_iff₀ hl).mpr ?_)
  calc
    _ = (densityRatio z L * Y) * sing L := by unfold densityRatio; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hd hy).trans hc) hs'.le

/-- All conclusions, except the decomposition of the modulus weight. -/
structure Prepared (T : Tier) (η : ℝ) (k L : ℕ) (s : ArithmeticFunction ℝ) : Prop where
  seed : Seed η L s
  level₂ : 2 ≤ D T L
  mass : oddTotientMass (level k) (W T η L s) ≤ T.c * sing L / Real.log L
  upper : ∀ m : ℕ, (L:ℝ)^z < (m:ℝ) →
    (if m.Prime then (1:ℝ) else 0) ≤ divisorSum (W T η L s) m

theorem obtain_prepared (T : Tier) :
    ∃ η : ℝ, 0 < η ∧ η < 1/100000 ∧
      ∀ᶠ L : ℕ in atTop, ∀ k : ℕ, L ≤ 2^k → ∃ s, Prepared T η k L s := by
  obtain ⟨e,he,hc⟩ := price_tolerance T
  obtain ⟨η,hη,hη',hs⟩ := exists_seed_pair he
  have hz : η ≤ z := hη'.le.trans (by norm_num [z])
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [hs,level_ready T,rosser_bound T he,
    densityRatio_bounds (by norm_num [z] : 0 < z) (by norm_num [z]) he,
    eventually_gt_atTop 1] with L hs' hD hr hd hL k hu
  obtain ⟨a,s,hpair⟩ := hs'
  exact ⟨s,hpair.upper,hD.1,mass_bound T hL hu he hz hpair (hr η) hd.2 hc,
    prime_upper T hL.le hz hpair hD.1 (hD.2 η)⟩

end ChenBox.Switch
end

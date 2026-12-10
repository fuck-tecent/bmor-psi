import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.FirstSwitchLevelAsymptotic
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.ProfileIdentities
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserUpperDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles

/-! Uniform first-switch Rosser density from the fixed-parameter bounds. -/

open Filter Finset Set
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace Dyadic2k.RI
noncomputable section

def firstRosserParameter (t : ℝ) : ℝ := (design - t) / a

private def continuousUpperModel (s : ℝ) : ℝ :=
  suzukiLowerSieveAmplitude * ((1 + profilePrimitive (max 0 (s - 3))) / max 1 s)

private theorem continuousUpperModel_continuous : Continuous continuousUpperModel := by
  unfold continuousUpperModel
  apply Continuous.const_mul
  exact (continuous_const.add (profilePrimitive_max_continuous.comp (continuous_id.sub continuous_const))).div
    (continuous_const.max continuous_id) (fun s => (zero_lt_one.trans_le (le_max_left 1 s)).ne')

private theorem continuousUpperModel_eq {s : ℝ} (hs : 1 ≤ s) :
    continuousUpperModel s = suzukiLowerSieveAmplitude * rosserUpperProfile s := by
  simp only [continuousUpperModel, rosserUpperProfile, max_eq_right hs]

private theorem firstRosserParameter_mem {t : ℝ} (ht : t ∈ Icc a middle) :
    3 / 2 < firstRosserParameter t ∧ firstRosserParameter t < 4 := by
  have ha : 0 < a := by norm_num [a]
  unfold firstRosserParameter
  rw [lt_div_iff₀ ha, div_lt_iff₀ ha]
  constructor
  · have h : (3 / 2 : ℝ) * a < design - middle := by norm_num [a, design, middle, b]
    linarith [ht.2]
  · have h : design - a < 4 * a := by norm_num [a, design]
    linarith [ht.1]

set_option maxHeartbeats 500000 in
theorem firstRosser_density_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q ∈ switchPrimeBand ((2 ^ k : ℕ) : ℝ) a middle,
      let t := Real.log q / Real.log ((2 ^ k : ℕ) : ℝ)
      let D := firstSwitchLevel k (Nat.log 2 q)
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < cutoffLo k) →
        oddTotientMass D (rosserArithmeticWeight P D true) ≤
          rosserDensityProduct P *
            (suzukiLowerSieveAmplitude * rosserUpperProfile (firstRosserParameter t) + ε) := by
  classical
  let f := continuousUpperModel
  let L := firstRosserParameter
  have ha : 0 < a := by norm_num [a]
  have hL : Continuous L := by unfold L firstRosserParameter; fun_prop
  have hf : Continuous f := continuousUpperModel_continuous
  let I := Icc a middle
  have choose_parameter (t : I) :
      ∃ s ρ : ℝ, 3 / 2 ≤ s ∧ s ≤ 4 ∧ 0 < ρ ∧
        s * a + ρ < design - t.val ∧ f s < f (L t.val) + ε / 2 := by
    have hLₜ : 3 / 2 < L t.val ∧ L t.val < 4 := firstRosserParameter_mem t.property
    have hev := (hf.continuousAt (x := L t.val)).tendsto.eventually
      (eventually_lt_nhds (show f (L t.val) < f (L t.val) + ε / 2 by linarith))
    obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hev
    let δ := min (r / 2) ((L t.val - 3 / 2) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith [hLₜ.1])
    let s := L t.val - δ
    have hs : 3 / 2 ≤ s := by dsimp [s]; linarith [min_le_right (r / 2) ((L t.val - 3 / 2) / 2)]
    have hs' : s ≤ 4 := by dsimp [s]; linarith [hLₜ.2]
    have hclose : dist s (L t.val) < r := by
      rw [Real.dist_eq, show s - L t.val = -δ by dsimp [s]; ring, abs_neg, abs_of_pos hδ]
      linarith [min_le_left (r / 2) ((L t.val - 3 / 2) / 2)]
    let ρ := a * δ / 2
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hLt : L t.val * a = design - t.val := by unfold L firstRosserParameter; field_simp
    refine ⟨s, ρ, hs, hs', hρ, ?_, hnear hclose⟩
    rw [← hLt]
    dsimp [s, ρ]
    nlinarith [mul_pos ha hδ]
  choose s ρ hs hs' hρ hgap happ using choose_parameter
  let U (i : I) : Set ℝ :=
    {t | s i * a + ρ i < design - t} ∩ {t | f (s i) < f (L t) + ε / 2}
  have hU (i : I) : IsOpen (U i) :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_id)).inter
      (isOpen_lt continuous_const ((hf.comp hL).add continuous_const))
  have hcover : I ⊆ ⋃ i : I, U i := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, hgap ⟨t, ht⟩, happ ⟨t, ht⟩⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU hcover
  have hfixed (i : I) :
      ∀ᶠ k : ℕ in atTop, ∀ q ∈ switchPrimeBand ((2 ^ k : ℕ) : ℝ) a middle,
        let t := Real.log q / Real.log ((2 ^ k : ℕ) : ℝ)
        let D := firstSwitchLevel k (Nat.log 2 q)
        t ∈ U i → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
          (∀ p ∈ P, p < cutoffLo k) →
          oddTotientMass D (rosserArithmeticWeight P D true) ≤
            rosserDensityProduct P * (f (L t) + ε) := by
    let H (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)
    have hH : Tendsto H atTop atTop := by
      simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (rosser_upper_density (hs i) (hs' i) (by linarith : 0 < ε / 2))
    filter_upwards [hH.eventually_gt_atTop 1, firstSwitchLevel_eventually_ge K,
      firstSwitchLevel_eventually_lower (hρ i)] with k hk hD hlevel q hq
    dsimp only
    intro hi P hp hcut
    let D := firstSwitchLevel k (Nat.log 2 q)
    let t := Real.log q / Real.log (H k)
    have hsi : 0 < s i := by linarith [hs i]
    have hgap' : s i * a + ρ i < design - t := hi.1
    have h_exp : s i * a ≤ design - t - ρ i := by linarith
    have hpow : H k ^ (s i * a) ≤ (D : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hk.le h_exp).trans (hlevel q hq)
    have hroot : H k ^ a ≤ (D : ℝ) ^ (1 / s i) := by
      have hh := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / s i)
      rw [← Real.rpow_mul (by positivity : 0 ≤ H k),
        show s i * a * (1 / s i) = a by field_simp] at hh
      exact hh
    have hcut' (p : ℕ) (h : p ∈ P) : p < ⌈(D : ℝ) ^ (1 / s i)⌉₊ :=
      Nat.lt_ceil.mpr ((Nat.lt_ceil.mp (hcut p h)).trans_le hroot)
    have hu := hK D (hD q hq) P hp hcut'
    rw [suzukiUpperFactor_eq_rosserUpperProfile (by linarith [hs i]) (hs' i),
      ← continuousUpperModel_eq (by linarith [hs i])] at hu
    have hP : 0 ≤ rosserDensityProduct P := by
      unfold rosserDensityProduct
      apply prod_nonneg
      intro p hp'
      have h : (2 : ℝ) < p := by exact_mod_cast (hp p hp').2
      exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))
    have happ' : f (s i) < f (L t) + ε / 2 := hi.2
    have hbound : f (s i) + ε / 2 ≤ f (L t) + ε := by linarith
    exact hu.trans (mul_le_mul_of_nonneg_left hbound hP)
  have hall := (Filter.eventually_all_finset F).mpr fun i _ => hfixed i
  have hH : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hall, hH.eventually_gt_atTop 1] with k hk hk₀ q hq
  dsimp only
  intro P hp hcut
  let t := Real.log q / Real.log ((2 ^ k : ℕ) : ℝ)
  have ht : t ∈ I := switchPrimeBand_exponent_mem hk₀ hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ht)
  obtain ⟨hiF, hiU⟩ := mem_iUnion.mp hi
  have hu := hk i hiF q hq hiU P hp hcut
  change _ ≤ rosserDensityProduct P * (continuousUpperModel (firstRosserParameter t) + ε) at hu
  rwa [continuousUpperModel_eq (by linarith [(firstRosserParameter_mem ht).1])] at hu

end
end Dyadic2k.RI

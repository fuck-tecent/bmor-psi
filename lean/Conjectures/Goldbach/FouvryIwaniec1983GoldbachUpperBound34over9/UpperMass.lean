import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperWeights
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperBrun
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperSing

/-!
# The main term of the upper sieve

We evaluate the Rosser density at parameter two. The level exponent
0.5299 exceeds twice the final sifting exponent 0.2649, leaving room
for both roundings. Mertens' product over the odd primes cancels the
amplitude from the continuous sieve.

The density evaluation uses logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI
modules RosserProfiles and FullDensity (Apache-2.0, revision 0cfc678b7).
-/

noncomputable section
namespace FIGold

open Filter Finset Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open GoldbachReflectedMertens (oddPrimeProduct scaled_limit all_prime_mertens)
open scoped Topology

private theorem upper_mass_profile :
    suzukiContinuousUpperFactor 2 = Real.exp Real.eulerMascheroniConstant := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract (by norm_num : (1 : ℝ) < 2) (by norm_num)
  rw [rosserSieveAmplitude_eq] at h
  unfold suzukiContinuousUpperFactor
  linarith only [h]

private theorem upper_mass_cut :
    ∀ᶠ H : ℕ in atTop, upperZ H < ⌈(upperD H : ℝ) ^ ((1 : ℝ) / 2)⌉₊ := by
  have hgap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hgap.eventually_ge_atTop 6, eventually_ge_atTop 1] with H h6 hH
  change 6 ≤ (H : ℝ) ^ ((1 : ℝ) / 10000) at h6
  have hone : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hp := zero_lt_one.trans_le hone
  have h1 := Real.one_le_rpow hone (by norm_num : (0 : ℝ) ≤ 2649 / 10000)
  have h2 : (upperZ H : ℝ) ≤ 2 * (H : ℝ) ^ ((2649 : ℝ) / 10000) := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (H : ℝ) ^ ((2649 : ℝ) / 10000))).le.trans ?_
    linarith only [h1]
  rw [Nat.lt_ceil, Real.rpow_div_two_eq_sqrt 1 (Nat.cast_nonneg _), Real.rpow_one]
  apply Real.lt_sqrt_of_sq_lt
  calc
    _ ≤ (2 * (H : ℝ) ^ ((2649 : ℝ) / 10000)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 _
    _ < ((H : ℝ) ^ ((2649 : ℝ) / 10000)) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 10000) - 1 := by
      rw [mul_pow]
      have hsq := one_le_pow₀ (n := 2) h1
      linarith only [hsq, mul_le_mul_of_nonneg_left h6 (sq_nonneg
        ((H : ℝ) ^ ((2649 : ℝ) / 10000)))]
    _ = (H : ℝ) ^ ((5299 : ℝ) / 10000) - 1 := by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      norm_num
    _ < _ := by
      rw [sub_lt_iff_lt_add]
      exact Nat.lt_floor_add_one _

private def upperAmplitude : ℝ := Real.exp Real.eulerMascheroniConstant * (1 + 1 / 100000)

private theorem upperAmplitude_pos : 0 < upperAmplitude := by
  unfold upperAmplitude
  positivity

private theorem upper_mass_large (η : ℝ) :
    ∀ᶠ H : ℕ in atTop, oddTotientMass (upperD H)
      (rosserArithmeticWeight (upperQ η H) (upperD H) true) ≤
      rosserDensityProduct (upperQ η H) * upperAmplitude := by
  have hD : Tendsto upperD atTop atTop := upper_floor_tendsto (by norm_num)
  have he : 0 < Real.exp Real.eulerMascheroniConstant * (1 / 100000) := by positivity
  filter_upwards [hD.eventually (rosser_upper_density (s := 2) (by norm_num) (by norm_num) he),
    upper_mass_cut] with H hros hcut
  have hq (p : ℕ) (hp : p ∈ upperQ η H) : p.Prime ∧ 2 < p :=
    let h := largeRosserPrimes_mem (mem_filter.mp hp).1
    ⟨h.1,h.2.1⟩
  have h := hros _ hq (fun _ hp => (upperQ_info hp).2.2.2.2.trans_lt hcut)
  rwa [upper_mass_profile, ← mul_one_add] at h

private theorem upper_mass_product {η : ℝ} (hη : η < 1 / 100000)
    {H : ℕ} (hH : 1 ≤ H) :
    upperV η H * rosserDensityProduct (upperQ η H) =
      rosserDensityProduct ((oddPrimesUpTo (upperZ H)).filter fun p => ¬p ∣ H) := by
  have hle : ⌊(H : ℝ) ^ η⌋₊ ≤ upperZ H :=
    Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1 : ℝ) ≤ H)
        (show η ≤ 2649 / 10000 by linarith)).trans (Nat.le_ceil _)))
  have hsub : oddPrimesUpTo ⌊(H : ℝ) ^ η⌋₊ ⊆ oddPrimesUpTo (upperZ H) :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ hle))
  have hset : upperP η H ∪ upperQ η H =
      (oddPrimesUpTo (upperZ H)).filter (fun p => ¬p ∣ H) := by
    unfold upperP upperQ largeRosserPrimes
    rw [Nat.add_sub_cancel, ← filter_union, union_sdiff_of_subset hsub]
  unfold upperV rosserDensityProduct
  rw [← prod_union (upper_disjoint η H), hset]

private theorem upper_mass_Z : Tendsto upperZ atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 2649 / 10000)).comp tendsto_natCast_atTop_atTop)

private theorem upper_mass_singCut {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 100000) :
    ∀ᶠ H : ℕ in atTop, singCut H ≤ upperZ H := by
  filter_upwards [upper_mass_Z.eventually_ge_atTop 3, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop hη).bound zero_lt_one)] with H h3 hH h
  have hp : (1 : ℝ) ≤ H := by exact_mod_cast hH
  change ‖Real.log H‖ ≤ 1 * ‖(H : ℝ) ^ η‖ at h
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg H), one_mul,
    Real.norm_of_nonneg (by positivity)] at h
  exact max_le h3 (Nat.cast_le.mp ((Nat.floor_le (Real.log_natCast_nonneg H)).trans
    (h.trans ((Real.rpow_le_rpow_of_exponent_le hp
      (show η ≤ 2649 / 10000 by linarith)).trans (Nat.le_ceil _)))))

private def upperMultiplier : ℝ :=
  (1 + 1 / 100000) / 2 * Real.exp (1 / 100000) * upperAmplitude

private theorem upper_limit_margin :
    2 * Real.exp (-Real.eulerMascheroniConstant) * upperMultiplier <
      (3776 / 1000 : ℝ) * (2649 / 10000) := by
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 1 / 100000) (by norm_num)
  have he' : Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ = (1 + 1 / 100000) ^ 2 * Real.exp (1 / 100000) *
        (Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant) := by
      unfold upperMultiplier upperAmplitude
      ring
    _ < _ := by rw [he']; linarith only [he]

private theorem upper_mass_mertens :
    ∀ᶠ H : ℕ in atTop,
      Real.log H * oddPrimeProduct (upperZ H) * upperMultiplier ≤ 3776 / 1000 := by
  have hM := (scaled_limit all_prime_mertens (K := 1) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hM' : Tendsto (fun Z : ℕ => Real.log Z * oddPrimeProduct Z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant))) := by
    simpa only [Function.comp_def, one_mul, Nat.floor_natCast] using hM
  have hlim := (hM'.comp upper_mass_Z).mul_const upperMultiplier
  filter_upwards [hlim.eventually (gt_mem_nhds upper_limit_margin),
    eventually_gt_atTop 0] with H hlim hH
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  have hlog : 2649 / 10000 * Real.log H ≤ Real.log (upperZ H) := by
    rw [← Real.log_rpow hp]
    exact Real.log_le_log (by positivity) (Nat.le_ceil _)
  have hx := upper_odd_product_nonneg (upperZ H)
  have hy : 0 ≤ upperMultiplier := by
    have := upperAmplitude_pos
    unfold upperMultiplier
    positivity
  apply le_of_mul_le_mul_right _ (by norm_num : (0 : ℝ) < 2649 / 10000)
  refine le_trans ?_ (le_of_lt hlim)
  change _ ≤ Real.log (upperZ H) * oddPrimeProduct (upperZ H) * upperMultiplier
  exact (le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog hx) hy)

theorem upper_mass {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 100000) :
    ∀ᶠ H : ℕ in atTop, ∀ s, UpperBrun η H s → ∀ T, upperA H * upperD H ≤ T →
      Real.log (H : ℝ) * oddTotientMass T (upperW η H s) ≤ (3776 / 1000 : ℝ) * sing H := by
  filter_upwards [upper_mass_mertens, upper_mass_singCut hη hη', upper_density_product,
    upper_mass_large η, eventually_ge_atTop 1] with H hM hcut hd hl hH
  intro s hs T hT
  have hs0 : 0 ≤ oddTotientMass (upperA H) s := by
    apply le_trans _ hs.le_mass
    apply rosserDensityProduct_nonneg (upperP η H)
    intro p hp
    obtain ⟨_, hpr, ho⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact lt_of_le_of_ne hpr.two_le (fun he => (by decide : ¬ Odd (2 : ℕ)) (he.symm ▸ ho))
  have hq0 : 0 ≤ rosserDensityProduct (upperQ η H) :=
    rosserDensityProduct_nonneg _ (fun _ hp =>
      (largeRosserPrimes_mem (mem_filter.mp hp).1).2.1)
  have hlog := Real.log_natCast_nonneg H
  have hamp := upperAmplitude_pos
  have hw : oddTotientMass T (upperW η H s) ≤
      oddPrimeProduct (upperZ H) * upperMultiplier * sing H := by
    unfold upperW presievedUpper
    rw [oddTotientMass_convolution hT hs.support (upper_large_level η H)
      (fun _ _ => coprime_of_disjoint_prime_support (upper_disjoint η H)
        hs.prime (upper_large_support η H))]
    calc
      _ ≤ upperV η H * Real.exp (1 / 100000) *
          (rosserDensityProduct (upperQ η H) * upperAmplitude) :=
        (mul_le_mul_of_nonneg_left hl hs0).trans
          (mul_le_mul_of_nonneg_right hs.mass (mul_nonneg hq0 hamp.le))
      _ = upperV η H * rosserDensityProduct (upperQ η H) *
          (Real.exp (1 / 100000) * upperAmplitude) := by ring
      _ ≤ (oddPrimeProduct (upperZ H) * sing H / 2 * (1 + 1 / 100000)) *
          (Real.exp (1 / 100000) * upperAmplitude) := by
        rw [upper_mass_product hη' hH]
        exact mul_le_mul_of_nonneg_right (hd _ hcut) (by positivity)
      _ = _ := by unfold upperMultiplier; ring
  calc
    _ ≤ Real.log H * (oddPrimeProduct (upperZ H) * upperMultiplier * sing H) :=
      mul_le_mul_of_nonneg_left hw hlog
    _ = Real.log H * oddPrimeProduct (upperZ H) * upperMultiplier * sing H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (zero_le_one.trans (sing_one H))

end FIGold

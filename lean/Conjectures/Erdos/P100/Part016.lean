import Conjectures.Erdos.P100.Part015

section
namespace OAI
section
namespace Erdos3.CyclicCrootSisask
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def spectralIterations (epsilon p : ℝ) : ℕ :=
  ⌈(p + Real.log (16 / epsilon)) / Real.log 2⌉₊ + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def spectralIterationFactor (epsilon : ℝ) : ℝ :=
  (1 + Real.log (16 / epsilon)) / Real.log 2 + 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectralIterations_pos (epsilon p : ℝ) : 0 < spectralIterations epsilon p := by
  unfold spectralIterations
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectralIterations_le {epsilon p : ℝ} (hepsilon : 0 < epsilon)
    (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p) :
    (spectralIterations epsilon p : ℝ) ≤ spectralIterationFactor epsilon * (p + 1) := by
  have hlog : 0 ≤ Real.log (16 / epsilon) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hepsilon]
    linarith
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (p + Real.log (16 / epsilon)) / Real.log 2 by positivity)
  have hfirst : (spectralIterations epsilon p : ℝ) ≤
      (p + Real.log (16 / epsilon)) / Real.log 2 + 2 := by
    unfold spectralIterations
    push_cast
    linarith
  apply hfirst.trans
  unfold spectralIterationFactor
  apply (le_of_sub_nonneg ?_)
  have hid : ((1 + Real.log (16 / epsilon)) / Real.log 2 + 2) * (p + 1) -
      ((p + Real.log (16 / epsilon)) / Real.log 2 + 2) =
      (1 + p * Real.log (16 / epsilon)) / Real.log 2 + 2 * p := by ring
  rw [hid]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_pow_spectralIterations_mul_exp_le {epsilon p : ℝ} (hepsilon : 0 < epsilon) :
    (1 / 2 : ℝ) ^ spectralIterations epsilon p * Real.exp p ≤ epsilon / 16 := by
  let q := spectralIterations epsilon p
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  have hq : (p + Real.log (16 / epsilon)) / Real.log 2 ≤ (q : ℝ) := by
    apply (Nat.le_ceil _).trans
    dsimp [q, spectralIterations]
    exact_mod_cast Nat.le_succ _
  have hmul := (div_le_iff₀ htwo).mp hq
  have hpow : (1 / 2 : ℝ) ^ q = Real.exp (-((q : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : ℝ) < 2)]
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, one_div, inv_pow]
  calc
    (1 / 2 : ℝ) ^ q * Real.exp p = Real.exp (-((q : ℝ) * Real.log 2) + p) := by
      rw [hpow, ← Real.exp_add]
    _ ≤ Real.exp (-Real.log (16 / epsilon)) := Real.exp_le_exp.mpr (by linarith)
    _ = epsilon / 16 := by
      rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 16 / epsilon)]
      field_simp
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped NNReal Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem samplingDensity_le_of_smallDoubling
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A S T : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) (k : ℕ)
    {K : ℝ} (hK : 0 < K) (hdoubling : ((A + S).card : ℝ) ≤ K * A.card)
    (hcount : (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card)) :
    (S.card : ℝ) / (2 * K ^ k) ≤ T.card := by
  have hsumpos : (0 : ℝ) < (A + S).card := by exact_mod_cast (hA.add hS).card_pos
  have hden : 0 < ((A + S).card : ℝ) ^ k := pow_pos hsumpos _
  have hKden : 0 < 2 * K ^ k := mul_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (pow_pos hK _)
  apply le_trans _ hcount
  apply (div_le_div_iff₀ hKden hden).mpr
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hdoubling k
  calc
    _ ≤ (S.card : ℝ) * (K * A.card) ^ k :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow]; ring
namespace RelativeChangSanders
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem localChangDimension_half_le_of_card
    (B : CyclicBohr.Set N) {T : Finset (ZMod N)} (hT : T.Nonempty)
    {K : ℝ} (hK : 0 < K) (k : ℕ)
    (hcount : (B.carrier.card : ℝ) / (2 * K ^ k) ≤ T.card) :
    localChangDimension B T (1 / 2) ≤ 8 * (1 + Real.log 4 + k * Real.log K) := by
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hBpos : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.card_pos
  have hden : 0 < 2 * K ^ k := by positivity
  have hprod := (div_le_iff₀ hden).mp hcount
  have hratio : 2 * (B.carrier.card : ℝ) / T.card ≤ 4 * K ^ k := by
    rw [div_le_iff₀ hTpos]
    nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 2 * (B.carrier.card : ℝ) / T.card) hratio
  rw [Real.log_mul (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (pow_ne_zero k hK.ne'), Real.log_pow] at hlog
  unfold localChangDimension
  norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem localChangBaseScale_ge_of_dimension_le
    (B : CyclicBohr.Set N) (T : Finset (ZMod N)) (eta D : ℝ)
    (hD : localChangDimension B T eta ≤ D) :
    (100 * ((2 * max B.rank 1 : ℕ) : ℝ≥0) *
      ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹ ≤ localChangBaseScale B T eta := by
  have hcap : localChangCap B T eta ≤ ⌈D⌉₊ + 1 :=
    Nat.add_le_add_right (Nat.ceil_mono hD) 1
  have hcap' : ((2 * localChangCap B T eta + 1 : ℕ) : ℝ≥0) ≤
      ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcap) 1
  unfold localChangBaseScale
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hcap' (by positivity))
end RelativeChangSanders
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicCrootSisask
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def samplingCubicFactor (epsilon : ℝ) : ℝ :=
  2 * (256 * Real.exp 1 ^ 2 / (epsilon / 8) ^ 2) * spectralIterationFactor epsilon ^ 2 + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem samplingCubicFactor_pos (epsilon : ℝ) : 0 < samplingCubicFactor epsilon := by
  unfold samplingCubicFactor
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_sample_size_le_cubic {N : ℕ} (M L : Finset (ZMod N))
    {epsilon p : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp (2 * p)) :
    (crootSisaskSampleSize (convolutionMomentOrder M L)
      (((epsilon / 8) / spectralIterations epsilon p) / Real.exp 1) : ℝ) ≤
        samplingCubicFactor epsilon * (p + 1) ^ 3 := by
  let q := spectralIterations epsilon p
  let H := 256 * Real.exp 1 ^ 2 / (epsilon / 8) ^ 2
  have hH : 0 ≤ H := by positivity
  have hq := spectralIterations_le hepsilon hepsilon1 hp
  have hraw := localBoostedSampleSize_le M L (p := 2 * p) (by positivity) hratio
    (by positivity : 0 < epsilon / 8) q (spectralIterations_pos epsilon p)
  have hp1 : 1 ≤ p + 1 := by linarith
  have hp3 : 1 ≤ (p + 1) ^ 3 := one_le_pow₀ hp1
  calc
    _ ≤ H * (2 * p + 2) * (q : ℝ) ^ 2 + 1 := hraw
    _ ≤ H * (2 * p + 2) * (spectralIterationFactor epsilon * (p + 1)) ^ 2 + 1 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2) (mul_nonneg hH (by positivity))) le_rfl
    _ = (2 * H * spectralIterationFactor epsilon ^ 2) * (p + 1) ^ 3 + 1 := by ring
    _ ≤ samplingCubicFactor epsilon * (p + 1) ^ 3 := by
      unfold samplingCubicFactor
      dsimp [H]
      nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rankQuarticFactor (epsilon : ℝ) : ℝ :=
  8 * (1 + Real.log 4 + samplingCubicFactor epsilon)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rankQuarticFactor_pos (epsilon : ℝ) : 0 < rankQuarticFactor epsilon := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  have hC := samplingCubicFactor_pos epsilon
  unfold rankQuarticFactor
  positivity
end Erdos3.CyclicCrootSisask
namespace Erdos3.RelativeChangSanders
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_dimension_le_quartic_of_cubic_sampling
    (B : CyclicBohr.Set N) {T : Finset (ZMod N)} (hT : T.Nonempty)
    {p C : ℝ} (hp : 0 ≤ p) (_hC : 0 ≤ C) (k : ℕ)
    (hk : (k : ℝ) ≤ C * (p + 1) ^ 3)
    (hcount : (B.carrier.card : ℝ) / (2 * (2 * Real.exp p) ^ k) ≤ T.card) :
    localChangDimension B T (1 / 2) ≤ 8 * (1 + Real.log 4 + C) * (p + 1) ^ 4 := by
  have hdim := localChangDimension_half_le_of_card B hT
    (by positivity : 0 < 2 * Real.exp p) k hcount
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : ℝ) < 2)
    linarith
  have hlogK : Real.log (2 * Real.exp p) ≤ p + 1 := by
    rw [Real.log_mul (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (Real.exp_ne_zero p), Real.log_exp]
    linarith
  have hprod : (k : ℝ) * Real.log (2 * Real.exp p) ≤ C * (p + 1) ^ 4 := by
    calc
      _ ≤ (k : ℝ) * (p + 1) := mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg _)
      _ ≤ (C * (p + 1) ^ 3) * (p + 1) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = C * (p + 1) ^ 4 := by ring
  have hp4 : 1 ≤ (p + 1) ^ 4 := one_le_pow₀ (show 1 ≤ p + 1 by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  have hconst : 1 + Real.log 4 ≤ (1 + Real.log 4) * (p + 1) ^ 4 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp4 (by positivity : 0 ≤ 1 + Real.log 4)
  nlinarith
end Erdos3.RelativeChangSanders
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
end Erdos3
end
section
namespace Erdos3.CyclicCrootSisask
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_le_exp_of_le_exp_two_mul {beta p : ℝ} (hbeta : beta ≤ Real.exp (2 * p)) :
    Real.sqrt beta ≤ Real.exp p := by
  apply (Real.sqrt_le_left (Real.exp_pos p).le).mpr
  simpa only [two_mul, Real.exp_add, pow_two] using hbeta
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem old_frequency_scale_le_regularity {epsilon p d : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p) (hd : 0 < d) :
    epsilon * Real.exp (-p) / (6400 * d) ≤ 1 / (200 * d) := by
  have he : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : epsilon * Real.exp (-p) ≤ 1 :=
    (mul_le_mul_of_nonneg_left he hepsilon).trans (by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using hepsilon1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_scales_error_le
    {epsilon p d D dim beta : ℝ} (hepsilon : 0 < epsilon) (hd : 0 < d)
    (hD : 0 ≤ D) (hdim0 : 0 ≤ dim) (hdim : dim ≤ D)
    (hbeta : beta ≤ Real.exp (2 * p)) :
    2 * (epsilon / 8) +
      (dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) +
        800 * d * (epsilon * Real.exp (-p) / (6400 * d)) +
        2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p) * Real.sqrt beta ≤ epsilon := by
  have hcancel : Real.exp (-p) * Real.exp p = 1 := by
    rw [← Real.exp_add]
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  have hDpos : 0 < D + 1 := by linarith
  have hnew : dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) * Real.exp p ≤ epsilon / 8 := by
    calc
      _ ≤ (D + 1) * (epsilon * Real.exp (-p) / (8 * (D + 1))) * Real.exp p := by
        gcongr
        linarith
      _ = epsilon / 8 := by
        field_simp
        nlinarith [hcancel]
  have hold : 800 * d * (epsilon * Real.exp (-p) / (6400 * d)) * Real.exp p = epsilon / 8 := by
    field_simp
    nlinarith [hcancel]
  have htail : 2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p * Real.exp p ≤ epsilon / 8 := by
    have h := half_pow_spectralIterations_mul_exp_le (p := p) hepsilon
    linarith
  have hsqrt := sqrt_le_exp_of_le_exp_two_mul hbeta
  have hfactor : 0 ≤ dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) +
      800 * d * (epsilon * Real.exp (-p) / (6400 * d)) +
      2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p := by positivity
  have hbound := mul_le_mul_of_nonneg_left hsqrt hfactor
  nlinarith
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
open RelativeChangSanders
open scoped NNReal Pointwise
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_quartic_local_almostPeriods
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {A L : Finset (ZMod N)} (hA : A.Nonempty) (hL : L.Nonempty) (M : Finset (ZMod N))
    {epsilon p : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp (2 * p))
    (hdoubling : ((A + B.carrier).card : ℝ) ≤ (2 * Real.exp p) * A.card) :
    let D := rankQuarticFactor epsilon * (p + 1) ^ 4
    let d := max B.rank 1
    let a : ℝ≥0 := (100 * ((2 * d : ℕ) : ℝ≥0) * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹
    let sigma := epsilon * Real.exp (-p) / (6400 * (d : ℝ))
    let r := epsilon * Real.exp (-p) / (8 * (D + 1))
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ (R.rank : ℝ) ≤ B.rank + D ∧
      min (sigma * ((a : ℝ) * B.radius / 2)) r / 2 ≤ R.radius ∧
      R.radius ≤ r ∧
      R.carrier ⊆ B.carrier ∧ ∀ t ∈ R.carrier, ∀ x, |u (x + t) - u x| ≤ epsilon := by
  intro D d a sigma r u
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (rankQuarticFactor_pos epsilon).le (pow_nonneg (by positivity) _)
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, d])
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let sigmaN : ℝ≥0 := ⟨sigma, hsigma.le⟩
  let rN : ℝ≥0 := ⟨r, hr.le⟩
  have hsigreg : sigmaN ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0) := by
    have h := old_frequency_scale_le_regularity hepsilon.le hepsilon1 hp hd
    change sigma ≤ ((1 : ℝ) / (100 * ((2 * max B.rank 1 : ℕ) : ℝ)))
    dsimp [sigma, d] at h ⊢
    push_cast at h ⊢
    convert h using 1
    ring
  let q := spectralIterations epsilon p
  let k := crootSisaskSampleSize (convolutionMomentOrder M L) (((epsilon / 8) / q) / Real.exp 1)
  obtain ⟨T, R, hT, hTB, hcount, hRreg, hRrank, hRwidth, hRupper, hRB, hshift⟩ :=
    exists_local_bohr_triple_almostPeriods_relative B hBpos hBreg hA B.carrier_nonempty hL
      (fun _ h => h) M q (spectralIterations_pos epsilon p)
      (by positivity : 0 < epsilon / 8) sigmaN rN hsigma hr hsigreg
  have hcount' : (B.carrier.card : ℝ) / (2 * (2 * Real.exp p) ^ k) ≤ T.card :=
    samplingDensity_le_of_smallDoubling hA B.carrier_nonempty k (by positivity) hdoubling hcount
  have hk : (k : ℝ) ≤ samplingCubicFactor epsilon * (p + 1) ^ 3 :=
    local_sample_size_le_cubic M L hepsilon hepsilon1 hp hratio
  have hdim : localChangDimension B T (1 / 2) ≤ D :=
    local_dimension_le_quartic_of_cubic_sampling B hT hp (samplingCubicFactor_pos epsilon).le k hk hcount'
  have hdim0 : 0 ≤ localChangDimension B T (1 / 2) := by
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hcard : (T.card : ℝ) ≤ B.carrier.card := by exact_mod_cast Finset.card_le_card hTB
    have hratio1 : 1 ≤ 2 * (B.carrier.card : ℝ) / T.card := by
      rw [le_div_iff₀ hTpos]
      linarith
    have hlog := Real.log_nonneg hratio1
    unfold localChangDimension
    positivity
  have ha : a ≤ localChangBaseScale B T (1 / 2) :=
    localChangBaseScale_ge_of_dimension_le B T (1 / 2) D hdim
  refine ⟨R, hRreg, hRrank.trans (add_le_add le_rfl hdim), ?_, hRupper, hRB, ?_⟩
  · apply le_trans _ hRwidth
    change min (sigma * ((a : ℝ) * B.radius / 2)) r / 2 ≤
      min (sigma * ((localChangBaseScale B T (1 / 2) : ℝ) * B.radius / 2)) r / 2
    gcongr
  · intro t ht x
    apply (hshift t ht x).trans
    exact chosen_scales_error_le hepsilon hd hD hdim0 hdim hratio
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.LocalConvolution
open scoped BigOperators
open CyclicCrootSisask
variable {N : ℕ} [NeZero N]
end Erdos3.LocalConvolution
end
section
namespace Erdos3.CyclicCrootSisask
open scoped NNReal Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def almostPeriodicityWidthConstant (epsilon : ℝ) : ℝ :=
  10240000000 * (rankQuarticFactor epsilon + 1) / epsilon + 8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem almostPeriodicityWidthConstant_pos {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < almostPeriodicityWidthConstant epsilon := by
  have hC := rankQuarticFactor_pos epsilon
  unfold almostPeriodicityWidthConstant
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rankQuarticFactor_le_widthConstant {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    rankQuarticFactor epsilon ≤ almostPeriodicityWidthConstant epsilon := by
  have hC := rankQuarticFactor_pos epsilon
  have hprod := mul_le_mul_of_nonneg_left hepsilon1 hC.le
  have hquot : rankQuarticFactor epsilon ≤
      10240000000 * (rankQuarticFactor epsilon + 1) / epsilon := by
    rw [le_div_iff₀ hepsilon]
    nlinarith
  unfold almostPeriodicityWidthConstant
  linarith
variable {N : ℕ} [NeZero N]
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
open scoped Pointwise NNReal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def quarticBogolyubovConstant : ℝ :=
  3 * almostPeriodicityWidthConstant (1 / 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quarticBogolyubovConstant_pos : 0 < quarticBogolyubovConstant := by
  exact mul_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (almostPeriodicityWidthConstant_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_quartic_bogolyubov {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) {p : ℝ} (hp : 0 ≤ p)
    (hdensity : Real.exp (-p) * N ≤ (A.card : ℝ)) :
    ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
      (R.rank : ℝ) ≤ 1 + quarticBogolyubovConstant * (p + 1) ^ 4 ∧
      Real.exp (-(quarticBogolyubovConstant * (p + 1))) ≤ R.radius ∧
      R.carrier ⊆ 2 • A - 2 • A := by
  have hApos : (0 : ℝ) < A.card :=
    (mul_pos (Real.exp_pos _) (by exact_mod_cast NeZero.pos N)).trans_le hdensity
  have hA : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hApos)
  have hNle : (N : ℝ) ≤ Real.exp p * A.card := by
    calc
      (N : ℝ) = Real.exp p * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]
      _ ≤ Real.exp p * A.card := mul_le_mul_of_nonneg_left hdensity (Real.exp_pos p).le
  have hratio : ((A - A).card : ℝ) / (-A).card ≤ Real.exp (2 * p) := by
    rw [Finset.card_neg, div_le_iff₀ hApos]
    calc
      ((A - A).card : ℝ) ≤ N := by
        exact_mod_cast (show (A - A).card ≤ N by
          simpa only [ZMod.card] using Finset.card_le_univ (A - A))
      _ ≤ Real.exp p * A.card := hNle
      _ ≤ Real.exp (2 * p) * A.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hApos.le
  have hdoubling : ((A + (CyclicBohr.Set.whole : CyclicBohr.Set N).carrier).card : ℝ) ≤
      (2 * Real.exp p) * A.card := by
    calc
      ((A + (CyclicBohr.Set.whole : CyclicBohr.Set N).carrier).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show (A + (CyclicBohr.Set.whole : CyclicBohr.Set N).carrier).card ≤ N by
          simpa only [ZMod.card] using Finset.card_le_univ
            (A + (CyclicBohr.Set.whole : CyclicBohr.Set N).carrier))
      _ ≤ Real.exp p * A.card := hNle
      _ ≤ (2 * Real.exp p) * A.card := by nlinarith [Real.exp_pos p]
  obtain ⟨R, hRreg, hRrank, hRwidth, hRupper, _, hshift⟩ :=
    exists_quartic_local_almostPeriods CyclicBohr.Set.whole (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole])
      CyclicBohr.Set.isRankRegular_whole hA hA.neg (A - A)
      (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole] : (0 : ℝ) < 1 / 2) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]) hp hratio hdoubling
  let C₀ := rankQuarticFactor (1 / 2)
  let D := C₀ * (p + 1) ^ 4
  let a : ℝ≥0 := (100 * 2 * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹
  have hC₀ : 0 < C₀ := rankQuarticFactor_pos _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  simp only [CyclicBohr.Set.rank_whole, CyclicBohr.Set.radius_whole, max_self,
    Nat.cast_one, Nat.cast_ofNat, mul_one] at hRrank hRwidth hRupper
  change (R.rank : ℝ) ≤ 1 + D at hRrank
  change min (((1 / 2 : ℝ) * Real.exp (-p) / 6400) * ((a : ℝ) / 2))
      (((1 / 2 : ℝ) * Real.exp (-p)) / (8 * (D + 1))) / 2 ≤ R.radius at hRwidth
  change R.radius ≤ ((1 / 2 : ℝ) * Real.exp (-p)) / (8 * (D + 1)) at hRupper
  have ha : 1 / (1000 * (1 : ℝ) * (D + 1)) ≤ (a : ℝ) := by
    simpa only [a, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_ofNat, mul_one] using BohrWidthBudget.selector_scale_lower_bound
        (d := 1) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]) hD
  have hRrat : ((1 / 2 : ℝ) * Real.exp (-p)) /
      (10240000000 * (D + 1)) ≤ R.radius := by
    have h := BohrWidthBudget.rational_width_lower_bound
      (u := (1 / 2 : ℝ) * Real.exp (-p)) (d := 1) (D := D) (w := 1) (v := 1)
      (by positivity) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]) hD (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]) ha
    apply le_trans _ hRwidth
    simpa only [one_pow, mul_one] using h
  have hC : 0 < almostPeriodicityWidthConstant (1 / 2) :=
    almostPeriodicityWidthConstant_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole])
  have hRexp : Real.exp (-(almostPeriodicityWidthConstant (1 / 2) *
      (1 + p + Real.log 3))) ≤ R.radius := by
    have h := BohrWidthBudget.rational_width_ge_exponential
      (epsilon := 1 / 2) (C := C₀) (p := p) (d := 1) (w := 1)
      (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]) hC₀.le hp (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole])
    apply le_trans _ hRrat
    simpa only [almostPeriodicityWidthConstant, D, C₀, one_pow, mul_one, one_mul,
      show (2 : ℝ) + 1 = 3 by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole]] using h
  have hlog : Real.log 3 ≤ (2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole] : (0 : ℝ) < 3)
    norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole] at h ⊢
    exact h
  have hbudget : almostPeriodicityWidthConstant (1 / 2) * (1 + p + Real.log 3) ≤
      quarticBogolyubovConstant * (p + 1) := by
    have h := mul_le_mul_of_nonneg_left hlog hC.le
    unfold quarticBogolyubovConstant
    nlinarith [mul_nonneg hC.le hp]
  have hwidth : Real.exp (-(quarticBogolyubovConstant * (p + 1))) ≤ R.radius :=
    (Real.exp_le_exp.mpr (neg_le_neg hbudget)).trans hRexp
  refine ⟨R, hRreg, (Real.exp_pos _).trans_le hwidth, ?_, ?_, hwidth, ?_⟩
  · apply hRupper.trans
    apply (div_le_one (by positivity)).mpr
    have h := Real.exp_le_one_iff.mpr (by linarith : -p ≤ 0)
    nlinarith
  · have hC₀C := rankQuarticFactor_le_widthConstant
      (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole] : (0 : ℝ) < 1 / 2) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.rank_whole])
    have hCC : C₀ ≤ quarticBogolyubovConstant := by
      dsimp [C₀, quarticBogolyubovConstant]
      linarith
    have hh : C₀ * (p + 1) ^ 4 ≤ quarticBogolyubovConstant * (p + 1) ^ 4 :=
      mul_le_mul_of_nonneg_right hCC (by positivity)
    exact hRrank.trans (add_le_add le_rfl hh)
  · intro t ht
    have hprob : |differenceEventProbability A A (A - A) t - 1| ≤ (1 / 2 : ℝ) := by
      simpa only [← differenceEventProbability_eq_triple, zero_add,
        differenceEventProbability_self_zero A hA] using hshift t ht 0
    apply mem_fourfold_difference_of_probability_pos A t
    have h := (abs_le.mp hprob).1
    linarith
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.LocalConvolution
open scoped BigOperators NNReal
open CyclicCrootSisask
variable {N : ℕ} [NeZero N]
end Erdos3.LocalConvolution
end
section
namespace Erdos3.CyclicCrootSisask
open scoped Pointwise
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def quarticBogolyubovProgressionConstant : ℝ :=
  11 * (quarticBogolyubovConstant + 2) ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quarticBogolyubovProgressionConstant_pos :
    0 < quarticBogolyubovProgressionConstant := by
  have h := quarticBogolyubovConstant_pos
  unfold quarticBogolyubovProgressionConstant
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_quartic_bogolyubov_progression {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) {p : ℝ} (hp : 0 ≤ p)
    (hdensity : Real.exp (-p) * N ≤ (A.card : ℝ)) :
    ∃ Q : BohrProgression.CyclicCenteredGAP N,
      (Q.rank : ℝ) ≤ 2 + quarticBogolyubovConstant * (p + 1) ^ 4 ∧
      Q.Proper ∧ Q.carrier ⊆ 2 • A - 2 • A ∧
      Real.exp (-(quarticBogolyubovProgressionConstant * (p + 1) ^ 8)) * N ≤
        (Q.carrier.card : ℝ) := by
  obtain ⟨B, _hreg, hB, hB1, hrank, hwidth, hsub⟩ := exists_quartic_bogolyubov A hp hdensity
  obtain ⟨Q, hr, hQ, hQB, hcard⟩ := BohrProgression.exists_proper_progression_of_quartic_bounds
    B quarticBogolyubovConstant_pos.le hp hB hB1 hrank hwidth
  exact ⟨Q, hr, hQ, hQB.trans hsub, hcard⟩
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.LocalConvolution
open scoped BigOperators NNReal
open CyclicCrootSisask
variable {N : ℕ} [NeZero N]
end Erdos3.LocalConvolution
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3.BohrProgression
namespace CyclicCenteredGAP
variable {N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def minParam (Q : CyclicCenteredGAP N) : Q.Param := fun _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unitParam (Q : CyclicCenteredGAP N) (i : Fin Q.rank)
    (hi : 0 < Q.radius i) : Q.Param := fun j =>
  if hji : j = i then ⟨1, by subst j; omega⟩ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def predParam (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) : Q.Param := fun j =>
  if hji : j = i then
    ⟨(x i : ℕ) - 1, by
      subst j
      have hx := (x i).isLt
      omega⟩
  else x j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma unitParam_apply_self (Q : CyclicCenteredGAP N)
    (i : Fin Q.rank) (hi : 0 < Q.radius i) :
    (Q.unitParam i hi i : ℕ) = 1 := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, unitParam]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma unitParam_apply_ne (Q : CyclicCenteredGAP N)
    (i j : Fin Q.rank) (hi : 0 < Q.radius i) (hji : j ≠ i) :
    (Q.unitParam i hi j : ℕ) = 0 := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, unitParam, hji]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma predParam_apply_self (Q : CyclicCenteredGAP N)
    (x : Q.Param) (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) :
    (Q.predParam x i hi i : ℕ) = (x i : ℕ) - 1 := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, predParam]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma predParam_apply_ne (Q : CyclicCenteredGAP N)
    (x : Q.Param) (i j : Fin Q.rank) (hi : 0 < (x i : ℕ))
    (hji : j ≠ i) :
    (Q.predParam x i hi j : ℕ) = x j := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, predParam, hji]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval_eq_eval_minParam_add_sum {N : ℕ} [NeZero N]
    (Q : CyclicCenteredGAP N) (x : Q.Param) :
    Q.eval x = Q.eval Q.minParam +
      ∑ i, (x i : ZMod N) * Q.step i := by
  simp only [eval, coeff, minParam, Fin.val_zero,
    Nat.cast_zero, Int.cast_sub, Int.cast_natCast,
    zero_sub]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Int.cast_neg, Int.cast_natCast]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval_unitParam {N : ℕ} [NeZero N]
    (Q : CyclicCenteredGAP N) (i : Fin Q.rank) (hi : 0 < Q.radius i) :
    Q.eval (Q.unitParam i hi) = Q.eval Q.minParam + Q.step i := by
  rw [Q.eval_eq_eval_minParam_add_sum]
  congr 1
  rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ i)]
  simp only [unitParam_apply_self, Nat.cast_one, one_mul]
  have hzero : ∑ j ∈ Finset.univ.erase i,
      ((Q.unitParam i hi j : ℕ) : ZMod N) * Q.step j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by
      exact Finset.ne_of_mem_erase hj
    simp [OAI.Erdos3.BohrProgression.CyclicCenteredGAP.unitParam_apply_ne, OAI.Erdos3.BohrProgression.CyclicCenteredGAP.unitParam_apply_self, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Q.unitParam_apply_ne i j hi hji]
  rw [hzero, zero_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval_predParam_add_eval_unitParam {N : ℕ} [NeZero N]
    (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) (hi : 0 < (x i : ℕ))
    (hradius : 0 < Q.radius i) :
    Q.eval (Q.predParam x i hi) + Q.eval (Q.unitParam i hradius) =
      Q.eval x + Q.eval Q.minParam := by
  have hpred := Q.eval_eq_eval_minParam_add_sum (Q.predParam x i hi)
  have hunit := Q.eval_unitParam i hradius
  have hx := Q.eval_eq_eval_minParam_add_sum x
  rw [hpred, hunit, hx]
  have hsum :
      (∑ j, ((Q.predParam x i hi j : ℕ) : ZMod N) * Q.step j) +
          Q.step i =
        ∑ j, (x j : ZMod N) * Q.step j := by
    rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ i)]
    rw [← Finset.sum_erase_add (Finset.univ)
      (fun j => (x j : ZMod N) * Q.step j) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        ((Q.predParam x i hi j : ℕ) : ZMod N) * Q.step j =
      ∑ j ∈ Finset.univ.erase i, (x j : ZMod N) * Q.step j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [Q.predParam_apply_ne x i j hi hji]
    rw [hrest, Q.predParam_apply_self]
    have hxi : (x i : ℕ) - 1 + 1 = x i := Nat.sub_add_cancel hi
    rw [← hxi]
    push_cast
    ring
  calc
    Q.eval Q.minParam +
          (∑ j, ((Q.predParam x i hi j : ℕ) : ZMod N) * Q.step j) +
          (Q.eval Q.minParam + Q.step i) =
        Q.eval Q.minParam + Q.eval Q.minParam +
          ((∑ j, ((Q.predParam x i hi j : ℕ) : ZMod N) * Q.step j) +
            Q.step i) := by abel
    _ = Q.eval Q.minParam + Q.eval Q.minParam +
          ∑ j, (x j : ZMod N) * Q.step j := by rw [hsum]
    _ = Q.eval Q.minParam + (∑ j, (x j : ZMod N) * Q.step j) +
          Q.eval Q.minParam := by abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_predParam_add_one (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) :
    (∑ j, (Q.predParam x i hi j : ℕ)) + 1 = ∑ j, (x j : ℕ) := by
  rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add (Finset.univ)
    (fun j => (x j : ℕ)) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (Q.predParam x i hi j : ℕ) =
        ∑ j ∈ Finset.univ.erase i, (x j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Q.predParam_apply_ne x i j hi (Finset.ne_of_mem_erase hj)
  rw [hrest, Q.predParam_apply_self]
  omega
end CyclicCenteredGAP
end Erdos3.BohrProgression
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.BohrProgression.CyclicCenteredGAP
open scoped BigOperators
variable {N : ℕ} {G : Type*} [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_predParam_smul_add (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) (v : Fin Q.rank → G) :
    (∑ j, (Q.predParam x i hi j : ℕ) • v j) + v i = ∑ j, (x j : ℕ) • v j := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add (Finset.univ)
    (fun j => (x j : ℕ) • v j) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (Q.predParam x i hi j : ℕ) • v j =
      ∑ j ∈ Finset.univ.erase i, (x j : ℕ) • v j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Q.predParam_apply_ne x i j hi (Finset.ne_of_mem_erase hj)]
  have hterm : ((x i : ℕ) - 1) • v i + v i = (x i : ℕ) • v i := by
    simpa only [add_nsmul, one_nsmul] using
      congrArg (fun n : ℕ => n • v i) (Nat.sub_add_cancel hi)
  rw [hrest, Q.predParam_apply_self, add_assoc, hterm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def freimanStep (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (i : Fin Q.rank) : G :=
  if hi : 0 < Q.radius i then L (Q.eval (Q.unitParam i hi)) - L (Q.eval Q.minParam)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def freimanAffine (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (x : Q.Param) : G :=
  L (Q.eval Q.minParam) + ∑ i, (x i : ℕ) • Q.freimanStep L i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma freimanAffine_pred_add_step (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (x : Q.Param) (i : Fin Q.rank) (hi : 0 < (x i : ℕ)) :
    Q.freimanAffine L x = Q.freimanAffine L (Q.predParam x i hi) + Q.freimanStep L i := by
  unfold freimanAffine
  rw [add_assoc, Q.sum_predParam_smul_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem freimanAffine_eq [NeZero N] (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (hadd : ∀ x y z t : Q.Param,
      Q.eval x + Q.eval y = Q.eval z + Q.eval t →
        L (Q.eval x) + L (Q.eval y) = L (Q.eval z) + L (Q.eval t))
    (x : Q.Param) : Q.freimanAffine L x = L (Q.eval x) := by
  classical
  induction hweight : (∑ i, (x i : ℕ)) using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hk : k = 0
    · have hsumzero : ∑ i, (x i : ℕ) = 0 := hweight.trans hk
      have hxzero (i : Fin Q.rank) : (x i : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
          hsumzero i (Finset.mem_univ i)
      have hx : x = Q.minParam := by
        funext i
        apply Fin.ext
        exact hxzero i
      subst x
      simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, freimanAffine, minParam]
    · have hsumpos : 0 < ∑ i, (x i : ℕ) := by omega
      rw [Finset.sum_pos_iff_of_nonneg (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])] at hsumpos
      obtain ⟨i, _hiuniv, hi⟩ := hsumpos
      have hradius : 0 < Q.radius i := by
        have hix := (x i).isLt
        change (x i : ℕ) < 2 * Q.radius i + 1 at hix
        omega
      let y := Q.predParam x i hi
      have hyweight : (∑ j, (y j : ℕ)) + 1 = ∑ j, (x j : ℕ) :=
        Q.sum_predParam_add_one x i hi
      have hylt : (∑ j, (y j : ℕ)) < k := by omega
      have ihy : Q.freimanAffine L y = L (Q.eval y) := ih _ hylt y rfl
      have hrel := hadd y (Q.unitParam i hradius) x Q.minParam
        (Q.eval_predParam_add_eval_unitParam x i hi hradius)
      rw [Q.freimanAffine_pred_add_step L x i hi, ihy]
      simp only [freimanStep, dite_eq_left hradius]
      calc
        L (Q.eval y) + (L (Q.eval (Q.unitParam i hradius)) - L (Q.eval Q.minParam)) =
            (L (Q.eval y) + L (Q.eval (Q.unitParam i hradius))) - L (Q.eval Q.minParam) := by abel
        _ = L (Q.eval x) := by rw [hrel, add_sub_cancel_right]
end Erdos3.BohrProgression.CyclicCenteredGAP
end
section
namespace Erdos3.BohrProgression.CyclicCenteredGAP
open scoped BigOperators
variable {N : ℕ} {G : Type*} [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def centerParam (Q : CyclicCenteredGAP N) : Q.Param := fun i => ⟨Q.radius i, by omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval_centerParam (Q : CyclicCenteredGAP N) : Q.eval Q.centerParam = 0 := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, eval, coeff, centerParam]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval_mem_carrier (Q : CyclicCenteredGAP N) (x : Q.Param) : Q.eval x ∈ Q.carrier :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coefficientBox (Q : CyclicCenteredGAP N) : Finset (Fin Q.rank → ℤ) :=
  Finset.univ.image Q.coeff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_coefficientBox (Q : CyclicCenteredGAP N) {z : Fin Q.rank → ℤ} :
    z ∈ Q.coefficientBox ↔ ∃ x : Q.Param, Q.coeff x = z := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, coefficientBox]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_coefficientBox_iff_abs_le (Q : CyclicCenteredGAP N) {z : Fin Q.rank → ℤ} :
    z ∈ Q.coefficientBox ↔ ∀ i, |z i| ≤ (Q.radius i : ℤ) := by
  rw [Q.mem_coefficientBox]
  constructor
  · rintro ⟨x, rfl⟩
    exact Q.coeff_abs_le x
  · intro hz
    let x : Q.Param := fun i => ⟨(z i + Q.radius i).toNat, by
      have hi := abs_le.mp (hz i)
      omega⟩
    refine ⟨x, ?_⟩
    funext i
    have hi := abs_le.mp (hz i)
    dsimp [coeff, x]
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def freimanHom (Q : CyclicCenteredGAP N) (L : ZMod N → G) :
    (Fin Q.rank → ℤ) →+ G where
  toFun z := ∑ i, z i • Q.freimanStep L i
  map_zero' := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  map_add' x y := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, add_zsmul, Finset.sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem freimanHom_coeff [NeZero N] (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (hzero : L 0 = 0)
    (hadd : ∀ x y z t : Q.Param,
      Q.eval x + Q.eval y = Q.eval z + Q.eval t →
        L (Q.eval x) + L (Q.eval y) = L (Q.eval z) + L (Q.eval t))
    (x : Q.Param) : Q.freimanHom L (Q.coeff x) = L (Q.eval x) := by
  have hx := Q.freimanAffine_eq L hadd x
  have hc := Q.freimanAffine_eq L hadd Q.centerParam
  simp only [freimanAffine, centerParam, eval_centerParam, hzero] at hc
  have heq : Q.freimanHom L (Q.coeff x) =
      (∑ i, (x i : ℕ) • Q.freimanStep L i) -
        ∑ i, Q.radius i • Q.freimanStep L i := by
    change (∑ i, Q.coeff x i • Q.freimanStep L i) = _
    simp only [coeff, sub_zsmul, natCast_zsmul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [heq]
  change L (Q.eval Q.minParam) + (∑ i, (x i : ℕ) • Q.freimanStep L i) = _ at hx
  have hbase : L (Q.eval Q.minParam) = -(∑ i, Q.radius i • Q.freimanStep L i) :=
    eq_neg_of_add_eq_zero_left hc
  rw [hbase] at hx
  simpa only [sub_eq_add_neg, add_comm] using hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem freimanHom_injOn [NeZero N] (Q : CyclicCenteredGAP N) (hQ : Q.Proper)
    (L : ZMod N → G) (hL : Set.InjOn L (Q.carrier : Set _)) (hzero : L 0 = 0)
    (hadd : ∀ x y z t : Q.Param,
      Q.eval x + Q.eval y = Q.eval z + Q.eval t →
        L (Q.eval x) + L (Q.eval y) = L (Q.eval z) + L (Q.eval t)) :
    Set.InjOn (Q.freimanHom L) (Q.coefficientBox : Set _) := by
  intro z hz w hw hzw
  obtain ⟨x, rfl⟩ := Q.mem_coefficientBox.mp hz
  obtain ⟨y, rfl⟩ := Q.mem_coefficientBox.mp hw
  rw [Q.freimanHom_coeff L hzero hadd, Q.freimanHom_coeff L hzero hadd] at hzw
  exact congrArg Q.coeff (hQ (hL (Q.eval_mem_carrier x) (Q.eval_mem_carrier y) hzw))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem image_freimanHom [NeZero N] [DecidableEq G] (Q : CyclicCenteredGAP N) (L : ZMod N → G)
    (hzero : L 0 = 0)
    (hadd : ∀ x y z t : Q.Param,
      Q.eval x + Q.eval y = Q.eval z + Q.eval t →
        L (Q.eval x) + L (Q.eval y) = L (Q.eval z) + L (Q.eval t)) :
    Q.coefficientBox.image (Q.freimanHom L) = Q.carrier.image L := by
  classical
  simp only [coefficientBox, carrier, Finset.image_image]
  apply Finset.image_congr
  intro x _
  exact Q.freimanHom_coeff L hzero hadd x
end Erdos3.BohrProgression.CyclicCenteredGAP
end
end OAI
end


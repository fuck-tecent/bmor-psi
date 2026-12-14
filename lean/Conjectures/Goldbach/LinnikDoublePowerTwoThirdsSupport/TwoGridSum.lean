import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMaskLemmas
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTilt
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoEnergyCS
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridCertificate

/- TwoFourier -/
section

/-! Fourier identities for the two shifts and the signed witness.
We use the sharp sum and phase from LinnikK3GrhOutsideL2Mass.SteppedParseval
and DyadicWindow, and the identity Conjectures.Goldbach.ContinuousParseval. -/

namespace Lin2
open LinnikK3Outside.SteppedVariance Finset MeasureTheory
noncomputable section

theorem small_prime (N : ℕ) : Small N (prime N) := by
  constructor
  · simp [prime]
  · intro n hn
    simp [prime, not_le.mpr hn]

private lemma jump_le {i L : ℕ} (hi : i ∈ Icc 1 L) : jump i ≤ 2 * 2 ^ L := by
  rw [jump, pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hi).2)

theorem Small.P {N : ℕ} {f : ℕ → ℝ} (hf : Small N f) (L : ℕ) :
    Small (pad N L) (Lin2.P L f) := by
  constructor
  · simp [Lin2.P, hf.1]
  · intro n hn
    unfold pad at hn
    unfold Lin2.P
    rw [sum_eq_zero, mul_zero]
    intro i hi
    have h := jump_le hi
    exact hf.2 _ (by omega)

theorem Small.weighted {N : ℕ} {f : ℕ → ℝ} (hf : Small N f) (W : ℕ → ℝ) (L : ℕ) :
    Small (pad N L) (Lin2.weighted W L f) := by
  exact ⟨by rw [Lin2.weighted, (hf.P L).1, mul_zero],
    fun n hn => by rw [Lin2.weighted, (hf.P L).2 n hn, mul_zero]⟩

private lemma shift_sum {N B d : ℕ} {f : ℕ → ℝ} (hf : Small N f)
    (hd : N + d ≤ B) (θ : ℝ) :
    (∑ n ∈ Icc 1 B, (f (n-d) : ℂ) * phase ((n:ℝ)*θ)) =
      phase ((d:ℝ)*θ) * sharpSum N f θ := by
  have hsub : (Icc 1 N).image (· + d) ⊆ Icc 1 B := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    rw [mem_Icc] at hn ⊢
    omega
  have hoff (n : ℕ) (_ : n ∈ Icc 1 B) (hn : n ∉ (Icc 1 N).image (· + d)) :
      (f (n-d) : ℂ) * phase ((n:ℝ)*θ) = 0 := by
    have hz : f (n-d) = 0 := by
      by_cases h : n ≤ d
      · rw [Nat.sub_eq_zero_of_le h, hf.1]
      apply hf.2
      by_contra! h'
      exact hn (mem_image.mpr ⟨n-d, mem_Icc.mpr ⟨by omega, h'⟩, by omega⟩)
    rw [hz, Complex.ofReal_zero, zero_mul]
  rw [← sum_subset hsub hoff, sum_image (by
    intro a _ b _ e
    exact Nat.add_right_cancel e), sharpSum, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, add_mul, phase_add]
  ring

theorem fourier_P {N : ℕ} {f : ℕ → ℝ} (hf : Small N f) (L : ℕ) (θ : ℝ) :
    sharpSum (pad N L) (P L f) θ = z L θ * sharpSum N f θ := by
  unfold sharpSum P z
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  exact shift_sum hf (Nat.add_le_add_left (jump_le hi) N) θ

private lemma sum_start {M : Type} [AddCommMonoid M] (B : ℕ) (g : ℕ → M) (h : g 0 = 0) :
    (∑ n ∈ range (B+1), g n) = ∑ n ∈ Icc 1 B, g n := by
  symm
  apply sum_subset
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  · intro n hn hn'
    rw [mem_range] at hn
    rw [mem_Icc] at hn'
    rwa [show n = 0 by omega]

theorem parseval (N B : ℕ) (f : ℕ → ℝ) : mass N B f = energy N line (sharpSum B f) := by
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else f n
  have h0 : g 0 = 0 := by simp [g]
  have hg (n : ℕ) (hn : n ∈ Icc 1 B) : g n = f n := by
    exact ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hn).1)
  have hP : (∫ θ in Set.Ioc (0 : ℝ) 1,
      ‖∑ n ∈ range (B+1), (g n : ℂ) * phase ((n:ℝ)*θ)‖ ^ 2) =
      ∑ n ∈ range (B+1), g n ^ 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact Conjectures.Goldbach.ContinuousParseval B g
  have hS (θ : ℝ) : (∑ n ∈ range (B+1), (g n : ℂ) * phase ((n:ℝ)*θ)) = sharpSum B f θ := by
    rw [sum_start B _ (by simp [h0]), sharpSum]
    exact sum_congr rfl fun n hn => by rw [hg n hn]
  simp_rw [hS] at hP
  rw [sum_start B _ (by simp [h0])] at hP
  rw [mass, mean, energy, line, hP]
  congr 1
  exact sum_congr rfl fun n hn => by rw [hg n hn]

theorem signal_fourier (W : ℕ → ℝ) (t : ℝ) (N L : ℕ) (θ : ℝ) :
    sharpSum (cap N L) (signal W t N L) θ = tilt t L θ * wave W N L (prime N) θ := by
  let f := weighted W L (prime N)
  have hf : Small (pad N L) f := (small_prime N).weighted W L
  have hp : cap N L = pad (pad N L) L := by unfold cap pad; omega
  have hz : sharpSum (cap N L) f θ = sharpSum (pad N L) f θ := by
    simpa only [Nat.sub_zero, Nat.cast_zero, zero_mul, phase, mul_zero, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, sharpSum] using
      (shift_sum (B := cap N L) (d := 0) hf (by rw [hp]; unfold pad; omega) θ)
  have he : sharpSum (cap N L) (signal W t N L) θ =
      (1+(t:ℂ)) * sharpSum (cap N L) (P L f) θ - (t:ℂ) * sharpSum (cap N L) f θ := by
    unfold sharpSum signal signed
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, f]
  rw [he, hz, hp, fourier_P hf, tilt, wave]
  dsimp only [f]
  ring

theorem signal_parseval (W : ℕ → ℝ) (t : ℝ) (N L : ℕ) :
    mass N (cap N L) (signal W t N L) =
      energy N line (fun θ => tilt t L θ * wave W N L (prime N) θ) := by
  rw [parseval, funext (signal_fourier W t N L)]

end
end Lin2

end

/- TwoLayer -/
section

/-! Upper steps for the squared multiplier. Each layer is charged up to
the *next* threshold, including the last interval up to the uniform cap. -/

namespace Lin2
open MeasureTheory Finset Filter LinnikK3Outside.SteppedVariance
open scoped Classical
noncomputable section

def stepPrice (R : ℕ → ℝ) (i : ℕ) : ℝ := R (i+1)^2 - R i^2

lemma layer_point (R : ℕ → ℝ) (hR : R 0 = 0) (hr : ∀ i, 0 ≤ R i)
    (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    min (x^2) (R k^2) ≤
      ∑ i ∈ range k, if R i ≤ x then stepPrice R i else 0 := by
  induction k with
  | zero => simp [hR, min_eq_right (sq_nonneg x)]
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hk : R k ≤ x
    · rw [ite_eq_left hk]
      rw [min_eq_right (pow_le_pow_left₀ (hr k) hk 2)] at ih
      exact (min_le_right _ _).trans (by unfold stepPrice at *; linarith)
    · rw [ite_eq_right hk, add_zero]
      have hk' := le_of_not_ge hk
      rw [min_eq_left (pow_le_pow_left₀ hx hk' 2)] at ih
      exact (min_le_left _ _).trans ih

lemma measurableSet_band (L : ℕ) (r : ℝ) : MeasurableSet (band L r) :=
  measurableSet_le measurable_const (continuous_tilt _ _).norm.measurable

lemma tilt_uniform (L : ℕ) (x : ℝ) : ‖tilt (1/50) L x‖ ≤ 26/25 := by
  unfold tilt
  push_cast
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h : ‖(1:ℂ) + 1/50‖ ≤ 1+1/50 := by
    simpa using norm_add_le (1 : ℂ) (1/50)
  have hz := z_bound L x
  calc
    _ ≤ (1+1/50)*1 + ‖(1:ℂ)/50‖ := add_le_add_left
      (mul_le_mul h hz (norm_nonneg _) (by norm_num)) _
    _ = _ := by norm_num

private lemma sq_int {A : Set ℝ} (ha : A ⊆ line) {F : ℝ → ℂ} (hf : Continuous F) :
    IntegrableOn (fun x => ‖F x‖^2) A :=
  (hf.norm.pow 2).continuousOn.integrableOn_Icc.mono_set
    (ha.trans Set.Ioc_subset_Icc_self)

theorem layer_bound {A : Set ℝ} (ha : A ⊆ line) (N L k : ℕ) (R : ℕ → ℝ)
    (hz : R 0 = 0) (hr : ∀ i, 0 ≤ R i) (hk : 26/25 ≤ R k)
    {F : ℝ → ℂ} (hf : Continuous F) :
    energy N A (fun x => tilt (1/50) L x * F x) ≤
      ∑ i ∈ range k, stepPrice R i * energy N (A ∩ band L (R i)) F := by
  let g (i : ℕ) (x : ℝ) : ℝ :=
    stepPrice R i * (band L (R i)).indicator (fun y => ‖F y‖^2) x
  have hi (i : ℕ) (_ : i ∈ range k) : IntegrableOn (g i) A :=
    ((sq_int ha hf).indicator (measurableSet_band L (R i))).const_mul _
  have hle : (fun x => ‖tilt (1/50) L x * F x‖^2) ≤
      (fun x => ∑ i ∈ range k, g i x) := by
    intro x
    dsimp only
    rw [norm_mul, mul_pow]
    have h := layer_point R hz hr _ (norm_nonneg (tilt (1/50) L x)) k
    rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) ((tilt_uniform L x).trans hk) 2)] at h
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg ‖F x‖)).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [g]
    by_cases hmem : x ∈ band L (R i)
    · rw [ite_eq_left (show R i ≤ ‖tilt (1/50) L x‖ from hmem), Set.indicator_of_mem hmem]
    · rw [ite_eq_right (show ¬ R i ≤ ‖tilt (1/50) L x‖ from hmem), zero_mul,
        Set.indicator_of_notMem hmem, mul_zero]
  have hlin := integral_mono (sq_int ha ((continuous_tilt (1/50) L).mul hf))
    (integrable_finsetSum (range k) hi) hle
  unfold energy
  refine (mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / (N:ℝ))).trans_eq ?_
  rw [integral_finsetSum _ hi, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [g]
  rw [integral_const_mul, setIntegral_indicator (measurableSet_band _ _), mul_left_comm]

theorem energy_split (H N : ℕ) {F : ℝ → ℂ} (hf : Continuous F) :
    energy N (major H N) F + energy N (minor H N) F = energy N line F := by
  unfold energy major
  rw [setIntegral_sdiff (measurableSet_minor _ _) (sq_int (Set.Subset.refl line) hf)
    (minor_subset H N)]
  ring

end
end Lin2

end

/- TwoGridSum -/
section

/-! Transfer the integer certificate to the sum of the real costs. -/

namespace Lin2.Grid
open Finset
noncomputable section

def radius (xs : List Layer) (i : ℕ) : ℝ := (radiusNat xs i:ℝ) / 10000
def amount (xs : List Layer) (i : ℕ) : ℝ := (feeNat xs i:ℝ) / 10^9

variable (xs : List Layer)

theorem radius_zero : radius xs 0 = 0 := by simp [radius, radiusNat]

theorem radius_last : radius xs (xs.length + 1) = 26/25 := by
  simp [radius, radiusNat]
  norm_num

theorem radius_nn (i : ℕ) : 0 ≤ radius xs i := by unfold radius; positivity

private theorem le_next (h : increasing xs = true) (i : ℕ) (hi : i < xs.length+1) :
    radiusNat xs i ≤ radiusNat xs (i+1) := by
  unfold increasing at h
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem price_nonneg (h : increasing xs = true) (i : ℕ) (hi : i ∈ range (xs.length+1)) :
    0 ≤ stepPrice (radius xs) i := by
  apply sub_nonneg.mpr
  apply pow_le_pow_left₀ (radius_nn xs i)
  exact div_le_div_of_nonneg_right (by exact_mod_cast le_next xs h i (mem_range.mp hi))
    (by norm_num)

theorem step_sum (k : ℕ) :
    ∑ i ∈ range k, stepPrice (radius xs) i = radius xs k ^ 2 := by
  induction k with
  | zero => simp [radius_zero]
  | succ k ih => rw [sum_range_succ, ih, stepPrice]; ring

theorem tally_eq (h : increasing xs = true) (k : ℕ) (hk : k ≤ xs.length + 1) :
    (∑ i ∈ range k, stepPrice (radius xs) i * amount xs i) = (tally xs k:ℝ)/10^17 := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), tally, Nat.cast_add, Nat.cast_mul, widthNat,
      Nat.cast_sub (Nat.pow_le_pow_left (le_next xs h k hk) 2), Nat.cast_pow, Nat.cast_pow]
    unfold stepPrice radius amount
    ring

theorem total_real :
    1.027293576 + (∑ i ∈ range (table.length+1), stepPrice (radius table) i * amount table i) =
      149937232750453363 / 10^17 := by
  rw [tally_eq table ordered _ le_rfl]
  have h : (1027293576:ℝ) * 10^8 + (tally table (table.length+1):ℝ) = 149937232750453363 :=
    by exact_mod_cast total
  linarith only [h]

theorem priced {F : ℝ → ℂ} (hf : Continuous F) {A : Set ℝ} (ha : A ⊆ line)
    (N L : ℕ) (δ : ℝ)
    (hh : ∀ i ∈ range (table.length + 1),
      energy N (A ∩ band L (radius table i)) F ≤ amount table i + δ) :
    1.027293576 + energy N A (fun x => tilt (1/50) L x * F x) ≤
      149937232750453363 / 10^17 + (26/25)^2 * δ := by
  have hl := layer_bound ha N L (table.length+1) (radius table)
    (radius_zero _) (radius_nn _) (radius_last _).ge hf
  have hh' := hl.trans (sum_le_sum (s := range (table.length+1)) fun i hi =>
    mul_le_mul_of_nonneg_left (hh i hi) (price_nonneg table ordered i hi))
  simp only [mul_add, sum_add_distrib, ← sum_mul, step_sum, radius_last] at hh'
  rw [← total_real, add_assoc]
  exact add_le_add le_rfl hh'

end
end Lin2.Grid

end

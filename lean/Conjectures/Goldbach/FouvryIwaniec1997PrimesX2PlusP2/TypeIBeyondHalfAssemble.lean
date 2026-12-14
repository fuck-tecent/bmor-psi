import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalf
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfMain

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Monotonicity of `smoothStep4`, Exact `sqrt` Step Count, Tail & Abel Bounds -/

/-- Real-valued box averaging operator. -/
def boxAvgR (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / δ) * ∫ u in (-(δ / 2))..(δ / 2), f (x - u)

/-- `n`-fold real-valued box average. -/
def boxAvgIterR (δ : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => boxAvgR δ (boxAvgIterR δ n f)

lemma boxAvg_ofReal (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    boxAvg δ (fun y => ((f y : ℝ) : ℂ)) x = ((boxAvgR δ f x : ℝ) : ℂ) := by
  unfold boxAvg boxAvgR
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]

lemma boxAvgIter_ofReal (δ : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    boxAvgIter δ n (fun y => ((f y : ℝ) : ℂ)) x = ((boxAvgIterR δ n f x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    change boxAvg δ (boxAvgIter δ k (fun y => ((f y : ℝ) : ℂ))) x = _
    have hfun : boxAvgIter δ k (fun y => ((f y : ℝ) : ℂ)) =
        fun y => ((boxAvgIterR δ k f y : ℝ) : ℂ) := funext ih
    rw [hfun, boxAvg_ofReal]
    rfl

lemma stepPer_shift (a b x u : ℝ) : stepPer a b (x - u) = stepPer (a + u) (b + u) x := by
  unfold stepPer
  split_ifs with h1 h2
  · rw [show a - (x - u) = (a + u) - x by ring, show b - (x - u) = (b + u) - x by ring]
  · exfalso; linarith
  · exfalso; linarith
  · rfl

lemma stepPer_bounded (a b : ℝ) : ∀ y : ℝ, |stepPer a b y| ≤ max 0 (b - a) + 2 := by
  intro y
  rw [abs_of_nonneg (stepPer_nonneg a b y)]
  unfold stepPer
  split_ifs with hlt
  · have hcard : (Finset.Icc (⌊a - y⌋ + 1) ⌊b - y⌋).card ≤ ⌊b - a⌋₊ + 2 := by
      rw [Int.card_Icc]
      have h1 : (⌊b - y⌋ : ℝ) - (⌊a - y⌋ : ℝ) ≤ (b - a) + 1 := by
        linarith [Int.floor_le (b - y), Int.lt_floor_add_one (a - y)]
      have h2 : (b - a) ≤ (⌊b - a⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one (b - a)).le
      have h3 : (⌊b - y⌋ - ⌊a - y⌋ : ℤ) ≤ (⌊b - a⌋₊ : ℤ) + 2 := by
        have : ((⌊b - y⌋ - ⌊a - y⌋ : ℤ) : ℝ) ≤ ((⌊b - a⌋₊ + 2 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      omega
    have hfl : (⌊b - a⌋₊ : ℝ) ≤ max 0 (b - a) := (Nat.floor_le (by linarith)).trans (le_max_right _ _)
    have hcR : ((Finset.Icc (⌊a - y⌋ + 1) ⌊b - y⌋).card : ℝ) ≤ (⌊b - a⌋₊ : ℝ) + 2 := by exact_mod_cast hcard
    linarith
  · positivity

lemma stepPer_measurable (a b : ℝ) : Measurable (stepPer a b) := by
  unfold stepPer
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    have hrew : (fun y : ℝ => ((Finset.Icc (⌊a - y⌋ + 1) ⌊b - y⌋).card : ℝ)) =
        fun y : ℝ => (((⌊b - y⌋ - ⌊a - y⌋).toNat : ℕ) : ℝ) := by
      ext y; rw [Int.card_Icc]; congr 2; omega
    rw [hrew]
    have hm1 : Measurable (fun y : ℝ => ⌊a - y⌋) := Int.measurable_floor.comp (measurable_const.sub measurable_id)
    have hm2 : Measurable (fun y : ℝ => ⌊b - y⌋) := Int.measurable_floor.comp (measurable_const.sub measurable_id)
    exact (measurable_of_countable (fun z : ℤ => ((z.toNat : ℕ) : ℝ))).comp (hm2.sub hm1)
  · simp only [hlt, ↓reduceIte]; exact measurable_const

lemma boxAvgR_continuous_of_bounded {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hm : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Continuous (boxAvgR δ f) := by
  have hc := boxAvg_continuous_of_bounded hδ (Complex.continuous_ofReal.measurable.comp hm)
    (fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using hM x)
  have hre : boxAvgR δ f = fun x => (boxAvg δ (fun y => ((f y : ℝ) : ℂ)) x).re := by
    ext x; rw [boxAvg_ofReal, Complex.ofReal_re]
  rw [hre]
  exact Complex.continuous_re.comp hc

lemma boxAvgR_bounded {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : ℝ) :
    |boxAvgR δ f x| ≤ M := by
  have hb := boxAvg_norm_le hδ (f := fun y => ((f y : ℝ) : ℂ))
    (fun y => by simpa [Complex.norm_real, Real.norm_eq_abs] using hM y) x
  simpa [boxAvg_ofReal, Complex.norm_real, Real.norm_eq_abs] using hb

lemma boxAvgR_intervalIntegrable {δ : ℝ} {f : ℝ → ℝ} (hm : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (x : ℝ) : IntervalIntegrable (fun u => f (x - u)) volume (-(δ / 2)) (δ / 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  exact IntervalIntegrable.mono_fun (intervalIntegrable_const (c := M))
    (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by
      simpa [Real.norm_eq_abs, abs_of_nonneg hM0] using hM (x - u))

lemma boxAvgR_mono {δ : ℝ} (hδ : 0 < δ) {f g : ℝ → ℝ}
    (hmf : Measurable f) {Mf : ℝ} (hMf : ∀ x, |f x| ≤ Mf)
    (hmg : Measurable g) {Mg : ℝ} (hMg : ∀ x, |g x| ≤ Mg)
    (hle : ∀ y, f y ≤ g y) (x : ℝ) : boxAvgR δ f x ≤ boxAvgR δ g x := by
  unfold boxAvgR
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_on (by linarith)
    (boxAvgR_intervalIntegrable hmf hMf x) (boxAvgR_intervalIntegrable hmg hMg x)
    fun u _ => hle (x - u)

lemma stepPer_le_boxAvgR {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    stepPer (a + δ / 2) (b - δ / 2) x ≤ boxAvgR δ (stepPer a b) x := by
  unfold boxAvgR
  have hlen : δ / 2 - -(δ / 2) = δ := by ring
  have h1 : ∫ u in (-(δ / 2))..(δ / 2), stepPer (a + δ / 2) (b - δ / 2) x ≤
      ∫ u in (-(δ / 2))..(δ / 2), stepPer a b (x - u) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (boxAvgR_intervalIntegrable (stepPer_measurable a b) (stepPer_bounded a b) x) fun u hu => ?_
    rw [stepPer_shift]
    exact stepPer_mono (by linarith [hu.2]) (by linarith [hu.1])
  rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / δ)
  rwa [← mul_assoc, one_div_mul_cancel hδ.ne', one_mul] at h2

lemma boxAvgR_le_stepPer {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    boxAvgR δ (stepPer a b) x ≤ stepPer (a - δ / 2) (b + δ / 2) x := by
  unfold boxAvgR
  have hlen : δ / 2 - -(δ / 2) = δ := by ring
  have h1 : ∫ u in (-(δ / 2))..(δ / 2), stepPer a b (x - u) ≤
      ∫ u in (-(δ / 2))..(δ / 2), stepPer (a - δ / 2) (b + δ / 2) x := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (boxAvgR_intervalIntegrable (stepPer_measurable a b) (stepPer_bounded a b) x)
      intervalIntegrable_const fun u hu => ?_
    rw [stepPer_shift]
    exact stepPer_mono (by linarith [hu.1]) (by linarith [hu.2])
  rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / δ)
  rwa [← mul_assoc, one_div_mul_cancel hδ.ne', one_mul] at h2

lemma stepPer_boxAvgIterR_bounds {a b δ : ℝ} (hδ : 0 < δ) (n : ℕ) (x : ℝ) :
    stepPer (a + (n : ℝ) * (δ / 2)) (b - (n : ℝ) * (δ / 2)) x ≤ boxAvgIterR δ n (stepPer a b) x ∧
    boxAvgIterR δ n (stepPer a b) x ≤ stepPer (a - (n : ℝ) * (δ / 2)) (b + (n : ℝ) * (δ / 2)) x := by
  -- Measurability & boundedness of boxAvgIterR δ k (stepPer a b)
  have hmb : ∀ k : ℕ, Measurable (boxAvgIterR δ k (stepPer a b)) ∧
      ∀ y, |boxAvgIterR δ k (stepPer a b) y| ≤ max 0 (b - a) + 2 := by
    intro k
    induction k with
    | zero => exact ⟨stepPer_measurable a b, stepPer_bounded a b⟩
    | succ j ih =>
      exact ⟨(boxAvgR_continuous_of_bounded hδ ih.1 ih.2).measurable, boxAvgR_bounded hδ ih.2⟩
  induction n generalizing x with
  | zero => simp [boxAvgIterR]
  | succ k ih =>
    constructor
    · calc stepPer (a + ((k + 1 : ℕ) : ℝ) * (δ / 2)) (b - ((k + 1 : ℕ) : ℝ) * (δ / 2)) x
          = stepPer ((a + (k : ℝ) * (δ / 2)) + δ / 2) ((b - (k : ℝ) * (δ / 2)) - δ / 2) x := by
            congr 1 <;> (push_cast; ring)
        _ ≤ boxAvgR δ (stepPer (a + (k : ℝ) * (δ / 2)) (b - (k : ℝ) * (δ / 2))) x :=
            stepPer_le_boxAvgR hδ x
        _ ≤ boxAvgR δ (boxAvgIterR δ k (stepPer a b)) x :=
            boxAvgR_mono hδ (stepPer_measurable _ _) (stepPer_bounded _ _)
              (hmb k).1 (hmb k).2 (fun y => (ih y).1) x
    · calc boxAvgR δ (boxAvgIterR δ k (stepPer a b)) x
          ≤ boxAvgR δ (stepPer (a - (k : ℝ) * (δ / 2)) (b + (k : ℝ) * (δ / 2))) x :=
            boxAvgR_mono hδ (hmb k).1 (hmb k).2
              (stepPer_measurable _ _) (stepPer_bounded _ _) (fun y => (ih y).2) x
        _ ≤ stepPer ((a - (k : ℝ) * (δ / 2)) - δ / 2) ((b + (k : ℝ) * (δ / 2)) + δ / 2) x :=
            boxAvgR_le_stepPer hδ x
        _ = stepPer (a - ((k + 1 : ℕ) : ℝ) * (δ / 2)) (b + ((k + 1 : ℕ) : ℝ) * (δ / 2)) x := by
            congr 1 <;> (push_cast; ring)

lemma stepPer_le_smoothStep4_re {B δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    stepPer 0 B x ≤ (smoothStep4 (-2 * δ) (B + 2 * δ) δ x).re := by
  unfold smoothStep4
  rw [boxAvgIter_ofReal, Complex.ofReal_re]
  have h := (stepPer_boxAvgIterR_bounds (a := -2 * δ) (b := B + 2 * δ) hδ 4 x).1
  convert h using 2 <;> norm_num <;> ring

lemma smoothStep4_re_le_stepPer {B δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (smoothStep4 (2 * δ) (max (2 * δ) (B - 2 * δ)) δ x).re ≤ stepPer 0 B x := by
  unfold smoothStep4
  rw [boxAvgIter_ofReal, Complex.ofReal_re]
  by_cases hB : B - 2 * δ ≤ 2 * δ
  · rw [max_eq_left hB]
    have h0 : stepPer (2 * δ) (2 * δ) = fun _ => 0 := by ext y; simp [stepPer]
    rw [h0]
    have hzero : ∀ k y, boxAvgIterR δ k (fun _ => 0) y = 0 := by
      intro k; induction k with
      | zero => intro y; rfl
      | succ j ih => intro y; simp [boxAvgIterR, boxAvgR, ih]
    rw [hzero]
    exact stepPer_nonneg 0 B x
  · push Not at hB
    rw [max_eq_right hB.le]
    have h := (stepPer_boxAvgIterR_bounds (a := 2 * δ) (b := B - 2 * δ) hδ 4 x).2
    convert h using 2 <;> norm_num <;> ring

/-- Exact identity `Nat.sqrt (X - l^2) / 2 = ⌊Real.sqrt (X - l^2) / 2⌋₊` for `l^2 ≤ X`. -/
lemma natSqrt_div_two_eq_floor (X l : ℕ) (hl : l ^ 2 ≤ X) :
    Nat.sqrt (X - l ^ 2) / 2 = ⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / 2⌋₊ := by
  set n := X - l ^ 2
  have hn_cast : ((n : ℕ) : ℝ) = (X : ℝ) - (l : ℝ) ^ 2 := by
    rw [Nat.cast_sub hl, Nat.cast_pow]
  rw [← hn_cast]
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  set q := Nat.sqrt n / 2
  have h1 : 2 * q ≤ Nat.sqrt n := by omega
  have h2 : Nat.sqrt n < 2 * (q + 1) := by omega
  have hsq1 : (2 * q) ^ 2 ≤ n := by rw [sq]; exact Nat.le_sqrt.1 h1
  have hsq2 : n < (2 * (q + 1)) ^ 2 := by
    by_contra hle; push Not at hle
    rw [sq] at hle
    have := Nat.le_sqrt.2 hle; omega
  have hsq1R : ((2 * q : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq1
  have hsq2R : (n : ℝ) < ((2 * (q + 1) : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq2
  constructor
  · have := (Real.le_sqrt (by positivity) (by positivity)).2 hsq1R
    push_cast at this; linarith
  · have := (Real.sqrt_lt' (by positivity)).2 hsq2R
    push_cast at this; linarith

/-- Exact step-function formula for residue count up to `Nat.sqrt (X - l^2) / 2` with smooth endpoint `√(X - l^2) / (2 d)`. -/
lemma card_Icc_mod_eq_stepPer_sqrt (X l d a : ℕ) (hl : l ^ 2 ≤ X) (hd : 1 ≤ d) :
    (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter (fun k => k % d = a % d)).card : ℝ) =
      stepPer 0 (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))) ((a : ℝ) / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set R : ℝ := Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / 2
  have hRnn : 0 ≤ R := by positivity
  have hM : Nat.sqrt (X - l ^ 2) / 2 = ⌊R⌋₊ := natSqrt_div_two_eq_floor X l hl
  rw [hM, card_Icc_mod_eq_stepPer ⌊R⌋₊ d a hd]
  have hdiv : Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)) = R / (d : ℝ) := by
    dsimp only [R]; ring
  rw [hdiv]
  by_cases hR1 : R < 1
  · have hfl0 : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.2 hR1
    rw [hfl0, Nat.cast_zero, zero_div]
    unfold stepPer
    rw [if_neg (lt_irrefl _)]
    split_ifs with hpos
    · symm
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.Icc_eq_empty_iff]
      intro hle
      have h1 : (⌊0 - (a : ℝ) / (d : ℝ)⌋ : ℝ) + 1 ≤ (⌊R / (d : ℝ) - (a : ℝ) / (d : ℝ)⌋ : ℝ) := by
        exact_mod_cast hle
      set n : ℤ := ⌊R / (d : ℝ) - (a : ℝ) / (d : ℝ)⌋
      have hgt : 0 - (a : ℝ) / (d : ℝ) < (n : ℝ) := by
        linarith [Int.lt_floor_add_one (0 - (a : ℝ) / (d : ℝ))]
      have hle' : (n : ℝ) ≤ R / (d : ℝ) - (a : ℝ) / (d : ℝ) := Int.floor_le _
      have hnd1 : (0 : ℝ) < (n : ℝ) * (d : ℝ) + (a : ℝ) := by
        rw [zero_sub, ← neg_div, div_lt_iff₀ hdR] at hgt; linarith
      have hnd2 : (n : ℝ) * (d : ℝ) + (a : ℝ) < 1 := by
        rw [← sub_div, le_div_iff₀ hdR] at hle'; linarith
      have hZ1 : (0 : ℤ) < n * (d : ℤ) + (a : ℤ) := by exact_mod_cast hnd1
      have hZ2 : n * (d : ℤ) + (a : ℤ) < 1 := by exact_mod_cast hnd2
      omega
    · rfl
  · push Not at hR1
    have hfl_pos : 0 < ⌊R⌋₊ := Nat.floor_pos.2 hR1
    unfold stepPer
    rw [if_pos (div_pos (by exact_mod_cast hfl_pos) hdR), if_pos (div_pos (by linarith) hdR)]
    have heq_fl : ⌊(⌊R⌋₊ : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ)⌋ = ⌊R / (d : ℝ) - (a : ℝ) / (d : ℝ)⌋ := by
      apply le_antisymm
      · exact Int.floor_mono (sub_le_sub_right (div_le_div_of_nonneg_right (Nat.floor_le hRnn) hdR.le) _)
      · rw [Int.le_floor,
          show (⌊R⌋₊ : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ) = ((⌊R⌋₊ : ℝ) - (a : ℝ)) / (d : ℝ) by ring,
          le_div_iff₀ hdR]
        set n : ℤ := ⌊R / (d : ℝ) - (a : ℝ) / (d : ℝ)⌋
        have hle' : (n : ℝ) * (d : ℝ) + (a : ℝ) ≤ R := by
          have hfl : (n : ℝ) ≤ R / (d : ℝ) - (a : ℝ) / (d : ℝ) := Int.floor_le (R / (d : ℝ) - (a : ℝ) / (d : ℝ))
          rw [← sub_div, le_div_iff₀ hdR] at hfl
          linarith
        by_cases hneg : n * (d : ℤ) + (a : ℤ) < 0
        · have : (n : ℝ) * (d : ℝ) + (a : ℝ) < 0 := by exact_mod_cast hneg
          linarith [Nat.cast_nonneg (α := ℝ) ⌊R⌋₊]
        · push Not at hneg
          let k : ℕ := (n * (d : ℤ) + (a : ℤ)).toNat
          have hk : (k : ℤ) = n * (d : ℤ) + (a : ℤ) := Int.toNat_of_nonneg hneg
          have hkR : (k : ℝ) = (n : ℝ) * (d : ℝ) + (a : ℝ) := by exact_mod_cast hk
          have hk_le : k ≤ ⌊R⌋₊ := Nat.le_floor (hkR.symm ▸ hle')
          have hk_leR : (k : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hk_le
          linarith
    rw [heq_fl]

/-! ### Part 2: Sinc Fourth-Power Sum, Fourier Truncation Error, and Discrete Abel Summation -/

/-- Telescoping tail bound for `∑_{k=A}^B 1 / (k * (k - 1)) ≤ 1 / (A - 1)`. -/
lemma sum_inv_mul_pred_le (A B : ℕ) (hA : 2 ≤ A) :
    ∑ k ∈ Finset.Icc A B, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ 1 / ((A - 1 : ℕ) : ℝ) := by
  by_cases hAB : B < A
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · push Not at hAB
    have htel : ∀ k ∈ Finset.Icc A B,
        (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) = 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
      have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [div_sub_div _ _ hkm1.ne' hkpos.ne', one_mul, mul_one, hsub]
    rw [Finset.sum_congr rfl htel]
    -- Induction on B ≥ A: ∑_{k=A}^B (1/(k-1) - 1/k) = 1/(A-1) - 1/B ≤ 1/(A-1)
    have hid : ∀ n : ℕ, ∑ k ∈ Finset.Icc A (A + n), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
        1 / ((A - 1 : ℕ) : ℝ) - 1 / ((A + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc A (A + (m + 1)) = insert (A + m + 1) (Finset.Icc A (A + m)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        have hpred : (A + m + 1) - 1 = A + m := by omega
        rw [hpred]; ring
    have hB_eq : B = A + (B - A) := by omega
    rw [hB_eq, hid (B - A)]
    have : (0 : ℝ) ≤ 1 / ((A + (B - A) : ℕ) : ℝ) := by positivity
    linarith

/-- Uniform `O(1 / δ)` bound on `∑_{1 ≤ |h| ≤ H1} ‖boxMult δ h‖^4`. -/
lemma sum_boxMult_pow_four_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (H1 : ℕ) :
    ∑ h ∈ (Finset.Icc (-(H1 : ℤ)) (H1 : ℤ)).filter (· ≠ 0), ‖boxMult δ h‖ ^ 4 ≤ 10 / δ := by
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  -- Pair h and -h: ‖boxMult δ (-h)‖ = ‖boxMult δ h‖
  have hsymm : ∀ k : ℕ, ‖boxMult δ (-(k : ℤ))‖ = ‖boxMult δ (k : ℤ)‖ := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : (k : ℤ) ≠ 0 := by exact_mod_cast hk
      have hk2 : -(k : ℤ) ≠ 0 := neg_ne_zero.2 hk1
      simp only [boxMult, hk1, hk2, ↓reduceIte, Int.cast_neg, mul_neg, neg_mul, Real.sin_neg, neg_div_neg_eq]
  have hsplit : ∑ h ∈ (Finset.Icc (-(H1 : ℤ)) (H1 : ℤ)).filter (· ≠ 0), ‖boxMult δ h‖ ^ 4 =
      2 * ∑ k ∈ Finset.Icc 1 H1, ‖boxMult δ (k : ℤ)‖ ^ 4 := by
    have hdisj : Disjoint ((Finset.Icc 1 H1).image (fun k : ℕ => (k : ℤ)))
        ((Finset.Icc 1 H1).image (fun k : ℕ => -(k : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.1 hz1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.1 hz2 with ⟨k2, hk2, heq⟩
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have heqS : (Finset.Icc (-(H1 : ℤ)) (H1 : ℤ)).filter (· ≠ 0) =
        ((Finset.Icc 1 H1).image (fun k : ℕ => (k : ℤ))) ∪
        ((Finset.Icc 1 H1).image (fun k : ℕ => -(k : ℤ))) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        by_cases hz : 0 < z
        · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [heqS, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by omega)]
    have hneg_eq : ∑ k ∈ Finset.Icc 1 H1, ‖boxMult δ (-(k : ℤ))‖ ^ 4 =
        ∑ k ∈ Finset.Icc 1 H1, ‖boxMult δ (k : ℤ)‖ ^ 4 :=
      Finset.sum_congr rfl fun k _ => by rw [hsymm k]
    rw [hneg_eq]; ring
  rw [hsplit]
  -- Split k ∈ [1, H1] at K := ⌊1 / δ⌋₊ + 1
  set K : ℕ := ⌊1 / δ⌋₊ + 1
  have hK1 : 1 ≤ K := by omega
  have hK_gt : 1 / δ < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one (1 / δ)
  have hK_le : (K : ℝ) ≤ 1 / δ + 1 := by
    dsimp only [K]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / δ)]
  have hinv_ge1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).2 hδ1
  have hpart : ∑ k ∈ Finset.Icc 1 H1, ‖boxMult δ (k : ℤ)‖ ^ 4 ≤
      (∑ k ∈ Finset.Icc 1 K, (1 : ℝ)) + ∑ k ∈ Finset.Icc (K + 1) H1, ‖boxMult δ (k : ℤ)‖ ^ 4 := by
    have hsub : Finset.Icc 1 H1 ⊆ Finset.Icc 1 K ∪ Finset.Icc (K + 1) H1 := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_union] at hk ⊢; omega
    have hdisjK : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) H1) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    calc ∑ k ∈ Finset.Icc 1 H1, ‖boxMult δ (k : ℤ)‖ ^ 4
        ≤ ∑ k ∈ Finset.Icc 1 K ∪ Finset.Icc (K + 1) H1, ‖boxMult δ (k : ℤ)‖ ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ k ∈ Finset.Icc 1 K, ‖boxMult δ (k : ℤ)‖ ^ 4) +
          ∑ k ∈ Finset.Icc (K + 1) H1, ‖boxMult δ (k : ℤ)‖ ^ 4 :=
          Finset.sum_union hdisjK
      _ ≤ (∑ k ∈ Finset.Icc 1 K, (1 : ℝ)) + ∑ k ∈ Finset.Icc (K + 1) H1, ‖boxMult δ (k : ℤ)‖ ^ 4 := by
          gcongr with k _
          exact (pow_le_one₀ (norm_nonneg _) (norm_boxMult_le_one δ hδ _))
  have hhead : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) ≤ 2 / δ := by
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hKeq : ((K + 1 - 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast (show K + 1 - 1 = K by omega)
    have h2div : 2 / δ = 1 / δ + 1 / δ := by ring
    rw [hKeq, h2div]; linarith
  have htail : ∑ k ∈ Finset.Icc (K + 1) H1, ‖boxMult δ (k : ℤ)‖ ^ 4 ≤ 1 / δ := by
    have hterm : ∀ k ∈ Finset.Icc (K + 1) H1,
        ‖boxMult δ (k : ℤ)‖ ^ 4 ≤ (1 / (δ ^ 4 * (K : ℝ) ^ 2)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
      intro k hk
      have hkK : K + 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hnb := norm_boxMult_le_inv δ hδ (show (k : ℤ) ≠ 0 by omega)
      have hle1 : ‖boxMult δ (k : ℤ)‖ ≤ 1 / ((k : ℝ) * δ) := by
        refine hnb.trans ?_
        rw [Int.cast_natCast, abs_of_pos hkpos]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hpi1, mul_pos hkpos hδ])
      have hpow : ‖boxMult δ (k : ℤ)‖ ^ 4 ≤ 1 / ((k : ℝ) ^ 4 * δ ^ 4) := by
        calc ‖boxMult δ (k : ℤ)‖ ^ 4 ≤ (1 / ((k : ℝ) * δ)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hle1 4
          _ = 1 / ((k : ℝ) ^ 4 * δ ^ 4) := by rw [one_div_pow, mul_pow]
      refine hpow.trans ?_
      rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hK_le_k : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : K ≤ k)
      have hkm1_le_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
      have hK2 : (K : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hKpos.le hK_le_k 2
      have hk2 : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hmul : (K : ℝ) ^ 2 * (((k - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ (k : ℝ) ^ 4 := by
        calc (K : ℝ) ^ 2 * (((k - 1 : ℕ) : ℝ) * (k : ℝ))
            ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul hK2 hk2 (by positivity) (by positivity)
          _ = (k : ℝ) ^ 4 := by ring
      have := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ δ ^ 4)
      linarith
    calc ∑ k ∈ Finset.Icc (K + 1) H1, ‖boxMult δ (k : ℤ)‖ ^ 4
        ≤ ∑ k ∈ Finset.Icc (K + 1) H1, (1 / (δ ^ 4 * (K : ℝ) ^ 2)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (1 / (δ ^ 4 * (K : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc (K + 1) H1, 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (δ ^ 4 * (K : ℝ) ^ 2)) * (1 / ((K + 1 - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_pred_le (K + 1) H1 (by omega)) (by positivity)
      _ = 1 / (δ ^ 4 * (K : ℝ) ^ 3) := by
          have : ((K + 1 - 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast (show K + 1 - 1 = K by omega)
          rw [this]; field_simp
      _ ≤ 1 / δ := by
          have hK3 : (1 / δ) ^ 3 ≤ (K : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hK_gt.le 3
          have hden : δ ≤ δ ^ 4 * (K : ℝ) ^ 3 := by
            have := mul_le_mul_of_nonneg_left hK3 (by positivity : (0 : ℝ) ≤ δ ^ 4)
            have heq : δ ^ 4 * (1 / δ) ^ 3 = δ := by field_simp [hδ.ne']
            linarith
          exact one_div_le_one_div_of_le hδ hden
  have h10 : 2 * (2 / δ + 1 / δ) ≤ 10 / δ := by
    rw [show 2 * (2 / δ + 1 / δ) = 6 * (1 / δ) by ring, show (10 : ℝ) / δ = 10 * (1 / δ) by ring]
    linarith [hinv_ge1]
  linarith

/-- Truncation bound for `smoothStep4`: dropping `|h| > H1` incurs error `≤ 2 / (δ^4 * H1^4)`. -/
lemma smoothStep4_trunc_err {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (H1 : ℕ) (hH1 : 1 ≤ H1) (x : ℝ) :
    ‖smoothStep4 a b δ x - ((b - a : ℝ) : ℂ) -
        ∑ h ∈ (Finset.Icc (-(H1 : ℤ)) (H1 : ℤ)).filter (· ≠ 0),
          stepCoeff a b h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x)‖ ≤
      2 / (δ ^ 4 * (H1 : ℝ) ^ 4) := by
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  set F : ℤ → ℂ := fun h => stepCoeff a b h * (boxMult δ h) ^ 4 * e1 ((h : ℝ) * x)
  have hF_bd : ∀ h : ℤ, h ≠ 0 → ‖F h‖ ≤ 1 / (δ ^ 4 * |(h : ℝ)| ^ 5) := by
    intro h hh
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_e1, mul_one]
    have h1 : ‖stepCoeff a b h‖ ≤ 1 / |(h : ℝ)| := (norm_stepCoeff_le a b hh).trans
      (one_div_le_one_div_of_le (abs_pos.2 (by exact_mod_cast hh)) (by nlinarith [hpi1, abs_nonneg (h : ℝ)]))
    have h2 : ‖boxMult δ h‖ ≤ 1 / (|(h : ℝ)| * δ) := by
      have hhpos : 0 < |(h : ℝ)| * δ := mul_pos (abs_pos.2 (by exact_mod_cast hh)) hδ
      exact (norm_boxMult_le_inv δ hδ hh).trans
        (one_div_le_one_div_of_le hhpos (by nlinarith [hpi1]))
    calc ‖stepCoeff a b h‖ * ‖boxMult δ h‖ ^ 4
        ≤ (1 / |(h : ℝ)|) * (1 / (|(h : ℝ)| * δ)) ^ 4 :=
          mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 4) (by positivity) (by positivity)
      _ = 1 / (δ ^ 4 * |(h : ℝ)| ^ 5) := by rw [one_div_pow, mul_pow]; field_simp
  have hsumm_norm : Summable (fun h : ℤ => ‖F h‖) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      simp only [← Real.rpow_two]
      exact Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)
    have hz0 : Summable (fun h : ℤ => ((h : ℝ) ^ 2)⁻¹) :=
      summable_int_iff_summable_nat_and_neg.2 ⟨hp, by simpa using hp⟩
    have hz : Summable (fun h : ℤ => (1 / δ ^ 4) * ((h : ℝ) ^ 2)⁻¹) := hz0.mul_left (1 / δ ^ 4)
    refine Summable.of_norm_bounded_eventually hz ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun h hh => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hh ⊢
    by_contra hne
    apply hh
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine (hF_bd h hne).trans ?_
    have h1 : (1 : ℝ) ≤ |(h : ℝ)| := by
      have ha : 1 ≤ h.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hne)
      have hb : (1 : ℝ) ≤ ((h.natAbs : ℤ) : ℝ) := by exact_mod_cast ha
      rwa [Int.natCast_natAbs, Int.cast_abs] at hb
    have hp5 : |(h : ℝ)| ^ 2 ≤ |(h : ℝ)| ^ 5 := by
      have : 1 ≤ |(h : ℝ)| ^ 3 := one_le_pow₀ h1; nlinarith [sq_nonneg |(h : ℝ)|]
    have hrew5 : 1 / (δ ^ 4 * |(h : ℝ)| ^ 5) = (1 / δ ^ 4) * (|(h : ℝ)| ^ 5)⁻¹ := by
      have hh0 : |(h : ℝ)| ≠ 0 := by linarith
      field_simp [hδ.ne', hh0]
    rw [hrew5]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sq_abs (h : ℝ)]
    exact inv_anti₀ (by positivity) hp5
  have hsumm_F : Summable F := Summable.of_norm hsumm_norm
  set S : Finset ℤ := Finset.Icc (-(H1 : ℤ)) (H1 : ℤ)
  have hF0 : F 0 = ((b - a : ℝ) : ℂ) := by simp [F, stepCoeff, boxMult, e1]
  have hsumS : ∑ h ∈ S, F h = ((b - a : ℝ) : ℂ) + ∑ h ∈ S.filter (· ≠ 0), F h := by
    have h0S : (0 : ℤ) ∈ S := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0S, hF0]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext h; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  rw [smoothStep4_eq_tsum hab hδ x, sub_sub, ← hsumS]
  have hcompl := hsumm_F.sum_add_tsum_compl (s := S)
  have hdiff : (∑' h : ℤ, F h) - ∑ h ∈ S, F h = ∑' h : (↑(S : Set ℤ)ᶜ : Type), F h.1 := by
    rw [← hcompl]; ring
  rw [hdiff]
  have hnorm_le : ‖∑' h : (↑(S : Set ℤ)ᶜ : Type), F h.1‖ ≤ ∑' h : (↑(S : Set ℤ)ᶜ : Type), ‖F h.1‖ :=
    norm_tsum_le_tsum_norm (hsumm_norm.subtype _)
  refine hnorm_le.trans ?_
  refine le_of_tendsto (hsumm_norm.subtype _).hasSum
    (Filter.Eventually.of_forall fun t => ?_)
  set N : ℕ := max (H1 + 1) (t.sup fun h => h.1.natAbs)
  have ht_sub : t.image (fun h : (↑(S : Set ℤ)ᶜ : Type) => h.1) ⊆
      ((Finset.Icc (H1 + 1) N).image (fun k : ℕ => (k : ℤ))) ∪
      ((Finset.Icc (H1 + 1) N).image (fun k : ℕ => -(k : ℤ))) := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨⟨w, hwS⟩, hwt, rfl⟩
    have hgt : H1 < w.natAbs := by
      have hnot : ¬ (-(H1 : ℤ) ≤ w ∧ w ≤ (H1 : ℤ)) := fun h => hwS (Finset.mem_coe.2 (Finset.mem_Icc.2 h))
      omega
    have hleN : w.natAbs ≤ N := le_trans (Finset.le_sup (f := fun h : (↑(S : Set ℤ)ᶜ : Type) => h.1.natAbs) hwt) (le_max_right _ _)
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hw0 : 0 ≤ w
    · left; exact ⟨w.natAbs, Finset.mem_Icc.2 ⟨by omega, hleN⟩, Int.natAbs_of_nonneg hw0⟩
    · right
      have hwneg : -(w.natAbs : ℤ) = w := by
        have := Int.ofNat_natAbs_of_nonpos (by omega : w ≤ 0); omega
      exact ⟨w.natAbs, Finset.mem_Icc.2 ⟨by omega, hleN⟩, hwneg⟩
  have hsum_t : ∑ h ∈ t, ‖F h.1‖ = ∑ z ∈ t.image (fun h : (↑(S : Set ℤ)ᶜ : Type) => h.1), ‖F z‖ := by
    symm
    exact Finset.sum_image fun a _ b _ heq => Subtype.ext heq
  have hdisj : Disjoint ((Finset.Icc (H1 + 1) N).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc (H1 + 1) N).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.1 hz1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.1 hz2 with ⟨k2, hk2, heq⟩
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hbound_k : ∀ k ∈ Finset.Icc (H1 + 1) N,
      ‖F (k : ℤ)‖ + ‖F (-(k : ℤ))‖ ≤
        (2 / (δ ^ 4 * (H1 : ℝ) ^ 3)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
    intro k hk
    have hk1 : H1 + 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hHpos : (0 : ℝ) < (H1 : ℝ) := by exact_mod_cast (by omega : 0 < H1)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have h1 := hF_bd (k : ℤ) (by omega)
    have h2 := hF_bd (-(k : ℤ)) (by omega)
    have habs1 : |((k : ℤ) : ℝ)| = (k : ℝ) := by rw [Int.cast_natCast, abs_of_pos hkpos]
    have habs2 : |((-(k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hkpos]
    rw [habs1] at h1; rw [habs2] at h2
    have hH_le_k : (H1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : H1 ≤ k)
    have hkm1_le_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
    have hH3 : (H1 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ hHpos.le hH_le_k 3
    have hk2 : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hpow5 : (H1 : ℝ) ^ 3 * (((k - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ (k : ℝ) ^ 5 := by
      calc (H1 : ℝ) ^ 3 * (((k - 1 : ℕ) : ℝ) * (k : ℝ))
          ≤ (k : ℝ) ^ 3 * (k : ℝ) ^ 2 := mul_le_mul hH3 hk2 (by positivity) (by positivity)
        _ = (k : ℝ) ^ 5 := by ring
    have hinv : 1 / (δ ^ 4 * (k : ℝ) ^ 5) ≤ (1 / (δ ^ 4 * (H1 : ℝ) ^ 3)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
      rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := mul_le_mul_of_nonneg_left hpow5 (by positivity : (0 : ℝ) ≤ δ ^ 4)
      linarith
    have h2eq : (2 / (δ ^ 4 * (H1 : ℝ) ^ 3)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) =
        2 * ((1 / (δ ^ 4 * (H1 : ℝ) ^ 3)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)))) := by ring
    linarith
  calc ∑ h ∈ t, ‖F h.1‖
      = ∑ z ∈ t.image (fun h : (↑(S : Set ℤ)ᶜ : Type) => h.1), ‖F z‖ := hsum_t
    _ ≤ ∑ z ∈ ((Finset.Icc (H1 + 1) N).image (fun k : ℕ => (k : ℤ))) ∪
          ((Finset.Icc (H1 + 1) N).image (fun k : ℕ => -(k : ℤ))), ‖F z‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg ht_sub fun _ _ _ => norm_nonneg _
    _ = ∑ k ∈ Finset.Icc (H1 + 1) N, (‖F (k : ℤ)‖ + ‖F (-(k : ℤ))‖) := by
        rw [Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
          Finset.sum_image (fun a _ b _ h => by omega),
          ← Finset.sum_add_distrib]
    _ ≤ ∑ k ∈ Finset.Icc (H1 + 1) N, (2 / (δ ^ 4 * (H1 : ℝ) ^ 3)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) :=
        Finset.sum_le_sum hbound_k
    _ = (2 / (δ ^ 4 * (H1 : ℝ) ^ 3)) * ∑ k ∈ Finset.Icc (H1 + 1) N, 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 / (δ ^ 4 * (H1 : ℝ) ^ 3)) * (1 / ((H1 + 1 - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_mul_pred_le (H1 + 1) N (by omega)) (by positivity)
    _ = 2 / (δ ^ 4 * (H1 : ℝ) ^ 4) := by
        have hH1_pos : (0 : ℝ) < (H1 : ℝ) := by exact_mod_cast (by omega : 0 < H1)
        have : ((H1 + 1 - 1 : ℕ) : ℝ) = (H1 : ℝ) := by exact_mod_cast (show H1 + 1 - 1 = H1 by omega)
        rw [this]; field_simp [hδ.ne', hH1_pos.ne']

/-- Lipschitz bound for `e1`: `‖e1 x - e1 y‖ ≤ 2 π |x - y|`. -/
lemma norm_e1_sub_e1_le (x y : ℝ) : ‖e1 x - e1 y‖ ≤ 2 * Real.pi * |x - y| := by
  have hderiv : ∀ t : ℝ, HasDerivAt e1 ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) * e1 t) t := by
    intro t
    have h := hasDerivAt_e1_mul 1 t
    simpa [one_mul, mul_one] using h
  have hcont : Continuous (fun t : ℝ => (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * e1 t) :=
    continuous_const.mul continuous_e1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable y x)
  rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
    (f := fun t => (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * e1 t) (C := 2 * Real.pi)
    (fun t _ => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_I, mul_one, norm_e1, mul_one])
  simpa using hbd

/-- Discrete Abel summation by parts on `Finset.Icc 1 L`. -/
lemma abel_summation_Icc (L : ℕ) (hL : 1 ≤ L) (a g : ℕ → ℂ) :
    ‖∑ l ∈ Finset.Icc 1 L, a l * g l‖ ≤
      ‖∑ k ∈ Finset.Icc 1 L, a k‖ * ‖g L‖ +
      ∑ l ∈ Finset.Icc 1 (L - 1), ‖∑ k ∈ Finset.Icc 1 l, a k‖ * ‖g l - g (l + 1)‖ := by
  -- Prove exact algebraic identity by induction on L ≥ 1
  have hid : ∀ n : ℕ, ∑ l ∈ Finset.Icc 1 (n + 1), a l * g l =
      (∑ k ∈ Finset.Icc 1 (n + 1), a k) * g (n + 1) +
      ∑ l ∈ Finset.Icc 1 n, (∑ k ∈ Finset.Icc 1 l, a k) * (g l - g (l + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hIcc1 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      have hnot2 : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep : ∑ l ∈ Finset.Icc 1 (m + 1), (∑ k ∈ Finset.Icc 1 l, a k) * (g l - g (l + 1)) =
          (∑ k ∈ Finset.Icc 1 (m + 1), a k) * (g (m + 1) - g (m + 2)) +
          ∑ l ∈ Finset.Icc 1 m, (∑ k ∈ Finset.Icc 1 l, a k) * (g l - g (l + 1)) := by
        conv_lhs => rw [hIcc2]
        rw [Finset.sum_insert hnot2]
      rw [hIcc1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1, hstep]
      ring
  have hL_eq : L = (L - 1) + 1 := by omega
  rw [hL_eq, hid (L - 1)]
  calc ‖(∑ k ∈ Finset.Icc 1 (L - 1 + 1), a k) * g (L - 1 + 1) +
          ∑ l ∈ Finset.Icc 1 (L - 1), (∑ k ∈ Finset.Icc 1 l, a k) * (g l - g (l + 1))‖
      ≤ ‖(∑ k ∈ Finset.Icc 1 (L - 1 + 1), a k) * g (L - 1 + 1)‖ +
        ‖∑ l ∈ Finset.Icc 1 (L - 1), (∑ k ∈ Finset.Icc 1 l, a k) * (g l - g (l + 1))‖ :=
        norm_add_le _ _
    _ ≤ ‖∑ k ∈ Finset.Icc 1 (L - 1 + 1), a k‖ * ‖g (L - 1 + 1)‖ +
        ∑ l ∈ Finset.Icc 1 (L - 1), ‖(∑ k ∈ Finset.Icc 1 l, a k) * (g l - g (l + 1))‖ :=
        (add_le_add (by rw [norm_mul]) (norm_sum_le _ _))
    _ = ‖∑ k ∈ Finset.Icc 1 (L - 1 + 1), a k‖ * ‖g (L - 1 + 1)‖ +
        ∑ l ∈ Finset.Icc 1 (L - 1), ‖∑ k ∈ Finset.Icc 1 l, a k‖ * ‖g l - g (l + 1)‖ := by
        congr 1; refine Finset.sum_congr rfl fun l _ => norm_mul _ _

end

end FouvryIwaniec1997


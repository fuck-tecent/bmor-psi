import Conjectures.OptimizationConstants.SidonAutoconvolutionLower.PrimeGap186.StepIntervals

import Mathlib
import Conjectures.OptimizationConstants.SidonAutoconvolutionLower.Analysis

/- Adapted for the frozen Sidon target and Mathlib 4.36 from
https://github.com/lefttosolve2/open-math-agents/blob/8213c746fbf208233da35ae66e643dc06034c173/proofs/Constant1a.mem_Ioc_c1a.lean
Proof by @akhtyamovpavel. The constant, imports, and conclusion have been adapted.
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Copyright The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in this repository.
-/

namespace C1aLower

open MeasureTheory Set Real

/- ### Block D: Taylor Sin Lower Bound, Rational / Fejer-Riesz Certificate, and Closing Inequality -/

lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf0 : f 0 = 0) (hf'0 : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
    rw [(hderiv y).deriv]
    exact hf'0 y (interior_subset hy)
  have h := hmono (le_refl (0 : ℝ)) hx hx
  simpa [hf0] using h

lemma pow_div_fac_hasDerivAt (n : ℕ) (c : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * x ^ n / c) x := by
  have h := (hasDerivAt_pow (n + 1) x).div_const c
  simpa only [Nat.add_sub_cancel] using h

lemma one_sub_cos_hasDerivAt (y : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin y) y := by
  have hc := (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)
  rwa [zero_sub, neg_neg] at hc

lemma pow_fac_hasDerivAt (n : ℕ) (c d : ℝ) (hd0 : d ≠ 0)
    (hcd : c = ((n + 1 : ℕ) : ℝ) * d) (y : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ (n + 1) / c) (y ^ n / d) y := by
  have h := pow_div_fac_hasDerivAt n c y
  rwa [show (((n + 1 : ℕ) : ℝ) * y ^ n / c) = y ^ n / d by rw [hcd]; field_simp] at h

lemma sin_taylor_lower {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - x ^ 2 * (1 / 6 - x ^ 2 * (1 / 120 - x ^ 2 * (1 / 5040)))) ≤ Real.sin x := by
  have hd0 : ∀ t, 0 ≤ t → 0 ≤ 1 - Real.cos t := fun t _ => sub_nonneg.mpr (Real.cos_le_one t)
  have hd1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (continuous_id.sub Real.continuous_sin)
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y)) (by norm_num) hd0 ht
  have d2h : ∀ y, HasDerivAt (fun s : ℝ => s ^ 2 / 2 - (1 - Real.cos s)) (y - Real.sin y) y := fun y =>
    (show HasDerivAt (fun s : ℝ => s ^ 2 / 2) y y by
      simpa using pow_fac_hasDerivAt 1 2 1 (by norm_num) (by norm_num) y).sub
      (one_sub_cos_hasDerivAt y)
  have hd2 : ∀ t, 0 ≤ t → 0 ≤ t ^ 2 / 2 - (1 - Real.cos t) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos))
      d2h (by norm_num) hd1 ht
  have d3h : ∀ y, HasDerivAt (fun s : ℝ => s ^ 3 / 6 - (s - Real.sin s))
      (y ^ 2 / 2 - (1 - Real.cos y)) y := fun y =>
    (pow_fac_hasDerivAt 2 6 2 (by norm_num) (by norm_num) y).sub
      ((hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
  have hd3 : ∀ t, 0 ≤ t → 0 ≤ t ^ 3 / 6 - (t - Real.sin t) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (((continuous_pow 3).div_const 6).sub (continuous_id.sub Real.continuous_sin))
      d3h (by norm_num) hd2 ht
  have d4h : ∀ y, HasDerivAt (fun s : ℝ => s ^ 4 / 24 - (s ^ 2 / 2 - (1 - Real.cos s)))
      (y ^ 3 / 6 - (y - Real.sin y)) y := fun y =>
    (pow_fac_hasDerivAt 3 24 6 (by norm_num) (by norm_num) y).sub (d2h y)
  have hd4 : ∀ t, 0 ≤ t → 0 ≤ t ^ 4 / 24 - (t ^ 2 / 2 - (1 - Real.cos t)) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (((continuous_pow 4).div_const 24).sub
        (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)))
      d4h (by norm_num) hd3 ht
  have d5h : ∀ y, HasDerivAt (fun s : ℝ => s ^ 5 / 120 - (s ^ 3 / 6 - (s - Real.sin s)))
      (y ^ 4 / 24 - (y ^ 2 / 2 - (1 - Real.cos y))) y := fun y =>
    (pow_fac_hasDerivAt 4 120 24 (by norm_num) (by norm_num) y).sub (d3h y)
  have hd5 : ∀ t, 0 ≤ t → 0 ≤ t ^ 5 / 120 - (t ^ 3 / 6 - (t - Real.sin t)) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (((continuous_pow 5).div_const 120).sub
        (((continuous_pow 3).div_const 6).sub (continuous_id.sub Real.continuous_sin)))
      d5h (by norm_num) hd4 ht
  have d6h : ∀ y, HasDerivAt
      (fun s : ℝ => s ^ 6 / 720 - (s ^ 4 / 24 - (s ^ 2 / 2 - (1 - Real.cos s))))
      (y ^ 5 / 120 - (y ^ 3 / 6 - (y - Real.sin y))) y := fun y =>
    (pow_fac_hasDerivAt 5 720 120 (by norm_num) (by norm_num) y).sub (d4h y)
  have hd6 : ∀ t, 0 ≤ t → 0 ≤ t ^ 6 / 720 - (t ^ 4 / 24 - (t ^ 2 / 2 - (1 - Real.cos t))) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (((continuous_pow 6).div_const 720).sub
        (((continuous_pow 4).div_const 24).sub
          (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos))))
      d6h (by norm_num) hd5 ht
  have hd7 := nonneg_of_hasDerivAt_nonneg
    (((continuous_pow 7).div_const 5040).sub
      (((continuous_pow 5).div_const 120).sub
        (((continuous_pow 3).div_const 6).sub (continuous_id.sub Real.continuous_sin))))
    (fun y => (pow_fac_hasDerivAt 6 5040 720 (by norm_num) (by norm_num) y).sub (d5h y))
    (by norm_num) hd6 hx
  simp only [Pi.sub_apply, id_eq] at hd7
  have hpoly : x * (1 - x ^ 2 * (1 / 6 - x ^ 2 * (1 / 120 - x ^ 2 * (1 / 5040)))) =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by ring
  linarith

def N_modes : ℕ := 66
def D_a : ℤ := 100000
def D_p : ℤ := 100000
def D_ell : ℚ := 100000000

def E_list : List ℕ := [
  76091979, 35921028, 19140762, 17919210, 13681447, 9824868, 9717953, 8633700, 6975560, 6563202, 5781653, 5024789, 5251788, 5253985, 4973638, 5000009, 4732687, 4315870, 4230082, 3995432, 3617585, 3436061, 3168699, 2891712, 2867872, 2805873, 2673880, 2648032, 2537045, 2376721, 2339569, 2252066, 2108439, 2043542, 1942137, 1833428, 1835840, 1820753, 1770358, 1767676, 1719524, 1640946, 1619795, 1567533, 1479625, 1428594, 1352653, 1267771, 1241861, 1203758, 1143330, 1109674, 1048710, 969367, 925486, 864153, 782582, 726215, 657024, 585168, 554583, 520041, 474733, 450671, 412141, 364497
]

def A_list : List ℤ := [
  174609, -110944, 39067, 11264, -26831, 15320, 3666, -13277, 9163, 1322, -7848, 5870, 1075, -5976, 4877, 322, -4466, 4095, -189, -3321, 3402, -461, -2462, 2735, -437, -2035, 2392, -520, -1645, 2089, -570, -1330, 1828, -595, -1070, 1582, -560, -922, 1450, -600, -743, 1306, -631, -568, 1154, -644, -404, 989, -618, -288, 861, -613, -156, 709, -581, -40, 552, -524, 53, 397, -451, 127, 252, -395, 278, -91
]

def P_list : List ℤ := [
  3274, -2811, 2722, -2420, 2059, -1684, 1216, -779, 330, 96, -485, 854, -1191, 1481, -1722, 1894, -1980, 1979, -1845, 1633, -1331, 941, -509, 58, 339, -645, 803, -774, 602, -306, -56, 365, -507, 485, -272, -25, 293, -400, 277, -4, -247, 306, -129, -119, 258, -139, -125, 206, -37, -156, 109, 97, -113, -80, 78, 84, -19, -79, -68, -34, -12, -3, -1, 0, 0, 0, 0
]

def piLo : ℚ := 3141592 / 1000000
def piHi : ℚ := 3141593 / 1000000

def sinPolyQ (x : ℚ) : ℚ :=
  let x2 := x * x
  x * (1 - x2 * (1 / 6 - x2 * (1 / 120 - x2 * (1 / 5040))))

def absQ (r : ℚ) : ℚ := if r < 0 then -r else r

def nearestIntQ (q : ℚ) : ℤ :=
  (2 * q.num + (q.den : ℤ)) / (2 * (q.den : ℤ))

def sincSqLoQ (q : ℚ) : ℚ :=
  let k := nearestIntQ q
  let r := absQ (q - k)
  let s := sinPolyQ (r * piLo)
  let d := q * piHi
  let s' := if 0 < s then s else 0
  (s' / d) * (s' / d)

def tentPairs : List (ℚ × ℚ) :=
  [(1/8, 7136/10000), (1/16, 1277/10000), (1/32, 956/10000), (1/90, 313/10000), (1/240, 318/10000)]

def checkKtildeLoop (j : ℕ) : List ℕ → Bool
  | [] => true
  | e :: es =>
    let pairsOk := tentPairs.all (fun ⟨b, _⟩ =>
      let q : ℚ := ((8 * j : ℚ) / 3) * b
      absQ (q - nearestIntQ q) ≤ 1 / 2)
    let sumQ : ℚ := tentPairs.foldl (fun acc ⟨b, lam⟩ =>
      let q : ℚ := ((8 * j : ℚ) / 3) * b
      acc + lam * sincSqLoQ q) 0
    (pairsOk && 0 < e && (e : ℚ) / D_ell ≤ sumQ) && checkKtildeLoop (j + 1) es

theorem checkKtilde_ok : checkKtildeLoop 1 E_list = true := by decide +kernel

lemma absQ_cast (r : ℚ) : ((absQ r : ℚ) : ℝ) = |(r : ℝ)| := by
  unfold absQ
  split_ifs with h
  · rw [Rat.cast_neg, abs_of_neg (by exact_mod_cast h)]
  · rw [abs_of_nonneg (by exact_mod_cast (not_lt.mp h))]

lemma sincSqLoQ_le {q : ℚ} (hq : 0 < q) (hr : absQ (q - nearestIntQ q) ≤ 1 / 2) :
    ((sincSqLoQ q : ℚ) : ℝ) ≤ (Real.sin ((q : ℝ) * Real.pi) / ((q : ℝ) * Real.pi)) ^ 2 := by
  dsimp only [sincSqLoQ]
  set k := nearestIntQ q
  set r := absQ (q - k)
  set s := sinPolyQ (r * piLo)
  set d := q * piHi
  set s' := if 0 < s then s else 0
  have hpi_lo : (piLo : ℝ) < Real.pi := by
    have : (piLo : ℝ) = 3.141592 := by unfold piLo; norm_num
    rw [this]; exact Real.pi_gt_d6
  have hpi_hi : Real.pi < (piHi : ℝ) := by
    have : (piHi : ℝ) = 3.141593 := by unfold piHi; norm_num
    rw [this]; exact Real.pi_lt_d6
  have hpi_lo_pos : (0 : ℝ) < (piLo : ℝ) := by unfold piLo; norm_num
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    dsimp only [d]; push_cast; exact mul_pos hqR (lt_trans Real.pi_pos hpi_hi)
  have hqpi_pos : 0 < (q : ℝ) * Real.pi := mul_pos hqR Real.pi_pos
  have hqpi_le_d : (q : ℝ) * Real.pi ≤ (d : ℝ) := by
    have : (d : ℝ) = (q : ℝ) * (piHi : ℝ) := by push_cast [d]; rfl
    rw [this]; exact mul_le_mul_of_nonneg_left hpi_hi.le hqR.le
  rw [Rat.cast_mul, Rat.cast_div]
  rcases le_or_gt s 0 with hs0 | hs0
  · have hs'_zero : s' = 0 := ite_eq_right (not_lt.mpr hs0)
    rw [hs'_zero, Rat.cast_zero, zero_div, mul_zero]
    exact sq_nonneg _
  · have hs'_eq : s' = s := if_pos hs0
    rw [hs'_eq, ← sq]
    have hr_cast : (r : ℝ) = |(q : ℝ) - (k : ℝ)| := by
      have := absQ_cast (q - k)
      push_cast at this
      exact this
    have hr0 : 0 ≤ (r : ℝ) := hr_cast ▸ abs_nonneg _
    have hr_half : (r : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr hr
    have hr_piLo_nonneg : 0 ≤ (r : ℝ) * (piLo : ℝ) := mul_nonneg hr0 hpi_lo_pos.le
    have hs_taylor : (s : ℝ) ≤ Real.sin ((r : ℝ) * (piLo : ℝ)) := by
      have hcast : (s : ℝ) = ((r : ℝ) * (piLo : ℝ)) *
          (1 - ((r : ℝ) * (piLo : ℝ)) ^ 2 *
            (1 / 6 - ((r : ℝ) * (piLo : ℝ)) ^ 2 * (1 / 120 - ((r : ℝ) * (piLo : ℝ)) ^ 2 * (1 / 5040)))) := by
        dsimp only [s, sinPolyQ]; push_cast; ring
      rw [hcast]
      exact sin_taylor_lower hr_piLo_nonneg
    have hsin_mono : Real.sin ((r : ℝ) * (piLo : ℝ)) ≤ Real.sin ((r : ℝ) * Real.pi) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ (mul_le_mul_of_nonneg_left hpi_lo.le hr0)
      · linarith
      · calc (r : ℝ) * Real.pi ≤ (1 / 2) * Real.pi := mul_le_mul_of_nonneg_right hr_half Real.pi_pos.le
          _ = Real.pi / 2 := by ring
    have hsin_abs : Real.sin ((r : ℝ) * Real.pi) = |Real.sin ((q : ℝ) * Real.pi)| := by
      have hshift : |Real.sin (((q : ℝ) - (k : ℝ)) * Real.pi)| = |Real.sin ((q : ℝ) * Real.pi)| := by
        rw [sub_mul, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [← hshift, hr_cast]
      rcases le_total 0 ((q : ℝ) - (k : ℝ)) with hqk | hqk
      · rw [abs_of_nonneg hqk]
        have hsin0 : 0 ≤ Real.sin (((q : ℝ) - (k : ℝ)) * Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hqk Real.pi_pos.le) (by
            have hle : (q : ℝ) - (k : ℝ) ≤ 1 / 2 := by rwa [← abs_of_nonneg hqk, ← hr_cast]
            nlinarith [Real.pi_pos])
        exact (abs_of_nonneg hsin0).symm
      · rw [abs_of_nonpos hqk, neg_mul, Real.sin_neg]
        have hsin0 : Real.sin (((q : ℝ) - (k : ℝ)) * Real.pi) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonpos_of_nonneg hqk Real.pi_pos.le) (by
            have hle : -((q : ℝ) - (k : ℝ)) ≤ 1 / 2 := by rwa [← abs_of_nonpos hqk, ← hr_cast]
            nlinarith [Real.pi_pos])
        exact (abs_of_nonpos hsin0).symm
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
    have hfrac : (s : ℝ) / (d : ℝ) ≤ |Real.sin ((q : ℝ) * Real.pi)| / ((q : ℝ) * Real.pi) := by
      calc (s : ℝ) / (d : ℝ) ≤ |Real.sin ((q : ℝ) * Real.pi)| / (d : ℝ) := by
            apply div_le_div_of_nonneg_right _ hd_pos.le
            exact hsin_abs ▸ hs_taylor.trans hsin_mono
        _ ≤ |Real.sin ((q : ℝ) * Real.pi)| / ((q : ℝ) * Real.pi) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hqpi_pos hqpi_le_d
    calc ((s : ℝ) / (d : ℝ)) ^ 2
        ≤ (|Real.sin ((q : ℝ) * Real.pi)| / ((q : ℝ) * Real.pi)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hs_pos.le hd_pos.le) hfrac 2
      _ = (Real.sin ((q : ℝ) * Real.pi) / ((q : ℝ) * Real.pi)) ^ 2 := by
          rw [div_pow, sq_abs, ← div_pow]

noncomputable def bs5 (i : ℕ) : ℝ := (((tentPairs.getD i (0, 0)).1 : ℚ) : ℝ)
noncomputable def lam5 (i : ℕ) : ℝ := (((tentPairs.getD i (0, 0)).2 : ℚ) : ℝ)
noncomputable def ell5 (j : ℕ) : ℝ := ((E_list.getD (j - 1) 0 : ℕ) : ℝ) / (D_ell : ℝ)

lemma foldl_tentPairs_le (j : ℕ) (hj : 1 ≤ j) (ps : List (ℚ × ℚ)) (acc : ℚ)
    (hbs : ∀ p ∈ ps, 0 < p.1) (hlam : ∀ p ∈ ps, 0 ≤ p.2)
    (hpairs : ps.all (fun p => absQ (((8 * j : ℚ) / 3) * p.1 - nearestIntQ (((8 * j : ℚ) / 3) * p.1)) ≤ 1 / 2) = true) :
    ((ps.foldl (fun a p => a + p.2 * sincSqLoQ (((8 * j : ℚ) / 3) * p.1)) acc : ℚ) : ℝ) ≤
      (acc : ℝ) + (ps.map (fun p => (p.2 : ℝ) * (Real.sin (modeFreq j * (p.1 : ℝ)) / (modeFreq j * (p.1 : ℝ))) ^ 2)).sum := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpairs ⊢
    have hp_b : 0 < p.1 := hbs p (by simp)
    have hp_lam : 0 ≤ p.2 := hlam p (by simp)
    have hq_pos : 0 < ((8 * j : ℚ) / 3) * p.1 :=
      mul_pos (div_pos (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < j))) (by norm_num)) hp_b
    have hsinc := sincSqLoQ_le hq_pos hpairs.1
    have hfreq : (((((8 * j : ℚ) / 3) * p.1 : ℚ) : ℝ) * Real.pi) = modeFreq j * (p.1 : ℝ) := by
      unfold modeFreq; push_cast; ring
    rw [hfreq] at hsinc
    have hstep : ((acc + p.2 * sincSqLoQ (((8 * j : ℚ) / 3) * p.1) : ℚ) : ℝ) ≤
        (acc : ℝ) + (p.2 : ℝ) * (Real.sin (modeFreq j * (p.1 : ℝ)) / (modeFreq j * (p.1 : ℝ))) ^ 2 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_left hsinc (Rat.cast_nonneg.mpr hp_lam)]
    have hrec := ih (acc + p.2 * sincSqLoQ (((8 * j : ℚ) / 3) * p.1))
      (fun x hx => hbs x (by simp [hx])) (fun x hx => hlam x (by simp [hx])) hpairs.2
    linarith

lemma checkKtildeLoop_sound : ∀ (j : ℕ) (es : List ℕ), 1 ≤ j → checkKtildeLoop j es = true →
    ∀ idx < es.length,
      0 < (((es.getD idx 0 : ℕ) : ℝ) / (D_ell : ℝ)) ∧
      (((es.getD idx 0 : ℕ) : ℝ) / (D_ell : ℝ)) ≤
        ∑ i ∈ Finset.range 5, lam5 i * (Real.sin (modeFreq (j + idx) * bs5 i) / (modeFreq (j + idx) * bs5 i)) ^ 2 := by
  intro j es
  induction es generalizing j with
  | nil => intro _ _ idx hidx; simp at hidx
  | cons e es ih =>
    intro hj hloop idx hidx
    simp only [checkKtildeLoop, Bool.and_eq_true, decide_eq_true_eq] at hloop
    rcases hloop with ⟨⟨⟨hpairs, he0⟩, he_le⟩, htail⟩
    cases idx with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      have hDell : (0 : ℝ) < (D_ell : ℝ) := by unfold D_ell; norm_num
      have he_pos : 0 < ((e : ℝ) / (D_ell : ℝ)) := div_pos (Nat.cast_pos.mpr he0) hDell
      have hbs_pos : ∀ p ∈ tentPairs, 0 < p.1 := by decide +kernel
      have hlam_nn : ∀ p ∈ tentPairs, 0 ≤ p.2 := by decide +kernel
      have hfold := foldl_tentPairs_le j hj tentPairs 0 hbs_pos hlam_nn hpairs
      rw [Rat.cast_zero, zero_add] at hfold
      have hmap_eq : (tentPairs.map (fun p => (p.2 : ℝ) *
          (Real.sin (modeFreq j * (p.1 : ℝ)) / (modeFreq j * (p.1 : ℝ))) ^ 2)).sum =
          ∑ i ∈ Finset.range 5, lam5 i * (Real.sin (modeFreq j * bs5 i) / (modeFreq j * bs5 i)) ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        simp only [tentPairs, bs5, lam5, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        norm_num
        ring
      have he_leR : ((e : ℝ) / (D_ell : ℝ)) ≤
          ((tentPairs.foldl (fun acc ⟨b, lam⟩ => acc + lam * sincSqLoQ (((8 * j : ℚ) / 3) * b)) 0 : ℚ) : ℝ) := by
        have : (((e : ℚ) / D_ell : ℚ) : ℝ) ≤ _ := Rat.cast_le.mpr he_le
        push_cast at this
        exact this
      exact ⟨he_pos, he_leR.trans (hfold.trans_eq hmap_eq)⟩
    | succ k =>
      simp only [List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] at hidx ⊢
      have := ih (j + 1) (by omega) htail k hidx
      rwa [show j + 1 + k = j + (k + 1) by omega] at this

lemma ell5_ok : ∀ j ∈ Finset.Icc 1 N_modes,
    0 < ell5 j ∧ ell5 j ≤ ∑ i ∈ Finset.range 5, lam5 i * (Real.sin (modeFreq j * bs5 i) / (modeFreq j * bs5 i)) ^ 2 := by
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩
  have hlen : E_list.length = N_modes := by decide
  have h := checkKtildeLoop_sound 1 E_list (le_refl 1) checkKtilde_ok (j - 1) (by omega)
  rwa [show 1 + (j - 1) = j by omega] at h

def addPoly : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addPoly xs ys

def scalePoly (c : ℤ) : List ℤ → List ℤ := List.map (c * ·)

def subPoly : List ℤ → List ℤ → List ℤ
  | [], ys => scalePoly (-1) ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subPoly xs ys

def mul6CosPlus2 (u : List ℤ) : List ℤ :=
  let twoU := scalePoly 2 u
  let up := match u with
    | [] => []
    | u0 :: rest => 0 :: (2 * u0) :: rest
  let down := match u with
    | [] => []
    | _ :: rest => rest
  addPoly twoU (addPoly (scalePoly 3 up) (scalePoly 3 down))

def dotOverlap : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + dotOverlap xs ys
  | _, _ => 0

def fejerGo : ℕ → List ℤ → List ℤ → List ℤ
  | _, _, [] => []
  | d, p, cur@(_ :: rest) =>
    (if d = 0 then dotOverlap p p else 2 * dotOverlap p cur) :: fejerGo (d + 1) p rest

def fejerAll (p : List ℤ) : List ℤ := fejerGo 0 p p

def absPolySum : List ℤ → ℤ
  | [] => 0
  | x :: xs => (if x < 0 then -x else x) + absPolySum xs

def gScaledGo (uPrev uCurr acc : List ℤ) : List ℤ → List ℤ
  | [] => acc
  | aj :: rest =>
    let acc' := addPoly (scalePoly 4 acc) (scalePoly aj uCurr)
    let uNext := addPoly (mul6CosPlus2 uCurr) (scalePoly (-16) uPrev)
    gScaledGo uCurr uNext acc' rest

def gScaledPoly : List ℤ := gScaledGo [1] [1, 3] [] A_list

def checkFejer : Bool :=
  let pow4N : ℤ := (4 : ℤ) ^ N_modes
  let scaleG : ℤ := D_p * D_p
  let scaleF : ℤ := D_a * pow4N
  let scaleMCert : ℤ := (D_a / 10000) * pow4N * D_p * D_p
  let target := subPoly (scalePoly scaleG gScaledPoly) [9997 * scaleMCert]
  let fScaled := scalePoly scaleF (fejerAll P_list)
  let residScaled := absPolySum (subPoly target fScaled)
  1000000 * residScaled ≤ 25 * D_a * pow4N * D_p * D_p

theorem checkFejer_ok : checkFejer = true := by decide +kernel

noncomputable def evalCosShift : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | m, c :: cs, φ => (c : ℝ) * Real.cos ((m : ℝ) * φ) + evalCosShift (m + 1) cs φ

noncomputable def evalSinShift : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | m, c :: cs, φ => (c : ℝ) * Real.sin ((m : ℝ) * φ) + evalSinShift (m + 1) cs φ

lemma evalCosShift_addPoly : ∀ (m : ℕ) (xs ys : List ℤ) (φ : ℝ),
    evalCosShift m (addPoly xs ys) φ = evalCosShift m xs φ + evalCosShift m ys φ
  | _, [], ys, _ => by simp [addPoly, evalCosShift]
  | _, x :: xs, [], _ => by simp [addPoly, evalCosShift]
  | m, x :: xs, y :: ys, φ => by
    simp only [addPoly, evalCosShift, Int.cast_add]
    rw [evalCosShift_addPoly (m + 1) xs ys φ]
    ring

lemma evalCosShift_scalePoly : ∀ (m : ℕ) (c : ℤ) (xs : List ℤ) (φ : ℝ),
    evalCosShift m (scalePoly c xs) φ = (c : ℝ) * evalCosShift m xs φ
  | _, _, [], _ => by simp [scalePoly, evalCosShift]
  | m, c, x :: xs, φ => by
    have hrec := evalCosShift_scalePoly (m + 1) c xs φ
    unfold scalePoly at hrec ⊢
    simp only [List.map_cons, evalCosShift, Int.cast_mul]
    rw [hrec]
    ring

lemma evalCosShift_subPoly : ∀ (m : ℕ) (xs ys : List ℤ) (φ : ℝ),
    evalCosShift m (subPoly xs ys) φ = evalCosShift m xs φ - evalCosShift m ys φ
  | _, [], ys, φ => by
    simp only [subPoly, evalCosShift_scalePoly, evalCosShift, Int.cast_neg, Int.cast_one]
    ring
  | _, x :: xs, [], _ => by simp [subPoly, evalCosShift]
  | m, x :: xs, y :: ys, φ => by
    simp only [subPoly, evalCosShift, Int.cast_sub]
    rw [evalCosShift_subPoly (m + 1) xs ys φ]
    ring

lemma abs_evalCosShift_le : ∀ (m : ℕ) (cs : List ℤ) (φ : ℝ),
    |evalCosShift m cs φ| ≤ (absPolySum cs : ℝ)
  | _, [], _ => by simp [evalCosShift, absPolySum]
  | m, c :: cs, φ => by
    simp only [evalCosShift, absPolySum, Int.cast_add]
    have hrec := abs_evalCosShift_le (m + 1) cs φ
    have hterm : |(c : ℝ) * Real.cos ((m : ℝ) * φ)| ≤ ((if c < 0 then -c else c : ℤ) : ℝ) := by
      rw [abs_mul]
      have h1 := mul_le_of_le_one_right (abs_nonneg (c : ℝ)) (Real.abs_cos_le_one ((m : ℝ) * φ))
      have habs : |(c : ℝ)| = ((if c < 0 then -c else c : ℤ) : ℝ) := by
        split_ifs with hc
        · rw [Int.cast_neg, abs_of_neg (Int.cast_lt_zero.mpr hc)]
        · rw [abs_of_nonneg (Int.cast_nonneg (not_lt.mp hc))]
      rw [← habs]
      exact h1
    exact (abs_add_le _ _).trans (add_le_add hterm hrec)

lemma two_cos_mul_evalCosShift : ∀ (m : ℕ) (_hm : 1 ≤ m) (cs : List ℤ) (φ : ℝ),
    2 * Real.cos φ * evalCosShift m cs φ = evalCosShift (m + 1) cs φ + evalCosShift (m - 1) cs φ
  | _, _, [], _ => by simp [evalCosShift]
  | m, hm, c :: cs, φ => by
    simp only [evalCosShift]
    have hrec := two_cos_mul_evalCosShift (m + 1) (by omega) cs φ
    rw [show m + 1 - 1 = m by omega] at hrec
    rw [show m - 1 + 1 = m by omega]
    have htrig : 2 * Real.cos φ * Real.cos ((m : ℝ) * φ) =
        Real.cos (((m + 1 : ℕ) : ℝ) * φ) + Real.cos (((m - 1 : ℕ) : ℝ) * φ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) * φ = (m : ℝ) * φ + φ := by push_cast; ring
      have hm2 : ((m - 1 : ℕ) : ℝ) * φ = (m : ℝ) * φ - φ := by
        have hnat : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m = m - 1 + 1)
        rw [hnat]; ring
      rw [hm1, hm2, Real.cos_add, Real.cos_sub]
      ring
    linear_combination (c : ℝ) * htrig + hrec

lemma evalCosShift_mul6CosPlus2 (u : List ℤ) (φ : ℝ) :
    evalCosShift 0 (mul6CosPlus2 u) φ = (2 + 6 * Real.cos φ) * evalCosShift 0 u φ := by
  cases u with
  | nil => simp [mul6CosPlus2, addPoly, scalePoly, evalCosShift]
  | cons u0 rest =>
    simp only [mul6CosPlus2, evalCosShift_addPoly, evalCosShift_scalePoly]
    have hup : evalCosShift 0 (0 :: (2 * u0) :: rest) φ =
        2 * (u0 : ℝ) * Real.cos φ + evalCosShift 2 rest φ := by
      simp [evalCosShift]
    have h2 : 2 * Real.cos φ * evalCosShift 1 rest φ =
        evalCosShift 2 rest φ + evalCosShift 0 rest φ := by
      simpa using two_cos_mul_evalCosShift 1 (le_refl 1) rest φ
    rw [hup]
    simp only [evalCosShift, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, zero_add]
    push_cast
    linear_combination -3 * h2

lemma fejerGo_pos : ∀ (d : ℕ), 1 ≤ d → ∀ (p cur : List ℤ),
    fejerGo d p cur = fejerGo 1 p cur
  | _, _, _, [] => rfl
  | d, hd, p, q :: qs => by
    simp only [fejerGo, ite_eq_right (by omega : d ≠ 0), ite_eq_right (by omega : (1 : ℕ) ≠ 0)]
    congr 1
    rw [fejerGo_pos (d + 1) (by omega) p qs, fejerGo_pos (1 + 1) (by omega) p qs]

lemma fejerGo_one_cons : ∀ (p0 : ℤ) (ps cur : List ℤ),
    fejerGo 1 (p0 :: ps) cur = addPoly (scalePoly (2 * p0) cur) (fejerGo 1 ps (cur.drop 1))
  | _, _, [] => by simp [fejerGo, scalePoly, addPoly]
  | p0, ps, q :: qs => by
    simp only [fejerGo, ite_eq_right (by omega : (1 : ℕ) ≠ 0), dotOverlap, scalePoly, List.map_cons,
      List.drop_succ_cons, List.drop_zero]
    rw [fejerGo_pos 2 (by omega), fejerGo_one_cons p0 ps qs]
    cases qs with
    | nil =>
      have hdot : dotOverlap ps [] = 0 := by cases ps <;> rfl
      simp [fejerGo, addPoly, scalePoly, hdot]
      ring
    | cons q' qs' =>
      simp only [fejerGo, ite_eq_right (by omega : (1 : ℕ) ≠ 0), addPoly, List.drop_succ_cons,
        List.drop_zero, List.cons.injEq]
      refine ⟨by ring, ?_⟩
      change addPoly (scalePoly (2 * p0) (q' :: qs')) (fejerGo 1 ps qs') =
        addPoly (scalePoly (2 * p0) (q' :: qs')) (fejerGo (1 + 1) ps qs')
      rw [fejerGo_pos (1 + 1) (by omega)]

lemma fejerAll_cons (p0 : ℤ) (ps : List ℤ) :
    fejerAll (p0 :: ps) = addPoly (p0 * p0 :: scalePoly (2 * p0) ps) (fejerAll ps) := by
  cases ps with
  | nil => simp [fejerAll, fejerGo, dotOverlap, scalePoly, addPoly]
  | cons q qs =>
    change dotOverlap (p0 :: q :: qs) (p0 :: q :: qs) :: fejerGo 1 (p0 :: q :: qs) (q :: qs) =
      addPoly (p0 * p0 :: scalePoly (2 * p0) (q :: qs))
        (dotOverlap (q :: qs) (q :: qs) :: fejerGo 1 (q :: qs) qs)
    simp only [dotOverlap, addPoly, List.cons.injEq]
    exact ⟨trivial, fejerGo_one_cons p0 (q :: qs) (q :: qs)⟩

lemma evalCosShift_succ : ∀ (m : ℕ) (cs : List ℤ) (φ : ℝ),
    evalCosShift (m + 1) cs φ = Real.cos φ * evalCosShift m cs φ - Real.sin φ * evalSinShift m cs φ
  | _, [], _ => by simp [evalCosShift, evalSinShift]
  | m, c :: cs, φ => by
    simp only [evalCosShift, evalSinShift]
    have hrec := evalCosShift_succ (m + 1) cs φ
    have htrig : Real.cos (((m + 1 : ℕ) : ℝ) * φ) =
        Real.cos φ * Real.cos ((m : ℝ) * φ) - Real.sin φ * Real.sin ((m : ℝ) * φ) := by
      have hm : ((m + 1 : ℕ) : ℝ) * φ = (m : ℝ) * φ + φ := by push_cast; ring
      rw [hm, Real.cos_add]; ring
    linear_combination (c : ℝ) * htrig + hrec

lemma evalSinShift_succ : ∀ (m : ℕ) (cs : List ℤ) (φ : ℝ),
    evalSinShift (m + 1) cs φ = Real.sin φ * evalCosShift m cs φ + Real.cos φ * evalSinShift m cs φ
  | _, [], _ => by simp [evalCosShift, evalSinShift]
  | m, c :: cs, φ => by
    simp only [evalCosShift, evalSinShift]
    have hrec := evalSinShift_succ (m + 1) cs φ
    have htrig : Real.sin (((m + 1 : ℕ) : ℝ) * φ) =
        Real.sin φ * Real.cos ((m : ℝ) * φ) + Real.cos φ * Real.sin ((m : ℝ) * φ) := by
      have hm : ((m + 1 : ℕ) : ℝ) * φ = (m : ℝ) * φ + φ := by push_cast; ring
      rw [hm, Real.sin_add]; ring
    linear_combination (c : ℝ) * htrig + hrec

lemma evalCosShift_sq_add_sin_sq (ps : List ℤ) (φ : ℝ) :
    evalCosShift 1 ps φ ^ 2 + evalSinShift 1 ps φ ^ 2 =
      evalCosShift 0 ps φ ^ 2 + evalSinShift 0 ps φ ^ 2 := by
  rw [evalCosShift_succ 0 ps φ, evalSinShift_succ 0 ps φ]
  have h1 := Real.cos_sq_add_sin_sq φ
  linear_combination (evalCosShift 0 ps φ ^ 2 + evalSinShift 0 ps φ ^ 2) * h1

lemma evalCosShift_fejerAll : ∀ (p : List ℤ) (φ : ℝ),
    evalCosShift 0 (fejerAll p) φ = evalCosShift 0 p φ ^ 2 + evalSinShift 0 p φ ^ 2
  | [], _ => by simp [fejerAll, fejerGo, evalCosShift, evalSinShift]
  | p0 :: ps, φ => by
    rw [fejerAll_cons, evalCosShift_addPoly, evalCosShift_fejerAll ps φ]
    simp only [evalCosShift, evalSinShift, Int.cast_mul, Nat.cast_zero, zero_mul,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add]
    rw [evalCosShift_scalePoly]
    have hsq := evalCosShift_sq_add_sin_sq ps φ
    push_cast
    linarith

noncomputable def evalCosModes : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | j, a :: as, θ => (a : ℝ) * Real.cos ((j : ℝ) * θ) + evalCosModes (j + 1) as θ

lemma evalCosShift_gScaledGo (θ φ : ℝ) (hcos : Real.cos θ = (1 + 3 * Real.cos φ) / 4) :
    ∀ (rest : List ℤ) (j : ℕ), 1 ≤ j → ∀ (uPrev uCurr acc : List ℤ),
      evalCosShift 0 uPrev φ = (4 : ℝ) ^ (j - 1) * Real.cos (((j - 1 : ℕ) : ℝ) * θ) →
      evalCosShift 0 uCurr φ = (4 : ℝ) ^ j * Real.cos ((j : ℝ) * θ) →
      evalCosShift 0 (gScaledGo uPrev uCurr acc rest) φ =
        (4 : ℝ) ^ rest.length * evalCosShift 0 acc φ +
          (4 : ℝ) ^ (j + rest.length - 1) * evalCosModes j rest θ
  | [], j, _, _, _, _, _, _ => by simp [gScaledGo, evalCosModes]
  | aj :: rest, j, hj, uPrev, uCurr, acc, hu0, hu1 => by
    simp only [gScaledGo, List.length_cons]
    have huNext : evalCosShift 0 (addPoly (mul6CosPlus2 uCurr) (scalePoly (-16) uPrev)) φ =
        (4 : ℝ) ^ (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * θ) := by
      rw [evalCosShift_addPoly, evalCosShift_mul6CosPlus2, evalCosShift_scalePoly, hu0, hu1]
      have hcos_eq : 2 + 6 * Real.cos φ = 8 * Real.cos θ := by linarith
      have htrig : 2 * Real.cos θ * Real.cos ((j : ℝ) * θ) - Real.cos (((j - 1 : ℕ) : ℝ) * θ) =
          Real.cos (((j + 1 : ℕ) : ℝ) * θ) := by
        have hp1 : ((j + 1 : ℕ) : ℝ) * θ = (j : ℝ) * θ + θ := by push_cast; ring
        have hm1 : ((j - 1 : ℕ) : ℝ) * θ = (j : ℝ) * θ - θ := by
          have hj_eq : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : j = j - 1 + 1)
          rw [hj_eq]; ring
        rw [hp1, hm1, Real.cos_add, Real.cos_sub]; ring
      have hj_pow : (4 : ℝ) ^ j = 4 * (4 : ℝ) ^ (j - 1) := by
        conv_lhs => rw [show j = j - 1 + 1 by omega, pow_succ']
      rw [hcos_eq, ← htrig]
      push_cast
      rw [pow_succ', hj_pow]
      ring
    have hrec := evalCosShift_gScaledGo θ φ hcos rest (j + 1) (by omega) uCurr
      (addPoly (mul6CosPlus2 uCurr) (scalePoly (-16) uPrev))
      (addPoly (scalePoly 4 acc) (scalePoly aj uCurr))
      (by simpa using hu1) huNext
    rw [hrec, evalCosShift_addPoly, evalCosShift_scalePoly, evalCosShift_scalePoly, hu1]
    simp only [evalCosModes]
    push_cast
    have hpow1 : (4 : ℝ) ^ (j + rest.length) = (4 : ℝ) ^ rest.length * (4 : ℝ) ^ j := by
      rw [← pow_add, add_comm]
    have hpow2 : j + 1 + rest.length - 1 = j + rest.length := by omega
    have hpow3 : j + (rest.length + 1) - 1 = j + rest.length := by omega
    rw [hpow2, hpow3, hpow1, pow_succ']
    ring

lemma evalCosModes_eq_sum : ∀ (j : ℕ) (xs : List ℤ) (θ : ℝ),
    evalCosModes j xs θ = ∑ k ∈ Finset.range xs.length,
      ((xs.getD k 0 : ℤ) : ℝ) * Real.cos (((j + k : ℕ) : ℝ) * θ)
  | _, [], _ => by simp [evalCosModes]
  | j, x :: xs, θ => by
    simp only [evalCosModes, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [evalCosModes_eq_sum (j + 1) xs θ]
    have hshift : (∑ k ∈ Finset.range xs.length, ((xs.getD k 0 : ℤ) : ℝ) *
        Real.cos (((j + 1 + k : ℕ) : ℝ) * θ)) =
        ∑ k ∈ Finset.range xs.length, ((xs.getD k 0 : ℤ) : ℝ) *
          Real.cos (((j + (k + 1) : ℕ) : ℝ) * θ) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [show j + 1 + k = j + (k + 1) by omega]
    rw [hshift]
    ring

noncomputable def a5 (j : ℕ) : ℝ := ((A_list.getD (j - 1) 0 : ℤ) : ℝ) / (D_a : ℝ)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
lemma G_lower_bound : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4),
    (999675 / 1000000 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 N_modes, a5 j * Real.cos (modeFreq j * x) := by
  intro x hx
  let θ : ℝ := 8 * Real.pi * x / 3
  have hθ0 : 0 ≤ θ := by dsimp [θ]; nlinarith [hx.1, Real.pi_pos]
  have hθpi : θ ≤ 2 * Real.pi / 3 := by dsimp [θ]; nlinarith [hx.2, Real.pi_pos]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hcos_lo : -1 / 2 ≤ Real.cos θ := by
    rw [← hcos23]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθpi
  have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  let y : ℝ := (4 * Real.cos θ - 1) / 3
  have hy_lo : -1 ≤ y := by dsimp [y]; linarith
  have hy_hi : y ≤ 1 := by dsimp [y]; linarith
  let φ : ℝ := Real.arccos y
  have hφ : Real.cos φ = y := Real.cos_arccos hy_lo hy_hi
  have hcos : Real.cos θ = (1 + 3 * Real.cos φ) / 4 := by dsimp [y] at hφ; linarith
  have hg := evalCosShift_gScaledGo θ φ hcos A_list 1 (le_refl 1) [1] [1, 3] []
    (by simp [evalCosShift]) (by simp [evalCosShift]; linarith)
  have hlenA : A_list.length = N_modes := by decide
  have hg_val : evalCosShift 0 gScaledPoly φ =
      (4 : ℝ) ^ N_modes * (D_a : ℝ) * ∑ j ∈ Finset.Icc 1 N_modes, a5 j * Real.cos (modeFreq j * x) := by
    change evalCosShift 0 (gScaledGo [1] [1, 3] [] A_list) φ = _
    rw [hg, hlenA, evalCosShift, mul_zero, zero_add, evalCosModes_eq_sum, hlenA]
    have hsum_eq : (∑ k ∈ Finset.range N_modes,
        ((A_list.getD k 0 : ℤ) : ℝ) * Real.cos (((1 + k : ℕ) : ℝ) * θ)) =
        (D_a : ℝ) * ∑ j ∈ Finset.Icc 1 N_modes, a5 j * Real.cos (modeFreq j * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hk; omega
      · intro k1 _ k2 _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        have hfreq : (((1 + k : ℕ) : ℝ) * θ) = modeFreq (k + 1) * x := by
          dsimp [θ, modeFreq]; push_cast; ring
        have hDa : (D_a : ℝ) ≠ 0 := by unfold D_a; norm_num
        simp only [a5, Nat.add_sub_cancel, hfreq]
        field_simp
    rw [hsum_eq, show 1 + N_modes - 1 = N_modes by omega]
    ring
  have hchk := checkFejer_ok
  unfold checkFejer at hchk
  simp only [decide_eq_true_eq] at hchk
  let pow4N : ℤ := (4 : ℤ) ^ N_modes
  let scaleG : ℤ := D_p * D_p
  let scaleF : ℤ := D_a * pow4N
  let scaleMCert : ℤ := (D_a / 10000) * pow4N * D_p * D_p
  let target := subPoly (scalePoly scaleG gScaledPoly) [9997 * scaleMCert]
  let fScaled := scalePoly scaleF (fejerAll P_list)
  let resid := subPoly target fScaled
  have hchkR : (1000000 : ℝ) * (absPolySum resid : ℝ) ≤ (25 * D_a * pow4N * D_p * D_p : ℝ) := by
    have h1 : ((1000000 * absPolySum resid : ℤ) : ℝ) ≤ ((25 * D_a * pow4N * D_p * D_p : ℤ) : ℝ) :=
      Int.cast_le.mpr hchk
    push_cast at h1
    exact h1
  have hres_le : -(absPolySum resid : ℝ) ≤ evalCosShift 0 resid φ :=
    (abs_le.mp (abs_evalCosShift_le 0 resid φ)).1
  have hres_eq : evalCosShift 0 resid φ =
      (scaleG : ℝ) * evalCosShift 0 gScaledPoly φ - (9997 * scaleMCert : ℝ) -
        (scaleF : ℝ) * evalCosShift 0 (fejerAll P_list) φ := by
    simp only [resid, target, fScaled, evalCosShift_subPoly, evalCosShift_scalePoly]
    simp only [evalCosShift, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, add_zero]
    push_cast
    ring
  have hfejer_nn : 0 ≤ evalCosShift 0 (fejerAll P_list) φ := by
    rw [evalCosShift_fejerAll]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hscaleF_nn : 0 ≤ (scaleF : ℝ) := by
    dsimp only [scaleF, pow4N]; push_cast; unfold D_a; positivity
  have hcomb : (9997 * scaleMCert : ℝ) - (absPolySum resid : ℝ) ≤
      (scaleG : ℝ) * evalCosShift 0 gScaledPoly φ := by
    have hmul_nn := mul_nonneg hscaleF_nn hfejer_nn
    linarith [hres_le, hres_eq, hmul_nn]
  rw [hg_val] at hcomb
  have hden : (0 : ℝ) < (D_p : ℝ) ^ 2 * (4 : ℝ) ^ N_modes * (D_a : ℝ) := by
    unfold D_p D_a; positivity
  have hDa_div : ((D_a / 10000 : ℤ) : ℝ) = (D_a : ℝ) / 10000 := by unfold D_a; norm_num
  have hnum_check : ((D_p : ℝ) ^ 2 * (4 : ℝ) ^ N_modes * (D_a : ℝ)) * (999675 / 1000000 : ℝ) =
      (9997 * scaleMCert : ℝ) - (25 * D_a * pow4N * D_p * D_p : ℝ) / 1000000 := by
    dsimp only [scaleMCert, pow4N]
    push_cast
    rw [hDa_div]
    ring
  have hsg : (scaleG : ℝ) * ((4 : ℝ) ^ N_modes * (D_a : ℝ) *
      ∑ j ∈ Finset.Icc 1 N_modes, a5 j * Real.cos (modeFreq j * x)) =
      ((D_p : ℝ) ^ 2 * (4 : ℝ) ^ N_modes * (D_a : ℝ)) *
        ∑ j ∈ Finset.Icc 1 N_modes, a5 j * Real.cos (modeFreq j * x) := by
    dsimp [scaleG]; push_cast; ring
  rw [hsg] at hcomb
  have hfinal : ((D_p : ℝ) ^ 2 * (4 : ℝ) ^ N_modes * (D_a : ℝ)) * (999675 / 1000000 : ℝ) ≤
      ((D_p : ℝ) ^ 2 * (4 : ℝ) ^ N_modes * (D_a : ℝ)) *
        ∑ j ∈ Finset.Icc 1 N_modes, a5 j * Real.cos (modeFreq j * x) := by
    linarith only [hcomb, hchkR, hnum_check]
  exact (mul_le_mul_iff_right₀ hden).mp hfinal

lemma tent_inner_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t, tent a t * tent b t) =
      if a ≤ b then (1 / (2 * b)) * (1 - a / (3 * b)) else (1 / (2 * a)) * (1 - b / (3 * a)) := by
  split_ifs with h
  · exact tent_inner ha h
  · have hba : b ≤ a := le_of_not_ge h
    rw [show (fun t => tent a t * tent b t) = fun t => tent b t * tent a t by ext t; ring]
    exact tent_inner hb hba

lemma integral_tentMix5_sq : ∫ t, tentMix 5 bs5 lam5 t ^ 2 = 731120377 / 200000000 := by
  have hbs0 : ∀ i < 5, 0 < bs5 i := by
    intro i hi; interval_cases i <;> norm_num [tentPairs, bs5]
  have hint : ∀ i < 5, ∀ j < 5, Integrable (fun t => tent (bs5 i) t * tent (bs5 j) t) := by
    intro i hi j hj
    have hj0 : 0 < bs5 j := hbs0 j hj
    refine (tent_integrable (hbs0 i hi)).mul_bdd
      (tent_continuous (bs5 j)).measurable.aestronglyMeasurable
      (ae_of_all _ (fun t => by
        rw [Real.norm_of_nonneg (tent_nonneg hj0 t)]
        unfold tent
        have h1 : max 0 (1 - |t| / (2 * bs5 j)) ≤ 1 := max_le zero_le_one (by
          have : 0 ≤ |t| / (2 * bs5 j) := by positivity
          linarith)
        calc (1 / (2 * bs5 j)) * max 0 (1 - |t| / (2 * bs5 j))
            ≤ (1 / (2 * bs5 j)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / (2 * bs5 j) := mul_one _))
  have hpt : (fun t => tentMix 5 bs5 lam5 t ^ 2) = fun t =>
      ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
        (lam5 i * lam5 j) * (tent (bs5 i) t * tent (bs5 j) t) := by
    ext t; rw [sq]; simp only [tentMix, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [hpt, integral_finsetSum _ (fun i hi =>
    integrable_finsetSum _ (fun j hj =>
      (hint i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).const_mul _))]
  have hsum_in : ∀ i ∈ Finset.range 5,
      (∫ t, ∑ j ∈ Finset.range 5, (lam5 i * lam5 j) * (tent (bs5 i) t * tent (bs5 j) t)) =
      ∑ j ∈ Finset.range 5, (lam5 i * lam5 j) * ∫ t, tent (bs5 i) t * tent (bs5 j) t := by
    intro i hi
    rw [integral_finsetSum _ (fun j hj =>
      (hint i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).const_mul _)]
    refine Finset.sum_congr rfl (fun j _ => integral_const_mul _ _)
  rw [Finset.sum_congr rfl hsum_in]
  have hval : ∀ i ∈ Finset.range 5, ∀ j ∈ Finset.range 5,
      ∫ t, tent (bs5 i) t * tent (bs5 j) t =
        if bs5 i ≤ bs5 j then (1 / (2 * bs5 j)) * (1 - bs5 i / (3 * bs5 j))
        else (1 / (2 * bs5 i)) * (1 - bs5 j / (3 * bs5 i)) := fun i hi j hj =>
    tent_inner_symm (hbs0 i (Finset.mem_range.mp hi)) (hbs0 j (Finset.mem_range.mp hj))
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  repeat rw [tent_inner_symm (by norm_num [tentPairs, bs5]) (by norm_num [tentPairs, bs5])]
  norm_num [tentPairs, bs5, lam5]

def S1_up_Q : ℚ :=
  ((A_list.zip E_list).map (fun p => ((p.1 : ℚ) / D_a) ^ 2 / ((p.2 : ℚ) / D_ell))).sum

def K2_Q : ℚ := 731120377 / 200000000
def mG_lo_Q : ℚ := 999675 / 1000000
def tau_Q : ℚ := 8 / 3 + (16 / 3) * (mG_lo_Q ^ 2 / S1_up_Q)

theorem cert_ineq1 : (0 : ℚ) < S1_up_Q := by decide +kernel
theorem cert_ineq2 : (13 / 10 : ℚ) + 1 < tau_Q := by decide +kernel
theorem cert_ineq3 : ((13 / 10 : ℚ) - 1) * (K2_Q - 1) < (tau_Q - ((13 / 10 : ℚ) + 1)) ^ 2 := by
  decide +kernel

lemma zip_sum_eq : ∀ (as : List ℤ) (es : List ℕ), as.length = es.length →
    ∑ k ∈ Finset.range as.length,
      (((as.getD k 0 : ℤ) : ℝ) / (D_a : ℝ)) ^ 2 / (((es.getD k 0 : ℕ) : ℝ) / (D_ell : ℝ)) =
    (((as.zip es).map (fun p => ((p.1 : ℚ) / D_a) ^ 2 / ((p.2 : ℚ) / D_ell))).sum : ℝ)
  | [], [], _ => by simp
  | a :: as, e :: es, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, List.zip_cons_cons, List.map_cons, List.sum_cons, Rat.cast_add]
    rw [zip_sum_eq as es h]
    push_cast
    ring

theorem C1a_ge_13_div_10 : (13 / 10 : ℝ) ≤ sidonConstant := by
  refine C1a_ge_of_normalized_bound (by norm_num) ?_
  intro h hh_meas hh0 hh_supp hh_l2 hh_int hh_one M_sup hM_bdd
  have hbs0 : ∀ i < 5, 0 < bs5 i := fun i hi => by interval_cases i <;> norm_num [tentPairs, bs5]
  have hbs8 : ∀ i < 5, bs5 i ≤ 1 / 8 := fun i hi => by interval_cases i <;> norm_num [tentPairs, bs5]
  have hlam0 : ∀ i < 5, 0 ≤ lam5 i := fun i hi => by interval_cases i <;> norm_num [tentPairs, lam5]
  have hlam1 : ∑ i ∈ Finset.range 5, lam5 i = 1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [tentPairs, lam5]
  have hS1_eq : (∑ j ∈ Finset.Icc 1 N_modes, a5 j ^ 2 / ell5 j) = (S1_up_Q : ℝ) := by
    have hlenA : A_list.length = N_modes := by decide
    have hlenE : E_list.length = N_modes := by decide
    have hbij : (∑ j ∈ Finset.Icc 1 N_modes, a5 j ^ 2 / ell5 j) =
        ∑ k ∈ Finset.range A_list.length,
          (((A_list.getD k 0 : ℤ) : ℝ) / (D_a : ℝ)) ^ 2 /
            (((E_list.getD k 0 : ℕ) : ℝ) / (D_ell : ℝ)) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j _; simp [a5, ell5]
    rw [hbij, zip_sum_eq A_list E_list (hlenA.trans hlenE.symm)]
    rfl
  have hS1_pos : (0 : ℝ) < (S1_up_Q : ℝ) := by exact_mod_cast cert_ineq1
  have hlt : (13 / 10 : ℝ) + 1 < 8 / 3 + (16 / 3) * ((999675 / 1000000 : ℝ) ^ 2 / (S1_up_Q : ℝ)) := by
    have := Rat.cast_lt (K := ℝ).mpr cert_ineq2
    push_cast [tau_Q, mG_lo_Q] at this
    exact this
  have hsq : ((13 / 10 : ℝ) - 1) * ((∫ t, tentMix 5 bs5 lam5 t ^ 2) - 1) <
      ((8 / 3 + (16 / 3) * ((999675 / 1000000 : ℝ) ^ 2 / (S1_up_Q : ℝ))) - ((13 / 10 : ℝ) + 1)) ^ 2 := by
    rw [integral_tentMix5_sq]
    have := Rat.cast_lt (K := ℝ).mpr cert_ineq3
    push_cast [K2_Q, tau_Q, mG_lo_Q] at this
    exact this
  exact master_inequality hh_meas hh0 hh_supp hh_l2 hh_int hh_one hbs0 hbs8 hlam0 hlam1
    (fun j hj => (ell5_ok j hj).1) (fun j hj => (ell5_ok j hj).2)
    (by norm_num) G_lower_bound hS1_eq.le hS1_pos hM_bdd hlt hsq

end C1aLower

theorem Conjectures.OptimizationConstants.SidonAutoconvolutionLower : (by
  classical
  exact
    let admissible := fun C : ℝ => ∀ f : ℝ → ℝ,
      0 ≤ f → MeasureTheory.MemLp f 2 →
      C * (∫ x in (-1/4:ℝ)..(1/4:ℝ), f x)^2 ≤
        sSup ((fun t : ℝ => ∫ x : ℝ, f (t-x)*f x) '' Set.Icc (-1/2:ℝ) (1/2))
    let A := sSup {C : ℝ | admissible C}
    ∃ b : ℝ, b ∈ Set.Ioc 1.292 A) := by
  exact ⟨13 / 10, by norm_num, C1aLower.C1a_ge_13_div_10⟩

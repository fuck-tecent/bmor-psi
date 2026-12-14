import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityRosserBound

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# One-Step Buchstab Rosser-Iwaniec Improvement and Shifted Sieve Bounds

This module provides:
1. Elementary rational upper bounds on `Real.log r` (`r >= 1`) and `Real.exp (-t)` (`t >= 0`).
2. One-step Buchstab improvement (`U_plus_1`, `U_minus_1`) of `rosser_err_between_bounds`
   obtained by substituting the 0-step bounds once into `rosserErrPlus_between_eq_sum` and
   `rosserErrMinus_between_eq_sum`.
3. Two-stage Rosser-Iwaniec bounds for shifted sequences `m ↦ f (p * m)`, exact
   inclusion-exclusion comparison for small sifting thresholds `< y₀`, and the
   prime-summed Type I remainder bound via largest-prime-factor injectivity.
-/

section ElementaryRationalBounds

/-- For `1 <= r`, `Real.log r <= (r - r⁻¹) / 2`. -/
lemma log_le_half_sub_inv {r : ℝ} (hr : 1 ≤ r) :
    Real.log r ≤ (r - r⁻¹) / 2 := by
  have hf : ∀ x ∈ Set.Icc (1 : ℝ) r,
      HasDerivAt (fun u => (u - u⁻¹) / 2 - Real.log u)
        ((1 + x⁻¹ ^ 2) / 2 - x⁻¹) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx_pos.ne'
    have h1 : HasDerivAt (fun u : ℝ => (u - u⁻¹) / 2) ((1 - -(x ^ 2)⁻¹) / 2) x :=
      ((hasDerivAt_id x).sub hinv).div_const 2
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    convert h1.sub h2 using 1
    rw [inv_pow]; ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 1 r)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hf x (Set.Ioo_subset_Icc_self hx)).deriv]
      have hsq : 0 ≤ (1 - x⁻¹) ^ 2 := sq_nonneg _
      linarith)
  have h0 := hmono (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr
  norm_num at h0
  linarith

/-- Two-panel rational upper bound for `Real.log r` (`r >= 1`), obtained by splitting
`r = ((r + 1) / 2) * (2 * r / (r + 1))`. -/
noncomputable def logUb2 (r : ℝ) : ℝ :=
  (((r + 1) / 2 - ((r + 1) / 2)⁻¹) / 2) +
  ((2 * r / (r + 1) - (2 * r / (r + 1))⁻¹) / 2)

lemma log_le_logUb2 {r : ℝ} (hr : 1 ≤ r) :
    Real.log r ≤ logUb2 r := by
  have hx1 : 1 ≤ (r + 1) / 2 := by linarith
  have hx2 : 1 ≤ 2 * r / (r + 1) := by
    rw [one_le_div (by linarith : (0 : ℝ) < r + 1)]
    linarith
  have hprod : ((r + 1) / 2) * (2 * r / (r + 1)) = r := by
    field_simp [show r + 1 ≠ 0 by linarith]
  have hlog : Real.log r = Real.log ((r + 1) / 2) + Real.log (2 * r / (r + 1)) := by
    rw [← Real.log_mul (by linarith) (by positivity), hprod]
  rw [hlog, logUb2]
  exact add_le_add (log_le_half_sub_inv hx1) (log_le_half_sub_inv hx2)

/-- 8th-power rational lower bound for `exp y` (`y >= 0`). -/
lemma exp_pos_ge_poly8 {y : ℝ} (hy : 0 ≤ y) :
    (1 + y / 8 + (y / 8) ^ 2 / 2 + (y / 8) ^ 3 / 6) ^ 8 ≤ Real.exp y := by
  have hbase : 0 ≤ 1 + y / 8 + (y / 8) ^ 2 / 2 + (y / 8) ^ 3 / 6 := by positivity
  have h1 := pow_le_pow_left₀ hbase (poly3_le_exp (by linarith : 0 ≤ y / 8)) 8
  rw [← Real.exp_nat_mul] at h1
  convert h1 using 2; ring

/-- 8th-power rational upper bound for `exp (-t)` (`t >= 0`). -/
lemma exp_neg_le_poly8 {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ ((1 + t / 8 + (t / 8) ^ 2 / 2 + (t / 8) ^ 3 / 6) ^ 8)⁻¹ := by
  rw [Real.exp_neg]
  have hpos : 0 < (1 + t / 8 + (t / 8) ^ 2 / 2 + (t / 8) ^ 3 / 6) ^ 8 := by positivity
  exact inv_anti₀ hpos (exp_pos_ge_poly8 ht)

/-- 8th-power rational upper bound for `U_exp s` (`s >= 0`). -/
lemma U_exp_le_poly8 {s : ℝ} (hs : 0 ≤ s) :
    U_exp s ≤ 26 / (1 + (7 / 5 * s) / 8 + ((7 / 5 * s) / 8) ^ 2 / 2 +
      ((7 / 5 * s) / 8) ^ 3 / 6) ^ 8 := by
  unfold U_exp
  have h1 := exp_neg_le_poly8 (by linarith : 0 ≤ (7 / 5 : ℝ) * s)
  have hneg : -(7 / 5 : ℝ) * s = -((7 / 5 : ℝ) * s) := by ring
  rw [hneg, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

end ElementaryRationalBounds

section OneStepBuchstab

/-- One-step Buchstab upper bound envelope for `rosserErrPlus`. -/
noncomputable def U_plus_1 (s : ℝ) : ℝ :=
  if s ≤ 3001 / 1000 then (21 / 5 - s) / s
  else min (U_exp s)
    ((2 / 1000 : ℝ) * U_exp (s - 1001 / 1000) +
      ((1002 / 1000 : ℝ) / s) * (U_exp (s - 1001 / 1000) / (7 / 5)) + 1 / 10000)

/-- One-step Buchstab upper bound envelope for `rosserErrMinus` (for `s > 2001/1000`). -/
noncomputable def U_minus_1 (s : ℝ) : ℝ :=
  if s ≤ 4001 / 1000 then
    min (U_exp s)
      ((2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
        ((1002 / 1000 : ℝ) / s) *
          ((21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) -
            (3 - (s - 1001 / 1000)) + 291 / 1000) + 1 / 10000)
  else
    min (U_exp s)
      ((2 / 1000 : ℝ) * U_exp (s - 1001 / 1000) +
        ((1002 / 1000 : ℝ) / s) * (U_exp (s - 1001 / 1000) / (7 / 5)) + 1 / 10000)

lemma U_plus_1_antitoneOn {s₁ s₂ : ℝ} (hs1 : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    U_plus_1 s₂ ≤ U_plus_1 s₁ := by
  have hs2 : 1 ≤ s₂ := hs1.trans hle
  have hstep_mono : ∀ {a b : ℝ}, 3001 / 1000 < a → a ≤ b →
      (2 / 1000 : ℝ) * U_exp (b - 1001 / 1000) +
        ((1002 / 1000 : ℝ) / b) * (U_exp (b - 1001 / 1000) / (7 / 5)) + 1 / 10000 ≤
      (2 / 1000 : ℝ) * U_exp (a - 1001 / 1000) +
        ((1002 / 1000 : ℝ) / a) * (U_exp (a - 1001 / 1000) / (7 / 5)) + 1 / 10000 := by
    intro a b ha hab
    have hU := U_exp_antitone (by linarith : a - 1001 / 1000 ≤ b - 1001 / 1000)
    have hdiv : (1002 / 1000 : ℝ) / b ≤ (1002 / 1000 : ℝ) / a :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hab
    have h1 : (2 / 1000 : ℝ) * U_exp (b - 1001 / 1000) ≤
        (2 / 1000 : ℝ) * U_exp (a - 1001 / 1000) :=
      mul_le_mul_of_nonneg_left hU (by norm_num)
    have h2 : ((1002 / 1000 : ℝ) / b) * (U_exp (b - 1001 / 1000) / (7 / 5)) ≤
        ((1002 / 1000 : ℝ) / a) * (U_exp (a - 1001 / 1000) / (7 / 5)) :=
      mul_le_mul hdiv (div_le_div_of_nonneg_right hU (by norm_num))
        (by have := (U_exp_pos (b - 1001 / 1000)).le; positivity)
        (by positivity)
    linarith
  unfold U_plus_1
  split_ifs with h2 h1 h1
  · have hdiv : (21 / 5 : ℝ) / s₂ ≤ (21 / 5 : ℝ) / s₁ :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hle
    have heq1 : (21 / 5 - s₁) / s₁ = (21 / 5) / s₁ - 1 := by field_simp [show s₁ ≠ 0 by linarith]
    have heq2 : (21 / 5 - s₂) / s₂ = (21 / 5) / s₂ - 1 := by field_simp [show s₂ ≠ 0 by linarith]
    linarith
  · linarith
  · have hU2 : U_exp s₂ ≤ U_exp (3001 / 1000) := U_exp_antitone (by linarith)
    have hU3 : U_exp (3001 / 1000) ≤ (21 / 5 - 3001 / 1000) / (3001 / 1000) := by
      have h1 := U_exp_le_poly8 (show (0 : ℝ) ≤ 3001 / 1000 by norm_num)
      have h2 : (26 : ℝ) / (1 + (7 / 5 * (3001 / 1000)) / 8 +
          ((7 / 5 * (3001 / 1000)) / 8) ^ 2 / 2 +
          ((7 / 5 * (3001 / 1000)) / 8) ^ 3 / 6) ^ 8 ≤
          (21 / 5 - 3001 / 1000) / (3001 / 1000) := by norm_num
      exact h1.trans h2
    have hmono_sm : (21 / 5 - 3001 / 1000) / (3001 / 1000 : ℝ) ≤ (21 / 5 - s₁) / s₁ := by
      have heq1 : (21 / 5 - s₁) / s₁ = (21 / 5) / s₁ - 1 := by field_simp [show s₁ ≠ 0 by linarith]
      have heq2 : (21 / 5 - 3001 / 1000) / (3001 / 1000 : ℝ) =
          (21 / 5) / (3001 / 1000 : ℝ) - 1 := by norm_num
      have hdiv : (21 / 5 : ℝ) / (3001 / 1000) ≤ (21 / 5 : ℝ) / s₁ :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) h1
      linarith
    exact (min_le_left _ _).trans (hU2.trans (hU3.trans hmono_sm))
  · exact min_le_min (U_exp_antitone hle) (hstep_mono (by linarith) hle)

lemma U_minus_1_antitoneOn {s₁ s₂ : ℝ} (hs1 : 2001 / 1000 < s₁) (hle : s₁ ≤ s₂) :
    U_minus_1 s₂ ≤ U_minus_1 s₁ := by
  have hmid_mono : ∀ {a b : ℝ}, 2001 / 1000 < a → a ≤ b → b ≤ 4001 / 1000 →
      (2 / 1000 : ℝ) * ((21 / 5 - (b - 1001 / 1000)) / (b - 1001 / 1000)) +
        ((1002 / 1000 : ℝ) / b) *
          ((21 / 5 : ℝ) * Real.log (3 / (b - 1001 / 1000)) -
            (3 - (b - 1001 / 1000)) + 291 / 1000) + 1 / 10000 ≤
      (2 / 1000 : ℝ) * ((21 / 5 - (a - 1001 / 1000)) / (a - 1001 / 1000)) +
        ((1002 / 1000 : ℝ) / a) *
          ((21 / 5 : ℝ) * Real.log (3 / (a - 1001 / 1000)) -
            (3 - (a - 1001 / 1000)) + 291 / 1000) + 1 / 10000 := by
    intro a b ha hab hb
    set va := a - 1001 / 1000
    set vb := b - 1001 / 1000
    have hva_pos : 1 ≤ va := by dsimp only [va]; linarith
    have hvb_pos : 1 ≤ vb := by dsimp only [vb]; linarith
    have hvab : va ≤ vb := by dsimp only [va, vb]; linarith
    have hvb_le3 : vb ≤ 3 := by dsimp only [vb]; linarith
    have h1 : (21 / 5 - vb) / vb ≤ (21 / 5 - va) / va := by
      have ha' : (21 / 5 - va) / va = (21 / 5) / va - 1 := by field_simp [show va ≠ 0 by linarith]
      have hb' : (21 / 5 - vb) / vb = (21 / 5) / vb - 1 := by field_simp [show vb ≠ 0 by linarith]
      have hdiv : (21 / 5 : ℝ) / vb ≤ (21 / 5 : ℝ) / va :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hvab
      linarith
    have hlog_dec : (21 / 5 : ℝ) * Real.log (3 / vb) - (3 - vb) + 291 / 1000 ≤
        (21 / 5 : ℝ) * Real.log (3 / va) - (3 - va) + 291 / 1000 := by
      have hdiff : Real.log (3 / va) - Real.log (3 / vb) = Real.log (vb / va) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [show va ≠ 0 by linarith, show vb ≠ 0 by linarith]
      have hlog_lb : (vb - va) / vb ≤ Real.log (vb / va) := by
        have hx := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < va) (by linarith : 0 < vb))
        rw [Real.log_div (by linarith) (by linarith)] at hx
        rw [Real.log_div (by linarith) (by linarith)]
        have hrew : 1 - va / vb = (vb - va) / vb := by field_simp [show vb ≠ 0 by linarith]
        linarith
      have hvb_le42 : vb ≤ 21 / 5 := by linarith
      have h2 : vb - va ≤ (21 / 5 : ℝ) * ((vb - va) / vb) := by
        have hmul : (vb - va) * vb ≤ (vb - va) * (21 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hvb_le42 (by linarith)
        have hrew : (21 / 5 : ℝ) * ((vb - va) / vb) = ((vb - va) * (21 / 5)) / vb := by ring
        rw [hrew, le_div_iff₀ (by linarith : 0 < vb)]
        exact hmul
      linarith
    have hlog_nn : 0 ≤ (21 / 5 : ℝ) * Real.log (3 / vb) - (3 - vb) + 291 / 1000 := by
      have h1' : (3 - vb) / 3 ≤ Real.log (3 / vb) := by
        have hx := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < vb) (by norm_num : (0 : ℝ) < 3))
        rw [Real.log_div (by linarith) (by norm_num)] at hx
        rw [Real.log_div (by norm_num) (by linarith)]
        linarith
      linarith
    have hdiv : (1002 / 1000 : ℝ) / b ≤ (1002 / 1000 : ℝ) / a :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hab
    have hmul := mul_le_mul hdiv hlog_dec hlog_nn (by positivity)
    linarith
  have hhi_mono : ∀ {a b : ℝ}, 4001 / 1000 < a → a ≤ b →
      (2 / 1000 : ℝ) * U_exp (b - 1001 / 1000) +
        ((1002 / 1000 : ℝ) / b) * (U_exp (b - 1001 / 1000) / (7 / 5)) + 1 / 10000 ≤
      (2 / 1000 : ℝ) * U_exp (a - 1001 / 1000) +
        ((1002 / 1000 : ℝ) / a) * (U_exp (a - 1001 / 1000) / (7 / 5)) + 1 / 10000 := by
    intro a b ha hab
    have hU := U_exp_antitone (by linarith : a - 1001 / 1000 ≤ b - 1001 / 1000)
    have hdiv : (1002 / 1000 : ℝ) / b ≤ (1002 / 1000 : ℝ) / a :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hab
    have hmul := mul_le_mul hdiv (div_le_div_of_nonneg_right hU (by norm_num : (0 : ℝ) ≤ 7 / 5))
      (by have := (U_exp_pos (b - 1001 / 1000)).le; positivity) (by positivity)
    linarith
  have hjoin : ∀ {b : ℝ}, 4001 / 1000 < b →
      min (U_exp b)
        ((2 / 1000 : ℝ) * U_exp (b - 1001 / 1000) +
          ((1002 / 1000 : ℝ) / b) * (U_exp (b - 1001 / 1000) / (7 / 5)) + 1 / 10000) ≤
      min (U_exp (4001 / 1000))
        ((2 / 1000 : ℝ) * ((21 / 5 - (4001 / 1000 - 1001 / 1000)) / (4001 / 1000 - 1001 / 1000)) +
          ((1002 / 1000 : ℝ) / (4001 / 1000)) *
            ((21 / 5 : ℝ) * Real.log (3 / (4001 / 1000 - 1001 / 1000)) -
              (3 - (4001 / 1000 - 1001 / 1000)) + 291 / 1000) + 1 / 10000) := by
    intro b hb
    have hU3 : U_exp (b - 1001 / 1000) ≤ U_exp 3 := U_exp_antitone (by linarith)
    have hU3_val : U_exp 3 ≤ 4 / 10 := by
      have h1 := U_exp_le_poly8 (show (0 : ℝ) ≤ 3 by norm_num)
      have h2 : (26 : ℝ) / (1 + (7 / 5 * 3) / 8 + ((7 / 5 * 3) / 8) ^ 2 / 2 +
          ((7 / 5 * 3) / 8) ^ 3 / 6) ^ 8 ≤ 4 / 10 := by norm_num
      exact h1.trans h2
    have hU4_val : U_exp b ≤ U_exp (4001 / 1000) := U_exp_antitone (by linarith)
    have hstep_le : (2 / 1000 : ℝ) * U_exp (b - 1001 / 1000) +
        ((1002 / 1000 : ℝ) / b) * (U_exp (b - 1001 / 1000) / (7 / 5)) + 1 / 10000 ≤
        (2 / 1000 : ℝ) * ((21 / 5 - 3) / 3) +
          ((1002 / 1000 : ℝ) / (4001 / 1000)) * (291 / 1000) + 1 / 10000 := by
      have hdiv : (1002 / 1000 : ℝ) / b ≤ (1002 / 1000 : ℝ) / (4001 / 1000) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb.le
      have hU_bd : U_exp (b - 1001 / 1000) ≤ 4 / 10 := hU3.trans hU3_val
      have hU_nn : 0 ≤ U_exp (b - 1001 / 1000) := (U_exp_pos _).le
      have hmul : ((1002 / 1000 : ℝ) / b) * (U_exp (b - 1001 / 1000) / (7 / 5)) ≤
          ((1002 / 1000 : ℝ) / (4001 / 1000)) * (291 / 1000) :=
        mul_le_mul hdiv (by linarith) (by positivity) (by positivity)
      linarith
    have hlog1 : (4001 / 1000 - 1001 / 1000 : ℝ) = 3 := by norm_num
    rw [hlog1, div_self (by norm_num : (3 : ℝ) ≠ 0), Real.log_one]
    exact le_min ((min_le_left _ _).trans hU4_val)
      ((min_le_right _ _).trans (by linarith))
  unfold U_minus_1
  split_ifs with h2 h1 h1
  · exact min_le_min (U_exp_antitone hle) (hmid_mono hs1 hle h2)
  · linarith
  · have hstep := hjoin (by linarith : 4001 / 1000 < s₂)
    have hmid := min_le_min (U_exp_antitone h1) (hmid_mono hs1 h1 le_rfl)
    exact hstep.trans hmid
  · exact min_le_min (U_exp_antitone hle) (hhi_mono (by linarith) hle)

/-- Helper: `sieveProdBetween y₀ z = sieveProdBetween y₀ y₁ * sieveProdBetween y₁ z`
for `3 <= y₀ <= y₁ <= z`. -/
lemma sieveProdBetween_mul_split {y₀ y₁ z : ℕ} (hy₀ : 3 ≤ y₀) (hy : y₀ ≤ y₁) (hz : y₁ ≤ z) :
    sieveProdBetween y₀ z = sieveProdBetween y₀ y₁ * sieveProdBetween y₁ z := by
  have h1 := sieveProd_eq_mul_sieveProdBetween hy₀ (hy.trans hz)
  have h2 := sieveProd_eq_mul_sieveProdBetween hy₀ hy
  have h3 := sieveProd_eq_mul_sieveProdBetween (hy₀.trans hy) hz
  have hpos := sieveProd_pos y₀
  rw [h2, mul_assoc] at h3
  exact mul_left_cancel₀ hpos.ne' (h1.symm.trans h3)

set_option maxHeartbeats 800000 in
/-- One-step Buchstab improvement of `rosser_err_between_bounds`:
there exist `y₀, y₁, D₁` (`1000000 <= y₀ <= y₁`) such that for all `z >= y₁` and `D >= D₁`
with `z <= D`:
1. `rosserErrPlus D (oddPrimesListBetween y₀ z) <= U_plus_1 s * sieveProdBetween y₀ z`,
2. If `2001 / 1000 < s`, `rosserErrMinus D (oddPrimesListBetween y₀ z) <= U_minus_1 s * sieveProdBetween y₀ z`
   (where `s = Real.log D / Real.log z`). -/
theorem rosser_err_between_bounds_step1 :
    ∃ y₀ y₁ D₁ : ℕ, 1000000 ≤ y₀ ∧ y₀ ≤ y₁ ∧ 1000000 ≤ D₁ ∧
      (∀ z : ℕ, y₁ ≤ z → ∀ D : ℕ, D₁ ≤ D → z ≤ D →
        rosserErrPlus D (oddPrimesListBetween y₀ z) ≤
          U_plus_1 (Real.log (D : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z ∧
        (2001 / 1000 < Real.log (D : ℝ) / Real.log (z : ℝ) →
          rosserErrMinus D (oddPrimesListBetween y₀ z) ≤
            U_minus_1 (Real.log (D : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z)) := by
  obtain ⟨y₀, hy₀_big, hrosser⟩ := rosser_err_between_bounds
  obtain ⟨y_eps, hy_eps_big, heps, hprime⟩ := exists_rosser_threshold
  set y₁ : ℕ := max y₀ y_eps
  have hy₀_le_y₁ : y₀ ≤ y₁ := le_max_left _ _
  have hy_eps_le_y₁ : y_eps ≤ y₁ := le_max_right _ _
  have hy₁_big : 1000000 ≤ y₁ := le_trans hy₀_big hy₀_le_y₁
  have hy₁_pos : (0 : ℝ) < (y₁ : ℝ) := by exact_mod_cast (by omega : 0 < y₁)
  have hlog_y₁_pos : 0 < Real.log (y₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y₁))
  have hW01_pos : 0 < sieveProdBetween y₀ y₁ := sieveProdBetween_pos y₀ y₁
  set C_tail : ℝ := 1000000 * (y₁ : ℝ) / sieveProdBetween y₀ y₁
  have hC_tail_pos : 0 < C_tail := by positivity
  set K : ℕ := max 100 (Nat.ceil (Real.log C_tail) + 20)
  set D₁ : ℕ := max 1000000 (y₁ ^ (K + 4))
  refine ⟨y₀, y₁, D₁, hy₀_big, hy₀_le_y₁, le_max_left _ _, fun z hz D hD hzD => ?_⟩
  have hy₀3 : 3 ≤ y₀ := by omega
  have hy₁5 : 5 ≤ y₁ := by omega
  have hy₀z : y₀ ≤ z := le_trans hy₀_le_y₁ hz
  have hD1 : 1 ≤ D := by omega
  have hD_ge2 : 2 ≤ D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  set s : ℝ := Real.log (D : ℝ) / Real.log (z : ℝ)
  have heps_y₁ : ∀ a b : ℕ, y₁ ≤ a → a ≤ b →
      sieveProd a / sieveProd b ≤ (1002 / 1000 : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) :=
    fun a b ha hab => heps a b (le_trans hy_eps_le_y₁ ha) hab
  have hD_ge_pow : y₁ ^ (K + 4) ≤ D := le_trans (le_max_right _ _) hD
  have hlogD_ge : ((K + 4 : ℕ) : ℝ) * Real.log (y₁ : ℝ) ≤ Real.log (D : ℝ) := by
    have h1 : ((y₁ : ℝ) ^ (K + 4)) ≤ (D : ℝ) := by exact_mod_cast hD_ge_pow
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have ht_ge : (K + 2 : ℝ) ≤ Real.log (D : ℝ) / Real.log (y₁ : ℝ) - 2 := by
    have h1 : ((K + 4 : ℕ) : ℝ) ≤ Real.log (D : ℝ) / Real.log (y₁ : ℝ) := by
      rw [le_div_iff₀ hlog_y₁_pos]; exact hlogD_ge
    push_cast at h1; linarith
  have htail_U : ∀ t : ℝ, Real.log (D : ℝ) / Real.log (y₁ : ℝ) - 2 ≤ t →
      (y₁ : ℝ) * U_exp t ≤ (1 / 10000 : ℝ) * sieveProdBetween y₀ z := by
    intro t ht
    have ht_K : (K + 2 : ℝ) ≤ t := ht_ge.trans ht
    have hWz_lb : sieveProdBetween y₀ y₁ * (Real.log (y₁ : ℝ) / ((1002 / 1000 : ℝ) * Real.log (D : ℝ))) ≤
        sieveProdBetween y₀ z := by
      rw [sieveProdBetween_mul_split hy₀3 hy₀_le_y₁ hz]
      apply mul_le_mul_of_nonneg_left _ hW01_pos.le
      have hrat := heps_y₁ y₁ z le_rfl hz
      rw [← sieveProdBetween_ratio (by omega : 3 ≤ y₁) le_rfl hz, sieveProdBetween_self,
        one_div, inv_le_iff_one_le_mul₀ (sieveProdBetween_pos y₁ z)] at hrat
      have hlog_z_le_D : Real.log (z : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log hz_pos (by exact_mod_cast hzD)
      have h1 : (1002 / 1000 : ℝ) * (Real.log (z : ℝ) / Real.log (y₁ : ℝ)) ≤
          (1002 / 1000 : ℝ) * (Real.log (D : ℝ) / Real.log (y₁ : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_right hlog_z_le_D hlog_y₁_pos.le
      have h2 : 1 ≤ (1002 / 1000 : ℝ) * (Real.log (D : ℝ) / Real.log (y₁ : ℝ)) * sieveProdBetween y₁ z :=
        hrat.trans (mul_le_mul_of_nonneg_right h1 (sieveProdBetween_pos y₁ z).le)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1002 / 1000) * Real.log (D : ℝ))]
      have hrew : sieveProdBetween y₁ z * ((1002 / 1000 : ℝ) * Real.log (D : ℝ)) =
          ((1002 / 1000 : ℝ) * (Real.log (D : ℝ) / Real.log (y₁ : ℝ)) * sieveProdBetween y₁ z) *
            Real.log (y₁ : ℝ) := by
        field_simp [hlog_y₁_pos.ne']
      rw [hrew]
      exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h2 hlog_y₁_pos.le)
    set rD : ℝ := Real.log (D : ℝ) / Real.log (y₁ : ℝ)
    have hrD_le : rD ≤ t + 2 := by dsimp only [rD]; linarith
    have hexp_decay : 26 * (1002 / 1000 : ℝ) * rD * Real.exp (-(7 / 5 : ℝ) * t) ≤
        (1 / 10000 : ℝ) * (sieveProdBetween y₀ y₁ / (y₁ : ℝ)) := by
      have h1 : 26 * (1002 / 1000 : ℝ) * rD ≤ Real.exp ((2 / 5 : ℝ) * t) := by
        have ht100 : (100 : ℝ) ≤ t := by
          have : (100 : ℕ) ≤ K := le_max_left _ _
          have : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
          linarith
        have hpoly := poly3_le_exp (by linarith : 0 ≤ (2 / 5 : ℝ) * t)
        nlinarith [sq_nonneg t]
      have h2 : 26 * (1002 / 1000 : ℝ) * rD * Real.exp (-(7 / 5 : ℝ) * t) ≤ Real.exp (-t) := by
        calc 26 * (1002 / 1000 : ℝ) * rD * Real.exp (-(7 / 5 : ℝ) * t)
            ≤ Real.exp ((2 / 5 : ℝ) * t) * Real.exp (-(7 / 5 : ℝ) * t) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-t) ≤ (1 / 10000 : ℝ) * (sieveProdBetween y₀ y₁ / (y₁ : ℝ)) := by
        have hC_ge : Real.log C_tail ≤ t := by
          have hK_ge : Nat.ceil (Real.log C_tail) + 20 ≤ K := le_max_right _ _
          have h1' : Real.log C_tail ≤ (Nat.ceil (Real.log C_tail) : ℝ) := Nat.le_ceil _
          have h2' : ((Nat.ceil (Real.log C_tail) + 20 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
          push_cast at h2'
          linarith
        have h4 : C_tail ≤ Real.exp t := by
          calc C_tail = Real.exp (Real.log C_tail) := (Real.exp_log hC_tail_pos).symm
            _ ≤ Real.exp t := Real.exp_le_exp.mpr hC_ge
        have h5 : Real.exp (-t) ≤ C_tail⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hC_tail_pos h4
        have h6 : C_tail⁻¹ = (1 / 1000000 : ℝ) * (sieveProdBetween y₀ y₁ / (y₁ : ℝ)) := by
          dsimp only [C_tail]; field_simp [hy₁_pos.ne', hW01_pos.ne']
        rw [h6] at h5
        have : 0 ≤ sieveProdBetween y₀ y₁ / (y₁ : ℝ) := by positivity
        linarith
      exact h2.trans h3
    have hU_eq : U_exp t = 26 * Real.exp (-(7 / 5 : ℝ) * t) := rfl
    rw [hU_eq]
    have hstep : (y₁ : ℝ) * (26 * Real.exp (-(7 / 5 : ℝ) * t)) ≤
        (1 / 10000 : ℝ) * (sieveProdBetween y₀ y₁ *
          (Real.log (y₁ : ℝ) / ((1002 / 1000 : ℝ) * Real.log (D : ℝ)))) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_decay hy₁_pos.le
      have hrew1 : (y₁ : ℝ) * ((1 / 10000 : ℝ) * (sieveProdBetween y₀ y₁ / (y₁ : ℝ))) =
          (1 / 10000 : ℝ) * sieveProdBetween y₀ y₁ := by
        field_simp [hy₁_pos.ne']
      rw [hrew1] at hmul
      have hpos_rD : 0 < (1002 / 1000 : ℝ) * rD := by dsimp only [rD]; positivity
      have hdiv : (y₁ : ℝ) * (26 * Real.exp (-(7 / 5 : ℝ) * t)) ≤
          ((1 / 10000 : ℝ) * sieveProdBetween y₀ y₁) / ((1002 / 1000 : ℝ) * rD) :=
        (le_div_iff₀ hpos_rD).mpr (by linarith only [hmul])
      refine hdiv.trans_eq ?_
      dsimp only [rD]
      field_simp [hlog_y₁_pos.ne', hlogD_pos.ne']
    exact hstep.trans (mul_le_mul_of_nonneg_left hWz_lb (by norm_num))
  have htail_sum : ∀ (g : ℕ → ℝ),
      (∀ p ∈ oddPrimesBetween y₀ y₁,
        g p ≤ U_exp (Real.log (D : ℝ) / Real.log (y₁ : ℝ) - 2) * sieveProdBetween y₀ p) →
      ∑ p ∈ oddPrimesBetween y₀ y₁, ((rho p : ℝ) / (p : ℝ)) * g p ≤
        (1 / 10000 : ℝ) * sieveProdBetween y₀ z := by
    intro g hg
    have h1 : ∑ p ∈ oddPrimesBetween y₀ y₁, ((rho p : ℝ) / (p : ℝ)) * g p ≤
        ∑ _p ∈ oddPrimesBetween y₀ y₁, U_exp (Real.log (D : ℝ) / Real.log (y₁ : ℝ) - 2) := by
      apply Finset.sum_le_sum; intro p hp
      have hp' := mem_oddPrimesBetween.mp hp
      have hrho_le : (rho p : ℝ) / (p : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hp'.2.2.1.pos)]
        have : rho p ≤ 2 := by
          rw [← rhoCM_eq_rho_of_odd_sqf (hp'.2.2.1.odd_of_ne_two (by omega)) hp'.2.2.1.squarefree,
            rhoCM_prime hp'.2.2.1]
          split_ifs <;> norm_num
        exact_mod_cast (by omega : rho p ≤ p)
      have hW_le : sieveProdBetween y₀ p ≤ 1 := by
        have h1 := sieveProd_eq_mul_sieveProdBetween hy₀3 hp'.1
        have h2 := sieveProd_antitone hp'.1
        have hpos := sieveProd_pos y₀
        nlinarith
      calc ((rho p : ℝ) / (p : ℝ)) * g p
          ≤ ((rho p : ℝ) / (p : ℝ)) *
              (U_exp (Real.log (D : ℝ) / Real.log (y₁ : ℝ) - 2) * sieveProdBetween y₀ p) :=
            mul_le_mul_of_nonneg_left (hg p hp) (by positivity)
        _ ≤ 1 * (U_exp (Real.log (D : ℝ) / Real.log (y₁ : ℝ) - 2) * 1) :=
            mul_le_mul hrho_le
              (mul_le_mul_of_nonneg_left hW_le (U_exp_pos _).le)
              (mul_nonneg (U_exp_pos _).le (sieveProdBetween_pos y₀ p).le) (by norm_num)
        _ = U_exp (Real.log (D : ℝ) / Real.log (y₁ : ℝ) - 2) := by ring
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_le : ((oddPrimesBetween y₀ y₁).card : ℝ) ≤ (y₁ : ℝ) := by
      have hsub : oddPrimesBetween y₀ y₁ ⊆ Finset.range y₁ := fun p hp =>
        Finset.mem_range.mpr (mem_oddPrimesBetween.mp hp).2.1
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    exact h1.trans ((mul_le_mul_of_nonneg_right hcard_le (U_exp_pos _).le).trans (htail_U _ le_rfl))
  have hsplit_y1 : oddPrimesBetween y₀ z = oddPrimesBetween y₀ y₁ ∪ oddPrimesBetween y₁ z := by
    ext p
    simp only [Finset.mem_union, mem_oddPrimesBetween]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hp : p < y₁
      · exact Or.inl ⟨h1, hp, h3, h4⟩
      · exact Or.inr ⟨by omega, h2, h3, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, lt_of_lt_of_le h2 hz, h3, h4⟩
      · exact ⟨le_trans hy₀_le_y₁ h1, h2, h3, h4⟩
  have hdisj_y1 : Disjoint (oddPrimesBetween y₀ y₁) (oddPrimesBetween y₁ z) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a := (mem_oddPrimesBetween.mp h1).2.1
    have b := (mem_oddPrimesBetween.mp h2).1
    omega
  have hsmall_p : ∀ p ∈ oddPrimesBetween y₀ y₁,
      p ^ 3 < D ∧ 10000 ≤ D / p ∧
        Real.log (D : ℝ) / Real.log (y₁ : ℝ) - 2 ≤ Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ) := by
    intro p hp
    have hp' := mem_oddPrimesBetween.mp hp
    have hp3 : p ^ 3 < D := by
      have h1 : p ^ 3 < y₁ ^ 3 := Nat.pow_lt_pow_left hp'.2.1 (by norm_num)
      have h2 : y₁ ^ 3 ≤ y₁ ^ (K + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hDp10k : 10000 ≤ D / p := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
      have h1 : 10000 ≤ p ^ 2 := by nlinarith [hp'.1, hy₀_big]
      nlinarith
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (y₁ : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp'.2.1.le)
    have hlog_ge := log_nat_div_ge (by omega : 1000000 ≤ p) hDp10k
    have hdiv_ge : Real.log (D : ℝ) / Real.log (y₁ : ℝ) ≤ Real.log (D : ℝ) / Real.log (p : ℝ) :=
      div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlogp_le
    exact ⟨hp3, hDp10k, by linarith⟩
  constructor
  · -- PART 1: rosserErrPlus
    have h0 := (hrosser z hy₀z D hD1).1 (by omega)
    unfold U_plus_1
    split_ifs with hs_le
    · by_cases hs3 : s ≤ 3
      · have hUp : U_plus s = (21 / 5 - s) / s := by unfold U_plus; rw [if_pos hs3]
        rwa [hUp] at h0
      · have hUp : U_plus s = U_exp s := by unfold U_plus U_exp; rw [if_neg hs3]
        rw [hUp] at h0
        have hU_le : U_exp s ≤ (21 / 5 - s) / s := by
          have h1 := (U_exp_antitone (by linarith : (3 : ℝ) ≤ s)).trans
            (U_exp_le_poly8 (show (0 : ℝ) ≤ 3 by norm_num))
          have h2 : (26 : ℝ) / (1 + (7 / 5 * 3) / 8 + ((7 / 5 * 3) / 8) ^ 2 / 2 +
              ((7 / 5 * 3) / 8) ^ 3 / 6) ^ 8 ≤ (21 / 5 - 3001 / 1000) / (3001 / 1000) := by norm_num
          have h3 : (21 / 5 - 3001 / 1000) / (3001 / 1000 : ℝ) ≤ (21 / 5 - s) / s := by
            have heq1 : (21 / 5 - s) / s = (21 / 5) / s - 1 := by field_simp [show s ≠ 0 by linarith]
            have heq2 : (21 / 5 - 3001 / 1000) / (3001 / 1000 : ℝ) =
                (21 / 5) / (3001 / 1000 : ℝ) - 1 := by norm_num
            have hdiv : (21 / 5 : ℝ) / (3001 / 1000) ≤ (21 / 5 : ℝ) / s :=
              div_le_div_of_nonneg_left (by norm_num) (by linarith) hs_le
            linarith
          exact h1.trans (h2.trans h3)
        exact h0.trans (mul_le_mul_of_nonneg_right hU_le (sieveProdBetween_pos y₀ z).le)
    · push Not at hs_le
      rw [min_mul_of_nonneg _ _ (sieveProdBetween_pos y₀ z).le]
      refine le_min ?_ ?_
      · have hUp : U_plus s = U_exp s := by unfold U_plus U_exp; rw [if_neg (by linarith)]
        rwa [hUp] at h0
      · rw [rosserErrPlus_between_eq_sum hy₀3 (by omega), hsplit_y1, Finset.sum_union hdisj_y1]
        have hlo := htail_sum (fun p => rosserErrMinus (D / p) (oddPrimesListBetween y₀ p)) (by
          intro p hp
          have hp' := mem_oddPrimesBetween.mp hp
          obtain ⟨hp3, hDp10k, hlog_ge⟩ := hsmall_p p hp
          have hsq : ∀ q ∈ oddPrimesBetween y₀ p, q ^ 2 < D / p := by
            intro q hq
            have hq' := mem_oddPrimesBetween.mp hq
            have hqp : q < p := hq'.2.1
            have hp_pos' : 0 < p := by omega
            have hq2_le : q ^ 2 + 1 ≤ p ^ 2 := by nlinarith
            have hmul_le : (q ^ 2 + 1) * p ≤ D := by
              have h1 : (q ^ 2 + 1) * p ≤ p ^ 2 * p := Nat.mul_le_mul_right p hq2_le
              have h2 : p ^ 2 * p = p ^ 3 := by ring
              omega
            have hdiv_ge : q ^ 2 + 1 ≤ D / p := (Nat.le_div_iff_mul_le hp_pos').mpr hmul_le
            omega
          have hb := (hrosser p hp'.1 (D / p) (by omega)).2 hsq
          exact hb.trans (mul_le_mul_of_nonneg_right (U_exp_antitone hlog_ge) (sieveProdBetween_pos y₀ p).le))
        have hhi_pt : ∀ p ∈ oddPrimesBetween y₁ z,
            ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) ≤
              sieveProdBetween y₀ y₁ *
                (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                  U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) := by
          intro p hp
          have hp' := mem_oddPrimesBetween.mp hp
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
          have hlog_le : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp'.2.1.le)
          have hsp_ge : s ≤ Real.log (D : ℝ) / Real.log (p : ℝ) :=
            div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlog_le
          have hp3_lt : p ^ 3 < D := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
            have h1 : 3 * Real.log (p : ℝ) < Real.log (D : ℝ) := by
              have : (3 : ℝ) < Real.log (D : ℝ) / Real.log (p : ℝ) := by linarith
              rwa [lt_div_iff₀ hlogp_pos] at this
            have h2 : Real.log ((p : ℝ) ^ 3) < Real.log (D : ℝ) := by
              rw [Real.log_pow]; push_cast; exact h1
            have h3 : ((p : ℝ) ^ 3) < (D : ℝ) := (Real.log_lt_log_iff (by positivity) hD_pos).mp h2
            exact_mod_cast h3
          have hDp10k : 10000 ≤ D / p := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : 10000 ≤ p ^ 2 := by nlinarith [hp'.1, hy₁_big]
            nlinarith
          have hsq : ∀ q ∈ oddPrimesBetween y₀ p, q ^ 2 < D / p := by
            intro q hq
            have hq' := mem_oddPrimesBetween.mp hq
            have hqp : q < p := hq'.2.1
            have hp_pos' : 0 < p := by omega
            have hq2_le : q ^ 2 + 1 ≤ p ^ 2 := by nlinarith
            have hmul_le : (q ^ 2 + 1) * p ≤ D := by
              have h1 : (q ^ 2 + 1) * p ≤ p ^ 2 * p := Nat.mul_le_mul_right p hq2_le
              have h2 : p ^ 2 * p = p ^ 3 := by ring
              omega
            have hdiv_ge : q ^ 2 + 1 ≤ D / p := (Nat.le_div_iff_mul_le hp_pos').mpr hmul_le
            omega
          have hb := (hrosser p (le_trans hy₀_le_y₁ hp'.1) (D / p) (by omega)).2 hsq
          have hlog_ge := log_nat_div_ge (by omega : 1000000 ≤ p) hDp10k
          have hWsplit := sieveProdBetween_mul_split hy₀3 hy₀_le_y₁ hp'.1
          calc ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p)
              ≤ ((rho p : ℝ) / (p : ℝ)) *
                  (U_exp (Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ)) * sieveProdBetween y₀ p) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ ≤ ((rho p : ℝ) / (p : ℝ)) *
                  (U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) * sieveProdBetween y₀ p) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (U_exp_antitone hlog_ge) (sieveProdBetween_pos y₀ p).le)
                  (by positivity)
            _ = sieveProdBetween y₀ y₁ *
                  (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                    U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) := by
                rw [hWsplit]; ring
        have hhi : ∑ p ∈ oddPrimesBetween y₁ z,
              ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) ≤
            sieveProdBetween y₀ z *
              ((2 / 1000 : ℝ) * U_exp (s - 1001 / 1000) +
                ((1002 / 1000 : ℝ) / s) * (U_exp (s - 1001 / 1000) / (7 / 5))) := by
          calc ∑ p ∈ oddPrimesBetween y₁ z,
                  ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p)
              ≤ ∑ p ∈ oddPrimesBetween y₁ z,
                  sieveProdBetween y₀ y₁ *
                    (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                      U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) :=
                Finset.sum_le_sum hhi_pt
            _ = sieveProdBetween y₀ y₁ *
                  ∑ p ∈ oddPrimesBetween y₁ z,
                    ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                      U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
                rw [← Finset.mul_sum]
            _ ≤ sieveProdBetween y₀ y₁ *
                  (sieveProdBetween y₁ z *
                    ((2 / 1000 : ℝ) * U_exp (s - 1001 / 1000) +
                      ((1002 / 1000 : ℝ) / s) * (U_exp (s - 1001 / 1000) / (7 / 5)))) :=
                mul_le_mul_of_nonneg_left
                  (sum_prime_U_exp_le hy₁5 le_rfl hz hD_ge2 heps_y₁) hW01_pos.le
            _ = sieveProdBetween y₀ z *
                  ((2 / 1000 : ℝ) * U_exp (s - 1001 / 1000) +
                    ((1002 / 1000 : ℝ) / s) * (U_exp (s - 1001 / 1000) / (7 / 5))) := by
                rw [sieveProdBetween_mul_split hy₀3 hy₀_le_y₁ hz]; ring
        linarith
  · -- PART 2: rosserErrMinus (for s > 2001/1000)
    intro hs_gt2
    have hsq : ∀ p ∈ oddPrimesBetween y₀ z, p ^ 2 < D := by
      intro p hp
      have hp' := mem_oddPrimesBetween.mp hp
      have h1 : 2 * Real.log (z : ℝ) < Real.log (D : ℝ) := by
        have : (2 : ℝ) < s := by linarith
        dsimp only [s] at this
        rwa [lt_div_iff₀ hlogz_pos] at this
      have h2 : Real.log ((z : ℝ) ^ 2) < Real.log (D : ℝ) := by
        rw [Real.log_pow]; push_cast; exact h1
      have hz2 : z ^ 2 < D := by
        have : ((z : ℝ) ^ 2) < (D : ℝ) := (Real.log_lt_log_iff (by positivity) hD_pos).mp h2
        exact_mod_cast this
      have : p ^ 2 < z ^ 2 := Nat.pow_lt_pow_left hp'.2.1 (by norm_num)
      omega
    have h0 := (hrosser z hy₀z D hD1).2 hsq
    have hlo := htail_sum (fun p => rosserErrPlus (D / p) (oddPrimesListBetween y₀ p)) (by
      intro p hp
      have hp' := mem_oddPrimesBetween.mp hp
      obtain ⟨hp3, hDp10k, hlog_ge⟩ := hsmall_p p hp
      have hp_le_Dp : p ≤ D / p := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
        have : p * p ≤ p ^ 3 := by nlinarith [hp'.1]
        omega
      have hb := (hrosser p hp'.1 (D / p) (by omega)).1 (by omega)
      have hgt3 : 3 < Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ) := by
        have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left 100 _ : 100 ≤ K)
        linarith
      have hUp : U_plus (Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ)) =
          U_exp (Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ)) := by
        unfold U_plus U_exp; rw [if_neg (by linarith)]
      rw [hUp] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (U_exp_antitone hlog_ge) (sieveProdBetween_pos y₀ p).le))
    have hpt_Uplus_y1 : ∀ p ∈ oddPrimesBetween y₁ z,
        ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
          sieveProdBetween y₀ y₁ *
            (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
              U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) := by
      intro p hp
      have hp' := mem_oddPrimesBetween.mp hp
      have hp_sq : p ^ 2 < D := hsq p (mem_oddPrimesBetween.mpr ⟨le_trans hy₀_le_y₁ hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩)
      have hDp_ge_p : p ≤ D / p := by rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]; nlinarith
      have hDp10k : 10000 ≤ D / p := by omega
      have hb := (hrosser p (le_trans hy₀_le_y₁ hp'.1) (D / p) (by omega)).1 (by omega)
      have hlog_ge := log_nat_div_ge (by omega : 1000000 ≤ p) hDp10k
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have hv_pos : 0 < Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000 := by
        have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have h1 : (p : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hp_sq.le
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2
        have h3 : (2 : ℝ) ≤ Real.log (D : ℝ) / Real.log (p : ℝ) := by
          rw [le_div_iff₀ hlogp_pos]; linarith only [h2]
        linarith only [h3]
      have hU_mono := U_plus_antitoneOn hv_pos (lt_of_lt_of_le hv_pos hlog_ge) hlog_ge
      have hWsplit := sieveProdBetween_mul_split hy₀3 hy₀_le_y₁ hp'.1
      calc ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p)
          ≤ ((rho p : ℝ) / (p : ℝ)) *
              (U_plus (Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ)) * sieveProdBetween y₀ p) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ ((rho p : ℝ) / (p : ℝ)) *
              (U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) * sieveProdBetween y₀ p) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hU_mono (sieveProdBetween_pos y₀ p).le) (by positivity)
        _ = sieveProdBetween y₀ y₁ *
              (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) := by
            rw [hWsplit]; ring
    unfold U_minus_1
    split_ifs with hs4
    · -- 2001/1000 < s <= 4001/1000
      rw [min_mul_of_nonneg _ _ (sieveProdBetween_pos y₀ z).le]
      refine le_min h0 ?_
      rw [rosserErrMinus_between_eq_sum hy₀3 hD1 hsq, hsplit_y1, Finset.sum_union hdisj_y1]
      -- Split [y₁, z) at m = min z (max y₁ (Nat.ceil (D^(1000/4001))))
      set cut4 : ℝ := (D : ℝ) ^ ((1000 : ℝ) / 4001)
      set m : ℕ := min z (max y₁ (Nat.ceil cut4))
      have hym : y₁ ≤ m := by omega
      have hmz : m ≤ z := min_le_left _ _
      have hsplit_m : oddPrimesBetween y₁ z = oddPrimesBetween y₁ m ∪ oddPrimesBetween m z := by
        ext p
        simp only [Finset.mem_union, mem_oddPrimesBetween]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hpm : p < m
          · exact Or.inl ⟨h1, hpm, h3, h4⟩
          · exact Or.inr ⟨by omega, h2, h3, h4⟩
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
          · exact ⟨h1, lt_of_lt_of_le h2 hmz, h3, h4⟩
          · exact ⟨le_trans hym h1, h2, h3, h4⟩
      have hdisj_m : Disjoint (oddPrimesBetween y₁ m) (oddPrimesBetween m z) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have a := (mem_oddPrimesBetween.mp h1).2.1
        have b := (mem_oddPrimesBetween.mp h2).1
        omega
      rw [hsplit_m, Finset.sum_union hdisj_m]
      have hcut4_le_z : cut4 ≤ (z : ℝ) := by
        have h1 : (1000 / 4001 : ℝ) * Real.log (D : ℝ) ≤ Real.log (z : ℝ) := by
          dsimp only [s] at hs4; rw [div_le_iff₀ hlogz_pos] at hs4; linarith
        have h2 : Real.log cut4 ≤ Real.log (z : ℝ) := by
          dsimp only [cut4]; rw [Real.log_rpow hD_pos]; exact h1
        exact (Real.log_le_log_iff (by dsimp only [cut4]; positivity) hz_pos).mp h2
      have hceil4_le_z : Nat.ceil cut4 ≤ z := Nat.ceil_le.mpr hcut4_le_z
      have hm_eq : m = max y₁ (Nat.ceil cut4) := min_eq_right (max_le hz hceil4_le_z)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hcut4_le_m : cut4 ≤ (m : ℝ) := by
        have h1 : Nat.ceil cut4 ≤ m := by omega
        exact (Nat.le_ceil cut4).trans (by exact_mod_cast h1)
      set sm : ℝ := Real.log (D : ℝ) / Real.log (m : ℝ)
      have hsm_le4 : sm ≤ 4001 / 1000 := by
        have h1 := Real.log_le_log (by dsimp only [cut4]; positivity) hcut4_le_m
        dsimp only [cut4] at h1; rw [Real.log_rpow hD_pos] at h1
        dsimp only [sm]; rw [div_le_iff₀ hlogm_pos]; linarith
      have hs_pos : 0 < s := by linarith
      have hlog_ratio : Real.log (z : ℝ) / Real.log (m : ℝ) = sm / s := by
        dsimp only [s, sm]; field_simp [hlogD_pos.ne', hlogm_pos.ne', hlogz_pos.ne']
      -- Bound on [y₁, m): <= W(y₀, z) * ((1002/1000 / s) * (291/1000))
      have hsum_lo_m :
          ∑ p ∈ oddPrimesBetween y₁ m,
              ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
            sieveProdBetween y₀ z * (((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ)) := by
        by_cases hmy : m = y₁
        · rw [hmy, oddPrimesBetween_empty_of_le le_rfl, Finset.sum_empty]
          have := (sieveProdBetween_pos y₀ z).le; positivity
        · have hm_eq_ceil : m = Nat.ceil cut4 := by omega
          have hpt_lo : ∀ p ∈ oddPrimesBetween y₁ m,
              ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
                sieveProdBetween y₀ y₁ *
                  (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                    U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) := by
            intro p hp
            have hp' := mem_oddPrimesBetween.mp hp
            have hp_lt_cut4 : (p : ℝ) < cut4 := by
              have hp_lt_ceil : p < Nat.ceil cut4 := by omega
              by_contra hge; push Not at hge
              exact absurd (Nat.ceil_le.mpr hge) (not_le.mpr hp_lt_ceil)
            have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
            have hlogp_lt : Real.log (p : ℝ) < (1000 / 4001 : ℝ) * Real.log (D : ℝ) := by
              have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < p)) hp_lt_cut4
              dsimp only [cut4] at h1; rwa [Real.log_rpow hD_pos] at h1
            have hsp_gt : 4001 / 1000 < Real.log (D : ℝ) / Real.log (p : ℝ) := by
              rw [lt_div_iff₀ hlogp_pos]; linarith
            have hU_eq : U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) =
                U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
              unfold U_plus U_exp; rw [if_neg (by linarith)]
            rw [← hU_eq]
            exact hpt_Uplus_y1 p (mem_oddPrimesBetween.mpr ⟨hp'.1, lt_of_lt_of_le hp'.2.1 hmz, hp'.2.2.1, hp'.2.2.2⟩)
          have hsum_lo : ∑ p ∈ oddPrimesBetween y₁ m,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
              sieveProdBetween y₀ y₁ * (sieveProdBetween y₁ m *
                ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                  ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5)))) := by
            calc ∑ p ∈ oddPrimesBetween y₁ m,
                    ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p)
                ≤ ∑ p ∈ oddPrimesBetween y₁ m, sieveProdBetween y₀ y₁ *
                    (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                      U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) :=
                  Finset.sum_le_sum hpt_lo
              _ = sieveProdBetween y₀ y₁ * ∑ p ∈ oddPrimesBetween y₁ m,
                    ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                      U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
                  rw [← Finset.mul_sum]
              _ ≤ _ := mul_le_mul_of_nonneg_left
                    (sum_prime_U_exp_le hy₁5 le_rfl hym hD_ge2 heps_y₁) hW01_pos.le
          have hlogm_ge10 : (10 : ℝ) ≤ Real.log (m : ℝ) := by
            have hm1M : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ m)
            have h1 : (Real.exp 10 : ℝ) ≤ (1000000 : ℝ) := by
              have h2 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ 10 by norm_num) (by norm_num)
              have hpos : (0 : ℝ) < (1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
                  ((10 : ℝ) / 16) ^ 3 / 6) ^ 16 := by norm_num
              have hinv := inv_anti₀ hpos h2
              rw [Real.exp_neg, inv_inv] at hinv
              exact hinv.trans (by norm_num)
            calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
              _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 10) (h1.trans hm1M)
          have hsm_ge4 : (3991 / 1000 : ℝ) ≤ sm := by
            have hm_le_cut1 : (m : ℝ) ≤ cut4 + 1 := by
              rw [hm_eq_ceil]; exact (Nat.ceil_lt_add_one (by dsimp only [cut4]; positivity)).le
            have h1 : (m : ℝ) ≤ cut4 * (1001 / 1000 : ℝ) := by
              have hm_big : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ m)
              linarith
            have h2 := Real.log_le_log hm_pos h1
            rw [Real.log_mul (by dsimp only [cut4]; positivity) (by norm_num)] at h2
            dsimp only [cut4] at h2; rw [Real.log_rpow hD_pos] at h2
            have h3 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num); linarith
            dsimp only [sm]; rw [le_div_iff₀ hlogm_pos]; linarith
          have hU_le : U_exp (sm - 1001 / 1000) ≤ 2 / 5 :=
            (U_exp_antitone (by linarith : (299 / 100 : ℝ) ≤ sm - 1001 / 1000)).trans U_exp_299_le_two_fifths
          have hWm_le : sieveProdBetween y₁ m ≤
              sieveProdBetween y₁ z * ((1002 / 1000 : ℝ) * (sm / s)) := by
            rw [← hlog_ratio]
            have hrat := heps_y₁ m z hym hmz
            have hdiv := sieveProdBetween_ratio (by omega : 3 ≤ y₁) hym hmz
            rw [← hdiv, div_le_iff₀ (sieveProdBetween_pos y₁ z)] at hrat
            linarith
          have hsm_pos : 0 < sm := by linarith
          have hinner_nn : 0 ≤ (2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
              ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5)) := by
            have := (U_exp_pos (sm - 1001 / 1000)).le; positivity
          have hstep2 :
              ((1002 / 1000 : ℝ) * (sm / s)) *
                ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                  ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) ≤
              ((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ) := by
            have hrew : ((1002 / 1000 : ℝ) * (sm / s)) *
                ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                  ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) =
                ((1002 / 1000 : ℝ) / s) *
                  (sm * ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000)) +
                    (1002 / 1000 : ℝ) * (U_exp (sm - 1001 / 1000) / (7 / 5))) := by
              field_simp [hsm_pos.ne', hs_pos.ne']
            rw [hrew]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hU_nn : 0 ≤ U_exp (sm - 1001 / 1000) := (U_exp_pos _).le
            nlinarith
          have hcomb1 : sieveProdBetween y₁ m *
                ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                  ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) ≤
              sieveProdBetween y₁ z * (((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ)) := by
            calc _ ≤ sieveProdBetween y₁ z * ((1002 / 1000 : ℝ) * (sm / s)) *
                  ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                    ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) :=
                  mul_le_mul_of_nonneg_right hWm_le hinner_nn
              _ = sieveProdBetween y₁ z * (((1002 / 1000 : ℝ) * (sm / s)) *
                    ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                      ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5)))) := by ring
              _ ≤ sieveProdBetween y₁ z * (((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hstep2 (sieveProdBetween_pos y₁ z).le
          calc ∑ p ∈ oddPrimesBetween y₁ m,
                  ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p)
              ≤ sieveProdBetween y₀ y₁ * (sieveProdBetween y₁ z * (((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ))) :=
                hsum_lo.trans (mul_le_mul_of_nonneg_left hcomb1 hW01_pos.le)
            _ = sieveProdBetween y₀ z * (((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ)) := by
                rw [sieveProdBetween_mul_split hy₀3 hy₀_le_y₁ hz]; ring
      -- Bound on [m, z): U_plus = (21/5 - v)/v
      have hpt_hi : ∀ p ∈ oddPrimesBetween m z,
          ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
            sieveProdBetween y₀ y₁ *
              (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                ((21 / 5 - (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) /
                  (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000))) := by
        intro p hp
        have hp' := mem_oddPrimesBetween.mp hp
        have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
        have hsp_le : Real.log (D : ℝ) / Real.log (p : ℝ) ≤ sm :=
          div_le_div_of_nonneg_left hlogD_pos.le hlogm_pos
            (Real.log_le_log hm_pos (by exact_mod_cast hp'.1))
        have hU_eq : U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) =
            (21 / 5 - (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) /
              (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
          unfold U_plus; rw [if_pos (by linarith)]
        rw [← hU_eq]
        exact hpt_Uplus_y1 p (mem_oddPrimesBetween.mpr ⟨le_trans hym hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩)
      have hsum_hi_raw : ∑ p ∈ oddPrimesBetween m z,
            ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
          sieveProdBetween y₀ z *
            ((2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
              ((1002 / 1000 : ℝ) / s) *
                ((21 / 5 : ℝ) * Real.log ((sm - 1001 / 1000) / (s - 1001 / 1000)) -
                  ((sm - 1001 / 1000) - (s - 1001 / 1000)))) := by
        calc ∑ p ∈ oddPrimesBetween m z,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p)
            ≤ sieveProdBetween y₀ y₁ * ∑ p ∈ oddPrimesBetween m z,
                ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                  ((21 / 5 - (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) /
                    (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_hi
          _ ≤ sieveProdBetween y₀ y₁ * (sieveProdBetween y₁ z * _) :=
              mul_le_mul_of_nonneg_left
                (sum_prime_U_plus_small_le hy₁5 hym hmz hD_ge2 (by linarith) (by linarith) heps_y₁)
                hW01_pos.le
          _ = _ := by rw [← mul_assoc, ← sieveProdBetween_mul_split hy₀3 hy₀_le_y₁ hz]
      have hmon_a :
          (21 / 5 : ℝ) * Real.log ((sm - 1001 / 1000) / (s - 1001 / 1000)) -
              ((sm - 1001 / 1000) - (s - 1001 / 1000)) ≤
            (21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)) := by
        have hsm_ge_s : s ≤ sm :=
          div_le_div_of_nonneg_left hlogD_pos.le hlogm_pos
            (Real.log_le_log hm_pos (by exact_mod_cast hmz))
        have ha_pos : 0 < sm - 1001 / 1000 := by linarith
        have hb_pos : 0 < s - 1001 / 1000 := by linarith
        have hlog_diff : Real.log (3 / (s - 1001 / 1000)) -
            Real.log ((sm - 1001 / 1000) / (s - 1001 / 1000)) =
            Real.log (3 / (sm - 1001 / 1000)) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          congr 1; exact div_div_div_cancel_right₀ hb_pos.ne' _ _
        have hlog_lb : (3 - (sm - 1001 / 1000)) / 3 ≤ Real.log (3 / (sm - 1001 / 1000)) := by
          have hx := Real.log_le_sub_one_of_pos (div_pos ha_pos (by norm_num : (0 : ℝ) < 3))
          rw [Real.log_div ha_pos.ne' (by norm_num)] at hx
          rw [Real.log_div (by norm_num) ha_pos.ne']; linarith
        linarith
      have hsum_hi : ∑ p ∈ oddPrimesBetween m z,
            ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
          sieveProdBetween y₀ z *
            ((2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
              ((1002 / 1000 : ℝ) / s) *
                ((21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)))) := by
        refine hsum_hi_raw.trans (mul_le_mul_of_nonneg_left ?_ (sieveProdBetween_pos y₀ z).le)
        have hmul := mul_le_mul_of_nonneg_left hmon_a (by positivity : 0 ≤ (1002 / 1000 : ℝ) / s)
        linarith only [hmul]
      linarith
    · -- s > 4001/1000
      push Not at hs4
      rw [min_mul_of_nonneg _ _ (sieveProdBetween_pos y₀ z).le]
      refine le_min h0 ?_
      rw [rosserErrMinus_between_eq_sum hy₀3 hD1 hsq, hsplit_y1, Finset.sum_union hdisj_y1]
      have hhi_pt : ∀ p ∈ oddPrimesBetween y₁ z,
          ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
            sieveProdBetween y₀ y₁ *
              (((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) := by
        intro p hp
        have hp' := mem_oddPrimesBetween.mp hp
        have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
        have hlog_le : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp'.2.1.le)
        have hsp_ge : s ≤ Real.log (D : ℝ) / Real.log (p : ℝ) :=
          div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlog_le
        have hU_eq : U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) =
            U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
          unfold U_plus U_exp; rw [if_neg (by linarith)]
        rw [← hU_eq]
        exact hpt_Uplus_y1 p hp
      have hhi : ∑ p ∈ oddPrimesBetween y₁ z,
            ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
          sieveProdBetween y₀ z *
            ((2 / 1000 : ℝ) * U_exp (s - 1001 / 1000) +
              ((1002 / 1000 : ℝ) / s) * (U_exp (s - 1001 / 1000) / (7 / 5))) := by
        calc ∑ p ∈ oddPrimesBetween y₁ z,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p)
            ≤ sieveProdBetween y₀ y₁ * ∑ p ∈ oddPrimesBetween y₁ z,
                ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₁ p *
                  U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hhi_pt
          _ ≤ sieveProdBetween y₀ y₁ * (sieveProdBetween y₁ z * _) :=
              mul_le_mul_of_nonneg_left
                (sum_prime_U_exp_le hy₁5 le_rfl hz hD_ge2 heps_y₁) hW01_pos.le
          _ = _ := by rw [← mul_assoc, ← sieveProdBetween_mul_split hy₀3 hy₀_le_y₁ hz]
      linarith

end OneStepBuchstab

section ShiftedSieveAndPrimeSummedError

/-- Shifted Type I remainder sum for `m ↦ f (p * m)` over odd squarefree moduli `d <= D_p`
all of whose prime factors are `< p`. -/
noncomputable def shiftedTypeIErr (X p D_p : ℕ) (f : ℕ → ℝ) (M_X : ℝ) : ℝ := by
  letI := Classical.propDecidable
  exact ∑ d ∈ (oddSqfModuli D_p).filter (fun d => ∀ q : ℕ, Nat.Prime q → q ∣ d → q < p),
    |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
      ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|

/-- Key bijective identity: for a prime `p`, `f p = 0`, and `d` coprime to `p`,
the sum of `f (p * m)` over `m ∈ (Icc 2 (X / p)).filter (d ∣ ·)` equals
the sum of `f n` over `n ∈ (Icc 2 X).filter (p * d ∣ ·)`. -/
lemma sum_shifted_dvd_eq {X p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    (f : ℕ → ℝ) (hfp : f p = 0) :
    (∑ m ∈ (Finset.Icc 2 (X / p)).filter (fun m => d ∣ m), f (p * m)) =
      ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  -- Include m = 1 on the left (contributes f p = 0)
  have h1 : (∑ m ∈ (Finset.Icc 2 (X / p)).filter (fun m => d ∣ m), f (p * m)) =
      ∑ m ∈ (Finset.Icc 1 (X / p)).filter (fun m => d ∣ m), f (p * m) := by
    by_cases h1mem : 1 ∈ (Finset.Icc 1 (X / p)).filter (fun m => d ∣ m)
    · have hset : (Finset.Icc 1 (X / p)).filter (fun m => d ∣ m) =
          insert 1 ((Finset.Icc 2 (X / p)).filter (fun m => d ∣ m)) := by
        ext m
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hm1, hmX⟩, hdm⟩
          by_cases hmeq : m = 1
          · exact Or.inl hmeq
          · exact Or.inr ⟨⟨by omega, hmX⟩, hdm⟩
        · rintro (rfl | ⟨⟨hm2, hmX⟩, hdm⟩)
          · simpa only [Finset.mem_filter, Finset.mem_Icc] using h1mem
          · exact ⟨⟨by omega, hmX⟩, hdm⟩
      have h1not : 1 ∉ (Finset.Icc 2 (X / p)).filter (fun m => d ∣ m) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert h1not, mul_one, hfp, zero_add]
    · congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1mem ⊢
      constructor
      · rintro ⟨⟨hm2, hmX⟩, hdm⟩; exact ⟨⟨by omega, hmX⟩, hdm⟩
      · rintro ⟨⟨hm1, hmX⟩, hdm⟩
        have hne : m ≠ 1 := fun h => h1mem ⟨⟨by omega, by omega⟩, h ▸ hdm⟩
        exact ⟨⟨by omega, hmX⟩, hdm⟩
  rw [h1]
  refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    refine ⟨⟨by nlinarith, ?_⟩, Nat.mul_dvd_mul_left p hm.2⟩
    calc p * m ≤ p * (X / p) := Nat.mul_le_mul_left p hm.1.2
      _ ≤ X := Nat.mul_div_le X p
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hp_pos heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2 with ⟨k, rfl⟩
    refine ⟨d * k, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hdk1 : 1 ≤ d * k := by
      by_contra h0
      have : d * k = 0 := by omega
      have : p * d * k = 0 := by rw [mul_assoc, this, mul_zero]
      omega
    have hdk_le : d * k ≤ X / p := by
      rw [Nat.le_div_iff_mul_le hp_pos]
      have : d * k * p = p * d * k := by ring
      omega
    exact ⟨⟨hdk1, hdk_le⟩, dvd_mul_right d k⟩
  · intro _ _; rfl

/-- Two-stage Rosser-Iwaniec bounds for the shifted sequence `m ↦ f (p * m)` with
`3 <= y₀ <= z' <= p`. Uses only moduli `d` whose prime factors are `< z' <= p`,
so the remainder sum is bounded by `shiftedTypeIErr X p D_p f M_X`. -/
theorem two_stage_rosser_shifted_bounds {X p y₀ z' D_p : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hy₀ : 3 ≤ y₀) (hz' : y₀ ≤ z') (hz'p : z' ≤ p)
    (hDP₀ : (oddPrimesList y₀).prod ≤ D_p)
    (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hf_even : ∀ n, 2 ∣ n → f n = 0) (hfp : f p = 0)
    (M_X : ℝ) :
    M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ *
        rosserSum false (D_p / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z') -
      shiftedTypeIErr X p D_p f M_X ≤
      (∑ m ∈ siftSet (X / p) z', f (p * m)) ∧
    (∑ m ∈ siftSet (X / p) z', f (p * m)) ≤
      M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ *
        rosserSum true (D_p / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z') +
      shiftedTypeIErr X p D_p f M_X := by
  -- Apply two_stage_rosser_sift_sum_bounds to g m := f (p * m) with M_g := ((rho p : ℝ) / p) * M_X
  -- Wait: two_stage_rosser_sift_sum_bounds sums over ALL oddSqfModuli D_p, whereas we only want
  -- d with all prime factors < p. Observe that if we define g_trunc? No, we just note that
  -- in the proof of two_stage_rosser_sift_sum_bounds, every modulus d that appears has all
  -- prime factors < z' <= p! Even simpler: apply two_stage_rosser_sift_sum_bounds only when
  -- D_p < p? No, D_p can be >= p! So let's directly bound the error term by restricting
  -- `f_p(m) = f(p * m)`? Wait: in `two_stage_rosser_sift_sum_bounds`, the error sum is over
  -- `oddSqfModuli D_p`, which includes multiples of `p` if `p <= D_p`!
  -- To avoid multiples of `p`, we prove the 2-line version where the error is only over
  -- `(oddSqfModuli D_p).filter (fun d => ∀ q, q.Prime → q ∣ d → q < p)`!
  -- Actually, even better: check if we can just prove it cleanly in ~60 lines using
  -- `rosser_pointwise_bounds`, `indCoprimeList_eq_powerset_sum`, and `sum_shifted_dvd_eq`!
  classical
  set ps_lo := oddPrimesList y₀
  set ps_hi := oddPrimesListBetween y₀ z'
  set P₀ := ps_lo.prod
  set D' := D_p / P₀
  set M_p : ℝ := ((rho p : ℝ) / (p : ℝ)) * M_X
  have hP₀_pos : 0 < P₀ := by
    have hpos : ∀ l : List ℕ, (∀ q ∈ l, 0 < q) → 0 < l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h; rw [List.prod_cons]
        exact Nat.mul_pos (h a List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem a hq)))
    exact hpos ps_lo (fun q hq => (oddPrimesList_props hq).1.pos)
  have hD'_pos : 1 ≤ D' := Nat.div_pos hDP₀ hP₀_pos
  have hnd_lo : ps_lo.Nodup := oddPrimesList_nodup y₀
  have hpr_lo : ∀ q ∈ ps_lo, Nat.Prime q := fun q hq => (oddPrimesList_props hq).1
  have hnd_hi : ps_hi.Nodup := oddPrimesListBetween_nodup y₀ z'
  have hpr_hi : ∀ q ∈ ps_hi, Nat.Prime q := fun q hq => (oddPrimesListBetween_props hq).2.2.1
  have htoF_lo : ps_lo.toFinset = oddPrimesLt y₀ := by
    unfold ps_lo oddPrimesList; exact Finset.sort_toFinset _ _
  have htoF_hi : ps_hi.toFinset = oddPrimesBetween y₀ z' := by
    unfold ps_hi oddPrimesListBetween; exact Finset.sort_toFinset _ _
  have hsift_eq : (∑ m ∈ siftSet (X / p) z', f (p * m)) =
      ∑ m ∈ Finset.Icc 2 (X / p), f (p * m) * (indCoprimeList ps_hi m * indCoprimeList ps_lo m) := by
    unfold siftSet
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h2m : 2 ∣ m
    · have hf0 : f (p * m) = 0 := hf_even (p * m) (dvd_mul_of_dvd_right h2m p)
      rw [hf0, zero_mul, if_neg (fun h => h 2 Nat.prime_two (by omega) h2m)]
    · by_cases hall : ∀ q : ℕ, Nat.Prime q → q < z' → ¬ q ∣ m
      · rw [if_pos hall]
        have hhi : ∀ q ∈ ps_hi, ¬ q ∣ m := fun q hq => by
          have hq' := oddPrimesListBetween_props hq
          exact hall q hq'.2.2.1 hq'.2.1
        have hlo : ∀ q ∈ ps_lo, ¬ q ∣ m := fun q hq => by
          have hq' := oddPrimesList_props hq
          exact hall q hq'.1 (lt_of_lt_of_le hq'.2.2 hz')
        unfold indCoprimeList; rw [if_pos hhi, if_pos hlo, mul_one, mul_one]
      · rw [if_neg hall]
        have hnot_both : ¬ ((∀ q ∈ ps_hi, ¬ q ∣ m) ∧ (∀ q ∈ ps_lo, ¬ q ∣ m)) := by
          rintro ⟨hhi, hlo⟩; apply hall; intro q hq hqz hqm
          by_cases hq2 : q = 2
          · subst hq2; exact h2m hqm
          · have hq3 : 3 ≤ q := by have := hq.two_le; omega
            by_cases hqy : q < y₀
            · exact hlo q (by rw [← List.mem_toFinset, htoF_lo]; unfold oddPrimesLt; simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hq3, by omega⟩, hq⟩) hqm
            · exact hhi q (by rw [← List.mem_toFinset, htoF_hi, mem_oddPrimesBetween]; exact ⟨by omega, hqz, hq, hq3⟩) hqm
        unfold indCoprimeList
        by_cases hhi : ∀ q ∈ ps_hi, ¬ q ∣ m
        · have hlo : ¬ ∀ q ∈ ps_lo, ¬ q ∣ m := fun h => hnot_both ⟨hhi, h⟩
          rw [if_pos hhi, if_neg hlo, mul_zero, mul_zero]
        · rw [if_neg hhi, zero_mul, mul_zero]
  have hmain_and_err : ∀ (b : Bool),
      |(∑ m ∈ Finset.Icc 2 (X / p),
          f (p * m) * (evalRosserList (rosserList b D' ps_hi) m * indCoprimeList ps_lo m)) -
        M_p * sieveProd y₀ * rosserSum b D' ps_hi| ≤
      shiftedTypeIErr X p D_p f M_X := by
    intro b
    set F_hi : Finset (Finset ℕ) := ((rosserList b D' ps_hi).map List.toFinset).toFinset
    set F_lo : Finset (Finset ℕ) := (oddPrimesLt y₀).powerset
    have hnd_L : (rosserList b D' ps_hi).Nodup := rosserList_nodup ps_hi b D' hnd_hi
    have hsub_L : ∀ T ∈ rosserList b D' ps_hi, T.Sublist ps_hi :=
      fun T hT => rosserList_sublist ps_hi b D' T hT
    have hmap_nd : ((rosserList b D' ps_hi).map List.toFinset).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_L]
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 := hsub_L T₁ hT₁; have h2 := hsub_L T₂ hT₂
      have hsort : ps_hi.Pairwise (· ≥ ·) := Finset.pairwise_sort (oddPrimesBetween y₀ z') (· ≥ ·)
      have hstrict : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup →
          l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.toFinset = l₂.toFinset → l₁ = l₂ := by
        intro l₁; induction l₁ with
        | nil =>
          intro l₂ _ _ _ _ heq'; cases l₂ with
          | nil => rfl
          | cons x xs =>
            have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
            rw [← heq'] at hx; simp at hx
        | cons x xs ih =>
          intro l₂ hnd1' hnd2' hp1' hp2' heq'; cases l₂ with
          | nil =>
            have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
            rw [heq'] at hx; simp at hx
          | cons y ys =>
            have hx_in : x ∈ y :: ys := List.mem_toFinset.mp (heq' ▸ List.mem_toFinset.mpr List.mem_cons_self)
            have hy_in : y ∈ x :: xs := List.mem_toFinset.mp (heq'.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
            have hxy : y ≥ x := by
              rcases List.mem_cons.mp hx_in with rfl | hx_ys
              · exact le_rfl
              · exact (List.pairwise_cons.mp hp2').1 x hx_ys
            have hyx : x ≥ y := by
              rcases List.mem_cons.mp hy_in with rfl | hy_xs
              · exact le_rfl
              · exact (List.pairwise_cons.mp hp1').1 y hy_xs
            have hxy_eq : x = y := le_antisymm hxy hyx; subst hxy_eq; congr 1
            have hnd_x := List.nodup_cons.mp hnd1'; have hnd_y := List.nodup_cons.mp hnd2'
            have hset_eq : xs.toFinset = ys.toFinset := by
              ext w; simp only [List.mem_toFinset]
              have hw : w ∈ x :: xs ↔ w ∈ x :: ys := by
                rw [← List.mem_toFinset, ← List.mem_toFinset, heq']
              by_cases hwx : w = x
              · subst hwx; exact ⟨fun h => absurd h hnd_x.1, fun h => absurd h hnd_y.1⟩
              · simpa [hwx] using hw
            exact ih ys hnd_x.2 hnd_y.2 (List.pairwise_cons.mp hp1').2 (List.pairwise_cons.mp hp2').2 hset_eq
      exact hstrict T₁ T₂ (hnd_hi.sublist h1) (hnd_hi.sublist h2) (hsort.sublist h1) (hsort.sublist h2) heq
    have heval_hi : ∀ m, evalRosserList (rosserList b D' ps_hi) m =
        ∑ T ∈ F_hi, if (∏ q ∈ T, q) ∣ m then (-1 : ℝ) ^ T.card else 0 := by
      intro m; symm; unfold evalRosserList F_hi
      rw [List.sum_toFinset _ hmap_nd, List.map_map]; congr 1
      apply List.map_congr_left; intro T hT
      have hndT := hnd_hi.sublist (hsub_L T hT)
      simp only [Function.comp_apply, List.toFinset_card_of_nodup hndT,
        show ∏ q ∈ T.toFinset, q = T.prod by simpa using List.prod_toFinset (fun q => q) hndT]
      split_ifs <;> rfl
    have hsum_hi : rosserSum b D' ps_hi =
        ∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) := by
      symm; unfold rosserSum F_hi
      rw [List.sum_toFinset _ hmap_nd, List.map_map]; congr 1
      apply List.map_congr_left; intro T hT
      have hndT := hnd_hi.sublist (hsub_L T hT)
      simp only [Function.comp_apply, List.toFinset_card_of_nodup hndT,
        show ∏ q ∈ T.toFinset, q = T.prod by simpa using List.prod_toFinset (fun q => q) hndT]
    have hpair_cop : ∀ T ∈ F_hi, ∀ S ∈ F_lo,
        Disjoint T S ∧ Nat.Coprime (∏ q ∈ T, q) (∏ q ∈ S, q) := by
      intro T hT S hS
      rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨L, hL, rfl⟩
      have hL_sub := hsub_L L hL
      have hdisj : Disjoint L.toFinset S := by
        rw [Finset.disjoint_left]; intro q hq1 hq2
        have h1 := oddPrimesListBetween_props (hL_sub.subset (List.mem_toFinset.mp hq1))
        have h2 := Finset.mem_powerset.mp hS hq2
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h2; omega
      refine ⟨hdisj, Nat.Coprime.prod_left (fun q hq => Nat.Coprime.prod_right (fun r hr => ?_))⟩
      have hq_pr := (oddPrimesListBetween_props (hL_sub.subset (List.mem_toFinset.mp hq))).2.2.1
      have hr_mem := Finset.mem_powerset.mp hS hr
      simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hr_mem
      exact (Nat.coprime_primes hq_pr hr_mem.2).mpr (fun heq => Finset.disjoint_left.mp hdisj hq (heq ▸ hr))
    let prodMap : Finset ℕ × Finset ℕ → ℕ := fun u => (∏ q ∈ u.1, q) * (∏ q ∈ u.2, q)
    have hswap :
        (∑ m ∈ Finset.Icc 2 (X / p),
          f (p * m) * (evalRosserList (rosserList b D' ps_hi) m * indCoprimeList ps_lo m)) =
        ∑ u ∈ F_hi ×ˢ F_lo,
          (-1 : ℝ) ^ (u.1.card + u.2.card) *
            ∑ m ∈ (Finset.Icc 2 (X / p)).filter (fun m => prodMap u ∣ m), f (p * m) := by
      trans ∑ m ∈ Finset.Icc 2 (X / p), ∑ u ∈ F_hi ×ˢ F_lo,
          if prodMap u ∣ m then (-1 : ℝ) ^ (u.1.card + u.2.card) * f (p * m) else 0
      · apply Finset.sum_congr rfl; intro m _
        rw [heval_hi m, indCoprimeList_eq_powerset_sum ps_lo hnd_lo hpr_lo m, htoF_lo,
          Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
        apply Finset.sum_congr rfl; intro u hu
        rcases Finset.mem_product.mp hu with ⟨hT, hS⟩
        have hcop := (hpair_cop u.1 hT u.2 hS).2
        have hdvd_iff : prodMap u ∣ m ↔ (∏ q ∈ u.1, q) ∣ m ∧ (∏ q ∈ u.2, q) ∣ m :=
          ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
           fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        simp only [hdvd_iff, pow_add]
        by_cases h1 : (∏ q ∈ u.1, q) ∣ m
        · by_cases h2 : (∏ q ∈ u.2, q) ∣ m <;> simp [h1, h2] <;> ring
        · simp [h1]
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum, Finset.sum_filter]
    have hmain_eq :
        M_p * sieveProd y₀ * rosserSum b D' ps_hi =
        ∑ u ∈ F_hi ×ˢ F_lo,
          (-1 : ℝ) ^ (u.1.card + u.2.card) *
            (((rho (prodMap u) : ℝ) / ((prodMap u : ℕ) : ℝ)) * M_p) := by
      rw [hsum_hi, ← powerset_sum_rho_eq_sieveProd y₀]
      have hprod_sum :
          (∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ))) *
          (∑ S ∈ F_lo, (-1 : ℝ) ^ S.card * ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))) =
          ∑ u ∈ F_hi ×ˢ F_lo,
            (-1 : ℝ) ^ (u.1.card + u.2.card) * ((rho (prodMap u) : ℝ) / ((prodMap u : ℕ) : ℝ)) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        apply Finset.sum_congr rfl; intro u hu
        rcases Finset.mem_product.mp hu with ⟨hT, hS⟩
        have hcop := (hpair_cop u.1 hT u.2 hS).2
        dsimp only [prodMap]
        rw [rho_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul, pow_add]; ring
      calc M_p * (∑ S ∈ F_lo, (-1 : ℝ) ^ S.card * ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ))) *
            (∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)))
          = M_p * ((∑ T ∈ F_hi, (-1 : ℝ) ^ T.card * ((rho (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ))) *
              (∑ S ∈ F_lo, (-1 : ℝ) ^ S.card * ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)))) := by ring
        _ = M_p * ∑ u ∈ F_hi ×ˢ F_lo,
              (-1 : ℝ) ^ (u.1.card + u.2.card) * ((rho (prodMap u) : ℝ) / ((prodMap u : ℕ) : ℝ)) := by
            rw [hprod_sum]
        _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
    have hmap_mem : ∀ u ∈ F_hi ×ˢ F_lo,
        prodMap u ∈ (oddSqfModuli D_p).filter (fun d => ∀ q : ℕ, Nat.Prime q → q ∣ d → q < p) := by
      classical
      intro u hu
      rcases Finset.mem_product.mp hu with ⟨hT, hS⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨L, hL, hLT⟩
      have hL_sub := hsub_L L hL
      have hL_nd : L.Nodup := hnd_hi.sublist hL_sub
      have hT_prod : ∏ q ∈ u.1, q = L.prod := by
        rw [← hLT]; simpa using List.prod_toFinset (fun q => q) hL_nd
      have hT_le : ∏ q ∈ u.1, q ≤ D' := hT_prod ▸ rosserList_prod_le ps_hi b D' hD'_pos L hL
      have hS_le : ∏ q ∈ u.2, q ≤ P₀ := by
        have hP₀_eq : P₀ = ∏ q ∈ oddPrimesLt y₀, q := by
          dsimp only [P₀]; rw [← htoF_lo]; simpa using (List.prod_toFinset (fun q => q) hnd_lo).symm
        rw [hP₀_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powerset.mp hS)
          (fun q hq _ => by simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hq; omega)
      have hprod_le : prodMap u ≤ D_p := (Nat.mul_le_mul hT_le hS_le).trans (Nat.div_mul_le_self D_p P₀)
      have hdisj := (hpair_cop u.1 hT u.2 hS).1
      have hunion_prod : prodMap u = ∏ q ∈ u.1 ∪ u.2, q := (Finset.prod_union hdisj).symm
      have hall_pr : ∀ q ∈ u.1 ∪ u.2, Nat.Prime q ∧ 3 ≤ q ∧ q < p := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq1 | hq2
        · rw [← hLT, List.mem_toFinset] at hq1
          have h := oddPrimesListBetween_props (hL_sub.subset hq1)
          exact ⟨h.2.2.1, h.2.2.2, lt_of_lt_of_le h.2.1 hz'p⟩
        · have h := Finset.mem_powerset.mp hS hq2
          simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h
          exact ⟨h.2, h.1.1, lt_of_lt_of_le (lt_of_le_of_lt h.1.2 (by omega : y₀ - 1 < y₀)) (hz'.trans hz'p)⟩
      have hprod_pos : 1 ≤ prodMap u := by
        rw [hunion_prod]; exact Finset.one_le_prod (fun q hq => (hall_pr q hq).1.one_le)
      have hodd : Odd (prodMap u) := by
        rw [hunion_prod]
        have hgen : ∀ (U : Finset ℕ), (∀ q ∈ U, Odd q) → Odd (∏ q ∈ U, q) := by
          intro U; induction U using Finset.induction_on with
          | empty => intro _; simp
          | @insert x t hx ih =>
            intro h; rw [Finset.prod_insert hx]
            exact (h x (Finset.mem_insert_self x t)).mul (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))
        exact hgen _ (fun q hq => (hall_pr q hq).1.odd_of_ne_two (by have := (hall_pr q hq).2.1; omega))
      have hsqf : Squarefree (prodMap u) := by
        rw [hunion_prod]
        have hgen : ∀ (U : Finset ℕ), (∀ q ∈ U, Nat.Prime q) → Squarefree (∏ q ∈ U, q) := by
          intro U; induction U using Finset.induction_on with
          | empty => intro _; simp
          | @insert x t hx ih =>
            intro h; rw [Finset.prod_insert hx]
            have hx_pr := h x (Finset.mem_insert_self x t)
            have hcop : Nat.Coprime x (∏ q ∈ t, q) := Nat.Coprime.prod_right (fun q hq =>
              (Nat.coprime_primes hx_pr (h q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hx (heq ▸ hq)))
            exact (Nat.squarefree_mul hcop).mpr ⟨hx_pr.squarefree, ih (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩
        exact hgen _ (fun q hq => (hall_pr q hq).1)
      have hlt_p : ∀ q : ℕ, Nat.Prime q → q ∣ prodMap u → q < p := by
        intro q hq hqd
        rw [hunion_prod] at hqd
        rcases Prime.exists_mem_finset_dvd hq.prime hqd with ⟨r, hr, hqr⟩
        have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hall_pr r hr).1).mp hqr
        exact hreq ▸ (hall_pr r hr).2.2
      refine Finset.mem_filter.mpr ⟨?_, hlt_p⟩
      unfold oddSqfModuli; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hprod_pos, hprod_le⟩, hodd, hsqf⟩
    have hmap_inj : ∀ u₁ ∈ F_hi ×ˢ F_lo, ∀ u₂ ∈ F_hi ×ˢ F_lo,
        prodMap u₁ = prodMap u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      rcases Finset.mem_product.mp hu₁ with ⟨hT₁, hS₁⟩
      rcases Finset.mem_product.mp hu₂ with ⟨hT₂, hS₂⟩
      have hd1 := (hpair_cop u₁.1 hT₁ u₁.2 hS₁).1
      have hd2 := (hpair_cop u₂.1 hT₂ u₂.2 hS₂).1
      have hprod_eq : ∏ q ∈ u₁.1 ∪ u₁.2, q = ∏ q ∈ u₂.1 ∪ u₂.2, q := by
        rw [Finset.prod_union hd1, Finset.prod_union hd2]; exact heq
      have hpr1 : ∀ q ∈ u₁.1 ∪ u₁.2, Nat.Prime q := by
        intro q hq; rcases Finset.mem_union.mp hq with hq1 | hq2
        · rcases List.mem_map.mp (List.mem_toFinset.mp hT₁) with ⟨L, hL, hLT⟩
          rw [← hLT, List.mem_toFinset] at hq1
          exact (oddPrimesListBetween_props ((hsub_L L hL).subset hq1)).2.2.1
        · exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hS₁ hq2)).2
      have hpr2 : ∀ q ∈ u₂.1 ∪ u₂.2, Nat.Prime q := by
        intro q hq; rcases Finset.mem_union.mp hq with hq1 | hq2
        · rcases List.mem_map.mp (List.mem_toFinset.mp hT₂) with ⟨L, hL, hLT⟩
          rw [← hLT, List.mem_toFinset] at hq1
          exact (oddPrimesListBetween_props ((hsub_L L hL).subset hq1)).2.2.1
        · exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hS₂ hq2)).2
      have hunion_eq : u₁.1 ∪ u₁.2 = u₂.1 ∪ u₂.2 := finset_primes_inj_on_prod hpr1 hpr2 hprod_eq
      have hhi1 : ∀ q ∈ u₁.1, y₀ ≤ q := fun q hq => by
        rcases List.mem_map.mp (List.mem_toFinset.mp hT₁) with ⟨L, hL, hLT⟩
        rw [← hLT, List.mem_toFinset] at hq
        exact (oddPrimesListBetween_props ((hsub_L L hL).subset hq)).1
      have hhi2 : ∀ q ∈ u₂.1, y₀ ≤ q := fun q hq => by
        rcases List.mem_map.mp (List.mem_toFinset.mp hT₂) with ⟨L, hL, hLT⟩
        rw [← hLT, List.mem_toFinset] at hq
        exact (oddPrimesListBetween_props ((hsub_L L hL).subset hq)).1
      have hlo1 : ∀ q ∈ u₁.2, q < y₀ := fun q hq => by
        have h := Finset.mem_powerset.mp hS₁ hq
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h; omega
      have hlo2 : ∀ q ∈ u₂.2, q < y₀ := fun q hq => by
        have h := Finset.mem_powerset.mp hS₂ hq
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h; omega
      apply Prod.ext
      · ext q; constructor
        · intro hq
          have hq' : q ∈ u₂.1 ∪ u₂.2 := hunion_eq ▸ Finset.mem_union_left _ hq
          rcases Finset.mem_union.mp hq' with h | h
          · exact h
          · exact absurd (hhi1 q hq) (not_le.mpr (hlo2 q h))
        · intro hq
          have hq' : q ∈ u₁.1 ∪ u₁.2 := hunion_eq.symm ▸ Finset.mem_union_left _ hq
          rcases Finset.mem_union.mp hq' with h | h
          · exact h
          · exact absurd (hhi2 q hq) (not_le.mpr (hlo1 q h))
      · ext q; constructor
        · intro hq
          have hq' : q ∈ u₂.1 ∪ u₂.2 := hunion_eq ▸ Finset.mem_union_right _ hq
          rcases Finset.mem_union.mp hq' with h | h
          · exact absurd (hhi2 q h) (not_le.mpr (hlo1 q hq))
          · exact h
        · intro hq
          have hq' : q ∈ u₁.1 ∪ u₁.2 := hunion_eq.symm ▸ Finset.mem_union_right _ hq
          rcases Finset.mem_union.mp hq' with h | h
          · exact absurd (hhi1 q h) (not_le.mpr (hlo2 q hq))
          · exact h
    rw [hswap, hmain_eq, ← Finset.sum_sub_distrib]
    have htri : |∑ u ∈ F_hi ×ˢ F_lo,
          ((-1 : ℝ) ^ (u.1.card + u.2.card) *
              (∑ m ∈ (Finset.Icc 2 (X / p)).filter (fun m => prodMap u ∣ m), f (p * m)) -
            (-1 : ℝ) ^ (u.1.card + u.2.card) *
              (((rho (prodMap u) : ℝ) / ((prodMap u : ℕ) : ℝ)) * M_p))| ≤
        ∑ u ∈ F_hi ×ˢ F_lo,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * prodMap u) ∣ n), f n) -
            ((rho (p * prodMap u) : ℝ) / ((p * prodMap u : ℕ) : ℝ)) * M_X| := by
      calc _ ≤ ∑ u ∈ F_hi ×ˢ F_lo,
            |(-1 : ℝ) ^ (u.1.card + u.2.card) *
              ((∑ m ∈ (Finset.Icc 2 (X / p)).filter (fun m => prodMap u ∣ m), f (p * m)) -
                ((rho (prodMap u) : ℝ) / ((prodMap u : ℕ) : ℝ)) * M_p)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            apply Finset.sum_congr rfl; intro u _; rw [← mul_sub]
        _ = ∑ u ∈ F_hi ×ˢ F_lo,
              |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * prodMap u) ∣ n), f n) -
                ((rho (p * prodMap u) : ℝ) / ((p * prodMap u : ℕ) : ℝ)) * M_X| := by
            apply Finset.sum_congr rfl; intro u hu
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hmem := hmap_mem u hu
            have hd_pos : 1 ≤ prodMap u := by
              have h1 := (Finset.mem_filter.mp hmem).1
              simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at h1
              exact h1.1.1
            have hcop_pd : Nat.Coprime p (prodMap u) := by
              rw [hp.coprime_iff_not_dvd]
              intro hpd
              exact absurd ((Finset.mem_filter.mp hmem).2 p hp hpd) (lt_irrefl p)
            rw [sum_shifted_dvd_eq hp hd_pos f hfp, rho_mul_of_coprime hcop_pd]
            dsimp only [M_p]; congr 1; push_cast; ring
    refine htri.trans ?_
    unfold shiftedTypeIErr
    set F : ℕ → ℝ := fun d =>
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
        ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|
    have hlhs : (∑ u ∈ F_hi ×ˢ F_lo,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * prodMap u) ∣ n), f n) -
            ((rho (p * prodMap u) : ℝ) / ((p * prodMap u : ℕ) : ℝ)) * M_X|) =
        ∑ u ∈ F_hi ×ˢ F_lo, F (prodMap u) := by
      apply Finset.sum_congr rfl; intro u _; rfl
    rw [hlhs]
    refine (?_ : _ ≤ ∑ d ∈ (oddSqfModuli D_p).filter (fun d => ∀ q : ℕ, Nat.Prime q → q ∣ d → q < p), F d).trans_eq ?_
    · rw [← Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h => hmap_inj u₁ hu₁ u₂ hu₂ h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmap_mem) (fun _ _ _ => abs_nonneg _)
    · apply Finset.sum_congr (by ext d; simp only [Finset.mem_filter])
      intro d _
      dsimp only [F]
      congr 1; congr 1
      exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  -- Combine pointwise Rosser bounds with hmain_and_err
  have hlow_pt : ∑ m ∈ Finset.Icc 2 (X / p),
        f (p * m) * (evalRosserList (rosserList false D' ps_hi) m * indCoprimeList ps_lo m) ≤
      ∑ m ∈ siftSet (X / p) z', f (p * m) := by
    rw [hsift_eq]; apply Finset.sum_le_sum; intro m _
    have hlo_nn : 0 ≤ indCoprimeList ps_lo m := by unfold indCoprimeList; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rosser_pointwise_bounds ps_hi hnd_hi hpr_hi D' m).1 hlo_nn)
      (hf_nn (p * m))
  have hupp_pt : ∑ m ∈ siftSet (X / p) z', f (p * m) ≤
      ∑ m ∈ Finset.Icc 2 (X / p),
        f (p * m) * (evalRosserList (rosserList true D' ps_hi) m * indCoprimeList ps_lo m) := by
    rw [hsift_eq]; apply Finset.sum_le_sum; intro m _
    have hlo_nn : 0 ≤ indCoprimeList ps_lo m := by unfold indCoprimeList; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rosser_pointwise_bounds ps_hi hnd_hi hpr_hi D' m).2 hlo_nn)
      (hf_nn (p * m))
  have hlow := (abs_le.mp (hmain_and_err false)).1
  have hupp := (abs_le.mp (hmain_and_err true)).2
  dsimp only [M_p] at hlow hupp
  constructor <;> linarith

/-- Exact inclusion-exclusion comparison for small sifting thresholds `2 <= z' < y₀ <= p`:
the main terms cancel identically, leaving only `shiftedTypeIErr` at level `(oddPrimesList y₀).prod`. -/
theorem exact_sieve_shifted_diff {X p y₀ z' : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hy₀ : 3 ≤ y₀) (hz'2 : 2 ≤ z') (hz' : z' ≤ y₀) (hy₀p : y₀ ≤ p)
    (f_A f_B : ℕ → ℝ) (hA_even : ∀ n, 2 ∣ n → f_A n = 0) (hB_even : ∀ n, 2 ∣ n → f_B n = 0)
    (hAp : f_A p = 0) (hBp : f_B p = 0) (M_X : ℝ) :
    (∑ m ∈ siftSet (X / p) z', f_A (p * m)) - (∑ m ∈ siftSet (X / p) z', f_B (p * m)) ≤
      shiftedTypeIErr X p (oddPrimesList y₀).prod f_A M_X +
      shiftedTypeIErr X p (oddPrimesList y₀).prod f_B M_X := by
  classical
  set P₀ := (oddPrimesList y₀).prod
  have hsingle : ∀ (f : ℕ → ℝ), (∀ n, 2 ∣ n → f n = 0) → f p = 0 →
      |(∑ m ∈ siftSet (X / p) z', f (p * m)) -
        M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd z'| ≤
      shiftedTypeIErr X p P₀ f M_X := by
    intro f hf_even hfp
    set ps := oddPrimesList z'
    have hnd : ps.Nodup := oddPrimesList_nodup z'
    have hpr : ∀ q ∈ ps, Nat.Prime q := fun q hq => (oddPrimesList_props hq).1
    have htoF : ps.toFinset = oddPrimesLt z' := by
      dsimp only [ps]; unfold oddPrimesList; exact Finset.sort_toFinset _ _
    have hsift : (∑ m ∈ siftSet (X / p) z', f (p * m)) =
        ∑ m ∈ Finset.Icc 2 (X / p), f (p * m) * indCoprimeList ps m := by
      unfold siftSet; rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro m _
      by_cases h2m : 2 ∣ m
      · rw [hf_even (p * m) (dvd_mul_of_dvd_right h2m p), zero_mul]; split_ifs <;> rfl
      · by_cases hall : ∀ q : ℕ, Nat.Prime q → q < z' → ¬ q ∣ m
        · rw [if_pos hall]; unfold indCoprimeList
          rw [if_pos (fun q hq => hall q (oddPrimesList_props hq).1 (oddPrimesList_props hq).2.2), mul_one]
        · rw [if_neg hall]; unfold indCoprimeList
          rw [if_neg (fun h => hall (fun q hq hqz hqm => by
            by_cases hq2 : q = 2
            · subst hq2; exact h2m hqm
            · have hq3 : 3 ≤ q := by have := hq.two_le; omega
              exact h q (by rw [← List.mem_toFinset, htoF]; unfold oddPrimesLt; simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hq3, by omega⟩, hq⟩) hqm)),
            mul_zero]
    rw [hsift]
    have hswap : (∑ m ∈ Finset.Icc 2 (X / p), f (p * m) * indCoprimeList ps m) =
        ∑ S ∈ (oddPrimesLt z').powerset,
          (-1 : ℝ) ^ S.card * ∑ m ∈ (Finset.Icc 2 (X / p)).filter (fun m => (∏ q ∈ S, q) ∣ m), f (p * m) := by
      trans ∑ m ∈ Finset.Icc 2 (X / p), ∑ S ∈ (oddPrimesLt z').powerset,
          if (∏ q ∈ S, q) ∣ m then (-1 : ℝ) ^ S.card * f (p * m) else 0
      · apply Finset.sum_congr rfl; intro m _
        rw [indCoprimeList_eq_powerset_sum ps hnd hpr m, htoF, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro S _
        split_ifs <;> ring
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S _
        rw [Finset.mul_sum, Finset.sum_filter]
    have hmain : M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd z' =
        ∑ S ∈ (oddPrimesLt z').powerset,
          (-1 : ℝ) ^ S.card * (((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) *
            (((rho p : ℝ) / (p : ℝ)) * M_X)) := by
      rw [← powerset_sum_rho_eq_sieveProd z', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro S _; ring
    rw [hswap, hmain, ← Finset.sum_sub_distrib]
    have hmem : ∀ S ∈ (oddPrimesLt z').powerset,
        (∏ q ∈ S, q) ∈ (oddSqfModuli P₀).filter (fun d => ∀ q : ℕ, Nat.Prime q → q ∣ d → q < p) := by
      intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hsub_y₀ : S ⊆ oddPrimesLt y₀ := fun q hq => by
        have h := hsub hq; simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h ⊢
        exact ⟨⟨h.1.1, by omega⟩, h.2⟩
      have hP₀_eq : P₀ = ∏ q ∈ oddPrimesLt y₀, q := by
        dsimp only [P₀]
        have htoF_y0 : (oddPrimesList y₀).toFinset = oddPrimesLt y₀ := by
          unfold oddPrimesList; exact Finset.sort_toFinset _ _
        rw [← htoF_y0]
        simpa using (List.prod_toFinset (fun q => q) (oddPrimesList_nodup y₀)).symm
      have hle : ∏ q ∈ S, q ≤ P₀ := by
        rw [hP₀_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le' hsub_y₀
          (fun q hq _ => by simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hq; omega)
      have hall : ∀ q ∈ S, Nat.Prime q ∧ 3 ≤ q ∧ q < p := fun q hq => by
        have h := hsub_y₀ hq; simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at h
        exact ⟨h.2, h.1.1, by omega⟩
      have hpos : 1 ≤ ∏ q ∈ S, q := Finset.one_le_prod' (fun q hq => (hall q hq).1.one_le)
      have hodd : Odd (∏ q ∈ S, q) := by
        have hgen : ∀ (U : Finset ℕ), (∀ q ∈ U, Odd q) → Odd (∏ q ∈ U, q) := by
          intro U; induction U using Finset.induction_on with
          | empty => intro _; simp
          | @insert x t hx ih =>
            intro h; rw [Finset.prod_insert hx]
            exact (h x (Finset.mem_insert_self x t)).mul (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))
        exact hgen _ (fun q hq => (hall q hq).1.odd_of_ne_two (by have := (hall q hq).2.1; omega))
      have hsqf : Squarefree (∏ q ∈ S, q) := by
        have hgen : ∀ (U : Finset ℕ), (∀ q ∈ U, Nat.Prime q) → Squarefree (∏ q ∈ U, q) := by
          intro U; induction U using Finset.induction_on with
          | empty => intro _; simp
          | @insert x t hx ih =>
            intro h; rw [Finset.prod_insert hx]
            have hx_pr := h x (Finset.mem_insert_self x t)
            have hcop : Nat.Coprime x (∏ q ∈ t, q) := Nat.Coprime.prod_right (fun q hq =>
              (Nat.coprime_primes hx_pr (h q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hx (heq ▸ hq)))
            exact (Nat.squarefree_mul hcop).mpr ⟨hx_pr.squarefree, ih (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩
        exact hgen _ (fun q hq => (hall q hq).1)
      refine Finset.mem_filter.mpr ⟨by unfold oddSqfModuli; simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hpos, hle⟩, hodd, hsqf⟩, ?_⟩
      intro q hq hqd
      rcases Prime.exists_mem_finset_dvd hq.prime hqd with ⟨r, hr, hqr⟩
      exact ((Nat.prime_dvd_prime_iff_eq hq (hall r hr).1).mp hqr) ▸ (hall r hr).2.2
    have hinj : ∀ S₁ ∈ (oddPrimesLt z').powerset, ∀ S₂ ∈ (oddPrimesLt z').powerset,
        (∏ q ∈ S₁, q) = (∏ q ∈ S₂, q) → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ heq
      exact finset_primes_inj_on_prod
        (fun q hq => (Finset.mem_filter.mp (Finset.mem_powerset.mp hS₁ hq)).2)
        (fun q hq => (Finset.mem_filter.mp (Finset.mem_powerset.mp hS₂ hq)).2) heq
    have htri : |∑ S ∈ (oddPrimesLt z').powerset,
          ((-1 : ℝ) ^ S.card * (∑ m ∈ (Finset.Icc 2 (X / p)).filter (fun m => (∏ q ∈ S, q) ∣ m), f (p * m)) -
            (-1 : ℝ) ^ S.card * (((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) * (((rho p : ℝ) / (p : ℝ)) * M_X)))| ≤
        ∑ S ∈ (oddPrimesLt z').powerset,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * ∏ q ∈ S, q) ∣ n), f n) -
            ((rho (p * ∏ q ∈ S, q) : ℝ) / ((p * ∏ q ∈ S, q : ℕ) : ℝ)) * M_X| := by
      calc _ ≤ ∑ S ∈ (oddPrimesLt z').powerset,
            |(-1 : ℝ) ^ S.card * ((∑ m ∈ (Finset.Icc 2 (X / p)).filter (fun m => (∏ q ∈ S, q) ∣ m), f (p * m)) -
              ((rho (∏ q ∈ S, q) : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ)) * (((rho p : ℝ) / (p : ℝ)) * M_X))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            apply Finset.sum_congr rfl; intro S _; rw [← mul_sub]
        _ = _ := by
            apply Finset.sum_congr rfl; intro S hS
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hm := hmem S hS
            have hd1 : 1 ≤ ∏ q ∈ S, q := by
              have h1 := (Finset.mem_filter.mp hm).1
              simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at h1
              exact h1.1.1
            have hcop : Nat.Coprime p (∏ q ∈ S, q) := hp.coprime_iff_not_dvd.mpr (fun hpd =>
              absurd ((Finset.mem_filter.mp hm).2 p hp hpd) (lt_irrefl p))
            rw [sum_shifted_dvd_eq hp hd1 f hfp, rho_mul_of_coprime hcop]
            congr 1; push_cast; ring
    refine htri.trans ?_
    unfold shiftedTypeIErr
    set F : ℕ → ℝ := fun d =>
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
        ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|
    have hlhs : (∑ S ∈ (oddPrimesLt z').powerset,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * ∏ q ∈ S, q) ∣ n), f n) -
            ((rho (p * ∏ q ∈ S, q) : ℝ) / ((p * ∏ q ∈ S, q : ℕ) : ℝ)) * M_X|) =
        ∑ S ∈ (oddPrimesLt z').powerset, F (∏ q ∈ S, q) := by
      apply Finset.sum_congr rfl; intro S _; rfl
    rw [hlhs]
    refine (?_ : _ ≤ ∑ d ∈ (oddSqfModuli P₀).filter (fun d => ∀ q : ℕ, Nat.Prime q → q ∣ d → q < p), F d).trans_eq ?_
    · rw [← Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h => hinj S₁ hS₁ S₂ hS₂ h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmem) (fun _ _ _ => abs_nonneg _)
    · apply Finset.sum_congr (by ext d; simp only [Finset.mem_filter])
      intro d _
      dsimp only [F]
      congr 1; congr 1
      exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  have hA := (abs_le.mp (hsingle f_A hA_even hAp)).2
  have hB := (abs_le.mp (hsingle f_B hB_even hBp)).1
  linarith

/-- Prime-summed Type I remainder bound: summing `shiftedTypeIErr X p (D / p) f M_X`
over any set of odd primes `P` is bounded by the single Type I remainder sum over `oddSqfModuli D`,
because `(p, d) ↦ p * d` is injective when every prime factor of `d` is `< p`. -/
theorem sum_shiftedTypeIErr_le_typeI {X D : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p)
    (f : ℕ → ℝ) (M_X : ℝ) :
    (∑ p ∈ P, shiftedTypeIErr X p (D / p) f M_X) ≤
      ∑ m ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => m ∣ n), f n) -
          ((rho m : ℝ) / (m : ℝ)) * M_X| := by
  classical
  set S : Finset (ℕ × ℕ) :=
    P.sigma (fun p => (oddSqfModuli (D / p)).filter (fun d => ∀ q : ℕ, Nat.Prime q → q ∣ d → q < p))
      |>.map ⟨fun x => (x.1, x.2), fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
  set G : ℕ → ℝ := fun m =>
    |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => m ∣ n), f n) -
      ((rho m : ℝ) / (m : ℝ)) * M_X|
  let mulMap : ℕ × ℕ → ℕ := fun pd => pd.1 * pd.2
  have hsum_eq : (∑ p ∈ P, shiftedTypeIErr X p (D / p) f M_X) =
      ∑ pd ∈ S, G (mulMap pd) := by
    dsimp only [S]
    rw [Finset.sum_map, Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro p _
    unfold shiftedTypeIErr
    apply Finset.sum_congr (by ext d; simp)
    intro d _
    simp only [G, mulMap]
    congr 1; congr 1
    exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]; rfl) (fun _ _ => rfl)
  rw [hsum_eq]
  have hmem : ∀ pd ∈ S, mulMap pd ∈ oddSqfModuli D := by
    rintro ⟨p', d'⟩ hpd
    dsimp only [S] at hpd
    rcases Finset.mem_map.mp hpd with ⟨⟨p, d⟩, hsig, hpair⟩
    have hpair' : p = p' ∧ d = d' := Prod.mk.inj hpair
    rcases hpair' with ⟨rfl, rfl⟩
    rcases Finset.mem_sigma.mp hsig with ⟨hp, hd⟩
    have hp' := hP p hp
    have hd' := Finset.mem_filter.mp hd
    have hodd_d := hd'.1
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hodd_d
    rcases hodd_d with ⟨⟨hd1, hd_le⟩, hd_odd, hd_sqf⟩
    have hle : p * d ≤ D := (Nat.mul_le_mul_left p hd_le).trans (Nat.mul_div_le D p)
    have hpos : 1 ≤ p * d := Nat.mul_pos hp'.1.pos (by omega)
    have hodd_pd : Odd (p * d) := (hp'.1.odd_of_ne_two (by omega)).mul hd_odd
    have hcop : Nat.Coprime p d := hp'.1.coprime_iff_not_dvd.mpr (fun h => absurd (hd'.2 p hp'.1 h) (lt_irrefl p))
    have hsqf_pd : Squarefree (p * d) := (Nat.squarefree_mul hcop).mpr ⟨hp'.1.squarefree, hd_sqf⟩
    unfold oddSqfModuli; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpos, hle⟩, hodd_pd, hsqf_pd⟩
  have hinj : ∀ pd₁ ∈ S, ∀ pd₂ ∈ S, mulMap pd₁ = mulMap pd₂ → pd₁ = pd₂ := by
    rintro ⟨p₁', d₁'⟩ h1 ⟨p₂', d₂'⟩ h2 heq
    dsimp only [S] at h1 h2
    rcases Finset.mem_map.mp h1 with ⟨⟨p₁, d₁⟩, hsig1, hp1⟩
    rcases Finset.mem_map.mp h2 with ⟨⟨p₂, d₂⟩, hsig2, hp2⟩
    have hp1' : p₁ = p₁' ∧ d₁ = d₁' := Prod.mk.inj hp1
    have hp2' : p₂ = p₂' ∧ d₂ = d₂' := Prod.mk.inj hp2
    rcases hp1' with ⟨rfl, rfl⟩; rcases hp2' with ⟨rfl, rfl⟩
    rcases Finset.mem_sigma.mp hsig1 with ⟨hp1_mem, hd1⟩
    rcases Finset.mem_sigma.mp hsig2 with ⟨hp2_mem, hd2⟩
    have hpr1 := (hP p₁ hp1_mem).1; have hpr2 := (hP p₂ hp2_mem).1
    have hlt1 := (Finset.mem_filter.mp hd1).2
    have hlt2 := (Finset.mem_filter.mp hd2).2
    dsimp only [mulMap] at heq
    have hp_eq : p₁ = p₂ := by
      have hp1_dvd : p₁ ∣ p₂ * d₂ := ⟨d₁, heq.symm⟩
      rcases hpr1.dvd_mul.mp hp1_dvd with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hpr1 hpr2).mp h
      · have hp1_lt : p₁ < p₂ := hlt2 p₁ hpr1 h
        have hp2_dvd : p₂ ∣ p₁ * d₁ := ⟨d₂, heq⟩
        rcases hpr2.dvd_mul.mp hp2_dvd with h' | h'
        · exact ((Nat.prime_dvd_prime_iff_eq hpr2 hpr1).mp h').symm
        · exact absurd (lt_trans hp1_lt (hlt1 p₂ hpr2 h')) (lt_irrefl p₁)
    subst hp_eq
    have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left hpr1.pos heq
    rw [hd_eq]
  have hrhs_eq : (∑ m ∈ oddSqfModuli D, G m) =
      ∑ m ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => m ∣ n), f n) -
          ((rho m : ℝ) / (m : ℝ)) * M_X| := by
    apply Finset.sum_congr rfl; intro m _; rfl
  rw [← hrhs_eq, ← Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hmem) (fun _ _ _ => abs_nonneg _)

end ShiftedSieveAndPrimeSummedError

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

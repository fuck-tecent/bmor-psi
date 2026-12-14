import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityT3Step1

/-!
# Rational Panel Certification and Shifted-Sieve Helpers for Harman Term 3

This module provides:
1. The 60-panel pure-rational certification in `Q` for the Harman Term 3 main-term bound
   (`t3Panels_check_all`, `t3Panels_chain_ok`, `t3Panels_cap_sum <= 84800 / 100000`).
2. Real-to-rational bridge lemmas for `U_exp`, `logUb1`, `logUb2`, `U_plus_1`, and `U_minus_1`.
3. Pointwise shifted-sieve difference helpers (`shifted_diff_single_prime` and
   `shifted_diff_single_prime_small`) that remove the `f p = 0` hypothesis at cost `f_A p + f_B p`.
4. Elementary asymptotic threshold and panel-chaining helpers.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section RationalPanelCertification

/-- Rational 8th-power upper bound for `U_exp s`. -/
def U_exp_Q (s : ℚ) : ℚ :=
  let x : ℚ := (7 / 5) * s / 8
  26 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) ^ 8

/-- Rational 1-panel upper bound for `log r` (`r >= 1`). -/
def logUb1_Q (r : ℚ) : ℚ := (r - r⁻¹) / 2

/-- Rational 2-panel upper bound for `log r` (`r >= 1`). -/
def logUb2_Q (r : ℚ) : ℚ :=
  let m : ℚ := (r + 1) / 2
  logUb1_Q m + logUb1_Q (r / m)

/-- Computable minimum of two rationals. -/
def minQ (a b : ℚ) : ℚ := if a ≤ b then a else b

/-- Rational upper bound for `U_plus_1 s`. -/
def U_plus_Q (s : ℚ) : ℚ :=
  if s ≤ 3001 / 1000 then (21 / 5 - s) / s
  else
    let a := U_exp_Q s
    let u := U_exp_Q (s - 1001 / 1000)
    let b := (2 / 1000) * u + ((1002 / 1000) / s) * (u / (7 / 5)) + 1 / 10000
    minQ a b

/-- Rational upper bound for `U_minus_1 s`. -/
def U_minus_Q (s : ℚ) : ℚ :=
  if s ≤ 4001 / 1000 then
    let a := U_exp_Q s
    let sm := s - 1001 / 1000
    let b := (2 / 1000) * ((21 / 5 - sm) / sm) +
      ((1002 / 1000) / s) * ((21 / 5) * logUb2_Q (3 / sm) - (3 - sm) + 291 / 1000) +
      1 / 10000
    minQ a b
  else
    let a := U_exp_Q s
    let u := U_exp_Q (s - 1001 / 1000)
    let b := (2 / 1000) * u + ((1002 / 1000) / s) * (u / (7 / 5)) + 1 / 10000
    minQ a b

/-- Conservative lower bound `z_min` on `log z'(p) / log X` for panel `[a/4000, b/4000]`. -/
def panelZMinQ (a b : ℕ) : ℚ :=
  if b ≤ 501 then (a : ℚ) / 4000 - 1 / 100000
  else (1002 : ℚ) / 4000 - (b : ℚ) / 4000 - 1 / 100000

/-- Conservative upper bound `z_max` on `log z'(p) / log X` for panel `[a/4000, b/4000]`. -/
def panelZMaxQ (a b : ℕ) : ℚ :=
  if b ≤ 501 then (b : ℚ) / 4000 + 1 / 100000
  else (1002 : ℚ) / 4000 - (a : ℚ) / 4000 + 1 / 100000

/-- Conservative lower bound on `s_A` for panel `[a/4000, b/4000]`. -/
def panelSAQ (a b : ℕ) : ℚ :=
  if b ≤ 501 then ((56 : ℚ) / 100 - (b : ℚ) / 4000 - 1 / 10000) / panelZMaxQ a b
  else 1 + ((56 : ℚ) / 100 - (1002 : ℚ) / 4000 - 1 / 10000) / panelZMaxQ a b

/-- Conservative lower bound on `s_B` for panel `[a/4000, b/4000]`. -/
def panelSBQ (a b : ℕ) : ℚ :=
  if b ≤ 501 then ((498 : ℚ) / 1000 - (b : ℚ) / 4000 - 1 / 10000) / panelZMaxQ a b
  else 1 + ((498 : ℚ) / 1000 - (1002 : ℚ) / 4000 - 1 / 10000) / panelZMaxQ a b

/-- Pure-rational upper bound for the normalized main-term contribution of panel `[a/4000, b/4000]`. -/
def panelBoundQ (a b : ℕ) : ℚ :=
  (1001 / 1000) * ((1 / 2) / panelZMinQ a b) *
    (U_plus_Q (panelSAQ a b) + U_minus_Q (panelSBQ a b)) *
    (logUb1_Q ((b : ℚ) / (a : ℚ)) + 1 / 100000)

/-- Chunk 1 of `t3Panels` (10 panels). -/
def t3Panels1 : List (ℕ × ℕ × ℕ) :=
  [ (40, 100, 1), (100, 160, 12), (160, 220, 162), (220, 280, 803),
    (280, 300, 360), (300, 320, 593), (320, 340, 928), (340, 360, 1387), (360, 380, 1991),
    (380, 386, 625) ]

/-- Chunk 2 of `t3Panels` (10 panels). -/
def t3Panels2 : List (ℕ × ℕ × ℕ) :=
  [ (386, 392, 691), (392, 398, 761), (398, 404, 851), (404, 410, 930),
    (410, 416, 1013), (416, 422, 1099), (422, 428, 1188), (428, 434, 1281), (434, 440, 1378),
    (440, 446, 1478) ]

/-- Chunk 3 of `t3Panels` (10 panels). -/
def t3Panels3 : List (ℕ × ℕ × ℕ) :=
  [ (446, 452, 1582), (452, 458, 1688), (458, 464, 1799), (464, 470, 1912),
    (470, 476, 2029), (476, 482, 2150), (482, 488, 2274), (488, 494, 2401), (494, 500, 2532),
    (500, 501, 422) ]

/-- Chunk 4 of `t3Panels` (10 panels). -/
def t3Panels4 : List (ℕ × ℕ × ℕ) :=
  [ (501, 507, 2524), (507, 513, 2426), (513, 519, 2330), (519, 525, 2237),
    (525, 531, 2146), (531, 537, 2057), (537, 543, 1970), (543, 549, 1885), (549, 555, 1803),
    (555, 561, 1722) ]

/-- Chunk 5 of `t3Panels` (10 panels). -/
def t3Panels5 : List (ℕ × ℕ × ℕ) :=
  [ (561, 567, 1644), (567, 573, 1567), (573, 579, 1493), (579, 585, 1420),
    (585, 591, 1350), (591, 597, 1281), (597, 603, 1214), (603, 609, 1148), (609, 615, 1085),
    (615, 620, 852) ]

/-- Chunk 6 of `t3Panels` (10 panels). -/
def t3Panels6 : List (ℕ × ℕ × ℕ) :=
  [ (620, 640, 3330), (640, 660, 2695), (660, 680, 2126), (680, 700, 1591),
    (700, 720, 1176), (720, 740, 837), (740, 800, 1995), (800, 860, 461), (860, 920, 59),
    (920, 980, 2) ]

/-- The 60 integer-endpoint panels `(a, b, cap)` covering `[40/4000, 980/4000] = [0.01, 0.245]`. -/
def t3Panels : List (ℕ × ℕ × ℕ) :=
  t3Panels1 ++ t3Panels2 ++ t3Panels3 ++ t3Panels4 ++ t3Panels5 ++ t3Panels6

/-- Property certified for every panel `(a, b, c)` in `t3Panels`. -/
def panelProp (t : ℕ × ℕ × ℕ) : Prop :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  40 ≤ a ∧ a < b ∧ b ≤ 980 ∧ (b ≤ 501 ∨ 501 ≤ a) ∧
    (0 : ℚ) < panelZMinQ a b ∧
    (1 : ℚ) ≤ panelSAQ a b ∧
    (2001 / 1000 : ℚ) < panelSBQ a b ∧
    panelBoundQ a b ≤ (c : ℚ) / 100000

/-- Decidable check that a list of panels forms a contiguous chain from `lo` to `hi`. -/
def panelChain : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | lo, [], hi => decide (lo = hi)
  | lo, (a, b, _) :: rest, hi => decide (lo = a) && panelChain b rest hi

private lemma t3Panels1_check : ∀ t ∈ t3Panels1, panelProp t := by
  intro t ht
  simp only [t3Panels1, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · norm_num [panelProp, panelZMinQ, panelZMaxQ, panelSAQ, panelSBQ, panelBoundQ,
      U_plus_Q, U_minus_Q, U_exp_Q, logUb1_Q, logUb2_Q, minQ]

private lemma t3Panels2_check : ∀ t ∈ t3Panels2, panelProp t := by
  intro t ht
  simp only [t3Panels2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · norm_num [panelProp, panelZMinQ, panelZMaxQ, panelSAQ, panelSBQ, panelBoundQ,
      U_plus_Q, U_minus_Q, U_exp_Q, logUb1_Q, logUb2_Q, minQ]

private lemma t3Panels3_check : ∀ t ∈ t3Panels3, panelProp t := by
  intro t ht
  simp only [t3Panels3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · norm_num [panelProp, panelZMinQ, panelZMaxQ, panelSAQ, panelSBQ, panelBoundQ,
      U_plus_Q, U_minus_Q, U_exp_Q, logUb1_Q, logUb2_Q, minQ]

private lemma t3Panels4_check : ∀ t ∈ t3Panels4, panelProp t := by
  intro t ht
  simp only [t3Panels4, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · norm_num [panelProp, panelZMinQ, panelZMaxQ, panelSAQ, panelSBQ, panelBoundQ,
      U_plus_Q, U_minus_Q, U_exp_Q, logUb1_Q, logUb2_Q, minQ]

private lemma t3Panels5_check : ∀ t ∈ t3Panels5, panelProp t := by
  intro t ht
  simp only [t3Panels5, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · norm_num [panelProp, panelZMinQ, panelZMaxQ, panelSAQ, panelSBQ, panelBoundQ,
      U_plus_Q, U_minus_Q, U_exp_Q, logUb1_Q, logUb2_Q, minQ]

private lemma t3Panels6_check : ∀ t ∈ t3Panels6, panelProp t := by
  intro t ht
  simp only [t3Panels6, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · norm_num [panelProp, panelZMinQ, panelZMaxQ, panelSAQ, panelSBQ, panelBoundQ,
      U_plus_Q, U_minus_Q, U_exp_Q, logUb1_Q, logUb2_Q, minQ]

theorem t3Panels_check_all : ∀ t ∈ t3Panels, panelProp t := by
  intro t ht
  simp only [t3Panels, List.mem_append] at ht
  rcases ht with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact t3Panels1_check t h1
  · exact t3Panels2_check t h2
  · exact t3Panels3_check t h3
  · exact t3Panels4_check t h4
  · exact t3Panels5_check t h5
  · exact t3Panels6_check t h6

theorem t3Panels_chain_ok : panelChain 40 t3Panels 980 = true := by decide

theorem t3Panels_cap_sum : (t3Panels.map (fun t => t.2.2)).sum ≤ 84800 := by decide

lemma cast_minQ (a b : ℚ) : ((minQ a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  unfold minQ
  by_cases h : a ≤ b
  · rw [if_pos h, min_eq_left (by exact_mod_cast h)]
  · rw [if_neg h, min_eq_right (by exact_mod_cast (le_of_not_ge h))]

lemma U_exp_le_cast_Q {s : ℚ} (hs : 0 ≤ s) :
    U_exp (s : ℝ) ≤ (U_exp_Q s : ℝ) := by
  have hsR : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h := U_exp_le_poly8 hsR
  refine h.trans_eq ?_
  unfold U_exp_Q
  push_cast
  rfl

lemma log_le_cast_logUb1_Q {r : ℚ} (hr : 1 ≤ r) :
    Real.log (r : ℝ) ≤ (logUb1_Q r : ℝ) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h := log_le_half_sub_inv hrR
  refine h.trans_eq ?_
  unfold logUb1_Q
  push_cast
  rfl

lemma log_le_cast_logUb2_Q {r : ℚ} (hr : 1 ≤ r) :
    Real.log (r : ℝ) ≤ (logUb2_Q r : ℝ) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h := log_le_logUb2 hrR
  refine h.trans_eq ?_
  unfold logUb2 logUb2_Q logUb1_Q
  push_cast
  have hne : (r : ℝ) + 1 ≠ 0 := by linarith
  have hdiv : (r : ℝ) / (((r : ℝ) + 1) / 2) = 2 * (r : ℝ) / ((r : ℝ) + 1) := by
    field_simp [hne]
  rw [hdiv]

lemma U_plus_1_le_cast_Q {s : ℚ} (hs : 1 ≤ s) :
    U_plus_1 (s : ℝ) ≤ (U_plus_Q s : ℝ) := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  unfold U_plus_1 U_plus_Q
  by_cases hle : s ≤ (3001 : ℚ) / 1000
  · have hleR : (s : ℝ) ≤ (3001 : ℝ) / 1000 := by
      have h' : ((s : ℚ) : ℝ) ≤ (((3001 : ℚ) / 1000 : ℚ) : ℝ) := by exact_mod_cast hle
      push_cast at h'; exact h'
    rw [if_pos hleR, if_pos hle]; push_cast; rfl
  · have hleR : ¬ ((s : ℝ) ≤ (3001 : ℝ) / 1000) := by
      intro h; apply hle
      have h' : ((s : ℚ) : ℝ) ≤ (((3001 : ℚ) / 1000 : ℚ) : ℝ) := by push_cast; exact h
      exact_mod_cast h'
    rw [if_neg hleR, if_neg hle, cast_minQ]
    push_cast
    have hs0 : (0 : ℚ) ≤ s := by linarith
    have hsm0 : (0 : ℚ) ≤ s - 1001 / 1000 := by
      have : (3001 / 1000 : ℚ) < s := lt_of_not_ge hle
      linarith
    have h1 := U_exp_le_cast_Q hs0
    have h2 := U_exp_le_cast_Q hsm0
    push_cast at h2
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    exact min_le_min h1 (by
      have hterm1 : (2 / 1000 : ℝ) * U_exp ((s : ℝ) - 1001 / 1000) ≤
          (2 / 1000 : ℝ) * (U_exp_Q (s - 1001 / 1000) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hterm2 : ((1002 / 1000 : ℝ) / (s : ℝ)) * (U_exp ((s : ℝ) - 1001 / 1000) / (7 / 5)) ≤
          ((1002 / 1000 : ℝ) / (s : ℝ)) * ((U_exp_Q (s - 1001 / 1000) : ℝ) / (7 / 5)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right h2 (by norm_num)
      linarith)

lemma U_minus_1_le_cast_Q {s : ℚ} (hs : (2001 : ℚ) / 1000 < s) :
    U_minus_1 (s : ℝ) ≤ (U_minus_Q s : ℝ) := by
  have hsR : (2001 : ℝ) / 1000 < (s : ℝ) := by
    have h' : (((2001 : ℚ) / 1000 : ℚ) : ℝ) < (s : ℝ) := by exact_mod_cast hs
    push_cast at h'; exact h'
  unfold U_minus_1 U_minus_Q
  have hs0 : (0 : ℚ) ≤ s := by linarith
  have hsm0 : (0 : ℚ) ≤ s - 1001 / 1000 := by linarith
  have h1 := U_exp_le_cast_Q hs0
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  by_cases hle : s ≤ (4001 : ℚ) / 1000
  · have hleR : (s : ℝ) ≤ (4001 : ℝ) / 1000 := by
      have h' : ((s : ℚ) : ℝ) ≤ (((4001 : ℚ) / 1000 : ℚ) : ℝ) := by exact_mod_cast hle
      push_cast at h'; exact h'
    rw [if_pos hleR, if_pos hle, cast_minQ]
    push_cast
    have hr1 : (1 : ℚ) ≤ 3 / (s - 1001 / 1000) := by
      rw [le_div_iff₀ (by linarith : (0 : ℚ) < s - 1001 / 1000)]
      linarith
    have hlog := log_le_cast_logUb2_Q hr1
    push_cast at hlog
    exact min_le_min h1 (by
      have hc : (0 : ℝ) ≤ (1002 / 1000 : ℝ) / (s : ℝ) := by positivity
      have hmul : ((1002 / 1000 : ℝ) / (s : ℝ)) *
            ((21 / 5 : ℝ) * Real.log (3 / ((s : ℝ) - 1001 / 1000)) -
              (3 - ((s : ℝ) - 1001 / 1000)) + 291 / 1000) ≤
          ((1002 / 1000 : ℝ) / (s : ℝ)) *
            ((21 / 5 : ℝ) * (logUb2_Q (3 / (s - 1001 / 1000)) : ℝ) -
              (3 - ((s : ℝ) - 1001 / 1000)) + 291 / 1000) := by
        apply mul_le_mul_of_nonneg_left _ hc
        linarith
      linarith)
  · have hleR : ¬ ((s : ℝ) ≤ (4001 : ℝ) / 1000) := by
      intro h; apply hle
      have h' : ((s : ℚ) : ℝ) ≤ (((4001 : ℚ) / 1000 : ℚ) : ℝ) := by push_cast; exact h
      exact_mod_cast h'
    rw [if_neg hleR, if_neg hle, cast_minQ]
    push_cast
    have h2 := U_exp_le_cast_Q hsm0
    push_cast at h2
    exact min_le_min h1 (by
      have hterm1 : (2 / 1000 : ℝ) * U_exp ((s : ℝ) - 1001 / 1000) ≤
          (2 / 1000 : ℝ) * (U_exp_Q (s - 1001 / 1000) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hterm2 : ((1002 / 1000 : ℝ) / (s : ℝ)) * (U_exp ((s : ℝ) - 1001 / 1000) / (7 / 5)) ≤
          ((1002 / 1000 : ℝ) / (s : ℝ)) * ((U_exp_Q (s - 1001 / 1000) : ℝ) / (7 / 5)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right h2 (by norm_num)
      linarith)

end RationalPanelCertification

section ShiftedPointwiseHelpers

/-- Monotonicity of `shiftedTypeIErr` in the level parameter `D_p`. -/
lemma shiftedTypeIErr_mono {X p D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (f : ℕ → ℝ) (M_X : ℝ) :
    shiftedTypeIErr X p D₁ f M_X ≤ shiftedTypeIErr X p D₂ f M_X := by
  classical
  unfold shiftedTypeIErr
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro d hd
  simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hd ⊢
  exact ⟨⟨⟨hd.1.1.1, hd.1.1.2.trans hD⟩, hd.1.2⟩, hd.2⟩

/-- Zeroing a weight `f` at a single prime `p >= 3` changes `shiftedTypeIErr` by at most `|f p|`. -/
lemma shiftedTypeIErr_zero_at_p {X p D_p : ℕ} (_hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (f : ℕ → ℝ) (M_X : ℝ) :
    shiftedTypeIErr X p D_p (fun n => if n = p then 0 else f n) M_X ≤
      shiftedTypeIErr X p D_p f M_X + |f p| := by
  classical
  set f' : ℕ → ℝ := fun n => if n = p then 0 else f n
  set S := (oddSqfModuli D_p).filter (fun d => ∀ q : ℕ, Nat.Prime q → q ∣ d → q < p)
  have hterm : ∀ d ∈ S,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f' n) -
        ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X| ≤
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
        ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X| +
      (if d = 1 then |f p| else 0) := by
    intro d hd
    have hd1 : 1 ≤ d := by
      have h1 := (Finset.mem_filter.mp hd).1
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at h1
      exact h1.1.1
    by_cases hd_eq : d = 1
    · subst hd_eq
      rw [if_pos rfl]
      have hdiff : |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f' n) -
          (∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f n)| ≤ |f p| := by
        rw [← Finset.sum_sub_distrib]
        by_cases hpX : p ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n)
        · rw [Finset.sum_eq_single p]
          · dsimp only [f']; rw [if_pos rfl, zero_sub, abs_neg]
          · intro n _ hne; dsimp only [f']; rw [if_neg hne, sub_self]
          · intro h; exact absurd hpX h
        · rw [Finset.sum_eq_zero]
          · rw [abs_zero]; exact abs_nonneg _
          · intro n hn
            have hne : n ≠ p := fun h => hpX (h ▸ hn)
            dsimp only [f']; rw [if_neg hne, sub_self]
      have htri := abs_add_le
        ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f' n) -
          (∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f n))
        ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f n) -
          ((rho (p * 1) : ℝ) / ((p * 1 : ℕ) : ℝ)) * M_X)
      have heq : ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f' n) -
            (∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f n)) +
          ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f n) -
            ((rho (p * 1) : ℝ) / ((p * 1 : ℕ) : ℝ)) * M_X) =
          (∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * 1) ∣ n), f' n) -
            ((rho (p * 1) : ℝ) / ((p * 1 : ℕ) : ℝ)) * M_X := by ring
      rw [heq] at htri
      linarith
    · rw [if_neg hd_eq, add_zero]
      have hsum_eq : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f' n) =
          ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n := by
        apply Finset.sum_congr rfl
        intro n hn
        have hpd_dvd : p * d ∣ n := (Finset.mem_filter.mp hn).2
        have hn_pos : 0 < n := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
        have hpd_le : p * d ≤ n := Nat.le_of_dvd hn_pos hpd_dvd
        have hne : n ≠ p := by
          have hd2 : 2 ≤ d := by omega
          have : p < p * d := by nlinarith
          omega
        dsimp only [f']; rw [if_neg hne]
      rw [hsum_eq]
  have hmain : (∑ d ∈ S, |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f' n) -
          ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|) ≤
      (∑ d ∈ S, |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
          ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|) + |f p| := by
    calc ∑ d ∈ S, |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f' n) -
            ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|
        ≤ ∑ d ∈ S, (|(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
            ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X| +
            (if d = 1 then |f p| else 0)) := Finset.sum_le_sum hterm
      _ = (∑ d ∈ S, |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
            ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|) +
          ∑ d ∈ S, (if d = 1 then |f p| else 0) := Finset.sum_add_distrib
      _ ≤ (∑ d ∈ S, |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
            ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|) + |f p| := by
          gcongr
          by_cases h1 : 1 ∈ S
          · rw [Finset.sum_eq_single 1]
            · rw [if_pos rfl]
            · intro d _ hd1; rw [if_neg hd1]
            · intro h; exact absurd h1 h
          · rw [Finset.sum_eq_zero]
            · exact abs_nonneg _
            · intro d hd; rw [if_neg (fun h => by subst h; exact h1 hd)]
  have hlhs_congr : shiftedTypeIErr X p D_p f' M_X =
      ∑ d ∈ S, |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f' n) -
          ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X| := by
    unfold shiftedTypeIErr
    apply Finset.sum_congr (by ext d; simp only [S, Finset.mem_filter])
    intro d _
    congr 1; congr 1
    exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  have hrhs_congr : (∑ d ∈ S, |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => (p * d) ∣ n), f n) -
          ((rho (p * d) : ℝ) / ((p * d : ℕ) : ℝ)) * M_X|) =
      shiftedTypeIErr X p D_p f M_X := by
    unfold shiftedTypeIErr
    apply Finset.sum_congr (by ext d; simp only [S, Finset.mem_filter])
    intro d _
    congr 1; congr 1
    exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  rw [hlhs_congr, ← hrhs_congr]
  exact hmain

/-- Pointwise shifted-sieve difference bound for a single prime `p` with `y₁ <= z' <= p`,
without requiring `f_A p = 0` or `f_B p = 0`. -/
lemma shifted_diff_single_prime {X p y₀ y₁ D₁ z' D_A D_B : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hy₀ : 3 ≤ y₀) (hy₀₁ : y₀ ≤ y₁) (hz' : y₁ ≤ z') (hz'p : z' ≤ p)
    (hDA_P₀ : (oddPrimesList y₀).prod ≤ D_A) (hDB_P₀ : (oddPrimesList y₀).prod ≤ D_B)
    (hDA_D₁ : D₁ ≤ D_A / (oddPrimesList y₀).prod)
    (hDB_D₁ : D₁ ≤ D_B / (oddPrimesList y₀).prod)
    (hDA_z' : z' ≤ D_A / (oddPrimesList y₀).prod)
    (hDB_z' : z' ≤ D_B / (oddPrimesList y₀).prod)
    (hsB : 2001 / 1000 < Real.log ((D_B / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z' : ℝ))
    (hstep1 : ∀ z : ℕ, y₁ ≤ z → ∀ D : ℕ, D₁ ≤ D → z ≤ D →
      rosserErrPlus D (oddPrimesListBetween y₀ z) ≤
        U_plus_1 (Real.log (D : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z ∧
      (2001 / 1000 < Real.log (D : ℝ) / Real.log (z : ℝ) →
        rosserErrMinus D (oddPrimesListBetween y₀ z) ≤
          U_minus_1 (Real.log (D : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z))
    (f_A f_B : ℕ → ℝ) (hA_nn : ∀ n, 0 ≤ f_A n) (hB_nn : ∀ n, 0 ≤ f_B n)
    (hA_even : ∀ n, 2 ∣ n → f_A n = 0) (hB_even : ∀ n, 2 ∣ n → f_B n = 0)
    (M_X : ℝ) (hM_nn : 0 ≤ M_X) :
    (∑ m ∈ siftSet (X / p) z', f_A (p * m)) - (∑ m ∈ siftSet (X / p) z', f_B (p * m)) ≤
      M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd z' *
        (U_plus_1 (Real.log ((D_A / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z' : ℝ)) +
         U_minus_1 (Real.log ((D_B / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z' : ℝ))) +
      shiftedTypeIErr X p D_A f_A M_X + shiftedTypeIErr X p D_B f_B M_X + f_A p + f_B p := by
  classical
  set fA' : ℕ → ℝ := fun n => if n = p then 0 else f_A n
  set fB' : ℕ → ℝ := fun n => if n = p then 0 else f_B n
  have hA'_eq : (∑ m ∈ siftSet (X / p) z', f_A (p * m)) = ∑ m ∈ siftSet (X / p) z', fA' (p * m) := by
    apply Finset.sum_congr rfl; intro m hm
    have hm2 : 2 ≤ m := by
      simp only [siftSet, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1.1
    have hne : p * m ≠ p := by nlinarith
    dsimp only [fA']; rw [if_neg hne]
  have hB'_eq : (∑ m ∈ siftSet (X / p) z', f_B (p * m)) = ∑ m ∈ siftSet (X / p) z', fB' (p * m) := by
    apply Finset.sum_congr rfl; intro m hm
    have hm2 : 2 ≤ m := by
      simp only [siftSet, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1.1
    have hne : p * m ≠ p := by nlinarith
    dsimp only [fB']; rw [if_neg hne]
  rw [hA'_eq, hB'_eq]
  have hA'_nn : ∀ n, 0 ≤ fA' n := fun n => by dsimp only [fA']; split_ifs <;> [norm_num; exact hA_nn n]
  have hB'_nn : ∀ n, 0 ≤ fB' n := fun n => by dsimp only [fB']; split_ifs <;> [norm_num; exact hB_nn n]
  have hA'_ev : ∀ n, 2 ∣ n → fA' n = 0 := fun n hn => by
    dsimp only [fA']; split_ifs <;> [rfl; exact hA_even n hn]
  have hB'_ev : ∀ n, 2 ∣ n → fB' n = 0 := fun n hn => by
    dsimp only [fB']; split_ifs <;> [rfl; exact hB_even n hn]
  have hA'_p : fA' p = 0 := by dsimp only [fA']; rw [if_pos rfl]
  have hB'_p : fB' p = 0 := by dsimp only [fB']; rw [if_pos rfl]
  have hA_up := (two_stage_rosser_shifted_bounds (X := X) hp hp3 hy₀ (hy₀₁.trans hz') hz'p hDA_P₀
    fA' hA'_nn hA'_ev hA'_p M_X).2
  have hB_lo := (two_stage_rosser_shifted_bounds (X := X) hp hp3 hy₀ (hy₀₁.trans hz') hz'p hDB_P₀
    fB' hB'_nn hB'_ev hB'_p M_X).1
  set D_A' := D_A / (oddPrimesList y₀).prod
  set D_B' := D_B / (oddPrimesList y₀).prod
  have hWA : rosserSum true D_A' (oddPrimesListBetween y₀ z') =
      sieveProdBetween y₀ z' + rosserErrPlus D_A' (oddPrimesListBetween y₀ z') := by
    unfold rosserErrPlus sieveProdBetween; ring
  have hWB : rosserSum false D_B' (oddPrimesListBetween y₀ z') =
      sieveProdBetween y₀ z' - rosserErrMinus D_B' (oddPrimesListBetween y₀ z') := by
    unfold rosserErrMinus sieveProdBetween; ring
  have hstepA := (hstep1 z' hz' D_A' hDA_D₁ hDA_z').1
  have hstepB := (hstep1 z' hz' D_B' hDB_D₁ hDB_z').2 hsB
  have hprod_eq : sieveProd y₀ * sieveProdBetween y₀ z' = sieveProd z' := by
    have hbet : sieveProdBetween y₀ z' =
        ∏ q ∈ oddPrimesBetween y₀ z', (1 - (rho q : ℝ) / (q : ℝ)) := by
      have hlist_prod : ∀ l : List ℕ, l.Nodup →
          sieveProdList l = ∏ q ∈ l.toFinset, (1 - (rho q : ℝ) / (q : ℝ)) := by
        intro l
        induction l with
        | nil => intro _; simp [sieveProdList]
        | cons a rest ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [sieveProdList_cons, ih hnd.2, List.toFinset_cons,
            Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1)]
      unfold sieveProdBetween
      rw [hlist_prod _ (oddPrimesListBetween_nodup y₀ z')]
      have htoF : (oddPrimesListBetween y₀ z').toFinset = oddPrimesBetween y₀ z' := by
        unfold oddPrimesListBetween; exact Finset.sort_toFinset _ _
      rw [htoF]
    have hbet_eq : sieveProdBetween y₀ z' = sieveProd z' / sieveProd y₀ := by
      rw [hbet]
      have hsdiff : oddPrimesBetween y₀ z' = oddPrimesLt z' \ oddPrimesLt y₀ := by
        ext q
        simp only [oddPrimesBetween, oddPrimesLt, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨hpr, h3⟩⟩; exact ⟨⟨⟨h3, h2⟩, hpr⟩, fun h => by omega⟩
        · rintro ⟨⟨⟨h3, h2⟩, hpr⟩, hnot⟩
          have hge : y₀ ≤ q := by
            by_contra hlt; push_neg at hlt
            exact hnot ⟨⟨h3, by omega⟩, hpr⟩
          exact ⟨⟨hge, h2⟩, ⟨hpr, h3⟩⟩
      rw [hsdiff]
      have hpos_y0 : 0 < sieveProd y₀ := sieveProd_pos y₀
      have hmul : (∏ q ∈ oddPrimesLt z' \ oddPrimesLt y₀, (1 - (rho q : ℝ) / (q : ℝ))) *
          sieveProd y₀ = sieveProd z' := by
        unfold sieveProd
        rw [Finset.prod_sdiff (by
          intro q hq; simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
          exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩)]
      exact eq_div_of_mul_eq hpos_y0.ne' hmul
    rw [hbet_eq, mul_div_cancel₀ _ (sieveProd_pos y₀).ne']
  have hmain_diff :
      M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ * rosserSum true D_A' (oddPrimesListBetween y₀ z') -
      M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ * rosserSum false D_B' (oddPrimesListBetween y₀ z') ≤
      M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd z' *
        (U_plus_1 (Real.log (D_A' : ℝ) / Real.log (z' : ℝ)) +
         U_minus_1 (Real.log (D_B' : ℝ) / Real.log (z' : ℝ))) := by
    rw [hWA, hWB]
    have hfac : (0 : ℝ) ≤ M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ := by
      have : 0 < sieveProd y₀ := sieveProd_pos y₀
      positivity
    calc M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ *
            (sieveProdBetween y₀ z' + rosserErrPlus D_A' (oddPrimesListBetween y₀ z')) -
          M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ *
            (sieveProdBetween y₀ z' - rosserErrMinus D_B' (oddPrimesListBetween y₀ z'))
        = M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ *
            (rosserErrPlus D_A' (oddPrimesListBetween y₀ z') +
             rosserErrMinus D_B' (oddPrimesListBetween y₀ z')) := by ring
      _ ≤ M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ *
            (U_plus_1 (Real.log (D_A' : ℝ) / Real.log (z' : ℝ)) * sieveProdBetween y₀ z' +
             U_minus_1 (Real.log (D_B' : ℝ) / Real.log (z' : ℝ)) * sieveProdBetween y₀ z') :=
          mul_le_mul_of_nonneg_left (add_le_add hstepA hstepB) hfac
      _ = M_X * ((rho p : ℝ) / (p : ℝ)) * (sieveProd y₀ * sieveProdBetween y₀ z') *
            (U_plus_1 (Real.log (D_A' : ℝ) / Real.log (z' : ℝ)) +
             U_minus_1 (Real.log (D_B' : ℝ) / Real.log (z' : ℝ))) := by ring
      _ = _ := by rw [hprod_eq]
  have herrA := shiftedTypeIErr_zero_at_p (X := X) (D_p := D_A) hp hp3 f_A M_X
  have herrB := shiftedTypeIErr_zero_at_p (X := X) (D_p := D_B) hp hp3 f_B M_X
  rw [abs_of_nonneg (hA_nn p)] at herrA
  rw [abs_of_nonneg (hB_nn p)] at herrB
  linarith

/-- Pointwise shifted-sieve difference bound for a single prime `p` with small `2 <= z' <= y₁ <= p`. -/
lemma shifted_diff_single_prime_small {X p y₁ z' D_A D_B : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hy₁ : 3 ≤ y₁) (hz'2 : 2 ≤ z') (hz' : z' ≤ y₁) (hy₁p : y₁ ≤ p)
    (hDA_P₁ : (oddPrimesList y₁).prod ≤ D_A) (hDB_P₁ : (oddPrimesList y₁).prod ≤ D_B)
    (f_A f_B : ℕ → ℝ) (hA_nn : ∀ n, 0 ≤ f_A n) (hB_nn : ∀ n, 0 ≤ f_B n)
    (hA_even : ∀ n, 2 ∣ n → f_A n = 0) (hB_even : ∀ n, 2 ∣ n → f_B n = 0)
    (M_X : ℝ) :
    (∑ m ∈ siftSet (X / p) z', f_A (p * m)) - (∑ m ∈ siftSet (X / p) z', f_B (p * m)) ≤
      shiftedTypeIErr X p D_A f_A M_X + shiftedTypeIErr X p D_B f_B M_X + f_A p + f_B p := by
  classical
  set fA' : ℕ → ℝ := fun n => if n = p then 0 else f_A n
  set fB' : ℕ → ℝ := fun n => if n = p then 0 else f_B n
  have hA'_eq : (∑ m ∈ siftSet (X / p) z', f_A (p * m)) = ∑ m ∈ siftSet (X / p) z', fA' (p * m) := by
    apply Finset.sum_congr rfl; intro m hm
    have hm2 : 2 ≤ m := by
      simp only [siftSet, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1.1
    have hne : p * m ≠ p := by nlinarith
    dsimp only [fA']; rw [if_neg hne]
  have hB'_eq : (∑ m ∈ siftSet (X / p) z', f_B (p * m)) = ∑ m ∈ siftSet (X / p) z', fB' (p * m) := by
    apply Finset.sum_congr rfl; intro m hm
    have hm2 : 2 ≤ m := by
      simp only [siftSet, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1.1
    have hne : p * m ≠ p := by nlinarith
    dsimp only [fB']; rw [if_neg hne]
  rw [hA'_eq, hB'_eq]
  have hA'_ev : ∀ n, 2 ∣ n → fA' n = 0 := fun n hn => by
    dsimp only [fA']; split_ifs <;> [rfl; exact hA_even n hn]
  have hB'_ev : ∀ n, 2 ∣ n → fB' n = 0 := fun n hn => by
    dsimp only [fB']; split_ifs <;> [rfl; exact hB_even n hn]
  have hA'_p : fA' p = 0 := by dsimp only [fA']; rw [if_pos rfl]
  have hB'_p : fB' p = 0 := by dsimp only [fB']; rw [if_pos rfl]
  have hex := exact_sieve_shifted_diff (X := X) hp hp3 hy₁ hz'2 hz' hy₁p fA' fB' hA'_ev hB'_ev hA'_p hB'_p M_X
  have hmA := shiftedTypeIErr_mono (X := X) (p := p) hDA_P₁ fA' M_X
  have hmB := shiftedTypeIErr_mono (X := X) (p := p) hDB_P₁ fB' M_X
  have herrA := shiftedTypeIErr_zero_at_p (X := X) (D_p := D_A) hp hp3 f_A M_X
  have herrB := shiftedTypeIErr_zero_at_p (X := X) (D_p := D_B) hp hp3 f_B M_X
  rw [abs_of_nonneg (hA_nn p)] at herrA
  rw [abs_of_nonneg (hB_nn p)] at herrB
  linarith

end ShiftedPointwiseHelpers

section AsymptoticFloorHelpers

/-- Elementary threshold: for any `c > 0` and `α > 0`, `X ^ α >= c` for all sufficiently large `X`. -/
lemma exists_rpow_ge (c α : ℝ) (hα : 0 < α) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c ≤ (X : ℝ) ^ α := by
  set M : ℝ := max 1 (max c 1) ^ (1 / α)
  refine ⟨Nat.ceil M + 1, fun X hX => ?_⟩
  have hXM : M ≤ (X : ℝ) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : Nat.ceil M ≤ X)
    linarith
  have hM_nn : 0 ≤ M := by positivity
  have hpow := Real.rpow_le_rpow hM_nn hXM hα.le
  have hMpow : M ^ α = max 1 (max c 1) := by
    dsimp only [M]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [hMpow] at hpow
  exact (le_max_left c 1).trans ((le_max_right 1 (max c 1)).trans hpow)

/-- Elementary threshold: for any `C > 0` and `β > 0`, `C * X ^ (-β) <= eps` for all large `X`. -/
lemma exists_neg_rpow_le (C β eps : ℝ) (hβ : 0 < β) (heps : 0 < eps) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C * (X : ℝ) ^ (-β) ≤ eps := by
  obtain ⟨X₁, hX₁⟩ := exists_rpow_ge ((max C 1) / eps) β hβ
  refine ⟨max 2 X₁, le_max_left _ _, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hpow := hX₁ X (le_trans (le_max_right _ _) hX)
  rw [Real.rpow_neg hXpos.le, ← div_eq_mul_inv]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hXpos β)]
  rw [div_le_iff₀ heps] at hpow
  have hC : C ≤ max C 1 := le_max_left _ _
  linarith

/-- Elementary threshold: for any `C > 0` and `eps > 0`, `C <= eps * Real.log X` for all large `X`. -/
lemma exists_const_le_mul_log (C eps : ℝ) (heps : 0 < eps) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C ≤ eps * Real.log (X : ℝ) := by
  set M : ℝ := Real.exp (max C 0 / eps)
  refine ⟨max 2 (Nat.ceil M + 1), le_max_left _ _, fun X hX => ?_⟩
  have hXM : M ≤ (X : ℝ) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M : ℝ) ≤ (X : ℝ) := by
      have : Nat.ceil M + 1 ≤ X := le_trans (le_max_right _ _) hX
      exact_mod_cast (by omega : Nat.ceil M ≤ X)
    linarith
  have hlog : max C 0 / eps ≤ Real.log (X : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hXM
    rwa [Real.log_exp] at h
  have hmul := mul_le_mul_of_nonneg_left hlog heps.le
  rw [mul_div_cancel₀ _ heps.ne'] at hmul
  exact (le_max_left C 0).trans hmul

/-- Helper: `log (Nat.floor (X ^ α))` is within `log 2` of `α * log X`. -/
lemma log_floor_rpow_bounds {X : ℕ} {α : ℝ} (hX2 : 2 ≤ X) (_hα : 0 < α)
    (hbig : (2 : ℝ) ≤ (X : ℝ) ^ α) :
    α * Real.log (X : ℝ) - Real.log 2 ≤ Real.log ((Nat.floor ((X : ℝ) ^ α) : ℕ) : ℝ) ∧
    Real.log ((Nat.floor ((X : ℝ) ^ α) : ℕ) : ℝ) ≤ α * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hfl_le : ((Nat.floor ((X : ℝ) ^ α) : ℕ) : ℝ) ≤ (X : ℝ) ^ α :=
    Nat.floor_le (by positivity)
  have hfl_ge : (X : ℝ) ^ α / 2 ≤ ((Nat.floor ((X : ℝ) ^ α) : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ α)
    linarith
  have hfl_pos : (0 : ℝ) < ((Nat.floor ((X : ℝ) ^ α) : ℕ) : ℝ) := by linarith
  constructor
  · have h := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ) ^ α / 2) hfl_ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at h
    exact h
  · have h := Real.log_le_log hfl_pos hfl_le
    rwa [Real.log_rpow hXpos] at h

/-- For `s >= 40`, `s * U_exp s <= 1 / 5000`. -/
lemma mul_U_exp_le_of_ge_40 {s : ℝ} (hs : 40 ≤ s) :
    s * U_exp s ≤ 1 / 5000 := by
  have h1 := U_exp_le_poly8 (by linarith : 0 ≤ s)
  have hbase : (7 / 5 * s) / 8 ≤
      1 + (7 / 5 * s) / 8 + ((7 / 5 * s) / 8) ^ 2 / 2 + ((7 / 5 * s) / 8) ^ 3 / 6 := by
    have : 0 ≤ ((7 / 5 * s) / 8) ^ 2 / 2 := by positivity
    have : 0 ≤ ((7 / 5 * s) / 8) ^ 3 / 6 := by positivity
    linarith
  have hpos : (0 : ℝ) < (7 / 5 * s) / 8 := by linarith
  have hpow8 : ((7 / 5 * s) / 8) ^ 8 ≤
      (1 + (7 / 5 * s) / 8 + ((7 / 5 * s) / 8) ^ 2 / 2 + ((7 / 5 * s) / 8) ^ 3 / 6) ^ 8 :=
    pow_le_pow_left₀ hpos.le hbase 8
  have hU : U_exp s ≤ 26 / ((7 / 5 * s) / 8) ^ 8 :=
    h1.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 8) hpow8)
  have hmul : s * U_exp s ≤ s * (26 / ((7 / 5 * s) / 8) ^ 8) :=
    mul_le_mul_of_nonneg_left hU (by linarith)
  refine hmul.trans ?_
  have hs_pos : (0 : ℝ) < s := by linarith
  have hpow7 : (40 : ℝ) ^ 7 ≤ s ^ 7 := pow_le_pow_left₀ (by norm_num) hs 7
  have heq : s * (26 / ((7 / 5 * s) / 8) ^ 8) = 26 * (40 / 7 : ℝ) ^ 8 / s ^ 7 := by
    field_simp [hs_pos.ne']
    ring
  rw [heq, div_le_iff₀ (pow_pos hs_pos 7)]
  have hnum : 26 * (40 / 7 : ℝ) ^ 8 ≤ (1 / 5000 : ℝ) * (40 : ℝ) ^ 7 := by norm_num
  have hscale : (1 / 5000 : ℝ) * (40 : ℝ) ^ 7 ≤ (1 / 5000 : ℝ) * s ^ 7 :=
    mul_le_mul_of_nonneg_left hpow7 (by norm_num)
  linarith

/-- Splitting a sum over `[a_0, a_k - 1]` along a contiguous panel chain. -/
lemma sum_Icc_panelChain {X : ℕ} (hX : 1 ≤ X) (g : ℕ → ℝ) :
    ∀ (lo : ℕ) (L : List (ℕ × ℕ × ℕ)) (hi : ℕ),
      panelChain lo L hi = true →
      (∀ t ∈ L, t.1 < t.2.1) →
      (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((hi : ℝ) / 4000)) - 1)).filter Nat.Prime, g p) =
        (L.map (fun t =>
          ∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((t.1 : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((t.2.1 : ℝ) / 4000)) - 1)).filter Nat.Prime, g p)).sum := by
  intro lo L
  induction L generalizing lo with
  | nil =>
      intro hi hch _
      simp only [panelChain, decide_eq_true_eq] at hch
      subst hch
      have hemp : Finset.Icc (Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)))
          (Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)) - 1) = ∅ := by
        ext p; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        have h1 : 1 ≤ Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)) :=
          Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hX) (by positivity))
        omega
      rw [hemp, Finset.filter_empty, Finset.sum_empty, List.map_nil, List.sum_nil]
  | cons t rest ih =>
      rcases t with ⟨a, b, c⟩
      intro hi hch hlt
      simp only [panelChain, Bool.and_eq_true, decide_eq_true_eq] at hch
      rcases hch with ⟨rfl, hch_rest⟩
      have hab : lo < b := hlt (lo, b, c) List.mem_cons_self
      have hrest_lt : ∀ t' ∈ rest, t'.1 < t'.2.1 := fun t' ht' => hlt t' (List.mem_cons_of_mem _ ht')
      have hb_le_hi : b ≤ hi := by
        have hgen : ∀ (u : ℕ) (M : List (ℕ × ℕ × ℕ)) (v : ℕ),
            panelChain u M v = true → (∀ t' ∈ M, t'.1 < t'.2.1) → u ≤ v := by
          intro u M; induction M generalizing u with
          | nil => intro v h _; simp only [panelChain, decide_eq_true_eq] at h; omega
          | cons hd tl ih2 =>
              rcases hd with ⟨a', b', _⟩
              intro v h hlt2
              simp only [panelChain, Bool.and_eq_true, decide_eq_true_eq] at h
              have h1 : a' < b' := hlt2 (a', b', _) List.mem_cons_self
              have h2 := ih2 b' v h.2 (fun t' ht' => hlt2 t' (List.mem_cons_of_mem _ ht'))
              omega
        exact hgen b rest hi hch_rest hrest_lt
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have hfa_ge1 : 1 ≤ Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)) :=
        Nat.le_floor (Real.one_le_rpow hX1 (by positivity))
      have hfa_le_fb : Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)) ≤ Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1
          (div_le_div_of_nonneg_right (by exact_mod_cast hab.le) (by norm_num)))
      have hfb_le_fhi : Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) ≤ Nat.floor ((X : ℝ) ^ ((hi : ℝ) / 4000)) :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1
          (div_le_div_of_nonneg_right (by exact_mod_cast hb_le_hi) (by norm_num)))
      have hunion :
          (Finset.Icc (Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((hi : ℝ) / 4000)) - 1)).filter Nat.Prime =
          (Finset.Icc (Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) - 1)).filter Nat.Prime ∪
          (Finset.Icc (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((hi : ℝ) / 4000)) - 1)).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpb : p < Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000))
          · exact Or.inl ⟨⟨h1, by omega⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, by omega⟩, hp⟩
          · exact ⟨⟨by omega, h2⟩, hp⟩
      have hdisj : Disjoint
          ((Finset.Icc (Nat.floor ((X : ℝ) ^ ((lo : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) - 1)).filter Nat.Prime)
          ((Finset.Icc (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((hi : ℝ) / 4000)) - 1)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
        omega
      rw [hunion, Finset.sum_union hdisj, List.map_cons, List.sum_cons, ih b hi hch_rest hrest_lt]

end AsymptoticFloorHelpers

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Harman Term 3 Shifted-Sieve Difference Bound

Main theorem `harman_T3_sift_diff_bound`: bounds the Term 3 sifted difference
over `[X^(1/100), X^(2505/10000) - 1]` by `(85/100) * sieveProd (sqrt X + 1) * M_X`
plus the Type I error sums at levels `D_A = floor(X^(56/100))` and
`D_B = floor(X^(498/1000))` and the diagonal prime sum.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section Helpers

/-- Main-term upper bound contribution of a single prime `p` in Harman Term 3. -/
private noncomputable def t3MainTerm (y₂ P₀ z₂ D_A D_B : ℕ) (M_X : ℝ) (p : ℕ) : ℝ :=
  let z' := max 2 (min p (z₂ / p))
  if y₂ ≤ z' then
    M_X * ((rho p : ℝ) / (p : ℝ)) * sieveProd z' *
      (U_plus_1 (Real.log (((D_A / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ)) +
       U_minus_1 (Real.log (((D_B / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ)))
  else 0

private lemma min_p_div_le_sqrt (z₂ p : ℕ) (hp : 0 < p) : min p (z₂ / p) ≤ Nat.sqrt z₂ := by
  by_cases h : p ≤ Nat.sqrt z₂
  · exact (min_le_left _ _).trans h
  · refine (min_le_right _ _).trans ?_
    rw [Nat.div_le_iff_le_mul_add_pred hp]
    have hsq : z₂ < (Nat.sqrt z₂ + 1) * (Nat.sqrt z₂ + 1) := Nat.lt_succ_sqrt z₂
    have h1 : Nat.sqrt z₂ + 1 ≤ p := by omega
    have hmul : (Nat.sqrt z₂ + 1) * (Nat.sqrt z₂ + 1) ≤ (Nat.sqrt z₂ + 1) * p :=
      Nat.mul_le_mul_left _ h1
    have hadd : (Nat.sqrt z₂ + 1) * p = p * Nat.sqrt z₂ + p := by ring
    have hlt' : z₂ < p * Nat.sqrt z₂ + p := lt_of_lt_of_le hsq (hmul.trans_eq hadd)
    omega

private lemma z2_le_sqrt_X {X z₂ : ℕ} (hX : 1 ≤ X)
    (hz2 : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000))) : z₂ ≤ Nat.sqrt X := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  rw [Nat.le_sqrt, hz2]
  have hfl : (Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)) : ℝ) ≤ (X : ℝ) ^ ((1002 : ℝ) / 4000) :=
    Nat.floor_le (by positivity)
  have hsq : ((Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)) *
      Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)) : ℕ) : ℝ) ≤ (X : ℝ) := by
    push_cast
    calc (Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)) : ℝ) *
          (Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)) : ℝ)
        ≤ (X : ℝ) ^ ((1002 : ℝ) / 4000) * (X : ℝ) ^ ((1002 : ℝ) / 4000) :=
          mul_le_mul hfl hfl (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ ((2004 : ℝ) / 4000) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  exact_mod_cast hsq

private lemma log_div_div_ge {D p P₀ D₁ : ℕ}
    (hD : 0 < D) (hp : 0 < p) (hP₀ : 0 < P₀) (hD1 : 2 ≤ D₁)
    (hD1_le : D₁ ≤ (D / p) / P₀) :
    Real.log (D : ℝ) - Real.log 4 - Real.log (p : ℝ) - Real.log (P₀ : ℝ) ≤
      Real.log (((D / p) / P₀ : ℕ) : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast hP₀
  have hdiv_ge : (D : ℝ) / (4 * (p : ℝ) * (P₀ : ℝ)) ≤ (((D / p) / P₀ : ℕ) : ℝ) := by
    have h1 : (D : ℝ) / (p : ℝ) / 2 ≤ ((D / p : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((D : ℝ) / (p : ℝ))
      rw [Nat.floor_div_eq_div] at hlt
      have h2 : (2 : ℝ) ≤ ((D / p : ℕ) : ℝ) := by
        have : (D / p) / P₀ ≤ D / p := Nat.div_le_self _ _
        exact_mod_cast (by omega : 2 ≤ D / p)
      linarith
    have h2 : ((D / p : ℕ) : ℝ) / (P₀ : ℝ) / 2 ≤ (((D / p) / P₀ : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one (((D / p : ℕ) : ℝ) / (P₀ : ℝ))
      rw [Nat.floor_div_eq_div] at hlt
      have h3 : (2 : ℝ) ≤ (((D / p) / P₀ : ℕ) : ℝ) := by
        exact_mod_cast (le_trans hD1 hD1_le)
      linarith
    have h3 : (D : ℝ) / (4 * (p : ℝ) * (P₀ : ℝ)) =
        ((D : ℝ) / (p : ℝ) / 2) / (P₀ : ℝ) / 2 := by ring
    rw [h3]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity))
      (by norm_num)).trans h2
  have hlog_ge := Real.log_le_log (by positivity) hdiv_ge
  rw [Real.log_div hD_pos.ne' (by positivity),
    Real.log_mul (by positivity) hP₀_pos.ne',
    Real.log_mul (by norm_num) hp_pos.ne'] at hlog_ge
  linarith

private lemma U_plus_1_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ U_plus_1 s := by
  unfold U_plus_1
  split_ifs with h
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_min (by unfold U_exp; positivity) (by unfold U_exp; positivity)

private lemma U_minus_1_nonneg {s : ℝ} (hs : 2001 / 1000 < s) : 0 ≤ U_minus_1 s := by
  unfold U_minus_1
  split_ifs with h
  · refine le_min (by unfold U_exp; positivity) ?_
    have hsm_pos : 0 < s - 1001 / 1000 := by linarith
    have hinv := Real.one_sub_inv_le_log_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hsm_pos)
    rw [inv_div] at hinv
    have ht1 : 0 ≤ (2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) :=
      mul_nonneg (by norm_num) (div_nonneg (by linarith) hsm_pos.le)
    have ht2 : 0 ≤ ((1002 / 1000 : ℝ) / s) *
        ((21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)) + 291 / 1000) :=
      mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  · exact le_min (by unfold U_exp; positivity) (by unfold U_exp; positivity)

/-- Step A1: Verify `z' <= (D_B / p) / P₀` and `2001/1000 < log((D_B / p) / P₀) / log z'`. -/
private lemma t3_pointwise_z'_and_sB {X y₂ P₀ D₁ z₂ D_B p : ℕ}
    (hX100k : 100000 ≤ X) (hy₂ : 3 ≤ y₂) (hD₁_big : 2 ≤ D₁) (hP₀_pos : 0 < P₀)
    (hz2_eq : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)))
    (hDB_eq : D_B = Nat.floor ((X : ℝ) ^ ((498 : ℝ) / 1000)))
    (hp_pos : 0 < p) (hpz2 : p < z₂) (hzy : y₂ ≤ max 2 (min p (z₂ / p)))
    (hD1_le_DB' : D₁ ≤ (D_B / p) / P₀)
    (hX_y1_le_pow : ∀ α : ℝ, (22 : ℝ) / 4000 ≤ α → 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ α)
    (hXlog' : Real.log (P₀ : ℝ) + Real.log 16 + 10 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ))
    (hlog_z2 : ((1002 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z₂ : ℝ) ∧
      Real.log (z₂ : ℝ) ≤ ((1002 : ℝ) / 4000) * Real.log (X : ℝ))
    (hlog_DB : ((498 : ℝ) / 1000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_B : ℝ) ∧
      Real.log (D_B : ℝ) ≤ ((498 : ℝ) / 1000) * Real.log (X : ℝ)) :
    let z' := max 2 (min p (z₂ / p))
    z' ≤ (D_B / p) / P₀ ∧
      2001 / 1000 < Real.log (((D_B / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ) := by
  intro z'
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hz'_le_sqrtz2 : z' ≤ Nat.sqrt z₂ + 1 := by
    have hmin := min_p_div_le_sqrt z₂ p hp_pos
    have : 1 ≤ Nat.sqrt z₂ := Nat.le_sqrt.mpr (by omega)
    exact max_le (by omega) (hmin.trans (Nat.le_succ _))
  have hsq_le : ((Nat.sqrt z₂ + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((501 : ℝ) / 4000) := by
    have h1 : (Nat.sqrt z₂ : ℝ) ≤ Real.sqrt (z₂ : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le z₂
    have hz2R : (z₂ : ℝ) ≤ (X : ℝ) ^ ((1002 : ℝ) / 4000) := by
      rw [hz2_eq]; exact Nat.floor_le (by positivity)
    have h2 : Real.sqrt (z₂ : ℝ) ≤ (X : ℝ) ^ ((501 : ℝ) / 4000) := by
      rw [Real.sqrt_eq_rpow]
      calc (z₂ : ℝ) ^ ((1 : ℝ) / 2)
          ≤ ((X : ℝ) ^ ((1002 : ℝ) / 4000)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hz2R (by norm_num)
        _ = (X : ℝ) ^ ((501 : ℝ) / 4000) := by
            rw [← Real.rpow_mul hXpos.le]; congr 1; norm_num
    have h3 : (1 : ℝ) ≤ (X : ℝ) ^ ((501 : ℝ) / 4000) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    push_cast; linarith
  have hP₀_le : (P₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := by
    have h := Real.exp_le_exp.mpr (show Real.log (P₀ : ℝ) ≤ Real.log (X : ℝ) * (1 / 1000 : ℝ) by
      have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      linarith)
    rw [Real.exp_log (by exact_mod_cast hP₀_pos), ← Real.rpow_def_of_pos hXpos] at h
    exact h
  have hDBp_ge : (X : ℝ) ^ ((24 : ℝ) / 100) / 2 ≤ ((D_B / p : ℕ) : ℝ) := by
    have hp_le : (p : ℝ) ≤ (X : ℝ) ^ ((1002 : ℝ) / 4000) :=
      (by exact_mod_cast hpz2.le : (p : ℝ) ≤ (z₂ : ℝ)).trans
        (by rw [hz2_eq]; exact Nat.floor_le (by positivity))
    have hDB_ge : (X : ℝ) ^ ((498 : ℝ) / 1000) / 2 ≤ (D_B : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((498 : ℝ) / 1000))
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((498 : ℝ) / 1000) := by
        have := hX_y1_le_pow ((498 : ℝ) / 1000) (by norm_num); linarith
      rw [hDB_eq]; linarith
    have hdiv_ge : (D_B : ℝ) / (p : ℝ) - 1 ≤ ((D_B / p : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((D_B : ℝ) / (p : ℝ))
      rw [Nat.floor_div_eq_div] at this; linarith
    have hq : (X : ℝ) ^ ((24 : ℝ) / 100) ≤ (D_B : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp_pos)]
      have h1 : (X : ℝ) ^ ((24 : ℝ) / 100) * (p : ℝ) ≤
          (X : ℝ) ^ ((24 : ℝ) / 100) * (X : ℝ) ^ ((1002 : ℝ) / 4000) :=
        mul_le_mul_of_nonneg_left hp_le (by positivity)
      have h2 : 2 * ((X : ℝ) ^ ((24 : ℝ) / 100) * (X : ℝ) ^ ((1002 : ℝ) / 4000)) ≤
          (X : ℝ) ^ ((498 : ℝ) / 1000) := by
        rw [← Real.rpow_add hXpos]
        have h3 : (2 : ℝ) ≤ (X : ℝ) ^ ((75 : ℝ) / 10000) := by
          have := hX_y1_le_pow ((75 : ℝ) / 10000) (by norm_num); linarith
        have h4 := mul_le_mul_of_nonneg_right h3
          (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((24 : ℝ) / 100 + (1002 : ℝ) / 4000))
        rw [← Real.rpow_add hXpos] at h4
        exact h4.trans (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
      linarith
    have hbig2 : (2 : ℝ) ≤ (X : ℝ) ^ ((24 : ℝ) / 100) := by
      have := hX_y1_le_pow ((24 : ℝ) / 100) (by norm_num); linarith
    linarith
  have hz'_le_DB' : z' ≤ (D_B / p) / P₀ := by
    have h1 := mul_le_mul hsq_le hP₀_le (by positivity) (by positivity)
    have h2 : 2 * (X : ℝ) ^ ((501 : ℝ) / 4000) * (X : ℝ) ^ ((1 : ℝ) / 1000) ≤
        (X : ℝ) ^ ((24 : ℝ) / 100) / 2 := by
      rw [mul_assoc, ← Real.rpow_add hXpos]
      have h4 : (4 : ℝ) ≤ (X : ℝ) ^ ((10 : ℝ) / 100) := by
        have := hX_y1_le_pow ((10 : ℝ) / 100) (by norm_num); linarith
      have h5 := mul_le_mul_of_nonneg_right h4
        (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((501 : ℝ) / 4000 + (1 : ℝ) / 1000))
      rw [← Real.rpow_add hXpos] at h5
      have h6 : (X : ℝ) ^ ((10 : ℝ) / 100 + ((501 : ℝ) / 4000 + (1 : ℝ) / 1000)) ≤
          (X : ℝ) ^ ((24 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      linarith
    have hDB_big : (Nat.sqrt z₂ + 1) * P₀ ≤ D_B / p := by
      exact_mod_cast (by linarith : ((Nat.sqrt z₂ + 1 : ℕ) : ℝ) * (P₀ : ℝ) ≤ ((D_B / p : ℕ) : ℝ))
    exact hz'_le_sqrtz2.trans ((Nat.le_div_iff_mul_le hP₀_pos).mpr hDB_big)
  refine ⟨hz'_le_DB', ?_⟩
  have hlogz'_pos : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
  rw [lt_div_iff₀ hlogz'_pos]
  have hlog_z'_le : Real.log (z' : ℝ) ≤ ((501 : ℝ) / 4000 + 1 / 100000) * Real.log (X : ℝ) := by
    have hz'_le : (z' : ℝ) ≤ 2 * (X : ℝ) ^ ((501 : ℝ) / 4000) :=
      (by exact_mod_cast hz'_le_sqrtz2 : (z' : ℝ) ≤ ((Nat.sqrt z₂ + 1 : ℕ) : ℝ)).trans hsq_le
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < z')) hz'_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at h
    have hlog2_le : Real.log 2 ≤ (1 / 100000 : ℝ) * Real.log (X : ℝ) := by
      have h0 : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hP₀_pos)
      have h216 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    linarith
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hz'_posR : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast (by omega : 0 < z')
  have hpz'_le : p * z' ≤ z₂ := by
    have hz'_eq : z' = min p (z₂ / p) := max_eq_right (by omega)
    rw [hz'_eq]
    exact (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le z₂ p)
  have hlog_pz' : Real.log (p : ℝ) + Real.log (z' : ℝ) ≤ (1002 : ℝ) / 4000 * Real.log (X : ℝ) := by
    rw [← Real.log_mul hp_posR.ne' hz'_posR.ne', ← Nat.cast_mul]
    exact (Real.log_le_log (by exact_mod_cast Nat.mul_pos hp_pos (by omega : 0 < z'))
      (by exact_mod_cast hpz'_le)).trans hlog_z2.2
  have hDB_posN : 0 < D_B := by
    have : z₂ ≤ D_B := by
      rw [hz2_eq, hDB_eq]
      exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
    omega
  have hlog_ge := log_div_div_ge hDB_posN hp_pos hP₀_pos hD₁_big hD1_le_DB'
  have hlog_err : Real.log 2 + Real.log 4 + Real.log (P₀ : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (X : ℝ) := by
    have h24 : Real.log 2 + Real.log 4 ≤ Real.log 16 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  linarith [hlog_DB.1]

/-- Step A: Pointwise shifted-sieve bound for a single prime `p` in `[z₁, z₂ - 1]`. -/
private lemma t3_pointwise_bound {X y₀ y₁ y₂ D₁ z₁ z₂ D_A D_B : ℕ}
    (hX100k : 100000 ≤ X) (hy₀_big : 1000000 ≤ y₀) (hy₀₁ : y₀ ≤ y₁) (hy₁₂ : y₁ ≤ y₂)
    (hD₁_big : 1000000 ≤ D₁) (hP₀_pos : 0 < (oddPrimesList y₀).prod)
    (hz1_ge_y2 : y₂ ≤ z₁)
    (hz2_eq : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)))
    (hDB_eq : D_B = Nat.floor ((X : ℝ) ^ ((498 : ℝ) / 1000)))
    (hDB_le_DA : D_B ≤ D_A) (hz1_le_z2 : z₁ ≤ z₂)
    (hX_y1_le_pow : ∀ α : ℝ, (22 : ℝ) / 4000 ≤ α → 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ α)
    (hXlog' : Real.log ((oddPrimesList y₀).prod : ℝ) + Real.log 16 + 10 ≤
      (1 / 50000000 : ℝ) * Real.log (X : ℝ))
    (hlog_z2 : ((1002 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z₂ : ℝ) ∧
      Real.log (z₂ : ℝ) ≤ ((1002 : ℝ) / 4000) * Real.log (X : ℝ))
    (hlog_DB : ((498 : ℝ) / 1000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_B : ℝ) ∧
      Real.log (D_B : ℝ) ≤ ((498 : ℝ) / 1000) * Real.log (X : ℝ))
    (hDA_div_ge : ∀ p : ℕ, p < z₂ → 1 ≤ p →
      (oddPrimesList y₂).prod ≤ D_B / p ∧ (oddPrimesList y₀).prod * D₁ ≤ D_B / p ∧
      (oddPrimesList y₀).prod ≤ D_B / p)
    (hstep1 : ∀ z : ℕ, y₁ ≤ z → ∀ D : ℕ, D₁ ≤ D → z ≤ D →
      rosserErrPlus D (oddPrimesListBetween y₀ z) ≤
        U_plus_1 (Real.log (D : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z ∧
      (2001 / 1000 < Real.log (D : ℝ) / Real.log (z : ℝ) →
        rosserErrMinus D (oddPrimesListBetween y₀ z) ≤
          U_minus_1 (Real.log (D : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z))
    (f_A f_B : ℕ → ℝ) (M_X : ℝ)
    (hA_nn : ∀ n, 0 ≤ f_A n) (hB_nn : ∀ n, 0 ≤ f_B n)
    (hA_even : ∀ n, 2 ∣ n → f_A n = 0) (hB_even : ∀ n, 2 ∣ n → f_B n = 0)
    (hM_nn : 0 ≤ M_X)
    {p : ℕ} (hp : p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime) :
    (∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m)) -
    (∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m)) ≤
    t3MainTerm y₂ (oddPrimesList y₀).prod z₂ D_A D_B M_X p +
      shiftedTypeIErr X p (D_A / p) f_A M_X + shiftedTypeIErr X p (D_B / p) f_B M_X +
      (f_A p + f_B p) := by
  have hp_mem := Finset.mem_filter.mp hp
  have hpIcc := Finset.mem_Icc.mp hp_mem.1
  have hpr : Nat.Prime p := hp_mem.2
  have hy₂p : y₂ ≤ p := le_trans hz1_ge_y2 hpIcc.1
  have hp3 : 3 ≤ p := by omega
  have hpz2 : p < z₂ := by omega
  have hdivB := hDA_div_ge p hpz2 (by omega)
  have hdivA_P₂ : (oddPrimesList y₂).prod ≤ D_A / p := hdivB.1.trans (Nat.div_le_div_right hDB_le_DA)
  have hdivA_P₀ : (oddPrimesList y₀).prod ≤ D_A / p := hdivB.2.2.trans (Nat.div_le_div_right hDB_le_DA)
  set z' := max 2 (min p (z₂ / p))
  have hz'2 : 2 ≤ z' := le_max_left _ _
  have hz'p : z' ≤ p := max_le hpr.two_le (min_le_left _ _)
  unfold t3MainTerm
  by_cases hzy : y₂ ≤ z'
  · rw [if_pos hzy]
    have hD1_le_DB' : D₁ ≤ (D_B / p) / (oddPrimesList y₀).prod :=
      (Nat.le_div_iff_mul_le hP₀_pos).mpr (by rw [mul_comm]; exact hdivB.2.1)
    have hD1_le_DA' : D₁ ≤ (D_A / p) / (oddPrimesList y₀).prod :=
      hD1_le_DB'.trans (Nat.div_le_div_right (Nat.div_le_div_right hDB_le_DA))
    have ⟨hz'_le_DB', hsB⟩ := t3_pointwise_z'_and_sB hX100k (by omega) (by omega) hP₀_pos
      hz2_eq hDB_eq (by omega) hpz2 hzy hD1_le_DB' hX_y1_le_pow hXlog' hlog_z2 hlog_DB
    have hz'_le_DA' : z' ≤ (D_A / p) / (oddPrimesList y₀).prod :=
      hz'_le_DB'.trans (Nat.div_le_div_right (Nat.div_le_div_right hDB_le_DA))
    have hres := shifted_diff_single_prime (X := X) hpr hp3 (by omega) hy₀₁ (hy₁₂.trans hzy) hz'p
      hdivA_P₀ hdivB.2.2 hD1_le_DA' hD1_le_DB' hz'_le_DA' hz'_le_DB' hsB hstep1
      f_A f_B hA_nn hB_nn hA_even hB_even M_X hM_nn
    linarith
  · rw [if_neg hzy, zero_add]
    have hz'_le_y2 : z' ≤ y₂ := by omega
    have hres := shifted_diff_single_prime_small (X := X) hpr hp3 (by omega) hz'2 hz'_le_y2 hy₂p
      hdivA_P₂ hdivB.1 f_A f_B hA_nn hB_nn hA_even hB_even M_X
    linarith

/-- Step B0: Bounds on `log z'` and `z'` for a prime `p` in panel `[loN, hiN - 1]`. -/
private lemma t3_panel_z'_bounds {X y₂ P₀ z₂ a b p : ℕ}
    (hX100k : 100000 ≤ X) (hy₂ : 1000000 ≤ y₂) (hP₀_pos : 0 < P₀)
    (ha40 : 40 ≤ a) (hab : a < b) (hb980 : b ≤ 980) (hsplit : b ≤ 501 ∨ 501 ≤ a)
    (hz2_eq : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)))
    (hX_y1_le_pow : ∀ α : ℝ, (22 : ℝ) / 4000 ≤ α → 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ α)
    (hXlog' : Real.log (P₀ : ℝ) + Real.log 16 + 10 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ))
    (hlog_z2 : ((1002 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z₂ : ℝ) ∧
      Real.log (z₂ : ℝ) ≤ ((1002 : ℝ) / 4000) * Real.log (X : ℝ))
    (hp : p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((a : ℝ) / 4000)))
      (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) - 1)).filter Nat.Prime)
    (hzy : y₂ ≤ max 2 (min p (z₂ / p))) :
    let z' := max 2 (min p (z₂ / p))
    ((panelZMinQ a b : ℝ) * Real.log (X : ℝ) ≤ Real.log (z' : ℝ) ∧
      Real.log (z' : ℝ) ≤ (panelZMaxQ a b : ℝ) * Real.log (X : ℝ)) ∧
    (X : ℝ) ^ ((22 : ℝ) / 4000) / 4 ≤ (z' : ℝ) ∧
    Real.log (p : ℝ) ≤ ((b : ℝ) / 4000) * Real.log (X : ℝ) ∧
    p < z₂ := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have ha40R : (40 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha40
  have hb40R : (40 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha40.trans hab.le)
  set loN : ℕ := Nat.floor ((X : ℝ) ^ ((a : ℝ) / 4000))
  set hiN : ℕ := Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000))
  have hlo_ge_5 : 5 ≤ loN := Nat.le_floor (by have := hX_y1_le_pow ((a : ℝ) / 4000) (by linarith); linarith)
  have hhi_le_z2 : hiN ≤ z₂ := by
    rw [hz2_eq]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
      (div_le_div_of_nonneg_right (by exact_mod_cast (hb980.trans (by omega : 980 ≤ 1002))) (by norm_num)))
  have hlog_lo : ((a : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (loN : ℝ) ∧
      Real.log (loN : ℝ) ≤ ((a : ℝ) / 4000) * Real.log (X : ℝ) :=
    log_floor_rpow_bounds (X := X) (α := (a : ℝ) / 4000) (by omega) (by positivity)
      (by have := hX_y1_le_pow ((a : ℝ) / 4000) (by linarith); linarith)
  have hlog_hi : ((b : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (hiN : ℝ) ∧
      Real.log (hiN : ℝ) ≤ ((b : ℝ) / 4000) * Real.log (X : ℝ) :=
    log_floor_rpow_bounds (X := X) (α := (b : ℝ) / 4000) (by omega) (by positivity)
      (by have := hX_y1_le_pow ((b : ℝ) / 4000) (by linarith); linarith)
  have hlog2_tiny : Real.log 2 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ) := by
    have h0 : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hP₀_pos)
    have h216 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hp_mem := Finset.mem_filter.mp hp
  have hpIcc := Finset.mem_Icc.mp hp_mem.1
  set z' := max 2 (min p (z₂ / p))
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hz'_posR : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast (by omega : 0 < z')
  have hz2_posR : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
  have hpz2 : p < z₂ := by omega
  have hz'_eq : z' = min p (z₂ / p) := max_eq_right (by omega)
  have hlogp_lo : ((a : ℝ) / 4000 - 1 / 1000000) * Real.log (X : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < loN))
      (by exact_mod_cast hpIcc.1 : (loN : ℝ) ≤ (p : ℝ))
    linarith [hlog_lo.1]
  have hlogp_hi : Real.log (p : ℝ) ≤ ((b : ℝ) / 4000) * Real.log (X : ℝ) :=
    (Real.log_le_log hp_posR (by exact_mod_cast (by omega : p ≤ hiN))).trans hlog_hi.2
  have hlogz'_bounds : (panelZMinQ a b : ℝ) * Real.log (X : ℝ) ≤ Real.log (z' : ℝ) ∧
      Real.log (z' : ℝ) ≤ (panelZMaxQ a b : ℝ) * Real.log (X : ℝ) := by
    rcases hsplit with hb501 | ha501
    · have hp2_le : p * p ≤ z₂ := by
        have hpR : (p : ℝ) ≤ (X : ℝ) ^ ((501 : ℝ) / 4000) :=
          (by exact_mod_cast (by omega : p ≤ hiN) : (p : ℝ) ≤ (hiN : ℝ)).trans
            ((Nat.floor_le (by positivity)).trans
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
                (div_le_div_of_nonneg_right (by exact_mod_cast hb501) (by norm_num))))
        have h2 : ((p * p : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1002 : ℝ) / 4000) := by
          push_cast
          calc (p : ℝ) * (p : ℝ)
              ≤ (X : ℝ) ^ ((501 : ℝ) / 4000) * (X : ℝ) ^ ((501 : ℝ) / 4000) :=
                mul_le_mul hpR hpR (Nat.cast_nonneg _) (by positivity)
            _ = (X : ℝ) ^ ((1002 : ℝ) / 4000) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
        rw [hz2_eq]; exact Nat.le_floor h2
      have hz'_is_p : z' = p := by
        rw [hz'_eq, min_eq_left ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr hp2_le)]
      rw [hz'_is_p]; unfold panelZMinQ panelZMaxQ; rw [if_pos hb501, if_pos hb501]; push_cast
      exact ⟨by linarith, by linarith⟩
    · have hnot501 : ¬ b ≤ 501 := by omega
      unfold panelZMinQ panelZMaxQ; rw [if_neg hnot501, if_neg hnot501]; push_cast
      have hz'_le_div : z' ≤ z₂ / p := by rw [hz'_eq]; exact min_le_right _ _
      have hlog_up : Real.log (z' : ℝ) ≤
          ((1002 : ℝ) / 4000 - (a : ℝ) / 4000 + 1 / 100000) * Real.log (X : ℝ) := by
        have h1 : (z' : ℝ) ≤ (z₂ : ℝ) / (p : ℝ) :=
          (by exact_mod_cast hz'_le_div : (z' : ℝ) ≤ ((z₂ / p : ℕ) : ℝ)).trans Nat.cast_div_le
        have h2 := Real.log_le_log hz'_posR h1
        rw [Real.log_div hz2_posR.ne' hp_posR.ne'] at h2
        linarith [hlog_z2.2]
      have hlog_lo' : ((1002 : ℝ) / 4000 - (b : ℝ) / 4000 - 1 / 100000) * Real.log (X : ℝ) ≤
          Real.log (z' : ℝ) := by
        have hdiv_ge : (z₂ : ℝ) / (2 * (p : ℝ)) ≤ ((z₂ / p : ℕ) : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((z₂ : ℝ) / (p : ℝ))
          rw [Nat.floor_div_eq_div] at hlt
          have h2 : (2 : ℝ) ≤ ((z₂ / p : ℕ) : ℝ) := by
            exact_mod_cast (le_trans (by omega : 2 ≤ y₂) (hzy.trans hz'_le_div))
          have hhalf : (z₂ : ℝ) / (2 * (p : ℝ)) = ((z₂ : ℝ) / (p : ℝ)) / 2 := by ring
          linarith
        have hlog_div_ge : ((1002 : ℝ) / 4000 - (b : ℝ) / 4000 - 1 / 100000) * Real.log (X : ℝ) ≤
            Real.log ((z₂ / p : ℕ) : ℝ) := by
          have h := Real.log_le_log (by positivity) hdiv_ge
          rw [Real.log_div hz2_posR.ne' (by positivity),
            Real.log_mul (by norm_num) hp_posR.ne'] at h
          linarith [hlog_z2.1]
        have hlog_p_ge' : ((1002 : ℝ) / 4000 - (b : ℝ) / 4000 - 1 / 100000) * Real.log (X : ℝ) ≤
            Real.log (p : ℝ) := by
          have h1 : (501 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha501
          have h2 : (501 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha501.trans hab.le)
          nlinarith
        rw [hz'_eq]
        by_cases hle : p ≤ z₂ / p
        · rw [min_eq_left hle]; exact hlog_p_ge'
        · rw [min_eq_right (le_of_not_ge hle)]; exact hlog_div_ge
      exact ⟨hlog_lo', hlog_up⟩
  have hz'_ge_pow : (X : ℝ) ^ ((22 : ℝ) / 4000) / 4 ≤ (z' : ℝ) := by
    have hp_ge : (X : ℝ) ^ ((22 : ℝ) / 4000) / 4 ≤ (p : ℝ) := by
      have hlo_ge : (X : ℝ) ^ ((a : ℝ) / 4000) / 2 ≤ (loN : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((a : ℝ) / 4000))
        have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((a : ℝ) / 4000) := by
          have := hX_y1_le_pow ((a : ℝ) / 4000) (by linarith); linarith
        dsimp only [loN]; linarith
      have hpow : (X : ℝ) ^ ((22 : ℝ) / 4000) ≤ (X : ℝ) ^ ((a : ℝ) / 4000) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
      have hp_lo : (loN : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpIcc.1
      linarith
    have hdiv_ge : (X : ℝ) ^ ((22 : ℝ) / 4000) / 4 ≤ ((z₂ / p : ℕ) : ℝ) := by
      have h1 : (z₂ : ℝ) / (2 * (p : ℝ)) ≤ ((z₂ / p : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((z₂ : ℝ) / (p : ℝ))
        rw [Nat.floor_div_eq_div] at hlt
        have h2 : (2 : ℝ) ≤ ((z₂ / p : ℕ) : ℝ) := by
          have : y₂ ≤ z₂ / p := hzy.trans (by rw [hz'_eq]; exact min_le_right _ _)
          exact_mod_cast (by omega : 2 ≤ z₂ / p)
        have hhalf : (z₂ : ℝ) / (2 * (p : ℝ)) = ((z₂ : ℝ) / (p : ℝ)) / 2 := by ring
        linarith
      have hz2_ge : (X : ℝ) ^ ((1002 : ℝ) / 4000) / 2 ≤ (z₂ : ℝ) := by
        rw [hz2_eq]
        have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((1002 : ℝ) / 4000))
        have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1002 : ℝ) / 4000) := by
          have := hX_y1_le_pow ((1002 : ℝ) / 4000) (by norm_num); linarith
        linarith
      have hp_le : (p : ℝ) ≤ (X : ℝ) ^ ((980 : ℝ) / 4000) :=
        (by exact_mod_cast (by omega : p ≤ hiN) : (p : ℝ) ≤ (hiN : ℝ)).trans
          ((Nat.floor_le (by positivity)).trans
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
              (div_le_div_of_nonneg_right (by exact_mod_cast hb980) (by norm_num))))
      have hq : (X : ℝ) ^ ((22 : ℝ) / 4000) / 4 ≤ (z₂ : ℝ) / (2 * (p : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hmul : (X : ℝ) ^ ((22 : ℝ) / 4000) * (2 * (p : ℝ)) ≤
            2 * ((X : ℝ) ^ ((22 : ℝ) / 4000) * (X : ℝ) ^ ((980 : ℝ) / 4000)) := by
          have := mul_le_mul_of_nonneg_left hp_le (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((22 : ℝ) / 4000))
          linarith
        rw [← Real.rpow_add hXpos] at hmul
        have hadd : (22 : ℝ) / 4000 + (980 : ℝ) / 4000 = (1002 : ℝ) / 4000 := by norm_num
        rw [hadd] at hmul; linarith
      exact hq.trans h1
    rw [hz'_eq]
    by_cases h : p ≤ z₂ / p
    · rw [min_eq_left h]; exact hp_ge
    · rw [min_eq_right (le_of_not_ge h)]; exact hdiv_ge
  exact ⟨hlogz'_bounds, hz'_ge_pow, hlogp_hi, hpz2⟩

/-- Step B1: Pointwise bound on `t3MainTerm` for a single prime `p` in panel `[loN, hiN - 1]`. -/
private lemma t3_panel_pointwise {X y₂ P₀ D₁ z₂ D_A D_B a b c p : ℕ} {C_mert M_X : ℝ}
    (hX100k : 100000 ≤ X) (hy₂ : 1000000 ≤ y₂) (hD₁_big : 2 ≤ D₁) (hP₀_pos : 0 < P₀)
    (hCmert_pos : 0 < C_mert) (hM_nn : 0 ≤ M_X)
    (hz2_eq : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)))
    (hz2_le_DB : z₂ ≤ D_B) (hDB_le_DA : D_B ≤ D_A)
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      Real.exp (-C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤
        sieveProd y / sieveProd z ∧
      sieveProd y / sieveProd z ≤
        Real.exp (C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)))
    (hX_y1_le_pow : ∀ α : ℝ, (22 : ℝ) / 4000 ≤ α → 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ α)
    (hXlog' : Real.log (P₀ : ℝ) + Real.log 16 + 10 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ))
    (hXmert' : 4 * C_mert * (X : ℝ) ^ (-((22 : ℝ) / 4000 * (7 / 32))) ≤ Real.log (10005 / 10000))
    (hlog_z2 : ((1002 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z₂ : ℝ) ∧
      Real.log (z₂ : ℝ) ≤ ((1002 : ℝ) / 4000) * Real.log (X : ℝ))
    (hlog_DA : ((56 : ℝ) / 100) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_A : ℝ) ∧
      Real.log (D_A : ℝ) ≤ ((56 : ℝ) / 100) * Real.log (X : ℝ))
    (hlog_DB : ((498 : ℝ) / 1000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_B : ℝ) ∧
      Real.log (D_B : ℝ) ≤ ((498 : ℝ) / 1000) * Real.log (X : ℝ))
    (hlog_sqrt : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ ((1 : ℝ) / 2 + 1 / 1000000) * Real.log (X : ℝ))
    (hDA_div_ge : ∀ q : ℕ, q < z₂ → 1 ≤ q → P₀ * D₁ ≤ D_B / q)
    (ht : panelProp (a, b, c))
    (hp : p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((a : ℝ) / 4000)))
      (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) - 1)).filter Nat.Prime) :
    t3MainTerm y₂ P₀ z₂ D_A D_B M_X p ≤
      ((1001 / 1000 : ℝ) * ((1 / 2 : ℝ) / (panelZMinQ a b : ℝ)) *
        ((U_plus_Q (panelSAQ a b) : ℝ) + (U_minus_Q (panelSBQ a b) : ℝ)) *
        sieveProd (Nat.sqrt X + 1) * M_X) * ((rho p : ℝ) / (p : ℝ)) := by
  dsimp only [panelProp] at ht
  rcases ht with ⟨ha40, hab, hb980, hsplit, hzmin_pos, hsa1, hsb2, _⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hzmin_posR : (0 : ℝ) < (panelZMinQ a b : ℝ) := by exact_mod_cast hzmin_pos
  have hzmax_pos : (0 : ℝ) < (panelZMaxQ a b : ℝ) := by
    have hz : (0 : ℚ) < panelZMaxQ a b := by
      unfold panelZMinQ at hzmin_pos
      unfold panelZMaxQ
      have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab.le
      by_cases h : b ≤ 501
      · rw [if_pos h] at hzmin_pos ⊢; linarith
      · rw [if_neg h] at hzmin_pos ⊢; linarith
    exact_mod_cast hz
  have hsb2_gt2 : ((2001 : ℝ) / 1000) < (panelSBQ a b : ℝ) := by
    have h : ((2001 : ℚ) / 1000 : ℝ) < (panelSBQ a b : ℝ) := by exact_mod_cast hsb2
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hsa1R : (1 : ℝ) ≤ (panelSAQ a b : ℝ) := by exact_mod_cast hsa1
  have hU_Q_nn : 0 ≤ (U_plus_Q (panelSAQ a b) : ℝ) + (U_minus_Q (panelSBQ a b) : ℝ) := by
    have h1 := U_plus_1_le_cast_Q hsa1
    have h2 := U_minus_1_le_cast_Q hsb2
    have hnn1 := U_plus_1_nonneg hsa1R
    have hnn2 := U_minus_1_nonneg hsb2_gt2
    linarith
  set z' := max 2 (min p (z₂ / p))
  unfold t3MainTerm
  by_cases hzy : y₂ ≤ z'
  · rw [if_pos hzy]
    obtain ⟨hlogz'_bounds, hz'_ge_pow, hlogp_hi, hpz2⟩ :=
      t3_panel_z'_bounds hX100k hy₂ hP₀_pos ha40 hab hb980 hsplit hz2_eq hX_y1_le_pow hXlog' hlog_z2 hp hzy
    have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.Prime.pos (Finset.mem_filter.mp hp).2)
    have hz'_posR : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast (by omega : 0 < z')
    have hlogz'_pos : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
    have hz'_eq : z' = min p (z₂ / p) := max_eq_right (by omega)
    have hz'_le_sqrt : z' ≤ Nat.sqrt X + 1 := by
      have hz'_le_z2 : z' ≤ z₂ := (show z' ≤ p by rw [hz'_eq]; exact min_le_left _ _).trans hpz2.le
      have := z2_le_sqrt_X (by omega : 1 ≤ X) hz2_eq
      omega
    have hsieve_ratio : sieveProd z' ≤
        (1001 / 1000 : ℝ) * ((1 / 2 : ℝ) / (panelZMinQ a b : ℝ)) * sieveProd (Nat.sqrt X + 1) := by
      have hrat := (hmert z' (Nat.sqrt X + 1) (by omega) hz'_le_sqrt).2
      rw [div_le_iff₀ (sieveProd_pos _)] at hrat
      have hexp_le : Real.exp (C_mert * (z' : ℝ) ^ (-(7 : ℝ) / 32)) ≤ 10005 / 10000 := by
        have h1 : (z' : ℝ) ^ (-(7 : ℝ) / 32) ≤ ((X : ℝ) ^ ((22 : ℝ) / 4000) / 4) ^ (-(7 : ℝ) / 32) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hz'_ge_pow (by norm_num)
        have h2 : ((X : ℝ) ^ ((22 : ℝ) / 4000) / 4) ^ (-(7 : ℝ) / 32) ≤
            4 * (X : ℝ) ^ (-((22 : ℝ) / 4000 * (7 / 32))) := by
          rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, neg_div,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg,
            ← Real.rpow_mul hXpos.le, mul_comm]
          have h47 : (4 : ℝ) ^ ((7 : ℝ) / 32) ≤ 4 := by
            calc (4 : ℝ) ^ ((7 : ℝ) / 32) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one 4
          have hneg_eq : (22 : ℝ) / 4000 * -(7 / 32) = -((22 : ℝ) / 4000 * (7 / 32)) := by ring
          rw [hneg_eq]; exact mul_le_mul_of_nonneg_right h47 (by positivity)
        have h3 : C_mert * (z' : ℝ) ^ (-(7 : ℝ) / 32) ≤ Real.log (10005 / 10000) := by
          have := mul_le_mul_of_nonneg_left (h1.trans h2) hCmert_pos.le; linarith
        have h4 := Real.exp_le_exp.mpr h3
        rwa [Real.exp_log (by norm_num)] at h4
      have hlog_rat : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (z' : ℝ) ≤
          ((1 / 2 : ℝ) + 1 / 1000000) / (panelZMinQ a b : ℝ) := by
        rw [div_le_div_iff₀ hlogz'_pos hzmin_posR]; nlinarith [hlog_sqrt, hlogz'_bounds.1]
      have hcomb : (10005 / 10000 : ℝ) * (((1 / 2 : ℝ) + 1 / 1000000) / (panelZMinQ a b : ℝ)) ≤
          (1001 / 1000 : ℝ) * ((1 / 2 : ℝ) / (panelZMinQ a b : ℝ)) := by
        rw [mul_div_assoc', mul_div_assoc']
        exact div_le_div_of_nonneg_right (by norm_num) hzmin_posR.le
      have hstep := mul_le_mul hexp_le hlog_rat (by positivity) (by norm_num)
      have hstep2 := mul_le_mul_of_nonneg_right (hstep.trans hcomb) (sieveProd_pos (Nat.sqrt X + 1)).le
      linarith
    have hD1_le_DB' : D₁ ≤ (D_B / p) / P₀ :=
      (Nat.le_div_iff_mul_le hP₀_pos).mpr (by rw [mul_comm]; exact hDA_div_ge p hpz2 (by omega))
    have hD1_le_DA' : D₁ ≤ (D_A / p) / P₀ :=
      hD1_le_DB'.trans (Nat.div_le_div_right (Nat.div_le_div_right hDB_le_DA))
    have hlog_err : Real.log 2 + Real.log 4 + Real.log (P₀ : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (X : ℝ) := by
      have h24 : Real.log 2 + Real.log 4 ≤ Real.log 16 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; exact Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have hlog_pz' : Real.log (p : ℝ) + Real.log (z' : ℝ) ≤ (1002 : ℝ) / 4000 * Real.log (X : ℝ) := by
      have hpz'_le : p * z' ≤ z₂ := by
        rw [hz'_eq]; exact (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le z₂ p)
      rw [← Real.log_mul hp_posR.ne' hz'_posR.ne', ← Nat.cast_mul]
      exact (Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega : 0 < p) (by omega : 0 < z'))
        (by exact_mod_cast hpz'_le)).trans hlog_z2.2
    have hlog_DA'_ge : ((56 : ℝ) / 100 - 1 / 10000) * Real.log (X : ℝ) - Real.log (p : ℝ) ≤
        Real.log (((D_A / p) / P₀ : ℕ) : ℝ) := by
      have h := log_div_div_ge (by omega : 0 < D_A) (by omega : 0 < p) hP₀_pos hD₁_big hD1_le_DA'
      linarith [hlog_DA.1]
    have hlog_DB'_ge : ((498 : ℝ) / 1000 - 1 / 10000) * Real.log (X : ℝ) - Real.log (p : ℝ) ≤
        Real.log (((D_B / p) / P₀ : ℕ) : ℝ) := by
      have h := log_div_div_ge (by omega : 0 < D_B) (by omega : 0 < p) hP₀_pos hD₁_big hD1_le_DB'
      linarith [hlog_DB.1]
    have hsA_ge : (panelSAQ a b : ℝ) ≤ Real.log (((D_A / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ) := by
      rcases hsplit with hb501 | ha501
      · unfold panelSAQ; rw [if_pos hb501]; push_cast
        rw [div_le_div_iff₀ hzmax_pos hlogz'_pos]
        have hbR : (b : ℝ) ≤ 501 := by exact_mod_cast hb501
        have hc_nn : 0 ≤ (56 : ℝ) / 100 - (b : ℝ) / 4000 - 1 / 10000 := by linarith
        have hnum_le : ((56 : ℝ) / 100 - (b : ℝ) / 4000 - 1 / 10000) * Real.log (X : ℝ) ≤
            Real.log (((D_A / p) / P₀ : ℕ) : ℝ) := by linarith
        calc ((56 : ℝ) / 100 - (b : ℝ) / 4000 - 1 / 10000) * Real.log (z' : ℝ)
            ≤ ((56 : ℝ) / 100 - (b : ℝ) / 4000 - 1 / 10000) * ((panelZMaxQ a b : ℝ) * Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogz'_bounds.2 hc_nn
          _ = (((56 : ℝ) / 100 - (b : ℝ) / 4000 - 1 / 10000) * Real.log (X : ℝ)) * (panelZMaxQ a b : ℝ) := by ring
          _ ≤ Real.log (((D_A / p) / P₀ : ℕ) : ℝ) * (panelZMaxQ a b : ℝ) :=
              mul_le_mul_of_nonneg_right hnum_le hzmax_pos.le
      · have hnot501 : ¬ b ≤ 501 := by omega
        unfold panelSAQ; rw [if_neg hnot501]; push_cast
        have hdiff_ge : ((56 : ℝ) / 100 - (1002 : ℝ) / 4000 - 1 / 10000) * Real.log (X : ℝ) ≤
            Real.log (((D_A / p) / P₀ : ℕ) : ℝ) - Real.log (z' : ℝ) := by linarith
        have h1 : ((56 : ℝ) / 100 - (1002 : ℝ) / 4000 - 1 / 10000) / (panelZMaxQ a b : ℝ) ≤
            (Real.log (((D_A / p) / P₀ : ℕ) : ℝ) - Real.log (z' : ℝ)) / Real.log (z' : ℝ) := by
          rw [div_le_div_iff₀ hzmax_pos hlogz'_pos]
          calc ((56 : ℝ) / 100 - (1002 : ℝ) / 4000 - 1 / 10000) * Real.log (z' : ℝ)
              ≤ ((56 : ℝ) / 100 - (1002 : ℝ) / 4000 - 1 / 10000) * ((panelZMaxQ a b : ℝ) * Real.log (X : ℝ)) :=
                mul_le_mul_of_nonneg_left hlogz'_bounds.2 (by norm_num)
            _ = (((56 : ℝ) / 100 - (1002 : ℝ) / 4000 - 1 / 10000) * Real.log (X : ℝ)) * (panelZMaxQ a b : ℝ) := by ring
            _ ≤ (Real.log (((D_A / p) / P₀ : ℕ) : ℝ) - Real.log (z' : ℝ)) * (panelZMaxQ a b : ℝ) :=
                mul_le_mul_of_nonneg_right hdiff_ge hzmax_pos.le
        have h2 : 1 + (Real.log (((D_A / p) / P₀ : ℕ) : ℝ) - Real.log (z' : ℝ)) / Real.log (z' : ℝ) =
            Real.log (((D_A / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ) := by
          field_simp [hlogz'_pos.ne']; ring
        linarith
    have hsB_ge : (panelSBQ a b : ℝ) ≤ Real.log (((D_B / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ) := by
      rcases hsplit with hb501 | ha501
      · unfold panelSBQ; rw [if_pos hb501]; push_cast
        rw [div_le_div_iff₀ hzmax_pos hlogz'_pos]
        have hbR : (b : ℝ) ≤ 501 := by exact_mod_cast hb501
        have hc_nn : 0 ≤ (498 : ℝ) / 1000 - (b : ℝ) / 4000 - 1 / 10000 := by linarith
        have hnum_le : ((498 : ℝ) / 1000 - (b : ℝ) / 4000 - 1 / 10000) * Real.log (X : ℝ) ≤
            Real.log (((D_B / p) / P₀ : ℕ) : ℝ) := by linarith
        calc ((498 : ℝ) / 1000 - (b : ℝ) / 4000 - 1 / 10000) * Real.log (z' : ℝ)
            ≤ ((498 : ℝ) / 1000 - (b : ℝ) / 4000 - 1 / 10000) * ((panelZMaxQ a b : ℝ) * Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogz'_bounds.2 hc_nn
          _ = (((498 : ℝ) / 1000 - (b : ℝ) / 4000 - 1 / 10000) * Real.log (X : ℝ)) * (panelZMaxQ a b : ℝ) := by ring
          _ ≤ Real.log (((D_B / p) / P₀ : ℕ) : ℝ) * (panelZMaxQ a b : ℝ) :=
              mul_le_mul_of_nonneg_right hnum_le hzmax_pos.le
      · have hnot501 : ¬ b ≤ 501 := by omega
        unfold panelSBQ; rw [if_neg hnot501]; push_cast
        have hdiff_ge : ((498 : ℝ) / 1000 - (1002 : ℝ) / 4000 - 1 / 10000) * Real.log (X : ℝ) ≤
            Real.log (((D_B / p) / P₀ : ℕ) : ℝ) - Real.log (z' : ℝ) := by linarith
        have h1 : ((498 : ℝ) / 1000 - (1002 : ℝ) / 4000 - 1 / 10000) / (panelZMaxQ a b : ℝ) ≤
            (Real.log (((D_B / p) / P₀ : ℕ) : ℝ) - Real.log (z' : ℝ)) / Real.log (z' : ℝ) := by
          rw [div_le_div_iff₀ hzmax_pos hlogz'_pos]
          calc ((498 : ℝ) / 1000 - (1002 : ℝ) / 4000 - 1 / 10000) * Real.log (z' : ℝ)
              ≤ ((498 : ℝ) / 1000 - (1002 : ℝ) / 4000 - 1 / 10000) * ((panelZMaxQ a b : ℝ) * Real.log (X : ℝ)) :=
                mul_le_mul_of_nonneg_left hlogz'_bounds.2 (by norm_num)
            _ = (((498 : ℝ) / 1000 - (1002 : ℝ) / 4000 - 1 / 10000) * Real.log (X : ℝ)) * (panelZMaxQ a b : ℝ) := by ring
            _ ≤ (Real.log (((D_B / p) / P₀ : ℕ) : ℝ) - Real.log (z' : ℝ)) * (panelZMaxQ a b : ℝ) :=
                mul_le_mul_of_nonneg_right hdiff_ge hzmax_pos.le
        have h2 : 1 + (Real.log (((D_B / p) / P₀ : ℕ) : ℝ) - Real.log (z' : ℝ)) / Real.log (z' : ℝ) =
            Real.log (((D_B / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ) := by
          field_simp [hlogz'_pos.ne']; ring
        linarith
    have hU_le :
        U_plus_1 (Real.log (((D_A / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ)) +
        U_minus_1 (Real.log (((D_B / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ)) ≤
        (U_plus_Q (panelSAQ a b) : ℝ) + (U_minus_Q (panelSBQ a b) : ℝ) := by
      have h1 := (U_plus_1_antitoneOn hsa1R hsA_ge).trans (U_plus_1_le_cast_Q hsa1)
      have h2 := (U_minus_1_antitoneOn hsb2_gt2 hsB_ge).trans (U_minus_1_le_cast_Q hsb2)
      linarith
    have hU_nn : 0 ≤ U_plus_1 (Real.log (((D_A / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ)) +
        U_minus_1 (Real.log (((D_B / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ)) := by
      have h1 := U_plus_1_nonneg (hsa1R.trans hsA_ge)
      have h2 := U_minus_1_nonneg (lt_of_lt_of_le hsb2_gt2 hsB_ge)
      linarith
    have hstep := mul_le_mul hsieve_ratio hU_le hU_nn (by
      have : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _; positivity)
    have hfac_nn : 0 ≤ M_X * ((rho p : ℝ) / (p : ℝ)) := by positivity
    have hfin := mul_le_mul_of_nonneg_left hstep hfac_nn
    linarith
  · rw [if_neg hzy]
    have : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _
    positivity

/-- Step B2: Bound for the sum of `rho(p)/p` over a single panel `[loN, hiN - 1]`. -/
private lemma t3_panel_rho_sum {X y₂ P₀ a b : ℕ} {C_sum : ℝ}
    (hX100k : 100000 ≤ X) (hP₀_pos : 0 < P₀) (hCsum_pos : 0 < C_sum)
    (ha40 : 40 ≤ a) (hab : a < b)
    (hsum_rho : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤ C_sum * (y : ℝ) ^ (-(7 : ℝ) / 32))
    (hX_y1_le_pow : ∀ α : ℝ, (22 : ℝ) / 4000 ≤ α → 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ α)
    (hXlog' : Real.log (P₀ : ℝ) + Real.log 16 + 10 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ))
    (hXsum' : 2 * C_sum * (X : ℝ) ^ (-((1 : ℝ) / 100 * (7 / 32))) ≤ 1 / 200000) :
    (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((a : ℝ) / 4000)))
        (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) ≤
      (logUb1_Q ((b : ℚ) / (a : ℚ)) : ℝ) + 1 / 100000 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have ha40R : (40 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha40
  have hb40R : (40 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha40.trans hab.le)
  set loN : ℕ := Nat.floor ((X : ℝ) ^ ((a : ℝ) / 4000))
  set hiN : ℕ := Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000))
  have hlo_ge_5 : 5 ≤ loN := Nat.le_floor (by have := hX_y1_le_pow ((a : ℝ) / 4000) (by linarith); linarith)
  have hlo_le_hi : loN ≤ hiN :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
      (div_le_div_of_nonneg_right (by exact_mod_cast hab.le) (by norm_num)))
  have hlog_lo : ((a : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (loN : ℝ) ∧
      Real.log (loN : ℝ) ≤ ((a : ℝ) / 4000) * Real.log (X : ℝ) :=
    log_floor_rpow_bounds (X := X) (α := (a : ℝ) / 4000) (by omega) (by positivity)
      (by have := hX_y1_le_pow ((a : ℝ) / 4000) (by linarith); linarith)
  have hlog_hi : ((b : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (hiN : ℝ) ∧
      Real.log (hiN : ℝ) ≤ ((b : ℝ) / 4000) * Real.log (X : ℝ) :=
    log_floor_rpow_bounds (X := X) (α := (b : ℝ) / 4000) (by omega) (by positivity)
      (by have := hX_y1_le_pow ((b : ℝ) / 4000) (by linarith); linarith)
  have h1 := (abs_le.mp (hsum_rho loN hiN hlo_ge_5 hlo_le_hi)).2
  have hlo_ge_pow : (X : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (loN : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((a : ℝ) / 4000))
    have hpow_ge : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((a : ℝ) / 4000) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have := hX_y1_le_pow ((1 : ℝ) / 100) (by norm_num); linarith
    dsimp only [loN]; linarith
  have herr_le : C_sum * (loN : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 / 200000 := by
    have ha1 : (loN : ℝ) ^ (-(7 : ℝ) / 32) ≤ ((X : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ (-(7 : ℝ) / 32) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo_ge_pow (by norm_num)
    have ha2 : ((X : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ (-(7 : ℝ) / 32) ≤
        2 * (X : ℝ) ^ (-((1 : ℝ) / 100 * (7 / 32))) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, neg_div,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
        ← Real.rpow_mul hXpos.le, mul_comm]
      have h27 : (2 : ℝ) ^ ((7 : ℝ) / 32) ≤ 2 := by
        calc (2 : ℝ) ^ ((7 : ℝ) / 32) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hneg_eq : (1 : ℝ) / 100 * -(7 / 32) = -((1 : ℝ) / 100 * (7 / 32)) := by ring
      rw [hneg_eq]; exact mul_le_mul_of_nonneg_right h27 (by positivity)
    have := mul_le_mul_of_nonneg_left (ha1.trans ha2) hCsum_pos.le; linarith
  have hlog2_tiny : Real.log 2 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ) := by
    have h0 : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hP₀_pos)
    have h216 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hlog_rat : Real.log (Real.log (hiN : ℝ) / Real.log (loN : ℝ)) ≤
      (logUb1_Q ((b : ℚ) / (a : ℚ)) : ℝ) + 1 / 200000 := by
    have hloglo_pos : 0 < Real.log (loN : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < loN))
    have hloghi_pos : 0 < Real.log (hiN : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < hiN))
    have hlo_ge : ((a : ℝ) / 4000) * (1 - 1 / 500000) * Real.log (X : ℝ) ≤ Real.log (loN : ℝ) := by
      nlinarith [hlog_lo.1]
    have hrat_le : Real.log (hiN : ℝ) / Real.log (loN : ℝ) ≤
        ((b : ℝ) / (a : ℝ)) / (1 - 1 / 500000) := by
      rw [div_le_div_iff₀ hloglo_pos (by norm_num : (0 : ℝ) < 1 - 1 / 500000)]
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have h1 : Real.log (hiN : ℝ) * (1 - 1 / 500000) ≤
          ((b : ℝ) / 4000) * Real.log (X : ℝ) * (1 - 1 / 500000) :=
        mul_le_mul_of_nonneg_right hlog_hi.2 (by norm_num)
      have h2 : ((b : ℝ) / 4000) * Real.log (X : ℝ) * (1 - 1 / 500000) =
          ((b : ℝ) / (a : ℝ)) * (((a : ℝ) / 4000) * (1 - 1 / 500000) * Real.log (X : ℝ)) := by
        field_simp [ha_pos.ne']
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlo_ge (by positivity))
    have hlog_le := Real.log_le_log (div_pos hloghi_pos hloglo_pos) hrat_le
    rw [Real.log_div hloghi_pos.ne' hloglo_pos.ne']
    rw [Real.log_div hloghi_pos.ne' hloglo_pos.ne',
      Real.log_div (by positivity) (by norm_num : (1 - 1 / 500000 : ℝ) ≠ 0)] at hlog_le
    have hba1 : (1 : ℚ) ≤ (b : ℚ) / (a : ℚ) := by
      rw [one_le_div (by exact_mod_cast (by omega : 0 < a))]; exact_mod_cast hab.le
    have hub : Real.log ((b : ℝ) / (a : ℝ)) ≤ (logUb1_Q ((b : ℚ) / (a : ℚ)) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using log_le_cast_logUb1_Q hba1
    have hneglog : -Real.log (1 - 1 / 500000 : ℝ) ≤ 1 / 200000 := by
      have hinv := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 500000)
      have hval : (1 : ℝ) - (1 - 1 / 500000 : ℝ)⁻¹ ≥ -(1 / 200000 : ℝ) := by norm_num
      linarith [hinv, hval]
    linarith
  linarith

/-- Step C1: Pointwise bound on `t3MainTerm` in the tail `[z_tail, z₂ - 1]`. -/
private lemma t3_tail_pointwise {X y₂ P₀ D₁ z_tail z₂ D_A D_B p : ℕ} {C_mert M_X : ℝ}
    (hX100k : 100000 ≤ X) (hy₂ : 1000000 ≤ y₂) (hD₁_big : 2 ≤ D₁) (hP₀_pos : 0 < P₀)
    (hM_nn : 0 ≤ M_X)
    (hzt5 : 5 ≤ z_tail)
    (hz2_eq : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)))
    (hztail_le_z2 : z_tail ≤ z₂) (hz2_le_DB : z₂ ≤ D_B) (hDB_le_DA : D_B ≤ D_A)
    (hy₂_mert : ∀ z : ℕ, y₂ ≤ z → Real.exp (C_mert * (z : ℝ) ^ (-(7 : ℝ) / 32)) ≤ 2)
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      Real.exp (-C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤
        sieveProd y / sieveProd z ∧
      sieveProd y / sieveProd z ≤
        Real.exp (C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)))
    (hXlog' : Real.log (P₀ : ℝ) + Real.log 16 + 10 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ))
    (hlog_ztail : ((980 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z_tail : ℝ) ∧
      Real.log (z_tail : ℝ) ≤ ((980 : ℝ) / 4000) * Real.log (X : ℝ))
    (hlog_z2 : ((1002 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z₂ : ℝ) ∧
      Real.log (z₂ : ℝ) ≤ ((1002 : ℝ) / 4000) * Real.log (X : ℝ))
    (hlog_DB : ((498 : ℝ) / 1000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_B : ℝ) ∧
      Real.log (D_B : ℝ) ≤ ((498 : ℝ) / 1000) * Real.log (X : ℝ))
    (hlog_sqrt : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ ((1 : ℝ) / 2 + 1 / 1000000) * Real.log (X : ℝ))
    (hDA_div_ge : ∀ q : ℕ, q < z₂ → 1 ≤ q → P₀ * D₁ ≤ D_B / q)
    (hp : p ∈ (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime) :
    t3MainTerm y₂ P₀ z₂ D_A D_B M_X p ≤
      ((4 : ℝ) / 1000 * sieveProd (Nat.sqrt X + 1) * M_X) * ((rho p : ℝ) / (p : ℝ)) := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog2_le : Real.log 2 ≤ (1 / 4000 : ℝ) * Real.log (X : ℝ) := by
    have h0 : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hP₀_pos)
    have h216 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hp_mem := Finset.mem_filter.mp hp
  have hpIcc := Finset.mem_Icc.mp hp_mem.1
  set z' := max 2 (min p (z₂ / p))
  unfold t3MainTerm
  by_cases hzy : y₂ ≤ z'
  · rw [if_pos hzy]
    have hz'_eq : z' = min p (z₂ / p) := max_eq_right (by omega)
    have hpz2 : p < z₂ := by omega
    have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hz2_posR : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
    have hlogz'_pos : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
    have hz'_le_sqrt : z' ≤ Nat.sqrt X + 1 := by
      have hz'_le_z2 : z' ≤ z₂ := (show z' ≤ p by rw [hz'_eq]; exact min_le_left _ _).trans hpz2.le
      have := z2_le_sqrt_X (by omega : 1 ≤ X) hz2_eq
      omega
    have hsieve_le : sieveProd z' ≤ 2 * (Real.log (X : ℝ) / Real.log (z' : ℝ)) * sieveProd (Nat.sqrt X + 1) := by
      have hrat := (hmert z' (Nat.sqrt X + 1) (by omega) hz'_le_sqrt).2
      rw [div_le_iff₀ (sieveProd_pos _)] at hrat
      have hexp2 : Real.exp (C_mert * (z' : ℝ) ^ (-(7 : ℝ) / 32)) ≤ 2 := hy₂_mert z' hzy
      have hlog_le : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by linarith [hlog_sqrt]
      have h1 := mul_le_mul hexp2 (div_le_div_of_nonneg_right hlog_le hlogz'_pos.le) (by positivity) (by norm_num)
      exact hrat.trans (mul_le_mul_of_nonneg_right h1 (sieveProd_pos _).le)
    have hlog_z'_le : Real.log (z' : ℝ) ≤ ((23 : ℝ) / 4000) * Real.log (X : ℝ) := by
      have hz'_le_div : (z' : ℝ) ≤ (z₂ : ℝ) / (p : ℝ) :=
        (by exact_mod_cast (show z' ≤ z₂ / p by rw [hz'_eq]; exact min_le_right _ _) :
          (z' : ℝ) ≤ ((z₂ / p : ℕ) : ℝ)).trans Nat.cast_div_le
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < z')) hz'_le_div
      rw [Real.log_div hz2_posR.ne' hp_posR.ne'] at h1
      have hlogp_ge : ((980 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (p : ℝ) :=
        hlog_ztail.1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_tail)) (by exact_mod_cast hpIcc.1))
      linarith [hlog_z2.2]
    set sA := Real.log (((D_A / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ)
    set sB := Real.log (((D_B / p) / P₀ : ℕ) : ℝ) / Real.log (z' : ℝ)
    have hD1_le_DB' : D₁ ≤ (D_B / p) / P₀ :=
      (Nat.le_div_iff_mul_le hP₀_pos).mpr (by rw [mul_comm]; exact hDA_div_ge p hpz2 (by omega))
    have hsB_ge : ((24 : ℝ) / 100) * (Real.log (X : ℝ) / Real.log (z' : ℝ)) ≤ sB := by
      have hlog_ge := log_div_div_ge (by omega : 0 < D_B) (by omega : 0 < p) hP₀_pos hD₁_big hD1_le_DB'
      have hlogp_le : Real.log (p : ℝ) ≤ (1002 : ℝ) / 4000 * Real.log (X : ℝ) :=
        (Real.log_le_log hp_posR (by exact_mod_cast hpz2.le)).trans hlog_z2.2
      have hlog_err : Real.log 2 + Real.log 4 + Real.log (P₀ : ℝ) ≤ (1 / 1000 : ℝ) * Real.log (X : ℝ) := by
        have h24 : Real.log 2 + Real.log 4 ≤ Real.log 16 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; exact Real.log_le_log (by norm_num) (by norm_num)
        linarith
      have hnum : ((24 : ℝ) / 100) * Real.log (X : ℝ) ≤ Real.log (((D_B / p) / P₀ : ℕ) : ℝ) := by
        linarith [hlog_DB.1]
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hnum hlogz'_pos.le
    have hsB_ge40 : 40 ≤ sB := by
      have hrat_ge : (4000 : ℝ) / 23 ≤ Real.log (X : ℝ) / Real.log (z' : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hlogz'_pos]; linarith
      linarith [hsB_ge]
    have hsA_ge_sB : sB ≤ sA := by
      apply div_le_div_of_nonneg_right _ hlogz'_pos.le
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < (D_B / p) / P₀))
        (by exact_mod_cast Nat.div_le_div_right (Nat.div_le_div_right hDB_le_DA))
    have hUp_le : U_plus_1 sA ≤ U_exp sB :=
      (by unfold U_plus_1; rw [if_neg (by linarith)]; exact min_le_left _ _ : U_plus_1 sA ≤ U_exp sA).trans
        (by unfold U_exp; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    have hUm_le : U_minus_1 sB ≤ U_exp sB := by
      unfold U_minus_1; rw [if_neg (by linarith)]; exact min_le_left _ _
    have hU_nn : 0 ≤ U_plus_1 sA + U_minus_1 sB := by
      have h1 := U_plus_1_nonneg (by linarith : (1 : ℝ) ≤ sA)
      have h2 := U_minus_1_nonneg (by linarith : (2001 : ℝ) / 1000 < sB)
      linarith
    have hprod_le : sieveProd z' * (U_plus_1 sA + U_minus_1 sB) ≤
        (4 : ℝ) / 1000 * sieveProd (Nat.sqrt X + 1) := by
      have h1 := mul_le_mul hsieve_le (add_le_add hUp_le hUm_le) hU_nn
        (by have : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _; positivity)
      have h2 : Real.log (X : ℝ) / Real.log (z' : ℝ) ≤ (100 / 24 : ℝ) * sB := by linarith
      have h3 : sB * U_exp sB ≤ 1 / 5000 := mul_U_exp_le_of_ge_40 hsB_ge40
      have h4 : 2 * (Real.log (X : ℝ) / Real.log (z' : ℝ)) * (U_exp sB + U_exp sB) ≤ (4 : ℝ) / 1000 := by
        have hUe_nn : 0 ≤ U_exp sB := by unfold U_exp; positivity
        calc 2 * (Real.log (X : ℝ) / Real.log (z' : ℝ)) * (U_exp sB + U_exp sB)
            ≤ 2 * ((100 / 24 : ℝ) * sB) * (2 * U_exp sB) := by nlinarith
          _ = (400 / 24 : ℝ) * (sB * U_exp sB) := by ring
          _ ≤ (400 / 24 : ℝ) * (1 / 5000) := mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ ≤ (4 : ℝ) / 1000 := by norm_num
      have hW_pos : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _
      nlinarith
    have hfac_nn : 0 ≤ M_X * ((rho p : ℝ) / (p : ℝ)) := by positivity
    have hfin := mul_le_mul_of_nonneg_left hprod_le hfac_nn
    linarith
  · rw [if_neg hzy]
    have : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _
    positivity

/-- Step C2: Tail bound for `[z_tail, z₂ - 1]`. -/
private lemma t3_tail_bound {X y₂ P₀ D₁ z_tail z₂ D_A D_B : ℕ} {C_mert C_sum M_X : ℝ}
    (hX100k : 100000 ≤ X) (hy₂ : 1000000 ≤ y₂) (hD₁_big : 2 ≤ D₁) (hP₀_pos : 0 < P₀)
    (hCsum_pos : 0 < C_sum) (hM_nn : 0 ≤ M_X)
    (hzt_eq : z_tail = Nat.floor ((X : ℝ) ^ ((980 : ℝ) / 4000)))
    (hz2_eq : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)))
    (hz2_le_DB : z₂ ≤ D_B) (hDB_le_DA : D_B ≤ D_A)
    (hy₂_mert : ∀ z : ℕ, y₂ ≤ z → Real.exp (C_mert * (z : ℝ) ^ (-(7 : ℝ) / 32)) ≤ 2)
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      Real.exp (-C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤
        sieveProd y / sieveProd z ∧
      sieveProd y / sieveProd z ≤
        Real.exp (C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)))
    (hsum_rho : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤ C_sum * (y : ℝ) ^ (-(7 : ℝ) / 32))
    (hX_y1_le_pow : ∀ α : ℝ, (22 : ℝ) / 4000 ≤ α → 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ α)
    (hXlog' : Real.log (P₀ : ℝ) + Real.log 16 + 10 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ))
    (hXsum' : 2 * C_sum * (X : ℝ) ^ (-((1 : ℝ) / 100 * (7 / 32))) ≤ 1 / 200000)
    (hlog_z2 : ((1002 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z₂ : ℝ) ∧
      Real.log (z₂ : ℝ) ≤ ((1002 : ℝ) / 4000) * Real.log (X : ℝ))
    (hlog_DB : ((498 : ℝ) / 1000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_B : ℝ) ∧
      Real.log (D_B : ℝ) ≤ ((498 : ℝ) / 1000) * Real.log (X : ℝ))
    (hlog_sqrt : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ ((1 : ℝ) / 2 + 1 / 1000000) * Real.log (X : ℝ))
    (hDA_div_ge : ∀ q : ℕ, q < z₂ → 1 ≤ q → P₀ * D₁ ≤ D_B / q) :
    (∑ p ∈ (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime, t3MainTerm y₂ P₀ z₂ D_A D_B M_X p) ≤
      ((2 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hzt5 : 5 ≤ z_tail := by
    rw [hzt_eq]; exact Nat.le_floor (by have := hX_y1_le_pow ((980 : ℝ) / 4000) (by norm_num); linarith)
  have hztail_le_z2 : z_tail ≤ z₂ := by
    rw [hzt_eq, hz2_eq]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  have hlog_ztail : ((980 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z_tail : ℝ) ∧
      Real.log (z_tail : ℝ) ≤ ((980 : ℝ) / 4000) * Real.log (X : ℝ) := by
    rw [hzt_eq]
    exact log_floor_rpow_bounds (X := X) (α := (980 : ℝ) / 4000) (by omega)
      (by norm_num) (by have := hX_y1_le_pow ((980 : ℝ) / 4000) (by norm_num); linarith)
  have hpt_tail : ∀ p ∈ (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime,
      t3MainTerm y₂ P₀ z₂ D_A D_B M_X p ≤
        ((4 : ℝ) / 1000 * sieveProd (Nat.sqrt X + 1) * M_X) * ((rho p : ℝ) / (p : ℝ)) :=
    fun p hp => t3_tail_pointwise hX100k hy₂ hD₁_big hP₀_pos hM_nn hzt5 hz2_eq hztail_le_z2
      hz2_le_DB hDB_le_DA hy₂_mert hmert hXlog' hlog_ztail hlog_z2 hlog_DB hlog_sqrt hDA_div_ge hp
  have hrho_tail :
      (∑ p ∈ (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) ≤ 1 / 2 := by
    have h1 := (abs_le.mp (hsum_rho z_tail z₂ hzt5 hztail_le_z2)).2
    have hzt_ge : (X : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (z_tail : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((980 : ℝ) / 4000))
      have hpow : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((980 : ℝ) / 4000) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
        have := hX_y1_le_pow ((1 : ℝ) / 100) (by norm_num); linarith
      rw [hzt_eq]; linarith
    have herr_le : C_sum * (z_tail : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 / 200000 := by
      have ha1 : (z_tail : ℝ) ^ (-(7 : ℝ) / 32) ≤ ((X : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ (-(7 : ℝ) / 32) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hzt_ge (by norm_num)
      have ha2 : ((X : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ (-(7 : ℝ) / 32) ≤
          2 * (X : ℝ) ^ (-((1 : ℝ) / 100 * (7 / 32))) := by
        rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, neg_div,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
          ← Real.rpow_mul hXpos.le, mul_comm]
        have h27 : (2 : ℝ) ^ ((7 : ℝ) / 32) ≤ 2 := by
          calc (2 : ℝ) ^ ((7 : ℝ) / 32) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hneg_eq : (1 : ℝ) / 100 * -(7 / 32) = -((1 : ℝ) / 100 * (7 / 32)) := by ring
        rw [hneg_eq]; exact mul_le_mul_of_nonneg_right h27 (by positivity)
      have := mul_le_mul_of_nonneg_left (ha1.trans ha2) hCsum_pos.le; linarith
    have hlog_zt_pos : 0 < Real.log (z_tail : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z_tail))
    have hlog_z2_pos : 0 < Real.log (z₂ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₂))
    have hlog2 : Real.log 2 ≤ (1 / 4000 : ℝ) * Real.log (X : ℝ) := by
      have h0 : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hP₀_pos)
      have h216 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have hrat_le : Real.log (z₂ : ℝ) / Real.log (z_tail : ℝ) ≤ 11 / 10 := by
      rw [div_le_iff₀ hlog_zt_pos]; linarith [hlog_z2.2, hlog_ztail.1]
    have hlog_le := (Real.log_le_log (div_pos hlog_z2_pos hlog_zt_pos) hrat_le).trans
      (log_le_half_sub_inv (by norm_num : (1 : ℝ) ≤ 11 / 10))
    linarith
  have hW_pos : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _
  calc (∑ p ∈ (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime, t3MainTerm y₂ P₀ z₂ D_A D_B M_X p)
      ≤ ∑ p ∈ (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime,
          ((4 : ℝ) / 1000 * sieveProd (Nat.sqrt X + 1) * M_X) * ((rho p : ℝ) / (p : ℝ)) :=
        Finset.sum_le_sum hpt_tail
    _ = ((4 : ℝ) / 1000 * sieveProd (Nat.sqrt X + 1) * M_X) *
          (∑ p ∈ (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ((4 : ℝ) / 1000 * sieveProd (Nat.sqrt X + 1) * M_X) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hrho_tail (by positivity)
    _ = ((2 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X := by ring

/-- Total main-term upper bound over all 60 certified panels from `z₁` to `z_tail`. -/
private lemma t3_panels_total_bound
    {X y₂ P₀ D₁ z₁ z_tail z₂ D_A D_B : ℕ} {C_mert C_sum M_X : ℝ}
    (hX100k : 100000 ≤ X) (hy₂ : 1000000 ≤ y₂) (hD₁_big : 2 ≤ D₁)
    (hP₀_pos : 0 < P₀) (hCmert_pos : 0 < C_mert) (hCsum_pos : 0 < C_sum) (hM_nn : 0 ≤ M_X)
    (hz1_eq : z₁ = Nat.floor ((X : ℝ) ^ ((40 : ℝ) / 4000)))
    (hztail_eq : z_tail = Nat.floor ((X : ℝ) ^ ((980 : ℝ) / 4000)))
    (hz2_eq : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)))
    (hz2_le_DB : z₂ ≤ D_B) (hDB_le_DA : D_B ≤ D_A)
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      Real.exp (-C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤
        sieveProd y / sieveProd z ∧
      sieveProd y / sieveProd z ≤
        Real.exp (C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)))
    (hsum_rho : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤
        C_sum * (y : ℝ) ^ (-(7 : ℝ) / 32))
    (hX_y1_le_pow : ∀ α : ℝ, (22 : ℝ) / 4000 ≤ α → 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ α)
    (hXlog' : Real.log (P₀ : ℝ) + Real.log 16 + 10 ≤ (1 : ℝ) / 50000000 * Real.log (X : ℝ))
    (hXmert' : 4 * C_mert * (X : ℝ) ^ (-((22 : ℝ) / 4000 * (7 / 32))) ≤ Real.log (10005 / 10000))
    (hXsum' : 2 * C_sum * (X : ℝ) ^ (-((1 : ℝ) / 100 * (7 / 32))) ≤ (1 : ℝ) / 200000)
    (hlog_z2 : (1002 : ℝ) / 4000 * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z₂ : ℝ) ∧
      Real.log (z₂ : ℝ) ≤ (1002 : ℝ) / 4000 * Real.log (X : ℝ))
    (hlog_DA : (56 : ℝ) / 100 * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_A : ℝ) ∧
      Real.log (D_A : ℝ) ≤ (56 : ℝ) / 100 * Real.log (X : ℝ))
    (hlog_DB : (498 : ℝ) / 1000 * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_B : ℝ) ∧
      Real.log (D_B : ℝ) ≤ (498 : ℝ) / 1000 * Real.log (X : ℝ))
    (hlog_sqrt : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ ((1 : ℝ) / 2 + 1 / 1000000) * Real.log (X : ℝ))
    (hDB_div_P0D1 : ∀ p : ℕ, p < z₂ → 1 ≤ p → P₀ * D₁ ≤ D_B / p) :
    (∑ p ∈ (Finset.Icc z₁ (z_tail - 1)).filter Nat.Prime, t3MainTerm y₂ P₀ z₂ D_A D_B M_X p) ≤
      ((848 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X := by
  rw [hz1_eq, hztail_eq]
  have hlt_all : ∀ t ∈ t3Panels, t.1 < t.2.1 := fun t ht => (t3Panels_check_all t ht).2.1
  have hchain := sum_Icc_panelChain (by omega : 1 ≤ X) (t3MainTerm y₂ P₀ z₂ D_A D_B M_X)
    40 t3Panels 980 t3Panels_chain_ok hlt_all
  simp only [Nat.cast_ofNat] at hchain
  rw [hchain]
  have hpanel_each : ∀ t ∈ t3Panels,
      (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((t.1 : ℝ) / 4000)))
          (Nat.floor ((X : ℝ) ^ ((t.2.1 : ℝ) / 4000)) - 1)).filter Nat.Prime,
          t3MainTerm y₂ P₀ z₂ D_A D_B M_X p) ≤
        ((t.2.2 : ℝ) / 100000) * sieveProd (Nat.sqrt X + 1) * M_X := by
    rintro ⟨a, b, c⟩ ht
    have hprop := t3Panels_check_all (a, b, c) ht
    dsimp only [panelProp] at hprop
    rcases hprop with ⟨ha40, hab, _, _, hzmin_pos, hsa1, hsb2, hcap⟩
    have hU_Q_nn : 0 ≤ (U_plus_Q (panelSAQ a b) : ℝ) + (U_minus_Q (panelSBQ a b) : ℝ) := by
      have h1 := U_plus_1_le_cast_Q hsa1
      have h2 := U_minus_1_le_cast_Q hsb2
      have hsa1R : (1 : ℝ) ≤ (panelSAQ a b : ℝ) := by exact_mod_cast hsa1
      have hsb2R : ((2001 : ℝ) / 1000) < (panelSBQ a b : ℝ) := by
        have h : ((2001 : ℚ) / 1000 : ℝ) < (panelSBQ a b : ℝ) := by exact_mod_cast hsb2
        simpa only [Rat.cast_div, Rat.cast_ofNat] using h
      have hnn1 := U_plus_1_nonneg hsa1R
      have hnn2 := U_minus_1_nonneg hsb2R
      linarith
    have hW_pos : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _
    have hzmin_posR : (0 : ℝ) < (panelZMinQ a b : ℝ) := by exact_mod_cast hzmin_pos
    have hpt := fun (p : ℕ) hp => t3_panel_pointwise (p := p) hX100k hy₂ hD₁_big hP₀_pos hCmert_pos hM_nn
      hz2_eq hz2_le_DB hDB_le_DA hmert hX_y1_le_pow hXlog' hXmert' hlog_z2 hlog_DA hlog_DB hlog_sqrt
      hDB_div_P0D1 (t3Panels_check_all (a, b, c) ht) hp
    have hrho := t3_panel_rho_sum hX100k hP₀_pos hCsum_pos ha40 hab hsum_rho hX_y1_le_pow hXlog' hXsum'
    calc (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((a : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) - 1)).filter Nat.Prime,
            t3MainTerm y₂ P₀ z₂ D_A D_B M_X p)
        ≤ ∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((a : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) - 1)).filter Nat.Prime,
            ((1001 / 1000 : ℝ) * ((1 / 2 : ℝ) / (panelZMinQ a b : ℝ)) *
              ((U_plus_Q (panelSAQ a b) : ℝ) + (U_minus_Q (panelSBQ a b) : ℝ)) *
              sieveProd (Nat.sqrt X + 1) * M_X) * ((rho p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = ((1001 / 1000 : ℝ) * ((1 / 2 : ℝ) / (panelZMinQ a b : ℝ)) *
            ((U_plus_Q (panelSAQ a b) : ℝ) + (U_minus_Q (panelSBQ a b) : ℝ)) *
            sieveProd (Nat.sqrt X + 1) * M_X) *
          (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((a : ℝ) / 4000)))
            (Nat.floor ((X : ℝ) ^ ((b : ℝ) / 4000)) - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ ((1001 / 1000 : ℝ) * ((1 / 2 : ℝ) / (panelZMinQ a b : ℝ)) *
            ((U_plus_Q (panelSAQ a b) : ℝ) + (U_minus_Q (panelSBQ a b) : ℝ)) *
            sieveProd (Nat.sqrt X + 1) * M_X) *
          ((logUb1_Q ((b : ℚ) / (a : ℚ)) : ℝ) + 1 / 100000) :=
          mul_le_mul_of_nonneg_left hrho (by positivity)
      _ = (panelBoundQ a b : ℝ) * sieveProd (Nat.sqrt X + 1) * M_X := by
          unfold panelBoundQ; push_cast; ring
      _ ≤ ((c : ℝ) / 100000) * sieveProd (Nat.sqrt X + 1) * M_X := by
          have hcapR : (panelBoundQ a b : ℝ) ≤ (c : ℝ) / 100000 := by
            have h := (Rat.cast_le (K := ℝ)).mpr hcap
            simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcapR hW_pos.le) hM_nn
  have hlist_le : ∀ L : List (ℕ × ℕ × ℕ),
      (∀ t ∈ L,
        (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((t.1 : ℝ) / 4000)))
          (Nat.floor ((X : ℝ) ^ ((t.2.1 : ℝ) / 4000)) - 1)).filter Nat.Prime,
          t3MainTerm y₂ P₀ z₂ D_A D_B M_X p) ≤
        ((t.2.2 : ℝ) / 100000) * sieveProd (Nat.sqrt X + 1) * M_X) →
      (L.map (fun t =>
        ∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((t.1 : ℝ) / 4000)))
          (Nat.floor ((X : ℝ) ^ ((t.2.1 : ℝ) / 4000)) - 1)).filter Nat.Prime,
          t3MainTerm y₂ P₀ z₂ D_A D_B M_X p)).sum ≤
      (((L.map (fun t => t.2.2)).sum : ℕ) : ℝ) / 100000 * sieveProd (Nat.sqrt X + 1) * M_X := by
    intro L; induction L with
    | nil => intro _; simp
    | cons hd tl ih =>
        intro h; simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have h1 := h hd List.mem_cons_self
        have h2 := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
        linarith
  have hsum_le := hlist_le t3Panels hpanel_each
  have hcap_tot : (((t3Panels.map (fun t => t.2.2)).sum : ℕ) : ℝ) / 100000 ≤ (848 : ℝ) / 1000 := by
    have h : (((t3Panels.map (fun t => t.2.2)).sum : ℕ) : ℝ) ≤ (84800 : ℝ) := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr t3Panels_cap_sum
    linarith
  have hW_pos : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap_tot hW_pos.le) hM_nn)

end Helpers

section MainTheorem

/-- Harman Term 3 shifted-sieve difference bound: for all sufficiently large `X` and any two
nonnegative odd-supported sequences `f_A, f_B : N -> R` sharing main term `M_X >= 0`,
with `z₁ = floor(X^(1/100))`, `z₂ = floor(X^(2505/10000))`, `D_A = floor(X^(56/100))`,
`D_B = floor(X^(498/1000))`, the Term 3 sifted difference is bounded by `85/100` of the
sieved main term `sieveProd (Nat.sqrt X + 1) * M_X` plus the Type I remainder sums of
`f_A` at level `D_A`, `f_B` at level `D_B`, and the diagonal prime sum `f_A p + f_B p`. -/
theorem harman_T3_sift_diff_bound :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
      let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
      let D_A := Nat.floor ((X : ℝ) ^ ((56 : ℝ) / 100))
      let D_B := Nat.floor ((X : ℝ) ^ ((498 : ℝ) / 1000))
      ∀ (f_A f_B : ℕ → ℝ) (M_X : ℝ),
        (∀ n, 0 ≤ f_A n) → (∀ n, 0 ≤ f_B n) →
        (∀ n, 2 ∣ n → f_A n = 0) → (∀ n, 2 ∣ n → f_B n = 0) →
        0 ≤ M_X →
        (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
          ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m)) -
        (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
          ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m)) ≤
        ((85 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) * M_X +
        (∑ m ∈ oddSqfModuli D_A,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => m ∣ n), f_A n) -
            ((rho m : ℝ) / (m : ℝ)) * M_X|) +
        (∑ m ∈ oddSqfModuli D_B,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => m ∣ n), f_B n) -
            ((rho m : ℝ) / (m : ℝ)) * M_X|) +
        (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime, (f_A p + f_B p)) := by
  obtain ⟨y₀, y₁, D₁, hy₀_big, hy₀₁, hD₁_big, hstep1⟩ := rosser_err_between_bounds_step1
  obtain ⟨C_mert, hCmert_pos, hmert⟩ := sieveProd_ratio_bounds
  obtain ⟨C_sum, hCsum_pos, hsum_rho⟩ := sum_rho_div_p_asymptotic
  set y₂ : ℕ := max y₁ (Nat.ceil ((max C_mert 1 / Real.log 2) ^ ((32 : ℝ) / 7)) + 1)
  have hy₁_le_y₂ : y₁ ≤ y₂ := le_max_left _ _
  have hy₂_mert : ∀ z : ℕ, y₂ ≤ z → Real.exp (C_mert * (z : ℝ) ^ (-(7 : ℝ) / 32)) ≤ 2 := by
    intro z hz
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbase_nn : 0 ≤ max C_mert 1 / Real.log 2 := by positivity
    have hz_ge : (max C_mert 1 / Real.log 2) ^ ((32 : ℝ) / 7) ≤ (z : ℝ) := by
      have h1 : (max C_mert 1 / Real.log 2) ^ ((32 : ℝ) / 7) ≤
          (Nat.ceil ((max C_mert 1 / Real.log 2) ^ ((32 : ℝ) / 7)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((max C_mert 1 / Real.log 2) ^ ((32 : ℝ) / 7)) : ℝ) ≤ (z : ℝ) := by
        have : Nat.ceil ((max C_mert 1 / Real.log 2) ^ ((32 : ℝ) / 7)) + 1 ≤ z :=
          le_trans (le_max_right _ _) hz
        exact_mod_cast (by omega : Nat.ceil ((max C_mert 1 / Real.log 2) ^ ((32 : ℝ) / 7)) ≤ z)
      linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hz_ge (by norm_num : (-(7 : ℝ) / 32) ≤ 0)
    rw [← Real.rpow_mul hbase_nn] at hpow
    have hexp_eq : (32 : ℝ) / 7 * (-(7 : ℝ) / 32) = -1 := by norm_num
    rw [hexp_eq, Real.rpow_neg_one, inv_div] at hpow
    have hmul : C_mert * (z : ℝ) ^ (-(7 : ℝ) / 32) ≤ Real.log 2 := by
      calc C_mert * (z : ℝ) ^ (-(7 : ℝ) / 32)
          ≤ max C_mert 1 * (Real.log 2 / max C_mert 1) :=
            mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity)
        _ = Real.log 2 := mul_div_cancel₀ _ (by positivity)
    have h2 := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log (by norm_num)] at h2
  set P₀ : ℕ := (oddPrimesList y₀).prod
  set P₂ : ℕ := (oddPrimesList y₂).prod
  have hP₀_pos : 0 < P₀ := by
    have hgen : ∀ l : List ℕ, (∀ q ∈ l, 0 < q) → 0 < l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
          intro h; rw [List.prod_cons]
          exact Nat.mul_pos (h a List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem a hq)))
    exact hgen _ (fun q hq => (oddPrimesList_props hq).1.pos)
  obtain ⟨X_y2, hX_y2⟩ := exists_rpow_ge (2 * (y₂ : ℝ) + 10) ((22 : ℝ) / 4000) (by norm_num)
  obtain ⟨X_P2, hX_P2⟩ := exists_rpow_ge (4 * ((max P₂ (max (P₀ * D₁) P₀) : ℕ) : ℝ) + 10)
    ((24 : ℝ) / 100) (by norm_num)
  obtain ⟨X_mert, _, hX_mert⟩ := exists_neg_rpow_le (4 * C_mert)
    ((22 : ℝ) / 4000 * (7 / 32)) (Real.log (10005 / 10000))
    (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨X_sum, _, hX_sum⟩ := exists_neg_rpow_le (2 * C_sum)
    ((1 : ℝ) / 100 * (7 / 32)) (1 / 200000) (by norm_num) (by norm_num)
  obtain ⟨X_log, _, hX_log⟩ := exists_const_le_mul_log
    (Real.log (P₀ : ℝ) + Real.log 16 + 10) (1 / 50000000) (by norm_num)
  set X₀ : ℕ := max 100000 (max X_y2 (max X_P2 (max X_mert (max X_sum X_log))))
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  intro z₁ z₂ D_A D_B f_A f_B M_X hA_nn hB_nn hA_even hB_even hM_nn
  have hX100k : 100000 ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXy1' : 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ ((22 : ℝ) / 4000) :=
    hX_y2 X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
  have hXP1' : 4 * ((max P₂ (max (P₀ * D₁) P₀) : ℕ) : ℝ) + 10 ≤ (X : ℝ) ^ ((24 : ℝ) / 100) :=
    hX_P2 X (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX)
  have hXlog' : Real.log (P₀ : ℝ) + Real.log 16 + 10 ≤ (1 / 50000000 : ℝ) * Real.log (X : ℝ) :=
    hX_log X (le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hX)
  have hXmert' : 4 * C_mert * (X : ℝ) ^ (-((22 : ℝ) / 4000 * (7 / 32))) ≤ Real.log (10005 / 10000) :=
    hX_mert X (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX)
  have hXsum' : 2 * C_sum * (X : ℝ) ^ (-((1 : ℝ) / 100 * (7 / 32))) ≤ 1 / 200000 :=
    hX_sum X (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hX)
  have hX_y1_le_pow : ∀ α : ℝ, (22 : ℝ) / 4000 ≤ α → 2 * (y₂ : ℝ) + 10 ≤ (X : ℝ) ^ α := fun α hα =>
    hXy1'.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hα)
  have hz1_eq : z₁ = Nat.floor ((X : ℝ) ^ ((40 : ℝ) / 4000)) := by dsimp only [z₁]; congr 2; norm_num
  have hz2_eq : z₂ = Nat.floor ((X : ℝ) ^ ((1002 : ℝ) / 4000)) := by dsimp only [z₂]; congr 2; norm_num
  set z_tail : ℕ := Nat.floor ((X : ℝ) ^ ((980 : ℝ) / 4000))
  have hz1_le_ztail : z₁ ≤ z_tail := by
    rw [hz1_eq]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  have hztail_le_z2 : z_tail ≤ z₂ := by
    rw [hz2_eq]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  have hz2_le_DB : z₂ ≤ D_B :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  have hDB_le_DA : D_B ≤ D_A :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  have hz1_ge_y2 : y₂ ≤ z₁ := Nat.le_floor (by have := hX_y1_le_pow ((1 : ℝ) / 100) (by norm_num); linarith)
  have hz1_ge_3 : 3 ≤ z₁ := le_trans (by omega : 3 ≤ y₂) hz1_ge_y2
  have hlog_z2 : ((1002 : ℝ) / 4000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (z₂ : ℝ) ∧
      Real.log (z₂ : ℝ) ≤ ((1002 : ℝ) / 4000) * Real.log (X : ℝ) := by
    rw [hz2_eq]
    exact log_floor_rpow_bounds (X := X) (α := (1002 : ℝ) / 4000) (by omega) (by norm_num)
      (by have := hX_y1_le_pow ((1002 : ℝ) / 4000) (by norm_num); linarith)
  have hlog_DA : ((56 : ℝ) / 100) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_A : ℝ) ∧
      Real.log (D_A : ℝ) ≤ ((56 : ℝ) / 100) * Real.log (X : ℝ) :=
    log_floor_rpow_bounds (X := X) (α := (56 : ℝ) / 100) (by omega) (by norm_num)
      (by have := hX_y1_le_pow ((56 : ℝ) / 100) (by norm_num); linarith)
  have hlog_DB : ((498 : ℝ) / 1000) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (D_B : ℝ) ∧
      Real.log (D_B : ℝ) ≤ ((498 : ℝ) / 1000) * Real.log (X : ℝ) :=
    log_floor_rpow_bounds (X := X) (α := (498 : ℝ) / 1000) (by omega) (by norm_num)
      (by have := hX_y1_le_pow ((498 : ℝ) / 1000) (by norm_num); linarith)
  have hlog_sqrt : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ ((1 : ℝ) / 2 + 1 / 1000000) * Real.log (X : ℝ) := by
    have hsq_le : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
      rw [Real.sqrt_eq_rpow] at h1
      have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      push_cast; linarith
    have h := Real.log_le_log (by positivity) hsq_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at h
    have hlog2_le : Real.log 2 ≤ (1 / 1000000 : ℝ) * Real.log (X : ℝ) := by
      have h0 : 0 ≤ Real.log (P₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hP₀_pos)
      have h216 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    linarith
  have hDA_div_ge : ∀ p : ℕ, p < z₂ → 1 ≤ p → P₂ ≤ D_B / p ∧ P₀ * D₁ ≤ D_B / p ∧ P₀ ≤ D_B / p := by
    intro p hpz hp1
    have hp_le : (p : ℝ) ≤ (X : ℝ) ^ ((1002 : ℝ) / 4000) :=
      (by exact_mod_cast hpz.le : (p : ℝ) ≤ (z₂ : ℝ)).trans
        (by rw [hz2_eq]; exact Nat.floor_le (by positivity))
    have hDB_ge : (X : ℝ) ^ ((498 : ℝ) / 1000) / 2 ≤ (D_B : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((498 : ℝ) / 1000))
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((498 : ℝ) / 1000) := by
        have := hX_y1_le_pow ((498 : ℝ) / 1000) (by norm_num); linarith
      dsimp only [D_B]; linarith
    have hquot : 2 * ((max P₂ (max (P₀ * D₁) P₀) : ℕ) : ℝ) + 2 ≤ (D_B : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp1 : (0 : ℝ) < (p : ℝ))]
      have hmul : (2 * ((max P₂ (max (P₀ * D₁) P₀) : ℕ) : ℝ) + 2) * (p : ℝ) ≤
          ((X : ℝ) ^ ((24 : ℝ) / 100) / 2) * (X : ℝ) ^ ((1002 : ℝ) / 4000) :=
        mul_le_mul (by linarith) hp_le (by positivity) (by positivity)
      have hpow_eq : (X : ℝ) ^ ((24 : ℝ) / 100) * (X : ℝ) ^ ((1002 : ℝ) / 4000) ≤
          (X : ℝ) ^ ((498 : ℝ) / 1000) := by
        rw [← Real.rpow_add hXpos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      linarith
    have hnat : max P₂ (max (P₀ * D₁) P₀) ≤ D_B / p := by
      have hdiv_ge : (D_B : ℝ) / (p : ℝ) - 1 ≤ ((D_B / p : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one ((D_B : ℝ) / (p : ℝ))
        rw [Nat.floor_div_eq_div] at this; linarith
      exact_mod_cast (by linarith : ((max P₂ (max (P₀ * D₁) P₀) : ℕ) : ℝ) ≤ ((D_B / p : ℕ) : ℝ))
    exact ⟨le_trans (le_max_left _ _) hnat,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnat,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnat⟩
  set P_T3 := (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime
  have hsum_all :
      (∑ p ∈ P_T3, ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m)) -
      (∑ p ∈ P_T3, ∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m)) ≤
      (∑ p ∈ P_T3, t3MainTerm y₂ P₀ z₂ D_A D_B M_X p) +
      (∑ p ∈ P_T3, shiftedTypeIErr X p (D_A / p) f_A M_X) +
      (∑ p ∈ P_T3, shiftedTypeIErr X p (D_B / p) f_B M_X) +
      (∑ p ∈ P_T3, (f_A p + f_B p)) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ p ∈ P_T3, ((∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_A (p * m)) -
            (∑ m ∈ siftSet (X / p) (max 2 (min p (z₂ / p))), f_B (p * m)))
        ≤ ∑ p ∈ P_T3, (t3MainTerm y₂ P₀ z₂ D_A D_B M_X p +
            shiftedTypeIErr X p (D_A / p) f_A M_X +
            shiftedTypeIErr X p (D_B / p) f_B M_X + (f_A p + f_B p)) :=
          Finset.sum_le_sum (fun p hp =>
            t3_pointwise_bound hX100k hy₀_big hy₀₁ hy₁_le_y₂ hD₁_big hP₀_pos hz1_ge_y2
              hz2_eq rfl hDB_le_DA (hz1_le_ztail.trans hztail_le_z2) hX_y1_le_pow
              hXlog' hlog_z2 hlog_DB hDA_div_ge hstep1 f_A f_B M_X hA_nn hB_nn hA_even hB_even hM_nn hp)
      _ = _ := by simp only [Finset.sum_add_distrib]
  have herrA_sum := sum_shiftedTypeIErr_le_typeI (X := X) (D := D_A) P_T3
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, le_trans hz1_ge_3 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩)
    f_A M_X
  have herrB_sum := sum_shiftedTypeIErr_le_typeI (X := X) (D := D_B) P_T3
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, le_trans hz1_ge_3 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩)
    f_B M_X
  have hP_split : P_T3 =
      (Finset.Icc z₁ (z_tail - 1)).filter Nat.Prime ∪
      (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime := by
    ext p; simp only [P_T3, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hpt : p < z_tail
      · exact Or.inl ⟨⟨h1, by omega⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hP_disj : Disjoint
      ((Finset.Icc z₁ (z_tail - 1)).filter Nat.Prime)
      ((Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  have hmain_60 := t3_panels_total_bound hX100k (by omega) (by omega) hP₀_pos hCmert_pos hCsum_pos hM_nn
    hz1_eq rfl hz2_eq hz2_le_DB hDB_le_DA hmert hsum_rho hX_y1_le_pow hXlog' hXmert' hXsum'
    hlog_z2 hlog_DA hlog_DB hlog_sqrt (fun q hq1 hq2 => (hDA_div_ge q hq1 hq2).2.1)
  have htail_bound := t3_tail_bound hX100k (by omega) (by omega) hP₀_pos hCsum_pos hM_nn
    rfl hz2_eq hz2_le_DB hDB_le_DA hy₂_mert hmert hsum_rho hX_y1_le_pow hXlog' hXsum'
    hlog_z2 hlog_DB hlog_sqrt (fun q hq1 hq2 => (hDA_div_ge q hq1 hq2).2.1)
  have hmain_all : (∑ p ∈ P_T3, t3MainTerm y₂ P₀ z₂ D_A D_B M_X p) ≤
      ((85 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) * M_X := by
    rw [hP_split, Finset.sum_union hP_disj]
    have hmain_60' : (∑ p ∈ (Finset.Icc z₁ (z_tail - 1)).filter Nat.Prime,
        t3MainTerm y₂ P₀ z₂ D_A D_B M_X p) ≤
        ((848 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X := hmain_60
    have htail' : (∑ p ∈ (Finset.Icc z_tail (z₂ - 1)).filter Nat.Prime,
        t3MainTerm y₂ P₀ z₂ D_A D_B M_X p) ≤
        ((2 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X := htail_bound
    have hW_pos : 0 < sieveProd (Nat.sqrt X + 1) := sieveProd_pos _
    have h85 : ((848 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X +
        ((2 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_X ≤
        ((85 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) * M_X := by nlinarith
    linarith [hmain_60', htail', h85]
  linarith [hsum_all, hmain_all, herrA_sum, herrB_sum]

end MainTheorem

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

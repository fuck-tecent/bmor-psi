import Mathlib

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Levels.Constants
/-! # Normalization for the finite walk of §A.18

At depth J the ratio indexed by j is the ratio from level j to j+1.
The proof uses real scores. The correlation entering a score is the real
part of the harmonic pairing.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- Finite parameter data. The bounds required of them are separated out
so that the walk may be applied with an other choice of step count. -/
structure Params where
  J : ℕ
  N : ℕ
  δ : ℝ
  ξ : ℝ
  ε : ℝ
  K : ℝ

namespace Params

def q (p : Params) : ℝ := p.δ ^ 2
def θ (p : Params) : ℝ := 1 / (4 * (p.J : ℝ))
def g (p : Params) : ℝ := p.θ ^ 2 * p.q ^ 2 / 100
def factor (p : Params) : ℝ := 20 / p.q
def ratio (p : Params) (j : ℕ) : ℝ := p.q * (1 - 2 * p.θ) ^ j

/-- The score divisor at level j. -/
def D (p : Params) : ℕ → ℝ
  | 0 => 1
  | j + 1 => p.ratio j * p.D j

@[simp] theorem D_zero (p : Params) : p.D 0 = 1 := rfl

theorem D_succ (p : Params) (j : ℕ) :
    p.D (j + 1) = p.ratio j * p.D j := by rw [D]

@[simp] theorem D_one (p : Params) : p.D 1 = p.q := by
  rw [D_succ, D_zero, ratio, pow_zero, mul_one, mul_one]

theorem ratio_succ (p : Params) (j : ℕ) :
    p.ratio (j + 1) = (1 - 2 * p.θ) * p.ratio j := by
  rw [ratio, pow_succ, ratio]
  ring

def radius (p : Params) (n : ℕ) : ℝ := 2 + 3 * (n : ℝ) * p.ξ
def cost (p : Params) (n : ℕ) : ℝ := p.factor ^ n
def target (p : Params) (n : ℕ) : ℝ :=
  (1 + p.g) ^ n * (p.δ / (8 * p.q))

@[simp] theorem radius_zero (p : Params) : p.radius 0 = 2 := by simp [radius]
@[simp] theorem cost_zero (p : Params) : p.cost 0 = 1 := by simp [cost]
@[simp] theorem target_zero (p : Params) : p.target 0 = p.δ / (8 * p.q) := by simp [target]

theorem radius_succ (p : Params) (n : ℕ) :
    p.radius (n + 1) = p.radius n + 3 * p.ξ := by
  simp only [radius, Nat.cast_add, Nat.cast_one]
  ring

theorem cost_succ (p : Params) (n : ℕ) :
    p.cost (n + 1) = p.factor * p.cost n := pow_succ' _ _

theorem target_succ (p : Params) (n : ℕ) :
    p.target (n + 1) = (1 + p.g) * p.target n := by
  rw [target, pow_succ', target, mul_assoc]

end Params

/-- Numerical room for N moves, followed by up to J unnormalized lowerings.
The standard schedule below supplies all of these inequalities. -/
structure Regular (p : Params) : Prop where
  depth : 2 ≤ p.J
  delta_pos : 0 < p.δ
  delta_small : p.δ ≤ 1 / 200
  eps_nonneg : 0 ≤ p.ε
  eps_small : p.ε ≤ p.θ * p.q / 100
  xi_nonneg : 0 ≤ p.ξ
  walk_width : 3 * (p.N : ℝ) * p.ξ ≤ 1 / 2
  descent_width : (p.J : ℝ) * p.ξ ≤ 1 / 2
  total_cost : p.cost p.N * (3 : ℝ) ^ p.J ≤ p.K
  amplification : 20 * (2 / p.q) ^ p.J < (1 + p.g) ^ p.N

namespace Regular

variable {p : Params} (h : Regular p)
include h

theorem depth_real : 2 ≤ (p.J : ℝ) := by exact_mod_cast h.depth

theorem theta_pos : 0 < p.θ := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  positivity

theorem theta_le : p.θ ≤ 1 / 8 := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  rw [div_le_iff₀ (by positivity)]
  linarith [h.depth_real]

theorem theta_depth : p.θ * (p.J : ℝ) = 1 / 4 := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  field_simp

theorem q_pos : 0 < p.q := pow_pos h.delta_pos _

theorem q_le : p.q ≤ 1 := by
  unfold Params.q
  exact pow_le_one₀ h.delta_pos.le (by linarith [h.delta_small])

theorem g_pos : 0 < p.g := by
  have := h.theta_pos
  have := h.q_pos
  unfold Params.g
  positivity

theorem g_small : p.g ≤ p.θ / 100 := by
  unfold Params.g
  have ht : p.θ ^ 2 ≤ p.θ := by
    nlinarith [h.theta_pos, h.theta_le]
  have hq : p.q ^ 2 ≤ 1 := pow_le_one₀ h.q_pos.le h.q_le
  linarith [mul_le_mul ht hq (sq_nonneg p.q) h.theta_pos.le]

theorem g_le : p.g ≤ 1 / 2 := by linarith [h.g_small, h.theta_le]

theorem eps_le : p.ε ≤ 1 / 800 := by
  linarith [h.eps_small, mul_le_mul_of_nonneg_left h.q_le h.theta_pos.le, h.theta_le]

theorem eps_depth : (p.J : ℝ) * (2 * p.ε) ≤ 1 := by
  have hJ : 0 ≤ (p.J : ℝ) := by positivity
  calc
    _ ≤ (p.J : ℝ) * (2 * (p.θ * p.q / 100)) := by gcongr; exact h.eps_small
    _ = (p.θ * (p.J : ℝ)) * p.q / 50 := by ring
    _ ≤ 1 := by rw [h.theta_depth]; linarith [h.q_le]

theorem factor_ge : 20 ≤ p.factor := by
  rw [Params.factor, le_div_iff₀ h.q_pos]
  linarith [h.q_le]

theorem ratio_upper (j : ℕ) : p.ratio j ≤ p.q := by
  have h₁ : 0 ≤ 1 - 2 * p.θ := by linarith [h.theta_le]
  have h₂ : 1 - 2 * p.θ ≤ 1 := by linarith [h.theta_pos]
  simpa [Params.ratio] using mul_le_mul_of_nonneg_left (pow_le_one₀ h₁ h₂ (n := j)) h.q_pos.le

theorem ratio_lower {j : ℕ} (hj : j ≤ p.J) : p.q / 2 ≤ p.ratio j := by
  have hj' : (j : ℝ) ≤ (p.J : ℝ) := by exact_mod_cast hj
  have hbern := one_add_mul_le_pow (show -2 ≤ -(2 * p.θ) by linarith [h.theta_le]) j
  rw [← sub_eq_add_neg] at hbern
  have ha : 1 / 2 ≤ (1 - 2 * p.θ) ^ j := by
    linarith [mul_le_mul_of_nonneg_left hj' h.theta_pos.le, h.theta_depth]
  unfold Params.ratio
  linarith [mul_le_mul_of_nonneg_left ha h.q_pos.le]

theorem ratio_pos {j : ℕ} (hj : j ≤ p.J) : 0 < p.ratio j :=
  lt_of_lt_of_le (half_pos h.q_pos) (h.ratio_lower hj)

theorem D_lower {j : ℕ} (hj : j ≤ p.J) : (p.q / 2) ^ j ≤ p.D j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ p.J := Nat.le_of_succ_le hj
    rw [Params.D_succ, pow_succ']
    exact mul_le_mul (h.ratio_lower hj') (ih hj')
      (pow_nonneg (half_pos h.q_pos).le _) (h.ratio_pos hj').le

theorem D_pos {j : ℕ} (hj : j ≤ p.J) : 0 < p.D j :=
  lt_of_lt_of_le (pow_pos (half_pos h.q_pos) _) (h.D_lower hj)

theorem D_global {j : ℕ} (hj : j ≤ p.J) : (p.q / 2) ^ p.J ≤ p.D j := by
  exact (pow_le_pow_of_le_one (half_pos h.q_pos).le (by linarith [h.q_le]) hj).trans
    (h.D_lower hj)

theorem radius_ge (n : ℕ) : 1 ≤ p.radius n := by
  unfold Params.radius
  have := h.xi_nonneg
  linarith [show 0 ≤ 3 * (n : ℝ) * p.ξ by positivity]

theorem radius_le {n : ℕ} (hn : n ≤ p.N) : p.radius n ≤ 5 / 2 := by
  have h' : 3 * (n : ℝ) * p.ξ ≤ 3 * (p.N : ℝ) * p.ξ := by
    have := h.xi_nonneg
    gcongr
  unfold Params.radius
  linarith [h.walk_width]

theorem cost_ge (n : ℕ) : 1 ≤ p.cost n :=
  one_le_pow₀ (by linarith [h.factor_ge] : 1 ≤ p.factor)

theorem cost_descent {n : ℕ} (hn : n ≤ p.N) {j : ℕ} (hj : j ≤ p.J) :
    p.cost n * (3 : ℝ) ^ j ≤ p.K := by
  apply le_trans _ h.total_cost
  have hf : 1 ≤ p.factor := by linarith [h.factor_ge]
  exact mul_le_mul (pow_le_pow_right₀ hf hn)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj)
    (by positivity) (le_trans zero_le_one (h.cost_ge _))

theorem cost_le {n : ℕ} (hn : n ≤ p.N) : p.cost n ≤ p.K := by
  simpa using h.cost_descent hn (Nat.zero_le p.J)

theorem target_ge (n : ℕ) : 25 ≤ p.target n := by
  have h₁ : 25 ≤ p.δ / (8 * p.q) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) h.q_pos), Params.q]
    nlinarith only [mul_le_mul_of_nonneg_left h.delta_small h.delta_pos.le]
  unfold Params.target
  exact le_trans h₁ (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by linarith [h.g_pos])))

theorem target_pos (n : ℕ) : 0 < p.target n := by linarith [h.target_ge n]

theorem final_target {j : ℕ} (hj : j ≤ p.J) : 20 < p.target p.N * p.D j := by
  have hq := h.q_pos
  have hmul : (2 / p.q) ^ p.J * (p.q / 2) ^ p.J = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hq.ne', div_self (by norm_num : (2:ℝ) ≠ 0), one_pow]
  have htarget : (1 + p.g) ^ p.N ≤ p.target p.N := by
    have hinit := h.target_ge 0
    rw [Params.target_zero] at hinit
    exact le_mul_of_one_le_right (pow_nonneg (by linarith [h.g_pos]) _) (by linarith)
  calc
    20 = 20 * (2 / p.q) ^ p.J * (p.q / 2) ^ p.J := by rw [mul_assoc, hmul, mul_one]
    _ < p.target p.N * (p.q / 2) ^ p.J :=
      mul_lt_mul_of_pos_right (h.amplification.trans_le htarget) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.D_global hj) (h.target_pos _).le

end Regular
end Chowla.Levels
end
end

-- Chowla.Levels.Scalar
/-! # Scalar estimates for one move

The inputs in RaiseBound are one-sided consequences of the three estimates
in Lemma A.5. The norm bound for lowering is derived from them, including
its error constant.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- Here v is the norm after lowering, c the norm of the raised test,
r the real part of its lowered pairing against the original test,
and b the norm after raising and lowering. -/
structure RaiseBound (ε v c r b : ℝ) : Prop where
  top : c ^ 2 ≤ v ^ 2 + ε ^ 2
  cross : v ^ 2 - ε ^ 2 ≤ r
  back : b ^ 2 ≤ v ^ 2 + ε ^ 2

namespace RaiseBound

variable {ε v c r b a : ℝ}

/-- A direct conversion from the sum-of-errors form of Lemma A.5. -/
theorem of_sum (err : |c ^ 2 - v ^ 2| + |r - v ^ 2| + max 0 (b ^ 2 - v ^ 2) ≤ ε ^ 2) :
    RaiseBound ε v c r b := by
  have hc := abs_nonneg (c ^ 2 - v ^ 2)
  have hr := abs_nonneg (r - v ^ 2)
  have hb : 0 ≤ max 0 (b ^ 2 - v ^ 2) := le_max_left _ _
  constructor
  · linarith [le_abs_self (c ^ 2 - v ^ 2)]
  · linarith [neg_le_abs (r - v ^ 2)]
  · linarith [le_max_right (0:ℝ) (b ^ 2 - v ^ 2)]

theorem raised_le (e : RaiseBound ε v c r b) (hv : 0 ≤ v) (he : 0 ≤ ε) :
    c ≤ v + ε := by
  by_contra! h
  nlinarith only [e.top, mul_nonneg hv he,
    mul_pos (sub_pos.mpr h) (show 0 < c + (v + ε) by linarith)]

/-- Test the square of the difference with the lowered raised word. -/
theorem lowered_le (e : RaiseBound ε v c r b) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hd : 0 ≤ a ^ 2 - 2 * r + b ^ 2) : v ≤ a + 2 * ε := by
  have hv : v ^ 2 ≤ a ^ 2 + 3 * ε ^ 2 := by linarith [e.cross, e.back]
  by_contra! h
  nlinarith only [hv, mul_nonneg ha he, sq_nonneg ε,
    mul_pos (sub_pos.mpr h) (show 0 < v + (a + 2 * ε) by linarith)]

end RaiseBound

namespace Params

/-- The denominator in the move that keeps the level unchanged. -/
def divisor (p : Params) (v : ℝ) : ℝ := 1 - p.θ * (1 - p.θ) * v ^ 2

end Params

namespace Regular

variable {p : Params} (h : Regular p)
include h

theorem down_cost {j : ℕ} (hj : j ≤ p.J) :
    (1 + p.g) / p.ratio j * 3 ≤ p.factor := by
  rw [div_mul_eq_mul_div, Params.factor, div_le_div_iff₀ (h.ratio_pos hj) h.q_pos]
  linarith [h.ratio_lower hj, mul_le_mul_of_nonneg_right h.g_le h.q_pos.le, h.q_pos]

theorem large_of_not_down {j : ℕ} (hj : j ≤ p.J) {v : ℝ} (hv : 0 ≤ v)
    (fail : p.ratio j / (1 + p.g) < v) : p.q / 3 < v := by
  rw [div_lt_iff₀ (by linarith [h.g_pos])] at fail
  linarith [h.ratio_lower hj, mul_le_mul_of_nonneg_right h.g_le hv]

theorem up_cost {v : ℝ} (hlarge : p.q / 3 < v) :
    (1 / (v + p.ε)) * 2 ≤ p.factor := by
  have hpos : 0 < v + p.ε := by linarith [h.eps_nonneg, h.q_pos]
  rw [div_mul_eq_mul_div, Params.factor, div_le_div_iff₀ hpos h.q_pos]
  linarith [h.eps_nonneg, h.q_pos]

theorem divisor_ge {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    1 / 2 ≤ p.divisor v := by
  have hv2 : v ^ 2 ≤ 4 := by nlinarith
  have ht : p.θ * (1 - p.θ) ≤ 1 / 8 := by nlinarith [h.theta_le]
  unfold Params.divisor
  linarith [mul_le_mul ht hv2 (sq_nonneg v) (by norm_num : (0:ℝ) ≤ 1/8)]

theorem divisor_le (v : ℝ) : p.divisor v ≤ 1 := by
  have ht : 0 ≤ 1 - p.θ := by linarith [h.theta_le]
  exact sub_le_self _ (mul_nonneg (mul_nonneg h.theta_pos.le ht) (sq_nonneg v))

theorem stay_cost {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    (1 / p.divisor v) * (1 + 6 * p.θ) ≤ p.factor := by
  have hD := h.divisor_ge hv hv'
  apply le_trans _ h.factor_ge
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < p.divisor v)]
  linarith [h.theta_le]

/-- The margin when the downward step is unavailable. -/
theorem eps_large {v : ℝ} (hlarge : p.q / 3 < v) :
    p.ε ≤ 3 * p.θ * v / 100 := by
  linarith [h.eps_small, mul_lt_mul_of_pos_left hlarge h.theta_pos]

/-- If neither normalized adjacent move works, this is the coefficient
on the correlation of the lowered raised test. -/
theorem adjacent_bound {j : ℕ} {v : ℝ} (hlarge : p.q / 3 < v)
    (fail : p.ratio j / (1 + p.g) < v) :
    (1 + p.g) * p.ratio (j + 1) * (v + p.ε) ≤
      (1 - 3 * p.θ / 2) * v ^ 2 := by
  have hv : 0 < v := by linarith [h.q_pos]
  have he := h.eps_nonneg
  have ht := h.theta_pos
  have hg := h.g_pos
  have hd : 0 ≤ 1 - 2 * p.θ := by linarith [h.theta_le]
  rw [div_lt_iff₀ (by linarith : 0 < 1 + p.g)] at fail
  have hm : (1 + p.g) * (v + p.ε) ≤ (1 + p.θ / 10) * v := by
    linarith [mul_le_mul_of_nonneg_right h.g_le he,
      mul_le_mul_of_nonneg_right h.g_small hv.le, h.eps_large hlarge]
  have hn : (1 + p.g) * (1 + p.θ / 10) ≤ 1 + p.θ / 2 := by
    linarith [mul_le_mul_of_nonneg_right h.g_le ht.le, h.g_small]
  have hb : (1 - 2 * p.θ) * (1 + p.θ / 2) ≤ 1 - 3 * p.θ / 2 := by
    nlinarith [sq_nonneg p.θ]
  rw [Params.ratio_succ]
  calc
    _ ≤ (1 + p.g) * ((1 - 2 * p.θ) * (v * (1 + p.g))) * (v + p.ε) := by
      gcongr
    _ = (1 - 2 * p.θ) * v * (1 + p.g) * ((1 + p.g) * (v + p.ε)) := by ring
    _ ≤ (1 - 2 * p.θ) * v * (1 + p.g) * ((1 + p.θ / 10) * v) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (1 - 2 * p.θ) * ((1 + p.g) * (1 + p.θ / 10)) * v ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hn hd).trans hb) (sq_nonneg _)

/-- The norm after subtracting θ times the correction fits the new denominator. -/
theorem stay_square {a v c r b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hlarge : p.q / 3 < v) (e : RaiseBound p.ε v c r b) :
    a ^ 2 - 2 * p.θ * r + p.θ ^ 2 * b ^ 2 ≤ p.divisor v ^ 2 := by
  have ht := h.theta_pos
  have hv : 0 < v := by linarith [h.q_pos]
  have he : p.ε ≤ p.θ * v := by linarith [h.eps_large hlarge, mul_pos ht hv]
  have hsq : p.ε ^ 2 ≤ p.θ ^ 2 * v ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h.eps_nonneg he _
  have hcoef : 2 * p.θ + p.θ ^ 2 ≤ 1 := by nlinarith [h.theta_le]
  have herr : (2 * p.θ + p.θ ^ 2) * p.ε ^ 2 ≤ p.θ ^ 2 * v ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hcoef).trans hsq
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha ha'
  have hl := mul_le_mul_of_nonneg_left e.cross ht.le
  have hu := mul_le_mul_of_nonneg_left e.back (sq_nonneg p.θ)
  calc
    _ ≤ 1 - 2 * p.θ * (1 - p.θ) * v ^ 2 := by linarith only [ha2, hl, hu, herr]
    _ ≤ p.divisor v ^ 2 := by
      unfold Params.divisor
      linarith only [sq_nonneg (p.θ * (1 - p.θ) * v ^ 2)]

/-- Normalization of the same-level correction increases the score by 1+g. -/
theorem stay_gain {v : ℝ} (hlarge : p.q / 3 < v) :
    (1 + p.g) * p.divisor v ≤ 1 - p.θ * ((1 - 3 * p.θ / 2) * v ^ 2) := by
  have hv : 0 < v := by linarith [h.q_pos]
  have hv2 : p.q ^ 2 ≤ 9 * v ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3 * v - p.q by linarith) (show 0 ≤ 3 * v + p.q by
      linarith [h.q_pos])]
  have hg : p.g ≤ p.θ ^ 2 * v ^ 2 / 2 := by
    unfold Params.g
    linarith [mul_le_mul_of_nonneg_left hv2 (sq_nonneg p.θ),
      mul_nonneg (sq_nonneg p.θ) (sq_nonneg v)]
  have h₁ : p.g * p.divisor v ≤ p.g := mul_le_of_le_one_right h.g_pos.le (h.divisor_le _)
  rw [add_mul, one_mul]
  apply le_trans (add_le_add_right h₁ _)
  unfold Params.divisor
  linarith only [hg]

end Regular
end Chowla.Levels
end
end

-- Chowla.Levels.Scheme
/-! # Abstract harmonic tests for the finite walk

A test can be a complex-valued sequence. Only its real pairings and
squared-norm identity are needed. No Hilbert structure on the ambient
type of all functions is required. In particular the identities that
involve sums have hypotheses of admissibility (hence finite support in
the sequence application).
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- The predicate test j r k A records support radius r and upper cost k
at level j. Level zero can ignore cost. The predicate itself places no
upper limit on the two budgets. Budget limits enter only the estimates. -/
structure Scheme (T : Type*) where
  test : ℕ → ℝ → ℝ → T → Prop
  U : T → T
  size : T → ℝ
  cross : T → T → ℝ
  pair : ℕ → T → ℝ

namespace Scheme

variable {T : Type*} (M : Scheme T)

/-- The normalized real pairing, in the convention of §A.18. -/
def score (p : Params) (j : ℕ) (a : T) : ℝ := M.pair j a / p.D j

/-- A state after n moves. Store the score inequality after clearing the denominator. -/
structure State (p : Params) (n j : ℕ) (a : T) : Prop where
  level : j ≤ p.J
  legal : M.test j (p.radius n) (p.cost n) a
  unit : M.size a ≤ 1
  value : p.target n * p.D j ≤ M.pair j a

theorem State.score_ge {M : Scheme T} {p : Params} {n j : ℕ} {a : T}
    (s : M.State p n j a) (h : Regular p) : p.target n ≤ M.score p j a :=
  (le_div_iff₀ (h.D_pos s.level)).2 s.value

variable [SMul ℝ T] [Sub T]

/-- Structural facts about admissible tests. The center of support and
block length are encoded in the level. The scalar in these rules is real. -/
structure Rules (ξ : ℝ) : Prop where
  nonneg (a : T) : 0 ≤ M.size a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : T} :
    M.test j r k a → r ≤ r' → k ≤ k' → M.test j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : T} :
    M.test j r k a → 0 ≤ t → M.test j r (t * k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : T} :
    M.test j r k a → M.test j r l b → M.test j r (k + l) (a - b)
  size_scale {j : ℕ} {r k t : ℝ} {a : T} :
    M.test j r k a → 0 ≤ t → M.size (t • a) = t * M.size a
  size_sub {j : ℕ} {r r' k l : ℝ} {a b : T} (t : ℝ) :
    M.test j r k a → M.test j r' l b →
    M.size (a - t • b) ^ 2 =
      M.size a ^ 2 - 2 * t * M.cross a b + t ^ 2 * M.size b ^ 2
  pair_scale {j : ℕ} {r k : ℝ} {a : T} (t : ℝ) :
    M.test j r k a → M.pair j (t • a) = t * M.pair j a
  pair_sub {j : ℕ} {r r' k l : ℝ} {a b : T} (t : ℝ) :
    M.test j r k a → M.test j r' l b →
    M.pair j (a - t • b) = M.pair j a - t * M.pair j b
  lower {j : ℕ} {r k : ℝ} {a : T} :
    M.test (j + 1) r k a → M.test j (r + ξ) (3 * k) (M.U a)
  recurrence {j : ℕ} {r k : ℝ} {a : T} :
    M.test (j + 1) r k a → M.pair (j + 1) a = M.pair j (M.U a)

/-- Local analytic inputs. The raising estimate is the one-sided form
of Lemma A.5. The terminal estimate uses only normalized tests at J.
The estimate at level zero has to hold for non-unit inputs too. -/
structure Inputs (p : Params) : Prop extends M.Rules p.ξ where
  raise {j : ℕ} {r k : ℝ} {a : T} :
    1 ≤ j → j < p.J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test j r k a →
    ∃ c : T, M.test (j + 1) (r + 2 * p.ξ) (2 * k) c ∧
      RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c))
  low {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test 0 r k a → M.pair 0 a ≤ 10 * M.size a
  terminal {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test p.J r k a → M.size a ≤ 1 →
    M.pair p.J a ≤ 10 * (p.q / 2) ^ p.J

namespace Inputs

variable {M : Scheme T} {p : Params} (H : M.Inputs p)
include H

theorem contraction {j : ℕ} {r k : ℝ} {a c : T} (he : 0 ≤ p.ε)
    (ha : M.test j r k a) (hc : M.test (j+1) (r + 2*p.ξ) (2*k) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c))) :
    M.size (M.U a) ≤ M.size a + 2 * p.ε := by
  apply e.lowered_le (H.nonneg _) he
  have hs := sq_nonneg (M.size (a - (1:ℝ) • M.U c))
  rw [H.size_sub 1 ha (H.lower hc)] at hs
  simpa only [mul_one, one_pow, one_mul] using hs

/-- Iterating just the unnormalized lowering. The total budget and radius
are hypotheses so the estimate at the next lower level needs no slack. -/
theorem descent (h : Regular p) {j : ℕ} (hj : j < p.J) {r k : ℝ} {a : T}
    (hr : 1 ≤ r) (hr' : r + (j : ℝ) * p.ξ ≤ 3)
    (hk : 1 ≤ k) (hk' : k * 3 ^ j ≤ p.K) (ha : M.test j r k a) :
    M.pair j a ≤ 10 * (M.size a + (j : ℝ) * (2 * p.ε)) := by
  induction j generalizing r k a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hr' hk' ⊢
    exact H.low hr hr' hk hk' ha
  | succ j ih =>
    have hξ := h.xi_nonneg
    have hr₃ : r ≤ 3 := by
      linarith [show 0 ≤ ((j + 1 : ℕ) : ℝ) * p.ξ by positivity]
    have hk₃ : k ≤ p.K :=
      (le_mul_of_one_le_right (by linarith : 0 ≤ k)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hk'
    obtain ⟨c, hc, e⟩ := H.raise (Nat.succ_pos _) hj hr hr₃ hk hk₃ ha
    have hv := H.contraction h.eps_nonneg ha hc e
    have hrstep : r + p.ξ + (j : ℝ) * p.ξ ≤ 3 := by
      rw [Nat.cast_succ] at hr'
      linarith
    have hkstep : 3 * k * 3 ^ j ≤ p.K := by
      rw [pow_succ] at hk'
      linarith
    have hstep := ih (Nat.lt_of_succ_lt hj) (by linarith : 1 ≤ r + p.ξ)
      hrstep (by linarith : 1 ≤ 3 * k) hkstep (H.lower ha)
    rw [H.recurrence ha, Nat.cast_succ]
    linarith only [hv, hstep]

/-- The bound (E:all) over the whole interior, derived from the base. -/
theorem interior_bound (h : Regular p) {j : ℕ} {r k : ℝ} {a : T}
    (hj : j < p.J) (hr : 1 ≤ r) (hr' : r ≤ 5 / 2)
    (hk : 1 ≤ k) (hk' : k * 3 ^ j ≤ p.K)
    (ha : M.test j r k a) (hu : M.size a ≤ 1) : M.pair j a ≤ 20 := by
  have hj' : (j : ℝ) ≤ p.J := by exact_mod_cast hj.le
  have hr₃ : r + (j : ℝ) * p.ξ ≤ 3 := by
    linarith [h.descent_width, mul_le_mul_of_nonneg_right hj' h.xi_nonneg]
  have hd := H.descent h hj hr hr₃ hk hk' ha
  have he : 0 ≤ 2 * p.ε := by linarith [h.eps_nonneg]
  linarith only [hd, hu, h.eps_depth, mul_le_mul_of_nonneg_right hj' he]

/-- Endpoints cannot accommodate even the initial score. -/
theorem interior (h : Regular p) {n j : ℕ} {a : T} (hn : n ≤ p.N)
    (s : M.State p n j a) : 1 ≤ j ∧ j < p.J := by
  have hr := h.radius_ge n
  have hr' : p.radius n ≤ 3 := by linarith [h.radius_le hn]
  have hk := h.cost_ge n
  have hk' := h.cost_le hn
  constructor
  · by_contra! hj
    have : j = 0 := by omega
    subst j
    have hlo := H.low hr hr' hk hk' s.legal
    have hval := s.value
    rw [Params.D_zero, mul_one] at hval
    linarith [s.unit, h.target_ge n]
  · refine lt_of_le_of_ne s.level ?_
    intro heq
    subst j
    have hhi := H.terminal hr hr' hk hk' s.legal s.unit
    have hscale := h.D_lower (le_refl p.J)
    have hpos := h.D_pos (le_refl p.J)
    linarith only [hhi, s.value, hscale, hpos,
      mul_le_mul_of_nonneg_right (h.target_ge n) hpos.le]

end Inputs
end Scheme
end Chowla.Levels
end
end

-- Chowla.Levels.Schedule
/-! # Explicit numerical parameters for §A.18

Use the reciprocal t = 1/δ. Then z = t^100, the walk has exactly ⌈t^5⌉
moves, and both its cost and the subsequent descent fit in exp(t^50).
All estimates are finite, with an explicit sufficient threshold on t.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- The schedule of §A.18 in terms of t = 1/δ. -/
def schedule (J : ℕ) (t : ℝ) : Params where
  J := J
  N := ⌈t ^ 5⌉₊
  δ := 1 / t
  ξ := (1 / t) ^ 10
  ε := Real.exp (-(t ^ 100 / 4))
  K := Real.exp (t ^ 50)

/-- Explicit size condition sufficient for the walk. -/
structure Large (J : ℕ) (t : ℝ) : Prop where
  depth : 2 ≤ J
  big : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ t

namespace Large

variable {J : ℕ} {t : ℝ} (h : Large J t)
include h

theorem depth_real : 2 ≤ (J : ℝ) := by exact_mod_cast h.depth

theorem depth_one : 1 ≤ (J : ℝ) := by linarith [h.depth_real]

theorem depth_pos : 0 < (J : ℝ) := by linarith [h.depth_real]

theorem depth_bound : 100000 * (J : ℝ) ≤ t := by
  have h₃ : (J : ℝ) ≤ (J : ℝ) ^ 3 := le_self_pow₀ h.depth_one (by decide)
  have h₄ : 1 ≤ 100000 * (J : ℝ) ^ 3 := by linarith [h.depth_one]
  exact le_trans (by linarith : 100000 * (J : ℝ) ≤ 100000 * (J : ℝ) ^ 3)
    ((le_self_pow₀ h₄ (by decide : 2 ≠ (0:ℕ))).trans h.big)

theorem t_bound : 200 ≤ t := by linarith [h.depth_real, h.depth_bound]
theorem t_one : 1 ≤ t := by linarith [h.t_bound]
theorem t_pos : 0 < t := by linarith [h.t_bound]

theorem n_le : ((schedule J t).N : ℝ) ≤ 2 * t ^ 5 := by
  have h₁ : 1 ≤ t ^ 5 := one_le_pow₀ h.t_one
  change (⌈t ^ 5⌉₊ : ℝ) ≤ _
  linarith [(Nat.ceil_lt_add_one (show 0 ≤ t ^ 5 by linarith))]

theorem small_error : (schedule J t).ε ≤ (schedule J t).θ * (schedule J t).q / 100 := by
  have ht := h.t_pos
  have hJ := h.depth_pos
  have h₁ : 1600 * (J : ℝ) * t ^ 2 ≤ t ^ 3 := by
    rw [pow_succ' t 2]
    exact mul_le_mul_of_nonneg_right (by linarith [h.depth_bound]) (sq_nonneg _)
  have h₂ : 400 * (J : ℝ) * t ^ 2 ≤ Real.exp (t ^ 100 / 4) := by
    linarith only [h₁, pow_le_pow_right₀ h.t_one (by decide : 3 ≤ 100),
      Real.add_one_le_exp (t ^ 100 / 4)]
  change Real.exp (-(t ^ 100 / 4)) ≤ 1 / (4 * (J : ℝ)) * (1 / t) ^ 2 / 100
  rw [Real.exp_neg, ← one_div]
  calc
    _ ≤ 1 / (400 * (J : ℝ) * t ^ 2) := one_div_le_one_div_of_le (by positivity) h₂
    _ = _ := by field_simp; ring

theorem width_walk : 3 * ((schedule J t).N : ℝ) * (schedule J t).ξ ≤ 1 / 2 := by
  have ht := h.t_pos
  have ht₅ : 12 ≤ t ^ 5 := by
    linarith [h.t_bound, le_self_pow₀ h.t_one (by decide : 5 ≠ (0:ℕ))]
  change _ * (1 / t) ^ 10 ≤ _
  calc
    _ ≤ 3 * (2 * t ^ 5) * (1 / t) ^ 10 := by gcongr; exact h.n_le
    _ = 6 / t ^ 5 := by field_simp; ring
    _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith

theorem width_descent : (J : ℝ) * (schedule J t).ξ ≤ 1 / 2 := by
  have ht := h.t_pos
  change (J : ℝ) * (1 / t) ^ 10 ≤ _
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith [le_self_pow₀ h.t_one (by decide : 10 ≠ (0:ℕ)), h.depth_bound, h.depth_one]

omit h in
private theorem pow_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) _

theorem factor_eq : (schedule J t).factor = 20 * t ^ 2 := by
  have := h.t_pos
  change 20 / (1 / t) ^ 2 = _
  field_simp

theorem cost_walk :
    (schedule J t).cost (schedule J t).N ≤ Real.exp (t ^ 50 / 2) := by
  have ht := h.t_pos
  rw [Params.cost, h.factor_eq]
  refine le_trans (pow_le_exp_mul (by positivity) _) (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ 2 * t ^ 5 * (20 * t ^ 2) := mul_le_mul_of_nonneg_right h.n_le (by positivity)
    _ = 80 * t ^ 7 / 2 := by ring
    _ ≤ t * t ^ 7 / 2 := by
      have h₁ : 80 ≤ t := by linarith [h.t_bound]
      gcongr
    _ = t ^ 8 / 2 := by ring
    _ ≤ t ^ 50 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ h.t_one (by decide)) (by norm_num)

theorem cost_descent : (3 : ℝ) ^ J ≤ Real.exp (t ^ 50 / 2) := by
  refine le_trans (pow_le_exp_mul (by norm_num) J) (Real.exp_le_exp.mpr ?_)
  linarith [le_self_pow₀ h.t_one (by decide : 50 ≠ (0:ℕ)), h.depth_bound, h.depth_one]

theorem total_cost : (schedule J t).cost (schedule J t).N * (3 : ℝ) ^ J ≤
    (schedule J t).K := by
  calc
    _ ≤ Real.exp (t ^ 50 / 2) * Real.exp (t ^ 50 / 2) :=
      mul_le_mul h.cost_walk h.cost_descent (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_halves]; rfl

theorem gain_eq : (schedule J t).g = 1 / (1600 * (J : ℝ) ^ 2 * t ^ 4) := by
  have := h.t_pos
  have := h.depth_pos
  change (1 / (4 * (J : ℝ))) ^ 2 * ((1 / t) ^ 2) ^ 2 / 100 = _
  field_simp
  ring

theorem gain_pos : 0 < (schedule J t).g := by
  have := h.t_pos
  have := h.depth_pos
  rw [h.gain_eq]
  positivity

theorem gain_le : (schedule J t).g ≤ 1 := by
  rw [h.gain_eq]
  have h₁ : 1 ≤ (J : ℝ) ^ 2 := one_le_pow₀ h.depth_one
  have h₂ : 1 ≤ t ^ 4 := one_le_pow₀ h.t_one
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (show 1 ≤ 1600 * (J : ℝ) ^ 2 * t ^ 4 by
      simpa only [one_mul] using mul_le_mul
        (show 1 ≤ 1600 * (J : ℝ) ^ 2 by linarith) h₂ zero_le_one
        (by positivity)) |>.trans (le_of_eq (one_div_one))

omit h in
private theorem exp_half_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have ha := Real.add_one_le_exp (-(x / 2))
  rw [Real.exp_neg] at ha
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + x by linarith)
  have hc : 1 ≤ (1 + x) * (Real.exp (x / 2))⁻¹ := by nlinarith
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at hc
  exact hc

/-- The exponential growth in the reciprocal of δ. -/
theorem power_lower :
    Real.exp (t / (3200 * (J : ℝ) ^ 2)) ≤ (1 + (schedule J t).g) ^ (schedule J t).N := by
  have ht := h.t_pos
  have hJ := h.depth_pos
  let p := schedule J t
  have hn : t ^ 5 ≤ (p.N : ℝ) := Nat.le_ceil _
  have hg : 0 < p.g := h.gain_pos
  calc
    _ = Real.exp (t ^ 5 * (p.g / 2)) := by
      congr 1
      dsimp only [p]
      rw [h.gain_eq]
      field_simp
      ring
    _ ≤ Real.exp ((p.N : ℝ) * (p.g / 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by positivity))
    _ ≤ (1 + p.g) ^ p.N := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_half_le hg.le h.gain_le) _

theorem exponent_gap :
    20 + (J : ℝ) * (2 + 4 * Real.sqrt t) < t / (3200 * (J : ℝ) ^ 2) := by
  have hJ := h.depth_pos
  have hs : 100000 * (J : ℝ) ^ 3 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le h.big
  have h₃ := le_self_pow₀ h.depth_one (by decide : 3 ≠ (0:ℕ))
  have hs₁ : 1 ≤ Real.sqrt t := by linarith [h.depth_one]
  have hj₁ : (J : ℝ) ≤ (J : ℝ) * Real.sqrt t :=
    le_mul_of_one_le_right hJ.le hs₁
  have hs₂ : 83200 * (J : ℝ) ^ 3 < Real.sqrt t := by linarith
  calc
    _ ≤ 26 * (J : ℝ) * Real.sqrt t := by linarith [h.depth_one]
    _ < _ := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [mul_lt_mul_of_pos_right hs₂ (show 0 < Real.sqrt t by linarith),
        Real.sq_sqrt h.t_pos.le]

theorem power_upper :
    20 * (2 / (schedule J t).q) ^ J < Real.exp (t / (3200 * (J : ℝ) ^ 2)) := by
  have ht := h.t_pos
  have hs : Real.sqrt t ≤ Real.exp (Real.sqrt t) := by
    linarith [Real.add_one_le_exp (Real.sqrt t)]
  have hs₄ : t ^ 2 ≤ Real.exp (4 * Real.sqrt t) := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt ht.le] at hh
    norm_num at hh
    exact hh
  have hrat : 2 / (schedule J t).q ≤ Real.exp (2 + 4 * Real.sqrt t) := by
    rw [Real.exp_add]
    have hq : 2 / (schedule J t).q = 2 * t ^ 2 := by
      change 2 / (1 / t) ^ 2 = _
      field_simp
    rw [hq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 2]) hs₄ (sq_nonneg _) (Real.exp_pos _).le
  have hqpos : 0 ≤ 2 / (schedule J t).q := by
    change 0 ≤ 2 / (1 / t) ^ 2
    positivity
  calc
    _ ≤ Real.exp 20 * Real.exp (2 + 4 * Real.sqrt t) ^ J :=
      mul_le_mul (by linarith [Real.add_one_le_exp 20]) (pow_le_pow_left₀ hqpos hrat J)
        (pow_nonneg hqpos _) (Real.exp_pos _).le
    _ = Real.exp (20 + (J : ℝ) * (2 + 4 * Real.sqrt t)) := by
      rw [Real.exp_add 20, Real.exp_nat_mul]
    _ < _ := Real.exp_lt_exp.mpr h.exponent_gap

theorem amplification :
    20 * (2 / (schedule J t).q) ^ J < (1 + (schedule J t).g) ^ (schedule J t).N :=
  h.power_upper.trans_le h.power_lower

theorem regular : Regular (schedule J t) where
  depth := h.depth
  delta_pos := one_div_pos.mpr h.t_pos
  delta_small := one_div_le_one_div_of_le (by norm_num) h.t_bound
  eps_nonneg := (Real.exp_pos _).le
  eps_small := h.small_error
  xi_nonneg := pow_nonneg (one_div_pos.mpr h.t_pos).le _
  walk_width := h.width_walk
  descent_width := h.width_descent
  total_cost := h.total_cost
  amplification := h.amplification

end Large
end Chowla.Levels
end
end

-- Chowla.Levels.Walk
/-! # The three normalized moves and the finite contradiction

At level j+1 try the downward move, then the upward move. If neither succeeds,
subtract a fraction of the raised and lowered test and renormalize on the
same level. The support radius and cost in State cover every other.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels.Scheme.Inputs

variable {T : Type*} [SMul ℝ T] [Sub T] {M : Scheme T} {p : Params}
variable (H : M.Inputs p) (h : Regular p)
include H h

theorem down {n j : ℕ} {a : T} (s : M.State p n (j+1) a)
    (hv : M.size (M.U a) ≤ p.ratio j / (1 + p.g)) :
    M.State p (n+1) j (((1 + p.g) / p.ratio j) • M.U a) := by
  have hj := Nat.le_of_succ_le s.level
  have hd := h.ratio_pos hj
  have hg : 0 < 1 + p.g := by linarith [h.g_pos]
  have ht := (div_pos hg hd).le
  have hu := H.lower s.legal
  refine ⟨hj, H.weaken (H.scale hu ht) ?_ ?_, ?_, ?_⟩
  · rw [Params.radius_succ]
    linarith [h.xi_nonneg]
  · rw [Params.cost_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.down_cost hj) (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hu ht]
    calc
      _ ≤ (1 + p.g) / p.ratio j * (p.ratio j / (1 + p.g)) :=
        mul_le_mul_of_nonneg_left hv ht
      _ = 1 := by field_simp
  · rw [H.pair_scale _ hu, ← H.recurrence s.legal]
    calc
      _ = (1 + p.g) / p.ratio j * (p.target n * p.D (j+1)) := by
        rw [Params.target_succ, Params.D_succ]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left s.value ht

theorem up {n j : ℕ} {a c : T} (hj : j < p.J)
    (hc : M.test (j+1) (p.radius n + 2*p.ξ) (2*p.cost n) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c)))
    (hv : p.q / 3 < M.size (M.U a))
    (val : p.target (n+1) * p.D (j+1) * (M.size (M.U a) + p.ε) ≤ M.pair (j+1) c) :
    M.State p (n+1) (j+1) ((1 / (M.size (M.U a) + p.ε)) • c) := by
  have hd : 0 < M.size (M.U a) + p.ε := by linarith [h.q_pos, h.eps_nonneg]
  have ht := (one_div_pos.mpr hd).le
  refine ⟨hj, H.weaken (H.scale hc ht) ?_ ?_, ?_, ?_⟩
  · rw [Params.radius_succ]
    linarith [h.xi_nonneg]
  · rw [Params.cost_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.up_cost hv) (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hc ht, one_div, ← div_eq_inv_mul]
    exact (div_le_one hd).2 (e.raised_le (H.nonneg _) h.eps_nonneg)
  · rw [H.pair_scale _ hc, one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ hd).2 val

/-- If the upward move fails, the recurrence bounds the pairing of the correction. -/
theorem correction_pair {n j : ℕ} {a c : T} (hj : j + 1 ≤ p.J)
    (hc : M.test (j+1+1) (p.radius n + 2*p.ξ) (2*p.cost n) c)
    (hv : p.q / 3 < M.size (M.U a))
    (hd : p.ratio j / (1 + p.g) < M.size (M.U a))
    (fail : M.pair (j+1+1) c <
      p.target (n+1) * p.D (j+1+1) * (M.size (M.U a) + p.ε)) :
    M.pair (j+1) (M.U c) ≤ p.target n * p.D (j+1) *
      ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2) := by
  rw [← H.recurrence hc]
  refine le_trans fail.le ?_
  calc
    _ = p.target n * p.D (j+1) *
        ((1 + p.g) * p.ratio (j+1) * (M.size (M.U a) + p.ε)) := by
      rw [Params.target_succ, Params.D_succ p (j+1)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.adjacent_bound hv hd)
      (mul_nonneg (h.target_pos _).le (h.D_pos hj).le)

theorem stay {n j : ℕ} {a c : T} (s : M.State p n j a)
    (hc : M.test (j+1) (p.radius n + 2*p.ξ) (2*p.cost n) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c)))
    (hv : p.q / 3 < M.size (M.U a))
    (small : M.pair j (M.U c) ≤ p.target n * p.D j *
      ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2)) :
    M.State p (n+1) j ((1 / p.divisor (M.size (M.U a))) • (a - p.θ • M.U c)) := by
  have hv₀ := H.nonneg (M.U a)
  have hv₂ : M.size (M.U a) ≤ 2 := by
    linarith [H.contraction h.eps_nonneg s.legal hc e, s.unit, h.eps_le]
  have hd : 0 < p.divisor (M.size (M.U a)) := by linarith [h.divisor_ge hv₀ hv₂]
  have ht := (one_div_pos.mpr hd).le
  have hA := H.weaken s.legal (show p.radius n ≤ p.radius (n+1) by
    rw [Params.radius_succ]; linarith [h.xi_nonneg]) le_rfl
  have hC := H.weaken (H.lower hc)
    (show p.radius n + 2 * p.ξ + p.ξ ≤ p.radius (n+1) by rw [Params.radius_succ]; linarith)
    le_rfl
  have hsub := H.sub hA (H.scale hC h.theta_pos.le)
  refine ⟨s.level, H.weaken (H.scale hsub ht) le_rfl ?_, ?_, ?_⟩
  · rw [Params.cost_succ]
    calc
      _ = 1 / p.divisor (M.size (M.U a)) * (1 + 6 * p.θ) * p.cost n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.stay_cost hv₀ hv₂)
        (zero_le_one.trans (h.cost_ge n))
  · rw [H.size_scale hsub ht, one_div, ← div_eq_inv_mul, div_le_one hd]
    have hs := h.stay_square (H.nonneg _) s.unit hv e
    rw [← H.size_sub p.θ s.legal hC] at hs
    by_contra! hbad
    have hpos := mul_pos (sub_pos.mpr hbad) (add_pos (hd.trans hbad) hd)
    nlinarith only [hs, hpos]
  · rw [H.pair_scale _ hsub, H.pair_sub p.θ s.legal hC, one_div,
      ← div_eq_inv_mul, le_div_iff₀ hd, Params.target_succ]
    have hpos := mul_pos (h.target_pos n) (h.D_pos s.level)
    calc
      _ = p.target n * p.D j * ((1 + p.g) * p.divisor (M.size (M.U a))) := by ring
      _ ≤ p.target n * p.D j * (1 - p.θ * ((1 - 3 * p.θ / 2) * M.size (M.U a) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h.stay_gain hv) hpos.le
      _ ≤ _ := by linarith only [s.value, mul_le_mul_of_nonneg_left small h.theta_pos.le]

/-- A successful adjacent move or a successful correction at the current level. -/
theorem step {n j : ℕ} {a : T} (hn : n < p.N) (s : M.State p n j a) :
    ∃ i b, M.State p (n+1) i b ∧ i ≤ j + 1 ∧ j ≤ i + 1 := by
  obtain ⟨hj₀, hj⟩ := H.interior h hn.le s
  cases j with
  | zero => omega
  | succ j =>
    by_cases hd : M.size (M.U a) ≤ p.ratio j / (1 + p.g)
    · exact ⟨j, _, H.down h s hd, by omega, le_rfl⟩
    have hv := h.large_of_not_down (Nat.le_of_succ_le s.level) (H.nonneg _) (lt_of_not_ge hd)
    have hr : p.radius n ≤ 3 := by linarith [h.radius_le hn.le]
    obtain ⟨c, hc, e⟩ := H.raise hj₀ hj (h.radius_ge _) hr (h.cost_ge _) (h.cost_le hn.le) s.legal
    by_cases hu : p.target (n+1) * p.D (j+1+1) * (M.size (M.U a) + p.ε) ≤ M.pair (j+1+1) c
    · exact ⟨j+1+1, _, H.up h hj hc e hv hu, le_rfl, by omega⟩
    have small := H.correction_pair h s.level hc hv (lt_of_not_ge hd) (lt_of_not_ge hu)
    exact ⟨j+1, _, H.stay h s hc e hv small, by omega, by omega⟩

/-- Begin at level one and iterate every move while it is needed. -/
theorem iterate {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1)
    (hv : p.δ / 8 ≤ M.pair 1 a) {n : ℕ} (hn : n ≤ p.N) :
    ∃ j b, M.State p n j b := by
  induction n with
  | zero =>
    refine ⟨1, a, Nat.le_trans (by decide : 1 ≤ 2) h.depth, ?_, hu, ?_⟩
    · simpa only [Params.radius_zero, Params.cost_zero] using ha
    · rw [Params.target_zero, Params.D_one]
      convert hv using 1
      have := h.q_pos
      field_simp
  | succ n ih =>
    obtain ⟨j,b,s⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨i,c,t,_,_⟩ := H.step h hn s
    exact ⟨i,c,t⟩

/-- Main finite contradiction for the initial unit test at level one. -/
theorem normalized {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1) :
    M.pair 1 a < p.δ / 8 := by
  by_contra! hv
  obtain ⟨j, b, s⟩ := H.iterate h ha hu hv (le_refl p.N)
  have hj := (H.interior h (le_refl p.N) s).2
  have hmax := H.interior_bound h hj (h.radius_ge _) (h.radius_le (le_refl p.N))
    (h.cost_ge _) (h.cost_descent (le_refl p.N) hj.le) s.legal s.unit
  exact (not_lt_of_ge hmax) ((h.final_target s.level).trans_le s.value)

/-- For a cost-one starting word D, apply the unit result to D/4. -/
theorem initial {d : T} (hd : M.test 1 2 1 d) (hu : M.size d ≤ 4) :
    M.pair 1 d < p.δ / 2 := by
  have ht : 0 ≤ (1:ℝ) / 4 := by norm_num
  have ha : M.test 1 2 1 ((1 / 4 : ℝ) • d) :=
    H.weaken (H.scale hd ht) le_rfl (by norm_num)
  have ha' : M.size ((1 / 4 : ℝ) • d) ≤ 1 := by rw [H.size_scale hd ht]; linarith
  have hval := H.normalized h ha ha'
  rw [H.pair_scale _ hd] at hval
  linarith

end Chowla.Levels.Scheme.Inputs
end
end

-- Chowla.Levels.Criterion
/-! # Applying the finite walk with the estimates of §§A.17–A.18

The final criterion takes the local raising error in the form exp(-z/2)
and the upper-end estimate in the form C exp(-√R). It proves the initial
bound uniformly over the choice of the test. It does not require a bound
at any intermediate level or assume that a move raises the score.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

namespace Large

variable {J : ℕ} {t : ℝ} (h : Large J t)
include h

theorem sqrt_height : Real.sqrt (t ^ 100) = t ^ 50 := by
  rw [show (100:ℕ) = 50 * 2 by decide, pow_mul, Real.sqrt_sq (pow_nonneg h.t_pos.le _)]

/-- The terminal exponential saving absorbs the implied constant and
the inverse of the smallest possible score divisor. -/
theorem terminal_le {R C : ℝ} (hR : t ^ 100 ≤ R) (hC : C ≤ t) :
    C * Real.exp (-Real.sqrt R) ≤ 10 * ((schedule J t).q / 2) ^ J := by
  have ht := h.t_pos
  have hq := h.regular.q_pos
  have hj := h.depth_pos
  have h₁ : 2 * t ≤ Real.sqrt R := by
    calc
      _ ≤ t ^ 2 := by nlinarith [h.t_bound]
      _ ≤ t ^ 50 := pow_le_pow_right₀ h.t_one (by decide)
      _ = _ := h.sqrt_height.symm
      _ ≤ _ := Real.sqrt_le_sqrt hR
  have h₂ : t / (3200 * (J : ℝ) ^ 2) ≤ t := by
    apply div_le_self ht.le
    linarith [one_le_pow₀ h.depth_one (n := 2)]
  have h₃ : (2 / (schedule J t).q) ^ J ≤ Real.exp t := by
    have hh := h.power_upper.trans_le (Real.exp_le_exp.mpr h₂)
    linarith [show 0 ≤ (2 / (schedule J t).q) ^ J by positivity]
  calc
    _ ≤ Real.exp t * Real.exp (-Real.sqrt R) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
    _ ≤ Real.exp (-t) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    _ ≤ ((schedule J t).q / 2) ^ J := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      calc
        1 = ((schedule J t).q / 2) ^ J * (2 / (schedule J t).q) ^ J := by
          rw [← mul_pow, div_mul_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0), div_self hq.ne', one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end Large

namespace Scheme

variable {T : Type*} [SMul ℝ T] [Sub T] (M : Scheme T)

/-- The local hypotheses in the convention of the manuscript. In the complex
setting the absolute error of the real part in the second summand is
bounded by the absolute error of the full pairing. -/
structure Estimates (J : ℕ) (δ z R C : ℝ) : Prop extends M.Rules (δ ^ 10) where
  raise {j : ℕ} {r k : ℝ} {a : T} :
    1 ≤ j → j < J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test j r k a →
    ∃ c : T, M.test (j+1) (r + 2 * δ ^ 10) (2*k) c ∧
      |M.size c ^ 2 - M.size (M.U a) ^ 2| +
      |M.cross a (M.U c) - M.size (M.U a) ^ 2| +
      max 0 (M.size (M.U c) ^ 2 - M.size (M.U a) ^ 2) ≤ Real.exp (-z / 2)
  low {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test 0 r k a →
    M.pair 0 a ≤ 10 * M.size a
  terminal {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test J r k a →
    M.size a ≤ 1 → M.pair J a ≤ C * Real.exp (-Real.sqrt R)

namespace Estimates

variable {M : Scheme T} {J : ℕ} {δ z R C : ℝ}

/-- Translate the analytic estimates to the exact scales of the walk. -/
theorem inputs (H : M.Estimates J δ z R C) (h : Large J (1 / δ))
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ) :
    M.Inputs (schedule J (1 / δ)) := by
  let p := schedule J (1 / δ)
  have hw : p.ξ = δ ^ 10 := by simp [p, schedule]
  have hk : p.K = Real.exp (Real.sqrt z) := by rw [hz, h.sqrt_height]; rfl
  have he : Real.exp (-z / 2) = p.ε ^ 2 := by
    change Real.exp (-z / 2) = Real.exp (-((1 / δ) ^ 100 / 4)) ^ 2
    rw [← Real.exp_nat_mul, hz]
    apply congrArg Real.exp
    push_cast
    ring
  refine { toRules := ?_, raise := ?_, low := ?_, terminal := ?_ }
  · change M.Rules p.ξ
    rw [hw]
    exact H.toRules
  · intro j r k a hj hj' hr hr' hk₀ hk' ha
    obtain ⟨c,hc,e⟩ := H.raise hj hj' hr hr' hk₀ (hk'.trans_eq hk) ha
    refine ⟨c, ?_, RaiseBound.of_sum (e.trans_eq he)⟩
    change M.test (j+1) (r + 2 * p.ξ) (2*k) c
    rw [hw]
    exact hc
  · intro r k a hr hr' hk₀ hk' ha
    exact H.low hr hr' hk₀ (hk'.trans_eq hk) ha
  · intro r k a hr hr' hk₀ hk' ha hu
    exact (H.terminal hr hr' hk₀ (hk'.trans_eq hk) ha hu).trans
      (h.terminal_le (hz.symm.le.trans hR) hC)

/-- The normalized starting test of §A.18 cannot attain δ/8. -/
theorem normalized (H : M.Estimates J δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1) :
    M.pair 1 a < δ / 8 := by
  have h : Large J (1 / δ) := ⟨hJ, hδ⟩
  simpa only [schedule, one_div, inv_inv] using
    (H.inputs h hz hR hC).normalized h.regular ha hu

/-- Finite form of the contradiction at level one, before dividing D by four. -/
theorem initial (H : M.Estimates J δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : T} (hd : M.test 1 2 1 d) (hu : M.size d ≤ 4) :
    M.pair 1 d < δ / 2 := by
  have h : Large J (1 / δ) := ⟨hJ, hδ⟩
  simpa only [schedule, one_div, inv_inv] using
    (H.inputs h hz hR hC).initial h.regular hd hu

end Estimates
end Scheme
end Chowla.Levels
end
end

-- Chowla.Levels.Waves
/-! # Costs on the closed convex hull of a family of waves

Operate on functions of a positive integer, extended to the naturals.
A word cut to one block is extended by zero elsewhere. Coordinatewise
convergence on such words is equivalent to convergence on the finite block.
The arguments use no metric or polynomial parameters of the nilmanifolds.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

abbrev Word := ℕ → ℂ

/-- Restrict to the interval (l,u] in the positive integers. -/
def cut (l u : ℕ) (a : Word) : Word :=
  fun n => if l < n ∧ n ≤ u then a n else 0

/-- Multiplicative restriction of a word. -/
def dilate (p : ℕ) (a : Word) : Word := fun n => a (p*n)

/-- Concrete properties required of single waves. The zero word and a
change of sign are allowed. These closure properties are pointwise. -/
structure Waves where
  atoms : Set Word
  zero : (0 : Word) ∈ atoms
  neg {a : Word} : a ∈ atoms → -a ∈ atoms
  restrict {a : Word} (l u : ℕ) : a ∈ atoms → cut l u a ∈ atoms
  dilate_mem {a : Word} {p : ℕ} : 0 < p → a ∈ atoms → dilate p a ∈ atoms
  bound {a : Word} : a ∈ atoms → ∀ n, ‖a n‖ ≤ 1

theorem cut_add (l u : ℕ) (a b : Word) :
    cut l u (a+b) = cut l u a + cut l u b := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_neg (l u : ℕ) (a : Word) : cut l u (-a) = -cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_smul (l u : ℕ) (t : ℝ) (a : Word) : cut l u (t • a) = t • cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_split {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) (a : Word) :
    cut l u a = cut l m a + cut m u a := by
  funext n
  simp only [cut, Pi.add_apply]
  split_ifs <;> first | omega | simp_all

theorem continuous_cut (l u : ℕ) : Continuous (cut l u) := by
  apply continuous_pi
  intro n
  by_cases h : l < n ∧ n ≤ u
  · simpa only [cut, ite_eq_left h] using (continuous_apply n : Continuous fun a : Word => a n)
  · simp only [cut, ite_eq_right h]
    exact continuous_const

namespace Waves

variable {W : Waves} {a b : Word} {k l t : ℝ}

/-- The full closed convex hull for the pointwise topology. -/
def hull (W : Waves) : Set Word := closedConvexHull ℝ W.atoms

theorem mem_hull (ha : a ∈ W.atoms) : a ∈ W.hull := subset_closedConvexHull ha

theorem hull_zero (W : Waves) : (0 : Word) ∈ W.hull := mem_hull W.zero

/-- Continuous maps preserving convex combinations pass from atoms to their hull. -/
theorem hull_map (T : Word → Word) (hc : Continuous T)
    (hlin : ∀ (s t : ℝ) (x y : Word), T (s • x + t • y) = s • T x + t • T y)
    (hmem : ∀ x ∈ W.atoms, T x ∈ W.atoms) (ha : a ∈ W.hull) :
    T a ∈ W.hull := by
  have hsub : W.atoms ⊆ T ⁻¹' W.hull := fun x hx => mem_hull (hmem x hx)
  have hconv : Convex ℝ (T ⁻¹' W.hull) := by
    intro x hx y hy s t hs ht hst
    change T _ ∈ W.hull
    rw [hlin]
    exact convex_closedConvexHull hx hy hs ht hst
  exact closedConvexHull_min hsub hconv (isClosed_closedConvexHull.preimage hc) ha

theorem hull_neg (ha : a ∈ W.hull) : -a ∈ W.hull :=
  hull_map (fun a => -a) continuous_neg
    (by intros; simp [smul_neg, add_comm]) (fun _ => W.neg) ha

theorem hull_cut (ha : a ∈ W.hull) (l u : ℕ) : cut l u a ∈ W.hull :=
  hull_map (cut l u) (continuous_cut l u)
    (by intros; rw [cut_add, cut_smul, cut_smul]) (fun _ => W.restrict l u) ha

theorem hull_dilate (ha : a ∈ W.hull) {p : ℕ} (hp : 0 < p) : dilate p a ∈ W.hull :=
  hull_map (dilate p) (continuous_pi fun n => continuous_apply (p*n))
    (by intros; rfl) (fun _ => W.dilate_mem hp) ha

theorem hull_bound (ha : a ∈ W.hull) (n : ℕ) : ‖a n‖ ≤ 1 := by
  let C : Set Word := {x | ‖x n‖ ≤ 1}
  have hs : W.atoms ⊆ C := fun _ hw => W.bound hw n
  have hc : IsClosed C := isClosed_le (continuous_apply n).norm continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change ‖x n‖ ≤ 1 at hx
    change ‖y n‖ ≤ 1 at hy
    change ‖u • x n + v • y n‖ ≤ 1
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]
  exact closedConvexHull_min hs hv hc ha

/-- A scaled hull word, prior to choosing the alignment. -/
def Scaled (W : Waves) (k : ℝ) (a : Word) : Prop := ∃ x ∈ W.hull, a = k • x

namespace Scaled

theorem zero (W : Waves) (k : ℝ) : W.Scaled k 0 := ⟨0, W.hull_zero, (smul_zero k).symm⟩

theorem atom (ha : a ∈ W.atoms) : W.Scaled 1 a := ⟨a, mem_hull ha, (one_smul ℝ _).symm⟩

theorem neg (h : W.Scaled k a) : W.Scaled k (-a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨-x, hull_neg hx, (smul_neg _ _).symm⟩

theorem restrict (h : W.Scaled k a) (l u : ℕ) : W.Scaled k (cut l u a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨cut l u x, hull_cut hx _ _, cut_smul ..⟩

theorem dilate_mem (h : W.Scaled k a) {p : ℕ} (hp : 0 < p) : W.Scaled k (dilate p a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨dilate p x, hull_dilate hx hp, rfl⟩

theorem scale (h : W.Scaled k a) (t : ℝ) : W.Scaled (t*k) (t • a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x, hx, smul_smul ..⟩

theorem add (ha : W.Scaled k a) (hb : W.Scaled l b) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    W.Scaled (k+l) (a+b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  by_cases hz : k + l = 0
  · have hk₀ : k = 0 := by linarith
    have hl₀ : l = 0 := by linarith
    rw [hk₀,hl₀,zero_smul,zero_smul,add_zero,add_zero]
    exact zero _ _
  have hp : 0 < k+l := lt_of_le_of_ne (add_nonneg hk hl) (Ne.symm hz)
  have hmix : k / (k+l) + l / (k+l) = 1 := by rw [← add_div, div_self hz]
  refine ⟨(k / (k+l)) • x + (l / (k+l)) • y,
    convex_closedConvexHull hx hy (div_nonneg hk hp.le) (div_nonneg hl hp.le) hmix, ?_⟩
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hz, mul_div_cancel₀ _ hz]

theorem mono (ha : W.Scaled k a) (hk : 0 ≤ k) (hle : k ≤ l) : W.Scaled l a := by
  simpa only [add_zero, add_sub_cancel] using
    ha.add (zero W (l-k)) hk (sub_nonneg.mpr hle)

theorem bound (ha : W.Scaled k a) (hk : 0 ≤ k) (n : ℕ) : ‖a n‖ ≤ k := by
  obtain ⟨x,hx,rfl⟩ := ha
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_of_le_one_right hk (hull_bound hx n)

end Scaled
end Waves
end Chowla.Levels
end
end

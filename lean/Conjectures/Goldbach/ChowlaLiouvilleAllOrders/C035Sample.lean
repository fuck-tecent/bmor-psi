import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C027Prefix
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C030Ascent

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Sample.Ranges
/-! # Deterministic slot ranges -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

structure Ranges (Q : ℕ) : Prop where
  hQ : 2 ≤ Q
  hn : 2 ≤ n Q
  hk : 1 ≤ k Q
  hv : ∀ i, 1 ≤ v Q i
  base : (2*(Q:ℝ))^2 ≤ X Q 0
  large : (200:ℝ)^4 ≤ X Q 0
  wide : 4096*(n Q:ℝ)^4 ≤ X Q 0
  next : ∀ i, X Q i * ((X Q i)^4)^(Real.exp (34*v Q i)) ≤ X Q (i+1)
  cap : ∀ j < m Q, 256*(n Q:ℝ)^2*Real.log (X Q ((j+1)*k Q)) ≤ cmp Q j

theorem X_next {Q i : ℕ} (hv : 1 ≤ v Q i) :
    X Q i * ((X Q i)^4)^(exp (34*v Q i)) ≤ X Q (i+1) := by
  have he : 0 < X Q i := X_pos ..
  have h₁ : 1 ≤ exp (34 * v Q i) := Real.one_le_exp (by linarith)
  have h₂ : 5 ≤ exp (6 * v Q i) := by linarith only [hv, add_one_le_exp (6*v Q i)]
  rw [← Real.log_le_log_iff (by positivity) (X_pos ..),
    Real.log_mul he.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_pow, Nat.cast_ofNat, log_X, log_X, E_succ, Real.exp_add,
    show 40*v Q i = 34*v Q i + 6*v Q i by ring, Real.exp_add]
  have hs : 1 + 4 * exp (34*v Q i) ≤ exp (34*v Q i) * exp (6*v Q i) := by
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (34*v Q i)).le]
  linarith only [mul_le_mul_of_nonneg_left hs (Real.exp_pos (E Q i)).le]

end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Large
/-! # Two elementary asymptotic comparisons for all stages -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

/-- A fixed collection of inequalities from which all later uniform estimates
will follow. The scales may be chosen without using a rate of convergence for
the initial predictor. -/
structure Large (Q : ℕ) : Prop where
  hQ : 20000 ≤ Q
  hu : 100 ≤ u Q
  hw : 100 ≤ log (u Q)
  small : 1000000 * log (u Q)^12 ≤ u Q
  tiny : 1000000 * u Q^20 ≤ exp (u Q/4)

theorem large : ∀ᶠ Q : ℕ in atTop, Large Q := by
  have he : Tendsto (fun Q => exp (u Q/4)) atTop atTop :=
    tendsto_exp_atTop.comp (u_atTop.atTop_div_const (by norm_num : (0:ℝ) < 4))
  filter_upwards [eventually_ge_atTop 20000, u_atTop.eventually_ge_atTop 100,
    log_u_atTop.eventually_ge_atTop 100,
    u_atTop.eventually ((Real.isLittleO_pow_log_id_atTop (n := 12)).bound
      (show (0:ℝ) < 1/1000000 by norm_num)),
    he.eventually ((Real.isLittleO_pow_log_id_atTop (n := 20)).bound
      (show (0:ℝ) < 1/(1000000*4^20) by norm_num))] with Q hQ hu hw hs ht
  have hp : 0 < u Q := by linarith only [hu]
  refine ⟨hQ,hu,hw,?_,?_⟩
  · rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hp] at hs
    linarith only [hs, le_abs_self (log (u Q)^12)]
  · rw [Real.norm_eq_abs, log_exp, id, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at ht
    linarith only [ht, le_abs_self ((u Q/4)^20)]

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem uq : 0 < u Q := by linarith only [a.hu]
theorem wq : 0 < log (u Q) := by linarith only [a.hw]
theorem u1 : 1 ≤ u Q := by linarith only [a.hu]
theorem w1 : 1 ≤ log (u Q) := by linarith only [a.hw]
theorem q2 : 2 ≤ Q := by have := a.hQ; omega
theorem q1 : 1 < (Q:ℝ) := by exact_mod_cast a.q2
theorem logQ : 0 < log Q := Real.log_pos a.q1
theorem exp_u : exp (u Q) = log Q := exp_log a.logQ
theorem exp_w : exp (log (u Q)) = u Q := exp_log a.uq

theorem small_pow {i : ℕ} (hi : i ≤ 12) :
    1000000 * log (u Q)^i ≤ u Q :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.w1 hi) (by norm_num)).trans a.small

theorem small₁ : 1000000 * log (u Q) ≤ u Q := by
  simpa only [pow_one] using a.small_pow (show 1 ≤ 12 by decide)

theorem tiny_pow {i : ℕ} (hi : i ≤ 20) :
    1000000 * u Q^i ≤ exp (u Q/4) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.u1 hi) (by norm_num)).trans a.tiny

theorem tiny_log {i : ℕ} (hi : i ≤ 20) : 1000000 * u Q^i ≤ log Q := by
  rw [← a.exp_u]
  exact (a.tiny_pow hi).trans (exp_le_exp.mpr (by linarith only [a.hu]))

omit a in theorem mlo (Q : ℕ) : 100*u Q ≤ m Q := Nat.le_ceil _
omit a in theorem hlo (Q : ℕ) : 100*log (u Q) ≤ h Q := Nat.le_ceil _
omit a in theorem klo (Q : ℕ) : 5*log (u Q) ≤ k Q := Nat.le_ceil _
theorem mhi : (m Q:ℝ) ≤ 101*u Q := by
  unfold m
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) a.uq.le),a.hu]
theorem hhi : (h Q:ℝ) ≤ 101*log (u Q) := by
  unfold h
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) a.wq.le),a.hw]
theorem khi : (k Q:ℝ) ≤ 6*log (u Q) := by
  unfold k
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) a.wq.le),a.hw]

theorem m_pos : 1 ≤ m Q := by
  have t : (1:ℝ) ≤ m Q := by linarith only [mlo Q,a.hu]
  exact_mod_cast t
theorem k_pos : 1 ≤ k Q := by
  have t : (1:ℝ) ≤ k Q := by linarith only [klo Q,a.hw]
  exact_mod_cast t
theorem hm : h Q ≤ m Q := by
  have t : (h Q:ℝ) ≤ m Q := by linarith only [a.hhi,a.small₁,a.hw,mlo Q]
  exact_mod_cast t
theorem nlo : u Q ≤ (n Q:ℝ) := by
  rw [n,Nat.cast_mul]
  have hk : (1:ℝ) ≤ k Q := by exact_mod_cast a.k_pos
  exact (show u Q ≤ (m Q:ℝ) by linarith only [mlo Q,a.hu]).trans
    (le_mul_of_one_le_right (by positivity) hk)
theorem nhi : (n Q:ℝ) ≤ u Q^2 := by
  rw [n,Nat.cast_mul]
  have hu := a.uq
  have t : 606*log (u Q) ≤ u Q := by linarith only [a.small₁,a.hw]
  apply (mul_le_mul a.mhi a.khi (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left t hu.le]
theorem n2 : 2 ≤ n Q := by
  have t : (2:ℝ) ≤ n Q := by linarith only [a.nlo,a.hu]
  exact_mod_cast t
theorem n1 : 1 ≤ (n Q:ℝ) := a.u1.trans a.nlo
theorem nq : 0 < (n Q:ℝ) := a.uq.trans_le a.nlo
theorem n_le : 8*(n Q:ℝ) ≤ Q := by
  linarith only [a.tiny_log (show 2 ≤ 20 by decide),a.nhi,
    Real.log_le_sub_one_of_pos (show 0 < (Q:ℝ) by linarith only [a.q1]),a.nq]
theorem k_le : (k Q:ℝ) ≤ n Q := by
  linarith only [a.khi,a.small₁,a.hw,a.nlo]
theorem v_lo (i : ℕ) : 1 ≤ v Q i := by
  unfold v
  split
  · exact one_le_pow₀ a.w1
  · exact one_le_pow₀ a.n1
theorem v_hi (i : ℕ) : v Q i ≤ (n Q:ℝ)^6 := by
  unfold v
  split
  · have t : log (u Q)^10 ≤ u Q := by
      linarith only [a.small_pow (show 10 ≤ 12 by decide),a.hu]
    exact (t.trans a.nlo).trans (le_self_pow₀ a.n1 (by decide))
  · exact le_rfl

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Envelope
/-! # Uniform slot bounds, early and late -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem early_E {i : ℕ} (hi : i ≤ h Q * k Q) : E Q i ≤ 2 * u Q := by
  have hw := a.wq
  have hb : (i:ℝ) ≤ 101 * log (u Q) * (6 * log (u Q)) := by
    apply le_trans (b := (h Q:ℝ) * k Q) (by exact_mod_cast hi)
    exact mul_le_mul a.hhi a.khi (by positivity) (by positivity)
  have ht := sum_le_card_nsmul (range i) (fun t => 40 * v Q t) (40 * log (u Q)^10)
    (fun t ht => by rw [v, ite_eq_left (lt_of_lt_of_le (mem_range.mp ht) hi)])
  rw [card_range, nsmul_eq_mul] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  unfold E
  linarith only [hs, a.small, a.hu]

theorem late_E {i : ℕ} (hi : i ≤ n Q) : E Q i ≤ 50 * (n Q:ℝ)^7 := by
  have ht := sum_le_card_nsmul (range i) (fun t => 40 * v Q t) (40 * (n Q:ℝ)^6)
    (fun t _ => mul_le_mul_of_nonneg_left (a.v_hi t) (by norm_num))
  rw [card_range, nsmul_eq_mul] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (by positivity))
  unfold E
  linarith only [hs, a.nlo, a.hu, le_self_pow₀ a.n1 (show (7:ℕ) ≠ 0 by decide)]

theorem log_n : log (n Q) ≤ 2*log (u Q) := by
  have ht := Real.log_le_log a.nq a.nhi
  rwa [Real.log_pow, Nat.cast_ofNat] at ht

theorem log_width : log (256 * (n Q:ℝ)^2) ≤ u Q := by
  have ht : log 256 ≤ 8 := by
    rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hn := a.nq
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  linarith only [ht,a.log_n,a.small₁,a.hw]

theorem cap {j : ℕ} (hj : j < m Q) :
    256*(n Q:ℝ)^2*log (X Q ((j+1)*k Q)) ≤ cmp Q j := by
  rw [log_X]
  have hn := a.nq
  rw [← Real.log_le_log_iff (by positivity) (cmp_pos ..),
    Real.log_mul (by positivity) (exp_pos _).ne', log_exp, cmp]
  split
  · next h₁ =>
      rw [log_exp]
      linarith only [a.early_E (Nat.mul_le_mul_right (k Q) (Nat.succ_le_of_lt h₁)),
        a.log_width,a.hu]
  · rw [log_exp]
    have ht : (j+1)*k Q ≤ n Q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    linarith only [a.late_E ht,a.log_width,a.nlo,a.hu,
      le_self_pow₀ a.n1 (show (7:ℕ) ≠ 0 by decide)]

theorem X_zero : (Q:ℝ)^4 ≤ X Q 0 := by
  have hq : 0 < (Q:ℝ) := by linarith only [a.q1]
  have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have h4 : 4 ≤ exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    linarith only [pow_le_pow_left₀ (by norm_num) h2 2]
  rw [← Real.log_le_log_iff (by positivity) (X_pos ..), Real.log_pow,
    Nat.cast_ofNat,log_X,E,sum_range_zero,add_zero,Real.exp_add,a.exp_u,mul_comm]
  exact mul_le_mul_of_nonneg_left h4 a.logQ.le

theorem ranges : Ranges Q where
  hQ := a.q2
  hn := a.n2
  hk := a.k_pos
  hv := a.v_lo
  base := by
    apply le_trans _ a.X_zero
    have h2 : (2:ℝ) ≤ Q := by exact_mod_cast a.q2
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [sq]; gcongr) _
  large := by
    have h2 : (200:ℝ) ≤ Q := by exact_mod_cast (show 200 ≤ Q by have := a.hQ; omega)
    exact (pow_le_pow_left₀ (by norm_num) h2 _).trans a.X_zero
  wide := by
    apply le_trans _ a.X_zero
    convert pow_le_pow_left₀ (by positivity) a.n_le 4 using 1
    ring
  next := fun i => X_next (a.v_lo i)
  cap := fun _ h => a.cap h

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Rates
/-! # Geometric decay and per-stage losses -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem cmp_one (j : ℕ) : 1 ≤ cmp Q j := by
  have hu := a.uq
  unfold cmp
  split <;> exact Real.one_le_exp (by positivity)

theorem R_one (j : ℕ) : 1 ≤ R Q j := one_le_pow₀ (a.cmp_one j)

theorem B_one {B₀ : ℝ} (hb : 1 ≤ B₀) (j : ℕ) : 1 ≤ B Q B₀ j := by
  induction j with
  | zero => exact hb
  | succ j ih => exact one_le_mul_of_one_le_of_one_le ih (one_le_pow₀ (a.R_one j))

theorem g_mono : Monotone (g Q) := by
  have hu := a.uq
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 13/10) hij) (by positivity)

theorem g_lo (j : ℕ) : u Q * √(u Q) ≤ g Q j := by
  apply le_trans _ (a.g_mono (Nat.zero_le j))
  rw [g,pow_zero,mul_one,Real.sqrt_eq_rpow]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le a.u1
    (show (1:ℝ)+1/2 ≤ 19/10 by norm_num))
  rw [Real.rpow_add a.uq,Real.rpow_one]

theorem ug (j : ℕ) : u Q ≤ g Q j := by
  have h : 1 ≤ √(u Q) := by simpa using Real.sqrt_le_sqrt a.u1
  exact (le_mul_of_one_le_right a.uq.le h).trans (a.g_lo j)

theorem g_hi (j : ℕ) : g Q (j+1) ≤ (2:ℝ)^j * log Q / 2 := by
  have h₁ : u Q ^ (19/10:ℝ) ≤ u Q^2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le a.u1 (show (19/10:ℝ) ≤ 2 by norm_num))
  have h₂ : u Q ^ (19/10:ℝ) * (13/10) ≤ log Q / 2 := by
    linarith only [h₁,a.tiny_log (show 2 ≤ 20 by decide),sq_nonneg (u Q)]
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/10)
    (by norm_num : (13/10:ℝ) ≤ 2) j
  rw [g,pow_succ]
  have hu := a.uq
  linarith only [mul_le_mul h₃ h₂ (by positivity) (by positivity)]

theorem g_exp (j : ℕ) : exp ((j:ℝ)/5) ≤ g Q j := by
  have h₁ : (1:ℝ)/5 ≤ log (13/10) := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < (13/10:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : 1 ≤ (u Q)^(19/10:ℝ) := Real.one_le_rpow a.u1 (by norm_num)
  apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ (13/10:ℝ)^j) h₂)
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) j)]

theorem g_h : u Q ^ 20 ≤ g Q (h Q) := by
  have hu := a.uq
  apply le_trans _ (a.g_exp _)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow,Nat.cast_ofNat]
  linarith only [hlo Q]

theorem g_m : exp (20 * u Q) ≤ g Q (m Q) :=
  (exp_le_exp.mpr (by linarith only [mlo Q] : 20 * u Q ≤ (m Q:ℝ)/5)).trans (a.g_exp _)

theorem n8 : (n Q:ℝ)^8 ≤ u Q^16 := by
  rw [show (16:ℕ) = 2*8 by decide, pow_mul]
  exact pow_le_pow_left₀ (by positivity) a.nhi _

theorem sqrt_cost : 100*(k Q:ℝ) ≤ √(u Q) := by
  apply Real.le_sqrt (by positivity) a.uq.le |>.mpr
  have hh := pow_le_pow_left₀ (by positivity) a.khi 2
  linarith only [hh,a.small_pow (show 2 ≤ 12 by decide),sq_nonneg (log (u Q))]

theorem log_cmp (j : ℕ) : log (cmp Q j) ≤ 100 * (n Q:ℝ)^7 := by
  unfold cmp
  split <;> rw [log_exp]
  · linarith only [a.nlo,a.hu,le_self_pow₀ a.n1 (show (7:ℕ) ≠ 0 by decide)]

theorem log_R (j : ℕ) : log (R Q j) ≤ g Q j / 20 := by
  rw [R,log_pow]
  by_cases hj : j < h Q
  · rw [cmp,ite_eq_left hj,log_exp]
    linarith only [a.g_lo j,mul_le_mul_of_nonneg_left a.sqrt_cost a.uq.le]
  · have h₁ : 2000 ≤ u Q ^ 4 := by
      linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
    have h₂ : 2000 * u Q^16 ≤ u Q^20 := by
      rw [show (20:ℕ) = 4 + 16 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    have h₃ : log (cmp Q j) ≤ 100 * (n Q:ℝ)^7 := a.log_cmp _
    have h₄ := mul_le_mul a.k_le h₃ (log_nonneg (a.cmp_one _)) a.nq.le
    linarith only [h₄,a.n8,h₂,a.g_h,a.g_mono (le_of_not_gt hj)]

theorem log_B_stage {B₀ : ℝ} (hb : 1 ≤ B₀) (j : ℕ) : log (B Q B₀ j) ≤
    log B₀ + 200 * ((j:ℝ)*k Q) * (n Q:ℝ)^7 := by
  induction j with
  | zero => simp only [B_zero,Nat.cast_zero,zero_mul,mul_zero,add_zero,le_refl]
  | succ j ih =>
    rw [B_succ,log_mul (B_pos Q (by linarith only [hb] : 0 < B₀) _).ne'
      (pow_pos (R_pos ..) _).ne',log_pow,Nat.cast_ofNat,R,log_pow,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left (a.log_cmp j) (Nat.cast_nonneg (α := ℝ) (k Q))]

theorem log_B {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {j : ℕ} (hj : j ≤ m Q) :
    log (B Q B₀ j) ≤ 2 * exp (u Q / 4) := by
  have h₁ : log B₀ ≤ exp (u Q/4) := by
    have ht := Real.log_le_log (by linarith only [hb] : 0 < B₀) hb'
    rwa [cap₀,log_exp] at ht
  have h₂ : (j:ℝ)*k Q ≤ n Q := by exact_mod_cast (Nat.mul_le_mul_right (k Q) hj)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (n Q:ℝ)^7 by positivity)
  linarith only [a.log_B_stage hb j,h₁,h₃,a.n8,a.tiny_pow (show 16 ≤ 20 by decide),
    exp_pos (u Q/4)]

theorem log_public {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {j : ℕ} (hj : j ≤ m Q) :
    log (20 * n Q * B Q B₀ j) ≤ log Q / 2 := by
  have hn := a.nq
  have hu : 8 * exp (u Q/4) ≤ log Q := by
    have hw : 8 ≤ exp (3 * u Q/4) := by
      linarith only [a.hu,add_one_le_exp (3 * u Q/4)]
    apply (mul_le_mul_of_nonneg_right hw (exp_pos (u Q/4)).le).trans
    rw [← exp_add,show 3 * u Q/4 + u Q/4 = u Q by ring,a.exp_u]
  have hb0 : 0 < B₀ := by linarith only [hb]
  rw [log_mul (by positivity) (B_pos _ hb0 _).ne', log_mul (by norm_num) hn.ne']
  have ht := a.tiny_pow (show 1 ≤ 20 by decide)
  rw [pow_one] at ht
  linarith only [a.log_B hb hb' hj,a.log_n,ht,a.small₁,a.hw,hu,
    Real.log_le_sub_one_of_pos (show 0 < (20:ℝ) by norm_num)]

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Loss
/-! # Rounding and single-slot losses -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem L_m : L Q ^ m Q ≤ 3/2 := by
  have hn := a.nq
  have h₁ : 1/3 ≤ log (3/2) := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < (3/2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : log (1+1/(n Q:ℝ)^2) ≤ 1/(n Q:ℝ)^2 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+1/(n Q:ℝ)^2 by positivity)]
  rw [L,← log_le_log_iff (by positivity) (by norm_num),log_pow,log_pow,Nat.cast_succ]
  apply le_trans _ h₁
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hk : (1:ℝ) ≤ k Q := by exact_mod_cast a.k_pos
  have hmk : (m Q:ℝ) * (k Q:ℝ) = n Q := by rw [n,Nat.cast_mul]
  have h₃ : (m Q:ℝ) * ((k Q:ℝ)+1) ≤ 2 * (n Q:ℝ) := by
    linarith only [hmk,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (m Q))]
  apply le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  field_simp
  linarith only [a.nlo,a.hu]

theorem L_le : L Q ≤ 3/2 :=
  (le_self_pow₀ (L_ge_one Q) (show m Q ≠ 0 from Nat.ne_of_gt a.m_pos)).trans a.L_m

theorem late_pos : 0 < late Q := one_div_pos.mpr (mul_pos a.uq a.wq)
theorem late_early : late Q ≤ early Q := by
  have hw := a.wq
  have hwu : log (u Q) ≤ u Q := by linarith only [a.small₁,hw]
  exact one_div_le_one_div_of_le (by positivity : 0 < log (u Q)^2)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hwu hw.le)
theorem late_slack (j : ℕ) : late Q ≤ slack Q j := by
  unfold slack
  split
  · exact a.late_early
  · exact le_rfl
theorem slack_pos (j : ℕ) : 0 < slack Q j := a.late_pos.trans_le (a.late_slack j)
end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Closure
/-! # The public period and the dictionary budget -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

/-- The new period is charged to half the available dictionary budget. -/
theorem public_cost {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    {j : ℕ} (hj : j < m Q) {H : ℕ} (hH : Q^(2^j) ≤ H) :
    20 * n Q * B Q B₀ (j+1) ≤ (H:ℝ) * rho Q (j+1) := by
  have hq : 0 < (Q:ℝ) := by linarith only [a.q1]
  have H₁ : (Q:ℝ)^(2^j) ≤ (H:ℝ) := by exact_mod_cast hH
  have H₂ : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) H₁
  have hb1 := B_pos Q (by linarith only [hb] : 0 < B₀) (j+1)
  have hn := a.nq
  have hl := log_le_log (by positivity) H₁
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat] at hl
  rw [← log_le_log_iff (by positivity) (mul_pos H₂ (rho_pos ..)),
    log_mul H₂.ne' (rho_pos ..).ne',rho,log_exp]
  have h₁ := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)) a.logQ.le
  linarith only [a.log_public hb hb' (Nat.succ_le_of_lt hj),hl,h₁,a.g_hi j]

theorem retained_cost (j : ℕ) : 2 * (R Q j)^2 * theta Q j * rho Q j ≤ rho Q (j+1) := by
  have hr := R_pos Q j
  have ht := theta_pos Q j
  have hp := rho_pos Q j
  rw [← log_le_log_iff (by positivity) (rho_pos ..),
    log_mul (by positivity) hp.ne',log_mul (by positivity) ht.ne',
    log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat,
    theta,rho,rho,log_exp,log_exp,log_exp,g_succ]
  linarith only [a.hu,a.ug j,a.log_R j,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem closure {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    {j : ℕ} (hj : j < m Q) {D H N M : ℕ} (hN : N = D*H) (hH : Q^(2^j) ≤ H)
    (hp : log (2*(M:ℝ)) ≤ 10*n Q*D) :
    log (2*(M:ℝ)) + theta Q j * D * ((H:ℝ)*rho Q j / B Q B₀ j) ≤
      N*rho Q (j+1) / B Q B₀ (j+1) := by
  have hb0 : 0 < B₀ := by linarith only [hb]
  have hb1 := B_pos Q hb0 j
  have hb2 := B_pos Q hb0 (j+1)
  have hr := R_pos Q j
  have h₁ : 2 * log (2 * (M:ℝ)) * B Q B₀ (j+1) ≤ (N:ℝ)*rho Q (j+1) := by
    rw [hN,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hp hb2.le,
      mul_le_mul_of_nonneg_left (a.public_cost hb hb' hj hH) (Nat.cast_nonneg (α := ℝ) D)]
  have h₂ : 2 * (theta Q j * D * ((H:ℝ)*rho Q j / B Q B₀ j)) * B Q B₀ (j+1) ≤
      (N:ℝ)*rho Q (j+1) := by
    rw [B_succ,hN,Nat.cast_mul]
    calc
      _ = ((D:ℝ) * H) * (2 * (R Q j)^2 * theta Q j * rho Q j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (a.retained_cost j) (by positivity)
  rw [le_div_iff₀ hb2]
  linarith only [h₁,h₂]

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Local
/-! # Estimates for the three errors of a single stage -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem late_denom : (u Q * log (u Q))^4 ≤ u Q^5 := by
  have h : log (u Q)^4 ≤ u Q := by
    linarith only [a.small_pow (show 4 ≤ 12 by decide),a.hu]
  have hu := a.uq
  rw [mul_pow,pow_succ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem beta_late : beta Q ≤ (late Q)^2 := by
  have hw := a.wq
  have hu := a.uq
  have h₁ : (1:ℝ)/2 ≤ log 2 := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : u Q ^ 5 ≤ ((2:ℝ)^k Q)^2 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [klo Q,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (k Q))]
  have h₃ : (u Q * log (u Q))^2 ≤ (2:ℝ)^k Q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul]
    exact a.late_denom.trans h₂
  rw [beta,late,one_div,inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h₃

omit a in theorem beta_le (Q : ℕ) : beta Q ≤ 1 := by
  rw [beta,← one_div]
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

omit a in theorem exp_error {x y : ℝ} (hx : 0 ≤ x) (h : 2*x ≤ y) (hy : y ≤ 1) :
    exp x - 1 ≤ y := by
  have h₁ := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos x).le
  rw [inv_mul_cancel₀ (exp_pos x).ne'] at h₂
  have h₃ : exp x ≤ 2 := by
    linarith only [h₂, mul_le_mul_of_nonneg_right (h.trans hy) (exp_pos x).le]
  linarith only [h₂,h,mul_le_mul_of_nonneg_left h₃ hx]

theorem slack_le (j : ℕ) : slack Q j ≤ 1 := by
  have h : early Q ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ a.w1)
  unfold slack
  split
  · exact h
  · exact a.late_early.trans h

theorem v_cost (j : ℕ) : 16 * k Q ≤ slack Q j ^ 4 * v Q (j * k Q) := by
  have hw := a.wq
  have hu := a.uq
  have hk : 0 < k Q := a.k_pos
  unfold slack v
  by_cases hj : j < h Q
  · rw [ite_eq_left hj,ite_eq_left (Nat.mul_lt_mul_of_pos_right hj hk),early]
    calc
      _ ≤ log (u Q)^2 := by
        linarith only [a.khi,mul_le_mul_of_nonneg_right a.hw hw.le,hw]
      _ = _ := by field_simp
  · have h₁ : ¬j * k Q < h Q * k Q :=
      not_lt_of_ge (Nat.mul_le_mul_right _ (le_of_not_gt hj))
    rw [ite_eq_right hj,ite_eq_right h₁,late,div_pow,one_pow,div_mul_eq_mul_div,
      one_mul,le_div_iff₀ (by positivity)]
    have h₂ : 16 * k Q ≤ u Q := by linarith only [a.khi,a.small₁,hw]
    apply (mul_le_mul h₂ a.late_denom (by positivity) hu.le).trans
    rw [← pow_succ']
    exact pow_le_pow_left₀ hu.le a.nlo _

theorem v_error (j : ℕ) : exp (8 * k Q / v Q (j * k Q)) - 1 ≤ slack Q j ^ 4 := by
  have hv : 0 < v Q (j * k Q) := zero_lt_one.trans_le (a.v_lo _)
  apply exp_error (by positivity) _ (pow_le_one₀ (a.slack_pos j).le (a.slack_le j))
  rw [← mul_div_assoc,div_le_iff₀ hv]
  linarith only [a.v_cost j]

theorem info (j : ℕ) : 8 * (L Q * beta Q * rho Q j * R Q j / theta Q j) ≤ late Q ^ 4 := by
  have ht := theta_pos Q j
  have hp := rho_pos Q j
  have hr := R_pos Q j
  have hu := a.uq
  have hw := a.wq
  have h₁ : 16 * rho Q j * R Q j * u Q^5 ≤ theta Q j := by
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_mul (by positivity) hr.ne',log_mul (by norm_num) hp.ne',log_pow,Nat.cast_ofNat,
      rho,theta,log_exp,log_exp]
    linarith only [a.hu,a.ug j,a.log_R j,a.small₁,hw,
      log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]
  have h₂ : 8 * (L Q * beta Q) ≤ 16 := by
    linarith only [mul_le_mul a.L_le (beta_le Q) (beta_pos Q).le (by norm_num)]
  rw [late,div_pow,one_pow,← mul_div_assoc,div_le_div_iff₀ ht (by positivity),one_mul]
  apply le_trans _ h₁
  have h₃ := mul_le_mul h₂ a.late_denom (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos hp hr).le]

omit a in theorem root_loss {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y^4) : √(√x) ≤ y := by
  rw [Real.sqrt_le_iff,Real.sqrt_le_iff,← pow_mul]
  exact ⟨hy,sq_nonneg _,h⟩

theorem recurrence (ε : ℝ) (j : ℕ) :
    e Q ε (j+1) ≤ L Q * e Q ε j + 7 * slack Q j := by
  rw [e]
  have h₁ := root_loss (a.slack_pos j).le (a.v_error j)
  have h₂ := Real.sqrt_le_iff.mpr ⟨a.late_pos.le,a.beta_late⟩
  have h₃ := root_loss a.late_pos.le (a.info j)
  linarith only [mul_le_mul a.L_le h₁ (Real.sqrt_nonneg _) (by norm_num),
    h₂,h₃,a.late_slack j,a.slack_pos j]

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Summation
/-! # Uniformly vanishing error over every intermediate dictionary -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem sum_slack_aux (j : ℕ) :
    ∑ t ∈ range j, slack Q t ≤ (min j (h Q) : ℕ) * early Q + (j:ℝ) * late Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ,slack]
    by_cases hj : j < h Q
    · rw [ite_eq_left hj,min_eq_left (Nat.succ_le_of_lt hj),Nat.cast_succ]
      rw [min_eq_left hj.le] at ih
      linarith only [ih,a.late_pos]
    · rw [ite_eq_right hj,min_eq_right (le_trans (le_of_not_gt hj) (Nat.le_succ _))]
      rw [min_eq_right (le_of_not_gt hj)] at ih
      linarith only [ih]

theorem sum_slack {j : ℕ} (hj : j ≤ m Q) :
    ∑ t ∈ range j, slack Q t ≤ 202 / log (u Q) := by
  have hw := a.wq
  have hu := a.uq
  have h₁ : (min j (h Q) : ℕ) * early Q ≤ 101 / log (u Q) := by
    have hh : ((min j (h Q):ℕ):ℝ) ≤ h Q := by exact_mod_cast min_le_right j (h Q)
    apply (mul_le_mul_of_nonneg_right (hh.trans a.hhi)
      (a.late_pos.le.trans a.late_early)).trans
    rw [early]
    field_simp
    exact le_rfl
  have h₂ : (j:ℝ)*late Q ≤ 101 / log (u Q) := by
    have hm : (j:ℝ) ≤ m Q := by exact_mod_cast hj
    apply (mul_le_mul_of_nonneg_right (hm.trans a.mhi) a.late_pos.le).trans
    rw [late]
    field_simp
    exact le_rfl
  apply (a.sum_slack_aux j).trans
  apply (add_le_add h₁ h₂).trans
  rw [← add_div]
  norm_num

theorem e_sum (ε : ℝ) (j : ℕ) :
    e Q ε j ≤ L Q ^ j * (√(ε/128) + 7 * ∑ t ∈ range j, slack Q t) := by
  have hL : 0 < L Q := zero_lt_one.trans_le (L_ge_one _)
  induction j with
  | zero => simp [e]
  | succ j ih =>
    apply (a.recurrence ε j).trans
    rw [sum_range_succ,pow_succ']
    have hs := mul_le_mul_of_nonneg_right (one_le_pow₀ (L_ge_one Q) (n := j+1))
      (a.slack_pos j).le
    rw [pow_succ'] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left ih hL.le]

theorem e_bound (ε : ℝ) {j : ℕ} (hj : j ≤ m Q) :
    e Q ε j ≤ 2 * (√(ε/128) + 1414 / log (u Q)) := by
  have hL : L Q ^ j ≤ 2 :=
    (pow_le_pow_right₀ (L_ge_one Q) hj).trans (by linarith only [a.L_m])
  have h₁ : 0 ≤ ∑ t ∈ range j, slack Q t :=
    sum_nonneg fun i _ => (a.slack_pos i).le
  apply (a.e_sum ε j).trans
  apply (mul_le_mul_of_nonneg_right hL (by positivity)).trans
  rw [show (1414:ℝ) = 7*202 by norm_num, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (a.sum_slack hj) (by norm_num)) _) (by norm_num)

end Large

theorem e_nonneg (Q : ℕ) (ε : ℝ) (j : ℕ) : 0 ≤ e Q ε j := by
  have hL : 0 < L Q := zero_lt_one.trans_le (L_ge_one _)
  induction j with
  | zero => exact sqrt_nonneg _
  | succ j ih =>
    rw [e]
    positivity

open scoped Topology

theorem e_tendsto {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : ∀ᶠ Q in atTop, j Q ≤ m Q) :
    Tendsto (fun Q => e Q (ε Q) (j Q)) atTop (𝓝 0) := by
  have hw : Tendsto (fun Q => 1414 / log (u Q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_u_atTop
  have hh : Tendsto (fun Q => 2 * (√(ε Q / 128) + 1414 / log (u Q))) atTop (𝓝 0) := by
    simpa using (((hε.div_const 128).sqrt.add hw).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun Q => e_nonneg ..) ?_
  filter_upwards [large,hj] with Q a hi
  exact a.e_bound (ε Q) hi

theorem e_prefix {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun Q => e Q (ε Q) (h Q)) atTop (𝓝 0) :=
  e_tendsto hε (large.mono fun _ a => a.hm)

theorem e_end {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun Q => e Q (ε Q) (m Q)) atTop (𝓝 0) :=
  e_tendsto hε (Eventually.of_forall fun _ => le_rfl)

end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Terminal
/-! # The final two scale costs -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
/-- A common second-moment bound for the suffix and prime band. -/
def radius (Q : ℕ) : ℝ := exp (200 * (n Q:ℝ)^8)

theorem radius_pos (Q : ℕ) : 0 < radius Q := exp_pos _
theorem radius_one (Q : ℕ) : 1 ≤ radius Q := Real.one_le_exp (by positivity)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

/-- The logarithmic width of any initial segment record is at most exp(2u). -/
theorem peak {H : ℝ} (hH : 0 < H) (hx : H ≤ X Q (h Q * k Q)) :
    log H ≤ exp (2*u Q) := by
  apply (log_le_log hH hx).trans
  rw [log_X]
  exact exp_le_exp.mpr (a.early_E le_rfl)

/-- A finite product of at most m suffix caps is well within the radius. -/
theorem suffix {ι : Type*} [Fintype ι] (t : ι → ℕ) (ht : Fintype.card ι ≤ m Q) :
    ∏ i, R Q (t i) ≤ radius Q := by
  have h₁ : (Fintype.card ι:ℝ) * k Q ≤ n Q := by
    rw [n,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n Q:ℝ)^7 by positivity)
  have h₃ : ∀ i, log (R Q (t i)) ≤ k Q * (100 * (n Q:ℝ)^7) := fun i => by
    rw [R,log_pow]
    exact mul_le_mul_of_nonneg_left (a.log_cmp _) (by positivity)
  rw [← log_le_log_iff (prod_pos (fun _ _ => R_pos ..)) (radius_pos _),
    log_prod (fun _ _ => (R_pos ..).ne'),radius,log_exp]
  apply (sum_le_card_nsmul _ _ _ (fun i _ => h₃ i)).trans
  rw [card_univ,nsmul_eq_mul]
  linarith only [h₂,show 0 ≤ (n Q:ℝ)^8 by positivity]

theorem radius_log {P : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q)) :
    1 + 16 * log P ≤ radius Q := by
  have h₀ := log_le_log hp hx
  rw [log_X] at h₀
  have h₁ : exp (E Q (n Q)) ≤ exp (50 * (n Q:ℝ)^7) := exp_le_exp.mpr (a.late_E le_rfl)
  have h₂ : 1 ≤ exp (50 * (n Q:ℝ)^7) := Real.one_le_exp (by positivity)
  have h₃ : 17 ≤ exp (150 * (n Q:ℝ)^8) := by
    linarith only [add_one_le_exp (150 * (n Q:ℝ)^8),one_le_pow₀ a.n1 (n := 8)]
  apply le_trans (b := exp (150 * (n Q:ℝ)^8) * exp (50 * (n Q:ℝ)^7))
  · linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_right h₃ (exp_pos (50*(n Q:ℝ)^7)).le]
  rw [← exp_add,radius,exp_le_exp]
  linarith only [pow_le_pow_right₀ a.n1 (show 7 ≤ 8 by decide)]

theorem prefix_saving : 480 * rho Q (h Q) * radius Q ≤ exp (-(u Q)) := by
  have h₁ : 1000 ≤ u Q ^ 4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
  have h₂ : 1000 * u Q ^ 16 ≤ u Q ^ 20 := by
    rw [show (20:ℕ) = 4 + 16 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hh := rho_pos Q (h Q)
  rw [← log_le_log_iff (mul_pos (mul_pos (by norm_num) hh) (radius_pos _)) (exp_pos _),
    log_mul (by positivity) (radius_pos _).ne',log_mul (by norm_num) hh.ne',
    rho,radius,log_exp,log_exp,log_exp]
  linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 480 by norm_num),
    a.hu,a.g_h,a.n8,h₂,le_self_pow₀ a.u1 (show (16:ℕ) ≠ 0 by decide)]

theorem end_saving : 8 * X Q (h Q * k Q)^7 * radius Q * rho Q (m Q) ≤ exp (-(u Q)) := by
  have h₁ : 20 * exp (2 * u Q) ≤ exp (20 * u Q) := by
    have hw : 20 ≤ exp (18 * u Q) := by
      linarith only [a.hu,add_one_le_exp (18 * u Q)]
    apply (mul_le_mul_of_nonneg_right hw (exp_pos (2*u Q)).le).trans
    rw [← exp_add, show 18*u Q + 2*u Q = 20*u Q by ring]
  have h₂ : exp (u Q/4) ≤ exp (2 * u Q) := exp_le_exp.mpr (by linarith only [a.hu])
  have h₃ := a.tiny_pow (show 16 ≤ 20 by decide)
  have hx := X_pos Q (h Q * k Q)
  have hr := radius_pos Q
  have hp := rho_pos Q (m Q)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) hp.ne',
    log_mul (by positivity) hr.ne',log_mul (by norm_num) (by positivity),
    log_pow,Nat.cast_ofNat,rho,radius,log_exp,log_exp,log_exp]
  linarith only [h₁,h₂,h₃,a.g_m,a.n8,a.hu,a.peak hx le_rfl,
    (add_one_le_exp) (2*u Q),log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]

/-- Pointwise form of the first small quantity, without selecting a
particular suffix. -/
theorem prefix_loss {P C : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q))
    (hc : C ≤ radius Q) : rho Q (h Q) * (C + log (16*P)) ≤ exp (-(u Q)) := by
  have hr := radius_one Q
  have hl := a.radius_log hp hx
  have hcost : C + log (16*P) ≤ 480 * radius Q := by
    rw [log_mul (by norm_num) hp.ne']
    linarith only [hc,hl,hr,log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)]
  apply le_trans _ a.prefix_saving
  linarith only [mul_le_mul_of_nonneg_left hcost (rho_pos Q (h Q)).le]

theorem record_loss {K : ℝ} (hk : 0 ≤ K) (hx : K ≤ X Q (h Q * k Q)) :
    2 * K^7 * rho Q (m Q) ≤ 1 := by
  have h₁ := pow_le_pow_left₀ hk hx 7
  have h₂ := mul_le_mul h₁ (radius_one Q) zero_le_one (pow_nonneg (X_pos ..).le _)
  have h₃ : exp (-(u Q)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr a.uq.le)
  linarith only [a.end_saving,h₃,
    mul_le_mul_of_nonneg_right h₂ (rho_pos Q (m Q)).le,
    mul_nonneg (pow_nonneg hk 7) (rho_pos Q (m Q)).le]

theorem end_loss {P K : ℝ} (hp : 0 < P) (hx : P ≤ X Q (n Q))
    (hk : 1 ≤ K) (hy : K ≤ X Q (h Q * k Q)) :
    K^6 * log (16*P) * rho Q (m Q) ≤ exp (-(u Q)) := by
  have h : log (16*P) ≤ 8 * radius Q := by
    rw [log_mul (by norm_num) hp.ne', show (16:ℝ)=2^4 by norm_num, log_pow, Nat.cast_ofNat]
    linarith only [a.radius_log hp hx,radius_one Q,
      log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  have h₁ := mul_le_mul_of_nonneg_left h (pow_nonneg hk₀ 6)
  have h₂ := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hk (show 6 ≤ 7 by decide)).trans
    (pow_le_pow_left₀ hk₀ hy 7)) (radius_pos Q).le
  apply le_trans _ a.end_saving
  apply mul_le_mul_of_nonneg_right _ (rho_pos ..).le
  linarith only [h₁,h₂]

end Large

open scoped Topology

theorem saving_tendsto : Tendsto (fun Q => exp (-(u Q))) atTop (𝓝 0) := by
  simp only [exp_neg]
  exact (tendsto_exp_atTop.comp u_atTop).inv_tendsto_atTop

theorem prefix_eventually {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ Q in atTop,
    480 * rho Q (h Q) * radius Q ≤ δ^3 := by
  filter_upwards [large,saving_tendsto.eventually_le_const (pow_pos hδ 3)] with Q a ht
  exact a.prefix_saving.trans ht

end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Fitting
/-! # Numerical input to the common lower and upper row fits -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

def level (Q : ℕ) (δ : ℝ) : ℝ := radius Q / δ
def slope (Q : ℕ) (B₀ δ : ℝ) : ℝ := δ^2 / (160 * B Q B₀ (h Q) * radius Q)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem rate {B₀ δ : ℝ} (hb : 1 ≤ B₀) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Rows.Rate (B Q B₀ (h Q)) (radius Q) δ (level Q δ) (slope Q B₀ δ) := by
  have hr := radius_pos Q
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  unfold slope level
  refine ⟨hd, hd', (le_div_iff₀ hd).mpr ?_, ?_, by positivity, ?_⟩
  · rw [one_mul]
    exact hd'.trans (radius_one Q)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl

theorem room {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {H : ℕ}
    (hH : Q^(2^(h Q)) ≤ H) :
    18 ≤ (H:ℝ) * rho Q (h Q) / B Q B₀ (h Q) := by
  have hh : 0 < h Q := by
    have hhr : 0 < (h Q:ℝ) := by linarith only [a.hw,hlo Q]
    exact Nat.cast_pos.mp hhr
  have hprev : h Q - 1 < m Q := (Nat.sub_lt hh Nat.one_pos).trans_le a.hm
  have hH' : Q^(2^(h Q-1)) ≤ H :=
    (Nat.pow_le_pow_right (by have := a.q2; omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))).trans hH
  have hc := a.public_cost hb hb' hprev hH'
  rw [Nat.sub_add_cancel hh] at hc
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  rw [le_div_iff₀ hp]
  linarith only [hc,mul_le_mul_of_nonneg_right a.n1 hp.le,hp]

theorem rate_cost {B₀ δ : ℝ} (hb : 1 ≤ B₀)
    (hs : 480 * rho Q (h Q) * radius Q ≤ δ^3) (H : ℕ) :
    3 * ((H:ℝ) * rho Q (h Q) / B Q B₀ (h Q)) ≤ slope Q B₀ δ * H * δ := by
  have hr := radius_pos Q
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  unfold slope
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) H)]

theorem pair_cost {B₀ δ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    (hs : 480 * rho Q (h Q) * radius Q ≤ δ^3) {H : ℕ}
    (hH : Q^(2^(h Q)) ≤ H) {L : ℕ} (hl : 0 < L)
    (hc : log (2 * (L:ℝ)) ≤ (H:ℝ) * rho Q (h Q) / B Q B₀ (h Q)) :
    log ((L*L:ℕ):ℝ) + 18 ≤ slope Q B₀ δ * H * δ := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hl' := (log_le_log hp (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 2))).trans hc
  rw [Nat.cast_mul,log_mul hp.ne' hp.ne']
  linarith only [a.room hb hb' hH,hl',a.rate_cost hb hs H]

theorem upper_cost {B₀ : ℝ} (hb : 1 ≤ B₀) {P H K L : ℕ}
    (hH : H ≤ K) (hK : (K:ℝ) ≤ X Q (h Q * k Q)) (hl : 0 < L)
    (hc : log (2 * (L:ℝ)) ≤ ((P*H:ℕ):ℝ) * rho Q (m Q) / B Q B₀ (m Q)) :
    (K:ℝ)^6 * log L ≤ P := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hl' := (log_le_log hp (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 2))).trans hc
  rw [Nat.cast_mul] at hl'
  have hr := rho_pos Q (m Q)
  have h₁ := hl'.trans (div_le_self (by positivity) (a.B_one hb _))
  have h₂ : log L ≤ P * (K:ℝ) * rho Q (m Q) := by
    apply h₁.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (by positivity)) hr.le
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (K:ℝ)^6),
    mul_le_mul_of_nonneg_left (a.record_loss (Nat.cast_nonneg K) hK)
      (Nat.cast_nonneg (α := ℝ) P),Nat.cast_nonneg (α := ℝ) P]

theorem band_bound {P C : ℕ} (hp : 0 < P) (hx : (P:ℝ) ≤ X Q (n Q))
    (hcount : (P:ℝ) ≤ 8 * log P * C) :
    1 + (2*P:ℝ)/C ≤ radius Q := by
  have hc : (0:ℝ) < C := by
    apply Nat.cast_pos.mpr
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at hcount
    exact (Nat.cast_pos.mpr hp).not_ge hcount
  apply le_trans _ (a.radius_log (Nat.cast_pos.mpr hp) hx)
  apply add_le_add_right
  rw [div_le_iff₀ hc]
  linarith only [hcount]

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Weights
/-! # Initial weights and the corresponding prior on divisors -/

noncomputable section
open Finset Chowla.Divisors Chowla.Law
noncomputable section
namespace Chowla.Sample

def prior (A : Finset ℕ) (d : ℕ) : ℝ := (d:ℝ)⁻¹ / mass A

def K (d n : ℕ) : ℝ := if d ∣ n then d else 0

variable {A : Finset ℕ} {Q : ℕ} {U V ε : ℝ}

theorem prior_nonneg (A : Finset ℕ) (d : ℕ) : 0 ≤ prior A d :=
  div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mass_nonneg _)

theorem prior_sum (hm : 0 < mass A) : ∑ d ∈ A, prior A d = 1 := by
  unfold prior
  rw [← sum_div]
  exact div_self hm.ne'

theorem prior_kernel (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (n : ℕ) : ∑ d ∈ A, prior A d * K d n = w A n / mass A := by
  rw [w_nat, sum_div]
  apply sum_congr rfl
  intro d hd
  have h : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ.trans_le (hA d hd).1).ne'
  unfold prior K
  split
  · rw [div_mul_eq_mul_div, inv_mul_cancel₀ h]
  · rw [mul_zero, zero_div]

/-- Numerical, periodic and prior properties of the weights for the
initial dictionary. The normalization is uniform over all ordinary cuts. -/
structure SeedWeights (A : Finset ℕ) (U V ε : ℝ) (Q : ℕ) : Prop where
  hQ : 0 < Q
  hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  hm : 0 < mass A
  hU : 0 < U
  hV : 0 < V
  capLo : 1 ≤ V / mass A
  capHi : V / mass A ≤ cap₀ Q
  nonneg : ∀ x : ℕ, 0 ≤ W A U V x
  bound : ∀ x : ℕ, W A U V x ≤ V / mass A
  average : ∀ u b, (1-ε)*b ≤ I u b (fun _ n => W A U V n) ∧
    I u b (fun _ n => W A U V n) ≤ b
  window : ∀ z : ℤ, ∀ n : ℕ, (∑ i ∈ range n, W A U V (z+i)) ≤ n+2*(Q:ℝ)
  period : ∀ x y : ℕ, x ≡ y [MOD (2*Q).factorial] → W A U V x = W A U V y
  invariant : ∀ d : ℕ, d.Coprime (2*Q).factorial → ∀ x : ℕ,
    W A U V (d*x:ℕ) = W A U V x
  covered : ∀ n : ℕ, W A U V n ≤ ∑ d ∈ A, prior A d * K d n
  lost : ∀ u b, I u b (fun _ n =>
    (∑ d ∈ A, prior A d * K d n) - W A U V n) ≤ ε*b

theorem seedWeights_of_initial (hQ : 0 < Q)
    (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A)
    (hU : 0 < U) (hV : 0 < V) (h0 : 1 ≤ V / mass A)
    (hc : V / mass A ≤ cap₀ Q)
    (he : ∀ u b, I u b (fun _ n => w A n / mass A - W A U V n) ≤ ε*b) :
    SeedWeights A U V ε Q := by
  refine ⟨hQ,hA,hm,hU,hV,h0,hc,fun x => W_nonneg ..,fun x => W_le_cap _ _ hV.le x,
    fun u b => I_weight u b hQ hA hm (he u b),fun z n => sum_W_le _ _ _ z n hQ hA hm,
    fun _ _ h => W_modEq hQ hA U V h,fun _ h => W_coprime hQ hA U V h,?_,?_⟩
  · intro n
    rw [prior_kernel hQ hA]
    exact W_le ..
  · intro u b
    simp only [prior_kernel hQ hA]
    exact he u b

end Chowla.Sample
end
end

-- Chowla.Sample.Seed
/-! # Initial data at the precision needed by the paired prime iteration

A diagonal choice lets the prediction error and the discarded mass go to
zero simultaneously. No rate of approximation by exterior queries is needed.
-/

noncomputable section
open Filter Real Finset Chowla.Divisors Chowla.Law
open scoped Topology
noncomputable section
namespace Chowla.Sample

/-- The initial dictionary at one scale, with precision ε for both the
prediction and the lost mass. -/
def Seed (u : Cut) (b : ℕ) (ε : ℝ) (Q : ℕ) : Prop :=
  ∃ (A : Finset ℕ) (U V : ℝ) (book : Finset (Fin (Q^2) → ℝ))
      (a : ℕ → ℕ → Fin (Q^2) → ℝ),
    SeedWeights A U V ε Q ∧
    (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
    log (2*(book.card:ℝ)) ≤ (Q:ℝ)^2 * rho₀ Q / (V / mass A) ∧
    ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2*Q*b ≤ B →
      risk u (Q*b) (Q^2) f (fun n => W A U V n) a ≤
        (16*δ+ε) * Q * (Q:ℝ)^2

theorem seed_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, Seed u b ε Q := by
  obtain ⟨c,hc,h⟩ := initial_of_supply hs u b hε
  filter_upwards [h ε hε, stage_cap_eventually, stage_budget_eventually hc] with Q hi hcap hr
  obtain ⟨A,U,V,book,a,hQ,hA,hm,hU,hV,h0,h1,hl,ha,hv,hc',he⟩ := hi
  have hb : V / mass A ≤ cap₀ Q :=
    (Real.log_le_iff_le_exp (div_pos hV hm)).mp (h1.trans hcap)
  refine ⟨A,U,V,book,a,seedWeights_of_initial hQ hA hm hU hV h0 hb hl,ha,hv,?_,he⟩
  apply hc'.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) (div_pos hV hm).le

theorem seeds_of_supply (hs : Supply) (u : Cut) (b : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Seed u b (ε Q) Q := by
  classical
  let tol := fun j : ℕ => 1 / ((j:ℝ)+1)
  let P := fun Q j : ℕ => Seed u b (tol j) Q
  let r := fun Q => Nat.findGreatest (P Q) Q
  have he (j : ℕ) : ∀ᶠ Q in atTop, P Q j := seed_of_supply hs u b (show 0 < tol j by
    unfold tol
    positivity)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, he j] with Q hj hh
    exact Nat.le_findGreatest (P := P Q) hj hh
  refine ⟨fun Q => tol (r Q), fun _ => by unfold tol; positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr, ?_⟩
  filter_upwards [he 0] with Q hh
  exact Nat.findGreatest_spec (P := P Q) (Nat.zero_le _) hh

end Chowla.Sample
end
end

-- Chowla.Sample.Construction
/-! # Initial dictionary and seed for paired prime iteration

These conclusions combine the arithmetic construction of the divisor
families with the sparse sampling and the ordinary cutoff comparisons.
-/

noncomputable section
open Filter Chowla.Law
open scoped Topology
noncomputable section
namespace Chowla.Sample

theorem supply : Supply := Chowla.Divisors.families

/-- Initial dictionary with fixed tolerances. -/
theorem initial (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q :=
  initial_of_supply supply u b hε

/-- The initial dictionary estimate on ordinary prefixes. Only the tolerance
for the high fit is charged in addition to ε. -/
theorem initial_vanishing (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q :=
  vanishing_of_supply supply u b hε

/-- The initial dictionary with the two bounds used for iteration. -/
theorem seed (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, Seed u b ε Q := seed_of_supply supply u b hε

/-- One error sequence, vanishing over all sufficiently large integer scales,
controls both the square error and the mass lost by truncation. -/
theorem seeds (u : Cut) (b : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Seed u b (ε Q) Q :=
  seeds_of_supply supply u b

end Chowla.Sample
end
end

-- Chowla.Prefix.Sample
/-! # Specialization to the initial truncated divisor weights -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

variable {Q P K : ℕ} {A : Finset ℕ} {U V ε δ : ℝ}

/-- Read the exact divisor data supplied by the initial dictionary. -/
def ofWeights (h : Sample.SeedWeights A U V δ Q) : Seed Q :=
  ⟨A, U, V, h.hQ, h.hA, h.hm⟩

theorem ofWeights_loss (h : Sample.SeedWeights A U V δ Q) (u : Cut) :
    I u 1 (fun _ n => (ofWeights h).uncut n - (ofWeights h).weight n) ≤ δ := by
  have he := h.lost u 1
  simp only [Sample.prior_kernel h.hQ h.hA, Nat.cast_one, mul_one] at he
  exact he

namespace Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
  (G : Scale s Q P K)

theorem mass_of_weights (h : Sample.SeedWeights A U V δ Q) (u : Cut)
    (hδ : δ ≤ ε) (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2) :
    (G.family (ofWeights h)).Mass ε :=
  G.mass _ ((ofWeights_loss h u).trans hδ) hbudget

theorem weight_bound (h : Sample.SeedWeights A U V δ Q) (a : Label s) (n : ℕ) :
    (G.family (ofWeights h)).W a n ≤ V / Divisors.mass A * (Fixed.cap (chosen s a))^2 :=
  mul_le_mul (h.bound n) (Fixed.L_le _ n) (Fixed.L_nonneg _ n) ((h.nonneg n).trans (h.bound n))

theorem weight_cap (h : Sample.SeedWeights A U V δ Q) {R : ℝ}
    (hR : ∀ a, Sample.cap₀ Q * (Fixed.cap (chosen s a))^2 ≤ R)
    (a : Label s) (n : ℕ) : (G.family (ofWeights h)).W a n ≤ R :=
  (G.weight_bound h a n).trans ((mul_le_mul_of_nonneg_right h.capHi (sq_nonneg _)).trans (hR a))

end Scale

end Chowla.Prefix
end
end

-- Chowla.Prefix.Candidate
/-! # From initial segment arithmetic and the fitted records to a common prime band

Only the row error depends on the fitted messages. All other requirements
come from the initial segment arithmetic, the numerical scales and the common fit.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)
  {A : Finset ℕ} {U V ε δ B Γ t e : ℝ} {u : Cut} {F N : ℕ} {Y : Obs}
  (hw : Sample.SeedWeights A U V δ Q)
  {σ : Label s → Type} [∀ a, Fintype (σ a)]
  (R : Combine.Records (G.family (ofWeights hw)) B σ)

/-- The row-combining hypotheses from the explicit slot and record data. -/
theorem inputs (hδ : δ ≤ ε) (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (hrecord : ∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P)
    (hf : Fit u F Y (t^2)) (htime : ∀ a, G.T a * P * 32 ≤ F)
    (ht : 0 ≤ t) (hprec : ((3*K).factorial : ℝ) * t ≤ ε) :
    R.Inputs u ε K F Γ t Y where
  mass := G.mass_of_weights hw u hδ hbudget
  band_pos := hc.band_pos
  length_pos := le_trans (by decide) hc.length
  length := G.length
  bins := G.card_labels
  period := le_rfl
  band_log := hc.log
  band_card := hc.band_card
  records a := hc.records (hrecord a)
  invariant a _ hp := G.W_prime (ofWeights hw) hp a
  fit := hf
  time := htime
  tol := ht
  precise := hprec
  threshold := hc.threshold
  scale := hc.scale
  cap := hc.cap
  fit_error := hc.fit_error ht hprec
  exposure_error := hc.exposure_error

/-- This implication is applied for each proposed suffix separately, before
the average over suffixes is used to fix the common band. -/
theorem candidate (hN : N ≤ K) (hδ : δ ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (hrecord : ∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P)
    (hf : Fit u F Y (t^2)) (htime : ∀ a, G.T a * P * 32 ≤ F)
    (ht : 0 ≤ t) (hprec : ((3*K).factorial : ℝ) * t ≤ ε)
    (he : R.meanBefore u Y ≤ e) : Combine.Candidate u ε N e := by
  have hp := G.top
  exact ⟨P, K, by omega, hN, Label s, Hidden (ofWeights hw) s,
    inferInstance, inferInstance, G.family (ofWeights hw), B, σ, inferInstance, R, F, Γ, t, Y,
    G.inputs hw R hδ hbudget hc hrecord hf htime ht hprec, he⟩

end Scale

end Chowla.Prefix
end
end

-- Chowla.Prefix.Schedule
/-! # Prefix costs on the ordinary schedule

The initial segment reciprocal budget goes to zero uniformly over all choices of
bins. The cap is the product of the stage caps with the initial cap.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
namespace Block

variable {Q r : ℕ}

/-- Quantitative reciprocal budget using only the lower bound on each slot. -/
theorem early_budget (a : Large Q) (s : Fin (h Q) × Fin (k Q) → Slot)
    (hs : ∀ i, log (u Q)^10 ≤ (s i).V) :
    StageBins.budget s ≤ 4848 / log (u Q) := by
  have hw := a.wq
  refine (budget_le s (by positivity) hs).trans ?_
  rw [div_le_div_iff₀ (by positivity) hw]
  have h₁ := mul_le_mul a.hhi a.khi (Nat.cast_nonneg (k Q)) (by positivity)
  have h₂ := pow_le_pow_right₀ a.w1 (show 3 ≤ 10 by decide)
  linarith only [mul_le_mul_of_nonneg_right h₁ hw.le, h₂]

/-- A single threshold for Q suffices, independently of the slots chosen. -/
theorem early_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Fin (h Q) × Fin (k Q) → Slot,
      (∀ i, log (u Q)^10 ≤ (s i).V) →
      exp (StageBins.budget s) - 1 ≤ ε^2 := by
  have he : 0 < log (ε^2 + 1) := log_pos (by linarith only [sq_pos_of_pos hε])
  filter_upwards [large, log_u_atTop.eventually_ge_atTop (4848 / log (ε^2 + 1))]
    with Q a hw s hs
  rw [sub_le_iff_le_add]
  have ht : 4848 / log (u Q) ≤ log (ε^2+1) := by
    rw [div_le_iff₀ a.wq, mul_comm]
    exact (div_le_iff₀ he).mp hw
  exact (exp_le_exp.mpr ((early_budget a s hs).trans ht)).trans_eq (exp_log (by positivity))

theorem B_eq (Q : ℕ) (B₀ : ℝ) (r : ℕ) :
    B Q B₀ r = B₀ * ∏ j : Fin r, (R Q j.val)^2 := by
  induction r with
  | zero => simp [B]
  | succ r ih =>
    rw [B_succ, ih, Fin.prod_univ_castSucc, ← mul_assoc]
    rfl

theorem cap_eq (b : Fin r × Fin (k Q) → Bin) :
    Fixed.cap b = ∏ j : Fin r, Fixed.cap (fun i => b (j,i)) :=
  Fintype.prod_prod_type (fun x => (b x).cap)

theorem cap_le (b : Fin r × Fin (k Q) → Bin) {B₀ : ℝ} (hB : 0 ≤ B₀)
    (hc : ∀ j : Fin r, Fixed.cap (fun i => b (j,i)) ≤ R Q j.val) :
    B₀ * (Fixed.cap b)^2 ≤ B Q B₀ r := by
  rw [B_eq, cap_eq, ← prod_pow]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => sq_nonneg _)
      (fun j _ => pow_le_pow_left₀ (Fixed.cap_pos _).le (hc j) 2)) hB

end Block

end Chowla.Prefix
end
end

-- Chowla.Prefix.Refinement
/-! # Fixing the fit after all scale choices

The prime-row records may still depend on the refined fit. The conclusion
chooses a single fit and all its records at the same time. Arbitrarily
small tolerances are allowed because the modulus is fixed first.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Filter
open Chowla.Entropy.StageBins (Label)

namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)
  {A : Finset ℕ} {U V ε δ B Γ e : ℝ} {u : Cut} {N : ℕ}
  (hw : Sample.SeedWeights A U V δ Q)

/-- Fitted messages with an explicit count and mean error. -/
def Messages (u : Cut) (B e : ℝ) (Y : Obs) : Prop :=
  ∃ (σ : Label s → Type) (_ : ∀ a, Fintype (σ a))
    (R : Combine.Records (G.family (ofWeights hw)) B σ),
    (∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P) ∧ R.meanBefore u Y ≤ e

/-- Any eventual bound for the messages in the fit limit yields a candidate
with an actual ordinary prediction. -/
theorem candidate_of_eventual (hN : N ≤ K) (hε : 0 < ε) (hδ : δ ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (he : ∀ᶠ Y in (Ascent.fits u : Filter Obs), G.Messages hw u B e Y) :
    Combine.Candidate u ε N e := by
  let t := ε / ((3*K).factorial : ℝ)
  have hm : (0:ℝ) < (3*K).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3*K).factorial : ℝ)*t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit := Ascent.eventually_fit u (K*P*32) (pow_pos ht 2)
  obtain ⟨Y, hf, σ, hσ, R, hrecord, herr⟩ := (hfit.and he).exists
  have htime (a : Label s) : G.T a * P * 32 ≤ K * P * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le a).trans (G.length a)))
  exact G.candidate hw R hN hδ hbudget hc hrecord hf htime ht.le hprec herr

end Scale

end Chowla.Prefix
end
end

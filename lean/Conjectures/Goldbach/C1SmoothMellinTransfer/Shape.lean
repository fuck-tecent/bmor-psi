import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Frequency

open Finset Filter Topology MeasureTheory Real
open scoped ContDiff
open scoped Classical
noncomputable section
namespace SmoothCOne


def small := env (1/200)
lemma small_int : Integrable small := env_int (by norm_num)
lemma small_pos (x : ℝ) : 0 < small x := env_pos _ _
lemma small_one (x : ℝ) : small x ≤ 1 := env_le (by norm_num) _

structure Big (H : ℝ) : Prop where
  huge : 10^6 ≤ H
  mass : (∫ y, small y) ≤ H

structure Shape (w : ℝ → ℝ) (m : ℕ) (H : ℝ) : Prop extends Big H where
  valid : Valid w
  four : 4 ≤ m
  room : exp (100*m) ≤ H
  sp : ∀ x, |V m w x| ≤ H * env β x
  lb : 1/H ≤ massC (liftC (V m w))
  fq : ∀ t, (21/2:ℝ)*m ≤ |t| → ‖ft (liftC (amp m w)) t‖ ≤ H * speed m t

variable {H : ℝ} {m : ℕ} {w : ℝ → ℝ}

lemma Big.one (b : Big H) : 1 ≤ H := le_trans (by norm_num) b.huge
lemma Big.pos (b : Big H) : 0 < H := lt_of_lt_of_le zero_lt_one b.one
lemma Big.two (b : Big H) : 2 ≤ H := le_trans (by norm_num) b.huge
lemma Big.pw (b : Big H) {i j : ℕ} (h : i ≤ j) : H^i ≤ H^j :=
  pow_le_pow_right₀ b.one h
lemma Big.hp (b : Big H) {i : ℕ} (h : 1 ≤ i) : H ≤ H^i := le_self_pow₀ b.one (by omega)
lemma Big.inv (b : Big H) {i j : ℕ} (h : i ≤ j) : 1/H^j ≤ 1/H^i :=
  one_div_le_one_div_of_le (pow_pos b.pos _) (b.pw h)

lemma Big.sum (b : Big H) {i j k : ℕ} (hi : i < k) (hj : j < k) :
    H^i+H^j ≤ H^k := by
  have hp := b.pos
  have hk : k = k-1+1 := by omega
  calc
    _ ≤ H^(k-1)+H^(k-1) := add_le_add (b.pw (by omega)) (b.pw (by omega))
    _ = H^(k-1)*2 := by ring
    _ ≤ H^(k-1)*H := by gcongr;exact b.two
    _ = _ := by rw [← pow_succ,← hk]

lemma Big.invsum (b : Big H) {i j k : ℕ} (hi : k < i) (hj : k < j) :
    1/H^i+1/H^j ≤ 1/H^k := by
  have hp := b.pos
  calc
    _ ≤ 1/H^(k+1)+1/H^(k+1) := add_le_add (b.inv hi) (b.inv hj)
    _ = 2/H^(k+1) := by ring
    _ ≤ H/H^(k+1) := by gcongr;exact b.two
    _ = _ := by rw [pow_succ];field_simp

lemma Big.exp_large (b : Big H) : H^10000 ≤ exp (H^200/10000) := by
  have hp := b.pos
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  have h1 := log_le_sub_one_of_pos hp
  have h2 : 100000000 ≤ H^2 := by
    have hh := b.huge
    exact (show (100000000:ℝ) ≤ ((10:ℝ)^6)^2 by norm_num).trans (by gcongr)
  norm_num
  linarith only [h1,mul_le_mul_of_nonneg_right h2 hp.le,
    show H^2*H ≤ H^200 by rw [← pow_succ];exact b.pw (by decide)]

lemma Big.exp_small (b : Big H) : exp (-(H^200/10000)) ≤ 1/H^10000 := by
  rw [Real.exp_neg,← one_div]
  have h := b.pos
  apply one_div_le_one_div_of_le _ b.exp_large
  positivity

lemma amp_nn (m : ℕ) (w : ℝ → ℝ) (x : ℝ) : 0 ≤ amp m w x := sq_nonneg _

lemma Valid.amp_smooth (v : Valid w) (m : ℕ) : ContDiff ℝ ∞ (amp m w) :=
  (v.v_smooth m).pow 2

lemma Shape.amp_le (s : Shape w m H) (x : ℝ) :
    amp m w x ≤ H^2 * env (2*β) x := by
  rw [amp,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (s.sp x) 2).trans_eq ?_
  rw [mul_pow,env,env,← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma Shape.amp_small (s : Shape w m H) (x : ℝ) :
    amp m w x ≤ H^2 * small x := by
  refine (s.amp_le x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg H))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by unfold β;norm_num) (abs_nonneg _))

lemma Shape.amp_int (s : Shape w m H) : Integrable (amp m w) :=
  (small_int.const_mul (H^2)).mono' (s.valid.amp_smooth m).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (amp_nn ..)];exact s.amp_small x)

lemma Shape.amp_mass (s : Shape w m H) : massC (liftC (amp m w)) ≤ H^3 := by
  rw [massC_real]
  simp_rw [abs_of_nonneg (amp_nn ..)]
  have h := integral_mono s.amp_int (small_int.const_mul (H^2)) s.amp_small
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left s.mass (sq_nonneg H)).trans_eq (pow_succ H 2).symm)
end SmoothCOne

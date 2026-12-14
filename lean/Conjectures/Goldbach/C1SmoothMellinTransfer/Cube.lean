import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Cut

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {H : ℝ} {m : ℕ} {w : ℝ → ℝ}

lemma exp_abs_speed (b : Big H) (hr : exp (100*m) ≤ H) (t : ℝ) :
    exp |t| * speed m t ≤ H^2 := by
  let a := 3*|t|-(63/2)*m
  have h1 : exp a * speed m t ≤ 2 := by
    change exp a * exp (-(1/2)*exp a) ≤ 2
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith only [Real.add_one_le_exp ((1/2)*exp a)]
  have h2 : exp |t| ≤ H*exp a := by
    refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right hr (exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold a
    linarith [abs_nonneg t, Nat.cast_nonneg (α:=ℝ) m]
  calc
    _ ≤ H*exp a * speed m t := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = H * (exp a * speed m t) := mul_assoc _ _ _
    _ ≤ H * H := mul_le_mul_of_nonneg_left (h1.trans b.two) b.pos.le
    _ = _ := (sq H).symm

lemma Shape.ft_exp (s : Shape w m H) (t : ℝ) :
    exp |t| * ‖ft (liftC (amp m w)) t‖ ≤ H^4 := by
  have hp := s.pos
  rcases le_total (21/2*m:ℝ) |t| with h | h
  · refine (mul_le_mul_of_nonneg_left (s.fq _ h) (exp_pos _).le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (exp_abs_speed s.toBig s.room t) hp.le).trans ?_
    rw [mul_comm,← pow_succ]
    exact s.pw (by decide)
  · have ha : exp |t| ≤ H := (Real.exp_le_exp.mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) m])).trans s.room
    exact (mul_le_mul ha ((ft_mass _).trans s.amp_mass) (norm_nonneg _)
      hp.le).trans_eq (by ring)

lemma Shape.ft_amp (s : Shape w m H) (t : ℝ) :
    ‖ft (liftC (amp m w)) t‖ ≤ H^4*small t := by
  have hp := s.pos
  have ht := s.ft_exp t
  rw [mul_comm,← le_div_iff₀ (exp_pos _),div_eq_mul_inv,← Real.exp_neg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [abs_nonneg t])) (by positivity))

lemma Shape.ft_amp_int (s : Shape w m H) : Integrable (ft (liftC (amp m w))) :=
  (small_int.const_mul (H^4)).mono'
    (ft_cont (f:=liftC (amp m w)) s.amp_int.ofReal).aestronglyMeasurable
    (Eventually.of_forall s.ft_amp)

lemma Shape.ft_amp_mass (s : Shape w m H) : massC (ft (liftC (amp m w))) ≤ H^5 := by
  have h := integral_mono s.ft_amp_int.norm (small_int.const_mul (H^4)) s.ft_amp
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left s.mass (by positivity)).trans_eq (pow_succ H 4).symm)

lemma Shape.ft_amp_cube (s : Shape w m H) (t : ℝ) :
    |t|^3*‖ft (liftC (amp m w)) t‖ ≤ H^5 := by
  have hp := s.pos
  have h1 := Real.pow_div_factorial_le_exp _ (abs_nonneg t) 3
  norm_num [Nat.factorial] at h1
  have h2 : |t|^3 ≤ H*exp |t| :=
    (show |t|^3 ≤ 6*exp |t| by linarith).trans
      (mul_le_mul_of_nonneg_right (le_trans (by norm_num) s.huge) (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (s.ft_exp t) hp.le).trans_eq (by ring)

end SmoothCOne

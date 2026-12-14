import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Cut
import Conjectures.Goldbach.C1SmoothMellinTransfer.Norm

open Finset Filter Topology MeasureTheory Real
open scoped ContDiff
open scoped Classical
noncomputable section
namespace SmoothCOne


def bandAmp (m : ℕ) (w : ℝ → ℝ) (L x : ℝ) := veil L x * amp m w x
def tri (m : ℕ) (w : ℝ → ℝ) (L y : ℝ) := cut (y/L) * ulog m w (y-L)

variable {H L : ℝ} {m : ℕ} {w : ℝ → ℝ}

lemma Shape.ulog_nn (s : Shape w m H) (x : ℝ) : 0 ≤ ulog m w x :=
  div_nonneg (mul_nonneg (exp_pos _).le (amp_nn ..)) s.den_pos.le

lemma Shape.ulog_le (s : Shape w m H) (x : ℝ) :
    ulog m w x ≤ H^19 * exp (-(x/2)-2*β*|x|) := by
  have hp := s.pos
  rw [ulog,div_eq_mul_one_div]
  refine (mul_le_mul (s.weighted x _) s.rec_bd (one_div_pos.mpr s.den_pos).le
    (by positivity)).trans_eq ?_
  ring

lemma Shape.ulog_bd (s : Shape w m H) (x : ℝ) : ulog m w x ≤ H^19 := by
  have hp := s.pos
  refine (s.ulog_le x).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_))
  unfold β
  linarith [neg_abs_le x, abs_nonneg x]

lemma Shape.ulog_tail (s : Shape w m H) {x : ℝ} (hx : 0 ≤ x) :
    ulog m w x ≤ H^19*exp (-(101/100)*x) := by
  have hp := s.pos
  refine (s.ulog_le x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [abs_of_nonneg hx]
  unfold β
  linarith

lemma Shape.U_nn (s : Shape w m H) {x : ℝ} (hx : 0 < x) : 0 ≤ U m w x := by
  rw [← Real.exp_log hx,U_exp];exact s.ulog_nn _

lemma Shape.U_bd (s : Shape w m H) {x : ℝ} (hx : 0 < x) : U m w x ≤ H^19 := by
  rw [← Real.exp_log hx,U_exp];exact s.ulog_bd _

lemma Shape.band_int (s : Shape w m H) (L : ℝ) : Integrable (bandAmp m w L) := by
  have hc := (s.valid.amp_smooth m).continuous
  have hv := (veil_smooth L).continuous
  unfold bandAmp
  refine s.amp_int.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (veil_nn ..) (amp_nn ..))]
  exact mul_le_of_le_one_left (amp_nn ..) (veil_le ..)

lemma Valid.tri_smooth (v : Valid w) (m : ℕ) (L : ℝ) : ContDiff ℝ ∞ (tri m w L) := by
  have hc := cut_smooth
  have hu := v.ulog_smooth m
  unfold tri
  fun_prop

lemma tri_supp (m : ℕ) (w : ℝ → ℝ) (hL : 0 < L) :
    tsupport (tri m w L) ⊆ Set.Icc (L/16) (1025*L) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change L/16 ≤ x ∧ x ≤ 1025*L
  by_contra! hh
  apply hx
  rw [tri,cut_out,zero_mul]
  by_cases h : L/16 ≤ x
  · exact Or.inr ((le_div_iff₀ hL).mpr (hh h).le)
  · exact Or.inl ((div_le_iff₀ hL).mpr (by linarith))

lemma Shape.tri_bd (s : Shape w m H) (L y : ℝ) : |tri m w L y| ≤ H^19 := by
  rw [tri,abs_of_nonneg (mul_nonneg (cut_nn _) (s.ulog_nn _))]
  exact (mul_le_of_le_one_left (s.ulog_nn _) (cut_le _)).trans (s.ulog_bd _)

lemma tri_add (m : ℕ) (w : ℝ → ℝ) (hL : 0 < L) (x : ℝ) :
    tri m w L (x+L) = exp (-(x/2))*bandAmp m w L x / den m w := by
  rw [tri,add_sub_cancel_right,add_div,div_self hL.ne',add_comm _ (1:ℝ),ulog,bandAmp,veil,ψ]
  ring

end SmoothCOne

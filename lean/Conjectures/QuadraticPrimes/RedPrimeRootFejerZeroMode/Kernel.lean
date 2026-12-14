import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
noncomputable section
namespace QuadraticFejer
open Finset
open scoped ComplexConjugate

def e (t : ℝ) := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
def S (H : ℕ) (x : ℝ) := ∑ j ∈ range (H+1), e ((j:ℝ)*x)
def K (H : ℕ) (x : ℝ) := ‖S H x‖^2 / ((H:ℝ)+1)

@[simp] lemma e_zero : e 0 = 1 := by simp [e]
@[simp] lemma e_norm (u : ℝ) : ‖e u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma e_add (u v : ℝ) : e (u+v) = e u * e v := by
  simp [e,mul_add,add_mul,Complex.exp_add]
lemma e_neg (u : ℝ) : e (-u) = conj (e u) := by
  simp [e,← Complex.exp_conj,map_ofNat]

lemma S_succ (H : ℕ) (x : ℝ) :
    S (H+1) x = e x*S H x + 1 := by
  unfold S
  rw [sum_range_succ',mul_sum]
  simp only [Nat.cast_zero,zero_mul,e_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← e_add]
  push_cast
  congr 1
  ring

lemma S_tail (H : ℕ) (x : ℝ) :
    (e x*S H x).re = ∑ h ∈ Icc 1 (H+1), (e ((h:ℝ)*x)).re := by
  have h1 : e x*S H x = S (H+1) x - 1 := by rw [S_succ,add_sub_cancel_right]
  rw [h1,S,Complex.sub_re,Complex.re_sum,Complex.one_re]
  have hh : range (H+1+1) = insert 0 (Icc 1 (H+1)) := by
    ext k
    simp only [mem_insert,mem_range,mem_Icc]
    omega
  rw [hh,sum_insert (by simp)]
  simp

lemma energy (H : ℕ) (x : ℝ) :
    ‖S H x‖^2 = ((H:ℝ)+1)+2*∑ h ∈ Icc 1 H, ((H:ℝ)+1-h)*(e ((h:ℝ)*x)).re := by
  induction H with
  | zero => simp [S]
  | succ H ih =>
    have hf : ‖S (H+1) x‖^2 = ‖S H x‖^2 + 1 +
        2*(∑ h ∈ Icc 1 (H+1), (e ((h:ℝ)*x)).re) := by
      rw [S_succ,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
        Complex.normSq_eq_norm_sq, norm_mul,e_norm,one_mul]
      simp only [map_one,mul_one,S_tail]
    rw [hf,ih,sum_Icc_succ_top (a:=1) (b:=H) (by omega),
      sum_Icc_succ_top (a:=1) (b:=H) (by omega)]
    push_cast
    have hc : (∑ h ∈ Icc 1 H, ((H:ℝ)+1+1-h)*(e ((h:ℝ)*x)).re) =
        (∑ h ∈ Icc 1 H, ((H:ℝ)+1-h)*(e ((h:ℝ)*x)).re) +
        (∑ h ∈ Icc 1 H, (e ((h:ℝ)*x)).re) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      ring
    rw [hc]
    ring

lemma kernel (H : ℕ) (x : ℝ) :
    K H x = 1+2*(∑ h ∈ Icc 1 H, (1-(h:ℝ)/(H+1))*(e ((h:ℝ)*x)).re) := by
  rw [K,energy,div_eq_iff (by positivity)]
  rw [add_mul,one_mul,mul_assoc 2,sum_mul]
  congr 2
  refine sum_congr rfl fun h _ => ?_
  field_simp

end QuadraticFejer

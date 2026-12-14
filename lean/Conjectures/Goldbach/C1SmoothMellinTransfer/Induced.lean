import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Mass
import Conjectures.Goldbach.C1SmoothMellinTransfer.Primitive

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


open DirichletCharacter GoldbachR581

def termC (a : ℕ → ℝ) (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  χ (n : ZMod q) * (a n:ℂ)

def transC (a : ℕ → ℝ) (χ : DirichletCharacter ℂ q) := ∑' n, termC a χ n

def actual (N m : ℕ) (w : ℝ → ℝ) (H : ℝ) (χ : DirichletCharacter ℂ N) :=
  transC (wt N m w) χ / (rt (H^200):ℂ)

lemma clipped_eq (m : ℕ) (w : ℝ → ℝ) (H : ℝ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    clipped m w H χ = transC (tw m w (H^200)) χ / (rt (H^200):ℂ) := by
  simp only [clipped,transC,termC,tw,mangoldtSum,Complex.ofReal_mul,mul_assoc]

lemma termC_le (χ : DirichletCharacter ℂ q) (n : ℕ) {a : ℕ → ℝ} (ha : 0 ≤ a n) :
    ‖termC a χ n‖ ≤ a n := by
  rw [termC,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_of_le_one_left ha (χ.norm_le_one _)

lemma termC_sum {a : ℕ → ℝ} (ha : Summable a) (χ : DirichletCharacter ℂ q) :
    Summable (termC a χ) := by
  refine Summable.of_norm_bounded ha.abs (fun n => ?_)
  rw [termC,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)

lemma at_unit {q : ℕ} (hd : q ∣ N) (χ : DirichletCharacter ℂ q) {a : ZMod N}
    (ha : IsUnit a) :
    (changeLevel hd χ) a = χ (ZMod.cast a) := by
  simpa only [ha.unit_spec] using changeLevel_eq_cast_of_dvd χ hd ha.unit

lemma lift_minus (hd : q ∣ N) (χ : DirichletCharacter ℂ q) :
    (changeLevel hd χ) (-1 : ZMod N) = χ (-1 : ZMod q) := by
  rw [at_unit hd χ isUnit_one.neg,ZMod.cast_neg hd,ZMod.cast_one hd]

lemma lift_coprime (hd : q ∣ N) (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n.Coprime N) :
    (changeLevel hd χ) (n:ZMod N) = χ (n:ZMod q) := by
  rw [at_unit hd χ ((ZMod.isUnit_iff_coprime _ _).mpr hn),ZMod.cast_natCast hd]

set_option maxRecDepth 4096 in
lemma Stage.cost_bound (s : Stage w N m H T) (hd : q ∣ N)
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖termC (wt N m w) (changeLevel hd χ) n - termC (tw m w (H^200)) χ n‖ ≤ cost N H n := by
  have hp := s.pos
  have hL : 0 < H^200 := by positivity
  rw [cost]
  by_cases h : n.Coprime N
  · rw [termC,termC,lift_coprime hd χ h,← mul_sub,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (s.tw_le _))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (s.tw_le _)) (χ.norm_le_one _)).trans
      ((s.diff_excess n).trans (le_add_of_nonneg_right (block_nn _ (by positivity) _)))
  · have hh : ¬IsUnit (n:ZMod N) := mt (ZMod.isUnit_iff_coprime n N).mp h
    rw [termC,MulChar.map_nonunit _ hh,zero_mul,zero_sub,norm_neg]
    refine (termC_le χ _ (s.tw_nn _)).trans ?_
    by_cases hz : tw m w (H^200) n = 0
    · rw [hz];exact add_nonneg (s.excess_nn _) (block_nn _ (by positivity) _)
    · rw [blockW,ite_eq_left (badSet_mem s.np hL hz h)]
      exact (s.tw_size _).trans (le_add_of_nonneg_left (s.excess_nn _))

lemma Stage.induced_err (s : Stage w N m H T) (r : Rich H) [NeZero q]
    (hd : q ∣ N) (χ : DirichletCharacter ℂ q) :
    ‖actual N m w H (changeLevel hd χ) - clipped m w H χ‖ ≤ 1/H^9300 := by
  have hp := s.pos
  have he := s.cost_bound hd χ
  have ht := cost_sum N H
  have hj := Summable.of_nonneg_of_le (fun n => norm_nonneg _) he ht
  rw [actual,clipped_eq,← sub_div,transC,transC,← (termC_sum s.wt_sum _).tsum_sub
    (termC_sum (tw_summable m w (by positivity)) _),norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rt_pos _)]
  exact (div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm hj).trans
    (hj.tsum_le_tsum he ht)) (rt_pos _).le).trans (s.cost_estimate r)

theorem Stage.induced (s : Stage w N m H T) (hr : Hyp) (r : Rich H) [NeZero q]
    (hd : q ∣ N) {χ : DirichletCharacter ℂ q} (hc : χ.IsPrimitive) :
    ‖actual N m w H (changeLevel hd χ) - (center q (H^200) - short N m w T χ)‖
      ≤ 1/H^3300 :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (s.induced_err r hd χ) (s.primitive hr hc (Nat.le_of_dvd s.np hd))).trans
      (s.invsum (by decide) (by decide)))

end SmoothCOne

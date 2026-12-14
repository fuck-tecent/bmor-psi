import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Conductor

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


open DirichletCharacter

lemma sq_compare {a b : ℂ} {A B : ℝ} (ha : ‖a-b‖ ≤ A) (hb : ‖b‖ ≤ B) :
    |‖a‖^2-‖b‖^2| ≤ A*(A+2*B) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
  exact mul_le_mul ((abs_norm_sub_norm_le a b).trans ha)
    (by linarith [norm_le_norm_sub_add a b]) (by positivity) ((norm_nonneg _).trans ha)

lemma Big.minor_sq (b : Big H) {z t : ℂ} (hz : ‖z - -t‖ ≤ 1/H^3300) (ht : ‖t‖ ≤ H^223) :
    |‖z‖^2-‖t‖^2| ≤ 1/H^3000 := by
  have hp := b.pos
  have hi := sq_compare hz (show ‖-t‖ ≤ H^223 by rwa [norm_neg])
  rw [norm_neg] at hi
  refine hi.trans ?_
  have h1 : 1/H^3300 ≤ H^223 := by
    exact (one_div_le_one_div_of_le b.pos (b.hp (by decide))).trans
      ((one_div_le_one_div_of_le zero_lt_one b.one).trans (by
        rw [div_one]; exact one_le_pow₀ b.one))
  have h2 : 1/H^3300+2*H^223 ≤ H^300 := by
    calc
      _ ≤ 3*H^223 := by linarith only [h1]
      _ ≤ H*H^223 := by gcongr;exact le_trans (by norm_num) b.huge
      _ ≤ _ := by rw [mul_comm,← pow_succ];exact b.pw (by decide)
  exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1/H^3300)).trans_eq
    (by field_simp)

lemma Big.major_sq (b : Big H) {z t : ℂ} (hz : ‖z - ((rt (H^200):ℂ)-t)‖ ≤ 1/H^3300)
    (ht : ‖t‖ ≤ H^223) :
    |‖z‖^2-rt (H^200)^2| ≤ rt (H^200)^2*(1/H^3000) := by
  have hp := b.pos
  have h1 : 1/H^3300 ≤ H := by
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ b.one)).trans (by rw [div_one];exact b.one)
  have he : ‖z - (rt (H^200):ℂ)‖ ≤ H^224 := by
    have hi := norm_sub_le_norm_sub_add_norm_sub z ((rt (H^200):ℂ)-t) (rt (H^200):ℂ)
    rw [sub_right_comm,sub_self,zero_sub,norm_neg] at hi
    refine hi.trans ((add_le_add (hz.trans h1) ht).trans ?_)
    simpa only [pow_one] using b.sum (i:=1) (j:=223) (k:=224) (by decide) (by decide)
  have hr := rt_pos (H^200)
  have hn : ‖(rt (H^200):ℂ)‖ = rt (H^200) := by rw [Complex.norm_real,Real.norm_of_nonneg hr.le]
  have hh := sq_compare he hn.le
  rw [hn] at hh
  have hx : H^224 ≤ rt (H^200) := (b.pw (by decide : 224 ≤ 10000)).trans b.rt_large
  refine hh.trans ?_
  calc
    _ ≤ H^224 * (3*rt (H^200)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
    _ = (3*H^3224)*rt (H^200)*(1/H^3000) := by field_simp
    _ ≤ rt (H^200)*rt (H^200)*(1/H^3000) := by
      have hh1 : 3*H^3224 ≤ H^10000 := by
        refine (mul_le_mul_of_nonneg_right (le_trans (by norm_num) b.huge)
          (by positivity : 0 ≤ H^3224)).trans ?_
        rw [mul_comm,← pow_succ];exact b.pw (by decide)
      gcongr;exact hh1.trans b.rt_large
    _ = _ := by rw [sq]

end SmoothCOne

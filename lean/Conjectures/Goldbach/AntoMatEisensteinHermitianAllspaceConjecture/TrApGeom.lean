import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrApShift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.ValMinAbs

namespace Tr.Ap
open Finset

lemma small_geometric (S : ℕ) (z : ℂ)
    (hs : ∀ n ≤ S, ‖z^n - 1‖ ≤ 1/2) :
    (S:ℝ)/2 * ‖z-1‖ ≤ ‖z^S-1‖ := by
  have h : ‖(∑ n ∈ range S, z^n) - (S:ℂ)‖ ≤ (S:ℝ)/2 := by
    rw [show (S:ℂ) = ∑ _n ∈ range S, (1:ℂ) by simp, ← sum_sub_distrib]
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => (1:ℝ)/2)
      (fun n hn => hs n (mem_range.mp hn).le)).trans_eq ?_)
    simp [div_eq_mul_inv]
  have h1 := norm_le_norm_sub_add (S:ℂ) (∑ n ∈ range S, z^n)
  rw [norm_sub_rev, Complex.norm_natCast] at h1
  have h2 : (S:ℝ)/2 ≤ ‖∑ n ∈ range S, z^n‖ := by linarith
  rw [← geom_sum_mul z S,norm_mul]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

lemma bounded_powers (T U : ℕ) (ht : 0 < T) (hu : 0 < U) (z : ℂ)
    (hz : ‖z‖ = 1) (h : ∀ s : ℕ, U*s ≤ T → (T:ℝ)*‖z^s-1‖ ≤ U) :
    (T:ℝ)^2 * ‖z-1‖ ≤ 8*(U:ℝ)^2 := by
  have ht' : (0:ℝ) < T := by positivity
  by_cases hb : T ≤ 2*U
  · have h1 : ‖z-1‖ ≤ 2 := (norm_sub_le ..).trans_eq (by rw [hz,norm_one]; norm_num)
    have h2 : (T:ℝ) ≤ 2*(U:ℝ) := by exact_mod_cast hb
    calc
      _ ≤ (2*(U:ℝ))^2 * 2 := by gcongr
      _ = _ := by ring
  let S := T/U
  have hs : U*S ≤ T := Nat.mul_div_le T U
  have htS : T ≤ 2*U*S := by
    have huS : U ≤ U*S := Nat.le_mul_of_pos_right U ((Nat.div_pos (by omega) hu))
    have hlo : T < U*(S+1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hu).mp (show T/U < S+1 by omega)
    rw [mul_add,mul_one] at hlo
    rw [mul_assoc]
    omega
  have h2 : 2*(U:ℝ) ≤ T := by exact_mod_cast Nat.le_of_not_ge hb
  have h3 : (T:ℝ) ≤ 2*(U:ℝ)*S := by exact_mod_cast htS
  have hsmall (n : ℕ) (hn : n ≤ S) : ‖z^n - 1‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ ht'
    linarith [h n ((Nat.mul_le_mul_left U hn).trans hs)]
  have h4 := mul_le_mul_of_nonneg_left (small_geometric S z hsmall) ht'.le
  have h5 := h4.trans (h S hs)
  calc
    _ = (T:ℝ) * (T * ‖z-1‖) := by ring
    _ ≤ (2*(U:ℝ)*S) * (T * ‖z-1‖) := by gcongr
    _ = 4*(U:ℝ) * (T * ((S:ℝ)/2 * ‖z-1‖)) := by ring
    _ ≤ 4*(U:ℝ) * U := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (U:ℝ)]

lemma pow_norm (z : ℂ) (hz : ‖z‖ = 1) (d : ℕ) :
    ‖z^d-1‖ ≤ (d:ℝ)*‖z-1‖ := by
  rw [← geom_sum_mul z d,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (unit_sum_le (fun n => z^n) (fun n => by simp [hz]) d) (norm_nonneg _)

lemma small_angle {M : ℕ} [NeZero M] (x : ZMod M) :
    (x.valMinAbs.natAbs : ℝ) ≤ M * ‖ZMod.stdAddChar x - 1‖ := by
  let h := x.valMinAbs
  let t := Real.pi * (h:ℝ) / (M:ℝ)
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hab : |(h:ℝ)| = (h.natAbs:ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hn : |(h:ℝ)| * 2 ≤ (M:ℝ) := by
    have h1 : h.natAbs*2 ≤ M := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp
      x.natAbs_valMinAbs_le
    rw [hab]
    exact_mod_cast h1
  have he : |t| = Real.pi * |(h:ℝ)| / (M:ℝ) := by
    dsimp [t]; rw [abs_div,abs_mul,abs_of_pos hm,abs_of_pos Real.pi_pos]
  have ht : |t| ≤ Real.pi / 2 := by
    rw [he, div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left hn Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin ht
  have hx : ZMod.stdAddChar x = Complex.exp (Complex.I * ((2*t:ℝ):ℂ)) := by
    have ep : (h : ZMod M) = x := x.coe_valMinAbs
    rw [← ep, ZMod.stdAddChar_coe]
    dsimp [t]
    push_cast
    congr 1
    ring
  rw [hx, Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*t/2 = t by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change (h.natAbs : ℝ) ≤ _
  rw [← hab]
  have hs : |(h:ℝ)| * 2 ≤ M * |Real.sin t| := by
    calc
      _ = (M:ℝ) * (2 / Real.pi * |t|) := by rw [he]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsin hm.le
  nlinarith [abs_nonneg (h:ℝ)]

end Tr.Ap

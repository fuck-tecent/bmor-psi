import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

namespace Tr.Ap

open Finset
open scoped ComplexConjugate

lemma unit_sum_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (T : ℕ) :
    ‖∑ t ∈ range T, f t‖ ≤ T := by
  refine (norm_sum_le ..).trans ?_
  simp [hf]

lemma shift_sum (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (T s : ℕ) :
    ‖(∑ t ∈ range T, f (s+t)) - ∑ t ∈ range T, f t‖ ≤ 2*(s:ℝ) := by
  have he := sum_range_add f s T
  rw [add_comm s T, sum_range_add] at he
  rw [show (∑ t ∈ range T, f (s+t)) - ∑ t ∈ range T, f t =
      (∑ t ∈ range s, f (T+t)) - ∑ t ∈ range s, f t by
    rw [sub_eq_sub_iff_add_eq_add, add_comm]
    simpa only [add_comm] using he.symm]
  refine (norm_sub_le ..).trans ?_
  rw [two_mul]
  exact add_le_add (unit_sum_le (fun t => f (T+t)) (fun _ => hf _) s)
    (unit_sum_le f hf s)

lemma energy_bound (H T : ℕ) (hh : 0 < H) (f : ℕ → ℕ → ℂ)
    (hf : ∀ i n, ‖f i n‖ = 1)
    (hc : ∀ i ∈ range H, ∀ j ∈ range H, i ≠ j →
      ‖∑ t ∈ range T, f i t * conj (f j t)‖ ≤ (T:ℝ)/H) :
    ‖∑ i ∈ range H, ∑ t ∈ range T, f i t‖^2 ≤ (T:ℝ)*((H:ℝ)*(2*T)) := by
  let S t := ∑ i ∈ range H, f i t
  let R i j := ∑ t ∈ range T, f i t * conj (f j t)
  have he : ((∑ t ∈ range T, ‖S t‖^2 : ℝ) : ℂ) =
      ∑ i ∈ range H, ∑ j ∈ range H, R i j := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',S,map_sum,
      sum_mul_sum,R]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hrow (i : ℕ) (hi : i ∈ range H) : ‖∑ j ∈ range H, R i j‖ ≤ 2*(T:ℝ) := by
    calc
      _ ≤ ∑ j ∈ range H, ((T:ℝ)/H + (if i = j then (T:ℝ) else 0)) := by
        refine (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
        split
        · have he' : ‖R i j‖ ≤ T := by
            exact unit_sum_le (fun t => f i t * conj (f j t))
              (fun t => by simp [hf]) T
          exact he'.trans (le_add_of_nonneg_left (by positivity))
        · next hn => simpa using hc i hi j hj hn
      _ = _ := by
        simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq,hi,ite_true]
        have hH : (H:ℝ) ≠ 0 := by positivity
        field_simp
        ring
  have hb : (∑ t ∈ range T, ‖S t‖^2) ≤ (H:ℝ)*(2*T) := by
    have ha := (norm_sum_le (range H) (fun i => ∑ j ∈ range H, R i j)).trans
      (sum_le_sum hrow)
    rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      sum_const,card_range,nsmul_eq_mul] at ha
    exact ha
  rw [sum_comm]
  have ht := sq_sum_le_card_mul_sum_sq (s := range T) (f := fun t => ‖S t‖)
  rw [card_range] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range T) S) 2).trans
    (ht.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

lemma large_corr (δ : ℝ) (hd : 0 < δ) (T H s : ℕ) (ht : 0 < T) (hh : 0 < H)
    (hbig : 8 < (H:ℝ)*δ^2) (hs : 4*(H:ℝ)*s ≤ δ*T)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (h : δ*T ≤ ‖∑ t ∈ range T, f t‖) :
    ∃ i ∈ range H, ∃ j ∈ range H, i ≠ j ∧
      (T:ℝ)/H < ‖∑ t ∈ range T, f (i*s+t) * conj (f (j*s+t))‖ := by
  by_contra! hn
  let g (i t : ℕ) := f (i*s+t)
  let U i := ∑ t ∈ range T, g i t
  let F := ∑ t ∈ range T, f t
  have he := energy_bound H T hh g (fun _ _ => hf _) hn
  have he' : ‖(∑ i ∈ range H, U i) - (H:ℂ)*F‖ ≤ (H:ℝ)*(δ*T/2) := by
    rw [show (H:ℂ)*F = ∑ _i ∈ range H, F by simp, ← sum_sub_distrib]
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => δ*T/2) ?_).trans_eq ?_)
    · intro i hi
      have hi' : (i:ℝ) ≤ H := by exact_mod_cast (mem_range.mp hi).le
      refine (shift_sum f hf T (i*s)).trans ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) s)]
    · simp
  have h1 := norm_le_norm_sub_add ((H:ℂ)*F) (∑ i ∈ range H, U i)
  rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at h1
  have h2 : (H:ℝ)*δ*T/2 ≤ ‖∑ i ∈ range H, U i‖ := by
    change δ*T ≤ ‖F‖ at h
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) H)]
  have h3 := (pow_le_pow_left₀ (by positivity) h2 2).trans he
  have h4 := mul_lt_mul_of_pos_right hbig (show 0 < (H:ℝ)*T^2 by positivity)
  linarith only [h3,h4]

end Tr.Ap

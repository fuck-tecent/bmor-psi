import Mathlib
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval

open Finset
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval

noncomputable section
namespace PCFourier

def block (f : ℕ → ℂ) (β : ℝ) (A B : ℕ) : ℂ :=
  ∑ n ∈ Ioc A B, ee (β * n) * f n

theorem step_bound (β : ℝ) (n : ℕ) :
    ‖ee (β * (↑(n + 1 : ℕ))) - ee (β * n)‖ ≤ 8 * |β| := by
  rw [show β * (↑(n + 1 : ℕ)) = β * (n : ℝ) + β by push_cast; ring,
    ee_add, ← mul_sub_one, norm_mul, norm_ee, one_mul]
  have h : ee β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold ee
    push_cast
    ring_nf
  rw [h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem edge_bound {f : ℕ → ℂ} {β H : ℝ} {A B : ℕ}
    (hH : 0 ≤ H) (hlen : ((B - A : ℕ) : ℝ) * |β| ≤ 1)
    (hf : ∀ n, A ≤ n → n ≤ B → ‖∑ i ∈ range (n + 1), f i‖ ≤ H) :
    ‖block f β A B‖ ≤ 10 * H := by
  unfold block
  by_cases h : A < B
  · have hp := sum_Ioc_by_parts (fun i : ℕ => ee (β * i)) f h
    simp only [smul_eq_mul] at hp
    rw [hp]
    have ht : ‖∑ i ∈ Ioc A (B - 1), (ee (β * ↑(i + 1)) - ee (β * ↑i)) *
        ∑ k ∈ range (i + 1), f k‖ ≤ 8 * H := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ Ioc A (B - 1), 8 * |β| * H := by
          apply sum_le_sum
          intro i hi
          rw [mem_Ioc] at hi
          rw [norm_mul]
          exact mul_le_mul (step_bound β i) (hf i (by omega) (by omega))
            (norm_nonneg _) (by positivity)
        _ = ((B - 1 - A : ℕ) : ℝ) * (8 * |β| * H) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ ((B - A : ℕ) : ℝ) * (8 * |β| * H) := by
          gcongr
          omega
        _ ≤ 8 * H := by nlinarith only [mul_le_mul_of_nonneg_right hlen hH]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) ht).trans ?_)
    rw [norm_mul, norm_mul, norm_ee, norm_ee, one_mul, one_mul]
    linarith [hf A le_rfl h.le, hf B h.le le_rfl]
  · rw [Ioc_eq_empty (by omega), sum_empty, norm_zero]
    positivity

theorem shift_block (f : ℕ → ℂ) (β : ℝ) (A B j : ℕ) :
    (∑ k ∈ Ioc A B, ee (β * k) * f (k + j)) =
      ee (-β * j) * block f β (A + j) (B + j) := by
  unfold block
  rw [mul_sum]
  refine sum_bij (fun k _ => k + j) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Ioc] at hk ⊢
    omega
  · intro i _ k _ he
    omega
  · intro k hk
    rw [mem_Ioc] at hk
    exact ⟨k - j, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _
    rw [← mul_assoc, ← ee_add, show -β * j + β * ↑(k + j) = β * k by push_cast; ring]

theorem shift_cost {f : ℕ → ℂ} {β H : ℝ} {A B L : ℕ}
    (hH : 0 ≤ H) (hAB : A ≤ B) (hβ : (L : ℝ) * |β| ≤ 1)
    (hf : ∀ n, A ≤ n → n ≤ B + L → ‖∑ i ∈ range (n + 1), f i‖ ≤ H)
    (j : ℕ) (hj : j < L) :
    ‖block f β A B - block f β (A + j) (B + j)‖ ≤ 20 * H := by
  have he : ∀ N, A ≤ N → N ≤ B → ‖block f β N (N + j)‖ ≤ 10 * H := by
    intro N hN hNB
    refine edge_bound hH (le_trans ?_ hβ) (fun n hn hn' => hf n (by omega) (by omega))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N + j - N ≤ L by omega))
      (abs_nonneg _)
  have hsplit : block f β A B - block f β (A + j) (B + j) =
      block f β A (A + j) - block f β B (B + j) := by
    rw [sub_eq_sub_iff_add_eq_add]
    unfold block
    rw [sum_Ioc_consecutive _ hAB (by omega), sum_Ioc_consecutive _ (by omega) (by omega)]
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by linarith [he A le_rfl hAB, he B hAB le_rfl])

def window (f : ℕ → ℂ) (L k : ℕ) : ℂ := ∑ j ∈ range L, f (k + j)

theorem smooth_block {f : ℕ → ℂ} {β H : ℝ} {A B L : ℕ}
    (hH : 0 ≤ H) (hAB : A ≤ B) (hL : 1 ≤ L)
    (hβ : |β| ≤ 1 / (2 * (L : ℝ)))
    (hf : ∀ n, A ≤ n → n ≤ B + L → ‖∑ i ∈ range (n + 1), f i‖ ≤ H) :
    (L : ℝ) / 2 * ‖block f β A B‖ ≤
      (∑ k ∈ Ioc A B, ‖window f L k‖) + (L : ℝ) * (20 * H) := by
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hβ' : (L : ℝ) * |β| ≤ 1 := by
    linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 2 * L)).mp hβ]
  let w := fun j : ℕ => ee (-β * j)
  have hw : (L : ℝ) / 2 ≤ ‖∑ j ∈ range L, w j‖ := by
    refine le_trans ?_ (norm_geom_sum_ee_ge hL hβ)
    rw [show (L : ℝ) / 2 = (1 / 2 : ℝ) * L by ring]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ Real.pi_pos).mpr
      (by linarith [Real.pi_lt_four])) hLp.le
  have heq : (∑ j ∈ range L, w j) * block f β A B =
      (∑ k ∈ Ioc A B, ee (β * k) * window f L k) +
      ∑ j ∈ range L, w j * (block f β A B - block f β (A+j) (B+j)) := by
    simp only [window, mul_sum]
    rw [sum_comm (s := Ioc A B), sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [shift_block]
    unfold w
    ring
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [← norm_mul, heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_ee, one_mul]
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range L, 20 * H := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul, show ‖w j‖ = 1 from norm_ee _, one_mul]
        exact shift_cost hH hAB hβ' hf j (mem_range.mp hj)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end PCFourier

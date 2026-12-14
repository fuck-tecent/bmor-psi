import Mathlib
import Conjectures.Erdos.P886

/-
Erdős 887. Divisors in a short interval above the square root.

The uniform short-interval divisor bound `ShortDivisors.short_interval` of
Conjectures.Erdos.P886 (Peilin Liu, Divisors in intervals of small relative length,
December 2026, with the OpenAI joint radical theorem; Apache License, Version 2.0)
applied with relative width n^(-1/5): for large n one has C n^(1/4) at most
n^(1/2) n^(-1/5), so the bound is uniform in C (LF line endings).
-/

theorem Conjectures.Erdos.P887 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∃ K : ℕ, ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop,
  (n.divisors.filter (fun d => Real.sqrt n < d ∧ (d : ℝ) < Real.sqrt n + C * (n : ℝ) ^ (1 / 4 : ℝ))).card ≤ K
)) := by
  obtain ⟨K, hK⟩ := ShortDivisors.short_interval (1 / 5) (by norm_num)
  refine ⟨K, fun C _ => ?_⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, C ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
    ((Filter.Tendsto.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20))
      tendsto_natCast_atTop_atTop)).eventually (Filter.eventually_ge_atTop C)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn h1
  have hx : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have key : C * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt n * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have e : Real.sqrt n * (n : ℝ) ^ (-(1 / 5 : ℝ))
        = (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  classical
  let S : Finset ℕ := n.divisors.filter (fun d : ℕ =>
    Real.sqrt n < d ∧ (d : ℝ) < Real.sqrt n + C * (n : ℝ) ^ (1 / 4 : ℝ))
  have hS : S.card ≤ K := by
    apply hK n (by omega) (Real.sqrt n) (Real.sqrt_pos.mpr hx)
    intro d hd
    obtain ⟨hdiv, hlo, hhi⟩ := Finset.mem_filter.mp hd
    refine ⟨(Nat.mem_divisors.mp hdiv).1, hlo.le, ?_⟩
    rw [mul_add, mul_one]
    linarith
  refine le_trans (Finset.card_le_card (t := S.image (fun d : ℕ => (d : ℝ))) ?_)
    (Finset.card_image_le.trans hS)
  intro x hx'
  obtain ⟨hmem, hlo, hhi⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hx'
  simp at hmem
  obtain ⟨a, ha, hax⟩ := hmem
  subst hax
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨by simpa using ha, hlo, hhi⟩, rfl⟩

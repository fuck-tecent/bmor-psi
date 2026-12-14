import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTileErr
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriEdge
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriRectBound

/- TriLow -/
section

/-!
The discrepancy for the smaller modulus. All prime slots can be separated
on each multiplicative cell. Their combined character bound saves more
than the cost of summing over all active cells.
-/
namespace Tri
open Finset Filter

private theorem pay_boxes {x D Q U : ℕ} (hs : Scale x D Q U) :
    (L x)^730 * (Real.sqrt (x:ℝ) * (L x)^65) ≤ (x:ℝ) / (Q * (L x)^60) := by
  have hx := hs.x_pos
  have hq := hs.q_pos
  have hl : 0 < L x := by unfold L; positivity
  have h1 : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x from le_trans (by decide) hs.hx)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (Q:ℝ) * Real.sqrt (x:ℝ) * (L x)^855 := by ring
    _ ≤ (x:ℝ)^(0.39832:ℝ) * Real.sqrt (x:ℝ) * (L x)^855 := by
      gcongr
      exact hs.q_upper
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, l_pow, ← Real.rpow_add hx, ← Real.rpow_add hx]
      exact Real.rpow_le_self_of_one_le h1 (by norm_num)

theorem low_of_count
    (hcount : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y i j : ℕ} {a b : Fin i → ℕ} {c d : Fin j → ℕ},
      Scale x D Q U → Window x y → i+j ≤ 7 → ((cells x y U a b c d).card:ℝ) ≤ (L x)^730) :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U y i j : ℕ} {a b : Fin i → ℕ} {c d : Fin j → ℕ},
    Scale x D Q U → Window x y → i+j ≤ 7 → SmallCoeffs x (coeff x i a b) →
    SmallCoeffs x (coeff x j c d) → LowAt x Q U y (coeff x i a b) (coeff x j c d) := by
  classical
  filter_upwards [l_big 2, hcount, edge_bound, tile_error, rect_bound] with x hl hc he ht hr
  intro D Q U y i j a b c d hs hy hij hn hm q hq
  have hl0 : 0 < L x := by linarith
  have hl1 : 1 ≤ L x := by linarith
  have hq0 := hs.q_pos
  have hmain : ‖allRect x y U q a b c d‖ ≤ (x:ℝ) / (Q * (L x)^60) := by
    unfold allRect
    calc
      _ ≤ ∑ _z ∈ cells x y U a b c d, Real.sqrt (x:ℝ) * (L x)^65 := by
        apply norm_sum_le_of_le
        intro z hz
        exact hr hs hy hq hij (mem_filter.mp hz).2
      _ = ((cells x y U a b c d).card:ℝ) * (Real.sqrt (x:ℝ) * (L x)^65) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hc hs hy hij) (by positivity)).trans (pay_boxes hs)
  have hdiff := (ht (q:=q) hs hy hij hn hm).trans
    (mul_le_mul_of_nonneg_left (he hs hy hq) (sq_nonneg _))
  have aux (s t : ℂ) : ‖s‖ ≤ ‖s-t‖ + ‖t‖ := by simpa using (norm_add_le (s-t) t)
  refine (aux _ _).trans ((add_le_add hdiff hmain).trans ?_)
  calc
    _ = ((L x)^2 + 1) * ((x:ℝ) / (Q * (L x)^60)) := by ring
    _ ≤ (L x)^20 * ((x:ℝ) / (Q * (L x)^60)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (L x)^2 * L x := by nlinarith only [one_le_pow₀ hl1 (n:=2), mul_le_mul_of_nonneg_left hl (sq_nonneg (L x))]
        _ = (L x)^3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hl1 (by decide)
    _ = (x:ℝ) / (Q * (L x)^40) := by field_simp

end Tri

end

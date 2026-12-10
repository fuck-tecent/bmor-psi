import Mathlib

open scoped BigOperators

namespace Af9deScale

theorem upper_from_half
    (half : ∀ (q a y : ℕ), 3 ≤ q → q ≤ 105 → 30 < q → a < q → a.Coprime q →
      8000000000 ≤ y →
      (∑ n ∈ (Finset.range (y / 2 + 1)).filter (fun n => Nat.mod n q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt n) - (y : ℝ) / (2 * (q.totient : ℝ)) ≤
        (y : ℝ) / (1680 * Real.log (y : ℝ))) :
    ∀ (q a x : ℕ), 31 ≤ q → q ≤ 105 → a < q → a.Coprime q → 8000000000 ≤ x →
      (∑ n ∈ (Finset.range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt n) - (x : ℝ) / (q.totient : ℝ) ≤
        (x : ℝ) / (840 * Real.log (x : ℝ)) := by
  intro q a x hq hq105 ha hc hx
  have hs := half q a (2 * x) (by omega) hq105 (by omega) ha hc (by omega)
  rw [show 2 * x / 2 = x by omega] at hs
  push_cast at hs
  have hphi : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlogle : Real.log (x : ℝ) ≤ Real.log (2 * (x : ℝ)) :=
    Real.log_le_log hx0 (by linarith)
  have hlog2 : 0 < Real.log (2 * (x : ℝ)) := hlog.trans_le hlogle
  have hmain : (2 * (x : ℝ)) / (2 * (q.totient : ℝ)) = (x : ℝ) / (q.totient : ℝ) := by
    field_simp
  rw [hmain] at hs
  calc
    _ ≤ (2 * (x : ℝ)) / (1680 * Real.log (2 * (x : ℝ))) := hs
    _ = (x : ℝ) / (840 * Real.log (2 * (x : ℝ))) := by ring
    _ ≤ (x : ℝ) / (840 * Real.log (x : ℝ)) :=
      div_le_div_of_nonneg_left hx0.le (by positivity)
        (mul_le_mul_of_nonneg_left hlogle (by norm_num))

end Af9deScale

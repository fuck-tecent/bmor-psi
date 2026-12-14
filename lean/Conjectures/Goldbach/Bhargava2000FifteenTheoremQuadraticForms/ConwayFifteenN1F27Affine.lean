import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1F27Small
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1F27
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1LastCore

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem natRem (n k : ℕ) : Nat.mod n k = HMod.hMod n k := rfl


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem represents_F2_7_large_odd (n : ℕ) (hn : 6016 < n)
    (hodd : Nat.mod n 2 = 1) :
    ∃ x y z w : ℤ, q27a x y z w = (n : ℤ) := by
  let t := shift27 n
  let u := n - 94 * t ^ 2
  have hcost : 94 * t ^ 2 ≤ 6016 := by
    dsimp [t]
    exact shift27_cost n
  have hu : 0 < u := by dsimp [u]; omega
  have huodd : Nat.mod u 2 = 1 := by dsimp [u]; simp only [natRem] at *; omega
  obtain ⟨a, b, c, habc⟩ := Ternary.repr112_odd u huodd
  have hun : u + 94 * t ^ 2 = n := by dsimp [u]; omega
  have hunZ : (u : ℤ) + 94 * (t : ℤ) ^ 2 = (n : ℤ) := by
    exact_mod_cast hun
  apply from112_shift27 (N := (n : ℤ)) a b c (t : ℤ)
  · calc
      a ^ 2 + b ^ 2 + 2 * c ^ 2 + 94 * (t : ℤ) ^ 2 =
          (u : ℤ) + 94 * (t : ℤ) ^ 2 := by rw [habc]
      _ = (n : ℤ) := hunZ
  · simpa [t] using shift27_valid n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem represents_F2_7 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, q27a x y z w = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases h9 : 9 ∣ n
      · obtain ⟨m, rfl⟩ := h9
        obtain ⟨x, y, z, w, hxyzw⟩ := ih m (by omega) (by omega)
        refine ⟨3 * x, 3 * y, 3 * z, 3 * w, ?_⟩
        push_cast at hxyzw ⊢
        dsimp [q27a] at hxyzw ⊢
        linear_combination 9 * hxyzw
      · by_cases h2 : 2 ∣ n
        · obtain ⟨m, rfl⟩ := h2
          obtain ⟨x, y, z, w, hxyzw⟩ := ih m (by omega) (by omega)
          refine ⟨-2 * y - z, -x + w, -2 * w, -z, ?_⟩
          push_cast at hxyzw ⊢
          dsimp [q27a] at hxyzw ⊢
          linear_combination 2 * hxyzw
        · have hodd : Nat.mod n 2 = 1 := by simp only [natRem]; omega
          by_cases h3 : 3 ∣ n
          · by_cases hs : n ≤ 6016
            · have hr : Nat.mod n 18 = 3 ∨ Nat.mod n 18 = 15 := by simp only [natRem]; omega
              rcases hr with hr | hr
              · let j := n / 18
                have hj : j ≤ 334 := by dsimp [j]; simp only [natRem] at * <;> omega
                have hnform : 18 * j + 3 = n := by dsimp [j]; simp only [natRem] at * <;> omega
                obtain ⟨x, y, z, w, hxyzw⟩ :=
                  represents_F2_7_small_mod18_three j hj
                refine ⟨x, y, z, w, ?_⟩
                simpa [q27a, hnform] using hxyzw
              · let j := n / 18
                have hj : j ≤ 333 := by dsimp [j]; simp only [natRem] at * <;> omega
                have hnform : 18 * j + 15 = n := by dsimp [j]; simp only [natRem] at * <;> omega
                obtain ⟨x, y, z, w, hxyzw⟩ :=
                  represents_F2_7_small_mod18_fifteen j hj
                refine ⟨x, y, z, w, ?_⟩
                simpa [q27a, hnform] using hxyzw
            · exact represents_F2_7_large_odd n (by omega) hodd
          · simpa [q27a] using
              represents_F2_7_of_not_dvd_three_poly n hn h3

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

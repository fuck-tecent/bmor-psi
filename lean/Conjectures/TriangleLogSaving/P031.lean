import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset

theorem Conjectures.TriangleLogSaving.P031 :
∀ (Λ Δ : ℕ → ℝ) (C0 : ℝ) (N : ℕ),
  0 ≤ C0 → 1 ≤ N →
  let z : ℕ → ℝ := fun n => Λ n - 1
  let E : ℕ → ℝ := fun m => ∑ b ∈ Finset.Icc 1 m, z b
  (∀ m : ℕ, 1 ≤ m → m ≤ N → |E m| ≤ C0 * Real.sqrt (m : ℝ) * (Real.log (2 * (m : ℝ))) ^ 2) →
  let S : ℝ := ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
  let SP : ℝ := ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), (z a + Δ a) * (z b + Δ b)
  let A : ℝ := ∑ a ∈ Finset.Icc 1 N, |Δ a|
  |SP - S| ≤ 2 * C0 * A * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 + A ^ 2 := by
  intro Λ Δ C0 N hc hn z E he S SP A
  let B := C0 * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2
  have eb (m : ℕ) (hm : m ≤ N) : |E m| ≤ B := by
    by_cases h : m = 0
    · subst m
      have hb : 0 ≤ B := by unfold B; positivity
      simpa [E] using hb
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
    have h1 : (1 : ℝ) ≤ 2 * m := hm1.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    refine (he m (by omega) hm).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmN) hc)
      (pow_le_pow_left₀ (Real.log_nonneg h1)
        (Real.log_le_log (by positivity) (by gcongr)) 2) (sq_nonneg _) (by positivity)
  let T := fun (f g : ℕ → ℝ) =>
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N - a), f a * g b
  have bound (g : ℕ → ℝ) (D : ℝ)
      (hg : ∀ m ≤ N, |∑ b ∈ Icc 1 m, g b| ≤ D) : |T Δ g| ≤ A * D := by
    unfold T A
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [← mul_sum, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _ (Nat.sub_le _ _)) (abs_nonneg _)
  have dd : |T Δ Δ| ≤ A * A := by
    apply bound
    intro m hm
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hm)
      (fun i _ _ => abs_nonneg _)
  have dz : |T Δ z| ≤ A * B := bound z B eb
  have flip : T z Δ = T Δ z := by
    unfold T
    rw [sum_comm' (s' := fun b => Icc 1 (N - b)) (t' := Icc 1 N)
      (by intros; simp only [mem_Icc]; omega)]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_comm _ _
  have split : SP - S = T Δ z + T z Δ + T Δ Δ := by
    unfold SP S T
    simp only [add_mul, mul_add, sum_add_distrib]
    ring
  rw [split, flip]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add dz dz)) dd).trans ?_)
  unfold B
  exact le_of_eq (by ring)


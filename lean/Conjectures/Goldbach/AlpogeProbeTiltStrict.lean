import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltStrict : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let Z : ℝ → ℝ := fun t => ∑ x ∈ S, c x*t^x
    (∀ t : ℝ, 1 < t → (∃ x ∈ S, 2*x ≠ N ∧ 0 < c x) → t^N * (Z 1)^2 < (Z t)^2)) := by
  classical
  dsimp only
  intro N w hw t ht ⟨x₀, hx₀, hne₀, hc₀⟩
  let S := Finset.range (N + 1)
  let c : ℕ → ℝ := fun x => w x * w (N - x)
  have hc_nonneg : ∀ x, 0 ≤ c x := fun x => mul_nonneg (hw x) (hw (N - x))
  have ht0 : (0 : ℝ) < t := by linarith
  have hc_sym : ∀ x ≤ N, c (N - x) = c x := by
    intro x hx
    dsimp only [c]
    rw [Nat.sub_sub_self hx, mul_comm]
  have hZ_refl : ∑ x ∈ S, c x * t ^ x = ∑ x ∈ S, c x * t ^ (N - x) := by
    conv_lhs => rw [← Finset.sum_range_reflect (fun x => c x * t ^ x) (N + 1)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hsub : N + 1 - 1 - x = N - x := by omega
    rw [hsub, hc_sym x hle]
  have hdiff : 2 * ((∑ x ∈ S, c x * t ^ x) ^ 2 - t ^ N * (∑ x ∈ S, c x * (1 : ℝ) ^ x) ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * t ^ N * ((t ^ x - t ^ y) ^ 2 / (t ^ x * t ^ y)) := by
    have hterm : ∀ x ∈ S, ∀ y ∈ S,
        c x * c y * t ^ N * ((t ^ x - t ^ y) ^ 2 / (t ^ x * t ^ y)) =
        c x * t ^ x * (c y * t ^ (N - y)) + c y * t ^ y * (c x * t ^ (N - x)) -
        2 * (t ^ N * (c x * c y)) := by
      intro x hx y hy
      have hxle : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hyle : y ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      have htx : t ^ x ≠ 0 := pow_ne_zero x ht0.ne'
      have hty : t ^ y ≠ 0 := pow_ne_zero y ht0.ne'
      have hpowx : t ^ x * t ^ (N - x) = t ^ N := by rw [← pow_add, Nat.add_sub_of_le hxle]
      have hpowy : t ^ y * t ^ (N - y) = t ^ N := by rw [← pow_add, Nat.add_sub_of_le hyle]
      have h1 : t ^ (N - y) * t ^ y = t ^ N := by rw [mul_comm]; exact hpowy
      have h2 : t ^ (N - x) * t ^ x = t ^ N := by rw [mul_comm]; exact hpowx
      field_simp [htx, hty]
      linear_combination -(c x * c y * (t ^ x) ^ 2) * h1 - (c x * c y * (t ^ y) ^ 2) * h2
    have hsum : ∑ x ∈ S, ∑ y ∈ S, c x * c y * t ^ N * ((t ^ x - t ^ y) ^ 2 / (t ^ x * t ^ y)) =
        ∑ x ∈ S, ∑ y ∈ S, (c x * t ^ x * (c y * t ^ (N - y)) + c y * t ^ y * (c x * t ^ (N - x)) -
          2 * (t ^ N * (c x * c y))) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
    rw [hsum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ x ∈ S, ∑ y ∈ S, c x * t ^ x * (c y * t ^ (N - y)) = (∑ x ∈ S, c x * t ^ x) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hZ_refl, sq]
    have hB : ∑ x ∈ S, ∑ y ∈ S, c y * t ^ y * (c x * t ^ (N - x)) = (∑ x ∈ S, c x * t ^ x) ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hZ_refl, sq]
    have hC : ∑ x ∈ S, ∑ y ∈ S, 2 * (t ^ N * (c x * c y)) =
        2 * (t ^ N * (∑ x ∈ S, c x * (1 : ℝ) ^ x) ^ 2) := by
      simp only [one_pow, mul_one]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hA, hB, hC]
    ring
  have hpos : 0 < ∑ x ∈ S, ∑ y ∈ S, c x * c y * t ^ N * ((t ^ x - t ^ y) ^ 2 / (t ^ x * t ^ y)) := by
    let y₀ := N - x₀
    have hx₀_le : x₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx₀)
    have hy₀ : y₀ ∈ S := Finset.mem_range.mpr (by omega)
    have hcy₀ : 0 < c y₀ := by rw [hc_sym x₀ hx₀_le]; exact hc₀
    have hxy : x₀ ≠ y₀ := by omega
    have htxy : t ^ x₀ ≠ t ^ y₀ := fun h => hxy ((pow_right_strictMono₀ ht).injective h)
    have hterm_pos : 0 < c x₀ * c y₀ * t ^ N * ((t ^ x₀ - t ^ y₀) ^ 2 / (t ^ x₀ * t ^ y₀)) := by
      have hsq : 0 < (t ^ x₀ - t ^ y₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htxy)
      have hden : 0 < t ^ x₀ * t ^ y₀ := mul_pos (pow_pos ht0 _) (pow_pos ht0 _)
      positivity
    have hnonneg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ c x * c y * t ^ N * ((t ^ x - t ^ y) ^ 2 / (t ^ x * t ^ y)) := by
      intro x _ y _
      have := hc_nonneg x
      have := hc_nonneg y
      have := pow_pos ht0 N
      have := pow_pos ht0 x
      have := pow_pos ht0 y
      positivity
    have hinner : c x₀ * c y₀ * t ^ N * ((t ^ x₀ - t ^ y₀) ^ 2 / (t ^ x₀ * t ^ y₀)) ≤
        ∑ y ∈ S, c x₀ * c y * t ^ N * ((t ^ x₀ - t ^ y) ^ 2 / (t ^ x₀ * t ^ y)) :=
      Finset.single_le_sum (fun y hy => hnonneg x₀ hx₀ y hy) hy₀
    have houter : (∑ y ∈ S, c x₀ * c y * t ^ N * ((t ^ x₀ - t ^ y) ^ 2 / (t ^ x₀ * t ^ y))) ≤
        ∑ x ∈ S, ∑ y ∈ S, c x * c y * t ^ N * ((t ^ x - t ^ y) ^ 2 / (t ^ x * t ^ y)) :=
      Finset.single_le_sum (fun x hx => Finset.sum_nonneg fun y hy => hnonneg x hx y hy) hx₀
    linarith
  linarith

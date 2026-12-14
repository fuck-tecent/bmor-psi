import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitGapEnergy : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    ((S.card.choose 2 : ℝ) ≤ M 0*M 2 - M 1^2)) := by
  classical
  intro N S u M
  have hdisp : 2 * (M 0 * M 2 - M 1 ^ 2) = ∑ a ∈ S, ∑ b ∈ S, ((a : ℝ) - b) ^ 2 * ((N : ℝ) - a - b) ^ 2 := by
    have hsq : ∀ a b : ℕ, ((a : ℝ) - b) ^ 2 * ((N : ℝ) - a - b) ^ 2 = (u a - u b) ^ 2 := by
      intro a b; dsimp only [u]; ring
    simp_rw [hsq]
    have hexp : ∀ a b : ℕ, (u a - u b) ^ 2 = (u a) ^ 2 + (u b) ^ 2 - 2 * (u a * u b) := fun a b => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a ∈ S, ∑ _b ∈ S, (u a) ^ 2) = M 0 * M 2 := by
      dsimp only [M]
      simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have h2 : (∑ _a ∈ S, ∑ b ∈ S, (u b) ^ 2) = M 0 * M 2 := by
      dsimp only [M]
      simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h3 : (∑ a ∈ S, ∑ b ∈ S, 2 * (u a * u b)) = 2 * M 1 ^ 2 := by
      calc (∑ a ∈ S, ∑ b ∈ S, 2 * (u a * u b))
          = 2 * ∑ a ∈ S, ∑ b ∈ S, u a * u b := by simp_rw [← Finset.mul_sum]
        _ = 2 * ∑ a ∈ S, u a * ∑ b ∈ S, u b := by simp_rw [← Finset.mul_sum]
        _ = 2 * ((∑ a ∈ S, u a) * (∑ b ∈ S, u b)) := by rw [← Finset.sum_mul]
        _ = 2 * M 1 ^ 2 := by dsimp only [M]; simp only [pow_one, sq]
    rw [h1, h2, h3]; ring
  have hterm : ∀ a ∈ S, ∀ b ∈ S, (if a = b then (0 : ℝ) else 1) ≤ ((a : ℝ) - b) ^ 2 * ((N : ℝ) - a - b) ^ 2 := by
    intro a ha b hb
    split_ifs with hab
    · positivity
    · have haN : 2 * a ≤ N := (Finset.mem_filter.mp ha).2.1
      have hbN : 2 * b ≤ N := (Finset.mem_filter.mp hb).2.1
      have hge1 : 1 ≤ |((a : ℝ) - b)| := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hge2 : 1 ≤ (N : ℝ) - a - b := by
        have h1 : a + b + 1 ≤ N := by omega
        have h1' : (a : ℝ) + b + 1 ≤ N := by exact_mod_cast h1
        linarith
      have hsq1 : (1 : ℝ) ≤ ((a : ℝ) - b) ^ 2 := by nlinarith [sq_abs ((a : ℝ) - b)]
      have hsq2 : (1 : ℝ) ≤ ((N : ℝ) - a - b) ^ 2 := by nlinarith
      nlinarith
  have hsum_ge : (∑ a ∈ S, ∑ b ∈ S, (if a = b then (0 : ℝ) else 1)) ≤
      ∑ a ∈ S, ∑ b ∈ S, ((a : ℝ) - b) ^ 2 * ((N : ℝ) - a - b) ^ 2 :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  have hcount : (∑ a ∈ S, ∑ b ∈ S, (if a = b then (0 : ℝ) else 1)) = 2 * (S.card.choose 2 : ℝ) := by
    have hinner : ∀ a ∈ S, (∑ b ∈ S, (if a = b then (0 : ℝ) else 1)) = (S.card : ℝ) - 1 := by
      intro a ha
      have h2 : (∑ b ∈ S, (if a = b then (1 : ℝ) else 0)) = 1 := by simp [ha]
      have h1 : (∑ b ∈ S, (if a = b then (0 : ℝ) else 1)) + (∑ b ∈ S, (if a = b then (1 : ℝ) else 0)) =
          ∑ _b ∈ S, (1 : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [h2] at h1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      linarith
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hch : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd
    by_cases h0 : S.card = 0
    · simp [h0]
    · have h1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
      have hch' : ((2 * S.card.choose 2 : ℕ) : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hch
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] at hch'
      linarith
  linarith

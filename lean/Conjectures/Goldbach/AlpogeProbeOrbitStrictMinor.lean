import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitStrictMinor : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    ((0 < M 0*M 2 - M 1^2) ↔ 2 ≤ S.card)) := by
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
  constructor
  · intro hpos
    by_contra hlt
    push Not at hlt
    have hcard1 : S.card ≤ 1 := by omega
    have hsub : ∀ a ∈ S, ∀ b ∈ S, a = b := fun a ha b hb =>
      Finset.card_le_one.mp hcard1 a ha b hb
    have hzero : (∑ a ∈ S, ∑ b ∈ S, ((a : ℝ) - b) ^ 2 * ((N : ℝ) - a - b) ^ 2) = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by rw [hsub a ha b hb]; ring
    linarith
  · intro hcard
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have haN : 2 * a ≤ N := (Finset.mem_filter.mp ha).2.1
    have hbN : 2 * b ≤ N := (Finset.mem_filter.mp hb).2.1
    have h1 : ((a : ℝ) - b) ≠ 0 := by
      intro h; exact hab (Nat.cast_injective (sub_eq_zero.mp h))
    have h2 : ((N : ℝ) - a - b) ≠ 0 := by
      have : a + b < N := by omega
      have h' : (a : ℝ) + b < N := by exact_mod_cast this
      linarith
    have hpos_ab : 0 < ((a : ℝ) - b) ^ 2 * ((N : ℝ) - a - b) ^ 2 := by positivity
    have hle1 : ((a : ℝ) - b) ^ 2 * ((N : ℝ) - a - b) ^ 2 ≤
        ∑ b' ∈ S, ((a : ℝ) - b') ^ 2 * ((N : ℝ) - a - b') ^ 2 :=
      Finset.single_le_sum (f := fun b' : ℕ => ((a : ℝ) - (b' : ℝ)) ^ 2 * ((N : ℝ) - (a : ℝ) - (b' : ℝ)) ^ 2)
        (fun _ _ => by positivity) hb
    have hle2 : (∑ b' ∈ S, ((a : ℝ) - b') ^ 2 * ((N : ℝ) - a - b') ^ 2) ≤
        ∑ a' ∈ S, ∑ b' ∈ S, ((a' : ℝ) - b') ^ 2 * ((N : ℝ) - a' - b') ^ 2 :=
      Finset.single_le_sum (f := fun a' : ℕ => ∑ b' ∈ S, ((a' : ℝ) - (b' : ℝ)) ^ 2 * ((N : ℝ) - (a' : ℝ) - (b' : ℝ)) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ha
    linarith

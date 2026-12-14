import Mathlib
import Conjectures.Goldbach.ContinuousParseval

/-
Fourth moment of the lacunary sum G(alpha) = sum over 1 <= v <= L of e(2^v alpha).
The square of G is a trigonometric polynomial whose k-th coefficient r(k) counts the
pairs (a, b) with 2^a + 2^b = k, so by the verified finite Parseval identity
(Conjectures.Goldbach.ContinuousParseval, by Clrs17) the integral equals the sum of
r(k)^2, which is the sum over pairs (a, b) of the number of pairs with the same value.
Two powers of two determine their sum up to order, so that number is 1 on the diagonal
and 2 off it, giving 2 L^2 - L.
-/

namespace LacunaryL4

theorem two_pow_pair_ordered {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d)
    (hab : a ≤ b) (hcd : c ≤ d) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
      have h2 : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hlt
      have h3 : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      have h4 : 0 < 2 ^ c := Nat.pos_of_ne_zero (by positivity)
      omega
    · have h1 : 2 ^ c ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hcd
      have h2 : 2 ^ (d + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hgt
      have h3 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have h4 : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
      omega
  subst hbd
  have hac : 2 ^ a = 2 ^ c := by omega
  exact ⟨Nat.pow_right_injective (le_refl 2) hac, rfl⟩

theorem two_pow_pair {a b c d : ℕ} (h : 2 ^ c + 2 ^ d = 2 ^ a + 2 ^ b) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · obtain ⟨h1, h2⟩ := two_pow_pair_ordered h hcd hab
    exact Or.inl ⟨h1, h2⟩
  · have h' : 2 ^ d + 2 ^ c = 2 ^ a + 2 ^ b := by omega
    obtain ⟨h1, h2⟩ := two_pow_pair_ordered h' hcd hab
    exact Or.inr ⟨h2, h1⟩
  · have h' : 2 ^ c + 2 ^ d = 2 ^ b + 2 ^ a := by omega
    obtain ⟨h1, h2⟩ := two_pow_pair_ordered h' hcd hab
    exact Or.inr ⟨h1, h2⟩
  · have h' : 2 ^ d + 2 ^ c = 2 ^ b + 2 ^ a := by omega
    obtain ⟨h1, h2⟩ := two_pow_pair_ordered h' hcd hab
    exact Or.inl ⟨h2, h1⟩

/-- number of pairs in the box with the given sum of powers -/
noncomputable def r (L k : ℕ) : ℕ :=
  ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun p : ℕ × ℕ => 2 ^ p.1 + 2 ^ p.2 = k)).card

theorem r_value (L : ℕ) (p : ℕ × ℕ) (hp : p ∈ Finset.Icc 1 L ×ˢ Finset.Icc 1 L) :
    (r L (2 ^ p.1 + 2 ^ p.2) : ℝ) = if p.1 = p.2 then 1 else 2 := by
  obtain ⟨a, b⟩ := p
  rw [Finset.mem_product] at hp
  simp only at hp ⊢
  unfold r
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have hset : (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
        (fun p : ℕ × ℕ => 2 ^ p.1 + 2 ^ p.2 = 2 ^ a + 2 ^ a) = {(a, a)} := by
      ext q
      obtain ⟨c, d⟩ := q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩
        rcases two_pow_pair h with h1 | h1
        · exact h1
        · exact h1
      · rintro ⟨rfl, rfl⟩
        exact ⟨hp, rfl⟩
    rw [hset, Finset.card_singleton]
    norm_num
  · rw [if_neg hab]
    have hset : (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
        (fun p : ℕ × ℕ => 2 ^ p.1 + 2 ^ p.2 = 2 ^ a + 2 ^ b) = {(a, b), (b, a)} := by
      ext q
      obtain ⟨c, d⟩ := q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩
        exact two_pow_pair h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hp, rfl⟩
        · exact ⟨⟨hp.2, hp.1⟩, by ring⟩
    have hne : ((a, b) : ℕ × ℕ) ≠ (b, a) := by
      intro h
      exact hab (Prod.mk.injEq _ _ _ _ ▸ h).1
    rw [hset, Finset.card_pair hne]
    norm_num

theorem sum_r_sq (L : ℕ) :
    ∑ k ∈ Finset.range (2 ^ (L + 1) + 1), ((r L k : ℝ)) ^ 2 = 2 * (L : ℝ) ^ 2 - (L : ℝ) := by
  have hmaps : ∀ p ∈ Finset.Icc 1 L ×ˢ Finset.Icc 1 L,
      2 ^ p.1 + 2 ^ p.2 ∈ Finset.range (2 ^ (L + 1) + 1) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_range]
    have h1 : 2 ^ p.1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hp.1.2
    have h2 : 2 ^ p.2 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hp.2.2
    have h3 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun p : ℕ × ℕ => (r L (2 ^ p.1 + 2 ^ p.2) : ℝ))
  have hstep : ∑ k ∈ Finset.range (2 ^ (L + 1) + 1), ((r L k : ℝ)) ^ 2 =
      ∑ p ∈ Finset.Icc 1 L ×ˢ Finset.Icc 1 L, (r L (2 ^ p.1 + 2 ^ p.2) : ℝ) := by
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro k _
    have hinner : ∑ p ∈ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
        (fun p : ℕ × ℕ => 2 ^ p.1 + 2 ^ p.2 = k), (r L (2 ^ p.1 + 2 ^ p.2) : ℝ) =
        ∑ p ∈ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
        (fun p : ℕ × ℕ => 2 ^ p.1 + 2 ^ p.2 = k), (r L k : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hinner, Finset.sum_const, nsmul_eq_mul, sq]
    rfl
  rw [hstep, Finset.sum_congr rfl (r_value L)]
  have hsplit : ∀ p : ℕ × ℕ, (if p.1 = p.2 then (1 : ℝ) else 2) =
      2 - (if p.1 = p.2 then (1 : ℝ) else 0) := by
    intro p
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_product, Nat.card_Icc, Finset.sum_product]
  have hdiag : ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
      (if (a, b).1 = (a, b).2 then (1 : ℝ) else 0) = (L : ℝ) := by
    have h1 : ∀ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
        (if (a, b).1 = (a, b).2 then (1 : ℝ) else 0) = 1 := by
      intro a ha
      simp only
      rw [Finset.sum_ite_eq, if_pos ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
    simp
  rw [hdiag]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast
  ring

theorem G_sq (L : ℕ) (t : ℝ) :
    (∑ v ∈ Finset.Icc 1 L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (t : ℂ))) ^ 2 =
    ∑ k ∈ Finset.range (2 ^ (L + 1) + 1), ((r L k : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  have hmaps : ∀ p ∈ Finset.Icc 1 L ×ˢ Finset.Icc 1 L,
      2 ^ p.1 + 2 ^ p.2 ∈ Finset.range (2 ^ (L + 1) + 1) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_range]
    have h1 : 2 ^ p.1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hp.1.2
    have h2 : 2 ^ p.2 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hp.2.2
    have h3 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun p : ℕ × ℕ =>
    Complex.exp (((2 * Real.pi * (((2 ^ p.1 + 2 ^ p.2 : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I))
  have hLHS : (∑ v ∈ Finset.Icc 1 L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (t : ℂ))) ^ 2 =
      ∑ p ∈ Finset.Icc 1 L ×ˢ Finset.Icc 1 L,
        Complex.exp (((2 * Real.pi * (((2 ^ p.1 + 2 ^ p.2 : ℕ) : ℝ) * t) : ℝ) : ℂ) *
          Complex.I) := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hLHS, ← hfib]
  apply Finset.sum_congr rfl
  intro k _
  have hinner : ∑ p ∈ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
      (fun p : ℕ × ℕ => 2 ^ p.1 + 2 ^ p.2 = k),
      Complex.exp (((2 * Real.pi * (((2 ^ p.1 + 2 ^ p.2 : ℕ) : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
      ∑ p ∈ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
      (fun p : ℕ × ℕ => 2 ^ p.1 + 2 ^ p.2 = k),
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [hinner, Finset.sum_const, nsmul_eq_mul]
  unfold r
  push_cast
  rfl

theorem main (L : ℕ) :
    ∫ α in Set.Icc (0 : ℝ) 1,
      ‖∑ v ∈ Finset.Icc 1 L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ))‖ ^ 4 =
      2 * (L : ℝ) ^ 2 - (L : ℝ) := by
  have hP := Conjectures.Goldbach.ContinuousParseval (2 ^ (L + 1)) (fun k => (r L k : ℝ))
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← sum_r_sq L, ← hP]
  apply intervalIntegral.integral_congr
  intro t _
  have h4 : ∀ z : ℂ, ‖z‖ ^ 4 = ‖z ^ 2‖ ^ 2 := by
    intro z
    rw [norm_pow]
    ring
  simp only [h4, G_sq]

end LacunaryL4

theorem Conjectures.Goldbach.Linnik2kLacunaryL4AdditiveEnergyIdentity : (letI := Classical.propDecidable;
∀ (L : ℕ), 1 ≤ L →
  let G : ℝ → ℂ := fun α =>
    ∑ v ∈ Finset.Icc 1 L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ));
  MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
    (fun α : ℝ => ‖G α‖ ^ 4) =
    2 * ((L : ℝ) ^ 2) - (L : ℝ)) := by
  intro L _
  exact LacunaryL4.main L

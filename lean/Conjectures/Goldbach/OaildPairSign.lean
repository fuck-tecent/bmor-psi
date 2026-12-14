import Mathlib

theorem Conjectures.Goldbach.OaildPairSign : (by
  classical
  exact
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let L := fun m => (-1:ℤ) ^ Ω m
    ∀ (s : Finset ℕ) (a b : ℕ → ℕ), (∀ i ∈ s, 0 < a i ∧ 0 < b i) →
    4 * ((s.filter (fun i => Odd (Ω (a i)) ∧ Odd (Ω (b i)))).card : ℤ) =
    (s.card : ℤ) - (∑ i ∈ s, L (a i)) - (∑ i ∈ s, L (b i)) + ∑ i ∈ s, L (a i)*L (b i)) := by
  classical
  intro Ω L s a b _
  have one (t : Finset ℕ) : (t.card : ℤ) = ∑ _i ∈ t, (1 : ℤ) := by simp
  rw [one, Finset.sum_filter, Finset.mul_sum, one, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [L]
  rcases Nat.even_or_odd (Ω (a i)) with ha | ha <;>
    rcases Nat.even_or_odd (Ω (b i)) with hb | hb <;>
    simp [ha.neg_one_pow, hb.neg_one_pow, ha, hb, ← Nat.not_even_iff_odd]

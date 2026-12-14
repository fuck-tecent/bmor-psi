import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltRigidity : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, c x*(2*(x:ℝ)-N)^j
    (M 0 * M 4 = M 2^2 → ∃ r : ℕ, ∀ x ∈ S, 0 < c x → |2*(x:ℤ)-N| = (r:ℤ))) := by
  classical
  dsimp only
  intro N w hw heq
  let S := Finset.range (N + 1)
  let c : ℕ → ℝ := fun x => w x * w (N - x)
  let d : ℕ → ℝ := fun x => (2 * (x : ℝ) - (N : ℝ)) ^ 2
  have hc_nonneg : ∀ x, 0 ≤ c x := fun x => mul_nonneg (hw x) (hw (N - x))
  have hlag : ∑ x ∈ S, ∑ y ∈ S, c x * c y * (d x - d y) ^ 2 = 0 := by
    have hcalc : ∑ x ∈ S, ∑ y ∈ S, c x * c y * (d x - d y) ^ 2 =
        2 * ((∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0) *
          (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4) -
          (∑ x ∈ S, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2) ^ 2) := by
      have hexp : ∀ x y, c x * c y * (d x - d y) ^ 2 =
          (c x * d x ^ 2) * c y + c x * (c y * d y ^ 2) - 2 * ((c x * d x) * (c y * d y)) := by
        intro x y; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      have hd0 : ∀ x, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 0 = c x := fun x => by ring
      have hd2 : ∀ x, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 2 = c x * d x := fun x => rfl
      have hd4 : ∀ x, c x * (2 * (x : ℝ) - (N : ℝ)) ^ 4 = c x * d x ^ 2 := fun x => by
        dsimp only [d]; ring
      simp_rw [hd0, hd2, hd4]
      ring
    rw [hcalc, heq, sub_self, mul_zero]
  have hterm : ∀ x ∈ S, ∀ y ∈ S, c x * c y * (d x - d y) ^ 2 = 0 := by
    intro x hx y hy
    have h1 : ∀ a ∈ S, 0 ≤ ∑ b ∈ S, c a * c b * (d a - d b) ^ 2 := fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hc_nonneg a) (hc_nonneg b)) (sq_nonneg _)
    have hx0 : ∑ b ∈ S, c x * c b * (d x - d b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg h1).mp hlag x hx
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hc_nonneg x) (hc_nonneg b)) (sq_nonneg _)).mp hx0 y hy
  by_cases hex : ∃ x₀ ∈ S, 0 < c x₀
  · rcases hex with ⟨x₀, hx₀, hc₀⟩
    refine ⟨(|2 * (x₀ : ℤ) - (N : ℤ)|).toNat, ?_⟩
    intro x hx hcx
    have h0 := hterm x hx x₀ hx₀
    have hpos : 0 < c x * c x₀ := mul_pos hcx hc₀
    have hsq0 : (d x - d x₀) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
    have hdeq : d x = d x₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have habsR : |2 * (x : ℝ) - (N : ℝ)| = |2 * (x₀ : ℝ) - (N : ℝ)| := by
      have : |2 * (x : ℝ) - (N : ℝ)| ^ 2 = |2 * (x₀ : ℝ) - (N : ℝ)| ^ 2 := by
        simpa only [sq_abs] using hdeq
      nlinarith [abs_nonneg (2 * (x : ℝ) - (N : ℝ)), abs_nonneg (2 * (x₀ : ℝ) - (N : ℝ))]
    have habsZ : |2 * (x : ℤ) - (N : ℤ)| = |2 * (x₀ : ℤ) - (N : ℤ)| := by
      exact_mod_cast habsR
    rw [habsZ, Int.toNat_of_nonneg (abs_nonneg _)]
  · refine ⟨0, ?_⟩
    intro x hx hcx
    exact absurd ⟨x, hx, hcx⟩ hex

import Mathlib

theorem Conjectures.EhMomentFrontier.EhShellMaxMoment : (by
  classical
  exact ∀ {ι κ : Type*} (qs : Finset ι) (classes : ι → Finset κ)
  (hclasses : ∀ q, (classes q).Nonempty) (d : ι → κ → ℝ) (p : ℝ), 1 ≤ p →
  (∑ q ∈ qs, (classes q).sup' (hclasses q) (fun a => |d q a|))^p ≤
    (qs.card:ℝ)^(p-1) * ∑ q ∈ qs, ∑ a ∈ classes q, |d q a|^p) := by
  classical
  intro ι κ qs classes hclasses d p hp
  let g : ι → ℝ := fun q => (classes q).sup' (hclasses q) (fun a => |d q a|)
  have hg_nn : ∀ q ∈ qs, 0 ≤ g q := by
    intro q hq
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' (hclasses q) (fun a => |d q a|)
    dsimp only [g]
    rw [hsup]
    exact abs_nonneg (d q a)
  have hperp : ∀ q ∈ qs, (g q) ^ p ≤ ∑ a ∈ classes q, |d q a| ^ p := by
    intro q hq
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' (hclasses q) (fun a => |d q a|)
    dsimp only [g]
    rw [hsup]
    exact Finset.single_le_sum (fun b hb => Real.rpow_nonneg (abs_nonneg _) p) ha
  have hmoment : (∑ q ∈ qs, g q) ^ p ≤
      (qs.card : ℝ) ^ (p - 1) * ∑ q ∈ qs, (g q) ^ p :=
    Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := qs) (f := g) hp hg_nn
  have hsum : (∑ q ∈ qs, (g q) ^ p) ≤
      ∑ q ∈ qs, ∑ a ∈ classes q, |d q a| ^ p :=
    Finset.sum_le_sum (fun q hq => hperp q hq)
  have hcoef : 0 ≤ (qs.card : ℝ) ^ (p - 1) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) (p - 1)
  exact hmoment.trans (mul_le_mul_of_nonneg_left hsum hcoef)

import Mathlib

theorem Conjectures.Erdos.SmoothTriplesBinaryRowOffDiagonalEnergy : (by
  classical
  exact ∀ (I : Finset ℕ) (f g : ℕ → ℝ) (s : ℝ), I.Nonempty →
    (∀ i ∈ I, (f i = 0 ∨ f i = 1) ∧ (g i = 0 ∨ g i = 1)) →
    let H := (I.card : ℝ)
    let a := (∑ i ∈ I, (f i - s)) / H
    let b := (∑ i ∈ I, (g i - s)) / H
    let c := (∑ i ∈ I, (f i - s) * (g i - s)) / H
    let U := fun x : ℝ => if x = 0 then s else if x = 2 then 1 - s else 0
    let K := fun i j : ℕ => f i * f j * U (g i + g j)
    ((∑ i ∈ I, ∑ j ∈ I.erase i, K i j) + ∑ i ∈ I, K i i) / H ^ 2 =
      s * (1 - s) * (s + a) ^ 2 + (c + s * b) ^ 2) := by
  classical
  intro I f g s hI hfg H a b c U K
  have hH : H ≠ 0 := by
    dsimp only [H]
    exact_mod_cast (Finset.card_pos.mpr hI).ne'
  let t := fun i => f i * (g i - s)
  have hK (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      K i j = s * (1 - s) * f i * f j + t i * t j := by
    rcases (hfg i hi).2 with hi'|hi' <;> rcases (hfg j hj).2 with hj'|hj' <;>
      norm_num [K, U, t, hi', hj'] <;> ring
  have hsum : ((∑ i ∈ I, ∑ j ∈ I.erase i, K i j) + ∑ i ∈ I, K i i) =
      s * (1 - s) * (∑ i ∈ I, f i)^2 + (∑ i ∈ I, t i)^2 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, (s * (1 - s) * f i * f j + t i * t j) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_erase_add _ _ hi]
        exact Finset.sum_congr rfl (hK i hi)
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
  have ha : s + a = (∑ i ∈ I, f i) / H := by
    dsimp only [a]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change s + ((∑ i ∈ I, f i) - H * s) / H = _
    field_simp
    ring
  have hc : c + s * b = (∑ i ∈ I, t i) / H := by
    dsimp only [c, b]
    rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [t]
    ring
  rw [hsum, ha, hc]
  ring

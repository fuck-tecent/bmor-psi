import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private theorem sum_bound_by_product (g : ℕ → ℝ) (T : Finset ℕ)
    (hg : ∀ p ∈ T, 0 ≤ g p) :
    1 + T.sum g ≤ T.prod (fun p => 1 + g p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a T)
    have hgT : ∀ p ∈ T, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hs : 0 ≤ T.sum g := Finset.sum_nonneg hgT
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      1 + (g a + T.sum g) ≤ (1 + g a) * (1 + T.sum g) := by
        nlinarith only [mul_nonneg hga hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hgT) (by linarith only [hga])

theorem Conjectures.Goldbach.SynthB53GoldbachSingularSeriesPrimeFactorRatio : (letI := Classical.propDecidable;
∀ (S1 S2 : Finset ℕ), S1 ⊆ S2 → (∀ p ∈ S2, 3 ≤ p) →
  let f : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let A1 : ℝ := S1.prod f
  let A2 : ℝ := S2.prod f
  (A2 = A1 * (S2 \ S1).prod f) ∧
  (A1 ≤ A2) ∧
  (1 + (S2 \ S1).sum (fun p => 1 / ((p : ℝ) - 2)) ≤ A2 / A1) ∧
  (3 ∈ S2 \ S1 → 2 * A1 ≤ A2)) := by
  let := Classical.propDecidable
  intro S1 S2 hsub hmin
  let g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 2)
  let f : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let D := S2 \ S1
  change (S2.prod f = S1.prod f * D.prod f) ∧ (S1.prod f ≤ S2.prod f) ∧
    (1 + D.sum g ≤ S2.prod f / S1.prod f) ∧ (3 ∈ D → 2 * S1.prod f ≤ S2.prod f)
  have hden (p : ℕ) (hp : p ∈ S2) : 0 < (p : ℝ) - 2 := by
    have h : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin p hp
    linarith
  have hg (p : ℕ) (hp : p ∈ S2) : 0 ≤ g p := (one_div_pos.mpr (hden p hp)).le
  have hf (p : ℕ) (hp : p ∈ S2) : f p = 1 + g p := by
    dsimp [f, g]
    field_simp [(hden p hp).ne']
    ring
  have hD (p : ℕ) (hp : p ∈ D) : p ∈ S2 := (Finset.mem_sdiff.mp hp).1
  have hpos : 0 < S1.prod f := by
    apply Finset.prod_pos
    intro p hp
    change 0 < f p
    rw [hf p (hsub hp)]
    linarith only [hg p (hsub hp)]
  have hfac : S2.prod f = S1.prod f * D.prod f := by
    simpa only [D, mul_comm] using (Finset.prod_sdiff (f := f) hsub).symm
  have hgD : ∀ p ∈ D, 0 ≤ g p := fun p hp => hg p (hD p hp)
  have hb : 1 + D.sum g ≤ D.prod f := by
    calc
      _ ≤ D.prod (fun p => 1 + g p) := sum_bound_by_product g D hgD
      _ = _ := Finset.prod_congr rfl (fun p hp => (hf p (hD p hp)).symm)
  have hb1 : 1 ≤ D.prod f := by linarith only [hb, Finset.sum_nonneg hgD]
  refine ⟨hfac, ?_, ?_, ?_⟩
  · rw [hfac]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb1 hpos.le
  · apply (le_div_iff₀ hpos).2
    rw [hfac, mul_comm (S1.prod f)]
    exact mul_le_mul_of_nonneg_right hb hpos.le
  · intro hthree
    have hsingle : g 3 ≤ D.sum g := Finset.single_le_sum hgD hthree
    have hthreeval : g 3 = 1 := by norm_num [g]
    have htwo : 2 ≤ D.prod f := by linarith only [hb, hsingle, hthreeval]
    rw [hfac, mul_comm (S1.prod f)]
    exact mul_le_mul_of_nonneg_right htwo hpos.le

import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Gs05IterateTrap : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ n : ℕ, ∀ h : ℕ → ℝ, (∀ i < n, h i ∈ Set.Icc (0:ℝ) 2) → let T := fun h x y z : ℝ => (y+z+(h+3)*x-x^2)/6; let A := fun u : ℕ → ℝ => fun i : ℕ => T (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n)); ∀ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) → (∀ i < n, 0 ≤ D (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n))) → ∀ j : ℕ, (∀ i < n, ((A^[j]) u) i ∈ Set.Icc (0:ℝ) 1) ∧ ∀ i < n, (A^[j]) u i ≤ (A^[j+1]) u i) := by
  intro D n h hh T A u hu hd j
  have monoStep (v w : ℕ → ℝ) (hw : ∀ i < n, w i ≤ 1)
      (hvw : ∀ i < n, v i ≤ w i) (i : ℕ) (hi : i < n) : A v i ≤ A w i := by
    have hn := Nat.zero_lt_of_lt hi
    have hp := hvw ((i+30) % n) (Nat.mod_lt _ hn)
    have hm := hvw ((i+n-30) % n) (Nat.mod_lt _ hn)
    have hf : 0 ≤ h i + 3 - v i - w i := by
      linarith only [(hh i hi).1, hw i hi, hvw i hi]
    dsimp only [A, T]
    linarith only [hp, hm, mul_nonneg (sub_nonneg.mpr (hvw i hi)) hf]
  induction j with
  | zero =>
    refine ⟨hu, ?_⟩
    intro i hi
    change u i ≤ A u i
    have hr := hd i hi
    dsimp only [D] at hr
    dsimp only [A, T]
    linarith only [hr]
  | succ j ih =>
    have hb : ∀ i < n, (A^[j+1]) u i ∈ Set.Icc (0:ℝ) 1 := by
      intro i hi
      refine ⟨(ih.1 i hi).1.trans (ih.2 i hi), ?_⟩
      rw [Function.iterate_succ_apply']
      refine (monoStep _ (fun _ => 1) (fun _ _ => le_rfl)
        (fun k hk => (ih.1 k hk).2) i hi).trans ?_
      dsimp only [A, T]
      linarith only [(hh i hi).2]
    refine ⟨hb, ?_⟩
    intro i hi
    have hs := monoStep _ _ (fun k hk => (hb k hk).2) ih.2 i hi
    rw [Function.iterate_succ_apply' A (j+1), Function.iterate_succ_apply' A j]
    rw [Function.iterate_succ_apply' A j] at hs
    exact hs

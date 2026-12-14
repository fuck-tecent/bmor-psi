import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

private def checks {α : Type} (w : α → ℝ) : List α → ℝ → Prop :=
  List.rec (fun _ : ℝ => True)
    (fun x _tail rec capacity => 2 * w x ≤ capacity ∧ rec (capacity - w x))

private theorem placeTwo {α : Type} (w : α → ℝ) (xs : List α)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : checks w xs (A + C)) :
    ∃ l r : List α, xs.Perm (l ++ r) ∧ (l.map w).sum ≤ A ∧ (r.map w).sum ≤ C := by
  induction xs generalizing A C with
  | nil => exact ⟨[], [], List.Perm.nil, by simpa, by simpa⟩
  | cons x xs ih =>
    change 2 * w x ≤ A + C ∧ checks w xs (A + C - w x) at hc
    by_cases h : w x ≤ A
    · have hc' : checks w xs (A - w x + C) := by
        rw [show A - w x + C = A + C - w x by linarith]
        exact hc.2
      obtain ⟨l, r, hp, hl, hr⟩ := ih (A - w x) C (by linarith) hC hc'
      exact ⟨x :: l, r, hp.cons x, by simp only [List.map_cons, List.sum_cons]; linarith, hr⟩
    · have hc' : checks w xs (A + (C - w x)) := by
        rw [show A + (C - w x) = A + C - w x by linarith]
        exact hc.2
      have hhead := hc.1
      obtain ⟨l, r, hp, hl, hr⟩ := ih A (C - w x) hA (by linarith) hc'
      exact ⟨l, x :: r, List.perm_cons_append_cons x hp, hl,
        by simp only [List.map_cons, List.sum_cons]; linarith⟩

theorem Conjectures.Goldbach.PortModulusThreeBinFactorization : (by
  classical
  exact
    ∀ (α : Type) (weight : α → ℝ) (xs : List α) (A B C width : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ C →
      (∀ x ∈ xs, weight x ≤ width) →
      let squareChecks : List α → ℝ → Prop :=
        List.rec (fun _ : ℝ => True)
          (fun x _tail rec capacity =>
            2 * weight x ≤ capacity ∧ rec (capacity - weight x))
      squareChecks xs (A + B + C) →
      ∃ left mid right : List α, xs.Perm (left ++ mid ++ right) ∧
        (left.map weight).sum ≤ A ∧
        (((mid.map weight).sum ≤ B ∧ (right.map weight).sum ≤ C) ∨
          (B < (mid.map weight).sum ∧ (mid.map weight).sum ≤ B + width ∧
            (mid.map weight).sum + (right.map weight).sum ≤ B + C))) := by

  intro α w xs A B C width hA hB hC hw
  dsimp only
  intro hc
  change checks w xs (A + B + C) at hc
  induction xs generalizing A B C with
  | nil =>
    exact ⟨[], [], [], List.Perm.nil, by simpa, Or.inl ⟨by simpa, by simpa⟩⟩
  | cons x xs ih =>
    change 2 * w x ≤ A + B + C ∧ checks w xs (A + B + C - w x) at hc
    have ht : ∀ y ∈ xs, w y ≤ width := fun y hy => hw y (List.mem_cons_of_mem x hy)
    have hx : w x ≤ width := hw x List.mem_cons_self
    by_cases ha : w x ≤ A
    · have hc' : checks w xs (A - w x + B + C) := by
        rw [show A - w x + B + C = A + B + C - w x by linarith]
        exact hc.2
      obtain ⟨l, m, r, hp, hl, hr⟩ := ih (A - w x) B C (by linarith) hB hC ht hc'
      exact ⟨x :: l, m, r, hp.cons x, by simp only [List.map_cons, List.sum_cons]; linarith, hr⟩
    by_cases hr' : w x ≤ C
    · have hc' : checks w xs (A + B + (C - w x)) := by
        rw [show A + B + (C - w x) = A + B + C - w x by linarith]
        exact hc.2
      obtain ⟨l, m, r, hp, hl, hm⟩ := ih A B (C - w x) hA hB (by linarith) ht hc'
      refine ⟨l, m, x :: r, List.perm_cons_append_cons x hp, hl, ?_⟩
      rcases hm with ⟨hm, hr⟩ | ⟨hm₁, hm₂, hm₃⟩
      · exact Or.inl ⟨hm, by simp only [List.map_cons, List.sum_cons]; linarith⟩
      · exact Or.inr ⟨hm₁, hm₂, by simp only [List.map_cons, List.sum_cons]; linarith⟩
    by_cases hb : w x ≤ B
    · have hc' : checks w xs (A + (B - w x) + C) := by
        rw [show A + (B - w x) + C = A + B + C - w x by linarith]
        exact hc.2
      obtain ⟨l, m, r, hp, hl, hm⟩ := ih A (B - w x) C hA (by linarith) hC ht hc'
      refine ⟨l, x :: m, r, ?_, hl, ?_⟩
      · rw [List.append_assoc] at hp ⊢
        exact List.perm_cons_append_cons x hp
      · rcases hm with ⟨hm, hr⟩ | ⟨hm₁, hm₂, hm₃⟩
        · exact Or.inl ⟨by simp only [List.map_cons, List.sum_cons]; linarith, hr⟩
        · exact Or.inr ⟨by simp only [List.map_cons, List.sum_cons]; linarith,
            by simp only [List.map_cons, List.sum_cons]; linarith,
            by simp only [List.map_cons, List.sum_cons]; linarith⟩
    · have hhead := hc.1
      have hc' : checks w xs (A + (B + C - w x)) := by
        rw [show A + (B + C - w x) = A + B + C - w x by linarith]
        exact hc.2
      obtain ⟨l, r, hp, hl, hr⟩ := placeTwo w xs A (B + C - w x) hA (by linarith) hc'
      refine ⟨l, [x], r, ?_, hl, Or.inr ?_⟩
      · rw [List.append_assoc]
        exact List.perm_cons_append_cons x hp
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact ⟨lt_of_not_ge hb, by linarith, by linarith⟩

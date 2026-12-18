import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffValueExists : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∃ g, H g) := by
  classical
  intro S N H
  let mex := fun t : Finset ℕ => Nat.find (Infinite.exists_notMem_finset t)
  have spec (t : Finset ℕ) : mex t ∉ t ∧ ∀ j < mex t, j ∈ t := by
    refine ⟨Nat.find_spec (Infinite.exists_notMem_finset t), ?_⟩
    intro j hj
    exact by_contra (Nat.find_min (Infinite.exists_notMem_finset t) hj)
  let r := measure (fun z : ℕ × ℕ => z.1 + z.2)
  have dec (z w : ℕ × ℕ) (hw : w ∈ N z) : r.rel w z := by
    have h := (Finset.mem_filter.mp hw).2
    change w.1 + w.2 < z.1 + z.2
    omega
  let F := fun (z : ℕ × ℕ) (f : ∀ w, r.rel w z → ℕ) =>
    mex ((N z).image (fun w => if h : w ∈ N z then f w (dec z w h) else 0))
  let g : ℕ × ℕ → ℕ := r.wf.fix F
  refine ⟨g, ?_⟩
  intro z _
  have eq : g z = mex ((N z).image g) := by
    unfold g
    rw [WellFounded.fix_eq]
    apply congrArg mex
    apply Finset.image_congr
    intro w hw
    exact dif_pos hw
  rw [eq]
  exact spec _

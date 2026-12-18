import Mathlib

theorem Conjectures.Goldbach.Gs01CertificateToSplit : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let r := fun x => (P.filter (fun p => p < x)).card
      let A := C.image r
      (∃ X ⊆ A, k^2 * X.card ≥ n ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → x+2 ≤ y) →
      ∃ B ⊆ C, n ≤ k^2*B.card ∧ ∀ x ∈ B, ∀ y ∈ B, x < y → ∃ p ∈ P, x < p ∧ p < y) := by
  classical
  intro n _ _ P k C r A h
  obtain ⟨X, hX, hsize, hsep⟩ := h
  let B := C.filter (fun p => r p ∈ X)
  refine ⟨B, Finset.filter_subset _ _, ?_, ?_⟩
  · have cover : X ⊆ B.image r := by
      intro i hi
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (hX hi)
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, he.symm ▸ hi⟩, he⟩
    exact le_trans hsize (Nat.mul_le_mul_left _
      ((Finset.card_le_card cover).trans Finset.card_image_le))
  · intro x hx y hy hxy
    obtain ⟨hxc, hxr⟩ := Finset.mem_filter.mp hx
    have hxp : x ∈ P := (Finset.mem_filter.mp hxc).1
    have hr : r x < r y := by
      apply Finset.card_lt_card
      constructor
      · intro p hp
        obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hpP, lt_trans hpx hxy⟩
      · intro hsub
        exact lt_irrefl x (Finset.mem_filter.mp
          (hsub (Finset.mem_filter.mpr ⟨hxp, hxy⟩))).2
    have gap := hsep _ hxr _ (Finset.mem_filter.mp hy).2 hr
    have hc : (insert x (P.filter (fun p => p < x))).card < r y :=
      lt_of_le_of_lt (Finset.card_insert_le _ _) (show r x + 1 < r y from gap)
    obtain ⟨p, hp, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
    refine ⟨p, hpP, ?_, hpy⟩
    exact lt_of_not_ge fun hle => hn (Finset.mem_insert.mpr
      (hle.eq_or_lt.imp_right fun hlt => Finset.mem_filter.mpr ⟨hpP, hlt⟩))

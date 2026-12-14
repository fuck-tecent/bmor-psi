import Mathlib

/-! The largest sum-free subset of the integers from one to n has size the ceiling of n over two. -/

theorem Conjectures.Goldbach.AcantSumfreeS05 : (by
  classical
  exact ∀ n : ℕ, (((Finset.Icc 1 n).powerset.filter (fun A : Finset ℕ => ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A)).sup Finset.card) = (n+1)/2) := by
  intro n
  refine le_antisymm ?_ ?_
  · apply Finset.sup_le
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    obtain ⟨hsub, hsum⟩ := hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set m := A.min' hne with hm
      have hmA : m ∈ A := A.min'_mem hne
      have hle : ∀ a ∈ A, m ≤ a := fun a ha => A.min'_le a ha
      have hinj : Set.InjOn (fun a => a + m) ↑A := by
        intro a _ b _ h
        exact Nat.add_right_cancel h
      have hcard : (A.image (fun a => a + m)).card = A.card := Finset.card_image_of_injOn hinj
      have hdisj : Disjoint (A.image (fun a => a + m)) A := by
        rw [Finset.disjoint_left]
        intro x hx hxA
        simp only [Finset.mem_image] at hx
        obtain ⟨b, hbA, rfl⟩ := hx
        exact hsum b hbA m hmA hxA
      have hsub2 : A ∪ A.image (fun a => a + m) ⊆ Finset.Icc m (n+m) := by
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hx | hx
        · have h1 := hle x hx
          have h2 := (Finset.mem_Icc.mp (hsub hx)).2
          exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
        · simp only [Finset.mem_image] at hx
          obtain ⟨b, hbA, rfl⟩ := hx
          have h2 := (Finset.mem_Icc.mp (hsub hbA)).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hunion : (A ∪ A.image (fun a => a + m)).card = A.card + A.card := by
        rw [Finset.card_union_of_disjoint hdisj.symm, hcard]
      have hbound : (A ∪ A.image (fun a => a + m)).card ≤ n + 1 := by
        refine le_trans (Finset.card_le_card hsub2) ?_
        rw [Nat.card_Icc]
        omega
      omega
  · set A0 : Finset ℕ := Finset.Icc (n/2+1) n with hA0
    have hmem : A0 ∈ (Finset.Icc 1 n).powerset.filter (fun A : Finset ℕ => ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx' := Finset.mem_Icc.mp hx
        exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩
      · intro x hx y hy h
        have hx' := Finset.mem_Icc.mp hx
        have hy' := Finset.mem_Icc.mp hy
        have hh := Finset.mem_Icc.mp h
        omega
    have hcard0 : A0.card = (n+1)/2 := by
      rw [hA0, Nat.card_Icc]
      omega
    calc (n+1)/2 = A0.card := hcard0.symm
      _ ≤ _ := Finset.le_sup hmem

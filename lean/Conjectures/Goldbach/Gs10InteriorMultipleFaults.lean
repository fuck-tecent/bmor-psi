import Mathlib

theorem Conjectures.Goldbach.Gs10InteriorMultipleFaults : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T D : Finset ℕ, ∀ j : ℕ, ((F^[j+D.card]) T) \ D ⊆ (F^[j]) (T \ D)) := by
  classical
  intro u H F
  have sub (S : Finset ℕ) : F S ⊆ S := Finset.filter_subset _ _
  have mono (S R : Finset ℕ) (h : S ⊆ R) : F S ⊆ F R := by
    intro x hx
    obtain ⟨hx, hw⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨h hx, ?_⟩
    intro a b hab
    obtain ⟨y, hy, lt⟩ := hw a b hab
    exact ⟨y, h hy, lt⟩
  have im (n : ℕ) (S R : Finset ℕ) (h : S ⊆ R) : F^[n] S ⊆ F^[n] R := by
    induction n with
    | zero => exact h
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact mono _ _ ih
  have one (S : Finset ℕ) (d : ℕ) (n : ℕ) :
      (F^[n+1] S).erase d ⊆ F^[n] (S.erase d) := by
    induction n generalizing S with
    | zero =>
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨ne, sub S hx⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply F (n+1)]
      by_cases hd : d ∈ F S
      · rw [Function.iterate_succ_apply F n (S.erase d)]
        refine Finset.Subset.trans (ih (F S)) (im n _ _ ?_)
        intro x hx
        obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx, hw⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne, hx⟩, ?_⟩
        intro a b hab
        obtain ⟨y, hy, lt⟩ := hw a b hab
        by_cases e : y = d
        · subst y
          obtain ⟨z, hz, hzlt⟩ := (Finset.mem_filter.mp hd).2 a b hab
          have hne : z ≠ d := fun he => (ne_of_gt hzlt) (congrArg (H a b) he)
          exact ⟨z, Finset.mem_erase.mpr ⟨hne, hz⟩, lt_trans lt hzlt⟩
        · exact ⟨y, Finset.mem_erase.mpr ⟨e, hy⟩, lt⟩
      · refine Finset.Subset.trans (Finset.erase_subset _ _) (im (n+1) _ _ ?_)
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hd (e ▸ hx), sub S hx⟩
  intro T D j
  induction D using Finset.induction_on generalizing T with
  | empty => simp
  | @insert d D hd ih =>
    rw [Finset.card_insert_of_notMem hd, ← Nat.add_assoc]
    have eq (S : Finset ℕ) : S \ insert d D = S.erase d \ D := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [eq, eq T]
    intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    exact ih (T.erase d) (Finset.mem_sdiff.mpr ⟨one T d (j+D.card) hx, hn⟩)

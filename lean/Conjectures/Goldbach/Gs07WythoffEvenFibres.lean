import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffEvenFibres : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → (∀ z ∈ S, z.swap ∈ S ∧ z.1 ≠ z.2) → ∀ j : ℕ, Even (S.filter (fun z => g z=j)).card) := by
  classical
  intro S N H g hg hs j
  have symmG : ∀ n : ℕ, ∀ z ∈ S, z.1 + z.2 < n → g z.swap = g z := by
    intro n
    induction n with
    | zero => intro z hz h; omega
    | succ n ih =>
      have le : ∀ z ∈ S, z.1 + z.2 < n + 1 → g z ≤ g z.swap := by
        intro z hz h
        by_contra! bad
        obtain ⟨w, hw, he⟩ := Finset.mem_image.mp ((hg z hz).2 _ bad)
        obtain ⟨hwS, hm⟩ := Finset.mem_filter.mp hw
        have small : w.1 + w.2 < n := by omega
        apply (hg z.swap (hs z hz).1).1
        refine Finset.mem_image.mpr ⟨w.swap, Finset.mem_filter.mpr ⟨(hs w hwS).1, ?_⟩,
          (ih w hwS small).trans he⟩
        rcases hm with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩
        · exact Or.inr (Or.inl ⟨b,a⟩)
        · exact Or.inl ⟨b,a⟩
        · exact Or.inr (Or.inr ⟨b,a,c.symm⟩)
      intro z hz h
      exact le_antisymm (le z.swap (hs z hz).1 (by change z.2 + z.1 < n + 1; omega))
        (le z hz h)
  let T := S.filter fun z => g z = j
  have flipT : ∀ z ∈ T, z.swap ∈ T ∧ z.1 ≠ z.2 := by
    intro z hz
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
    exact ⟨Finset.mem_filter.mpr ⟨(hs z a).1,
      (symmG _ z a (Nat.lt_succ_self _)).trans b⟩, (hs z a).2⟩
  let p := fun z : ℕ × ℕ => z.1 < z.2
  have eq : (T.filter p).card = (T.filter fun z => ¬ p z).card := by
    refine Finset.card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro z hz
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(flipT z a).1, not_lt_of_ge (le_of_lt b)⟩
    · intro z hz
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(flipT z a).1,
        lt_of_le_of_ne (le_of_not_gt b) (Ne.symm (flipT z a).2)⟩
  refine ⟨(T.filter p).card, ?_⟩
  exact (Finset.card_filter_add_card_filter_not (s := T) p).symm.trans
    (congrArg ((T.filter p).card + ·) eq.symm)

import Mathlib


theorem Conjectures.CaccettaHaggkvist.CeilingCounterexample : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    (∀ A r, Prem A r → k = (Fintype.card V + r - 1) / r → ¬ Target A r → 2 ≤ k ∧ Fintype.card V ≤ k*r ∧ Avoid A ∧ ∀ i j, A i j → ¬ A j i)
  ) := by
  classical
  intro k V _ _ Rel Out Walk Cycle Avoid Prem Target A r hP hk hnot
  obtain ⟨hr, hloop, hOut⟩ := hP
  have hn : Fintype.card V ≤ k * r := by
    have h := Nat.div_add_mod (Fintype.card V + r - 1) r
    rw [← hk, Nat.mul_comm r k] at h
    have hmod := Nat.mod_lt (Fintype.card V + r - 1) hr
    omega
  have hk2 : 2 ≤ k := by
    let i := Classical.arbitrary V
    have hs : Out A i ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, ?_⟩
      intro h
      exact hloop i (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
    have hlt := Finset.card_lt_card hs
    rw [Finset.card_univ] at hlt
    have hi := hOut i
    by_contra! hl
    have hh := Nat.mul_le_mul_right r (show k ≤ 1 by omega)
    omega
  have hav : Avoid A := by
    intro v m hm hmk hw
    have hh : ∃ n : ℕ, 0 < n ∧ n ≤ k ∧ ∃ z : V, Walk A n z z :=
      ⟨m, hm, hmk, v, hw⟩
    let n := Nat.find hh
    have hex : 0 < n ∧ n ≤ k ∧ ∃ z : V, Walk A n z z := Nat.find_spec hh
    obtain ⟨hn0, hnk, z, f, hf0, hfn, hedges⟩ := hex
    have hn2 : 2 ≤ n := by
      by_contra! hlo
      have h1 : n = 1 := by omega
      have he := hedges 0 hn0
      rw [hf0, show 0+1 = n from h1.symm, hfn] at he
      exact hloop z he
    have hdiff : ∀ i j : ℕ, i < j → j < n → f i ≠ f j := by
      intro i j hij hj heq
      have hmin : n ≤ j-i := Nat.find_min' hh
        ⟨by omega, by omega, f i, (fun t => f (i+t)), by simp,
          by simp only [Nat.add_sub_of_le hij.le, heq], by
            intro t ht
            change A (f (i+t)) (f (i+(t+1)))
            rw [← Nat.add_assoc]
            exact hedges _ (by omega)⟩
      omega
    apply hnot
    refine ⟨n, hn2, hk ▸ hnk, (fun i => f i.val), ?_, ?_⟩
    · intro i j he
      apply Fin.ext
      change f i.val = f j.val at he
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (hdiff _ _ h j.isLt he).elim
      · exact h
      · exact (hdiff _ _ h i.isLt he.symm).elim
    · intro i
      change A (f i.val) (f ((i.val + 1) % n))
      have he := hedges _ i.isLt
      by_cases hi : i.val + 1 < n
      · rwa [Nat.mod_eq_of_lt hi]
      · have eq : i.val + 1 = n := by omega
        rw [eq, Nat.mod_self, hf0]
        rwa [eq, hfn] at he
  refine ⟨hk2, hn, hav, ?_⟩
  intro i j hij hji
  apply hav i 2 (by decide) hk2
  refine ⟨fun t => if t = 1 then j else i, by simp, by simp, ?_⟩
  intro t ht
  interval_cases t <;> simp [hij, hji]

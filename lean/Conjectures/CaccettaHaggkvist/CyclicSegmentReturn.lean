import Mathlib.Data.Finset.Card

theorem Conjectures.CaccettaHaggkvist.CyclicSegmentReturn : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    (2 ≤ k → ∀ A f, Avoid A → Word A f → Set.InjOn f (Set.Iio (k+1)) ∧ ∀ i < k+1, ∀ j < k+1, i ≠ j → Walk A (k+1-((j+k+1-i)%(k+1))) (f j) (f i))) := by
  classical
  dsimp only
  intro k V _ _ hk2 A f hAvoid ⟨hper, hstep⟩
  constructor
  · intro a ha b hb hab
    by_contra hne
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · refine hAvoid (f a) (b - a) (by omega) (by have : b < k + 1 := hb; omega) ⟨fun n => f (a + n), rfl, ?_, ?_⟩
      · dsimp only; rw [Nat.add_sub_of_le hlt.le]; exact hab.symm
      · intro r hr; exact hstep (a + r) (by have : b < k + 1 := hb; omega)
    · exact hne rfl
    · refine hAvoid (f b) (a - b) (by omega) (by have : a < k + 1 := ha; omega) ⟨fun n => f (b + n), rfl, ?_, ?_⟩
      · dsimp only; rw [Nat.add_sub_of_le hgt.le]; exact hab
      · intro r hr; exact hstep (b + r) (by have : a < k + 1 := ha; omega)
  · intro i hi j hj hij
    let gp : ℕ → V := fun n => f (n % (k + 1))
    have hgp : ∀ n : ℕ, A (gp n) (gp (n + 1)) := by
      intro n
      dsimp only [gp]
      have hr : n % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
      have hnext : (n + 1) % (k + 1) = (n % (k + 1) + 1) % (k + 1) := (Nat.mod_add_mod n (k + 1) 1).symm
      by_cases hrk : n % (k + 1) < k
      · have hlt_rk : n % (k + 1) + 1 < k + 1 := Nat.succ_lt_succ hrk
        have heq_next : (n + 1) % (k + 1) = n % (k + 1) + 1 := hnext.trans (Nat.mod_eq_of_lt hlt_rk)
        rw [heq_next]
        exact hstep (n % (k + 1)) (Nat.le_of_lt hrk)
      · have hreq : n % (k + 1) = k := by omega
        have heq_next : (n + 1) % (k + 1) = 0 := by rw [hnext, hreq, Nat.mod_self]
        rw [hreq, heq_next]
        have hk_step := hstep k (le_refl k)
        rw [hper] at hk_step
        exact hk_step
    refine ⟨fun n => gp (j + n), ?_, ?_, fun n _ => hgp (j + n)⟩
    · dsimp only [gp]; rw [Nat.add_zero, Nat.mod_eq_of_lt hj]
    · dsimp only [gp]
      by_cases hji : j < i
      · have hmod : (j + k + 1 - i) % (k + 1) = j + k + 1 - i := Nat.mod_eq_of_lt (by omega)
        have hadd : j + (k + 1 - (j + k + 1 - i) % (k + 1)) = i := by rw [hmod]; omega
        rw [hadd, Nat.mod_eq_of_lt hi]
      · have hij2 : i < j := by omega
        have hsplit : j + k + 1 - i = (j - i) + (k + 1) := by omega
        have hmod : (j + k + 1 - i) % (k + 1) = j - i := by rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hadd : j + (k + 1 - (j + k + 1 - i) % (k + 1)) = i + (k + 1) := by rw [hmod]; omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

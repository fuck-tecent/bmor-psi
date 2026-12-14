import Mathlib.Data.Fintype.Basic

open scoped Classical

namespace Conjectures.CaccettaHaggkvist.ExternalContactWindow_aux

theorem main_proof : ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    (2 ≤ k → ∀ A f, Avoid A → Word A f → ∀ i < k+1, ∀ j < k+1, ∀ w, A (f i) w → A w (f j) → (j+k+1-i) % (k+1) = 1 ∨ (j+k+1-i) % (k+1) = 2) := by
  intro k V _ _
  dsimp only
  intro hk A f hAvoid ⟨hfcyc, hfstep⟩ i hi j hj w hiw hwj
  have hcyc_step : ∀ t : ℕ, A (f (t % (k + 1))) (f ((t + 1) % (k + 1))) := by
    intro t
    have hlt : t % (k + 1) < k + 1 := Nat.mod_lt t (by omega)
    by_cases hlast : t % (k + 1) = k
    · have hnext : (t + 1) % (k + 1) = 0 := by
        have := Nat.add_mod t 1 (k + 1)
        rw [hlast] at this
        simpa using this
      rw [hlast, hnext, ← hfcyc]
      exact hfstep k (le_refl k)
    · have hlt2 : t % (k + 1) + 1 < k + 1 := by omega
      have hnext : (t + 1) % (k + 1) = t % (k + 1) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k + 1), Nat.mod_eq_of_lt hlt2]
      rw [hnext]
      exact hfstep (t % (k + 1)) (by omega)
  have hne : i ≠ j := by
    intro heq
    subst heq
    apply hAvoid (f i) 2 (by omega) hk
    refine ⟨fun t => if t = 1 then w else f i, rfl, by simp, ?_⟩
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simpa using hiw
    · have ht1 : t = 1 := by omega
      subst ht1; simpa using hwj
  let d : ℕ := (j + k + 1 - i) % (k + 1)
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    by_cases hji : i < j
    · have heq : j + k + 1 - i = (j - i) + (k + 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : j + k + 1 - i < k + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  have hdk : d ≤ k := by
    have := Nat.mod_lt (j + k + 1 - i) (by omega : 0 < k + 1)
    omega
  have hjplus : (j + (k + 1 - d)) % (k + 1) = i := by
    dsimp only [d]
    by_cases hji : i < j
    · have hdval : (j + k + 1 - i) % (k + 1) = j - i := by
        have heq : j + k + 1 - i = (j - i) + (k + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdval]
      have heq2 : j + (k + 1 - (j - i)) = i + (k + 1) := by omega
      rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hdval : (j + k + 1 - i) % (k + 1) = j + k + 1 - i :=
        Nat.mod_eq_of_lt (by omega)
      rw [hdval]
      have heq2 : j + (k + 1 - (j + k + 1 - i)) = i := by omega
      rw [heq2, Nat.mod_eq_of_lt hi]
  have hdle2 : d ≤ 2 := by
    by_contra hdgt2
    have hlen_le : k + 3 - d ≤ k := by omega
    apply hAvoid (f i) (k + 3 - d) (by omega) hlen_le
    let g : ℕ → V := fun t =>
      if t = 0 then f i else if t = 1 then w else f ((j + (t - 2)) % (k + 1))
    refine ⟨g, by simp [g], ?_, ?_⟩
    · have hnz0 : k + 3 - d ≠ 0 := by omega
      have hnz1 : k + 3 - d ≠ 1 := by omega
      simp only [g, hnz0, hnz1, ↓reduceIte]
      have hsub : k + 3 - d - 2 = k + 1 - d := by omega
      rw [hsub, hjplus]
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        simp only [g, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
        exact hiw
      · by_cases ht1 : t = 1
        · subst ht1
          simp only [g, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
            show (2 : ℕ) ≠ 1 by omega, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt hj]
          exact hwj
        · have ht2 : 2 ≤ t := by omega
          simp only [g, ht0, ht1, ↓reduceIte, show t + 1 ≠ 0 by omega, show t + 1 ≠ 1 by omega]
          have h1 : j + (t + 1 - 2) = (j + (t - 2)) + 1 := by omega
          rw [h1]
          exact hcyc_step (j + (t - 2))
  show d = 1 ∨ d = 2
  omega

end Conjectures.CaccettaHaggkvist.ExternalContactWindow_aux

theorem Conjectures.CaccettaHaggkvist.ExternalContactWindow : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    (2 ≤ k → ∀ A f, Avoid A → Word A f → ∀ i < k+1, ∀ j < k+1, ∀ w, A (f i) w → A w (f j) → (j+k+1-i)%(k+1) = 1 ∨ (j+k+1-i)%(k+1) = 2)) :=
  Conjectures.CaccettaHaggkvist.ExternalContactWindow_aux.main_proof

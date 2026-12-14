import Mathlib

theorem Conjectures.Goldbach.OaiStepAbcPair : (by
  classical
  exact
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime → Nat.Coprime a b) := by
  intro a b c ha hb hc hp
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := by omega
    have h1 : Nat.Coprime a c := hp (by simp) (by simp) hac
    have h2 : a ∣ c := ⟨2, by omega⟩
    exact Nat.Coprime.coprime_dvd_right h2 h1
  · exact hp (by simp) (by simp) hab

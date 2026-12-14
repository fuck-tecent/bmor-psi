import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.FctTower : (by
  classical
  exact
    let T := fun n t : ℕ => (fun u : ℕ => 2^u)^[n] t
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    z^c ≤ T 4 500000007 → max a (max b c) ≤ T 3 500000007) := by
  intro T x a y b z c hx hy hz _ _ _ _ _ _ he _ ht
  have hT (t : ℕ) : T 4 t = 2^(T 3 t) := Function.iterate_succ_apply' (fun u : ℕ => 2^u) 3 t
  rw [hT] at ht
  generalize T 3 500000007 = w at ht ⊢
  have le (u i : ℕ) (hu : 1 < u) (h : u^i ≤ z^c) : i ≤ w := by
    have hs : 2^i ≤ 2^w :=
      (Nat.pow_le_pow_left hu i).trans (h.trans ht)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hs
  exact max_le (le x a hx (by omega)) (max_le (le y b hy (by omega)) (le z c hz le_rfl))

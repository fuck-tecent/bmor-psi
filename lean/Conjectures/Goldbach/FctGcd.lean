import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.FctGcd : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    ∀ d j k : ℕ, 5 ≤ d → 5 ≤ j → 5 ≤ k → d ∣ j → d ∣ k → cut d d → cut j k) := by
  intro cut d j k hd hj hk hdj hdk hc
  intro x y z hx hy hz hxy hxz hyz he
  obtain ⟨a,rfl⟩ := hdj
  obtain ⟨b,rfl⟩ := hdk
  have ha : a ≠ 0 := by intro h; simp [h] at hj
  have hb : b ≠ 0 := by intro h; simp [h] at hk
  rw [Nat.mul_comm d a, Nat.mul_comm d b,pow_mul,pow_mul] at he ⊢
  exact hc x (y^a) (z^b) hx (one_lt_pow₀ hy ha) (one_lt_pow₀ hz hb)
    (hxy.pow_right a) (hxz.pow_right b) ((hyz.pow_left a).pow_right b) he

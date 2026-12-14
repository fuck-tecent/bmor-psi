import Mathlib

namespace MrBridge

variable {A : Type*} [AddCommGroup A]

theorem homogeneous (B : A → ℤ) (hz : B 0 = 0)
    (hpar : ∀ x y, B (x+y) + B (x-y) = 2*B x + 2*B y) (n : ℕ) (x : A) :
    B (n • x) = (n:ℤ)^2 * B x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hz]
  | one => simp
  | more n h0 h1 =>
    have h := hpar ((n+1) • x) x
    rw [← succ_nsmul, show (n+1) • x - x = n • x by rw [succ_nsmul, add_sub_cancel_right],
      h0, h1] at h
    push_cast at h ⊢
    linear_combination h

/-- A fixed element divisible by every prime-to-q difference [n] - T must vanish.
It suffices that B be an integer-valued norm squared with scale factor q. -/
theorem vanish (T : A →+ A) (B : A → ℤ) (q : ℕ) (hq : 0 < q)
    (hz : B 0 = 0) (hpos : ∀ x, x ≠ 0 → 0 < B x)
    (hpar : ∀ x y, B (x+y) + B (x-y) = 2*B x + 2*B y)
    (hT : ∀ x, B (T x) = (q:ℤ) * B x)
    (p : A) (hd : ∀ n : ℕ, n.Coprime q → ∃ u, n • u - T u = p) : p = 0 := by
  by_contra hp
  let m := 2 * (B p).natAbs + 2 * q
  let n := 1 + q*m
  have hn : n.Coprime q := (Nat.coprime_add_mul_left_left 1 q m).mpr (Nat.coprime_one_left q)
  have hlarge : 2 * B p + 2 * (q:ℤ) < (n:ℤ) := by
    have hm : m ≤ q*m := Nat.le_mul_of_pos_left m hq
    have hn' : m < n := hm.trans_lt (Nat.lt_add_of_pos_left (by decide : 0 < 1))
    have ht : 2 * B p + 2 * (q:ℤ) ≤ (m:ℤ) := by dsimp [m]; omega
    exact ht.trans_lt (by exact_mod_cast hn')
  obtain ⟨u,hu⟩ := hd n hn
  have hu' : u ≠ 0 := by
    rintro rfl
    simp at hu
    exact hp hu.symm
  have hp' := hpos p hp
  have hx := hpos u hu'
  have hnn : 0 ≤ B (p - T u) := by
    by_cases h : p - T u = 0
    · rw [h, hz]
    exact (hpos _ h).le
  have h := hpar p (T u)
  rw [← eq_add_of_sub_eq hu, homogeneous B hz hpar, hT] at h
  have hb : 2 * B p < ((n:ℤ)^2 - 2*(q:ℤ)) * B u := by
    have hc : 2*B p < (n:ℤ)^2 - 2*(q:ℤ) := by
      nlinarith [Int.natCast_nonneg n]
    exact hc.trans_le (le_mul_of_one_le_right (by omega) (by omega))
  nlinarith

end MrBridge

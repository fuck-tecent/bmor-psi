import Mathlib

namespace Od13

theorem scaled (C : ℕ) (hc : 0 < C) (d : ℕ) (Q : ℂ) (b : ℕ → ℂ)
    (u : ℕ → ℂ) (w : ℕ → ℕ → ℂ)
    (hu : ∀ n, (d : ℂ) * u (n+C) = ∑ i ∈ Finset.range C, b i * u (n+i))
    (hw : ∀ r, r < C → w 0 r = Q * ((d : ℂ) * u r))
    (hstep : ∀ n r, r < C → w (n+1) r = if r+1 < C then
      ((d : ℂ) * Q) * w n (r+1) else ∑ l ∈ Finset.range C, Q * b l * w n l) :
    ∀ n r, r < C → w n r = ((d : ℂ) * Q)^(n+1) * u (n+r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  intro n
  induction n with
  | zero =>
    intro r hr
    rw [hw r hr, Nat.zero_add, pow_one]
    ac_rfl
  | succ n ih =>
    intro r hr
    rw [hstep n r hr]
    split
    · rename_i h
      rw [ih _ h, pow_succ _ n.succ, show n + (r+1) = n+1+r by omega]
      ac_rfl
    · rename_i h
      have hr' : n.succ+r = n+m.succ := by omega
      rw [hr']
      calc
        _ = Q * ((d : ℂ) * Q)^(n+1) * (∑ l ∈ Finset.range m.succ, b l * u (n+l)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          rw [ih l (Finset.mem_range.mp hl)]
          ac_rfl
        _ = _ := by rw [← hu n, pow_succ _ n.succ]; ac_rfl

end Od13

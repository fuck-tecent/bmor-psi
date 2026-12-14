import Mathlib

/-!
# ATG Type-II interface: the exact Frobenius encoding

For a prime `p > N/2` and positive `m n` with `2 * m * n < N`, the
incidence relation `p = N - m * n` is equivalent to the local Frobenius
identity `z ^ N = z ^ (m * n + 1)` on `ZMod p`.  This file records the
exact algebraic identity and the associated Frobenius-test polynomial
factorization used by the direct Arithmetic Tensor Geometry (ATG) route
to the Goldbach Type-II contribution.
-/

namespace B1B1Port.ATGTypeII

/--
For a prime `p > N/2` and positive `m, n` with `2*m*n < N`, the local Frobenius
identity `z^N = z^(m*n+1)` for every `z : ZMod p` holds exactly when `p = N - m*n`.
-/
theorem frobenius_typeII_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∀ z : ZMod p, z ^ N = z ^ (m * n + 1)) ↔ p = N - m * n := by
  have : Fact p.Prime := ⟨hp⟩
  have hmn_le : m * n ≤ N := by omega
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have horder : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units]
    have hcast : ((g : (ZMod p)ˣ) : ZMod p) ^ N =
        ((g : (ZMod p)ˣ) : ZMod p) ^ (m * n + 1) := h (g : ZMod p)
    have hsub : m * n + 1 ≤ N := by omega
    have hpow : (((g : (ZMod p)ˣ) : ZMod p)) ^ (N - (m * n + 1)) = 1 := by
      have hcancel : ((g : (ZMod p)ˣ) : ZMod p) ^ (m * n + 1) *
          ((g : (ZMod p)ˣ) : ZMod p) ^ (N - (m * n + 1)) =
          ((g : (ZMod p)ˣ) : ZMod p) ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' hsub]
      have hg0 : ((g : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero g
      exact mul_left_cancel₀ (pow_ne_zero _ hg0) (by rw [hcancel, ← hcast, mul_one])
    have horder_cast : orderOf ((g : (ZMod p)ˣ) : ZMod p) = p - 1 := by
      rw [← horder]
      exact orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective g
    have hdvd : p - 1 ∣ N - (m * n + 1) := by
      rw [← horder_cast]
      exact orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < N - (m * n + 1) := by omega
    have hlt : N - (m * n + 1) < 2 * (p - 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst this
      simp at hk
      omega
    have hklt : k < 2 := by
      rw [hk] at hlt
      have hp1pos : 0 < p - 1 := by have := hp.two_le; omega
      have hk2 : k * (p - 1) < 2 * (p - 1) := by
        rw [mul_comm k (p - 1)]
        exact hlt
      exact (Nat.mul_lt_mul_right hp1pos).mp hk2
    have hk1 : k = 1 := by omega
    rw [hk1] at hk
    simp at hk
    omega
  · intro heq z
    have hpge : m * n ≤ p := by omega
    have hN : N = p + m * n := by omega
    rw [hN, pow_add, ZMod.pow_card, pow_succ]
    ring

/--
If `p = N - m*n`, then over `ZMod p` the Frobenius test polynomial factors as
`X^(m*n+1) - X^N = X^(m*n) * (X - X^p)`.
-/
theorem goldbach_polynomial_factor
    {N p m n : ℕ} (heq : p = N - m * n) (hmn : m * n ≤ N) :
    (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ N : Polynomial (ZMod p)) =
      Polynomial.X ^ (m * n) * (Polynomial.X - Polynomial.X ^ p) := by
  have hN : N = p + m * n := by omega
  rw [hN]
  calc
    (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ (p + m * n) : Polynomial (ZMod p))
        = Polynomial.X ^ (m * n + 1) - Polynomial.X ^ (m * n + p) := by
          rw [Nat.add_comm p (m * n)]
    _ = Polynomial.X ^ (m * n) * Polynomial.X - Polynomial.X ^ (m * n) * Polynomial.X ^ p := by
          rw [pow_succ, ← pow_add]
    _ = Polynomial.X ^ (m * n) * (Polynomial.X - Polynomial.X ^ p) := by ring

/--
The Frobenius test polynomial vanishes on all of `ZMod p` exactly when `p = N - m*n`,
in the range of the Goldbach Type-II encoding.
-/
theorem goldbach_polynomial_vanishes_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∀ z : ZMod p,
      (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ N : Polynomial (ZMod p)).eval z = 0) ↔
      p = N - m * n := by
  have h := frobenius_typeII_iff (N := N) (p := p) (m := m) (n := n) hp hpgt hmn1 hmnlt
  rw [← h]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  constructor
  · intro hz z
    have := hz z
    exact (sub_eq_zero.mp this).symm
  · intro hz z
    exact sub_eq_zero.mpr (hz z).symm

end B1B1Port.ATGTypeII

#print axioms B1B1Port.ATGTypeII.frobenius_typeII_iff
#print axioms B1B1Port.ATGTypeII.goldbach_polynomial_factor
#print axioms B1B1Port.ATGTypeII.goldbach_polynomial_vanishes_iff

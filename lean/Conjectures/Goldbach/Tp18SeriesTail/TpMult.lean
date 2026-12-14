import Mathlib

namespace TpT

open ArithmeticFunction

theorem mult (A G : ℕ → ℂ) (ha : A 0 = 0) (h1 : G 1 = 1)
    (hdiv : ∀ q : ℕ, 0 < q → ∑ m ∈ q.divisors, A m = G q)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → G (m*n) = G m * G n) :
    A 1 = 1 ∧
    (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → A (m*n) = A m * A n) ∧
    ∀ p : ℕ, p.Prime → ∀ k : ℕ, A (p^(k+1)) = G (p^(k+1)) - G (p^k) := by
  let a : ArithmeticFunction ℂ := ⟨A, ha⟩
  let g : ArithmeticFunction ℂ := (zeta : ArithmeticFunction ℂ) * a
  have hg : ∀ n : ℕ, 0 < n → g n = G n := by
    intro n hn
    dsimp only [g]
    rw [coe_zeta_mul_apply]
    exact hdiv n hn
  have hgm : g.IsMultiplicative := by
    apply IsMultiplicative.iff_ne_zero.mpr
    refine ⟨(hg 1 one_pos).trans h1, ?_⟩
    intro m n hm0 hn0 hc
    have hm' := Nat.pos_of_ne_zero hm0
    have hn' := Nat.pos_of_ne_zero hn0
    rw [hg (m*n) (Nat.mul_pos hm' hn'), hg m hm', hg n hn']
    exact hm m n hm' hn' hc
  have ham : a.IsMultiplicative := by
    have h := isMultiplicative_moebius.intCast.mul hgm
    dsimp only [g] at h
    rwa [← mul_assoc, coe_moebius_mul_coe_zeta, one_mul] at h
  refine ⟨ham.1, fun _ _ _ _ hc => ham.2 hc, ?_⟩
  intro p hp k
  rw [← hdiv _ (pow_pos hp.pos (k+1)), ← hdiv _ (pow_pos hp.pos k),
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]
  exact (add_sub_cancel_left _ _).symm

end TpT

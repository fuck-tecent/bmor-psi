import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Layers
import Mathlib.Tactic

namespace Estermann

theorem gcd_row_parameterization {g Q s x y : ℕ} (hg : 0 < g) :
    (x.gcd (g*Q) = g ∧ x*y ≡ g*s [MOD g*Q]) ↔
      ∃ u : ℕ, x = g*u ∧ u.Coprime Q ∧ u*y ≡ s [MOD Q] := by
  constructor
  · rintro ⟨hgcd, hr⟩
    have hd : g ∣ x := hgcd ▸ Nat.gcd_dvd_left x (g*Q)
    obtain ⟨u,rfl⟩ := hd
    rw [Nat.gcd_mul_left] at hgcd
    refine ⟨u,rfl,?_,?_⟩
    · change u.gcd Q = 1
      exact Nat.eq_of_mul_eq_mul_left hg (hgcd.trans (Nat.mul_one g).symm)
    · rw [mul_assoc] at hr
      exact Nat.ModEq.mul_left_cancel' hg.ne' hr
  · rintro ⟨u,rfl,hcop,hr⟩
    refine ⟨by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one], ?_⟩
    rw [mul_assoc]
    exact hr.mul_left' g

end Estermann

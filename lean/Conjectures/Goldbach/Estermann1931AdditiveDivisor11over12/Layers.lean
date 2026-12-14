import Mathlib.Data.Nat.ModEq

namespace Estermann

theorem gcd_dvd_shift {x y q f : ℕ} (hr : x * y ≡ f [MOD q]) : x.gcd q ∣ f :=
  (hr.dvd_iff (Nat.gcd_dvd_right x q)).mp ((Nat.gcd_dvd_left x q).trans (dvd_mul_right x y))

theorem reduce_layer {g h u Q c y : ℕ} (hg : g ≠ 0) (hh : h ≠ 0)
    (hu : u.Coprime (h * Q)) :
    ((g * u) * y ≡ g * (h * c) [MOD g * (h * Q)]) ↔
      ∃ v : ℕ, y = h * v ∧ u * v ≡ c [MOD Q] := by
  rw [Nat.mul_assoc, Nat.ModEq.mul_left_cancel_iff' hg]
  have hcop : u.Coprime h := hu.of_dvd_right (dvd_mul_right h Q)
  constructor
  · intro hr
    have hprod : h ∣ u * y := (hr.dvd_iff (dvd_mul_right h Q)).mpr (dvd_mul_right h c)
    obtain ⟨v, hv⟩ := hcop.symm.dvd_of_dvd_mul_left hprod
    refine ⟨v, hv, ?_⟩
    rw [hv, mul_left_comm u h v] at hr
    exact Nat.ModEq.mul_left_cancel' hh hr
  · rintro ⟨v, rfl, hv⟩
    rw [mul_left_comm u h v]
    exact hv.mul_left' h

theorem unit_after_division {s Q : ℕ} (hQ : 0 < Q) :
    (s / s.gcd Q).Coprime (Q / s.gcd Q) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right s hQ)

end Estermann

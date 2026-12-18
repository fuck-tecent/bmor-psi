import Mathlib
import Conjectures.Goldbach.FctCube8.P03
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof

theorem sum_odd {x y z n : ℕ} (hn : 2 ≤ n) (hc : Nat.Coprime x y)
    (he : x^2 + y^4 = z^n) : Odd z := by
  have hxz : Nat.Coprime (x^2) (z^n) := by
    rw [← he, Nat.coprime_self_add_right]
    exact hc.pow 2 4
  rw [Nat.odd_iff]
  by_contra hz
  have hd : 2 ∣ z := by omega
  have hd4 : 4 ∣ z^n := (pow_dvd_pow_of_dvd hd 2).trans (Nat.pow_dvd_pow z hn)
  have hx2 : Odd (x^2) := Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_left ((by decide : 2 ∣ 4).trans hd4) hxz.symm)
  have hx : x % 2 = 1 := by
    have h := Nat.odd_iff.mp hx2
    rw [Nat.pow_mod] at h
    by_contra h'
    rw [show x % 2 = 0 by omega] at h
    contradiction
  have hm := Nat.mod_eq_zero_of_dvd hd4
  rw [← he, show y^4 = (y^2)^2 by ring, Nat.add_mod,
    FctCube8.Bruin.sq_mod4, FctCube8.Bruin.sq_mod4, hx] at hm
  omega

theorem gaussian_power {x y z n : ℕ} (_hx : 1 < x) (_hy : 1 < y) (_hz : 1 < z)
    (hn : 2 ≤ n) (ho : Odd n) (hc : Nat.Coprime x y) (he : x^2+y^4=z^n) :
    ∃ w : GaussianInt, (w^n).re = x ∧ (w^n).im = (y:ℤ)^2 ∧ Zsqrtd.norm w = z := by
  let A : GaussianInt := ⟨x, (y : ℤ)^2⟩
  have hnorm : Zsqrtd.norm A = (z:ℤ)^n := by
    have h : (x:ℤ)^2 + (y:ℤ)^4 = (z:ℤ)^n := by exact_mod_cast he
    rw [← h]
    simp only [A, Zsqrtd.norm_def]
    ring
  have hprod : A * star A = (z:GaussianInt)^n := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm, Int.cast_pow, Int.cast_natCast]
  have hsum : A + star A = ((2*x : ℕ) : GaussianInt) := by
    ext <;> simp [A, two_mul]
  have hxz : Nat.Coprime x (z^n) := by
    apply Nat.Coprime.of_dvd_left (show x ∣ x^2 by rw [sq]; exact dvd_mul_right x x)
    rw [← he, Nat.coprime_self_add_right]
    exact hc.pow 2 4
  have hco : Nat.Coprime (2*x) (z^n) :=
    ((Nat.coprime_two_left.mpr (sum_odd (by omega) hc he)).pow_right n).mul_left hxz
  have hp : IsCoprime (A + star A) (A * star A) := by
    rw [hsum, hprod, ← Nat.cast_pow]
    exact hco.cast
  have hp' : IsCoprime A (star A) := by
    apply IsCoprime.of_add_mul_left_left (z := 1)
    simpa using hp.of_mul_right_right
  obtain ⟨w, e, hw⟩ := exists_associated_pow_of_mul_eq_pow' hp' hprod
  have he4 : (e:GaussianInt)^(n*n) = e := by
    obtain ⟨k, hk⟩ := ho
    rw [show n*n = 4*(k^2+k)+1 by rw [hk]; ring, pow_succ, pow_mul,
      FctCube8.Bruin.unit_four, one_pow, one_mul]
  let v : GaussianInt := w * (e:GaussianInt)^n
  have hv : v^n = A := by
    unfold v
    rw [mul_pow, ← pow_mul, he4, hw]
  refine ⟨v, by rw [hv], by rw [hv], ?_⟩
  apply ho.pow_injective
  change (Zsqrtd.normMonoidHom v)^n = (z : ℤ)^n
  rw [← map_pow, hv]
  exact hnorm

end FctQuarticProof

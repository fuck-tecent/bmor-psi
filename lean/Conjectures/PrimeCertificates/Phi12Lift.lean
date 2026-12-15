import Mathlib

namespace Phi12LiftProof

-- 以下三条环恒等式参考 BitRace.Low，作者 fchvvjchvccj-cmyk。
-- Source: https://github.com/fchvvjchvccj-cmyk/prime-certificates-bit-complexity/blob/main/tools/e0a/LoLift.lean
lemma factor {R : Type*} [CommRing R] (x : R) :
    x ^ 12 - 1 = (x ^ 4 - x ^ 2 + 1) * (x ^ 6 - 1) * (x ^ 2 + 1) := by
  ring

lemma residue {R : Type*} [CommRing R] (x : R) (h : x ^ 4 - x ^ 2 + 1 = 0) :
    (x ^ 6 - 1) * (x ^ 2 + 1) = -2 * (x ^ 2 + 1) := by
  linear_combination (x ^ 2 + 1) ^ 2 * h

lemma scale {R : Type*} [CommRing R] (x : R) (h : x ^ 4 - x ^ 2 + 1 = 0) :
    (-2 * (x ^ 2 + 1)) * (x ^ 2 - 2) = 6 := by
  linear_combination -2 * h

lemma cast_N {R : Type*} [Ring R] {H : ℕ} (hH : 1 ≤ H) :
    ((H ^ 4 - H ^ 2 + 1 : ℕ) : R) = (H : R) ^ 4 - (H : R) ^ 2 + 1 := by
  rw [Nat.cast_add, Nat.cast_sub (pow_le_pow_right₀ hH (by decide : 2 ≤ 4))]
  push_cast
  rfl

lemma cast_C {R : Type*} [Ring R] {H : ℕ} (hH : 1 ≤ H) :
    (((H ^ 6 - 1) * (H ^ 2 + 1) : ℕ) : R) =
      ((H : R) ^ 6 - 1) * ((H : R) ^ 2 + 1) := by
  rw [Nat.cast_mul, Nat.cast_sub (one_le_pow₀ hH)]
  push_cast
  rfl

lemma coprime_six {t : ℕ} (ht : 1 ≤ t) :
    Nat.Coprime 6 ((3 * t ^ 2) ^ 4 - (3 * t ^ 2) ^ 2 + 1) := by
  let H := 3 * t ^ 2
  let N := H ^ 4 - H ^ 2 + 1
  have hH : 1 ≤ H := by
    have ht2 := one_le_pow₀ ht (n := 2)
    dsimp [H]
    omega
  have htwo : ¬2 ∣ N := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff N 2).mpr hd
    have hp (x : ZMod 2) : x ^ 4 - x ^ 2 + 1 = 1 := by
      fin_cases x <;> decide
    change ((H ^ 4 - H ^ 2 + 1 : ℕ) : ZMod 2) = 0 at hz
    rw [cast_N hH, hp] at hz
    norm_num at hz
  have hthree : ¬3 ∣ N := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff N 3).mpr hd
    have hh : (H : ZMod 3) = 0 := by
      have h3z : (3 : ZMod 3) = 0 := by decide
      simp only [H, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h3z, zero_mul]
    change ((H ^ 4 - H ^ 2 + 1 : ℕ) : ZMod 3) = 0 at hz
    rw [cast_N hH, hh] at hz
    norm_num at hz
  have h2 := (Nat.prime_two.coprime_iff_not_dvd).mpr htwo
  have h3 := (Nat.prime_three.coprime_iff_not_dvd).mpr hthree
  exact h2.mul_left h3

lemma lift {H N : ℕ} (hH : 1 ≤ H) (hN : N = H ^ 4 - H ^ 2 + 1)
    (hcop : Nat.Coprime 6 N) (s : ℕ) :
    Nat.gcd ((H ^ (12 * s) - 1) / N) N = Nat.gcd s N := by
  let C := (H ^ 6 - 1) * (H ^ 2 + 1)
  let S := ∑ i ∈ Finset.range s, (H ^ 12) ^ i
  have hNpos : 0 < N := by rw [hN]; omega
  have hf : H ^ 12 - 1 = N * C := by
    have hi : ((H ^ 12 - 1 : ℕ) : ℤ) = (N : ℤ) * (C : ℤ) := by
      rw [Nat.cast_sub (one_le_pow₀ hH), hN, cast_N hH]
      change (H : ℤ) ^ 12 - 1 = _ * (((H ^ 6 - 1) * (H ^ 2 + 1) : ℕ) : ℤ)
      rw [cast_C hH]
      simpa only [mul_assoc] using factor (H : ℤ)
    exact_mod_cast hi
  have hg : H ^ (12 * s) - 1 = N * (C * S) := by
    have he := geom_sum_mul_add (H ^ 12 - 1) s
    have hs : H ^ 12 - 1 + 1 = H ^ 12 := by have := one_le_pow₀ hH (n := 12); omega
    rw [hs] at he
    rw [pow_mul]
    change S * (H ^ 12 - 1) + 1 = (H ^ 12) ^ s at he
    rw [hf] at he
    rw [← he, Nat.add_sub_cancel]
    ring
  have hroot : (H : ZMod N) ^ 4 - (H : ZMod N) ^ 2 + 1 = 0 := by
    rw [← cast_N hH, ← hN]
    simp
  have hcunit : IsUnit (C : ZMod N) := by
    have hu : IsUnit (6 : ZMod N) := (ZMod.isUnit_iff_coprime 6 N).mpr hcop
    have he : (C : ZMod N) * ((H : ZMod N) ^ 2 - 2) = 6 := by
      change (((H ^ 6 - 1) * (H ^ 2 + 1) : ℕ) : ZMod N) * _ = _
      rw [cast_C hH, residue _ hroot]
      exact scale _ hroot
    exact isUnit_of_mul_isUnit_left (he.symm ▸ hu)
  have hC : Nat.Coprime C N := (ZMod.isUnit_iff_coprime C N).mp hcunit
  have hpow : (H : ZMod N) ^ 12 = 1 := by
    apply sub_eq_zero.mp
    rw [factor, hroot]
    ring
  have hsmod : S ≡ s [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff S s N).mp
    simp [S, Nat.cast_sum, Nat.cast_pow, hpow]
  rw [hg, Nat.mul_div_right _ hNpos, Nat.gcd_comm]
  rw [hC.gcd_mul_left_cancel_right]
  rw [Nat.gcd_comm]
  exact hsmod.gcd_eq

end Phi12LiftProof

theorem Conjectures.PrimeCertificates.Phi12Lift : (by
  classical
  exact
    ∀ (t s : ℕ), 1 ≤ t → 1 ≤ s →
      let H : ℕ := 3 * t ^ 2
      let N : ℕ := H ^ 4 - H ^ 2 + 1
      Nat.gcd ((H ^ (12 * s) - 1) / N) N = Nat.gcd s N) := by
  intro t s ht hs
  have hH : 1 ≤ 3 * t ^ 2 := by
    have ht2 := one_le_pow₀ ht (n := 2)
    omega
  exact Phi12LiftProof.lift hH rfl (Phi12LiftProof.coprime_six ht) s


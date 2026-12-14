import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.QuotientRing

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Data/ZMod/Divisibility.lean
-/

section

namespace ZMod

 
theorem natCast_eq_neg_of_dvd_add {n b b' : ℕ} (h : n ∣ b + b') : (b' : ZMod n) = -b := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact h


 
theorem natCast_val_div_eq_intCast_div {N m d : ℕ} [NeZero N] (hmd : m * d ∣ N) (x : ℤ) :
    (((x : ZMod N).val / d : ℕ) : ZMod m) = ((x / d : ℤ) : ZMod m) := by
  have hd0 : (d : ℤ) ≠ 0 := by
    intro hzero
    have hd0 : d = 0 := by exact_mod_cast hzero
    exact NeZero.ne N (by simpa [hd0] using hmd)
  have hmd' : (m : ℤ) * d ∣ N := by exact_mod_cast hmd
  obtain ⟨k, hk⟩ : (m : ℤ) * d ∣ ((x : ZMod N).val : ℤ) - x :=
    hmd'.trans ((intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp))
  have hval : ((x : ZMod N).val : ℤ) = x + d * (m * k) := by linarith
  rw [← Int.cast_natCast, Int.natCast_div, hval, Int.add_mul_ediv_left _ _ hd0,
    intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-k, by ring⟩


 
lemma exists_dvd_sub_val_mul (n : ℕ) [NeZero n] (a b : ℤ)
    (hb : IsUnit ((b : ℤ) : ZMod n)) : ∃ j : ZMod n, (n : ℤ) ∣ a - (j.val : ℤ) * b := by
  obtain ⟨u, hu⟩ := hb
  refine ⟨(a : ZMod n) * ↑u⁻¹, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]
  
  have hunit : (↑u⁻¹ * ((b : ℤ) : ZMod n) : ZMod n) = 1 := by rw [← hu, Units.inv_mul]
  rw [hunit, mul_one, sub_self]




 
theorem natCast_dvd_val_sub_of_unitsMap_eq {N : ℕ} {d : ℕ} (hd : d ∣ N)
    (u u' : (ZMod N)ˣ) (h_eq : unitsMap hd u = unitsMap hd u') :
    (d : ℤ) ∣ (((u : ZMod N).val : ℤ) - ((u' : ZMod N).val : ℤ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · 
    simp [ZMod.val_unit'.mp u.isUnit, ZMod.val_unit'.mp u'.isUnit]
  have : NeZero N := ⟨hN⟩
  have h_cast : castHom hd (ZMod d) (u : ZMod N) = castHom hd (ZMod d) (u' : ZMod N) := by
    have hh := congr_arg Units.val h_eq
    rwa [unitsMap_val, unitsMap_val] at hh
  rw [← intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [natCast_val (u' : ZMod N), natCast_val (u : ZMod N),
    ← castHom_apply (h := hd) (u' : ZMod N), ← castHom_apply (h := hd) (u : ZMod N), h_cast]


 
theorem intCast_lcm_eq_of_eq_of_eq {a b : ℕ} {x y : ℤ} (ha : (x : ZMod a) = y)
    (hb : (x : ZMod b) = y) : (x : ZMod (Nat.lcm a b)) = y := by
  rw [ZMod.intCast_eq_intCast_iff] at ha hb ⊢
  have hlcm : (↑(Nat.lcm a b) : ℤ) = ↑(Int.lcm (a : ℤ) (b : ℤ)) := by simp [Int.lcm, Nat.lcm]
  rw [hlcm, ← Int.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨ha, hb⟩


 
theorem natCast_natAbs_eq_of_mul_nonneg {m : ℕ} {z w : ℤ} (hzw : 0 ≤ z * w)
    (h : (z : ZMod m) = w) : (z.natAbs : ZMod m) = w.natAbs := by
  rcases hzw.lt_or_eq with hzw | hzw
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hzw with ⟨hz, hw⟩ | ⟨hz, hw⟩ <;>
      simp [← Int.cast_natCast (R := ZMod m), abs_of_pos, abs_of_neg, hz, hw, h]
  
  rcases mul_eq_zero.mp hzw.symm with rfl | rfl
  · rw [Int.cast_zero, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [Int.natAbs_zero, Nat.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff]
    exact Int.natCast_dvd.mp h
  · rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [Int.natAbs_zero, Nat.cast_zero, ZMod.natCast_eq_zero_iff]
    exact Int.natCast_dvd.mp h




 
theorem eq_of_forall_cast_eq_of_prime_pow_dvd {n : ℕ} {x y : ZMod n}
    (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → p ^ k ∣ n → (cast x : ZMod (p ^ k)) = cast y) : x = y := by
  rcases eq_or_ne n 0 with rfl | hn
  · 
    obtain ⟨x, rfl⟩ : ∃ z : ℤ, (z : ZMod 0) = x := ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ z : ℤ, (z : ZMod 0) = y := ⟨y, rfl⟩
    have h2 : ∀ k : ℕ, k ≠ 0 → (x : ZMod (2 ^ k)) = y := fun k hk ↦
      h 2 k Nat.prime_two hk (dvd_zero _)
    suffices x = y by rw [this]
    refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (m := (2 : ℤ) ^ ((x - y).natAbs + 1)) ?_ ?_)
    · exact (intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa using (h2 _ (by omega)).symm)
    · rw [Int.abs_eq_natAbs, pow_succ]
      have : (x - y).natAbs < 2 ^ (x - y).natAbs := Nat.lt_two_pow_self
      have : ((x - y).natAbs : ℤ) < 2 ^ (x - y).natAbs := by exact_mod_cast this
      omega
  have : NeZero n := ⟨hn⟩
  
  
  rw [← sub_eq_zero, ← natCast_zmod_val (x - y), natCast_eq_zero_iff]
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [← natCast_eq_zero_iff, natCast_val, cast_sub hpk, h p k hp hk hpk, sub_self]


 
theorem units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd {n : ℕ} {u v : (ZMod n)ˣ}
    (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → (hpk : p ^ k ∣ n) → unitsMap hpk u = unitsMap hpk v) :
    u = v :=
  Units.ext <| eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦
    congr_arg Units.val (h p k hp hk hpk)


 
@[simp]
theorem equivPi_apply (n : ℕ) (hn : n ≠ 0) (x : ZMod n) (p : n.primeFactors) :
    equivPi n hn x p = castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) x :=
  RingHom.congr_fun
    (Subsingleton.elim ((Pi.evalRingHom _ p).comp (equivPi n hn).toRingHom)
      (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))) x


 
noncomputable def unitsEquivPi {n : ℕ} (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* Π p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ :=
  (Units.mapEquiv (equivPi n hn).toMulEquiv).trans MulEquiv.piUnits

 
@[simp]
theorem unitsEquivPi_apply {n : ℕ} (hn : n ≠ 0) (u : (ZMod n)ˣ) (p : n.primeFactors) :
    unitsEquivPi hn u p = unitsMap (Nat.ordProj_dvd n p) u := by
  ext
  simp [unitsEquivPi, MulEquiv.piUnits, unitsMap_def]

 
@[simp]
theorem unitsMap_unitsEquivPi_symm {n : ℕ} (hn : n ≠ 0)
    (v : Π p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ) (p : n.primeFactors) :
    unitsMap (Nat.ordProj_dvd n p) ((unitsEquivPi hn).symm v) = v p := by
  rw [← unitsEquivPi_apply hn, MulEquiv.apply_symm_apply]



 
theorem dvd_of_forall_mul_eq_zero {n : ℕ} [NeZero n] {d x : ZMod n}
    (h : ∀ r : ZMod n, r * d = 0 → r * x = 0) : d ∣ x := by
  set g := Nat.gcd d.val n
  obtain ⟨m, hm⟩ : g ∣ n := Nat.gcd_dvd_right _ _
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => NeZero.ne n (by rw [hm, h0, mul_zero])
  
  have hmd : (m : ZMod n) * d = 0 := by
    obtain ⟨k, hk⟩ : g ∣ d.val := Nat.gcd_dvd_left _ _
    rw [← natCast_zmod_val d, ← Nat.cast_mul, natCast_eq_zero_iff, hk]
    exact ⟨k, by rw [← mul_assoc, mul_comm m g, ← hm]⟩
  
  have hgx : g ∣ x.val := by
    have hmx := h _ hmd
    rw [← natCast_zmod_val x, ← Nat.cast_mul, natCast_eq_zero_iff] at hmx
    refine (Nat.mul_dvd_mul_iff_left hmpos).1 ?_
    rwa [mul_comm m g, ← hm]
  calc d ∣ (g : ZMod n) := ⟨d⁻¹, (mul_inv_eq_gcd d).symm⟩
    _ ∣ (x.val : ZMod n) := Nat.cast_dvd_cast hgx
    _ = x := natCast_zmod_val x

end ZMod

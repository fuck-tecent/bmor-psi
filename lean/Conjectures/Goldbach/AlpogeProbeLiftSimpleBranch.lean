import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeLiftSimpleBranch : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → ∀ k x : ℕ, 0 < k → x < p^k →
      (p:ℤ)^k ∣ (x:ℤ)*((N:ℤ)-x) → ¬ (p:ℤ) ∣ (N:ℤ)-2*x →
        ∃! t : ℕ, t < p ∧ (p:ℤ)^(k+1) ∣ ((x:ℤ)+t*(p:ℤ)^k)*((N:ℤ)-x-t*(p:ℤ)^k)) := by
  intro N p hp k x hk _ hd hu
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := hd
  let b : ℤ := N - 2*(x:ℤ)
  have hb : (b : ZMod p) ≠ 0 := by
    intro h
    exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  have hpk : (p:ℤ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have equiv (t : ℕ) :
      (p:ℤ)^(k+1) ∣ ((x:ℤ)+t*(p:ℤ)^k)*((N:ℤ)-x-t*(p:ℤ)^k) ↔
        (t : ZMod p) = -(a : ZMod p) / (b : ZMod p) := by
    have he : ((x:ℤ)+t*(p:ℤ)^k)*((N:ℤ)-x-t*(p:ℤ)^k) =
        (p:ℤ)^k * (a + t*b - t^2*(p:ℤ)^k) := by
      unfold b
      linear_combination ha
    rw [he, pow_succ, mul_dvd_mul_iff_left hpk,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, eq_div_iff hb]
    rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, zero_pow hk.ne',
      mul_zero, sub_zero]
    rw [add_comm, eq_neg_iff_add_eq_zero]
  let r := -(a : ZMod p) / (b : ZMod p)
  refine ⟨r.val, ⟨r.val_lt, (equiv _).mpr (ZMod.natCast_zmod_val r)⟩, ?_⟩
  intro t ht
  have h : (t : ZMod p) = r := (equiv t).mp ht.2
  rw [← h, ZMod.val_natCast_of_lt ht.1]

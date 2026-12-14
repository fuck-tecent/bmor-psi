import Mathlib

-- Independent proof of ChowlaLiouvilleTop.gcd_split_liouville_sum.
-- Goldbach-Proofs/binary-goldbach-chowla, 631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e,
-- Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean, line 14993.
theorem Conjectures.Goldbach.PortCorradiReflectedLiouvilleGcdSplit : (by
  classical
  exact
    ∀ (H : ℕ), 1 ≤ H → ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ g, g ∣ H → ∀ v, P (g * v) ↔ P v) →
      (∀ g, g ∣ H → ∀ v, Q (g * v) ↔ Q v) →
      (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ Q n),
        (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)) =
      ∑ g ∈ H.divisors,
        ∑ n' ∈ (Finset.Ioo 0 (H / g)).filter
            (fun n' => n'.Coprime (H / g) ∧ P (H / g - n') ∧ Q n'),
          (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)) := by
  intro H hH P Q _ _ hP hQ
  let S := (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ Q n)
  have hmap : ∀ n ∈ S, Nat.gcd n H ∈ H.divisors :=
    fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n H, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => Nat.gcd n H) hmap]
  refine Finset.sum_congr rfl ?_
  intro g hg
  have hd := (Nat.mem_divisors.mp hg).1
  have hp := Nat.pos_of_mem_divisors hg
  have hmul := Nat.mul_div_cancel' hd
  have hsub (v : ℕ) : H - g * v = g * (H / g - v) := by
    rw [Nat.mul_sub, hmul]
  -- Multiplication by g identifies the reduced interval with the gcd fiber.
  have hfiber (v : ℕ) :
      g * v ∈ S.filter (fun n => Nat.gcd n H = g) ↔
      v ∈ (Finset.Ioo 0 (H / g)).filter
        (fun n => n.Coprime (H / g) ∧ P (H / g - n) ∧ Q n) := by
    have hlt : g * v < H ↔ v < H / g := by
      simpa only [hmul] using (Nat.mul_lt_mul_left hp (b := v) (c := H / g))
    have hcop : Nat.gcd (g * v) H = g ↔ v.Coprime (H / g) := by
      have he := Nat.gcd_mul_left g v (H / g)
      rw [hmul] at he
      rw [he, Nat.coprime_iff_gcd_eq_one]
      exact ⟨fun h => Nat.mul_left_cancel hp (h.trans (Nat.mul_one g).symm),
        fun h => by rw [h, Nat.mul_one]⟩
    simp only [S, Finset.mem_filter, Finset.mem_Ioo, Nat.mul_pos_iff_of_pos_left hp,
      hlt, hsub, hP g hd, hQ g hd, hcop]
    tauto
  symm
  refine Finset.sum_bij (fun v _ => g * v) (fun v hv => (hfiber v).mpr hv)
    (fun _ _ _ _ h => Nat.mul_left_cancel hp h) ?_ ?_
  · intro n hn
    have hgn : g ∣ n := (Finset.mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n H
    refine ⟨n / g, (hfiber _).mp ?_, Nat.mul_div_cancel' hgn⟩
    rwa [Nat.mul_div_cancel' hgn]
  · intro v _
    have hs : (ArithmeticFunction.liouville g : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.liouville_apply hp.ne', Int.cast_pow, Int.cast_neg,
        Int.cast_one, pow_right_comm, neg_one_sq, one_pow]
    rw [hsub, ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply_mul,
      Int.cast_mul, Int.cast_mul, mul_mul_mul_comm, ← sq, hs, one_mul]

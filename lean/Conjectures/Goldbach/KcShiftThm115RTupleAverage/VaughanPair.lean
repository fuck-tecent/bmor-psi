import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Inst
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.MixedModuli

open Finset KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

/-- Equation (10.5), retaining the existing Vaughan indices. -/
theorem phi_divisor_expansion (z U : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Phi z U U n = Rz z n *
      ∑ i ∈ I12 U, (if hS i ∣ n then κS z i * ωS i n else 0) := by
  rw [Phi_eq z U n hn, mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases hd : hS i ∣ n
  · simp only [hd, ite_true]
    by_cases hκ : κS z i = 0
    · simp [hκ]
    have hd0 := hS_ne_zero U i hi
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)
    have h := rz_mul z hd0 hpos.ne'
    rw [Nat.mul_div_cancel' hd, κS_rough z U i hi hκ, one_mul] at h
    rw [h]
    ring
  · simp [hd]

/-- The off-diagonal Vaughan product has coprime divisor moduli.  The two rough
indicators on the right can therefore be sieved while retaining both original
divisibility conditions, as in Sections 10.4 and 15.3. -/
theorem vaughan_pair_expansion (z U : ℝ) {a b q v v' : ℕ} {N : ℤ}
    (hN : N ≠ 0) (hab : a ≠ b)
    (hv : (v : ℤ) = (a : ℤ) * q + N) (hv' : (v' : ℤ) = (b : ℤ) * q + N)
    (h0 : v ≠ 0) (h0' : v' ≠ 0) (hz : ((max N.natAbs ((b : ℤ) - a).natAbs : ℕ) : ℝ) ≤ z) :
    Phi z U U v * Phi z U U v' = Rz z v * Rz z v' *
      ∑ i ∈ I12 U, ∑ j ∈ I12 U,
        (if hS i ∣ v ∧ hS j ∣ v' ∧ (hS i).Coprime (hS j)
          then (κS z i * ωS i v) * (κS z j * ωS j v') else 0) := by
  rw [phi_divisor_expansion z U h0, phi_divisor_expansion z U h0', mul_mul_mul_comm,
    sum_mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  by_cases hd : hS i ∣ v
  · by_cases hd' : hS j ∣ v'
    · by_cases hκ : κS z i = 0
      · simp [hd, hd', hκ]
      have cop : (hS i).Coprime (hS j) := by
        apply coprime_pair_moduli (q := q) hN hab (hv ▸ Int.natCast_dvd_natCast.mpr hd)
          (hv' ▸ Int.natCast_dvd_natCast.mpr hd')
        intro p hp hpi
        exact_mod_cast (hz.trans_lt ((Rz_eq_one_iff z (hS_ne_zero U i hi)).mp
          (κS_rough z U i hi hκ) p hp hpi))
      simp [hd, hd', cop]
    · simp [hd']
  · simp [hd]

end KcShiftTuple

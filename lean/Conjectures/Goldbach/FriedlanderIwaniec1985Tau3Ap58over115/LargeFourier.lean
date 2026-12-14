import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.LargeHolder

/-!
The last variable is expanded by finite Fourier inversion. The two unit
classes have identical zero-frequency contributions and we subtract them
before estimating any nonzero frequency.
-/

noncomputable section
open Finset

namespace Dwork.Tau.Recip

variable {q a b x y z : ℕ}

private lemma coprime_of_eq (ha : a.Coprime q) (h : x * y * z % q = a % q) :
    x.Coprime q ∧ y.Coprime q := by
  have hz : (x * y * z).Coprime q := (Nat.ModEq.gcd_eq h).trans ha
  exact Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hz).1

private lemma triple_iff (hx : x.Coprime q) (hy : y.Coprime q) :
    x * y * z % q = a % q ↔
      (z : ZMod q) = (a : ZMod q) * (y : ZMod q)⁻¹ * (x : ZMod q)⁻¹ := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_mul]
  have he : (x : ZMod q) * y * ((y : ZMod q)⁻¹ * (x : ZMod q)⁻¹) = 1 := calc
    _ = ((x : ZMod q) * (x : ZMod q)⁻¹) * ((y : ZMod q) * (y : ZMod q)⁻¹) := by ring
    _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ hx, ZMod.coe_mul_inv_eq_one _ hy, mul_one]
  constructor
  · intro h
    rw [← h]
    calc
      (z : ZMod q) = x * y * ((y : ZMod q)⁻¹ * (x : ZMod q)⁻¹) * z := by rw [he, one_mul]
      _ = _ := by ring
  · intro h
    rw [h]
    calc
      _ = x * y * ((y : ZMod q)⁻¹ * (x : ZMod q)⁻¹) * a := by ring
      _ = _ := by rw [he, one_mul]

private lemma N_units (u U v V : ℕ) (K : Finset ℕ) (ha : a.Coprime q) :
    N q a (Ioc u U) (Ioc v V) K =
      ∑ x ∈ units q u U, ∑ y ∈ units q v V,
        ((K.filter fun z : ℕ => (z : ZMod q) =
            (a : ZMod q) * (y : ZMod q)⁻¹ * (x : ZMod q)⁻¹).card : ℝ) := by
  rw [N, units, units, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x.Coprime q
  · rw [ite_eq_left hx, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y.Coprime q
    · rw [ite_eq_left hy]
      simp_rw [triple_iff hx hy]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hy]
      exact sum_eq_zero fun z _ => ite_eq_right (fun h => hy (coprime_of_eq ha h).2)
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun y _ => sum_eq_zero fun z _ =>
      ite_eq_right (fun h => hx (coprime_of_eq ha h).1)

variable [NeZero q]

omit [NeZero q] in
@[simp] lemma freq_zero (a y : ℕ) : freq a (0 : ZMod q) y = 0 := by
  simp [freq]

@[simp] lemma invK_zero (u U : ℕ) :
    invK u U (0 : ZMod q) = ((units q u U).card : ℂ) := by
  simp [invK]

@[simp] lemma block_zero (u U v V a : ℕ) : block u U v V a (0 : ZMod q) =
    ((units q v V).card : ℂ) * ((units q u U).card : ℂ) := by
  simp [block]

theorem N_eq (u U v V : ℕ) (K : Finset ℕ) (ha : a.Coprime q) :
    (N q a (Ioc u U) (Ioc v V) K : ℂ) =
      (q : ℂ)⁻¹ * ∑ t : ZMod q, coef K t * block u U v V a t := by
  rw [N_units u U v V K ha]
  push_cast
  simp_rw [inversion, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp_rw [block, invK, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  unfold freq
  congr 2
  ring

theorem N_sub (u U v V : ℕ) (K : Finset ℕ) (ha : a.Coprime q) (hb : b.Coprime q) :
    ((N q a (Ioc u U) (Ioc v V) K - N q b (Ioc u U) (Ioc v V) K : ℝ) : ℂ) =
      (q : ℂ)⁻¹ * ∑ t ∈ (univ : Finset (ZMod q)).erase 0,
        coef K t * (block u U v V a t - block u U v V b t) := by
  rw [Complex.ofReal_sub, N_eq u U v V K ha, N_eq u U v V K hb, ← mul_sub,
    ← sum_sub_distrib, sum_erase_eq_sub (mem_univ _)]
  simp only [mul_sub, block_zero, sub_self, mul_zero, sub_zero]

theorem abs_N_sub_le (u U v V : ℕ) (K : Finset ℕ) (ha : a.Coprime q) (hb : b.Coprime q) :
    |N q a (Ioc u U) (Ioc v V) K - N q b (Ioc u U) (Ioc v V) K| ≤
      (q : ℝ)⁻¹ * ∑ t ∈ (univ : Finset (ZMod q)).erase 0, ‖coef K t‖ *
        (‖block u U v V a t‖ + ‖block u U v V b t‖) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, N_sub u U v V K ha hb, norm_mul,
    norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun t _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

end Dwork.Tau.Recip

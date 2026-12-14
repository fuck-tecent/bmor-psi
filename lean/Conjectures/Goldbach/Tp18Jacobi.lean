import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.JacobiSum.Basic

namespace TpJac

variable {F : Type} [Field F] [Fintype F]

def C (a b : MulChar F ℤ) (n : F) : ℚ :=
  ∑ x : F, (a x : ℚ) * (b (n-x) : ℚ)

lemma nz (a b : MulChar F ℤ) {n : F} (hn : n ≠ 0) :
    C a b n = ((a n * b n * jacobiSum a b : ℤ) : ℚ) := by
  unfold C jacobiSum
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ n hn)]
  simp only [Equiv.mulLeft₀_apply, Int.cast_mul, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show n - n*x = n*(1-x) by ring, map_mul, map_mul]
  push_cast
  ring

lemma z (a b : MulChar F ℤ) :
    C a b 0 = ((b (-1) * ∑ x : F, (a*b) x : ℤ) : ℚ) := by
  unfold C
  simp only [Int.cast_mul, Int.cast_sum, Finset.mul_sum, MulChar.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (0:F) - x = -1*x by ring, map_mul]
  push_cast
  ring

end TpJac
open TpJac


theorem Conjectures.Goldbach.Tp18Jacobi : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    ∀ (t s : ℚ) (N : ℤ),
      let D := fun (t : ℚ) (a : ℤ) => if (p : ℤ) ∣ a then 0 else 1 + t * legendreSym p a
      (∑ a ∈ Finset.range p, D t a * D s (N-a)) =
        if (p : ℤ) ∣ N then ((p : ℚ)-1)*(1+t*s*legendreSym p (-1))
        else (p : ℚ)-2-(t+s)*legendreSym p N-t*s*legendreSym p (-1)) := by
  intro p hp h t s N
  let q := quadraticChar (ZMod p)
  let e : MulChar (ZMod p) ℤ := 1
  let n := (N : ZMod p)
  have hq : q ≠ 1 := quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; omega)
  have hd (u : ℚ) (a : ℤ) :
      (if (p : ℤ) ∣ a then (0 : ℚ) else 1 + u * legendreSym p a) =
      (e (a : ZMod p) : ℚ) + u * q (a : ZMod p) := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, legendreSym]
    by_cases ha : (a : ZMod p) = 0
    · simp [ha, q, MulChar.map_zero]
    · rw [ite_eq_right ha, show e (a : ZMod p) = 1 from MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
      simp [q]
  have he : (∑ a ∈ Finset.range p,
      (if (p : ℤ) ∣ (a : ℤ) then (0 : ℚ) else 1 + t * legendreSym p a) *
      (if (p : ℤ) ∣ N-a then (0 : ℚ) else 1 + s * legendreSym p (N-a))) =
      C e e n + s*C e q n + t*C q e n + t*s*C q q n := by
    unfold C
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_bij' (fun a _ => (a : ZMod p)) (fun x _ => x.val)
      (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr x.val_lt)
      (fun a ha => ZMod.val_cast_of_lt (Finset.mem_range.mp ha))
      (fun x _ => ZMod.natCast_zmod_val x) ?_
    intro a ha
    rw [hd, hd]
    simp only [Int.cast_sub, Int.cast_natCast, n]
    ring
  dsimp only
  rw [he]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, legendreSym]
  simp only [Int.cast_neg, Int.cast_one]
  have hsq : q*q = 1 := by
    rw [← pow_two]
    exact (quadraticChar_isQuadratic _).sq_eq_one
  by_cases hn : n = 0
  · rw [ite_eq_left hn, hn, z, z, z, z, hsq]
    simp only [e, one_mul, mul_one, MulChar.sum_one_eq_card_units,
      MulChar.sum_eq_zero_of_ne_one hq, Fintype.card_units, ZMod.card,
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)))]
    push_cast
    unfold q
    ring
  · have hj := jacobiSum_nontrivial_inv hq
    rw [(quadraticChar_isQuadratic (ZMod p)).inv] at hj
    have hnq : q n * q n = 1 := by rw [← pow_two]; exact quadraticChar_sq_one hn
    rw [ite_eq_right hn, nz _ _ hn, nz _ _ hn, nz _ _ hn, nz _ _ hn,
      hj, hnq, jacobiSum_comm q e]
    simp only [e, MulChar.one_apply (isUnit_iff_ne_zero.mpr hn),
      jacobiSum_one_one, jacobiSum_one_nontrivial hq, ZMod.card]
    push_cast
    unfold q n
    ring

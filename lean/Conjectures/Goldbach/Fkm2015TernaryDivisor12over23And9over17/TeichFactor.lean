import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TeichFiber
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TraceDefs
import Mathlib.Algebra.Ring.GeomSum

/-!
On Teichmüller points each geometric sum minus one imposes an equation.
The first two equations force the right side of the third to be nonzero.
Thus the only terms left have full torus weight, even though the trace
formula sums over the whole affine space.
-/

noncomputable section
namespace Dwork.FKM.Tr
open Finset
open scoped Classical
variable {p m : ℕ} [Fact p.Prime]

def liftFq (x : FqSubfield p 1 m) : ℂ_[p] := teichLift p x.1

theorem liftFq_mul (x y : FqSubfield p 1 m) : liftFq (x * y) = liftFq x * liftFq y :=
  teichLift_mul _ _

theorem liftFq_pow (x : FqSubfield p 1 m) (i : ℕ) : liftFq (x ^ i) = liftFq x ^ i := by
  unfold liftFq
  change teichLift p (((FqSubfield p 1 m).subtype) (x ^ i)) = _
  rw [map_pow, teichLift_pow]
  rfl

theorem liftFq_ne {x : FqSubfield p 1 m} (hx : x ≠ 0) : liftFq x ≠ 0 :=
  fun he => hx (Subtype.ext (teichLift_eq_zero_iff.mp he))

theorem liftFq_fixed (hm : 1 ≤ m) (x : FqSubfield p 1 m) :
    liftFq x ^ (p ^ m) = liftFq x := by
  have hx := (mem_fqSubfield_of_pos le_rfl hm).mp x.2
  rw [one_mul] at hx
  exact teichLift_pow_eq_self hm hx

private theorem geom_diff (hm : 1 ≤ m) {x y : FqSubfield p 1 m} (h : x ≠ y) :
    geom (p^m) (liftFq x) (liftFq y) - 1 = 0 := by
  have hne : liftFq x - liftFq y ≠ 0 :=
    sub_ne_zero.mpr (fun he => h (Subtype.ext (teichLift_injective he)))
  apply sub_eq_zero.mpr
  apply mul_right_cancel₀ hne
  rw [geom, geom_sum₂_mul, liftFq_fixed hm, liftFq_fixed hm, one_mul]

private theorem geom_same (hm : 1 ≤ m) {x : FqSubfield p 1 m} (hx : x ≠ 0) :
    geom (p^m) (liftFq x) (liftFq x) - 1 = ((p^m-1:ℕ) : ℂ_[p]) := by
  have hq : 1 ≤ p^m := Nat.pow_pos (Fact.out : p.Prime).pos
  have he : liftFq x ^ (p^m - 1) = 1 := by
    apply mul_right_cancel₀ (liftFq_ne hx)
    rw [← pow_succ, Nat.sub_add_cancel hq, liftFq_fixed hm, one_mul]
  rw [geom, geom_sum₂_self, he, mul_one, Nat.cast_sub hq, Nat.cast_one]

private theorem factor_lift (large : Bool) (a b l : FqSubfield p 1 m)
    (x : Fin 6 → FqSubfield p 1 m) :
    factor large (liftFq a) (liftFq b) (liftFq l) x =
    (geom (p^m) (liftFq (x 0 * x 3)) (liftFq a) - 1) *
    (geom (p^m) (liftFq (if large then x 1 * x 4 else x 4)) (liftFq b) - 1) *
    (geom (p^m) (liftFq (if large then x 2 * x 5 else x 1 * x 2 * x 5))
      (liftFq (if large then l * (x 3 * x 4) else l * x 3)) - 1) := by
  cases large <;> simp only [factor, Bool.false_eq_true, ite_false, ite_true, liftFq_mul] <;> rfl

variable {large : Bool} {a b l : FqSubfield p 1 m}

theorem factor_zero (hm : 1 ≤ m) {x : Fin 6 → FqSubfield p 1 m}
    (hx : ¬ live large a b l x) :
    factor large (liftFq a) (liftFq b) (liftFq l) x = 0 := by
  rw [factor_lift]
  by_cases h₁ : x 0 * x 3 = a
  · by_cases h₂ : (if large then x 1 * x 4 else x 4) = b
    · have h₃ : (if large then x 2 * x 5 else x 1 * x 2 * x 5) ≠
          (if large then l * (x 3 * x 4) else l * x 3) :=
        fun he => hx ⟨h₁,h₂,he⟩
      rw [geom_diff hm h₃, mul_zero]
    · rw [geom_diff hm h₂, mul_zero, zero_mul]
  · rw [geom_diff hm h₁, zero_mul, zero_mul]

theorem factor_live (hm : 1 ≤ m) (ha : a ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0)
    (hd : large = false → b = 1) {x : Fin 6 → FqSubfield p 1 m}
    (hx : live large a b l x) :
    factor large (liftFq a) (liftFq b) (liftFq l) x = ((p^m-1:ℕ) : ℂ_[p])^3 := by
  have hn := hx.nonzero ha hb hl hd
  have hr : (if large then l * (x 3 * x 4) else l * x 3) ≠ 0 := by
    split
    · exact mul_ne_zero hl (mul_ne_zero (hn 3) (hn 4))
    · exact mul_ne_zero hl (hn 3)
  rw [factor_lift, hx.1, hx.2.1, hx.2.2, geom_same hm ha, geom_same hm hb, geom_same hm hr]
  ring

theorem sum_factor (hm : 1 ≤ m) (ha : a ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0)
    (hd : large = false → b = 1) (ψ : AddChar (FqSubfield p 1 m) ℂ_[p]) :
    (∑ x : Fin 6 → FqSubfield p 1 m, weights x * ψ (pot large x) *
      factor large (liftFq a) (liftFq b) (liftFq l) x) =
      ((p^m-1:ℕ) : ℂ_[p])^3 * S ψ a (if large then b else 0) (l * (a * b)) := by
  rw [← sum_live ha hb hl hd]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : live large a b l x
  · have hw : weights x = 1 :=
      prod_eq_one fun i _ => ite_eq_right (hx.nonzero ha hb hl hd i)
    rw [ite_eq_left hx, hw, one_mul, factor_live hm ha hb hl hd hx, mul_comm]
  · rw [ite_eq_right hx, factor_zero hm hx, mul_zero]

end Dwork.FKM.Tr

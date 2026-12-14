import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LocalDefs

/-! Invertibility of the midpoint change of variables for odd prime moduli. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

variable {q : ℕ}

theorem mid_comm (x y : ZMod q) : mid x y = mid y x := by
  unfold mid
  rw [add_comm x y]

theorem two_mul_half (hp : q.Prime) (hq : 2 < q) :
    2 * (((q+1)/2 : ℕ) : ZMod q) = 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hq.ne'
  have h : 2 * ((q+1)/2) = q+1 := by omega
  have ht := congrArg (Nat.cast : ℕ → ZMod q) h
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self,
    Nat.cast_one, zero_add] using ht

theorem double_bijective (hp : q.Prime) (hq : 2 < q) :
    Function.Bijective (fun x : ZMod q => 2*x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x => (((q+1)/2 : ℕ) : ZMod q)*x, ?_, ?_⟩
  · intro x
    dsimp
    rw [← mul_assoc, mul_comm _ (2 : ZMod q), two_mul_half hp hq, one_mul]
  · intro x
    dsimp
    rw [← mul_assoc, two_mul_half hp hq, one_mul]

theorem mid_add_sub (hp : q.Prime) (hq : 2 < q) (z d : ZMod q) :
    mid (z+d) (z-d) = z := by
  unfold mid
  rw [show z + d + (z - d) = z * 2 by ring, mul_assoc, two_mul_half hp hq, mul_one]

theorem two_mul_mid (hp : q.Prime) (hq : 2 < q) (x y : ZMod q) :
    2 * mid x y = x + y := by
  unfold mid
  rw [mul_left_comm, two_mul_half hp hq, mul_one]

variable [NeZero q]

theorem expect_pair_add_sub (hp : q.Prime) (hq : 2 < q) (f : ZMod q → ZMod q → ℂ) :
    (𝔼 z, 𝔼 d, f (z+d) (z-d)) = 𝔼 x, 𝔼 y, f x y := by
  let e : (ZMod q × ZMod q) ≃ (ZMod q × ZMod q) :=
    { toFun := fun p => (p.1 + p.2, p.1 - p.2)
      invFun := fun p => (mid p.1 p.2, p.1 - mid p.1 p.2)
      left_inv := by
        rintro ⟨z,d⟩
        simp only [mid_add_sub hp hq, add_sub_cancel_left]
      right_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext
        · exact add_sub_cancel _ _
        · dsimp only
          rw [show mid x y - (x - mid x y) = 2 * mid x y - x by ring,
            two_mul_mid hp hq, add_sub_cancel_left] }
  rw [← expect_product', ← expect_product' univ univ f, univ_product_univ]
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

end ShortAP

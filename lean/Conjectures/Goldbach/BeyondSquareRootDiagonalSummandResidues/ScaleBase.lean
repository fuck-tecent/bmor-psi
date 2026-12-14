import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleDefs
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScaleError

/- All box lengths are chosen before the main primorial. The short lengths
are obtained by two integer divisions. Their products with the corresponding
steps stay comparable to the length of the W-tricked interval. -/
namespace GBDiag.Parameter

open Finset Filter GreenTao

theorem h_lower (w J : ℕ) :
    ∀ᶠ m : ℕ in atTop, J * m ^ 4 ≤ H w m := by
  filter_upwards [eventually_ge_atTop (J * gtW w)] with m hm
  apply (Nat.le_div_iff_mul_le (TZPS.primorial_pos w)).mpr
  change J * m ^ 4 * gtW w ≤ 2 * m ^ 5
  calc
    _ = (J * gtW w) * m ^ 4 := by ring
    _ ≤ m * m ^ 4 := Nat.mul_le_mul_right _ hm
    _ ≤ 2 * m ^ 5 := by rw [← pow_succ']; exact Nat.le_mul_of_pos_left _ (by decide)

theorem ry (w m : ℕ) (hm : 1 ≤ m) (h : R m ≤ H w m) :
    H w m ≤ Y w m * R m ∧ Y w m * R m ≤ 4 * H w m := by
  have hr : 0 < R m := pow_pos hm _
  have h₁ := Nat.div_mul_le_self (H w m) (R m)
  have h₂ := Nat.mod_add_div (H w m) (R m)
  have h₃ := Nat.mod_lt (H w m) hr
  rw [Nat.mul_comm (R m)] at h₂
  unfold Y
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  omega

theorem y_bounds (w B : ℕ) (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop, m ≤ Y w m / B ∧ 2 * Y w m ≤ m ^ 6 ∧
      Y w m ≤ 8 * m ^ 2 ∧ R m ≤ H w m := by
  filter_upwards [h_lower w B, eventually_ge_atTop 16] with m hl hm
  have hm1 : 1 ≤ m := by omega
  have hr : 0 < R m := pow_pos hm1 _
  have h : R m ≤ H w m :=
    (Nat.pow_le_pow_right hm1 (show 3 ≤ 4 by decide)).trans
      ((Nat.le_mul_of_pos_left _ hB).trans hl)
  have hp := ry w m hm1 h
  have hx : H w m ≤ 2 * m ^ 5 := Nat.div_le_self _ _
  have hsmall : m * B ≤ Y w m := by
    apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ = B * m ^ 4 := by unfold R; ring
      _ ≤ H w m := hl
      _ ≤ _ := hp.1
  have hbig : Y w m ≤ 8 * m ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ ≤ 4 * H w m := hp.2
      _ ≤ 4 * (2 * m ^ 5) := Nat.mul_le_mul_left _ hx
      _ = _ := by unfold R; ring
  refine ⟨(Nat.le_div_iff_mul_le hB).mpr hsmall, ?_, hbig, h⟩
  calc
    _ ≤ 2 * (8 * m ^ 2) := Nat.mul_le_mul_left _ hbig
    _ = 16 * m ^ 2 := by ring
    _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm
    _ = m ^ 3 := (pow_succ' m 2).symm
    _ ≤ _ := Nat.pow_le_pow_right hm1 (by decide)

theorem short_bounds (w C K B : ℕ) (hC : 0 < C) (hK : 0 < K) (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop,
      m ≤ R m / (C * K) ∧ R m / (C * K) ≤ m ^ 6 ∧
      4 * C * (2 * Y w m) * B ≤ R m / (C * K) ∧
      R m ≤ 2 * (C * K) * (R m / (C * K)) := by
  filter_upwards [y_bounds w B hB, eventually_ge_atTop (64 * C * B * (C * K)),
    eventually_ge_atTop (C * K), eventually_ge_atTop 1] with m hy hm hu hm1
  have hU := Nat.mul_pos hC hK
  have hp : m ≤ R m / (C * K) := by
    apply (Nat.le_div_iff_mul_le hU).mpr
    exact (Nat.mul_le_mul_left m hu).trans (by
      rw [← sq]; exact Nat.pow_le_pow_right hm1 (by decide))
  refine ⟨hp, (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right hm1 (by decide)), ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le hU).mpr
    calc
      _ ≤ 4 * C * (2 * (8 * m ^ 2)) * B * (C * K) := by
        gcongr; exact hy.2.2.1
      _ = (64 * C * B * (C * K)) * m ^ 2 := by ring
      _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm
      _ = R m := (pow_succ' m 2).symm
  · have hmod := Nat.mod_lt (R m) hU
    have he := Nat.mod_add_div (R m) (C * K)
    have hle := Nat.le_mul_of_pos_right (C * K) (hm1.trans hp)
    rw [Nat.mul_assoc]; omega

end GBDiag.Parameter

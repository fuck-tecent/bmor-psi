import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleSwap
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentDefs

/- Each pass replaces one direction while leaving the two other differences
untouched. In particular, no ratio H / M is paid when passing to a new row. -/
namespace GBDiag.Schedule
open Finset
open scoped BigOperators
noncomputable section

def front (j a b C B Z Y P Q H N : ℕ) (f : ℤ → ℝ) : ℝ :=
  𝔼 s ∈ space Z Y P Q, 𝔼 i ∈ band B,
    Bessel.row H N (k j C s i) (fun x => quad f x (u j a s) (v j b s))

def back (j a b Z Y P Q H M L : ℕ) (f : ℤ → ℝ) : ℝ :=
  𝔼 s ∈ space Z Y P Q,
    Bessel.row H M L (fun x => quad f x (u j a s) (v j b s))

theorem front_eq (j a b C B Z Y P Q H N : ℕ) (f : ℤ → ℝ) :
    front j a b C B Z Y P Q H N f =
      𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, 𝔼 i ∈ band B, tile H P Q N f
        (a * (if j = 1 then 1 else h)) (b * (if j = 3 then g else 1))
        (C * ((i:ℤ) * (if j = 3 then h else 1) + g)) := by
  rw [front, expect_space]
  simp_rw [expect_comm (seg Q) (band B), expect_comm (seg P) (band B)]
  rfl

theorem back_eq (j a b Z Y P Q H M L : ℕ) (f : ℤ → ℝ) :
    back j a b Z Y P Q H M L f =
      𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, tile H P Q M f
        (a * (if j = 1 then 1 else h)) (b * (if j = 3 then g else 1)) L := by
  rw [back, expect_space]
  rfl

variable {B W₀ A Y H : ℕ} {f : ℤ → ℝ}

theorem entry (hf : ∀ x ∉ seg H, f x = 0) (hA : ∀ d ∈ band B, d ∣ A)
    (W₀ Y N₁ N₂ : ℕ) :
    cubeAv B Y W₀ A N₁ N₂ H f ≤
      front 3 (A*W₀) W₀ W₀ B (Y/B) Y N₁ N₂ H N₂ f := by
  rw [cubeAv, front_eq]
  simp_rw [expect_comm (rad Y) (band B), expect_comm (rad (Y/B)) (band B)]
  refine expect_le_expect fun d hd => expect_le_expect fun h _ => expect_le_expect fun g _ => ?_
  have he : (d:ℤ) * (↑(A/d) : ℤ) = A := by exact_mod_cast Nat.mul_div_cancel' (hA d hd)
  by_cases hn : nondeg ((d:ℤ) * h) g
  · simp only [ite_true]
    rw [← tile_neg]
    unfold tile mean
    refine le_of_eq (expect_congr rfl fun x _ => expect_congr rfl fun x' _ =>
      expect_congr rfl fun y _ => expect_congr rfl fun y' _ =>
        expect_congr rfl fun z _ => expect_congr rfl fun z' _ => ?_)
    simp only [show 3 ≠ (1:ℕ) by decide, ite_false, Nat.cast_mul]
    rw [ite_eq_left hn]
    rw [← he]
    congr 1 <;> ring
  · simp only [hn, ite_false, expect_const_zero]
    exact tile_nonneg hf _ _ _ _ _ _

theorem link₂ (hf : ∀ x ∉ seg H, f x = 0) (hB : 0 < B) (hY : 2*B ≤ Y)
    (A W₀ N₁ N₂ M₃ L₃ : ℕ) :
    back 3 (A*W₀) W₀ (Y/B) Y N₁ N₂ H M₃ L₃ f ≤
      2 * front 2 (A*W₀) L₃ W₀ B (Y/B) (2*Y) N₁ M₃ H N₂ f := by
  rw [back_eq, front_eq, mul_expect]
  refine expect_le_expect fun h _ => ?_
  simp only [show (3:ℕ) ≠ 1 by decide, show (2:ℕ) ≠ 1 by decide,
    show (2:ℕ) ≠ 3 by decide, ite_false, ite_true, mul_one]
  simp_rw [tile_swap H N₁ N₂]
  exact broaden hB hY (fun g => tile H N₁ M₃ N₂ f (((A*W₀:ℕ):ℤ) * h) L₃ (W₀*g))
    (fun _ => tile_nonneg hf _ _ _ _ _ _)

theorem link₁ (hf : ∀ x ∉ seg H, f x = 0) (hB : 0 < B) (hY : 2*B ≤ Y/B)
    (A W₀ N₁ M₂ M₃ L₂ L₃ : ℕ) :
    back 2 (A*W₀) L₃ (Y/B) (2*Y) N₁ M₃ H M₂ L₂ f ≤
      2 * front 1 L₂ L₃ (A*W₀) B (Y/B) (2*(Y/B)) M₂ M₃ H N₁ f := by
  rw [back_eq, front_eq]
  simp only [show (2:ℕ) ≠ 1 by decide, show (2:ℕ) ≠ 3 by decide,
    show (1:ℕ) ≠ 3 by decide, ite_false, ite_true, mul_one, expect_const (rad_ne _)]
  simp_rw [tile_reverse H N₁ M₃ M₂]
  exact broaden hB hY (fun h => tile H M₂ M₃ N₁ f L₂ L₃ (((A*W₀:ℕ):ℤ) * h))
    (fun _ => tile_nonneg hf _ _ _ _ _ _)

theorem finish (Z Y H M₁ M₂ M₃ L₁ L₂ L₃ : ℕ) (f : ℤ → ℝ) :
    back 1 L₂ L₃ Z Y M₂ M₃ H M₁ L₁ f =
      Fejer L₁ M₁ (fun u => Fejer L₂ M₂ (fun v => Fejer L₃ M₃ (cube H f u v))) := by
  rw [back_eq]
  simp only [show (1:ℕ) ≠ 3 by decide, ite_false, ite_true, mul_one, expect_const (rad_ne _)]
  rw [tile_reverse, tile_swap]
  rfl

end
end GBDiag.Schedule

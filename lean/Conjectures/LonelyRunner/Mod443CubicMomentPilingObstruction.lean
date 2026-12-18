import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/- Source for the problem and initial pile:
https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-mod443-cubic-moment-piling-obstruction
Our variant shifts the first start by -12. Its uncovered residue 11 and
moments (270,489,1026) are evaluated below by the kernel.
No claim is made about the general covering problem. -/

namespace Pile16

private def r (i : Fin 12) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 7
  | 2 => 9
  | 3 => 10
  | 4 => 11
  | 5 => 12
  | 6 => 13
  | 7 => 16
  | 8 => 17
  | 9 => 19
  | 10 => 23
  | _ => 29

private def t (i : Fin 12) : Fin 443 :=
  match i.val with
  | 0 => 411
  | 1 => 431
  | 2 => 435
  | 3 => 427
  | 4 => 433
  | 5 => 415
  | 6 => 435
  | 7 => 439
  | 8 => 430
  | 9 => 435
  | 10 => 439
  | _ => 439


private def mult (x : Fin 443) : ℕ :=
  (Finset.univ.filter (fun i : Fin 12 => (r i * x.val + 443 - (t i).val) % 443 < 43)).card

private def U (k : ℕ) : ℕ := ∑ x : Fin 443, (mult x).choose k


private theorem inj : ∀ i j : Fin 12, r i = r j → i = j := by decide +kernel
private theorem rng : ∀ i : Fin 12, 1 ≤ r i ∧ r i ≤ 221 := by decide +kernel
private theorem nd : ∀ i j : Fin 12, i ≠ j →
    (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0 := by decide +kernel

private theorem hole : mult 11 = 0 := by decide +kernel
private theorem u2 : U 2 = 270 := by decide +kernel

private theorem u3 : U 3 = 489 := by decide +kernel
private theorem u4 : U 4 = 1026 := by decide +kernel

private theorem cubic (k : ℕ) :
    4 * k * 270 ≤ 2 * 270 + 6 * 489 + 73 * k * (k + 1) := by
  zify
  nlinarith [sq_nonneg (146 * (k : ℤ) - 1007)]

end Pile16

open Pile16

theorem Conjectures.LonelyRunner.Mod443CubicMomentPilingObstruction : (by
  classical
  exact
    ∃ (r : Fin 12 → ℕ) (t : Fin 12 → Fin 443),
      Function.Injective r ∧
      (∀ i : Fin 12, 1 ≤ r i ∧ r i ≤ 221) ∧
      (∀ i j : Fin 12, i ≠ j → (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0) ∧
      let mult : Fin 443 → ℕ := fun x =>
        (Finset.univ.filter (fun i : Fin 12 => (r i * x.val + 443 - (t i).val) % 443 < 43)).card
      let U : ℕ → ℕ := fun k => ∑ x : Fin 443, (mult x).choose k
      (∃ x : Fin 443, mult x = 0) ∧
      (73 ≤ U 2 ∧ U 2 ≤ 438) ∧
      (∀ k : ℕ, 4 * k * U 2 ≤ 2 * U 2 + 6 * U 3 + 73 * k * (k + 1)) ∧
      (8 * U 3 + 1460 < 15 * U 2 + 2 * U 4)) := by
  classical
  refine ⟨r,t,fun {_ _} h => inj _ _ h, rng, nd, ?_⟩
  intro mult' U'
  have hU : U' = U := rfl
  have hm : mult' = mult := rfl
  rw [hU, hm, u2, u3, u4]
  exact ⟨⟨11, hole⟩, by decide, cubic, by decide⟩

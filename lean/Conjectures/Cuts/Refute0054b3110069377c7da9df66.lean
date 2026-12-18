import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Counterexample volume: Robert Smith (2026), as reported at
https://mathdiscoveries.org/results/integral-box-uniqueness-refutation
The following proof is independently written. A strict improvement forces
both smaller sides below 2578. Check their short divisor list, with the
third side fixed by integer division. -/

namespace Box16
open Finset
private def D : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 26, 30, 33, 35, 39, 42, 49, 55, 65, 66, 70, 77, 78, 91, 98, 105, 110, 130, 143, 147, 154, 165, 169, 182, 195, 210, 231, 245, 273, 286, 294, 330, 338, 343, 385, 390, 429, 455, 462, 490, 507, 539, 546, 637, 686, 715, 735, 770, 845, 858, 910, 1001, 1014, 1029, 1078, 1155, 1183, 1274, 1365, 1430, 1470, 1617, 1690, 1715, 1859, 1911, 2002, 2058, 2145, 2197, 2310, 2366, 2535]
private theorem divisors :
    (List.range 2578).all (fun x => decide (3232819590 % x ≠ 0 ∨ x ∈ D)) = true := by
  decide +kernel

private theorem checked : D.all (fun x => D.all (fun y =>
    decide (3232819590 % (x*y) ≠ 0 ∨
       6644911 ≤ x*y + (x+y)*(3232819590 / (x*y))))) = true := by
  decide +kernel

private theorem small (x : ℕ) (hx : x < 2578) (hd : x ∣ 3232819590) : x ∈ D := by
  have h := List.all_eq_true.mp divisors x (List.mem_range.mpr hx)
  exact (of_decide_eq_true h).resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd hd))

private theorem lower (x y z : ℕ) (hp : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (vol : x * y * z = 3232819590) : 6644911 ≤ y*z + x*z + x*y := by
  by_contra! lt
  have b : y < 2578 := by
    by_contra! h
    have h' := Nat.mul_le_mul h (h.trans hyz)
    omega
  have dx : x ∣ 3232819590 := ⟨y*z, by rw [← mul_assoc, vol]⟩
  have dy : y ∣ 3232819590 := ⟨x*z, by rw [← mul_assoc, mul_comm y x, vol]⟩
  have dxy : x*y ∣ 3232819590 := ⟨z, vol.symm⟩
  have h := List.all_eq_true.mp checked x (small x (hxy.trans_lt b) dx)
  have h' := of_decide_eq_true (List.all_eq_true.mp h y (small y b dy))
  have hh := h'.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd dxy))
  have e : 3232819590 / (x*y) = z := by
    rw [← vol, Nat.mul_div_cancel_left _ (Nat.mul_pos hp (hp.trans_le hxy))]
  rw [e, add_mul] at hh
  omega

private theorem area (x : Fin 3 → ℕ) :
    (∑ i : Fin 3, ∏ j ∈ univ.erase i, x j) = x 1 * x 2 + x 0 * x 2 + x 0 * x 1 := by
  rw [Fin.sum_univ_three, show (univ : Finset (Fin 3)).erase 0 = {1,2} by decide,
    show (univ : Finset (Fin 3)).erase 1 = {0,2} by decide,
    show (univ : Finset (Fin 3)).erase 2 = {0,1} by decide]
  simp

private abbrev R := Fin 3 → Fin (3232819590+1)

private def opt (x : R) : Prop :=
  (∀ i, 0 < (x i).val) ∧ Monotone x ∧ (∏ i, (x i).val) = 3232819590

private def score (x : R) : ℕ := ∑ i, ∏ j ∈ univ.erase i, (x j).val

private theorem bound (x : R) (hx : opt x) : 6644911 ≤ score x := by
  obtain ⟨pos,inc,prod⟩ := hx
  rw [score, area (fun i => (x i).val)]
  apply lower _ _ _ (pos 0) (inc (by decide : (0:Fin 3) ≤ 1)) (inc (by decide : (1:Fin 3) ≤ 2))
  rw [Fin.prod_univ_three] at prod
  simpa only [mul_assoc] using prod

private def left : R := fun i => if i = 0 then 1183 else if i = 1 then 1617 else 1690
private def right : R := fun i => if i = 0 then 1274 else if i = 1 then 1365 else 1859

private theorem left_ok : opt left := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i j hij; exact (by decide +kernel : ∀ i j, i ≤ j → left i ≤ left j) i j hij
  · rw [Fin.prod_univ_three]
    decide +kernel

private theorem right_ok : opt right := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i j hij; exact (by decide +kernel : ∀ i j, i ≤ j → right i ≤ right j) i j hij
  · rw [Fin.prod_univ_three]
    decide +kernel

private theorem score_left : score left = 6644911 := by
  rw [score, area (fun i => (left i).val)]
  decide +kernel

private theorem score_right : score right = 6644911 := by
  rw [score, area (fun i => (right i).val)]
  decide +kernel

private theorem different : left 0 ≠ right 0 := by decide +kernel

end Box16

open Box16

theorem Conjectures.Cuts.Refute0054b3110069377c7da9df66 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → let V := Fin k → Fin (n+1)
    let ok := fun x : V => (∀ i, 0 < (x i).val) ∧ Monotone x ∧ (∏ i, (x i).val)=n
    let S := fun x : V => ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (x j).val
    ∃! x : V, ok x ∧ ∀ y : V, ok y → S x ≤ S y) := by
  intro h
  obtain ⟨u, _, unique⟩ := h 3232819590 (by decide) 3 (by decide)
  have hl : left = u := unique left ⟨left_ok, fun y hy => score_left.trans_le (bound y hy)⟩
  have hr : right = u := unique right ⟨right_ok, fun y hy => score_right.trans_le (bound y hy)⟩
  exact different (congrFun (hl.trans hr.symm) 0)

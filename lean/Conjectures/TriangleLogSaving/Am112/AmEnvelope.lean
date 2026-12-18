import Conjectures.TriangleLogSaving.Am112.AmCut
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.MeasurableSpace.Basic
namespace PairBudget
open Finset
noncomputable section

theorem all_finite_bound {C x T : ℝ} (hC : 0 < C)
    (hc : ∀ N H : ℕ, 1 ≤ H → H ≤ N →
      (∑ h ∈ Icc 1 H, ∑ n ∈ Icc 1 N,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h)) ≤
       C * (N:ℝ) * H)
    (hT : 3 ≤ T) (hTx : T ≤ x) (S : Finset (ℕ × ℕ)) :
    (∑ p ∈ S, bWeight x T p) ≤ 3240000*C*x^2/T := by
  classical
  have hx : 0 < x := by linarith
  have ht0 : 0 < T := by linarith
  let X := ⌈x⌉₊
  let N (j : ℕ) := 2^j*X
  let A := 90000*C*(X:ℝ)^2/T
  let F (j : ℕ) := ∑ p ∈ S.filter (fun p => p.1 ≤ N j), bWeight x T p
  let G (j : ℕ) := ∑ p ∈ S.filter (fun p => N j < p.1 ∧ p.1 ≤ N (j+1)), bWeight x T p
  have hX : x ≤ (X:ℝ) := Nat.le_ceil x
  have hX1 : 1 ≤ X := by
    have h : 1 ≤ (X:ℝ) := by linarith
    exact_mod_cast h
  have hX2 : (X:ℝ) ≤ 2*x := by
    have h := Nat.ceil_lt_add_one hx.le
    change (X:ℝ) < x+1 at h
    linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hbase : F 0 ≤ A := by
    have h0 := cut_bound (x:=x) (B:=1) hx hT hC zero_le_one hc X
      (S.filter (fun p => p.1 ≤ N 0))
      (by intro p hp; simpa [N] using (mem_filter.mp hp).2)
      (by intro p _ _; exact (mul_le_mul (amp_unit hx _) (amp_unit hx _)
        (amp_nonneg hx.le _) zero_le_one).trans_eq (by norm_num))
    simpa [F,A] using h0
  have hstep (j : ℕ) : F (j+1) = F j + G j := by
    have hj : N j ≤ N (j+1) := by
      unfold N
      rw [pow_succ]
      exact Nat.mul_le_mul_right X (by omega)
    unfold F G
    rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p.1 ≤ N j
    · have h' := h.trans hj
      simp [h,h',Nat.not_lt.mpr h]
    · by_cases h' : p.1 ≤ N (j+1)
      · simp [h,h',Nat.lt_of_not_ge h]
      · simp [h,h']
  have hblock (j : ℕ) : G j ≤ 4*A/(2:ℝ)^j := by
    have hh := cut_bound (x:=x) (B:=1/((2:ℝ)^j)^3) hx hT hC (by positivity) hc (N (j+1))
      (S.filter (fun p => N j < p.1 ∧ p.1 ≤ N (j+1)))
      (by intro p hp; exact (mem_filter.mp hp).2.2)
      (by
        intro p hp hnear
        exact amp_pair_tail hx hX (show 2^j*X < p.1 from (mem_filter.mp hp).2.1)
          hnear.2.1.le)
    refine hh.trans_eq ?_
    unfold A N
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hF (j : ℕ) : F j ≤ A*(9-8/(2:ℝ)^j) := by
    induction j with
    | zero => simpa only [pow_zero,div_one,show (9:ℝ)-8=1 by norm_num,mul_one] using hbase
    | succ j ih =>
      rw [hstep]
      calc
        _ ≤ A*(9-8/(2:ℝ)^j) + 4*A/(2:ℝ)^j := add_le_add ih (hblock j)
        _ = _ := by rw [pow_succ]; field_simp; ring
  let J := S.sup Prod.fst
  have hJ : ∀ p ∈ S, p.1 ≤ N J := by
    intro p hp
    calc
      p.1 ≤ J := le_sup (f:=Prod.fst) hp
      _ ≤ 2^J := Nat.lt_two_pow_self.le
      _ ≤ N J := by simpa only [N,mul_one] using Nat.mul_le_mul_left (2^J) hX1
  have hS : S.filter (fun p => p.1 ≤ N J) = S := filter_true_of_mem hJ
  have hFS : F J = ∑ p ∈ S, bWeight x T p := by unfold F; rw [hS]
  rw [←hFS]
  calc
    _ ≤ A*(9-8/(2:ℝ)^J) := hF J
    _ ≤ A*9 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hA
    _ = (810000*C)*(X:ℝ)^2/T := by unfold A; ring
    _ ≤ (810000*C)*(2*x)^2/T := by gcongr
    _ = _ := by ring

theorem envelope_content (hg : ShiftGood) : ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 3 ≤ T → T ≤ x →
    Summable (bWeight x T) ∧ T*(∑' p, bWeight x T p) ≤ C*x^2 := by
  obtain ⟨C,hC,hc⟩ := hg
  refine ⟨3240000*C,by positivity,?_⟩
  intro x T hT hTx
  have hx : 0 ≤ x := by linarith
  have ht0 : 0 < T := by linarith
  have hu := all_finite_bound hC hc hT hTx
  have hnn := bWeight_nonneg (T:=T) hx
  refine ⟨summable_of_sum_le hnn hu,?_⟩
  have hb := Real.tsum_le_of_sum_le hnn hu
  simpa only [mul_comm T] using (le_div_iff₀ ht0).mp hb

end
end PairBudget

theorem PairBudget.envelope (hg : PairBudget.ShiftGood) : (
open MeasureTheory in
open scoped Classical in
let a := fun (x : ℝ) (n : ℕ) =>
 ArithmeticFunction.vonMangoldt n * min (Real.sqrt (n/x)) ((x/n)*Real.sqrt (x/n))

∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 3 ≤ T → T ≤ x →
 let b := fun p : ℕ × ℕ =>
   if 1 ≤ p.1 ∧ p.1 < p.2 ∧ T*Real.log ((p.2:ℝ)/p.1) ≤ 2*Real.pi
   then a x p.1*a x p.2 else 0
 Summable b ∧ T*(∑' p, b p) ≤ C*x^2
) := by
  classical
  have hex (x T : ℝ) : PairBudget.bWeight x T = fun p : ℕ × ℕ =>
      if 1 ≤ p.1 ∧ p.1 < p.2 ∧ T * Real.log ((p.2:ℝ)/p.1) ≤ 2*Real.pi then
        (ArithmeticFunction.vonMangoldt p.1 * min (Real.sqrt (p.1/x)) ((x/p.1)*Real.sqrt (x/p.1))) *
          (ArithmeticFunction.vonMangoldt p.2 * min (Real.sqrt (p.2/x)) ((x/p.2)*Real.sqrt (x/p.2)))
      else 0 := by
    funext p
    by_cases hp : 1 ≤ p.1 ∧ p.1 < p.2 ∧ T * Real.log ((p.2:ℝ)/p.1) ≤ 2*Real.pi <;>
      simp [PairBudget.bWeight,PairBudget.closePair,PairBudget.aWeight,PairBudget.amp,hp]
  simpa only [hex] using PairBudget.envelope_content hg

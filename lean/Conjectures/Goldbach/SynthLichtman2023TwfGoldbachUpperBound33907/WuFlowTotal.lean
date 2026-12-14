import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowDrop
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowPay
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTail
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuBridgeDebit
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackIntegral
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealAccount

/-!
SPDX-License-Identifier: Apache-2.0

Account for all stopping costs. After lengths zero through three, the
remaining terms alternate between the two proved integral bounds.
There is one more even length than odd length in this particular tree.
-/
noncomputable section
namespace WuChen.Flow
open Finset Filter WuChen.Tree Mesh

theorem split_fees (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range (2*m+5), f j) =
      (∑ j ∈ range 4, f j) + ((∑ k ∈ range (m+1), f (2*k+4)) +
        ∑ k ∈ range m, f (2*k+5)) := by
  induction m with
  | zero =>
    rw [show 2*0+5 = (4:ℕ)+1 by decide,sum_range_succ]
    simp
  | succ m ih =>
    rw [show 2*(m+1)+5 = 2*m+5+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (n := m+1),sum_range_succ (n := m) (f := fun k => f (2*k+5)),
      show 2*(m+1)+4 = 2*m+5+1 by omega]
    ring

theorem sum_cap (m : ℕ) {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ k, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, f n k ≤ g k + δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∑ k ∈ range m, f n k ≤ (∑ k ∈ range m, g k) + ε := by
  have ht : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range m, f n k ≤ g k + ε / (m+1:ℝ) :=
    (eventually_all_finset _).mpr fun k _ => hf k _ (by positivity)
  filter_upwards [ht] with n hn
  refine (sum_le_sum hn).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add le_rfl
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
  linarith only [hε]

theorem fee_cap (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∑ j ∈ range (2*m+5), debit n j ≤
      59/10000 + 1038/100000 + 3*ε := by
  obtain ⟨G,H,hp,hb⟩ := Tail.tail_bound_layers
  have hd := sum_cap (m+1) (f := fun n k => debit n (2*k+4)) (g := Tail.dropLayer)
    (fun k _ hδ => debit_drop k hδ) hε
  have ht := sum_cap m (f := fun n k => debit n (2*k+5)) (g := Tail.payLayer G H)
    (fun k _ hδ => debit_pay hp k hδ) hε
  filter_upwards [Pack.Grid.bridge ε hε,hd,ht] with n h₁ h₂ h₃
  rw [split_fees]
  have h₀ := (debit_four n).trans h₁
  linarith only [h₀,Pack.Grid.total_integral,h₂,h₃,hb (m+1) m]

theorem account_bound : ∀ᶠ n : ℕ in atTop, account n (wt n) ideal ≤ 65918/10000 := by
  have h : (0:ℝ) < 1/40000 := by norm_num
  have he : 2*362+5 = (729:ℕ) := by decide
  have hf := fee_cap 362 h
  rw [he] at hf
  filter_upwards [ideal_account h,hf] with n hi hb
  exact hi.trans ((add_le_add (add_le_add le_rfl hb) le_rfl).trans (by norm_num))

end WuChen.Flow
end

import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowPayBase
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowCap
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowKernel

/-!
SPDX-License-Identifier: Apache-2.0

Pass from the two sums of low correction prices to their respective
integrals, and then combine the finitely many intervals. Original
proof by Tazocin with Codex assistance.
-/

noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh Filter Finset
open scoped Classical

private theorem payLevel_cap {r i : ℕ} {c ε : ℝ} (k : ℕ)
    (hr : r ≤ 1) (hi : 13 ≤ i) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, payLevel n r (2*k+5) i c ≤
      (∫ u in Tail.point 200 2 i..Tail.point 200 2 (i+1),
        Tail.backLayer r k u / (u - 1 + r) * c) + ε := by
  have ha := Tail.point_mono 200 2 hi
  exact layer_limsup (j := 2*k+5) (l := 2*k+6) (q := backed) (S := payTags i)
    (B := fun _ => c) (f := Tail.backLayer r k)
    (by omega) hr (Tail.point_le 200 2 i) (Tail.point_mono 200 2 (Nat.le_succ i))
    ⟨continuousOn_const,fun _ _ => hc⟩ (fun _ _ _ _ _ => le_rfl)
    ((Tail.backLayer_regular r k).restrict ha)
    (fun n _ hu => dist_back (n := n) (k := k) hr (ha.trans hu))
    (fun _ _ _ _ => Finset.filter_subset _ _)
    (fun _ _ _ _ _ ht => (Finset.mem_filter.mp ht).2.1)
    (fun _ _ _ _ _ ht => (Finset.mem_filter.mp ht).2.2.1)
    (fun _ _ _ _ _ ht => (Finset.mem_filter.mp ht).2.2.2.le) hε

private theorem payRow_cap {i : ℕ} {g c ε : ℝ} (k : ℕ) (hi : 13 ≤ i)
    (p : Tail.Price (Tail.point 200 2 i) g c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (layer n (wt n) (2*k+5) fun xs => payRow n i xs g c) ≤
        Tail.payLayerCell g c k i + ε := by
  have hδ : 0 < ε / 12 := by positivity
  filter_upwards [payLevel_cap k (Nat.zero_le 1) hi
    (add_nonneg p.intercept (by norm_num : (0 : ℝ) ≤ 1/400)) hδ,
    payLevel_cap k (le_refl 1) hi p.slope hδ] with n h₀ h₁
  simp only [Nat.cast_zero, add_zero] at h₀
  simp only [Nat.cast_one, sub_add_cancel] at h₁
  rw [payLevel_eq, Tail.payLayerCell, D]
  linarith only [h₀,h₁,hε]

theorem debit_pay {G H : ℕ → ℝ}
    (hp : ∀ i, 13 ≤ i → i < 100 → Tail.Price (Tail.point 200 2 i) (G i) (H i))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, debit n (2*k+5) ≤ Tail.payLayer G H k + ε := by
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Ico 13 100,
      (layer n (wt n) (2*k+5) fun xs => payRow n i xs (G i) (H i)) ≤
        Tail.payLayerCell (G i) (H i) k i + ε/87 := by
    refine (eventually_all_finset _).mpr ?_
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact payRow_cap k hl (hp i hl hu) (by positivity)
  filter_upwards [hall] with n hn
  refine (debit_pay_le hp n k).trans ((sum_le_sum hn).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico, Tail.payLayer]
  apply add_le_add le_rfl
  rw [show (((100:ℕ)-13 : ℕ):ℝ) = 87 by norm_num]
  linarith only [hε]

end WuChen.Flow
end

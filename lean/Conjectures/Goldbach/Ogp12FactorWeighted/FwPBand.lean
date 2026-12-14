import Conjectures.Goldbach.Ogp12FiWeighted.Kernels

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
noncomputable section

lemma fwWalk_card {m n : ℕ} (k : ℤ) :
    (univ.filter fun f : Fin (m+1) → Fin n => walk f = k).card ≤ n^m := by
  let tail := fun f : Fin (m+1) → Fin n => fun i : Fin m => f i.succ
  have hs (f : Fin (m+1) → Fin n) :
      walk f = ((f 0).val:ℤ) + walk (tail f) := Fin.sum_univ_succ _
  rw [← show Fintype.card (Fin m → Fin n) = n^m by simp [Fintype.card_fun],← card_univ]
  refine card_le_card_of_injOn tail (fun _ _ => mem_univ _) ?_
  intro f hf g hg e
  have he := (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
  rw [hs,hs,e] at he
  funext i
  refine Fin.cases ?_ (fun j => congrFun e j) i
  exact Fin.ext (Int.ofNat_injective (add_right_cancel he))

lemma fwBox_norm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℤ) : ‖boxPower m n k‖ ≤ 1/n := by
  cases m with
  | zero => omega
  | succ m =>
    have hn' := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    rw [boxPower,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast,
      div_le_div_iff₀ (by positivity) hn', one_mul,pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fwWalk_card (m := m) (n := n) k) hn'.le

theorem fwBand_norm {X D : ℝ} (hx : 1 ≤ Real.log X) (hd : 0 < D) (k : ℤ) :
    ‖bandKernel X D k‖ ≤ D := by
  have hm : 1 ≤ repetitions X := Nat.ceil_pos.mpr (by linarith)
  have hn : 1 ≤ ⌈1 / D⌉₊ := Nat.ceil_pos.mpr (by positivity)
  refine (fwBox_norm hm hn k).trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact (div_le_iff₀ hd).mp (Nat.le_ceil _)

theorem fwBand_support {X D : ℝ} (hx : 1 ≤ Real.log X) (hd : 0 < D) (hd' : D ≤ 1)
    {k : ℤ} (hk : bandKernel X D k ≠ 0) : |(k:ℝ)| ≤ 66 * Real.log X / D := by
  obtain ⟨h₁,h₂⟩ := walk_bound hk
  rw [abs_of_nonneg (by exact_mod_cast h₁ : (0:ℝ) ≤ k),le_div_iff₀ hd]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hd.le) (bandKernel_bound hx hd hd')
  exact_mod_cast h₂

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

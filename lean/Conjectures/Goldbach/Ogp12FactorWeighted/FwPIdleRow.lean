import Conjectures.Goldbach.Ogp12FactorWeighted.FwPAllowed
import Conjectures.Goldbach.Ogp12FiWeighted.Transfer

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset ArithmeticFunction
open scoped Classical
noncomputable section

lemma fwIdle_average (r : ℕ) (w z : ℤ × ℤ) (f : ℤ × ℤ → ℂ) :
    fwAverage r w idle f z = f z := by
  rw [fwAverage,idle,walk_average 0 1 (fun k => f (shift r w k z))]
  simp [walk,shift]

lemma fwIdle_group {X α : ℝ} (r c : ℕ) (Q : Finset ℕ) (η : ℕ → ℂ) (w z : ℤ × ℤ) :
    fwGrouped X α Q c η (fun _ => id) r w z =
    if r ∈ Q then η r * mask r c w (fwAmplitude X α w) z else 0 := by
  simp [fwGrouped,sum_filter]

lemma fwIdle_mask {X α : ℝ} {r c : ℕ} {w z : ℤ × ℤ} (hw : 0 < rad w)
    (hz : z ∉ window X r c w) : mask r c w (fwAmplitude X α w) z = 0 := by
  by_contra h
  obtain ⟨he,ha⟩ := mask_ne h
  obtain ⟨_,_,hl,hs⟩ := fwAmplitude_bound ha
  exact hz (mem_window.mpr ⟨Nat.mul_pos hw (Nat.pos_of_ne_zero hs.ne_zero),hl,he⟩)

lemma fwIdle_row {X α : ℝ} (r c : ℕ) (Q : Finset ℕ) (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1)
    {w : ℤ × ℤ} (hw : 0 < rad w) :
    fwEnergy r w idle (fwGrouped X α Q c η (fun _ => id) r w) ≤
      if r ∈ Q then ((window X r c w).card:ℝ) else 0 := by
  unfold fwEnergy
  simp only [fwIdle_average,fwIdle_group]
  split
  next =>
    rw [tsum_eq_sum (s := window X r c w) (fun z hz => by
      simp [fwIdle_mask (α := α) hw hz])]
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) (le_of_eq (by simp))
    intro z _
    apply pow_le_one₀ (norm_nonneg _)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hη r)).trans ?_
    unfold mask fwAmplitude
    split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    all_goals simp
  next => simp

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

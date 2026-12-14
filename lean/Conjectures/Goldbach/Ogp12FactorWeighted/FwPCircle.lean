import Conjectures.Goldbach.Ogp12FactorWeighted.FwPBasic

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma one_circle (hi : Inter) (hp : 2 < p) (a : ZMod p) (ha : a ≠ 0) (w : V p) :
    (univ.filter fun x : V p => N x * N w = a).card ≤ p+1 := by
  by_cases hw : N w = 0
  · simp [hw, Ne.symm ha]
  have hw' : w ∈ univ.filter (fun x : V p => N x ≠ 0) := by simp [hw]
  have h := hi p a hp ha w hw' w hw'
  rw [if_pos rfl] at h
  let S := univ.filter fun y : V p => N (y-w) = a / N w ∧ N (y-w) = a / N w
  have hS : S.card ≤ p+1 := by
    change (S.card : ℤ) = _ at h
    rcases quadraticChar_dichotomy (F := ZMod p) (neg_ne_zero.mpr one_ne_zero) with h'|h' <;> omega
  refine le_trans (card_le_card_of_injOn (· + w) ?_ ?_) hS
  · intro x hx
    have he := (mem_filter.mp hx).2
    simp [S, eq_div_iff hw, he]
  · exact fun _ _ _ _ hxy => add_right_cancel hxy

lemma two_circle (hi : Inter) (hp : 2 < p) (a : ZMod p) (ha : a ≠ 0) (w : V p)
    (t : ZMod p) (ht : t ≠ 0) :
    (univ.filter fun x : V p => N x * N w = a ∧ N (x + t • w) * N w = a).card ≤ 2 := by
  by_cases hw : N w = 0
  · simp [hw, Ne.symm ha]
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from
      (ZMod.natCast_eq_zero_iff (2 : ℕ) p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  letI : NeZero (2 : ZMod p) := ⟨h2⟩
  let u := (t/2) • w
  let b := (t/2)^2 * a
  have hu : N u = (t/2)^2 * N w := N_smul _ _
  have hu' : N u ≠ 0 := hu.symm ▸ mul_ne_zero (pow_ne_zero _ (div_ne_zero ht h2)) hw
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (div_ne_zero ht h2)) ha
  have huv : u - (-u) = t • w := by
    change (t/2) • w - (-((t/2) • w)) = _
    rw [sub_neg_eq_add, ← add_smul, add_halves]
  have huv' : N (u - (-u)) ≠ 0 := by
    rw [huv, N_smul]; exact mul_ne_zero (pow_ne_zero _ ht) hw
  have hne : u ≠ -u := fun h => huv' (by rw [← h, sub_self]; simp [N])
  have h := hi p b hp hb u (by simp [hu']) (-u) (by simp [N_neg, hu'])
  rw [if_neg hne, if_neg huv'] at h
  let S := univ.filter fun y : V p => N (y-u) = b / N u ∧ N (y- -u) = b / N (-u)
  have hS : S.card ≤ 2 := by
    have hc : ∀ x : ZMod p, quadraticChar (ZMod p) x ≤ 1 := by
      intro x
      by_cases hx : x = 0
      · rw [quadraticChar_eq_zero_iff.mpr hx]; decide
      rcases quadraticChar_dichotomy hx with h'|h' <;> omega
    change (S.card : ℤ) = _ at h
    have h' : (S.card : ℤ) ≤ 1 + 1 := h.trans_le (add_le_add (le_refl _) (hc _))
    omega
  refine le_trans (card_le_card_of_injOn (· + u) ?_ ?_) hS
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := (mem_filter.mp hx).2
    have he : x + u - -u = x + t • w := by rw [← huv, add_sub_assoc]
    simp only [S, mem_coe, mem_filter, mem_univ, true_and, add_sub_cancel_right, he, N_neg, eq_div_iff hu']
    rw [hu]
    dsimp [b]
    constructor
    · rw [mul_left_comm, hx₁]
    · rw [mul_left_comm, hx₂]
  · exact fun _ _ _ _ hxy => add_right_cancel hxy

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

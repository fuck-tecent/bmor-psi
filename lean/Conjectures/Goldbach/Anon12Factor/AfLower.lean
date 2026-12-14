import Conjectures.Goldbach.Anon12Factor.AfClean
import Conjectures.Goldbach.Anon12Factor.AfSplit

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

lemma afLower {a X : ℕ} {δ ε : ℝ} (hx : 1 < X) (he : 0 < ε) (he' : ε < 0.01)
    (hd : δ ≤ ε) (hb : 0 < ssBase X)
    (hs : (1-2*ε)*ssBase X ≤ ((afClean δ X).card:ℝ)) :
    (1-3*ε)*(ssBase X*Real.log X) ≤ ∑ p ∈ afClean δ X, Real.log (p+a:ℕ) := by
  have hL : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  calc
    _ ≤ (1-2*ε)*ssBase X*((1-ε)*Real.log X) := by
      have ht : 1-3*ε ≤ (1-2*ε)*(1-ε) := by nlinarith [sq_nonneg ε]
      exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ssBase X * Real.log X)).trans_eq
        (by ring)
    _ ≤ ((afClean δ X).card:ℝ)*((1-ε)*Real.log X) := by
      exact mul_le_mul_of_nonneg_right hs (mul_nonneg (by linarith) hL.le)
    _ = ∑ _ ∈ afClean δ X, (1-ε)*Real.log X := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      have hpr := (afClean_mem hp).2.2.1
      have hX : (0:ℝ) < X := by positivity
      rw [← Real.log_rpow hX]
      refine Real.log_le_log (by positivity) ?_
      exact ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx.le)
        (sub_le_sub_left hd 1)).trans hpr.le).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

lemma afUpper {a X : ℕ} {δ η b c : ℝ} (ha : a ≤ X) (hx : 1 < X)
    (hc : 0 < c) (hcb : c < b) (heb : η ≤ b) :
    ∑ p ∈ afClean δ X, Real.log (p+a:ℕ) ≤
      (∑ p ∈ afS X, afPow (p+a)) +
      afMass a (afS X) (ssPr ((X:ℝ)^η)) +
      afMass a (afClean δ X) (ssBlock X η b) +
      (((afS X).filter (afGood a c)).card:ℝ) * (2 * Real.log X) := by
  have hsub : afClean δ X ⊆ afS X := sdiff_subset
  refine le_trans (sum_le_sum (fun p hp => afLog_split ha hx (hsub hp) hc hcb heb)) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,afSwap,afSwap,← sum_filter,
    sum_const,nsmul_eq_mul]
  refine add_le_add (add_le_add (add_le_add ?_ (afMass_mono hsub a _)) le_rfl) ?_
  · refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => afPow_nn ?_
    exact Nat.add_pos_left (afS_mem.mp hp).2.1.pos _
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ hsub)))
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg X))

end
end Conjectures.Goldbach.Anon12Factor_aux

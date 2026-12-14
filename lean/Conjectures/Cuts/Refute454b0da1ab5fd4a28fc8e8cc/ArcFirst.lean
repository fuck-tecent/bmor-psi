import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ArcBasic
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.GridMoment

/-! First moment on the separated sampling intervals. -/

noncomputable section
namespace TFI
open Finset Filter
open scoped BigOperators

private lemma arc_first_scale {K J : ℕ} (hK : 2 ≤ K) (hw : 16*K^80 ∣ J)
    (hT : (K:ℝ)^35 / (100 * Real.log K) ≤ ((Ts K).card:ℝ)) :
    (K:ℝ)^33 / (8000000 * (Real.log K)^2) * J ≤
      ((Ts K).card:ℝ) * (width K J * ((K:ℝ)^78 / (5000 * Real.log K))) := by
  have hx : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hl := Real.log_pos hx
  have hw' : (16:ℝ)*(K:ℝ)^80 * width K J = J := by
    exact_mod_cast (Nat.mul_div_cancel' hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hT (by positivity))
  apply le_of_eq
  rw [← hw']
  field_simp
  ring

theorem arc_first : ∀ᶠ K : ℕ in atTop, ∀ (q J : ℕ) [Fact q.Prime] [NeZero J],
    K^20 ≤ q → q ≤ 2*K^20 → J = arcJ K q →
    (K:ℝ)^33 / (8000000 * (Real.log K)^2) ≤ arcD K q J := by
  filter_upwards [card_Ts,arc_row,eventually_ge_atTop 2] with K hT hr hK
  intro q J _ _ hl hu hJ
  have hpos : 0 < J := NeZero.pos _
  have htJ : ∀ t ∈ Ts K, t ∣ J := fun _ ht => hJ.symm ▸ arcJ_t q ht
  have hw : 16*K^80 ∣ J := hJ.symm ▸ arcJ_width K q
  have hsub : univ.filter (fun z => z ∈ arcSet K J) = arcSet K J := by ext; simp
  rw [arcD,Fintype.expect_eq_sum_div_card,ZMod.card,← sum_filter,hsub,
    le_div_iff₀ (by positivity),arcSet,sum_image (arcPoint_inj (by omega) hpos htJ),
    arcDom,sum_sigma]
  refine (arc_first_scale hK hw hT).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht => ?_
  rw [sum_product,sum_comm,← nsmul_eq_mul,← card_range (width K J),← sum_const,card_range]
  exact sum_le_sum (hr q J hl hu t ht (htJ t ht))

end TFI

import Conjectures.Goldbach.Ogp01Maass.PacketModel

noncomputable section
namespace MaassReduction.Harcos
open Finset Filter

def mesh (L j : ℕ) : ℝ := -(1/2:ℝ) + j / (L:ℝ)

theorem uniform_quadrature (F : ℝ → ℝ → ℂ) (hc : Continuous (Function.uncurry F))
    (hp : ∀ t, Function.Periodic (fun x => F x t) 1) :
    ∀ᶠ L : ℕ in atTop, ∀ x : ℝ,
    ‖(∫ t in (-(1/2:ℝ))..(1/2:ℝ), F x t) -
      ∑ j ∈ range L, ((1/(L:ℝ):ℝ):ℂ) * F x (mesh L j)‖ ≤ 1 := by
  have hcompact : IsCompact ((Set.Icc (0:ℝ) 1) ×ˢ Set.Icc (-(1/2:ℝ)) (1/2:ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hc.continuousOn) 1 one_pos
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)]
    with L hL hδL x
  have hL' : 0 < (L:ℝ) := by positivity
  have hcx : Continuous (F x) := hc.comp (continuous_const.prodMk continuous_id')
  have hm0 : mesh L 0 = -(1/2:ℝ) := by simp [mesh]
  have hmL : mesh L L = 1/2 := by rw [mesh,div_self hL'.ne']; norm_num
  have hm : Monotone (mesh L) := by
    intro i j hij
    unfold mesh
    gcongr
  have hlen (j : ℕ) : mesh L (j+1) - mesh L j = 1/(L:ℝ) := by
    unfold mesh
    push_cast
    ring
  have hj (j : ℕ) (hj : j < L) :
      ‖(∫ t in mesh L j..mesh L (j+1), F x t) -
        ((1/(L:ℝ):ℝ):ℂ) * F x (mesh L j)‖ ≤ 1/(L:ℝ) := by
    have he : ((1/(L:ℝ):ℝ):ℂ) * F x (mesh L j) =
        ∫ _t in mesh L j..mesh L (j+1), F x (mesh L j) := by
      rw [intervalIntegral.integral_const,hlen,Complex.real_smul]
    rw [he,← intervalIntegral.integral_sub (hcx.intervalIntegrable _ _) intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq
      (by rw [hlen,one_mul,abs_of_nonneg (by positivity)])
    intro t ht
    rw [Set.uIoc_of_le (hm (Nat.le_succ j))] at ht
    have hjl : -(1/2:ℝ) ≤ mesh L j := hm0 ▸ hm (Nat.zero_le j)
    have hju : mesh L (j+1) ≤ 1/2 := hmL ▸ hm hj
    have hf : Int.fract x ∈ Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hd' := hd (Int.fract x,t) ⟨hf,hjl.trans ht.1.le,ht.2.trans hju⟩
      (Int.fract x,mesh L j) ⟨hf,hjl,(hm (Nat.le_succ _)).trans hju⟩ (by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      exact max_lt hδ ((sub_le_sub_right ht.2 (mesh L j)).trans_lt (lt_of_eq_of_lt (hlen j) hδL)))
    have hper (s : ℝ) : F (Int.fract x) s = F x s := by
      simpa only [mul_one,Int.fract_add_floor] using ((hp s).int_mul ⌊x⌋ (Int.fract x)).symm
    simpa only [dist_eq_norm,Function.uncurry_apply_pair,hper] using hd'.le
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := mesh L)
    (n := L) (μ := MeasureTheory.volume) (fun _ _ => hcx.intervalIntegrable _ _)
  rw [hm0,hmL] at hsum
  rw [← hsum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1/(L:ℝ))
    (fun j h => hj j (mem_range.mp h))).trans_eq ?_)
  rw [card_range,nsmul_eq_mul,mul_one_div,div_self hL'.ne']

end MaassReduction.Harcos
end

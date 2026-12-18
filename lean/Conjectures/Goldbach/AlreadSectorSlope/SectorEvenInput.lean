import Conjectures.Goldbach.AlreadSectorSlope.SectorSquareScale

/-!
# 二次无理方向的三项估计

将非对角项给出的高度限制、移位的一阶不等式与二阶不等式统一起来。
所有输出共用固定常数 C。纵坐标函数 R 的选择与点集及尺度无关。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

variable {P : Poly} {a b : ℝ} {m : ℕ} {c : ℕ → ℕ → ℝ}

set_option maxHeartbeats 700000 in
/-- 对一个小值点给出纵坐标高度、一阶偏差、平方偏差和邻近点间的变化上界。 -/
theorem ShiftExpansion.even_input (h : ShiftExpansion P a b m (2*m) c)
    (hm : 2 ≤ m) (off : ∃ i j, i < j ∧ c i j ≠ 0)
    (A η : ℝ) (hA : 0 < A) (he : 0 < η) (hex : (12*η+η)*((2*m:ℕ):ℝ) ≤ 1) :
    ∃ (δ V C : ℝ) (R : ℝ → ℝ), 0 < δ ∧ 1 ≤ V ∧ 0 < C ∧
      ∀ s v N Y : ℝ, 1 ≤ N → V ≤ Y → N ≤ Y^(1+η) → Y ≤ v → |s| ≤ δ*v →
      HorizontalBound P (2*m) (s+a*v+b) v A (N*Y^η) →
      Y^(12*η) ≤ C*N ∧ |s| * Y ≤ C*N*Y^η ∧
      |(s*v)^2+R v| ≤ C*N*Y^(5*η) ∧
      ∀ w : ℝ, v ≤ w → w ≤ 2*Y → |R v-R w| * Y ≤ C*N^2*Y^(2*η)*|w-v| := by
  -- 第 m−1 阶横导给出 |s|v 的上界，先把系数放大至至少一。
  obtain ⟨δ,V₁,C₁,hδ,hδ',hV₁,hC₁,center⟩ := h.center_estimate (by omega) le_rfl A hA
  let K := 1+2*C₁
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hk := zero_lt_one.trans_le hK
  -- 取各估计的起始高度与常数。所有高度可同时取最大。
  obtain ⟨D,V₂,hD,hV₂,height⟩ := h.off_height off (by omega) A K hA hK
  obtain ⟨F,r,hF,square⟩ := h.square_bound hm A K hA hk
  let B := F*(1+K)^2
  have hb : 0 < B := by unfold B; positivity
  let R := rowRatio (2*m) c (m-2) (m-2) r
  obtain ⟨L,V₃,hL,hV₃,diff⟩ := rowRatio_diff (2*m) c (m-2) (m-2) r
  let E := 1+B*(D+1)+K^2
  let C := max (D+1) (max K (max B (L*E)))
  have h₁ : D+1 ≤ C := le_max_left _ _
  have h₂ : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : B ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : L*E ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨δ,max V₁ (max V₂ V₃),C,R,hδ,hV₁.trans (le_max_left _ _),hk.trans_le h₂,?_⟩
  intro s v N Y hn hy hN hv hs hh
  obtain ⟨hy₁,hy'⟩ := max_le_iff.mp hy
  obtain ⟨hy₂,hy₃⟩ := max_le_iff.mp hy'
  have hY := hV₁.trans hy₁
  have hY' := zero_lt_one.trans_le hY
  have hV := hY.trans hv
  have hp := zero_lt_one.trans_le hV
  have hn' := zero_lt_one.trans_le hn
  have hT : 1 ≤ N*Y^η := one_le_mul_of_one_le_of_one_le hn (Real.one_le_rpow hY he.le)
  -- 在 d=2m 时，中心估计中的两个幂分别化为一次和零次。
  have hs₀ := center s v _ (hy₁.trans hv) hs hT hh
  rw [Nat.sub_self,zero_add,pow_one,pow_zero] at hs₀
  have hst : |s| * v ≤ K*(N*Y^η) := by
    refine hs₀.trans ?_
    unfold K
    nlinarith [mul_le_mul_of_nonneg_left hT hC₁.le]
  have hg := height s v _ (hy₂.trans hv) hT hst hh
  have hs' : |s| ≤ v := hs.trans (mul_le_of_le_one_left hp.le hδ')
  have hsquare : |(s*v)^2+R v| ≤ B*N*Y^(5*η) :=
    (square s v _ hV hT hs' hst hh).trans (square_scale _ _ _ _ _ _ _ hv hY hn he hk hF hN hst)
  have hheight := box_power_saving (2*m) (by omega) η Y N D hex hY hn hD (hv.trans hg)
  refine ⟨hheight.trans (mul_le_mul_of_nonneg_right h₁ hn'.le),?_,?_,?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans
      (hst.trans (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  · exact hsquare.trans (by gcongr)
  · -- 最后一项只需在相邻两个纵坐标间比较同一有理函数。
    intro w hw hw'
    have hrel : 1+|R v| ≤ E*N^2*Y^(2*η) :=
      ratio_size s v Y N η K B (D+1) (R v) hp hY hn he hb hheight hst hsquare
    have hd := diff v w (hy₃.trans hv) hw (hw'.trans (by gcongr))
    exact (ratio_variation R Y N v w η E L hv hw hL hrel hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)) (by positivity)) (abs_nonneg _))

end Conjectures.Goldbach.SectorPacking.Newton

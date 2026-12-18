import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftCenter
import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftPackage
import Conjectures.Goldbach.AlreadSectorSlope.SectorIrrationalSpacing
import Conjectures.Goldbach.AlreadSectorSlope.SectorLargeIrrational
import Conjectures.Goldbach.AlreadSectorSlope.SectorHorizontal
import Conjectures.Goldbach.AlreadSectorSlope.SectorBoxHeight

/-!
# 斜率一处奇数临界次数的无理根

在次数 d=2m+1 时，纵向 m 阶偏导下界给出 Y^(1−η) ≤ D N。
再将横向 m−1 阶偏导给出的平移偏差界换算为 |s| ≤ C N Y^(−2+η)。
两个条件恰好允许应用至多三次的无理代数数间距估计。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 将含纵坐标 v 的平移估计改写为只含盒尺度 Y 的偏差估计。 -/
theorem Spacing.odd_offset_bound {s v N Y D E η : ℝ}
    (hy : 1 ≤ Y) (hv : Y ≤ v) (hv' : v < 2*Y) (he : 0 < E)
    (hh : Y^(1-η) ≤ D*N) (hs : |s| * v^2 ≤ E*(N*Y^η+v)) :
    |s| ≤ E*(1+2*D)*N*Y^(-2+η) := by
  have hp := zero_lt_one.trans_le hy
  -- 乘回 Y^η 后，原式中的余项 v 至多为 2D 倍的 N·Y^η。
  have hY : Y ≤ D*N*Y^η := by
    have h₀ := mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos hp η).le
    rwa [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at h₀
  -- 利用 Y≤v，用较小的 Y² 替换偏差前的 v²，并与目标中的负指数抵消。
  apply le_of_mul_le_mul_right _ (show 0 < Y^2 by positivity)
  calc
    _ ≤ |s| * v^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hv _) (abs_nonneg _)
    _ ≤ E*(N*Y^η+v) := hs
    _ ≤ E*(N*Y^η+2*(D*N*Y^η)) := by
      apply mul_le_mul_of_nonneg_left _ he.le
      exact add_le_add le_rfl (by linarith)
    _ = _ := by
      rw [mul_assoc (E*(1+2*D)*N),← Real.rpow_two Y,← Real.rpow_add hp,
        show (-2:ℝ)+η+2=η by ring]
      ring

variable {P : Poly} {m : ℕ} {a : ℝ}

/-- 对充分窄的同一角带，在一个固定例外曲线外，
所有小值点均有统一的高度下界与平移偏差上界。 -/
theorem TopLayer.odd_estimate (h : TopLayer P 1 1 (2*m+1)) (hm : 1 ≤ m) (ha : 0 < a)
    (hr : m = (asReal (face P 1 1 (2*m+1) 0)).rootMultiplicity a)
    (η : ℝ) (he : 0 < η) (he' : 12*η ≤ 1-η) :
    ∃ (H : Poly) (ρ V b C : ℝ), H ≠ 0 ∧ 0 < ρ ∧ 1 ≤ V ∧ 0 < C ∧
      ∀ N Y : ℝ, 1 ≤ N → 1 ≤ Y → ∀ z ∈ band 1 a ρ V, value H z ≠ 0 →
        |(value P z:ℝ)| ≤ N → Y ≤ (z.2:ℝ) → (z.2:ℝ) < 2*Y →
        Y^(12*η) ≤ C*N ∧ |(z.1:ℝ)-a*z.2-b| ≤ C*N*Y^(-2+η) := by
  -- 先固定平移中心，再选横向导数的常数，最后用中心估计给出的角宽缩小带域。
  obtain ⟨b,c,hshift⟩ := odd_shift h hm hr
  obtain ⟨H₁,A,hH₁,hA,hhoriz⟩ := band_horizontal P (2*m+1) a b η ha he
  obtain ⟨δ,W,E,hδ,_,hW,hE,hcentral⟩ := hshift.center_estimate hm (by omega) A hA
  obtain ⟨ρ₁,V₁,hρ₁,hV₁,hpoint⟩ := hhoriz δ hδ
  -- 纵向 m 阶导数的主项次数为 m+1，与雅可比界相较恰多出一个 Y 因子。
  have hdeg : 0 ≤ ((2*m+1:ℕ):ℝ)/(1:ℕ)-m := by push_cast; linarith
  obtain ⟨ρ₂,V₂,B,L,hρ₂,hV₂,hB,hL,hband⟩ := h.band_v (by decide) (by decide) ha hr hdeg
  simp only [Nat.cast_one,div_one] at hband
  obtain ⟨H₂,D,hH₂,hD,hheight⟩ := derivative_height P m 1 (2*m+1:ℕ) B L η le_rfl hB hL he
  -- 取两个角带的交，并把中心估计所需的纵坐标起点一同计入。
  let ρ := min ρ₁ ρ₂
  let V := max W (max V₁ V₂)
  let C := max D (E*(1+2*D))
  have hV := hW.trans (le_max_left W (max V₁ V₂))
  have hC := hD.trans_le (le_max_left D (E*(1+2*D)))
  have sub₁ : band 1 a ρ V ⊆ band 1 a ρ₁ V₁ :=
    band_mono (min_le_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have sub₂ : band 1 a ρ V ⊆ band 1 a ρ₂ V₂ :=
    band_mono (min_le_right _ _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨H₁*H₂,ρ,V,b,C,mul_ne_zero hH₁ hH₂,lt_min hρ₁ hρ₂,hV,hC,?_⟩
  intro N Y hn hy z hz hh hp hy₁ hy₂
  -- 排除乘积的零点后，横纵两种导数估计在同一点同时成立。
  rw [value,map_mul] at hh
  obtain ⟨hh₁,hh₂⟩ := mul_ne_zero_iff.mp hh
  obtain ⟨⟨hx,hx'⟩,hv⟩ := hband Y hy z (sub₂ hz) hy₁ hy₂
  -- 纵向下界在单点退化区间上也成立，无需寻找同列第二个格点。
  have hv' := hv z (sub₂ hz) rfl (z.2:ℝ) ⟨le_rfl,le_rfl⟩
  have hh' := hheight z N Y hh₂ hp hy hx hx' hy₁ hy₂ hv'
  rw [show ((2*m+1:ℕ):ℝ)-m*(1+1)-η = 1-η by push_cast; ring] at hh'
  have hn' := zero_lt_one.trans_le hn
  have hy' := zero_lt_one.trans_le hy
  constructor
  · exact ((Real.rpow_le_rpow_of_exponent_le hy he').trans hh').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn'.le)
  -- 现在把 x 写成 s+av+b，代入中心估计。奇数次数使 v 的相关指数恰为 2 与 1。
  · obtain ⟨hs,hbound⟩ := hpoint N Y hn hy z (sub₁ hz) hh₁ hp hy₁ hy₂
    have hT := one_le_mul_of_one_le_of_one_le hn (Real.one_le_rpow hy he.le)
    have hsmall := hcentral ((z.1:ℝ)-a*z.2-b) z.2 (N*Y^η) ((le_max_left _ _).trans hz.2.1) hs hT
      (by rwa [show (z.1:ℝ)-a*z.2-b+a*z.2+b = z.1 by ring])
    rw [show 2*m+1-2*m=1 by omega,pow_one] at hsmall
    exact (Spacing.odd_offset_bound hy hy₁ hy₂ hE hh' hsmall).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le)
        (by positivity))

/-- 奇数总次数临界分支。低值域用三次以下无理间距，
高值域用一元差商，最后在所有纵坐标倍增区间上求和。 -/
theorem TopLayer.odd_sparse (h : TopLayer P 1 1 (2*m+1)) (hm : 1 ≤ m) (ha : 0 < a)
    (hi : Irrational a) (halg : IsAlgebraic ℚ a) (hdeg : (minpoly ℚ a).natDegree ≤ 3)
    (hr : m = (asReal (face P 1 1 (2*m+1) 0)).rootMultiplicity a) :
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band 1 a δ V) := by
  -- 选取固定正指数，保证 12η≤1−η，同时满足大值域所需的 η<1/10。
  let η : ℝ := 1/64
  have he : 0 < η := by unfold η; norm_num
  have he' : η < 1/10 := by unfold η; norm_num
  obtain ⟨H,δ,V,b,C,hH,hδ,hV,hC,hpoint⟩ := h.odd_estimate hm ha hr η he (by unfold η; norm_num)
  obtain ⟨B,Y₀,hB,hY₀,hcount⟩ := odd_spacing a b C η hi halg hdeg hC he he'
  refine h.irrational_sparse ha hr hm (by omega) (by omega) he he' H hH δ (max V Y₀) B hδ
    (hV.trans (le_max_left _ _)) hB ?_
  intro N Y hn hy hsize T hne ht
  have hY := (le_max_right _ _).trans hy
  have hY' := hY₀.trans hY
  -- 间距定理只需一次高度估计，任取一个格点给出它，再对每个点传递偏差界。
  have heach (z : Pt) (hz : z ∈ T) :=
    hpoint N Y hn hY' z (band_mono le_rfl (le_max_left _ _) (ht z hz).1)
      (ht z hz).2.1 (ht z hz).2.2.1 (ht z hz).2.2.2.1 (ht z hz).2.2.2.2
  obtain ⟨z,hz⟩ := hne
  exact hcount N Y T hn hY (heach z hz).1 hsize
    (fun w hw => ⟨(ht w hw).2.2.2.1,(ht w hw).2.2.2.2,(heach w hw).2⟩)

end Conjectures.Goldbach.SectorPacking.Newton

import Conjectures.Goldbach.AlreadSectorSlope.SectorEvenInput
import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftPackage
import Conjectures.Goldbach.AlreadSectorSlope.SectorIrrationalSpacing
import Conjectures.Goldbach.AlreadSectorSlope.SectorLargeIrrational

/-!
# 二次无理方向的最终计数

最高次为 2m 的临界根在二次域中。由值域含有一个等差数列的条件，平移
展开必有非对角项。由此获得横向间距估计所需的高度和平方误差。点集的
大值与小值两部分分别处理，最后按二进制尺度求和。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

variable {P : Poly} {m : ℕ} {a : ℝ}

/-- 选取一个同时适用于高度消元、低值区域间距和高值计数的正误差指数。 -/
theorem even_exponent (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η < 1/10 ∧ (12*η+η)*((2*m:ℕ):ℝ) ≤ 1 := by
  let d : ℝ := ((2*m:ℕ):ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hp : 0 < 64*(d+1) := by positivity
  refine ⟨1/(64*(d+1)),by positivity,(div_lt_div_iff₀ hp (by norm_num : (0:ℝ)<10)).mpr
    (by linarith),?_⟩
  change (12*(1/(64*(d+1)))+1/(64*(d+1)))*d ≤ 1
  field_simp
  linarith

set_option maxHeartbeats 700000 in
/-- 任一二次无理临界根都具有一个固定带区，其曲线外的小值点数有幂次节省。 -/
theorem TopLayer.even_sparse (h : TopLayer P 1 1 (2*m)) (hm : 2 ≤ m) (ha : 0 < a)
    (hi : Irrational a) (halg : IsAlgebraic ℚ a) (hdeg : (minpoly ℚ a).natDegree = 2)
    (hroot : m = (asReal (face P 1 1 (2*m) 0)).rootMultiplicity a) (hrich : Rich P) :
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band 1 a δ V) := by
  -- 从二次域的系数结构得到平移、非对角项及允许的实指数。
  obtain ⟨η,he,he',hex⟩ := even_exponent m
  obtain ⟨b,c,hc,hoff⟩ := quadratic_shift h hm hi hdeg hroot hrich
  obtain ⟨H,A,hH,ha',hor⟩ := band_horizontal P (2*m) a b η ha he
  obtain ⟨δ,V,C,R,hδ,hV,hC,est⟩ := hc.even_input hm hoff A η ha' he hex
  obtain ⟨ρ,U,hρ,hU,hband⟩ := hor δ hδ
  obtain ⟨B,Y₀,hB,hY₀,hcount⟩ := even_spacing a b C η hi halg hdeg.le hC he he'
  -- 统一升高纵坐标下限，保留同一个例外多项式 H。
  let W := max U (max V Y₀)
  have hw : 1 ≤ W := hU.trans (le_max_left _ _)
  refine h.irrational_sparse ha hroot (by omega) le_rfl (by omega) he he'
    H hH ρ W B hρ hw hB ?_
  intro N Y hn hy hN T hT ht
  obtain ⟨hu,h'⟩ := max_le_iff.mp hy
  obtain ⟨hv,hy₀⟩ := max_le_iff.mp h'
  -- 对同一盒中任意一个格点，将横向导数输入平方偏差估计。
  have bound (z : Pt) (hz : z ∈ T) :
      Y^(12*η) ≤ C*N ∧ |(z.1:ℝ)-a*z.2-b| * Y ≤ C*N*Y^η ∧
      |(((z.1:ℝ)-a*z.2-b)*z.2)^2+R z.2| ≤ C*N*Y^(5*η) ∧
      ∀ w : ℝ, (z.2:ℝ) ≤ w → w ≤ 2*Y → |R z.2-R w| * Y ≤ C*N^2*Y^(2*η)*|w-z.2| := by
    obtain ⟨hz',hk,hp,h₁,h₂⟩ := ht z hz
    have hm' : z ∈ band 1 a ρ U := band_mono le_rfl (le_max_left _ _) hz'
    obtain ⟨hs,hh⟩ := hband N Y hn (hU.trans hu) z hm' hk hp h₁ h₂
    refine est _ _ _ _ hn hv hN h₁ hs ?_
    rwa [show (z.1:ℝ)-a*z.2-b+a*z.2+b = z.1 by ring]
  -- 非空性用于取得盒子的共同高度上界。同号偏差之间的间隔给出计数。
  obtain ⟨z,hz⟩ := hT
  refine hcount N Y T R hn hy₀ (bound z hz).1 hN ?_ ?_
  · intro w hw'
    obtain ⟨_,_,_,h₁,h₂⟩ := ht w hw'
    obtain ⟨_,h₃,h₄,_⟩ := bound w hw'
    exact ⟨h₁,h₂,h₃,h₄⟩
  · intro p hp q hq hpq
    exact (bound p hp).2.2.2 _ hpq (ht q hq).2.2.2.2.le

end Conjectures.Goldbach.SectorPacking.Newton

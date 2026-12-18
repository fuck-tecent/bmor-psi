import Conjectures.Goldbach.AlreadSectorSlope.SectorCuspPackage
import Conjectures.Goldbach.AlreadSectorSlope.SectorNewtonBand
import Conjectures.Goldbach.AlreadSectorSlope.SectorStrictBand

/-!
# 临界重根带中的两种值域尺度

按 N 与 Y^(17/24) 的大小分开。小值域时，雅可比不等式把纵向偏导
的大小压到 Y^(3/2) 以下。大值域时，普通竖直差商已经足够给出
常数乘以 N·Y^(−1/24) 的点数界。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton.Cusp

open Set

open MvPolynomial Filter

/-- 当 N≤Y^(17/24) 且误差指数取 1/48 时，纵向偏导至多为 Y^(3/2)。
雅可比估计中的固定常数可用余下的 Y^(5/48) 吸收。 -/
theorem small_derivative (P : Poly) (B : ℝ) (hB : 0 < B) :
    ∃ (H : Poly) (Y₀ : ℝ), H ≠ 0 ∧ ∀ (z : Pt) (N Y : ℝ),
      value H z ≠ 0 → |(value P z:ℝ)| ≤ N → 1 ≤ Y → 0 < z.1 →
      (z.1:ℝ) ≤ B*Y^((2:ℝ)/3) → Y ≤ (z.2:ℝ) → (z.2:ℝ) < 2*Y →
      Y₀ ≤ Y → N ≤ Y^((17:ℝ)/24) →
      |aeval ![(z.1:ℝ),(z.2:ℝ)] (pderiv 1 P)| ≤ Y^((3:ℝ)/2) := by
  -- 只取一次纵导数的雅可比界。挑选高度起点时预留 5/48 的幂次来吸收固定系数。
  obtain ⟨H,A,hH,hA,h⟩ := jacobian_derivatives P 1 (1/48) (by norm_num)
  let C := A*(B+2)^((1:ℝ)/48)*B
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<5/48)).eventually (eventually_ge_atTop C))
  refine ⟨H,Y₀,hH,?_⟩
  intro z N Y hz hval hy hx hw h₁ h₂ hY hn
  have hp : 0 < Y := zero_lt_one.trans_le hy
  have hrad := box_radius z B (2/3) Y hB (by norm_num) hy hx hw h₁ h₂
  have hw' : |(z.1:ℝ)| ≤ B*Y^((2:ℝ)/3) :=
    (abs_of_pos (by exact_mod_cast hx : (0:ℝ)<z.1)).le.trans hw
  -- 以整点代入纵向偏导，第一阶时横坐标只贡献一个因子。
  have he := h z hz 0 1 (by decide)
  rw [Function.iterate_zero_apply,Function.iterate_one,pow_zero,mul_one,pow_one] at he
  rw [real_value]
  apply he.trans
  change _ * _ * _ * |(value P z:ℝ)| ≤ _
  -- 把高度、横坐标与函数值分别换成它们的幂上界。
  calc
    _ ≤ A*((B+2)*Y)^((1:ℝ)/48)*(B*Y^((2:ℝ)/3))*Y^((17:ℝ)/24) := by
      have hval' := hval.trans hn
      gcongr
    _ = C * Y^((67:ℝ)/48) := by
      rw [Real.mul_rpow (by positivity) hp.le]
      rw [show (67:ℝ)/48 = (1/48+2/3)+17/24 by norm_num,
        Real.rpow_add hp,Real.rpow_add hp]
      unfold C
      ring
    -- 在所选起点以上有 C≤Y^(5/48)，总指数恰为 3/2。
    _ ≤ Y^((5:ℝ)/48)*Y^((67:ℝ)/48) :=
      mul_le_mul_of_nonneg_right (hY₀ Y hY) (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

/-- 大值域中两个差商项分别不超过 N·Y^(−1/24)。 -/
theorem large_strip {N Y E n : ℝ} (hn : 1 ≤ N) (hy : 1 ≤ Y) (he : 0 < E)
    (hlarge : Y^((17:ℝ)/24) ≤ N)
    (hcount : n ≤ E*(Y^((2:ℝ)/3)+N^((1:ℝ)/2)*Y^(-(1:ℝ)/3))) :
    n ≤ 2*E * (Y^((7:ℝ)/12)+N*Y^(-((1:ℝ)/24))) := by
  have hp : 0 < Y := zero_lt_one.trans_le hy
  -- 将大值域的门槛指数 17/24 减去 1/24，即得到 2/3。
  have h₁ : Y^((2:ℝ)/3) ≤ N*Y^(-((1:ℝ)/24)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hlarge (by positivity))
    rw [← Real.rpow_add hp]
    norm_num
  -- 余项的 N 指数和 Y 指数分别不大于目标指数，可逐因子放宽。
  have h₂ : N^((1:ℝ)/2)*Y^(-(1:ℝ)/3) ≤ N*Y^(-((1:ℝ)/24)) := by
    apply mul_le_mul _ _ (by positivity) (zero_le_one.trans hn)
    · simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)/2 ≤ 1)
    · exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  refine hcount.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) he.le).trans ?_)
  linarith only [show 0 ≤ E*Y^((7:ℝ)/12) by positivity]

end Conjectures.Goldbach.SectorPacking.Newton.Cusp

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial Filter

/-- 斜率 2/3、最高权 4、正二重根的临界带在固定代数曲线以外有幂次节省。 -/
theorem TopLayer.cusp_sparse {P : Poly} {a : ℝ} (h : TopLayer P 2 3 12) (ha : 0 < a)
    (hm : 2 = (asReal (face P 2 3 12 0)).rootMultiplicity a) :
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band ((2:ℝ)/3) a δ V) := by
  -- 固定统一的根邻域，使二阶导数下界、弦计数与一次导数上界可同时使用。
  obtain ⟨δ₀,V₀,B,c,hδ₀,hV₀,hB,hc,htube⟩ :=
    h.band_v (by decide) (by decide) ha hm (by norm_num)
  simp only [show ((2:ℕ):ℝ)/(3:ℕ) = 2/3 by norm_num,
    show ((12:ℕ):ℝ)/(3:ℕ) = 4 by norm_num] at htube
  obtain ⟨δ₁,C,hδ₁,hC,hcurve⟩ := Cusp.dyadic_count h ha hm
  obtain ⟨Y₁,hY₁⟩ := eventually_atTop.mp hcurve
  obtain ⟨H₁,Y₂,hH₁,hfirst⟩ := Cusp.small_derivative P B hB
  obtain ⟨H₂,D,hH₂,hD,hheight⟩ := derivative_height P 2 (2/3) 4 B c (1/48)
    (by norm_num) hB hc (by norm_num)
  obtain ⟨J,hJ,hstrip⟩ := strip_count 2 (by decide)
  -- 同时缩小角宽并抬高纵坐标起点，让任一非空盒的左端点达到两个阈值。
  let δ := min δ₀ δ₁
  let V := max V₀ (2*max Y₁ Y₂)
  let S := band ((2:ℝ)/3) a δ V
  have hV : 1 ≤ V := hV₀.trans (le_max_left _ _)
  have hsub : S ⊆ band ((2:ℝ)/3) a δ₀ V₀ := band_mono (min_le_left _ _) (le_max_left _ _)
  have pos (z : Pt) (hz : z ∈ S) : 0 < z.2 := by
    exact_mod_cast (zero_lt_one.trans_le (hV.trans hz.2.1) : (0:ℝ) < z.2)
  -- 矩形计数、曲线计数、高度与差商各自的常数可放宽为同一个正数。
  let E := B*J*(1+(c⁻¹)^((1:ℝ)/2))
  let K := B*2+D+C+2*E
  have hE : 0 < E := by unfold E; positivity
  have hK : 0 < K := by unfold K; positivity
  have hKB : B*2 ≤ K := by unfold K; linarith
  have hKD : D ≤ K := by unfold K; linarith
  have hKC : C ≤ K := by unfold K; linarith
  have hKE : 2*E ≤ K := by unfold K; linarith
  refine ⟨δ,V,lt_min hδ₀ hδ₁,hV,?_⟩
  -- 先取精细指数 7/12，再保留高度的额外 1/16 和大值域的 1/24 节省。
  refine general_sparse P (H₁*H₂) S (mul_ne_zero hH₁ hH₂) (fun z hz _ => pos z hz)
    (2/3+1) (7/12) 1 (1/24) (1/16) K (by norm_num) le_rfl (by norm_num)
    (by norm_num) hK ?_
  intro N hn Y hy T hne hT
  have hp : 0 < Y := zero_lt_one.trans_le hy
  have hw (z : Pt) (hz : z ∈ T) :=
    htube Y hy z (hsub (hT z hz).1) (hT z hz).2.2.2.1 (hT z hz).2.2.2.2
  -- 曲线取乘积后，曲线外每个点既能用一阶上界也能用二阶高度界。
  have hgood (z : Pt) (hz : z ∈ T) : value H₁ z ≠ 0 ∧ value H₂ z ≠ 0 := by
    have hg := (hT z hz).2.1
    rw [value,map_mul] at hg
    exact mul_ne_zero_iff.mp hg
  -- 从非空盒中选任意一点核实 Y 足够大，后两处局部估计因而共用同一高度范围。
  obtain ⟨z₀,hz₀⟩ := hne
  obtain ⟨hmem,_,hval,hy₁,hy₂⟩ := hT z₀ hz₀
  have hbig : max Y₁ Y₂ ≤ Y := by
    have hl : 2*max Y₁ Y₂ ≤ (z₀.2:ℝ) := (le_max_right _ _).trans hmem.2.1
    linarith
  refine ⟨?_,?_,?_⟩
  · -- 矩形外包给出通常的 Y^(5/3) 上界。
    refine (rectangle_count T (B*Y^((2:ℝ)/3)) (2*Y) (by positivity) (by positivity) ?_).trans ?_
    · intro z hz
      exact ⟨(hw z hz).1.1,(hw z hz).1.2,pos z (hT z hz).1,(hT z hz).2.2.2.2.le⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hKB (by positivity))
      rw [Real.rpow_add hp,Real.rpow_one]
      exact le_of_eq (by ring)
  · -- 在任一非空盒内，由二阶偏导下界得 Y^(31/48) ≤ D·N。
    obtain ⟨⟨hx,hv⟩,hd⟩ := hw z₀ hz₀
    have low := hd z₀ (hsub hmem) rfl (z₀.2:ℝ) ⟨le_rfl,le_rfl⟩
    have hh := hheight z₀ N Y (hgood z₀ hz₀).2 hval hy hx hv hy₁ hy₂ low
    rw [show (7:ℝ)/12+1/16 = 4-(2:ℕ)*(1+2/3:ℝ)-1/48 by norm_num]
    exact hh.trans (mul_le_mul_of_nonneg_right hKD (Nat.cast_nonneg _))
  · rw [Real.rpow_one]
    rcases le_total (N:ℝ) (Y^((17:ℝ)/24)) with hsmall|hlarge
    · -- 小值域时启用基于非零整数行列式的精细计数。
      refine (hY₁ Y ((le_max_left _ _).trans hbig) T ?_).trans ?_
      · intro z hz
        obtain ⟨hs,_,hv,h₁,h₂⟩ := hT z hz
        obtain ⟨⟨hx,hw'⟩,_⟩ := hw z hz
        exact ⟨h₁,h₂,hs.2.2.trans_le (min_le_right _ _),
          hfirst z N Y (hgood z hz).1 hv hy hx hw' h₁ h₂ ((le_max_right _ _).trans hbig) hsmall⟩
      · exact (mul_le_mul_of_nonneg_right hKC (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hK.le)
    · -- 大值域时用沿纵坐标的一元差商界。
      have hcnt := hstrip P T (B*Y^((2:ℝ)/3)) (c*Y^((4:ℝ)-(2:ℕ))) N
        (by positivity) (by positivity) (by positivity)
        (fun z hz => ⟨(hw z hz).1.1,(hw z hz).1.2,(hT z hz).2.2.1⟩)
        (fun z hz w hw' => (hw z hz).2 w (hsub (hT w hw').1))
      have hs := strip_coefficient Y N c B J (2/3) 4 _ 2 hp (Nat.cast_nonneg _) hc hB hJ
        (by decide) hcnt
      rw [show (1:ℝ)+2/3-4/(2:ℕ) = -(1:ℝ)/3 by norm_num] at hs
      simp only [Nat.cast_ofNat] at hs
      have hl := Cusp.large_strip (by exact_mod_cast hn : 1 ≤ (N:ℝ)) hy hE hlarge hs
      exact hl.trans (mul_le_mul_of_nonneg_right hKE (by positivity))

end Conjectures.Goldbach.SectorPacking.Newton

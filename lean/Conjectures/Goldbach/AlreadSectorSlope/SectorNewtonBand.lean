import Conjectures.Goldbach.AlreadSectorSlope.SectorScaledFace

/-!
# 根方向上的一致纵向导数下界

在纵坐标 v 足够大、比值 u/v^(n/k) 接近 a 的带内，令 R=v^(1/k)。
极限面上非零的 m 阶纵向导数及连续性给出 c·v^(M/k−m) 的下界。
固定正横坐标后，归一化比值随 v 单调，因此两格点之间的整条实线段都能应用下界。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial Filter

/-- 由正横坐标、纵向起始高度与归一化比值的开区间定义方向带。 -/
def band (L a δ V : ℝ) : Set Pt :=
  {z | 0 < z.1 ∧ V ≤ (z.2:ℝ) ∧ |(z.1:ℝ)/(z.2:ℝ)^L-a| < δ}

variable {P : Poly} {n k M m : ℕ} {a L δ V : ℝ}

/-- 选取 R=v^(1/k) 后，真实纵向偏导等于 v 的显式实数幂乘重标定偏导。 -/
theorem TopLayer.normalize_v (h : TopLayer P n k M) (hk : 0 < k) (m : ℕ)
    (u v : ℝ) (hv : 0 < v) :
    aeval ![u,v] ((pderiv 1)^[m] P) =
      v^((M:ℝ)/k-m) *
        rescale P n k M 0 m (v^(1/(k:ℝ)))⁻¹ (u/v^((n:ℝ)/k)) 1 := by
  -- 令尺度 R 的 k 次幂等于纵坐标 v。
  let R := v^(1/(k:ℝ))
  have hr : 0 < R := by unfold R; positivity
  have ex (d : ℕ) : R^d = v^((d:ℝ)/k) := by
    unfold R
    rw [← Real.rpow_mul_natCast hv.le,one_div_mul_eq_div]
  have ek : R^k = v := by
    rw [ex,div_self (by positivity : (k:ℝ) ≠ 0),Real.rpow_one]
  -- 用横向归一化坐标代入精确缩放公式。
  have eq := h.scale 0 m R (u/v^((n:ℝ)/k)) 1 hr.ne'
  rw [Nat.mul_zero,zero_add,pow_mul,ek,ex n,mul_div_cancel₀ _ (by positivity),
    mul_one,Function.iterate_zero_apply,ex M] at eq
  rw [Real.rpow_sub hv,Real.rpow_natCast,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  exact (mul_comm _ _).trans eq

/-- 在正根附近选一个固定宽度、起始高度和正下界常数，控制重数阶的纵向导数。 -/
theorem TopLayer.lower_v (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k)
    (ha : a ≠ 0) (hm : m = (asReal (face P n k M 0)).rootMultiplicity a) :
    ∃ δ V c : ℝ, 0 < δ ∧ 1 ≤ V ∧ 0 < c ∧ ∀ u v : ℝ, V ≤ v →
      |u/v^((n:ℝ)/k)-a| < δ →
      c * v^((M:ℝ)/k-m) ≤ |aeval ![u,v] ((pderiv 1)^[m] P)| := by
  -- 以极限偏导绝对值的一半作为允许误差和下界常数。
  let f := rescale P n k M 0 m 0 a 1
  have hf : f ≠ 0 := (h.leading_partials hn hk ha hm).2
  have hf' : 0 < |f|/2 := by positivity
  obtain ⟨δ,hδ,hs⟩ := rescale_box P n k M 0 m a 1 hf'
  -- 随着 v 增大，尺度倒数趋于零，故可取统一的起始高度。
  have hk' : 0 < 1/(k:ℝ) := by positivity
  obtain ⟨V,hV⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hk').eventually
    (eventually_gt_atTop δ⁻¹))
  refine ⟨δ,max V 1,|f|/2,hδ,le_max_right _ _,hf',fun u v hv hu => ?_⟩
  have hv' : 0 < v := by linarith [(le_max_right V (1:ℝ)).trans hv]
  let t := (v^(1/(k:ℝ)))⁻¹
  let x := u/v^((n:ℝ)/k)
  have ht : |t| < δ := by
    unfold t
    rw [abs_of_pos (by positivity : 0 < (v^(1/(k:ℝ)))⁻¹)]
    exact (inv_lt_comm₀ (by positivity) hδ).mpr (hV v ((le_max_left _ _).trans hv))
  -- 在连续性给出的盒内，用反三角不等式保留一半的下界。
  have small := hs t x 1 ht hu (by simpa using hδ)
  have triangle := abs_sub_abs_le_abs_sub f (rescale P n k M 0 m t x 1)
  rw [abs_sub_comm] at triangle
  have bound : |f|/2 ≤ |rescale P n k M 0 m t x 1| := by
    change |rescale P n k M 0 m t x 1 - f| < |f|/2 at small
    linarith
  -- 恢复真实偏导时，所乘的尺度因子始终为正。
  rw [h.normalize_v hk m u v hv',abs_mul,abs_of_pos (Real.rpow_pos_of_pos hv' _),mul_comm]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

/-- 缩小方向宽度或提高起始高度只会缩小带域。 -/
theorem band_mono {δ' V' : ℝ} (hd : δ' ≤ δ) (hv : V ≤ V') :
    band L a δ' V' ⊆ band L a δ V :=
  fun _ hz => ⟨hz.1,hv.trans hz.2.1,hz.2.2.trans_le hd⟩

/-- 纵坐标小于 2Y 时，带内横坐标不超过 (a+δ)·2^L·Y^L。 -/
theorem band_width (hl : 0 ≤ L) (ha : 0 < a) (hd : 0 < δ)
    (hv : 1 ≤ V) {z : Pt} (hz : z ∈ band L a δ V)
    {Y : ℝ} (hY : 1 ≤ Y) (hi : (z.2:ℝ) < 2*Y) :
    (z.1:ℝ) ≤ ((a+δ)*2^L)*Y^L := by
  have vy : 0 < Y := by linarith
  have vz : 0 < (z.2:ℝ) := by linarith [hz.2.1]
  have e : (z.1:ℝ)/(z.2:ℝ)^L ≤ a+δ := by linarith [(abs_lt.mp hz.2.2).2]
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) vy.le]
  exact ((div_le_iff₀ (by positivity)).mp e).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow vz.le hi.le hl) (by positivity))

/-- 同横坐标的两带内格点之间，每个实纵坐标仍满足带域的比值和高度约束。 -/
theorem band_between (hl : 0 ≤ L) (hv : 1 ≤ V) {z w : Pt}
    (hz : z ∈ band L a δ V) (hw : w ∈ band L a δ V) (he : z.1 = w.1)
    {v : ℝ} (hi : v ∈ Set.Icc (z.2:ℝ) w.2) :
    V ≤ v ∧ |(z.1:ℝ)/v^L-a| < δ := by
  have vu := hz.2.1.trans hi.1
  have vz : 0 < (z.2:ℝ) := by linarith [hz.2.1]
  have vv : 0 < v := by linarith
  have hx : 0 ≤ (z.1:ℝ) := by exact_mod_cast hz.1.le
  -- 固定正横坐标，利用分母随纵坐标增加得到两侧夹逼。
  have h₁ := div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos vz L)
    (Real.rpow_le_rpow vz.le hi.1 hl)
  have h₂ := div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos vv L)
    (Real.rpow_le_rpow vv.le hi.2 hl)
  have e := hw.2.2
  rw [← he] at e
  exact ⟨vu,abs_lt.mpr ⟨by linarith [(abs_lt.mp e).1],by linarith [(abs_lt.mp hz.2.2).2]⟩⟩

/-- 合并横向宽度与纵向导数下界，形成逐尺度格点计数可直接使用的参数。 -/
theorem TopLayer.band_v (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k)
    (ha : 0 < a) (hm : m = (asReal (face P n k M 0)).rootMultiplicity a)
    (hdeg : 0 ≤ (M:ℝ)/k-m) :
    ∃ δ V B c : ℝ, 0 < δ ∧ 1 ≤ V ∧ 0 < B ∧ 0 < c ∧
      ∀ Y : ℝ, 1 ≤ Y → ∀ z ∈ band ((n:ℝ)/k) a δ V,
      Y ≤ (z.2:ℝ) → (z.2:ℝ) < 2*Y →
      (0 < z.1 ∧ (z.1:ℝ) ≤ B*Y^((n:ℝ)/k)) ∧
      ∀ w ∈ band ((n:ℝ)/k) a δ V, z.1 = w.1 → ∀ v ∈ Set.Icc (z.2:ℝ) (w.2:ℝ),
        c*Y^((M:ℝ)/k-m) ≤ |aeval ![(z.1:ℝ),v] ((pderiv 1)^[m] P)| := by
  -- 选择统一的方向带，横向常数吸收尺度区间上端的二倍因子。
  obtain ⟨δ,V,c,hd,hv,hc,low⟩ := h.lower_v hn hk ha.ne' hm
  refine ⟨δ,V,(a+δ)*2^((n:ℝ)/k),c,hd,hv,by positivity,hc,fun Y hy z hz h₁ h₂ =>
    ⟨⟨hz.1,band_width (by positivity) ha hd hv hz hy h₂⟩,?_⟩⟩
  intro w hw he v hi
  -- 纵向指数非负，故线段上可以用尺度 Y 代替更大的实际纵坐标。
  obtain ⟨hv',hu⟩ := band_between (by positivity) hv hz hw he hi
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (h₁.trans hi.1) hdeg)
    hc.le).trans (low _ _ hv' hu)

end Conjectures.Goldbach.SectorPacking.Newton

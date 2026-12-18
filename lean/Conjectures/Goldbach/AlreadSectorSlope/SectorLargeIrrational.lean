import Conjectures.Goldbach.AlreadSectorSlope.SectorNewtonBand
import Conjectures.Goldbach.AlreadSectorSlope.SectorStrictBand
import Conjectures.Goldbach.AlreadSectorSlope.SectorDyadicSparse

/-!
# 斜率一的无理根带在大值域中的点数上界

设 d 至少为三且 d≥2m。纵向 m 阶偏导下界给出竖直差商估计，
待控制的两项是 Y 和 N^(1/m)·Y^(2−d/m)。
当 N≥Y^(1+η) 时，两者均不超过 N·Y^(−η)。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial

/-- 将差商中的第二项化为带负次幂的线性界。
一重根时依赖 d≥3，其余情形依赖 d≥2m 及 1/m+η≤1。 -/
theorem large_strip_exponent {d m : ℕ} {η N Y : ℝ} (hm : 0 < m)
    (hd : 2*m ≤ d) (hd₀ : 3 ≤ d) (he : 0 < η) (he' : η < 1/10)
    (hn : 1 ≤ N) (hy : 1 ≤ Y) (hlarge : Y^(1+η) ≤ N) :
    N^(1/(m:ℝ))*Y^(2-(d:ℝ)/m) ≤ N*Y^(-η) := by
  have hp := zero_lt_one.trans_le hy
  have hN := zero_lt_one.trans_le hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  -- 一重根时 N 的幂次不能再降低，改用 d≥3 从 Y 的幂次中直接得到节省。
  rcases (show 1 ≤ m from hm).eq_or_lt with h|h
  · subst m
    rw [Nat.cast_one,div_one,div_one,Real.rpow_one]
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd₀
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) hN.le
  · have hratio : (2:ℝ) ≤ d/(m:ℝ) := (le_div_iff₀ hm').mpr (by exact_mod_cast hd)
    -- 重数至少为二时，N 的幂次至多为一半，且 Y 的幂次不大于零。
    have hhalf : (1:ℝ)/m ≤ 1/2 := by
      have hm₂ : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m from h)
      exact one_div_le_one_div_of_le (by norm_num) hm₂
    have hyN : Y ≤ N := (show Y ≤ Y^(1+η) from by
      simpa using Real.rpow_le_rpow_of_exponent_le hy (by linarith : (1:ℝ) ≤ 1+η)).trans hlarge
    -- 把需要节省的 Y^η 移到左端，用小于等于 N^η 的上界吸收。
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,← Real.rpow_add hp]
    calc
      _ ≤ N^(1/(m:ℝ))*Y^η := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) (by positivity)
      _ ≤ N^(1/(m:ℝ))*N^η := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hp.le hyN he.le) (by positivity)
      _ = N^(1/(m:ℝ)+η) := (Real.rpow_add hN _ _).symm
      _ ≤ N := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn (show (1:ℝ)/m+η ≤ 1 by linarith)

/-- 对斜率一的任一正根，给出带域统一的平凡盒界和大值域计数界。 -/
theorem TopLayer.large_irrational_box {P : Poly} {d m : ℕ} {a η : ℝ}
    (h : TopLayer P 1 1 d) (ha : 0 < a)
    (hm : m = (asReal (face P 1 1 d 0)).rootMultiplicity a)
    (hm₀ : 0 < m) (hd : 2*m ≤ d) (hd₀ : 3 ≤ d) (he : 0 < η) (he' : η < 1/10) :
    ∃ δ V C : ℝ, 0 < δ ∧ 1 ≤ V ∧ 0 < C ∧ ∀ N Y : ℝ, 1 ≤ N → 1 ≤ Y → ∀ T : Finset Pt,
      (∀ z ∈ T, z ∈ band 1 a δ V ∧ |(value P z:ℝ)| ≤ N ∧
        Y ≤ (z.2:ℝ) ∧ (z.2:ℝ) < 2*Y) →
      (T.card:ℝ) ≤ C*Y^2 ∧ (Y^(1+η) ≤ N → (T.card:ℝ) ≤ C*N*Y^(-η)) := by
  have hdeg : 0 ≤ (d:ℝ)/(1:ℕ)-m := by
    rw [Nat.cast_one,div_one]
    exact sub_nonneg.mpr (by exact_mod_cast (show m ≤ d by omega))
  -- 在根方向选取统一角宽，得到横坐标上界和同列点之间的纵向导数下界。
  obtain ⟨δ,V,B,c,hδ,hV,hB,hc,hb⟩ := h.band_v (by decide) (by decide) ha hm hdeg
  simp only [Nat.cast_one,div_one] at hb
  obtain ⟨C,hC,hs⟩ := strip_count m hm₀
  let E := B*C*(1+(c⁻¹)^(1/(m:ℝ)))
  have hE : 0 < E := by unfold E; positivity
  -- 取矩形计数与差商计数中两个常数的较大者，使最终常数不随盒和点集变化。
  let K := max (2*B) (2*E)
  have hk : 0 < K := (by positivity : 0 < 2*B).trans_le (le_max_left _ _)
  refine ⟨δ,V,K,hδ,hV,hk,?_⟩
  intro N Y hn hy T ht
  have hp := zero_lt_one.trans_le hy
  have hN := zero_lt_one.trans_le hn
  have hu (z : Pt) (hz : z ∈ T) :=
    hb Y hy z (ht z hz).1 (ht z hz).2.2.1 (ht z hz).2.2.2
  constructor
  · -- 横纵坐标均为 O(Y)，由矩形外包得到所有 N 通用的估计。
    refine (rectangle_count T (B*Y) (2*Y) (by positivity) (by positivity) ?_).trans ?_
    · intro z hz
      obtain ⟨hx,hx'⟩ := (hu z hz).1
      rw [Real.rpow_one] at hx'
      exact ⟨hx,hx',by exact_mod_cast hp.trans_le (ht z hz).2.2.1,(ht z hz).2.2.2.le⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2*B ≤ K from le_max_left _ _) (by positivity))
      exact le_of_eq (by ring)
  · intro hlarge
    -- 在同一横坐标的点之间使用纵向实区间导数下界。
    have hcnt := hs P T (B*Y^(1:ℝ)) (c*Y^((d:ℝ)-m)) N (by positivity) (by positivity)
      hN.le (fun z hz => ⟨(hu z hz).1.1,(hu z hz).1.2,(ht z hz).2.1⟩)
      (fun z hz w hw => (hu z hz).2 w (ht w hw).1)
    have hest := strip_coefficient Y N c B C 1 d _ m hp hN.le hc hB hC hm₀ hcnt
    rw [Real.rpow_one,one_add_one_eq_two] at hest
    -- 第一项 Y 可直接由大值域假设吸收。第二项使用按重数区分的指数估计。
    have h₁ : Y ≤ N*Y^(-η) := by
      rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      rwa [Real.rpow_add hp,Real.rpow_one] at hlarge
    have h₂ := large_strip_exponent hm₀ hd hd₀ he he' hn hy hlarge
    refine hest.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hE.le).trans ?_)
    calc
      _ = 2*E*N*Y^(-η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show 2*E ≤ K from le_max_right _ _) hN.le) (by positivity)

/-- 同时缩小角向邻域、抬高纵坐标起点，把小值域的无理间距界与
一般大值域估计放在同一条例外曲线之外。 -/
theorem TopLayer.irrational_sparse {P : Poly} {d m : ℕ} {a η : ℝ}
    (h : TopLayer P 1 1 d) (ha : 0 < a)
    (hm : m = (asReal (face P 1 1 d 0)).rootMultiplicity a)
    (hm₀ : 0 < m) (hd : 2*m ≤ d) (hd₀ : 3 ≤ d) (he : 0 < η) (he' : η < 1/10)
    (H : Poly) (hH : H ≠ 0) (δ₀ V₀ B : ℝ) (hδ₀ : 0 < δ₀) (hV₀ : 1 ≤ V₀) (hB : 0 < B)
    (small : ∀ N Y : ℝ, 1 ≤ N → V₀ ≤ Y → N ≤ Y^(1+η) → ∀ T : Finset Pt, T.Nonempty →
      (∀ z ∈ T, z ∈ band 1 a δ₀ V₀ ∧ value H z ≠ 0 ∧ |(value P z:ℝ)| ≤ N ∧
        Y ≤ (z.2:ℝ) ∧ (z.2:ℝ) < 2*Y) → (T.card:ℝ) ≤ B*N*Y^(-(2*η))) :
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band 1 a δ V) := by
  obtain ⟨δ,V,C,hδ,hV,hC,hbig⟩ := h.large_irrational_box ha hm hm₀ hd hd₀ he he'
  -- 纵坐标起点抬到两倍，确保每个非空的倍增盒的左端点也达到所需起点。
  let S := band 1 a (min δ₀ δ) (2*max V₀ V)
  have hl := le_max_left V₀ V
  have hr := le_max_right V₀ V
  have hv : 1 ≤ 2*max V₀ V := by linarith
  have hleft : S ⊆ band 1 a δ₀ V₀ := band_mono (min_le_left _ _) (by linarith)
  have hright : S ⊆ band 1 a δ V := band_mono (min_le_right _ _) (by linarith)
  have pos (z : Pt) (hz : z ∈ S) : 0 < z.2 := by
    exact_mod_cast (zero_lt_one.trans_le (hv.trans hz.2.1) : (0:ℝ) < z.2)
  have hk := hC.trans_le (le_max_right B C)
  -- 采用平凡盒指数 2 和统一节省 η，例外曲线可直接用小值域指定的 H。
  refine ⟨_,_,lt_min hδ₀ hδ,hv,dyadic_sparse P H S hH (fun z hz _ => pos z hz)
    2 η (max B C) (by norm_num) he hk ?_⟩
  intro N hn Y hy T ht
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hy
  obtain ⟨hrect,hlarge⟩ := hbig N Y hn' hy T
    (fun z hz => ⟨hright (ht z hz).1,(ht z hz).2.2⟩)
  constructor
  · rw [Real.rpow_two]
    exact hrect.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  -- 按高度阈值分开。大值域已有统一界，小值域先单独去掉点集为空的情形。
  · rcases le_total (Y^(1+η)) (N:ℝ) with hb|hs
    · exact (hlarge hb).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (by positivity))
    rcases T.eq_empty_or_nonempty with he|hne
    · rw [he,Finset.card_empty,Nat.cast_zero]
      positivity
    -- 取出一点，用其纵坐标小于 2Y 推出 V₀≤Y，从而可以调用小值域假设。
    obtain ⟨z,hz⟩ := hne
    have h₁ : 2*max V₀ V ≤ (z.2:ℝ) := (ht z hz).1.2.1
    have h₂ : (z.2:ℝ) < 2*Y := (ht z hz).2.2.2.2
    have hsmall := small N Y hn' (by linarith) hs T ⟨z,hz⟩
      (fun w hw => ⟨hleft (ht w hw).1,(ht w hw).2⟩)
    -- 因 Y≥1，可将小值域更强的 2η 节省放宽为两侧共有的 η。
    exact hsmall.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) (by positivity) (by positivity))

end Conjectures.Goldbach.SectorPacking.Newton

import Conjectures.Goldbach.AlreadSectorSlope.SectorVertical
import Conjectures.Goldbach.AlreadSectorSlope.SectorGeneralSparse

/-!
# 一般根邻域内的两种计数上界

盒高为 Y，宽为常数乘 Y^L。先用外接矩形内的正整数点数作平凡估计。
再用纵向 m 阶导数下界 c Y^(M-m)，代入每列差商估计并整理实数次幂。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial

/-- 外接矩形中整数点的数量上界。 -/
theorem rectangle_count (T : Finset Pt) (B D : ℝ) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (h : ∀ z ∈ T, 0 < z.1 ∧ (z.1:ℝ) ≤ B ∧ 0 < z.2 ∧ (z.2:ℝ) ≤ D) :
    (T.card:ℝ) ≤ B*D := by
  -- 分别估计两坐标投影的点数，不要求矩形内每个点都出现。
  let U := T.image Prod.fst
  let V := T.image Prod.snd
  have hu : (U.card:ℝ) ≤ B := by
    refine positive_card _ _ hb ?_
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(h z hz).1,(h z hz).2.1⟩
  have hv : (V.card:ℝ) ≤ D := by
    refine positive_card _ _ hd ?_
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact (h z hz).2.2
  -- 原集合包含在两个投影的直积中，因此点数由两项上界之积控制。
  have ht : T ⊆ U ×ˢ V := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,Finset.mem_image_of_mem _ hz⟩
  have hs := Finset.card_le_card ht
  rw [Finset.card_product] at hs
  exact le_trans (by exact_mod_cast hs : (T.card:ℝ) ≤ (U.card:ℝ)*V.card)
    (mul_le_mul hu hv (Nat.cast_nonneg _) hb)

/-- 导数下界中的幂指数与盒宽合并，给出指数 1+L−M/m。 -/
theorem strip_exponent (Y N c L M : ℝ) (m : ℕ) (hy : 0 < Y) (hn : 0 ≤ N)
    (hc : 0 < c) (hm : 0 < m) :
    Y^L*(N/(c*Y^(M-m)))^(1/(m:ℝ)) =
      (c⁻¹)^(1/(m:ℝ))*(N^(1/(m:ℝ))*Y^(1+L-M/m)) := by
  have hd : (m:ℝ) ≠ 0 := by positivity
  -- 先在指数层消去分母，把带宽和导数下界贡献的 Y 次幂合并。
  have he : 1+L-M/m = L + -((M-m)*(1/(m:ℝ))) := by field_simp; ring
  rw [Real.div_rpow hn (by positivity),Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_mul hy.le,he,Real.rpow_add hy,Real.rpow_neg hy.le,Real.inv_rpow hc.le,
    div_eq_mul_inv (N^(1/(m:ℝ))),mul_inv]
  ring

/-- 将差商计数里的固定系数统一为一个正数。 -/
theorem strip_coefficient (Y N c B C L M n : ℝ) (m : ℕ) (hy : 0 < Y) (hn : 0 ≤ N)
    (hc : 0 < c) (hB : 0 < B) (hC : 0 < C) (hm : 0 < m)
    (h : n ≤ B*Y^L*(C*(1 + (N/(c*Y^(M-m)))^(1/(m:ℝ))))) :
    n ≤ B*C*(1+(c⁻¹)^(1/(m:ℝ)))*(Y^L + N^(1/(m:ℝ))*Y^(1+L-M/m)) := by
  -- 将取根产生的系数与尺度幂分开，再为两项选同一个上界常数。
  have he := strip_exponent Y N c L M m hy hn hc hm
  refine h.trans ?_
  calc
    _ = B*C*(Y^L + (c⁻¹)^(1/(m:ℝ))*(N^(1/(m:ℝ))*Y^(1+L-M/m))) := by rw [← he]; ring
    _ ≤ _ := by
      rw [mul_assoc (B*C)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul,one_mul,mul_add]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

end Conjectures.Goldbach.SectorPacking.Newton

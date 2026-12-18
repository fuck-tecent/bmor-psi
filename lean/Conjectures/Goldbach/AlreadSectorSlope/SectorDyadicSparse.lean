import Conjectures.Goldbach.AlreadSectorSlope.SectorDyadic

/-!
# 分尺度格点计数的汇总

以正纵坐标的整数对数划分有限格点集。每个非空部分只有一个对应尺度，
每个尺度上的界用负次幂加权。各部分求和后以收敛级数控制整个格点集。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 坐标、函数值和例外曲线的共同筛选条件。 -/
def InBox (P H : Poly) (S : Set Pt) (N : ℕ) (Y : ℝ) (z : Pt) : Prop :=
  z ∈ S ∧ value H z ≠ 0 ∧ |(value P z:ℝ)| ≤ (N:ℝ) ∧ Y ≤ (z.2:ℝ) ∧ (z.2:ℝ) < 2*Y

/-- 对纵坐标的每个二进制盒求和；盒内计数只需满足两个独立的上界。 -/
theorem dyadic_sparse (P H : Poly) (S : Set Pt) (hH : H ≠ 0)
    (pos : ∀ z ∈ S, value H z ≠ 0 → 0 < z.2)
    (A b C : ℝ) (ha : 0 ≤ A) (hb : 0 < b) (hc : 0 < C)
    (boxes : ∀ N : ℕ, 0 < N → ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset Pt,
      (∀ z ∈ T, InBox P H S N Y z) →
      (T.card:ℝ) ≤ C*Y^A ∧ (T.card:ℝ) ≤ C*(N:ℝ)*Y^(-b)) :
    OffSparse P S := by
  -- 选择一个同时节省 N 的幂次且使尺度权重可求和的指数。
  obtain ⟨d,hd,hd',he,he'⟩ := choose_saving A b ha hb
  let f (j : ℕ) := ((2:ℝ)^j)^(-d)
  have fnn (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  let B := ∑' j, f j
  have hB : 0 ≤ B := tsum_nonneg fnn
  refine ⟨H,d,C*(B+1),hH,hd,by positivity,?_⟩
  intro N hn T ht
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  -- 仅枚举有限点集实际占用的尺度，按纵坐标所在区间分组。
  let U := T.image boxIndex
  let part (j : ℕ) := T.filter (fun z => boxIndex z = j)
  have hdj : T.card = ∑ j ∈ U, (part j).card :=
    Finset.card_eq_sum_card_fiberwise (f := boxIndex) (s := T) (t := U)
      (fun _ hz => Finset.mem_image_of_mem _ hz)
  have hlocal (j : ℕ) : ((part j).card:ℝ) ≤ C*(N:ℝ)^(1-d)*f j := by
    have hy : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    -- 组内所有点共享同一个例外多项式和同一个高度区间。
    have hu : ∀ z ∈ part j, InBox P H S N ((2:ℝ)^j) z := by
      intro z hz
      obtain ⟨hz',hj⟩ := Finset.mem_filter.mp hz
      obtain ⟨hS,hk,hv⟩ := ht z hz'
      refine ⟨hS,hk,hv,?_⟩
      rw [← hj]
      exact in_box z (pos z hS hk)
    -- 在每一组内插值，把两种上界合成带可求和权重的上界。
    obtain ⟨h₁,h₂⟩ := boxes N hn _ hy (part j) hu
    exact interpolate_box _ _ _ _ _ _ _ hd hd' he he' hc hn'
      (zero_lt_one.trans_le hy) h₁ h₂
  -- 各权重非负，故已占用尺度的权重和不超过完整几何级数。
  have hsum : (∑ j ∈ U, f j) ≤ B :=
    (box_sum d hd).sum_le_tsum U (fun j _ => fnn j)
  calc
    (T.card:ℝ) = ∑ j ∈ U, ((part j).card:ℝ) := by rw [hdj,Nat.cast_sum]
    _ ≤ ∑ j ∈ U, C*(N:ℝ)^(1-d)*f j := Finset.sum_le_sum (fun j _ => hlocal j)
    _ = C*(N:ℝ)^(1-d)*∑ j ∈ U, f j := (Finset.mul_sum _ _ _).symm
    _ ≤ C*(N:ℝ)^(1-d)*(B+1) := mul_le_mul_of_nonneg_left
      (hsum.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ = _ := by ring

end Conjectures.Goldbach.SectorPacking.Newton

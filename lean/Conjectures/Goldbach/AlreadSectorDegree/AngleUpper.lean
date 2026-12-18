import Conjectures.Goldbach.AlreadSectorDegree.AngleFrame

/-!
# 把高次小值点的稀疏估计推广到所有标准块

在单个块内只能使用非负性和单射性。牛顿多边形的归纳另需在整个整数格上
取遍某个等差数列，这一条可从大区域的满射性一次得到。先将此性质沿换元传递，
再对每个块使用斜率题的四个局部估计，最后把例外曲线和计数常数合并。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle
open Newton

/-- 在标准扇区只有单射性的情形下，用整个整数格上的值域补全计数所需的假设。 -/
theorem standard {F : Poly} {a : ℝ}
    (hd : 3 ≤ F.totalDegree) (hr : Rich F)
    (hn : ∀ z : Pt, Inside a z.1 z.2 → 0 ≤ value F z)
    (hi : Set.InjOn (value F) {z | Inside a z.1 z.2}) :
    OffSparse F {z | Inside a z.1 z.2} := by
  -- 计数定理以纵轴为起点，先反射交换两轴，单位权重的最高次不变。
  obtain ⟨e,he,_⟩ := total_attained hd
  obtain ⟨M,ht⟩ := top_exists (P := F) ⟨e,he⟩ 1 1
  have top := ht.swap one_pos one_pos
  have sw (z : Pt) : value (swapP F) z = value F z.swap := by simpa using swap_value F z.swap
  have inc (z : Pt) (hz : z ∈ start a) : Inside a z.swap.1 z.swap.2 :=
    ⟨hz.2.1,hz.1,hz.2.2⟩
  have ini : Initial (swapP F) a := by
    refine ⟨⟨one_pos,?_,?_⟩,hr.swap,?_,?_⟩
    · intro z hz _
      rw [sw]
      exact hn _ (inc z hz)
    · intro z hz _ w hw _ eq
      rw [sw,sw] at eq
      exact Prod.swap_injective (hi (x₁ := z.swap) (x₂ := w.swap) (inc z hz) (inc w hw) eq)
    · rw [top.total,← ht.total]
      exact hd
    · rw [top.total]
      exact top
  -- 普通面、尖点、奇权和偶权的估计对这一初始数据逐一适用。
  have h := ini.sparse ⟨TopLayer.strict_sparse,TopLayer.cusp_sparse,
    TopLayer.odd_sparse,TopLayer.even_sparse⟩
  refine swap_chart.transfer ?_ (A := 1) one_pos (fun z => by simp [swap_value]) h
  intro z hz
  exact ⟨hz.2.1,hz.1,hz.2.2⟩

/-- 对整个整数格而言，单模矩阵变换不丢失任何给定的多项式值。 -/
theorem Frame.rich (A : Frame) (hu : A.unit) {F : Poly} (hr : Rich F) : Rich (A.pull F) := by
  obtain ⟨K,hK,h⟩ := hr
  refine ⟨K,hK,fun n => ?_⟩
  -- 用原像点的逆坐标取得相同的目标值。
  obtain ⟨z,hz⟩ := h n
  exact ⟨A.inv.act z,by rw [pull_value,A.right hu,hz]⟩

/-- 单个块上借用大区域的整体值域。仅需限定在这个块上的点值非负且互异。 -/
theorem Frame.sparse (A : Frame) (hu : A.unit) {F : Poly} {a : ℝ}
    (hd : 3 ≤ F.totalDegree) (hr : Rich F)
    (hn : ∀ z ∈ piece A a, 0 ≤ value F z)
    (hi : Set.InjOn (value F) (piece A a)) :
    OffSparse F (piece A a) := by
  have mem (z : Pt) (hz : Inside a z.1 z.2) : A.act z ∈ piece A a := ⟨z,hz,rfl⟩
  -- 从标准扇区送到当前块，把函数值、单射性与次数传递到拉回多项式。
  have h : OffSparse (A.pull F) {z | Inside a z.1 z.2} := by
    refine standard (by rwa [A.degree hu]) (A.rich hu hr) ?_ ?_
    · intro z hz
      rw [pull_value]
      exact hn _ (mem z hz)
    · intro z hz w hw e
      rw [pull_value,pull_value] at e
      exact A.injective hu (hi (mem z hz) (mem w hw) e)
  -- 再沿逆矩阵拉回计数估计，包含两条边界与原点。
  refine (A.backward hu).transfer ?_ (A := 1) one_pos ?_ h
  · rintro _ ⟨z,hz,rfl⟩
    rwa [A.left hu]
  · intro z
    rw [pull_value,A.right hu]
    simp

/-- 任意非空有限并上的高次多项式，若满足整数模型的假设，就有曲线外次数节省。 -/
theorem upper {S : Set Pt} {F : Poly} {K : ℕ}
    (hs : Covered S) (hk : 0 < K) (hf : Bij F S K) (hd : 3 ≤ F.totalDegree) :
    OffSparse F S := by
  -- 满射只在这里使用一次，分割成小块后不会再假设任何一块本身满射。
  have hr : Rich F := by
    refine ⟨K,hk,fun n => ?_⟩
    obtain ⟨z,_,hz⟩ := hf.surjOn (Set.mem_range_self n)
    exact ⟨z,hz⟩
  have aux := hs (fun U => U ⊆ S → OffSparse F U)
  refine aux ?_ ?_ Set.Subset.rfl
  · intro A a hu _ sub
    refine A.sparse hu hd hr ?_ (hf.injOn.mono sub)
    intro z hz
    obtain ⟨n,hn⟩ := hf.mapsTo (sub hz)
    change (K:ℤ)*n = value F z at hn
    rw [← hn]
    positivity
  · intro U V hu hv sub
    -- 并集的估计允许边界重叠，每一侧都使用同一个大区域的值域。
    exact (hu (Set.Subset.trans Set.subset_union_left sub)).union
      (hv (Set.Subset.trans Set.subset_union_right sub))

end Conjectures.Goldbach.SectorPacking.Angle

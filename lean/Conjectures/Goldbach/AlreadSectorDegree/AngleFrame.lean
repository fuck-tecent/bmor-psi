import Conjectures.Goldbach.AlreadSectorDegree.AngleBasic

/-!
# 整基变换与次数

先对线性代入逐项证明总次数不增加。再在整数格上验证逆代入后处处取原值，
由格点上的多项式恒等原理得到次数的反向不等式。最后核对计数换元所需的
子格和代入条件，保证换元时没有把有正密度的一族点遗漏在像之外。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle
open Newton MvPolynomial

/-- 两个一次项相加仍至多一次，允许任一系数为零。 -/
theorem linear_degree (a b : ℤ) :
    (C a * X 0 + C b * X 1 : Poly).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

/-- 一次式的 n 次幂，其总次数至多为 n。 -/
theorem linear_power (U : Poly) (hu : U.totalDegree ≤ 1) (n : ℕ) :
    (U^n).totalDegree ≤ n := by
  apply (totalDegree_pow _ _).trans
  simpa using Nat.mul_le_mul_left n hu

/-- 每个单项式经矩阵代入后都是常数乘两个一次式的幂之积。 -/
theorem Frame.degree_le (A : Frame) (F : Poly) : (A.pull F).totalDegree ≤ F.totalDegree := by
  let U : Poly := C A.p * X 0 + C A.q * X 1
  let V : Poly := C A.r * X 0 + C A.s * X 1
  change (aeval ![U,V] F).totalDegree ≤ F.totalDegree
  -- 展开支撑上的有限和，只需检查其中每一个原单项式。
  conv_lhs => rw [as_sum F,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  have h := le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  -- 两个方向的次数分别至多为原来的指数，系数不贡献次数。
  change (C _ * (U^(e 0) * V^(e 1))).totalDegree ≤ _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add
    (linear_power U (linear_degree _ _) _) (linear_power V (linear_degree _ _) _)).trans h)

/-- 对可逆整矩阵，代入及逆代入后的多项式在整个整数格上相等。 -/
theorem Frame.pull_cancel (A : Frame) (hu : A.unit) (F : Poly) :
    A.inv.pull (A.pull F) = F := by
  apply sub_eq_zero.mp
  -- 取步长一的子格，通过求值恒等推出多项式恒等。
  apply grid_zero (m := 1) one_pos
  intro z _
  change eval ![z.1,z.2] (_ - _) = 0
  rw [map_sub]
  change value (A.inv.pull (A.pull F)) z - value F z = 0
  rw [pull_value,pull_value,A.right hu,sub_self]

/-- 两个方向的次数上界合起来说明整基变换保持总次数。 -/
theorem Frame.degree (A : Frame) (hu : A.unit) (F : Poly) :
    (A.pull F).totalDegree = F.totalDegree := by
  refine le_antisymm (A.degree_le F) ?_
  have h := A.inv.degree_le (A.pull F)
  rwa [A.pull_cancel hu] at h

/-- 整系数线性组合保持坐标均为给定模数的倍数这一性质。 -/
theorem Frame.grid (A : Frame) {m : ℤ} {z : Pt} (h : Grid m z) : Grid m (A.act z) := by
  exact ⟨dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2 _),
    dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2 _)⟩

/-- 向标准扇区送回时用逆矩阵，正向作用给出整数系数的逆代入，无需放大。 -/
theorem Frame.backward (A : Frame) (hu : A.unit) : Chart A.inv.act where
  inj := Function.LeftInverse.injective (f := A.inv.act) (g := A.act) (A.right hu)
  pull H := ⟨A.inv.pull H,A.inv.pull_value H⟩
  grid m hm := ⟨m,hm,fun z hz => ⟨A.act z,A.grid hz,A.left hu z⟩⟩
  lift P := ⟨A.pull P,1,one_pos,fun z => by rw [pull_value,A.right hu]; simp⟩

end Conjectures.Goldbach.SectorPacking.Angle

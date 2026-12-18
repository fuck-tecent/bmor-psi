import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftCenter

/-!
# 非对角项给出的高度界

选择含有 j>i 非零项的最大行 i。更高行 l 的纵向次数不超过 l，因此
在 |s| v ≤ T 的区域，高行对第 i 阶导数的总贡献不超过常数乘 v^i T^d。
另一方面，所选行至少按 v^(i+1) 增长。消去 v^i 即可限制纵坐标。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
variable {P : Poly} {a b : ℝ} {m d : ℕ} {c : ℕ → ℕ → ℝ}

/-- 选取最大行并给出更高行的系数消失条件。 -/
theorem ShiftExpansion.last_row (h : ShiftExpansion P a b m d c)
    (off : ∃ i j, i < j ∧ c i j ≠ 0) :
    ∃ i ≤ d, (∃ j, i < j ∧ c i j ≠ 0) ∧ ∀ l > i, ∀ j > l, c l j = 0 := by
  classical
  -- 在有限行号中筛出含有纵向次数大于行号的非零项的行。
  let E := (Finset.range (d+1)).filter (fun i => ∃ j, i < j ∧ c i j ≠ 0)
  obtain ⟨u,v,hu,hv⟩ := off
  have he : E.Nonempty := by
    have huv := not_lt.mp (mt (h.degree u v) hv)
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),v,hu,hv⟩⟩
  -- 取最大候选行号，此后的行一旦也有这样的项，就与最大性矛盾。
  obtain ⟨hr,hm⟩ := Finset.mem_filter.mp (Finset.max'_mem E he)
  refine ⟨E.max' he,Nat.le_of_lt_succ (Finset.mem_range.mp hr),hm,?_⟩
  intro l hl j hj
  by_contra h'
  have hlj := not_lt.mp (mt (h.degree l j) h')
  have he' : l ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),j,hj,h'⟩
  exact (not_le_of_gt hl) (Finset.le_max' E l he')

/-- 从第 i+1 行开始，纵向次数不超过行号的各项可一起用 |s|v 控制。 -/
theorem diagonal_tail (d i : ℕ) (c : ℕ → ℕ → ℝ)
    (hz : ∀ l > i, ∀ j > l, c l j = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s v T : ℝ, 1 ≤ v → 1 ≤ T → |s| * v ≤ T →
      |s*shiftTail d c i (i+1) s v| ≤ C*T^d*v^i := by
  -- 对高于 i 的每一行，消失条件把纵向次数限制在该行号以内。
  have he (l : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ v : ℝ, 1 ≤ v → i < l →
      |shiftRow d c l v| ≤ A*v^l := by
    by_cases hl : i < l
    · obtain ⟨A,ha,hA⟩ := shiftRow_upper d c l l (hz l hl)
      exact ⟨A,ha,fun v hv _ => hA v hv⟩
    · exact ⟨1,one_pos,fun _ _ hn => (hl hn).elim⟩
  choose A ha hA using he
  -- 下降阶乘只依赖行号，可以和各行的常数一起求和。
  let B (l : ℕ) := (l.descFactorial i:ℝ)*A l
  have hnn (l : ℕ) : 0 ≤ B l := mul_nonneg (Nat.cast_nonneg _) (ha l).le
  let C := ∑ l ∈ Finset.Icc (i+1) d, B l
  have hc : 0 ≤ C := Finset.sum_nonneg (fun l _ => hnn l)
  refine ⟨C+1,by positivity,?_⟩
  intro s v T hv ht hs
  have hp := zero_lt_one.trans_le hv
  have ht' := zero_lt_one.trans_le ht
  unfold shiftTail
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := C*T^d*v^i) ?_ ?_)
  · unfold C
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    obtain ⟨hli,hld⟩ := Finset.mem_Icc.mp hl
    -- 把每个偏移因子与一个纵坐标因子配对，各行都留下相同的 v 的 i 次幂。
    rw [abs_mul,abs_mul,abs_mul,Nat.abs_cast,abs_pow]
    calc
      _ ≤ |s| * ((l.descFactorial i:ℝ)*(A l*v^l)*|s|^(l-(i+1))) := by
        gcongr
        exact hA l v hv hli
      _ = B l*(|s| * v)^(l-i)*v^i := by
        rw [mul_pow,show l-i = l-(i+1)+1 by omega,pow_succ]
        conv_lhs => rw [show v^l = v^(l-(i+1)+1)*v^i by rw [← pow_add]; congr 1; omega]
        unfold B
        ring
      -- 由于 T 至少为一，可把剩余的不同幂次统一放大到 d 次。
      _ ≤ B l*T^d*v^i := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (hnn l)
        exact (pow_le_pow_left₀ (by positivity) hs _).trans (pow_le_pow_right₀ ht (by omega))
  · gcongr
    exact le_add_of_nonneg_right zero_le_one

end Conjectures.Goldbach.SectorPacking.Newton

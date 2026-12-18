import Conjectures.Goldbach.AlreadSectorDegree.AngleHalf

/-!
# 任意闭角区间上的有限标准块覆盖

先处理角宽小于 π 的情形。选一条内部整格射线，按与它的有向面积正负分成两半。
每一半都等于一个单位行列式矩阵作用后的标准扇区。再按角宽所需的 π 的倍数归纳，
每次在参数区间的中点分割。全程保留原点与两条边界，也允许角区间绕行多周。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle

open Newton Real

/-- 两条边界的有向面积与任意两个格向量的行列式满足二维行列式恒等式。 -/
theorem cut_identity (s t : ℝ) (w z : Pt) :
    cut s w * cut t z - cut t w * cut s z = sin (t-s) * (area w z:ℝ) := by
  simp only [cut,turn,area,sin_sub,Int.cast_sub,Int.cast_mul]
  ring

/-- 内部整向量把小扇区精确分成两个闭半扇区，两者可共享中间射线。 -/
theorem slice_halves {s t : ℝ} (hst : s < t) (hπ : t-s < π)
    {w : Pt} (hs : 0 < cut s w) (ht : cut t w < 0) :
    slice s t = half s 1 w ∪ half t (-1) w := by
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hst) hπ
  ext z
  rw [slice_small hst hπ,Set.mem_union]
  simp only [half,Set.mem_ofPred_eq,boundary,Int.cast_one,Int.cast_neg,one_mul,neg_one_mul,
    neg_neg,neg_nonneg]
  constructor
  · rintro ⟨h₁,h₂⟩
    -- 对原扇区内的点，只需按它位于内部射线的哪一侧分类。
    rcases le_total (area w z) 0 with h|h
    · exact Or.inl ⟨h₁,h⟩
    · exact Or.inr ⟨h₂,h⟩
  · have he := cut_identity s t w z
    -- 反过来，内部射线的严格符号确保半扇区中自动满足另一侧边界约束。
    rintro (⟨h₁,h⟩|⟨h₂,h⟩)
    · refine ⟨h₁,?_⟩
      have hn := mul_nonpos_of_nonneg_of_nonpos hp.le (show (area w z:ℝ) ≤ 0 by exact_mod_cast h)
      have hb := mul_nonpos_of_nonpos_of_nonneg ht.le h₁
      by_contra! bad
      linarith [mul_pos hs bad]
    · refine ⟨?_,h₂⟩
      have hn := mul_nonneg hp.le (show (0:ℝ) ≤ area w z by exact_mod_cast h)
      have hb := mul_nonpos_of_nonneg_of_nonpos hs.le h₂
      by_contra! bad
      linarith [mul_pos_of_neg_of_neg ht bad]

/-- 一个标准块直接满足有限并归纳原理。 -/
theorem covered_piece (A : Frame) (a : ℝ) (hA : A.unit) (ha : 0 < a) :
    Covered (piece A a) :=
  fun _ base _ => base A a hA ha

/-- 已经取得有限覆盖的两个集合取并，仍满足同一归纳原理。 -/
theorem Covered.union {U V : Set Pt} (hu : Covered U) (hv : Covered V) : Covered (U ∪ V) :=
  fun P base add => add U V (hu P base add) (hv P base add)

/-- 宽度严格小于 π 时只需两个标准块。 -/
theorem geometric_small {s t : ℝ} (hst : s < t) (hπ : t-s < π) : Covered (slice s t) := by
  obtain ⟨w,u,hs,ht,hu⟩ := interior_basis hst hπ
  have hs' : 0 < boundary s 1 w := by simpa [boundary] using hs
  have ht' : 0 < boundary t (-1) w := by simpa [boundary] using ht
  -- 两个符号共用第一列，第二列分别向相应外侧边界调整。
  obtain ⟨A,a,hA,ha,eA⟩ := half_piece (Or.inl rfl) hu hs'
  obtain ⟨B,b,hB,hb,eB⟩ := half_piece (Or.inr rfl) hu ht'
  rw [slice_halves hst hπ hs ht,eA,eB]
  exact (covered_piece A a hA ha).union (covered_piece B b hB hb)

/-- 按一个中间角分割参数区间，闭边界的重复出现不改变并集。 -/
theorem slice_split {s u t : ℝ} (hu : s ≤ u) (hv : u ≤ t) :
    slice s t = slice s u ∪ slice u t := by
  ext z
  constructor
  · rintro ⟨r,θ,hr,hs,ht,he⟩
    rcases le_total θ u with h|h
    · exact Or.inl ⟨r,θ,hr,hs,h,he⟩
    · exact Or.inr ⟨r,θ,hr,h,ht,he⟩
  · rintro (⟨r,θ,hr,hs,h,he⟩|⟨r,θ,hr,h,ht,he⟩)
    · exact ⟨r,θ,hr,hs,h.trans hv,he⟩
    · exact ⟨r,θ,hr,hu.trans h,ht,he⟩

/-- 若角宽小于 nπ，则可有限分割到小角情形。 -/
theorem geometric_bounded (n : ℕ) (s t : ℝ) (h : s < t) (hl : t-s < (n:ℝ)*π) :
    Covered (slice s t) := by
  induction n generalizing s t with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hl
    linarith
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hl
    by_cases hπ : t-s < π
    · exact geometric_small h hπ
    -- 尚未进入小角情形时有 n ≥ 1，故 t−s < nπ+π ≤ 2nπ。
    have hn : 1 ≤ n := by
      by_contra! bad
      have ez : n = 0 := by omega
      rw [ez,Nat.cast_zero,zero_mul,zero_add] at hl
      exact hπ hl
    have hbound : π ≤ (n:ℝ)*π :=
      le_mul_of_one_le_left pi_pos.le (by exact_mod_cast hn)
    let u := (s+t)/2
    have hu : s < u := by unfold u; linarith
    have hv : u < t := by unfold u; linarith
    rw [slice_split hu.le hv.le]
    exact (ih s u hu (by unfold u; linarith)).union (ih u t hv (by unfold u; linarith))

/-- 任意正角宽的闭角扇区格点可表示为有限个标准斜率扇区的整格像之并。 -/
theorem geometric (s t : ℝ) (h : s < t) : Covered (slice s t) := by
  -- 实角宽有自然数倍 π 作严格上界，不必对两个端点作周期归约。
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/π)
  exact geometric_bounded n s t h ((div_lt_iff₀ pi_pos).mp hn)

end Conjectures.Goldbach.SectorPacking.Angle

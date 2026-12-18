import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftTail

/-!
# 重根处的最高系数与中心平移

记 q=d−m。在第 m 行，纵向最高次为 q，首项不为零。在第 m−1 行，
最高次项由重根条件消失，次高项由中心平移消失，故只剩 q−1 次及以下。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
variable {P : Poly} {a b : ℝ} {m d : ℕ} {c : ℕ → ℕ → ℝ}

/-- 中心平移后，第 m−1 行相对主行至少低一个纵向次数。 -/
theorem ShiftExpansion.center_bound (h : ShiftExpansion P a b m d c)
    (hm : 1 ≤ m) (hd : m < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      |shiftRow d c (m-1) v| ≤ C*v^(d-m-1) := by
  refine shiftRow_upper d c _ _ ?_
  intro j hj
  -- 区分次高层、最高层和超出次数的项，分别应用平移消去、根重数和次数界。
  rcases lt_trichotomy (m-1+j) d with h₁|h₁|h₁
  · rw [show j=d-m by omega]
    exact h.center
  · exact h.vanish _ _ h₁ (by omega)
  · exact h.degree _ _ h₁

/-- 抽出第 m 行首项之后，余项同样低至少一次。 -/
theorem ShiftExpansion.main_bound (h : ShiftExpansion P a b m d c) (hd : m < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      |shiftRow d c m v - c m (d-m)*v^(d-m)| ≤ C*v^(d-m-1) := by
  let q := d-m
  -- 把最高幂的系数置零，余下系数就能应用低一次的行估计。
  let t (i j : ℕ) := if j = q then (0:ℝ) else c i j
  have hz (j : ℕ) (hj : d-m-1 < j) : t m j = 0 := by
    by_cases he : j = q
    · simp [t,he]
    · have hq : d < m+j := by unfold q at he; omega
      simp [t,he,h.degree _ _ hq]
  obtain ⟨C,hc,hb⟩ := shiftRow_upper d t m (d-m-1) hz
  refine ⟨C,hc,?_⟩
  intro v hv
  -- 逐项相减时，只有纵向次数等于 q 的一项留下。
  have he : shiftRow d c m v - shiftRow d t m v = c m q * v^q := by
    unfold shiftRow
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single q]
    · simp [t]
    · intro j _ hj
      simp [t,hj]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by unfold q; omega))).elim
  rw [show shiftRow d c m v - c m (d-m)*v^(d-m) = shiftRow d t m v from
    sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))]
  exact hb v hv

/-- 各次横向偏导共用同一个主要系数公式。 -/
noncomputable def shiftHead (d m k : ℕ) (c : ℕ → ℕ → ℝ) : ℝ :=
  (m.descFactorial k:ℝ)*c m (d-m)

/-- 在第 m 阶以前，主系数在求导中始终保持非零。 -/
theorem ShiftExpansion.head_ne (h : ShiftExpansion P a b m d c) (k : ℕ) (hk : k ≤ m) :
    shiftHead d m k c ≠ 0 :=
  -- 求导阶数不超过 m，因而下降阶乘和原最高层系数都非零。
  mul_ne_zero (by exact_mod_cast mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr hk)) h.leader

/-- 所有行号至少为 m 的部分都由第 m 行首项近似，误差按 1+|s| 增长。 -/
theorem ShiftExpansion.tail_main (h : ShiftExpansion P a b m d c) (hd : m < d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s v : ℝ, 1 ≤ v → |s| ≤ v →
      |shiftTail d c k m s v - shiftHead d m k c*v^(d-m)| ≤ C*(1+|s|)*v^(d-m-1) := by
  -- 分别估计第 m 行扣去首项后的余量和从下一行开始的尾部。
  obtain ⟨A,ha,hA⟩ := h.main_bound hd
  obtain ⟨B,hb,hB⟩ := h.tail_growth k (m+1)
  let r : ℝ := m.descFactorial k
  have hr : 0 ≤ r := Nat.cast_nonneg _
  refine ⟨r*A+B,by positivity,?_⟩
  intro s v hv hs
  have hp := zero_lt_one.trans_le hv
  have h' := hB s v hv hs
  rw [← Nat.sub_sub] at h'
  -- 分离第 m 行后，后续各行多出的公共因子 s 产生线性误差。
  have he : shiftTail d c k m s v - shiftHead d m k c*v^(d-m) =
      r*(shiftRow d c m v - c m (d-m)*v^(d-m)) + s*shiftTail d c k (m+1) s v := by
    rw [shiftTail_step d c k m s v hd.le]
    unfold r shiftHead
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hr,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hA v hv) hr)
    (mul_le_mul_of_nonneg_left h' (abs_nonneg _))).trans ?_
  have h₁ : 0 ≤ (B+r*A*|s|)*v^(d-m-1) := by positivity
  linarith

end Conjectures.Goldbach.SectorPacking.Newton

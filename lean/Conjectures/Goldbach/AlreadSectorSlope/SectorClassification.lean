import Conjectures.Goldbach.AlreadSectorSlope.SectorCompress
import Conjectures.Goldbach.AlreadSectorSlope.SectorDegreeMultiple

/-!
# 方向分类与四类局部估计的接口

先把横坐标的尺度指数限制在一以内。压缩面在 a^k 处的根重数为 m，
若该数的代数次数为 e，则压缩面的次数至少是 em。
把它与最高层权重的整数表达式合并，逐项调用临界参数分类。
内层面正根至少二重。第一次齐次分解允许单根，但总次数至少三。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

/-- 将普通方向、尖点方向及两种斜率一方向的四条局部计数定理列为明确前提。 -/
structure Branches : Prop where
  /-- 严格阈值 n+(n+k)m < M 给出的普通方向估计。 -/
  ordinary : ∀ {P : Poly} {n k M m : ℕ} {a : ℝ},
    TopLayer P n k M → 0 < n → 0 < k → n ≤ k → 0 < a →
    m = (asReal (face P n k M 0)).rootMultiplicity a → 0 < m → n+(n+k)*m < M →
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band ((n:ℝ)/k) a δ V)
  /-- 斜率 2/3、权重 12、二重根的临界估计。 -/
  cusp : ∀ {P : Poly} {a : ℝ}, TopLayer P 2 3 12 → 0 < a →
    2 = (asReal (face P 2 3 12 0)).rootMultiplicity a →
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band ((2:ℝ)/3) a δ V)
  /-- 斜率一、权重 2m+1 方向的局部估计。 -/
  odd : ∀ {P : Poly} {m : ℕ} {a : ℝ}, TopLayer P 1 1 (2*m+1) → 1 ≤ m → 0 < a →
    Irrational a → IsAlgebraic ℚ a → (minpoly ℚ a).natDegree ≤ 3 →
    m = (asReal (face P 1 1 (2*m+1) 0)).rootMultiplicity a →
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band 1 a δ V)
  /-- 斜率一、权重 2m 的局部估计，还需整倍数值域条件。 -/
  even : ∀ {P : Poly} {m : ℕ} {a : ℝ}, TopLayer P 1 1 (2*m) → 2 ≤ m → 0 < a →
    Irrational a → IsAlgebraic ℚ a → (minpoly ℚ a).natDegree = 2 →
    m = (asReal (face P 1 1 (2*m) 0)).rootMultiplicity a → Rich P →
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band 1 a δ V)

variable {P : Poly} {S : Set Pt} {r R n k M m : ℕ} {a : ℝ}

/-- 若整个方向带有曲线外上界，取原区域为全平面即可得到局部结论。 -/
theorem near_univ {L : ℝ}
    (h : ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band L a δ V)) :
    Near P Set.univ L a := by
  obtain ⟨δ,V,hd,hv,hs⟩ := h
  exact ⟨δ,V,hd,hv,hs.mono (Set.inter_subset_right)⟩

/-- 对 n ≤ k 的非消去方向，用重数与最小多项式的次数选择四类计数结论中的一类。 -/
theorem Branches.classify (B : Branches) (rich : Rich P)
    (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k) (hle : n ≤ k)
    (cp : Nat.Coprime n k) (ha : 0 < a) (hr : (asReal (face P n k M 0)).IsRoot a)
    (hirr : n = 1 → Irrational (a^k))
    (hm : m = (asReal (face P n k M 0)).rootMultiplicity a)
    (good : 2 ≤ m ∨ (n = 1 ∧ k = 1 ∧ 3 ≤ M)) :
    Near P Set.univ ((n:ℝ)/k) a := by
  -- 最高层非空且 a 是根，故 m 为正。
  have mp := (rootMultiplicity_pos (asReal_ne ((face_nonzero hn hk 0).mpr h.1))).mpr hr
  rw [← hm] at mp
  -- 从压缩面取得权重分解和代数次数乘重数的下界。
  obtain ⟨hq,hqr,eq⟩ := compress_root h hn hk cp ha hr
  obtain ⟨i,j,hw⟩ := compressed_degree hq
  obtain ⟨halg,hd⟩ := degree_multiple hq hqr
  rw [← eq,← hm,Nat.mul_comm] at hd
  have hpos := minpoly.natDegree_pos halg.isIntegral
  -- 当 n = 1 时，去掉可换元方向后 a^k 为无理数，代数次数至少二。
  have hnr : n = 1 → 2 ≤ (minpoly ℚ (a^k)).natDegree :=
    fun e => degree_irr (hirr e) halg
  -- 既约性保证 n = k 只有 n = k = 1 一种可能。
  have rn : n = 1 ∨ n < k := by
    rcases hle.eq_or_lt with rfl|lt
    · left
      simpa [Nat.Coprime] using cp
    · exact Or.inr lt
  -- 调用纯自然数分类。低权单根由内层重根条件或初始总次数下界排除。
  rcases critical_weights n k m i j _ _ M hn hk rn mp hpos hnr hd hw with
      lt|⟨low,one⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,hdeg⟩|⟨rfl,rfl,rfl,hdeg⟩
  · exact near_univ (B.ordinary h hn hk hle ha hm mp lt)
  · omega
  · exact near_univ (by simpa using B.cusp h ha hm)
  -- 当 n = k = 1 时，a^k 就是 a，奇权分支所需代数次数上界随之成立。
  · have hia := hirr rfl
    rw [pow_one] at hia halg hdeg
    rw [Nat.cast_one,div_one]
    exact near_univ (B.odd h mp ha hia halg hdeg hm)
  -- 偶权分支必须有 m ≥ 2 且方向恰为二次无理数。
  · have hia := hirr rfl
    rw [pow_one] at hia halg hdeg
    rw [Nat.cast_one,div_one]
    exact near_univ (B.even h (by omega) ha hia halg hdeg hm rich)

/-- 归纳结点的任一剩余方向均能归入四类局部情形，必要时先交换坐标。 -/
theorem Branches.remaining (B : Branches) (h : Panel P S r R) : Remaining P r := by
  intro n k M hn hk cp hl hi a ha hr hi₁ hi₂
  -- 内层面的非负性来自子格近似。
  have pos := h.positive_face hn hk hl hi
  rcases le_or_gt n k with le|lt
  · exact B.classify h.rich hi hn hk le cp ha hr hi₂ rfl
      (Or.inl (pos.double hi hn hk ha hr))
  -- 斜率大于一时交换横纵轴，面上的根和非负性都能传递。
  apply Near.exchange hn hk ha
  have sw := hi.swap hn hk
  have sr := hi.swap_root hn ha hr
  have sp := pos.swap hi hn hk
  have hb : 0 < (1/a)^((k:ℝ)/n) := by positivity
  refine B.classify h.rich.swap sw hk hn lt.le cp.symm hb sr ?_ rfl
    (Or.inl (sp.double sw hk hn hb sr))
  -- 交换后的分子为一时，新的幂次方向等于 1/a，仍为无理数。
  intro he
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
    he,Nat.cast_one,Real.rpow_one,one_div,irrational_inv_iff]
  exact hi₁ he

/-- 结合方向分类、有限覆盖及换元归纳，得到每个归纳结点的正扇带上界。 -/
theorem Branches.thin (B : Branches) (h : Panel P S r R) : Thin P r :=
  h.thin (fun _ _ _ _ h' => B.remaining h')

end Conjectures.Goldbach.SectorPacking.Newton

import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeWeightedDegrees

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M27881 -/
/- 用维特向量标架和格拉姆矩阵描述模的作用。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 汇集box、cPair等数据。 -/
class MetricCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  cPair : X → X → ℝ
  matE : ∀ x y, cPair x y = cPair y x
  distsub : ∀ x y, dist x y ^ 2 = cPair x x + cPair y y - 2 * cPair x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  mat9 : ∀ (t : ℝ≥0) x y, cPair (t • x) y = t * cPair x y
  hMatrixBound_8 : ∀ z x y, cPair z x + cPair z y ≤ cPair z (box x y)
  boxMidEqL : ∀ x y, box x y = box y x
  boxEqTop : ∀ x, box x 0 = x
  boxE : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  addEqOneSmulGe : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  hMatrixEq : ∀ x y, cPair (box x y) (box x y) = cPair x x + cPair y y + 2 * cPair x y
  hDistBound_8 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'
export MetricCone (cPair)
/-- 取radius为dist x 0。 -/
noncomputable abbrev radius {X : Type*} [MetricCone X] (x : X) : ℝ := dist x 0
section PtsBijOnCond
variable {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y]
/-- 由RMA.matE推出RMA.cPair恒等式。 -/
theorem matrixEq_484 (x y : Y) : RMA.cPair x y = RMA.cPair y x := RMA.matE x y
/-- 改写后证明距离恒等式。 -/
theorem distEqMatrix (x y : Y) : dist x y ^ 2 = RMA.cPair x x + RMA.cPair y y - 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.intIoi]
/-- 由RMA.mat4推出RMA.cPair恒等式。 -/
theorem matrixEq_543 (t : ℝ≥0) (x y : Y) : RMA.cPair (t • x) y = t * RMA.cPair x y := RMA.mat4 t x y
/-- 由RMA.boxMidEqL推出RMA.box恒等式。 -/
theorem boxEq_11 (x y : Y) : RMA.box x y = RMA.box y x := RMA.boxMidEqL x y
/-- 由RMA.boxEqTop推出RMA.box恒等式。 -/
theorem boxEqX (x : Y) : RMA.box x 0 = x := RMA.boxEqTop x
/-- 由RMA.boxE推出RMA.box恒等式。 -/
theorem boxEq_7 (t : ℝ≥0) (x y : Y) : t • RMA.box x y = RMA.box (t • x) (t • y) :=
  RMA.boxE t x y
/-- 由RMA.add5推出RMA.box恒等式。 -/
theorem boxEqAdd (s t : ℝ≥0) (x : Y) : RMA.box (s • x) (t • x) = (s + t) • x :=
  RMA.add5 s t x
/-- 改写后证明RMA.cPair恒等式。 -/
theorem matrixEq_774 (x y : Y) : RMA.cPair (RMA.box x y) (RMA.box x y) =
    RMA.cPair x x + RMA.cPair y y + 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.matEqPow, RMA.powEqMat]
/-- 化简后证明距离的上界。 -/
theorem distBound_182 (x y y' : Y) : dist (RMA.box x y) (RMA.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using RMA.distBd x y x y'
end PtsBijOnCond
/-- 组合各分量定义toMetricSpaceSubtype。 -/
noncomputable abbrev MetricCone.toMetricSpaceSubtype {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, RMA.box x y ∈ S) :
    MetricCone S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨RMA.box x.1 y.1, hb _ x.2 _ y.2⟩
  cPair x y := RMA.cPair x.1 y.1
  matE x y := matrixEq_484 x.1 y.1
  distsub x y := distEqMatrix x.1 y.1
  zero_smul' x := Subtype.ext (RMA.zero_smul' x.1)
  mat9 t x y := matrixEq_543 t x.1 y.1
  hMatrixBound_8 z x y := RMA.matBd z.1 x.1 y.1
  boxMidEqL x y := Subtype.ext (boxEq_11 x.1 y.1)
  boxEqTop x := Subtype.ext (boxEqX x.1)
  boxE t x y := Subtype.ext (boxEq_7 t x.1 y.1)
  addEqOneSmulGe s t x := Subtype.ext (boxEqAdd s t x.1)
  hMatrixEq x y := matrixEq_774 x.1 y.1
  hDistBound_8 x y y' := distBound_182 x.1 y.1 y'.1
namespace MetricCone
variable {X : Type*} [MetricCone X]
/-- 改写后证明cPair为零。 -/
@[simp] theorem matrixEqZero_100 (x : X) : cPair 0 x = 0 := by
  rw [← zero_smul' x, mat9, NNReal.coe_zero, zero_mul]
/-- 改写后证明cPair为零。 -/
@[simp] theorem matrixEqZero_37 (x : X) : cPair x 0 = 0 := by rw [matE, matrixEqZero_100]
/-- 改写后证明幂恒等式。 -/
theorem powEqRk (x : X) : radius x ^ 2 = cPair x x := by
  rw [distsub, matrixEqZero_37, matrixEqZero_37, mul_zero, add_zero, sub_zero]
/-- 改写后证明两项为零。 -/
@[simp] theorem valueEqZero_655 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
/-- 改写后证明cPair恒等式。 -/
theorem matrixEq_90 (t : ℝ≥0) (x y : X) : cPair x (t • y) = t * cPair x y := by rw [matE, mat9, matE]
/-- 整理多项式得cPair恒等式。 -/
theorem lowE (x y : X) : cPair x y = (radius x ^ 2 + radius y ^ 2 - dist x y ^ 2) / 2 := by
  rw [powEqRk, powEqRk, distsub]
  ring
/-- 由线性关系推出cPair的上界。 -/
theorem matLeMul (x y : X) : |cPair x y| ≤ radius x * radius y := by
  have h₁ : dist x y ≤ radius x + radius y := dist_triangle_right x y 0
  have h₂ : |radius x - radius y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [lowE, abs_le]
  constructor <;> linarith
/-- 整理多项式得距离恒等式。 -/
theorem distE (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, distsub, distsub]
  simp only [mat9, matrixEq_90]
  ring
/-- 改写后证明radius恒等式。 -/
theorem val3 (t : ℝ≥0) (x : X) : radius (t • x) = t * radius x := by
  rw [radius, radius, ← distE, valueEqZero_655]
/-- 整理多项式得距离恒等式。 -/
theorem distEq_41 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * radius x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, distsub, powEqRk]
  simp only [mat9, matrixEq_90]
  ring
/-- 用反证法证明差的上界。 -/
theorem matrixLeDist_5 (x y y' : X) : cPair x y - cPair x y' ≤ radius x * dist y y' := by
  have signE : ∀ t : ℝ≥0, t * (2 * (cPair x y - cPair x y' - radius x * dist y y')) ≤
      cPair y y + 2 * radius y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * radius x + radius y := val3 t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ cPair y' y' := powEqRk y' ▸ sq_nonneg _
    rw [add_sq, distsub (t • x) y, distsub (t • x) y', mat9 t x y, mat9 t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (cPair x y - cPair x y' - radius x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((cPair y y + 2 * radius y * dist y y' + dist y y' ^ 2) / (2 * (cPair x y - cPair x y' - radius x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (signE t) (not_le.2 ht)
/-- 改写后证明距离的上界。 -/
theorem distBound_201 (x x' y y' : X) : dist ((APF.Ultralimits.MetricCone.box (x) (y))) ((APF.Ultralimits.MetricCone.box (x') (y'))) ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ ((APF.Ultralimits.MetricCone.box (x') (y))) _).trans (add_le_add ?_ (hDistBound_8 x' y y'))
  rw [boxMidEqL x y, boxMidEqL x' y]
  exact hDistBound_8 y x x'
/-- 化简后证明距离的上界。 -/
theorem distBound_71 (x y : X) : dist x ((APF.Ultralimits.MetricCone.box (x) (y))) ≤ radius y := by
  simpa only [boxEqTop, dist_comm (0 : X) y] using hDistBound_8 x 0 y
/-- 由线性关系推出距离的上界。 -/
theorem distBd5 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • ((APF.Ultralimits.MetricCone.box (x) (y)))) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := hMatrixBound_8 z x y
  simp only [distsub, mat9, matrixEq_90, hMatrixEq]
  push_cast
  linarith
/-- 化简后证明Continuous。 -/
theorem contGtMat : Continuous fun p : X × X => cPair p.1 p.2 := by
  simp only [lowE]
  fun_prop
/-- 化简后证明Continuous。 -/
theorem contGt : Continuous fun p : X × X => (APF.Ultralimits.MetricCone.box (p.1) (p.2)) := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => distBound_201 q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
/-- 化简后证明Continuous的下界。 -/
theorem continuousGe_3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [distE, distEq_41]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * radius p.2).tendsto' p 0 (by simp)
end MetricCone
/-- 汇集comb、add7等数据。 -/
structure CombAddEqMatrixCombData (X : Type*) [MetricCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  add7 : ∀ a b, comb (a + b) = (APF.Ultralimits.MetricCone.box (comb a) (comb b))
  spanEq : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  matE95 : ∀ a b, cPair (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j
namespace CombAddEqMatrixCombData
variable {X : Type*} [MetricCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData X ι Γ)
/-- 改写后证明c.comb为零。 -/
theorem combEqZero : c.comb 0 = 0 := by
  rw [← MetricCone.zero_smul' (c.comb 0), ← c.spanEq, smul_zero]
/-- 整理多项式得距离恒等式。 -/
theorem distEqSum (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [MetricCone.distsub, two_mul]
  nth_rw 2 [MetricCone.matE (c.comb a) (c.comb b)]
  simp only [c.matE95, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
/-- 逐点验证Continuous。 -/
theorem continuousComb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.distEqSum, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
/-- 化简后证明和式恒等式。 -/
theorem matrixEq_293 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    cPair (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * cPair (c.comb (e k)) (c.comb a) := by
  simp only [c.matE95, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
/-- 整理多项式得所需的c'存在。 -/
theorem combEq {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : CombAddEqMatrixCombData X κ fun k l => cPair (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.add7, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.spanEq, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.matrixEq_293]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MetricCone.matE, c.matrixEq_293, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MetricCone.matE]
    ring
  · simp [Pi.single_apply]
end CombAddEqMatrixCombData
end APF.Ultralimits
end

/- P.M69968 -/
/- 用维特向量标架和格拉姆矩阵描述模的作用。 -/
section
open scoped NNReal BigOperators
namespace APF.Ultralimits.SumRangeAddComb
/-- 用归纳法证明和式的上界。 -/
theorem distLeD {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [CAT0 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : ℕ → E)
    (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 Nat.one_pos
  | succ j ih =>
    have low := ih w w' fun l hl => h l (by omega)
    have high := ih (fun l => w (2 ^ j + l)) (fun l => w' (2 ^ j + l)) fun l hl => h _ (by omega)
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega, Finset.sum_range_add, Finset.sum_range_add, pow_succ', mul_smul,
      mul_smul, smul_add ((1 / 2 : ℝ≥0) ^ j), smul_add ((1 / 2 : ℝ≥0) ^ j), hf, hf']
    refine (CAT0.distgeodesicle _ _ _ _ (by norm_num)).trans ?_
    linarith
/-- 化简后证明和式的上界。 -/
theorem distLeE_4 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [CAT0 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : Fin (2 ^ j) → E)
    (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have main := distLeD hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa only [dite_eq_left hl] using h ⟨l, hl⟩
  simpa only [Finset.sum_range, Fin.is_lt, dite_eq_left, Fin.eta] using main
variable {X : Type*} [MetricCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData X ι Γ)
/-- 改写后证明和式恒等式。 -/
theorem combEq_9 {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (suppE : Pairwise fun k l => cPair (c.comb (b k)) (c.comb (b l)) = 0) :
    radius (c.comb (∑ k, b k)) ^ 2 = ∑ k, radius (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, cPair (c.comb (∑ k, b k)) (c.comb a) = ∑ k, cPair (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.matrixEq_293 1 b a
  rw [MetricCone.powEqRk, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricCone.matE, lin, MetricCone.powEqRk]
  exact Finset.sum_eq_single k (fun l _ hl => suppE hl) fun hk => absurd (Finset.mem_univ k) hk
/-- 清分母后证明和式的上界。 -/
theorem distLePow_18 (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, radius (c.comb (b l)) ≤ N) (suppE : Pairwise fun k l => cPair (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : radius (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
    rw [combEq_9 c b suppE]
    refine (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ dist_nonneg (hN l) 2).trans_eq ?_
    simp
  rw [split, c.add7, c.spanEq]
  refine (MetricCone.distBound_71 _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [MetricCone.val3, mul_pow]
  refine (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [one_div, inv_pow]
  field_simp
end APF.Ultralimits.SumRangeAddComb
end

/- P.M29457 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 化简后证明共轭绝对值为零。 -/
private lemma houseEqZero_3 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0
/-- 化简后证明共轭绝对值为一。 -/
private lemma houseEqOne_2 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1
/-- 以求和定义supportHouse_2。 -/
private def supportHouse_2 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)
/-- 改写后证明supportHouse_2恒等式。 -/
private lemma supportHouseEqHouse_6 (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    supportHouse_2 ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [houseEqZero_3]
/-- 由sum_nonneg推出supportHouse_2非负。 -/
private lemma supportHouseNonneg_3 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ supportHouse_2 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 分情形证明指数的上界。 -/
private lemma houseLeSupportHouse_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ supportHouse_2 ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [houseEqZero_3] using supportHouseNonneg_3 ℓ η
/-- 化简后证明supportHouse_2为零。 -/
private lemma supportHouseEqZero_3 (ℓ : ℝ) : supportHouse_2 ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [supportHouse_2]
/-- 借助单调性证明和式的上界。 -/
private lemma supportHouseBound_14 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p + q) ≤ supportHouse_2 ℓ p + supportHouse_2 ℓ q := by
  classical
  rw [supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) support_add,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _
/-- 由supportHouse_2推出和式的上界。 -/
private lemma supportHouseBound_5 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_2 ℓ (f i) :=
  Finset.le_sum_of_subadditive (supportHouse_2 ℓ) (supportHouseEqZero_3 ℓ).le (supportHouseBound_14 ℓ) s f
/-- 改写后证明supportHouse_2的上界。 -/
private lemma supportHouseLeHouse_3 (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    supportHouse_2 ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp
/-- 借助单调性证明乘积的上界。 -/
private lemma supportHouseBound_11 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p * q) ≤ supportHouse_2 ℓ p * supportHouse_2 ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (supportHouseBound_5 ℓ _ _).trans ?_
  rw [supportHouse_2, supportHouse_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (supportHouseBound_5 ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring
/-- 改写后证明supportHouse_2为一。 -/
private lemma supportHouseEqOne (ℓ : ℝ) : supportHouse_2 ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp [houseEqOne_2]
/-- 用归纳法证明乘积的上界。 -/
private lemma supportHouseBound_34 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, supportHouse_2 ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouseEqOne]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (supportHouseNonneg_3 ℓ _))
/-- 用归纳法证明幂的上界。 -/
private lemma supportHouseBound_12 (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    supportHouse_2 ℓ (p ^ n) ≤ supportHouse_2 ℓ p ^ n := by
  induction n with
  | zero => simp [supportHouseEqOne]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg_3 ℓ _))
/-- 改写后证明supportHouse_2的上界。 -/
private lemma supportHouseLeHouse_2 (ℓ : ℝ) (a : 𝓞 F) :
    supportHouse_2 ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  simp
/-- 化简后证明supportHouse_2的上界。 -/
private lemma supportHouseLeExp_8 (ℓ : ℝ) (i : Fin r) :
    supportHouse_2 ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (supportHouseLeHouse_3 ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [houseEqOne_2]
/-- 由hμ推出大小关系。 -/
private lemma addLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)
/-- 逐步推得μ.degree的上界。 -/
private lemma degreeLeE {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => addLeTotalDegree h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
/-- 逐步推得基数的上界。 -/
private lemma supportLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (addLeTotalDegree h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp
/-- 由线性关系推出幂的上界。 -/
private lemma powLeExp_21 (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r
/-- 由线性关系推出幂的上界。 -/
private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
/-- 由线性关系推出supportHouse_2的上界。 -/
private lemma supportHouseLeSupport {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    supportHouse_2 ℓ (mvPolyAux_25 s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have hlinAux : ∀ i, supportHouse_2 ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := supportHouseLeHouse_2 (r := r) ℓ (s i)
    have h2 := supportHouseLeExp_8 (F := F) ℓ i
    linarith [supportHouseBound_14 ℓ (C (s i)) (X i), hs i]
  rw [mvPolyAux_25, aeval_def, eval₂_eq']
  refine (supportHouseBound_5 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (supportHouseBound_11 ℓ _ _).trans ?_
  have hconst : supportHouse_2 ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (supportHouseLeHouse_2 ℓ _).trans ?_
    simp
  have hprodA : supportHouse_2 ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (supportHouseBound_34 ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => supportHouseNonneg_3 ℓ _)
      (fun i _ => (supportHouseBound_12 ℓ _ _).trans
        (pow_le_pow_left₀ (supportHouseNonneg_3 ℓ _) (hlinAux i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst hprodA (supportHouseNonneg_3 ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring
/-- 借助单调性证明DegreeHouseCond。 -/
private lemma expAux_78 {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) : DegreeHouseCond ℓ m (mvPolyAux_25 s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨hdegAux, hcoefCore⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefCore 0)
  intro ν _
  refine (houseLeSupportHouse_5 ℓ _ ν).trans ((supportHouseLeSupport hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast supportLeTotalDegree hdegAux
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := powLeExp_4 (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (hcoefCore μ) (pow_le_pow_right₀ one_le_two (degreeLeE hdegAux hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact powLeExp_21 k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring
open Finset.HasAntidiagonal in
/-- 用外延性验证DegreeOfCoeffCond。 -/
private lemma expAux_103 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) (hP' : DegreeOfCoeffCond ℓ k' P' B') :
    DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨hdegAux, hcoefCore⟩ := hP
  obtain ⟨coeffAux_54, hPointSubmEqBy⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefCore 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hPointSubmEqBy 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (hdegAux i) (coeffAux_54 i)), fun ν => ?_⟩
  have htermA : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (hcoefCore _) (hPointSubmEqBy _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have hcardCore : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (supportLeTotalDegree hdegAux)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum htermA
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact powLeExp_21 k r
/-- 按条件分段定义该量。 -/
private def finsuppEquivFunOnFinite_10 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0
/-- 化简后证明两项恒等式。 -/
private lemma arithAllDegreesFormMem (J : Finset (Fin r)) (i : Fin r) :
    finsuppEquivFunOnFinite_10 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppEquivFunOnFinite_10]
/-- 用外延性验证Function.Injective。 -/
private lemma injectiveAux_102 :
    Function.Injective (finsuppEquivFunOnFinite_10 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [arithAllDegreesFormMem] at this
  split_ifs at this <;> simp_all
/-- 改写后证明degree恒等式。 -/
private lemma degreeEqCard_2 (J : Finset (Fin r)) :
    (finsuppEquivFunOnFinite_10 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [arithAllDegreesFormMem]
omit [NumberField F] in
/-- 改写后证明求值恒等式。 -/
private lemma aevalEqPhase (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (finsuppEquivFunOnFinite_10 J) a) = (a : 𝓞 F) * phaseAux s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [phaseAux, arithAllDegreesFormMem, pow_ite, Finset.prod_ite_mem]
/-- 分情形证明J'等条件至少一项成立。 -/
private lemma monomialEqZero (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, finsuppEquivFunOnFinite_10 J = μ ∧
        (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, finsuppEquivFunOnFinite_10 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [injectiveAux_102.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show finsuppEquivFunOnFinite_10 J ≠ μ from fun h' => h ⟨J, h'⟩]
omit [NumberField F] in
/-- 改写后证明所需的P存在。 -/
private lemma aevalEqValue_2 (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : ExpCard ℓ c B) : ∃ P, DegreeOfCoeffCond ℓ 1 P B ∧ aeval s P = valueAux s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (finsuppEquivFunOnFinite_10 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases monomialEqZero c μ with ⟨J, rfl, -⟩ | h
    · rw [arithAllDegreesFormMem]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases monomialEqZero c μ with ⟨J, rfl, h⟩ | h
    · rw [h, degreeEqCard_2]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, valueAux]
    exact Finset.sum_congr rfl fun J _ => aevalEqPhase s J (c J)
/-- 由k'推出NumberFieldHouseCond。 -/
theorem expHP_2 : NumberFieldHouseCond := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => expAux_78 hs hP, fun P P' hP hP' => expAux_103 hP hP',
    fun c hc => aevalEqValue_2 s hc⟩
/-- 由expHP_2推出NumberFieldHouseCond。 -/
theorem expHP : NumberFieldHouseCond := expHP_2
end Arithmetic.AllDegreesForm
end
end

/- P.M09889 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 化简后证明phaseAux恒等式。 -/
private lemma phaseEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]
/-- 按条件分段定义preimageInjective_2。 -/
private def preimageInjective_2 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0
/-- 化简后证明preimageInjective_2恒等式。 -/
private lemma preimageInjectiveEq {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : preimageInjective_2 f c (J.map f) = c J := by
  simp [preimageInjective_2, Finset.preimage_map]
/-- 由定义得preimageInjective_2为零。 -/
private lemma preimageInjectiveEqZero {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (hJA : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : preimageInjective_2 f c J = 0 := by
  unfold preimageInjective_2
  split_ifs with h
  · exact absurd ⟨_, h⟩ hJA
  · rfl
/-- 改写后证明valueAux恒等式。 -/
private lemma valueEq_29 {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : valueAux s (preimageInjective_2 f c) = valueAux (s ∘ f) c := by
  unfold valueAux
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, preimageInjectiveEq,
      phaseEqProd_2, Finset.prod_map, Function.comp_apply]
  · intro J _ hJA
    rw [preimageInjectiveEqZero f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact hJA (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))
/-- 分情形证明ExpCard。 -/
private lemma preimageInjective {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : ExpCard ℓ c B) : ExpCard ℓ (preimageInjective_2 f c) B := by
  intro J
  by_cases hJA : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := hJA
    rw [preimageInjectiveEq, Finset.card_map]
    exact h J₀
  · rw [preimageInjectiveEqZero f c J hJA]
    simpa using hB
/-- 由线性关系推出Λ'。 -/
private lemma expExpLeExp_2 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : NumberFieldLiftValueHouseData s Λ) (hΛ : Λ ≤ Λ') :
    NumberFieldLiftValueHouseData s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.opTgt x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩
/-- 改写后证明两项恒等式。 -/
private lemma ringOfIntegersCoeEqAlgebraMapEq {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]
/-- 改写后证明和式恒等式。 -/
private lemma addEq_577 {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]
/-- 取houseAux_2为K + 1 + ⌈house (x : F)⌉。 -/
private def houseAux_2 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉
/-- 由线性关系推出和式不等。 -/
private lemma houseNeU {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (houseAux_2 K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - houseAux_2 K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [addEq_577, ringOfIntegersCoeEqAlgebraMapEq] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((houseAux_2 K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - houseAux_2 K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [houseAux_2] at habs hh
  push_cast at habs hh
  linarith
/-- 由线性关系推出houseAux_2的上界。 -/
private lemma houseHouseNonneg {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(houseAux_2 K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold houseAux_2
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith
/-- 由线性关系推出共轭绝对值的上界。 -/
private lemma houseBound_22 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (houseAux_2 K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((houseAux_2 K x : ℤ) : F)
  rw [house_intCast] at h
  have := houseHouseNonneg K x
  rw [addEq_577]
  push_cast at h
  linarith
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addLeMul_30 {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]
/-- 由div_nonneg推出logRootDiscriminant非负。 -/
private lemma rootDiscriminantNonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 由finrank_pos推出维数的上界。 -/
private lemma finrankBound_31 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
/-- 由多项式不等式推出logAux_4至少为一。 -/
private lemma oneBound_57 (F : Type) [Field F] [NumberField F] :
    1 ≤ logAux_4 F := by
  have hl := rootDiscriminantNonneg F
  have hn := finrankBound_31 F
  have h6Aux : (6 : ℝ) ≤ 3 * finrankExp F := by
    unfold finrankExp
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold logAux_4
  linarith [Real.log_le_log (by norm_num) h6Aux]
/-- 由多项式不等式推出维数的上界。 -/
private lemma finrankLeExp_6 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) ∧
      finrankExp F ≤ Real.exp (logAux_4 F) := by
  have hl := rootDiscriminantNonneg F
  have hn := finrankBound_31 F
  have hc : 0 < finrankExp F := by unfold finrankExp; positivity
  have he : Real.exp (logAux_4 F) = 3 * finrankExp F * Real.exp (logRootDiscriminant F) := by
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have hcnAux : (finrank ℚ F : ℝ) ≤ finrankExp F := by
    unfold finrankExp
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith
/-- 由多项式不等式推出对数的上界。 -/
private lemma logLeIndicatorEq (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ indicator2 F := by
  have hn := finrankBound_31 F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold indicator2
  push_cast
  nlinarith
/-- 由多项式不等式推出维数的上界。 -/
private lemma indicatorEqLeExp (F : Type) [Field F] [NumberField F] :
    8 * indicator2 F * finrank ℚ F * finrankExp F ≤
      Real.exp (10 * indicator2 F * logAux_4 F) := by
  obtain ⟨hn, hc⟩ := finrankLeExp_6 F
  have hD := oneBound_57 F
  have hd : (2 : ℝ) ≤ indicator2 F := by
    have : 2 ≤ indicator2 F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h8Aux : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hdd : (indicator2 F : ℝ) ≤ Real.exp (indicator2 F * logAux_4 F) := by
    have := Real.add_one_le_exp ((indicator2 F : ℝ) * logAux_4 F)
    nlinarith
  calc 8 * (indicator2 F : ℝ) * finrank ℚ F * finrankExp F
      ≤ Real.exp 7 * Real.exp (indicator2 F * logAux_4 F) * Real.exp (logAux_4 F) *
          Real.exp (logAux_4 F) := by
        gcongr
        unfold finrankExp
        have := rootDiscriminantNonneg F
        positivity
    _ = Real.exp (7 + indicator2 F * logAux_4 F + logAux_4 F + logAux_4 F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * indicator2 F * logAux_4 F) := by
        apply Real.exp_le_exp.mpr
        nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addLeLam_2 {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have h6Aux : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h8Aux : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h9Aux : d ^ 2 * L = d * (d * L) := by ring
  have h10Aux : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h11Core : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith
/-- 逐点验证该结论。 -/
theorem indicatorEqLeAddLeft : ArithAllDegreesFormCond_24 := by
  intro hNS hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, hHouse_21⟩ := hNS F
  have hd2Core : 2 ≤ indicator2 F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ indicator2 F := by exact_mod_cast hd2Core
  have hD := oneBound_57 F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := logAux_4 F + Real.log ((K : ℝ) + 1) with hL
  have hL1Aux : 1 ≤ L := by linarith
  obtain ⟨oneLeNorm, hTuple, hHouse_14, hHouse_19, hHouse_20, hHouse_22, hHouse_24, hHouse_18⟩ :=
    addLeLam_2 (d := (indicator2 F : ℝ)) (D := logAux_4 F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * indicator2 F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have hExpEqCeilLtAddOne_3 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hbig : Real.exp 1 * Real.exp (200 * indicator2 F * logAux_4 F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * indicator2 F * logAux_4 F) := Real.one_le_exp (by positivity)
  have he2Core : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * indicator2 F * logAux_4 F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ hbig
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hbig
    have hZModEqLinearCombination : 2 ≤ Real.exp 1 * Real.exp (200 * indicator2 F * logAux_4 F) := by
      have := mul_le_mul he2Core hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right hZModEqLinearCombination (by linarith)
  have hToNatEq : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have hFieldTermLeMul : 8 * indicator2 F * finrank ℚ F * finrankExp F ≤ (g : ℝ) := by
    refine (indicatorEqLeExp F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, finrankAux_23⟩ := hCF F g hFieldTermLeMul
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have hExpEqExpLog_3 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have hLogEqLeTrans : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hExpEqExpLeExp_3 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => houseAux_2 K (s₀ i)
  let s' : Fin (r₀ + (indicator2 F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (houseAux_2 K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (indicator2 F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (indicator2 F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (indicator2 F + 1) ↪ Fin (r₀ + (indicator2 F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (indicator2 F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have hCastAddEq : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have hNatAddEqHouse : s' (Fin.natAdd (r₀ + (indicator2 F + 1)) 0) = θ + (houseAux_2 K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have hIcoMem : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have hAddLeFoldl : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := addLeMul_30 hx hX1 hK1 hbig
    linarith
  have logMax_18 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [hExpEqExpLog_3]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (houseBound_22 K (s₀ i)).trans (hAddLeFoldl _ (hs₀ i))
      · rw [hCastAddEq j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact (houseBound_22 K θ).trans (hAddLeFoldl _ hIcoMem)
  set Λ₁ : ℝ := 10 ^ 5 * (indicator2 F : ℝ) ^ 2 * L with cardAux_133
  have hr' : ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ 9 * indicator2 F := by
    have : r₀ + (indicator2 F + 1) + 1 ≤ 9 * indicator2 F := by omega
    exact_mod_cast this
  have hMulBound_27 : ℓ * ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * indicator2 F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, cardAux_133]; exact hHouse_20
  have hHouse_9 : NumberFieldLiftValueHouseData s₀ Λ₁ := expExpLeExp_2 hHouse_21 (by rw [cardAux_133]; exact hHouse_22)
  have hSysEq : NumberFieldLiftValueHouseData s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ hHouse_9 (fun i => hs'₀ i) hLogEqLeTrans hMulBound_27
      (fun i => by
        rw [hExpEqExpLog_3]
        have := houseHouseNonneg K (s₀ i)
        have := hAddLeFoldl _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      logMax_18
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (indicator2 F : ℝ) ^ 2 * L := by rw [cardAux_133]; exact hHouse_24
  have hG : (0 : ℝ) < (2 * g) ^ indicator2 F * g := by positivity
  refine ⟨r₀ + (indicator2 F + 1) + 1, s', Fin.natAdd (r₀ + (indicator2 F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), houseAux_2 K θ, ℓ, ?_, ?_, hNatAddEqHouse, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact houseNeU K (s₀ i) u hu
      · rw [hCastAddEq j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact houseNeU K θ u hu
  · refine ⟨expExpLeExp_2 hSysEq hΛ, logMax_18, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := logLeIndicatorEq F
      have hb0Aux : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (indicator2 F : ℝ) ^ 2 := by gcongr
      unfold expLog
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => preimageInjective_2 e₁ (c i), (2 * g) ^ indicator2 F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => valueAux s' (preimageInjective_2 e₁ (c i))) = fun i => valueAux t (c i) :=
          funext fun i => by rw [valueEq_29, show s' ∘ e₁ = t from funext hCastAddEq]
        rw [this]
        exact hframe
      · exact preimageInjective e₁ (by positivity) (finrankAux_23 i)
/-- 验证该结论。 -/
theorem arithAllDegreesForm_22 : ArithAllDegreesFormCond_24 := indicatorEqLeAddLeft
end Arithmetic.AllDegreesForm
end
end

/- P.M02773 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 要求属于给定集合。 -/
private def SuccH {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)
/-- 由整数约束推出SuccH。 -/
private theorem SuccH.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : SuccH m d x y) (h' : SuccH m e x' y') : SuccH m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this
/-- 化简后证明SuccH。 -/
private theorem SuccH.ackMem {R : Type} [CommRing R] (m : Ideal R) : SuccH m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩
/-- 用归纳法证明SuccH。 -/
private theorem SuccH.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : SuccH m d x y) (k : ℕ) : SuccH m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using SuccH.ackMem m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h
/-- 用归纳法证明SuccH。 -/
private theorem SuccH.inlMemInr {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, SuccH m (d i) (x i) (y i)) :
    SuccH m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using SuccH.ackMem m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用反证法证明Finsupp.single恒等式。 -/
private theorem xEqFinsupp {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have hk1Aux : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [hk1Aux]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra hNeA
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega
/-- 改写后证明系数恒等式。 -/
private theorem coeffEq_117 {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]
/-- 用归纳法证明求值恒等式。 -/
private theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)
/-- 逐点定义mvPolyAux_461。 -/
private def mvPolyAux_461 : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom
/-- 逐点定义mvPolyAux_480。 -/
private def mvPolyAux_480 : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom
/-- 以求和定义mvPolyAux_485。 -/
private def mvPolyAux_485 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((mvPolyAux_461 s g).coeff (Finsupp.single k 1)) * X k
omit [NumberField F] in
/-- 改写后证明mvPolyAux_461恒等式。 -/
private theorem mvPolyEqAlgebraMap_14 (P : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_461 s P = map (algebraMap (𝓞 F) F) (mvPolyAux_25 s P) := by
  rw [mvPolyAux_25, mvP7 (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [mvPolyAux_461, Function.comp_def]
omit [NumberField F] in
/-- 改写后证明系数恒等式。 -/
private theorem mvPolyEq_237 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_461 s P).coeff 0 = mvPolyAux_480 s P := by
  rw [← constantCoeff_eq]
  simp only [mvPolyAux_461, mvPolyAux_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from mvP7 _ _ P]
  simp [Function.comp_def]
/-- 改写后证明属于evalEqZero_4。 -/
private theorem mvPolyIff_15 (P : MvPolynomial (Fin r) ℤ) :
    P ∈ evalEqZero_4 s ↔ mvPolyAux_480 s P = 0 := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp only [mvPolyAux_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (mvP7 (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩
omit [NumberField F] in
/-- 改写后证明属于idealOfVars。 -/
private theorem mvPolyMemIdealOfVars {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeCoeffCond a (mvPolyAux_25 s P) 0) : mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [mvPolyEqAlgebraMap_14, coeff_map, hP x hx]
  simp
/-- 改写后证明属于idealOfVars。 -/
private theorem mvPolyMemIdealOfVars_2 {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ k) :
    mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (mvPolyAux_461 s) (evalEqZero_4 s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, mvPolyEq_237, ← mvPolyIff_15]
    exact hQ
  have := Ideal.mem_map_of_mem (mvPolyAux_461 s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this
/-- 改写后证明SuccH。 -/
private theorem idealOfVarsMvPoly {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ evalEqZero_4 s) :
    SuccH (idealOfVars (Fin r) F) 1 (mvPolyAux_461 s g) (mvPolyAux_485 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases xEqFinsupp x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, mvPolyEq_237, (mvPolyIff_15 s g).1 hg]
      simp [mvPolyAux_485, coeff_C_mul, coeff_X]
    · simp [mvPolyAux_485, coeff_C_mul, coeff_X, Finsupp.single_left_inj]
omit [NumberField F] in
/-- 改写后证明SuccH。 -/
private theorem idealOfVarsMvPoly_2 (c : MvPolynomial (Fin r) ℤ) :
    SuccH (idealOfVars (Fin r) F) 0 (mvPolyAux_461 s c) (C (mvPolyAux_480 s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, mvPolyEq_237, coeff_zero_C, sub_self]
/-- 分情形证明所需的σ存在。 -/
private theorem idealOfVarsEq {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (mvPolyAux_485 s (f j)) = X j := by
  classical
  set c : F := mvPolyAux_480 s t * ((δ : 𝓞 F) : F) with submAux_696
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mvPolyIff_15 s t).2 h)) (by simpa using hδ)
  have mulLeAdd : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, mvPolyAux_480 s (g j) * (mvPolyAux_461 s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (mvPolyAux_461 s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [mvPolyEqAlgebraMap_14, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have qParam5 : P ∈ evalEqZero_4 s := by
      rw [mvPolyIff_15, ← mvPolyEq_237, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P qParam5)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (mvPolyAux_461 s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeffEq_117, mvPolyEq_237,
      (mvPolyIff_15 s _).1 (hf _), (mvPolyIff_15 s P).1 qParam5, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [submAux_696, mul_comm]
    · have hNeA : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, hNeA]
  choose g hg using mulLeAdd
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (mvPolyAux_461 s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * mvPolyAux_480 s (g i j)
  have independentAux_2 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have hCoeffBound : B * H = 1 := mul_eq_one_comm.1 independentAux_2
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have hSumEq_32 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun hCoeffBound j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mvPolyAux_485, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [hSumEq_32]
/-- 分情形证明属于evalEqZero_4。 -/
private theorem aevalMemPow_2 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (hWt : mvPolyAux_461 s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  obtain ⟨σ, locAux_67, hMatrixZModEqAdd⟩ := idealOfVarsEq s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (mvPolyAux_480 s) W with aevalAppend
  have valuationAlgebraMap_5 : mvPolyAux_461 s (aeval f W) - aeval (mvPolyAux_485 s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : mvPolyAux_461 s (aeval f W) =
        ∑ d ∈ W.support, mvPolyAux_461 s (W.coeff d) * ∏ i, mvPolyAux_461 s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (mvPolyAux_485 s ∘ f) V =
        ∑ d ∈ W.support, C (mvPolyAux_480 s (W.coeff d)) * ∏ i, mvPolyAux_485 s (f i) ^ d i := by
      rw [aevalAppend, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdegAux := hW d (mem_support_iff.1 hd)
    have h := (idealOfVarsMvPoly_2 s (W.coeff d)).mul (SuccH.inlMemInr Finset.univ d
      (fun i => mvPolyAux_461 s (f i) ^ d i) (fun i => mvPolyAux_485 s (f i) ^ d i)
      fun i _ => by simpa using (idealOfVarsMvPoly s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, hdegAux] at h
    exact h.2
  have hV : aeval (mvPolyAux_485 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ hWt valuationAlgebraMap_5
    rwa [sub_sub_cancel] at this
  have hTEq : σ (aeval (mvPolyAux_485 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, hMatrixZModEqAdd]
    exact aeval_X_left_apply V
  have hPowEqOne_2 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact locAux_67 i
  have hMonotoneEqMono : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, hTEq] at this
    exact Ideal.pow_right_mono hPowEqOne_2 _ this
  have hcoeff : ∀ d, W.coeff d ∈ evalEqZero_4 s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mvPolyIff_15]
    have := (mem_pow_idealOfVars_iff' _ _).1 hMonotoneEqMono d (by rw [hW d h0]; omega)
    rwa [aevalAppend, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _
/-- 用反证法证明属于evalEqZero_4。 -/
private theorem powMembership_29 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ n)
    (hEvalGtElim : mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ evalEqZero_4 s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have subIff_4 : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * evalEqZero_4 s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * evalEqZero_4 s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at subIff_4
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, hWP⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 subIff_4
  set W' := homogeneousComponent n W with homogeneousComponentAux
  have hrestA : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, homogeneousComponentAux, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have hPowEqBy_315 : ψ (W - W') ∈ evalEqZero_4 s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ hrestA
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have hNatDegreeEqPoly_2 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [homogeneousComponentAux, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have hDifferentiableAtEq_6 : mvPolyAux_461 s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← hWP, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hEvalGtElim) (mvPolyMemIdealOfVars_2 s hPowEqBy_315)
  rw [← hWP, hsplit]
  exact Ideal.add_mem _ (aevalMemPow_2 s hδ hdiff hf ht htf n W' hNatDegreeEqPoly_2 hDifferentiableAtEq_6) hPowEqBy_315
end Expansion
/-- 用归纳法证明该结论。 -/
theorem hsurjHdiff : ArithAllDegreesFormCond_27 := by
  intro monicAux_37 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have hSumMemRange : P ∈ evalEqZero_4 s ^ n := ih P fun μ hμ => hP μ (by omega)
    have hEvalGtElim := mvPolyMemIdealOfVars s hP
    by_contra hnot
    have hJA : (evalEqZero_4 s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, argumentAux_8⟩ := Ideal.exists_le_maximal _ hJA
    by_cases hIM : evalEqZero_4 s ≤ M
    · obtain ⟨f, hf, t, htMCore, htf⟩ := monicAux_37 F r s M hsurj hM hIM
      have hmem := powMembership_29 s hδ hdiff hf (fun h => htMCore (hIM h)) htf n hSumMemRange hEvalGtElim
      have : t ^ n ∈ M := argumentAux_8 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact htMCore (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, huM⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact huM (hM.isPrime.mem_of_pow_mem _ (argumentAux_8 this))
end Arithmetic.AllDegreesForm
end
end

/- P.M66383 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ}
/-- 以求和定义finsuppSingle_29。 -/
private def finsuppSingle_29 (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1
/-- 由monomial构造mvPolyAux_646。 -/
private def mvPolyAux_646 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (finsuppSingle_29 J) 1
/-- 由linearCombination构造mvPolyAux_618。 -/
private def mvPolyAux_618 : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ mvPolyAux_646
/-- 化简后证明finsuppSingle_29恒等式。 -/
private theorem finsuppSingleEq_4 (J : Finset (Fin r)) (i : Fin r) :
    finsuppSingle_29 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppSingle_29, Finsupp.finsetSum_apply, Finsupp.single_apply]
/-- 分情形证明Function.Injective。 -/
private theorem injectiveFinsuppSingle : Function.Injective (finsuppSingle_29 (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [finsuppSingleEq_4] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all
/-- 化简后证明finsuppSingle_29恒等式。 -/
private theorem finsuppSingleEqCard (J : Finset (Fin r)) : (finsuppSingle_29 J).degree = J.card := by
  simp [finsuppSingle_29, map_sum, Finsupp.degree_single]
/-- 化简后证明mvPolyAux_646恒等式。 -/
private theorem mvPolyEq_308 (i : Fin r) : mvPolyAux_646 {i} = X i := by
  simp [mvPolyAux_646, finsuppSingle_29, X]
/-- 改写后证明求值恒等式。 -/
private theorem aevalEqProd_4 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (mvPolyAux_646 J) = ∏ i ∈ J, s i := by
  rw [mvPolyAux_646, finsuppSingle_29, monomial_sum_one, map_prod]
  simp [aeval_monomial]
/-- 化简后证明求值恒等式。 -/
private theorem aevalEqSum_9 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (mvPolyAux_618 c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [mvPolyAux_618, Fintype.linearCombination_apply, map_sum, aevalEqProd_4]
/-- 化简后证明valueAux恒等式。 -/
private theorem intgEqExp (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    valueAux s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [valueAux, phaseAux, zsmul_eq_mul]
/-- 改写后证明系数恒等式。 -/
private theorem monomialTermAtSubset (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (mvPolyAux_618 c).coeff (finsuppSingle_29 J) = c J := by
  rw [mvPolyAux_618, Fintype.linearCombination_apply, coeff_sum]
  simp only [mvPolyAux_646, coeff_smul, coeff_monomial, smul_eq_mul, injectiveFinsuppSingle.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp
/-- 改写后证明系数为零。 -/
private theorem mvPolyEqZero_40 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, finsuppSingle_29 J ≠ μ) : (mvPolyAux_618 c).coeff μ = 0 := by
  rw [mvPolyAux_618, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [mvPolyAux_646, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]
/-- 分情形证明指数的上界。 -/
private theorem mvPolyCoeff_10 {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : ExpCard ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((mvPolyAux_618 c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, finsuppSingle_29 J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [monomialTermAtSubset, finsuppSingleEqCard]
    exact hc J
  · push Not at h
    simp [mvPolyEqZero_40 c μ h, hB]
/-- 以乘积定义fieldEqRange。 -/
private def fieldEqRange (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  mvPolyAux_646 p.1 * mvPolyAux_646 p.2 - mvPolyAux_618 (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))
/-- 改写后证明属于Ideal.span。 -/
private theorem idealMembership_13 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • fieldEqRange s σ p ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))
/-- 改写后证明属于evalEqZero_4。 -/
private theorem ringHomMemKerMem [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    fieldEqRange s σ p ∈ evalEqZero_4 s := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp [fieldEqRange, hσ, aevalEqProd_4]
/-- 用归纳法证明所需的c存在。 -/
private theorem mvPolyMemIdeal_9 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - mvPolyAux_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : mvPolyAux_618 (r := r) (Pi.single ∅ a) = C a := by
      simp [mvPolyAux_618, Fintype.linearCombination_apply_single, mvPolyAux_646, finsuppSingle_29,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : mvPolyAux_618 c * X i -
        mvPolyAux_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← mvPolyEq_308, mvPolyAux_618, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - mvPolyAux_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - mvPolyAux_618 c) * X i + ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _)
/-- 改写后证明属于Ideal.span。 -/
private theorem mvPolyMemIdeal_3 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (mvPolyAux_618 c) = 0) :
    mvPolyAux_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  have key : mvPolyAux_618 c = ∑ J, c J • fieldEqRange s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aevalEqSum_9, hc, map_zero]
    have h1 : ∑ J, c J • mvPolyAux_618 (σ (∏ i ∈ J, s i)) =
        mvPolyAux_618 (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : mvPolyAux_646 (r := r) ∅ = 1 := by simp [mvPolyAux_646, finsuppSingle_29]
    simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, mvPolyAux_618, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _
/-- 改写后证明Ideal.span恒等式。 -/
private theorem idealEq_39 [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x) :
    Ideal.span (Set.range (fieldEqRange s σ)) = evalEqZero_4 s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact ringHomMemKerMem s σ hσ p
  · obtain ⟨c, hc⟩ := mvPolyMemIdeal_9 s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (fieldEqRange s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact ringHomMemKerMem s σ hσ p) hQ
      rwa [evalEqZero_4, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [evalEqZero_4, RingHom.mem_ker] at hP
    have hmcCore : aeval s (mvPolyAux_618 c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (mvPolyMemIdeal_3 s σ c hmcCore)
    rwa [sub_add_cancel] at this
/-- 分情形证明DegreeOfCoeffCond。 -/
private theorem mvPolyExp {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : ExpCard ℓ c B) :
    DegreeOfCoeffCond ℓ 2 (mvPolyAux_646 J * mvPolyAux_646 J' - mvPolyAux_618 c) (Real.exp (2 * ℓ * r) + B) := by
  have hprodA : mvPolyAux_646 J * mvPolyAux_646 J' = monomial (finsuppSingle_29 J + finsuppSingle_29 J') 1 := by
    simp [mvPolyAux_646]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, hprodA, coeff_monomial] at hμ
    by_cases h : finsuppSingle_29 J + finsuppSingle_29 J' = μ
    · subst h
      simp only [Finsupp.add_apply, finsuppSingleEq_4]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, finsuppSingle_29 K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [finsuppSingleEq_4]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (mvPolyEqZero_40 c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, finsuppSingleEqCard, finsuppSingleEqCard]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, hprodA, Int.cast_sub]
    calc _ ≤ (|(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((mvPolyAux_618 c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (mvPolyCoeff_10 hc hB μ)
/-- 借助单调性证明ExpCard。 -/
private theorem sumApply {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, ExpCard ℓ (L i) B) (hA : 0 ≤ A) :
    ExpCard ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp
/-- 用归纳法证明共轭绝对值的上界。 -/
private theorem houseLeExp_5 [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
/-- 改写后证明logRootDiscriminant非负。 -/
private theorem valueNonneg_48 [NumberField F] : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 由多项式不等式推出幂的上界。 -/
private theorem sqrtBound_3 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (hClosedBallMembership : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have hd2Core : d ≤ d ^ 2 := by nlinarith
  have hR2Core : R ≤ R ^ 2 := by nlinarith
  have hdSCore : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have hModularFormEqBy : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have hE1 : 1 ≤ E := by linarith
  have memComplSingletonIff_5 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_2 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_12 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith
/-- 逐点验证该结论。 -/
theorem liftFinsuppAux_2 : ArithAllDegreesFormCond_25 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  choose L basisAux_18 primeFactorsAux_7 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (mvPolyAux_618 (L i)) = ω i := fun i => by
      rw [aevalEqSum_9, ← intgEqExp, basisAux_18]
    calc aeval s (mvPolyAux_618 (σ x)) = ((aeval s).toLinearMap ∘ₗ mvPolyAux_618)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ mvPolyAux_618) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fieldEqRange s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact idealEq_39 s σ hσ
  obtain ⟨hℓ, hMulBound_27, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := expLog F
  set R := Real.exp (logRootDiscriminant F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp valueNonneg_48
  have hE2Core : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hPowEq_16 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (logAux_4 F) = 6 * d ^ 2 * R ^ 2 := by
      rw [logAux_4, Real.exp_add, Real.exp_log (by unfold finrankExp; positivity),
        finrankExp]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change DegreeOfCoeffCond ℓ 2 (fieldEqRange s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have hcardCore : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((houseLeExp_5 s hP.normLeHeight J).trans (Real.exp_le_exp.2 (hcardCore J)))
          ((houseLeExp_5 s hP.normLeHeight J').trans (Real.exp_le_exp.2 (hcardCore J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have hOneLeAlgebraMap : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : ExpCard ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [hOneLeAlgebraMap]
    refine sumApply _ _ (fun i => hω.hReprLeExpLog x i) (fun i K => (primeFactorsAux_7 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [hE2Core]
    gcongr
    exact hω.normLeHeight i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    (add_nonneg) (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have aevalEqEvalEval := mvPolyExp hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change DegreeOfCoeffCond ℓ 2 (mvPolyAux_646 J * mvPolyAux_646 J' - mvPolyAux_618 (σ x)) _
  refine ⟨aevalEqEvalEval.1, fun μ => (aevalEqEvalEval.2 μ).trans ?_⟩
  rw [hPowEq_16]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← hE2Core, Real.exp_le_exp]
    linarith
  have := sqrtBound_3 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this
/-- 验证该结论。 -/
theorem liftFinsuppAux : ArithAllDegreesFormCond_25 := liftFinsuppAux_2
end Arithmetic.AllDegreesForm
end
end

/- P.M49471 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 用外延性验证Finsupp.single恒等式。 -/
private lemma finsuppEq_53 {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega
/-- 由定义得DegreeCoeffCond。 -/
private lemma finsuppEq_88 {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : DegreeCoeffCond 2 A B := by
  intro μ hμ
  rcases finsuppEq_53 hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j
/-- 化简后证明系数恒等式。 -/
private lemma DegreeCoeffCond.hahnEqPS {A B : MvPolynomial (Fin r) R} (h : DegreeCoeffCond 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)
/-- 化简后证明系数恒等式。 -/
private lemma DegreeCoeffCond.coeffEq_118 {A B : MvPolynomial (Fin r) R} (h : DegreeCoeffCond 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])
/-- 改写后证明系数恒等式。 -/
private lemma mvPolyCoeff_7 (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]
end ExpSr
section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
/-- 用归纳法证明系数恒等式。 -/
private lemma coeffEqAeval_4 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff 0 = aeval s P := by
  change constantCoeff (mvPolyAux_25 s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [mvPolyAux_25, map_mul, aeval_X] at *; rw [hp]; simp
/-- 用归纳法证明pderiv恒等式。 -/
private lemma pderivEq_19 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (mvPolyAux_25 s P) = mvPolyAux_25 s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvPolyAux_25, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]
/-- 改写后证明系数恒等式。 -/
private lemma coeffEqAeval_7 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (mvPolyAux_25 s P) 0
  rw [pderivEq_19, coeffEqAeval_4] at h
  simpa using h.symm
/-- 化简后证明Function.Surjective。 -/
private lemma surjectiveGtMvPoly (hs : Function.Surjective (valueAux s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [valueAux, phaseAux]
/-- 逐点定义evalLeUniv。 -/
private def evalLeUniv (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)
/-- 由定义得evalLeUniv恒等式。 -/
private lemma aevalEq_286 (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    evalLeUniv s P j = aeval s (pderiv j P) := rfl
/-- 用外延性验证和式恒等式。 -/
private lemma addEq_285 (P Q : MvPolynomial (Fin r) ℤ) : evalLeUniv s (P + Q) = evalLeUniv s P + evalLeUniv s Q := by
  ext j; simp [evalLeUniv]
/-- 用外延性验证差恒等式。 -/
private lemma subEq_100 (P Q : MvPolynomial (Fin r) ℤ) : evalLeUniv s (P - Q) = evalLeUniv s P - evalLeUniv s Q := by
  ext j; simp [evalLeUniv]
/-- 用外延性验证乘积恒等式。 -/
private lemma mulEqAeval_5 (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P * Q) = aeval s P • evalLeUniv s Q + aeval s Q • evalLeUniv s P := by
  ext j; simp [evalLeUniv, Derivation.leibniz]
/-- 用外延性验证幂恒等式。 -/
private lemma powEqAeval_7 (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    evalLeUniv s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • evalLeUniv s P := by
  ext j; simp [evalLeUniv]; ring
/-- 用外延性验证evalLeUniv恒等式。 -/
private lemma singleEq_67 (i : Fin r) : evalLeUniv s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [evalLeUniv, pderiv_X]
  · simp [evalLeUniv, pderiv_X, h, Ne.symm h]
/-- 用外延性验证差恒等式。 -/
private lemma subEqSingle (i : Fin r) (v : ℤ) : evalLeUniv s (X i - C v) = Pi.single i 1 := by
  rw [subEq_100, ← singleEq_67 s i]
  ext j; simp [evalLeUniv]
/-- 由Submodule.span构造submAux_202。 -/
private def submAux_202 : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ evalLeUniv s P = g}
/-- 用归纳法证明所需的P存在。 -/
private lemma aevalEq_299
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ submAux_202 s) : ∃ P, aeval s P = 0 ∧ evalLeUniv s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [evalLeUniv]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], addEq_285 s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [mulEqAeval_5, hP, zero_smul, add_zero]⟩
end Taylor
section Modules
variable {A : Type} [CommRing A]
/-- 用外延性验证和式恒等式。 -/
private lemma wEqCoeff {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]
/-- 改写后证明大小关系。 -/
private lemma topLeL {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [wEqCoeff x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)
/-- 逐步推得并的上界。 -/
private lemma topBound_15 {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (hJA : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl hJA) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)
end Modules
section Local
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明并的上界。 -/
private lemma pLeIdeal {P : Ideal (𝓞 F)} [hSubringGtMvPoly : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (hPMembership_2 : θ ∈ P) (hIsNonarchimedeanBound : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP hSubringGtMvPoly.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at hassoc
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hPMembership_2) (Ideal.pow_le_self two_ne_zero)
    rw [hassoc, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact hSubringGtMvPoly.ne_top hle
  · rw [hassoc, pow_one]
  · rw [hassoc] at hmem
    exact absurd hmem hIsNonarchimedeanBound
variable {r : ℕ} (s : Fin r → 𝓞 F)
/-- 改写后证明并的上界。 -/
private lemma singleSubm_3
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [hSubringGtMvPoly : P.IsMaximal] (hP : P ≠ ⊥) (hPMembership_2 : θ ∈ P)
    (hIsNonarchimedeanBound : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s) ⊔ P • ⊤ with hK'
  have hsmulA : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → evalLeUniv s Q' ∈ K' → evalLeUniv s Q ∈ K' := by
    intro Q Q' h h'
    have hd : evalLeUniv s Q - evalLeUniv s Q' ∈ K' := by
      rw [← subEq_100]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [mulEqAeval_5]
      exact K'.add_mem (hsmulA _ ha _) (hsmulA _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [addEq_285]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have algebraMapAux_168 : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (pLeIdeal hP hPMembership_2 hIsNonarchimedeanBound hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, algebraMapAux_168]) ?_
    rw [addEq_285, mulEqAeval_5, subEqSingle, algebraMapAux_168]
    refine K'.add_mem (K'.add_mem ?_ (hsmulA _ hPMembership_2 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have hpowA : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hallAux : ∀ Q, evalLeUniv s Q ∈ K' := by
    intro Q
    have hsplit : evalLeUniv s Q =
        evalLeUniv s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + evalLeUniv s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [subEq_100, sub_add_cancel]
    rw [hsplit, powEqAeval_7]
    exact K'.add_mem (hP1 _ (hpowA (aeval s Q)) _ (by simp)) (hsmulA _ (P.mul_mem_right _ hq) _)
  exact topLeL fun i => singleEq_67 s i ▸ hallAux (X i)
/-- 改写后证明并的上界。 -/
private lemma singleSubm_2
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (hValueNonneg : δ ≠ 0)
    (idealAux_70 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ submAux_202 s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact hValueNonneg (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have integerAux_21 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := idealAux_70 p inferInstance integerAux_21
      exact topBound_15 (singleSubm_3 s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have hTrdegEqBy : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [wEqCoeff x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl hTrdegEqBy)
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeB_4 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)
/-- 整理多项式得所需的θ存在。 -/
private lemma powMembership_32 (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have hspanA : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hspanA]
  have hNeA : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => hspanA (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (hNeA P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (hNeA P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := huFractionalIdeal F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P hSubringGtMvPoly hInvAntiEq => ?_⟩
  · have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
    have h := houseLeB_4 ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (houseBound w _) hμ)
    simpa [house_pow] using h
  · have err14 : P ∈ S := (hmem P).2 ⟨hSubringGtMvPoly.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hInvAntiEq⟩
    have h1 : y - x ⟨P, err14⟩ ∈ P ^ 2 := hy P err14
    have hd2Core : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hInvAntiEq 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, err14⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 hd2Core
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, err14⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, err14⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)
end Local
/-- 用外延性验证该结论。 -/
theorem powMembershipHsurj : NumberFieldHouseCond_3 := by
  intro F _ _ δ hδ
  obtain ⟨θ, logHeightAux_14, hθ⟩ := powMembership_32 δ hδ
  refine ⟨θ, logHeightAux_14, fun r s i₁ v hs hsurj matrixAux_954 i => ?_⟩
  have hMvPolyEqBy_5 := surjectiveGtMvPoly s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ submAux_202 s := by
    intro i
    obtain ⟨P, hP⟩ := matrixAux_954 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.hahnEqPS
      rw [coeffEqAeval_4] at h
      simpa using h
    · ext j
      have h := hP.coeffEq_118 j
      rw [coeffEqAeval_7] at h
      rw [aevalEq_286, h, coeff_C_mul, mvPolyCoeff_7]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s :=
    singleSubm_2 s hMvPolyEqBy_5 hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := aevalEq_299 s hMvPolyEqBy_5 hz
  refine ⟨a, P, finsuppEq_88 ?_ fun j => ?_⟩
  · rw [coeffEqAeval_4, hP0]
    simp
  · rw [coeffEqAeval_7, coeff_sub, coeff_C_mul, mvPolyCoeff_7, mvPolyCoeff_7,
      ← aevalEq_286]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
/-- 验证该结论。 -/
theorem arithAllDegreesForm_39 : NumberFieldHouseCond_3 := powMembershipHsurj
end Arithmetic.AllDegreesForm
end
end

/- P.M41342 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors
section PairComm
variable (F : Type) [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 改写后证明判别式的上界。 -/
private lemma discrBound : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 由div_nonneg推出logRootDiscriminant非负。 -/
private lemma valueNonneg_11 : 0 ≤ logRootDiscriminant F :=
  div_nonneg (Real.log_nonneg (discrBound F)) (Nat.cast_nonneg _)
/-- 整理多项式得指数恒等式。 -/
private lemma expEqFinrank :
    Real.exp (logAux_4 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscriminant F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logAux_4 finrankExp
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * logRootDiscriminant F = logRootDiscriminant F + logRootDiscriminant F by ring, Real.exp_add]
  ring
/-- 用反证法证明logAux_4至少为一。 -/
private lemma logAuxLowerBound : 1 ≤ logAux_4 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * logRootDiscriminant F) :=
    Real.one_le_exp (by linarith [valueNonneg_11 F])
  have h6Aux : (6 : ℝ) ≤ Real.exp (logAux_4 F) := by
    rw [expEqFinrank]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]
/-- 由多项式不等式推出维数的上界。 -/
private lemma expBound_143 : finrankExp F ≤ Real.exp (logAux_4 F) := by
  rw [expEqFinrank]
  unfold finrankExp
  have h1 : Real.exp (logRootDiscriminant F) ≤ Real.exp (2 * logRootDiscriminant F) :=
    Real.exp_le_exp.mpr (by linarith [valueNonneg_11 F])
  have h2 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by positivity
  nlinarith [Real.exp_pos (logRootDiscriminant F)]
/-- 清分母后证明所需的δ存在。 -/
private lemma differentIdealNeHouse : ∃ δ : 𝓞 F, δ ≠ 0 ∧ δ ∈ differentIdeal ℤ (𝓞 F) ∧
    house (δ : F) ≤ Real.exp (logAux_4 F) := by
  classical
  have hNeA : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ hNeA with hI
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := finrank_pos
  set D : ℝ := |(discr F : ℝ)| with discrAux_5
  have hD : 1 ≤ D := discrBound F
  set t : ℝ := 3 * Real.exp (2 * logRootDiscriminant F) with adicAbvAddLeMax_2
  have ht0Aux : 0 ≤ t := by positivity
  have htd : t ^ d = 3 ^ d * D ^ 2 := by
    have hd0Aux : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : (d : ℝ) * (2 * logRootDiscriminant F) = Real.log (D ^ 2) := by
      rw [Real.log_pow]
      unfold logRootDiscriminant
      rw [← hSubEqD, ← discrAux_5]
      field_simp
      push_cast
      ring
    rw [adicAbvAddLeMax_2, mul_pow, ← Real.exp_nat_mul, h2, Real.exp_log (by positivity)]
  have hN : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = D := by
    rw [hI, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F]
    simp [discrAux_5, Nat.cast_natAbs]
  have hmkCore : mixedEmbedding.minkowskiBound F I ≤ ENNReal.ofReal (D * D * 2 ^ d) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, NumberField.mixedEmbedding.finrank,
      hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← hSubEqD]
    gcongr
    calc _ ≤ (1 : ENNReal) * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal) := by
          gcongr
          exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      _ ≤ ENNReal.ofReal D := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set matrixGt_3 : NNReal := ⟨t, ht0Aux⟩ with hNormEqLtOfLeOfLt
  have hvol : ENNReal.ofReal (t ^ d) ≤
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => matrixGt_3) := by
    rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← hSubEqD]
    calc ENNReal.ofReal (t ^ d) = ((matrixGt_3 : ENNReal) ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  have hlt : mixedEmbedding.minkowskiBound F I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => matrixGt_3) := by
    refine lt_of_le_of_lt hmkCore (lt_of_lt_of_le ?_ hvol)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), htd]
    have h23 : (2 : ℝ) ^ d < 3 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
    have hD2Core : 0 < D * D := by positivity
    nlinarith
  obtain ⟨a, ha, ha0, hlt'⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I hlt
  rw [hI, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨δ, hδ, rfl⟩ := ha
  refine ⟨δ, ?_, hδ, ?_⟩
  · rintro rfl
    simp at ha0
  · have h1 : house (algebraMap (𝓞 F) F δ) ≤ t := houseLeR F fun w => (hlt' w).le
    refine h1.trans ?_
    rw [expEqFinrank, adicAbvAddLeMax_2]
    have hd2Core : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hd)
    nlinarith [Real.exp_pos (2 * logRootDiscriminant F)]
/-- 由整数约束推出维数的上界。 -/
private lemma finrankLeIndicatorEq_2 : finrank ℚ F ≤ 2 ^ indicator2 F :=
  (Nat.le_pow_clog one_lt_two _).trans
    (Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega))
/-- 由整数约束推出indicator2的上界。 -/
private lemma indicatorEqBound : 2 ≤ indicator2 F := by
  unfold indicator2; omega
end PairComm
section Bounds
/-- 由整数约束推出幂的上界。 -/
private lemma powBoundAux_919 {m n r g : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (r + 1) ^ m ≤ (10 * g) ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h3 : n ≤ (10 * n) ^ n := (by omega : n ≤ 10 * n).trans (Nat.le_self_pow (by omega) _)
  have h4 : (100 * n * g) ^ (n + 3) = (10 * g) ^ n * (10 * n) ^ n * (100 * n * g) ^ 3 := by
    rw [pow_add, show 100 * n * g = 10 * g * (10 * n) by ring, mul_pow]
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have h6Aux : 400 * n ^ 4 * g ≤ n * (100 * n * g) ^ 3 := by
    calc 400 * n ^ 4 * g ≤ 1000000 * (n ^ 4 * g ^ 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) h5
      _ = n * (100 * n * g) ^ 3 := by ring
  rw [h4]
  calc 40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ 40 * n ^ 4 * (10 * g) * (10 * g) ^ n := by
        gcongr; omega
    _ = (10 * g) ^ n * (400 * n ^ 4 * g) := by ring
    _ ≤ (10 * g) ^ n * (n * (100 * n * g) ^ 3) := Nat.mul_le_mul_left _ h6Aux
    _ ≤ (10 * g) ^ n * ((10 * n) ^ n * (100 * n * g) ^ 3) := by gcongr
    _ = _ := by ring
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addLePow_103 {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    2 * g + 3 ≤ (100 * n * g) ^ (n + 3) := by
  have h : 100 * g ≤ 100 * n * g := by nlinarith
  exact (by omega : 2 * g + 3 ≤ 100 * g).trans (h.trans (Nat.le_self_pow (by omega) _))
/-- 由多项式不等式推出幂的上界。 -/
private lemma powBoundAux_529 {m n : ℕ} {g X Λ : ℝ} (hm : m ≤ n) (hn : 1 ≤ n) (hg : 2 ≤ g)
    (hX : 1 ≤ X) (hΛ : Λ = 2 * 10 ^ 6 * g ^ 2 * X) :
    500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ 2 * n := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
    calc ((m : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hm' 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have hY : g ≤ g ^ 2 * X := by nlinarith
  have h2 : Λ + g ≤ (2 * 10 ^ 6 + 1) * (g ^ 2 * X) := by rw [hΛ]; nlinarith
  have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by norm_num)
  have hY0Aux : 0 ≤ g ^ 2 * X := by positivity
  calc 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g)
      ≤ 500 * (32 * (n : ℝ) ^ 5) * ((2 * 10 ^ 6 + 1) * (g ^ 2 * X)) := by
        gcongr
        rw [hΛ]; positivity
    _ ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (g ^ 2 * X) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hY0Aux,
          mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 6) hY0Aux]
    _ = _ := by ring
end Bounds
section SubmCondMatrixCond
variable {F : Type} [Field F] [NumberField F]
/-- 借助单调性证明Nonempty。 -/
private lemma unitAdapted {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H E H' E' : ℝ} (hH : H ≤ H') (hE : E ≤ E')
    (f : Nonempty (NumberFieldMatrixUnitHouseData s m ℓ H E)) : Nonempty (NumberFieldMatrixUnitHouseData s m ℓ H' E') := by
  obtain ⟨f⟩ := f
  refine ⟨⟨f.g, f.unit, f.adapted, f.rank, f.rank_inj, f.step,
    fun I => ⟨(f.finsuppDistinct I).1, (f.finsuppDistinct I).2.trans (Real.exp_le_exp.mpr hH)⟩, f.wt,
    fun I => (f.eNNRealLeMul I).trans hH, fun I N => ?_, f.total.trans hE⟩⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := f.shift I N
  exact ⟨c, h0, h1, h2, fun J => (h3 J).trans (by gcongr)⟩
end SubmCondMatrixCond
/-- 分情形证明所需的c'存在。 -/
private lemma valueEq_31 {F : Type} [Field F] {r k : ℕ} (hk : 0 < k) (s : Fin r → 𝓞 F)
    {ℓ B : ℝ} (hB : 0 ≤ B) (c : Finset (Fin r) → ℤ) (hc : ExpCard ℓ c B) :
    ∃ c' : Finset (Fin (r * k)) → ℤ,
      valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c' = valueAux s c ∧
        ExpCard ℓ c' B := by
  classical
  let e : Fin r ↪ Fin (r * k) := ⟨fun i => finProdFinEquiv (i, ⟨0, hk⟩), fun i j h => by
    simpa using finProdFinEquiv.injective h⟩
  let g : Finset (Fin r) → Finset (Fin (r * k)) := fun J => J.map e
  have hg : Function.Injective g := Finset.map_injective e
  have he : ∀ i, s (finProdFinEquiv.symm (e i)).1 = s i := fun i => by
    change s (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hk⟩))).1 = s i
    rw [Equiv.symm_apply_apply]
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · unfold valueAux
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩)) fun J' _ hJ' => ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Function.Embedding.coeFn_mk, hg.extend_apply, phaseAux, Finset.empty_subset,
        ite_true, Finset.sdiff_empty, g, Finset.prod_map, he]
    · have h : ¬ ∃ J, g J = J' := fun ⟨J, hJA⟩ => hJ' (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, hJA⟩)
      simp [Function.extend_apply' _ _ _ h]
  · intro J'
    by_cases h : ∃ J, g J = J'
    · obtain ⟨J, rfl⟩ := h
      rw [hg.extend_apply]
      simpa [g] using hc J
    · rw [Function.extend_apply' _ _ _ h]
      simpa using hB
/-- 由多项式不等式推出该结论。 -/
theorem unfoldOneBound : ArithAllDegreesFormCond_20 := by
  unfold ArithAllDegreesFormCond_20 NumberFieldIndicatorEq
  intro hSpaceHchart_2 iffAux_4 dvdTrans_3 hconstAux_3 hMatrixEq_40 hComputable_3 F _ _ n K hn
  obtain ⟨δ, hValueNonneg, hByEq_23, hPowEqLeSelfPow_2⟩ := differentIdealNeHouse F
  obtain ⟨θ, hFinrankEqLeAbsSelf, hθ⟩ := hconstAux_3 F δ hValueNonneg
  have hS := logAuxLowerBound F
  have hIcoMem : house (θ : F) ≤ Real.exp (3 * logAux_4 F) := by
    have h1 := expBound_143 F
    calc house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 := hFinrankEqLeAbsSelf
      _ ≤ Real.exp (logAux_4 F) * Real.exp (logAux_4 F) ^ 2 := by
          gcongr
          exact house_nonneg _
      _ = Real.exp (3 * logAux_4 F) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, hi, hsvCore, hoff, hP⟩ := hSpaceHchart_2 F K θ hIcoMem
  set g : ℕ := indicator2 F with finitePlaceLog_9
  have hg : 2 ≤ g := indicatorEqBound F
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  set X : ℝ := logAux_4 F + Real.log ((K : ℝ) + 1) with logAux_180
  have hX : 1 ≤ X := by linarith
  set Λ : ℝ := 2 * 10 ^ 6 * (g : ℝ) ^ 2 * X with mixedEmbeddingAux_2
  have hSmSF2 : 0 ≤ (g : ℝ) ^ 2 * X := by positivity
  have hCardEqMulLeMulLeft_2 : X ≤ Λ := by
    have h4 : (1 : ℝ) ≤ 2 * 10 ^ 6 * (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ X)]
  have hLogEq_37 : logAux_4 F ≤ Λ := by linarith
  have hsurj : Function.Surjective (valueAux s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hrel := dvdTrans_3 F r s ℓ Λ δ hP hByEq_23 (hPowEqLeSelfPow_2.trans (Real.exp_le_exp.mpr hLogEq_37))
  have hMvPoly_4 : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P)
      (MvPolynomial.C δ * (MvPolynomial.X i : MvPolynomial (Fin r) (𝓞 F))) :=
    fun i => (hrel i).imp fun P h => h.1
  have hax := hθ r s i₁ v hsvCore hsurj hMvPoly_4
  have hToBlocksEqSym := fun m => hMatrixEq_40 F r m s i₁ i₂ ℓ Λ δ hP hi hValueNonneg hPowEqLeSelfPow_2 hMvPoly_4 hax
  have hValueNonneg_25 : 0 ≤ ℓ := hP.size.1
  have hMulBound_27 : ℓ * r ≤ Λ := hP.size.2.1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Fin.pos i₁
  have hByEq_30 : ℓ ≤ Λ := by nlinarith
  have hn1 : 1 ≤ n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hPowEqLeSelfPow_6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hk : 0 < 4 * n := by omega
  have liftAux_39 : 4 * n * Λ ≤ indicatorEqLog F n K := by
    unfold indicatorEqLog
    rw [← finitePlaceLog_9, ← logAux_180, mixedEmbeddingAux_2]
    nlinarith [mul_le_mul_of_nonneg_right hPowEqLeSelfPow_6 hSmSF2, mul_nonneg (Nat.cast_nonneg n) hSmSF2]
  have hH2 : 2 * Λ ≤ indicatorEqLog F n K := by
    have : 0 ≤ Λ := by positivity
    nlinarith
  have hT : ((2 * g + 3 : ℕ) : ℝ) ≤ indicatorEq_3 F n := by
    unfold indicatorEq_3
    rw [← finitePlaceLog_9]
    exact_mod_cast addLePow_103 hn1 hg
  have h8Aux : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp (indicatorEq_3 F n) := by
    have hd : (finrank ℚ F : ℝ) ≤ 2 ^ g := by exact_mod_cast finrankLeIndicatorEq_2 F
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpowA : (2 : ℝ) ^ (2 * g + 3) ≤ Real.exp ((2 * g + 3 : ℕ) : ℝ) := by
      rw [show ((2 * g + 3 : ℕ) : ℝ) = ((2 * g + 3 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 _
    calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ 8 * ((2 : ℝ) ^ g) ^ 2 := by gcongr
      _ = 2 ^ (2 * g + 3) := by ring
      _ ≤ _ := hpowA.trans (Real.exp_le_exp.mpr hT)
  have hMulGt_3 : ∀ m, m ≤ n → Nonempty (NumberFieldMatrixUnitHouseData (fun j : Fin (r * (4 * n)) =>
      s (finProdFinEquiv.symm j).1) m ℓ (indicatorEqLog F n K)
        (n ^ 5 * logAux_4 F + indicatorEq_3 F n)) := by
    intro m hm
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hDvdEq : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
      (by linarith : (m : ℝ) ≤ m + 1).trans
        (le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by norm_num))
    refine unitAdapted ?_ ?_
      (hComputable_3 F r m (4 * n) (4 * m) s ℓ _ _ (by omega) (by omega) hValueNonneg_25 ?_ (hToBlocksEqSym m))
    · unfold indicatorEqLog
      rw [← finitePlaceLog_9, ← logAux_180]
      exact powBoundAux_529 hm hn1 hg1 hX mixedEmbeddingAux_2
    · have h1 : (m : ℝ) ^ 5 * logAux_4 F ≤ (n : ℝ) ^ 5 * logAux_4 F := by
        gcongr
      have h2 : 40 * (m : ℝ) ^ 4 * (r + g) * (r + 1) ^ m ≤ indicatorEq_3 F n := by
        unfold indicatorEq_3
        rw [← finitePlaceLog_9]
        exact_mod_cast powBoundAux_919 hm hn1 hr hg
      linarith
    · have hA : 0 ≤ ((m : ℝ) + 1) ^ 5 * (Λ + g) := by positivity
      calc ℓ * m ≤ Λ * m := mul_le_mul_of_nonneg_right hByEq_30 (Nat.cast_nonneg m)
        _ ≤ (Λ + g) * ((m : ℝ) + 1) ^ 5 :=
          mul_le_mul (by linarith) hDvdEq (Nat.cast_nonneg _) (by positivity)
        _ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) := by nlinarith
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.normLeHeight _, ?_,
    fun j u hu => hoff _ u hu, ?_, fun m hm => Classical.choice (hMulGt_3 m hm)⟩⟩
  · calc r * (4 * n) ≤ 9 * g * (4 * n) := Nat.mul_le_mul_right _ hr
      _ = 36 * (n * g) := by ring
      _ ≤ 40 * (n * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 40 * n * g := by ring
  · refine ⟨hValueNonneg_25, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hMulBound_27 (by positivity : (0 : ℝ) ≤ 4 * n)]
  · intro x
    obtain ⟨c, hc, algebraMapAux_149⟩ := iffAux_4 F r s ℓ Λ hP x
    obtain ⟨c', hc', hAlgebraMapEqBy_9⟩ := valueEq_31 hk s
      (add_nonneg (mul_nonneg (by positivity) (house_nonneg _)) (Real.exp_pos _).le) c algebraMapAux_149
    refine ⟨c', hc'.trans hc, fun J => (hAlgebraMapEqBy_9 J).trans ?_⟩
    have h0 := house_nonneg ((x : 𝓞 F) : F)
    have := Real.exp_le_exp.mpr hH2
    nlinarith [mul_le_mul_of_nonneg_right h8Aux h0]
end Arithmetic.AllDegreesForm
end
end

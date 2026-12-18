import Conjectures.Goldbach.AlreadFieldsDiscriminant.FiltrationHeights

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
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

/- P.M41166 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CastSeparable
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_274 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBd3 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := one_pos.trans_le hβ
  have hValueNonneg_39 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mvP4 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_98 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]
/-- 改写后证明StepLog。 -/
private theorem inlInrCastPos {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {R N : ℕ} (hN : 0 < N)
    (h : BinFm.IntStep y R) : StepLog y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]
variable {A : AGG} (d : ArakDeg A) (ν : A.CharZeroInj) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}
/-- 清分母后证明d.suppLog的上界。 -/
private theorem logBound_112 [NeZero B] {I : Fin B → Finset MAI} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.LogLog C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBBound_13 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.negShift + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1A : (1 : ℝ) ≤ B := hβ.trans hBBound_13
  have hLogBoundEq := logBound_98 hR B1A ha
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0A := valNN y.negShift
  set ϱ := radius y.negShift + a⁻¹ with hLamBd3
  have hMulEqFieldSimp_5 : a * ϱ = a * radius y.negShift + 1 := by rw [hLamBd3]; field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L) (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity) (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBoundEq (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulReal (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrCastPos hN hy⟩
  have total := powBoundAux_274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty : Λ / 2 * radius y.negShift ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumSm2 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * radius y.negShift + 1) := by rw [hMulEqFieldSimp_5]
  linarith
/-- 借助单调性证明d.suppLog的上界。 -/
private theorem mulBoundAux_70 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ} (small : a ≤ 1 ∨ R = 0)
    (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤ B * R := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have le := suppLeMul d ν c size_le .univ xEqZero
  have range := rBd7 (matE7 A) R.cast_nonneg (suppMonomialIff.2 hy)
  rw [univEqRk] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp
/-- 分情形证明d.suppLog的上界。 -/
private theorem bound [NeZero B] {I : Fin B → Finset MAI} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogLog C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.negShift + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have B1A : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1A (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hPowEqBy_3 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0A := valNN y.negShift
  have C2Core : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B * R := mulBoundAux_70 d ν c size_le small xEqZero hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBound_112 d ν c hI fixed size_le hC₀ C0 hβ four hBBound_13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end CastSeparable
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 沿滤子验证d.SgPrimes。 -/
theorem atTopAux_11 : ∀ᶠ C in atTop, d.SgPrimes C := by
  obtain ⟨C₀, box, C0⟩ := (d.mes4.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed size_le y R xEqZero hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastSeparable.suppLogE d ν g⁻¹ xEqZero, ← CastSeparable.isoEqEq3 g⁻¹ y]
  refine CastSeparable.bound d _ c hI (fun ℓ hℓ h hh => ?_) (fun i => (CastSeparable.sz4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valStrictBd g⁻¹) (suppMonomialIff.1 (CastSeparable.actApp2 g⁻¹ (suppMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]
end ArakDeg
end APF
end
end

/- P.M02258 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 由多项式不等式推出d.SuppMonomialH。 -/
theorem atTopAux_7 : ∀ᶠ C in atTop, d.SuppMonomialH C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, gam, hC₂⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, hValuePos_31, sections2⟩ := d.oneLeLog4
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h : FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2 * E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expE : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEnt (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valNonneg22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith
end ArakDeg
end APF
end
end

/- P.M62650 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 沿滤子验证d.PrimesLog3。 -/
theorem atTopAux_19 : ∀ᶠ C in atTop, d.PrimesLog3 C := by
  obtain ⟨C₀, hC₀⟩ := d.atTopAux_5.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩
end ArakDeg
end APF
end
end

/- P.M01621 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 沿滤子验证d.IsCoprimeMass。 -/
theorem atTopAux_15 : ∀ᶠ C in atTop, d.IsCoprimeMass C := by
  obtain ⟨C₀, h₀, gam⟩ := ((eventually_ge_atTop 0).and d.atTopAux_5).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp), ResTriv.errBd d E h₀ gam hC hp⟩
end ArakDeg
end APF
end
end

/- P.M28359 -/
/- 比较不交支集上各部分的质量。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 由BinFm.add推出E''.h恒等式。 -/
theorem AGG.eEqMass (A : AGG) {k} (E E' E'' : BinFm.Data A.M k) (I I' : Finset MAI) (hI : Disjoint I I')
    (h : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = (APF.RMA.box (E.z v) (E'.z v))) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).fiber p = (APF.RMA.box ((E.h A.mass).fiber p) ((E'.h A.mass).fiber p)) :=
  BinFm.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp
end APF
end
end

/- P.M74204 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace OfLeInf
open monEnd
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : monEnd Λ M}
/-- 改写后证明SmCol。 -/
theorem finToFinite {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : SmCol (L2F.ofLatEl x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [L2F.stepEqBot2]; split_ifs <;> simp)
  dg a := by
    rw [L2F.stepEqBot2]
    split_ifs <;> simp [sMonEqZero2, bot7, hx]
/-- 改写后证明TotalTop恒等式。 -/
theorem simpleEq {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : TotalTop N z (L2F.ofLatEl x) = sMonReal N z x := by
  rw [(finToFinite hx).ioiDeg5, L2F.stepIocEq (sMonEqZero3 N z)]
end OfLeInf
end BinFm
end APF
end
end

/- P.M95702 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : monEnd Λ M}
variable {N z} {h h' : monEnd Λ M}
/-- 由simpleEq推出属于monEnd2.intSubr。 -/
theorem DegMat.submonoidEndLeMatrix_3 (H : DegMat N z h) {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) :
    ∑ v ∈ N, monEnd2.intSubr v (z v) x - x.rHEqSupp.toReal ≤ cPair (L2F.ofLatEl x) h :=
  (OfLeInf.simpleEq N z hx).ge.trans (H.le _ (OfLeInf.finToFinite hx).transNeReal)
end monEnd
end BinFm
end APF
end
end

/- P.M32707 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K : Type} [Field K] {M : FMS.{0} K}
variable {g : Matrix (Fin 2) (Fin 2) K}
section Cells
variable {c c' : TSmul M} {m : ℤ} (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m))
include hz hz'
end Cells
/-- 改写后证明sub12恒等式。 -/
theorem submonoidEndAevalIffEq (hg : g.det ≠ 0) (𝔟 : SatF M) {c : TSmul M} (hz : c.z = 0) : 𝔟.sub12 g c = 𝔟.fiber (oneMat g) := by
  have hp : oneMat g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine FMS.aEqB4 ?_ (by rw [swapEq hg, 𝔟.tendstoUniqueEq hp])
  let c₀ : TSmul M := ⟨c.z, c.z', 0, c.topA, hz ▸ IntStep.aevalIff⟩
  rw [← hzEq2 hg 𝔟 (c := c) (c' := c₀) rfl rfl, add133, ← 𝔟.coordE hg]
  refine iSup_le fun j => inf_le_left.trans (uLeV fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := stepIffAdd.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [bot6 c₀.int (by simp), subIff11, sub_eq_zero] at h
  exact arActIff3.2 ⟨x, hx, (arAct23 (0 : Fin 1) x).trans h.symm⟩
section FromBlocksDetCond
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT
end FromBlocksDetCond
end BinFm.IntSub
end APF
end
end

/- P.M90576 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SatF
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SatF M) (c : TSmul M)
include hg
/-- 由hg推出sub12恒等式。 -/
theorem submonoidEndAevalIffEq (hz : c.z = 0) : 𝔟.sub12 g c = 𝔟.fiber (oneMat g) := IntSub.submonoidEndAevalIffEq hg 𝔟 hz
end SatF
end BinFm
end APF
end
end

/- P.M68084 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
section monotoneAux_97
variable [DecidableEq K] (γ : GL (Fin 2) K)
end monotoneAux_97
namespace OneGen
variable {j : ℕ} {s : OnePoint K} {c c' : TSmul M} {F F' : monEnd2 Λ M →o M.Sub Unit} (hF : OneGen j s c F)
include hF
/-- 改写后证明x.1恒等式。 -/
theorem aevalIff (hz : c.z = 0) (x : monEnd2 Λ M) : F x = x.1 s := by
  refine xBdEq j F.mono (monEnd2.ev s).mono hF.val (monEnd2.evalEqEval2 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, sub82, 𝔟.submonoidEndAevalIffEq (matNeZero3 _) _ (by rw [smul3, hz, RMA.valEqZero10])]
  change _ = 𝔟.fiber (homCoords (Λ.down (j + i) s))
  rcases oneNegEqZeroEq (Λ.down (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.matMatIdEq _ (neg_ne_zero.2 one_ne_zero)]
end OneGen
end BinFm.OneHz
end APF
end
end

/- P.M18613 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
/-- 由oneEndEq推出OneHz.OneGen。 -/
private theorem sMonEnd14 (j : ℕ) (s : OnePoint K) (c : TSmul M) : OneHz.OneGen j s c (sMonEndSub (Λ := Λ) j s c) :=
  ⟨oneEndEq j s c, genEqSmul j s c⟩
end monEnd2
namespace monEnd
variable (ξ η : monEnd Λ M) (j : ℕ) (s : OnePoint K) (c : TSmul M)
/-- 逐点验证ξ.sub12恒等式。 -/
theorem submonoidEndAevalIffEq (hz : c.z = 0) : ξ.sub12 j s c = ξ.rHBd s := L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j s c).aevalIff hz _)
end monEnd
end BinFm
end APF
end
end

/- P.M25014 -/
/- 研究高度估计所需的辅助条件。 -/
section
open scoped NNReal BigOperators OnePoint
noncomputable section
namespace APF.ResGeo
namespace CoeffEval
open RMA BinFm Classical
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K}
/-- 由OnePoint构造onePt2。 -/
abbrev onePt2 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}
section monotoneAux_97
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 改写后证明radius恒等式。 -/
theorem imageEqMemImageEq (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    radius (frobLim p N w s) = radius (frobLim p N z s) := by
  rw [← imE p N z s γ, sqEqNonnegEq p N w s (γ • s), hN]
  refine congrArg radius (rangeOnePtEq p N _ _ _ fun v hvAux => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ hvAux)
  rw [inv_smul_smul, h u hu]
variable {z w : OnePoint K → M.F}
/-- 化简后证明radius恒等式。 -/
theorem onePointEq_21 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    radius (frobLim p (onePt2 K) w s) = radius (frobLim p (onePt2 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine imageEqMemImageEq γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
/-- 改写后证明radius恒等式。 -/
theorem onePointEq_23 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    radius (frobLim p (onePt2 K) w s) = radius (frobLim p (onePt2 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine imageEqMemImageEq γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end monotoneAux_97
section Two
variable [Algebra (ZMod 2) K]
omit [Infinite K] in
/-- 由定义得ptEmb恒等式。 -/
theorem zModEqOnePoint_3 : ptEmb 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    ptEmb 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ ptEmb (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩
omit [Infinite K] in
/-- 用外延性验证onePt7恒等式。 -/
theorem onePointEq_35 : onePt7 2 K = onePt2 K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [onePt7, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zModEqOnePoint_3.1, zModEqOnePoint_3.2.1, zModEqOnePoint_3.2.2]
variable [CharP K 2] [PerfectRing K 2]
/-- 改写后证明frobLim恒等式。 -/
theorem onePointEq_40 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    frobLim 2 (onePt7 2 K) (onePt6 2 y) s = frobLim 2 (onePt2 K) w s := by
  rw [onePointEq_35]
  refine rangeOnePtEq 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨zModEqOnePoint_3 (K := K).1 ▸ leftInvInj y _, zModEqOnePoint_3 (K := K).2.1 ▸ leftInvInj y _, leftInvInj y ∞⟩
/-- 改写后证明frobLim恒等式。 -/
theorem onePointElimEq (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    frobLim 2 (onePt7 2 K) (onePt12 0 z j) s = (APF.RMA.box (z j 0) (z j 1)) := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [onePt12, onePointEq_40 (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    offRangeEq 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), injInjEq 2 _ s ne]
  simp
/-- 改写后证明和式的上界。 -/
theorem zModBound_19 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = frobLim 2 (onePt2 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, radius ((APF.RMA.box (z j 0) (z j 1))) ^ 2 + ∑ a, ∑ b, radius (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, radius (z j a) ^ 2 ≤
      radius (T ((APF.RMA.box (z (0 : ZMod 2) 0) (z (0 : ZMod 2) 1))) ((APF.RMA.box (z (1 : ZMod 2) 0) (z (1 : ZMod 2) 1))) ((APF.RMA.box (z ∞ 0) (z ∞ 1)))) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      frobLim 2 (onePt7 2 K) (onePt6 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, onePointEq_40 h₀ h₁ h]
  let c : TSmul M := ⟨0, 0, 0, boxEqTop 0, IntStep.aevalIff⟩
  have count := finsuppEqAdd (p := 2) 0 c z ∞
  simp only [c, RMA.valEqZero10, boxEqTop, valEqZero8, monEnd.submonoidEndAevalIffEq _ _ _ c rfl, smId2, smId7 2 _ _ ∞, onePointElimEq,
    onePt13, three] at count
  simpa using count
end Two
end CoeffEval
end APF.ResGeo
end
end

/- P.M49599 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
section onePoint_38
open APF.ResGeo RMA
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
/-- 由线性关系推出幂的上界。 -/
theorem powLeMat8 (hM : M.mass = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsuAux : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → OneFil M) : RMA.radius (frobLim p {s, t, u} z s) ^ 2 ≤
      RMA.cPair (z s) (frobLim p {s, t, u} z s) + RMA.cPair ((APF.RMA.box (z t) (z u))) (frobLim p {s, t, u} z s) := by
  have hh := sm52 p {s, t, u} z
  have e := hh.eq
  unfold BinFm.monEnd.TotalTop at e
  rw [Finset.sum_insert (by simp [hst, hsuAux]), Finset.sum_pair htu] at e
  have h₁ := BinFm.monEnd.matBd3 (sm34 p {s, t, u} z) s (z s)
  have h₂ := addLeMat p htu (z t) (z u) hh.fin
  have h₃ := BinFm.monEnd.matBd5 (sm34 p {s, t, u} z) (BinFm.monEnd.coeffEqSupp _ ((APF.RMA.box (z t) (z u)))) s
  rw [BinFm.monEnd.zId3, smId2] at h₃
  rw [smId2] at h₁
  have comm : RMA.cPair (frobLim p {s, t, u} z s) ((APF.RMA.box (z t) (z u))) = RMA.cPair ((APF.RMA.box (z t) (z u))) (frobLim p {s, t, u} z s) := by
    unfold RMA.cPair; rw [dist_comm]; ring
  rw [← smId7]
  linarith
open Classical in
/-- 按条件分段定义triA。 -/
noncomputable def triA (x y z : OneFil M) : OneFil M :=
  frobLim p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty
/-- 化简后证明RMA.radius恒等式。 -/
theorem triEq_12 (x y z : OneFil M) : RMA.radius (triA p x y z) = RMA.radius (triA p y x z) :=
  CoeffEval.onePointEq_21 (by simp) (by simp) (by simp) _
/-- 化简后证明RMA.radius恒等式。 -/
theorem triEq_11 (x y z : OneFil M) : RMA.radius (triA p x y z) = RMA.radius (triA p x z y) :=
  CoeffEval.onePointEq_23 (by simp) (by simp) (by simp) _
end onePoint_38
open APF.ResGeo RMA in
/-- 由线性关系推出幂的上界。 -/
theorem triBound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : FMS.{0} K} (hM : M.mass = 1)
    (z : Fin 4 → Fin 4 → OneFil M) (hz : ∀ i j, z i j = z j i) :
    RMA.radius (triA 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + RMA.radius (triA 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      RMA.radius (triA 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + RMA.radius (triA 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (RMA.radius ((APF.RMA.box (z 0 1) (z 2 3))) ^ 2 + RMA.radius ((APF.RMA.box (z 0 2) (z 1 3))) ^ 2 + RMA.radius ((APF.RMA.box (z 0 3) (z 1 2))) ^ 2) -
      2 * (RMA.radius (z 0 1) ^ 2 + RMA.radius (z 0 2) ^ 2 + RMA.radius (z 0 3) ^ 2 + RMA.radius (z 1 2) ^ 2 +
        RMA.radius (z 1 3) ^ 2 + RMA.radius (z 2 3) ^ 2) ≤
    RMA.radius (triA 2 ((APF.RMA.box (z 0 1) (z 2 3))) ((APF.RMA.box (z 0 2) (z 1 3))) ((APF.RMA.box (z 0 3) (z 1 2)))) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → OneFil M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := CoeffEval.zModBound_19 (triA 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [CoeffEval.sumEqOnePt, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, triEq_11 2 (z 0 1) (z 1 2), triEq_11 2 (z 0 2),
    triEq_12 2 (z 0 2) (z 2 3), triEq_12 2 (z 0 3), triEq_11 2 (z 1 3), triEq_12 2 (z 1 3)]
  linarith
end APF.Ultralimits
end

/- P.M84951 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace APF.Ultralimits.GaussianRealMgf
/-- 由线性关系推出幂的上界。 -/
private theorem powLeExp_8 (z : ℝ) : z ^ 4 ≤ 3 / 2 * (Real.exp (2 * z) + Real.exp (-2 * z)) := by
  have rootIff := Real.pow_div_factorial_le_exp (2 * |z|) (by positivity) 4
  have even : (2 * |z|) ^ 4 = 16 * z ^ 4 := by rw [mul_pow, Even.pow_abs (by norm_num)]; norm_num
  have side : Real.exp (2 * |z|) ≤ Real.exp (2 * z) + Real.exp (-2 * z) := by
    rcases abs_cases z with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (-2 * z)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (2 * z)]
  rw [even] at rootIff
  norm_num [Nat.factorial] at rootIff
  linarith
/-- 化简后证明Integrable。 -/
private theorem integrableGtGaussianReal_3 : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  simpa [Even.pow_abs (show Even 4 by norm_num)] using this
/-- 由多项式不等式推出积分的上界。 -/
private theorem gaussianRealBound_3 : ∫ z, z ^ 4 ∂gaussianReal 0 1 ≤ 64 := by
  have int := fun t : ℝ => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have mgf : ∀ t : ℝ, ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := fun t => by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  refine (integral_mono integrableGtGaussianReal_3 (((int 2).add (int (-2))).const_mul (3 / 2)) powLeExp_8).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (int 2) (int (-2)), mgf, mgf]
  have two : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
/-- 清分母后证明幂的上界。 -/
private theorem maxLePow_4 {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) : max (|a| - ρ) 0 ^ 2 ≤ a ^ 4 / (16 * ρ ^ 2) := by
  have lin : max (|a| - ρ) 0 ≤ a ^ 2 / (4 * ρ) := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq_abs a]
    nlinarith [sq_nonneg (|a| - 2 * ρ)]
  refine (pow_le_pow_left₀ (le_max_right _ _) lin 2).trans_eq ?_
  field_simp
  norm_num
/-- 整理多项式得距离的上界。 -/
theorem distBound_41 {L : Type*} [CRL L] {x : L2F L} {σ : ℝ} (law : x.rankMes = (gaussianReal 0 1).map fun z => σ * z)
    {ρ : ℝ≥0} (hρ : 0 < ρ) : dist x (x.truncate ρ) ≤ 2 * σ ^ 2 / ρ := by
  have pos : (0 : ℝ) < ρ := hρ
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [L2F.distEqMax, law, integral_map (by fun_prop) (by fun_prop)]
  calc ∫ z, max (|σ * z| - ρ) 0 ^ 2 ∂gaussianReal 0 1
      ≤ ∫ z, σ ^ 4 / (16 * ρ ^ 2) * z ^ 4 ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrableGtGaussianReal_3.const_mul _)
          (.of_forall fun z => (maxLePow_4 pos _).trans_eq (by ring))
    _ ≤ σ ^ 4 / (16 * ρ ^ 2) * 64 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left gaussianRealBound_3 (by positivity)
    _ = (2 * σ ^ 2 / ρ) ^ 2 := by ring
end APF.Ultralimits.GaussianRealMgf
end
end

/- P.M62159 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
namespace Sc
/-- 取t为Real.log s.J。 -/
def t (s : Sc) : ℝ := Real.log s.J
/-- 取srMem为(Real.log s.J)⁻¹ ^ 2。 -/
def srMem (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
/-- 对数尺度的负幂，用来比较高度误差。 -/
def inverseLogPower (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
/-- 要求幂的上界。 -/
def IntLog (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
end Sc
/-- 用下确界定义subIff2。 -/
def subIff2 : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.IntLog C}
/-- 由定义得s.IntLog。 -/
theorem Sc.IntLog.mono {C C' : ℕ} {s : Sc} (h : s.IntLog C) (hC : C' ≤ C) : s.IntLog C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
/-- 化简后证明in的等价刻画。 -/
theorem iffIffSr {p : Sc → Prop} : (∀ᶠ s in subIff2, p s) ↔ ∃ C, ∀ s : Sc, s.IntLog C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.IntLog C} := fun _ _ hC _ hs => Sc.IntLog.mono hs hC
  simpa [subIff2] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
/-- 由iffIffSr.2推出s.IntLog。 -/
theorem subIff_20 (C : ℕ) : ∀ᶠ s : Sc in subIff2, s.IntLog C := iffIffSr.2 ⟨C, fun _ h => h⟩
/-- 由subIff_20推出s.t的上界。 -/
theorem evalEqDep (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.t :=
  (subIff_20 ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
/-- 借助单调性证明幂的上界。 -/
theorem evalE9 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c, evalEqDep 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
/-- 化简后证明s.lam的上界。 -/
theorem cLeLam (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.lam := by simpa using evalE9 c 0
/-- 借助单调性证明幂的上界。 -/
theorem lamBd (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c, cLeLam 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
/-- 化简后证明s.J的上界。 -/
theorem cBd (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.J := by simpa using lamBd c 0
/-- 沿滤子验证s.t的上界。 -/
theorem lamBd2 : ∀ᶠ s : Sc in subIff2, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2, subIff_20 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
/-- 借助单调性证明幂的上界。 -/
private theorem powBd160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
/-- 沿滤子验证幂的上界。 -/
theorem powBdA19 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ b * s.inverseLogPower (a + b + 1) ≤ s.inverseLogPower a := by
  filter_upwards [evalEqDep c, evalEqDep 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 沿滤子验证幂的上界。 -/
theorem lamBd4 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ b * s.tiA (a + b + 1) ≤ s.tiA a := by
  filter_upwards [cLeLam c, cLeLam 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 沿滤子验证乘积的上界。 -/
theorem mulBd7 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.tiA 1 ≤ s.inverseLogPower a := by
  filter_upwards [evalE9 c a, evalEqDep 1, cLeLam 1] with s hc ht hl
  have addBoundCls : 0 < s.t ^ a := by positivity
  rw [Sc.tiA, Sc.inverseLogPower, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
/-- 沿滤子验证乘积至少为一。 -/
theorem oneLeLam_2 (a : ℕ) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.inverseLogPower a * s.lam := by
  filter_upwards [evalE9 1 a, evalEqDep 1] with s hc ht
  rw [Sc.inverseLogPower, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
/-- 沿滤子验证s.tiA等条件同时成立。 -/
theorem antitoneBd : ∀ᶠ s : Sc in subIff2, (∀ a, 0 < s.inverseLogPower a) ∧ Antitone s.inverseLogPower ∧ (∀ a, 0 < s.tiA a) ∧ Antitone s.tiA := by
  filter_upwards [evalEqDep 1, cLeLam 1] with s ht hl
  refine ⟨fun a => by unfold Sc.inverseLogPower; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiA; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
/-- 由线性关系推出乘积的上界。 -/
theorem mulLePow2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 20 * s.t ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [cBd 2, cBd (2 ^ (n + 3)), evalEqDep 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have hJA : 0 < s.J := by linarith
  have hJEqVolume : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hlowAux : s.J ^ N ≤ s.algMap n C₀ := Nat.le_ceil _
  have hupAux : (s.algMap n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.algMap n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlowAux⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) hlowAux
  · calc s.logSubIff n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hupAux
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
/-- 由线性关系推出所需的b₀存在。 -/
theorem existsAtTopLog {p : Sc → Prop} (h : ∀ᶠ s in subIff2, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := iffIffSr.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have finsuppSingle_53 : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J hJA h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans hJA
  filter_upwards [finsuppSingle_53, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J hJA hMulEqMulLeMulOfNonnegRight h2 l hl hl'
  have hpowA : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨hMulEqMulLeMulOfNonnegRight, hpowA, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' C
    _ ≤ J := by rwa [← pow_mul]
namespace EvalGtNcard
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : sm12 C₀ J → Prop}
end EvalGtNcard
/-- 由线性关系推出幂的上界。 -/
theorem powBd30 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 9 ≤ instProperSpaceMat C₀ s.J := by
  filter_upwards [cBd (361 ^ 2)] with s hJA
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hJA
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : UFRep.iocFilter m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hTendstoEqBy : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (UFRep.powLeFilter hJA hTendstoEqBy).trans (by exact_mod_cast Finset.card_le_card hsub)
/-- 沿滤子验证instProperSpaceMat为正。 -/
theorem valPos13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 0 < instProperSpaceMat C₀ s.J := by
  filter_upwards [powBd30 h, cBd 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs
end APF.ResGeo
end
end

/- P.M27720 -/
/- 比较不同素数处的剩余几何及点的约化。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {ι : Type} [Fintype ι]
/-- 取mulExpect为√(𝔼 i, f i ^ 2)。 -/
def mulExpect (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)
/-- 由sqrt_nonneg推出mulExpect非负。 -/
theorem valueNonneg_81 (f : ι → ℝ) : 0 ≤ mulExpect f := Real.sqrt_nonneg _
/-- 由Real.sq_sqrt推出幂恒等式。 -/
theorem powEq_94 (f : ι → ℝ) : mulExpect f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)
/-- 由2推出mulExpect的上界。 -/
theorem aBound_2 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : mulExpect f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩
/-- 由sqrt_le_sqrt推出mulExpect的上界。 -/
theorem sqrtLeSqrtExpectLeExpectLe {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : mulExpect f ≤ mulExpect g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)
/-- 改写后证明mulExpect恒等式。 -/
theorem cEq_9 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : mulExpect (fun _ : ι => c) = c := by
  rw [mulExpect, Fintype.expect_const, Real.sqrt_sq hc]
/-- 改写后证明乘积恒等式。 -/
theorem mulEq_335 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : mulExpect (fun i => c * f i) = c * mulExpect f := by
  simp only [mulExpect, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
/-- 由线性关系推出和式的上界。 -/
theorem addBound_235 (f g : ι → ℝ) : mulExpect (fun i => f i + g i) ≤ mulExpect f + mulExpect g := by
  refine aBound_2 (add_nonneg (valueNonneg_81 f) (valueNonneg_81 g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ mulExpect f * mulExpect g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (valueNonneg_81 f) (valueNonneg_81 g))).2
    rw [mul_pow, powEq_94, powEq_94]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, powEq_94]
  linarith
/-- 借助单调性证明mulExpect的上界。 -/
theorem addBound_106 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : mulExpect f ≤ mulExpect g + (c + mulExpect e) :=
  calc mulExpect f ≤ mulExpect fun i => g i + (c + e i) := sqrtLeSqrtExpectLeExpectLe h₀ h
    _ ≤ mulExpect g + mulExpect fun i => c + e i := addBound_235 _ _
    _ ≤ mulExpect g + (mulExpect (fun _ : ι => c) + mulExpect e) := by gcongr; exact addBound_235 _ _
    _ = mulExpect g + (c + mulExpect e) := by rw [cEq_9 hc]
end APF.ResGeo.InjNat
end
end

/- P.M87397 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 化简后证明v.b为零。 -/
theorem boundedDegreeMvPoly_7 (n : v.T.toLatSys.X) : v.b 0 n = 0 := by
  simpa using v.natAbsEqMul 0 0 0 n
/-- 由线性关系推出差的上界。 -/
theorem subLeDist_20 (y y' z z' : L2F 𝔏) :
    v.b y (v.isUnitIffEval z) - v.b y' (v.isUnitIffEval z') ≤ dist y y' * radius z + radius y' * dist z z' := by
  have intE : ∀ w, v.intE (v.isUnitIffEval w) = 0 := fun w => (v.intgIdL w w).2.1
  have h₁ := (v.intgIdL y y').2.2.2.2 (v.isUnitIffEval z) L2Pt.o (intE z) v.intEqZero
  have h₂ := (v.intgIdL y' 0).2.2.2.2 (v.isUnitIffEval z) (v.isUnitIffEval z') (intE z) (intE z')
  rw [v.valEqZero16, v.valEqZero16, v.dist5] at h₁
  rw [v.boundedDegreeMvPoly_7, v.boundedDegreeMvPoly_7] at h₂
  have e₁ : dist y.negShift y'.negShift * radius z.negShift ≤ dist y y' * radius z :=
    mul_le_mul (L2F.distBd2 v.totalRank_eq_one y y') (L2F.rBd2 v.totalRank_eq_one z) (valNN _) dist_nonneg
  have e₂ : dist y'.negShift (0 : L2F 𝔏).negShift * dist (v.isUnitIffEval z) (v.isUnitIffEval z') ≤ radius y' * dist z z' :=
    mul_le_mul (L2F.distBd2 v.totalRank_eq_one y' 0) (v.distBd26 z z') dist_nonneg (valNN _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end GeoPlace
namespace AGG
variable {A : AGG}
/-- 改写后证明A.logInt为零。 -/
theorem valueEqZero_725 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.logInt ℓ u y z = 0 := by
  rw [logInt, h, Nat.cast_zero, ((A.pl ℓ).intgIdL z z).2.2.2.1, GeoPlace.valEqZero16, mul_zero]
/-- 改写后证明HasSum。 -/
theorem hasSumGtMvPoly (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.logInt ℓ u y z) (A.mvP4 u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.logInt ℓ 0 y z = 0 := fun ℓ => valueEqZero_725 (padicValInt.zero) y z
    simpa only [mvP4, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [mvPEqSum2 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    valueEqZero_725 (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z
/-- 整理多项式得差的上界。 -/
theorem mvPolyLeLog_2 (u : ℤ) (y y' z z' : A.M.F) :
    A.mvP4 u y z - A.mvP4 u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * radius z + radius y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((hasSumGtMvPoly u y z).sub (hasSumGtMvPoly u y' z'))
    ((hasInt u).mul_right _)
  have h := (A.pl ℓ).subLeDist_20 y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [val3, RMA.distE, NNReal.coe_natCast] at h
  rw [logInt, logInt, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
/-- 化简后证明A.mvP4为零。 -/
theorem mvPolyEqZero_22 (u : ℤ) (z : A.M.F) : A.mvP4 u 0 z = 0 := by
  simp only [mvP4, logInt, GeoPlace.boundedDegreeMvPoly_7, mul_zero, finsum_zero]
/-- 由线性关系推出A.mvP4的上界。 -/
theorem mvPolyLeLog_4 (u : ℤ) (y z : A.M.F) : |A.mvP4 u y z| ≤ Real.log |(u : ℝ)| * (radius y * radius z) := by
  have h₁ := mvPolyLeLog_2 u y 0 z z
  have h₂ := mvPolyLeLog_2 u 0 y z z
  rw [mvPolyEqZero_22, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [radius]; linarith, by rw [radius]; linarith⟩
/-- 由线性关系推出幂的上界。 -/
theorem mvPolyLog_2 {v' u : ℤ} (hvAux : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.mvP4 (v' * u ^ r) y z - A.mvP4 u y w| ≤
      Real.log |(v' : ℝ)| * (radius y * radius z) + Real.log |(u : ℝ)| * (radius y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.logInt ℓ (v' * u ^ r) y z - A.logInt ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (radius y * radius z) +
        Real.log ℓ * padicValInt ℓ u * (radius y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul hvAux (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [logInt, logInt, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have opTgt : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * radius z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [RMA.distE, ← mul_smul, dist_smul_smul_eq_abs_sub, dist_comm _ w, radius]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).subLeDist_20 y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).subLeDist_20 y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left opTgt (valNN y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (hasSumGtMvPoly (v' * u ^ r) y z).sub (hasSumGtMvPoly u y w)
  have bound := ((hasInt v').mul_right (radius y * radius z)).add
    ((hasInt u).mul_right (radius y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end AGG
end APF
end
end

/- P.M46329 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open Set
open scoped NNReal
noncomputable section
namespace APF.GeoPlace.InfSupAssocOfLeSupMem
open CSys CSys.ClCmp
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {z z' : L2F 𝔏}
/-- 由v.pure推出属于v.T.C。 -/
theorem mvPNeIsHom (S : 𝔏) : v.realize S ∈ v.T.C Unit := (v.pure S).1
/-- 由nId推出v.realize的上界。 -/
theorem subMonoLe (S : 𝔏) : v.realize S ≤ v.T.o := nId v.T.o ▸ (v.pure S).2.1
/-- 由v.T.L_le_C推出属于v.T.C。 -/
theorem realizeFiltration_mem (z : L2F 𝔏) : (v.realizeFiltration z).pt.1 ∈ v.T.C Unit := v.T.L_le_C _ (v.realizeFiltration z).pt.2
/-- 由le推出v.realize的上界。 -/
theorem grpOverBound_10 (hz : (range z.step).Finite) (c : ℝ) : v.realize (z.step c) ≤ v.T.scale c (v.realizeFiltration z).pt.1 := by
  have le := (monotoneA c (v.T.scaleC _ _ (mvPNeIsHom v _)) (realizeFiltration_mem v z)).2 ((v.isLUB_realizeFilt z hz).1 (mem_range_self c))
  rwa [EvalNeZero.equiv7 _ _ (mvPNeIsHom v _), add_neg_cancel, sId (mvPNeIsHom v _)] at le
/-- 改写后证明所需的M存在。 -/
theorem grpOverBound_3 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.realizeFiltration z).pt.1 ≤ v.T.scale (-M) (v.realize (z.step c)) ⊔ v.T.scale (-c) v.T.o := by
  have hs := L2F.stepA2 hz
  obtain ⟨R, -, -, top⟩ := hs.filterLePow
  refine ⟨max M₀ R, le_max_left _ _, (v.isLUB_realizeFilt z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((monotoneA _ (mvPNeIsHom v _) CSys.lubMem).2 (subMonoLe v _)).trans
      (subNonnegLe (neg_le_neg h₁) CSys.lubMem)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((monotoneA _ (mvPNeIsHom v _) (mvPNeIsHom v _)).2 (v.realize.monotone (hs.anti h₁))).trans
      (subNonnegLe (neg_le_neg (h₂.trans (le_max_right _ _))) (mvPNeIsHom v _))).trans le_sup_left
  · rw [top β h₂, v.subEqBot, subEqBot4]
    exact bot_le
/-- 整理多项式得交的上界。 -/
theorem grpOverBound_11 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale c (v.realizeFiltration z).pt.1 ≤ v.T.subA φ (v.realize (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := grpOverBound_3 v hz (c - φ) c
  set S := v.realize (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := mvPNeIsHom v _
  have ho : v.T.o ∈ v.T.C Unit := CSys.lubMem
  have exMatFull := (monotoneA c (realizeFiltration_mem v z) ((v.T.C Unit).sup_mem (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho))).2 le
  rw [supMemHSEq _ (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho), EvalNeZero.equiv7 _ _ hS, EvalNeZero.equiv7 _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at exMatFull
  have pure := pureNonnegEq (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, sId ho, sId hS] at pure
  refine (inf_le_inf_left _ exMatFull).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.scale_le φ hφ _ ho), inf_comm, pure, subA, nId]
/-- 逐步推得差的上界。 -/
theorem relLeDist_4 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))).toReal ≤ dist (v.realizeFiltration z) (v.realizeFiltration z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toLatSys.relNe (v.realizeFiltration z).pt (v.realizeFiltration z').pt) ?_) (relLeDist2 _ _)
  calc v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))
      ≤ v.T.rel (v.realize (z.step c)) (v.realize (z.step c) ⊓ v.T.scale c (v.realizeFiltration z').pt.1) :=
        v.T.relBd _ ((inf_le_inf_right _ (subMonoLe v _)).trans (grpOverBound_11 v hz' c hφ))
    _ = v.T.rel (v.realize (z.step c)) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.rel_inf _ _
    _ ≤ v.T.rel (v.T.scale c (v.realizeFiltration z).pt.1) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.relBd3 (grpOverBound_10 v hz c) _
    _ = v.T.rel (v.realizeFiltration z).pt.1 (v.realizeFiltration z').pt.1 := relEqReal c (realizeFiltration_mem v z) (realizeFiltration_mem v z')
end APF.GeoPlace.InfSupAssocOfLeSupMem
end
end

/- P.M10585 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {k : ℕ}
/-- 汇集exIsFac、range等数据。 -/
structure RangeHeightNormTrivData (d : ArakDeg A) (E : AGG.SuppDeg A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  exIsFac : ∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, RMA.radius (E.z v).negShift = n₀
variable {E : AGG.SuppDeg A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}
namespace RangeHeightNormTrivData
/-- 化简后证明E.u恒等式。 -/
theorem range8 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [AGG.SuppDeg.u, h.exIsFac]
/-- 改写后证明E.saMvP。 -/
theorem outsidePartL (h : RangeHeightNormTrivData d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.saMvP (atTopElim p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.degNeEval v (atTopElim p) = p.1 + (v : ℕ) * p.2 := by simp [BinFm.Data.degNeEval, E.cast, h.exIsFac, matZ, atTopElim]
  rw [this]
  positivity
/-- 改写后证明和式的上界。 -/
theorem logLeFinrank_4 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (isRelBind : IsCoprime p.1 p.2) : ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      A.mvP4 p.1 (E.rHBd (atTopElim p)) (E.z 0) +
        k * (ht p * n₀ * RMA.radius (E.rHBd (atTopElim p)).negShift + log7 C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range isRelBind (h.outsidePartL h₁ h₂) (by simp [AGG.CharZeroInj.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.range8 0]
  simpa [mul_add] using tail
/-- 化简后证明和式恒等式。 -/
theorem trivEqAdd (h : RangeHeightNormTrivData d E ρ D₀ n₀) : ∑ v, d.suppLog (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.trivE, h.height]
end RangeHeightNormTrivData
/-- 化简后证明ht恒等式。 -/
theorem logEq_129 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
/-- 化简后证明ht恒等式。 -/
theorem logEq_135 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]
/-- 由hu'推出对数为零。 -/
theorem maxEqZero_2 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))
/-- 由线性关系推出对数的上界。 -/
theorem RangeHeightNormTrivData.fin (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * RMA.radius (E.rHBd (atTopElim (u, 1))).negShift ^ 2 - k * (Real.log u * n₀ * RMA.radius (E.rHBd (atTopElim (u, 1))).negShift) +
      d.D (E.rHBd (atTopElim (u, 1))) - (k + 1) * D₀ - (k + 1) * log7 C (k + 1) ρ E.H ≤
    A.mvP4 u (E.rHBd (atTopElim (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.outsidePartL h₁ one_pos)
    (by simp [AGG.CharZeroInj.triv])).1
  have expIdentityMemSubalgebra := h.logLeFinrank_4 hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have hMaxEq_3 : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [logEq_129 (by omega)]
      exact maxEqZero_2 (by omega) (by rw [h.range8]; simp)
  rw [hMaxEq_3, h.trivEqAdd, d.trivE] at main
  rw [logEq_129 (by omega)] at main expIdentityMemSubalgebra
  linarith
/-- 用外延性验证对数的上界。 -/
theorem RangeHeightNormTrivData.degLeN (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * RMA.radius (E.rHBd (atTopElim (1, u))).negShift ^ 2 - k * (Real.log u * n₀ * RMA.radius (E.rHBd (atTopElim (1, u))).negShift) +
      d.D (E.rHBd (atTopElim (1, u))) - (k + 1) * D₀ - (k + 1) * log7 C (k + 1) ρ E.H ≤
    d.logBd16 (E.rHBd (atTopElim (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.outsidePartL one_pos h₂)
    (by simp [AGG.CharZeroInj.triv])).2.2 0 (by rw [h.exIsFac, Matrix.one_fin_two]; simp) (by simp; omega)
  have expIdentityMemSubalgebra := h.logLeFinrank_4 hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.mvP4 1 (E.rHBd (atTopElim (1, u))) (E.z 0) = 0 := by
    simpa using AGG.mvPLog one_ne_zero (E.rHBd (atTopElim (1, u))) (E.z 0)
  have hMaxEq_3 : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v hvAux => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 hvAux).2 (Fin.ext e)
        omega
      rw [logEq_135 (by omega)]
      exact maxEqZero_2 (by omega) (by rw [h.range8]; nlinarith)
  rw [hMaxEq_3, h.trivEqAdd, d.trivE] at main
  rw [logEq_135 (by omega)] at main expIdentityMemSubalgebra
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main expIdentityMemSubalgebra
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
end
end

/- P.M11889 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ}
/-- 由多项式不等式推出d.InlBd。 -/
theorem finInlBound {C : ℝ} (hC : (3 + 4 * √gsRealA) * Real.pi ≤ C) :
    d.InlBd C := by
  intro x δ θ hδ a hx
  have fin : A.IsFinGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2F.rangeInlBd _ θ hδ a, fun b => ?_⟩
    rw [L2F.stepE]
    split_ifs
    exacts [sub24, smsGen ⟨x, _, hx, rfl⟩, sub21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gsRealA) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2F.stepE]
    split_ifs
    · rw [d.degEqZero2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGsGeo.stepEqNorm hx]
      refine binLeReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.intgGtDeg fin).neg
      ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
/-- 由线性关系推出d.LogLog。 -/
theorem degLog_3 {C : ℝ} (hC : 96 ≤ C) : d.LogLog C := by
  intro y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith
end ArakDeg
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A)
/-- 借助单调性证明对数的上界。 -/
private theorem logBound_121 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr
/-- 由线性关系推出d.Log6。 -/
theorem logBound_58 {C : ℝ} (hC : 90 ≤ C) : d.Log6 C := by
  intro k E ν e he
  linarith [RedEmptyLeft.logBd59 E d ν he, logBound_121 hC E.H e]
/-- 由线性关系推出属于A.localDefect。 -/
private theorem logBound_49 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SuppDeg A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedEmptyLeft.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finA E.toData E.fin e), logBound_121 hC E.H E.sumR]
/-- 由线性关系推出d.LogDeg。 -/
theorem eNNRealToRealNonneg {C : ℝ} (hC : 90 ≤ C) : d.LogDeg C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e), fun _ =>
      ENNReal.toReal_nonneg,
    d.logBound_49 hC E hR he, fun P E' h => RedEmptyLeft.subBd10 E d h e⟩
  have law := RedEmptyLeft.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121 hC E.H E.sumR]
/-- 由整数约束推出d.EvalPrimes。 -/
theorem hpSumLeSum {C : ℝ} (hC : 90 ≤ C) :
    d.EvalPrimes C := by
  intro k E
  refine ⟨RedEmptyLeft.evalA2 E, RedEmptyLeft.evalNonnegA E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedEmptyLeft.powEqEval E h hp hp', fun p hp =>
        RedEmptyLeft.dist31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedEmptyLeft.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      d.logBound_49 hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
end ArakDeg
end APF
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (finInlBound)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (degLog_3)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (logBound_58)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (eNNRealToRealNonneg)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (hpSumLeSum)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M12066 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)
/-- 验证对数非负。 -/
private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)
/-- 由线性关系推出d.PrimesIsCoprime。 -/
theorem mulLeMulOfNonnegRightMulNonneg {C : ℝ} (hC : 200 ≤ C) : d.PrimesIsCoprime C := by
  intro k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC
      (mul_nonneg (sq_nonneg (E.sumR : ℝ)) (logNonneg_20 E.sumR))
  refine ⟨?_, fun v hvAux h => ?_⟩
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν (fun _ => 0) fun _ =>
        IsCoprimeInt.intLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicLog]
    linarith
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν _ fun _ => IsCoprimeInt.intLeStep2 d E hp hvAux h
    rw [IsCoprimeInt.rangeEqLog d (IsCoprimeInt.oneInfty E hp)] at sum
    simp only [padicLog]
    linarith
section CoprimeCardCond
variable {k : ℕ} (E : SuppDeg A k) {p : ℤ × ℤ}
/-- 改写后证明E.exIsFac的上界。 -/
private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exIsFac v q.1 q.2).natAbs)
      (Finset.mem_univ (i, j))).trans
    (E.bound v)
/-- 用反证法证明E.H至少为一。 -/
private theorem oneBd4 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natAbsLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v
/-- 由imp_right推出E.sumR恒等式。 -/
private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBd4 E v⟩
/-- 由线性关系推出乘积的上界。 -/
private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H)
    (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith
/-- 由整数约束推出对数的上界。 -/
private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IsCoprimeInt.oneLeMax2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast oneBd4 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    addLeMax_6 (natAbsLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natAbsLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimeInt.valNeZero23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using
          (Int.cast_le (R := ℝ)).2 le)
/-- 由多项式不等式推出所需的D存在。 -/
private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D :=
        fun v w h => by
  have ne : E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, matZ, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := addLeMax_6 (natAbsLeLe E v 0 0) (natAbsLeLe E w 0 1) (natAbsLeLe E v 0 1)
      ((abs_neg _).trans_le (natAbsLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimeInt.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)
/-- 由线性关系推出所需的Fin存在。 -/
private theorem primesLeInt (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) y z ≤
        A.mvP4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.negShift * radius y.negShift) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimeInt.primesLeInt (IsCoprimeInt.valNeZero23 E hp)
    (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨pairwise_disjoint_blocks, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimeInt.logE5 all, Finset.sum_union pairwise_disjoint_blocks, padicLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) =>
        (neg_le_abs _).trans (IsCoprimeInt.padicLog2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPEqSum2 (IsCoprimeInt.valNeZero23 E hp v) y z _ all, Finset.sum_union pairwise_disjoint_blocks]
    linarith [mul_le_mul_of_nonneg_right lamBinEntropy_2 (mul_nonneg (valNN z.negShift) (valNN y.negShift))]
variable {d C} in
/-- 整理多项式得对数的上界。 -/
private theorem Log6.logLeMul_6 (h : d.Log6 C) (ν : CharZeroInj A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log
        (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring
/-- 由线性关系推出和式的上界。 -/
private theorem sumBound_21 (hp : E.saMvP (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤
        t * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd (atTopElim p)).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have sumR : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have inner : t * (E.sumR - (E.rHBd (atTopElim p)).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v,
      (E.R v - (E.z v).mom1) * ln v := by
    rw [IsCoprimeInt.sum3 E hp, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (IsCoprimeInt.oneInfty E hp))
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [sumR] at dualNum2 range ⊢
  linarith
end CoprimeCardCond
/-- 由多项式不等式推出d.IsCoprimeLog。 -/
theorem lowGam {C₁ C₂ C : ℝ} (gam : d.Log6 C₁) (h₁ : 0 ≤ C₁)
    (star : d.PrimesIsCoprime C₂) (h₂ : 0 ≤ C₂) (hC : 8 * C₁ + C₂ ≤ C) : d.IsCoprimeLog C := by
  intro k E p hc hp
  have low := gam.logLeMul_6 E (CharZeroInj.triv A)
  have main := (star E p (CharZeroInj.triv A) (fun _ => ∅) hc hp
      (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs))
      (sq_nonneg (radius (E.rHBd (atTopElim p))))
  simp only [padicLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivE] at low main
  rw [← ht] at height
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) :=
      Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) :=
      Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq),
      mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg_20 E.sumR).trans hLogEqLogLeLog_6))]
/-- 由lowGam推出d.IsCoprimeLog。 -/
theorem arithLowGam {C : ℝ} (hC : 8 * 90 + 200 ≤ C) :
    d.IsCoprimeLog C :=
  lowGam d (gam := Arithmetic.E.DoubleFactorialPiLeFour.logBound_58 d (le_refl (90 : ℝ)))
      (h₁ := by norm_num) (star := mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
          (h₂ := by norm_num) hC
/-- 由线性关系推出对数的上界。 -/
private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C)
    (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤
          log7 C k R H := by
  have expE : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (logNonneg_20 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (logNonneg_20 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [log7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expE (mul_nonneg h₁ X)]
/-- 分情形证明d.IsCoprimeSupp。 -/
theorem dataShare {C₁ C₂ C : ℝ} (gam : d.Log6 C₁) (h₁ : 0 ≤ C₁)
    (star : d.PrimesIsCoprime C₂) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) : d.IsCoprimeSupp C := by
  intro k E R p ν hR hc hp hν
  have sumR : E.sumR = k * R := by simp [BinFm.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLeInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => hν ℓ hDecEq v ((share v).1 ℓ hℓ)
  have low := gam.logLeMul_6 E ν
  have err := sumR ▸ logBound_110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg_20 E.H
  have dualAux_3 : ∀ v, radius (E.z v).negShift * radius (E.rHBd (atTopElim p)).negShift ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IsCoprimeInt.rBd2 (E.int v))
        (IsCoprimeInt.rBd2 (IsCoprimeInt.oneInfty E hp)) (valNN _) (by positivity)
    rw [hR, sumR, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dualAux_3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hMaxEq_3 : Fin k → ℝ, (∀ v, 0 ≤ hMaxEq_3 v) →
      (∀ v, ht p - hMaxEq_3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v,
          hMaxEq_3 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) + (E.sumR + (E.rHBd (atTopElim p)).mom1) *
          (∑ v, (E.R v - (E.z v).mom1) * padicLog (𝔓 v) (E.u v p) + ∑ v,
              (E.R v - (E.z v).mom1) * ln v) := by
    intro ln hMaxEq_3 pos h
    have := sumBound_21 E hp hR (ht p) (ln := fun v => padicLog (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hMaxEq_3 v + k * (2 * Real.log (2 * E.H)))
          (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMaxEq_3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 :=
      fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvAux h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMaxEq_3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvP4 := (le_abs_self _).trans (mvPLog (IsCoprimeInt.valNeZero23 E hp v) (E.rHBd (atTopElim p))
        (E.z v))
    have err := logBound_110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expE : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBound_80 E hc hp v)
        (mul_nonneg (valNN (E.z v).negShift) (valNN (E.rHBd (atTopElim p)).negShift)),
      mul_le_mul_of_nonneg_left (dualAux_3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expE X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [SuppDeg.u, hvAux]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimeInt.valNeZero23 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimeInt.log15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0)
          (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMaxEq_3 v
    have main := inf v₀ hvAux h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_filter] at this
    rw [show d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k * R) R = d.logBd16 _ _ E.sumR (E.R v₀) by rw [sumR, hR]]
    linarith
/-- 由dataShare推出d.IsCoprimeSupp。 -/
theorem arithDataShare {C : ℝ} (hC : 4 * 90 + 200 + 10 ≤ C) :
    d.IsCoprimeSupp C :=
  dataShare d (gam := Arithmetic.E.DoubleFactorialPiLeFour.logBound_58 d (le_refl (90 : ℝ)))
      (h₁ := by norm_num) (star := mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
          (h₂ := by norm_num) hC
end ArakDeg
end APF
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (mulLeMulOfNonnegRightMulNonneg)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (lowGam)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithLowGam)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (dataShare)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithDataShare)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

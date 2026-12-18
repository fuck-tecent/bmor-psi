import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ConvexGeometry
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.WittPolynomials
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeConstants

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 在剩余域代数闭包上的子模系中按坐标分块，以测度计算各块的秩。 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 在维特矩阵的正交标架上检验线性、格拉姆关系和行变换不变性。 -/

/- P.M27881 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits

class MetricCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  matA : X → X → ℝ
  matE : ∀ x y, matA x y = matA y x
  distEqSm : ∀ x y, dist x y ^ 2 = matA x x + matA y y - 2 * matA x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  mat9 : ∀ (t : ℝ≥0) x y, matA (t • x) y = t * matA x y
  hMatrixBound_8 : ∀ z x y, matA z x + matA z y ≤ matA z (box x y)
  boxMidEqL : ∀ x y, box x y = box y x
  boxEqTop : ∀ x, box x 0 = x
  boxE : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  addEqOneSmulGe : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  hMatrixEq : ∀ x y, matA (box x y) (box x y) = matA x x + matA y y + 2 * matA x y
  hDistBound_8 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export MetricCone (matA)

noncomputable abbrev idealEqLog {X : Type*} [MetricCone X] (x : X) : ℝ := dist x 0

section PtsBijOnCond
variable {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y]
theorem matrixEq_484 (x y : Y) : RMA.cPair x y = RMA.cPair y x := RMA.matE x y
theorem distEqMatrix (x y : Y) : dist x y ^ 2 = RMA.cPair x x + RMA.cPair y y - 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.intIoi]
theorem matrixEq_543 (t : ℝ≥0) (x y : Y) : RMA.cPair (t • x) y = t * RMA.cPair x y := RMA.mat4 t x y
theorem boxEq_11 (x y : Y) : RMA.box x y = RMA.box y x := RMA.boxMidEqL x y
theorem boxEqX (x : Y) : RMA.box x 0 = x := RMA.boxEqTop x
theorem boxEq_7 (t : ℝ≥0) (x y : Y) : t • RMA.box x y = RMA.box (t • x) (t • y) :=
  RMA.boxE t x y
theorem boxEqAdd (s t : ℝ≥0) (x : Y) : RMA.box (s • x) (t • x) = (s + t) • x :=
  RMA.add5 s t x
theorem matrixEq_774 (x y : Y) : RMA.cPair (RMA.box x y) (RMA.box x y) =
    RMA.cPair x x + RMA.cPair y y + 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.matEqPow, RMA.powEqMat]
theorem distBound_182 (x y y' : Y) : dist (RMA.box x y) (RMA.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using RMA.distBd x y x y'
end PtsBijOnCond

/-- 用极化配对定义 toMetricSpaceSubtype。 -/
noncomputable abbrev MetricCone.toMetricSpaceSubtype {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, RMA.box x y ∈ S) :
    MetricCone S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨RMA.box x.1 y.1, hb _ x.2 _ y.2⟩
  matA x y := RMA.cPair x.1 y.1
  matE x y := matrixEq_484 x.1 y.1
  distEqSm x y := distEqMatrix x.1 y.1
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
@[simp] theorem matrixEqZero_100 (x : X) : matA 0 x = 0 := by
  rw [← zero_smul' x, mat9, NNReal.coe_zero, zero_mul]
@[simp] theorem matrixEqZero_37 (x : X) : matA x 0 = 0 := by rw [matE, matrixEqZero_100]
theorem powEqRk (x : X) : idealEqLog x ^ 2 = matA x x := by
  rw [distEqSm, matrixEqZero_37, matrixEqZero_37, mul_zero, add_zero, sub_zero]
@[simp] theorem valueEqZero_655 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem matrixEq_90 (t : ℝ≥0) (x y : X) : matA x (t • y) = t * matA x y := by rw [matE, mat9, matE]
theorem lowE (x y : X) : matA x y = (idealEqLog x ^ 2 + idealEqLog y ^ 2 - dist x y ^ 2) / 2 := by
  rw [powEqRk, powEqRk, distEqSm]
  ring
theorem matLeMul (x y : X) : |matA x y| ≤ idealEqLog x * idealEqLog y := by
  have h₁ : dist x y ≤ idealEqLog x + idealEqLog y := dist_triangle_right x y 0
  have h₂ : |idealEqLog x - idealEqLog y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [lowE, abs_le]
  constructor <;> linarith
theorem distE (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, distEqSm, distEqSm]
  simp only [mat9, matrixEq_90]
  ring
theorem val3 (t : ℝ≥0) (x : X) : idealEqLog (t • x) = t * idealEqLog x := by
  rw [idealEqLog, idealEqLog, ← distE, valueEqZero_655]
theorem distEq_41 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * idealEqLog x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, distEqSm, powEqRk]
  simp only [mat9, matrixEq_90]
  ring
theorem matrixLeDist_5 (x y y' : X) : matA x y - matA x y' ≤ idealEqLog x * dist y y' := by
  have signE : ∀ t : ℝ≥0, t * (2 * (matA x y - matA x y' - idealEqLog x * dist y y')) ≤
      matA y y + 2 * idealEqLog y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * idealEqLog x + idealEqLog y := val3 t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ matA y' y' := powEqRk y' ▸ sq_nonneg _
    rw [add_sq, distEqSm (t • x) y, distEqSm (t • x) y', mat9 t x y, mat9 t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (matA x y - matA x y' - idealEqLog x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((matA y y + 2 * idealEqLog y * dist y y' + dist y y' ^ 2) / (2 * (matA x y - matA x y' - idealEqLog x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (signE t) (not_le.2 ht)
theorem distBound_201 (x x' y y' : X) : dist (APF.Ultralimits.MetricCone.box x y) (APF.Ultralimits.MetricCone.box x' y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (APF.Ultralimits.MetricCone.box x' y) _).trans (add_le_add ?_ (hDistBound_8 x' y y'))
  rw [boxMidEqL x y, boxMidEqL x' y]
  exact hDistBound_8 y x x'
theorem distBound_71 (x y : X) : dist x (APF.Ultralimits.MetricCone.box x y) ≤ idealEqLog y := by
  simpa only [boxEqTop, dist_comm (0 : X) y] using hDistBound_8 x 0 y
theorem distBd5 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (APF.Ultralimits.MetricCone.box x y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := hMatrixBound_8 z x y
  simp only [distEqSm, mat9, matrixEq_90, hMatrixEq]
  push_cast
  linarith
theorem contGtMat : Continuous fun p : X × X => matA p.1 p.2 := by
  simp only [lowE]
  fun_prop
theorem contGt : Continuous fun p : X × X => (APF.Ultralimits.MetricCone.box p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => distBound_201 q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
theorem continuousGe_3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [distE, distEq_41]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * idealEqLog p.2).tendsto' p 0 (by simp)
end MetricCone

structure CombAddEqMatrixCombData (X : Type*) [MetricCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  add7 : ∀ a b, comb (a + b) = (APF.Ultralimits.MetricCone.box (comb a) (comb b))
  spanEq : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  matE95 : ∀ a b, matA (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace CombAddEqMatrixCombData
variable {X : Type*} [MetricCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData X ι Γ)
theorem combEqZero : c.comb 0 = 0 := by
  rw [← MetricCone.zero_smul' (c.comb 0), ← c.spanEq, smul_zero]
theorem distEqSum (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [MetricCone.distEqSm, two_mul]
  nth_rw 2 [MetricCone.matE (c.comb a) (c.comb b)]
  simp only [c.matE95, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem continuousComb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.distEqSum, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
theorem matrixEq_293 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    matA (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * matA (c.comb (e k)) (c.comb a) := by
  simp only [c.matE95, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem combEq {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : CombAddEqMatrixCombData X κ fun k l => matA (c.comb (e k)) (c.comb (e l)),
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
section
open scoped NNReal BigOperators

namespace APF.Ultralimits.SumRangeAddCombTheory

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

theorem combEq_9 {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (suppE : Pairwise fun k l => matA (c.comb (b k)) (c.comb (b l)) = 0) :
    idealEqLog (c.comb (∑ k, b k)) ^ 2 = ∑ k, idealEqLog (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, matA (c.comb (∑ k, b k)) (c.comb a) = ∑ k, matA (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.matrixEq_293 1 b a
  rw [MetricCone.powEqRk, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricCone.matE, lin, MetricCone.powEqRk]
  exact Finset.sum_eq_single k (fun l _ hl => suppE hl) fun hk => absurd (Finset.mem_univ k) hk

/-- 以 √((1 / 2) ^ j * N ^ 2) 为上界。 -/
theorem distLePow_18 (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, idealEqLog (c.comb (b l)) ≤ N) (suppE : Pairwise fun k l => matA (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : idealEqLog (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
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

end APF.Ultralimits.SumRangeAddCombTheory
end

/- P.M47344 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FMS.{0} K}

variable [Infinite K]

omit [Infinite K] in
private theorem eNNRealEqAdd {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem monoInfLeLe (x y : monEnd2 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (evalEqEval2 s _).ge.trans (strictMonotoneLe ((ev s).monotone.map_inf_le x y))

/-- 以 rHEqSupp x + rHEqSupp y 为上界。 -/
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y := by
  rcases eq_or_ne (rHEqSupp x + rHEqSupp y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (monoInfLeLe x y s)
  rw [← eNNRealEqAdd hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine eNNRealBd25 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, casesZero, derivationRatFunc_2⟩, 𝔟, hb, ny, valueEqZero_14⟩ := ((genEqEval x hx hη).and (genEqEval y hy hη)).exists
  obtain ⟨matrixCons, sr24⟩ := genBd7 casesZero ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FMS.rank (M := M) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)) - (𝔞.degLeN 𝔟).rank) + 4 * η := fun s _ => by
    have h₁ := (iffMonotone ..).1 casesZero s
    have h₂ := (iffMonotone ..).1 ny s
    simp only [gen, SatF.at, Frobenius.ackMembershipEqS] at h₁ h₂
    have h₃ := addBd35 (x.1 s) (𝔞.fiber (homCoords s)) (y.1 s) (𝔟.fiber (homCoords s))
    have h₄ := (abs_le.1 (subBd (x.1 s ⊓ y.1 s) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)))).2
    have h₅ := (abs_le.1 ((subBd _ _).trans sr24)).1
    rw [gen7] at h₅
    rw [← FMS.subCardEq]
    linarith [valNonneg8 (x.1 s ⊔ y.1 s) (𝔞.fiber (homCoords s) ⊔ 𝔟.fiber (homCoords s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, matrixCons.trans (by linarith), sr24.trans (by linarith), ?_⟩
  simp only [Frobenius.ackMembershipEqOne, NNReal.coe_one, div_one] at derivationRatFunc_2 valueEqZero_14 ⊢
  linarith [SatF.drop ha hb T]

end BiSupIoi
end BinFm
end APF
end
end

/- P.M24748 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2 RMA
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FMS.{0} K}

variable [Infinite K]

section Level
omit [Infinite K]
variable (𝔟 : SatF M) (f : ℕ) (s : OnePoint K)

theorem ackMembershipEq_5 (z : M.F) : 𝔟.sMonMonomial (Frobenius.ackMem K) f s z = 𝔟.intSubr (toZeroMat s) z := by
  simp [SatF.sMonMonomial]

theorem negOneNegNeZeroEq : 𝔟.fiber (oneMat (toZeroMat s)) = 𝔟.fiber (homCoords s) := by
  rcases oneNegEqZeroEq s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SatF.matMatIdEq _ _ (neg_ne_zero.2 one_ne_zero)]

theorem ackMembershipEqMatrix {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.sMonMonomial (Frobenius.ackMem K) f s z = cPair (L2F.ofLatEl (𝔟.at (Frobenius.ackMem K) f s)) z := by
  rw [ackMembershipEq_5, SatF.matrixEq_154 (matNeZero4 _) _ h₀ h₁, negOneNegNeZeroEq, SatF.at, Frobenius.ackMembershipEqS]
end Level

namespace Gen4
variable {s : OnePoint K} {z z' : M.F} {c c' : monEnd2 Λ M → ℝ}

theorem matrixEq_59 {c : monEnd2 (Frobenius.ackMem K) M → ℝ} (h : Gen4 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : monEnd2 (Frobenius.ackMem K) M) : c x = cPair (L2F.ofLatEl (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  have evalBd : ∀ S T : M.Sub Unit, cPair (L2F.ofLatEl S) z - cPair (L2F.ofLatEl T) z ≤ radius z * √(rkDist S T) := fun S T => by
    rw [matE _ z, matE _ z, ← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact matLeDist ..
  have fib : Tendsto (fun n => rkDist (x.1 s) ((𝔞 n).at (Frobenius.ackMem K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => valNonneg8 _ _) (fun n => (iffMonotone x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendstoGtTop5 lim) ?_
  simpa only [ackMembershipEqMatrix _ _ _ h₀ h₁] using tendstoGtTop79 (c := fun S => cPair (L2F.ofLatEl S) z) evalBd fib
end Gen4

end BiSupIoi
end BinFm
end APF
end
end

/- P.M84529 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}

namespace monEnd2
private theorem genH6 (s : OnePoint K) (z : M.F) : BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z) := (genLeMul s z).choose_spec
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y :=
  BiSupIoi.drop x y T
theorem matrixEq_154 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : monEnd2 (Frobenius.ackMem K) M) : intSubr s z x = cPair (L2F.ofLatEl (x.1 s)) z := (genH6 s z).matrixEq_59 h₀ h₁ x

end monEnd2
end BinFm
end APF
end
end

/- P.M14359 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}

namespace monEnd2
section Hom
variable {N : FMS.{0} K} (φ : M.toSMS.Hom N.toSMS)
  (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
theorem monotoneMapInfLeEq (x y : monEnd2 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine RLat.aEqB3 ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [sMonAppEq]
  exact tendsto_nhds_unique (tendstoGt2 _ _)
    ((tendstoGt2 x y).congr fun s => ((congrArg val (φ.appE _ _)).symm.trans (hφ _)).symm)
theorem monotoneLeMapSupEq (x y : monEnd2 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (RLat.aEqB3 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := RLat.val_sup_add_val_inf (hom φ hφ x) (hom φ hφ y)
  rw [← monotoneMapInfLeEq, sMonAppEq, sMonAppEq, sMonAppEq] at this
  rw [sMonAppEq]
  linarith [RLat.val_sup_add_val_inf x y]
theorem genSubmonoidEndLe (x : monEnd2 Λ M) : rHEqSupp (hom φ hφ x) ≤ rHEqSupp x :=
  MulInfNeCofinite.curBd fun _ _ 𝔟 h => ⟨_, MulInfNeCofinite.appApp φ hφ h, (𝔟.iffSupCongr φ hφ).2.2.le⟩
end Hom
section monotone97
variable [DecidableEq K] (γ : GL (Fin 2) K)
end monotone97
section LaxHom
variable {N : FMS.{0} K} (d : FMS.LaxHom M N)
end LaxHom
end monEnd2
end BinFm
end APF
end
end

/- P.M74204 -/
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

theorem finToFinite {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : SmCol (L2F.ofLatEl x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [L2F.stepEqBot2]; split_ifs <;> simp)
  dg a := by
    rw [L2F.stepEqBot2]
    split_ifs <;> simp [sMonEqZero2, bot7, hx]

theorem simpleEq {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : TotalTop N z (L2F.ofLatEl x) = sMonReal N z x := by
  rw [(finToFinite hx).ioiDeg5, L2F.stepIocEq (sMonEqZero3 N z)]

end OfLeInf
end BinFm
end APF
end
end

/- P.M95702 -/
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
theorem DegMat.submonoidEndLeMatrix_3 (H : DegMat N z h) {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) :
    ∑ v ∈ N, monEnd2.intSubr v (z v) x - x.rHEqSupp.toReal ≤ cPair (L2F.ofLatEl x) h :=
  (OfLeInf.simpleEq N z hx).ge.trans (H.le _ (OfLeInf.finToFinite hx).transNeReal)
end monEnd
end BinFm
end APF
end
end

/- P.M32707 -/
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

/-- 逐步推得 𝔟.sub12 g c = 𝔟.fiber (oneMat g)。 -/
theorem monEnd (hg : g.det ≠ 0) (𝔟 : SatF M) {c : TSmul M} (hz : c.z = 0) : 𝔟.sub12 g c = 𝔟.fiber (oneMat g) := by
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

section FromBlocksDetCondition
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

end FromBlocksDetCondition

end BinFm.IntSub
end APF
end
end

/- P.M90576 -/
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
theorem monEnd (hz : c.z = 0) : 𝔟.sub12 g c = 𝔟.fiber (oneMat g) := IntSub.monEnd hg 𝔟 hz
end SatF

end BinFm
end APF
end
end

/- P.M68084 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}

section monotone97
variable [DecidableEq K] (γ : GL (Fin 2) K)

end monotone97

namespace OneGen
variable {j : ℕ} {s : OnePoint K} {c c' : TSmul M} {F F' : monEnd2 Λ M →o M.Sub Unit} (hF : OneGen j s c F)
include hF

theorem aevalIff (hz : c.z = 0) (x : monEnd2 Λ M) : F x = x.1 s := by
  refine xBdEq j F.mono (monEnd2.ev s).mono hF.val (monEnd2.evalEqEval2 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, sub82, 𝔟.monEnd (matNeZero3 _) _ (by rw [smul3, hz, RMA.valEqZero10])]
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
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}

namespace monEnd2
private theorem sMonEnd14 (j : ℕ) (s : OnePoint K) (c : TSmul M) : OneHz.OneGen j s c (sMonEndSub (Λ := Λ) j s c) :=
  ⟨oneEndEq j s c, genEqSmul j s c⟩
end monEnd2

namespace monEnd
variable (ξ η : monEnd Λ M) (j : ℕ) (s : OnePoint K) (c : TSmul M)
theorem monEnd (hz : c.z = 0) : ξ.sub12 j s c = ξ.rHBd s := L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j s c).aevalIff hz _)
end monEnd
end BinFm
end APF
end
end

/- P.M25014 -/
section
open scoped NNReal BigOperators OnePoint
noncomputable section
namespace APF.ResGeo
namespace CoeffEval
open RMA BinFm Classical
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K}

abbrev onePt2 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section monotone97
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem imageEqMemImageEq (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    radius (frobLim p N w s) = radius (frobLim p N z s) := by
  rw [← imE p N z s γ, sqEqNonnegEq p N w s (γ • s), hN]
  refine congrArg radius (rangeOnePtEq p N _ _ _ fun v hvAux => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ hvAux)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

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
end monotone97

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem zModEqOnePoint_3 : ptEmb 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    ptEmb 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ ptEmb (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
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

theorem onePointEq_40 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    frobLim 2 (onePt7 2 K) (onePt6 2 y) s = frobLim 2 (onePt2 K) w s := by
  rw [onePointEq_35]
  refine rangeOnePtEq 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨zModEqOnePoint_3 (K := K).1 ▸ leftInvInj y _, zModEqOnePoint_3 (K := K).2.1 ▸ leftInvInj y _, leftInvInj y ∞⟩

theorem onePointElimEq (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    frobLim 2 (onePt7 2 K) (onePt12 0 z j) s = (APF.RMA.box (z j 0) (z j 1)) := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [onePt12, onePointEq_40 (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    offRangeEq 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), injInjEq 2 _ s ne]
  simp

theorem zModBound_19 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = frobLim 2 (onePt2 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, radius (APF.RMA.box (z j 0) (z j 1)) ^ 2 + ∑ a, ∑ b, radius (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, radius (z j a) ^ 2 ≤
      radius (T (APF.RMA.box (z (0 : ZMod 2) 0) (z (0 : ZMod 2) 1)) (APF.RMA.box (z (1 : ZMod 2) 0) (z (1 : ZMod 2) 1)) (APF.RMA.box (z ∞ 0) (z ∞ 1))) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      frobLim 2 (onePt7 2 K) (onePt6 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, onePointEq_40 h₀ h₁ h]
  let c : TSmul M := ⟨0, 0, 0, boxEqTop 0, IntStep.aevalIff⟩
  have count := finsuppEqAdd (p := 2) 0 c z ∞
  simp only [c, RMA.valEqZero10, boxEqTop, valEqZero8, monEnd.monEnd _ _ _ c rfl, smId2, smId7 2 _ _ ∞, onePointElimEq,
    onePt13, three] at count
  simpa using count
end Two

end CoeffEval
end APF.ResGeo
end
end

/- P.M49599 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits

section onePoint_38
open APF.ResGeo RMA
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem powLeMat8 (hM : M.mass = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsuAux : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → OneFil M) : RMA.radius (frobLim p {s, t, u} z s) ^ 2 ≤
      RMA.cPair (z s) (frobLim p {s, t, u} z s) + RMA.cPair (APF.RMA.box (z t) (z u)) (frobLim p {s, t, u} z s) := by
  have hh := sm52 p {s, t, u} z
  have e := hh.eq
  unfold BinFm.monEnd.TotalTop at e
  rw [Finset.sum_insert (by simp [hst, hsuAux]), Finset.sum_pair htu] at e
  have h₁ := BinFm.monEnd.matBd3 (sm34 p {s, t, u} z) s (z s)
  have h₂ := addLeMat p htu (z t) (z u) hh.fin
  have h₃ := BinFm.monEnd.matBd5 (sm34 p {s, t, u} z) (BinFm.monEnd.coeffEqSupp _ (APF.RMA.box (z t) (z u))) s
  rw [BinFm.monEnd.zId3, smId2] at h₃
  rw [smId2] at h₁
  have comm : RMA.cPair (frobLim p {s, t, u} z s) (APF.RMA.box (z t) (z u)) = RMA.cPair (APF.RMA.box (z t) (z u)) (frobLim p {s, t, u} z s) := by
    unfold RMA.cPair; rw [dist_comm]; ring
  rw [← smId7]
  linarith

open Classical in
noncomputable def triA (x y z : OneFil M) : OneFil M :=
  frobLim p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem triEq_12 (x y z : OneFil M) : RMA.radius (triA p x y z) = RMA.radius (triA p y x z) :=
  CoeffEval.onePointEq_21 (by simp) (by simp) (by simp) _
theorem triEq_11 (x y z : OneFil M) : RMA.radius (triA p x y z) = RMA.radius (triA p x z y) :=
  CoeffEval.onePointEq_23 (by simp) (by simp) (by simp) _
end onePoint_38

open APF.ResGeo RMA in
/-- 用线性估计证明半径的比较关系。 -/
theorem triBound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : FMS.{0} K} (hM : M.mass = 1)
    (z : Fin 4 → Fin 4 → OneFil M) (hz : ∀ i j, z i j = z j i) :
    RMA.radius (triA 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + RMA.radius (triA 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      RMA.radius (triA 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + RMA.radius (triA 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (RMA.radius (APF.RMA.box (z 0 1) (z 2 3)) ^ 2 + RMA.radius (APF.RMA.box (z 0 2) (z 1 3)) ^ 2 + RMA.radius (APF.RMA.box (z 0 3) (z 1 2)) ^ 2) -
      2 * (RMA.radius (z 0 1) ^ 2 + RMA.radius (z 0 2) ^ 2 + RMA.radius (z 0 3) ^ 2 + RMA.radius (z 1 2) ^ 2 +
        RMA.radius (z 1 3) ^ 2 + RMA.radius (z 2 3) ^ 2) ≤
    RMA.radius (triA 2 (APF.RMA.box (z 0 1) (z 2 3)) (APF.RMA.box (z 0 2) (z 1 3)) (APF.RMA.box (z 0 3) (z 1 2))) ^ 2 := by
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
section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace APF.Ultralimits.GaussianRealMgfTheory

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

private theorem integrableGtGaussianReal_3 : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  simpa [Even.pow_abs (show Even 4 by norm_num)] using this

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

private theorem maxLePow_4 {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) : max (|a| - ρ) 0 ^ 2 ≤ a ^ 4 / (16 * ρ ^ 2) := by
  have lin : max (|a| - ρ) 0 ≤ a ^ 2 / (4 * ρ) := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq_abs a]
    nlinarith [sq_nonneg (|a| - 2 * ρ)]
  refine (pow_le_pow_left₀ (le_max_right _ _) lin 2).trans_eq ?_
  field_simp
  norm_num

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

end APF.Ultralimits.GaussianRealMgfTheory
end
end

/- P.M62159 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def srMem (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def erA (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def IntLog (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
end Sc
def subIff2 : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.IntLog C}

theorem Sc.IntLog.mono {C C' : ℕ} {s : Sc} (h : s.IntLog C) (hC : C' ≤ C) : s.IntLog C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
theorem iffIffSr {p : Sc → Prop} : (∀ᶠ s in subIff2, p s) ↔ ∃ C, ∀ s : Sc, s.IntLog C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.IntLog C} := fun _ _ hC _ hs => Sc.IntLog.mono hs hC
  simpa [subIff2] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
theorem subIff_20 (C : ℕ) : ∀ᶠ s : Sc in subIff2, s.IntLog C := iffIffSr.2 ⟨C, fun _ h => h⟩
theorem evalEqDep (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.t :=
  (subIff_20 ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
theorem evalE9 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c, evalEqDep 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
theorem cLeLam (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.lam := by simpa using evalE9 c 0
theorem lamBd (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c, cLeLam 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
theorem cBd (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.J := by simpa using lamBd c 0
theorem lamBd2 : ∀ᶠ s : Sc in subIff2, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2, subIff_20 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
private theorem powBd160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem powBdA19 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ b * s.erA (a + b + 1) ≤ s.erA a := by
  filter_upwards [evalEqDep c, evalEqDep 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
theorem lamBd4 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ b * s.tiA (a + b + 1) ≤ s.tiA a := by
  filter_upwards [cLeLam c, cLeLam 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
theorem mulBd7 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.tiA 1 ≤ s.erA a := by
  filter_upwards [evalE9 c a, evalEqDep 1, cLeLam 1] with s hc ht hl
  have addBoundCls : 0 < s.t ^ a := by positivity
  rw [Sc.tiA, Sc.erA, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
theorem oneLeLam_2 (a : ℕ) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.erA a * s.lam := by
  filter_upwards [evalE9 1 a, evalEqDep 1] with s hc ht
  rw [Sc.erA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem antitoneBd : ∀ᶠ s : Sc in subIff2, (∀ a, 0 < s.erA a) ∧ Antitone s.erA ∧ (∀ a, 0 < s.tiA a) ∧ Antitone s.tiA := by
  filter_upwards [evalEqDep 1, cLeLam 1] with s ht hl
  refine ⟨fun a => by unfold Sc.erA; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiA; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
/-- 利用单调性证明 20 * s.t ≤ s.logSubIff n C₀ 等条件。 -/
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
/-- 利用单调性证明与对数有关的存在性结论。 -/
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
theorem valPos13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 0 < instProperSpaceMat C₀ s.J := by
  filter_upwards [powBd30 h, cBd 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end APF.ResGeo
end
end

/- P.M27720 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA

variable {ι : Type} [Fintype ι]

def mulExpect (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem valueNonneg_81 (f : ι → ℝ) : 0 ≤ mulExpect f := Real.sqrt_nonneg _

theorem powEq_94 (f : ι → ℝ) : mulExpect f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem aBound_2 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : mulExpect f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem sqrtLeSqrtExpectLeExpectLe {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : mulExpect f ≤ mulExpect g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem cEq_9 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : mulExpect (fun _ : ι => c) = c := by
  rw [mulExpect, Fintype.expect_const, Real.sqrt_sq hc]

theorem mulEq_335 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : mulExpect (fun i => c * f i) = c * mulExpect f := by
  simp only [mulExpect, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem addBound_235 (f g : ι → ℝ) : mulExpect (fun i => f i + g i) ≤ mulExpect f + mulExpect g := by
  refine aBound_2 (add_nonneg (valueNonneg_81 f) (valueNonneg_81 g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ mulExpect f * mulExpect g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (valueNonneg_81 f) (valueNonneg_81 g))).2
    rw [mul_pow, powEq_94, powEq_94]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, powEq_94]
  linarith

theorem addBound_106 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : mulExpect f ≤ mulExpect g + (c + mulExpect e) :=
  calc mulExpect f ≤ mulExpect fun i => g i + (c + e i) := sqrtLeSqrtExpectLeExpectLe h₀ h
    _ ≤ mulExpect g + mulExpect fun i => c + e i := addBound_235 _ _
    _ ≤ mulExpect g + (mulExpect (fun _ : ι => c) + mulExpect e) := by gcongr; exact addBound_235 _ _
    _ = mulExpect g + (c + mulExpect e) := by rw [cEq_9 hc]

end APF.ResGeo.InjNat
end
end

/- P.M31764 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

section CoeffH
variable {B : Type} [Fintype B]
namespace BindD
variable (P : BindD)
def subringAux_55 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | (fun β => (ω β).2) ∈ G}
def subringAux_124 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | P.y ω ∈ G}
structure SrLam (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  cardDepLe : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  variableChangeEq : P.Δ = P.ε * P.N
  facBd : 8 ≤ P.ε * P.Δ
  cartanMatrixPosDef : 0 < P.A
  hMulBound_2 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  hMulBound_9 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(exCastSubmat j κ).real (P.subringAux_55 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  hMulBound_18 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(exCastSubmat j κ).real (P.subringAux_124 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (exCastSubmat j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  hValueNonneg_16 : 0 ≤ P.s
  completionE : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end BindD

def CoeffEvalH (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def coeffCond (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := CoeffEvalH 0 0 N
end CoeffH

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

variable {p} {j : B → ℕ}
namespace MatZeroLocus
variable {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ)
def analyticAtA (P : BindD) : ℝ := RLat.rel (X.M P) (X.psIdl P)
end MatZeroLocus

structure LiftSubLiftInfCellData {M : FMS.{0} (midCl p)} {c : ℕ} (w : SubRead M j c) (s : ℕ) (η : ℝ) where
  N : FMS.{0} (midCl p)
  a : SAEndCell N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank S ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ (1 + η) * rank S
  liftBd : ∀ d, a.G.midFldGt {d} ≤ lift (w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  liftLePow : ∀ H : Set (B → ℕ),
    lift (w.G.midFldGt H) ≤ a.G.midFldGt {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.midFldGt {d}).sub3 (idealSpan a.T ε) ≤
    lift ((w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).sub3 (w.U ε).1)

structure distLeAdd {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ) (P : BindD) (D : ℕ) where
  N : FMS.{0} (midCl p)
  a : SAEndCell N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.smMat5 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  hLiftEq : ∀ S, lift (S ⊓ X.M P ⊔ X.smMat5 P) = lift S
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank (S ⊓ X.M P) - rank (S ⊓ X.smMat5 P) ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ rank (S ⊓ X.M P) - rank (S ⊓ X.smMat5 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, comapA p j D d β ≤ P.R + P.Δ + 2
  liftBound_2 : ∀ d, a.G.midFldGt {d} ≤ lift (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))
  liftLeComap : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β) →
    (a.G.midFldGt {d}).sub3 (idealSpan a.T (WCP.wittVec2 p (midCl p) z)) ≤ lift (X.Y z (eval3 T) 0 c)
end Geometry

end APF.PPM.WittGeo
end
end

/- P.M89446 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {B : Type} [Fintype B]

theorem measurableSetAux_3 (τ : B → ℝ) (c N : ℝ) : MeasurableSet (CoeffEvalH τ c N) := by
  have h₁ : MeasurableSet {x : B → ℝ | ∀ β, 0 ≤ x β} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le measurable_const (measurable_pi_apply β)
  have h₂ : MeasurableSet {x : B → ℝ | ∑ β, x β < N} := measurableSet_lt (by fun_prop) measurable_const
  have h₃ : MeasurableSet {x : B → ℝ | ∑ β, τ β * x β ≤ c} := measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter h₃)

theorem singleLeSumMemUnivMem (τ : B → ℝ) (c N : ℝ) : ∀ x ∈ CoeffEvalH τ c N, ∀ β, 0 ≤ x β ∧ x β ≤ N := fun _ hx β =>
  ⟨hx.1 β, (Finset.single_le_sum (fun β _ => hx.1 β) (Finset.mem_univ β)).trans hx.2.1.le⟩

theorem volumeNeTop (τ : B → ℝ) (c N : ℝ) : volume (CoeffEvalH τ c N) ≠ ⊤ := by
  have h : CoeffEvalH τ c N ⊆ Set.Icc 0 fun _ => N := fun x hx =>
    ⟨fun β => (singleLeSumMemUnivMem τ c N x hx β).1, fun β => (singleLeSumMemUnivMem τ c N x hx β).2⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono h)

theorem volumeBound {τ : B → ℝ} {c c' N N' : ℝ} (hc : c ≤ c') (hN : N ≤ N') :
    volume.real (CoeffEvalH τ c N) ≤ volume.real (CoeffEvalH τ c' N') :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1.trans_le hN, hx.2.2.trans hc⟩) (volumeNeTop τ c' N')

theorem cardLeVolume {N : ℝ} (hN : 0 < N) : (N / Fintype.card B) ^ Fintype.card B ≤ volume.real (coeffCond B N) := by
  have prodMulDistribHprod : volume.real (Set.univ.pi fun _ : B => Set.Ico (0 : ℝ) (N / Fintype.card B)) =
      (N / Fintype.card B) ^ Fintype.card B := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal (a := fun _ => 0) fun _ => by positivity]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ]
  rw [← prodMulDistribHprod]
  refine measureReal_mono (fun x hx => ⟨fun β => (hx β trivial).1, ?_, by simp⟩) (volumeNeTop _ _ _)
  rcases isEmpty_or_nonempty B with hB | hB
  · simpa using hN
  · have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ β, x β < ∑ _β : B, N / Fintype.card B :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ => (hx β trivial).2
      _ = N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp

theorem volumePos {N : ℝ} (hN : 0 < N) : 0 < volume.real (coeffCond B N) := by
  refine lt_of_lt_of_le ?_ (cardLeVolume hN)
  rcases Nat.eq_zero_or_pos (Fintype.card B) with h | h
  · simp [h]
  · positivity

/-- 给出 volume.real (CoeffEvalH τ c' N') 的上界。 -/
private theorem volumeBound_5 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (CoeffEvalH τ c' N') ≤ volume.real (CoeffEvalH τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signE : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalH τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarAux : volume signE = volume (CoeffEvalH τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalH τ c' N' ⊆ signE ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (singleLeSumMemUnivMem τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (signE ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hfarAux ▸ volumeNeTop τ c N) isCompact_Icc.measure_ne_top
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc volume.real (CoeffEvalH τ c' N') ≤ volume.real (signE ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signE + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarAux, measureReal_def]

private theorem cardBound_179 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (coeffCond B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hvAux := cardLeVolume (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

theorem volumeBound_2 (B : Type) [Fintype B] : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + C * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalH τ (c + s) (N + s)) ≤ volume.real (CoeffEvalH τ c N) + C * (s / N) * volume.real (coeffCond B N) := by
  refine ⟨(2 * Fintype.card B) ^ Fintype.card B, by positivity, fun N s hN hs hsN => ⟨?_, ?_⟩⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCond B (N + s) ⊆ coeffCond B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_5 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_179 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_5 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_179 hN hs hsN))

private theorem ncardLeCard2 {σ : Type} [Fintype σ] (n : ℕ) : {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite := by
  have h : {f : σ → ℕ | ∀ v, f v ≤ n}.Finite := Set.Finite.pi' fun _ => Set.finite_Iic n
  exact h.preimage DFunLike.coe_injective.injOn

def pts (w τ : B → ℝ) (c N : ℝ) : Set (B →₀ ℕ) := {a | (fun β => a β / w β) ∈ CoeffEvalH τ c N}

theorem pts_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (τ : B → ℝ) (c N : ℝ) : (pts w τ c N).Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun β => ⌈N * w β⌉₊
  refine (ncardLeCard2 n).subset fun a ha β => le_trans ?_ (hn β)
  have h : (a β : ℝ) / w β ≤ N := (singleLeSumMemUnivMem τ c N _ ha β).2
  rw [div_le_iff₀ (one_pos.trans_le (hw β))] at h
  exact_mod_cast h.trans (Nat.le_ceil _)

private def box (w : B → ℝ) (a : B →₀ ℕ) : Set (B → ℝ) :=
  Set.univ.pi fun β => Set.Ico (a β / w β) ((a β + 1) / w β)

omit [Fintype B] in
private theorem piGtIcc {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) {a : B →₀ ℕ} {x : B → ℝ} :
    x ∈ box w a ↔ ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := by
  refine Set.mem_univ_pi.trans (forall_congr' fun β => ?_)
  rw [Set.mem_Ico, div_le_iff₀ (one_pos.trans_le (hw β)), lt_div_iff₀ (one_pos.trans_le (hw β))]

private theorem volumeEqOne_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (a : B →₀ ℕ) : (∏ β, w β) * volume.real (box w a) = 1 := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hle : (fun β => (a β : ℝ) / w β) ≤ fun β => (a β + 1) / w β := fun β =>
    div_le_div_of_nonneg_right (by linarith) (hw₀ β).le
  rw [measureReal_def, box, Real.volume_pi_Ico_toReal hle, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun β _ => ?_
  have := (hw₀ β).ne'
  field_simp
  ring

private theorem volumeNeTop_2 (w : B → ℝ) (a : B →₀ ℕ) : volume (box w a) ≠ ⊤ := by
  rw [box, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem volumeEqCard {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (S : Finset (B →₀ ℕ)) :
    (∏ β, w β) * volume.real (⋃ a ∈ S, box w a) = S.card := by
  have hdisj : (S : Set (B →₀ ℕ)).PairwiseDisjoint (box w) := by
    intro a _ a' _ hNeA
    refine Set.disjoint_left.mpr fun x hx hx' => hNeA (Finsupp.ext fun β => ?_)
    obtain ⟨h₁, h₂⟩ := (piGtIcc hw).mp hx β
    obtain ⟨h₃, h₄⟩ := (piGtIcc hw).mp hx' β
    have h₅ : a β < a' β + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : a' β < a β + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [measureReal_biUnion_finset hdisj (fun a _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun a _ => volumeNeTop_2 w a, Finset.mul_sum, Finset.sum_congr rfl fun a _ => volumeEqOne_2 hw a]
  simp

theorem volumeLePts {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β) (c N : ℝ) :
    (∏ β, w β) * volume.real (CoeffEvalH τ c N) ≤ (pts w τ c N).ncard := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := pts_2 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← volumeEqCard hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) ?_) (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  · let a : B →₀ ℕ := Finsupp.equivFunOnFinite.symm fun β => ⌊x β * w β⌋₊
    have ha : ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := fun β =>
      ⟨Nat.floor_le (mul_nonneg (hx.1 β) (hw₀ β).le), Nat.lt_floor_add_one _⟩
    have hle : ∀ β, (a β : ℝ) / w β ≤ x β := fun β => (div_le_iff₀ (hw₀ β)).mpr (ha β).1
    have hmem : a ∈ pts w τ c N :=
      ⟨fun β => div_nonneg (Nat.cast_nonneg _) (hw₀ β).le,
        (Finset.sum_le_sum fun β _ => hle β).trans_lt hx.2.1,
        (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hle β) (hτ β)).trans hx.2.2⟩
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hmem) ((piGtIcc hw).mpr ha)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun a _ => (volumeNeTop_2 w a).lt_top).ne

/-- 给出 ((pts w τ c N).ncard : ℝ) 的上界。 -/
theorem ptsLeVolume {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β ∧ τ β ≤ 1) (c N : ℝ) :
    ((pts w τ c N).ncard : ℝ) ≤ (∏ β, w β) * volume.real (CoeffEvalH τ (c + Fintype.card B) (N + Fintype.card B)) := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := pts_2 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← volumeEqCard hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _))
    (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  refine Set.iUnion₂_subset fun a ha x hx => ?_
  have hmem : a ∈ pts w τ c N := hfin.mem_toFinset.mp ha
  have hle : ∀ β, x β ≤ a β / w β + 1 := fun β => by
    have h₁ : x β < (a β + 1) / w β := (hx β trivial).2
    have h₂ : 1 / w β ≤ 1 := (div_le_one (hw₀ β)).mpr (hw β)
    rw [add_div] at h₁
    linarith
  refine ⟨fun β => (hmem.1 β).trans (hx β trivial).1, ?_, ?_⟩
  · calc ∑ β, x β ≤ ∑ β, (a β / w β + 1) := Finset.sum_le_sum fun β _ => hle β
      _ = ∑ β, a β / w β + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ < N + Fintype.card B := add_lt_add_of_lt_of_le hmem.2.1 le_rfl
  · calc ∑ β, τ β * x β ≤ ∑ β, (τ β * (a β / w β) + 1) := Finset.sum_le_sum fun β _ => by
          have h₁ := mul_le_mul_of_nonneg_left (hle β) (hτ β).1
          have h₂ := (hτ β).2
          linarith
      _ = ∑ β, τ β * (a β / w β) + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ ≤ c + Fintype.card B := add_le_add hmem.2.2 le_rfl

end APF.PPM.WittGeo
end
end

/- P.M32309 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.IntgGeLe

theorem measureEq_40 {ι : Type} [Fintype ι] {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ) (h₀ : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Integrable (f i) μ) :
    (Measure.pi fun i => μ.withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun ω => ENNReal.ofReal (∏ i, f i (ω i)) := by
  have : ∀ i, IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f i x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hf i).2
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun ω : ι → E => ∏ i, f i (ω i)) (Measure.pi fun i => μ.restrict (s i)) :=
    Integrable.fintype_prod fun i => (hf i).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω => Finset.prod_nonneg fun i _ => h₀ i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h₀ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hf i).restrict (.of_forall (h₀ i))]

variable {B : Type} [Fintype B]

def gaussianPDFRealToNNReal (i : ℕ) (κ : ℝ) (u : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.1 * gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.2
def charpolyE (j : B → ℕ) (κ : ℝ) (ω : srA B) : ℝ := ∏ β, gaussianPDFRealToNNReal (j β) κ (ω β)

theorem volumeEq_2 (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) :
    exCastSubmat j κ = (volume : Measure (srA B)).withDensity fun ω => ENNReal.ofReal (charpolyE j κ ω) := by
  have hNeA : ∀ i : ℕ, ((i + 1) * κ).toNNReal ≠ 0 := fun i => (Real.toNNReal_pos.2 (addPos9 i hκ)).ne'
  have h₁ : ∀ i : ℕ, (gaussianReal 0 ((i + 1) * κ).toNNReal).prod (gaussianReal 0 ((i + 1) * κ).toNNReal) =
      (volume : Measure (ℝ × ℝ)).withDensity fun u => ENNReal.ofReal (gaussianPDFRealToNNReal i κ u) := fun i => by
    rw [gaussianReal_of_var_ne_zero _ (hNeA i),
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), Measure.volume_eq_prod]
    congr 1
    funext u
    rw [gaussianPDFRealToNNReal, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rfl
  unfold exCastSubmat
  simp only [h₁]
  refine measureEq_40 volume (fun β => gaussianPDFRealToNNReal (j β) κ)
    (fun β u => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) fun β => ?_
  exact (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)

theorem expEq_67 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) :
    gaussianPDFRealToNNReal i κ u = (2 * Real.pi * ((i + 1) * κ))⁻¹ * Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ))) := by
  have hvAux := addPos9 i hκ
  have hpos : 0 ≤ 2 * Real.pi * ((i + 1) * κ) := by positivity
  simp only [gaussianPDFRealToNNReal, gaussianPDFReal, Real.coe_toNNReal _ hvAux.le, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hpos, ← Real.exp_add]
  congr 2
  ring

theorem valuePos_56 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) : 0 < gaussianPDFRealToNNReal i κ u := by
  rw [expEq_67 i hκ]
  positivity

theorem powEq_89 (i : ℕ) {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    gaussianPDFRealToNNReal i (σ ^ 2) (A * σ, 0) = gaussianPDFRealToNNReal i 1 (A, 0) / σ ^ 2 := by
  rw [expEq_67 i (by positivity), expEq_67 i one_pos]
  have h : -((A * σ) ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * σ ^ 2)) = -(A ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * 1)) := by
    field_simp
    ring
  simp only [h]
  field_simp

/-- 选取 t 使 |t| ≤ 5 * ε。 -/
theorem mulEqExp_2 (i : ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hA : 0 ≤ A)
    (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ) {u : ℝ × ℝ} (h₁ : |u.1 - A| ≤ 4 * N) (h₂ : |u.2| ≤ 4 * N) :
    ∃ t, |t| ≤ 5 * ε ∧ gaussianPDFRealToNNReal i κ u = gaussianPDFRealToNNReal i κ (A, 0) * Real.exp t := by
  have hvAux := addPos9 i hκ
  refine ⟨-(u.1 ^ 2 - A ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ)), ?_, ?_⟩
  · have hN₀ : 0 ≤ 4 * N := (abs_nonneg _).trans h₁
    have e₁ : (u.1 - A) ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₁).1 (abs_le.1 h₁).2
    have e₂ : u.2 ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₂).1 (abs_le.1 h₂).2
    have e₃ : A * (u.1 - A) ≤ A * (4 * N) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).2 hA
    have e₄ : A * -(4 * N) ≤ A * (u.1 - A) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).1 hA
    have e₅ : ε ^ 2 * κ ≤ 1 / 100 * (ε * κ) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hε' (by positivity)
    have e₆ : ε * κ ≤ ε * ((i + 1) * κ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hκ.le (by simp)) hε.le
    have e₇ : 0 < ε * κ := by positivity
    rw [abs_div, abs_neg, abs_of_pos (mul_pos two_pos hvAux), div_le_iff₀ (mul_pos two_pos hvAux), abs_le]
    constructor
    · nlinarith [sq_nonneg (u.1 - A), sq_nonneg u.2]
    · nlinarith
  · rw [expEq_67 i hκ, expEq_67 i hκ, mul_assoc _ _ (Real.exp _), ← Real.exp_add]
    congr 2
    simp only
    ring

theorem charpolyEqCard (j : B → ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hA : 0 ≤ A) (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ)
    {ω : srA B} (h : ∀ β, |(ω β).1 - A| ≤ 4 * N ∧ |(ω β).2| ≤ 4 * N) :
    |charpolyE j κ ω - charpolyE j κ fun _ => (A, 0)| ≤ 10 * Fintype.card B * ε * charpolyE j κ fun _ => (A, 0) := by
  have hb : (0 : ℝ) ≤ Fintype.card B * ε := by positivity
  choose t ht hd using fun β => mulEqExp_2 (j β) hκ hε (by nlinarith) hA hAN hN (h β).1 (h β).2
  have hsum : |∑ β, t β| ≤ Fintype.card B * (5 * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun β _ => ht β
  have hpos : 0 < charpolyE j κ fun _ => (A, 0) := Finset.prod_pos fun β _ => valuePos_56 _ hκ _
  have heq : charpolyE j κ ω = (charpolyE j κ fun _ => (A, 0)) * Real.exp (∑ β, t β) := by
    simp only [charpolyE, hd, Finset.prod_mul_distrib, Real.exp_sum]
  have hexpAux := Real.abs_exp_sub_one_le (x := ∑ β, t β) (by nlinarith)
  rw [heq, ← mul_sub_one, abs_mul, abs_of_pos hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

/-- 以 η * volume.real S 为上界。 -/
theorem depLeCard (j : B → ℕ) {κ ϱ η : ℝ} (hκ : 0 < κ) {S : Set (srA B)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (h : ∀ ω ∈ S, |charpolyE j κ ω - ϱ| ≤ η) :
    |(exCastSubmat j κ).real S - ϱ * volume.real S| ≤ η * volume.real S := by
  have hmeas : Measurable (charpolyE j κ) := by
    unfold charpolyE gaussianPDFRealToNNReal
    fun_prop
  have h₀ : ∀ ω, 0 ≤ charpolyE j κ ω := fun ω => Finset.prod_nonneg fun β _ => (valuePos_56 _ hκ _).le
  have hc : ∀ c : ℝ, IntegrableOn (fun _ => c) S volume := fun c => integrableOn_const hfin
  have hint : IntegrableOn (charpolyE j κ) S volume :=
    Measure.integrableOn_of_bounded (M := η + |ϱ|) hfin hmeas.aestronglyMeasurable
      ((ae_restrict_iff' hS).2 (.of_forall fun ω hω => by
        have := abs_sub_abs_le_abs_sub (charpolyE j κ ω) ϱ
        have := h ω hω
        rw [Real.norm_eq_abs]
        linarith))
  have hRealEqTrue : (exCastSubmat j κ).real S = ∫ ω in S, charpolyE j κ ω := by
    rw [volumeEq_2 j hκ, Measure.real, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall h₀), ENNReal.toReal_ofReal (integral_nonneg h₀)]
  have hsub : ∫ ω in S, (charpolyE j κ ω - ϱ) = (exCastSubmat j κ).real S - ϱ * volume.real S := by
    rw [integral_sub hint (hc ϱ), hRealEqTrue, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hsub]
  exact norm_setIntegral_le_of_norm_le_const (f := fun ω => charpolyE j κ ω - ϱ) hfin.lt_top h

end APF.PPM.WittGeo.IntgGeLe
end
end

/- P.M59107 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {B : Type} [Fintype B]

namespace BindD
variable (P : BindD)
theorem measurableSetSubring_6 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_55 G) :=
  P.msSetSr4.inter ((by fun_prop : Measurable fun (ω : srA B) β => (ω β).2) h)
theorem measurableSetSubring_5 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_124 G) :=
  P.msSetSr4.inter (P.msSr h)

private theorem volumeEqENNReal_10 (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.sr49 ∩ {ω : srA B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have prodMulDistribHprod : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (prodMulDistribHprod.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [sr49, morGt, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem volumeEqENNReal_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_55 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volumeEqENNReal_10 hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
theorem volumeEqENNReal_5 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_124 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.volumeEqENNReal_10 hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntgGeLe.charpolyE j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (srA B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(exCastSubmat j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeEq : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeEq
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntgGeLe.depLeCard j hκ hS hfin fun ω hω => IntgGeLe.charpolyEqCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h
end BindD

private theorem oneLeExp_6 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists

private theorem powPos_11 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists

private theorem charpolyEqEq (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring

/-- 构造满足乘方条件的 A、ρ、v₀、σ₀。 -/
theorem volumeEq (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      (add_le_add_left) (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, finsuppSingle_53⟩ := oneLeExp_6 b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, htailAux_3, htail⟩ := powPos_11 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ hValGt => ?_⟩
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        facBd := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionE := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, BindD.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntgGeLe.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfEq_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le

end APF.PPM.WittGeo
end
end

/- P.M21864 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem cardEqNcard (j s : B → ℕ) :
    Fintype.card (sm39 p j s) = {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β})

private theorem cardPos_11 (j s : B → ℕ) : 0 < Fintype.card (sm39 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WCP.domDeg]⟩⟩

/-- 选取 s 使 Nonempty (LiftSubLiftInfCellData w s η)。 -/
theorem existsOutPrime_2 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FMS.{0} (midCl p)) (w : SubRead M j c), Nonempty (LiftSubLiftInfCellData w s η) := by
  obtain ⟨s, castNonnegDivNonneg⟩ := ncardBd4 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← cardEqNcard j s, ← cardEqNcard j fun β => s β + c * p ^ j β] at castNonnegDivNonneg
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (sm39 p j s) := Nat.cast_pos.2 (cardPos_11 j s)
  obtain ⟨C⟩ := algNumsEqConj w s
  obtain ⟨Z⟩ : Nonempty (ProbabilityRepMem.FldZeroZero C.𝕄 (Fintype.card (sm39 p j s) : ℝ)⁻¹) :=
    ProbabilityRepMem.tendstoNeRep C.𝕄 (Fintype.card (sm39 p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (cardPos_11 j s).ne'))
  obtain ⟨a, ha⟩ := ProbabilityRepMem.exRepSm C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.infEqRk, lift_top := Z.liftEqCastSucc
            hLiftBound S := ?_, logLePow S := ?_, liftBd := ha.liftBd bound, liftLePow := ha.liftLePow bound, move := ha.move }⟩
  ·
    let incl : sm39 p j s → sm39 p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.depLeLift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ rank S := ENNReal.toReal_nonneg
    refine (Z.liftLeDep (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 castNonnegDivNonneg) nonneg

end APF.PPM.WittGeo
end
end

/- P.M29448 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {dep}
def toLexA (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type := {a : WCP.ProjH dep // WCP.finsuppWt p 1 a < N}
theorem depAux_94 (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (toLexA p dep N) :=
  (show Set.Finite {a : WCP.ProjH dep | WCP.finsuppWt p 1 a < N} from (WCP.finsuppBd2 (w := fun β : WCP.inrE dep => (1 : ι → ℝ) β.1.1 / (p : ℝ) ^ β.1.2)
    (fun _ => div_pos one_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)) N).subset
    fun {a} (ha : WCP.finsuppWt p 1 a < N) => ha.le).to_subtype
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (toLexA p dep N) := @Fintype.ofFinite _ (depAux_94 p N)

structure WittDualLift (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (midCl p) A] (T : WCP.ProjH (WCP.elimInrDep dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, WCP.psIdl (midCl p) dep →ₗ[midCl p] WCP.DualCarrier p dep (midCl p) N
  e : (ι → ℤ) → WCP.psIdl (midCl p) dep
  ϱ : WCP.psIdl (midCl p) dep →ₐ[midCl p] A
  μ : WCP.psIdl (midCl p) dep →ₐ[midCl p] A
  dist : WCP.DepSurjDep p dep (midCl p) π e
  lift : WCP.Lift p (midCl p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (toLexA p dep N) (midCl p) (WCP.DualCarrier p dep (midCl p) N)
  xEqY_25 : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure SrCan (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : FMS.{0} (midCl p)
  κ : ℝ
  X : MatZeroLocus p Ω (fIff dep) κ
  P : BindD
  ok : P.SrLam (fIff dep) κ
  ddA : ℕ
  m : distLeAdd X P ddA
  cut : P.R + P.Δ + 3 ≤ p
  h : WittDualLift p (dep := dep) m.a.T ddA P.N
private abbrev fieldProjectionType29448 {T : Sort*} (_ : T) := T
instance fieldProjection29448Aux1Part0 : fieldProjectionType29448 @SrCan.hp := @SrCan.hp

namespace SrCan
variable (S : SrCan dep)
def elimInrDep_6 : ℝ := ∏ β : WCP.inrE dep, (S.p : ℝ) ^ β.1.2
def submodAux_35 : ℕ := ⌈S.P.N⌉₊
def intBd (t : WCP.inrE dep → ℕ) : Set (WCP.inrE dep → ℕ) := {d | ∀ β, d β / S.p ^ S.ddA = t β}
def oneLeVal (t : WCP.inrE dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.midFldGt (S.intBd t)
def MatAlg (s : WCP.inrE dep → ℕ) (f : S.m.N.toSMS.saEnd) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.ddA • s) * f
def mulEq (β : WCP.inrE dep) : S.m.N.toSMS.saEnd := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def cardEqLinMap : S.m.N.Sub Unit := Sub.sub18 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submodAux_35))) ⊥
structure GeneralPositionA (t : WCP.inrE dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.elimInrDep_6 * rank (S.oneLeVal t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.elimInrDep_6 * rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ C * S.P.ε * S.P.r
def matDep2 : Matrix Unit (toLexA S.p dep S.P.N) S.m.N.toSMS.saEnd := fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def existsAlgIndepOnInjective (t : WCP.inrE dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (toLexA S.p dep S.P.N) :=
  (S.oneLeVal t).pow _ ⊓ Sub.sub53 S.matDep2 (S.m.lift Z)
def subDep (t : WCP.inrE dep → ℕ) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) : S.m.N.Sub (toLexA S.p dep S.P.N) :=
  single2 (b.map S.h.bas.equivFun.toLinearMap) (S.oneLeVal t)
def subAux_73 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P
def submodDep_11 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) :=
  WCP.natEqPoly S.p dep (midCl S.p) S.P.N (WCP.smDep4 dep (midCl S.p) (WCP.wittVec2 S.p (midCl S.p) z) (WCP.valLtOne2 T) θ)
def subAux_74 (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit := S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.psIdl S.P
def submodDep_12 (ω : ι → ℝ≥0) (γ : ℝ) : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) :=
  WCP.natEqPoly S.p dep (midCl S.p) S.P.N (WCP.smDep6 S.p dep (midCl S.p) (fun l => ω l) γ)
end SrCan

def DepCond_6 (dep : ι → ℕ) (Q : SrCan dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : SrCan dep, S.P.ε ≤ ε₀ → Q S C

end APF.PPM.WittGeo
end
end

/- P.M42264 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open MvPolynomial

theorem existsMvPoly_2 {K A σ : Type} [CommRing K] [Ring A] [Algebra K A] (ν : σ → A) (h : ∀ a b, Commute (ν a) (ν b)) :
    ∃ μ : MvPolynomial σ K →ₐ[K] A, ∀ a, μ (X a) = ν a := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range ν)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact h a b
  let A' : Type := Algebra.adjoin K (Set.range ν)
  let _ : CommRing A' := { (inferInstance : Ring A') with mul_comm := hcomm.is_comm.comm }
  let f : A' →ₐ[K] A := (Algebra.adjoin K (Set.range ν)).val
  refine ⟨f.comp (aeval fun a => (⟨ν a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A')), fun a => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

/-- 选取 b 使 b a = π (monomial a.1 1)。 -/
theorem smEqMap {K V σ : Type} [Field K] [AddCommGroup V] [Module K V] (π : MvPolynomial σ K →ₗ[K] V)
    (s : Set (σ →₀ ℕ)) (surj : Function.Surjective π) (ker : LinearMap.ker π = restrictSupport K sᶜ) :
    ∃ b : Module.Basis s K V, ∀ a, b a = π (monomial a.1 1) := by
  have span : Submodule.span K (Set.range fun a : s => (monomial a.1 1 : MvPolynomial σ K)) = restrictSupport K s := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
  have li : LinearIndependent K fun a : s => (monomial a.1 1 : MvPolynomial σ K) :=
    (basisMonomials σ K).linearIndependent.comp (fun a : s => a.1) Subtype.val_injective
  have finSuccEquivGtScalarColumnImage : Disjoint (restrictSupport K s) (restrictSupport K sᶜ) := by
    refine Submodule.disjoint_def.2 fun x hx hx' => support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    exact hx' ha (hx ha)
  have cod : restrictSupport K s ⊔ restrictSupport K sᶜ = ⊤ := by
    rw [restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, Set.union_compl_self, restrictSupport_univ]
  refine ⟨Module.Basis.mk (li.map (f := π) (by rwa [span, ker])) ?_, fun a => Module.Basis.mk_apply _ _ a⟩
  rw [Set.range_comp, ← Submodule.map_span, span, ← LinearMap.range_eq_top.2 surj, ← Submodule.map_top, ← cod,
    Submodule.map_sup, ← ker]
  exact sup_le le_rfl (fun _ ⟨x, hx, e⟩ => by rw [← e, LinearMap.mem_ker.1 hx]; exact Submodule.zero_mem _)

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : WCP.ProjH dep →₀ E}

omit [DecidableEq ι] [Infinite K] in
theorem monomialEqUniv (μ : WCP.psIdl K dep →ₐ[K] E) (a : WCP.ProjH dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList,
    map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun β _ => map_pow μ _ _)

end APF.PPM.WittGeo.RestrictRight
end
end

/- P.M17319 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}

namespace MatZeroLocus
variable (X : MatZeroLocus p Ω j κ)
private theorem expLeRange {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cellBd hE hF h.eventuallySubset

omit [Fintype B] [DecidableEq B] in
private theorem msGt24 (β : B) : Measurable fun ω : srA B => (ω β).1 := (measurable_pi_apply β).fst
private theorem cellBd2 (P : BindD) {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.srCl ⊆ F) : X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, M, smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM,
    ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.expLeRange (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def rHBd (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : Set (srA B) := {ω | ∃ h ∈ H, ∀ β, mvPEqZero (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem msSet20 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (rHBd p P D H) := by
  have m : Measurable (mvPEqZero (p := p) P D : srA B → B → ℤ) :=
    Measurable.of_eval fun β => ((msGt24 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def box (P : BindD) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
/-- 用线性估计证明 ω ∈ rHBd p P D (box B p P D)。 -/
private theorem boxMem4 (P : BindD) (D : ℕ) {ω : srA B} (hω : ω ∈ P.srCl) : ω ∈ rHBd p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, mvPEqZero]
    omega
  · have := normLeEval β
    simp only [mvPEqZero]
    omega

end MatZeroLocus

namespace SACell
variable {X : MatZeroLocus p Ω j κ} {D c : ℕ} (u : SACell X D c) (P : BindD)
end SACell

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem castSubCastNatCast (P : BindD) (D : ℕ) {ω : srA B} {β : B} {h : ℕ} (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem powBoundAux_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (comapA p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
/-- 清除分母后证明 |P.y ω β - comapA p j D d β| ≤ 2。 -/
private theorem oneLeCastOut (P : BindD) {D s : ℕ} (hs : s ≤ p ^ D) {ω : srA B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - comapA p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundAux_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : comapA p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : comapA p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace LiftSubLiftInfCellData
variable {M : FMS.{0} (midCl p)} {c s : ℕ} {w : SubRead M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end LiftSubLiftInfCellData

private theorem MatZeroLocus.oneBound_117 (X : MatZeroLocus p Ω j κ) (P : BindD) (S : Ω.Sub Unit) : rank (X.algIndepEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith

private theorem sumEq_180 (T : Finset B) (ω : srA B) : degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [degNeEval, eval3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : MatZeroLocus p Ω j κ} {P : BindD} {D c s : ℕ} {η : ℝ} {w : SubRead (X.FlipH P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}) := by
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs measurable_const

include hw
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (srA B)} (hF : MeasurableSet F)
    (h : MatZeroLocus.rHBd p P D H ∩ P.srCl ⊆ F) : w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (X.cellBd2 P (MatZeroLocus.msSet20 P D H) hF h)

private theorem liftBound_2 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.midFldGt {d} ≤ g.lift (X.algIndepEqZero P (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))) := by
  refine (g.liftBd d).trans (g.mono (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩

private theorem liftLeComap (hs : s ≤ p ^ D) (E : Set (srA B)) (hE : MeasurableSet E) : g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
    g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} := by
  have cover : X.algIndepEqZero P (X.C.cell E) ≤ w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.cellBd2 P hE (MatZeroLocus.msSet20 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := MatZeroLocus.boxMem4 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.liftLePow _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : comapA p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := liftBound_2 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, g.liftEqSucc, le_bot_iff, SASupp.midFldGt, SASupp.inlEqSingleEq,
    ComplUnion.subIff8] at this
  exact hd this

/-- 逐步推得g.a.G.midFldGt的比较关系。 -/
private theorem move (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (WCP.wittVec2 p (midCl p) z)) ≤ g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumEq_180] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hL : MeasurableSet {ω : srA B | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω} :=
    measurableSet_le measurable_const (ms4 _ _)
  have cover : w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.sr28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - comapA p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundAux_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ comapA p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumEq_180]
    linarith
  refine (g.move _ d).trans (g.mono ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono ((ComplUnion.monotoneLLe _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

/-- 逐步推得 (distLeAdd X P D) 的非空性。 -/
theorem atTopAux_4 (X : MatZeroLocus p Ω j κ) {P : BindD} (hP : P.SrLam j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (SACell X D c) → Nonempty (distLeAdd X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.facBd])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algIndepEqZero P S)
    mono := g.mono.comp (sub31 (X.diffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
    hLiftEq S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
    lift_top := by rw [MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    hLiftBound S := (SumPoly.rkBdE _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [X.oneBound_117 P S]
    top := top g hw (boundedDegree_140.trans pow)
    liftBound_2 := liftBound_2 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeComap g hw (boundedDegree_140.trans pow)
    move := move g hw u (hComputableGt.trans pow) hU }⟩

end APF.PPM.WittGeo
end
end

/- P.M24403 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily

def cVImpl (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def coeffEqF (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def isAdicIdeal2 (b : ℕ) : ℝ := cVImpl b * b
def maxAux_40 (b : ℕ) : ℝ := cVImpl b * (8 * b)
def maxAux_26 (b : ℕ) : ℝ := 8 * b * cVImpl b
def maxAux_35 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_26 b + |C₀| * (2 + maxAux_26 b)
def maxAux_30 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (isAdicIdeal2 b + (1 + isAdicIdeal2 b) * |C₀| + 10 * b)
def maxAux_45 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (maxAux_40 b + 2 * |C₀| + 10 * b) + 2
def maxAux_28 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_30 b C₀ + maxAux_45 b C₀ + 2
def maxAux_22 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_26 b + maxAux_35 b C₀ + 4 * |C₀|
def maxAux_37 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_30 b C₀ + maxAux_35 b C₀
def maxAux_15 (b : ℕ) : ℝ :=
  6 * max (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))

def minMax_2 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)))

def maxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def maxSqrtExp (b n : ℕ) (ε : ℝ) : ℝ := ε / maxSqrt b n ε
def expMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(maxSqrt b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * maxSqrtExp b n ε) ^ b
def maxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * maxSqrtExp b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (expMaxSqrt b n ε * (ε * maxSqrtExp b n ε) ^ b))))
def maxMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ := expMaxSqrt b n ε * (maxSqrtExp b n ε / b) ^ b
def maxMaxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * maxSqrtExp b n ε)))
def maxMaxSqrt_3 (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|maxSqrt_2 b n ε + ε * (ε / maxSqrt b n ε)| + 2)

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

end Arithmetic.E.ConstantFamily
end
end

/- P.M64897 -/
section
noncomputable section
namespace APF.PPM.WCP.VarPderivCTheory
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev saMvP (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem mvPolyMembership_33 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ saMvP K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (saMvP K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvPolyMembership_33 h⟩

variable (K) in
def ε (y : σ) : Polynomial (saMvP K y) →ₐ[saMvP K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem polynomialEq_63 : θ K y (X y) = Polynomial.X := by simp [θ]

theorem polynomialEq_86 {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, mvPolyMembership_33 h⟩ := by simp [θ, h]

theorem polynomialEq_34 (a : saMvP K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact polynomialEq_86 hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

omit [DecidableEq σ] in
theorem polynomialEq_31 : ε K y Polynomial.X = X y := Polynomial.aeval_X _

omit [DecidableEq σ] in
theorem polynomialEqA (a : saMvP K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

theorem qEq_3 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (polynomialEq_34 (algebraMap K (saMvP K y) c))).trans (polynomialEqA _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, polynomialEq_63, polynomialEq_31]
    · rw [polynomialEq_86 h, polynomialEqA]

theorem fEq_8 (f : Polynomial (saMvP K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, polynomialEqA, polynomialEq_31, polynomialEq_34, polynomialEq_63]

theorem pderivEqPoly_4 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (saMvP K y) c) := polynomialEq_34 (algebraMap K (saMvP K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, polynomialEq_63, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [polynomialEq_86 h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

theorem monomialMembership_2 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ saMvP K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (mvPolyMembership_33 ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem monomialEqPoly_2 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomialMembership_2 a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, polynomialEq_63, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact polynomialEq_34 ⟨_, monomialMembership_2 a c⟩
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem finsuppEqMul (v : inrE dep) (k : ℕ) : idlEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomialDep3 {a : ProjH dep} {γ : ℝ} (h : idlEqP p ω a = γ) (c : K) : monomial a c ∈ smDep2 p dep K ω γ := by
  classical
  refine depIffSupp2.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [DecidableEq ι] in
theorem prodMemSubmodDep_5 {κ : Type} (s : Finset κ) {f : κ → psIdl K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ smDep2 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ smDep2 p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomialDep3 (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem detMemSubmodDep {n : ℕ} {M : Matrix (Fin n) (Fin n) (psIdl K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ smDep2 p dep K ω (r i - c k)) : M.det ∈ smDep2 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prodMemSubmodDep_5 _ fun i _ => h (s i) i) _

theorem coeffMemSubmodDep_3 {y : inrE dep} {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : psIdl K dep) ∈ smDep2 p dep K ω (γ - k * (ω y.1.1 * natBd p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [monomialEqPoly_2, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hk
  · refine monomialDep3 ?_ _
    rw [← depIffSupp2.1 h a ha, ← hk, ← finsuppEqMul, eq_sub_iff_add_eq, ← mLeAdd, Finsupp.erase_add_single]
  · exact zero_mem _
end degree

end APF.PPM.WCP.VarPderivCTheory
end
end

/- P.M53441 -/
section
noncomputable section
namespace APF.PPM.WCP.VarPderivCTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : inrE dep}

theorem finsupp35 (x : inrE dep) (Q R : psIdl K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [finsuppEqInr x (Q * R), finsuppEqInr x Q, finsuppEqInr x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem finsuppMembership_2 (hy : y.1.2 + 1 = dep y.1.1) (x u : inrE dep) :
    D p K (Finsupp.single x 1) (X u) ∈ saMvP K y := by
  refine supported_mono ?_ (finsupp18 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem finsuppMembership_4 (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) {a : psIdl K dep} (ha : a ∈ saMvP K y) :
    D p K (Finsupp.single x 1) a ∈ saMvP K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact finsuppMembership_2 hy x u
  | algebraMap c =>
    rw [finsuppEqInr]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [finsupp35]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem finsuppEqPderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : psIdl K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [finsuppEqInr, Finset.sum_eq_single y, (finsupp18 y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(finsupp18 y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (psIdl K dep)) : Polynomial (saMvP K y) →+ Polynomial (saMvP K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conjEq_3 (E : Module.End K (psIdl K dep)) (f : Polynomial (saMvP K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conjEqPow (E : Module.End K (psIdl K dep)) (i : ℕ) (Q : psIdl K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conjEq_3, qEq_3, pow_succ', mul_apply_eq_comp]

theorem conjFinsupp (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) : ConstSaturation (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conjEq_3, conjEq_3, conjEq_3, map_mul, finsupp35, map_add, map_mul, map_mul, fEq_8, fEq_8]
  const a := ⟨⟨_, finsuppMembership_4 hy x a.2⟩, by rw [conjEq_3, polynomialEqA]; exact polynomialEq_34 ⟨_, finsuppMembership_4 hy x a.2⟩⟩
  var := ⟨⟨_, finsuppMembership_2 hy x y⟩, by rw [conjEq_3, polynomialEq_31]; exact polynomialEq_34 ⟨_, finsuppMembership_2 hy x y⟩⟩

theorem powMemSubmodDep_4 {ω : ι → ℝ} {γ : ℝ} {Q : psIdl K dep} (h : Q ∈ smDep2 p dep K ω γ) (I : ProjH dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ smDep2 p dep K ω (γ - i * idlEqP p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem oneEq_80 (hy : y.1.2 + 1 = dep y.1.1) : natBd p y = 1 := by
  rw [natBd, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem mulEq_569 {ω : ι → ℝ} {I J : ProjH dep} {k : ℕ} (h : domDeg p J = k • domDeg p I) :
    idlEqP p ω J = k * idlEqP p ω I := by
  rw [depE, depE, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem powMemIdeal_4 (I : ProjH dep) (i : ℕ) {c : ℝ} (h : i * idlEqP p 1 I ≤ c) (Q : psIdl K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : ProjH dep, idlEqP p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := powMemSubmod_3 (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hJA, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (mulEq_569 hJA).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hEImpl => exact add_mem hE hEImpl
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem sEq_4 [CharP K p] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : inrE dep, natBd p x * p = 1 ∧ ∀ Q : psIdl K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [finsupp21 l j 1 hj]
    exact finsuppEqPderiv hy Q

end APF.PPM.WCP.VarPderivCTheory
end
end

/- P.M08000 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def wittVector_28 {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def depAux_26 (y : Pt p ι K) : psIdl K dep :=
  ∏ β : inrE dep, rangeCoeff3 c (dep β.1.1)
    (WittVector.map (C : K →+* psIdl K dep) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def rangeWittVector_2 (D : ℕ) (n : inrE dep → ℕ → A) (β : inrE dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-wittVector_28 p i ξ)) (n β i)

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M83421 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open FMS SMS

variable {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} (G : SASupp M ι)

section shift
variable {f : M.toSMS.saEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

end shift

def sm89 (e' e : M.toSMS.saEnd) : Submodule K M.toSMS.saEnd :=
  { carrier := {f | e' * f * e = 0}
  , add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
    zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
    smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero] }

theorem submodIffMul_2 {e' e f : M.toSMS.saEnd} : f ∈ sm89 e' e ↔ e' * f * e = 0 := .rfl

end APF.PPM.WittGeo.RestrictRight
end
end

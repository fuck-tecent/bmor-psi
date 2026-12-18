import Conjectures.Goldbach.AlreadRationalInjection.Foundation.BaseChange
import Conjectures.Goldbach.AlreadRationalInjection.Foundation.WittExponentials

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：复用有理数根基界及数域判别式估计的移植成果，重排依赖，适配 4.36.0，补充中文说明。
每节编号对应 Arithmetic/project-13/src 中同名原文件，供第三项目的有理数单射证明使用。
-/

/-! 维特坐标上的计数与测度。 -/

/- P.M98568 -/
section
end

/- P.M02194 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
export APF.ResGeo (MSS prodMes Loc eventProb LocU Indep moveVar)
/-- 为类型推断提供 MulAction 实例。 -/
instance : MulAction ProjVarsAux smVarieties where
  smul g Z i := moveVar (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
/-- 以 fun i => (u i : ℤ) 定义此量。 -/
abbrev coeffEqSupp (u : ℕ → ℕ) : unifOnA := fun i => (u i : ℤ)
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 以 limUnder (R.U : Filter ℕ) f 定义此量。 -/
noncomputable def mvPIffHyperfilter (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
/-- 引入条件 δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i。 -/
def FilterRealCond (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
/-- 记录与R.FilterRealCond有关的约束。 -/
def RealCond_2 (Z Z' : smVarieties) : Prop := R.FilterRealCond fun i => prodMes.real {ω | Z i ω ≠ Z' i ω}
/-- 记录与R.FilterRealCond有关的约束。 -/
def SameLaw {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω) (prodMes.map fun ω α => Z' α i ω)
/-- 给出 logLeRk2 的逐点定义。 -/
noncomputable def logLeRk2 (z : ℕ → ℝ) : ℝ := R.mvPIffHyperfilter fun i => z i / R.J i
/-- 用存在条件刻画与积有关的性质。 -/
def FilterLogCond (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logA17 i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
/-- 要求 (∀ α i, Loc (Z α i)) 等条件。 -/
def LocMeasureCond_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.FilterLogCond (z α)) ∧
    R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω) (Measure.pi fun α => mes4 (z α i))
/-- 记录与R.LocMeasureCond_2有关的约束。 -/
def MesUnif (Z : smVarieties) (z : ℕ → ℝ) : Prop := R.LocMeasureCond_2 (fun _ : Unit => Z) fun _ => z
/-- 记录与R.FilterRealCond有关的约束。 -/
def MeasureUniformOnCond_3 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (Q : σ → ℕ → ℕ) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
/-- 要求存在 C 使 (|u i| : ℝ) ≤ Real.exp (C * R.J i)。 -/
def FilterExp2 (u : unifOnA) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
/-- 记录与R.FilterRealCond有关的约束。 -/
def BelowA (Y : smVarieties) (N : ℕ → ℝ) : Prop := R.FilterRealCond fun i => prodMes.real {ω | N i < |(Y i ω : ℝ)|}
/-- 用素数定义 subA。 -/
noncomputable def subA (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
/-- 用基数定义 ncardCard。 -/
noncomputable def ncardCard (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.subA i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.subA i).card
/-- 化简后得到关于极限的断言。 -/
theorem tendstoNcardCard_2 : Tendsto (R.ncardCard Set.univ) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.congr fun i => by simp [ncardCard]
/-- 证明 (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0) 的沿滤子的收敛性。 -/
theorem tendstoNcardCard_3 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact Set.ncard_le_ncard (fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩)
    ((R.subA i).finite_toSet.subset fun P hP => hP.1)
/-- 利用外延性证明关于极限的断言。 -/
theorem tendstoNcardCard {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.ncardCard (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) (by simpa using h.add h')
  have hsplit : ({P | P ∈ R.subA i ∧ (i, P) ∉ A ∩ B} : Set ℕ) =
      {P | P ∈ R.subA i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.subA i ∧ (i, P) ∉ B} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    tauto
  unfold ncardCard
  rw [← add_div, hsplit]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le _ _
/-- 用极限定义 algMapGt。 -/
def algMapGt : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendstoNcardCard_2
  sets_of_superset := R.tendstoNcardCard_3
  inter_sets := R.tendstoNcardCard
/-- 给出 filterPrimes 的逐点定义。 -/
def filterPrimes : Filter (ℕ × Nat.Primes) := R.algMapGt.comap fun p => (p.1, p.2.1)
/-- 记录与乘方有关的约束。 -/
def MeasureUniformOnCond_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) : Prop :=
  (fun p : ℕ × ℕ => fderivEqAdd (prodMes.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.algMapGt]
    fun p => 1 / R.J p.1
/-- 记录与R.FilterRealCond有关的约束。 -/
def ProdRealCond {τ : Type} [Fintype τ] (Z : smVarieties) (V : τ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, fun β => V β i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω β => V β i ω))
/-- 记录与R.FilterRealCond有关的约束。 -/
def RealZMODCond (Q : ℕ → ℕ) (Z Z' : smVarieties) : Prop := R.FilterRealCond fun i => prodMes.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
/-- 要求满足 R.MeasureUniformOnCond_3 Z Q。 -/
def subfieldAux_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.FilterExp2 (coeffEqSupp (Q α))) →
    (∀ α, Q α = 1 ∨ R.logLeRk2 (fun i => Real.log (Q α i)) < t α) → R.MeasureUniformOnCond_3 Z Q
/-- 用存在条件刻画与模整数环有关的性质。 -/
def FilterPrimesPrimes {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties)
    (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => eventProb fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.filterPrimes]
      fun p => 1 / R.J p.1
/-- 用存在条件刻画与积有关的性质。 -/
def ProjectiveVarietiesPairwiseCond {ι : Type} (H : ι → Set ProjVarsAux) : Prop :=
  ∃ (g : ProjVarsAux) (I : ι → ℕ → Finset MAI), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : sgEquiv).1 ω m = ω m}
end UFTopUnif
end APF.Ultralimits
end

/- P.M28661 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 用归纳法证明 succBoxMem u N = RMA.succBoxMem u N。 -/
private theorem succAddEq3 (u : ℕ → X) (N : ℕ) : succBoxMem u N = RMA.succBoxMem u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [succBoxMem, RMA.succBoxMem, ih]
/-- 改写后证明 spanList u (n + 1) = distUnder u n。 -/
private theorem add487 (u : ℕ → X) (n : ℕ) : spanList u (n + 1) = distUnder u n := by
  rw [spanList, succAddEq3, add52, Nat.cast_succ]
/-- 改写后证明 dist (spanList u N) (spanList u' N) ≤ δ。 -/
theorem distBound_113 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (spanList u N) (spanList u' N) ≤ δ := by
  cases N with
  | zero => simpa [spanList, succBoxMem] using h0
  | succ n =>
    rw [add487, add487]
    exact distLeR3 n fun i hi => h i (Nat.lt_succ_of_le hi)
end Cone
section G
variable {X : Type} [MulAction MixRen X] {Γ Δ Θ : Type}
variable [MetricSpace X] [RMA X] [CAT0 X]
variable [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
/-- 证明 RenamingDisjoint I (stabProj Z u)。 -/
theorem projEqRenamingZEq {I : Finset MAI} {Z : MSS → Γ} (hZImpl : DependsOn Z (I : Set MAI)) (u : X) :
    RenamingDisjoint I (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1.renamingZ hZImpl
end G
end APF.ResGeo
end
end

/- P.M68071 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ : Type}
/-- 改写后证明 dist (entF W Z) (entF W Z') ^ 2 = H Z - H Z'。 -/
theorem distEqSub_2 {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : DetBy Z' Z) :
    dist (entF W Z) (entF W Z') ^ 2 = H Z - H Z' := by
  rw [intIoi, radiusentropy h, radiusentropy (h.rootConjecture h'), coneDetermined h h']
  ring
end APF.ResGeo
end
end

/- P.M40893 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ : Type}
/-- 改写后证明 (W.act.hom g).app Unit U = U。 -/
theorem actEqU {g : MixRen} {I J : Finset MAI} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ stepSubspsOn PathP.FSF W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.act_step_eq_step_move g x a hx, on.moveEqX hg hd]
/-- 逐点验证 RenamingDisjoint I y。 -/
theorem moveEq_3 {I : Finset MAI} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.genCl (stepSubspsOn PathP.FSF W.F I) Unit) : RenamingDisjoint I y := fun g _ hg hd =>
  L2F.ext (funext fun t =>
    FMS.appEqS_3 (W.rank_act g Unit) (fun _ hU => actEqU hg hd.symm hU) (h t))
variable [W.IsDense]
end APF.ResGeo
end
end

/- P.M27881 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 将 box、matA 等组织成一组数据。 -/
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
/-- 以 dist x 0 定义此量。 -/
noncomputable abbrev idealEqLog {X : Type*} [MetricCone X] (x : X) : ℝ := dist x 0
section PtsBijOnCond
variable {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y]
/-- 证明 RMA.cPair x y = RMA.cPair y x。 -/
theorem matrixEq_484 (x y : Y) : RMA.cPair x y = RMA.cPair y x := RMA.matE x y
/-- 求出 dist x y ^ 2 的等价表达式。 -/
theorem distEqMatrix (x y : Y) : dist x y ^ 2 = RMA.cPair x x + RMA.cPair y y - 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.intIoi]
/-- 证明 RMA.cPair (t • x) y = t * RMA.cPair x y。 -/
theorem matrixEq_543 (t : ℝ≥0) (x y : Y) : RMA.cPair (t • x) y = t * RMA.cPair x y := RMA.mat4 t x y
/-- 证明 RMA.box x y = RMA.box y x。 -/
theorem boxEq_11 (x y : Y) : RMA.box x y = RMA.box y x := RMA.boxMidEqL x y
/-- 证明 RMA.box x 0 = x。 -/
theorem boxEqX (x : Y) : RMA.box x 0 = x := RMA.boxEqTop x
/-- 求出 t • RMA.box x y 的等价表达式。 -/
theorem boxEq_7 (t : ℝ≥0) (x y : Y) : t • RMA.box x y = RMA.box (t • x) (t • y) :=
  RMA.boxE t x y
/-- 证明 RMA.box (s • x) (t • x) = (s + t) • x。 -/
theorem boxEqAdd (s t : ℝ≥0) (x : Y) : RMA.box (s • x) (t • x) = (s + t) • x :=
  RMA.add5 s t x
/-- 求出 RMA.cPair (RMA.box x y) (RMA.box x y) 的等价表达式。 -/
theorem matrixEq_774 (x y : Y) : RMA.cPair (RMA.box x y) (RMA.box x y) =
    RMA.cPair x x + RMA.cPair y y + 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.matEqPow, RMA.powEqMat]
/-- 给出 dist (RMA.box x y) (RMA.box x y') 的上界。 -/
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
/-- 改写后证明 matA 0 x = 0。 -/
@[simp] theorem matrixEqZero_100 (x : X) : matA 0 x = 0 := by
  rw [← zero_smul' x, mat9, NNReal.coe_zero, zero_mul]
/-- 改写后证明 matA x 0 = 0。 -/
@[simp] theorem matrixEqZero_37 (x : X) : matA x 0 = 0 := by rw [matE, matrixEqZero_100]
/-- 改写后证明 idealEqLog x ^ 2 = matA x x。 -/
theorem powEqRk (x : X) : idealEqLog x ^ 2 = matA x x := by
  rw [distEqSm, matrixEqZero_37, matrixEqZero_37, mul_zero, add_zero, sub_zero]
/-- 改写后证明 t • (0 : X) = 0。 -/
@[simp] theorem valueEqZero_655 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
/-- 改写后证明 matA x (t • y) = t * matA x y。 -/
theorem matrixEq_90 (t : ℝ≥0) (x y : X) : matA x (t • y) = t * matA x y := by rw [matE, mat9, matE]
/-- 求出 matA x y 的等价表达式。 -/
theorem lowE (x y : X) : matA x y = (idealEqLog x ^ 2 + idealEqLog y ^ 2 - dist x y ^ 2) / 2 := by
  rw [powEqRk, powEqRk, distEqSm]
  ring
/-- 用线性估计证明 |matA x y| ≤ idealEqLog x * idealEqLog y。 -/
theorem matLeMul (x y : X) : |matA x y| ≤ idealEqLog x * idealEqLog y := by
  have h₁ : dist x y ≤ idealEqLog x + idealEqLog y := dist_triangle_right x y 0
  have h₂ : |idealEqLog x - idealEqLog y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [lowE, abs_le]
  constructor <;> linarith
/-- 改写后证明 dist (t • x) (t • y) = t * dist x y。 -/
theorem distE (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, distEqSm, distEqSm]
  simp only [mat9, matrixEq_90]
  ring
/-- 改写后证明 idealEqLog (t • x) = t * idealEqLog x。 -/
theorem val3 (t : ℝ≥0) (x : X) : idealEqLog (t • x) = t * idealEqLog x := by
  rw [idealEqLog, idealEqLog, ← distE, valueEqZero_655]
/-- 求出 dist (s • x) (t • x) 的等价表达式。 -/
theorem distEq_41 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * idealEqLog x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, distEqSm, powEqRk]
  simp only [mat9, matrixEq_90]
  ring
/-- 给出 matA x y - matA x y' 的上界。 -/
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
/-- 以 dist x x' + dist y y' 为上界。 -/
theorem distBound_201 (x x' y y' : X) : dist (APF.Ultralimits.MetricCone.box x y) (APF.Ultralimits.MetricCone.box x' y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (APF.Ultralimits.MetricCone.box x' y) _).trans (add_le_add ?_ (hDistBound_8 x' y y'))
  rw [boxMidEqL x y, boxMidEqL x' y]
  exact hDistBound_8 y x x'
/-- 给出 dist x (APF.Ultralimits.MetricCone.box x y) 的上界。 -/
theorem distBound_71 (x y : X) : dist x (APF.Ultralimits.MetricCone.box x y) ≤ idealEqLog y := by
  simpa only [boxEqTop, dist_comm (0 : X) y] using hDistBound_8 x 0 y
/-- 用线性估计证明距离的比较关系。 -/
theorem distBd5 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (APF.Ultralimits.MetricCone.box x y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := hMatrixBound_8 z x y
  simp only [distEqSm, mat9, matrixEq_90, hMatrixEq]
  push_cast
  linarith
/-- 化简后得到 Continuous fun p : X × X => matA p.1 p.2。 -/
theorem contGtMat : Continuous fun p : X × X => matA p.1 p.2 := by
  simp only [lowE]
  fun_prop
/-- 化简后得到Continuous的等式。 -/
theorem contGt : Continuous fun p : X × X => (APF.Ultralimits.MetricCone.box p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => distBound_201 q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
/-- 化简后得到 Continuous fun p : ℝ≥0 × X => p.1 • p.2。 -/
theorem continuousGe_3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [distE, distEq_41]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * idealEqLog p.2).tendsto' p 0 (by simp)
end MetricCone
/-- 将 comb、add7 等组织成一组数据。 -/
structure CombAddEqMatrixCombData (X : Type*) [MetricCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  add7 : ∀ a b, comb (a + b) = (APF.Ultralimits.MetricCone.box (comb a) (comb b))
  spanEq : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  matE95 : ∀ a b, matA (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j
namespace CombAddEqMatrixCombData
variable {X : Type*} [MetricCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData X ι Γ)
/-- 改写后证明 c.comb 0 = 0。 -/
theorem combEqZero : c.comb 0 = 0 := by
  rw [← MetricCone.zero_smul' (c.comb 0), ← c.spanEq, smul_zero]
/-- 求出 dist (c.comb a) (c.comb b) ^ 2 的等价表达式。 -/
theorem distEqSum (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [MetricCone.distEqSm, two_mul]
  nth_rw 2 [MetricCone.matE (c.comb a) (c.comb b)]
  simp only [c.matE95, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
/-- 逐点验证 c.comb 的连续性。 -/
theorem continuousComb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.distEqSum, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
/-- 逐步推得左端表达式等于 ∑ k, b k * matA (c.comb (e k)) (c.comb a)。 -/
theorem matrixEq_293 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    matA (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * matA (c.comb (e k)) (c.comb a) := by
  simp only [c.matE95, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
/-- 构造满足和式条件的 c'。 -/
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
/-- 改写后证明 ENNReal.ofReal (a.toReal + b.toReal) = a + b。 -/
private theorem eNNRealEqAdd {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]
/-- 逐步推得 val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s)。 -/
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
/-- 求出 𝔟.sMonMonomial (Frobenius.ackMem K) f s z 的等价表达式。 -/
theorem ackMembershipEq_5 (z : M.F) : 𝔟.sMonMonomial (Frobenius.ackMem K) f s z = 𝔟.intSubr (toZeroMat s) z := by
  simp [SatF.sMonMonomial]
/-- 求出 𝔟.fiber (oneMat (toZeroMat s)) 的等价表达式。 -/
theorem negOneNegNeZeroEq : 𝔟.fiber (oneMat (toZeroMat s)) = 𝔟.fiber (homCoords s) := by
  rcases oneNegEqZeroEq s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SatF.matMatIdEq _ _ (neg_ne_zero.2 one_ne_zero)]
/-- 求出 𝔟.sMonMonomial (Frobenius.ackMem K) f s z 的等价表达式。 -/
theorem ackMembershipEqMatrix {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.sMonMonomial (Frobenius.ackMem K) f s z = cPair (L2F.ofLatEl (𝔟.at (Frobenius.ackMem K) f s)) z := by
  rw [ackMembershipEq_5, SatF.matrixEq_154 (matNeZero4 _) _ h₀ h₁, negOneNegNeZeroEq, SatF.at, Frobenius.ackMembershipEqS]
end Level
namespace Gen4
variable {s : OnePoint K} {z z' : M.F} {c c' : monEnd2 Λ M → ℝ}
/-- 改写后证明 c x = cPair (L2F.ofLatEl (x.1 s)) z。 -/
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
/-- 证明 BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z)。 -/
private theorem genH6 (s : OnePoint K) (z : M.F) : BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z) := (genLeMul s z).choose_spec
/-- 以 rHEqSupp x + rHEqSupp y 为上界。 -/
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y :=
  BiSupIoi.drop x y T
/-- 求出 intSubr s z x 的等价表达式。 -/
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
/-- 求出 hom φ hφ (x ⊓ y) 的等价表达式。 -/
theorem monotoneMapInfLeEq (x y : monEnd2 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine RLat.aEqB3 ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [sMonAppEq]
  exact tendsto_nhds_unique (tendstoGt2 _ _)
    ((tendstoGt2 x y).congr fun s => ((congrArg val (φ.appE _ _)).symm.trans (hφ _)).symm)
/-- 求出 hom φ hφ (x ⊔ y) 的等价表达式。 -/
theorem monotoneLeMapSupEq (x y : monEnd2 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (RLat.aEqB3 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := RLat.val_sup_add_val_inf (hom φ hφ x) (hom φ hφ y)
  rw [← monotoneMapInfLeEq, sMonAppEq, sMonAppEq, sMonAppEq] at this
  rw [sMonAppEq]
  linarith [RLat.val_sup_add_val_inf x y]
/-- 证明 rHEqSupp (hom φ hφ x) ≤ rHEqSupp x。 -/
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
/-- 分情况证明 SmCol (L2F.ofLatEl x)。 -/
theorem finToFinite {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : SmCol (L2F.ofLatEl x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [L2F.stepEqBot2]; split_ifs <;> simp)
  dg a := by
    rw [L2F.stepEqBot2]
    split_ifs <;> simp [sMonEqZero2, bot7, hx]
/-- 求出 TotalTop N z (L2F.ofLatEl x) 的等价表达式。 -/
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
/-- 以 cPair (L2F.ofLatEl x) h 为上界。 -/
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
/-- 证明 𝔟.sub12 g c = 𝔟.fiber (oneMat g)。 -/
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
/-- 改写后证明 F x = x.1 s。 -/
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
/-- 证明OneHz.OneGen的等式。 -/
private theorem sMonEnd14 (j : ℕ) (s : OnePoint K) (c : TSmul M) : OneHz.OneGen j s c (sMonEndSub (Λ := Λ) j s c) :=
  ⟨oneEndEq j s c, genEqSmul j s c⟩
end monEnd2
namespace monEnd
variable (ξ η : monEnd Λ M) (j : ℕ) (s : OnePoint K) (c : TSmul M)
/-- 逐点验证 ξ.sub12 j s c = ξ.rHBd s。 -/
theorem monEnd (hz : c.z = 0) : ξ.sub12 j s c = ξ.rHBd s := L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j s c).aevalIff hz _)
end monEnd
end BinFm
end APF
end
end

/- P.M34333 -/
section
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
/-- 给出 subringAux_55 的逐点定义。 -/
def subringAux_55 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | (fun β => (ω β).2) ∈ G}
/-- 以 P.sr49 ∩ {ω | P.y ω ∈ G} 定义此量。 -/
def subringAux_124 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | P.y ω ∈ G}
/-- 将 ε_pos、cardDepLe 等组织成一组数据。 -/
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
/-- 用和式定义 CoeffEvalH。 -/
def CoeffEvalH (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
/-- 以 CoeffEvalH 0 0 N 定义此量。 -/
def coeffCond (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := CoeffEvalH 0 0 N
end CoeffH
section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]
variable {p} {j : B → ℕ}
namespace MatZeroLocus
variable {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ)
/-- 以 RLat.rel (X.M P) (X.psIdl P) 定义此量。 -/
def analyticAtA (P : BindD) : ℝ := RLat.rel (X.M P) (X.psIdl P)
end MatZeroLocus
/-- 将 N、a 等组织成一组数据。 -/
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
/-- 将 N、a 等组织成一组数据。 -/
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
/-- 改写后证明 (CoeffEvalH τ c N) 的集合的可测性。 -/
theorem measurableSetAux_3 (τ : B → ℝ) (c N : ℝ) : MeasurableSet (CoeffEvalH τ c N) := by
  have h₁ : MeasurableSet {x : B → ℝ | ∀ β, 0 ≤ x β} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le measurable_const (measurable_pi_apply β)
  have h₂ : MeasurableSet {x : B → ℝ | ∑ β, x β < N} := measurableSet_lt (by fun_prop) measurable_const
  have h₃ : MeasurableSet {x : B → ℝ | ∑ β, τ β * x β ≤ c} := measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter h₃)
/-- 逐步推得 0 ≤ x β 等条件。 -/
theorem singleLeSumMemUnivMem (τ : B → ℝ) (c N : ℝ) : ∀ x ∈ CoeffEvalH τ c N, ∀ β, 0 ≤ x β ∧ x β ≤ N := fun _ hx β =>
  ⟨hx.1 β, (Finset.single_le_sum (fun β _ => hx.1 β) (Finset.mem_univ β)).trans hx.2.1.le⟩
/-- 证明 volume (CoeffEvalH τ c N) ≠ ⊤。 -/
theorem volumeNeTop (τ : B → ℝ) (c N : ℝ) : volume (CoeffEvalH τ c N) ≠ ⊤ := by
  have h : CoeffEvalH τ c N ⊆ Set.Icc 0 fun _ => N := fun x hx =>
    ⟨fun β => (singleLeSumMemUnivMem τ c N x hx β).1, fun β => (singleLeSumMemUnivMem τ c N x hx β).2⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono h)
/-- 给出 volume.real (CoeffEvalH τ c N) 的上界。 -/
theorem volumeBound {τ : B → ℝ} {c c' N N' : ℝ} (hc : c ≤ c') (hN : N ≤ N') :
    volume.real (CoeffEvalH τ c N) ≤ volume.real (CoeffEvalH τ c' N') :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1.trans_le hN, hx.2.2.trans hc⟩) (volumeNeTop τ c' N')
/-- 给出 (N / Fintype.card B) ^ Fintype.card B 的上界。 -/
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
/-- 化简后得到 volume.real (coeffCond B N) 为正。 -/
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
/-- 给出 2 * s * (N + s) ^ (Fintype.card B - 1) 的上界。 -/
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
/-- 选取 C 使 0 ≤ C。 -/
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
/-- 证明 {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite。 -/
private theorem ncardLeCard2 {σ : Type} [Fintype σ] (n : ℕ) : {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite := by
  have h : {f : σ → ℕ | ∀ v, f v ≤ n}.Finite := Set.Finite.pi' fun _ => Set.finite_Iic n
  exact h.preimage DFunLike.coe_injective.injOn
/-- 给出 pts 的逐点定义。 -/
def pts (w τ : B → ℝ) (c N : ℝ) : Set (B →₀ ℕ) := {a | (fun β => a β / w β) ∈ CoeffEvalH τ c N}
/-- 逐步推得 (pts w τ c N).Finite。 -/
theorem pts_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (τ : B → ℝ) (c N : ℝ) : (pts w τ c N).Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun β => ⌈N * w β⌉₊
  refine (ncardLeCard2 n).subset fun a ha β => le_trans ?_ (hn β)
  have h : (a β : ℝ) / w β ≤ N := (singleLeSumMemUnivMem τ c N _ ha β).2
  rw [div_le_iff₀ (one_pos.trans_le (hw β))] at h
  exact_mod_cast h.trans (Nat.le_ceil _)
/-- 给出 box 的逐点定义。 -/
private def box (w : B → ℝ) (a : B →₀ ℕ) : Set (B → ℝ) :=
  Set.univ.pi fun β => Set.Ico (a β / w β) ((a β + 1) / w β)
omit [Fintype B] in
/-- 逐步推得和的等价条件。 -/
private theorem piGtIcc {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) {a : B →₀ ℕ} {x : B → ℝ} :
    x ∈ box w a ↔ ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := by
  refine Set.mem_univ_pi.trans (forall_congr' fun β => ?_)
  rw [Set.mem_Ico, div_le_iff₀ (one_pos.trans_le (hw β)), lt_div_iff₀ (one_pos.trans_le (hw β))]
/-- 清除分母后证明 (∏ β, w β) * volume.real (box w a) = 1。 -/
private theorem volumeEqOne_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (a : B →₀ ℕ) : (∏ β, w β) * volume.real (box w a) = 1 := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hle : (fun β => (a β : ℝ) / w β) ≤ fun β => (a β + 1) / w β := fun β =>
    div_le_div_of_nonneg_right (by linarith) (hw₀ β).le
  rw [measureReal_def, box, Real.volume_pi_Ico_toReal hle, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun β _ => ?_
  have := (hw₀ β).ne'
  field_simp
  ring
/-- 改写后证明 volume (box w a) ≠ ⊤。 -/
private theorem volumeNeTop_2 (w : B → ℝ) (a : B →₀ ℕ) : volume (box w a) ≠ ⊤ := by
  rw [box, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
/-- 利用外延性证明左端表达式等于 S.card。 -/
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
/-- 以 (pts w τ c N).ncard 为上界。 -/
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
/-- 改写后证明连乘积的等式。 -/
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
/-- 用和定义 gaussianPDFRealToNNReal。 -/
def gaussianPDFRealToNNReal (i : ℕ) (κ : ℝ) (u : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.1 * gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.2
/-- 用连乘积定义 charpolyE。 -/
def charpolyE (j : B → ℕ) (κ : ℝ) (ω : srA B) : ℝ := ∏ β, gaussianPDFRealToNNReal (j β) κ (ω β)
/-- 逐点验证特征多项式的等式。 -/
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
/-- 求出 gaussianPDFRealToNNReal i κ u 的等价表达式。 -/
theorem expEq_67 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) :
    gaussianPDFRealToNNReal i κ u = (2 * Real.pi * ((i + 1) * κ))⁻¹ * Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ))) := by
  have hvAux := addPos9 i hκ
  have hpos : 0 ≤ 2 * Real.pi * ((i + 1) * κ) := by positivity
  simp only [gaussianPDFRealToNNReal, gaussianPDFReal, Real.coe_toNNReal _ hvAux.le, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hpos, ← Real.exp_add]
  congr 2
  ring
/-- 改写后证明 gaussianPDFRealToNNReal i κ u 为正。 -/
theorem valuePos_56 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) : 0 < gaussianPDFRealToNNReal i κ u := by
  rw [expEq_67 i hκ]
  positivity
/-- 清除分母后证明左端表达式等于 gaussianPDFRealToNNReal i 1 (A, 0) / σ ^ 2。 -/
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
/-- 逐步推得特征多项式的比较关系。 -/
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
/-- 证明 (P.subringAux_55 G) 的集合的可测性。 -/
theorem measurableSetSubring_6 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_55 G) :=
  P.msSetSr4.inter ((by fun_prop : Measurable fun (ω : srA B) β => (ω β).2) h)
/-- 证明 (P.subringAux_124 G) 的集合的可测性。 -/
theorem measurableSetSubring_5 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_124 G) :=
  P.msSetSr4.inter (P.msSr h)
/-- 利用外延性证明有限类型的基数的归属条件。 -/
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
/-- 求出 volume (P.subringAux_55 G) 的等价表达式。 -/
theorem volumeEqENNReal_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_55 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volumeEqENNReal_10 hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
/-- 求出 volume (P.subringAux_124 G) 的等价表达式。 -/
theorem volumeEqENNReal_5 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_124 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.volumeEqENNReal_10 hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)
/-- 改写后证明有限类型的基数的比较关系。 -/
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
/-- 选取 A 使 1 ≤ A。 -/
private theorem oneLeExp_6 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists
/-- 选取 ρ 使 0 < ρ。 -/
private theorem powPos_11 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists
/-- 清除分母后证明特征多项式的等式。 -/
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
/-- 求出 Fintype.card (sm39 p j s) 的等价表达式。 -/
private theorem cardEqNcard (j s : B → ℕ) :
    Fintype.card (sm39 p j s) = {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β})
/-- 化简后得到 Fintype.card (sm39 p j s) 为正。 -/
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
/-- 用a定义 toLexA。 -/
def toLexA (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type := {a : WCP.ProjH dep // WCP.finsuppWt p 1 a < N}
/-- 证明 (toLexA p dep N) 的有限性。 -/
theorem depAux_94 (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (toLexA p dep N) :=
  (show Set.Finite {a : WCP.ProjH dep | WCP.finsuppWt p 1 a < N} from (WCP.finsuppBd2 (w := fun β : WCP.inrE dep => (1 : ι → ℝ) β.1.1 / (p : ℝ) ^ β.1.2)
    (fun _ => div_pos one_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)) N).subset
    fun {a} (ha : WCP.finsuppWt p 1 a < N) => ha.le).to_subtype
/-- 为类型推断提供 Fintype 实例。 -/
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (toLexA p dep N) := @Fintype.ofFinite _ (depAux_94 p N)
/-- 将 π、e 等组织成一组数据。 -/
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
/-- 将 p、Ω 等组织成一组数据。 -/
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
/-- 以 T 定义此量。 -/
private abbrev fieldProjectionType29448 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType29448 实例。 -/
instance fieldProjection29448Aux1Part0 : fieldProjectionType29448 @SrCan.hp := @SrCan.hp
namespace SrCan
variable (S : SrCan dep)
/-- 用连乘积定义 elimInrDep_6。 -/
def elimInrDep_6 : ℝ := ∏ β : WCP.inrE dep, (S.p : ℝ) ^ β.1.2
/-- 以 ⌈S.P.N⌉₊ 定义此量。 -/
def submodAux_35 : ℕ := ⌈S.P.N⌉₊
/-- 以 {d | ∀ β, d β / S.p ^ S.ddA = t β} 定义此量。 -/
def intBd (t : WCP.inrE dep → ℕ) : Set (WCP.inrE dep → ℕ) := {d | ∀ β, d β / S.p ^ S.ddA = t β}
/-- 以 S.m.a.G.midFldGt (S.intBd t) 定义此量。 -/
def oneLeVal (t : WCP.inrE dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.midFldGt (S.intBd t)
/-- 规定 f * S.m.a.G.π d 的等价表达式。 -/
def MatAlg (s : WCP.inrE dep → ℕ) (f : S.m.N.toSMS.saEnd) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.ddA • s) * f
/-- 用多元多项式定义 mulEq。 -/
def mulEq (β : WCP.inrE dep) : S.m.N.toSMS.saEnd := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
/-- 用多元多项式定义 cardEqLinMap。 -/
def cardEqLinMap : S.m.N.Sub Unit := Sub.sub18 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submodAux_35))) ⊥
/-- 将 low、high 等组织成一组数据。 -/
structure GeneralPositionA (t : WCP.inrE dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.elimInrDep_6 * rank (S.oneLeVal t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.elimInrDep_6 * rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ C * S.P.ε * S.P.r
/-- 给出 matDep2 的逐点定义。 -/
def matDep2 : Matrix Unit (toLexA S.p dep S.P.N) S.m.N.toSMS.saEnd := fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
/-- 用下确界定义 existsAlgIndepOnInjective。 -/
def existsAlgIndepOnInjective (t : WCP.inrE dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (toLexA S.p dep S.P.N) :=
  (S.oneLeVal t).pow _ ⊓ Sub.sub53 S.matDep2 (S.m.lift Z)
/-- 用线性映射定义 subDep。 -/
def subDep (t : WCP.inrE dep → ℕ) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) : S.m.N.Sub (toLexA S.p dep S.P.N) :=
  single2 (b.map S.h.bas.equivFun.toLinearMap) (S.oneLeVal t)
/-- 给出 subAux_73 的逐点定义。 -/
def subAux_73 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P
/-- 用WCP.natEqPoly定义 submodDep_11。 -/
def submodDep_11 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) :=
  WCP.natEqPoly S.p dep (midCl S.p) S.P.N (WCP.smDep4 dep (midCl S.p) (WCP.wittVec2 S.p (midCl S.p) z) (WCP.valLtOne2 T) θ)
/-- 给出 subAux_74 的逐点定义。 -/
def subAux_74 (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit := S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.psIdl S.P
/-- 给出 submodDep_12 的逐点定义。 -/
def submodDep_12 (ω : ι → ℝ≥0) (γ : ℝ) : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) :=
  WCP.natEqPoly S.p dep (midCl S.p) S.P.N (WCP.smDep6 S.p dep (midCl S.p) (fun l => ω l) γ)
end SrCan
/-- 用存在条件刻画与Q有关的性质。 -/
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
/-- 改写后证明 ₐ[K] A, ∀ a, μ (X a) = ν a。 -/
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
/-- 求出 μ (monomial a 1) 的等价表达式。 -/
theorem monomialEqUniv (μ : WCP.psIdl K dep →ₐ[K] E) (a : WCP.ProjH dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList,
    map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun β _ => map_pow μ _ _)
end APF.PPM.WittGeo.RestrictRight
end
end

/- P.M68977 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 规定 valSr 的组成与条件。 -/
inductive valSr
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
/-- 用valSr定义 u。 -/
def valSr.u : valSr → ℕ → ℕ | .fin u => u | .inf u => u
/-- 用valSr定义 finInf。 -/
def valSr.finInf : valSr → unifOnA | .fin u => coeffEqSupp u | .inf _ => 1
/-- 用valSr定义 natDeg。 -/
def valSr.natDeg : valSr → smVarieties → smVarieties → smVarieties
  | .fin u, X, Y => X + coeffEqSupp u • Y
  | .inf u, X, Y => coeffEqSupp u • X + Y
/-- 以 R.logLeRk2 fun i => Real.log (𝔭.u i) 定义此量。 -/
noncomputable def valSr.depth (R : UFTopUnif) (𝔭 : valSr) : ℝ := R.logLeRk2 fun i => Real.log (𝔭.u i)
/-- 规定depth所需满足的全称条件。 -/
def valSr.SrLam (R : UFTopUnif) (𝔭 : valSr) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.FilterExp2 (coeffEqSupp 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
/-- 用valSr定义 LinearIndependentCond_2。 -/
def valSr.LinearIndependentCond_2 (R : UFTopUnif) : valSr → valSr → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True
/-- 以 if (j : ℕ) + 1 = n then i else 1 定义此量。 -/
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
/-- 以 if (j : ℕ) + 1 = n then t else 0 定义此量。 -/
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
/-- 将 X、isoWithEq 等组织成一组数据。 -/
structure LimitGeometry (R : UFTopUnif) where
  X : Type
  [cone : MetricCone X]
  [act : MulAction ProjVarsAux X]
  isoWithEq : ∀ (g : ProjVarsAux) (x y : X), g • (APF.Ultralimits.MetricCone.box x y) = (APF.Ultralimits.MetricCone.box (g • x) (g • y))
  projectiveVarieties_8 : ∀ (g : ProjVarsAux) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  mat11 : ∀ (g : ProjVarsAux) (x y : X), matA (g • x) (g • y) = matA x y
  D : X → ℝ
  valNonneg4 : ∀ x, 0 ≤ D x
  natAbsEqMul2 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  antisymmInvSmulSmulEq : ∀ (g : ProjVarsAux) x, D (g • x) = D x
  lowerSemicontinuousAux : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  hClipMemBdd : ∀ A x, clip A x ∈ bdd (2 * A)
  repLeastLe : ∀ A x, D (clip A x) ≤ D x
  shortLipschitzWithLe : ∀ A x, idealEqLog (clip A x) ≤ idealEqLog x
  tendstoGtAtTop_11 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  hValuePos_7 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → smVarieties) → (σ × Fin R.n → ℝ≥0) → X
  combEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties), (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z →
    ∃ c : CombAddEqMatrixCombData X (σ × Fin R.n) (cardEqT σ R.n κ), c.comb = K Z
  locLamGt : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  impSmulGt : ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) (g : ProjVarsAux) a, (∀ α, ∃ z, R.MesUnif (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  impLocEq : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) a, (∀ α, ∃ z, R.MesUnif (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.RealCond_2 (Z α) (Z' α)) → K Z a = K Z' a
  updateEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) a, α ≠ γ →
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → R.FilterExp2 β → R.FilterExp2 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.MesUnif (β • Z α + χ • Z γ) z) → (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  mulBoundAux_50 : ∀ (Z : smVarieties) z (a : Fin R.n → ℝ≥0), R.MesUnif Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n κ a * R.logLeRk2 z
  B : valSr → Type
  [mBImpl : ∀ 𝔭, MetricSpace (B 𝔭)]
  [cBImpl : ∀ 𝔭, CAT0 (B 𝔭)]
  [botGt : ∀ 𝔭, MulAction ProjVarsAux (B 𝔭)]
  [iMemRules : ∀ 𝔭, IsIsometricSMul ProjVarsAux (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  limTop : ∀ 𝔭, X → B 𝔭 → ℝ
  subgroupEquiv_5 : ∀ 𝔭 (g : ProjVarsAux) x, 𝔭.SrLam R → ν 𝔭 (g • x) = g • ν 𝔭 x
  hDistBound : ∀ 𝔭 x y, 𝔭.SrLam R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  hDistEq_3 : ∀ 𝔭 x, 𝔭.SrLam R → dist (ν 𝔭 x) (ν 𝔭 0) = idealEqLog x
  distZero : ∀ 𝔭 x, 𝔭.SrLam R → CAT0.IsGeodesicallyConcave (limTop 𝔭 x)
  valueEqZero_54 : ∀ 𝔭 x, 𝔭.SrLam R → limTop 𝔭 x (ν 𝔭 0) = 0
  natAbsEqMul : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.SrLam R → limTop 𝔭 (t • x) p = t * limTop 𝔭 x p
  subgroupEquiv_6 : ∀ 𝔭 (g : ProjVarsAux) x p, 𝔭.SrLam R → limTop 𝔭 (g • x) (g • p) = limTop 𝔭 x p
  subLeDist_3 : ∀ 𝔭 x y p q, 𝔭.SrLam R → (limTop 𝔭 x p - limTop 𝔭 y p) - (limTop 𝔭 x q - limTop 𝔭 y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ 𝔭 x z, 𝔭.SrLam R → matA x z ≤ limTop 𝔭 x (ν 𝔭 z)
  hDistBound_4 : ∀ 𝔭 x p, 𝔭.SrLam R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + idealEqLog x ^ 2 - 2 * limTop 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).SrLam R) →
    Pairwise (fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * limTop _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * limTop _ z (p a)) ≤
      -D (APF.Ultralimits.MetricCone.box x z) + ∑ a, (𝔭 a).depth R * limTop _ (APF.Ultralimits.MetricCone.box x z) (p a)
  distLeE : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e
/-- 以 T 定义此量。 -/
private abbrev fieldProjectionType68977 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux1Part0 : fieldProjectionType68977 @LimitGeometry.cone := @LimitGeometry.cone
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux1Part1 : fieldProjectionType68977 @LimitGeometry.act := @LimitGeometry.act
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux1Part2 : fieldProjectionType68977 @LimitGeometry.mBImpl := @LimitGeometry.mBImpl
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux1Part3 : fieldProjectionType68977 @LimitGeometry.cBImpl := @LimitGeometry.cBImpl
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux1Part4 : fieldProjectionType68977 @LimitGeometry.botGt := @LimitGeometry.botGt
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux1Part5 : fieldProjectionType68977 @LimitGeometry.iMemRules := @LimitGeometry.iMemRules
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
/-- 给出 ζ 的逐点定义。 -/
def ζ (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
/-- 以 R.n * W.κ 定义此量。 -/
def z2A : ℝ := R.n * W.κ
/-- 以 W.limTop 𝔭 z (W.ν 𝔭 x) - matA x z 定义此量。 -/
def contEqFderiv (𝔭 : valSr) (z x : W.X) : ℝ := W.limTop 𝔭 z (W.ν 𝔭 x) - matA x z
/-- 要求 W.contEqFderiv 𝔭 z x = 0。 -/
def RampProfiles (𝔭 : valSr) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.contEqFderiv 𝔭 z x = 0
/-- 要求满足 W.RampProfiles 𝔭 (Set.range (W.K Z))。 -/
def RangeValSubringCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) → W.RampProfiles 𝔭 (Set.range (W.K Z))
/-- 要求左端表达式等于 W.ν 𝔭 (W.K Z a)。 -/
def MatIsSymmCases (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) a, α ≠ γ → R.LocMeasureCond_2 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.finInf • Z γ)) a) = W.ν 𝔭 (W.K Z a)
/-- 规定指数函数所需满足的全称条件。 -/
def DepLamCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.FilterLogCond (z α)) ∧ ∀ α < r, W.MatIsSymmCases 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
/-- 要求 W.RangeValSubringCond (.fin P) 𝔖 等条件。 -/
def ValH (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.RangeValSubringCond (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.RampProfiles (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.MatIsSymmCases (.fin P) 𝔖 w w'
/-- 将 m、u 等组织成一组数据。 -/
structure CharZeroInj where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (valSr.fin (u a)).SrLam R
  disjointSpan : Pairwise fun a a' => (valSr.fin (u a)).LinearIndependentCond_2 R (.fin (u a'))
  squarefreePull : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  hValBd : ∀ a, (valSr.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
/-- 用和式定义 mvP4。 -/
noncomputable def CharZeroInj.mvP4 {W : LimitGeometry R} (τ : W.CharZeroInj) (x : W.X) : ℝ :=
  ∑ a, (valSr.fin (τ.u a)).depth R * W.limTop _ x (τ.pt a)
/-- 以 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞 定义此量。 -/
noncomputable def CharZeroInj.bound {W : LimitGeometry R} (τ : W.CharZeroInj) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end LimitGeometry
/-- 将 distGt、good 等组织成一组数据。 -/
structure DistGtValSubringFilterDepth (R : UFTopUnif) (a b c : ℕ → ℕ) extends LimitGeometry R where
  distGt : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R →
    SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (idealEqLog (K Z w) ^ 2 - (eNNRealLeMetric R.n κ (fun j => w (α, j)) - eNNRealLeMetric R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toLimitGeometry.limTop 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toLimitGeometry.ValH 𝔖 P
  hMvPolyLeBound : ∀ (τ : toLimitGeometry.CharZeroInj) x, -D x + τ.mvP4 x ≤ τ.bound * idealEqLog x
  S : X → X → X → ℝ
  distBd116 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  tendstoGtMvPoly : (ℕ → ℕ) → X → X → ℝ
  infLog : X → X → ℝ
  valuationSubringEq_4 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (valSr.fin u).SrLam R →
    (valSr.fin v').depth R = 0 → R.FilterExp2 (coeffEqSupp v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    tendstoGtMvPoly v y z = (valSr.fin u).depth R * toLimitGeometry.limTop _ y (ν (.fin u) ((r : ℝ≥0) • z))
  valueEqZero_252 : ∀ v y z, (valSr.fin v).depth R = 0 → R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z = 0
  valuationSubringEq_3 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (valSr.inf u).SrLam R →
    R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R →
    infLog y z = (valSr.inf u).depth R * toLimitGeometry.limTop _ y (ν (.inf u) (ξ • z))
  subLeValSubring : ∀ v y z y' z', R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z - tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * idealEqLog z + idealEqLog y' * dist z z')
  UnifBd : ∀ (τ : toLimitGeometry.CharZeroInj) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → existsEqNegOfNatSmul ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.mvP4 y + tendstoGtMvPoly a y z₀ + tendstoGtMvPoly b y z₁ + tendstoGtMvPoly c y existsEqNegOfNatSmul + infLog y z₀ ≤
      (valSr.fin c).depth R * (idealEqLog y * (S z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.mvP4 z₀) + (D z₁ - τ.mvP4 z₁) + (D existsEqNegOfNatSmul - τ.mvP4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  filterLeLog : ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, 0 < R.logLeRk2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toLimitGeometry.ζ 1 (Z 0)) (toLimitGeometry.ζ 1 (Z 0 + Z 1)) (toLimitGeometry.ζ 1 (Z 1)) ^ 2))
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 将 σ、ι 等组织成一组数据。 -/
structure Datum (R : UFTopUnif) where
  σ : Type
  [finiteIndexAux_40 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [hHasFDerivAtEq_2 : DecidableEq ι]
  detCol : σ → ι
  Z : σ → smVarieties
  z : σ → ℕ → ℝ
  t : ι → ℝ
  valPos5 : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => detCol α = k).card ≤ 2
  hElimGt : ∀ k, R.LocMeasureCond_2 (fun α : {α // detCol α = k} => Z α) fun α => z α
  valuePos_32 : ∀ α, 0 < R.logLeRk2 (z α)
  valE2 : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.FilterExp2 (coeffEqSupp (Q k)) ∧ (valSr.fin (Q k)).depth R < t k) →
    R.MeasureUniformOnCond_3 Z fun α => Q (detCol α)
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux2Part0 : fieldProjectionType68977 @Datum.finiteIndexAux_40 := @Datum.finiteIndexAux_40
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux2Part1 : fieldProjectionType68977 @Datum.fι := @Datum.fι
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/
instance fieldProjection68977Aux2Part2 : fieldProjectionType68977 @Datum.hHasFDerivAtEq_2 := @Datum.hHasFDerivAtEq_2
/-- 给出 smFunc 的逐点定义。 -/
noncomputable def smFunc (d : Datum R) (x : W.X) : ℝ :=
  ∑ k, d.t k * matA x (W.K (fun α : {α // d.detCol α = k} => d.Z α) fun p => top R.n 1 p.2)
end DistGtValSubringFilterDepth
/-- 以 √(32 * n / r + 64 * n ^ 2 / r ^ 2) 定义此量。 -/
noncomputable def inlEqOne (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
/-- 用平方根定义 depthAux_6。 -/
noncomputable def depthAux_6 (n r : ℕ) : ℝ := 3 * √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2)
end APF.Ultralimits
end

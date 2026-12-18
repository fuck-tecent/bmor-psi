import Conjectures.Goldbach.AlreadSlopeTwo.LatticeRules
import Conjectures.Goldbach.AlreadSlopeTwo.DegreeContinuity

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 通过整基把数域上的线性作用写成有理矩阵，比较限制标量前后的秩与大小。 控制素数处约化的误差，用距离三角不等式把估计传递给附近的点。 通过积分基和加权齐次化，把二元型的估计推广到任意次数的数域。 -/

section -- P.M69616
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF RMA NumberField Module modularCard
/-- 用维特向量定义 Pair。 -/ abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* WittVectorSubfieldCarrier P
/-- 以 WittVector.constantCoeff.comp π.2 定义此量。 -/ def Pair.rkBd {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* AlgClosZMod π.1 := WittVector.constantCoeff.comp π.2
/-- 用存在条件刻画与判别式有关的性质。 -/ def NumFieldPrimesCond : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* WittVectorSubfieldCarrier P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) → s.card ≤ padicValInt P (Algebra.norm ℤ a)
/-- 规定秩所需满足的全称条件。 -/ def IsFrobeniusRankInvariant (A : AGG) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgClosZMod P)) (S : A.M.Sub ι),
    FMS.rank (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) = FMS.rank (M := (A.res P).M) ((A.red P S).map t)
/-- 要求存在 A 使 IsFrobeniusRankInvariant A。 -/ def DegCond : Prop := Nonempty AGG → ∃ A : AGG, IsFrobeniusRankInvariant A
/-- 以 t.map (algebraMap (𝓞 F) F) 定义此量。 -/
abbrev mvPolyFractionRing {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)
/-- 将 pl、B_pl_eq_univ 等组织成一组数据。 -/ structure NumFieldPrimesPlaceDegData (A : AGG) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends GsGeo 𝔽 where
  pl : Nat.Primes → GeoPlace (M.Sub Unit)
  B_pl_eq_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  normLeN : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 → SMS.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.scale (padicValInt ℓ q) S
  grpOver : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSMS.Sub ι
  realize_eq_pl : ∀ ℓ S, grpOver ℓ S = (pl ℓ).realize S
  isPurerank : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.IsPure (grpOver ℓ S) ∧ (pl ℓ).T.locRank (grpOver ℓ S) = FMS.rank S
  realize_directSum : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    grpOver ℓ (S.directSum S' : M.Sub (ι ⊕ κ)) = (grpOver ℓ S).directSum (grpOver ℓ S')
  grpOverE : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    grpOver ℓ (S ⊓ S'.comap (matZ 𝔽 t)) = grpOver ℓ S ⊓ (grpOver ℓ S').comap t
  localAct : ∀ ℓ, (pl ℓ).T.Action (renamingGroup MAI)
  localAct_realize : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (localAct ℓ).app g (grpOver ℓ S) = grpOver ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toSMS.Sub ι → (pl ℓ).T.toSMS.Sub κ
  matrixAux_101 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (matZ (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  matrixSub_2 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι), op ℓ t (grpOver ℓ S) ≤ grpOver ℓ (S.map (mvPolyFractionRing t))
  hADistinct : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 → (pl ℓ).T.rel (grpOver ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FMS.rank S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  finrankBoundPolynomialIdentity : ∀ π {ι} [Fintype ι] (S : M.Sub ι), FMS.rank (M := (A.res π.1).M) (red π S) = FMS.rank S
  polynomialIdentityEqFinrankBound : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  poly3 : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ), red π (S.directSum S' : M.Sub (ι ⊕ κ)) = (red π S).directSum (red π S')
  pairMatrix : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.rkBd) ≤ red π (S.map (mvPolyFractionRing t))
  polyIdBd : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (matZ 𝔽 t))) ((red ⟨P, τ⟩ S).map (matZ _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (grpOver P (S.map (matZ 𝔽 t))) ((grpOver P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  hEqAux_11 : ∀ U, FMS.rank (ext U) = FMS.rank U
  ext_top : ext ⊤ = ⊤
  hMap_44 : ∀ U, A.StepGen U → toGsGeo.StepGen (ext U)
  hRedEq : ∀ π U, red π (ext U) = A.red π.1 U
namespace NumFieldPrimesPlaceDegData
variable {A : AGG} {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A F) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 用B.pl定义 localReal。 -/ def localReal (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.grpOver ℓ (S.map (matZ F t))) ((B.grpOver ℓ S).map t)
/-- 用对数定义 globalReal。 -/ def globalReal (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.localReal ℓ t S
/-- 用对数定义 rankLeMinpoly。 -/ def rankLeMinpoly (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.localReal ℓ t S).toReal
/-- 逐步推得 B.red π (⊤ : B.M.Sub Unit) = ⊤。 -/ theorem redEqTop2 (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  CRL.aEqTop (L := (A.res π.1).M.Sub Unit) (((B.finrankBoundPolynomialIdentity π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
/-- 用维数定义 reduceFil。 -/ def reduceFil (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  L2F.mapRank (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.finrankBoundPolynomialIdentity π) (B.redEqTop2 π) y
/-- 用L2F.mapRank定义 derivationAux_8。 -/ def derivationAux_8 (y : A.M.F) : B.M.F := L2F.mapRank (L' := B.M.Sub Unit) B.ext B.hEqAux_11 B.ext_top y
/-- 要求 (Set.range y.step).Finite 等条件。 -/ def IsFinGenerated (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toGsGeo.StepGen (y.step a)
/-- 以 (B.pl ℓ).T.toLatSys.X 定义此量。 -/ abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toLatSys.X
/-- 为类型推断提供 MulAction 实例。 -/ instance (ℓ : Nat.Primes) : MulAction (renamingGroup MAI) (B.X ℓ) := (B.localAct ℓ).mulAct
/-- 为类型推断提供 IsIsometricSMul 实例。 -/ instance (ℓ : Nat.Primes) : IsIsometricSMul (renamingGroup MAI) (B.X ℓ) := ⟨(B.localAct ℓ).iso3⟩
/-- 以 (B.act.hom g).app Unit T 定义此量。 -/ abbrev cardPos2 (g : renamingGroup MAI) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
/-- 用上确界定义 locJoinDefect。 -/
def locJoinDefect (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.grpOver ℓ (S ⊔ S')) (B.grpOver ℓ S ⊔ B.grpOver ℓ S')).toReal
/-- 用对数定义 withZeroMultiplicative。 -/ def withZeroMultiplicative (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.locJoinDefect ℓ S S'
/-- 用对数定义 boundCondPrimesLog。 -/
def boundCondPrimesLog (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.withZeroMultiplicative S S' - Real.log q * B.locJoinDefect q S S'
/-- 给出 scalarIm 的逐点定义。 -/ def scalarIm (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.grpOver ℓ ((APF.RMA.box y z).step c))
    (s.sup fun a => B.grpOver ℓ (y.step a ⊓ z.step (c - a)))).toReal
/-- 用B.pl定义 grpPrimes。 -/ def grpPrimes (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.limTop2 (B.grpOver ℓ S) n.pt.1
/-- 给出 relReal2 的逐点定义。 -/ def relReal2 (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
/-- 用对数定义 indepCondNorm。 -/ def indepCondNorm (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.relReal2 ℓ a U U'
/-- 用极化配对定义 matrixSupportMonom。 -/
def matrixSupportMonom (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).isUnitIffEval x) - cPair x.negShift z.negShift
/-- 将 exIsFac、cast 等组织成一组数据。 -/ structure SuppDeg (k : ℕ) extends BinFm.Data B.M k where
  exIsFac : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = matZ F (exIsFac v)
  one : ∀ v, (exIsFac v).det = 1
  fin : ∀ v, B.IsFinGenerated (z v)
  H : ℕ
  bound : ∀ v, maxAbs (exIsFac v) ≤ H
/-- 要求 (∀ v, E'.g v = matZ _ (E.exIsFac v)) 等条件。 -/
def SuppDeg.ResH {B : NumFieldPrimesPlaceDegData A F} {k} (E : B.SuppDeg k) (π : Pair F) (E' : BinFm.Data (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = matZ _ (E.exIsFac v)) ∧ (∀ v, E'.z v = B.reduceFil π (E.z v)) ∧ E'.R = E.R
end NumFieldPrimesPlaceDegData
/-- 用素进赋值定义 normFinrankPadicValInt。 -/ def normFinrankPadicValInt {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  logNorm a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q
/-- 用维数定义 logFinrank_2。 -/ def logFinrank_2 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F
/-- 将 deg、summable 等组织成一组数据。 -/
structure NumFieldDegSubDegData {A : AGG} (d : ArakDeg A) {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.StepGen S → B.globalReal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.StepGen S → deg S ≤ 0
  dirSubmodules : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.StepGen S → B.StepGen S' →
    deg (S.directSum S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.StepGen S → deg (S.map (reindexMat F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.StepGen S → deg ((B.act.hom g).app ι S) = deg S
  evalNe : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.StepGen S → Function.Injective g.mulVec →
    deg S + B.rankLeMinpoly g S - FMS.rank S * Real.log (maxAbs g) - logCost g ≤ deg (S.map (matZ F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.StepGen S → deg S + B.rankLeMinpoly (projLeftMat ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.comap (matZ F (inclRightMat ι κ)) : B.M.Sub κ) + deg (S.map (matZ F (projLeftMat ι κ)) : B.M.Sub ι)
  matrixSub_7 : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.StepGen S → Function.Injective g.mulVec →
    (∀ k i, varLocalHeight (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (mvPolyFractionRing g) : B.M.Sub ι)
  hDegEq : ∀ U, A.StepGen U → deg (B.ext U) = d.deg U
/-- 要求存在 B 使 Nonempty (NumFieldDegSubDegData d B)。 -/
def NumFieldCond_33 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F], IsFrobeniusRankInvariant A →
  ∃ B : NumFieldPrimesPlaceDegData A F, Nonempty (NumFieldDegSubDegData d B)
end Arithmetic.AllDegreesForm
end
end

section -- P.M50986
open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF RMA CAT0 NumberField APF.Ultralimits
/-- 将 F、A₀ 等组织成一组数据。 -/ structure SmMask where
  F : Type
  [detEq_2 : Field F]
  [exNumRk : NumberField F]
  A₀ : AGG
  d₀ : ArakDeg A₀
  B : NumFieldPrimesPlaceDegData A₀ F
  dg : NumFieldDegSubDegData d₀ B
/-- 以 T 定义此量。 -/ private abbrev fieldProjectionType50986 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType50986 实例。 -/ instance fieldProjection50986Aux1Part0 : fieldProjectionType50986 @SmMask.detEq_2 := @SmMask.detEq_2
/-- 为类型推断提供 fieldProjectionType50986 实例。 -/ instance fieldProjection50986Aux1Part1 : fieldProjectionType50986 @SmMask.exNumRk := @SmMask.exNumRk
namespace SmMask
variable (A : SmMask)
/-- 以 A.B.toGsGeo 定义此量。 -/ abbrev toGsGeo : GsGeo A.F := A.B.toGsGeo
/-- 以 A.B.toGsGeo.M 定义此量。 -/ abbrev M : FMS.{0} A.F := A.B.toGsGeo.M
/-- 以 A.B.toGsGeo.act 定义此量。 -/ abbrev arActA := A.B.toGsGeo.act
/-- 以 𝓞 A.F 定义此量。 -/ abbrev psIdl : Type := 𝓞 A.F
/-- 以 Pair A.F 定义此量。 -/ abbrev PrA : Type := Pair A.F
/-- 以 Module.finrank ℚ A.F 定义此量。 -/ def dim : ℝ := Module.finrank ℚ A.F
/-- 以 A.A₀.res P.1 定义此量。 -/ abbrev rkBd (P : A.PrA) := A.A₀.res P.1
/-- 以 A.B.red P 定义此量。 -/ abbrev polyE (P : A.PrA) : A.M.Sub Unit →o (A.rkBd P).M.Sub Unit := A.B.red P
/-- 以 A.B.reduceFil P y 定义此量。 -/ abbrev reduceFil (P : A.PrA) (y : A.M.F) : (A.rkBd P).M.F := A.B.reduceFil P y
/-- 以 A.B.pl q 定义此量。 -/ abbrev natNeEval2 (q : Nat.Primes) : GeoPlace (A.M.Sub Unit) := A.B.pl q
/-- 以 A.B.X q 定义此量。 -/ abbrev X (q : Nat.Primes) := A.B.X q
/-- 引入条件 A.B.toGsGeo.StepGen S。 -/ abbrev SubBotBotCases (S : A.M.Sub Unit) : Prop := A.B.toGsGeo.StepGen S
/-- 要求 (Set.range y.step).Finite 等条件。 -/ def IsFinGenerated (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.SubBotBotCases (y.step a)
/-- 以 (A.arActA.hom g).app Unit T 定义此量。 -/ abbrev cardPos2 (g : sgEquiv) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.arActA.hom g).app Unit T
/-- 以 A.dg.deg S 定义此量。 -/ def idlEqP (S : A.M.Sub Unit) : ℝ := A.dg.deg S
/-- 以 -∫ a, A.idlEqP (y.step a) 定义此量。 -/ def D (y : A.M.F) : ℝ := -∫ a, A.idlEqP (y.step a)
/-- 用对数定义 poly2。 -/ def poly2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.idlEqP T + Real.log q * A.B.grpPrimes q T n
/-- 用对数定义 logAux_2。 -/ def logAux_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.natNeEval2 q).b y n
/-- 证明 A.M.mass = 1。 -/ theorem eNNRealLeMetric : A.M.mass = 1 := A.B.mass
/-- 证明 1 ≤ A.dim。 -/ theorem one_le_dim : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
/-- 证明秩的等式。 -/
theorem finrankBoundPolynomialIdentity (P : A.PrA) (S : A.M.Sub Unit) : FMS.rank (M := (A.rkBd P).M) (A.polyE P S) = FMS.rank S := A.B.finrankBoundPolynomialIdentity P S
/-- 证明 A.polyE P ⊤ = ⊤。 -/ theorem redEqTop2 (P : A.PrA) : A.polyE P ⊤ = ⊤ := A.B.redEqTop2 P
/-- 求出 A.polyE P (A.cardPos2 g S) 的等价表达式。 -/
theorem polynomialIdentityEqFinrankBound (P : A.PrA) (g : sgEquiv) (S : A.M.Sub Unit) : A.polyE P (A.cardPos2 g S) = ((A.rkBd P).act.hom g).app Unit (A.polyE P S) :=
  A.B.polynomialIdentityEqFinrankBound P g Unit S
/-- 改写后证明 A.idlEqP ⊤ = 0。 -/ theorem degEqZero2 : A.idlEqP ⊤ = 0 := by
  rw [idlEqP, ← A.B.ext_top, A.dg.hDegEq _ AGG.sub24, A.d₀.degEqZero2]
/-- 利用外延性证明 A.idlEqP ⊥ = 0。 -/ theorem degEqZero : A.idlEqP ⊥ = 0 := by
  rw [idlEqP, ← L2F.bot2 (L' := A.M.Sub Unit) A.B.ext A.B.hEqAux_11, A.dg.hDegEq _ AGG.sub21, A.d₀.degEqZero]
/-- 证明 A.idlEqP S ≤ 0。 -/ theorem sMonNonpos {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : A.idlEqP S ≤ 0 := A.dg.nonpos S h
/-- 证明 A.idlEqP (A.cardPos2 g S) = A.idlEqP S。 -/
theorem cardPosEq (g : sgEquiv) {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : A.idlEqP (A.cardPos2 g S) = A.idlEqP S := A.dg.act g S h
/-- 证明A.natNeEval2的等式。 -/ theorem intE3 (ℓ) (g : sgEquiv) (n : A.X ℓ) :
    (A.natNeEval2 ℓ).intE (g • n) = (A.natNeEval2 ℓ).intE n ∧ g • (L2Pt.o : A.X ℓ) = L2Pt.o := ⟨(A.B.localAct ℓ).intE g n.pt.2, (A.B.localAct ℓ).baseActEq g⟩
/-- 利用外延性证明A.natNeEval2的等式。 -/ private theorem hyRangeEq (ℓ) (g : sgEquiv) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.natNeEval2 ℓ).realizeFiltration (A.toGsGeo.actFil g y) = (A.B.localAct ℓ).shiftBdSubty g ((A.natNeEval2 ℓ).realizeFiltration y) := by
  have hy' : (Set.range (A.toGsGeo.actFil g y).step).Finite := (hy.image ((A.arActA.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.natNeEval2 ℓ).realize S ∈ (A.natNeEval2 ℓ).T.C Unit := fun S => ((A.natNeEval2 ℓ).pure S).1
  refine L2Pt.ext (Subtype.ext ((A.B.localAct ℓ).app16 g (fun β => (A.natNeEval2 ℓ).T.scaleC _ _ (hC _))
    ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration y).pt.2) ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2) ((A.natNeEval2 ℓ).isLUB_realizeFilt y hy) ?_))
  simp only [(A.B.localAct ℓ).scale g _ _ (hC _)]
  simpa only [← A.B.realize_eq_pl, A.B.localAct_realize, GsGeo.stepEqAct] using (A.natNeEval2 ℓ).isLUB_realizeFilt _ hy'
/-- 改写后证明A.natNeEval2的等式。 -/ theorem placeEq (ℓ) (g : sgEquiv) (y z : A.M.F) (n : A.X ℓ) :
    (A.natNeEval2 ℓ).isUnitIffEval (A.toGsGeo.actFil g y) = g • (A.natNeEval2 ℓ).isUnitIffEval y ∧
    (A.natNeEval2 ℓ).b (A.toGsGeo.actFil g z) (g • n) = (A.natNeEval2 ℓ).b z n := by
  have key := (A.natNeEval2 ℓ).contPlaceEq _ ((A.B.localAct ℓ).iso3 g) (A.toGsGeo.actFil g)
    (A.toGsGeo.isoAux2 g).continuous (A.toGsGeo.sgAbsEq g)
    (fun y => by rw [L2F.negShift, L2F.negShift, A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3])
    fun _ hy => A.hyRangeEq ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
variable {A}
/-- 证明 A.SubBotBotCases ⊥。 -/ theorem sub21 : A.SubBotBotCases ⊥ := SMS.GeneratedBy.bot Unit
/-- 证明 A.SubBotBotCases ⊤。 -/ theorem sub24 : A.SubBotBotCases ⊤ := SMS.GeneratedBy.top Unit
/-- 证明 A.SubBotBotCases (S ⊓ S')。 -/
theorem smsInf {S S' : A.M.Sub Unit} (h : A.SubBotBotCases S) (h' : A.SubBotBotCases S') : A.SubBotBotCases (S ⊓ S') := SMS.GeneratedBy.inf h h'
/-- 证明 A.SubBotBotCases (S ⊔ S')。 -/
theorem smsSup {S S' : A.M.Sub Unit} (h : A.SubBotBotCases S) (h' : A.SubBotBotCases S') : A.SubBotBotCases (S ⊔ S') := SMS.GeneratedBy.sup h h'
/-- 证明 A.SubBotBotCases (A.cardPos2 g S)。 -/
theorem actApp (g : sgEquiv) {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : A.SubBotBotCases (A.cardPos2 g S) := h.arActA g
variable {y z : A.M.F} {δ : ℝ}
/-- 证明 A.IsFinGenerated y。 -/ theorem IsFinGenerated.totalEqC {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.SubBotBotCases S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.IsFinGenerated y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ sub24, e ▸ sub21, hs _ e]
/-- 证明 A.IsFinGenerated y。 -/ theorem IsFinGenerated.subBd6 (hz : A.IsFinGenerated z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.IsFinGenerated y := IsFinGenerated.totalEqC hz.1 (Set.forall_mem_range.2 hz.2) h
/-- 分情况证明 A.IsFinGenerated 0。 -/ theorem IsFinGenerated.aevalIff : A.IsFinGenerated 0 :=
  IsFinGenerated.totalEqC Set.finite_empty (by simp) fun a => by rw [L2F.stepEqBot]; split_ifs <;> simp
/-- 分情况证明 A.IsFinGenerated (L2F.ofLatEl S)。 -/ theorem IsFinGenerated.adjTop {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : A.IsFinGenerated (L2F.ofLatEl S) :=
  IsFinGenerated.totalEqC (Set.finite_singleton S) (by simpa using h) fun a => by rw [L2F.stepEqBot2]; split_ifs <;> simp
/-- 改写后证明 A.IsFinGenerated (ξ • y)。 -/ theorem IsFinGenerated.smul (h : A.IsFinGenerated y) (ξ : ℝ≥0) : A.IsFinGenerated (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul']; exact IsFinGenerated.aevalIff
  · exact h.subBd6 fun a => .inr (.inr ⟨_, (L2F.stepBd hξ y a).symm⟩)
/-- 证明 A.IsFinGenerated (y.shift c)。 -/ theorem IsFinGenerated.natAbsA (h : A.IsFinGenerated y) (c : ℝ) : A.IsFinGenerated (y.shift c) :=
  h.subBd6 fun _ => .inr (.inr ⟨_, rfl⟩)
/-- 分情况证明 A.IsFinGenerated (y.truncate a)。 -/ theorem IsFinGenerated.inlLeDist (h : A.IsFinGenerated y) (a : ℝ≥0) : A.IsFinGenerated (y.truncate a) :=
  h.subBd6 fun b => by rw [L2F.stepE]; split_ifs <;> simp
/-- 证明 A.IsFinGenerated (y.discretize δ θ hδ)。 -/
theorem IsFinGenerated.inlBd (h : A.IsFinGenerated y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFinGenerated (y.discretize δ θ hδ) :=
  h.subBd6 fun _ => .inr (.inr ⟨_, rfl⟩)
/-- 证明 A.IsFinGenerated (A.toGsGeo.actFil g y)。 -/
theorem IsFinGenerated.valStrictBd (h : A.IsFinGenerated y) (g : sgEquiv) : A.IsFinGenerated (A.toGsGeo.actFil g y) :=
  ⟨(h.1.image ((A.arActA.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => actApp g (h.2 a)⟩
/-- 证明 A.IsFinGenerated (APF.RMA.box y z)。 -/
theorem IsFinGenerated.box (h : A.IsFinGenerated y) (h' : A.IsFinGenerated z) : A.IsFinGenerated (APF.RMA.box y z) :=
  ⟨L2F.rangeStep4 h.1 h'.1, L2F.stepMem (𝒟 := {S | A.SubBotBotCases S}) (fun _ => FMS.smsSSup)
    (fun _ => FMS.smsSInf) h.1 h'.1 h.2 h'.2⟩
section Reduction
variable (P : A.PrA)
/-- 求出 (A.reduceFil P y).step a 的等价表达式。 -/ theorem resEqRed (y : A.M.F) (a : ℝ) : (A.reduceFil P y).step a = A.polyE P (y.step a) := rfl
/-- 求出 A.reduceFil P (ξ • y) 的等价表达式。 -/ theorem resE (ξ : ℝ≥0) (y : A.M.F) : A.reduceFil P (ξ • y) = ξ • A.reduceFil P y := L2F.lipschitzOneEq _ _ _ ξ y
/-- 求出 A.reduceFil P (y.shift c) 的等价表达式。 -/ theorem res9 (y : A.M.F) (c : ℝ) : A.reduceFil P (y.shift c) = (A.reduceFil P y).shift c := rfl
/-- 求出 A.reduceFil P (y.truncate a) 的等价表达式。 -/ theorem res10 (y : A.M.F) (a : ℝ≥0) : A.reduceFil P (y.truncate a) = (A.reduceFil P y).truncate a :=
  L2F.stepIteEq2 _ _ _ a y
/-- 求出 A.reduceFil P (y.discretize δ θ hδ) 的等价表达式。 -/ theorem resEq_24 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFil P (y.discretize δ θ hδ) = (A.reduceFil P y).discretize δ θ hδ := rfl
/-- 求出 A.reduceFil P (A.toGsGeo.actFil g y) 的等价表达式。 -/
theorem res5 (g : sgEquiv) (y : A.M.F) : A.reduceFil P (A.toGsGeo.actFil g y) = (A.rkBd P).actFil g (A.reduceFil P y) :=
  L2F.ext (funext fun a => A.polynomialIdentityEqFinrankBound P g (y.step a))
/-- 求出 A.reduceFil P (L2F.ofLatEl S) 的等价表达式。 -/
theorem resEqRed2 (S : A.M.Sub Unit) : A.reduceFil P (L2F.ofLatEl S) = L2F.ofLatEl (A.polyE P S) := L2F.stepIteEq _ _ _ S
/-- 证明 (A.reduceFil P y).rankMes = y.rankMes。 -/ theorem resEq_20 (y : A.M.F) : (A.reduceFil P y).rankMes = y.rankMes := L2F.stepIdEq _ _ _ y
/-- 证明 (A.reduceFil P y).mom1 = y.mom1。 -/ theorem resE2 (y : A.M.F) : (A.reduceFil P y).mom1 = y.mom1 := L2F.msSndEq _ _ _ y
/-- 证明 radius (A.reduceFil P y) = radius y。 -/ theorem res3 (y : A.M.F) : radius (A.reduceFil P y) = radius y := (L2F.mat18 _ _ _ y y).2
/-- 证明 1 (A.reduceFil P) 的利普希茨条件。 -/
theorem distBd3 : LipschitzWith 1 (A.reduceFil P) := L2F.lipschitzWithA _ (A.finrankBoundPolynomialIdentity P) (A.redEqTop2 P)
/-- 给出 cPair y z 的上界。 -/ theorem matBd4 (y z : A.M.F) : cPair y z ≤ cPair (A.reduceFil P y) (A.reduceFil P z) := (L2F.mat18 _ _ _ y z).1
/-- 逐步推得 BinFm.IntStep (A.reduceFil P y) R。 -/ theorem suppRes {y : A.M.F} {R : ℕ} (h : BinFm.IntStep y R) : BinFm.IntStep (A.reduceFil P y) R :=
  ⟨fun a => congrArg (A.polyE P) (h.1 a), (congrArg (A.polyE P) h.2.1).trans (A.redEqTop2 P),
    (congrArg (A.polyE P) h.2.2).trans (L2F.bot2 _ (A.finrankBoundPolynomialIdentity P))⟩
/-- 求出 A.reduceFil P (A.B.derivationAux_8 y) 的等价表达式。 -/
theorem resEq_27 (y : A.A₀.M.F) : A.reduceFil P (A.B.derivationAux_8 y) = A.A₀.reduceFil P.1 y := L2F.ext (funext fun _ => A.B.hRedEq P _)
end Reduction
section Height
variable (A)
variable {y z : A.M.F}
/-- 证明 Integrable fun a => A.idlEqP (y.step a)。 -/ theorem intgGtDeg (h : A.IsFinGenerated y) : Integrable fun a => A.idlEqP (y.step a) :=
  L2F.intgGtStep3 h.1 A.idlEqP A.degEqZero A.degEqZero2
/-- 证明 A.D y 非负。 -/ theorem valNonneg4 (h : A.IsFinGenerated y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
/-- 化简后得到 A.D 0 = 0。 -/ theorem depEqOne : A.D 0 = 0 := by
  simp only [D, L2F.stepEqBot, apply_ite A.idlEqP, A.degEqZero2, A.degEqZero, ite_self, integral_zero, neg_zero]
/-- 逐点验证 A.D (L2F.ofLatEl S) = -A.idlEqP S。 -/ theorem degE {S : A.M.Sub Unit} : A.D (L2F.ofLatEl S) = -A.idlEqP S := by
  have e : (fun a => A.idlEqP ((L2F.ofLatEl S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.idlEqP S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop S h₀, A.degEqZero2, Set.indicator_of_notMem fun h : a ∈ Set.Ioc 0 1 => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 S h₁, A.degEqZero, Set.indicator_of_notMem fun h : a ∈ Set.Ioc 0 1 => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
/-- 化简后得到 A.D (A.toGsGeo.actFil g y) = A.D y。 -/ theorem actAbsEq (g : sgEquiv) (h : A.IsFinGenerated y) : A.D (A.toGsGeo.actFil g y) = A.D y := by
  simp only [D, idlEqP, GsGeo.stepEqAct, A.dg.act g _ (h.2 _)]
/-- 改写后证明 A.D ((ξ • y).shift c) = ξ * A.D y。 -/ theorem natAbsEqMul2 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).shift c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).shift c) = A.D (ξ • y) := congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.idlEqP ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul', A.depEqOne, NNReal.coe_zero, zero_mul]
  · simp only [D, L2F.stepBd hξ]
    rw [Measure.integral_comp_div fun a => A.idlEqP (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
/-- 选取 θ 使 A.D (y.discretize δ θ hδ) ≤ A.D y。 -/ theorem mul24 (h : A.IsFinGenerated y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.discretize δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using L2F.inlBdLeStep h.1 hδ (fun S => -A.idlEqP S) (by rw [A.degEqZero, neg_zero])
    (by rw [A.degEqZero2, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
/-- 分情况证明 A.D (y.truncate a) ≤ A.D y。 -/ theorem negLeNegMonoLe (h : A.IsFinGenerated y) (a : ℝ≥0) : A.D (y.truncate a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.intgGtDeg h) (A.intgGtDeg (h.inlLeDist a)) fun b => ?_)
  simp only [L2F.stepE]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degEqZero2.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degEqZero.symm
/-- 证明 A.D (y.shift c) = A.D y。 -/ theorem natAbs5 (y : A.M.F) (c : ℝ) : A.D (y.shift c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.idlEqP (y.step a)) c)
/-- 选取 y' 使 A.IsFinGenerated y'。 -/ theorem suppLeDist (xEqZero : A.IsFinGenerated y) {r : ℝ} (hy : y.LowS r) (t : ℝ≥0) :
    ∃ y', A.IsFinGenerated y' ∧ BinFm.IntStep y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  obtain ⟨θ, hθ, hD⟩ := A.mul24 (xEqZero.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).shift (-θ), ((xEqZero.smul t).inlBd θ one_pos).natAbsA _, TransIsLtOne.inlOnePos (hy.smul t) hθ, ?_, ?_⟩
  · rw [natAbs5, ← A.natAbsEqMul2 t 0 y, L2F.natAbsEqX]
    exact hD
  · have shift := L2F.dist14 mass ((t • y).discretize 1 θ one_pos) (-θ)
    have round := L2F.distLeMul (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).shift (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]
end Height
end SmMask
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M67198
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 给出 funcGtCardEq 的逐点定义。 -/ def funcGtCardEq {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2
/-- 根据条件分段定义 matrixAux_109。 -/ def matrixAux_109 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0
/-- 将 e、map 等组织成一组数据。 -/ structure ClosedSubMatrixActData (T T' : CSys) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (matrixAux_109 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.comap t) = (e κ S).comap (matrixAux_109 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  rkEqSm : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.scale t S) = T.scale t (e ι S)
/-- 要求存在 T' 使 Nonempty (ClosedSubMatrixActData T T' n)。 -/ def ClosedCond_3 : Prop := ∀ (T : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : CSys, Nonempty (ClosedSubMatrixActData T T' n)
/-- 要求存在 a' 使 h.e ι (a'.app g S) = a.app g (h.e ι S)。 -/
def ClosedSubgroupEquivCond : Prop := ∀ (T T' : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MAI)), ∃ a' : T'.Action (renamingGroup MAI), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)
/-- 将 e、logAbs 等组织成一组数据。 -/
structure BasisBddLatticeHomSubActData {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ) (N : FMS.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  logAbs : ∀ {ι} [Fintype ι] (S : N.Sub ι), FMS.rank (e ι S) = Fintype.card n * FMS.rank S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (funcGtCardEq b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.comap t) = (e κ S).comap (funcGtCardEq b t)
  gEqInl : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)), (∀ a : 𝔽, S.map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S
/-- 用存在条件刻画与𝔽有关的性质。 -/ def BasisCond : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : FMS.{0} ℚ), ∃ N : FMS.{0} 𝔽, Nonempty (BasisBddLatticeHomSubActData b M N)
/-- 将 b、b_eq 等组织成一组数据。 -/ structure NumFieldBasisFinrankActData (A : GsGeo ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : GsGeo 𝔽
  st : BasisBddLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  zEqW : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = SMS.Sub.pi fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)
/-- 要求 (NumFieldBasisFinrankActData A 𝔽 ω) 的非空性。 -/ def BasisCondNumFieldCond : Prop := BasisCond → ∀ (A : GsGeo ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (NumFieldBasisFinrankActData A 𝔽 ω)
section BirationalData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω)
/-- 用存在条件刻画与E.B.StepGen有关的性质。 -/ def NumFieldBasisFinrankActData.SubCond_3 : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.StepGen S → A.StepGen (E.st.e ι S)) ∧ (∀ ι [Fintype ι] (U : A.M.Sub ι), A.StepGen U → E.B.StepGen (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.StepGen S' ∧ RLat.rkDist S S' < ε
/-- 规定素进赋值所需满足的全称条件。 -/ def NumFieldBasisFinrankActData.PrimesSubCond_9 (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.localReal ℓ (funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) = ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * FMS.rank S)
/-- 根据条件分段定义 matrixFinrank。 -/ def matrixFinrank (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (AlgClosZMod π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.rkBd (ω i.2) else 0
/-- 用A.red定义 polyE。 -/ def NumFieldBasisFinrankActData.polyE (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)
/-- 规定秩所需满足的全称条件。 -/ def NumFieldBasisFinrankActData.PairSubCond : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  FMS.rank (M := (A.res π.1).M) (E.polyE π S) = FMS.rank S
/-- 规定矩阵所需满足的全称条件。 -/ def NumFieldBasisFinrankActData.PairSubCond_2 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.polyE π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.polyE π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ), E.polyE π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polyE π S).directSum (E.polyE π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι), (E.polyE π S).map (t.map π.rkBd) ≤ E.polyE π (S.map (mvPolyFractionRing t))) ∧
  ∀ U, E.polyE π (E.ext Unit U) = A.red π.1 U
/-- 规定维数所需满足的全称条件。 -/ def NumFieldBasisFinrankActData.PrimesMatrixCond_9 : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.polyE ⟨P, τ⟩ (S.map (matZ 𝔽 t))) ((E.polyE ⟨P, τ⟩ S).map (matZ _ t)) ≤
      A.localReal P (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end BirationalData
/-- 要求满足 Q E。 -/ def NumFieldBasisCond_5 (Q : ∀ {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω → Prop) : Prop := ∀ (A : AGG) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω), Q E
/-- 要求 χ a = c * logNorm a。 -/ def NumFieldNormFinrankCond_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * varLocalHeight a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * intHt q) → ∀ a, a ≠ 0 → χ a = c * logNorm a
/-- 规定维特向量所需满足的全称条件。 -/ def NumFieldPrimesCond_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'
/-- 用存在条件刻画与维特向量有关的性质。 -/ def NumFieldPrimesCond_3 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, Pair.rkBd ⟨P, τ⟩ = ψ
/-- 要求满足 NumFieldPrimesCond。 -/ def SubCondCond_2 : Prop := NumFieldPrimesCond_2 → NumFieldPrimesCond_3 → NumFieldPrimesCond
/-- 引入条件 NumFieldBasisCond_5 fun E => E.SubCond_3。 -/ def SubCondCond : Prop := NumFieldBasisCond_5 fun E => E.SubCond_3
/-- 记录与NumFieldBasisCond_5有关的约束。 -/
def ArithAllDegreesFormCond_48 : Prop := NumFieldNormFinrankCond_2 → SubCondCond → NumFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ S => E.B.StepGen S
/-- 记录与NumFieldBasisCond_5有关的约束。 -/
def ArithAllDegreesFormCond_43 : Prop := SubCondCond → (NumFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ S => E.B.StepGen S) →
  NumFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ _ => True
/-- 要求满足 E.PairSubCond。 -/ def ArithAllDegreesFormCond_42 : Prop := NumFieldPrimesCond_2 → (NumFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ _ => True) →
  NumFieldBasisCond_5 fun {A} _ _ _ _ E => IsFrobeniusRankInvariant A → E.PairSubCond
/-- 记录与NumFieldBasisCond_5有关的约束。 -/ def ArithAllDegreesFormCond_38 : Prop := NumFieldBasisCond_5 fun E => E.PairSubCond_2
/-- 记录与矩阵有关的约束。 -/ def ArithAllDegreesFormCond_49 : Prop := NumFieldPrimesCond_2 → NumFieldBasisCond_5 fun E => E.PrimesMatrixCond_9
/-- 将 b、b_eq 等组织成一组数据。 -/ structure NumFieldBasisFinrankActData_2 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : NumFieldPrimesPlaceDegData A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : BasisBddLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.StepGen S → A.StepGen (st.e ι S)
  zEqW : ∀ U, st.e Unit (B.ext U) = SMS.Sub.pi fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.localReal ℓ t S = A.localReal ℓ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)
/-- 用存在条件刻画与矩阵有关的性质。 -/ def ClosedCondSubCondCond_2 : Prop := ClosedCond_3 → ClosedSubgroupEquivCond → NumFieldBasisCond_5 fun {A} {𝔽} _ _ {ω} E => E.SubCond_3 →
  (E.PrimesSubCond_9 fun _ _ _ => True) → E.PairSubCond → E.PairSubCond_2 → E.PrimesMatrixCond_9 →
  ∃ B : NumFieldPrimesPlaceDegData A 𝔽, Nonempty (NumFieldBasisFinrankActData_2 (ω := ω) B)
/-- 要求 (NumFieldDegSubDegData d B) 的非空性。 -/ def NumFieldBasisCond_13 : Prop := ∀ (A : AGG) (d : ArakDeg A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : NumFieldPrimesPlaceDegData A 𝔽), BasisFinrankHouseGramSchmidtData 𝔽 ω → NumFieldBasisFinrankActData_2 (ω := ω) B →
  Nonempty (NumFieldDegSubDegData d B)
/-- 由 A 推出 NumFieldCond_33。 -/ theorem frobGood (basis : NumFieldCond_13) (power : ClosedCond_3) (act : ClosedSubgroupEquivCond) (midNumbers : BasisCond)
    (filterLoc : BasisCondNumFieldCond) (char : NumFieldNormFinrankCond_2) (prime : NumFieldPrimesCond_2) (unifEqRoot : SubCondCond) (equivPerm : ArithAllDegreesFormCond_48)
    (mulBd : ArithAllDegreesFormCond_43) (pderivGt : ArithAllDegreesFormCond_42) (rw : ArithAllDegreesFormCond_38) (sm2 : ArithAllDegreesFormCond_49) (arith : ClosedCondSubCondCond_2)
    (degree : NumFieldBasisCond_13) : NumFieldCond_33 := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := filterLoc midNumbers A.toGsGeo 𝔽 ω
  have all := mulBd unifEqRoot (equivPerm char unifEqRoot)
  obtain ⟨B, ⟨parAux_2⟩⟩ := arith power act A 𝔽 ω E (unifEqRoot A 𝔽 ω E) (all A 𝔽 ω E) (pderivGt prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (sm2 prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good parAux_2⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M49207
open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 以 9 * (1 + Real.log (finrank ℚ F)) ^ 2 定义此量。 -/ def logFinrank_6 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2
/-- 要求存在满足绝对范数条件的 w。 -/ def InfinitePlaceDiscrCond {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop := ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F
/-- 要求存在 x 使 InfinitePlaceDiscrCond x ε I。 -/
def NumFieldFractionalIdealCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), InfinitePlaceDiscrCond x ε I ∧ InfinitePlaceDiscrCond x ε I'
/-- 用存在条件刻画与子模有关的性质。 -/ def NormedAddCommGroupInnerProduct_5 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖
/-- 限制 |(e.repr (a • e j) i : ℝ)| 的上界。 -/ def ReprExpCond {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
/-- 要求存在 e 使 ReprExpCond e。 -/ def NumFieldBasisCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e
section Laws
variable {A : AGG} {F : Type} [Field F] [NumberField F]
/-- 将 pow、hGrpOverEq_5 等组织成一组数据。 -/
structure BasisFinrankSubMixedEmbeddingData {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : NumFieldPrimesPlaceDegData A F) extends NumFieldBasisFinrankActData_2 (ω := ω) B where
  pow : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  hGrpOverEq_5 : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.grpOver ℓ S) = A.realize ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X, (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (funcGtCardEq ω t)
namespace NumFieldPrimesPlaceDegData
variable (B : NumFieldPrimesPlaceDegData A F) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 用B.pl定义 relGrpOver_4。 -/ def relGrpOver_4 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.grpOver ℓ (S.map (mvPolyFractionRing t))) (B.op ℓ t (B.grpOver ℓ S))
/-- 要求以 n.pt.1 为上界。 -/ def IsStable (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end NumFieldPrimesPlaceDegData
/-- 将 rel、hMulEq_2 等组织成一组数据。 -/ structure RelMatrixSubMixedEmbeddingData (B : NumFieldPrimesPlaceDegData A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y, (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  hMulEq_2 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.IsStable ℓ n → B.grpPrimes ℓ (S.map (mvPolyFractionRing t) : B.M.Sub ι) n = B.grpPrimes ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.IsFinGenerated y → B.IsStable ℓ ((B.pl ℓ).isUnitIffEval y)
/-- 要求 (∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞) 等条件。 -/ def MatrixSubCond_2 {d : ArakDeg A} {B : NumFieldPrimesPlaceDegData A F} (dg : NumFieldDegSubDegData d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.StepGen S →
    0 ≤ c → (∀ k i, varLocalHeight (t k i) ≤ c) → (∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (mvPolyFractionRing t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal ≤ FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEnt (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws
/-- 要求存在 B 使 RelMatrixSubMixedEmbeddingData B。 -/
def NumFieldCond_23 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F], IsFrobeniusRankInvariant A →
  ∃ (B : NumFieldPrimesPlaceDegData A F) (dg : NumFieldDegSubDegData d B), RelMatrixSubMixedEmbeddingData B ∧ MatrixSubCond_2 dg
/-- 要求满足 NormedAddCommGroupInnerProduct_5。 -/
def ClosedCondSubCondCond : Prop := NormedAddCommGroupInnerProduct_11 → NormedAddCommGroupInnerProduct_12 → NormedAddCommGroupInnerProduct_10 → MatrixCastCond_3 →
  NormedAddCommGroupInnerProduct_5
/-- 要求满足 NumFieldBasisCond_7。 -/ def NumFieldBasisCond_6 : Prop := NumFieldFractionalIdealCond_4 → NormedAddCommGroupInnerProduct_5 → NumFieldBasisCond_7
/-- 用存在条件刻画与矩阵有关的性质。 -/ def NumFieldBasisCond : Prop := ClosedCond_3 → ClosedSubgroupEquivCond → NumFieldBasisCond_5 fun {A} {𝔽} _ _ {ω} E => E.SubCond_3 →
  (E.PrimesSubCond_9 fun _ _ _ => True) → E.PairSubCond → E.PairSubCond_2 → E.PrimesMatrixCond_9 →
  ∃ B : NumFieldPrimesPlaceDegData A 𝔽, Nonempty (BasisFinrankSubMixedEmbeddingData (ω := ω) B)
/-- 要求满足 RelMatrixSubMixedEmbeddingData B。 -/
def NumFieldBasisCond_8 : Prop := ∀ (A : AGG) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : NumFieldPrimesPlaceDegData A F), BasisFinrankSubMixedEmbeddingData (ω := ω) B → RelMatrixSubMixedEmbeddingData B
/-- 要求存在 dg 使 MatrixSubCond_2 dg。 -/ def NumFieldBasisCond_3 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : NumFieldPrimesPlaceDegData A F), ReprExpCond e → BasisFinrankSubMixedEmbeddingData (ω := ω) B → ∃ dg : NumFieldDegSubDegData d B, MatrixSubCond_2 dg
/-- 由 A 推出 NumFieldCond_23。 -/
theorem frobBasis (finsuppEqAdd : NumFieldBasisCond_7) (power : ClosedCond_3) (act : ClosedSubgroupEquivCond) (midNumbers : BasisCond)
    (filterLoc : BasisCondNumFieldCond) (char : NumFieldNormFinrankCond_2) (prime : NumFieldPrimesCond_2) (unifEqRoot : SubCondCond) (equivPerm : ArithAllDegreesFormCond_48)
    (mulBd : ArithAllDegreesFormCond_43) (pderivGt : ArithAllDegreesFormCond_42) (rw : ArithAllDegreesFormCond_38) (sm2 : ArithAllDegreesFormCond_49) (powers : NumFieldBasisCond)
    (mixedEmbeddingAux : NumFieldBasisCond_8) (degree : NumFieldBasisCond_3) : NumFieldCond_23 := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := filterLoc midNumbers A.toGsGeo F ω
  have index := mulBd unifEqRoot (equivPerm char unifEqRoot)
  obtain ⟨B, ⟨parAux_2⟩⟩ := powers power act A F ω E (unifEqRoot A F ω E) (index A F ω E) (pderivGt prime index A F ω E frob)
    (rw A F ω E) (sm2 prime A F ω E)
  obtain ⟨e, he⟩ := finsuppEqAdd F
  obtain ⟨dg, torsionPoints⟩ := degree A d F ω e B he parAux_2
  exact ⟨B, dg, mixedEmbeddingAux A F ω B parAux_2, torsionPoints⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M32766
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace StableProdCongrApplyTheory
section wordAux_7
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]
/-- 逐点验证arAct的等式。 -/ theorem arithmeticActionEq_70 [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    arAct W (matZ R (matrixAux_109 n t)) y = fun p => arAct W (matZ R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [arEqSum, arEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [matZ, matrixAux_109, Ne.symm hc]) (by simp)]
  simp [matZ, matrixAux_109]
/-- 求出 matrixAux_109 n (selA ℤ f) 的等价表达式。 -/ theorem selAux (f : κ → ι) : matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, selA, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]
/-- 求出 matrixAux_109 n (reindexMat ℤ e) 的等价表达式。 -/
theorem prodCongrEq (e : ι ≃ κ) : matrixAux_109 n (reindexMat ℤ e) = reindexMat ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, reindexMat, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end wordAux_7
section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}
/-- 求出 funcGtCardEq b (matZ 𝔽 t) 的等价表达式。 -/ theorem matrixOfApplyEq_2 (t : Matrix κ ι ℤ) : funcGtCardEq b (matZ 𝔽 t) = matZ ℚ (matrixAux_109 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [funcGtCardEq, matZ, Matrix.of_apply, Matrix.map_apply, matrixAux_109]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]
/-- 证明 matZ R (selA ℤ f) = selA R f。 -/ theorem sel2 (R : Type) [CommRing R] (f : κ → ι) : matZ R (selA ℤ f) = selA R f := mulLin2 (Int.castRingHom R) f
/-- 逐点验证 matZ R (reindexMat ℤ e) = reindexMat R e。 -/ theorem applyCastEq (R : Type) [CommRing R] (e : ι ≃ κ) : matZ R (reindexMat ℤ e) = reindexMat R e := by
  funext k i; simp [matZ, reindexMat, apply_ite (Int.cast : ℤ → R)]
/-- 求出 funcGtCardEq b (selA 𝔽 f) 的等价表达式。 -/ theorem selEq_3 (f : κ → ι) : funcGtCardEq b (selA 𝔽 f) = selA ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← sel2, matrixOfApplyEq_2, selAux, sel2]
/-- 求出 funcGtCardEq b (reindexMat 𝔽 e) 的等价表达式。 -/
theorem prodCongrEq_2 (e : ι ≃ κ) : funcGtCardEq b (reindexMat 𝔽 e) = reindexMat ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← applyCastEq, matrixOfApplyEq_2, prodCongrEq, applyCastEq]
end Regular
section Stable
variable {A : AGG} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FMS.{0} 𝔽} (st : BasisBddLatticeHomSubActData b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st
/-- 求出 st.e κ (S.map (matZ 𝔽 t)) 的等价表达式。 -/ theorem evalDistinctEq_9 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matZ 𝔽 t)) = AGG.ratIm (matrixAux_109 n t) (st.e ι S) := by
  rw [st.map, matrixOfApplyEq_2]
/-- 求出 st.e κ (S.map (reindexMat 𝔽 e)) 的等价表达式。 -/ theorem prodCongrEq_3 (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (reindexMat 𝔽 e)) = AGG.reindexSp (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, prodCongrEq_2]
/-- 求出 st.e (ι ⊕ κ) (S.directSum S') 的等价表达式。 -/ theorem directSumSubmodsEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') = AGG.reindexSp (Equiv.sumProdDistrib ι κ n).symm (AGG.dirSp (st.e ι S) (st.e κ S')) := by
  have h : (S.directSum S' : N.Sub (ι ⊕ κ)) = S.comap (selA 𝔽 Sum.inl) ⊓ S'.comap (selA 𝔽 Sum.inr) := SMS.Sub.aEqB fun x => by
      simp only [SMS.Sub.dirIffInl, SMS.Sub.iffIff, SMS.Sub.sysActIff, arAct7]; rfl
  rw [h, map_inf, st.comap, st.comap, selEq_3, selEq_3]
  refine SMS.Sub.aEqB fun x => ?_
  simp only [SMS.Sub.iffIff, SMS.Sub.sysActIff, arAct7, MatCalculus.iffSub, SMS.Sub.dirIffInl]
  rfl
/-- 逐点验证st.e的等式。 -/ theorem comapSubmodEqFlat (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.comap (matZ 𝔽 (inclRightMat ι κ))) = AGG.flat (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, matrixOfApplyEq_2]
  refine SMS.Sub.aEqB fun y => ?_
  simp only [SMS.Sub.sysActIff, arithmeticActionEq_70, MatCalculus.arHom, MatCalculus.iffSub]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl
/-- 逐点验证st.e的等式。 -/ theorem elimEq_81 (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (matZ 𝔽 (projLeftMat ι κ))) = AGG.firstProj (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, matrixOfApplyEq_2]
  refine SMS.Sub.aEqB fun y => ?_
  rw [SMS.Sub.specIffTop, SMS.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), MatCalculus.iffSub.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [arithmeticActionEq_70, MatCalculus.arEqInl]
  · rintro ⟨x, hx, rfl⟩
    rw [MatCalculus.iffSub] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [arithmeticActionEq_70, MatCalculus.arEqInl]
end Stable
/-- 分情况证明A.globalDefect的等式。 -/ theorem equivEq_11 {A : AGG} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.globalDefect (projLeftMat (ι × n) (κ × n)) (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) = A.globalDefect (matrixAux_109 n (projLeftMat ι κ)) X := by
  have h : (matrixAux_109 n (projLeftMat ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm = projLeftMat (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixAux_109, projLeftMat, eq_comm]
    · simp [matrixAux_109, projLeftMat]
  rw [← h]
  exact WordComm.submatId10 _ _ _ _
section NumHt
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
/-- 分情况证明 maxAbs (matrixAux_109 n g) = maxAbs g。 -/ theorem leAntisymmSupLeEq_3 [Nonempty n] (g : Matrix κ ι ℤ) : maxAbs (matrixAux_109 n g) = maxAbs g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixAux_109, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixAux_109 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixAux_109]
omit [Fintype κ] in
/-- 求出 (matrixAux_109 n g).mulVec v (k, a) 的等价表达式。 -/ theorem mulVecEq_3 (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixAux_109 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixAux_109, ite_mul]
omit [Fintype κ] in
/-- 逐点验证 (matrixAux_109 n g).mulVec 的单射性。 -/ theorem injectiveMulVec_6 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_109 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← mulVecEq_3, ← mulVecEq_3, h]
  exact congrFun (hg h') i
/-- 求出 logCost (matrixAux_109 n g) 的等价表达式。 -/ theorem cardEq_50 (g : Matrix κ ι ℤ) : logCost (matrixAux_109 n g) = Fintype.card n * logCost g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixAux_109 n g (k, a) q ≠ 0).card = (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixAux_109]
    · intro i h
      simp_all [matrixAux_109]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixAux_109]
    · intro i _
      rfl
  unfold logCost
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end NumHt
section LamInsertRangeParData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumFieldPrimesPlaceDegData A 𝔽} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include parAux_2
/-- 逐点验证左端表达式等于 finrank ℚ 𝔽 * B.rankLeMinpoly t S。 -/ theorem finrankEq_98 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.globalDefect (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) = finrank ℚ 𝔽 * B.rankLeMinpoly t S := by
  simp only [AGG.globalDefect, AGG.toRealE, ← parAux_2.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, NumFieldPrimesPlaceDegData.rankLeMinpoly, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring
/-- 逐点验证 B.globalReal t S ≠ ∞。 -/ theorem summRankNe (d : ArakDeg A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.StepGen S) : B.globalReal t S ≠ ∞ := by
  have h := d.summable (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) (parAux_2.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.globalReal (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) = finrank ℚ 𝔽 * B.globalReal t S := by
    simp only [AGG.globalReal, ← parAux_2.tau, NumFieldPrimesPlaceDegData.globalReal, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end LamInsertRangeParData
section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) {ι κ : Type} [Fintype ι]
/-- 给出 matrixAux_597 的逐点定义。 -/ def matrixAux_597 (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2
omit [Fintype ι] [DecidableEq n] in
/-- 改写后证明 b.repr (z : 𝔽) a = ω.repr z a。 -/ theorem reprEq_3 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]
omit [Fintype ι] in
/-- 求出 funcGtCardEq b (mvPolyFractionRing g) 的等价表达式。 -/ theorem matrixOfApplyEq {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardEq b (mvPolyFractionRing g) = matZ ℚ (matrixAux_597 ω g) := by
  funext k i
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, matrixAux_597, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp, reprEq_3 ω hb]
omit [NumberField 𝔽] in
/-- 求出 (matrixAux_597 ω g).mulVec v (k, a) 的等价表达式。 -/ theorem matrixEqRepr_2 (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixAux_597 ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hvAux : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hvAux] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, matrixAux_597]
omit [NumberField 𝔽] in
/-- 逐点验证 (matrixAux_597 ω g).mulVec 的单射性。 -/ theorem injectiveMatrix_16 {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_597 ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← matrixEqRepr_2, ← matrixEqRepr_2, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral
section Bounds
/-- 给出 logCost g 的上界。 -/ theorem cardBd11 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    logCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold logCost
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_84 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)
/-- 证明 logRootDiscr 𝔽 非负。 -/ theorem valueNonneg_48 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ logRootDiscr 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good
omit [Fintype ι] [Fintype κ] in
/-- 给出 |(matrixAux_597 ω g k i : ℝ)| 的上界。 -/ theorem matrixExp_4 (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(matrixAux_597 ω g k i : ℝ)| ≤ expLog 𝔽 ^ 2 * Real.exp (logRootDiscr 𝔽) * Real.exp (varLocalHeight (g k.1 i.1)) := by
  simp only [matrixAux_597, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.hReprLeExpLog _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.normLeHeight i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (varLocalHeight (g k.1 i.1)) := by
    rw [varLocalHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ expLog 𝔽 := (Real.exp_pos _).le
  calc expLog 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ expLog 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) := mul_le_mul_of_nonneg_left h1 hB
    _ ≤ expLog 𝔽 * (Real.exp (varLocalHeight (g k.1 i.1)) * (expLog 𝔽 * Real.exp (logRootDiscr 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring
/-- 给出 Real.log (maxAbs (matrixAux_597 ω g)) 的上界。 -/
theorem logBd122 [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, varLocalHeight (g k i) ≤ c) :
    Real.log (maxAbs (matrixAux_597 ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + logRootDiscr 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (valueNonneg_84 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + logRootDiscr 𝔽 := by
    have := valueNonneg_48 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (matrixAux_597 ω g p.1 p.2).natAbs)
  rw [maxAbs, hp]
  rcases Nat.eq_zero_or_pos (matrixAux_597 ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (matrixExp_4 good g p.1 p.2).trans ?_
  rw [expLog, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds
section Main
variable {A : AGG} (d : ArakDeg A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumFieldPrimesPlaceDegData A 𝔽} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω) (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B)
/-- 证明 (0 : ℝ) < finrank ℚ 𝔽。 -/ theorem finrankStrictBound_4 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))
include parAux_2 in
/-- 改写后证明parAux_2.st.e的等式。 -/ theorem evalDistinctEq_23 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    parAux_2.st.e ι (S.map (mvPolyFractionRing g)) = AGG.ratIm (matrixAux_597 ω g) (parAux_2.st.e ι S) := by
  rw [parAux_2.st.map, matrixOfApplyEq ω parAux_2.b_eq]
include d good parAux_2 in
/-- 逐步推得维数的比较关系。 -/ theorem degBoundAux_16 {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.StepGen S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, varLocalHeight (g k i) ≤ c) :
    d.deg (parAux_2.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + logFinrank_2 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (parAux_2.st.e ι (S.map (mvPolyFractionRing g))) / finrank ℚ 𝔽 := by
  have hD := finrankStrictBound_4 (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (mvPolyFractionRing g) : B.M.Sub ι) = S := SMS.Sub.aEqB fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := parAux_2.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := parAux_2.word ι S hS
  have h := d.ratIm (matrixAux_597 ω g) X hX (injectiveMatrix_16 ω hg)
  rw [← evalDistinctEq_23 parAux_2] at h
  have hUnfoldE := WordComm.valNonneg29 (matrixAux_597 ω g) hX
  have hlg : FMS.rank X ≤ m * D := by
    refine (FMS.strictrank.monotone le_top).trans_eq ?_
    rw [FMS.rankmass, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hLogNonneg : 0 ≤ Real.log (maxAbs (matrixAux_597 ω g)) := Real.log_natCast_nonneg _
  have diffExp := logBd122 good g c hc
  have hmgAux := cardBd11 (matrixAux_597 ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hmgAux
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have hprodA : FMS.rank X * Real.log (maxAbs (matrixAux_597 ω g)) ≤ m * D * (c + 8 * s + logRootDiscr 𝔽) := mul_le_mul hlg diffExp hLogNonneg (by positivity)
  have hMLeD : 0 ≤ m * D := by positivity
  have hAddEqAddMul_2 : logCost (matrixAux_597 ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact hmgAux.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) hMLeD)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold logFinrank_2
  nlinarith
include d good parAux_2 in
/-- 给出 degFinrank_3 的逐点定义。 -/ def degFinrank_3 : NumFieldDegSubDegData d B where
  deg S := d.deg (parAux_2.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := summRankNe parAux_2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (parAux_2.word _ S hS)) (Nat.cast_nonneg _)
  dirSubmodules S S' hS hS' := by
    rw [directSumSubmodsEqEquiv parAux_2.st, d.reindex _ _ (AGG.smsSubmodules (parAux_2.word _ S hS) (parAux_2.word _ S' hS')),
      d.directSum _ _ (parAux_2.word _ S hS) (parAux_2.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [prodCongrEq_3 parAux_2.st, d.reindex _ _ (parAux_2.word _ S hS)]
  act g := fun S hS => by
    rw [parAux_2.act, d.act _ _ (parAux_2.word _ S hS)]
  evalNe g S hS hg := by
    have hD := finrankStrictBound_4 (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.ratIm (matrixAux_109 (Fin (finrank ℚ 𝔽)) g) (parAux_2.st.e _ S) (parAux_2.word _ S hS) (injectiveMulVec_6 hg)
    rw [← evalDistinctEq_9 parAux_2.st, leAntisymmSupLeEq_3, cardEq_50, finrankEq_98 parAux_2, parAux_2.st.logAbs, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := finrankStrictBound_4 (𝔽 := 𝔽)
    have hX := parAux_2.word _ S hS
    have h := d.cut _ (AGG.sub16 (reindexMat ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, equivEq_11, finrankEq_98 parAux_2, ← comapSubmodEqFlat parAux_2.st, ← elimEq_81 parAux_2.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  matrixSub_7 g S c hS hg hc := degBoundAux_16 d good parAux_2 g S c hS hg hc
  hDegEq U hU := by
    rw [parAux_2.zEqW, MatCalculus.subEqDeg d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(finrankStrictBound_4 (𝔽 := 𝔽)).ne']
end Main
end StableProdCongrApplyTheory
/-- 由 _A 推出 NumFieldBasisCond_13。 -/ theorem goodDegFinrank : NumFieldBasisCond_13 := fun _A d goodPar _ _ _ω _B good parAux_2 =>
  ⟨StableProdCongrApplyTheory.degFinrank_3 d good parAux_2⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M29525
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical
variable (F : Type) [Field F] [NumberField F]
/-- 用WithLp定义 withLpEuclidean。 -/ abbrev withLpEuclidean := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)
/-- 用和定义 mvPDvdEval。 -/ def mvPDvdEval (x : mixedSpace F) (ε : ℝ) : F × F →+ withLpEuclidean F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel
/-- 用和式定义 infinitePlaceIsReal_3。 -/ def infinitePlaceIsReal_3 (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re
end Arithmetic.AllDegreesForm
end
end

section -- P.M69040
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 求出 ((Algebra.trace ℚ F x : ℚ) : ℝ) 的等价表达式。 -/ private theorem traceEqWeightedRealParts (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
/-- 改写后证明左端表达式等于 ((Algebra.trace ℚ F (a * b) : ℚ) : ℝ)。 -/ theorem mixedEmbeddingEqTrace (a b : F) :
    infinitePlaceIsReal_3 F (mixedEmbedding F a) (mixedEmbedding F b) = ((Algebra.trace ℚ F (a * b) : ℚ) : ℝ) := by
  rw [traceEqWeightedRealParts, InfinitePlace.sum_eq_sum_add_sum, infinitePlaceIsReal_3]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [InfinitePlace.mult_isReal, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal,
      ← InfinitePlace.embedding_of_isReal_apply w.2 (a * b), map_mul, Complex.ofReal_re]
    push_cast
    ring
  · rw [InfinitePlace.mult_isComplex, mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex, map_mul]
    push_cast
    ring
/-- 给出 mixedSpaceAux_3 的逐点定义。 -/ private def mixedSpaceAux_3 (u : mixedSpace F) : mixedSpace F →ₗ[ℝ] ℝ where
  toFun := infinitePlaceIsReal_3 F u
  map_add' v v' := by
    simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add, Complex.real_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · ring
    · rw [mul_left_comm, Complex.re_ofReal_mul]
      ring
/-- 求出 infinitePlaceIsReal_3 F (u - u') v 的等价表达式。 -/ private theorem subEq_166 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u - u') v = infinitePlaceIsReal_3 F u v - infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
  ring
/-- 逐点验证 z = 0。 -/ private theorem zEqZero_5 (z : mixedSpace F) (h : ∀ v, infinitePlaceIsReal_3 F z v = 0) : z = 0 := by
  have hz := h (fun w => z.1 w, fun w => (starRingEnd ℂ) (z.2 w))
  simp only [infinitePlaceIsReal_3, Complex.mul_conj, Complex.ofReal_re] at hz
  have h1 : ∀ w ∈ Finset.univ, 0 ≤ z.1 w * z.1 w := fun w _ => mul_self_nonneg _
  have h2 : ∀ w ∈ Finset.univ, 0 ≤ 2 * Complex.normSq (z.2 w) := fun w _ =>
    mul_nonneg zero_le_two (Complex.normSq_nonneg _)
  obtain ⟨hr, hc⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2)).mp hz
  rw [Finset.sum_eq_zero_iff_of_nonneg h1] at hr
  rw [Finset.sum_eq_zero_iff_of_nonneg h2] at hc
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact mul_self_eq_zero.mp (hr w (Finset.mem_univ w))
  · have := hc w (Finset.mem_univ w)
    rw [mul_eq_zero, Complex.normSq_eq_zero] at this
    exact this.resolve_left two_ne_zero
/-- 选取 α 使 mixedEmbedding F α = u。 -/ theorem mixedEmbeddingEqU (u : mixedSpace F)
    (h : ∀ b : 𝓞 F, ∃ m : ℤ, infinitePlaceIsReal_3 F u (mixedEmbedding F (b : F)) = m) :
    ∃ α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F), mixedEmbedding F α = u := by
  set ω := integralBasis F
  choose m hm using fun i => h (RingOfIntegers.basis F i)
  have hnd := traceForm_nondegenerate ℚ F
  set α : F := ∑ i, (m i : ℚ) • (Algebra.traceForm ℚ F).dualBasis hnd ω i
  have hα : ∀ j, Algebra.trace ℚ F (α * ω j) = m j := by
    intro j
    rw [← Algebra.traceForm_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left]
    rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, smul_eq_mul, mul_one]
  have hzeroA : mixedSpaceAux_3 (mixedEmbedding F α - u) = 0 := (latticeBasis F).ext fun i => by
    rw [LinearMap.zero_apply, mixedSpaceAux_3, LinearMap.coe_mk, AddHom.coe_mk, subEq_166,
      latticeBasis_apply, mixedEmbeddingEqTrace, hα, integralBasis_apply, hm i]
    push_cast
    exact sub_self _
  have hIsUnitEqMatrix_2 : mixedEmbedding F α = u := sub_eq_zero.mp <| zEqZero_5 _ fun v => by
    simpa [mixedSpaceAux_3] using LinearMap.congr_fun hzeroA v
  refine ⟨α, ?_, hIsUnitEqMatrix_2⟩
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨n, hn⟩ := h b
  rw [← hIsUnitEqMatrix_2, mixedEmbeddingEqTrace] at hn
  exact ⟨n, by rw [Algebra.traceForm_apply]; exact_mod_cast hn.symm⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M68263
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNRealTheory
/-- 用维数定义 ComputableIrr。 -/ abbrev ComputableIrr (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
open Classical in
/-- 根据条件分段定义 matrixFinrank_3。 -/ def matrixFinrank_3 (ι : Type) : Matrix (ι × ComputableIrr F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x
open Classical in
/-- 根据条件分段定义 matrixFinrank_4。 -/ def matrixFinrank_4 (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × ComputableIrr F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x
/-- 给出 matrixAux_198 的逐点定义。 -/ def matrixAux_198 {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × ComputableIrr F) (ι × ComputableIrr F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 求出 ∑ p, ω.repr (e p).1 q * e.repr v p 的等价表达式。 -/ private theorem reprEq_21 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 求出 ∑ p, ω.repr (e p).2 q * e.repr v p 的等价表达式。 -/ private theorem reprEq_17 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 求出 ∑ r, e.repr (ω r, 0) p * ω.repr x r 的等价表达式。 -/ private theorem reprEq_24 (x : 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 求出 ∑ r, e.repr (0, ω r) p * ω.repr x r 的等价表达式。 -/ private theorem reprEq_23 (x : 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 改写后证明左端表达式等于 e.repr v p。 -/ private theorem reprEq_12 (v : 𝓞 F × 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [reprEq_24, reprEq_23, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
/-- 求出 ∑ p', e.repr (c • e p') p * e.repr v p' 的等价表达式。 -/ private theorem reprEq_9 (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : ComputableIrr F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 利用外延性证明积的等式。 -/ theorem matrixFinrankEqOne [DecidableEq ι] : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      reprEq_21, reprEq_17, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]
/-- 利用外延性证明积的等式。 -/ theorem matrixFinrankEqOne_2 [DecidableEq ι] : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    reprEq_12, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]
/-- 利用外延性证明左端表达式等于 matrixAux_198 e t * matrixFinrank_3 ω e ι。 -/ theorem matrixFinrankEqMatrix (t : Matrix κ ι (𝓞 F)) :
    matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t) = matrixAux_198 e t * matrixFinrank_3 ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [matrixFinrank_3, matrixAux_198, funcGtCardEq, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, reprEq_24, reprEq_23, reprEq_9, -Fintype.sum_sum_type]
omit [Fintype ι] [Fintype κ] in
/-- 求出 funcGtCardEq ω (matZ (𝓞 F) t) 的等价表达式。 -/
theorem matrixEq_192 (t : Matrix κ ι ℤ) : funcGtCardEq ω (matZ (𝓞 F) t) = matrixAux_109 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [funcGtCardEq, matZ, matrixAux_109, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all
omit [Fintype ι] [Fintype κ] in
/-- 求出 matrixAux_198 e (matZ (𝓞 F) t) 的等价表达式。 -/
theorem matrixEq_228 (t : Matrix κ ι ℤ) : matrixAux_198 e (matZ (𝓞 F) t) = matrixAux_109 (ComputableIrr F) t := by
  ext k i
  simp only [matrixAux_198, matZ, matrixAux_109, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all
/-- 逐点验证 (matrixAux_198 e g).mulVec 的单射性。 -/ theorem injectiveMatrix_18 {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_198 e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : matrixAux_198 e g = matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω g) 0 0 (funcGtCardEq ω g) * matrixFinrank_4 ω e ι := by
    rw [matrixFinrankEqMatrix, Matrix.mul_assoc, matrixFinrankEqOne_2, Matrix.mul_one]
  have hR : Function.Injective (funcGtCardEq ω g).mulVec := StableProdCongrApplyTheory.injectiveMatrix_16 ω hg
  have hB : Function.Injective (Matrix.fromBlocks (funcGtCardEq ω g) 0 0 (funcGtCardEq ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (matrixFinrank_3 ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne] using congrArg (matrixFinrank_4 ω e κ).mulVec h
  have hC' : Function.Injective (matrixFinrank_4 ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne_2] using congrArg (matrixFinrank_3 ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))
omit [Fintype ι] [Fintype κ] in
/-- 给出 |(matrixAux_198 e t k i : ℝ)| 的上界。 -/ theorem matrixExp (he : ReprExpCond e) (t : Matrix κ ι (𝓞 F)) (k : κ × ComputableIrr F) (i : ι × ComputableIrr F) :
    |(matrixAux_198 e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _
end BasisENNRealTheory
end Arithmetic.AllDegreesForm
end
end

section -- P.M33788
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open APF SMS
section flatAux_17
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}
omit [Fintype n] in
/-- 分情况证明 matrixAux_109 n t = mat307 n t。 -/ theorem matrixEq_281 (t : Matrix κ ι R) : matrixAux_109 n t = mat307 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixAux_109, mat307, h]
  · simp [matrixAux_109, mat307, h, Ne.symm h]
omit [Fintype n] in
/-- 求出 mat307 n t 的等价表达式。 -/ theorem matrixEq_724 (t : Matrix κ ι R) :
    mat307 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [mat307, Matrix.kroneckerMap_apply]
  · simp [mat307, Matrix.kroneckerMap_apply, h, Ne.symm h]
/-- 改写后证明 mat307 n (s * t) = mat307 n s * mat307 n t。 -/ theorem matrixEq_793 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    mat307 n (s * t) = mat307 n s * mat307 n t := by
  rw [matrixEq_724, matrixEq_724, matrixEq_724, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
omit [Fintype n] in
/-- 改写后证明 mat307 n (1 : Matrix ι ι R) = 1。 -/ theorem matrixEqOne_81 [DecidableEq ι] : mat307 n (1 : Matrix ι ι R) = 1 := by
  rw [matrixEq_724, Matrix.one_kronecker_one]
/-- 改写后证明 mat307 n s * mat307 n t = 1。 -/ theorem matrixEqOne_47 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    mat307 n s * mat307 n t = 1 := by
  rw [← matrixEq_793, h, matrixEqOne_81]
end flatAux_17
section Flat
variable {R : Type} [CommRing R] {M : SMS R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 以 flat.symm (U.pow (Unit × n)) 定义此量。 -/
def subAux_106 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.exSubalgAlgIndep n).Sub Unit := flat.symm (U.pow (Unit × n))
/-- 求出 flat ((subAux_106 n U).pow ι) 的等价表达式。 -/ theorem flatEq_9 (U : M.Sub Unit) : flat ((subAux_106 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => flatIffElim.trans <| (Sub.evalSm3 (M := M.exSubalgAlgIndep n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (flatIff (B := U.pow (Unit × n))).trans Sub.evalSm3).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.evalSm3.symm
/-- 求出 flat (A.directSum B) 的等价表达式。 -/ theorem flatEq_4 (A : (M.exSubalgAlgIndep n).Sub ι) (B : (M.exSubalgAlgIndep n).Sub κ) :
    flat (A.directSum B) = ((flat A).directSum (flat B)).comap (selA R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => flatIffElim.trans <| (Sub.dirIffInl (M := M.exSubalgAlgIndep n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.comapSmIff2.trans Sub.dirIffInl)
omit [Fintype ι] in
/-- 改写后证明 selA R e.symm * selA R e = 1。 -/ theorem selEqOne [DecidableEq ι] (e : κ ≃ ι) : selA R e.symm * selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]
end Flat
end Arithmetic.AllDegreesForm
end

section -- P.M31448
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]
/-- 求出 funcGtCardEq b (matZ S t) 的等价表达式。 -/ theorem matrixOfApplyEq_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t : Matrix κ ι ℤ) :
    funcGtCardEq b (matZ S t) = matZ R (matrixAux_109 n t) := by
  ext k i
  simp only [funcGtCardEq, matrixAux_109, matZ, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp
/-- 求出 funcGtCardEq b (t * s) 的等价表达式。 -/ theorem mulEq_348 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : funcGtCardEq b (t * s) = funcGtCardEq b t * funcGtCardEq b s := by
  ext k i
  simp only [funcGtCardEq, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply, Fintype.sum_prod_type]
/-- 求出 funcGtCardEq b (t + t') 的等价表达式。 -/ theorem addEq_293 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t t' : Matrix κ ι S) :
    funcGtCardEq b (t + t') = funcGtCardEq b t + funcGtCardEq b t' := by
  ext k i
  simp [funcGtCardEq]
omit [Fintype n] in
/-- 求出 matrixAux_109 n (selA ℤ f) 的等价表达式。 -/ theorem selAux (f : κ → ι) : matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, selA, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]
omit [Fintype n] in
/-- 分情况证明左端表达式等于 q • (1 : Matrix (ι × n) (ι × n) ℤ)。 -/
theorem matrixEq_357 [DecidableEq ι] (q : ℤ) : matrixAux_109 n (q • (1 : Matrix ι ι ℤ)) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']
/-- 改写后证明 b.repr (y : 𝔽) i = (ω.repr y i : ℚ)。 -/ private theorem reprEq_25 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
/-- 求出 funcGtCardEq b (mvPolyFractionRing t) 的等价表达式。 -/ theorem matrixOfApplyEq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardEq b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext k i
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← reprEq_25 b_eq]
  rfl
end Arithmetic.AllDegreesForm
end
end

section -- P.M98617
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNRealTheory
/-- 求出 (X.comap a).directSum (X'.comap a') 的等价表达式。 -/
private theorem comapSubmodEqSubmodSystem_2 {R : Type} [CommRing R] {M : SMS.{0} R} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ) (X' : M.Sub κ') :
    (X.comap a).directSum (X'.comap a') = SMS.Sub.comap (Matrix.fromBlocks a 0 0 a') (X.directSum X') := SMS.Sub.ext fun x => by
    simp only [SMS.Sub.dirIffInl, SMS.Sub.sysActIff, arEqElim2, arEqZero, add_zero, zero_add]
    rfl
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 用AGG.ratIm定义 subAux_51。 -/ def subAux_51 (S : B.M.Sub ι) : A.M.Sub (ι × ComputableIrr F) :=
  AGG.ratIm (matrixFinrank_3 ω e ι) (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S))
omit [Fintype κ] in
/-- 改写后证明SMS.Sub.comap的等式。 -/ private theorem submodSystemEqBot_3 :
    SMS.Sub.comap (matZ ℚ (matrixFinrank_3 ω e ι)) (⊥ : A.M.Sub (ι × ComputableIrr F)) = ⊥ := by
  classical
  exact SMS.Sub.comapSmEqBot (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8])
omit [Fintype κ] in
/-- 改写后证明SMS.Sub.map的等式。 -/ private theorem submodSystemEq_30 (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SMS.Sub.map (matZ ℚ (matrixFinrank_3 ω e ι)) Z = SMS.Sub.comap (matZ ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SMS.Sub.comapSmE (by rw [← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8])
    (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8]) Z
/-- 求出 AGG.dirSp (AGG.ratIm t X) (AGG.ratIm t X) 的等价表达式。 -/
private theorem evalDistinctEq_13 {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    AGG.dirSp (AGG.ratIm t X) (AGG.ratIm t X) = AGG.ratIm (Matrix.fromBlocks t 0 0 t) (AGG.dirSp X X) := by
  dsimp only [AGG.dirSp, AGG.ratIm]
  rw [MatCalculus.mat140, SMS.Sub.dirSubmodules6]
/-- 改写后证明subAux_51的等式。 -/ theorem subEqEvalDistinct (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (mvPolyFractionRing t) : B.M.Sub κ) = AGG.ratIm (matrixAux_198 e t) (subAux_51 parAux_2 e S) := by
  unfold subAux_51
  rw [parAux_2.st.map, StableProdCongrApplyTheory.matrixOfApplyEq ω parAux_2.b_eq, ← MatCalculus.evalNeE, ← matrixFinrankEqMatrix, MatCalculus.evalNeE]
  exact congrArg _ (evalDistinctEq_13 _ _)
/-- 改写后证明subAux_51的等式。 -/ theorem matrixEqEvalDistinct_2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (matZ F t) : B.M.Sub κ) = AGG.ratIm (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) := by
  have h : (matZ F t : Matrix κ ι F) = mvPolyFractionRing (matZ (𝓞 F) t) := by ext; simp [mvPolyFractionRing, matZ]
  rw [h, subEqEvalDistinct, matrixEq_228]
/-- 改写后证明subAux_51的等式。 -/ theorem matrixEqProdCongr (f : ι ≃ κ) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (reindexMat F f) : B.M.Sub κ) = AGG.reindexSp (f.prodCongr (Equiv.refl (ComputableIrr F))) (subAux_51 parAux_2 e S) := by
  rw [← StableProdCongrApplyTheory.applyCastEq, matrixEqEvalDistinct_2, StableProdCongrApplyTheory.prodCongrEq, AGG.ratIm, StableProdCongrApplyTheory.applyCastEq]
/-- 逐步推得subAux_51的等式。 -/ theorem comapSubmodEqSubmodSystem (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    subAux_51 parAux_2 e (S.comap (matZ F t) : B.M.Sub ι) = SMS.Sub.comap (matZ ℚ (matrixAux_109 (ComputableIrr F) t)) (subAux_51 parAux_2 e S) := by
  classical
  have hV := matrixFinrankEqMatrix ω e (matZ (𝓞 F) t)
  rw [matrixEq_192, matrixEq_228] at hV
  have hN : Matrix.fromBlocks (matrixAux_109 (Fin (finrank ℚ F)) t) 0 0 (matrixAux_109 (Fin (finrank ℚ F)) t) *
      matrixFinrank_4 ω e ι = matrixFinrank_4 ω e κ * matrixAux_109 (ComputableIrr F) t := by
    calc _ = matrixFinrank_4 ω e κ * (matrixFinrank_3 ω e κ * Matrix.fromBlocks (matrixAux_109 (Fin (finrank ℚ F)) t) 0 0
            (matrixAux_109 (Fin (finrank ℚ F)) t)) * matrixFinrank_4 ω e ι := by
          rw [← Matrix.mul_assoc, matrixFinrankEqOne, Matrix.one_mul]
      _ = matrixFinrank_4 ω e κ * matrixAux_109 (ComputableIrr F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, matrixFinrankEqOne_2, Matrix.mul_one]
  unfold subAux_51
  dsimp only [AGG.dirSp, AGG.ratIm]
  rw [parAux_2.st.comap, StableProdCongrApplyTheory.matrixOfApplyEq_2, comapSubmodEqSubmodSystem_2, ← MatCalculus.mat140, submodSystemEq_30,
    submodSystemEq_30, SMS.Sub.comapEqV, SMS.Sub.comapEqV, ← MatCalculus.cast3, ← MatCalculus.cast3, hN]
/-- 改写后证明下确界的等式。 -/ theorem submodSystemEqMatrix (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) = AGG.restrictedKernel (matrixAux_198 e t) (subAux_51 parAux_2 e S) := by
  have hX : parAux_2.st.e ι (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) = AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S) := by
    rw [map_inf, parAux_2.st.comap, map_bot, StableProdCongrApplyTheory.matrixOfApplyEq ω parAux_2.b_eq]
    rfl
  have hZImpl : AGG.dirSp (AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S)) (AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S)) =
      AGG.restrictedKernel (matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t))
        (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S)) := by
    dsimp only [AGG.dirSp, AGG.restrictedKernel]
    rw [MatCalculus.cast3, ← SMS.Sub.comapEqV, submodSystemEqBot_3, MatCalculus.mat140, MatCalculus.dirEqComap2]
  unfold subAux_51
  rw [hX, hZImpl, matrixFinrankEqMatrix, MatCalculus.evalNe4]
/-- 求出 FMS.rank (subAux_51 parAux_2 e S) 的等价表达式。 -/
theorem finrankEq_10 (S : B.M.Sub ι) : FMS.rank (subAux_51 parAux_2 e S) = 2 * (finrank ℚ F : ℝ) * FMS.rank S := by
  have h := FMS.rankMapKer (matZ ℚ (matrixFinrank_3 ω e ι)) (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S))
  rw [submodSystemEqBot_3, inf_bot_eq, FMS.rank_bot, add_zero, FMS.rank_directSum, parAux_2.st.logAbs, Fintype.card_fin] at h
  rw [subAux_51, AGG.ratIm, ← h]
  ring
/-- 证明 A.StepGen (subAux_51 parAux_2 e S)。 -/ theorem wordAux_2 {S : B.M.Sub ι} (hS : B.StepGen S) : A.StepGen (subAux_51 parAux_2 e S) :=
  AGG.sub16 _ (AGG.smsSubmodules (parAux_2.word ι S hS) (parAux_2.word ι S hS))
end BasisENNRealTheory
end Arithmetic.AllDegreesForm
end
end

section -- P.M61894
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNRealTheory
section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type} [Fintype ι]
  [Fintype ι']
/-- 改写后证明arAct的等式。 -/ private theorem arithmeticActionEq_95 (f : ι → ι') (y : ι' × ComputableIrr F → W) (a : ι × Fin (finrank ℚ F)) :
    arAct W (matZ ℚ (matrixFinrank_4 ω e ι')) y (Sum.inl (f a.1, a.2)) = arAct W (matZ ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [arEqSum, matZ, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp
/-- 改写后证明arAct的等式。 -/ private theorem arithmeticActionEq_93 (f : ι → ι') (y : ι' × ComputableIrr F → W) (a : ι × Fin (finrank ℚ F)) :
    arAct W (matZ ℚ (matrixFinrank_4 ω e ι')) y (Sum.inr (f a.1, a.2)) = arAct W (matZ ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [arEqSum, matZ, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp
/-- 改写后证明SMS.Sub.map的等式。 -/ private theorem submodSystemEq_34 {M : SMS.{0} ℚ} (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SMS.Sub.map (matZ ℚ (matrixFinrank_3 ω e ι)) Z = SMS.Sub.comap (matZ ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SMS.Sub.comapSmE (by rw [← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8])
    (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8]) Z
end Helpers
/-- 逐点验证 (fun _ : Unit => arAct M.W t z k) ∈ U.1。 -/
private theorem arithmeticActionMembership_15 {M : SMS.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit) (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) : (fun _ : Unit => arAct M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => arAct M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [arEqSum, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 改写后证明subAux_51的等式。 -/ theorem directSumSubmodsEqEquiv_2 (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    subAux_51 parAux_2 e (S.directSum S' : B.M.Sub (ι ⊕ κ)) =
      AGG.reindexSp (Equiv.sumProdDistrib ι κ (ComputableIrr F)).symm (AGG.dirSp (subAux_51 parAux_2 e S) (subAux_51 parAux_2 e S')) := by
  unfold subAux_51
  rw [StableProdCongrApplyTheory.directSumSubmodsEqEquiv parAux_2.st]
  dsimp only [AGG.ratIm, AGG.dirSp]
  rw [submodSystemEq_34, submodSystemEq_34, submodSystemEq_34]
  refine SMS.Sub.aEqB fun y => ?_
  rw [MatCalculus.iffSub, SMS.Sub.dirIffInl, SMS.Sub.sysActIff, SMS.Sub.sysActIff, SMS.Sub.sysActIff, SMS.Sub.dirIffInl,
    SMS.Sub.dirIffInl, SMS.Sub.dirIffInl, MatCalculus.iffSub, MatCalculus.iffSub, SMS.Sub.dirIffInl, SMS.Sub.dirIffInl]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    arithmeticActionEq_95 ω e (Sum.inl : ι → ι ⊕ κ), arithmeticActionEq_95 ω e (Sum.inr : κ → ι ⊕ κ),
    arithmeticActionEq_93 ω e (Sum.inl : ι → ι ⊕ κ), arithmeticActionEq_93 ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm
/-- 改写后证明左端表达式等于 (A.act.hom g).app _ (subAux_51 parAux_2 e S)。 -/ theorem actEq_8 (g : renamingGroup MAI) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (subAux_51 parAux_2 e S) := by
  unfold subAux_51
  rw [parAux_2.act, ← WordComm.app23]
  exact ((A.act.hom g).app_map _ _).symm
/-- 改写后证明subAux_51的等式。 -/ theorem submodSystemEq_25 (U : A.M.Sub Unit) : subAux_51 parAux_2 e (B.ext U) = SMS.Sub.pi fun _ : ComputableIrr F => U := by
  classical
  unfold subAux_51
  rw [parAux_2.zEqW]
  dsimp only [AGG.ratIm, AGG.dirSp]
  rw [submodSystemEq_34]
  refine SMS.Sub.aEqB fun y => ?_
  rw [SMS.Sub.sysActIff, SMS.Sub.dirIffInl, SMS.Sub.smsIff, SMS.Sub.smsIff, SMS.Sub.smsIff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => arAct A.M.W (matZ ℚ (matrixFinrank_4 ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : arAct A.M.W (matZ ℚ (matrixFinrank_3 ω e Unit)) (arAct A.M.W (matZ ℚ (matrixFinrank_4 ω e Unit)) y) = y := by
      rw [arAct4, ← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8, arEqEval]
    rw [← hy]
    exact arithmeticActionMembership_15 U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => arithmeticActionMembership_15 U _ y hz (Sum.inl ((), q)), fun q => arithmeticActionMembership_15 U _ y hz (Sum.inr ((), q))⟩
end BasisENNRealTheory
end Arithmetic.AllDegreesForm
end
end

section -- P.M28226
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNRealTheory
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
omit parAux_2 in
/-- 给出 Real.log (maxAbs (matrixAux_198 e g)) 的上界。 -/ theorem logBound_319 (he : ReprExpCond e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, varLocalHeight (g k i) ≤ c) : Real.log (maxAbs (matrixAux_198 e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have hNeA : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (StableProdCongrApplyTheory.valueNonneg_84 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × ComputableIrr F) × (ι × ComputableIrr F) => (matrixAux_198 e g p.1 p.2).natAbs)
  rw [maxAbs, hp]
  rcases Nat.eq_zero_or_pos (matrixAux_198 e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (matrixExp e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (varLocalHeight (g p.1.1 p.2.1)) := by
    rw [varLocalHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le
/-- 逐步推得维数的比较关系。 -/ theorem degBoundAux_9 (d : ArakDeg A) (he : ReprExpCond e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.StepGen S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, varLocalHeight (g k i) ≤ c) : d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (mvPolyFractionRing g) : B.M.Sub ι) = S := SMS.Sub.aEqB fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := subAux_51 parAux_2 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := wordAux_2 parAux_2 e hS
  have h := d.ratIm (matrixAux_198 e g) Y hY (injectiveMatrix_18 e hg)
  rw [← subEqEvalDistinct parAux_2 e g S] at h
  have hUnfoldE := WordComm.valNonneg29 (matrixAux_198 e g) hY
  have hlg : FMS.rank Y ≤ m * (D + D) := by
    refine (FMS.strictrank.monotone le_top).trans_eq ?_
    rw [FMS.rankmass, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (StableProdCongrApplyTheory.valueNonneg_84 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hLogNonneg : 0 ≤ Real.log (maxAbs (matrixAux_198 e g)) := Real.log_natCast_nonneg _
  have diffExp := logBound_319 e he g c hc
  have hmgAux := StableProdCongrApplyTheory.cardBd11 (matrixAux_198 e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at hmgAux
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hOneLeLogDiscr : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have hprodA : FMS.rank Y * Real.log (maxAbs (matrixAux_198 e g)) ≤ m * (D + D) * (c + 8 * s) := mul_le_mul hlg diffExp hLogNonneg (by positivity)
  have hMLeD : 0 ≤ m * (D + D) := by positivity
  have hAddEqAddMul_2 : logCost (matrixAux_198 e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    hmgAux.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) hMLeD)
  have hr := StableProdCongrApplyTheory.valueNonneg_48 F
  have hr' : 0 ≤ m * (D + D) * logRootDiscr F := mul_nonneg hMLeD hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold logFinrank_2
  nlinarith
end BasisENNRealTheory
end Arithmetic.AllDegreesForm
end
end

section -- P.M86798
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNRealTheory
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 改写后证明积的等式。 -/ theorem matrixEqMul_32 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.localReal ℓ (matrixAux_198 e t) (subAux_51 parAux_2 e S) = 2 * A.localReal ℓ (funcGtCardEq ω t) (parAux_2.st.e ι S) := by
  classical
  have hV : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := matrixFinrankEqOne ω e
  have hV' : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := matrixFinrankEqOne_2 ω e
  have hVLeK : matrixFinrank_4 ω e κ * matrixFinrank_3 ω e κ = 1 := matrixFinrankEqOne ω e
  have hPowLePowLeftEq : matZ ℚ (matrixFinrank_4 ω e ι) * matZ ℚ (matrixFinrank_3 ω e ι) = 1 := by
    rw [← MatCalculus.cast3, hV, MatCalculus.one8]
  have hMatrixFinrankEq : matZ ℚ (matrixFinrank_3 ω e ι) * matZ ℚ (matrixFinrank_4 ω e ι) = 1 := by
    rw [← MatCalculus.cast3, hV', MatCalculus.one8]
  have hMatrixFinrankEq_2 : matZ ℚ (matrixFinrank_4 ω e κ) * matZ ℚ (matrixFinrank_3 ω e κ) = 1 := by
    rw [← MatCalculus.cast3, hVLeK, MatCalculus.one8]
  have hc := matrixFinrankEqMatrix ω e t
  set Z := AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S)
  have ha := AGG.relEqEvalNe ℓ (matrixAux_198 e t) (matrixFinrank_3 ω e ι) Z
  have hb := AGG.relEqEvalNe ℓ (matrixFinrank_3 ω e κ) (Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t)) Z
  rw [AGG.localImInverse ℓ hV, add_zero] at ha
  rw [AGG.localImInverse ℓ hVLeK, zero_add] at hb
  have hkbAux : AGG.restrictedKernel (matrixFinrank_3 ω e κ) (AGG.ratIm (Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t)) Z) = ⊥ := by
    rw [AGG.restrictedKernel, SMS.Sub.comapSmEqBot hMatrixFinrankEq_2, inf_bot_eq]
  rw [hkbAux, AGG.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hc] at hb
  have hka : AGG.restrictedKernel (matrixAux_198 e t) (AGG.ratIm (matrixFinrank_3 ω e ι) Z) =
      AGG.ratIm (matrixFinrank_3 ω e ι) (AGG.restrictedKernel (matrixAux_198 e t * matrixFinrank_3 ω e ι) Z) := by
    rw [AGG.ratIm, AGG.ratIm, SMS.Sub.comapSmE hMatrixFinrankEq hPowLePowLeftEq, SMS.Sub.comapSmE hMatrixFinrankEq hPowLePowLeftEq, AGG.restrictedKernel, AGG.restrictedKernel,
      SMS.Sub.comapSmId3, SMS.Sub.comapEqV, MatCalculus.cast3, Matrix.mul_assoc, hMatrixFinrankEq, Matrix.mul_one]
  rw [hka, AGG.grpOver3 ℓ hV, (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, add_zero] at ha
  show A.localReal ℓ (matrixAux_198 e t) (AGG.ratIm (matrixFinrank_3 ω e ι) Z) = _
  rw [← ha, hb, AGG.localDiagonal, two_mul]
/-- 改写后证明左端表达式等于 2 * finrank ℚ F * B.localReal ℓ t S。 -/ theorem matrixEqFinrank_3 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.localReal ℓ (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) = 2 * finrank ℚ F * B.localReal ℓ t S := by
  have h := matrixEqMul_32 parAux_2 e ℓ (matZ (𝓞 F) t) S
  rw [matrixEq_228, matrixEq_192, ← parAux_2.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]
omit parAux_2 e in
/-- 改写后证明维数的比较关系。 -/ theorem primesMatrix_4 (rkEqSm : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S = A.localReal ℓ (funcGtCardEq ω t) (rkEqSm.st.e ι S) := by
  have hp := (rkEqSm.pow ℓ).rel (B.grpOver ℓ (S.map (mvPolyFractionRing t))) (B.op ℓ t (B.grpOver ℓ S))
  rw [Fintype.card_fin, rkEqSm.hGrpOverEq_5, rkEqSm.e_op, rkEqSm.hGrpOverEq_5, rkEqSm.st.map, StableProdCongrApplyTheory.matrixOfApplyEq ω rkEqSm.b_eq] at hp
  exact hp
end BasisENNRealTheory
end Arithmetic.AllDegreesForm
end
end

section -- P.M68079
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
section mapInf
variable {n ι κ : Type} [Fintype n] [DecidableEq n]
/-- 求出 funcGtCardEq b (selA 𝔽 f) 的等价表达式。 -/ private theorem selAux_5 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    funcGtCardEq b (selA 𝔽 f) = selA ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [funcGtCardEq, selA, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]
end mapInf
namespace ClosedSubMatrixActData
variable {T T' : CSys} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明 T'.IsPure S ↔ T.IsPure (h.e ι S)。 -/ theorem iffUnfoldClosed (S : T'.Sub ι) : T'.IsPure S ↔ T.IsPure (h.e ι S) := by
  unfold CSys.IsPure
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.rkEqSm, ← h.rkEqSm, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]
/-- 求出 T.locRank (h.e ι S) 的等价表达式。 -/ theorem cardEq_69 (S : T'.Sub ι) : T.locRank (h.e ι S) = Fintype.card n * T'.locRank S := by
  unfold CSys.locRank
  rw [← h.o ι, ← h.rkEqSm, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]
include h in
/-- 改写后证明 T'.SMSSub ℓ。 -/ theorem sgProd {ℓ : ℕ} (hT : T.SMSSub ℓ) : T'.SMSSub ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrixEq_357, h.rkEqSm]
  exact hT _ ((h.mem S).1 hS) q hq
/-- 求出 h.e (ι ⊕ κ) (S.directSum S') 的等价表达式。 -/ theorem directSumSubmodsEqEquiv (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum S') = (h.e ι S).comap (selA ℤ (Prod.map Sum.inl (id : n → n))) ⊓ (h.e κ S').comap (selA ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [SMS.Sub.dirEqComap, (h.e _).map_inf, h.comap, h.comap, selAux, selAux]
/-- 化简后得到 h.e Unit T'.o = T.o.pow (Unit × n)。 -/ theorem submodSystemSubEq_3 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [SMS.Sub.nId] using h.o Unit
end ClosedSubMatrixActData
namespace BasisBddLatticeHomSubActData
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : FMS.{0} ℚ}
  {N : FMS.{0} 𝔽} (st : BasisBddLatticeHomSubActData b M N) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 求出 st.e (ι ⊕ κ) (S.directSum S') 的等价表达式。 -/ theorem directSumSubmodsEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') = (st.e ι S).comap (selA ℚ (Prod.map Sum.inl (id : n → n))) ⊓ (st.e κ S').comap (selA ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [SMS.Sub.dirEqComap, map_inf, st.comap, st.comap, selAux_5, selAux_5]
/-- 求出 st.e κ (S.map (matZ 𝔽 t)) 的等价表达式。 -/ theorem evalDistinctEq_9 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matZ 𝔽 t)) = (st.e ι S).map (matZ ℚ (matrixAux_109 n t)) := by
  rw [st.map, matrixOfApplyEq_2]
/-- 求出 st.e ι (S.comap (matZ 𝔽 t)) 的等价表达式。 -/ theorem comapSubmodEq_49 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap (matZ 𝔽 t)) = (st.e κ S).comap (matZ ℚ (matrixAux_109 n t)) := by
  rw [st.comap, matrixOfApplyEq_2]
end BasisBddLatticeHomSubActData
/-- 利用外延性证明 S.map (a • (1 : Matrix ι ι K)) = S。 -/ theorem matrixEqS_2 {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [SMS.Sub.arAct14, arAct22, arActEqMap, Submodule.map_smul _ _ _ ha, Submodule.map_id]
end Arithmetic.AllDegreesForm
end
end

section -- P.M09692
noncomputable section
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]
/-- 用矩阵定义 matrixFinrank_5。 -/ def matrixFinrank_5 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) : Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)
/-- 给出 matrixFinrank_6 的逐点定义。 -/ def matrixFinrank_6 (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K := Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)
variable (P : ℕ) [Fact P.Prime] [CharP K P]
include P in
/-- 改写后证明 RingHom.ker τ ≠ ⊥。 -/ private theorem ringHomNeBot (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)
/-- 证明 (RingHom.ker τ).IsMaximal。 -/ private theorem ringHomKer_11 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) : (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ
/-- 证明 (𝓞 𝔽 ⧸ RingHom.ker τ) 的有限性。 -/ private theorem ringHomKer_18 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) : Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ
omit [NumberField 𝔽] [Fact P.Prime] in
/-- 改写后证明 CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P。 -/ private theorem charPRingHom (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]
/-- 选取 f 使 0 < f。 -/ theorem cardEqPow_4 (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f := by
  have := ringHomKer_11 (ringHomNeBot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := ringHomKer_18 (ringHomNeBot P τ)
  have := charPRingHom P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩
/-- 选取 c 使 τ c ^ P ^ i ≠ τ c ^ P ^ j。 -/ theorem powDistinct_2 (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {i j : ℕ}
    (hi : i < f) (hj : j < f) (hij : i ≠ j) : ∃ c, τ c ^ P ^ i ≠ τ c ^ P ^ j := by
  by_contra! h
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (fun c => (h c).symm) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have := ringHomKer_11 (ringHomNeBot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := ringHomKer_18 (ringHomNeBot P τ)
  have := charPRingHom P τ
  have : ExpChar (𝓞 𝔽 ⧸ RingHom.ker τ) P := ExpChar.prime Fact.out
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  have hR : ∀ x : 𝓞 𝔽 ⧸ RingHom.ker τ, x ^ P ^ (j - i) = x := by
    intro x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (iterateFrobenius (𝓞 𝔽 ⧸ RingHom.ker τ) P i).injective
    apply RingHom.kerLift_injective τ
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le, map_pow, map_pow, RingHom.kerLift_mk]
    exact (h c).symm
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have hNeA := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 𝔽 ⧸ RingHom.ker τ) (Nat.sub_ne_zero_of_lt hlt) hP
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots hNeA).2 (by simp [hR x]))
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.sub_ne_zero_of_lt hlt) hP, Finset.card_univ, ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))
end Arithmetic.AllDegreesForm.PairSubCond
end
end

section -- P.M29877
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 以 Real.exp (8 * (1 + Real.log d) ^ 2) 为上界。 -/ theorem clogLeExp_2 (d : ℕ) (hd : 2 ≤ d) :
    36 * (((d + d : ℕ) : ℝ) ^ (Nat.clog 2 (d + d) + 1) * Real.exp (Real.log (d + d : ℕ) * (1 + Real.log (d + d : ℕ) / 2))) *
      ((d + d : ℕ) : ℝ) ^ (Nat.clog 2 (d + d) + 2) ≤ Real.exp (8 * (1 + Real.log d) ^ 2) := by
  set c := Nat.clog 2 (d + d)
  set L := Real.log ((d + d : ℕ) : ℝ)
  set l := Real.log (d : ℝ)
  set t := Real.log 2
  have hN : (0 : ℝ) < ((d + d : ℕ) : ℝ) := by positivity
  have hdR : (0 : ℝ) < d := by positivity
  have hL : L = t + l := by
    simp only [L, t, l]
    rw [← Real.log_mul (by norm_num) hdR.ne']
    congr 1
    push_cast
    ring
  have ht1Aux := Real.log_two_gt_d9
  have ht2Aux := Real.log_two_lt_d9
  have hl : t ≤ l := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hc : (c : ℝ) * t ≤ t + L := by
    have h1 : 1 < d + d := by omega
    have h : ((2 : ℝ) ^ c.pred) < ((d + d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_pow] at h'
    have h3 : (c : ℝ) ≤ (c.pred : ℝ) + 1 := by
      exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : c ≤ c.pred + 1)
    nlinarith
  have pointsAux_13 : Real.log 36 ≤ 6 * t := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hpowA : ∀ k : ℕ, ((d + d : ℕ) : ℝ) ^ k = Real.exp (k * L) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log hN]
  rw [hpowA, hpowA, ← Real.exp_log (by norm_num : (0 : ℝ) < 36), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have hL0Aux : 0 ≤ L := by rw [hL]; linarith
  have key : t * (2 * c * L) ≤ 2 * L * (t + L) := by nlinarith [mul_le_mul_of_nonneg_right hc hL0Aux]
  rw [hL] at key ⊢
  nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ t), sq_nonneg (l - t), mul_pos (by linarith : (0 : ℝ) < t) (by linarith : (0 : ℝ) < l)]
end Arithmetic.AllDegreesForm
end
end

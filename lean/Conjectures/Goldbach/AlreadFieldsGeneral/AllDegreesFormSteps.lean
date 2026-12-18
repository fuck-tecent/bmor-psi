import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants2
import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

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

/- P.M07516 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (DepCond_2)
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 要求InrD等条件同时成立。 -/
def DepSpecialisesElimCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ),
  (∀ z (s t : InrD dep → ℝ≥0) b, SubgroupEquivLocCond (specialisesElim K z s t b)) ∧
  ∀ {α : Type} (U : α → matrixDep_5 K dep) (x : sm6 α), (∀ i, SubgroupEquivLocCond (U i)) → SubgroupEquivLocCond (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
/-- 要求乘积的上界。 -/
def DepMatrixCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.tiA 50) 10 (K.Q ^ 10) →
  N * (K.affHt a.wittVec4 (G.wt dep s t) - 3 * K.tiA 9 * K.lam * K.J) ≤ A.D y
/-- 要求所需的l存在。 -/
def DepMatrixCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (w : mat2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) w x (K.tiA 60) 100 1 →
  radius x.negShift ≤ K.Q * K.lam → A.logAux_2 a.q a.Λ x ≤ 2 * K.tiA 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.tiA 4 ∧ -(K.tiA 4 * K.J) ≤ A.poly2 a.q a.Λ (x.step l)
/-- 要求Nonempty。 -/
def DepStdCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauDep K dep τ → Nonempty a.DepSubMembershipFinDepData
/-- 要求a.submAux_47。 -/
def DepCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  DepCond_2 s t → K.ssrMvP a.F (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.tiA 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.submAux_47 (y.step l) (specialisesElim K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
/-- 要求real38等条件同时成立。 -/
def DepSubCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : matrixDep_5 K dep) (ϱ real38 : ℝ) (c c' : ℕ), a.submAux_47 T U ϱ c →
  (ϱ ≤ real38 → c ≤ c' → a.submAux_47 T U real38 c') ∧ (a.submAux_47 T' U' real38 c' → c + c' ≤ K.Q ^ 9 →
    a.submAux_47 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.submAux_47 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
/-- 要求A.M.Sub等条件同时成立。 -/
def DepSubCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : sm6 α),
    x.ForAllA (fun i => a.submAux_47 (f i) (U i) ϱ c) → saMvP2 x * (c + 1) ≤ K.Q ^ 9 →
    a.submAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E) (saMvP2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ real38 : ℝ) (c c' : ℕ), a.submAux_47 T U ϱ c → a.submAux_47 T' U real38 c' → c + c' ≤ K.Q ^ 9 →
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60)
/-- 要求APF.Ultralimits.sgEquiv等条件同时成立。 -/
def DepSubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, (∀ (g : APF.Ultralimits.sgEquiv) z s t (l : ℤ), DepCond_2 s t → saMvP (submAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π →
    a.submAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.submAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.SrLam x → a.submAux_47 (V.val x) (V.coordPart x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.submAux_47 (V.val x) (specialisesElim K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
/-- 要求A.StepGen等条件同时成立。 -/
def DepForAllDataCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ x : sm6 (G.DepTight dep (ι → K.C → ℤ)), x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  A.StepGen (x.eval V.val) ∧ -A.idlEqP (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.NatDegreeBoundedDegreeCond_2 a.F ((N : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
/-- 要求求值的上界。 -/
def DepIntegralEqCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : sm6 (G.DepTight dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.natNeEval2 a.q).intE p = 0 → MatrixDepCond K a.q a.Λ a.F ω p → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  A.poly2 a.q p (x.eval V.val) ≤ K.J * cPair (L2F.ofLatEl (x.eval V.val)).negShift (V.x 0 fun β => ω (G.InrD.submatId β)).negShift + K.tiA 3 * K.J
/-- 要求所需的x'存在。 -/
def DepDist : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ t : InrD dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.tiA 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0
section
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : DepPrimesMatrixDepData K dep τ} (V : a.DepSubMembershipFinDepData)
/-- 要求求值的上界。 -/
def DepForAllDataCond_4 : Prop := ∀ z (x : sm6 (G.DepTight dep (ι → K.C → ℤ))), a.UnifDiff z → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q → a.matDep2 z (x.eval V.val) ≤ K.tiA 2 * K.J
/-- 要求x.y恒等式。 -/
def DepCond_12 : Prop := ∀ z (x : G.DepTight dep (ι → K.C → ℤ)), a.UnifDiff z → a.SrLam x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond x.y) → -(K.tiA 2 * K.J) ≤ a.matDep2 z (V.val x)
/-- 要求幂的上界。 -/
def DepSigCond : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.psIdl) (G : ℕ) (g b : ℝ) (s : InrD dep → ℝ≥0), a.UnifDiff z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → normFinrank (u ^ G) = G * normFinrank u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if Arithmetic.G.InrD.submatId β = l then 1 else 0) →
  A.B.indepCondNorm a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.tiA 2 * K.J
/-- 要求求值的上界。 -/
def DepForAllDataCond_3 : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : sm6 (G.DepTight dep (ι → K.C → ℤ))), a.UnifDiff z → a.IntegralEqLogCond_2 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.ForAllA a.SrLam → x'.ForAllA a.SrLam → saMvP2 x + saMvP2 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.InrD.submatId β), γ⟩ ≤ x'.eval V.val →
  A.B.boundCondPrimesLog a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) -
    a.matDep2 z (x.eval V.val) - a.matDep2 0 (x'.eval V.val) + K.tiA 2 * K.J
/-- 要求所需的P存在。 -/
def DepForAllDataCond_2 : Prop := ∀ (𝒲 : List (sm6 (G.DepTight dep (ι → K.C → ℤ)))) (M : A.psIdl), (∀ x ∈ 𝒲, x.ForAllA a.SrLam) → (𝒲.map saMvP2).sum ≤ K.Q → M ≠ 0 →
  normFinrank M ≤ K.Q * K.J → ∀ M' : A.psIdl, M' ≠ 0 → localHeight M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : FilterPrimesPrimes A n P (mat2 dep × K.C), LocU (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |RLat.val (x.eval V.val) -
      RLat.val (x.eval fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E)| ≤ saMvP2 x * (6 / (K.Q : ℝ) ^ 4)
end
/-- 要求DepForAllDataCond_4。 -/
def DepCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_4 V
/-- 要求DepCond_12。 -/
def DepDepCondCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepCond_12 V
/-- 要求DepSigCond。 -/
def ToBlocksCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepSigCond V
/-- 要求DepForAllDataCond_3。 -/
def Liouville : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_3 V
/-- 要求DepForAllDataCond_2。 -/
def NumRk : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_2 V
/-- 要求DepTauDep等条件同时成立。 -/
def OrderReductionHypothesesDepCond : Prop := ∀ {A : SmMask} (T : FinRules) (K : RealDep A T.n) (s : PPM.UFRep) (m : ℕ),
  E.AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 → DepTauDep K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ equivFin2 : List T.V, equivFin2.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ equivFin2) ∧
      ∀ x ∈ E.AtomRulesTh.unifEqRoot T s, x.ForAllA fun i => i.y.1 ∈ equivFin2
/-- 汇集ne、le等数据。 -/
structure DepAdmDepData {A : SmMask} {T : FinRules} {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl)
    (e : T.V → T.ι → ℕ) (m₀ : A.psIdl) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ localHeight m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.PrimrecConstCond l
  adm : ∀ v, a.UnifDiff (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (c v)
  val : ∀ v ∈ equivFin2, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.psIdl) ^ (a.PrimrecConstCond l - e v l) * y v l
/-- 要求所需的m₀存在。 -/
def DepStdCond_2 : Prop := ∀ {A : SmMask} (T : FinRules) {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (Q' : ℕ) (M : A.psIdl)
  (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → equivFin2.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → AdmLogSmallMachineData T Q' K.J a.q M y e → ∃ m₀ c, DepAdmDepData a equivFin2 y e m₀ c
/-- 要求所需的L存在。 -/
def DepOrderReductionHypothesesCond : Prop := ∀ {A : SmMask} (T : FinRules) {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (V : a.DepSubMembershipFinDepData)
  (s : PPM.UFRep) (m Q' : ℕ) (M m₀ : A.psIdl) (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.LamLowDepData → E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → K.Q = 100 * m ^ 3 → M ≠ 0 → NormFinrankDepCond K a.q M →
  AdmLogSmallMachineData T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω) → DepAdmDepData a equivFin2 y e m₀ c → DepForAllDataCond_4 V → DepCond_12 V →
  DepSigCond V → DepForAllDataCond_3 V → ∃ L : E.AtomRulesTh.RelativeAr T s m (fun v l => normFinrank (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : sm6 (E.AtomRulesTh.RelativeAt T), RLat.val (x.eval L.val) =
      RLat.val ((x.map (G.DepTight.map fun v : E.AtomRulesTh.Pt T => c v.1)).eval V.val)
/-- 要求所需的w存在。 -/
def DepMatrixCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (P : A.prodMes)
  (E : FilterPrimesPrimes A n P (mat2 dep × K.C)) (u : ι → WittField P.1), P ∈ K.S.W → LocU (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : mat2 dep → mat2 dep × K.C → WittField P.1, OrthonormalCond (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → WittField P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → subAux_29 (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = specialisesElim K z s t (b * K.sig) P E
/-- 要求NormFinrankPrimeCond。 -/
def StdOrderReductionHypothesesCond : Prop := ∀ {A : SmMask} (T : FinRules) (K : RealDep A T.n) (s : PPM.UFRep) (m Q' : ℕ), K.Std →
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → NormFinrankPrimeCond A.F T s m Q' K.J
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M95830 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits NumberField
open Arithmetic.E (PrimesPmin PowSqLe ContainsSpecialLinearCore ExpBd maxSubm)
variable {A : SmMask} {n : ℕ}
/-- 汇集mem、card等数据。 -/
structure Over (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * logRootDiscriminant A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.memOfValuationLeOne = S₀.memOfValuationLeOne ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.ratFuncSubmodule = S₀.ratFuncSubmodule ∧
      S.TrdegOverCondition = S₀.TrdegOverCondition ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
/-- 要求所需的S存在。 -/
def PrimesResCond : Prop := ∀ {A : SmMask} {n : ℕ} (S₀ : PrimesPmin A.d₀ n)
    (ξ : ∀ P : Nat.Primes, SubmZModCarrier (p := P) (A.A₀.res P) n),
  ColumnAxioms A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, FibreTransport (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : SubRead A n,
      Over S₀ S
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end

/- P.M99063 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
/-- 用幂运算定义maxConstantFamily。 -/
def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExpThry.max5 n * 530) ^ 2
/-- 用幂运算定义该量。 -/
def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits NumberField Module
open Arithmetic.E (PrimesPmin PowSqLe ContainsSpecialLinearCore ExpBd)
/-- 取对数定义logFinrank_9。 -/
def logFinrank_9 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * (logRootDiscriminant F + (1 + Real.log (finrank ℚ F)) ^ E)
/-- 用幂运算定义该量。 -/
abbrev IndicatorEqNumberFieldCarrier (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  NumberFieldRLeIndicatorEqData F n (U ^ 13) (indicatorEqLog F n (U ^ 13)) (indicatorEq_3 F n)
/-- 汇集hLe_4、depth等数据。 -/
structure NumberFieldDepthCountPminData (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  hLe_4 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * indicator2 F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : indicator2 F ≤ U ∧ logFinrank_5 F ≤ t
  size : 4 * indicatorEqLog F n (U ^ 13) ≤ V * J ∧ 0 ≤ logAux_4 F ∧ logRootDiscriminant F ≤ logFinrank_2 F ∧
    (Q : ℝ) ^ 100 * (logAux_4 F + logFinrank_2 F + indicatorEq_3 F n) ≤ J
  level : 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.WidthExpThry.max5 n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
/-- 逐点定义insertRange。 -/
def insertRange (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ =>
        LiftData.cardMembership (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : SmMask} {n : ℕ}
/-- 用指数函数定义expLogFinrank。 -/
def expLogFinrank (S : SubRead A n) (V U : ℕ) (J t : ℝ) : LiftData A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
/-- 用指数函数定义insertRangeSubm。 -/
def insertRangeSubm (S : SubRead A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : ValuationEqElimCond A.F) : RealDep A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  hMonEqOne := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realAux_2 := t ^ 2
  realAux_5 := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expLogFinrank S V U J t).ρ
  ρ₁ := (expLogFinrank S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
/-- 汇集par、num等数据。 -/
structure sm22 (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q V U p j₀ : ℕ) (J t : ℝ)
    (G : IndicatorEqNumberFieldCarrier A.F n U) (Ω : ValuationEqElimCond A.F) :
    Prop where
  par : NumberFieldDepthCountPminData A.F n Q V U p j₀ J t
  num : PowSqLe S₀ b J t
  facBd : ContainsSpecialLinearCore n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = insertRange p G.r (V * J) G.ℓ t
  elimA3 : FinSupportMonomialMvPolyData A 2000
/-- 要求幂的上界。 -/
def NumberFieldLogFinrankCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  logFinrank_9 (maxConstantFamily n) (constantFamilyComparisonConstant n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ constantFamilyComparisonConstant n m ∧ ∃ V U p j₀ t, NumberFieldDepthCountPminData F n (100 * m ^ 3) V U p j₀ J t
/-- 要求insertRange等条件同时成立。 -/
def ContainsSpecialLinearCardCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ)
    (G : IndicatorEqNumberFieldCarrier F n U),
  NumberFieldDepthCountPminData F n Q V U p j₀ J t → (∀ z ∈ insertRange p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤
      V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (insertRange p G.r (V * J) G.ℓ t).card ≤ t ^ 3
/-- 要求幂的上界。 -/
def LamExpCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumberFieldCarrier A.F n U} {Ω : ValuationEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.lamBinEnt ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.lamBinEntropy_2 ≤
        24 * J ^ 5 ∧ S.algIndepEqZero ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.ratFuncSubmodule ∧ (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
/-- 要求expLogFinrank。 -/
def SubmCond_19 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumberFieldCarrier A.F n U} {Ω : ValuationEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
      (expLogFinrank S V U J t).FieldEqSubmatrixCond
/-- 要求expLogFinrank。 -/
def SubmInsertRangeCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumberFieldCarrier A.F n U} {Ω : ValuationEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ insertRange p G.r (V * J) G.ℓ t, (expLogFinrank S V U J t).Base z
/-- 要求SignVec。 -/
def SubmCond_21 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n}
    {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorEqNumberFieldCarrier A.F n U} {Ω : ValuationEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  SignVec (expLogFinrank S V U J t) G (6 * n * (p + 1) ^ n)
/-- 要求insertRangeSubm。 -/
def LogFinrankSubmCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumberFieldCarrier A.F n U} {Ω : ValuationEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
      (insertRangeSubm S Q V U j₀ J t Ω).LamLowDepData
/-- 要求insertRangeSubm等条件同时成立。 -/
def LogFinrankSubmCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumberFieldCarrier A.F n U} {Ω : ValuationEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  (insertRangeSubm S Q V U j₀ J t Ω).SubmLamCond_3 ∧ (insertRangeSubm S Q V U j₀ J t Ω).CardExpCond
/-- 要求NormFinrankPrimeCond。 -/
def OrderReduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : PPM.UFRep)
    (m : ℕ) (J : ℝ),
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → logFinrank_9 (maxConstantFamily T.n) (constantFamilyComparisonConstant T.n m) F ≤ J →
    NormFinrankPrimeCond F T s m (constantFamilyComparisonConstant T.n m) J
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M89658 -/
/- 沿依赖关系逐层提升数据。 -/
section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
/-- 要求该结论。 -/
def HeightTransferCond_5 : Prop := NumberFieldCond_3 → ArithAllDegreesFormCond_12 → TypCond_2 → SubmDecCond → SubmSubgroupEquivCond
/-- 要求BaseLiftCond。 -/
def HeightTransferCond_21 : Prop := NumberFieldCond_3 → TypCond_2 → SubmDecCond → SubmFamCond → SubmSubgroupEquivCond → BaseLiftCond
/-- 要求BddDeg。 -/
def HeightTransferCond_25 : Prop := NumberFieldCond_3 → HtTransferA → SubmFamCond → SubmCond_15 → SubmSubgroupEquivCond → BddDeg
/-- 要求ElimLogCond。 -/
def TypCondCardCondCond : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → TypCond_2 → SubmDecCond → SubmFamCond → PminInjectiveCond →
    MetricSpaceDistCond → SubmSubgroupEquivCond →
  ElimLogCond
/-- 要求CardCond_9。 -/
def TypCondCardCondCond_3 : Prop := NumberFieldCond_3 → ArithAllDegreesFormCond_12 → TypCond_2 → SubmDecCond → SubmFamCond → SubmCardCond_7 → SubmSubgroupEquivCond →
    CardCond_9
/-- 要求ElimLogCond_2。 -/
def CardCondCond_6 : Prop := NumberFieldCond_3 → SubmDecCond → SubmFamCond → SubmElimCond → SubmSubgroupEquivCond → ElimLogCond_2
/-- 要求NumberFieldCond_7。 -/
def TypCondCond : Prop := NumberFieldCond_13 → NumberFieldCond_7
/-- 要求RankInjOnCond。 -/
def TypCondCond_7 : Prop := RankInjOnCond
/-- 要求MatrixMatrixCondCond。 -/
def TypCondCond_2 : Prop := RankInjOnCond → MatrixMatrixCondCond
/-- 要求SubmIsUnitCond。 -/
def TypCondCond_3 : Prop := TypCond_2 → RankInjOnCond → SubmIsUnitCond
/-- 要求TopBotCond_4。 -/
def TypCondCond_8 : Prop := TypCond_2 → RankInjOnCond → TopBotCond_4
/-- 要求TopBotCond_3。 -/
def TypCondCond_4 : Prop := SubmFamCond → TopBotCond_3
/-- 要求SubmTopCond_3。 -/
def TypCondCond_10 : Prop := NumberFieldCond_3 → SubmTopCond → RankInjOnCond → SubmTopCond_3
/-- 要求SubmTopCond_2。 -/
def TypCondCond_9 : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → SubmDecCond → SubmFamCond → SubmFamCond_2 → ArithAllDegreesFormCond_12 →
    SubmIsUnitCond →
  SubmTopCond_3 →
  SubmTopCond_2
/-- 要求该结论。 -/
def TypCondCond_6 : Prop := PrimesSubgroupEquivCond_2
/-- 要求TopBotCond_2。 -/
def TypCondCond_5 : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → TypCond_2 → SubmDecCond → SubmFamCond → SubmFamCond_2 →
    ArithAllDegreesFormCond_12 →
  MetricSpaceDistCond → SubmSubgroupEquivCond → RankInjOnCond → TopBotCond_4 → SubmTopCond_3 → SubmTopCond_2 → PrimesSubgroupEquivCond_2 →
  TopBotCond_2
/-- 要求BoundedDegreeCond_5。 -/
def CardCondCond_15 : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → SubmDecCond → SubmFamCond → SubmFamCond_2 → ArithAllDegreesFormCond_12 →
    SubmSubgroupEquivCond →
  RankInjOnCond → SubmIsUnitCond → SubmTopCond_3 → SubmTopCond_2 → PrimesSubgroupEquivCond_2 →
  BoundedDegreeCond_5
/-- 要求MatrixCondCond_2。 -/
def CardCondCond_12 : Prop := NumberFieldCond_3 → SubmDecCond → SubmFamCond → SubmSubgroupEquivCond → BaseLiftCond → BddDeg →
    RankInjOnCond → MatrixMatrixCondCond →
  MatrixCondCond_2
/-- 要求BaseCardCond。 -/
def CardCondCond_13 : Prop := NumberFieldExpCond_2 → BaseLiftCond → CardCond_9 → RankInjOnCond → TopBotCond_3 → BoundedDegreeCond_5 →
    MatrixCondCond_2 → BaseCardCond
/-- 要求LiftSingleCond。 -/
def CardCondCond_9 : Prop := BaseLiftCond → BddDeg → ElimLogCond → CardCond_9 → ElimLogCond_2 → LiftSingleCond
/-- 要求该结论。 -/
def CardCondHeightTransferCond_3 : Prop := BaseLiftCond → LiftSingleCond → CardMembershipBaseCond
/-- 要求CardSubmEqCond。 -/
def CardCondHeightTransferCond_4 : Prop := BaseLiftCond → RankInjOnCond → TopBotCond_3 → TopBotCond_2 → MatrixCondCond_2 → CardSubmEqCond
/-- 要求SubmEqPhaseCond。 -/
def CardCondHeightTransferCond_2 : Prop := CardSubmEqCond → BaseCardCond → MatrixCondCond_2 → SubmEqPhaseCond
/-- 要求CardCond_17。 -/
def CardCondHeightTransferCond : Prop := NumberFieldExpCond_2 → RankInjOnCond → TopBotCond_3 → BoundedDegreeCond_5 → BaseCardCond → SubmEqPhaseCond →
    MatrixCondCond_2 →
  CardCond_17
/-- 要求ArithCond_8。 -/
def HeightTransferDepCondCond_4 : Prop := HtTransferA → ArithCond_8
/-- 要求ArithCond_7。 -/
def HeightTransferDepCondCond_3 : Prop := NumberFieldCond_3 → HtTransferA → TypCond_2 → SubmDecCond → SubmLocCond_2 → ArithCond_8 → ArithCond_7
/-- 要求DepMatrixDepCond。 -/
def DepCondCond_25 : Prop := DepMatrixDepCond
/-- 要求SubmLocCond。 -/
def DepCondCond_27 : Prop := NumberFieldCond_3 → TypCond_2 → ArithCond_7 → DepMatrixDepCond → SubmLocCond
/-- 要求DepCond_10。 -/
def DepCondCond_11 : Prop := ArithCond_7 → DepMatrixDepCond → DepCond_10
/-- 要求SubmCardCond_5。 -/
def ArithCondTypCond_2 : Prop := SubmFamCond → SubmCardCond_5
/-- 要求FamDistCond。 -/
def ArithCondTypCond : Prop := NumberFieldCond_3 → ArithAllDegreesFormCond_12 → SubmDecCond → SubmFamCond_2 → ArithCond_8 → FamDistCond
/-- 要求PrimesLocCond。 -/
def HeightTransferCond_6 : Prop := PrimesLocCond
/-- 要求StdSubmCond。 -/
def HeightTransferCond_7 : Prop := NumberFieldCond_3 → TypCond_2 → SubmDecCond → SubmCardCond_7 → DepMatrixDepCond → StdSubmCond
/-- 要求该结论。 -/
def HeightTransferCond_24 : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → SubmDecCond → SubmTopCond → SubmSubgroupEquivCond_3
/-- 要求StdLogCond。 -/
def HeightTransferDepCondCond_2 : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → ArithCond_7 → DepMatrixDepCond → SubmCardCond_5 → FamDistCond → SubmSubgroupEquivCond_3 →
    StdLogCond
/-- 要求该结论。 -/
def HeightTransferDepCondCond_6 : Prop := NumberFieldCond_3 → HtTransferA → SubmDecCond → SubmCond_15 → ArithCond_8 → SubmSubgroupEquivCond_2
/-- 要求BlockCopies。 -/
def DepH : Prop := ArithCond_8 → ArithCond_7 → SubmCardCond_5 → FamDistCond → SubmSubgroupEquivCond_2 → BlockCopies
/-- 要求PrimesSubCond_2。 -/
def DepCondHeightTransferCond : Prop := PrimesSubCond_2
/-- 要求该结论。 -/
def DepCondHeightTransferCond_7 : Prop := PrimesSubgroupEquivCond
/-- 要求DepCond_3。 -/
def DepCondHeightTransferCond_3 : Prop := DepCond_3
/-- 要求DepCond_4。 -/
def DepCondHeightTransferCond_6 : Prop := DepCond_3 → DepCond_4
/-- 要求DepCond_5。 -/
def DepCondHeightTransferCond_5 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → DepCond_5
/-- 要求DepCond_8。 -/
def DepCondHeightTransferCond_4 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → DepCond_5 → DepCond_8
/-- 要求DepStdCond_4。 -/
def DepCondHeightTransferCond_2 : Prop := DepCond_3 → StdSubmCond → SubmLocCond → BlockCopies → DepStdCond_4
/-- 要求DepStdCond。 -/
def HeightTransferDepCondCond : Prop := NumberFieldCond_3 → HtTransferA → DepCond_3 → ArithCond_8 → StdLogCond → DepStdCond
/-- 要求DepPrimesCond。 -/
def DepCondCond_10 : Prop := DepCond_3 → PrimesLocCond → DepPrimesCond
/-- 要求DepPrimesCond_4。 -/
def DepCondCond_9 : Prop := DepCond_3 → DepCond_5 → ArithCond_7 → SubmCardCond_5 → FamDistCond → PrimesLocCond →
    DepPrimesCond → DepPrimesCond_4
/-- 要求DepPrimesCond_2。 -/
def DepCondCond_6 : Prop := NumberFieldCond_3 → DepCond_3 → DepCond_4 → SubmCardCond_5 → DepPrimesCond_2
/-- 要求该结论。 -/
def DepCondCond_28 : Prop := PlaceMatrixCond → DepCond_5 → ExplicitInequalitiesCond
/-- 要求DepPrimesCond_5。 -/
def DepCondCond_17 : Prop := DepPrimesCond_4 → ExplicitInequalitiesCond → DepPrimesCond_5
/-- 要求DepPrimesCond_3。 -/
def DepCondCond_4 : Prop := SubmLocCond_2 → SubgroupEquivCond → ArithCond_8 → DepPrimesCond_4 → DepPrimesCond_2 → DepPrimesCond_5 →
    DepPrimesCond_3
/-- 要求DepPrimesCond_7。 -/
def DepCondCond_7 : Prop := DepCond_3 → DepCond_5 → DepCond_8 → SubmLocCond → SubmCardCond_5 → FamDistCond → DepPrimesCond_7
/-- 要求DepPrimesCond_9。 -/
def DepCondCond_2 : Prop := DepCond_3 → DepCond_4 → SubmCardCond_5 → DepPrimesCond_4 → DepPrimesCond_9
/-- 要求DepPrimesCond_6。 -/
def DepCondCond_5 : Prop := DepCond_3 → DepCond_5 → ArithCond_7 → SubmCardCond_5 → FamDistCond → DepPrimesCond_6
/-- 要求DepPrimesCond_8。 -/
def DepCondCond_8 : Prop := DepCond_3 → ArithCond_7 → DepMatrixDepCond → SubmCardCond_5 → FamDistCond → DepPrimesCond_8
/-- 要求DepPrimesCond_10。 -/
def DepCondCond_3 : Prop := DepCond_3 → DepCond_4 → SubmCardCond_5 → DepPrimesCond_10
/-- 要求该结论。 -/
def DepCondCond_14 : Prop := TypCond_2 → DepMatrixDepCond → DepSpecialisesElimCond
/-- 要求DepMatrixCond_3。 -/
def DepCondCond_13 : Prop := SubmLocCond_2 → DepCond_3 → DepCond_5 → ArithCond_8 → ArithCond_7 → SubmCardCond_5 →
    FamDistCond → DepMatrixCond_3
/-- 要求DepMatrixCond_4。 -/
def DepCondCond_12 : Prop := SubmLocCond_2 → ArithCond_8 → ArithCond_7 → DepMatrixCond_4
/-- 要求DepStdCond_5。 -/
def DepCondCond_20 : Prop := DepCond_3 → DepCond_5 → StdSubmCond → ArithCond_7 → SubmCardCond_5 → FamDistCond → ArithCond_8 →
    DepMatrixCond_4 → DepStdCond_5
/-- 要求DepCond_7。 -/
def DepCondCond_15 : Prop := NumberFieldCond_3 → TypCond_2 → SubmDecCond → ArithCond_8 → DepCond_7
/-- 要求DepSubCond_2。 -/
def DepCondCond_19 : Prop := NumberFieldCond_3 → DepSubCond_2
/-- 要求DepSubCond。 -/
def DepCondCond_26 : Prop := NumberFieldCond_3 → DepCond_3 → SubmCardCond_5 → DepSubCond_2 → DepSubCond
/-- 要求DepSubgroupEquivCond。 -/
def DepCondCond_21 : Prop := ArithCond_7 → DepMatrixDepCond → DepCond_10 → DepCond_7 → DepSubCond_2 → DepSubgroupEquivCond
/-- 要求DepForAllDataCond。 -/
def DepCondCond_22 : Prop := NumberFieldCond_3 → DepSpecialisesElimCond → DepSubCond → DepSubgroupEquivCond → DepForAllDataCond
/-- 要求DepIntegralEqCond。 -/
def DepCondCond_23 : Prop := SubmLocCond_2 → ArithCond_8 → ArithCond_7 → DepForAllDataCond → PrimesSubCond_2 → DepIntegralEqCond
/-- 要求DepDist。 -/
def DepCondCond_16 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → ArithCond_7 → DepMatrixDepCond → SubmCardCond_5 → FamDistCond → DepDist
/-- 要求DepCond_9。 -/
def DepCondCond_18 : Prop := SubmLocCond_2 → ArithCond_8 → DepMatrixDepCond → DepForAllDataCond → DepCond_9
/-- 要求DepDepCondCond。 -/
def DepCondLiouvilleCond_3 : Prop := DepMatrixDepCond → DepSubCond → DepSubgroupEquivCond → DepDepCondCond
/-- 要求ToBlocksCond。 -/
def DepCondLiouvilleCond_6 : Prop := NumberFieldExpCond_2 → ArithCond_8 → ArithCond_7 → DepMatrixDepCond → DepCond_10 → SubmSubgroupEquivCond_3 →
    DepMatrixCond_3 →
  DepCond_7 → DepSubCond → DepSubgroupEquivCond →
  ToBlocksCond
/-- 要求Liouville。 -/
def DepCondLiouvilleCond_4 : Prop := DepCond_3 → ArithCond_7 → DepMatrixDepCond → DepCond_10 → SubmCardCond_5 → FamDistCond → PrimesSubgroupEquivCond →
    DepForAllDataCond →
  DepIntegralEqCond → DepDist →
  Liouville
/-- 要求NumRk。 -/
def DepLiouville : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → DepCond_3 → SubmCardCond_5 → DepSubCond → DepSubgroupEquivCond →
    NumRk
/-- 要求该结论。 -/
def DepCondLiouvilleCond_9 : Prop := OrderReductionHypothesesDepCond
/-- 要求DepStdCond_2。 -/
def DepCondLiouvilleCond_2 : Prop := DepStdCond_2
/-- 要求该结论。 -/
def DepCondLiouvilleCond_8 : Prop := NumberFieldExpCond_2 → OrderReductionHypothesesDepCond → DepOrderReductionHypothesesCond
/-- 要求DepMatrixCond_2。 -/
def DepCondLiouvilleCond_5 : Prop := DepMatrixDepCond → DepMatrixCond_2
/-- 要求该结论。 -/
def DepCondLiouvilleCond_7 : Prop := OrderReductionHypothesesDepCond → DepStdCond_2 → DepMatrixCond_2 → DepStdCond_3 → DepStdCond_5 →
    DepCond_9 →
  DepDepCondCond → ToBlocksCond → Liouville → NumRk → DepOrderReductionHypothesesCond →
  StdOrderReductionHypothesesCond
/-- 要求该结论。 -/
def SubmCondCond_14 : Prop := NumberFieldLogFinrankCond_2
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_19 : Prop := CardMembershipCardCond → ContainsSpecialLinearCardCond_10
/-- 要求LamExpCond。 -/
def ArithAllDegreesFormCond_21 : Prop := LamExpCond
/-- 要求SubmCond_19。 -/
def CardCondCond_10 : Prop := LamExpCond → SubmCond_19
/-- 要求SubmInsertRangeCond。 -/
def ArithAllDegreesFormCond_51 : Prop := NumberFieldPrimesCond → ContainsSpecialLinearCardCond_10 → LamExpCond → SubmInsertRangeCond
/-- 要求SubmCond_21。 -/
def CardCondCond_8 : Prop := LamExpCond → SubmCond_19 → SubmInsertRangeCond → CardMembershipBaseCond → SubmCond_21
/-- 要求LogFinrankSubmCond。 -/
def ArithAllDegreesFormCond_36 : Prop := NumberFieldExpCond_2 → LamExpCond → LogFinrankSubmCond
/-- 要求LogFinrankSubmCond_2。 -/
def ArithAllDegreesFormCond_46 : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → SubmDecCond → BaseLiftCond → CardCond_17 → LamExpCond →
    SubmCond_19 →
  SubmInsertRangeCond → SubmCond_21 →
  LogFinrankSubmCond_2
/-- 汇集finish、codeEquivFin等数据。 -/
structure BirationalData : Prop where
  finish : HeightTransferCond_5
  liouvilleAux_54 : HeightTransferCond_21
  liouvilleAux_50 : HeightTransferCond_25
  liouvilleAux_65 : TypCondCardCondCond
  liouvilleAux_70 : TypCondCardCondCond_3
  liouvilleAux_47 : CardCondCond_6
  liouvilleAux_53 : TypCondCond
  codeEquivFin : TypCondCond_7
  liouvilleAux_68 : TypCondCond_2
  swapAt : TypCondCond_3
  liouvilleAux_58 : TypCondCond_8
  hflatCharZero : TypCondCond_4
  liouvilleAux_66 : TypCondCond_10
  liouvilleAux_69 : TypCondCond_9
  liouvilleAux_31 : TypCondCond_6
  hMap_30 : TypCondCond_5
  liouvilleAux_64 : CardCondCond_15
  liouvilleAux_51 : CardCondCond_12
  liouvilleAux_55 : CardCondCond_13
  liouvilleAux_61 : CardCondCond_9
  liouvilleAux_46 : CardCondHeightTransferCond_3
  liouvilleAux_62 : CardCondHeightTransferCond_4
  liouvilleAux_60 : CardCondHeightTransferCond_2
  liouvilleAux_56 : CardCondHeightTransferCond
  arithCond : HeightTransferDepCondCond_4
  liouvilleAux_2 : HeightTransferDepCondCond_3
  liouvilleAux_6 : DepCondCond_25
  liouvilleAux_26 : DepCondCond_27
  liouvilleAux_9 : DepCondCond_11
  liouvilleAux_5 : ArithCondTypCond_2
  liouvilleAux_3 : ArithCondTypCond
  liouvilleAux_13 : HeightTransferCond_6
  liouvilleAux_45 : HeightTransferCond_7
  liouvilleAux_29 : HeightTransferCond_24
  liouvilleAux_17 : HeightTransferDepCondCond_2
  liouvilleAux_67 : HeightTransferDepCondCond_6
  exMatDiagonal : DepH
  upperBound : DepCondHeightTransferCond
  linearIndependentFintypeCardLe : DepCondHeightTransferCond_7
  liouvilleAux : DepCondHeightTransferCond_3
  liouvilleAux_38 : DepCondHeightTransferCond_6
  liouvilleAux_4 : DepCondHeightTransferCond_5
  liouvilleAux_12 : DepCondHeightTransferCond_4
  liouvilleAux_41 : DepCondHeightTransferCond_2
  pointRep : HeightTransferDepCondCond
  liouvilleAux_14 : DepCondCond_10
  liouvilleAux_15 : DepCondCond_9
  liouvilleAux_11 : DepCondCond_6
  denDom : DepCondCond_28
  liouvilleAux_16 : DepCondCond_17
  liouvilleAux_40 : DepCondCond_4
  liouvilleAux_42 : DepCondCond_7
  liouvilleAux_36 : DepCondCond_2
  liouvilleAux_34 : DepCondCond_5
  liouvilleAux_39 : DepCondCond_8
  liouvilleAux_37 : DepCondCond_3
  liouvilleAux_32 : DepCondCond_14
  liouvilleAux_19 : DepCondCond_13
  liouvilleAux_33 : DepCondCond_12
  liouvilleAux_22 : DepCondCond_20
  liouvilleAux_20 : DepCondCond_15
  liouvilleAux_35 : DepCondCond_19
  liouvilleAux_8 : DepCondCond_26
  liouvilleAux_7 : DepCondCond_21
  liouvilleAux_10 : DepCondCond_22
  liouvilleAux_21 : DepCondCond_23
  corner : DepCondCond_16
  liouvilleAux_23 : DepCondCond_18
  liouvilleAux_27 : DepCondLiouvilleCond_3
  congruence : DepCondLiouvilleCond_6
  liouville : DepCondLiouvilleCond_4
  reduction : DepLiouville
  liouvilleAux_28 : DepCondLiouvilleCond_9
  othersAux : DepCondLiouvilleCond_2
  liouvilleAux_24 : DepCondLiouvilleCond_8
  liouvilleAux_25 : DepCondLiouvilleCond_5
  liouvilleAux_43 : DepCondLiouvilleCond_7
  liouvilleAux_52 : SubmCondCond_14
  liouvilleAux_18 : ArithAllDegreesFormCond_19
  liouvilleAux_30 : ArithAllDegreesFormCond_21
  liouvilleAux_57 : CardCondCond_10
  liouvilleAux_63 : ArithAllDegreesFormCond_51
  liouvilleAux_49 : CardCondCond_8
  liouvilleAux_48 : ArithAllDegreesFormCond_36
  liouvilleAux_59 : ArithAllDegreesFormCond_46
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end

/- P.M89280 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求NumberFieldCond_3。 -/
def HeightTransferCond_16 : Prop := NumberFieldPrimesCond → NumberFieldCond_3
/-- 要求NumberFieldExpCond_2。 -/
def HeightTransferCond_22 : Prop := NumberFieldExpCond_2
/-- 要求HtTransferA。 -/
def HeightTransferCond : Prop := NumberFieldCond_3 → HtTransferA
/-- 要求该结论。 -/
def HeightTransferCond_23 : Prop := ArithAllDegreesFormCond_12
/-- 要求TypCond_2。 -/
def HeightTransferCond_8 : Prop := TypCond_2
/-- 要求SubmDecCond。 -/
def HeightTransferCond_11 : Prop := SubmDecCond
/-- 要求SubmFamCond。 -/
def HeightTransferCond_14 : Prop := SubmFamCond
/-- 要求SubmElimCond。 -/
def HeightTransferCond_15 : Prop := SubmElimCond
/-- 要求SubmFamCond_2。 -/
def HeightTransferCond_26 : Prop := NumberFieldCond_3 → HtTransferA → TypCond_2 → SubmFamCond_2
/-- 要求SubmCardCond_7。 -/
def HeightTransferCond_9 : Prop := NumberFieldCond_3 → HtTransferA → TypCond_2 → SubmDecCond → SubmCardCond_7
/-- 要求PminInjectiveCond。 -/
def HeightTransferCond_12 : Prop := NumberFieldCond_3 → NumberFieldExpCond_2 → PminInjectiveCond
/-- 要求SubmTopCond。 -/
def HeightTransferCond_13 : Prop := NumberFieldCond_3 → TypCond_2 → PminInjectiveCond → SubmTopCond
/-- 要求SubmLocCond_2。 -/
def HeightTransferCond_10 : Prop := NumberFieldCond_3 → HtTransferA → TypCond_2 → SubmLocCond_2
/-- 要求SubmLocCond_4。 -/
def HeightTransferCond_19 : Prop := SubmLocCond_4
/-- 要求该结论。 -/
def HeightTransferCond_27 : Prop := NumberFieldCond_3 → HtTransferA → SubmLocCond_4 → SubgroupEquivCardCond
/-- 要求SubgroupEquivCond。 -/
def HeightTransferCond_20 : Prop := HtTransferA → SubgroupEquivCardCond → SubgroupEquivCond
/-- 要求PlaceMatrixCond。 -/
def HeightTransferCond_18 : Prop := PlaceMatrixCond
/-- 要求SubmCond_15。 -/
def HeightTransferCond_17 : Prop := TypCond_2 → SubmDecCond → SubmCond_15
/-- 要求MetricSpaceDistCond。 -/
def TypCondCardCondCond_2 : Prop := MetricSpaceDistCond
/-- 要求该结论。 -/
def HeightTransferDepCondCond_5 : Prop := CardMembershipCardCond
/-- 要求PrimesResCond。 -/
def ArithAllDegreesFormCond_35 : Prop := NumberFieldPrimesCond → PrimesResCond
end Arithmetic.AllDegreesForm.BigOperatorsLam
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open scoped NumberField BigOperators
open NumberField Arithmetic.modularCard
namespace NumberFieldExpCond_2
variable {F : Type} [Field F] [NumberField F]
/-- 由Real.log_nonneg推出对数非负。 -/
theorem logNonneg_56 (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)
/-- 由trans_le推出max为正。 -/
theorem maxPos_4 (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)
/-- 由maxPos_4推出对数的上界。 -/
theorem logIffMax (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (maxPos_4 t)
/-- 由max_le推出乘积的上界。 -/
theorem maxBound_14 {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (maxPos_4 a).le)
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_4 (x y : 𝓞 F) : localHeight (x * y) ≤ localHeight x + localHeight y := by
  unfold localHeight
  rw [← Real.log_mul (maxPos_4 _).ne' (maxPos_4 _).ne']
  refine Real.log_le_log (maxPos_4 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (maxBound_14 (house_nonneg _))
/-- 由多项式不等式推出和式的上界。 -/
theorem addLeMax_9 (x y : 𝓞 F) : localHeight (x + y) ≤ localHeight x + localHeight y + 1 := by
  unfold localHeight
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (maxPos_4 _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (maxPos_4 _) (maxPos_4 _)).ne',
          Real.log_mul (maxPos_4 _).ne' (maxPos_4 _).ne']
    _ ≤ _ := by linarith
/-- 化简后证明localHeight恒等式。 -/
theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : localHeight (-x) = localHeight x := by
  unfold localHeight
  push_cast
  simp only [house, map_neg, norm_neg]
/-- 借助单调性证明Algebra.norm的上界。 -/
theorem normHouse (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _
/-- 由div_nonneg推出秩非负。 -/
theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (logNonneg_56 _) (Nat.cast_nonneg _)
/-- 改写后证明秩的上界。 -/
theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ localHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold normFinrank Arithmetic.intHt localHeight
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (maxPos_4 _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (normHouse (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)
/-- 改写后证明秩的上界。 -/
theorem arithLeMax {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : normFinrank x ≤ normFinrank y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold normFinrank Arithmetic.intHt
  refine div_le_div_of_nonneg_right (Real.log_le_log (maxPos_4 _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1
/-- 改写后证明localHeight的上界。 -/
theorem mulBoundAux_99 (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    localHeight (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold localHeight
  rw [logIffMax, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)
/-- 由hD推出logFinrank_2非负。 -/
theorem logFinrankNonneg : 0 ≤ logFinrank_2 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold logFinrank_2 logRootDiscriminant
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))
/-- 由多项式不等式推出和式的上界。 -/
theorem sumLeLog {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, localHeight (f i) ≤ X) : localHeight (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((logIffMax _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold localHeight
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (maxPos_4 _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]
/-- 用归纳法证明乘积的上界。 -/
theorem prodLeCard {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, localHeight (f i) ≤ X) : localHeight (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, localHeight (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := mulBoundAux_99 (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [mulLeAdd_4 (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ
end NumberFieldExpCond_2
open NumberFieldExpCond_2 in
/-- 由logNonneg_3推出该结论。 -/
theorem logNonnegMulBound : HeightTransferCond_22 := by
  intro F _ _ x y
  exact ⟨logNonneg_3 x, finrankFinrankPosLe x, mulLeAdd_4 x y, addLeMax_9 x y, houseCanonicalEmbeddingEq x,
    fun hy hxy => arithLeMax hy hxy, fun N X hX hN => mulBoundAux_99 N hX hN,
    logFinrankNonneg, fun f X hX hf => ⟨sumLeLog f hX hf, prodLeCard f hf⟩⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
section
open scoped NNReal BigOperators
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA
/-- 整理多项式得PrimePadicValNatCond。 -/
private theorem mulGt_38 {g : Nat.Primes → ℝ} {X : ℝ} (h : PrimePadicValNatCond g X) {k : ℝ}
    (hk : 0 ≤ k) : PrimePadicValNatCond (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk
/-- 由h.1推出PrimePadicValNatCond。 -/
private theorem arithAllDegreesForm_51 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : PrimePadicValNatCond g X) (hX : X ≤ X') :
    PrimePadicValNatCond g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩
/-- 清分母后证明HeightTransferCond。 -/
theorem oneBoundBoundedDegree : HeightTransferCond := by
  intro mk A n S y y' hy hy'
  obtain ⟨xEqZero, ly, algebraMapEq_8⟩ := hy
  obtain ⟨closeA, hHy_3, hHy_2⟩ := hy'
  have hc := S.bGt.nonneg
  have hR : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
  have hη := S.hValuePos_2
  obtain ⟨hcol, hdist, hip⟩ := S.bGt.box.box y y' S.ratFuncSubmodule S.one_le xEqZero closeA ly hHy_3
  have D0Aux := A.valNonneg4 xEqZero
  have hSubtypeDistinct_4 := A.valNonneg4 closeA
  have hBoxEq_7 := A.valNonneg4 (xEqZero.box closeA)
  have diffExp : Real.log (2 * S.ratFuncSubmodule) ≤ 2 * S.ratFuncSubmodule :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hmgCore : S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.lamBinEnt := by
    calc S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.c₀ * S.ratFuncSubmodule * (2 * S.ratFuncSubmodule) := by gcongr
      _ = S.lamBinEnt := by rw [SubRead.lamBinEnt]; ring
  have hLeTransEq_16 : 0 ≤ S.lamBinEnt := by rw [SubRead.lamBinEnt]; positivity
  have hX : PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y y') (2 * S.TrdegOverCondition + S.lamBinEnt) := arithAllDegreesForm_51 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h8Aux : 0 < 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).hMulGt hdist (mulGt_38 hX (k := 8 * S.ratFuncSubmodule) (by positivity)) h8Aux
  have m₃ := (mk S).hMulGt hip (mulGt_38 hX (k := 4 * S.ratFuncSubmodule) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEnt)) / (8 * S.ratFuncSubmodule * S.η) =
        2 * (2 * S.TrdegOverCondition + S.lamBinEnt) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEnt)) / (4 * S.ratFuncSubmodule * S.η) =
        2 * (2 * S.TrdegOverCondition + S.lamBinEnt) / S.η := by
      field_simp
    rw [e₈, e₄, SubRead.lamBinEntropy_2, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have htrAux : S.algIndepEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt h8Aux.le
    have hTraceIntermediateField : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.reduceFil P y) (y := A.reduceFil P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [RMA.cPair, SmMask.res3] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFil P y) (A.reduceFil P y') ^ 2 + S.algIndepEqZero ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ hTraceIntermediateField]
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 整理多项式得和式恒等式。 -/
private lemma sumEq_358 (S : SubRead A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]
/-- 由多项式不等式推出sections的上界。 -/
private lemma sumBound_26 (S : SubRead A n) (c : σ × Fin n → ℝ) :
    sections S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  have step : sections S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold sections
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold cardEqT
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgleCore : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgleCore ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgleCore hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sumEq_358 S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring
/-- 分情形证明幂的上界。 -/
private lemma powLeSum_4 (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) :
    valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := sumBound_26 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valLtOne
  by_cases h0 : 0 ≤ sections S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR
/-- 改写后证明valLtOne的上界。 -/
private lemma sumBound_107 (S : SubRead A n) (a : σ × Fin n → ℝ≥0) :
    valLtOne S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.hValueNonneg_3
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : valLtOne S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (powLeSum_4 S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq
/-- 化简后证明valLtOne为零。 -/
private lemma valueEqZero_808 (S : SubRead A n) (a : σ × Fin n → ℝ≥0) : valLtOne S a a = 0 := by
  simp [valLtOne, sections]
/-- 由powLeSum_4推出该结论。 -/
theorem sumBound_35 : HeightTransferCond_23 := fun S _ _ _ a b =>
  ⟨powLeSum_4 S a b, sumBound_107 S a, valueEqZero_808 S a⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF RMA
/-- 由多项式不等式推出该结论。 -/
theorem hyHR : HeightTransferCond_26 := by
  intro parAux_21 hTr hEvalGtElim A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := parAux_21 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.cardAux_4 (L.and (L.and hR hR') (hTr S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.reduceFil P y') (S.mvPEqEval w b P E) ≤ e' := h2.2 E hE
  have heAux : 0 ≤ e' := dist_nonneg.trans d2
  have hL := hEvalGtElim S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, charZeroSubEqZero, hgam⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.rkBd P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have hENNRealGt : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have sqrtLog_7 : |radius y - valLtOne S a 0| ≤ e := by
    rw [← A.res3 P y, ← hna]
    exact (key _ _).trans d1
  have spanUniv_33 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.mvPEqEval w u P E).mom1 = 0 →
      dist (A.reduceFil P x) (S.mvPEqEval w u P E) ≤ c → |x.mom1| ≤ c := fun x c u hu hx => by
    have t := L2F.subLeDist2 hENNRealGt (A.reduceFil P x) (S.mvPEqEval w u P E)
    rw [A.resE2, hu, sub_zero] at t
    exact t.trans hx
  have hymCore := spanUniv_33 y e a charZeroSubEqZero d1
  have hMEq_2 := spanUniv_33 y' e' b hmb d2
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (A.distBd3 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, sqrtLog_7, hymCore⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFil P y) (A.reduceFil P y') (S.mvPEqEval w a P E) (S.mvPEqEval w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have hMatrixBoundEq_2 := A.matBd4 P y y'
    rw [L2F.matE23 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass), ← hgam]
    have i1A := matLeDist2 (A.reduceFil P y) (A.reduceFil P y') (S.mvPEqEval w b P E)
    have i2A := matLeDist2 (S.mvPEqEval w b P E) (A.reduceFil P y) (S.mvPEqEval w a P E)
    rw [matE (S.mvPEqEval w b P E) (A.reduceFil P y), matE (S.mvPEqEval w b P E) (S.mvPEqEval w a P E), hnb] at i2A
    rw [A.res3] at i1A
    have hg : 0 ≤ valLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.reduceFil P y') (S.mvPEqEval w b P E) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valNN _)
    have prodEqMul : valLtOne S b 0 * dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e * valLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have maxLeMaxRightMap : e' * radius y ≤ e' * (valLtOne S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 sqrtLog_7).2]) heAux
    have hprodA : |y.mom1 * y'.mom1| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul hymCore hMEq_2 (abs_nonneg _) ((abs_nonneg _).trans hymCore)
    have j1A := abs_le.1 i1A
    have j2A := abs_le.1 i2A
    have hValGtPS := abs_le.1 hprodA
    rw [abs_le]
    constructor <;> nlinarith [j1A.1, j1A.2, j2A.1, j2A.2, hValGtPS.1, hValGtPS.2]
  · have hc : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
      rw [show y.negShift = y.shift (-y.mom1) from rfl, A.res9, ← A.resE2 P y]
      rfl
    have hz : (S.mvPEqEval w a P E).negShift = S.mvPEqEval w a P E := by
      rw [show (S.mvPEqEval w a P E).negShift = (S.mvPEqEval w a P E).shift (-(S.mvPEqEval w a P E).mom1) from rfl, charZeroSubEqZero,
        neg_zero]
      simp
    rw [← A.res3 P y.negShift, hc, ← hna, ← hz]
    exact (key _ _).trans ((L2F.distBd2 hENNRealGt _ _).trans d1)
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA CAT0
/-- 清分母后证明该结论。 -/
theorem triDistTriangle : TypCondCardCondCond_2 := by
  intro X _ _ _ y z r e hr hd tendstoGtAtTop he
  have triA : radius y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [intIoi, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [intIoi, val3, mat4, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - radius y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - radius y), sq_nonneg (e ^ 2 / r)]
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
end

/- P.M38946 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open APF.ResGeo (PFC)
section FinsuppWt
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]
/-- 要求Matrix恒等式。 -/
private def MatrixCond_33 (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j
/-- 要求大小关系。 -/
private def ArithAllDegreesFormCond_86 (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j
/-- 由hmul推出该结论。 -/
private lemma matrixMulAssoc {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aMemB : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab aMemB) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this
/-- 由hmul推出该结论。 -/
private lemma matrixMulAssoc_3 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aMemB : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab aMemB)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this
/-- 改写后证明MatrixCond_33。 -/
private lemma matrixCondMatrix_3 {s : Finset σ} {g : Matrix σ σ R} (hg : MatrixCond_33 s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : MatrixCond_33 s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j
/-- 分情形证明Matrix.transvection。 -/
private lemma matrixTransvection_5 {o : σ → ℕ} {g : Matrix σ σ R} (hg : ArithAllDegreesFormCond_86 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : ArithAllDegreesFormCond_86 o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h
/-- 分情形证明Matrix.transvection。 -/
private lemma matrixTransvection_7 {o : σ → ℕ} {g : Matrix σ σ R} (hg : ArithAllDegreesFormCond_86 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : ArithAllDegreesFormCond_86 o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h
/-- 化简后证明乘积恒等式。 -/
private lemma matrixEqDet_2 {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]
/-- 化简后证明乘积恒等式。 -/
private lemma matrixEqDet {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]
variable {K : Type*} [Field K]
/-- 用反证法证明该结论。 -/
private lemma pushNotAux_4 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (hminAux : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : MatrixCond_33 s g) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases hkkCore : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkkCore)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have aMemB : o k ≤ o i := hminAux i hmem
    apply matrixMulAssoc hT hmul (Ne.symm hik) aMemB 1
    refine H _ (matrixCondMatrix_3 hg hk _ _)
      (by rw [matrixEqDet_2 (Ne.symm hik)]; exact hd)
      (matrixTransvection_5 ho aMemB _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkkCore, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ hkkCore)
omit [Field K] in
/-- 用归纳法证明该结论。 -/
private lemma matrixMatrixCond {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → g k k = u →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g →
      g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho hkkCore h0 => H g hg hd ho hkkCore fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t hjtCore ih =>
    intro g hg hd ho hkkCore h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho hkkCore fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have aMemB : o k ≤ o j := ho k j hz.2
    apply matrixMulAssoc_3 hT hmul (Ne.symm hz.1) aMemB (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j →
        (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [matrixEqDet (Ne.symm hz.1)]; exact hd)
      (matrixTransvection_7 ho aMemB _) (by rw [hcol _ _ (Ne.symm hz.1), hkkCore]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero,
          (add_zero)]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hkkCore, neg_mul, mul_right_comm,
          Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])
omit [Field K] in
/-- 分情形证明该结论。 -/
private lemma updateInverse {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 (s.erase k) g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → Q g)
    (g : Matrix σ σ R) (hg : MatrixCond_33 s g) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with hSubEqD
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with measurableEquivPiFinSuccAbove
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : MatrixCond_33 (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have hdetAux : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have hresp : ArithAllDegreesFormCond_86 o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows hdetAux hresp)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this
/-- 用归纳法证明该结论。 -/
private theorem matrixMatrixCond_3 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g →
      Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | hNeA
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, hminAux⟩ := s.exists_min_image o hNeA
    refine pushNotAux_4 hT hmul φ hφ hk hminAux (fun g hg hd ho hu => ?_) g hg hd ho
    refine matrixMatrixCond hT hmul hk hu (fun g hg hd ho hkkCore hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact updateInverse hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (hkkCore ▸ hu) hr
end FinsuppWt
section Witt
variable {p : ℕ} [Fact p.Prime] [NeZero p]
omit [NeZero p] in
/-- 逐点验证OrthonormalCond。 -/
private lemma wittVectorConstantCoeff_2 {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (WittField p)}
    (hG : IsUnit G.det) {M : Matrix σ B (WittField p)} (hM : OrthonormalCond M) : OrthonormalCond (G * M) := by
  let φ : WittField p →+* PFC p := WittVector.constantCoeff
  have hc : ∀ x : WittField p, x.coeff 0 = φ x := fun _ => rfl
  have hIsUnitEqBy_4 : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have hLinearIndependentEqHM : LinearIndependent (PFC p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 hLinearIndependentEqHM)
  have h := (Matrix.linearIndependent_rows_of_isUnit hIsUnitEqBy_4).map' _ hinj
  unfold OrthonormalCond
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl
/-- 分情形证明乘积恒等式。 -/
private theorem mulEq_139 {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ}
    (hξ : BaseSubmZModBotData ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → MSS → ZMod (p ^ n)) (hZImpl : LocU fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (hlev : ∀ α γ, o α ≤ o γ → ∀ m, subMemL (fun j => a (α, j)) m ≤ subMemL (fun j => a (γ, j)) m)
    (G : Matrix σ σ (WittField p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (WittField p)) (hM : OrthonormalCond M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (WittField p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (WittField p), OrthonormalCond M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : WittField p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc aMemB
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M =
        M.updateRow b (M b + ((p : WittField p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.mvPDvdEval Z M a b c 0 x hbc hZImpl hM fun m => hlev b c aMemB m
  have hD : ∀ d : σ → WittField p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d hZImpl hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (wittVectorConstantCoeff_2 hh.1 hM), hh.2 M hM]⟩
  exact (matrixMatrixCond_3 hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM
end Witt
/-- 用外延性验证TypCondCond_2。 -/
theorem matrixMulApply_4 : TypCondCond_2 := by
  intro hAdjoinEqBy_2 A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho hdetAux hg
  have hmapAux : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) =
      g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdetAux
  have hMapRingHomEq : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have hlev : ∀ α γ, o α ≤ o γ → ∀ m,
      subMemL (fun j : Fin n => cardIffValuationEq o (α, j)) m ≤ subMemL (fun j : Fin n => cardIffValuationEq o (γ, j)) m := by
    intro α γ hαγ m
    rw [(hAdjoinEqBy_2 S o ho).2.2.1 α m, (hAdjoinEqBy_2 S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold MatrixCond_2
    rw [hmapAux]
    exact wittVectorConstantCoeff_2 hG hw
  · unfold SubRead.mvPEqEval
    rw [hmapAux]
    exact mulEq_139 (S.cont P hP).matNeZero E hE (cardIffValuationEq o) o hlev _ hG hMapRingHomEq _ hw
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
namespace TopBotCond_2
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 汇集weight、range等数据。 -/
structure NumHt (L : LiftData A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.ratFuncSubmodule ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤
      Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  arithmeticOrder : 2 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.logA ∧ L.h ≤ L.top ∧
      (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.logA + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (K + 2) L.ρ (K + 2) +
        (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤ L.h ∧
    k * L.top + logAux_6 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.TrdegOverCondition ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  lamBinEntropy_2 : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η +
      ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  placeForm : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤
      k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧
      r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 /
      (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε
set_option maxHeartbeats 1000000 in
/-- 清分母后证明NumHt。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : NumHt L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, lamBinEnt, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩,
      ⟨sz, -, H1, x⟩, ⟨-, dl, TrdegOverCondition, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Core : (1 : ℝ) ≤ L.U := by linarith
  have rkEqSm : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Core hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Core
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have algMap6 : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have lieAux_5 : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [rkEqSm (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (lieAux_5.trans (pow_le_pow_right₀ U1Core hi))
  have valueNeZero_21 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have hLeTransEq_7 : L.x ≤ L.J := le_trans (le_trans (by linarith)
      (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := by linarith
  have coeffIffRange : m * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMulEq_17 : (m : ℝ) * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
  have facBd : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    le_trans (by linarith [rkEqSm (show 0 < 9 by norm_num)])
        (le_mul_of_one_le_right (by positivity) lamEqInl)
  have hLeTransEq_14 : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have c0 := L.S.bGt.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMulEq_17 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ratFuncSubmodule →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have logAbs : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hJA : L.J ≤ L.h := by
    rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ U1Core (show 3 ≤ 30 by norm_num)).trans
        lam).trans
      (le_self_pow₀ lamEqInl two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftData.top, LiftData.h]; field_simp
  have logA : L.logA = (L.U : ℝ) ^ 2 * L.h := by rw [LiftData.logA, LiftData.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have pSL : 0 ≤ L.top := h0.trans hT
  have hPowEq_41 : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ LamAlgebraicNumbersCondition two_ne_zero) (by positivity)) l₃
  have valueNeZero_2 : 0 ≤ L.μ₁ := le_trans (by positivity) hPowEq_41
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hAevalEq_11 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftData.ε]; field_simp
  have hPowEqLeOfMulLeMulLeft : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hAevalEq_11, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans
        (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial])
        (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (rkEqSm hij) t0)
  have hMulEqLeMulOfOneLeLeft_7 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1Core
  refine ⟨⟨by rw [algMap6, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast hLeTransEq_14⟩,
    ⟨hm ▸ coeffIffRange, ?_, ex, by linarith, hLeTransEq_7⟩, ?_,
        ⟨h0, logA ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r tendstoGtAtTop r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1Core (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left
        (le_abs_self D) L.S.hValueNonneg_3).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _)
          (by positivity))).trans_eq
      (by rw [LiftData.top]; ring)
    have a₂ : c * L.logA ≤ (L.U : ℝ) ^ 3 * L.h :=
      (mul_le_mul_of_nonneg_right hc (logA ▸ by positivity)).trans_eq (by rw [logA]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, log7]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14)
        (mul_nonneg (by linarith) (logAbs (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) R1A)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((logAbs (by linarith)).2.trans (by linarith)) (logAbs (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (logAbs (by linarith)).1
        ((logAbs (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 0 < 14 by norm_num)]) hMulEq_17 (by positivity)
          (by positivity)))
    have t₃ := w xNeZeroIsHomogeneousXNotMem (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) :=
        mul_le_mul (by linarith) impCastHomEq (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ U1Core (by norm_num))
            (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans
            (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [LiftData.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, logAux_6, algMap6]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hMulEqOneLeMulOfOneLeOfOneLe_3
    have t := term (i := 60) (logAbs one').1 ((logAbs one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ U1Core (show 7 ≤ 60 by norm_num)]) hMulEq_17 (by positivity)
          (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [rkEqSm (show 6 < 14 by norm_num), one 6]) pSL
    linarith
  · rw [algMap6]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [rkEqSm (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) TrdegOverCondition
  · exact mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 32 by norm_num)]) pSL
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right hMulEq_17
        (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.hValuePos_2.le)
    have a₂ := mul_le_mul_of_nonneg_right lieAux_5 (zero_le_one.trans LamAlgebraicNumbersCondition)
    have a₃ := w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.lamBinEntropy_2 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w valueNeZero_2 (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans U1Core) valueNeZero_2]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.hValuePos_2.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity))
                (mul_nonneg (by positivity) L.S.hValueNonneg_3) (by positivity)
        _ = _ := by rw [hAevalEq_11]; ring⟩
    rw [eK, algMap6, ← hε]
    linarith [pow_le_pow_right₀ U1Core (show 7 ≤ 25 by norm_num),
        mul_nonneg (pow_nonneg (zero_le_one.trans U1Core) 6) ε0.le]
  · rw [← hε]
    have two_le_l := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendstoGtAtTop two_ne_zero).1
        (by linarith)
    have hMulLeMulOfNonnegLeftEq_34 := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans U1Core)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ tendstoGtAtTop (by positivity) two_ne_zero).1 (by
      have := w two_le_l (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans U1Core) two_le_l])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left valueNeZero_21.le U1Core],
      (div_le_div_of_nonneg_left two_le_l (by norm_num) U).trans (by linarith), ?_⟩
    rw [LiftData.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans hMulLeMulOfNonnegLeftEq_34) (zero_le_one.trans LamAlgebraicNumbersCondition),
      mul_nonneg (mul_nonneg (zero_le_one.trans U1Core) two_le_l) (zero_le_one.trans LamAlgebraicNumbersCondition)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    rw [q₁, q₃, eK, ← hε, hAevalEq_11]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans U1Core) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1Core (show 7 ≤ 25 by norm_num)]
end TopBotCond_2
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M40349 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
/-- 由hR推出LogLog。 -/
theorem sumRed (sum : SupportMonomialScalarColumnImage) (red : SupportMonomialBelowCond) : LogLog :=
  fun A y z R hR xEqZero sr8 hy hz => ⟨sum A y z R hR xEqZero sr8 hy hz, (red A y z R hR xEqZero sr8 hy hz).1,
    (red A y z R hR xEqZero sr8 hy hz).2⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end

/- P.M97404 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime]
/-- 分情形证明OrthonormalCond。 -/
private theorem unfoldLinearIndependentIff {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (WittField p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : OrthonormalCond w := by
  unfold OrthonormalCond
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero])
        (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)
/-- 由定义得OrthonormalCond。 -/
private theorem matrixGt_28 {A : Type} (v : A → WittField p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    OrthonormalCond (Matrix.of fun (_ : Unit) => v) :=
  unfoldLinearIndependentIff _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)
/-- 分情形证明WittField。 -/
private theorem zDivisibility (x : WittField p) (h : x.coeff 0 = 0) : (p : WittField p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : WittField p) ^ k * b, by ring⟩
/-- 用归纳法证明所需的t存在。 -/
private theorem expBd5 (n : ℕ) (x : WittField p) : ∃ t : ℕ → PFC p,
    (p : WittField p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : WittField p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := zDivisibility (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := PFC p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : WittField p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : WittField p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : WittField p) ^ c * WittVector.teichmuller p (t c) +
          (p : WittField p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : WittField p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : WittField p) ^ (n + 1) * z := by rw [hz]; ring
section TruncCarrier
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}
/-- 按条件分段定义arithAllDegreesForm_48。 -/
private def arithAllDegreesForm_48 (a : A) (k : J → A) (s : J → WittField p) (l : A) : WittField p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0
/-- 按条件分段定义matrixAux_184。 -/
private def matrixAux_184 (k : J → A) (s : J → WittField p) (b : Fin N × J) : A ⊕ (Fin N × J) → WittField p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0
/-- 逐点定义matrixAux_393。 -/
private def matrixAux_393 (a : A) (k : J → A) (s : J → WittField p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (WittField p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithAllDegreesForm_48 a k s) 0) (matrixAux_184 k s)
/-- 以求和定义matrixAux_677。 -/
private def matrixAux_677 (a : A) (k : J → A) (s : J → WittField p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (WittField p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithAllDegreesForm_48 a k s) 0 - ∑ j ∈ t, matrixAux_184 k s (i, j)) fun j =>
      matrixAux_184 k s (i, j)
/-- 按条件分段定义matrixAux_420。 -/
private def matrixAux_420 (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0
variable {a : A} {k : J → A} {s : J → WittField p}
omit [Fintype J] in
/-- 分情形证明系数为零。 -/
private theorem matrixEqZero_79 (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (matrixAux_184 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [matrixAux_184, h, hka _ h]
  · simp [matrixAux_184, h]
omit [DecidableEq J] in
/-- 分情形证明两项为一。 -/
private theorem oneEq_161 (hka : ∀ j, k j = a → s j = 0) : arithAllDegreesForm_48 a k s a = 1 := by
  simp only [arithAllDegreesForm_48, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]
/-- 化简后证明OrthonormalCond。 -/
private theorem matrixAux_352 (hka : ∀ j, k j = a → s j = 0) :
    OrthonormalCond (matrixAux_393 (N := N) a k s) := by
  refine unfoldLinearIndependentIff _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [matrixAux_393, oneEq_161 hka]
    | some b => simp [matrixAux_393, matrixAux_184]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [matrixAux_393] using matrixEqZero_79 hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [matrixAux_393, matrixAux_184, hb]
/-- 分情形证明OrthonormalCond。 -/
private theorem matrixAux_561 (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    OrthonormalCond (matrixAux_677 a k s i t) := by
  refine unfoldLinearIndependentIff _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, matrixAux_184 k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [matrixAux_184, h, hka _ h]
        · simp [matrixAux_184, h]
      simp [matrixAux_677, oneEq_161 hka, Finset.sum_apply, this]
    | some j => simp [matrixAux_677, matrixAux_184]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [matrixAux_677] using matrixEqZero_79 hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [matrixAux_677, matrixAux_184, hj]
/-- 用外延性验证幂恒等式。 -/
private theorem matrixEq_841 (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (matrixAux_677 a k s i t).updateRow none
        (matrixAux_677 a k s i t none + ((p : WittField p) ^ 0 * -1) • matrixAux_677 a k s i t (some j)) =
      matrixAux_677 a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, matrixAux_677, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [matrixAux_677, Matrix.updateRow_ne]
/-- 分情形证明matrixAux_677恒等式。 -/
private theorem matrixEq_786 (i : Fin N) :
    matrixAux_677 a k s i Finset.univ none = fun β => ((matrixAux_420 (J := J) a i β : ℤ) : WittField p) := by
  funext β
  cases β with
  | inl l =>
    simp only [matrixAux_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, matrixAux_184,
      arithAllDegreesForm_48, matrixAux_420]
    split_ifs <;> simp
  | inr b =>
    simp only [matrixAux_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, matrixAux_184,
      matrixAux_420, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end TruncCarrier
section Rule
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ρ : SubmZModCarrier W n} {κ : ℝ}
/-- 按条件分段定义arithAllDegreesForm_59。 -/
private def arithAllDegreesForm_59 {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0
/-- 逐点验证和式恒等式。 -/
private theorem sumEq_277 {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    arithAllDegreesForm_59 j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, arithAllDegreesForm_59 j₀ (e i) := by
  funext q
  simp only [arithAllDegreesForm_59, Finset.sum_apply]
  split_ifs <;> simp
/-- 逐点验证j₀恒等式。 -/
private theorem smulApplyEq {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    arithAllDegreesForm_59 j₀ (c • e) = c • arithAllDegreesForm_59 j₀ e := by
  funext q
  simp only [arithAllDegreesForm_59, Pi.smul_apply]
  split_ifs <;> simp
/-- 逐点验证j₀恒等式。 -/
private theorem singleEq_81 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    arithAllDegreesForm_59 j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, arithAllDegreesForm_59 j₀ (Pi.single α 1) := by
  rw [← sumEq_277]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]
/-- 整理多项式得和式恒等式。 -/
private theorem sumEq_247 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (arithAllDegreesForm_59 j₀ e x : ℝ) * Ultralimits.cardEqT σ n κ x y * (arithAllDegreesForm_59 j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [arithAllDegreesForm_59, Ultralimits.cardEqT, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring
/-- 化简后证明两项为零。 -/
private theorem valueEqZero_708 (hρ : BaseSubmZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (hE : LocU fun ω α => E α ω)
    (hw : OrthonormalCond w) :
    ρ E w 0 = 0 := by
  simpa [RMA.zero_smul'] using hρ.smul E w 0 0 hE hw
omit [NeZero p] in
/-- 用归纳法证明和式恒等式。 -/
private theorem sumEq_404 {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = (APF.RMA.box (Φ a) (Φ b))) (add' : ∀ a b, Φ' (a + b) = (APF.RMA.box (Φ' a) (Φ' b)))
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]
/-- 逐点验证j₀恒等式。 -/
private theorem singleEqMatrix_3 (hρ : BaseSubmZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (hE : LocU fun ω α => E α ω)
    (hw : OrthonormalCond w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (arithAllDegreesForm_59 j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [arithAllDegreesForm_59, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [arithAllDegreesForm_59, this]
/-- 整理多项式得距离恒等式。 -/
private theorem distEqSum_3 (hρ : BaseSubmZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p))
        (hE : LocU fun ω α => E α ω)
    (hw : OrthonormalCond w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (arithAllDegreesForm_59 j₀ e)) (ρ E w (arithAllDegreesForm_59 j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [distEqMatrix, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      sumEq_247,
    sumEq_247, sumEq_247]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring
/-- 逐点验证Matrix.of恒等式。 -/
private theorem matrixEq_546 (hρ : BaseSubmZModBotData ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → MSS → ZMod (p ^ n)) (E : A ⊕ B → MSS → ZMod (p ^ n))
        (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : LocU fun ω α => Z α ω) (hE : LocU fun ω α => E α ω) (v : A → WittField p)
    (hvAux : OrthonormalCond (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have evalEqZero_3 : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, hEZ]
  have hZ' : LocU fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [evalEqZero_3] using hZImpl
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' hvAux
  simp only [evalEqZero_3] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]
/-- 逐点验证LocU等条件同时成立。 -/
private theorem zModEq_147 (hρ : BaseSubmZModBotData ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → MSS → ZMod (p ^ n)) (hE : LocU fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : WittField p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (ResGeo.cardEqSubtype f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : OrthonormalCond (1 : Matrix Unit Unit (WittField p)) :=
    unfoldLinearIndependentIff _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (WittField p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule
section CastMatrixCond
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ρ : SubmZModCarrier W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → WittField p}
/-- 按条件分段定义elimAux_52。 -/
private def elimAux_52 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0
/-- 逐点定义elimAux_120。 -/
private def elimAux_120 (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹
/-- 用归纳法证明matrixAux_677恒等式。 -/
private theorem matrixEq_776 (hρ : BaseSubmZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (matrixAux_677 a k s i t) (arithAllDegreesForm_59 j₀ fun _ => 1) =
        ρ E (matrixAux_677 a k s i ∅) (arithAllDegreesForm_59 j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← matrixEq_841 i hj]
    exact hρ.mvPDvdEval E _ _ none (some j) 0 (-1) (by simp) hE
        (matrixAux_561 hka i t) fun _ => le_rfl
/-- 逐点验证matrixAux_393恒等式。 -/
private theorem matrixEq_592 (hρ : BaseSubmZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (matrixAux_393 a k s) (arithAllDegreesForm_59 j₀ (elimAux_52 i)) =
      ρ E (matrixAux_677 a k s i Finset.univ) (arithAllDegreesForm_59 j₀ fun _ => 1) := by
  rw [matrixEq_776 hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (matrixAux_352 hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, matrixAux_393, matrixAux_677]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, arithAllDegreesForm_59, elimAux_52]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [arithAllDegreesForm_59, elimAux_52, this]
/-- 逐点验证和式恒等式。 -/
private theorem mul2 (hρ : BaseSubmZModBotData ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → MSS → ZMod (p ^ n))
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (matrixAux_393 a k s) (arithAllDegreesForm_59 j₀ (elimAux_120 (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (matrixAux_393 a k s) (∑ i, arithAllDegreesForm_59 j₀ (elimAux_52 i)) := by
  rw [← hρ.smul _ _ _ _ hE (matrixAux_352 hka), ← sumEq_277, ← smulApplyEq]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [elimAux_120, elimAux_52, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [elimAux_120, elimAux_52, Finset.sum_apply]
/-- 清分母后证明距离恒等式。 -/
private theorem distEqCard_2 (hρ : BaseSubmZModBotData ζ ρ κ) (Z : A → MSS → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → MSS → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : LocU fun ω α => Z α ω)
    (hE : LocU fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s) (Pi.single ((), j₀) 1))
        (ρ E (matrixAux_393 a k s) (arithAllDegreesForm_59 j₀ (elimAux_120 (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have hvAux : OrthonormalCond (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s) :=
      matrixGt_28 _ a (by simp [oneEq_161 hka])
  rw [matrixEq_546 hρ Z E hEZ hZImpl hE _ hvAux,
    show (Matrix.of fun _ : Unit => Sum.elim (arithAllDegreesForm_48 a k s) (0 : Fin (N + 1) × J → WittField p)) =
      Matrix.of fun _ : Unit => matrixAux_393 a k s none from rfl,
    ← singleEqMatrix_3 hρ E _ hE (matrixAux_352 hka) none j₀,
        distEqSum_3 hρ E _ hE (matrixAux_352 hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [elimAux_120]
  field_simp
end CastMatrixCond
/-- 用反证法证明LamGamCond_4。 -/
theorem lamHZ_3 : LamGamCond_4 := by
  intro p _ _ W _ D S U lam m hU hI ok coreAux_95 o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl hw _
  have hZ' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) := polyIdGt hZImpl fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → WittField p := fun l => ((u⁻¹ : (WittField p)ˣ) : WittField p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have hMatrixEq_94 : OrthonormalCond (Matrix.of fun (α : Unit) l => ((u⁻¹ : (WittField p)ˣ) : WittField p) * w α l) :=
    matrixGt_28 w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => expBd5 (m + 1) (w₀ l)
  let t' : A → ℕ → PFC p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → WittField p := fun j =>
      (p : WittField p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have idealEq_2 : ∀ l, (p : WittField p) ^ (m + 1) ∣ w₀ l - arithAllDegreesForm_48 a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, oneEq_161 hka, sub_self]
      exact dvd_zero _
    · have e : arithAllDegreesForm_48 a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : WittField p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : WittField p) ^ c * WittVector.teichmuller p (t l c))]
        simp [arithAllDegreesForm_48, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have hZModEq_2 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (WittField p)ˣ) : WittField p)) hZImpl hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ hZImpl hMatrixEq_94 fun _ l => idealEq_2 l)
  have hZModEq : finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (hAevalIffEval.2.unit _ w _ (fun _ => ((u⁻¹ : (WittField p)ˣ) : WittField p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (hAevalIffEval.1.1.congr _ _ _ _ hZ' hMatrixEq_94 fun _ l => (pow_dvd_pow _ (by omega)).trans (idealEq_2 l))
  rw [hZModEq_2, hZModEq]
  have key : ∀ N : ℕ, dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.indepFunGt (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z hZImpl hZImpl
    have hY' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω) :=
        polyIdGt hY fun _ => by omega
    have facBd := matrixAux_352 (N := N + 1) hka
    have d₁ := distEqCard_2 hξ.2 Z (Sum.elim Z V) (fun _ => rfl) hZImpl hY hka ⟨o, ho⟩
    have d₂ := distEqCard_2 hAevalIffEval.2 (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := mul2 hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := mul2 hAevalIffEval.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have statement_eq_proof_type : ξ (Sum.elim Z V) (matrixAux_393 a k s) (arithAllDegreesForm_59 ⟨o, ho⟩ (elimAux_120 (N + 1))) =
        finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s)
          (arithAllDegreesForm_59 (Fin.last o) (elimAux_120 (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := valueEqZero_708 hξ.2 _ _ hY facBd
      have z₂ := valueEqZero_708 hAevalIffEval.2 _ _ hY' facBd
      beta_reduce at z₁ z₂
      refine sumEq_404 (fun b => ξ (Sum.elim Z V) (matrixAux_393 a k s) b)
        (fun b => finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY facBd) (fun b b' => hAevalIffEval.2.add _ _ b b' hY' facBd)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := matrixEq_592 hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := matrixEq_592 hAevalIffEval.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, singleEq_81, singleEq_81]
      have cf := matrixAux_561 hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := valueEqZero_708 hξ.2 _ _ hY cf
      have y₂ := valueEqZero_708 hAevalIffEval.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine sumEq_404 (fun b => ξ (Sum.elim Z V) (matrixAux_677 a k s i Finset.univ) b)
        (fun b => finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω))
            (matrixAux_677 a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => hAevalIffEval.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := singleEqMatrix_3 hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := singleEqMatrix_3 hAevalIffEval.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [matrixEq_786]
        have i₁ := zModEq_147 hξ.2 (Sum.elim Z V) hY (matrixAux_420 a i) (.inl a) (by simp [matrixAux_420])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := zModEq_147 hAevalIffEval.2 _ hY' (matrixAux_420 a i) (.inl a) (by simp [matrixAux_420])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.finsupp3 ok.pf i₁.1 () ⟨o, ho⟩,
            S.finsupp3 ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.addFilterEq (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (gam U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, ResGeo.polyEqMod (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : DerivationMatrixPosValuationData (matrixAux_184 k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [matrixAux_184], by simp [matrixAux_184, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [matrixAux_184, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [matrixAux_184, this]
        exact (coreAux_95 o ho ξ finIdx hξ hAevalIffEval (Sum.elim Z V)
            (Matrix.of fun _ : Unit => matrixAux_184 k s (i, j)) hY
          (matrixGt_28 _ (.inr (i, j)) (by simp [matrixAux_184])) leaf).symm
    rw [statement_eq_proof_type] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixAux_393 a k s)
      (arithAllDegreesForm_59 (Fin.last o) (elimAux_120 (N + 1)))
    have triA : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg triA d₂ d₁
  by_contra hNeA
  have hd : 0 < dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 hNeA) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * Fintype.card (A × Fin (m + 1))) /
      dist (finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithAllDegreesForm_48 a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * wtInner p (gam U) (gam U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith
end Arithmetic.AllDegreesForm
end
end

/- P.M67430 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SupportMonomialScalarColumnImage
/-- 由integral_nonneg推出A.B.scalarIm非负。 -/
theorem scalarNonneg (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.scalarIm ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg
/-- 化简后证明Summable。 -/
theorem summGtLog2 (eq : PrimesSupportMonomialCond_3) (fin : SupportMonomialSummableCond) {A : SmMask} {y z : A.M.F} {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.scalarIm ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i xEqZero sr8 hy hz).2
/-- 由stepEqIoc推出积分恒等式。 -/
theorem stepEqIoc_3 {A : SmMask} {y : A.M.F} {R : ℝ} (hy : StepLog y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.idlEqP (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.idlEqP (y.step (i * 1)) :=
  StepLog.stepEqIoc one_pos hy A.idlEqP A.degEqZero A.degEqZero2 (by rwa [mul_one])
/-- 由线性关系推出对数的上界。 -/
theorem primesLeLog (merge : ConvIndex.SubPrimesCond) (sup : SummableNeTopOfTsumNeTop.SubCond_5) {A : SmMask} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.scalarIm ℓ y z ≤
      A.D y + A.D z - A.D ((APF.RMA.box (y) (z))) + 96 * R * Real.log (2 * R) := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) xEqZero sr8 my idealMvPolynomial A.idlEqP A.degEqZero (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have isIntegralZMod := stepEqIoc_3 my (r := R) le_rfl
  have isIntegralAux := stepEqIoc_3 idealMvPolynomial (r := R) le_rfl
  have hBoxEq_4 := stepEqIoc_3 (my.box one_pos idealMvPolynomial) (r := 2 * R) (by push_cast; linarith)
  push_cast at hBoxEq_4
  simp only [SmMask.D, isIntegralZMod, isIntegralAux, hBoxEq_4]
  linarith
end SupportMonomialScalarColumnImage
open SupportMonomialScalarColumnImage in
/-- 由多项式不等式推出该结论。 -/
theorem finSumLeTsum (merge : ConvIndex.SubPrimesCond) (sup : SummableNeTopOfTsumNeTop.SubCond_5) (eq : PrimesSupportMonomialCond_3)
    (fin : SupportMonomialSummableCond) : SupportMonomialScalarColumnImage := by
  intro A y z R hR xEqZero sr8 hy hz
  refine ⟨fun ℓ => scalarNonneg A ℓ y z, fun s => ?_⟩
  have hs := (summGtLog2 eq fin xEqZero sr8 hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg A ℓ y z)
  have ht := primesLeLog merge sup hR xEqZero sr8 hy hz
  have diffExp : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.scalarIm _ y z)]
  nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

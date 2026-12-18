import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldVanishing2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer5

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 在加法、乘法和乘方下逐次放宽界，把各项常数纳入以二为底的幂塔。 把整数环上点的消失条件写成格表达式，估计相对维数和系数大小。 -/

/- P.M65696 -/
section
namespace Arithmetic.E.UFRep

theorem varArith : VarRepInlCondLiouvilleData where
  var := arithmeticElimInr
  leAddRightGood := arithmeticAux_83
  rep := InlH.arithmeticFilter_2
  arithmeticArithFilter := InlH.arithmeticArithFilter
  fib := PminBigOperatorsTheory.offDataArith
  arithmeticAux_71 := PminBigOperatorsTheory.arithmeticAux_71
  steps :=
    let ⟨e1, e2, i1A, w1A, mk, isHomogEqSum, prodEqMul, r1, r2, _, sumSm2⟩ := BdH.hUSupAtomDeg
    ⟨e1, e2, i1A, w1A, mk, isHomogEqSum, prodEqMul, r1, r2, sumSm2⟩
  cardBd := UnivFilterH.indepTop arithmeticElimInr arithmeticAux_83 InlH.arithmeticFilter_2
  exact := ValMvP.bGt
  unifEqRoot := AtomRulesTh.WinWt.rulesForAllData AtomRulesTh.cardDep AtomRulesTh.relativeInequalityAtDistCond AtomRulesTh.hokRelativeInequalityAt AtomRulesTh.ruleUnfold
      AtomRulesTh.WinWt.ruleForAllData

end Arithmetic.E.UFRep
end

/- P.M07491 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

set_option maxRecDepth 5000 in
/-- 逐步推得条件 ArithCondTypCond。 -/
theorem hyHi : ArithCondTypCond := by
  intro parAux_21 fderivAux_19 lamAux_85 hyAux_4 hyAux_3 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.valueNonneg_10
  have hByEq_2 := hK.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have hTraceIntermediateField : 0 ≤ K.S.algIndepEqZero := Real.sqrt_nonneg _
  have hTrdegEq := hK.oneBound_26
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.powLeF (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.oneLeLam 59
    push_cast at h₁
    linarith
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 < K.S.card := by
    refine hK.xLtCard ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hPowEq_34 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num))
  have hlowAux := (hyAux_3 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') hPowEq_34)
  have hLow3 := (hyAux_3 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) hPowEq_34)
  have hπ := hK.arithmeticOrder.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.ssrMvP Z w d x f j m →
      K.S.SmBd Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (parAux_21 K.S).mono hx.2 le_rfl fun P hP hR => (lamAux_85 K.S P Z w d x f _ hP hR).opTgt x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := hyAux_4 K.S Z w a b y y' e e' _ _ _ hF hlowAux hLow3 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') hAddLeFoldl
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (fderivAux_19 K.S a b).2.2⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits

private theorem arithmeticAllDegreesForm_14 {σ : Type} [Fintype σ] (Z : σ → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]

private theorem locAux_34 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16)
    (hZImpl : ∀ α, ResGeo.Loc (Z α)) (β : τ) : ResGeo.Loc (eNNRealId φ Z β) :=
  (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ v β

/-- 利用单调性证明条件 HeightTransferCond_6。 -/
theorem varArithHComp : HeightTransferCond_6 := by
  intro X _ _ _ σ _ Z pt hZImpl
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      liftCond_216, dvdTrans_2,
    -, -, -, -, -⟩ := E.UFRep.varArith.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact arithmeticAllDegreesForm_14 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : saMvP (submodAux_21 g (submodAux_21 g' Z)) (submodAux_21 g (eNNRealId φ' Z)) p' :=
        hHComp_2 _ _ _ g (fun α => (hZImpl α).locA g') (locAux_34 φ' Z hZImpl) hg'
      have h2 : saMvP (eNNRealId φ' (submodAux_21 g Z)) (eNNRealId φ' (eNNRealId φ Z)) p :=
        hzAux_2 (submodAux_21 g Z) (eNNRealId φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact dvdTrans_2 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ pt' ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt) + (dist (g • pt) pt + dist pt pt') :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist pt' pt + (dist (g • pt) pt + dist pt pt') := by rw [dist_smul]
      _ ≤ δ + 2 * dist pt pt' := by rw [dist_comm pt' pt]; linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)

namespace SubmodSubgroupEquivCond_3

variable {A : SmMask} {n : ℕ} {K : RealDep A n}

set_option maxRecDepth 5000 in
/-- 利用单调性证明平方根的比较关系。 -/
theorem mulBoundAux_151 (hK : K.LamLowDepData) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.erA 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.erA 60 / 3 := by
  obtain ⟨hLog18, -⟩ := hK.nodes
  obtain ⟨hPadicIntEqMul, hSizeLePow, -, hErrEqMulLeMulOfNonnegRight⟩ := hK.cardGt2
  have hQ := hK.leTransOnePosLe
  have hNodes := hK.powBd2 60
  have hPowEq_180 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast hLog18
  have hk1Aux : (1 : ℝ) ≤ K.k := (hK.oneLeLam 122).trans hPowEq_180
  have he := hK.valPos4 60
  have kAux : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.erA 60 ^ 2 := by
    have h6Aux := Real.sq_sqrt kAux
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.hValuePos_2
  have hOneBd22 := hK.levelLeOne
  have hAddLeLog : 0 ≤ K.k * K.erA 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨hAddLeLog, ?_⟩, Real.sqrt_le_iff.2 ⟨hAddLeLog, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.erA 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have hlam : K.lam = (K.Q : ℝ) ^ 60 * K.erA 60 := by
      rw [hK.powEq_4 (a := 60) (i := 0) (j := 60) rfl, RealDep.LamLowDepData.lamEq_3]
    have hnk := hK.mulLeLam
    rw [hlam] at hnk
    have hPowEq_307 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have hQ2Aux : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have hE2Aux : 0 ≤ ((K.Q : ℝ) ^ 60 * K.erA 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.erA 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.erA 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.erA 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.erA 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.erA 60 ^ 2 := by rw [hPowEq_307]
        _ ≤ K.k * K.erA 60 ^ 2 := by gcongr
    have hk0Aux : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.erA 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.erA 60 / 3) ^ 2 := by ring

/-- 以 K.μ 为上界。 -/
theorem addBound_132 (hK : K.LamLowDepData) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, sqrt22, -, -, -, -, -, hAckBoundEqMulLeOfLeOneLeft⟩ := hK.nodes
  have hMulEq_55 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast sqrt22
  push_cast at hMulEq_55
  have hη := K.S.hValuePos_2
  have hOneBd22 := hK.levelLeOne
  have hD := hK.valuePos_12
  have hValEqValLeOneIff := hK.low.2.2.1
  have hByEq_2 := hK.lamBinEntropy_2.2.2
  have hValSubringNonneg_3 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.powLeF (i := 0) (j := 20) (by norm_num)
  have kAux : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.valueNonneg_10
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hPadicIntEqMul, hSizeLePow, -⟩ := hK.cardGt2
      exact_mod_cast le_trans hSizeLePow (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hPadicIntEqMul)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have hPowEqPowPos_7 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right hValSubringNonneg_3 (mul_nonneg kAux hD.le)).trans hByEq_2
  have hMulEqMulLeOfLeOneLeft_4 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ hOneBd22
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have hJA := hK.valuePos_3
      nlinarith
    nlinarith
  linarith

end SubmodSubgroupEquivCond_3

set_option maxRecDepth 5000 in
open SubmodSubgroupEquivCond_3 in
/-- 逐步推得条件 HeightTransferCond_24。 -/
theorem fibreHframe : HeightTransferCond_24 := by
  intro algMapGt _ atTopAlgebraMap fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc hNeA hilAux hinj hNle hFilterGt
    hrep hframe algMap147
  obtain ⟨hfin, hlab, hDy⟩ := hFilterGt
  obtain ⟨hLog18, sqrt22, hAddBound_22, hPowEq_31, -, hAlgebraMapBound_9, hNodes_5, hAckBoundEqMulLeOfLeOneLeft⟩ := hK.nodes
  have hk1Aux : 1 ≤ K.k := le_trans (hK.oneLePow 122) hLog18
  have hzDImpl : ∀ v, A.D (g v • y) = A.D y := fun v => A.actAbsEq (g v) hfin
  obtain ⟨C⟩ := K.S.bGt.evalEqMap.cardAux_4 K.k K.ρ₀ K.k N (fun v => g v • y) hinj hNle hk1Aux
    fun v => ⟨hfin.valStrictBd (g v), TransIsLtOne.mapTopBot hlab (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [hzDImpl]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have hJA := hK.oneBound_6
  have hFacE := hK.valuePos_12
  have hValEqValLeOneIff := hK.low.2.2.1
  have algMap148 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.matrixZModEqPow
  have hMulEq_55 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast sqrt22
  have hMulEq_134 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have hPowEqPowLePowLeft_5 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left hDy (Nat.cast_nonneg _)).trans hAddBound_22
  have hFinrankEqBy_14 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hPadicIntEqMul, hSizeLePow, -⟩ := hK.cardGt2
      exact_mod_cast le_trans hSizeLePow (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hPadicIntEqMul)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.bGt.evalEqMap.height C s hsN
    refine ⟨hf, hl.mono (sqrt22.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * varLocalHeight s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ hMulEq_134 hMulEq_55 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * logFinrank_2 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have hMinLeLeftEq : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have hJ0Aux : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right hMinLeLeftEq hJ0Aux]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (algMap148.trans hMinLeLeftEq) hJ0Aux]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have hallAux : K.S.EvalGtNcard ((1 : ℕ) * K.μ) fun P => MatrixCond_2 P w' ∧ ∀ v, K.S.MatrixCondZModCond P Z
        (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.psIdl)) w') a (g v • y) (K.erA 60)
          ((99 : ℕ) * K.π) :=
      (algMapGt K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (atTopAlgebraMap K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (algMap147 v).1 (algMap147 v).2⟩
    have hinj2 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h hNeA
      · exact absurd h.symm hNeA
      · rfl
    have hENNRealGt : ∑ _β : Unit, (eNNRealLeMetric n K.S.κ (fun j => a (α, j)) - eNNRealLeMetric n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (Arithmetic.E.PminBigOperatorsTheory.offDataArith.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.hValueNonneg_3 hilAux).2
    have hX : ∑ v, A.D (g v • y) + logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : varLocalHeight s + K.k + 1 ≤ 5 * K.J := by linarith
    have hFibreEq := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.erA 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) hinj2 (fun _ => hilAux) hENNRealGt hsN hPowEq_31 hX hT
      hallAux
    obtain ⟨hη₁, hη₂⟩ := mulBoundAux_151 hK
    have hm := addBound_132 hK
    refine (algMapGt K.S).mono hFibreEq ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.erA 60 := mul_nonneg (Nat.cast_nonneg _) (hK.valPos4 60).le
      linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits APF.ResGeo
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)

namespace SubmodSubgroupEquivCond_2

private theorem inlInrEqMul {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    valLtOne S (inlInr_5 a a) 0 = √2 * valLtOne S a 0 := by
  unfold valLtOne singleLe
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, inlInr_5, cardEqT]
  ring

end SubmodSubgroupEquivCond_2

/-- 逐步推得条件 HeightTransferDepCondCond_6。 -/
theorem transferArith : HeightTransferDepCondCond_6 := by
  intro finishAux transfer finishAux_3 finishAux_5 arithmeticCond A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c hZImpl hy hc
  obtain ⟨hSubmodCondEq, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, uXYAux, hArith_4, -, -, -, hArith_3, -⟩ := Arithmetic.E.arithmeticElimInr
  choose I hI using hZImpl.1
  obtain ⟨V, I', hdisj, hV⟩ := uXYAux (Finset.univ.biUnion I) z
  have elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := hArith_4 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      hZImpl (fun _ => le_rfl) (by simp [eventProb])
    simpa using h
  have hLocEqInr : ∀ β, Loc (V β) := fun β => elimAux_171.1 (.inr β)
  obtain ⟨g, hoff⟩ := hArith_3 Z V 0 hZImpl.1 hLocEqInr (by rw [hV.2]; exact hZImpl.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have relIndexAux_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    omega
  have bGt := arithmeticCond K hK
  have hSubmodCondEqBGt : K.SubmodCond_8 c (g • y) := (bGt.mv g y hSubmodCondEq.1).2.2.1 c hSubmodCondEq
  have ht := transfer K.S y (g • y) (bGt.low c y hSubmodCondEq hQ) (bGt.low c (g • y) hSubmodCondEqBGt hQ)
  refine ⟨g, V, elimAux_171, ⟨?_, ?_⟩, SubmodSubgroupEquivCond_2.inlInrEqMul K.S a⟩
  · have h := bGt.box c c y (g • y) hSubmodCondEq hSubmodCondEqBGt (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (finishAux K.S).mono ((finishAux K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.leMulOfOneLeLeftMulLeMulOfNonnegLe, hK.valueNonneg_10]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.MatrixCondZModCond P V w a (g • y) e (i * K.π) := by
        simpa using (finishAux_3 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 hZImpl.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := finishAux_5 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.algIndepEqZero hP hZImpl.1 hLocEqInr hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.oneBound_26])⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)

variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem rangeInclusionEqDep (hR : RangeInclusionDepDepData K dep τ) (β : InrD dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), rangeInc K τ (G.InrD.submatId β) = (i : ℕ) + 1 ∧
      algMap K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.InrD.submatId β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ringHomMembership_2 (G.InrD.submatId β)).2.1
  unfold rangeInc at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem depEqRange_3 (u : ℤ) (β : InrD dep) {i : Fin (K.Q ^ 13 + 1)}
    (hrrAux : rangeInc K τ (G.InrD.submatId β) = (i : ℕ) + 1) (hb : algMap K dep τ (β, false) = .inl (β, i))
    (w : toLexA K dep → ℤ) :
    depAux_8 K dep τ u w (algMap K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (zModGtSub K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, depAux_8, hrrAux, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [zModGtSub, Nat.sub_zero]

section REqIsGaloisTheory
variable [DecidableEq ι]

private theorem depEqInl (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ) (x : DepMatrixCarrier K dep)
    (c : K.C) :
    depAux_21 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [depAux_21, topBot_2]

private theorem depEqInr (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ)
    (β : InrD dep) (c : K.C) :
    depAux_21 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.InrD.submatId β) c * v (.inr (β, true), ∅) := by
  simp [depAux_21, topBot_2]

private theorem depEqInr_2 (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ)
    (β : InrD dep) (c : K.C) :
    depAux_21 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [depAux_21, topBot_2]

private theorem depEq_42 (hR : RangeInclusionDepDepData K dep τ) (z : ι → K.C → ℤ)
    (v : toLexA K dep × K.C → ℤ) :
    dep11 K dep τ z v ∘ Prod.map (algMap K dep τ) id =
      matrixDep_3 K dep z (v ∘ Prod.map (algMap K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, dep11, matrixDep_3, topBot_2, hR.injectiveAux_2.eq_iff]
  rfl

/-- 逐点验证乘方的等式。 -/
private theorem depEq_31 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : toLexA K dep × K.C → ℤ) :
    powNeZero (depAux_8 K dep τ u) (depAux_21 K dep y v) ∘ Prod.map (algMap K dep τ) id =
      matrixDep_3 K dep (fun l I => y l I * u ^ rangeInc K τ l)
        (powNeZero (depAux_8 K dep τ u) v ∘ Prod.map (algMap K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, hrrAux, hb⟩ := rangeInclusionEqDep hR β
    have hsum : ∀ β' : InrD dep, ((β', false) : mat2 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, powNeZero, matrixDep_3, topBot_2, hsum]
    rw [depEqRange_3 u β hrrAux hb, depEqRange_3 u β hrrAux hb]
    simp only [zModGtSub, depEqInl, depEqInr, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hrrAux]
    simp only [algMap, depAux_8]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, powNeZero, matrixDep_3, topBot_2, algMap, depAux_8, depEqInr_2]
    simp

end REqIsGaloisTheory

private theorem depEqInl_4 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (β : InrD dep) :
    ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depAux_8 K dep τ u v (algMap K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ rangeInc K τ (G.InrD.submatId β) * v (.inr (β, false)) := by
  obtain ⟨i, hrrAux, hb⟩ := rangeInclusionEqDep hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [depEqRange_3 u β hrrAux hb, hrrAux]
  rfl

theorem depDepEq_2 : DepCondHeightTransferCond_6 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : RangeInclusionDepDepData K dep τ := hR K dep τ hN hS
  exact ⟨depEq_42 h, fun y v x c => depEqInl y v x c, depEq_31 h,
    depEqInl_4 h⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M57641 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 atomSupEq)

namespace StdOrderReductionHypothesesCond

theorem evalEq_133 {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : sm6 α} (hx : x.ForAllA q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem isUnitAux_11 {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hNeA : q ≠ p) :
    IsUnit ((q : ℕ) : WittVectorSubfieldCarrier p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (ResGeo.PFC p) p q).1 h
  exact hNeA ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end StdOrderReductionHypothesesCond

open StdOrderReductionHypothesesCond in
/-- 逐点验证条件 DepCondLiouvilleCond_7。 -/
theorem congruenceLiouville : DepCondLiouvilleCond_7 := by
  intro liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq liouvilleAux_22 liouvilleAux_23 liouvilleAux_27 congruence
    liouville reduction liouvilleAux_24 A T K s m Q' hK hT hOne hQ hQ' M hM hlpAux
  have hN : K.LamLowDepData := hK.num
  obtain ⟨hsh, hlen, hcard, -, equivFin2, hEquivFinIff, hHcardEquivFin_2, hHcardEquivFin⟩ := liouvilleAux_28 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.subsetAdjoinInlMem
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeIntermediateField : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  have logAux_165 : logNorm M ≤ K.Q * K.J :=
    hlpAux.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeIntermediateField) hN.valuePos_3.le)
  obtain ⟨a, haM, rulesAux_11⟩ := hPointRepEq K T.dep T.τ hK hsh (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM logAux_165
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := othersAux T a Q' M equivFin2 y e hK hQ' hEquivFinIff hcard hy
  obtain ⟨V⟩ := liouvilleAux_22 a hK hsh
  have hslAux : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω := fun r hr =>
    ⟨hHcardEquivFin_2 r hr, rulesAux_11 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := liouvilleAux_24 T a V s m Q' M m₀ equivFin2 y e c hN hT hOne hQ hM haM hy hslAux hc
    (liouvilleAux_23 a hN hsh V) (liouvilleAux_27 a hN hsh V) (congruence a hN hsh V) (liouville a hN hsh V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := Arithmetic.E.UFRep.varArith.unifEqRoot T s m hT
  let g : E.AtomRulesTh.RelativeAt T → G.DepTight T.dep (T.ι → K.C → ℤ) :=
    G.DepTight.map fun v : E.AtomRulesTh.Pt T => c v.1
  have hok : ∀ x ∈ (E.AtomRulesTh.unifEqRoot T s).map (fun x => x.map g), x.ForAllA a.SrLam := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact sm6.ForAllA.accCard (q := fun i => a.SrLam (g i)) (fun i hi => (sm6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have htLeRk : (((E.AtomRulesTh.unifEqRoot T s).map fun x => x.map g).map saMvP2).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (saMvP2 ∘ fun x : sm6 (E.AtomRulesTh.RelativeAt T) => x.map g) = saMvP2 :=
      funext fun x => atomSupEq g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, realAux_31, hPowBound_76, hSubringGtMvPoly, E', hEImpl, hred⟩ :=
    reduction a hN hsh V ((E.AtomRulesTh.unifEqRoot T s).map fun x => x.map g) M hok htLeRk hM logAux_165 m₀ hc.ne.1
      hc.ne.2
  have hLogBound_46 : IsUnit (((a.q : ℕ) : ℕ) : WittVectorSubfieldCarrier P.1) :=
    isUnitAux_11 a.q.2 fun h => realAux_31 (Subtype.ext h.symm)
  obtain ⟨w, withZeroA, hvalAux⟩ :=
    liouvilleAux_25 K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : WittVectorSubfieldCarrier P.1) ^ a.PrimrecConstCond l) hPW hEImpl fun l =>
      hSubringGtMvPoly.mul (hLogBound_46.pow _)
  have hσ := hN.lamLeSig
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.rkBd P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, mat2 T.dep × K.C, inferInstance, inferInstance, E', w, fun h => realAux_31 (Subtype.ext h), hPowBound_76,
    ?_, hEImpl, withZeroA, ?_, ?_, ?_⟩
  · rw [RealDep.LamLowDepData.sigEq_2]
    exact K.S.cont P hPW
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeIntermediateField
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.powLeF (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.powBd15
    linarith [hσ.1, hN.starPos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sigPosAux.le (by linarith [hσ.2, hN.lamStrictBd]) 3
      _ ≤ _ := (hN.subA P hPW).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ equivFin2, ∀ l, P.2 m₀ * ((a.q : ℕ) : WittVectorSubfieldCarrier P.1) ^ a.PrimrecConstCond l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v hvAux l
      rw [hc.val v hvAux l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have negYAux : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have realAux_44 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.powBd2 4) (by positivity), negYAux]
      have e4 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [e4]
      nlinarith [mul_le_mul_of_nonneg_left realAux_44 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomSupEq] at h1
    have h2 : (x.map g).eval (fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.DepTight.map fun v : E.AtomRulesTh.Pt T => y' v.1)).eval
          (subAux_29 (K.S.ξ P.1) E' w K.sig) := by
      rw [sm6.eval17, sm6.eval17]
      exact evalEq_133 (hHcardEquivFin x hx) fun i hi => (hvalAux (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M98711 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)

namespace OrderReductionHypothesesDepCond

private theorem sumBound_81 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := sumBound_81 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def encodeBd {α : Type} : sm6 α → List α
  | .atom a => [a]
  | .sup x y => encodeBd x ++ encodeBd y
  | .inf x y => encodeBd x ++ encodeBd y

private theorem encodeBoundEq_3 {α : Type} (x : sm6 α) : (encodeBd x).length = saMvP2 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [encodeBd, saMvP2, ih, ih']
  | inf x y ih ih' => simp [encodeBd, saMvP2, ih, ih']

private theorem encodeBoundForAllData {α : Type} (q : α → Prop) (x : sm6 α) :
    (∀ a ∈ encodeBd x, q a) → x.ForAllA q := by
  induction x with
  | atom a => intro h; exact h a (by simp [encodeBd])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [encodeBd, ha]),
      ih' fun a ha => h a (by simp [encodeBd, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [encodeBd, ha]),
      ih' fun a ha => h a (by simp [encodeBd, ha])⟩

end OrderReductionHypothesesDepCond

open OrderReductionHypothesesDepCond in
/-- 逐步推得条件 DepCondLiouvilleCond_9。 -/
theorem cardLtOfLtOfLe : DepCondLiouvilleCond_9 := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hMLeIntermediateField : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hLog18 : T.k ≤ K.Q := h.k.trans hMLeIntermediateField
  have hOneBound_44 : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => saMvP2 (r.K T.o)).sum :=
          sumBound_81 _ _ fun r _ => oneBd17 _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have hWordsEq := (E.UFRep.varArith.unifEqRoot T s m h).2.1
  set equivFin2 : List T.V := ((E.AtomRulesTh.unifEqRoot T s).flatMap fun x => (encodeBd x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with hEquivFinIff
  have hlen : equivFin2.length ≤ K.Q := by
    have h1 : ((E.AtomRulesTh.unifEqRoot T s).flatMap fun x => (encodeBd x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.AtomRulesTh.unifEqRoot T s).map fun x => ((encodeBd x).map fun i => i.y.1).length).sum
          = ((E.AtomRulesTh.unifEqRoot T s).map saMvP2).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, encodeBoundEq_3]
        _ ≤ 35 * m ^ 3 := hWordsEq
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [hEquivFinIff, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans hMLeIntermediateField, fun r hr => ?_,
    equivFin2, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (Arithmetic.G.InrD T.dep) ≤ Fintype.card T.ι * T.n :=
          E.AtomRulesTh.cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact hOneBound_44.trans hMLeIntermediateField
  · have hrule := h.wf.rule r hr
    have hK := hrule.2.1
    unfold Arithmetic.SmRules.K at hK
    rw [sm6.forAllD] at hK
    have hc : (Arithmetic.IhCases.c r.ω r.γ : Arithmetic.IhCases T.ι T.V).SrLam T.k := ((sm6.atomIff _ _).1 hK.1).1
    have hS : (Arithmetic.IhCases.t r.z r.T r.θ : Arithmetic.IhCases T.ι T.V).SrLam T.k := by
      have h1 := hrule.1
      unfold Arithmetic.SmRules.S at h1
      exact (sm6.atomIff _ _).1 h1
    simp only [Arithmetic.IhCases.SrLam] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hOverBd := hrule.2.2 f hf
    have ht : (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k :=
      (E.AtomRulesTh.ruleUnfold T h.wf r hr).2 f hf |>.2
    simp only [Arithmetic.IhCases.SrLam] at ht
    have hN : 0 < s.N := s.valPos7
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hLog18
      linarith [hS.2.1, ht.2.2]
    refine ⟨hOverBd.1, mul_nonneg hOverBd.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hOverBd.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine encodeBoundForAllData _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M06750 -/
section
namespace Arithmetic.ConstTuple.Sized
open APF APF.PPM.WCP

section powers
variable {a k s : ℕ}

theorem powLeMax (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem powBoundAux_94 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := powLeMax k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem powBoundAux_136 (hk : 1 ≤ k) (hs : s ≤ a) : arTuple k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * eCImpl k) = 4 * (k : ℝ) ^ 4 := by unfold eCImpl; field_simp; ring
  have hc : mvPolyBound k s 1 * eCImpl k = 20 * (k : ℝ) ^ 2 * intermediateFieldAux_2 k s := by unfold intermediateFieldAux_2; field_simp
  have q := powLeMax k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (powBoundAux_94 hk hs)
  unfold arTuple
  rw [he, hc, intermediateFieldEqPow k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end Arithmetic.ConstTuple.Sized
end

/- P.M25515 -/
section
namespace Arithmetic.RationalAbc
open APF APF.PPM.WCP ConstTuple ConstTuple.RuleSystem
open ConstTuple.Sized (powLeMax powBoundAux_94 powBoundAux_136)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem cardLeAdd_5 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (sgA ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

theorem cardLeAdd_8 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, subgroupAux_11 ι κ φ n s l ≤ n := fun l => by unfold subgroupAux_11; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : inrE (subgroupAux_11 ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (cardLeAdd_5 hι hκ hφ ha))
end

theorem powBoundAux_489 {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    WittVan.arIneq d n (intermediateFieldAux_7 k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * intermediateFieldAux_7 k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [powEq_58 k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (powBoundAux_94 hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * intermediateFieldAux_7 k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem powBoundAux_499 {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    gBA d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : gBA d n k s ≤ arTuple4 (n * a) (intermediateFieldAux_7 k s) :=
      powBoundLeTrans.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * intermediateFieldAux_7 k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (powBoundAux_94 (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [powEq_58 k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (powBoundLeTrans.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

/-- 给出 Real.log ((gBA d n k s + 2) * (k + 1)) 的上界。 -/
theorem logLePow_38 {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((gBA d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := powBoundAux_499 (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (gBA d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((gBA d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

/-- 清除分母后证明 toAffPt2 ι κ φ n s k。 -/
theorem powBoundLeRfl [CardAbs] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (hn0Aux : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : CardAbs.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (hCardBd12 : resultantIffRoots ι n s k ≤ WittVan.arIneq (Fintype.card ι) n (intermediateFieldAux_7 k s)) :
        toAffPt2 ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := powLeMax k
  have hX := powBoundAux_94 (s := s) hk le_rfl
  have hg := hCardBd12.trans (powBoundAux_489 hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a hn0Aux
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE hCardBd12
  -- 用 G 代表上式，随后只需处理这个新变量。
  generalize n + (4 * s + 15) * n = G at hg hw
  have hPolyEqZero_2 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ CardAbs.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : resultantIffRoots ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (powBoundAux_163 k s hk))
  have hMulLeMulLeftEq := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, intermediateFieldPos_2 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ intermediateFieldAux_2 k s / 2 := by
      rw [intermediateFieldEqPow k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos hXPos two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast hMulLeMulLeftEq
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (cardLeAdd_8 (s := s) hι hκ hφ ha hn0Aux)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (powBoundAux_136 hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [intermediateFieldEqPow k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ CardAbs.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (hMulLeMulLeftEq.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have diffExp := logLePow_38           (n := n) hk hs hι
    have heq : eCImpl k / k * (CardAbs.sz k : ℝ) = (CardAbs.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold eCImpl; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ CardAbs.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        CardAbs.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (resultantIffRoots ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

abbrev factorialBoundPowLePowRight (a s n : ℕ) : CardAbs where
  sz := towerSz2 a s n
  facBd k := by
    have h : (2 * k + 2) ^ 8 ≤ towerSz2 a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  normLePow d n M := min (WittVan.arIneq d n M) (arTuple2 d n M)
  powBoundAux_92 _ _ _ := min_le_right _ _

end Arithmetic.RationalAbc
end

/- P.M73618 -/
section
namespace Arithmetic.TowerConstsAux
open E modularCard

def ar16 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

end Arithmetic.TowerConstsAux
end

/- P.M55066 -/
section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open E BinaryForms BinaryForms.MonicCond
/-- 记录依赖规模 n 的次数指数。 -/
def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExpThry.max5 n * 530) ^ 2
/-- 把尺度 m 的三次幂乘以常数后提升至指定指数。 -/
def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
/-- 代入由 a 和 k 决定的降阶尺度，得到相应的阈值系数。 -/
def constantFamilyComparisonConstant_3 (n a k : ℕ) : ℕ := constantFamilyComparisonConstant n (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
/-- 先改换规模参数，再按放大因子调整阈值。 -/
def towerConstantsMax (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (RationalAbc.towerSz2 a a n k) + 1) * RationalAbc.towerSz2 a a n k
/-- 合成两次规模变换所需的常数函数。 -/
def towerConstantsMax_2 (n a : ℕ) : ℕ → ℕ := arithmeticAllDegreesForm_9
    (TowerConstsAux.ar16 (towerConstantsMax n (constantFamilyComparisonConstant_3 n)) (3 * a))
/-- 由型的次数和精度确定辅助系统的规模。 -/
def maxMaxCandidateOrder (q t : ℕ) : ℕ := sizeDepthFactorial q (cardMaxCandidateOrder (arithmeticMonicCond q) q t) + 1
/-- 取两项的较大者，使两种规模限制同时成立。 -/
def maxMaxCandidateOrder_2 (q t : ℕ) : ℕ := max (maxCandidateOrder q t ^ 2 + 11) (maxMaxCandidateOrder q t)
/-- 将规模界代入二元型估计的系数函数。 -/
def expFactorialFactorial_3 (q t : ℕ) : ℕ := FpDual.factorialAux_48
    (towerConstantsMax_2 (maxMaxCandidateOrder q t) (maxMaxCandidateOrder_2 q t)) q t
/-- 专取三次型及移位后的精度参数，记录外部系数。 -/
def expFactorial (t : ℕ) : ℕ := expFactorialFactorial_3 3 (t + 1)
/-- 在三次型对应的规模处计算次数指数。 -/
def expFactorialFactorial_2 (t : ℕ) : ℕ := maxConstantFamily (maxMaxCandidateOrder 3 (t + 1))
/-- 乘以九和指数的阶乘，为相对形式预留常数。 -/
def expFactorialFactorial (t : ℕ) : ℕ := 9 * expFactorial t * (expFactorialFactorial_2 t).factorial
end Arithmetic.AllDegreesForm.SlopeReduction

noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open NumberField Module
/-- 把对数次数的幂与根判别式的对数相加，再乘以系数 C。 -/
def exLogCard (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + logRootDiscr F)
/-- 固定斜率增量、次数指数和总系数，规定对所有数域的高度界。 -/
def HeightBound (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement.ht x ≤ (1 + ε) * AbcStatement.logarithmicRadical x + exLogCard E C F
/-- 对系数受控的无平方因子二元型，要求足够大的高度受素位计数约束。 -/
def NumFieldMvPolyCond_15 (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + exLogCard E C F ≤
        AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ heightOneSpectrumIntVal_2 q G a b
/-- 在两组指标的基数受限时，用统一的高度阈值保证性质 P。 -/
def NumFieldCardCond_4 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → exLogCard E (B k) F ≤ J → P F ι κ n s k (B k) J
/-- 在各权至多为一的系统上规定降阶所需的高度阈值。 -/
def Card10 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (J : ℝ), T.ArBd → RulesCond T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → exLogCard E (B T.k) F ≤ J → NormFinrankPrimeCond_3 F T (B T.k) J

/-- 由域次数及绝对判别式至少为一，推出误差项非负且随系数和指数单调。 -/
theorem logBound_18 (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F ∧
    (∀ C C' : ℕ, C ≤ C' → exLogCard E C F ≤ exLogCard E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ exLogCard E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscr F) ≤ exLogCard E C F) ∧
    ∀ C : ℕ, 0 ≤ exLogCard E C F := by
  have hD : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscr F) ≤
      exLogCard E C F := fun C c h => by
    rw [exLogCard]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold exLogCard
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold exLogCard
    positivity

end Arithmetic.AllDegreesForm.SlopeReduction
end
end

/- P.M58054 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.TowerConstsAux
open E APF MvPolynomial
open E.ConstStmt

/-- 用多项式估计证明有限类型的基数的比较关系。 -/
theorem cardBound_51 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (ArithCarrier ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (ArithCarrier_3 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ trEqMul k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have pointsAux_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have haaAux : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have hPowEqPowLePowLeft_31 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have hKBound_2 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [trEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end Arithmetic.TowerConstsAux

end

end

namespace Arithmetic.TowerConstsAux
open E modularCard E.LamStmt

theorem belowAux_3 {y c a b j : ℕ} (ha : BelowA 0 y c a) (hb : b ≤ 2 ^ j) :
    BelowA 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end Arithmetic.TowerConstsAux
end

/- P.M74499 -/
section
noncomputable section
namespace Arithmetic.AbcPoly
theorem toPrimeScale {n b C : ℕ} {c J t : ℝ} (h : Arithmetic.E.LogScale n b C c J t) :
    ExpBd.LogScale n b C c J t :=
  ⟨h.logBd7, h.hJBound, h.hBBd2, h.hPowBd14, h.hPowLeJ_4, h.hPowLeJ_3⟩

open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA E E.LeIffPrimes E.WidthExpThry

/-- 逐步推得关于积的断言。 -/
theorem containsSpecialLinearMax {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (hJA : t ^ (max5 n * 530) ≤ J)
    (diffExp : Real.log J ≤ t) : LogScale n (max5 n) (max5 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ max18 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ max18 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have prodEqMul : 2000 ≤ max18 2000 n := le_max_right _ _
  have expE : (max18 2000 n : ℝ) + 1 ≤ ((max18 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have rkEqSm : ∀ k ≤ max5 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJA
  have fromRowsEqMul : t ≤ J := by simpa using rkEqSm 1 (by unfold max5; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2
      (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (max5 n * 530) ≤ J := hJA
  have MvPolyTotalDegreeCond : ((max5 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((max5 n * 530 : ℕ) : ℝ) ≤ (max5 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (max5 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := diffExp
  exact ⟨diffExp, by linarith, by unfold max5; omega, ⟨MvPolyTotalDegreeCond, by linarith, by nlinarith⟩, hC,
    rkEqSm _ (by unfold max5; omega)⟩

theorem logLeT_2 {n K : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJA : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ max18 2000 n := Nat.cast_nonneg _
  have expE : (1 : ℝ) ≤ ((max18 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have analyticAtA : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans hJA)
  have rkEqSm : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

/-- 逐步推得条件 Ar94。 -/
theorem arithmeticCond_10 : Ar94 := by
  intro hL A d hc n J t 𝔖 hn hT hJA hDepPos_3 h𝔖 card
  have hB := containsSpecialLinearMax hT hJA (logLeT_2 hn hT hJA hDepPos_3)
  have hTBd5 : (20 : ℝ) ≤ t := by linarith [hB.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]
  have rkEqSm : ∀ k ≤ max5 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJA
  have lifts := hL d hc n J t hn hT hB.hPowLeJ_4 hDepPos_3
  have small : 3 * LeIffPrimes.srMem t < 1 - 1 / 2 := by
    have : LeIffPrimes.srMem t ≤ (20 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTBd5) 2
    linarith
  obtain ⟨ζ, ζ', log11, comapSm3⟩ := primesRes (θ := 1 / 2) le_rfl (by norm_num)
      (by linarith [hB.hBBd2])
    (by linarith) small (rkEqSm _ (by unfold max5; omega)) (by linarith [hB.hJBound]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := LeIffPrimes.PairUpper.castNonnegLog
      (Arithmetic.E.PairUpper.WinWt.leTransLtOfLtOfLe Arithmetic.E.PairUpper.WinWt.leTransOneLePow)
    (LeIffPrimes.PairUpper.hzErr LeIffPrimes.PairUpper.hzNonneg)
        (LeIffPrimes.PairUpper.logPowBd Arithmetic.E.PairUpper.partsDep)
    LeIffPrimes.PairUpper.powLog LeIffPrimes.PairUpper.ZetaCarrier.logTpos
    ⟨max5 n, max5 n * 530, 2000, J, t, hc, toPrimeScale hB, ζ, ζ', log11, comapSm3⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact toPrimeScale hB, sizes⟩

end Arithmetic.AbcPoly

end

namespace Arithmetic.AbcPoly
open E WidthExpThry

end Arithmetic.AbcPoly
end

/- P.M90425 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open NumberField Module
open Arithmetic.E (max18)

private theorem powStrictBound_13 {X e s N : ℕ} (h : e * X + s < N) : 2 ^ s * X ^ e < 2 ^ N := by
  have h₁ : X ^ e ≤ 2 ^ (X * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left X.lt_two_pow_self.le e
  calc 2 ^ s * X ^ e ≤ 2 ^ s * 2 ^ (X * e) := Nat.mul_le_mul_left _ h₁
    _ = 2 ^ (s + X * e) := (pow_add 2 s (X * e)).symm
    _ < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by rw [mul_comm X e]; omega)

private theorem logBound_213 {y : ℕ} (hy : y ≠ 0) :
    2 ^ Nat.log 2 y ≤ y ∧ y < 2 * 2 ^ Nat.log 2 y := by
  refine ⟨Nat.pow_log_le_self 2 hy, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) y
  rwa [pow_succ, mul_comm] at h

private theorem jLePow {Q j : ℕ} (hQ : 100 ≤ Q) (h : 2 ^ j ≤ 2 * Q ^ 42) :
    j ≤ Q ^ 2 := by
  have h₀ : 42 * Q + 1 < Q ^ 2 := by nlinarith
  have h₁ : 2 ^ 1 * Q ^ 42 < 2 ^ (Q ^ 2) := powStrictBound_13 h₀
  rw [pow_one] at h₁
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega : 2 ^ j < 2 ^ (Q ^ 2))).le

private theorem addLePow_27 {X n p : ℕ} (hX : 100 ≤ X) (hn : 1 ≤ n) (hNLeX : n ≤ X)
    (hp : 2 ^ p ≤ 8 * (X ^ (200 * n)) ^ 4) : p + 1 ≤ X ^ 4 := by
  have hPowEq_210 : n * X ≤ X ^ 2 := by nlinarith
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hMulEqMulPos_3 : 1 ≤ n * X := Nat.mul_pos hn (by omega)
  have h₀ : 200 * n * 4 * X + 4 < X ^ 4 := by nlinarith [Nat.mul_le_mul hX₂ hPowEq_210]
  have h₁ : 2 ^ 4 * X ^ (200 * n * 4) < 2 ^ (X ^ 4) := powStrictBound_13 h₀
  rw [← pow_mul] at hp
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at h₁
  have h₂ : 2 ^ (p + 1) < 2 ^ (X ^ 4) := by
    rw [pow_succ]
    omega
  have h₃ := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h₂
  omega

/-- 给出 (indicator2 F : ℝ) 的上界。 -/
private theorem indicatorEqLeLog (F : Type) [Field F] [NumberField F] :
    (indicator2 F : ℝ) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (finrank ℚ F) = k := ⟨_, rfl⟩
  have hcongAux_3 : (indicator2 F : ℝ) = k + 2 := by
    unfold indicator2
    rw [hk]
    push_cast
    ring
  rw [hcongAux_3]
  rcases Nat.lt_or_ge 1 (finrank ℚ F) with h | h
  · have h₁ : 2 ^ (k - 1) < finrank ℚ F := by
      have := Nat.pow_pred_clog_lt_self 2 h
      rwa [hk, Nat.pred_eq_sub_one] at this
    have h₂ : (2 : ℝ) ^ (k - 1) < (finrank ℚ F : ℝ) := by exact_mod_cast h₁
    have h₃ := Real.log_lt_log (by positivity) h₂
    rw [Real.log_pow] at h₃
    have h₄ := Real.log_two_gt_d9
    have h₅ : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ k - 1 + 1)
    have h₆ : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h₄.le h₆]
  · have hk₀ : k = 0 := by
      rw [← hk]
      exact Nat.clog_of_right_le_one h 2
    rw [hk₀]
    push_cast
    linarith

private theorem finsuppLeCard {n p r Q V X : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hQLeX : Q ≤ X)
    (hV : V ≤ X ^ 13) (hp : p + 1 ≤ X ^ 4) (hr : r + 1 ≤ X ^ 2) :
    Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ X ^ (200 * n) :=
  calc Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n)
      ≤ X ^ 100 * X ^ 13 * ((X ^ 4) ^ n * (X ^ 2) ^ n) := by gcongr
    _ = X ^ (113 + 6 * n) := by ring
    _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right hX (by omega)

private theorem facBd2 {n X U : ℕ} (hX : 100 ≤ X) (hNLeX : n ≤ X) (hn : 1 ≤ n)
    (hU : X ^ (200 * n) = U) : 10 ^ 6 * (max18 2000 n + 1) ^ 3 ≤ U ^ 60 := by
  have hMinEqMinLeRight : max18 2000 n ≤ n + 2000 := by
    unfold max18
    omega
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hX₃ : 1000000 ≤ X ^ 3 := by nlinarith
  have hMaxEq_17 : max18 2000 n + 1 ≤ X ^ 3 := by nlinarith
  have h₁₀ : 10 ^ 6 ≤ X ^ 3 := by
    norm_num
    exact hX₃
  calc 10 ^ 6 * (max18 2000 n + 1) ^ 3 ≤ X ^ 3 * (X ^ 3) ^ 3 :=
        Nat.mul_le_mul h₁₀ (Nat.pow_le_pow_left hMaxEq_17 3)
    _ = X ^ 12 := by ring
    _ ≤ X ^ (200 * n * 60) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = U ^ 60 := by rw [← hU, pow_mul]

private theorem powBoundAux_380 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 1 ≤ Q) (hE : 12000 * n * K ≤ E) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) : (U : ℝ) ^ (60 * K) ≤ B * a ^ E := by
  have e₁ : (U : ℝ) ^ (60 * K) = (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K) := by
    rw [← hU, Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_pow]
    have e : 200 * n * (60 * K) = 12000 * n * K := by ring
    rw [e]
  have e₂ : (B : ℝ) = (2 * (Q : ℝ)) ^ E := by
    rw [hB]
    push_cast
    ring
  have hQ₁ : (1 : ℝ) ≤ 2 * Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  rw [e₁, e₂]
  calc (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K)
      ≤ (Q : ℝ) ^ (12000 * n * K) * (2 * a) ^ (12000 * n * K) := by gcongr
    _ = (2 * (Q : ℝ)) ^ (12000 * n * K) * a ^ (12000 * n * K) := by ring
    _ ≤ (2 * (Q : ℝ)) ^ E * a ^ E := by gcongr

/-- 给出 ((U : ℝ) ^ 60 * 3 ^ (100 * n ^ 2)) ^ K 的上界。 -/
private theorem powBoundAux_431 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 2 ≤ Q)
    (hK : n + 1 ≤ K) (hBddUniv : E = 12000 * n * K ^ 2) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) :
    ((U : ℝ) ^ 60 * 3 ^ (100 * n ^ 2)) ^ K ≤ B * a ^ E := by
  have hsum : 12000 * n * K + 100 * n ^ 2 * K ≤ E := by
    rw [hBddUniv]
    calc _ ≤ 12000 * n * K * (n + 1) := by nlinarith [Nat.zero_le (n ^ 2 * K)]
      _ ≤ 12000 * n * K * K := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h₃ : (2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) ≤ B := by
    rw [hB]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) hsum))
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc _ ≤ ((2 * Q) ^ (12000 * n * K) : ℕ) * a ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) :=
        mul_le_mul_of_nonneg_right (powBoundAux_380 ha hca (by omega) le_rfl rfl hU) (by positivity)
    _ = ((2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) : ℕ) * a ^ (12000 * n * K) := by
      push_cast; ring
    _ ≤ B * a ^ E := mul_le_mul (Nat.cast_le.2 h₃)
        (pow_le_pow_right₀ ha ((Nat.le_add_right _ _).trans hsum)) (by positivity) (by positivity)

private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have h : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  linarith [Real.log_nonneg h]

/-- 用线性估计证明 0 ≤ logAux_4 F 等条件。 -/
private theorem logNonneg_32 (F : Type) [Field F] [NumberField F] :
    0 ≤ logAux_4 F ∧
      logAux_4 F ≤ 5 * (1 + Real.log (finrank ℚ F)) + 2 * logRootDiscr F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hd₀ : (0 : ℝ) < finrank ℚ F := by linarith
  have hL := Real.log_nonneg hd
  have hD := valueNonneg_11 F
  have e : Real.log (3 * finrankExp F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
    unfold finrankExp
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) by ring]
    rw [Real.log_mul (mul_pos (by norm_num) (pow_pos hd₀ 2)).ne' (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_pos hd₀ 2).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h₆ : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hPowDivisibility_2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  unfold logAux_4
  rw [e]
  constructor <;> linarith

private theorem addLePow_35 {r n c d X : ℕ} (hr : r ≤ 40 * n * d) (hd : d ≤ 3 * c)
    (hnc : 100 * (n * c) ≤ X) (hX : 100 ≤ X) : r + 1 ≤ X ^ 2 := by
  have h₁ : 40 * n * d ≤ 120 * (n * c) :=
    calc 40 * n * d ≤ 40 * n * (3 * c) := Nat.mul_le_mul_left _ hd
      _ = 120 * (n * c) := by ring
  have h₂ : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hX
  omega

private theorem cardLePow {q u b a D s f e J : ℝ} (hq : 0 ≤ q) (hs : s ≤ 5 * a + 2 * D)
    (h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + f) (h₁ : 5 * a + 9 * a ^ 2 + f ≤ u ^ 3) (hLogBound_46 : q ≤ u)
    (h₃ : 3 * q ≤ b) (hD : 0 ≤ D) (maxAux_112 : u ^ 4 ≤ e) (hJA : b * D + e ≤ J) :
    q * (s + (9 * a ^ 2 + D) + f) ≤ J := by
  have hu : 0 ≤ u := hq.trans hLogBound_46
  have h₄ := mul_le_mul_of_nonneg_left hs hq
  have h₅ : q * (5 * a + 9 * a ^ 2 + f) ≤ u ^ 4 :=
    calc q * (5 * a + 9 * a ^ 2 + f) ≤ u * u ^ 3 := mul_le_mul hLogBound_46 h₁ h₀ hu
      _ = u ^ 4 := by ring
  have h₆ := mul_le_mul_of_nonneg_right h₃ hD
  linarith

private theorem liftIff {w s ℓ a D u b e J : ℝ} (hw : 0 ≤ w) (hs : s ≤ 5 * a + 2 * D)
    (hℓ : ℓ ≤ u ^ 13) (hau : a ≤ u) (hIdealGtElim : u ≤ u ^ 13) (hu : 24 * u ^ 13 ≤ u ^ 14)
    (maxAux_112 : u ^ 14 ≤ e) (he : 0 ≤ e) (hb : 1 ≤ b) (hD : 0 ≤ D) (hJA : b * D + e ≤ J) :
    4 * (w * (s + ℓ)) ≤ 10 * w * J := by
  have h₁ := mul_le_mul_of_nonneg_right hb hD
  have h₂ : 4 * (s + ℓ) ≤ 10 * J := by linarith
  calc 4 * (w * (s + ℓ)) = w * (4 * (s + ℓ)) := by ring
    _ ≤ w * (10 * J) := mul_le_mul_of_nonneg_left h₂ hw
    _ = 10 * w * J := by ring

/-- 利用单调性证明条件 SubmodCondCond_14。 -/
theorem transLeArith : SubmodCondCond_14 := by
  intro F _ _ n m J hn hnm hJA
  have hm : 1 ≤ m := hn.trans_le hnm
  obtain ⟨Q, hQ⟩ : ∃ Q, 100 * m ^ 3 = Q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, Arithmetic.E.WidthExpThry.max5 n * 530 = K := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxConstantFamily n = E := ⟨_, rfl⟩
  obtain ⟨B, hMatrixBound_2⟩ : ∃ B, constantFamilyComparisonConstant n m = B := ⟨_, rfl⟩
  have hBddUniv : E = 12000 * n * K ^ 2 := by
    rw [← hE, ← hK]
    rfl
  have hB : B = (2 * Q) ^ E := by
    rw [← hMatrixBound_2, constantFamilyComparisonConstant, hE, ← hQ]
    congr 1
    ring
  unfold logFinrank_9 at hJA
  rw [hE, hMatrixBound_2] at hJA
  rw [hQ, hMatrixBound_2]
  have hParEq_2 : 100 ≤ Q := by
    have := Nat.one_le_pow 3 m hm
    omega
  have hMulEqBy_54 : 100 * n ≤ Q := by
    rw [← hQ]
    exact Nat.mul_le_mul_left 100 (hnm.trans (Nat.le_self_pow (by norm_num) m))
  have hNLeQ : n ≤ Q := by omega
  have extAux_14 : n + 4 ≤ K := by
    rw [← hK, Arithmetic.E.WidthExpThry.max5]
    omega
  have hK₂ : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have hMulEqAdm : 100 ≤ E := by
    rw [hBddUniv]
    nlinarith
  have hMulEqBy_38 : 12000 * n * K ≤ E := by
    rw [hBddUniv]
    exact Nat.mul_le_mul_left _ hK₂
  refine ⟨?_, ?_⟩
  · rw [hB]
    calc Q ^ 13 ≤ (2 * Q) ^ 13 := Nat.pow_le_pow_left (by omega) 13
      _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a, mvPowerSeriesSlice⟩ : ∃ a, 1 + Real.log (finrank ℚ F) = a := ⟨_, rfl⟩
  obtain ⟨D, discrAux_5⟩ : ∃ D, logRootDiscr F = D := ⟨_, rfl⟩
  rw [mvPowerSeriesSlice, discrAux_5] at hJA
  have ha : 1 ≤ a := mvPowerSeriesSlice ▸ oneLeLog_9 F
  have hD : 0 ≤ D := discrAux_5 ▸ valueNonneg_11 F
  obtain ⟨c, hc⟩ : ∃ c, ⌈a⌉₊ = c := ⟨_, rfl⟩
  have hac : a ≤ c := hc ▸ Nat.le_ceil a
  have hc₁ : 1 ≤ c := by exact_mod_cast ha.trans hac
  have hca : (c : ℝ) ≤ 2 * a := by
    have := hc ▸ Nat.ceil_lt_add_one (zero_le_one.trans ha)
    linarith
  have hcongAux_3 : indicator2 F ≤ 3 * c := by
    have h := indicatorEqLeLog F
    rw [mvPowerSeriesSlice] at h
    have h' : (indicator2 F : ℝ) ≤ 3 * c := h.trans (by linarith)
    exact_mod_cast h'
  obtain ⟨X, hX⟩ : ∃ X, Q * c = X := ⟨_, rfl⟩
  have hQLeX : Q ≤ X := hX ▸ Nat.le_mul_of_pos_right Q hc₁
  have hcXImpl : 100 * c ≤ X := hX ▸ Nat.mul_le_mul_right c hParEq_2
  have hnc : 100 * n * c ≤ X := hX ▸ Nat.mul_le_mul_right c hMulEqBy_54
  have hPowLtPowIffRight : 100 ≤ X := hParEq_2.trans hQLeX
  have hNLeX : n ≤ X := hNLeQ.trans hQLeX
  have ec2 : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hPowLtPowIffRight
  obtain ⟨U, hU⟩ : ∃ U, X ^ (200 * n) = U := ⟨_, rfl⟩
  have hPowEqPowLePowRight_71 : X ^ 2 ≤ U := hU ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have evalAux_31 : X ≤ U := (Nat.le_self_pow two_ne_zero X).trans hPowEqPowLePowRight_71
  have hPowLtPowIffRight_3 : 400 ≤ U := by omega
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have hPowLtPowIffRight_2 : (400 : ℝ) ≤ U := by exact_mod_cast hPowLtPowIffRight_3
  obtain ⟨V, hV⟩ : ∃ V, 10 ^ 13 * n ^ 6 * indicator2 F ^ 2 = V := ⟨_, rfl⟩
  have hIndicatorEqEqBy : 2 ≤ indicator2 F := by
    unfold indicator2
    omega
  have hEqAux_39 : V ≤ X ^ 13 := by
    have h₁ : n ^ 6 ≤ n ^ 13 := Nat.pow_le_pow_right hn (by norm_num)
    have h₂ : c ^ 2 ≤ c ^ 13 := Nat.pow_le_pow_right hc₁ (by norm_num)
    rw [← hV, ← hX]
    calc 10 ^ 13 * n ^ 6 * indicator2 F ^ 2 ≤ 10 ^ 13 * n ^ 6 * (3 * c) ^ 2 := by gcongr
      _ = 9 * 10 ^ 13 * (n ^ 6 * c ^ 2) := by ring
      _ ≤ 100 ^ 13 * (n ^ 13 * c ^ 13) := by
        gcongr
        norm_num
      _ = (100 * n) ^ 13 * c ^ 13 := by ring
      _ ≤ (Q * c) ^ 13 := by
        rw [mul_pow Q]
        gcongr
  have hParEq : 8 ≤ V := by
    have hx : 1 ≤ n ^ 6 * indicator2 F ^ 2 := Nat.mul_pos (pow_pos hn 6) (pow_pos (by omega) 2)
    rw [← hV, mul_assoc]
    calc 8 ≤ 10 ^ 13 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  obtain ⟨p, hp⟩ : ∃ p, Nat.log 2 (8 * U ^ 4) = p := ⟨_, rfl⟩
  obtain ⟨j₀, hj⟩ : ∃ j₀, Nat.log 2 (2 * Q ^ 42) = j₀ := ⟨_, rfl⟩
  obtain ⟨hp₁, hp₂⟩ :=
    hp ▸ logBound_213 (y := 8 * U ^ 4) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)).ne'
  obtain ⟨hj₁, hj₂⟩ :=
    hj ▸ logBound_213 (y := 2 * Q ^ 42) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 42)).ne'
  have hpX : p + 1 ≤ X ^ 4 := addLePow_27 hPowLtPowIffRight hn hNLeX (hU ▸ hp₁)
  have hcountA : ∀ r : ℕ, r ≤ 40 * n * indicator2 F →
      Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U := by
    intro r hr
    have hr₂ : r + 1 ≤ X ^ 2 :=
      addLePow_35 hr hcongAux_3 (by rw [← mul_assoc]; exact hnc) hPowLtPowIffRight
    exact hU ▸ finsuppLeCard hn (by omega) hQLeX hEqAux_39 hpX hr₂
  have hkeyAux : (U : ℝ) ^ (60 * K) ≤ B * a ^ E :=
    powBoundAux_380 ha hca (by omega) hMulEqBy_38 hB (hX ▸ hU)
  have hB₁ : (1 : ℝ) ≤ B := by
    have : 1 ≤ B := hB ▸ Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hJs : (B : ℝ) * D + B * a ^ E ≤ J := by
    rw [← mul_add]
    exact hJA
  have hBD : 0 ≤ (B : ℝ) * D := mul_nonneg (by linarith) hD
  obtain ⟨t, hUt, htKImpl, algebraMapAux_156⟩ := AbcPoly.maxUnfold n ((U : ℝ) ^ 60) J hn (one_le_pow₀ hU₁) (by
    rw [hK]
    exact (powBoundAux_431 ha hca (by omega) (by omega) hBddUniv hB (hX ▸ hU)).trans (by linarith))
  have hcU : (c : ℝ) ≤ U := by exact_mod_cast (by omega : c ≤ U)
  have haU : a ≤ U := hac.trans hcU
  have hAddGt : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU₁ (by norm_num)
  have hNormLeExp : 400 * (U : ℝ) ^ 2 ≤ (U : ℝ) ^ 3 := by
    rw [show (U : ℝ) ^ 3 = U * U ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hPowLtPowIffRight_2 (by positivity)
  have naturalAux_47 : (U : ℝ) ^ 4 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have hPowEqPowLePowRight_20 : (U : ℝ) ^ 14 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have hPowEqBy_103 : 24 * (U : ℝ) ^ 13 ≤ (U : ℝ) ^ 14 := by
    rw [show (U : ℝ) ^ 14 = U * U ^ 13 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hPowEqLeSelfPow_29 : (U : ℝ) ≤ (U : ℝ) ^ 13 := le_self_pow₀ hU₁ (by norm_num)
  obtain ⟨hCard4, hS₁⟩ := logNonneg_32 F
  rw [mvPowerSeriesSlice, discrAux_5] at hS₁
  have hSubmodLeM : logFinrank_2 F = 9 * a ^ 2 + D := by
    rw [← mvPowerSeriesSlice, ← discrAux_5]
    rfl
  have hToBlocksEqSym : indicatorEq_3 F n ≤ (U : ℝ) := by
    have h₁ : 100 * n * indicator2 F ≤ X ^ 2 :=
      calc 100 * n * indicator2 F ≤ 100 * n * (3 * c) := Nat.mul_le_mul_left _ hcongAux_3
        _ = 3 * (100 * n * c) := by ring
        _ ≤ 100 * X := by omega
        _ ≤ X ^ 2 := ec2
    have h₂ : (100 * n * indicator2 F) ^ (n + 3) ≤ U :=
      calc (100 * n * indicator2 F) ^ (n + 3) ≤ (X ^ 2) ^ (n + 3) := Nat.pow_le_pow_left h₁ _
        _ = X ^ (2 * n + 6) := by ring
        _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = U := hU
    unfold indicatorEq_3
    exact_mod_cast h₂
  have hIndicatorEqEqBy_2 : 0 ≤ indicatorEq_3 F n := by
    unfold indicatorEq_3
    positivity
  have mvPowerSeriesPderiv_2 : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U :=
      hU ▸ (Nat.pow_le_pow_left hQLeX 100).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast this
  have hPowEqBy_186 : 3 * (Q : ℝ) ^ 100 ≤ B := by
    have : 3 * Q ^ 100 ≤ B := by
      rw [hB]
      calc 3 * Q ^ 100 ≤ 2 ^ 100 * Q ^ 100 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (2 * Q) ^ 100 := (mul_pow 2 Q 100).symm
        _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hsize : (Q : ℝ) ^ 100 * (logAux_4 F + logFinrank_2 F + indicatorEq_3 F n) ≤ J := by
    rw [hSubmodLeM]
    have ha₂ : a ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) haU 2
    have h₁ : 5 * a + 9 * a ^ 2 + indicatorEq_3 F n ≤ (U : ℝ) ^ 3 := by linarith
    have h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + indicatorEq_3 F n := by
      have := sq_nonneg a
      linarith
    exact cardLePow (by positivity) hS₁ h₀ h₁ mvPowerSeriesPderiv_2 hPowEqBy_186 hD (naturalAux_47.trans hkeyAux) hJs
  have hLogEqBy_82 : Real.log (((U ^ 13 : ℕ) : ℝ) + 1) ≤ (U : ℝ) ^ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((U ^ 13 : ℕ) : ℝ) + 1 by positivity)
    push_cast at this ⊢
    linarith
  have hlift : 4 * indicatorEqLog F n (U ^ 13) ≤ V * J := by
    have hw : (0 : ℝ) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (indicator2 F : ℝ) ^ 2 := by positivity
    have hVr : (V : ℝ) = 10 * (10 ^ 12 * (n : ℝ) ^ 6 * (indicator2 F : ℝ) ^ 2) := by
      rw [← hV]
      push_cast
      ring
    unfold indicatorEqLog
    rw [hVr]
    exact liftIff hw hS₁ hLogEqBy_82 haU hPowEqLeSelfPow_29 hPowEqBy_103 (hPowEqPowLePowRight_20.trans hkeyAux) (by linarith) hB₁ hD hJs
  have hIndicatorEqEq : indicator2 F ≤ U := by omega
  have hdegAux : logFinrank_5 F ≤ t := by
    have h₁ : 10 * a ≤ (X : ℝ) := by
      have : ((100 * c : ℕ) : ℝ) ≤ X := by exact_mod_cast hcXImpl
      push_cast at this
      linarith
    have h₂ : (X : ℝ) ^ 2 ≤ U := by exact_mod_cast hPowEqPowLePowRight_71
    have h₃ : logFinrank_5 F = 100 * a ^ 2 := by
      rw [← mvPowerSeriesSlice]
      rfl
    rw [h₃]
    calc 100 * a ^ 2 = (10 * a) ^ 2 := by ring
      _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h₁ 2
      _ ≤ U := h₂
      _ ≤ (U : ℝ) ^ 60 := le_self_pow₀ hU₁ (by norm_num)
      _ ≤ _ := hUt
  have hByEq_16 : logRootDiscr F ≤ logFinrank_2 F := by
    rw [hSubmodLeM, discrAux_5]
    have := sq_nonneg a
    linarith
  have hlevel : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t := by
    have h₁ : ((10 ^ 6 * (max18 2000 n + 1) ^ 3 : ℕ) : ℝ) ≤ ((U ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast facBd2 hPowLtPowIffRight hNLeX hn hU
    push_cast at h₁
    have e : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [e]
    exact h₁.trans hUt
  exact ⟨V, U, p, j₀, t, ⟨hParEq_2, hn, hNLeQ, hParEq, hUt⟩,
    ⟨by omega, hp₁, by omega, hj₁, jLePow hParEq_2 hj₁⟩, hcountA, ⟨hIndicatorEqEq, hdegAux⟩,
    ⟨hlift, hCard4, hByEq_16, hsize⟩, ⟨hlevel, htKImpl, algebraMapAux_156⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M23577 -/
section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open APF NumberField

/-- 在阈值之上要求降阶成立，所用阈值同时依赖规模与数域。 -/
def SlopeEstimate : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : PPM.UFRep)
    (m : ℕ) (J : ℝ),
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → exLogCard (maxConstantFamily T.n) (constantFamilyComparisonConstant T.n m) F ≤ J →
    NormFinrankPrimeCond F T s m (constantFamilyComparisonConstant T.n m) J

end Arithmetic.AllDegreesForm.SlopeReduction
end

/- P.M71358 -/
section
namespace Arithmetic.SubIffFamCond_2
open E modularCard E.LamStmt WittVan
open TowerConstsAux (belowAux_3)

/-- 把偏移量纳入较大初值，去掉单独的偏移参数。 -/
theorem belowAux_4 {y c y' a : ℕ} (h : BelowA 0 y c a) (le : y + c ≤ y') : BelowA 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

/-- 从一次指数的界推出二层指数界。 -/
theorem belowAux_7 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : BelowA 0 y 0 a :=
  belowAux (h.trans (Nat.pow_le_pow_right two_pos le))

/-- 分解复合常数的乘积与乘方，汇总为初值的线性增量。 -/
theorem belowConstantFamily {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : BelowA 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : BelowA 0 y 0 K) :
        BelowA 0 (y + 3 * i + 100) 0 (ConstantFamily.comparisonConstant (a ^ 2) a K) := by
  have n := @belowBelow 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : BelowA 0 y 0 (a ^ 2) := belowAux_7 ha hi
  have A : BelowA 0 y 0 a := b.lam2 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := belowAux_3
    (((belowAux_3 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (belowAux_3 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, BelowA 0 y c z → c ≤ 30 → BelowA 0 (y + 2 * i + 30) 0 z :=
      fun h hc => belowAux_4 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (belowAux_4 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := belowAux_3 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact belowAux_4 ((((belowAux_4 X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (belowAux_4 Z (by omega))).add
    (belowAux_4 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end Arithmetic.SubIffFamCond_2
end

/- P.M42603 -/
section
namespace Arithmetic.AllDegreesForm
open APF Arithmetic.E

/-- 取阈值二分之一并验证尺度假设，为选出的每个素数提供提升。 -/
theorem arithmeticCastNonneg (hECImpl : PrimeNeZeroCond_68) :
    MaxLogCond_4 := by
  intro A d n J t 𝔖 hn hT hK diffExp h𝔖 hliftsAux
  have hc := Arithmetic.E.DoubleFactorialPiLeFourTheory.degLog_2 d
  have hB := AbcPoly.containsSpecialLinearMax hT hK (AbcPoly.logLeT_2 hn hT hK diffExp)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]
  have hpowA : ∀ k ≤ WidthExpThry.max5 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := WidthExpThry.resPrimes @WidthExpThry.uniformResidueEstimates d hc n J t
      (Q := fun p _ _ _ 𝒥 => LamCond_5 (p := p) 𝒥)
    (fun p η Λ => hECImpl p (A.res p) n η Λ hn) hn hT hK diffExp
  have hη : 3 * LeIffPrimes.srMem t < 1 - 1 / 2 := by
    have : LeIffPrimes.srMem t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, log11, hζ⟩ := primesRes_2 (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.hBBd2; omega) (by linarith) hη (hpowA _ (by unfold WidthExpThry.max5; omega))
    (by linarith [hB.hJBound]) hlifts
  let W : LeIffPrimes.PairUpper d n :=
    ⟨_, _, 2000, J, t, hc, AbcPoly.toPrimeScale hB, ζ, ζ', log11, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, hHsizeEq, hc₀, -, hζ', -, hκ', hlam⟩ :=
    sizesEqSubringMembership (Arithmetic.E.PairUpper.WinWt.leTransLtOfLtOfLe Arithmetic.E.PairUpper.WinWt.leTransOneLePow)
      (LeIffPrimes.PairUpper.hzErr LeIffPrimes.PairUpper.hzNonneg)
      (LeIffPrimes.PairUpper.logPowBd Arithmetic.E.PairUpper.partsDep)
      LeIffPrimes.PairUpper.powLog LeIffPrimes.PairUpper.ZetaCarrier.logTpos W 𝔖 h𝔖 hliftsAux
  refine ⟨S, hnum, by rw [hc₀]; exact hB, hHsizeEq, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.subA P hP
  rw [hζ', hκ', hlam]
  exact (hζ P hlo hhi).2

/-- 将剩余模的实现条件传给素数选择步骤。 -/
theorem arithmeticAllDegreesForm_16 : ArithAllDegreesFormCond_91 := arithmeticCastNonneg

end Arithmetic.AllDegreesForm
end

/- P.M71893 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open APF APF.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

/-- 用反证法证明关于Card10的断言。 -/
theorem cardCond_16 (depAux_145 : SlopeEstimate) {n a : ℕ} (hna : n ≤ a) :
    Card10 (maxConstantFamily n) n a (constantFamilyComparisonConstant_3 n a) := by
  rintro F _ _ T J hOverEqAr h1 hτ rfl hι hJA
  have hk : 1 ≤ T.k := hOverEqAr.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (eqZeroOrPosLeSelfPow T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := addBound_198 T.dep T.n a (20 * T.k ^ 4) hOverEqAr.ne hOverEqAr.dep hι hna (by omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ :=
    eqZeroOrPosLeSelfPow T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  have hH : OrderHypotheses T s (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) := ⟨hOverEqAr, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolyEq_3, hsN, hmN⟩
  intro M hM hMJ
  have hJ0Aux : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg hk0Aux h
    linarith [logNonneg_3 M]
  have monicAux_38 : logNorm M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hq2Aux, hy⟩ := depAux_145 F T s (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) J hH h1 hJA M hM monicAux_38
  have hIdealEqBy : 0 < J := primeCond q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, inrInl_55, symplecticGroupAux_19, hU, hLinearIndependentGt, hMinpolyEq_5, hCardEqLeAddRight, hR⟩ :=
    hy y e hV
  obtain ⟨hkN, hPowBd4, hkp, hDifferentiableOnEqPullIff⟩ :=
    eqZeroOrPos_2 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, wittVectorFrobeniusEquiv p T.n τ, s.N * σ, hpq, isUnitAux_37 inrInl_55, hkp, hkN, hPowBd4, fun y' hy' => ?_⟩
  have hYDvdQ : ∀ v l', (q : WittVectorSubfieldCarrier p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => wittVectorEq_57 (hOverEqAr.dep l').1 (hOverEqAr.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have hY0Aux : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYDvdQ T.o l'
    rw [hV.zero, hV.small T.o hOverEqAr.zero] at h
    simpa using h
  have hRelGtEq := relGt_4 L hH (iccMembership_7 hτ hIdealEqBy hV) ξ Z w σ _ hY0Aux (hR _ hYDvdQ)
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ ξ σ l Z w y' symplecticGroupAux_19 hU hLinearIndependentGt hDifferentiableOnEqPullIff hCardEqLeAddRight
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hOverEqAr (20 * T.k ^ 4) (by omega) r hr
  have hdpImpl := iccMembership_7 hτ hIdealEqBy hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm (y r.z f.ϖ) / J * f.g ∧ logNorm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Aux, hC⟩ := sumCond r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBd := eqZeroOrPos T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have hRelDepEq : 0 < relDep_2 ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * relDep_2 ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have ht := WinWt.sumCond_2 r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ f.P))
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => evalSubmodSubfield p T.dep (s.N * σ) y' r.S f.P)
    (fun f => evalSubmodSubfield p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (r.K T.o)))
    (evalSubmodSubfield p T.dep (s.N * σ) y' r.S (r.K T.o)) (relDep_2 ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplAux f hf).2.2.1 (by have := (hplAux f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplAux f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (hRelGtEq r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)

end Arithmetic.AllDegreesForm.SlopeReduction
end
end

/- P.M91207 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  Arithmetic.AllDegreesForm.SlopeReduction modularCard

private theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem algebraMapLeTotalDegree {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

/-- 利用单调性证明NumFieldCardCond_4的等式。 -/
theorem letITransLeGt {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : Card10 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    NumFieldCardCond_4 (fun F _ _ ι κ _ _ => NormFinrankPrimeCond_2 F ι κ) e₀ n a (towerConstantsMax n B a) := by
  intro F _ _ ι κ _ _ s k J hAlgebraMapEqPowerSeries hLtAux_12 hsa hak hJA pl w g τ γ M hτ hplAux hM0Aux hMJ
  letI := RationalAbc.factorialBoundPowLePowRight a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : toAffPt2 ι κ Unit n s k := RationalAbc.powBoundLeRfl hAlgebraMapEqPowerSeries hLtAux_12 (by simpa using a1) a1 hak hn
      (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (WittVan.arIneq (Fintype.card ι) n (intermediateFieldAux_7 k s))
        (arTuple2 (Fintype.card ι) n (intermediateFieldAux_7 k s)))
  have card : Fintype.card (sgA ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa hAlgebraMapEqPowerSeries]
  have hι := hAlgebraMapEqPowerSeries.trans hak
  have hκ := hLtAux_12.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have hk1Aux : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hk1Aux
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ Unit n s k hι hκ hU hn hnk hL
  have hLeTransEq_20 : 1 ≤ CardAbs.sz k := le_trans hk1Aux hk.le
  have hcqImpl : ((towerConstantsMax n B a k : ℕ) : ℝ) ≤ J := le_trans ((logBound_18 e₀ F).2.2.1 _) hJA
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < towerConstantsMax n B a k from Nat.mul_pos (Nat.succ_pos _) hLeTransEq_20)) hcqImpl
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι Unit s k hι hU hk1Aux hs (fun j _ => g j) τ γ
      (fun j _ => logNorm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hplAux j hj).1, div_nonneg
        (logNonneg_3 _) hIdealEqBy.le, by rw [div_le_iff₀ hIdealEqBy]; linarith [(hplAux j hj).2.2.1]⟩,
      (hplAux j hj).2.2.2.1, by simpa using (hplAux j hj).2.2.2.2⟩)
  have hBle : B (5 * a ^ 2) (CardAbs.sz k) ≤ towerConstantsMax n B a k :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransEq_20)
  have hJ0Aux : exLogCard e₀ (B (5 * a ^ 2) (subgroupElim_2 ι κ Unit n s k x).k) F ≤ J :=
      le_trans ((logBound_18 e₀ F).2.1 _ _ hBle) hJA
  have hM' : logNorm M ≤ ((subgroupElim_2 ι κ Unit n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  obtain ⟨q, hq, real60, hallAux⟩ := hM F _ J (hwf x) (memMapLengthMap ι κ n s k x)
      (constantSizeCUnfold ι κ Unit n s k x hk1Aux) rfl card hJ0Aux M hM0Aux hM'
  refine ⟨q, hq, real60, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, σ, N, hpq, hCardEq_15, hkp, hkN, hPowBd4, hThree⟩ := hallAux _ _
    (cardConstantSizeC leTransMulNonneg_2 F ι κ n s k hι hκ hn hnk hL
        (B (5 * a ^ 2) (CardAbs.sz k)) J pl w g τ γ M q y e ρ x hcqImpl hτ
      (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.1, (hplAux j hj).2.2.1⟩) hyeImpl
          (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, σ, hpq, hCardEq_15, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, oneLeExpExp⟩ := castNeZeroNeZero F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact leIffValLeVal depX depSubfield_2 depAux_46 minGt_2
    (cardHk depAux_46 ltOfLtOfLeUnfold mvPolySubfield_4 transLeSubgroup oneLeCastInl supEqSubfield) hspanValuePos ι κ n s k hι hκ hn
        hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm (elimTraceEnd (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm (w i) / J)
    (fun c => ⟨(algebraMapLeTotalDegree σ (ρ c)).trans (hρ c).1.1, oneLeExpExp c⟩) hkp hkN hPowBd4
    (fun i => by show logNorm (y (pl i)) / J = logNorm (w i) / J; rw [hQQ_2 i i.2]) hG
        (hThree _ hrep) hA

end Arithmetic.ConstTuple.RuleSystem.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open APF APF.PPM.WCP MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPoly)
open Arithmetic.E.ConstStmt (mvPolySupport_3)
open Module IsPoslyHomog
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open LogDivLogPosTheory in
/-- 用反证法证明 0 < J 等条件。 -/
theorem logBound_183 : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  exLogCard e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (mvPolySupport_2 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (trEqMul k : ℝ) * (Q' + 1) * Real.log q ≤ mvPolySupport_2 k * J ∧ Real.log q ≤
      mvPolySupport_3 k * J ∧
    Q' * Real.log q ≤ mvPolySupport_2 k * J ∧ Q' * Real.log (3 + rkExp2 F) ≤ mvPolySupport_2 k * J := by
  intro F _ _ k Q' q J hk hJA hq real60
  obtain ⟨hL0Aux, -, hB, hBc, -⟩ := logBound_18 e₀ F
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1Aux
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have hOneLePow : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have ha1Aux : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have hInrEqEval : a ^ 2 ≤ J := hOneLePow ▸ (hB _).trans hJA
  have hJ0Aux : 0 < J := by nlinarith
  have hscAux : ((mvPolySupport_2 k : ℕ) : ℝ) = 4 * k := by simp [mvPolySupport_2]
  have hkH : ((trEqMul k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trEqMul]
  have hBddDegreeEq : (mvPolySupport_2 k : ℝ) * J = 4 * k * J := by rw [hscAux]
  have hLogLeAbcStatement : J ≤ (mvPolySupport_2 k : ℝ) * J := by rw [hBddDegreeEq]; nlinarith
  have hMulLeMulLeftEq : 4 * a ^ 2 ≤ (mvPolySupport_2 k : ℝ) * J := by rw [hBddDegreeEq]; nlinarith
  have hq1Aux : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hmainA := logLeX_2 a ((mvPolySupport_2 k : ℝ) * J) q (by nlinarith) hMulLeMulLeftEq hq real60
  have hAddEq_75 : (trEqMul k : ℝ) * (Q' + 1) = a / 10 := by rw [hkH, ha]; ring
  refine ⟨hJ0Aux, hq1Aux, by rw [hAddEq_75]; exact hmainA, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle hq1Aux.le
        _ ≤ (mvPolySupport_2 k : ℝ) * J := hmainA
        _ = 4 * k * J := hBddDegreeEq
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [mvPolySupport_3, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle hq1Aux.le
      _ ≤ (mvPolySupport_2 k : ℝ) * J := hmainA
  · have hr := logBound_141 F hL0Aux
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [hOneLePow, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have diffExp : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have hprodA : 1 + Real.log (finrank ℚ F) + logRootDiscr F ≤
        (1 + Real.log (finrank ℚ F) + logRootDiscr F) := by nlinarith
    have matrixAux_965 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + logRootDiscr F := by linarith
    calc (Q' : ℝ) * Real.log (3 + rkExp2 F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + logRootDiscr F)) :=
          mul_le_mul_of_nonneg_left hr hAevalGtElim
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + logRootDiscr F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + logRootDiscr F) :=
          mul_le_mul matrixAux_965 hprodA hS (by positivity)
      _ ≤ exLogCard e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := hJA
      _ ≤ (mvPolySupport_2 k : ℝ) * J := hLogLeAbcStatement

omit he in
private theorem logNonneg5 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJA : 0 < J)
    (h : varLocalHeight x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJA
  linarith

/-- 证明共轭绝对值的比较关系。 -/
theorem hVal : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    exLogCard e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (mvPolySupport_2 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rkExp2 F * w (z (u j) : F)) →
  (∀ l : ArithCarrier ι Unit s, inlInr_20 n k q J τ z u l * Real.log q ≤ mvPolyAux_70 n k τ u l * (mvPolySupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 n k q J z u c l) - inlInr_20 n k q J τ z u l * Real.log q) ≤ mvPolySupport_2 k * J) ∧
  (trEqMul k : ℝ) * (Q' + 1) * Real.log q ≤ mvPolySupport_2 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hJA hz hbal_2 hq hq2Aux hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJ0Aux, -, hkeyAux, hLe_65, hQq, negYAux⟩ := logBound_183 he F k Q' q J hk hJA hq hq2Aux
  have hz' : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, logNonneg5 hJ0Aux (hz l).1, (hz l).2⟩
  have hO' := logLogPos_2 F ι n s k hn hnk Q' J z u τ q c hJ0Aux hq hLe_65 hz'
  have hFinrankEq_14 := logLogPos_3 finrankFinrankPos F ι n s k hn hnk Q' J z u τ q c hJ0Aux hq hLe_65 hQq hz'
      (fun j => (hbal_2 j j.2).1)
  have hHzEq_2 := ltOfLtOfLeUnfold_3 finrankFinrankPos F ι n s k hn hnk Q' J z u τ q c hJ0Aux hq hLe_65 hQq negYAux hz'
      (fun j => hbal_2 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hkeyAux⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hO'.1 l
  · exact hO'.2
  · fin_cases a
    · exact hFinrankEq_14 j 0 (Or.inl rfl)
    · exact hFinrankEq_14 j 1 (Or.inr rfl)
    · exact hHzEq_2 j 2 (Or.inl rfl)
    · exact hHzEq_2 j 3 (Or.inr rfl)

/-- 逐点验证NumFieldCardCond_4的等式。 -/
theorem constantHGt (hR : NumFieldInfinitePlaceCond) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : NumFieldCardCond_4 (fun F _ _ ι κ _ _ => NormFinrankPrimeCond_2 F ι κ) e₀ n (6 * a ^ 2) B) :
    NumFieldCardCond_4 (fun F _ _ ι κ _ _ => HouseCond F ι κ) e₀ n a (E.constantH B) := by
  intro F _ _ ι κ _ _ s k J hAlgebraMapEqPowerSeries hLtAux_12 hsa hak hJA z ρ u g τ γ M hz hρ hu hM0Aux hMJ
  have hι := hAlgebraMapEqPowerSeries.trans hak
  have hκ := hLtAux_12.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', hRels⟩ := TowerConstsAux.cardBound_51 (φ := Unit) hAlgebraMapEqPowerSeries hLtAux_12
      (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, hgeAux, -, -⟩ := logBound_18 e₀ F
  obtain ⟨-, -, -, -, -, hkkImpl, hk1Aux⟩ :=
    Arithmetic.E.ConstStmt.cardCond ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBle : B (trEqMul k) + 1 ≤ E.constantH B k := by
    unfold E.constantH trEqMul
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) :=
          Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBle) ((hgeAux _).trans hJA)
  have hscAux : (1 : ℝ) ≤ mvPolySupport_2 k := by exact_mod_cast (show 1 ≤ mvPolySupport_2 k by unfold mvPolySupport_2; omega)
  have hJ' : exLogCard e₀ (B (trEqMul k)) F ≤ mvPolySupport_2 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBle)).trans hJA).trans (le_mul_of_one_le_left hIdealEqBy.le hscAux)
  obtain ⟨inl57, hτ', hplAux, hValueNonneg_63, hLogNonneg_7⟩ := logNonneg_4 F ι n s k hι hn hnk hs J z u g τ γ M hIdealEqBy hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM0Aux hMJ
  obtain ⟨q, hq, hq2Aux, hallAux⟩ := hA F (ArithCarrier ι Unit s) (ArithCarrier_3 κ Unit s) s (trEqMul k)
      (mvPolySupport_2 k * J) hι' hκ' hs' hRels hJ'
    (arithmeticAllDegreesForm_6 s) (fun j => z (u j)) g (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ) (arithmeticAllDegreesForm_3 s z u M) hτ'
    (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.2.1, (hplAux j hj).2.2.2.1, (hplAux j hj).2.2.2.2.1,
        (hplAux j hj).2.2.2.2.2.1⟩)
    hValueNonneg_63 hLogNonneg_7
  have hDiv := arithmeticAllDegreesForm_29 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPoly n k q J + eeA q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          rkExp2 F * w (z (u j) : F) := by
    intro j hj w
    have h := (hplAux j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have hFieldTermLeMul : exLogCard e₀ ((10 ^ 4 * k ^ 8 * (B (trEqMul k) + 1)) ^ 2) F ≤ J := hJA
  obtain ⟨hadm, -⟩ := hVal he F ι n s k hι hn hnk hs (B (trEqMul k)) J z u τ q c hFieldTermLeMul hz
    (fun j hj => ⟨(hplAux j hj).2.1, (hu j hj).2.1⟩) hq hq2Aux hc
  have hInjectiveEqRingHom : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨inl57 l, (hz l).2⟩
  obtain ⟨hrel, hConstantHHJ⟩ := arithmeticAllDegreesForm F ι κ n s k hι hκ hn hnk hs (E.constantH B k)
      (B (trEqMul k)) J z ρ u τ q c hIdealEqBy hBle hInjectiveEqRingHom hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hkill⟩ := hallAux (inlInr_19 n k q J z u c) (inlInr_20 n k q J τ z u)
    (relativeLogHeight n k τ (supportSup_2 n k τ ρ) ρ u) hadm hrel hConstantHHJ
  obtain ⟨aLePow, hLogBound_46⟩ := wittVectorIsUnitOfCoeffZeroNeZero_2 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p := fun l =>
      (↑aLePow⁻¹ : WittVectorSubfieldCarrier p) ^ inlInr_20 n k q J τ z u l * σ (inlInr_19 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : WittVectorSubfieldCarrier p) ^ inlInr_20 n k q J τ z u l * z' l = σ (inlInr_19 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hLogBound_46, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hmapAux := tagAux_3 F ι κ n s k τ ρ u (WittVectorSubfieldCarrier p) σ hInjectiveEqRingHom (fun i => (hρ i).1.1)
  have hK2 : SubmodSubfieldSubfieldCond p n s (trEqMul k) z' (relativeLogHeight n k τ (supportSup_2 n k τ ρ)
      (fun i => MvPolynomial.map σ (ρ i)) u)
      (arithmeticAllDegreesForm_6 s) g (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeight (s := s) n k τ (supportSup_2 n k τ ρ) ρ u i)) =
        relativeLogHeight n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hmapAux.1
    rw [← e]
    exact hkill z' hz'
  have hmt : ((q : ℕ) : WittVectorSubfieldCarrier p) ^ logMvPoly n k q J * z' evalIff5 = 1 := (hz' evalIff5).trans (map_one σ)
  have subgroupAux_124 := hzeroZMODHkillKeyDep ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i))
      (supportSup_2 n k τ ρ) hInjectiveEqRingHom
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hplAux j hj).2.2.2.2.2.2⟩) hmapAux.2 _ z' hmt hK2
  have hptAux : (fun l => (((q : ℕ) : WittVectorSubfieldCarrier p) ^ logMvPoly n k q J) ^ zilberHeights n k τ l * z' (Sum.inl l)) = fun l =>
      σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [hptAux] at subgroupAux_124
  refine ⟨p, hp, σ, ?_, hkkImpl.trans hkp, subgroupAux_124⟩
  have e : σ (arithmeticAllDegreesForm_3 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [arithmeticAllDegreesForm_3, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end Arithmetic.AllDegreesForm.SlopeReduction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open APF MvPolynomial NumberField modularCard Module IsPoslyHomog.SizeCond

private theorem elimEq_40 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ}
    (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (elimAux_25 z U V l)) =
        elimAux_25 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem mvPolyEq_179 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mvPolyAux_129 ρ u m i)) =
        mvPolyAux_129 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mvPolyAux_129, map_rename]
  · simp [mvPolyAux_129]

private theorem isUnitAux_33 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S)
    (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open IsPoslyHomog.SizeCond.IdealSheafHeights in
/-- 用多项式估计证明 2 ≤ finrankExp_3 F 等条件。 -/
theorem logBound_454 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    exLogCard e₀ (arithmeticAllDegreesForm_9 B k) F ≤ J →
    2 ≤ finrankExp_3 F ∧ 0 < J ∧ exLogCard e₀ (B (arithmeticAllDegreesForm_12 k)) F ≤ 2 * J ∧
    (B (arithmeticAllDegreesForm_12 k) : ℝ) * Real.log (9 * finrankExp_3 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J ∧ Real.log (9 * finrankExp_3 F) ≤ J / 4 := by
  intro F _ _ B k J hk hJA
  obtain ⟨hb, hmono, -, hlowAux, -⟩ := logBound_18 e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (arithmeticAllDegreesForm_12 k) := Nat.cast_nonneg _
  have hq : (arithmeticAllDegreesForm_9 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (arithmeticAllDegreesForm_12 k) + 1) := by
    simp only [arithmeticAllDegreesForm_9, arithmeticAllDegreesForm_12]
    push_cast
    ring
  have hq1Aux : 100 * ((B (arithmeticAllDegreesForm_12 k) : ℝ) + 1) ≤ arithmeticAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (arithmeticAllDegreesForm_12 k) : ℝ) + 1)
        (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hq2Aux : 100 * (k : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hFinrank := hlowAux (arithmeticAllDegreesForm_9 B k) 1 he
  rw [pow_one] at hFinrank
  have hab : 0 ≤ Real.log (finrank ℚ F) * logRootDiscr F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + logRootDiscr F ≤
      (1 + Real.log (finrank ℚ F) + logRootDiscr F) := by
    nlinarith
  have hqPImpl : (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscr F) ≤ J := by
    linarith
  have realAux_31 : 100 * (1 + Real.log (finrank ℚ F) + logRootDiscr F) ≤
      (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscr F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ0Aux : 0 < J := by linarith
  have hμ := valuePos_53 F
  have hLogEq_23 := logEq_44 F
  have hLog3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogEqBy_34 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * finrankExp_3 F ^ 2) ≤
      10 * (1 + Real.log (finrank ℚ F) + logRootDiscr F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hL1Aux : Real.log (9 * finrankExp_3 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + logRootDiscr F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJ0Aux, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hb
    unfold finrankExp_3
    nlinarith
  · have hle : B (arithmeticAllDegreesForm_12 k) ≤ arithmeticAllDegreesForm_9 B k := by
      have : (B (arithmeticAllDegreesForm_12 k) : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (arithmeticAllDegreesForm_12 k) : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscr F) ≤
        (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscr F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscr F) ≤
        (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscr F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

/-- 逐步推得NumFieldCardCond_4的等式。 -/
theorem transLeHBGt (hE : NumFieldFractionalIdealCond) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : NumFieldCardCond_4 (fun F _ _ ι κ _ _ => HouseCond F ι κ) e₀ n (3 * a) B) :
    NumFieldCardCond_4 (fun F _ _ ι κ _ _ => ArithAllDegreesFormCond_6 F ι κ) e₀ n a (arithmeticAllDegreesForm_9 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak hJA
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM hMJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJ0Aux, hFieldTermLeMul, hB', hKStrictBound, frameAux_13⟩ := logBound_454 he F B k J hk hJA
  have hMonomialE : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm (z (u j)) ≤ logNorm U ∧
      varLocalHeight U ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧ varLocalHeight V ≤
          varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      varLocalHeight m ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ logNorm m ≤ Real.log (9 * finrankExp_3 F ^ 2) :=
    fun j => expOneLeExp (fractionalIdealSpanSingleton hE) hconjInfinitePlace F (z (u j)) (hu j j.2).2.1
  choose U V m isUnitOfMulIsUnitLeft using hMonomialE
  have hKBound : k ≤ arithmeticAllDegreesForm_12 k := by unfold arithmeticAllDegreesForm_12; nlinarith
  have hMulEqUnfold : 3 * k ≤ arithmeticAllDegreesForm_12 k := by unfold arithmeticAllDegreesForm_12; nlinarith
  have hCardEqHbound : Fintype.card (ArithAllDegreesFormCarrier_2 ι s) ≤ 3 * a := by
    simp only [ArithAllDegreesFormCarrier_2, Fintype.card_sum, Fintype.card_fin]
    omega
  have hCardEq_8 : Fintype.card (ArithAllDegreesFormCarrier_3 κ s) ≤ 3 * a := by
    simp only [ArithAllDegreesFormCarrier_3, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (arithmeticAllDegreesForm_12 k) ≤ arithmeticAllDegreesForm_9 B k := by
    unfold arithmeticAllDegreesForm_9 arithmeticAllDegreesForm_12
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have htLeRk := arithmeticAllDegreesForm_19 F ι s J z u τ U V hJ0Aux frameAux_13 hz fun j =>
      ⟨(isUnitOfMulIsUnitLeft j).2.2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.1⟩
  have hslAux := renameInlMvPoly F ι κ s k (arithmeticAllDegreesForm_9 B k)
      (B (arithmeticAllDegreesForm_12 k)) J z ρ u U V m hk hQ hJ0Aux hρ fun j =>
    ⟨(isUnitOfMulIsUnitLeft j).1, (mul_le_mul_of_nonneg_left (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hLogNonneg_7⟩ := mulNeZeroProdNeZeroIff_2 F ι s k J z u g γ M U V m hk hs hJ0Aux hKStrictBound
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hMJ
    fun j => ⟨(isUnitOfMulIsUnitLeft j).2.1, (isUnitOfMulIsUnitLeft j).2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.1, (isUnitOfMulIsUnitLeft j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hkill⟩ :=
      hB F (ArithAllDegreesFormCarrier_2 ι s) (ArithAllDegreesFormCarrier_3 κ s) s (arithmeticAllDegreesForm_12 k) (2 * J) hCardEqHbound hCardEq_8
    (by omega) (by omega) hFieldTermLeMul (elimAux_25 z U V) (mvPolyAux_129 ρ u m) (inrInl_11 u s) g (elimAux_28 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) htLeRk hslAux hst hM' hLogNonneg_7
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hKBound hkp, ?_⟩
  rw [elimEq_40, mvPolyEq_179] at hkill
  refine subfieldInl keyNull memRestrictSupportIffFinsupp
      (zeroLeOneOneMul memRestrictSupportIffFinsupp aevalRename) depEqCoeff aevalRename grpOverAevalX
    mvPolyInductionOn_2 p ι κ n s k (arithmeticAllDegreesForm_12 k) (fun l => σ (z l))
        (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hMulEqUnfold ?_ (fun j hj => (hu j hj).1) hkill
  have hprodA : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact isUnitAux_33 _ hprodA

end Arithmetic.AllDegreesForm.SlopeReduction

end

end
end

/- P.M53998 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace PrimesBelowCond

variable {A : SmMask} {k : ℕ}

open Classical in
def intCoeff (E : A.B.SuppDeg k) (π : A.PrA) : ℝ :=
  if h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E' then
    ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (h.choose.sections (j + 1)) - FMS.rank (E.sections (j + 1)))
  else 0

def nNeVal (E : A.B.SuppDeg k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).directSum (RedEmptyLeft.lam E.z E.R))).toReal

def imageSubsetLhs (E : A.B.SuppDeg k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.sumR), nNeVal E P j

theorem finAux_5 (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2

theorem rangeEq_46 (E : A.B.SuppDeg k) {π : A.PrA} (h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E') :
    intCoeff E π = ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (h.choose.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
  rw [intCoeff, dite_eq_left h]

theorem valNonneg65 (length : SubBigOperatorsTheory.PrimesDataCond) (E : A.B.SuppDeg k) (π : A.PrA) : 0 ≤ intCoeff E π := by
  by_cases h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E'
  · rw [rangeEq_46 E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [intCoeff, dite_eq_right h]

theorem valueNonneg_130 (E : A.B.SuppDeg k) (P : Nat.Primes) : 0 ≤ imageSubsetLhs E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- 给出 ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ 的上界。 -/
theorem sumLeDim (length : SubBigOperatorsTheory.PrimesDataCond) (E : A.B.SuppDeg k) (P : Nat.Primes)
    (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) : ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ ≤ A.dim * imageSubsetLhs E P := by
  classical
  set t := s.filter fun τ => ∃ E' : BinFm.Data (A.A₀.res P).M k, E.ResH ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ = ∑ τ ∈ t, intCoeff E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ hNeA => ?_).symm
    by_contra h
    exact hNeA (by rw [intCoeff, dite_eq_right h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, isSymm32⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.one_le_dim) (valueNonneg_130 E P)
  have h₀ := (Finset.mem_filter.1 isSymm32).2
  let E' : (A.psIdl →+* WittVectorSubfieldCarrier P) → BinFm.Data (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : BinFm.Data (A.A₀.res P).M k, E.ResH ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.ResH ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dite_eq_left h]
    exact h.choose_spec
  have powNeZero : ∀ τ ∈ t, intCoeff E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank ((E' τ).sections (j + 1)) - FMS.rank (E.sections (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [rangeEq_46 E h]
    simp only [E', dite_eq_left h]
  rw [Finset.sum_congr rfl powNeZero, Finset.sum_comm, imageSubsetLhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

/-- 逐步推得对数的比较关系。 -/
theorem logBound_128 (gam : SubBigOperatorsTheory.PrimesLogCond_2) (E : A.B.SuppDeg k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ) ≤
      2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hpos
  · simp [imageSubsetLhs, h0]
  have powNeZero : ∀ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeVal E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.sumR + 1 := by have := Finset.mem_range.1 hj; omega
    have low := gam A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (finAux_5 E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold nNeVal
    linarith
  calc ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeVal E P j := by
        simp only [imageSubsetLhs, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.sumR), (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) :=
        Finset.sum_le_sum powNeZero
    _ = 2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem rangeInclusionCast {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) : C.E.sumR = k * R := by
  simp [Data.sumR, C.range]

theorem pairFinrankBound {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (π : A.PrA)
    (E' : BinFm.Data (A.A₀.res π.1).M k) (hE : C.E.ResH π E') (s : A.psIdl)
    (unit : ∀ v, IsUnit (π.2 s - (N v : WittVectorSubfieldCarrier π.1))) : E'.saMvP (Pair.rkBd π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data.degNeEval, hE.1 v, C.exIsFac v, PrimesMass.exMvIdeal, Pair.rkBd, sub_eq_add_neg] using hu

end PrimesBelowCond

open PrimesBelowCond in
/-- 逐步推得条件 PrimesBelowCond。 -/
theorem valueNonnegUnit (data : SubBigOperatorsTheory.DataResCond_3) (length : SubBigOperatorsTheory.PrimesDataCond) (fiber : SubBigOperatorsTheory.DataResCond)
    (powLeDist : SubBigOperatorsTheory.DataResCond_2) (gam : SubBigOperatorsTheory.PrimesLogCond_2) : PrimesBelowCond := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast rangeInclusionCast C
  refine ⟨intCoeff C.E, imageSubsetLhs C.E, ⟨valNonneg65 length C.E, sumLeDim length C.E⟩,
    ⟨valueNonneg_130 C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (logBound_128 gam C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logAux_6]
    have kronMapEqTr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := pairFinrankBound C P hex.choose hex.choose_spec s unit
    rw [powLeDist A C P hex.choose s hex.choose_spec inj off, rangeEq_46 C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M40349 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box

theorem sumRed (sum : SupportMonomScalarColumnImage) (red : SupportMonomBelowCond) : LogLog :=
  fun A y z R hR xEqZero sr8 hy hz => ⟨sum A y z R hR xEqZero sr8 hy hz, (red A y z R hR xEqZero sr8 hy hz).1,
    (red A y z R hR xEqZero sr8 hy hz).2⟩

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end

import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.HeightTransfer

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

/-! 从素数处子模的相对秩定义局部次数，比较直和与矩阵像的贡献。 -/

/- P.M29951 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def rangeToReal (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.sumR), (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def IocStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ), A.IsFinGenerated y → BinFm.IntStep y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.idlEqP (y.step i)

def LogDegCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ), e ≤ 2 * E.sumR + 1 → 1 ≤ E.sumR →
    ∑ v, -A.D (E.z v) - 300 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)

def SubDegCond_4 : Prop :=
  ∀ (A : SmMask) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S →
    A.dg.deg S + A.B.rankLeMinpoly (PadicPure.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).comap (matZ A.F (PadicPure.ev 0 e))) +
        A.dg.deg (S.map (matZ A.F (PadicPure.ev 0 e))) + 2 * lamBinEnt (e + 1)

def SubDegCond_5 : Prop :=
  ∀ (A : SmMask) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S →
    A.dg.deg (S.map (matZ A.F (PadicPure.renameLeAdd e))) ≤ A.dg.deg S + 2 * lamBinEnt (2 * e + 1)

def PrimesToRealCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), E.saMvP (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1)) + A.idlEqP ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEnt (2 * e + 2)

/-- 规定对数所需满足的全称条件。 -/
def PrimesLogCond_4 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), E.saMvP (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.rHBd (0, 1)) + 400 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubDegCond_5
universe u

def mvPolyAux_275 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem matrixEq_547 (F : Type) [Field F] (e : ℕ) :
    reindexMat F (mvPolyAux_275 e) * matZ F (inclRightMat (Fin 1) (Fin e)) = matZ F (PadicPure.renameLeAdd e) := by
  ext k j
  simp [Matrix.mul_apply, reindexMat, inclRightMat, BinFm.linMat, mvPolyAux_275]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem matrixEqOne_69 (F : Type) [Field F] (e : ℕ) :
    (matZ F (inclRightMat (Fin 1) (Fin e))).transpose * matZ F (inclRightMat (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, Matrix.one_apply, eq_comm]

theorem comapSubmodEqA_4 {R : Type} [CommRing R] {M : SMS.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).comap t = A := by
  rw [SMS.Sub.algEqI]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).comap t = (((⊥ : M.Sub κ).comap t).map t).map s := by
        rw [SMS.Sub.hIdL, h, SMS.Sub.matEqS]
    _ ≤ (⊥ : M.Sub κ).map s := SMS.Sub.monoE s ((SMS.Sub.galConnectionSub2 t).l_u_le ⊥)
    _ = ⊥ := SMS.Sub.subEqBot2 s

theorem cardLeAdd_14 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * lamBinEnt (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, lamBinEnt]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end SubDegCond_5

open SubDegCond_5 in
/-- 用线性估计证明条件 SubDegCond_5。 -/
theorem matrixSubmodSystem : SubDegCond_5 := by
  intro A e S hS
  have hY : A.B.toGsGeo.StepGen (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))) := SMS.GeneratedBy.map _ hS
  have hX : S.map (matZ A.F (PadicPure.renameLeAdd e)) =
      (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))).map (reindexMat A.F (mvPolyAux_275 e)) := by
    rw [SMS.Sub.hIdL, matrixEq_547]
  have cut := A.dg.cut _ hY
  rw [comapSubmodEqA_4 (matrixEqOne_69 A.F e)] at cut
  have left := A.dg.nonpos _ (SMS.GeneratedBy.map (matZ A.F (projLeftMat (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.rankLeMinpoly (projLeftMat (Fin 1) (Fin e)) (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := cardLeAdd_14 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace PrimesToRealCond

theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2

theorem matrixEq_525 (F : Type) [Field F] (e : ℕ) : matZ F (PadicPure.ev 0 e) =
    monomialRow ((0 : F), 1) e := by
  ext k i
  simp [monomialRow]

theorem mat388 (F : Type) [Field F] (e : ℕ) : matZ F (PadicPure.renameLeAdd e) = linMat (1 : F) 0 e := by
  ext i j
  simp [linMat]

theorem subEq_115 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (h₀ : E.saMvP (0, 1)) (e : ℕ) :
    E.sections (e + 1) ⊓ (⊥ : A.M.Sub Unit).comap (matZ A.F (PadicPure.ev 0 (e + 1))) =
      (E.sections e).map (matZ A.F (PadicPure.renameLeAdd e)) := by
  have off : E.saMvP (0, -1) := ⟨by simp, fun v => by simpa [Data.degNeEval] using h₀.2 v⟩
  rw [matrixEq_525, mat388, smsSub2 (by simp), neg_zero, ← E.comapSmId5 off e,
      SMS.Sub.comapEqSub,
    inf_comm]

theorem addEqStepAux_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (h₀ : E.saMvP (0, 1)) (e : ℕ) :
    (E.sections (e + 1)).map (matZ A.F (PadicPure.ev 0 (e + 1))) =
        (E.rHBd (0, 1)).step ((E.sumR : ℝ) - e) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - e) = e + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.sumR : ℝ) - e⌉ = (E.sumR : ℤ) - e := by
      rw [show (E.sumR : ℝ) - e = (((E.sumR : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe h₀, hidx, matrixEq_525]

end PrimesToRealCond

open PrimesToRealCond in
/-- 在给定条件下推出 PrimesToRealCond。 -/
theorem partToReal : ∀ (_ : SubDegCond_4) (_ : SubDegCond_5), PrimesToRealCond := by
  intro hconstAux_2 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.B.rankLeMinpoly (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (PadicPure.ev 0 (e + 1)) _
        (finAux_5 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := hconstAux_2 A _ (finAux_5 A E (e + 1))
  have h₂ := hMul A _ (finAux_5 A E e)
  rw [subEq_115 A E h₀, addEqStepAux_2 A E h₀] at h₁
  have h₄ : lamBinEnt (e + 1 + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  have h₅ : lamBinEnt (2 * e + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  unfold SmMask.idlEqP
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesLogCond_4
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)

theorem finAux_5 (e : ℕ) : A.B.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2

theorem imSubset (h₀ : E.saMvP (0, 1)) : A.IsFinGenerated (E.rHBd (0, 1)) := by
  rw [← E.stepVarEq h₀]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinFm.Data.stepE4, E.isSaturatedE _ h₀.1]
  exact SMS.GeneratedBy.map _ (E.submSys2 (fun v => (E.fin v).2) _ _).1

theorem oneInfty (h₀ : E.saMvP (0, 1)) : BinFm.IntStep (E.rHBd (0, 1)) E.sumR :=
  E.stepVarEq h₀ ▸ E.oneInfty h₀.1

theorem oneBd4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    have : (E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem logBd9 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * lamBinEnt (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hHAux : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hHAux
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [lamBinEnt]
  push_cast at this ⊢
  linarith

/-- 借助整数运算证明和式的归属条件。 -/
theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.idlEqP (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.idlEqP (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end PrimesLogCond_4

open PrimesLogCond_4 in
/-- 用多项式估计证明条件 PrimesLogCond_4。 -/
theorem imageSubsetLhs (stepsA : PrimesToRealCond) (midAux_2 : LogDegCond_2) (hclosedAux : IocStepCond) :
    PrimesLogCond_4 := by
  intro A k E h₀ s
  have hD := hclosedAux A _ E.sumR (imSubset E h₀) (oneInfty E h₀)
  have lhs : ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ := by
    simp only [rangeToReal, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.valNonneg4 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : A.D (E.rHBd (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR),
        ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) + A.idlEqP
              ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
            4 * lamBinEnt (4 * E.sumR) := fun e he => by
      have step := stepsA A E h₀ s e
      have powLeAdd : lamBinEnt (2 * e + 2) ≤ lamBinEnt (4 * E.sumR) :=
          monotone4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) =
        A.dg.deg (E.sections 0) - A.dg.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), A.idlEqP ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) =
        -A.D (E.rHBd (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := midAux_2 A E (2 * E.sumR) (by omega) hR
    rw [Finset.sum_neg_distrib] at gam
    have top := A.dg.nonpos _ (finAux_5 E 0)
    have hH := oneBd4 E hR
    have powLeAdd := logBd9 hR hH
    have diffExp : 0 ≤ Real.log (2 * E.H * E.sumR) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.sumR := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) := mul_nonneg (by positivity) diffExp
    nlinarith

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def PrimesSupportMonomCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.saMvP (0, 1) → u ≠ 0 →
    E.saMvP ((u : A.F), 1) → A.IsFinGenerated z → BinFm.IntStep z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.saturatedHull e).matUnder 1 z R - z.mom1 * E.matZMod e) -
        2 * R * (A.B.localReal ℓ (PadicPure.ev 0 e) (E.sections e)).toReal ≤
      A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (PadicPure.ev u e)))
          ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))

/-- 规定素进赋值所需满足的全称条件。 -/
def PrimesSupportMonomCond_7 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.saMvP (0, 1) → u ≠ 0 →
    E.saMvP ((u : A.F), 1) → A.IsFinGenerated z → BinFm.IntStep z R →
    padicValInt ℓ u * ((E.h A.eNNRealLeMetric).matUnder 1 z R - z.mom1 * ∑ v, (E.z v).mom1) - 2 * R *
        rangeToReal A E ℓ ≤
      (A.natNeEval2 ℓ).b (E.rHBd ((u : A.F), 1)) ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SupportMonomStepCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (s : A.F) (j : ℕ), 2 ≤ k → E.saMvP (s, 1) →
    E.sections (j + 1) ≤ (BinFm.piSp fun i : Fin (j + 1) =>
      (E.rHBd (s, 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)).map (BinFm.symMat !![1, -s; 0, 1] (j + 1))

def PrimesRelCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (s u : A.psIdl) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.saMvP (0, 1) → E.saMvP ((s : A.F), 1) →
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
      (A.B.grpOver ℓ ((E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natNeEval2 ℓ).T.o) ≤
      A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end
end

/- P.M63122 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def toAffinePoint_18 {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.exIsFac v 0 0 * p.1 + E.exIsFac v 0 1 * p.2

def addLeCard (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (matZ A.F t)) +
    A.B.rankLeMinpoly t S

def IsCoprimeSupportMonomCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 →
      E.saMvP ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.sumR →
    addLeCard A (E.sections (j + 1)) (BinFm.monomialRow p (j + 1)) ≤
      j * ht p * FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) + 3 * lamBinEnt
          (4 * E.sumR + 1)

def SubIsCoprimeCond : Prop :=
  ∀ (A : SmMask) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 →
      A.B.toGsGeo.StepGen S →
    A.dg.deg (S.map (matZ A.F (BinFm.linMat p.2 (-p.1) e))) ≤
        A.dg.deg S - FMS.rank S * ht p + 2 * lamBinEnt (2 * e + 1)

def PrimesPadicValIntCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.saMvP ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).mom1) * padicValInt ℓ (toAffinePoint_18 E v p) *
        FMS.rank ((E.sections e).map (matZ A.F (BinFm.monomialRow p e))) -
      A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (BinFm.monomialRow p e)))
        ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.localReal ℓ (BinFm.monomialRow p e) (E.sections e)).toReal

def PrimesIsCoprimeCond_3 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ),
      IsCoprime p.1 p.2 →
    E.saMvP ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sections (j + 1)) - A.dg.deg (E.sections j) + FMS.rank (E.sections j) * ht p - 2 * lamBinEnt (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ) *
          FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.grpPrimes ℓ
            ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))
          ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) -
        addLeCard A (E.sections (j + 1)) (BinFm.monomialRow p (j + 1)) ≤
      A.idlEqP ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))

def PrimesIsCoprimeCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes),
      IsCoprime p.1 p.2 →
    E.saMvP ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sections (2 * E.sumR)) + ht p * (radius (E.rHBd ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.sumR ^ 2) +
        (E.sumR + (E.rHBd ((p.1 : A.F), (p.2 : A.F))).mom1) *
          ∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ -
        200 * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b (E.rHBd ((p.1 : A.F), (p.2 : A.F)))
          ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) -
        A.D (E.rHBd ((p.1 : A.F), (p.2 : A.F)))

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

/- P.M08332 -/
section
section

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSupportMonomCond
open SMS SMS.Sub CSys BinFm PadicPure

variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem toLinMap (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (matZ A.F t)) := by
  have h := A.B.matrixSub_2 ℓ (matZ (𝓞 A.F) t) S
  rwa [A.B.matrixAux_101, show mvPolyFractionRing (matZ (𝓞 A.F) t) =
      matZ A.F t by ext k i; simp [mvPolyFractionRing, matZ]] at h

theorem subE2 : A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι :=
  EvalNeZero.xEqY6 (A.B.isPurerank ℓ ⊤).1 EvalNeZero.card5 (A.B.isPurerank ℓ ⊤).1.2.1 (by
    rw [(A.B.isPurerank ℓ ⊤).2, EvalNeZero.card25, FMS.rankmass, A.eNNRealLeMetric, mul_one])

theorem grpEqInf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.grpOver ℓ (s.inf fun j => (S j).comap (matZ A.F (t j))) =
      (A.natNeEval2 ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.grpOver ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subE2 A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.grpOverE, ih, inf_assoc,
        inf_comm (s.inf _)]

open Classical in
theorem grpEqUniv (U : ι → A.M.Sub Unit) : A.B.grpOver ℓ (BinFm.piSp U) =
    Finset.univ.inf fun j => (A.B.grpOver ℓ (U j)).comap fun (_ : Unit) i => if i =
        j then 1 else 0 := by
  have h := grpEqInf A ℓ Finset.univ (fun j : ι => mat76 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, matZ A.F (mat76 ℤ fun _ : Unit => j) = mat76 A.F fun _ : Unit => j from
    fun j => matE112 (Int.castRingHom A.F) _] at h
  rw [show BinFm.piSp U = Finset.univ.inf fun j => (U j).comap (mat76 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => evalSm3.2 fun j => ?_
  have := (A.B.isPurerank ℓ (U j)).1.2.1 (comapSmIff4.1
      (infIff.1 hx j (Finset.mem_univ j)))
  rwa [nId] at this

theorem matNe {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalReal t S ≠ ∞) :
    A.B.localReal ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem mat116 (u : ℤ) (e : ℕ) : matZ A.F (ev u e) = monomialRow ((u : A.F), 1) e := by
  ext k i
  simp [monomialRow]

theorem shift3 (n : ℕ) : matZ A.F (shift n) = polyMat X n n := by
  ext r i
  simp [add216]

theorem trunc2 (n e : ℕ) : matZ A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem relBd16 (Γ : A.M.Sub (Fin e))
    (hlg : FMS.rank (Γ.map (matZ A.F (ev u e))) = FMS.rank (Γ.map (matZ A.F (ev 0 e)))) (n : ℕ) :
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (Γ.map (matZ A.F (ev u e)))) ((A.B.grpOver ℓ Γ).map (ev u e) ⊔
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) (A.B.grpOver ℓ (Γ.map (matZ A.F (ev u e))))) ≤
      n * A.B.localReal ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.isPurerank ℓ Γ).1
  refine (relBd18 (A.B.isPurerank ℓ _).1.1 ((A.natNeEval2 ℓ).T.map_mem_C _ _ hΓ.1)
      (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel28 (A.B.isPurerank ℓ _).1 (A.B.isPurerank ℓ (Γ.map (matZ A.F (ev 0 e)))).1
    (by rw [(A.B.isPurerank ℓ _).2, (A.B.isPurerank ℓ _).2, hlg]) (toLinMap A ℓ _ Γ) (toLinMap A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (padicBd (A.B.normLeN ℓ) hu (uDvdSub u) hΓ.2.1) le_sup_right)
      (sup_le (padicBd (A.B.normLeN ℓ) hu
          (fun k i => dvd_sub_comm.1 (uDvdSub u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.natNeEval2 ℓ).T.relBd _ le_sup_left

theorem grpBd {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)}
    (hJA : Γ.map (matZ A.F (trunc ℤ n e)) ≤ H) :
    (A.B.grpOver ℓ Γ).map (ev u e) ≤ (A.B.grpOver ℓ H).map (ev u n) ⊔
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) := by
  rw [← padicInt2]
  refine (padicBd (A.B.normLeN ℓ) (pow_ne_zero n hu) (powDvdTrunc u n)
    (A.B.isPurerank ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.hIdL]
  exact monoE _ ((toLinMap A ℓ _ Γ).trans ((A.B.grpOver ℓ).mono hJA))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.natNeEval2 ℓ).T.Sub Unit}
  (hRHId2 : ∀ i : ℕ, (A.natNeEval2 ℓ).T.scale (i * padicValInt ℓ u) (A.B.grpOver ℓ (U i)) ≤ 𝔫)
include mono top hRHId2

/-- 逐点验证素进赋值的比较关系。 -/
theorem relLeReal3 {H : A.M.Sub (Fin n)} (hN : H.map (matZ A.F (shift n)) ≤ H) :
    (A.natNeEval2 ℓ).T.rel ((A.B.grpOver ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FMS.rank (M := A.M) (H ⊓ piSp fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FMS.rank H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ piSp fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, subEqTop, inf_top_eq]
  have low : (A.natNeEval2 ℓ).T.scale (padicValInt ℓ (u ^ n)) ((A.natNeEval2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padicInt2, ← subE2 A ℓ, ← top]
    exact hRHId2 n
  have h := relLeReal4 (H := fun i => A.B.grpOver ℓ (F i)) (Z := 𝔫.comap (ev u n))
      (q := padicValInt ℓ u)
    (fun i => (A.B.isPurerank ℓ _).1)
    (fun i => (A.B.grpOver ℓ).mono (inf_le_inf_left H (subTopUniqueLe fun j => mono (by omega)))) ?_
        (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.isPurerank ℓ _).2, (A.B.isPurerank ℓ _).2, last, ← MSys.rel6] at h
  · refine ((A.B.grpOver ℓ).mono inf_le_right).trans (comapSmIff.1 ?_)
    rw [grpEqUniv]
    refine univLeZ _ _ fun j => ?_
    rw [dep2, A.B.normLeN ℓ _ (A.B.isPurerank ℓ _).1.1 _ (pow_ne_zero _ hu), padicInt2]
    exact hRHId2 j
  · have pure := (A.B.isPurerank ℓ (F (i + 1))).1
    rw [← A.B.normLeN ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (addBd21 _ _ _).trans (sup_le_sup ((toLinMap A ℓ _ _).trans ((A.B.grpOver ℓ).mono ?_))
        (comapSmIff.1 ?_))
    · refine (leInfInfLeLeftLe _ _ _).trans (inf_le_inf hN ?_)
      rw [shift3]
      exact addBd108 U n i
    · rw [Sub.hIdL]
      refine (padicBd (A.B.normLeN ℓ) (pow_ne_zero n hu) (powDvdMat u) pure.2.1).trans ?_
      rwa [matEqBot, bot_sup_eq]

/-- 逐步推得素进赋值的比较关系。 -/
theorem relOver7 {Γ : A.M.Sub (Fin e)}
    (hlg : FMS.rank (Γ.map (matZ A.F (ev u e))) = FMS.rank (Γ.map (matZ A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (hJA : Γ.map (matZ A.F (trunc ℤ n e)) ≤ H)
    (hN : H.map (matZ A.F (shift n)) ≤ H) :
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (Γ.map (matZ A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FMS.rank (M := A.M) (H ⊓ piSp fun j : Fin n => U j)) ≤
      n * A.B.localReal ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FMS.rank H) := by
  have low : (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← subE2 A ℓ, ← top]
    exact hRHId2 n
  have pure := (A.B.isPurerank ℓ (Γ.map (matZ A.F (ev u e)))).1
  have mid : (A.B.grpOver ℓ Γ).map (ev u e) ⊔
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) (A.B.grpOver ℓ (Γ.map (matZ A.F (ev u e)))) ≤
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) ⊔ (A.B.grpOver ℓ H).map (ev u n) :=
    sup_le ((grpBd hu hJA).trans_eq (sup_comm _ _))
      (((monotoneA _ pure.1 hSSIdMem).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.natNeEval2 ℓ).T.relBd3 mid 𝔫
  rw [MSys.rel9 _ low] at h₂
  refine (add_le_add (((A.natNeEval2 ℓ).T.relBd2 _ _ 𝔫).trans
    (add_le_add (relBd16 hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (relLeReal3 hu mono top hRHId2 hN)

omit hu mono top hRHId2

variable {k : ℕ} (E : A.B.SuppDeg k)

theorem finA (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2

theorem truncBd2 (e n : ℕ) : (E.sections e).map (matZ A.F (trunc ℤ n e)) ≤ (E.saturatedHull e).suppIdeal 1 n := by
  refine le_iSup_of_le e ?_
  rw [matEqOne3, comapIffVal4, trunc2]
  exact monoE _ (E.leMonotoneLe le_rfl)

theorem matMod5 {u : ℤ} (h : E.saMvP ((u : A.F), 1)) (e : ℕ) :
    FMS.rank ((E.sections e).map (matZ A.F (ev u e))) = E.matZMod e := by
  rw [mat116]
  exact E.matMod5 h e

end PrimesSupportMonomCond

open PrimesSupportMonomCond PadicPure BinFm in
/-- 逐步推得条件 PrimesSupportMonomCond。 -/
theorem finDet : PrimesSupportMonomCond := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := PrimesSupportMonomCond.relOver7 (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.natNeEval2 ℓ).T.scale (R * (padicValInt ℓ u : ℝ≥0))
        ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.realize_eq_pl]; exact grpLeMul (A.natNeEval2 ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.sections e) (by rw [PrimesSupportMonomCond.matMod5 E hoff,
                             PrimesSupportMonomCond.matMod5 E (by exact_mod_cast h₀)])
    (PrimesSupportMonomCond.truncBd2 E e _)
    (by rw [PrimesSupportMonomCond.shift3]; exact (E.saturatedHull e).chartMatLe det _ _)
  have hMatNe := PrimesSupportMonomCond.matNe A ℓ (A.dg.summable (ev 0 e) _ (PrimesSupportMonomCond.finA E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FMS.rank S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 S)
  have gram3 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hMatNe,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FMS.rank ((E.saturatedHull e).suppIdeal 1 (2 * R)))⟩
  have keyA := ENNReal.toReal_mono gram3 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top gram3 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 gram3).1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, SatF.mul17 _ det,
    E.isSaturatedEqMod] at keyA
  have low := relBd21 (A.natNeEval2 ℓ) (A.B.isPurerank ℓ ((E.sections e).map (matZ A.F (ev u e)))).1 z
      (padicValInt ℓ u) R
  rw [(A.B.isPurerank ℓ _).2, PrimesSupportMonomCond.matMod5 E hoff] at low
  rw [SatF.matUnder, mulEqPr, E.isSaturatedEqMod, NumFieldPrimesPlaceDegData.grpPrimes]
  push_cast at keyA low
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace PrimesIsCoprimeCond_3

theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2

theorem matrixEq_797 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    matZ F (monomialRow p e) = monomialRow ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [monomialRow, matZ]

theorem matrixEq_831 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    matZ F (linMat α β e) = linMat (α : F) (β : F) e := by
  ext i j
  simp [linMat, matZ]

theorem submodSystemEq_35 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
    (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.sections (j + 1) ⊓ SMS.Sub.comap (matZ A.F (monomialRow p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.sections j).map (matZ A.F (linMat p.2 (-p.1) j)) := by
  have off : E.saMvP (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have hvAux := hp.2 v
      simp only [Data.degNeEval] at h hvAux
      exact hvAux (by linear_combination -h)
  rw [matrixEq_797, smsSub2 hp.1, matrixEq_831, Int.cast_neg, ← E.comapSmId5 off j,
    SMS.Sub.comapEqSub, inf_comm]

theorem addEqStepAux (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
    (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.sections (j + 1)).map (matZ A.F (monomialRow p (j + 1))) =
      (E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe hp, hidx, matrixEq_797]

theorem logBound_338 (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {S : A.M.Sub ι}
    (hS : A.B.toGsGeo.StepGen S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ t S).toReal ≤ A.B.rankLeMinpoly t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end PrimesIsCoprimeCond_3

open PrimesIsCoprimeCond_3 in
/-- 在给定条件下推出 PrimesIsCoprimeCond_3。 -/
theorem divFin : ∀ (_ : SubIsCoprimeCond) (_ : PrimesPadicValIntCond), PrimesIsCoprimeCond_3 := by
  intro hDiv htraceAux A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.sections j) hc (finAux_5 A E j)
  have tau := logBound_338 A (monomialRow p (j + 1)) (finAux_5 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (htraceAux A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [addEqStepAux A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v,
      padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ) *
      FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).mom1) * padicValInt ℓ (toAffinePoint_18 E v p) *
        FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold addLeCard SmMask.idlEqP
  rw [submodSystemEq_35 A E hp, addEqStepAux A E hp]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end
end

/- P.M72714 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesPadicValIntCond
open SMS SMS.Sub CSys BinFm APF.IsCoprimeInt

variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm

theorem grpOverEq_8 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.grpOver ℓ (S.map (matZ A.F t)) = (A.B.grpOver ℓ S).map t := by
  refine le_antisymm ?_ (PrimesSupportMonomCond.toLinMap A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      matZ A.F (a * b) = matZ A.F a * matZ A.F b :=
          fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : matZ A.F s * matZ A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matZ A.F t * matZ A.F s = matZ A.F (1 - t * s) := by
    rw [← mul,
      ← show matZ A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [comapSm13 h', comapSm13 h, A.B.grpOverE, e, ← top_inf_eq (SMS.Sub.comap _ ⊥), A.B.grpOverE,
      subEqBot]
  exact inf_le_inf_right _ inf_le_right

theorem grpLeMul2 {z : A.M.F} (hz : A.IsFinGenerated z) (q : ℕ) (R j : ℝ) :
    (A.natNeEval2 ℓ).T.scale (j * q) (A.B.grpOver ℓ (z.step (R - j))) ≤
      (A.natNeEval2 ℓ).T.scale (R * q) ((A.natNeEval2 ℓ).realizeFiltration ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [L2F.stepEqBot]
    · rw [L2F.stepBd (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.grpOver ℓ S ∈ (A.natNeEval2 ℓ).T.C Unit := fun S => (A.B.isPurerank ℓ S).1.1
  have lub := ((A.natNeEval2 ℓ).isLUB_realizeFilt _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, singleEqMul _ _ (mem _),
    monotoneA _ ((A.natNeEval2 ℓ).T.scaleC _ _ (mem _)) ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2)]
  refine le_trans ((monotoneA _ (mem _) (mem _)).2 ((A.B.grpOver ℓ).mono step)) ?_
  rwa [A.B.realize_eq_pl]

theorem grpLeInt {z : A.M.F} (hz : A.IsFinGenerated z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.grpOver ℓ (piSp fun j : Fin e => z.step (R - j))).map (monomialRow (u, u') e) ≤
      (A.natNeEval2 ℓ).T.scale (R * padicValInt ℓ u) ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine arActMem (i := ()) fun j => mulMem7 (a := u ^ (j : ℕ)) (grpLeMul2 A ℓ hz _ R j ?_) _
  rw [PrimesSupportMonomCond.grpEqUniv] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.grpOver ℓ (z.step (R - j))).1 :=
    comapSmIff4.1 (infIff.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, Nat.multiplicity_pow, Nat.cast_mul]
  rw [val, ← A.B.normLeN ℓ _ (A.B.isPurerank ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matMem9 coord _

variable {A} {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}

theorem valueNeZero_141 (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) :
    toAffinePoint_18 E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((toAffinePoint_18 E v p : ℤ) : A.F) = E.degNeEval v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [toAffinePoint_18, BinFm.Data.degNeEval, E.cast, matZ]
    rw [← cast, h, Int.cast_zero])

theorem grpLeInt2 (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.grpOver ℓ (E.sections e)).map (monomialRow p e) ≤ (A.natNeEval2 ℓ).T.scale (E.R v * padicValInt ℓ (toAffinePoint_18 E v p))
      ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.sections e ≤
      (piSp fun j : Fin e => (E.z v).step (E.R v - j)).map (matZ A.F (symMat (E.exIsFac v) e)) := by
    rw [show matZ A.F (symMat (E.exIsFac v) e) = symMat (matZ A.F (E.exIsFac v)) e from
      mat35 (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (monoE _ ((A.B.grpOver ℓ).mono le)).trans ?_
  rw [grpOverEq_8 A ℓ (adjugateEqOne (E.one v) e), hIdL, mat38]
  exact grpLeInt A ℓ (E.fin v) (valueNeZero_141 E hp v) _ _ e

variable (A)

theorem padicLeCols {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S)
    {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.grpOver ℓ S).map t ≤ (A.natNeEval2 ℓ).T.scale ϑ n.pt.1) :
    ϑ * FMS.rank (S.map (matZ A.F t)) - A.B.grpPrimes ℓ (S.map (matZ A.F t)) n ≤
        (A.B.localReal ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.isPurerank ℓ (S.map (matZ A.F t))
  have low := comapNeBd (φ := 0) pure (hSTendstoMem ϑ n.pt.2) (h.trans_eq (SMS.Sub.nId _).symm)
    (by rw [neg_zero, sId pure.1]; exact PrimesSupportMonomCond.toLinMap A ℓ t S)
    (PrimesSupportMonomCond.matNe A ℓ (A.dg.summable t S hS))
  have shift := add30 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, comapNe, (A.natNeEval2 ℓ).T.rel_eq_zero_of_le (PrimesSupportMonomCond.toLinMap A ℓ t S), ENNReal.toReal_zero] at low
  rw [NumFieldPrimesPlaceDegData.grpPrimes, NumFieldPrimesPlaceDegData.localReal]
  linarith

end PrimesPadicValIntCond

open SMS SMS.Sub CSys PrimesPadicValIntCond in
theorem finTransEq : PrimesPadicValIntCond := by
  intro A k E ℓ p v e hp
  refine padicLeCols A ℓ (PrimesSupportMonomCond.finA E e) ((grpLeInt2 ℓ E hp v e).trans_eq ?_)
  rw [GeoPlace.negNegStepEq, ← singleEqMul _ _ ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2), L2F.mul2,
      NNReal.coe_natCast]
  congr 1
  ring

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

/- P.M59118 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIsCoprimeCond_2
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)

theorem finAux_5 (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2

theorem imSubset {q : A.F × A.F} (hq : E.saMvP q) : A.IsFinGenerated (E.rHBd q) := by
  rw [← E.stepVarEq hq]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [BinFm.Data.stepE4, E.isSaturatedE _ hq.1]
  exact SMS.GeneratedBy.map _ (E.submSys2 (fun v => (E.fin v).2) _ _).1

theorem oneInfty {q : A.F × A.F} (hq : E.saMvP q) : BinFm.IntStep (E.rHBd q) E.sumR :=
  E.stepVarEq hq ▸ E.oneInfty hq.1

theorem subEqZero5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot, CSys.subEqZero2 n.pt.2]

theorem subEqZero4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natNeEval2 ℓ).intE n = 0) :
    A.B.grpPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).realizeTop, top]
  exact mul_eq_zero_of_right _ hn

theorem ioc3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) {n : A.X ℓ}
    (hn : (A.natNeEval2 ℓ).intE n = 0) :
    (A.natNeEval2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpPrimes ℓ (y.step i) n := by
  have hy' := suppMonomialIff.2 hy
  have integral : (A.natNeEval2 ℓ).b y n = ∫ c, A.B.grpPrimes ℓ (y.step c) n := by
    simp only [(A.natNeEval2 ℓ).grpOver2 y (hy'.finFldRange one_pos) n hn, NumFieldPrimesPlaceDegData.grpPrimes,
        A.B.realize_eq_pl]
  rw [integral, hy'.stepEqIoc one_pos (fun S => A.B.grpPrimes ℓ S n) (subEqZero5 ℓ n) (subEqZero4 ℓ hn)
      (mul_one _).ge]
  simp

theorem iocEqRange2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_)
      (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem rangeEqAdd {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) :
    ∑ j ∈ Finset.range (2 * R), FMS.rank (y.step (R - j)) = R + y.mom1 := by
  rw [← hy.addEqRange, A.eNNRealLeMetric, mul_one, add_comm]

theorem range26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rangeEqPow {q : A.F × A.F} (hq : E.saMvP q) :
    ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E.sections j) - j * FMS.rank ((E.rHBd q).step (E.sumR - j))) =
      radius (E.rHBd q) ^ 2 - E.sumR ^ 2 := by
  simp only [E.range12 hq.1, E.stepVarEq hq]
  rw [(oneInfty E hq).powEqRk, A.eNNRealLeMetric, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib,
      range26,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem logBd9 (R : ℕ) : (2 * R : ℕ) * (5 * lamBinEnt (4 * R + 1)) ≤
    200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEnt (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [lamBinEnt, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end PrimesIsCoprimeCond_2

open PrimesIsCoprimeCond_2 in
/-- 逐步推得条件 PrimesIsCoprimeCond_2。 -/
theorem intFin (stepsA : PrimesIsCoprimeCond_3) (comonAux : IsCoprimeSupportMonomCond) (hclosedAux : IocStepCond) :
    PrimesIsCoprimeCond_2 := by
  intro A k E p 𝔓 hc hp hd
  have int := oneInfty E hp
  have fin := imSubset E hp
  have hSteps := rangeEqPow E hp
  have gam := A.dg.nonpos _ (finAux_5 E 0)
  set y := E.rHBd ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.grpPrimes ℓ (y.step ((E.sumR : ℝ) - j))
    ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.sumR), ((A.dg.deg (E.sections (j + 1)) - A.dg.deg (E.sections j)) +
      ht p * (FMS.rank (E.sections j) - j * FMS.rank (y.step ((E.sumR : ℝ) - j))) + FMS.rank
          (y.step ((E.sumR : ℝ) - j)) * L -
      5 * lamBinEnt (4 * E.sumR + 1)) ≤ ∑ j ∈ Finset.range (2 * E.sumR),
          (b j + A.idlEqP (y.step ((E.sumR : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [stepsA A E p 𝔓 j hc hp hd, comonAux A E p j hc hp hj,
        monotone4 (show 2 * j + 1 ≤ 4 * E.sumR + 1 by omega)]
  have expIdentityMemSubalgebra : ∑ j ∈ Finset.range (2 * E.sumR), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y
      ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [ioc3 ℓ int ((A.natNeEval2 ℓ).intgIdL _ 0).2.1, ← Finset.mul_sum,
      iocEqRange2 _ fun a => A.B.grpPrimes ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.sumR), A.idlEqP (y.step ((E.sumR : ℝ) - j)) = -A.D y := by
    rw [hclosedAux A y E.sumR fin int, neg_neg, iocEqRange2 _ fun a => A.idlEqP (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * lamBinEnt _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.sections j), hSteps, rangeEqAdd int, expIdentityMemSubalgebra, height,
      Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [logBd9 E.sumR]

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

/- P.M79913 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace IocStepCond

theorem iocIff (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem stepEqZero_2 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.idlEqP (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, SmMask.degEqZero2]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, SmMask.degEqZero]

theorem stepEqIoc_2 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (a : ℝ) :
    A.idlEqP (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.idlEqP (y.step i)) a := by
  simp only [Set.indicator_apply, iocIff, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact stepEqZero_2 hl h

theorem iocEqC (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end IocStepCond

theorem iocIntegrable : IocStepCond := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.idlEqP (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [SmMask.D, funext (IocStepCond.stepEqIoc_2 hl), integral_finsetSum _ hint]
  simp only [IocStepCond.iocEqC]

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

/- P.M18619 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

def ArFm28 (A : SmMask) : Prop := RelMatrixSubMixedEmbeddingData A.B ∧ MatrixSubCond_2 A.dg

def degLog (A : SmMask) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.grpPrimes q S n

def logFinrank_10 (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * logFinrank_6 F + 2 * (lamBinEnt m + m * (1 + Real.log (Module.finrank ℚ F)))

def ArithAllDegreesFormCond_45 {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop :=
  ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def ArithAllDegreesFormCond_72 {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def IsCoprimeMatrixCond : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ BinFm.monomialRow (s, Q) e =
      BinFm.monomialRow ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * BinFm.linMat Q (-s) e = BinFm.linMat (1 : R) 0 e * t e

def MatrixCond_38 : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r :
    Matrix (Fin e) (Fin (e + 1)) R,
  r * BinFm.linMat Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e,
      r i j = s ^ a * Q ^ (e - 1 - a)

def PrimesIntegralEqCond_7 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ),
    (A.natNeEval2 q).intE n = 0 → A.IsFinGenerated y →
  BinFm.IntStep y R → A.logAux_2 q n y = -∑ j ∈ Finset.range (2 * R),
      degLog A q n (y.step ((R : ℝ) - j))

def PrimesIntegralEqCond_6 : Prop := ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (q : Nat.Primes) (n : A.X q),
    (A.natNeEval2 q).intE n = 0 →
  ∑ v, -A.logAux_2 q n (E.z v) - 720 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤
      degLog A q n (E.sections (2 * E.sumR))

def PrimesSubCond_22 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (s : A.psIdl) (Q e : ℕ)
    (S : A.M.Sub (Fin e)), ArFm28 A →
  A.B.IsStable q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toGsGeo.StepGen S →
  degLog A q n (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    degLog A q n S - FMS.rank S * Real.log Q + logFinrank_10 A.F (2 * e + 1) e

def PrimesSubCond_21 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (s : A.psIdl) (Q j : ℕ)
    (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), ArFm28 A → A.B.IsStable q n → 0 < Q → IsCoprime s Q →
      house (s : A.F) ≤ Q →
  A.B.toGsGeo.StepGen S → q ∉ 𝔓 → let t := BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)
  degLog A q n S - degLog A q n (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)) -
      degLog A q n (S.map (mvPolyFractionRing t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓,
          Real.log ℓ * (A.B.relGrpOver_4 ℓ t S).toReal ≤
    j * Real.log Q * FMS.rank (S.map (mvPolyFractionRing t) : A.M.Sub Unit) + logFinrank_10 A.F (j + 2) 1

def subAux_103 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    (A.natNeEval2 ℓ).T.toSMS.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.grpOver ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natNeEval2 ℓ).T.o

def PrimesSubCond_17 : Prop := ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ)
    (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (FMS.rank U - FMS.rank (Z i)) 0) ≤
        (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (subAux_103 A ℓ a Z r)

def PrimesSubCond_8 : Prop := ∀ (A : SmMask) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.psIdl)
    (Y : Fin k → (A.natNeEval2 ℓ).T.toSMS.Sub Unit)
  (X : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.natNeEval2 ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (Y v) ≤ (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) X

def PrimesStepCond_2 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.MvPBall k R H N z) (ℓ : Nat.Primes)
    (s a : A.psIdl) (Q e : ℕ) (v : Fin k),
  ArithAllDegreesFormCond_72 ℓ a (s - N v * Q) → A.B.op ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) e) (A.B.grpOver ℓ (C.E.sections e)) ≤
    subAux_103 A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def NumFieldPairwiseCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ),
    (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F),
      (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ ArithAllDegreesFormCond_72 ℓ (a ℓ v) (u v)) ∧
        (∀ ℓ : Nat.Primes, Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ
               (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      logNorm (u v) - k * X ≤ x ∧ x ≤ logNorm (u v)

def RangeMaxCond : Prop := ∀ (A : SmMask) (y z : A.M.F) (R' R : ℕ), BinFm.IntStep y R' →
    BinFm.IntStep z R →
  (R' + y.mom1) * (R - z.mom1) - radius y.negShift * radius z.negShift ≤ ∑ j ∈ Finset.range (2 * R'),
      ∑ i ∈ Finset.range (2 * R),
    max (FMS.rank (y.step ((R' : ℝ) - j)) - FMS.rank (z.step ((R : ℝ) - i))) 0

def SubmodSystemSubCond_3 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.MvPBall k R H N z) (s : A.psIdl) (Q : ℕ),
    (∀ v, s ≠ N v * Q) → 0 < Q →
  A.IsFinGenerated (arFm2 C s Q) ∧ BinFm.IntStep (arFm2 C s Q) (k * R) ∧ (arFm2 C s Q).mom1 = ∑ v, (z v).mom1 ∧
  (∀ j : ℕ, C.E.sections (j + 1) ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)))
      (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) j)) ∧
    (C.E.sections (j + 1)).map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) =
        (arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (FMS.rank (C.E.sections j) - j * FMS.rank
      ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    radius (arFm2 C s Q) ^ 2 - (k * R : ℝ) ^ 2

def IsCoprimePrimesCond : Prop := ∀ (A : SmMask) {k R H N z} (C : A.MvPBall k R H N z) (s : A.psIdl) (Q : ℕ),
    ArFm28 A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, logNorm (s - (N v : A.psIdl) * (Q : A.psIdl)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤
        logNorm (s - (N v : A.psIdl) * (Q : A.psIdl))) ∧
    ∑ v, x v * ((k * R + (arFm2 C s Q).mom1) * (R - (z v).mom1) - radius (arFm2 C s Q).negShift * radius
        (z v).negShift) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal

def PrimesBelowCond_2 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.MvPBall k R H N z),
    ∃ (f : A.PrA → ℝ) (g : Nat.Primes → ℝ),
  A.BelowA f g ∧ PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 2000 k R H)) ∧
  ∀ (P : A.PrA) (s : A.psIdl) (Q : ℕ) (σ : WittVectorSubfieldCarrier P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : WittVectorSubfieldCarrier P.1) →
      Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.reduceFil P (arFm2 C s Q))
      (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 σ)) ^ 2 ≤
               4 * (k * R) * f P

def MatrixCondCond_9 : Prop := IsCoprimeMatrixCond → MatrixCond_38 → PrimesSubCond_22
def ArithAllDegreesFormCond_73 : Prop := IsCoprimeMatrixCond → PrimesSubCond_21
def ArithAllDegreesFormCond_74 : Prop := PrimesSubCond_17 → PrimesSubCond_8 → PrimesStepCond_2 → NumFieldPairwiseCond →
    RangeMaxCond → SubmodSystemSubCond_3 →
  IsCoprimePrimesCond
def ArithAllDegreesFormCond_65 : Prop := PrimesIntegralEqCond_7 → PrimesIntegralEqCond_6 → PrimesSubCond_22 → PrimesSubCond_21 →
    SubmodSystemSubCond_3 →
  IsCoprimePrimesCond → PrimesBelowCond_2 → ∀ A : SmMask, ArFm28 A → FinSupportMonomMvPolyData A 2000

theorem frobBGt (h : NumFieldCond_23) (bGt : ∀ A : SmMask, ArFm28 A → FinSupportMonomMvPolyData A 2000) :
    NumFieldCond_14 :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, bGt _ ⟨h₁, h₂⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M56364 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

namespace ArithAllDegreesFormCond_74

theorem memIdeal {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : ArithAllDegreesFormCond_45 ℓ a b)
    (n : ℕ) :
    ArithAllDegreesFormCond_45 ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem subMemIdeal_2 {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem ptsLeEval {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem comonNe {A : SmMask} (comonAux : MatrixSubCond_2 A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.psIdl) (S : A.M.Sub ι) (hS : A.B.StepGen S) (ℓ : Nat.Primes) :
        A.B.relGrpOver_4 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := ptsLeEval fun p i => varLocalHeight (t p i)
  exact (comonAux t S c ∅ hS hc hle).1 ℓ

theorem matrixBound_189 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natNeEval2 ℓ).T.o ≤ subAux_103 A ℓ a Z r :=
  le_sup_right

theorem eNNRealLeRel_4 (comonAux_2 : PrimesSubCond_17) (comonAux_3 : PrimesSubCond_8) (hVal : PrimesStepCond_2) {A : SmMask}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (ℓ : Nat.Primes) (s : A.psIdl) (Q e : ℕ)
    (a : Fin k → A.psIdl) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ ArithAllDegreesFormCond_72 ℓ (a v) (s - N v * Q))
    (hcoAux : Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank U - FMS.rank ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (A.B.op ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) e)
          (A.B.grpOver ℓ (C.E.sections e))) := by
  refine (Finset.sum_le_sum fun v _ => comonAux_2 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact comonAux_3 A ℓ k (fun v => a v ^ (2 * R))
      (fun v => subAux_103 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => memIdeal ℓ.2 (hcoAux hvw) (2 * R))
    fun v => ⟨matrixBound_189 _ _ _ _ _, hVal A C ℓ s (a v) Q e v (ha v).2⟩

end ArithAllDegreesFormCond_74

open ArithAllDegreesFormCond_74 in
/-- 逐步推得条件 ArithAllDegreesFormCond_74。 -/
theorem subNeZeroLog : ArithAllDegreesFormCond_74 := by
  intro comonAux_2 comonAux_3 hVal cardCond_67 cardCond_68 cardCond A k R H N z C s Q coreAux_99 hNeA hQ hSMemQ
  obtain ⟨-, comonAux⟩ := coreAux_99
  set u : Fin k → A.psIdl := fun v => s - (N v : A.psIdl) * (Q : A.psIdl)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (hNeA v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.psIdl) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, subMemIdeal_2 hSMemQ _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, hdivAux, ha, hcoAux, hx⟩ := cardCond_67 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    hdivAux, hx, ?_⟩
  obtain ⟨-, hint, -, existsSmall, -⟩ := cardCond A C s Q hNeA hQ
  set y := arFm2 C s Q with hy
  have hz : ∀ v, BinFm.IntStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have diffExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, existsSmall, -⟩ := cardCond A C s Q hNeA hQ
  have hz : ∀ v, BinFm.IntStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have diffExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := comonNe comonAux (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))
      (C.E.submSys2 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := eNNRealLeRel_4 comonAux_2 comonAux_3 hVal C ℓ s Q (j + 1) (a ℓ)
        ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (hcoAux ℓ)
    rw [← (existsSmall j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (existsSmall j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (arFm2 C s Q).mom1) * (R - (z v).mom1) - radius
      (arFm2 C s Q).negShift * radius (z v).negShift ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := cardCond_68 A (arFm2 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (diffExp ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (diffExp ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [SmMask.dim]
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF NumberField

variable {A : SmMask} {ℓ : Nat.Primes}

private def subAux_170 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (i : ℕ) : (A.natNeEval2 ℓ).T.toSMS.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.natNeEval2 ℓ).T.o

private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    {S S' : (A.natNeEval2 ℓ).T.toSMS.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem subMonoLe (S : A.M.Sub Unit) : A.B.grpOver ℓ S ≤ (A.natNeEval2 ℓ).T.o := by
  rw [A.B.realize_eq_pl, ← (A.natNeEval2 ℓ).realizeTop]
  exact (A.natNeEval2 ℓ).realize.mono le_top

private theorem matrixEq_392 (b c : A.psIdl) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem matrixEq_517 (c : A.psIdl) :
    mvPolyFractionRing (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [mvPolyFractionRing]

private theorem matrixBound_69 (c : A.psIdl) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ S) ≤ A.B.grpOver ℓ S := by
  refine (A.B.matrixSub_2 ℓ _ S).trans ((A.B.grpOver ℓ).mono ?_)
  rw [matrixEq_517]
  exact (SMS.Sub.matLeS _ _ S).trans_eq (SMS.Sub.matEqS S)

private theorem isoBound (c : A.psIdl) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.natNeEval2 ℓ).T.o ≤
    (A.natNeEval2 ℓ).T.o := by
  have h := matrixBound_69 (ℓ := ℓ) c ⊤
  rwa [A.B.realize_eq_pl, (A.natNeEval2 ℓ).realizeTop] at h

private theorem existsEqAddOfLePowAddLe (a : A.psIdl) {i j : ℕ} (h : i ≤ j) : subAux_170 A ℓ a j ≤
    subAux_170 A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [subAux_170, subAux_170, pow_add, ← matrixEq_392, A.B.op_mul]
  exact opSupSupEqRightLe _ (isoBound _)

private theorem addBound_116 (a : A.psIdl) {Z : ℕ → A.M.Sub Unit} (hZImpl : Monotone Z) {i r : ℕ} (hi : i < r) :
    subAux_103 A ℓ a Z r ≤ A.B.grpOver ℓ (Z i) ⊔ subAux_170 A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (existsEqAddOfLePowAddLe a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((matrixBound_69 _ _).trans ((A.B.grpOver ℓ).mono (hZImpl hj)))
  · exact le_sup_of_le_right ((opSupSupEqRightLe _ (subMonoLe _)).trans (existsEqAddOfLePowAddLe a hj))

private theorem padicValIntEq_6 (a : A.psIdl) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, Nat.multiplicity_pow, Nat.cast_mul]

/-- 逐步推得素进赋值的等式。 -/
private theorem relEqENNReal_36 (a : A.psIdl) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ S ⊓ subAux_170 A ℓ a i) (subAux_170 A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FMS.rank S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FMS.rank S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
      (FMS.valNonneg5 S)
  have scalar : ∀ n : ℕ, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ S) (subAux_170 A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [subAux_170, A.B.hADistinct ℓ (a ^ n) S (pow_ne_zero n ha), padicValIntEq_6 a n]
    simp only [c, SmMask.dim]
    ring_nf
  have hle : subAux_170 A ℓ a (i + 1) ≤ subAux_170 A ℓ a i :=
      existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have key := (A.natNeEval2 ℓ).T.rel_add (A := A.B.grpOver ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.grpOver ℓ S ⊓ subAux_170 A ℓ a i ⊓ subAux_170 A ℓ a (i + 1) =
      A.B.grpOver ℓ S ⊓ subAux_170 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.natNeEval2 ℓ).T.rel_inf, (A.natNeEval2 ℓ).T.rel_inf, ← e, (A.natNeEval2 ℓ).T.rel_inf, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

/-- 逐步推得素进赋值的比较关系。 -/
private theorem eNNRealLeRel_8 (a : A.psIdl) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FMS.rank U - FMS.rank (Z i)) 0) ≤
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U ⊓ subAux_170 A ℓ a i)
        (A.B.grpOver ℓ (Z i) ⊔ subAux_170 A ℓ a (i + 1)) := by
  set P := A.B.grpOver ℓ U ⊓ subAux_170 A ℓ a i
  set Y := A.B.grpOver ℓ (Z i)
  set C := subAux_170 A ℓ a (i + 1)
  have hvAux : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  have hC : C ≤ subAux_170 A ℓ a i := existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have triA := (A.natNeEval2 ℓ).T.relBd2 P (Y ⊓ subAux_170 A ℓ a i ⊔ C) C
  rw [(A.natNeEval2 ℓ).T.relE, relEqENNReal_36 a ha U i, relEqENNReal_36 a ha (Z i) i] at triA
  have hmodAux : Y ⊓ subAux_170 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ subAux_170 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.natNeEval2 ℓ).T.rel P (Y ⊓ subAux_170 A ℓ a i ⊔ C) = (A.natNeEval2 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.natNeEval2 ℓ).T.rel3 ?_
    rw [hmodAux, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ subAux_170 A ℓ a i)]
  rw [hP] at triA
  refine le_trans ?_ (tsub_le_iff_right.2 triA)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg hvAux (FMS.valNonneg5 _))]
  rcases le_total (FMS.rank U - FMS.rank (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

/-- 用归纳法证明条件 PrimesSubCond_17。 -/
theorem subAnti : PrimesSubCond_17 := by
  intro A ℓ a Z r U ha hZImpl
  set X := subAux_103 A ℓ a Z r
  set V := A.B.grpOver ℓ U
  set W : ℕ → (A.natNeEval2 ℓ).T.toSMS.Sub Unit := fun i => V ⊓ (X ⊔ subAux_170 A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (existsEqAddOfLePowAddLe a h) _)
  have chain : ∀ n, (A.natNeEval2 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.natNeEval2 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (FMS.rank U - FMS.rank (Z i)) 0) ≤
      (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ subAux_170 A ℓ a (i + 1) ≤ X ⊔ subAux_170 A ℓ a i :=
      sup_le_sup_left (existsEqAddOfLePowAddLe a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ subAux_170 A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.natNeEval2 ℓ).T.rel_inf]
    refine (eNNRealLeRel_8 a ha Z i U).trans ((A.natNeEval2 ℓ).T.relBd11 (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (addBound_116 a hZImpl hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : subAux_170 A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.natNeEval2 ℓ).T.rel (W 0) (W r) = (A.natNeEval2 ℓ).T.rel (W 0) X := by
    refine (A.natNeEval2 ℓ).T.rel3 ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have hvAux : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hvAux (le_max_right _ _)]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ ∑ i ∈ Finset.range r, (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.natNeEval2 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.natNeEval2 ℓ).T.relBd3 inf_le_left X

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace ArithAllDegreesFormCond_73
variable {A : SmMask}

/-- 以 j * Real.log Q 为上界。 -/
theorem supportMonomLeLog {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    varLocalHeight (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1) () i) ≤ j * Real.log Q := by
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have listHeightLog_2 : house ((Q : A.psIdl) : A.F) = Q := by
    rw [show ((Q : A.psIdl) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1) () i : A.psIdl) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [BinFm.monomialRow, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.psIdl) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.psIdl) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [listHeightLog_2, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [varLocalHeight, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hQ1Aux) key)

theorem mulEq_230 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.psIdl) (b : Matrix κ ι A.psIdl) :
    mvPolyFractionRing (a * b) = mvPolyFractionRing a * mvPolyFractionRing b :=
  Matrix.map_mul

theorem matrixEq_108 {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ A.psIdl t) = matZ A.F t := by
  ext k i
  simp [matZ, mvPolyFractionRing]

theorem supportMonomEq_17 (e : ℕ) : BinFm.monomialRow ((0 : A.psIdl), (1 : A.psIdl)) e =
    matZ A.psIdl (BinFm.monomialRow ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [BinFm.monomialRow, matZ]

/-- 给出 A.B.grpPrimes q S n 的上界。 -/
theorem submodSystemBound_5 (homMove : IsCoprimeMatrixCond) (himageA : ArFm28 A) {q : Nat.Primes} {n : A.X q}
    (matrixCond_91 : A.B.IsStable q n) {s : A.psIdl} {Q j : ℕ} (hc : IsCoprime s (Q : A.psIdl))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.relGrpOver_4 q (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) S ≠ ∞) :
    A.B.grpPrimes q S n ≤ A.B.grpPrimes q (S ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.grpPrimes q (S.map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.relGrpOver_4 q (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homMove A.psIdl s Q hc
  obtain ⟨hinv, htRank, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := BinFm.monomialRow ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (mvPolyFractionRing (m (j + 1)))
  have ht' : t = matZ A.psIdl e₀ * m (j + 1) := by rw [htRank, supportMonomEq_17]
  have hfieldImpl : mvPolyFractionRing t = matZ A.F e₀ * mvPolyFractionRing (m (j + 1)) := by
    rw [ht', mulEq_230, matrixEq_108]
  have himage : (S.map (mvPolyFractionRing t) : A.M.Sub Unit) = S₁.map (matZ A.F e₀) := by
    rw [hfieldImpl, SMS.Sub.hIdL]
  have hSubmodSystemEq_2 : (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)).map (mvPolyFractionRing (m (j + 1))) =
      S₁ ⊓ SMS.Sub.comap (matZ A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [hfieldImpl, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]
  have hS := himageA.1.hMulEq_2 q (m (j + 1)) (m' (j + 1)) S n hinv matrixCond_91
  have hK := himageA.1.hMulEq_2 q (m (j + 1)) (m' (j + 1))
      (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)) n
    hinv matrixCond_91
  rw [hSubmodSystemEq_2] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.grpOver q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot]
  have hGrpOverEq_12 : A.B.grpOver q (S₁ ⊓ SMS.Sub.comap (matZ A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.grpOver q S₁ ⊓ SMS.Sub.comap e₀ ⊥ := by
    rw [A.B.grpOverE, hbot]
  have hle : (A.B.grpOver q S₁).map e₀ ≤ A.B.grpOver q (S₁.map (matZ A.F e₀)) := by
    have h := A.B.matrixSub_2 q (matZ A.psIdl e₀) S₁
    rwa [A.B.matrixAux_101, matrixEq_108] at h
  have hopAux : A.B.op q t (A.B.grpOver q S) ≤ (A.B.grpOver q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrixAux_101]
    exact SMS.Sub.monoE _ (A.B.matrixSub_2 q _ S)
  have hrel : (A.natNeEval2 q).T.rel (A.B.grpOver q (S₁.map (matZ A.F e₀))) ((A.B.grpOver q S₁).map e₀) ≤
      A.B.relGrpOver_4 q t S := by
    rw [NumFieldPrimesPlaceDegData.relGrpOver_4, himage]
    exact RelEdist.relBd _ _ hopAux
  have hmainA := CSys.smsBd2 e₀ (A.B.isPurerank q S₁).1 (hGrpOverEq_12 ▸ (A.B.isPurerank q _).1)
    (A.B.isPurerank q (S₁.map (matZ A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [NumFieldPrimesPlaceDegData.grpPrimes]
  rw [hGrpOverEq_12]
  linarith [ENNReal.toReal_mono hfin hrel]

end ArithAllDegreesFormCond_73

open ArithAllDegreesFormCond_73 in
/-- 用多项式估计证明条件 ArithAllDegreesFormCond_73。 -/
theorem logInsert : ArithAllDegreesFormCond_73 := by
  intro homMove A q n s Q j S 𝔓 himageA matrixCond_91 hQ hc hs injectiveWord hq t
  obtain ⟨hNeA, hvol⟩ := himageA.2 t S (j * Real.log Q) (insert q 𝔓) injectiveWord
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => supportMonomLeLog hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := submodSystemBound_5 homMove himageA matrixCond_91 hc S (hNeA q)
  have hlg : FMS.rank (S.map (mvPolyFractionRing t) : A.M.Sub Unit) ≤ 1 := by
    have h := FMS.strictrank.monotone (le_top : (S.map (mvPolyFractionRing t) : A.M.Sub Unit) ≤ ⊤)
    rwa [FMS.rankmass, Fintype.card_unit, Nat.cast_one, one_mul, A.eNNRealLeMetric] at h
  have hPowLeJ_5 : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left hPowLeJ_5 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [degLog, logFinrank_10]
  push_cast at hvol ⊢
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M36765 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

namespace ArithAllDegreesFormCond_65

/-- 逐步推得 ¬ (p : ℤ) ∣ Algebra.norm ℤ u。 -/
theorem normDivisibility_2 {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hNeA : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ hNeA)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by
          rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

theorem subLeLog_4 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ}
    {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

/-- 用反证法证明对数的比较关系。 -/
theorem logBound_309 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ logNorm (s - (c : 𝓞 F)) ∧ logNorm (s - (c : 𝓞 F)) ≤
        Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F,
      w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => subLeLog_4 w h1 h2 hs
  have hpowA : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← hpowA]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤
      (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← hpowA]
    gcongr with w
    linarith [(hb w).2]
  unfold logNorm Arithmetic.intHt
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity)
        (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith

theorem filterLeB {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y ≤ R :=
  (suppMonomialIff.2 hy).exComputableCase.filterLeB R.cast_nonneg A.eNNRealLeMetric.le

theorem rBd2 {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y.negShift ≤ R :=
  (L2F.rBd2 (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)

theorem rBd5 {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : |y.mom1| ≤ R :=
  (L2F.sqEqNonnegLe (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)

theorem sumBound_129 {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L)
    (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- 逐步推得维数的比较关系。 -/
theorem logBd9 (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), logFinrank_10 F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K),
        logFinrank_10 F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * lamBinEnt (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with starAux_9
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have hmgAux : 0 ≤ lamBinEnt (4 * K + 1) := by
    unfold lamBinEnt
    exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), logFinrank_10 F (j + 2) 1 + logFinrank_10 F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * lamBinEnt (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have hJLeK : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := monotone4 (show j + 2 ≤ 4 * K + 1 by omega)
    have prodEqMul := monotone4 (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold logFinrank_10 logFinrank_6
    push_cast
    rw [← starAux_9]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left hJLeK (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have a4A := mul_le_mul_of_nonneg_left hJLeK (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem addLeLog_17 (K : ℕ) : (K : ℝ) * lamBinEnt (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEnt (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [lamBinEnt, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

/-- 用反证法证明关于互素性的断言。 -/
theorem isCoprime2 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ}
    (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (hCLeH : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have isRelBind : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at hCLeH; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (isRelBind.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem subEqBot (A : SmMask) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] :
    A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm

end ArithAllDegreesFormCond_65

open ArithAllDegreesFormCond_65 in
/-- 逐步推得条件 ArithAllDegreesFormCond_65。 -/
theorem cardCond_21 : ArithAllDegreesFormCond_65 := by
  intro hclosedAux midAux_2 hDiv hVolumeBound cardCond htraceAux hRed A hA
  refine ⟨fun C s Q hs hQ => ⟨(cardCond A C s Q hs hQ).1, (cardCond A C s Q hs hQ).2.1⟩, ?_, fun C =>
      hRed A C⟩
  intro k R H N z C q m R' s y hy hyR mvPolynomialEval_43 hN hcop logMax_18
  set Q : ℕ := (q : ℕ) ^ m with hQEqAdd
  set n := (A.natNeEval2 q).isUnitIffEval y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have negYAux : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQc : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [hQEqAdd]
  have hn0Aux : (A.natNeEval2 q).intE n = 0 := ((A.natNeEval2 q).intgIdL y y).2.1
  have hst : A.B.IsStable q n := hA.1.nu q y hy
  have listHeightLog := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.psIdl) * (Q : A.psIdl) : A.psIdl) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYAux] at h1
    rw [← hQc] at logMax_18
    nlinarith
  have hIsCoprimeEq : IsCoprime s (Q : A.psIdl) := by simpa [hQEqAdd] using hcop
  have listHeightLog_2 : house (s : A.F) ≤ Q := by rw [hQc]; linarith
  have injectiveWord : ∀ e, A.B.toGsGeo.StepGen (C.E.sections e) :=
      fun e => (C.E.submSys2 (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, lab, mean, steps, hFinLab⟩ := cardCond A C s Q hs hQ
  obtain ⟨𝔓, x, hIdealMembership, hx, tor⟩ := htraceAux A C s Q hA hs hQ hIsCoprimeEq
  have hEmbedding : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, hvAux⟩ := hIdealMembership q hq
    have hu : s - (N v : A.psIdl) * (Q : A.psIdl) ≠ 0 := sub_ne_zero.2 (hs v)
    refine normDivisibility_2 q.2 hu ?_ hvAux
    exact isCoprime2 q.2 mvPolynomialEval_43 (hN v) (C.le v) hcop logMax_18
  have hsum := hclosedAux A q n (arFm2 C s Q) (k * R) hn0Aux fin lab
  have hsecImpl := midAux_2 A C.E q n hn0Aux
  have ev := fun j => hVolumeBound A q n s Q j (C.E.sections (j + 1)) 𝔓 hA hst hQ hIsCoprimeEq listHeightLog_2 (injectiveWord _) hEmbedding
  have natBd := fun j => hDiv A q n s Q j (C.E.sections j) hA hst hQ hIsCoprimeEq listHeightLog_2 (injectiveWord _)
  have step : ∀ j : ℕ, -degLog A q n ((arFm2 C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      degLog A q n (C.E.sections j) - degLog A q n (C.E.sections (j + 1)) -
      Real.log Q * (FMS.rank (C.E.sections j) - j * FMS.rank
          ((arFm2 C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))
          (C.E.sections (j + 1))).toReal +
      (logFinrank_10 A.F (j + 2) 1 + logFinrank_10 A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := natBd j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at A1
  have addLeMultiplicative : ∑ j ∈ Finset.range (2 * (k * R)), degLog A q n (C.E.sections j) -
      ∑ j ∈ Finset.range (2 * (k * R)), degLog A q n (C.E.sections (j + 1)) =
      degLog A q n (C.E.sections 0) - degLog A q n (C.E.sections (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at hFinLab
  rw [← hsum, addLeMultiplicative, hFinLab] at A1
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  rw [hCardLeR, C.diteEqLeftConstEq] at hsecImpl
  simp only [C.lab, Finset.sum_neg_distrib] at hsecImpl
  have gamEqZero_6 : degLog A q n (C.E.sections 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (injectiveWord 0)
    have b0A : A.B.grpPrimes q (C.E.sections 0) n = 0 := by
      rw [SMS.Sub.sId2 (C.E.sections 0) ⊥, NumFieldPrimesPlaceDegData.grpPrimes, subEqBot, CSys.subEqZero2 n.pt.2]
    unfold degLog
    rw [b0A, mul_zero, add_zero]
    exact d0
  have hsRange := logBd9 A.F (k * R)
  have hMulEq_132 := addLeLog_17 (k * R)
  set f := arFm2 C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with hLdef
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at hsecImpl hsRange hMulEq_132
  have hSupportMonomEq_3 : ∀ v, BinFm.IntStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab, C.range] at this
  have hmf := rBd5 lab
  have hnfImpl := rBd2 lab
  rw [hK] at hmf hnfImpl
  have hL0Aux : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR0Aux : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hdel : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have aevalAux_81 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have hNsubH : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have l2A : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYAux]
      exact le_mul_of_one_le_left negYAux.le aevalAux_81
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYAux]
      exact mul_le_mul_of_nonneg_right hNsubH negYAux.le
    obtain ⟨lo, hi⟩ := logBound_309 (s := s) hQ h1 h2 (by rw [hQc]; exact logMax_18)
    have cast : s - ((N v * Q : ℤ) : A.psIdl) = s - (N v : A.psIdl) * (Q : A.psIdl) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, x2Aux⟩ := hx v
    have := mul_nonneg hk0Aux hL0Aux
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.mom1) * (R - (z v).mom1) - radius f.negShift * radius (z v).negShift| ≤
      5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.mom1| ≤ 2 * (k * R) :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).mom1| ≤ 2 * R :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hR0Aux]; linarith [rBd5 (hSupportMonomEq_3 v)])
    have a3 := rBd2 (hSupportMonomEq_3 v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hnfImpl a3 (valNN _) (by positivity)
    have p3A := mul_nonneg (valNN f.negShift) (valNN (z v).negShift)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg p3A]
    linarith
  have key := sumBound_129 t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.mom1) * (R - (z v).mom1) - radius f.negShift * radius (z v).negShift) hdel hM
  have aEqSum : ∑ v, ((k * R + f.mom1) * (R - (z v).mom1) - radius f.negShift * radius (z v).negShift) =
      (k * R + f.mom1) * (k * R - f.mom1) - radius f.negShift * ∑ v, radius (z v).negShift := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [aEqSum] at key
  have sqrtLog_7 := L2F.pow3 (L := A.M.Sub Unit) A.eNNRealLeMetric f
  have alg : -t * (radius f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.mom1) * (k * R - f.mom1) -
      radius f.negShift * ∑ v, radius (z v).negShift) = t * (radius f.negShift * (∑ v, radius (z v).negShift - radius f.negShift)) := by
    rw [show radius f ^ 2 = radius f.negShift ^ 2 + f.mom1 ^ 2 by linarith]
    ring
  have hLogLePow_12 : t = m * Real.log (q : ℕ) := by rw [ht, hQc, Real.log_pow]
  have hk2Aux : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 hk2Aux) (mul_nonneg (sq_nonneg (R : ℝ)) hL0Aux)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) =
        5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have hLogEqBy_115 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) hL0Aux
      rw [this]
      linarith
    · have hk1Aux : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, hk1Aux⟩)).trans (C.le ⟨0, hk1Aux⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [hLdef, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) :=
          Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left hk2Aux (mul_nonneg (sq_nonneg (R : ℝ)) hL0Aux)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have hErrBd : 0 ≤ log7 2000 k R H := by unfold log7; positivity
  have hAddEqLeMulOfOneLeLeft : log7 2000 k R H ≤ (k + 1) * log7 2000 k R H :=
      le_mul_of_one_le_left hErrBd (by linarith)
  have toIntegerAux : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * logFinrank_5 A.F := by unfold logFinrank_5; positivity
  have hLogEq_88 : log7 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 *
      (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold log7; ring
  have hPowEqLog_4 : ((k : ℝ) * R) ^ 2 * logFinrank_5 A.F =
      100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold logFinrank_5; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at hMulEq_132
  rw [← hLogLePow_12]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M51222 -/
section
open NumberField UniqueFactorizationMonoid

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private lemma normalizedFactorsDvdI (p : Ideal R → Prop) [DecidablePred p] {I : Ideal R} (hI : I ≠ 0) :
    ((normalizedFactors I).filter p).prod ∣ I := by
  have h := prod_normalizedFactors hI
  rw [associated_iff_eq] at h
  conv_rhs => rw [← h]
  exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)

private lemma normalizedFactorsEq (p : Ideal R → Prop) [DecidablePred p] (I : Ideal R) :
    normalizedFactors ((normalizedFactors I).filter p).prod = (normalizedFactors I).filter p :=
  normalizedFactors_prod_of_prime fun q hq =>
      prime_of_normalized_factor q (Multiset.mem_of_mem_filter hq)

private lemma normalizedFactorsNeZero (p : Ideal R → Prop) [DecidablePred p] {I : Ideal R}
    (hI : I ≠ 0) :
    ((normalizedFactors I).filter p).prod ≠ 0 :=
  ne_zero_of_dvd_ne_zero hI (normalizedFactorsDvdI p hI)

private lemma idealIsPrime (p : Ideal R → Prop) [DecidablePred p] {I 𝔪 : Ideal R}
    (hIdealDivisibility : 𝔪.IsMaximal)
    (h : ((normalizedFactors I).filter p).prod ≤ 𝔪) : p 𝔪 := by
  obtain ⟨q, hq, hIdealIsPrime_2⟩ := (Ideal.IsPrime.multiset_prod_le hIdealDivisibility.isPrime).1 h
  have hprime := prime_of_normalized_factor q (Multiset.mem_of_mem_filter hq)
  have hmax : q.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
  rw [← hmax.eq_of_le hIdealDivisibility.ne_top hIdealIsPrime_2]
  exact Multiset.of_mem_filter hq

variable {k : ℕ} [DecidableEq (Ideal R)] (U : Fin k → Ideal R) (hU : ∀ v, U v ≠ 0)
  (w : Ideal R → Fin k)
  (hw : ∀ 𝔭 v, (normalizedFactors (U v)).count 𝔭 ≤ (normalizedFactors (U (w 𝔭))).count 𝔭)
include hU hw

private lemma normalizedFactorsDvdG {v v' : Fin k} {G : Ideal R} (hG : G ≤ U v ⊔ U v') :
    ((normalizedFactors (U v)).filter (w · = v')).prod ∣ G := by
  rw [Ideal.dvd_iff_le]
  refine hG.trans (sup_le (Ideal.le_of_dvd (normalizedFactorsDvdI _ (hU v))) (Ideal.le_of_dvd ?_))
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (normalizedFactorsNeZero _ (hU v)) (hU v'),
    normalizedFactorsEq, Multiset.le_iff_count]
  intro 𝔭
  rw [Multiset.count_filter]
  split_ifs with h
  · rw [← h]
    exact hw 𝔭 v
  · exact Nat.zero_le _

/-- 分情况证明连乘积的归属条件。 -/
private lemma normalizedFactorsDivisibility (G : Fin k → Fin k → Ideal R) (hG0Aux : ∀ v v', G v v' ≠ 0)
    (hG : ∀ v v', v ≠ v' → G v v' ≤ U v ⊔ U v') (v : Fin k) :
    U v ∣ ((normalizedFactors (U v)).filter (w · = v)).prod * ∏ v' ∈ Finset.univ.erase v,
        G v v' := by
  have ha := normalizedFactorsNeZero (w · = v) (hU v)
  have hP : ∏ v' ∈ Finset.univ.erase v, G v v' ≠ 0 := Finset.prod_ne_zero_iff.2 fun v' _ => hG0Aux v v'
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (hU v) (mul_ne_zero ha hP),
      normalizedFactors_mul ha hP,
    normalizedFactorsEq, Multiset.le_iff_count]
  intro 𝔭
  rw [Multiset.count_add, Multiset.count_filter]
  split_ifs with h
  · exact Nat.le_add_right _ _
  · have hmem : w 𝔭 ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
    have h2 := (normalizedFactorsDvdG U hU w hw (hG v (w 𝔭) (Ne.symm h))).trans
      (Finset.dvd_prod_of_mem (G v) hmem)
    have hc := Multiset.count_le_of_le 𝔭
      ((dvd_iff_normalizedFactors_le_normalizedFactors (normalizedFactorsNeZero _ (hU v)) hP).1 h2)
    simp only [normalizedFactorsEq, Multiset.count_filter, ↓reduceIte] at hc
    exact hc.trans (Nat.le_add_left _ _)

end Dedekind

section Field

variable {F : Type} [Field F] [NumberField F]

private lemma idealEqNatAbs (D : ℤ) :
    Ideal.absNorm (Ideal.span {(D : 𝓞 F)}) = D.natAbs ^ Module.finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 F)) D, Algebra.norm_algebraMap,
    NumberField.RingOfIntegers.rank, Int.natAbs_pow]

private lemma idealNeTop_2 (ℓ : ℕ) [Fact ℓ.Prime] : Ideal.span {(ℓ : 𝓞 F)} ≠ ⊤ := by
  intro h
  have h1 := Ideal.absNorm_eq_one_iff.2 h
  rw [← Int.cast_natCast, idealEqNatAbs, Int.natAbs_natCast, pow_eq_one_iff] at h1
  rcases h1 with h1 | h1
  · exact (Fact.out : ℓ.Prime).one_lt.ne' h1
  · exact (Module.finrank_pos (R := ℚ) (M := F)).ne' h1

/-- 改写后证明 ¬ ℓ ∣ Ideal.absNorm I。 -/
private lemma idealDivisibility_3 (ℓ : ℕ) [Fact ℓ.Prime] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (h : I ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤) : ¬ ℓ ∣ Ideal.absNorm I := by
  intro hd
  have : Finite (𝓞 F ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1
      (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' ℓ hd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : (ℓ : 𝓞 F) * y ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 F) ∈ I ⊔ Ideal.span {(ℓ : 𝓞 F)} := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hj
  have hyI : y ∈ I := by
    have e : y = y * i + c * ((ℓ : 𝓞 F) * y) := by linear_combination (-y) * hij
    rw [e]
    exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hy)
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 hyI, addOrderOf_zero] at hx
  exact (Fact.out : ℓ.Prime).one_lt.ne hx

/-- 选取 a 使 a ≠ 0。 -/
private lemma uNeIdeal_3 (ℓ : ℕ) [Fact ℓ.Prime] {𝔞 : Ideal (𝓞 F)} (hValBd : 𝔞 ≠ 0) :
    ∃ (a : 𝓞 F) (𝔟 : Ideal (𝓞 F)), a ≠ 0 ∧ 𝔟 ≠ ⊥ ∧ Ideal.span {a} = 𝔞 * 𝔟 ∧
      𝔟 ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
  have hL : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq
      (Ideal.mul_le_left : 𝔞 * Ideal.span {(ℓ : 𝓞 F)} ≤ 𝔞)
    (mul_ne_zero hValBd hL)
  have hmem : a ∈ 𝔞 := by
    rw [← ha]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  obtain ⟨𝔟, hConstBd⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  have htop : 𝔟 ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
    have e : 𝔞 * (Ideal.span {(ℓ : 𝓞 F)} ⊔ 𝔟) = 𝔞 * ⊤ := by
      rw [Ideal.mul_sup, ← hConstBd, ha, Ideal.mul_top]
    rw [sup_comm]
    exact mul_left_cancel₀ hValBd e
  have hb : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [bot_sup_eq] at htop
    exact idealNeTop_2 ℓ htop
  refine ⟨a, 𝔟, ?_, hb, hConstBd, htop⟩
  rintro rfl
  refine mul_ne_zero hValBd (by rwa [Ideal.zero_eq_bot]) ?_
  rw [← hConstBd, Ideal.span_singleton_eq_bot.2 rfl, Ideal.zero_eq_bot]

private lemma arithmeticEqLog_2 {x : 𝓞 F} (hx : x ≠ 0) :
    Arithmetic.AllDegreesForm.logNorm x = Real.log (Ideal.absNorm (Ideal.span {x})) / Module.finrank ℚ F := by
  have h0 : Algebra.norm ℤ x ≠ 0 := by
    rw [← Int.natAbs_ne_zero, ← Ideal.absNorm_span_singleton, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot]
    exact hx
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs h0
  rw [Arithmetic.AllDegreesForm.logNorm, Arithmetic.intHt, max_eq_right h1, Ideal.absNorm_span_singleton,
      Nat.cast_natAbs,
    Int.cast_abs]

end Field

private def primesAux_17 : Nat.Primes ↪ ℕ := ⟨fun ℓ => (ℓ : ℕ), fun _ _ h => Subtype.ext h⟩

private lemma infLeC (𝔓 : Finset Nat.Primes) (m : ℕ) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) ≤ Real.log m := by
  have e : ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) =
      ∑ p ∈ 𝔓.map primesAux_17, Real.log p * (m.factorization p : ℝ) := by
    rw [Finset.sum_map]
    rfl
  have hnn : ∀ p : ℕ, 0 ≤ Real.log p * (m.factorization p : ℝ) := fun p =>
    mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  rw [e, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  calc _ ≤ ∑ p ∈ 𝔓.map primesAux_17 ∪ m.primeFactors, Real.log p * (m.factorization p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => hnn p
    _ = ∑ p ∈ m.primeFactors, Real.log p * (m.factorization p : ℝ) := by
        refine (Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
        simp [hp]
    _ = _ := Finset.sum_congr rfl fun p _ => mul_comm _ _

private lemma logE5 (𝔓 : Finset Nat.Primes) {m : ℕ}
    (h : ∀ p ∈ m.primeFactors, ∃ ℓ ∈ 𝔓, (ℓ : ℕ) = p) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) = Real.log m := by
  have e : ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) =
      ∑ p ∈ 𝔓.map primesAux_17, Real.log p * (m.factorization p : ℝ) := by
    rw [Finset.sum_map]
    rfl
  rw [e, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hsub : m.primeFactors ⊆ 𝔓.map primesAux_17 := fun p hp => by
    obtain ⟨ℓ, hℓ, rfl⟩ := h p hp
    exact Finset.mem_map_of_mem _ hℓ
  rw [← Finset.sum_subset hsub fun p _ hp => ?_]
  · exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    simp [hp]

private lemma logBound_350 (𝔓 : Finset Nat.Primes) {a b c : ℕ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a ∣ b * c) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (a.factorization ℓ : ℝ) ≤
      ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (b.factorization ℓ : ℝ) + ∑ ℓ ∈ 𝔓,
          Real.log (ℓ : ℕ) * (c.factorization ℓ : ℝ) := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hb hc) h
  have hle := (Nat.factorization_le_iff_dvd ha (mul_ne_zero hb hc)).2 h
  rw [Nat.factorization_mul hb hc] at hle
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  exact_mod_cast hle ℓ

/-- 用反证法证明条件 NumFieldPairwiseCond。 -/
theorem isEmptyOrNonemptyIsEmptyElim_2 : NumFieldPairwiseCond := by
  intro F _ _ k u X hu hX hD
  classical
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨∅, fun _ v => isEmptyElim v, fun ℓ hℓ => absurd hℓ (Finset.notMem_empty ℓ),
      fun _ v => isEmptyElim v, fun _ v => isEmptyElim v, fun v => isEmptyElim v⟩
  have hnpos : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set U : Fin k → Ideal (𝓞 F) := fun v => Ideal.span {u v} with hUdef
  have hU : ∀ v, U v ≠ 0 := fun v => by
    rw [hUdef, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hu v
  have hmax : ∀ 𝔭 : Ideal (𝓞 F), ∃ w, ∀ v,
      (normalizedFactors (U v)).count 𝔭 ≤ (normalizedFactors (U w)).count 𝔭 := fun 𝔭 => by
    obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ
        (fun v => (normalizedFactors (U v)).count 𝔭)
      Finset.univ_nonempty
    exact ⟨w, fun v => hw v (Finset.mem_univ v)⟩
  choose w hw using hmax
  have hD' : ∀ v v', ∃ D : ℤ, v ≠ v' → D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u v'} :=
    fun v v' => by
      by_cases h : v = v'
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨D, hD⟩ := hD h
        exact ⟨D, fun _ => hD⟩
  choose D hAdjoinMembership using hD'
  set G : Fin k → Fin k → Ideal (𝓞 F) :=
      fun v v' => if v = v' then 1 else Ideal.span {(D v v' : 𝓞 F)} with hGdef
  have hG0Aux : ∀ v v', G v v' ≠ 0 := fun v v' => by
    by_cases h : v = v'
    · simp [hGdef, h]
    · simp only [hGdef, h, ↓reduceIte, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot,
          Int.cast_eq_zero]
      exact (hAdjoinMembership v v' h).1
  have hG : ∀ v v', v ≠ v' → G v v' ≤ U v ⊔ U v' := fun v v' h => by
    simp only [hGdef, hUdef, h, ↓reduceIte]
    rw [Ideal.span_singleton_le_iff_mem, ← Ideal.span_insert]
    exact (hAdjoinMembership v v' h).2.2
  set A : Fin k → Ideal (𝓞 F) := fun v => ((normalizedFactors (U v)).filter (w · = v)).prod
  have hA0Aux : ∀ v, A v ≠ 0 := fun v => normalizedFactorsNeZero _ (hU v)
  have hIdealEqBy_8 : ∀ v, A v ∣ U v := fun v => normalizedFactorsDvdI _ (hU v)
  have hUnivEq_13 : ∀ v, U v ∣ A v * ∏ v' ∈ Finset.univ.erase v, G v v' :=
    normalizedFactorsDivisibility U hU w hw G hG0Aux hG
  have hgen : ∀ (ℓ : Nat.Primes) v, ∃ (a : 𝓞 F) (𝔟 : Ideal (𝓞 F)), a ≠ 0 ∧ 𝔟 ≠ ⊥ ∧
      Ideal.span {a} = A v * 𝔟 ∧ 𝔟 ⊔ Ideal.span {((ℓ : ℕ) : 𝓞 F)} = ⊤ := fun ℓ v => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    exact uNeIdeal_3 (ℓ : ℕ) (hA0Aux v)
  choose a 𝔟 ha0 hSubmodDistinct_6 ha hConstBd using hgen
  set T : Finset ℕ := Finset.univ.biUnion fun v => (Algebra.norm ℤ (u v)).natAbs.primeFactors
  refine ⟨T.subtype Nat.Prime, a, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨v, -, hvAux⟩ := Finset.mem_biUnion.1 (Finset.mem_subtype.1 hℓ)
    exact ⟨v, Int.ofNat_dvd_left.2 (Nat.dvd_of_mem_primeFactors hvAux)⟩
  · intro ℓ v
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    refine ⟨ha0 ℓ v, Ideal.absNorm (𝔟 ℓ v), idealDivisibility_3 (ℓ : ℕ) (hSubmodDistinct_6 ℓ v) (hConstBd ℓ v), ?_⟩
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
        ← Ideal.span_singleton_mul_span_singleton, ha,
      mul_comm (Ideal.span _)]
    exact mul_dvd_mul (hIdealEqBy_8 v) (Ideal.dvd_iff_le.2
        ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.absNorm_mem _)))
  · intro ℓ v v' hvv'
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    set J := Ideal.span {a ℓ v} ⊔ Ideal.span {a ℓ v'} with hJdef
    have hJ0Aux : J ≠ ⊥ := fun h => ha0 ℓ v (by
      rw [← Ideal.span_singleton_eq_bot]
      exact le_bot_iff.1 (h ▸ le_sup_left))
    have hJA : J ⊔ Ideal.span {((ℓ : ℕ) : 𝓞 F)} = ⊤ := by
      by_contra hNeA
      obtain ⟨𝔪, hIdealDivisibility, hle⟩ := Ideal.exists_le_maximal _ hNeA
      have key : ∀ v₀, Ideal.span {a ℓ v₀} ≤ 𝔪 → w 𝔪 = v₀ := fun v₀ h => by
        rw [ha] at h
        rcases hIdealDivisibility.isPrime.mul_le.1 h with h | h
        · exact idealIsPrime (w · = v₀) hIdealDivisibility h
        · refine absurd (top_le_iff.1 ?_) hIdealDivisibility.ne_top
          rw [← hConstBd ℓ v₀]
          exact sup_le h (le_sup_right.trans hle)
      exact hvv' ((key v (le_sup_left.trans (le_sup_left.trans hle))).symm.trans
        (key v' (le_sup_right.trans (le_sup_left.trans hle))))
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.1 (Ideal.absNorm_mem J)
    obtain ⟨x₁, rfl⟩ := Ideal.mem_span_singleton'.1 hy₁
    obtain ⟨x₂, rfl⟩ := Ideal.mem_span_singleton'.1 hy₂
    exact ⟨x₁, x₂, Ideal.absNorm J, idealDivisibility_3 (ℓ : ℕ) hJ0Aux hJA, hy⟩
  · intro v
    dsimp only
    have hIdealEqNorm : Ideal.absNorm (U v) = (Algebra.norm ℤ (u v)).natAbs :=
        Ideal.absNorm_span_singleton _
    have hAn : Ideal.absNorm (A v) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact hA0Aux v
    have hSumMemRange : Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v') ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact Finset.prod_ne_zero_iff.2 fun v' _ => hG0Aux v v'
    have hpad : ∀ ℓ : Nat.Primes,
        padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) = (Ideal.absNorm (A v)).factorization ℓ :=
            fun ℓ => by
      have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
      have hb : Ideal.absNorm (𝔟 ℓ v) ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact hSubmodDistinct_6 ℓ v
      rw [padicValInt, ← Ideal.absNorm_span_singleton, ha, map_mul, ← Nat.factorization_def _ ℓ.2,
        Nat.factorization_mul hAn hb, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (idealDivisibility_3 (ℓ : ℕ) (hSubmodDistinct_6 ℓ v) (hConstBd ℓ v)), add_zero]
    have hx : ∑ ℓ ∈ T.subtype Nat.Prime, Real.log ((ℓ : ℕ) : ℝ) *
          ((padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) : ℝ) / (Module.finrank ℚ F : ℝ)) =
        (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) *
            ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) /
          (Module.finrank ℚ F : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [hpad ℓ, mul_div_assoc]
    have diffExp : Arithmetic.AllDegreesForm.logNorm (u v) =
        Real.log (Ideal.absNorm (U v)) / (Module.finrank ℚ F : ℝ) :=
      arithmeticEqLog_2 (hu v)
    have wittVector_115 : Real.log (Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v')) ≤
        k * ((Module.finrank ℚ F : ℝ) * X) := by
      rw [map_prod, Nat.cast_prod, Real.log_prod fun v' _ => by
        have h : Ideal.absNorm (G v v') ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact hG0Aux v v'
        exact_mod_cast h]
      calc ∑ v' ∈ Finset.univ.erase v, Real.log (Ideal.absNorm (G v v'))
          ≤ ∑ v' ∈ Finset.univ.erase v, (Module.finrank ℚ F : ℝ) * X :=
              Finset.sum_le_sum fun v' hv' => by
            have h := Ne.symm (Finset.ne_of_mem_erase hv')
            simp only [hGdef, h, ↓reduceIte]
            rw [idealEqNatAbs, Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
            exact mul_le_mul_of_nonneg_left (hAdjoinMembership v v' h).2.1 (Nat.cast_nonneg _)
        _ ≤ ∑ finrankAux_32 : Fin k, (Module.finrank ℚ F : ℝ) * X :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
              mul_nonneg (Nat.cast_nonneg _) hX
        _ = k * ((Module.finrank ℚ F : ℝ) * X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS : Real.log (Ideal.absNorm (U v)) ≤
        (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) *
            ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) +
          Real.log (Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v')) := by
      rw [← logE5 (T.subtype Nat.Prime) (m := Ideal.absNorm (U v)) fun p hp => ?_]
      · refine (logBound_350 _ hAn hSumMemRange ?_).trans (add_le_add le_rfl (infLeC _ _))
        rw [← map_mul]
        exact map_dvd _ (hUnivEq_13 v)
      · rw [hIdealEqNorm] at hp
        have hp' : p ∈ T := Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hp⟩
        exact ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, Finset.mem_subtype.2 hp', rfl⟩
    have hupAux : (∑ ℓ ∈ T.subtype Nat.Prime,
        Real.log (ℓ : ℕ) * ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) ≤
        Real.log (Ideal.absNorm (U v)) := by
      refine (infLeC _ _).trans (Real.log_le_log ?_ ?_)
      · exact_mod_cast Nat.pos_of_ne_zero hAn
      · have hUn : Ideal.absNorm (U v) ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact hU v
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hUn) (map_dvd _ (hIdealEqBy_8 v))
    rw [diffExp]
    refine ⟨le_of_le_of_eq ?_ hx.symm, le_of_eq_of_le hx ?_⟩
    · rw [sub_le_iff_le_add, div_add' _ _ _ hnpos.ne', div_le_div_iff_of_pos_right hnpos]
      nlinarith
    · exact (div_le_div_iff_of_pos_right hnpos).2 hupAux

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

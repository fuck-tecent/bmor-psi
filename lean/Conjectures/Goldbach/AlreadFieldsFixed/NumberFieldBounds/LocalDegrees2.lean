import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LocalDegrees
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer4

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

/-! 从素数处子模的相对秩定义局部次数，比较直和与矩阵像的贡献。 对各素数处的像的亏量求和，验证可和性并给出整体上界。 -/

/- P.M33068 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def addLeCard (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (matZ A.F t)) +
    A.B.rankLeMinpoly t S

def PrimesMatrixCond_3 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι ∧ A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.grpOver ℓ (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ SMS.Sub.comap t ⊥ ∧
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (matZ A.F t))

def PrimesMatrixCond_11 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.localReal ℓ (s * t) S + A.B.localReal ℓ t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.localReal ℓ s (S.map (matZ A.F t)) + A.B.localReal ℓ t S

def PrimesMatrixCond_5 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.localReal ℓ (q • t) S =
      A.B.localReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FMS.rank (S.map (matZ A.F t)))

def PrimesMatrixCond_8 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.localReal ℓ t S = 0

def PrimesMatrixCond_7 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ) → A.B.localReal ℓ t S =
        A.B.localReal ℓ t' S

def DegSubCond : Prop :=
  ∀ (A : SmMask) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def MatrixSubCond_7 : Prop :=
  ∀ (A : SmMask) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toGsGeo.StepGen S →
    addLeCard A S (s * t) + addLeCard A (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      addLeCard A S t + addLeCard A (S.map (matZ A.F t)) s

def MatrixSubCond_4 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toGsGeo.StepGen S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    addLeCard A S g ≤ FMS.rank S * Real.log q + logCost g

def SubMatrixCond_2 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toGsGeo.StepGen X →
    addLeCard A X (projLeftMat ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def SubMatrixCond : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.toGsGeo.StepGen K → q ≠ 0 →
    addLeCard A K (q • inclRightMat κ ι) = FMS.rank K * Real.log |(q : ℝ)|

/-- 要求 addLeCard A S t = addLeCard A S t'。 -/
def MatrixSubCond_6 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ) → addLeCard A S t = addLeCard A S t'

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesMatrixCond_11
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mul45 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem linMap2 (A : SmMask) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)).map (matZ A.F t) =
      S.map (matZ A.F t) ⊓ SMS.Sub.comap (matZ A.F s) ⊥ := by
  rw [mul45, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]

end PrimesMatrixCond_11

open PrimesMatrixCond_11 in
/-- 改写后证明条件 PrimesMatrixCond_11。 -/
theorem grpOverSubmodSystem (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_11 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (grpOver A ℓ t S).2.2.2
  have hK : A.B.grpOver ℓ (S.map (matZ A.F t)) ⊓ SMS.Sub.comap s ⊥ ⊓ (A.B.grpOver ℓ S).map t =
      (A.B.grpOver ℓ S ⊓ SMS.Sub.comap (s * t) ⊥).map t := by
    rw [← SMS.Sub.comapEqV, SMS.Sub.comapSm2, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.localReal ℓ (s * t) S = A.B.localReal ℓ s (S.map (matZ A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.grpOver ℓ (S.map (matZ A.F t))).map s) (((A.B.grpOver ℓ S).map t).map s) := by
    rw [NumFieldPrimesPlaceDegData.localReal, mul45, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL]
    exact (A.B.pl ℓ).T.rel_add (SMS.Sub.monoE s hXY) (grpOver A ℓ s (S.map (matZ A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel8 s hXY
  rw [← (A.B.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  have h₃ : A.B.localReal ℓ t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (S.map (matZ A.F t)) ⊓ SMS.Sub.comap s ⊥)
        ((A.B.grpOver ℓ S ⊓ SMS.Sub.comap (s * t) ⊥).map t) := by
    rw [NumFieldPrimesPlaceDegData.localReal, linMap2, (grpOver A ℓ s (S.map (matZ A.F t))).2.2.1,
        (grpOver A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod SMS SMS.Sub

namespace PrimesMatrixCond_5
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relEqReal14 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (hkerAux : A.B.grpOver ℓ (S ⊓ comap (matZ A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ comap t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.natNeEval2 ℓ).T.rel ((A.B.grpOver ℓ S).map t) ((A.natNeEval2 ℓ).T.scale ϑ ((A.B.grpOver ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FMS.rank (S.map (matZ A.F t))) := by
  have e := EvalNeZero.relEqReal11 t (A.B.isPurerank ℓ S).1 (hkerAux ▸ (A.B.isPurerank ℓ _).1) h
  rw [← hkerAux, (A.B.isPurerank ℓ S).2, (A.B.isPurerank ℓ _).2, FMS.rankMapKer (matZ A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FMS.valNonneg5 _)) (mul_nonneg h (FMS.valNonneg5 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end PrimesMatrixCond_5

/-- 利用外延性证明条件 PrimesMatrixCond_5。 -/
theorem matrixGrpOver (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_5 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : matZ A.F (q • t) = (q : A.F) • matZ A.F t := by
    ext
    simp [matZ]
  have hC := (A.natNeEval2 ℓ).T.map_mem_C t _ (A.B.isPurerank ℓ S).1.1
  have e' : (A.B.grpOver ℓ S).map (q • t) = (A.natNeEval2 ℓ).T.scale (padicValInt ℓ q) ((A.B.grpOver ℓ S).map t) := by
    rw [← A.B.normLeN ℓ _ hC q hq, Sub.hIdL, Matrix.smul_mul, Matrix.one_mul]
  rw [NumFieldPrimesPlaceDegData.localReal, e, smulSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    (A.natNeEval2 ℓ).T.rel_add (matLeS q t _) (grpOver A ℓ t S).2.2.2, e',
    PrimesMatrixCond_5.relEqReal14 A ℓ t S (grpOver A ℓ t S).2.2.1 (Nat.cast_nonneg _), NumFieldPrimesPlaceDegData.localReal]

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod SMS SMS.Sub

/-- 利用外延性证明条件 PrimesMatrixCond_8。 -/
theorem castRingHomMatrix (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_8 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : matZ A.F s * matZ A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matZ A.F t * matZ A.F s = matZ A.F (1 - t * s) := by
    ext i j
    simp [matZ, Matrix.mul_apply, Matrix.one_apply]
  have himgAux : S.map (matZ A.F t) = (⊤ ⊓ S.comap (matZ A.F s)) ⊓ Sub.comap
      (matZ A.F (1 - t * s)) ⊥ := by
    rw [comapSm13 hc, top_inf_eq, inf_comm, e]
  have hEq34 : A.B.grpOver ℓ (S.map (matZ A.F t)) ≤ (A.B.grpOver ℓ S).map t := by
    rw [himgAux, (grpOver A ℓ (1 - t * s) _).2.2.1, A.B.grpOverE, comapSm13 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.natNeEval2 ℓ).T.rel_eq_zero_of_le hEq34

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesMatrixCond_7

theorem subEq_48 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    matZ R (t - t') = matZ R t - matZ R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem grpOverLeSubmodSystem (grpOver : PrimesMatrixCond_3) (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ)) :
    A.B.grpOver ℓ S ≤ SMS.Sub.comap (t - t') ⊥ := by
  rw [← subEq_48] at h
  have hkerAux := (grpOver A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at hkerAux
  rw [hkerAux]
  exact inf_le_right

end PrimesMatrixCond_7

/-- 改写后证明条件 PrimesMatrixCond_7。 -/
theorem grpOver_4 (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_7 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [NumFieldPrimesPlaceDegData.localReal, NumFieldPrimesPlaceDegData.localReal, MatCalculus.coeCongrEq h,
    MatCalculus.coeCongrEq (PrimesMatrixCond_7.grpOverLeSubmodSystem grpOver A ℓ h)]

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace DegSubCond

variable (A : SmMask)

private theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMat A.F e * reindexMat A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMat, Ne.symm hk])
    (by simp)]
  simp [reindexMat, Matrix.one_apply, eq_comm]

theorem degEq_10 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← SMS.Sub.subEqBot2 (reindexMat A.F e), A.dg.reindex e ⊥ (SMS.GeneratedBy.bot ι)]

theorem degEq_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← SMS.Sub.subEqTop5 (mulEqOne_17 A e), A.dg.reindex e ⊤ (SMS.GeneratedBy.top ι)]

theorem degEq_12 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqBot12, A.dg.dirSubmodules _ _ (SMS.GeneratedBy.bot ι) (SMS.GeneratedBy.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.degEqZero
  rw [unit, add_zero]

theorem degEq_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqTop11, A.dg.dirSubmodules _ _ (SMS.GeneratedBy.top ι) (SMS.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero2
  rw [unit, add_zero]

theorem degEq_15 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degEq_12, degEq_10 A (Equiv.emptySum (Fin 0) Unit), ← degEq_5,
      degEq_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.degEqZero, A.degEqZero2⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← degEq_10 A e, degEq_12, ← degEq_9 A e, degEq_5]
    exact ih

end DegSubCond

/-- 改写后证明条件 DegSubCond。 -/
theorem degEqEquivFin : DegSubCond := fun A ι _ => by
  rw [DegSubCond.degEq_10 A (Fintype.equivFin ι),
      DegSubCond.degEq_9 A (Fintype.equivFin ι)]
  exact DegSubCond.degEq_15 A _

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace MatrixSubCond_7

variable {A : SmMask} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mul45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ A.F (s * t) =
    matZ A.F s * matZ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem sms8 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ SMS.Sub.comap (matZ A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ) := by
  rw [mul45, ← SMS.Sub.comapEqV, inf_assoc, ← SMS.Sub.comapSmId3, inf_bot_eq]

theorem submodSystemEqMatrix_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)).map (matZ A.F t) =
      S.map (matZ A.F t) ⊓ SMS.Sub.comap (matZ A.F s) (⊥ : A.M.Sub μ) := by
  rw [mul45, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]

theorem matrixEq_514 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (matZ A.F (s * t)) = (S.map (matZ A.F t)).map (matZ A.F s) := by
  rw [mul45, SMS.Sub.hIdL]

theorem primesENNRealEq_5 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalReal t S ≠ ∞) :
    A.B.rankLeMinpoly t S = (A.B.globalReal t S).toReal := by
  rw [NumFieldPrimesPlaceDegData.globalReal, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top h), NumFieldPrimesPlaceDegData.rankLeMinpoly]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem addEqPrimes {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toGsGeo.StepGen S) (hS' : A.B.toGsGeo.StepGen S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.rankLeMinpoly t S + A.B.rankLeMinpoly t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.localReal ℓ t S + A.B.localReal ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [primesENNRealEq_5 h, primesENNRealEq_5 h', ← ENNReal.toReal_add h h', NumFieldPrimesPlaceDegData.globalReal, NumFieldPrimesPlaceDegData.globalReal,
    ← tsum_add]
  simp only [mul_add]

theorem globalKernel (mul : PrimesMatrixCond_11) {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.rankLeMinpoly (s * t) S + A.B.rankLeMinpoly t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.rankLeMinpoly s (S.map (matZ A.F t)) + A.B.rankLeMinpoly t S := by
  have hK : A.B.toGsGeo.StepGen (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    SMS.GeneratedBy.inf hS (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot μ))
  rw [addEqPrimes hS hK, addEqPrimes (SMS.GeneratedBy.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end MatrixSubCond_7

theorem divisorsBoundMatrixEq (mul : PrimesMatrixCond_11) : MatrixSubCond_7 := by
  intro A ι κ μ _ _ _ s t S hS
  have := MatrixSubCond_7.globalKernel mul hS s t
  simp only [addLeCard, MatrixSubCond_7.sms8, MatrixSubCond_7.submodSystemEqMatrix_2, MatrixSubCond_7.matrixEq_514]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem unfoldTsumCongrMap : PrimesMatrixCond_7 → MatrixSubCond_6 := by
  intro congr A ι κ _ _ t t' S h
  have hUnfoldE : A.B.rankLeMinpoly t S = A.B.rankLeMinpoly t' S := by
    unfold NumFieldPrimesPlaceDegData.rankLeMinpoly
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold addLeCard
  rw [MatCalculus.kercongr h, MatCalculus.coeCongrEq h, hUnfoldE]

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end
end

/- P.M43863 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix

namespace MatrixSubCond_4

theorem injectiveMulVec_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem mulEqOne_67 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • matZ F s) * matZ F g = 1 := by
  have hmul : matZ F s * matZ F g = (c : F) • 1 := by
    calc matZ F s * matZ F g = matZ F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end MatrixSubCond_4

/-- 用线性估计证明条件 MatrixSubCond_4。 -/
theorem evalDistinctMulLeMulOfNonnegLeft (zero : DegSubCond) : MatrixSubCond_4 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have himgAux := A.dg.evalNe g S hS (MatrixSubCond_4.injectiveMulVec_2 hc hs)
  have diffExp := mul_le_mul_of_nonneg_left (MatCalculus.logBd122 hq) (FMS.valNonneg5 S)
  rw [addLeCard, SMS.Sub.comapSmEqBot (MatrixSubCond_4.mulEqOne_67 hc hs), inf_bot_eq, (zero A).1]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubMatrixCond_2

theorem arithmeticActionEqInl_2 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arAct W (matZ R (projLeftMat ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arEqSum, matZ, projLeftMat]

theorem arithmeticActionMatrix_4 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : arAct W (matZ R (inclRightMat ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [arEqSum, matZ, inclRightMat]

theorem submodSystemEq_41 (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ SMS.Sub.comap (matZ A.F (projLeftMat ι κ)) (⊥ : A.M.Sub ι) =
      SMS.Sub.directSum (⊥ : A.M.Sub ι) (X.comap (matZ A.F (inclRightMat ι κ))) := by
  refine SMS.Sub.ext fun x => ?_
  simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.sysActIff, SMS.Sub.dirIffInl, SMS.Sub.subEqBot3,
    Submodule.mem_bot, arithmeticActionEqInl_2, arithmeticActionMatrix_4]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rw [elim h] at hx <;> assumption, h⟩

end SubMatrixCond_2

open SubMatrixCond_2 in
/-- 在给定条件下推出 SubMatrixCond_2。 -/
theorem cutDirectSumSubmods : ∀ (_ : DegSubCond), SubMatrixCond_2 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hkerAux := A.dg.dirSubmodules (⊥ : A.M.Sub ι) (X.comap (matZ A.F (inclRightMat ι κ))) (SMS.GeneratedBy.bot ι)
      (SMS.GeneratedBy.comap _ hX)
  rw [(zero A).1] at hkerAux
  rw [addLeCard, submodSystemEq_41, hkerAux]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

variable {A : SmMask} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem arHom (x : ι → A.M.W) :
    arAct A.M.W (matZ A.F (inclRightMat κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [arEqSum, inclRightMat]

private theorem matrixEqSub_2 (K : A.M.Sub ι) : K.map (matZ A.F (inclRightMat κ ι)) =
    (⊥ : A.M.Sub κ).directSum K :=
  SMS.Sub.aEqB fun y => by
    simp only [SMS.Sub.specIffTop, SMS.Sub.dirIffInl, SMS.Sub.subIff3, arHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem matrixEq_475 (q : ℤ) (t : Matrix κ ι ℤ) : matZ A.F (q • t) =
    (q : A.F) • matZ A.F t := by
  ext
  simp

private theorem matrixEqOne_76 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inclRightMat κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, Matrix.one_apply]

private theorem submodSystemEqBot_7 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ SMS.Sub.comap (matZ A.F (q • inclRightMat κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => SMS.Sub.subIff3.2 ?_
  have h := SMS.Sub.subIff3.1 (SMS.Sub.sysActIff.1 hx.2)
  rw [matrixEq_475, actE, arHom] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem matrixEqLog_5 (smul : PrimesMatrixCond_5) (split : PrimesMatrixCond_8) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.rankLeMinpoly (q • inclRightMat κ ι) K = FMS.rank K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FMS.rank (K.map (matZ A.F (inclRightMat κ ι))) = FMS.rank K := by
    rw [matrixEqSub_2, FMS.rank_directSum, FMS.rank_bot, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.localReal ℓ (q • inclRightMat κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * FMS.rank K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrixEqOne_76, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _)), mul_assoc]
  rw [NumFieldPrimesPlaceDegData.rankLeMinpoly, funext term, ((hasInt q).mul_right (FMS.rank K)).tsum_eq,
      mul_comm]

theorem submodSystemSub_15 (smul : PrimesMatrixCond_5) (split : PrimesMatrixCond_8) (zero : DegSubCond) : SubMatrixCond := by
  intro A ι κ _ _ K q hK hq
  rw [addLeCard, submodSystemEqBot_7 hq, matrixEq_475,
      SMS.Sub.smulSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    matrixEqLog_5 smul split hq, matrixEqSub_2, A.dg.dirSubmodules _ _ (SMS.GeneratedBy.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

end

end
end

/- P.M91769 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix

namespace MatrixSubCond

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem fromRowsEqT (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    projLeftMat κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [Matrix.mul_apply, projLeftMat]

theorem fromColsEq_5 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem fromRowsLeQ [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [Matrix.one_apply]
    split_ifs <;> simp

/-- 逐点验证矩阵的比较关系。 -/
theorem submodSystemBound_8 (A : SmMask) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ) ≤
      SMS.Sub.comap (matZ A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - matZ A.F (c • inclRightMat κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : arAct A.M.W (matZ A.F t) x = 0 := (Submodule.mem_bot A.F).1 (SMS.Sub.sysActIff.1 hx.2)
  refine SMS.Sub.sysActIff.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [arAct8, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [arEqSum, Pi.zero_apply, matZ, Matrix.map_apply] at this
    simpa [arEqSum, matZ, inclRightMat] using this
  · simp only [arEqSum, matZ, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inclRightMat, Matrix.one_apply]

end MatrixSubCond

open MatrixSubCond in
/-- 用线性估计证明条件 MatrixSubCond。 -/
theorem hqNatCastNeZero (mul : VolumePositivity.MatrixSubCond_7) (evalNe : VolumePositivity.MatrixSubCond_4) (proj : VolumePositivity.SubMatrixCond_2)
    (smul : VolumePositivity.SubMatrixCond) (congr : VolumePositivity.MatrixSubCond_6) : MatrixSubCond := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change VolumePositivity.addLeCard A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have hkerAux : A.B.toGsGeo.StepGen (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) :=
    SMS.GeneratedBy.inf hS (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot κ))
  have hmul := mul A (projLeftMat κ ι) g S hS
  rw [fromRowsEqT, congr A g ((q : ℤ) • inclRightMat κ ι) _ (submodSystemBound_8 A t _ S),
      smul A _ _ hkerAux hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have himgAux := evalNe A g (fromCols 0 1) (q : ℤ) q S hS hq' (fromColsEq_5 t _)
      (fromRowsLeQ ht)
  have hCutEqMin := proj A (S.map (matZ A.F g)) (SMS.GeneratedBy.map _ hS)
  have hrows := MatCalculus.cardBd11 (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := MatCalculus.logBd147 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := MatCalculus.logBd132 (Fintype.card (κ ⊕ ι))
  rw [FMS.rankMapKer (matZ A.F t) S, add_mul] at himgAux
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open Arithmetic.AllDegreesForm

namespace LogDegCond_2

theorem logNonneg_19 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end LogDegCond_2

theorem gamSumEmpty (gam : SubBigOperatorsTheory.PrimesLogCond_2) : LogDegCond_2 := by
  intro A k E e he hR
  have h := gam A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := LogDegCond_2.logNonneg_19 E.H E.sumR hR
  have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end
end

/- P.M80518 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesMatrixCond_3

variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subE2 : A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι :=
  EvalNeZero.xEqY6 (A.B.isPurerank ℓ ⊤).1 EvalNeZero.card5 (A.B.isPurerank ℓ ⊤).1.2.1 (by
    rw [(A.B.isPurerank ℓ ⊤).2, EvalNeZero.card25, FMS.rankmass, A.eNNRealLeMetric, mul_one])

theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm

theorem sms4 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.grpOver ℓ (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) =
        A.B.grpOver ℓ S ⊓ SMS.Sub.comap t ⊥ := by
  rw [A.B.grpOverE, subEqBot]

omit [Fintype ι] [Fintype κ] in
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext k i
  simp [mvPolyFractionRing, matZ]

theorem grpOverBound_5 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (matZ A.F t)) :=
  calc (A.B.grpOver ℓ S).map t = A.B.op ℓ (matZ (𝓞 A.F) t) (A.B.grpOver ℓ S) := (A.B.matrixAux_101 ℓ t _).symm
    _ ≤ A.B.grpOver ℓ (S.map (mvPolyFractionRing (matZ (𝓞 A.F) t))) := A.B.matrixSub_2 ℓ _ S
    _ = A.B.grpOver ℓ (S.map (matZ A.F t)) := by rw [matrixEq_108]

end PrimesMatrixCond_3

theorem subEq_23 : PrimesMatrixCond_3 := fun A ℓ _ _ _ _ t S =>
  ⟨PrimesMatrixCond_3.subE2 A ℓ, PrimesMatrixCond_3.subEqBot A ℓ, PrimesMatrixCond_3.sms4 A ℓ t S,
      PrimesMatrixCond_3.grpOverBound_5 A ℓ t S⟩

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

/- P.M46014 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace NeTopOfTsumNeTopCardIocTheory
variable {A : SmMask} {k : ℕ}

theorem topDistinct_3 (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.localReal ℓ (PadicPure.ev 0 e) (E.sections e) ≠ ⊤ := by
  have sum := A.dg.summable (PadicPure.ev 0 e) (E.sections e) (E.submSys2 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

/-- 以 PadicValIntENNRealTheory.rangeToReal A E ℓ 为上界。 -/
theorem stepBoundAux_39 (frobFiber : PadicValIntENNRealTheory.PrimesRelCond) (E : A.B.SuppDeg k) {s u : A.psIdl} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.saMvP (0, 1)) (h1 : E.saMvP ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.relReal2 ℓ (u ^ G) ((E.rHBd (0, 1)).step a)
        ((E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      PadicValIntENNRealTheory.rangeToReal A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.relReal2 ℓ (u ^ G) ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := E.stepVarEq h0 ▸ E.oneInfty h0.1
  have hI1 : BinFm.IntStep (E.rHBd ((s : A.F), 1)) E.sumR := E.stepVarEq h1 ▸ E.oneInfty h1.1
  have hEBd2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.rHBd ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, NumFieldPrimesPlaceDegData.relReal2, e0, e1]
      rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, NumFieldPrimesPlaceDegData.relReal2, e0]
      rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le (((A.B.grpOver ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have hinAux : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ (A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))).toReal := by
    intro j _
    have hstepA := frobFiber A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, NumFieldPrimesPlaceDegData.relReal2]
    push_cast
    exact ENNReal.toReal_mono (topDistinct_3 E ℓ (j + 1)) hstepA
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), (A.B.localReal ℓ (PadicPure.ev 0 (j + 1))
        (E.sections (j + 1))).toReal :=
        Finset.sum_le_sum hinAux
    _ = PadicValIntENNRealTheory.rangeToReal A E ℓ := rfl

theorem logBd9 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        logAux_6 2000 k R H := by
  have diffExp : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold logAux_6
  push_cast at diffExp hsq ⊢
  nlinarith [mul_nonneg hsq diffExp]

end NeTopOfTsumNeTopCardIocTheory

open NeTopOfTsumNeTopCardIocTheory in
/-- 逐步推得条件 PrimesStepCond。 -/
theorem toRealZero (hclosedAux : PadicValIntENNRealTheory.PrimesLogCond_4) (frobFiber : PadicValIntENNRealTheory.PrimesRelCond) : PrimesStepCond := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.saMvP (0, 1) := by
    have h := SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.saMvP ((s : A.F), 1) := SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C hsN
  have hSummableEqBy : C.rHBd 0 = C.E.rHBd (0, 1) := by simp [SmMask.MvPBall.rHBd]
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  set inrEqSubmod : ℝ := ∑ v, A.D (z v) - A.D (C.rHBd 0) + logAux_6 2000 k R H with hBelowMemRange
  set f : ℤ → ℝ := fun a => A.B.indepCondNorm q (u ^ G) ((C.rHBd 0).step a)
      ((C.rHBd s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrEqSubmod := by
    classical
    set S := (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hclosedAux A C.E h0 S
    rw [hCardLeR, C.diteEqLeftConstEq] at hT
    simp only [C.lab] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.relReal2 ℓ (u ^ G) ((C.E.rHBd (0, 1)).step a)
            ((C.E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, NumFieldPrimesPlaceDegData.indepCondNorm, Finset.mul_sum, SmMask.MvPBall.rHBd, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * PadicValIntENNRealTheory.rangeToReal A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (stepBoundAux_39 frobFiber C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, PadicValIntENNRealTheory.rangeToReal A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrEqSubmod := by
          rw [hBelowMemRange, hSummableEqBy]
          linarith [logBd9 k R H]
  have hNeA : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeA (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrEqSubmod) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end Arithmetic.AllDegreesForm.ColumnAxioms

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace CardUnitLogOneTheory

theorem natAbsLeOne (e : ℕ) (k : Unit) (i : Fin e) : (PadicPure.ev 0 e k i).natAbs ≤ 1 := by
  rw [PadicPure.dep2]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end CardUnitLogOneTheory

/-- 在给定条件下推出 SubDegCond_4。 -/
theorem arithmeticAllDegreesForm_41 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.MatrixSubCond), SubDegCond_4 := by
  intro comonAux A e S hS
  have h := comonAux A (PadicPure.ev 0 e) S 1 hS one_ne_zero (CardUnitLogOneTheory.natAbsLeOne e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace NotIsCoprimeZeroZeroCeilIntCastTheory

theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2

theorem oneLeMax2 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem matrixLeMax (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (monomialRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [monomialRow, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem addEqStepAux (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
    (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.sections (j + 1)).map (matZ A.F (monomialRow p (j + 1))) =
      (E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe hp, hidx]
  exact congrArg (fun t => (E.sections (j + 1)).map t) (mat69 (Int.castRingHom A.F) p (j + 1))

end NotIsCoprimeZeroZeroCeilIntCastTheory

open NotIsCoprimeZeroZeroCeilIntCastTheory in
/-- 在给定条件下推出 IsCoprimeSupportMonomCond。 -/
theorem arithmeticAllDegreesForm_35 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.MatrixSubCond), IsCoprimeSupportMonomCond := by
  intro comonAux A k E p j hcop hp hj
  have pos := oneLeMax2 hcop
  have K := comonAux A (monomialRow p (j + 1)) (E.sections (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (finAux_5 A E (j + 1)) (pow_ne_zero j (by omega)) (matrixLeMax p j)
  rw [addEqStepAux A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : lamBinEnt (j + 1 + 1) ≤ lamBinEnt (4 * E.sumR + 1) := monotone4 (by omega)
  have h₀ := valNonneg22 (4 * E.sumR + 1)
  have hK : addLeCard A (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) * (j * ht p) + 2 * lamBinEnt
          (j + 1 + 1) := by
    unfold addLeCard
    rw [ht, addEqStepAux A E hp j]
    exact K
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace TopAddHasSumLeTheory
open Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

theorem natAbsLePow_2 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem natAbsLePow_7 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (BinFm.matA290 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinFm.matA290
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbsLePow_2 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem natAbsLePow_6 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (BinFm.mat296 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinFm.mat296
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbsLePow_2 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : SmMask) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mul45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ A.F (s * t) =
    matZ A.F s * matZ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem matrixEq_165 [DecidableEq ι] (q : ℤ) : matZ A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sEq_26 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (matZ A.F l)).map (matZ A.F t) = S := by
  rw [SMS.Sub.hIdL, ← mul45, h, matrixEq_165,
    SMS.Sub.smulSmulEq (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.matEqS]

theorem smsEqBot [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (matZ A.F l) ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, ← mul45, h, matrixEq_165,
    SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4, inf_bot_eq,
        SMS.Sub.subEqBot2]

theorem submodSystemBound_13 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (matZ A.F l) ≤ SMS.Sub.comap (matZ A.F t - matZ A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [SMS.Sub.comapSmIff3, SMS.Sub.comapEqV, ← PrimesMatrixCond_7.subEq_48, ← mul45,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show matZ A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    SMS.Sub.comapEqTop]
  exact le_top

theorem padicValIntLeToReal [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l))) :
    padicValInt ℓ q * FMS.rank S ≤ (A.B.localReal ℓ t (S.map (matZ A.F l))).toReal := by
  have hNeA : A.B.localReal ℓ t (S.map (matZ A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hslAux : (S.map (matZ A.F l)).map (matZ A.F s) = S := by
    simpa using sEq_26 A one_ne_zero (by rw [hs, one_smul]) S
  have e := grpOver_4 subEq_23 A ℓ t (q • s) (S.map (matZ A.F l)) (submodSystemBound_13 A h hs S)
  rw [e, matrixGrpOver subEq_23 A ℓ q s _ hq, hslAux] at hNeA ⊢
  rw [ENNReal.toReal_add (fun h' => hNeA (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem logBound_265 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l))) :
    FMS.rank S * Real.log |(q : ℝ)| ≤ A.B.rankLeMinpoly t (S.map (matZ A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.localReal ℓ t (S.map (matZ A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasInt q).mul_left (FMS.rank S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padicValIntLeToReal A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem mulBoundAux_180 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

/-- 给出 A.dg.deg (S.map (matZ A.F l)) 的上界。 -/
theorem degBoundAux_7 (comonAux : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.MatrixSubCond) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toGsGeo.StepGen S) :
    A.dg.deg (S.map (matZ A.F l)) ≤ A.dg.deg S - FMS.rank S * Real.log (c.natAbs : ℝ) + 2 * lamBinEnt
        (2 * e + 1) := by
  have hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l)) := SMS.GeneratedBy.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := comonAux A t (S.map (matZ A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [smsEqBot A hq h, sEq_26 A hq h, (degEqEquivFin A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := logBound_265 A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := mulBoundAux_180 e (L := FMS.rank S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [SMS.Sub.sId2 S ⊥, FMS.rank_bot]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end TopAddHasSumLeTheory

open TopAddHasSumLeTheory in
/-- 在给定条件下推出 SubIsCoprimeCond。 -/
theorem arithmeticAllDegreesForm_42 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.MatrixSubCond), SubIsCoprimeCond := by
  intro comonAux A p e S hcop hS
  obtain ⟨s, hs⟩ := BinFm.matEqOne15 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundAux_7 A comonAux hc hs (BinFm.matEqPow6 _ _ e)
      (natAbsLePow_7 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundAux_7 A comonAux hc hs (BinFm.matEqPow3 _ _ e)
      (natAbsLePow_6 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

end

end
end

/- P.M88198 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace MatrixCondCond_9
open SMS SMS.Sub Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity

variable (A : SmMask) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem opSupSupEqRightLe (t : Matrix κ ι A.psIdl) {X Y : (A.natNeEval2 ℓ).T.toSMS.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem mulEq_230 (s : Matrix μ κ A.psIdl) (t : Matrix κ ι A.psIdl) : mvPolyFractionRing (s * t) =
    mvPolyFractionRing s * mvPolyFractionRing t :=
  Matrix.map_mul (f := algebraMap A.psIdl A.F)

omit [Fintype ι] in
theorem matrixEqOne_80 [DecidableEq ι] : mvPolyFractionRing (1 : Matrix ι ι A.psIdl) = 1 := by
  ext i j
  simp only [mvPolyFractionRing, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem matrixEq_269 [DecidableEq ι] (c : A.psIdl) :
    mvPolyFractionRing (c • (1 : Matrix ι ι A.psIdl)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [mvPolyFractionRing, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext i j
  simp [mvPolyFractionRing, matZ]

theorem matrixEqX [DecidableEq ι] (X : (A.natNeEval2 ℓ).T.toSMS.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.psIdl) X = X := by
  have e := A.B.matrixAux_101 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show matZ (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    SMS.Sub.matEqS] at e

theorem leAntisymmMulEqOneCommEq [DecidableEq ι] {t t' : Matrix ι ι A.psIdl} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.grpOver ℓ (S.map (mvPolyFractionRing t)) = A.B.op ℓ t (A.B.grpOver ℓ S) := by
  refine le_antisymm ?_ (A.B.matrixSub_2 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.grpOver ℓ (S.map (mvPolyFractionRing t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.grpOver ℓ (S.map (mvPolyFractionRing t)))) := by
        rw [← A.B.op_mul, h', matrixEqX]
    _ ≤ A.B.op ℓ t (A.B.grpOver ℓ ((S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t'))) :=
        opSupSupEqRightLe A ℓ t (A.B.matrixSub_2 ℓ t' _)
    _ = A.B.op ℓ t (A.B.grpOver ℓ S) := by
        rw [SMS.Sub.hIdL, ← mulEq_230, h, matrixEqOne_80, SMS.Sub.matEqS]

theorem matrixMapApplyEq_2 (e : ℕ) : BinFm.linMat (1 : A.psIdl) 0 e =
    matZ (𝓞 A.F) (BinFm.linMat (1 : ℤ) 0 e) := by
  ext i j
  simp only [BinFm.linMat, matZ, Matrix.map_apply]
  split_ifs <;> simp

theorem mulEqOne_63 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * BinFm.linMat (1 : ℤ) 0 e = 1 :=
  BinFm.matEqOne15 isCoprime_one_left e

theorem arithmeticAllDegreesFormEq (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.grpOver ℓ (Y.map (mvPolyFractionRing (BinFm.linMat (1 : A.psIdl) 0 e))) =
        (A.B.grpOver ℓ Y).map (BinFm.linMat (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [matrixMapApplyEq_2, matrixEq_108]
  exact Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory.PrimesPadicValIntCond.grpOverEq_8 A ℓ hr Y

theorem evalEqEval (hM : IsCoprimeMatrixCond) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.psIdl) (w w' : Matrix (Fin e) (Fin e) A.psIdl),
      u' * u = 1 ∧ w' * w = 1 ∧ BinFm.linMat Q (-s) e = u' * (BinFm.linMat (1 : A.psIdl) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.psIdl s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem mulEqSubmodSystemEq (hM : IsCoprimeMatrixCond) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.grpOver ℓ (S.map (mvPolyFractionRing (BinFm.linMat Q (-s) e))) =
        A.B.op ℓ (BinFm.linMat Q (-s) e) (A.B.grpOver ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evalEqEval A hM hc e
  rw [hl, mulEq_230, mulEq_230, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL,
    leAntisymmMulEqOneCommEq A ℓ (mul_eq_one_comm.1 hu), arithmeticAllDegreesFormEq, leAntisymmMulEqOneCommEq A ℓ hw,
    ← A.B.matrixAux_101, ← matrixMapApplyEq_2, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem mulEqSubmodSystemEq_2 (hM : IsCoprimeMatrixCond) (hL : RelMatrixSubMixedEmbeddingData A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.IsStable q n) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.grpPrimes q (S.map (mvPolyFractionRing (BinFm.linMat Q (-s) e))) n = A.B.grpPrimes q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evalEqEval A hM hc e
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [hl, mulEq_230, mulEq_230, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL,
    hL.hMulEq_2 q u' u _ n (mul_eq_one_comm.1 hu) hn, NumFieldPrimesPlaceDegData.grpPrimes, arithmeticAllDegreesFormEq,
    CSys.limEqInfCommEq hr (A.B.isPurerank q _).1 n.pt.2, ← NumFieldPrimesPlaceDegData.grpPrimes,
        hL.hMulEq_2 q w w' S n hw hn]

omit [Fintype ι] in
theorem matrixEq_165 [DecidableEq ι] (c : ℤ) :
    matZ (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.psIdl) • (1 : Matrix ι ι A.psIdl) := by
  ext i j
  simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sEq_26 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.psIdl}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.psIdl) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (mvPolyFractionRing l)).map (mvPolyFractionRing r) = S := by
  have hu : IsUnit ((((Q : A.psIdl) ^ e : A.psIdl) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [SMS.Sub.hIdL, ← mulEq_230, hr, matrixEq_269, SMS.Sub.smulSmulEq hu,
      SMS.Sub.matEqS]

theorem smsEqBot {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.psIdl}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.psIdl) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (mvPolyFractionRing l) ⊓ SMS.Sub.comap (mvPolyFractionRing r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.psIdl) ^ e : A.psIdl) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, ← mulEq_230, hr, matrixEq_269,
    SMS.Sub.comapSm6 hu, SMS.Sub.comapIffVal4, inf_bot_eq, SMS.Sub.subEqBot2]

theorem eNNRealEq_14 (hM : IsCoprimeMatrixCond) {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.psIdl)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl} (hr : r * BinFm.linMat (Q : A.psIdl) (-s) e = (Q : A.psIdl) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * FMS.rank S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := PrimesMatrixCond_5.relEqReal14 A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (subEq_23 A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [SMS.Sub.matEqS, show matZ A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, SMS.Sub.matEqS] at hk
  rw [NumFieldPrimesPlaceDegData.relGrpOver_4, sEq_26 A hQ hr, mulEqSubmodSystemEq A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.psIdl) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.psIdl) by
      push_cast; rfl, ← matrixEq_165, A.B.matrixAux_101,
    A.B.normLeN ℓ _ (A.B.isPurerank ℓ S).1.1 _ hq]
  exact hk

def primesAux_6 (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem primesEqLog_2 {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primesAux_6 Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (hasInt ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

/-- 给出 varLocalHeight x 的上界。 -/
theorem logBound_127 {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.psIdl}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.psIdl) ^ (e - 1 - a)) : varLocalHeight x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hQ1Aux) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.psIdl) ^ (e - 1 - a) : A.psIdl) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc varLocalHeight x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem cardBound_204 (S : A.M.Sub ι) : FMS.rank S ≤ Fintype.card ι := by
  have h := FMS.strictrank.monotone (le_top : S ≤ ⊤)
  rwa [FMS.rankmass, A.eNNRealLeMetric, mul_one] at h

end MatrixCondCond_9

open MatrixCondCond_9 in
/-- 由双向不等式得到条件 MatrixCondCond_9。 -/
theorem logMulNonneg : MatrixCondCond_9 := by
  intro hM hD A q n s Q e S himageA hn hQ hc hs hS
  obtain ⟨r, hr, hNormLeX⟩ := hD A.psIdl s (Q : A.psIdl) e
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1Aux)
  obtain ⟨-, K⟩ := himageA.2 r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e))) _ (primesAux_6 Q)
    (SMS.GeneratedBy.map _ hS) hc0 fun k i => logBound_127 A hQ hs (hNormLeX k i)
  have hsum : ∑ ℓ ∈ primesAux_6 Q, Real.log ℓ *
      (A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)))).toReal =
          e * Real.log Q * FMS.rank S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FMS.rank S := fun ℓ => by
      rw [eNNRealEq_14 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, primesEqLog_2 hQ]
  rw [smsEqBot A hQ hr, sEq_26 A hQ hr,
      (Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity.degEqEquivFin A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold degLog logFinrank_10
  rw [mulEqSubmodSystemEq_2 A hM himageA.1 hn hc]
  have hlg := cardBound_204 A S
  rw [Fintype.card_fin] at hlg
  have hValueNonneg_53 := FMS.valNonneg5 S
  have hσ : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have diffExp := Real.log_nonneg hQ1Aux
  have hmid : FMS.rank S * Real.log Q ≤ e * Real.log Q * FMS.rank S - FMS.rank S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : FMS.rank S = 0 := le_antisymm (by simpa using hlg) hValueNonneg_53
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : FMS.rank S * logFinrank_6 A.F ≤ e * logFinrank_6 A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem matrixEq_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem matrixEq_387 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem supportMonomEqMatrix {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    BinFm.monomialRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • BinFm.coordA R e i := by
  ext x c
  simp [BinFm.monomialRow, BinFm.coordA, Matrix.sum_apply, Fin.val_inj]

private theorem supportMonomBound_2 {K : Type} [Field K] {M : FMS.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (BinFm.piSp V).map (BinFm.coordA K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinFm.iffEquiv V x).1 hx i
  convert hx' using 1
  funext k
  simp [arEqSum, BinFm.coordA, Fin.val_inj]

variable (A : SmMask) (ℓ : Nat.Primes)

private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    {S S' : (A.natNeEval2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.psIdl) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.grpOver ℓ S) ≤ (A.natNeEval2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natNeEval2 ℓ).realizeTop, ← A.B.realize_eq_pl]
  exact (A.B.grpOver ℓ).mono le_top

private theorem matrixLeV (c : A.psIdl) (V : A.M.Sub Unit) :
    V.map (mvPolyFractionRing (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arAct A.M.W (mvPolyFractionRing (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [arEqSum]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem matrixLeGrpOver (c : A.psIdl) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V) ≤ A.B.grpOver ℓ V :=
  (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono (matrixLeV A _ _))

private theorem matrixEqGrpOver_2 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.grpOver ℓ V) = A.B.grpOver ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.psIdl)) =
      matZ A.psIdl ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hvAux : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact multiplicity_eq_zero_of_not_dvd hm
  rw [hc, A.B.matrixAux_101, A.B.normLeN ℓ _ (A.B.isPurerank ℓ V).1.1 _ hm0, hvAux, Nat.cast_zero,
    CSys.sId (A.B.isPurerank ℓ V).1.1]

private theorem matrixEq_822 (c d : A.psIdl) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.psIdl) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.grpOver ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.grpOver ℓ V)) := by
            rw [matrixEqGrpOver_2 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.psIdl))
        (A.B.grpOver ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.grpOver ℓ V) := by
      rw [← matrixEq_387, mul_comm, h]

/-- 用归纳法证明条件 PrimesStepCond_2。 -/
theorem subStep : PrimesStepCond_2 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.psIdl := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hZImpl
  set g : Matrix (Fin 2) (Fin 2) A.psIdl := !![1, (N v : A.psIdl); 0, 1] with hg
  set srMvP2 : Fin e → Matrix Unit (Fin e) A.psIdl := fun i => BinFm.coordA A.psIdl e i * BinFm.symMat g e with hCf
  have hG : C.E.sections e ≤ (BinFm.piSp fun j : Fin e => Z j).map
      (BinFm.symMat (matZ A.F (PrimesMass.exMvIdeal (N v))) e) := by
    have h0 : C.E.sections e ≤ (BinFm.piSp fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (BinFm.symMat (C.E.g v) e) :=
      iInf_le (fun w => (BinFm.piSp fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (BinFm.symMat (C.E.g w) e)) v
    rwa [C.E.cast v, C.exIsFac v, C.lab v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (srMvP2 i) (A.B.grpOver ℓ (C.E.sections e)) ≤ A.B.grpOver ℓ (Z i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono ((SMS.Sub.monoE _ hG).trans ?_))
    have hgn : matZ A.F (PrimesMass.exMvIdeal (N v)) * g.map (algebraMap A.psIdl A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matZ, PrimesMass.exMvIdeal, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (BinFm.coordA A.psIdl e i).map (algebraMap A.psIdl A.F) = BinFm.coordA A.F e i := by
      ext x c
      simp [BinFm.coordA, apply_ite (algebraMap A.psIdl A.F)]
    have ht : mvPolyFractionRing (srMvP2 i) * BinFm.symMat (matZ A.F (PrimesMass.exMvIdeal (N v))) e =
        BinFm.coordA A.F e i := by
      rw [mvPolyFractionRing, Matrix.map_mul, hc, BinFm.mat35, Matrix.mul_assoc, ← BinFm.matE16, hgn,
          BinFm.matEqOne3,
        Matrix.mul_one]
    rw [SMS.Sub.hIdL, ht]
    exact supportMonomBound_2 _ i
  have htRank : BinFm.monomialRow (s, (Q : A.psIdl)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.psIdl) ^ (e - 1 - i)) * srMvP2 i := by
    have h1 : BinFm.symMat !![1, -(N v : A.psIdl); 0, 1] e * BinFm.symMat g e = 1 := by
      rw [← BinFm.matE16]
      have : g * !![1, -(N v : A.psIdl); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinFm.matEqOne3]
    calc BinFm.monomialRow (s, (Q : A.psIdl)) e
        = BinFm.monomialRow (s, (Q : A.psIdl)) e * BinFm.symMat !![1, -(N v : A.psIdl); 0, 1] e * BinFm.symMat g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = BinFm.monomialRow (u, (Q : A.psIdl)) e * BinFm.symMat g e := by
          rw [BinFm.mat38]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [supportMonomEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixEq_324]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have hcmImpl : ∀ i : ℕ, ((m ^ i : ℕ) : A.psIdl) * (u ^ i * (Q : A.psIdl) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.psIdl) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [htRank]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.grpOver ℓ (C.E.sections e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.psIdl))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
  rw [A.B.op_mul]
  refine (opSupSupEqRightLe A ℓ _ (coef i)).trans ?_
  rw [matrixEq_822 A ℓ _ _ (hm' i) (hcmImpl i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [matrixEq_387, A.B.op_mul]
    refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (matrixLeGrpOver A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.grpOver ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.psIdl) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, matrixEq_387, A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M05300 -/
section
section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm SMS.Sub

namespace DegLamCond
variable (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem deg8 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arAct A.M.W (reindexMat A.F e) x = fun k => x (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i hi => by
      simp only [reindexMat, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (aEqB fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem degEqZero3 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toGsGeo.StepGen S := eq S ▸ SMS.GeneratedBy.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (SMS.GeneratedBy.dirSubmodules hS hS)
  rw [eq (SMS.Sub.map _ _), ← eq S, A.dg.dirSubmodules S S hS hS] at h
  linarith

/-- 求出 A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) 的等价表达式。 -/
theorem subEqDeg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toGsGeo.StepGen (S j)) →
    A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toGsGeo.StepGen (S j)) → A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg8 A ((Equiv.refl ι).prodCongr e) (SMS.GeneratedBy.prodSubms fun j => hS (e j)) fun x => ?_
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degEqZero3 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toGsGeo.StepGen (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.dirSubmodules _ _ (hS none) (SMS.GeneratedBy.prodSubms hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg8 A e (SMS.GeneratedBy.dirSubmodules (hS none) (SMS.GeneratedBy.prodSubms hS')) fun x => ?_
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl

theorem deg3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toGsGeo.StepGen (U j)) :
    A.dg.deg (BinFm.piSp U) = ∑ j, A.dg.deg (U j) := by
  rw [← subEqDeg A ι U h]
  refine deg8 A (Equiv.uniqueProd ι Unit) (SMS.GeneratedBy.prodSubms h) fun x => ?_
  rw [smsIff, BinFm.iffEquiv]
  rfl

theorem iocEq_5 (y : A.M.F) {R : ℕ} (hy : IntStep y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.idlEqP (y.step ((R : ℝ) - j)) := by
  rw [SmMask.D, hy.stepEqIoc A.idlEqP A.degEqZero A.degEqZero2,
    RedEmptyLeft.iocEqRange R fun a => A.idlEqP (y.step a)]

end DegLamCond

open DegLamCond in
/-- 改写后证明条件 DegLamCond。 -/
theorem lamDegEq : DegLamCond := by
  intro A k E
  rw [RedEmptyLeft.lam, deg3 A (U :=
      fun i : RedEmptyLeft.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [iocEq_5 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace LogFinrankLogCond

theorem oneBound_219 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ maxAbs t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold maxAbs at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem exMvPEval {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z)
    {s : A.psIdl}
    (hs : ∀ v, s ≠ N v) : C.E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.degNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem rangeLeDeg_2 (step : SubBigOperatorsTheory.DegLogCond) (zero : SubBigOperatorsTheory.SubDegCond_2) {A : SmMask} {k : ℕ}
    (E : A.B.SuppDeg k)
    (s : A.psIdl) (hp : E.saMvP ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.idlEqP ((E.sections (j + 1)).map (monomialRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (SubBigOperatorsTheory.subAux_80 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem logBd31 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end LogFinrankLogCond

open LogFinrankLogCond in
/-- 在给定条件下推出 LogFinrankLogCond。 -/
theorem fiberSumMap : SubBigOperatorsTheory.SupportMonomCond_3 → SubBigOperatorsTheory.RangeMatrixCond → SubBigOperatorsTheory.SubDegCond_2 →
    SubBigOperatorsTheory.DegLogCond →
    SubBigOperatorsTheory.SubDegCond_3 → SubBigOperatorsTheory.PrimesLogCond_2 → LogFinrankLogCond := by
  intro fiber sum zero step taylor gam A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := exMvPEval C hs
  have hR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  have hx : (C.E.sumR : ℝ) = k * R := by exact_mod_cast hR
  rw [SmMask.MvPBall.rHBd, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.valNonneg4 (C.lab v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.sumR with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, logAux_6, hk]
    simpa using hD
  · have rangeEqSub := rangeLeDeg_2 step zero C.E s hp (2 * C.E.sumR)
    have hw : A.B.toGsGeo.StepGen (C.E.sections (2 * C.E.sumR)) :=
      (C.E.submSys2 (fun v => (C.E.fin v).2) (2 * C.E.sumR) (2 * C.E.sumR)).2
    have aevalId6L := taylor A s (2 * C.E.sumR) (C.E.sections (2 * C.E.sumR)) hw
    have idealIdentity := gam A C.E (2 * C.E.sumR) ∅ h1 (by omega)
    simp only [C.lab, C.diteEqLeftConstEq, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at idealIdentity
    unfold SubBigOperatorsTheory.subAux_80 at rangeEqSub
    push_cast at rangeEqSub aevalId6L idealIdentity
    rw [hx] at rangeEqSub aevalId6L idealIdentity
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hNeA
      rw [not_nonempty_iff] at hNeA
      simp [BinFm.Data.sumR] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (oneBound_219 (C.E.one v)).trans (C.diteEqLeftConstEq ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have hl2Aux := Real.log_two_gt_d9
    have diffExp := logBd31 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold logAux_6
    nlinarith

end Arithmetic.AllDegreesForm.ColumnAxioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace DataResCond_3

theorem subDivisibility_11 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injectiveGtZMod_9 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine subDivisibility_11 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end DataResCond_3

open DataResCond_3 in
/-- 改写后证明条件 DataResCond_3。 -/
theorem pairwiseSubDivisibility : DataResCond_3 := by
  intro A k R H N z C π hP
  have hNeA : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    subDivisibility_11 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => matZ _ (C.E.exIsFac v), fun v => ?_, fun v w hvw e => hNeA hvw ?_,
    fun v => A.reduceFil π (C.E.z v), C.E.R, fun v => A.suppRes π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    injectiveGtZMod_9 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgClosZMod π.1) (π.1 : ℕ)]
    simp only [matZ, Matrix.map_apply, C.exIsFac, PrimesMass.exMvIdeal] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace DataResCond
variable {A : SmMask}

theorem redBd (π : A.PrA) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    (S : A.M.Sub κ) :
    A.B.red π (S.comap (mvPolyFractionRing t)) ≤ (A.B.red π S).comap (t.map π.rkBd) := by
  rw [← SMS.Sub.comapSmIff3]
  exact (A.B.pairMatrix π t _).trans ((A.B.red π).monotone (SMS.Sub.comapLeB _ _))

theorem redLeLam (π : A.PrA) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (RedEmptyLeft.lam z R) ≤ RedEmptyLeft.lam (fun v => A.reduceFil π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := redBd π (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : mvPolyFractionRing (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [mvPolyFractionRing, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) π.rkBd =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem resBd {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E') (e : ℕ) :
    A.B.red π (E.sections e) ≤ E'.sections e := by
  rw [RedEmptyLeft.lam7 E.toData E.cast E.one, RedEmptyLeft.lam7 E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := redBd π (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)) (RedEmptyLeft.lam E.z E.R)
  have e₁ : mvPolyFractionRing (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)) =
      matZ A.F (RedEmptyLeft.co E.exIsFac E.R e) := by
    ext i j
    simp [mvPolyFractionRing, matZ]
  have e₂ : (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)).map π.rkBd =
      matZ _ (RedEmptyLeft.co E.exIsFac E.R e) := by
    ext i j
    simp [matZ]
  rw [e₁, e₂] at h₁
  exact h₁.trans (SMS.Sub.monotoneSetoid _ (redLeLam π E.z E.R))

theorem relBd16 {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E') (s : A.psIdl)
    (e : ℕ) :
    RLat.rel ((E'.sections e).map (monomialRow (π.rkBd s, 1) e) : (A.rkBd π).M.Sub Unit)
      (A.polyE π ((E.sections e).map (monomialRow ((s : A.F), 1) e))) ≤
          FMS.rank (E'.sections e) - FMS.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, 1) e) (E.sections e)
  rw [BinFm.mat69, mvPolyFractionRing, BinFm.mat69, map_one, map_one] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, ← A.B.finrankBoundPolynomialIdentity π (E.sections e), ← FMS.relEqSub (resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)

theorem exMvPEval {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k} (h : E.ResH π E')
    {s : A.psIdl}
    (hs : E'.saMvP (π.rkBd s, 1)) : E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.exIsFac v 0 0 : A.psIdl) * s + (E.exIsFac v 0 1 : A.psIdl) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinFm.Data.degNeEval, E.cast v, matZ] using h₀
  simpa [BinFm.Data.degNeEval, h.1 v, matZ] using congrArg π.rkBd int

end DataResCond

open DataResCond in
/-- 用多项式估计证明条件 DataResCond。 -/
theorem distLeRange : DataResCond := by
  intro A k E π E' s h hs'
  have hp := exMvPEval E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinFm.Data.sumR, h.2.2, BinFm.Data.sumR]
  have hx : StepLog (E'.rHBd (π.rkBd s, 1)) 1 E.sumR :=
    suppMonomialIff.2 (hCardLeR ▸ E'.stepVarEq hs' ▸ E'.oneInfty hs'.1)
  have hy : StepLog (A.reduceFil π (E.rHBd ((s : A.F), 1))) 1 E.sumR :=
    suppMonomialIff.2 (SmMask.suppRes π (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean : (E'.rHBd (π.rkBd s, 1)).mom1 = (A.reduceFil π (E.rHBd ((s : A.F), 1))).mom1 := by
    rw [SmMask.resE2, ← E.stepVarEq hp, ← E'.stepVarEq hs', E.sum3 hp.1, E'.sum3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SmMask.resE2 π (E.z v)
  have l1 : ∫ a, RLat.rel ((E'.rHBd (π.rkBd s, 1)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedEmptyLeft.iocEqRange _
      fun a => RLat.rel ((E'.rHBd (π.rkBd s, 1)).step a) ((A.reduceFil π (E.rHBd ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SmMask.resEqRed, RedEmptyLeft.stepEqAdd E.toData hp, ← hCardLeR,
        RedEmptyLeft.stepEqAdd E' hs']
    exact relBd16 E h s _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace DataResCond_2

theorem pairEq_8 {A : SmMask} (π : A.PrA) (s : A.psIdl) : homCoords (onePointSubfield_2 (π.2 s)) =
    (Pair.rkBd π s, 1) := by
  simp [onePointSubfield_2, homCoords, Pair.rkBd, WittVector.constantCoeff_apply]

end DataResCond_2

open DataResCond_2 in
theorem injInjective_2 : DataResCond_2 := by
  intro A k R H N z C π E' s hred hinj hoff
  have inj : Function.Injective (fun v => oneCl (N v : ZMod π.1)) :=
    Ultralimits.PrimesMass.injGtMod.comp hinj
  unfold evalE7
  rw [ResGeo.singleLeZeroLeEq π.1 _ _ _ E' (fun v => oneCl (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), pairEq_8, E'.stepVarEq hoff]
  · simp [BinFm.Data.degNeEval, hred.1 v, C.exIsFac v, matZ, oneCl, homCoords]
  · rw [inj.extend_apply, hred.2.1 v, C.lab v]

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end
end

/- P.M42436 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace InjectiveSupportMonomCond

theorem detEqOne_9 (N : ℤ) : (PrimesMass.exMvIdeal N).det = 1 := by
  simp [PrimesMass.exMvIdeal, Matrix.det_fin_two_of]

theorem hBoundAux_2 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    maxAbs (PrimesMass.exMvIdeal N) ≤ H := by
  unfold maxAbs
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem pairwiseNeMul {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => matZ F (PrimesMass.exMvIdeal (N v)) 0 0 * matZ F
        (PrimesMass.exMvIdeal (N w)) 0 1 ≠
      matZ F (PrimesMass.exMvIdeal (N v)) 0 1 * matZ F (PrimesMass.exMvIdeal (N w)) 0 0 := by
  intro v w hvw h
  simp [PrimesMass.exMvIdeal, matZ] at h
  exact hvw (hN h).symm

end InjectiveSupportMonomCond

open InjectiveSupportMonomCond in
/-- 改写后证明条件 InjectiveSupportMonomCond。 -/
theorem detCastDet : InjectiveSupportMonomCond := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => matZ A.F (PrimesMass.exMvIdeal (N v))
                  det := fun v => by rw [← Int.cast_det, detEqOne_9, Int.cast_one]; exact one_ne_zero
                  pairwise_point_ne := pairwiseNeMul hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  exIsFac := fun v => PrimesMass.exMvIdeal (N v)
                  cast := fun _ => rfl
                  one := fun v => detEqOne_9 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => hBoundAux_2 (hle v) hH }
           exIsFac := fun _ => rfl
           lab := fun _ => rfl
           range := fun _ => rfl
           diteEqLeftConstEq := rfl
           inj := hN
           le := hle }⟩

end Arithmetic.AllDegreesForm.ColumnAxioms

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace RangeMatrixCond

theorem iocIffSub {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

/-- 求出 A.idlEqP ((E.rHBd p).step a) 的等价表达式。 -/
theorem stepEqRange_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : A.F × A.F} (hp : E.saMvP p) (a : ℝ) :
    A.idlEqP ((E.rHBd p).step a) = ∑ j ∈ Finset.range (2 * E.sumR),
      (Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j)).indicator
        (fun _ => A.idlEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))) a := by
  rw [E.stepEqComapNe hp]
  simp only [Set.indicator_apply, iocIffSub]
  have hidx : E.sectionAt a = ((E.sumR : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.sectionAt a = e at hidx ⊢
  by_cases h1 : (E.sumR : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), SMS.Sub.sId2 (E.sections 0) ⊥,
        SMS.Sub.subEqBot2,
      A.degEqZero]
  by_cases h2 : ⌈a⌉ ≤ -(E.sumR : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.top12 hp (by omega), A.degEqZero2]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]

end RangeMatrixCond

open RangeMatrixCond in
theorem integralFinsetSumIntegrable : RangeMatrixCond := by
  intro A k E p hp
  rw [SmMask.D, funext (stepEqRange_2 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

/-- 用线性估计证明条件 SubDegCond_2。 -/
theorem submodSystemSub_10 : SubDegCond_2 := by
  intro A S
  rw [SMS.Sub.sId2 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.dirSubmodules ⊥ ⊥ (SMS.GeneratedBy.bot _) (SMS.GeneratedBy.bot _), SMS.Sub.subEqBot12]
  have perm11 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (SMS.GeneratedBy.bot _), SMS.Sub.subEqBot2]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm Polynomial

namespace DegLogCond

variable {K : Type} [Field K]

def toFunTail (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem matrixEqOne_82 (e : ℕ) : reindexMat K (toFunTail e).symm * reindexMat K
    (toFunTail e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMat, Matrix.one_apply, eq_comm]

theorem matrixEqOne_41 (e : ℕ) : reindexMat K (toFunTail e) * reindexMat K
    (toFunTail e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMat, Matrix.one_apply, eq_comm]

theorem matrixEqSupportMonom_3 (e : ℕ) :
    matZ K (projLeftMat Unit (Fin e)) * reindexMat K (toFunTail e) = monomialRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, projLeftMat, reindexMat, toFunTail, monomialRow, matZ]

theorem matrixEqSupportMonom (e : ℕ) :
    reindexMat K (toFunTail e).symm * matZ K (inclRightMat Unit (Fin e)) = linMat (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, reindexMat, toFunTail, linMat, matZ, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem matrixEqCoeff_4 (a : K) (n : ℕ) (i j : Fin n) :
    symMat (matrixAux_261 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symMat, rowPoly, matrixAux_261]

theorem matrixEqOne_56 (a : K) (n : ℕ) :
    symMat (matrixAux_261 a) n * symMat (matrixAux_261 (-a)) n = 1 := by
  rw [← matE16, ← matEqOne3 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_261]

theorem matrixEqOne_77 (a : K) (n : ℕ) :
    symMat (matrixAux_261 (-a)) n * symMat (matrixAux_261 a) n = 1 := by
  simpa using matrixEqOne_56 (-a) n

/-- 利用外延性证明左端表达式等于 linMat 1 a e * symMat (matrixAux_261 a) e。 -/
theorem add104 (a : K) (e : ℕ) :
    symMat (matrixAux_261 a) (e + 1) * linMat (1 : K) 0 e = linMat 1 a e * symMat (matrixAux_261 a) e := by
  ext i j
  have hdegAux : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symMat (matrixAux_261 a) (e + 1) * linMat (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [matrixEqCoeff_4, linMat]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [linMat, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hdegAux, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixEqCoeff_4, mat30, polyMat, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end DegLogCond

open DegLogCond

/-- 利用外延性证明条件 DegLogCond。 -/
theorem matrixFinCases : DegLogCond := by
  intro A k E s hs e
  have hσ : ∀ n, mvPolyFractionRing (symMat (matrixAux_261 s) n) = symMat (matrixAux_261 (s : A.F)) n := by
    intro n
    rw [mvPolyFractionRing, mat35]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixAux_261]
  have hSubmodSystemEq_6 : ∀ n, A.B.toGsGeo.StepGen (E.sections n) :=
      fun n => (E.submSys2 (fun v => (E.fin v).2) n n).2
  have hAddEqSubmodSystem : A.B.toGsGeo.StepGen (subAux_80 E s (e + 1)) := SMS.GeneratedBy.map _ (hSubmodSystemEq_6 _)
  have hMatrixEq_99 : A.B.toGsGeo.StepGen ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))) :=
    SMS.GeneratedBy.map _ hAddEqSubmodSystem
  have hCutEqMin := A.dg.cut _ hMatrixEq_99
  have hreImpl := A.dg.reindex (toFunTail e) _ hAddEqSubmodSystem
  have hUnfoldE : 0 ≤ A.B.rankLeMinpoly (projLeftMat Unit (Fin e))
      ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have himageA : ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))).map
      (matZ A.F (projLeftMat Unit (Fin e))) =
      (E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1)) := by
    rw [subAux_80, hσ, SMS.Sub.hIdL, SMS.Sub.hIdL, matrixEqSupportMonom_3, mat38]
    simp [matrixAux_261]
  have hoff : E.saMvP (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [BinFm.Data.degNeEval] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hflatA : ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))).comap
      (matZ A.F (inclRightMat Unit (Fin e))) =
      subAux_80 E s e := by
    rw [SMS.Sub.comapSmE (matrixEqOne_41 e) (matrixEqOne_82 e), SMS.Sub.comapEqV,
      matrixEqSupportMonom, subAux_80, subAux_80, hσ, hσ,
      SMS.Sub.comapSmE (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SMS.Sub.comapSmE (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SMS.Sub.comapEqV, add104, ← SMS.Sub.comapEqV, BinFm.Data.comapSmId5 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hreImpl, himageA, hflatA, hcard] at hCutEqMin
  unfold SmMask.idlEqP
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace SubDegCond_3

variable {F : Type} [Field F] [NumberField F]

theorem mulEqOne_77 {R : Type} [CommRing R] (s : R) : matrixAux_261 s * matrixAux_261 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_261, Matrix.mul_apply, Fin.sum_univ_two]

theorem injectiveMulVec_8 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symMat (matrixAux_261 s) e).mulVec := by
  have h : symMat (matrixAux_261 (-s)) e * symMat (matrixAux_261 s) e = 1 := by
    rw [← matE16, mulEqOne_77, matEqOne3]
  intro v w hvw
  have := congrArg (symMat (matrixAux_261 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem houseBound_32 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

/-- 以 e * (Real.log 2 + varLocalHeight s) 为上界。 -/
theorem logBound_357 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    varLocalHeight (symMat (matrixAux_261 s) e k i) ≤ e * (Real.log 2 + varLocalHeight s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hNormLeX : symMat (matrixAux_261 s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    FromColsSubTh.matEqPow7 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have hpowA : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((symMat (matrixAux_261 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [hNormLeX]
    refine (houseBound_32 s _ _ _).trans ?_
    exact mul_le_mul hch hpowA (pow_nonneg (house_nonneg _) _) (by positivity)
  have diffExp := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at diffExp
  unfold varLocalHeight
  rw [← hm]
  linarith

end SubDegCond_3

/-- 改写后证明条件 SubDegCond_3。 -/
theorem logLogBound : SubDegCond_3 := by
  intro A s e S hS
  have h := A.dg.matrixSub_7 (symMat (matrixAux_261 s) e) S (e * (Real.log 2 + varLocalHeight s)) hS
    (SubDegCond_3.injectiveMulVec_8 s e) (SubDegCond_3.logBound_357 s e)
  rwa [Fintype.card_fin] at h

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace MatrixSubCond_5

theorem matrixEq_379 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    matZ K (projLeftMat ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [projLeftMat, Matrix.one_apply, eq_comm]

theorem logBd161 (m : ℕ) : m * Real.log 2 ≤ lamBinEnt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lamBinEnt]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end MatrixSubCond_5

open MatrixSubCond_5 in
/-- 用线性估计证明条件 MatrixSubCond_5。 -/
theorem submodSystemInf_2 : MatrixSubCond_5 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ
  have hX : A.B.toGsGeo.StepGen X :=
    SMS.GeneratedBy.inf (SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top ι) hΛ) (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot κ))
  have cut := A.dg.cut X hX
  have hmapAux : X.map (matZ A.F (projLeftMat ι κ)) = Λ.comap (matZ A.F t) := by
    rw [matrixEq_379]; exact RedEmptyLeft.fromEqSm _ _
  have hbot : A.dg.deg (X.comap (matZ A.F (inclRightMat ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (SMS.GeneratedBy.comap _ hX)
  have hUnfoldE : 0 ≤ A.B.rankLeMinpoly (projLeftMat ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have hmgAux := logBd161 (Fintype.card ι + Fintype.card κ)
  rw [hmapAux, Fintype.card_sum] at cut
  push_cast at hmgAux cut
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

end

end
end

/- P.M68176 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace PrimesDataCond

section Over
variable {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem finrankBoundEq_10 (π : Pair F) (t : Matrix κ ι ℤ) : (matZ (𝓞 F) t).map π.rkBd = matZ (AlgClosZMod π.1) t := by
  ext i j
  simp [matZ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 F) t) = matZ F t := by
  ext i j
  simp [matZ, mvPolyFractionRing]

theorem redBd2 (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (matZ _ t) ≤ B.red π (S.map (matZ F t)) := by
  simpa only [finrankBoundEq_10, matrixEq_108] using B.pairMatrix π (matZ (𝓞 F) t) S

theorem redEqTop (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  FMS.aEqB4 le_top (by rw [B.finrankBoundPolynomialIdentity, FMS.rankmass, FMS.rankmass, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem castTransposeEq (R : Type) [CommRing R] (f : κ → ι) : matZ R (mat76 ℤ f) = mat76 R f :=
  matE112 (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem transpose2 (R : Type) [CommRing R] (f : κ → ι) :
    matZ R (mat76 ℤ f).transpose = (mat76 R f).transpose := by
  rw [← castTransposeEq R]
  rfl

private theorem equiv4 {K : Type} [Field K] {M : FMS.{0} K} (U : ι → M.Sub Unit) :
    BinFm.piSp U = Finset.univ.inf fun j => (U j).comap (mat76 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open SMS.Sub in
theorem redEqMonomial (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (BinFm.piSp U) = BinFm.piSp fun j => B.red π (U j) := by
  classical
  rw [equiv4, equiv4]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matEqOne16 _ ι) fun j => ?_)
  · rw [← castTransposeEq]
    exact comapSmIff3.1 ((redBd2 B π (mat76 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (comapSmIff3.2 (castTransposeEq F _ ▸ Finset.inf_le hj))))
  · rw [← transpose2]
    exact (redBd2 B π (mat76 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (transpose2 F _ ▸ matLeUniv U j))

theorem redEqLam {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (RedEmptyLeft.lam z R) = RedEmptyLeft.lam (fun v => B.reduceFil π (z v)) R := by
  rw [RedEmptyLeft.lam, RedEmptyLeft.lam, redEqMonomial]
  rfl
end Over

variable (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k)

theorem subDirectSumSubmods_3 (e : ℕ) : A.B.StepGen ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) :=
  SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (by
    rw [RedEmptyLeft.lam, equiv4]
    exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _)

/-- 逐点验证秩的等式。 -/
theorem subEqRes (π : A.PrA) (E' : BinFm.Data (A.A₀.res π.1).M k) (h : E.ResH π E') (e : ℕ) :
    FMS.rank (E'.sections e) - FMS.rank (E.sections e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)).map
          (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).map
          (matZ _ (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))))).toReal := by
  have hΓ := RedEmptyLeft.lam7 E.toData E.cast E.one e
  have hLe_67 : E'.sections e = (A.B.red π (RedEmptyLeft.lam E.z E.R)).comap (matZ _ (RedEmptyLeft.co E.exIsFac E.R e)) := by
    rw [RedEmptyLeft.lam7 E' h.1 E.one, redEqLam, h.2.2, funext h.2.1]
  have g₁ := RedEmptyLeft.selLeRfl (matZ A.F (RedEmptyLeft.co E.exIsFac E.R e)) (RedEmptyLeft.lam E.z E.R)
  have g₂ := RedEmptyLeft.selLeRfl (matZ (AlgClosZMod π.1) (RedEmptyLeft.co E.exIsFac E.R e))
    (A.B.red π (RedEmptyLeft.lam E.z E.R))
  unfold RedEmptyLeft.evalNeEqSm at g₁ g₂
  rw [← RedEmptyLeft.oneApplyEq] at g₁ g₂
  have below := FMS.rankMapKer (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))
  have above := FMS.rankMapKer (matZ (AlgClosZMod π.1) (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).directSum (A.B.red π (RedEmptyLeft.lam E.z E.R)) := by
    rw [A.B.poly3, redEqTop]
  rw [FMS.relEqSub (redBd2 A.B π _ _), A.B.finrankBoundPolynomialIdentity, hΓ, hLe_67, ← g₁, ← g₂]
  rw [A.B.finrankBoundPolynomialIdentity] at above
  rw [sum] at above
  rw [sum]
  linarith

end PrimesDataCond

open PrimesDataCond in
/-- 改写后证明条件 PrimesDataCond。 -/
theorem subNonnegTransGe : PrimesDataCond := by
  intro A k E P s E' e h
  have powNeZero := fun τ (hτ : τ ∈ s) => subEqRes A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((powNeZero τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.polyIdBd P s (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))
  rw [← NumFieldPrimesPlaceDegData.localReal] at bound
  have fin : A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)) _ (subDirectSumSubmods_3 A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl powNeZero, SmMask.dim]
  exact real

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

/- P.M88702 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

namespace MatrixSubCond_3

variable (A : SmMask)

theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMat A.F e * reindexMat A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMat, Ne.symm hk])
    (by simp)]
  simp [reindexMat, Matrix.one_apply, eq_comm]

theorem subEqTop_19 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (reindexMat A.F e) = ⊤ :=
  SMS.Sub.subEqTop5 (mulEqOne_17 A e)

theorem degEq_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← subEqTop_19 A e, A.dg.reindex e ⊤ (SMS.GeneratedBy.top ι)]

theorem degEq_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqTop11, A.dg.dirSubmodules _ _ (SMS.GeneratedBy.top ι) (SMS.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero2
  rw [unit, add_zero]

theorem degEqZero_7 (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degEq_5, degEq_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact A.degEqZero2
  | succ n ih =>
    rw [← degEq_9 A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      degEq_5, ih]

theorem degEqZero2 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [degEq_9 A (Fintype.equivFin ι), degEqZero_7]

theorem summGtLog {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toGsGeo.StepGen S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.localReal ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem natAbsLeN {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : maxAbs t ≤ N) (k : κ) (j : ι ⊕ κ) : (RedEmptyLeft.evalNeElim t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [RedEmptyLeft.evalNeElim, Matrix.one_apply, h] using hN
    · simp [RedEmptyLeft.evalNeElim, h]

end MatrixSubCond_3

open MatrixSubCond_3 in
/-- 用线性估计证明条件 MatrixSubCond_3。 -/
theorem subDirectSumSubmods_2 (volume : MatrixSubCond) (graph : MatrixSubCond_5) : MatrixSubCond_3 := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toGsGeo.StepGen ((⊤ : A.M.Sub ι).directSum Λ) := SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top ι) hΛ
  have intE := volume A (RedEmptyLeft.evalNeElim t) _ N hS (by omega) (natAbsLeN hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).directSum Λ) ⊓ SMS.Sub.comap (matZ A.F (RedEmptyLeft.evalNeElim t)) ⊥ =
      RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ := by
    rw [RedEmptyLeft.oneApplyEq]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).directSum Λ) = A.dg.deg Λ := by
    rw [A.dg.dirSubmodules _ _ (SMS.GeneratedBy.top ι) hΛ, degEqZero2, zero_add]
  have rank : FMS.rank (((⊤ : A.M.Sub ι).directSum Λ).map (matZ A.F (RedEmptyLeft.evalNeElim t))) ≤ Fintype.card κ :=
    (FMS.powSucc le_top).trans_eq (by rw [FMS.rankmass, A.eNNRealLeMetric, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal ≤
      A.B.rankLeMinpoly (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ) :=
    (summGtLog A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : lamBinEnt (Fintype.card ι + Fintype.card κ) ≤ lamBinEnt (Fintype.card ι + 2 * Fintype.card κ) := monotone4 (by omega)
  rw [ker, split, sizes] at intE
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

/- P.M36009 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)

private theorem lam20 : A.B.toGsGeo.StepGen (RedEmptyLeft.lam E.z E.R) := by
  rw [RedEmptyLeft.lam, piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  have le : (E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem oneBd4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.exIsFac v = 0 := by
    ext i j
    simpa [h] using natAbsLeLe E v i j
  simpa [zero] using E.one v

private theorem univSupLePow_2 (e : ℕ) : maxAbs (RedEmptyLeft.co E.exIsFac E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.exIsFac v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using natAbsLeLe E v _ _
  have int : |RedEmptyLeft.co E.exIsFac E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [RedEmptyLeft.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using RedEmptyLeft.coeffOne adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem oneBoundOneLePow (comap : MatrixSubCond_3) (lam : DegLamCond) : PrimesLogCond_2 := by
  intro A k E e s hR he
  have hH := oneBd4 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (RedEmptyLeft.co E.exIsFac E.R e) (RedEmptyLeft.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (lam20 E) hN (univSupLePow_2 E e)
  rw [lam A E, ← RedEmptyLeft.lam7 E.toData E.cast E.one e, Fintype.card_fin, RedEmptyLeft.cardEqSum2,
    ← BinFm.Data.sumR] at law
  have evalNe := A.dg.nonpos _ (SMS.GeneratedBy.map (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    (SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (lam20 E)))
  have hsRange := RedEmptyLeft.logBd9 (e := e) (R := E.sumR) (H := E.H) (m := E.sumR) (by omega) le_rfl hR hH
  rw [RedEmptyLeft.powLeAdd, Real.log_pow] at hsRange
  push_cast at law hsRange
  rw [Real.log_pow] at law
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

/- P.M55291 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubPrimesCond
variable {A : SmMask}

theorem convVal (good : SubValCondCond) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.SubBotBotCases (Y j) ∧ A.SubBotBotCases (Z j)) (i : ℤ) : InrInlH3.ValH (convA r Y Z i) := by
  have hNeA : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold convA NumRk10.conv
  rw [← Finset.sup'_eq_sup hNeA]
  exact Finset.sup'_induction hNeA _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1

theorem hasGtIm (good : SubValCondCond) (cellA : PrimesScalarColumnImageCond) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : StepLog y δ R) (hz : StepLog z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.scalarIm ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((convVal good (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) i).fin.summGtToReal
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [cellA A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

end SubPrimesCond

open SubPrimesCond in
theorem hyLeRfl (good : SubValCondCond) (polyLeLog : SubPrimesCond_2) (cellA : PrimesScalarColumnImageCond) : SubPrimesCond := by
  intro A y z δ R hδ hR xEqZero sr8 hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  obtain ⟨q, hq, hcountA⟩ := mulLeLog ((one_le_div hδ).2 hR)
  have hDistEqHcover := polyLeLog A hY hZImpl hq (hy'.trans hz'.symm) (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have hMulLeMulOfNonnegLeftEq_25 := mul_le_mul_of_nonneg_left hDistEqHcover hδ.le
  simp only [(hasGtIm good cellA hδ xEqZero sr8 hy hz hw).tsum_eq, hy.stepEqIcc hδ hz]
  simp only [NumRk10.conv, mul_sub, mul_add] at hMulLeMulOfNonnegLeftEq_25
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

/- P.M89426 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory

namespace SupportMonomSummableCond
variable {A : SmMask}

theorem convEq_3 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R)
    (i : ℤ) : relGrpOver_6 A ℓ y z R i =
      (convA R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (suppMonomialIff.2 hy).stepEqIcc one_pos (suppMonomialIff.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [relGrpOver_6, InrInlH3.index, PrimesScalarColumnImageCond.convE, PrimesScalarColumnImageCond.convEqIcc, h, NumRk10.conv]

end SupportMonomSummableCond

open SupportMonomSummableCond in
theorem goodStep (good : ConvIndexTheory.SubValCondCond) : SupportMonomSummableCond := by
  intro A y z R i xEqZero sr8 hy hz
  have hg := SubPrimesCond.convVal good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) i
  simp only [convEq_3 _ hy hz]
  exact ⟨hg.fin.comapTop, hg.fin.summGtLog4⟩

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M17662 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

variable {A : SmMask}

private theorem subEqBot13 : cutWtGt (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.realize_eq_pl ℓ ⊥).trans (A.natNeEval2 ℓ).subEqBot)

private theorem monotoneSub2 : Monotone (cutWtGt : A.M.Sub Unit → InrInlH3 A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.grpOver ℓ).mono h⟩

private theorem indexEqZero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutWtGt S).index ℓ = 0 :=
  (A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl

private theorem monotoneAntitoneGt {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : NumRk10.AntiTopInfLeRightLe r Y) :
    NumRk10.AntiTopInfLeRightLe r fun j => cutWtGt (Y j) :=
  ⟨monotoneSub2.comp_antitone hY.anti, fun j => monotoneSub2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot13]⟩

private theorem convE {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convA r Y Z i).1 = NumRk10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.1) (fun _ _ => rfl) rfl

theorem goodKey (good : SubValCondCond) : SubPrimesCond_2 := by
  intro A r Y Z hY hZImpl q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨hinAux, hcmp⟩ := good A
  have key := NumRk10.iocBd (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl) hq (congrArg cutWtGt h0) InrInlH3.ValH
    (fun j => ⟨hinAux _ (h j).1, hinAux _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (InrInlH3.index a ℓ).toReal)
    (by rw [← subEqBot13]; simp only [indexEqZero]; simpa [cutWtGt] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [indexEqZero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← convE]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [convA, cutWtGt] at this ⊢; linarith)

end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

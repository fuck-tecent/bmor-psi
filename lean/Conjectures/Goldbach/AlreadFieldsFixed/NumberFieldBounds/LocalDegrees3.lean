import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LocalDegrees
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules5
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

/- P.M37680 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace IocSelfNegLeIffAddNonnegTheory
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem subEq_131 (C : A.MvPBall k R H N z) (u : ℕ) (v : Fin k) :
    PadicValIntENNRealTheory.toAffinePoint_18 C.E v ((u : ℤ), 1) = u - N v := by
  simp [PadicValIntENNRealTheory.toAffinePoint_18, C.exIsFac v, PrimesMass.exMvIdeal, sub_eq_add_neg]

theorem filterLeB {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y ≤ R :=
  (suppMonomialIff.2 hy).exComputableCase.filterLeB R.cast_nonneg A.eNNRealLeMetric.le

theorem rBd2 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y.negShift ≤ R :=
  (L2F.rBd2 (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)

theorem rBd5 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : |y.mom1| ≤ R :=
  (L2F.sqEqNonnegLe (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)

theorem logBound_410 (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (radius x.negShift * radius y.negShift) := by
  have h := (A.natNeEval2 ℓ).distBd13 y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x))
  rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (radius y.negShift * (m * radius x.negShift)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (radius x.negShift * radius y.negShift) := by ring

/-- 用线性估计证明半径的比较关系。 -/
theorem sumBound_21 {E : A.B.SuppDeg k} {q : A.F × A.F} (hp : E.saMvP q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd q).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radius (E.rHBd q) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd q).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have hlab : BinFm.IntStep (E.rHBd q) E.sumR := E.stepVarEq hp ▸ E.oneInfty hp.1
  have spanUniv_33 : (E.rHBd q).mom1 = ∑ v, (E.z v).mom1 := E.stepVarEq hp ▸ E.sum3 hp.1
  have inner : t * (E.sumR - (E.rHBd q).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mom1) * ln v := by
    rw [spanUniv_33, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (rBd5 hlab)
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric)]
  rw [dEqAdd] at dualNum2 range ⊢
  linarith

/-- 用线性估计证明与素进赋值有关的存在性结论。 -/
theorem primesLeInt (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    IsCoprimeInt.primesLeInt hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← IsCoprimeInt.logE5 all, Finset.sum_union disjointSpan]
  linarith

theorem logBd45 {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (hHBound : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hHAux : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 hHBound).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem logBound_327 {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem logEq_2 {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end IocSelfNegLeIffAddNonnegTheory

open IocSelfNegLeIffAddNonnegTheory in
/-- 由双向不等式得到条件 LogCond_7。 -/
theorem mapNatCastMapIntCast (hEvalGtElim : PadicValIntENNRealTheory.PrimesIsCoprimeCond_2) (midAux_2 : PadicValIntENNRealTheory.LogDegCond_2) : LogCond_7 := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.psIdl) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.psIdl => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have hptAux : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.psIdl) : A.F), 1) := by simp [p]
  have hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)) := hptAux ▸ SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C hs
  have hSLeUniv : C.rHBd u = E.rHBd ((p.1 : A.F), (p.2 : A.F)) := by rw [hptAux]; rfl
  have hCardLeR : (E.sumR : ℝ) = k * R := by simp [E, BinFm.Data.sumR, C.range]
  have hlab : BinFm.IntStep (E.rHBd ((p.1 : A.F), (p.2 : A.F))) E.sumR := E.stepVarEq hp ▸ E.oneInfty hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.valNonneg4 (C.lab v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have hErrBd : 0 ≤ log7 2000 k R H := by unfold log7; positivity
  have hAddEqLeMulOfOneLeLeft : log7 2000 k R H ≤ (k + 1) * log7 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hErrBd]
  have hny := rBd2 hlab
  have hNyNonneg := valNN (E.rHBd ((p.1 : A.F), (p.2 : A.F))).negShift
  rw [hSLeUniv]
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hR1
  · have hD := PadicValIntENNRealTheory.iocIntegrable A _ E.sumR (hSLeUniv ▸ SubBigOperatorsTheory.SupportMonomCond_3.fin C hs) hlab
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : radius (E.rHBd ((p.1 : A.F), (p.2 : A.F))).negShift = 0 := le_antisymm hny hNyNonneg
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.sumR = 0 := by simp [E, BinFm.Data.sumR, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← hCardLeR]; exact_mod_cast hR1
  have hnz : ∀ v, radius (E.z v).negShift ≤ R := fun v => (rBd2 (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := primesLeInt (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have fldNorm : ∀ v, PadicValIntENNRealTheory.toAffinePoint_18 E v p = u - N v := subEq_131 C u
  have main := hEvalGtElim A E p 𝔓 isCoprime_one_right hp hd
  have sec := midAux_2 A E (2 * E.sumR) (by omega) hR1
  simp only [fldNorm] at main
  rw [logEq_2 hu] at main
  set y := E.rHBd ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := sumBound_21 hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := logBound_327 hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (radius y.negShift * ∑ v, radius (E.z v).negShift) + L * (radius y.negShift * ∑ v, radius (E.z v).negShift) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (radius (E.z v).negShift * radius y.negShift) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => logBound_410 ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (valNN _) hNyNonneg)
      exact (IsCoprimeInt.infLeC _ _).trans (logBd45 hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, radius (E.z v).negShift ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => radius (E.z v).negShift) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, radius (E.z v).negShift := Finset.sum_nonneg fun v _ => valNN _
  have prod : L * (radius y.negShift * ∑ v, radius (E.z v).negShift) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq hCardLeR) hS hS0 (by positivity)) hL
  have hLogEqBy_162 : Real.log (2 * E.H * E.sumR) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.diteEqLeftConstEq, hCardLeR, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hLogEqLogLeLog_6 : Real.log (2 * (E.sumR : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [hCardLeR, mul_assoc]
  rw [hLogEqLogLeLog_6, hCardLeR] at main
  rw [hCardLeR] at mid sec hLogEqBy_162
  simp only [← hy] at mid
  have lab : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.lab]
  have hLabEq_2 : ∀ v, radius (E.z v).negShift = radius (z v).negShift := fun v => by rw [C.lab]
  simp only [Finset.sum_neg_distrib, lab] at sec
  simp only [hLabEq_2] at expIdentityMemSubalgebra prod hS0 ⊢
  have expE : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have hLogEq_108 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have hMulLeMulOfNonnegRightEq_38 := mul_le_mul_of_nonneg_right hLogEqBy_162 (sq_nonneg ((k : ℝ) * R))
  have hLogEq_88 : log7 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold log7; ring
  have powEqZero_11 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M81606 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIntegralEqCond_2

theorem logLogPos_7 (ℓ hMap_8 : Nat.Primes) :
    |(if hMap_8 = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log hMap_8 := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end PrimesIntegralEqCond_2

/-- 用线性估计证明条件 PrimesIntegralEqCond_2。 -/
theorem hyLeMaxLeft (merge : SubPrimesCond) (sup : SummableNeTopOfTsumNeTopTheory.PrimesSubCond_7) : PrimesIntegralEqCond_2 := by
  classical
  intro A y z δ R hδ xEqZero sr8 hy hz ℓ n hn
  have hy' := (hy.lowNegLeNeg (le_max_left R δ)).leGtNegDiv hδ
  have hz' := (hz.lowNegLeNeg (le_max_left R δ)).leGtNegDiv hδ
  have h := merge A hδ (le_max_right R δ) xEqZero sr8 (hy.lowNegLeNeg (le_max_left R δ))
    (hz.lowNegLeNeg (le_max_left R δ)) (fun S => A.B.grpPrimes ℓ S n) (CardIocSumNonposTheory.subEqZero5 A ℓ n)
    (fun hMap_8 => if hMap_8 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (PrimesIntegralEqCond_2.logLogPos_7 ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := CardIocSumNonposTheory.subEqZero4 A ℓ hn
  rw [CardIocSumNonposTheory.stepE5 A ℓ xEqZero.1 hn, CardIocSumNonposTheory.stepE5 A ℓ sr8.1 hn,
    CardIocSumNonposTheory.stepE5 A ℓ (xEqZero.box sr8).1 hn,
    hy'.stepEqIoc hδ (fun S => A.B.grpPrimes ℓ S n) (CardIocSumNonposTheory.subEqZero5 A ℓ n) top le_rfl,
    hz'.stepEqIoc hδ (fun S => A.B.grpPrimes ℓ S n) (CardIocSumNonposTheory.subEqZero5 A ℓ n) top le_rfl,
    (hy'.box hδ hz').stepEqIoc hδ (fun S => A.B.grpPrimes ℓ S n) (CardIocSumNonposTheory.subEqZero5 A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

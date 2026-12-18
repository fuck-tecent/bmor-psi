import Conjectures.Goldbach.AlreadRationalInjection.Foundation.BaseChange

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

/-! 滤过和矩阵的极限。 -/

/- P.M73340 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
/-- 给出 relOver9 的逐点定义。 -/
private def relOver9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.realize ℓ ((APF.RMA.box y z).step c)) (s.sup fun a => A.realize ℓ (y.step a ⊓ z.step (c - a)))
/-- 求出 A.scalarIm ℓ y z 的等价表达式。 -/
private theorem scalarEqReal (y z : A.M.F) : A.scalarIm ℓ y z = ∫ c, (relOver9 ℓ y z c).toReal := rfl
/-- 求出 relOver9 ℓ y' z' c 的等价表达式。 -/
private theorem stepEqSupEqEq {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : relOver9 ℓ y' z' c = relOver9 ℓ y z (θ c) := by
  simp only [relOver9, L2F.stepEq_34 θ hφ hy hz h, hy, hz, h]
  exact supEq_10 _ (fun a => A.realize ℓ (y.step a ⊓ z.step (θ c - a))) hφ
/-- 求出 relOver9 ℓ y z c 的等价表达式。 -/
private theorem conv2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) (c : ℝ) : relOver9 ℓ y z c =
    (convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).adjTop ℓ := by
  classical
  rw [relOver9, InrInlH3.adjTop, convE, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.relBd _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.step27 hδ, le_refl]
  · refine ((A.realize ℓ).mono (hy.stepBd11 hδ c a)).trans ?_
    rw [hz.step27 hδ, comapMatEq]
    exact (NumRk10.subLeConv (monotoneAntitoneGt (hy.stepEqTop3 hδ le_rfl).1) (monotoneAntitoneGt (hz.stepEqTop3 hδ le_rfl).1).anti _ _).2 ℓ
/-- 求出 A.scalarIm ℓ y z 的等价表达式。 -/
private theorem scalarEqIoc2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) :
    A.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjTop ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  simp only [scalarEqReal, conv2 ℓ hδ hy hz]
  refine intEqSum2 hδ (fun i => ((convA _ _ _ i).adjTop ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumRk10.subLeConv (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.realize ℓ).mono (le_top.trans hy'.ge))
      ((A.realize ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convE, NumRk10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le
/-- 求出 A.scalarIm ℓ (y.shift c) (z.shift c') 的等价表达式。 -/
theorem scalarColumnImageEq_6 (y z : A.M.F) (c c' : ℝ) : A.scalarIm ℓ (y.shift c) (z.shift c') = A.scalarIm ℓ y z := by
  have h := stepEqSupEqEq ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.natAbsEqStep c) (z.natAbsEqStep c') fun a b => by simp; ring
  simp only [scalarEqReal, h]
  exact integral_sub_right_eq_self (fun a => (relOver9 ℓ y z a).toReal) (c + c')
/-- 求出 A.scalarIm ℓ (ξ • y) (ξ • z) 的等价表达式。 -/
theorem scalarColumnImageEq_5 (ξ : ℝ≥0) (y z : A.M.F) : A.scalarIm ℓ (ξ • y) (ξ • z) = ξ * A.scalarIm ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul', RMA.zero_smul', scalarEqIoc2 ℓ one_pos StepLog.aevalIff StepLog.aevalIff]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := stepEqSupEqEq ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (L2F.stepBd hξ y) (L2F.stepBd hξ z) fun a b => sub_div a b _
  simp only [scalarEqReal, h]
  exact (Measure.integral_comp_div (fun a => (relOver9 ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])
end AGG
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ}
include d
open AGG
end ArakDeg
end APF
end
end

/- P.M45441 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 在给定条件下推出 d.InlBd C。 -/
theorem atTopAux_17 : ∀ᶠ C in atTop, d.InlBd C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √gsRealA) * Real.pi)] with C hC x δ θ hδ a hx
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
  have le := integral_mono (d.intgGtDeg fin).neg ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
/-- 在给定条件下推出 d.LogLog C。 -/
theorem mes4 : ∀ᶠ C in atTop, d.LogLog C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith
variable (ν : CharZeroInj A) {S : A.M.Sub ι}
end ArakDeg
end APF
end
end

/- P.M34102 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm.IntStep
variable {K : Type} [Field K] {M : FMS.{0} K} {z : M.F} {r r' : ℕ}
end BinFm.IntStep
namespace AGG.SmSmH2
variable {A : AGG} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}
/-- 证明 A.SmSmH2 lam c' y。 -/
theorem lam2 (h : A.SmSmH2 lam c y) (le : c ≤ c') : A.SmSmH2 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.lam2 (Nat.mul_le_mul_right _ le)⟩
/-- 证明和的等式。 -/
theorem box (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c' z) : A.SmSmH2 lam (c + c') fun J => (APF.RMA.box (y J) (z J)) :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.castBox (hz J).2⟩
/-- 逐步推得A.SmSmH2的等式。 -/
theorem valStrictBd (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) : A.SmSmH2 lam c fun J => A.toGsGeo.actFil (g J) (y J) :=
  fun J => ⟨(hy J).1.valStrictBd _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (SMS.Hom.appEqTop _), (congrArg _ (hy J).2.2.2).trans (SMS.Hom.appEqBot _)⟩
/-- 逐步推得A.SmSmH2的等式。 -/
theorem const (A : AGG) (lam : ℕ → ℕ) : A.SmSmH2 lam 1 fun J => L2F.const (lam J) := fun J => by
  refine ⟨by simpa only [L2F.natAbsEqConst] using IsFinGenerated.aevalIff.natAbsA (lam J), .lowLeRfl (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [L2F.constEqBot, this]
  · exact fun a ha => L2F.constEqTop2 (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => L2F.constEqBot3 (by simpa using ha)
/-- 改写后证明 ((lam J : ℝ≥0)⁻¹ • y J).LowS c。 -/
theorem exComputableCase (h : A.SmSmH2 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).LowS c := by
  refine ((h J).2.exComputableCase.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end AGG.SmSmH2
/-- 求出 ((n : ℝ≥0)⁻¹ • y).step b 的等价表达式。 -/
theorem L2F.stepEq_33 {L : Type*} [CRL L] {n : ℕ} (hn : n ≠ 0) (y : L2F L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [L2F.stepBd (by simpa using hn)]
  simp
end APF
end
end

/- P.M41166 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CastSeparable
/-- 给出 Λ / 2 * ϱ ^ 2 + ε + B * a * t 的上界。 -/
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
/-- 给出 Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) 的上界。 -/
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
/-- 改写后证明 StepLog y (N : ℝ)⁻¹ R。 -/
private theorem inlInrCastPos {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {R N : ℕ} (hN : 0 < N)
    (h : BinFm.IntStep y R) : StepLog y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]
variable {A : AGG} (d : ArakDeg A) (ν : A.CharZeroInj) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}
/-- 给出 -d.suppLog ν y 的上界。 -/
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
/-- 利用单调性证明 -d.suppLog ν y ≤ B * R。 -/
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
/-- 给出 -d.suppLog ν y 的上界。 -/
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
  have C2Impl : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  -- 按条件 small 是否成立分支。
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
/-- 在给定条件下推出 d.SgPrimes C。 -/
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

/- P.M65319 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 将 𝒰、le 等组织成一组数据。 -/
structure UltrafilterFilterAtTopExpNonnegData where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendstoGtHyperfilter : Tendsto u 𝒰 atTop
/-- 根据条件分段定义 expAux_19。 -/
def expAux_19 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹
namespace WordFromColsTheory
/-- 证明 (0 : ℚ) < ⌈Real.exp x⌉。 -/
theorem expStrictBound_14 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)
/-- 分情况证明 expAux_19 u ϑ 为正。 -/
theorem expPos_2 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := by
  unfold expAux_19
  split_ifs
  exacts [expStrictBound_14 _, inv_pos.2 (expStrictBound_14 _)]
/-- 给出 |Real.log (⌈Real.exp x⌉ : ℤ) - x| 的上界。 -/
theorem logBound_392 {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith
/-- 给出 |Real.log (expAux_19 u ϑ) - ϑ * u| 的上界。 -/
theorem logBound_138 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold expAux_19
  split_ifs with h
  · simpa using logBound_392 (mul_nonneg h hu)
  · have := logBound_392 (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring
variable {σ : UltrafilterFilterAtTopExpNonnegData}
/-- 证明 σ.u J 为正。 -/
theorem lamBd2 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tendstoGtHyperfilter.eventually_gt_atTop 0
/-- 证明 C ≤ ε * σ.u J。 -/
theorem cLeMul (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendstoGtHyperfilter.const_mul_atTop hε).eventually_ge_atTop C
/-- 要求 f J ≤ g J + ε * σ.u J。 -/
def FilterCond_4 (σ : UltrafilterFilterAtTopExpNonnegData) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J
section FilterCond_4
variable {f g h : ℕ → ℝ} {a b : ℝ}
/-- 改写后证明 FilterCond_4 σ f g。 -/
theorem FilterCond_4.aAux {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    FilterCond_4 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J hJA => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at hJA
/-- 用线性估计证明 FilterCond_4 σ f h。 -/
theorem FilterCond_4.trans (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g h) : FilterCond_4 σ f h :=
  .aAux two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith
/-- 改写后证明 f J / σ.u J ≤ g J / σ.u J + ε。 -/
theorem FilterCond_4.addBd22 (H : FilterCond_4 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, lamBd2 σ] with J hJA pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]
/-- 证明 a ≤ b。 -/
theorem FilterCond_4.limBd (H : FilterCond_4 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.addBd22 hε)
/-- 用线性估计证明极限的等式。 -/
theorem tendstoGt_20 (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendstoTendstoGt σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.addBd22 one_pos, h₂.addBd22 one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
/-- 由双向不等式得到 (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) 的沿滤子的收敛性。 -/
theorem tendstoGt_13 (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendstoGt_20 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.limBd hf hg) (h₂.limBd hg hf)]
/-- 证明极限的等式。 -/
theorem tendstoGtMul_2 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((lamBd2 σ).mono fun _ hJA => (mul_div_cancel_right₀ _ hJA.ne').symm)
/-- 用线性估计证明对数的等式。 -/
theorem tendstoGtLog_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expAux_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendstoGt_13 (fun ε hε => ?_) (fun ε hε => ?_) (tendstoGtMul_2 σ ϑ) <;>
  filter_upwards [lamBd2 σ, cLeMul σ (Real.log 2) hε] with J pos hJA <;>
  linarith [abs_le.1 (logBound_138 pos.le ϑ)]
end FilterCond_4
/-- 要求存在 c 使 (m J : ℝ) ^ 3 ≤ c * σ.u J。 -/
def SmSmH2 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
section SmSmH2
variable {m m' : ℕ → ℕ}
/-- 证明 SmSmH2 σ fun _ => k。 -/
theorem kGt (σ : UltrafilterFilterAtTopExpNonnegData) (k : ℕ) : SmSmH2 σ fun _ => k :=
  ⟨1, cLeMul σ _ one_pos⟩
/-- 用多项式估计证明 SmSmH2 σ fun J => m J + m' J。 -/
theorem SmSmH2.add (h : SmSmH2 σ m) (h' : SmSmH2 σ m') : SmSmH2 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith
/-- 用归纳法证明 SmSmH2 σ fun J => ∑ i ∈ s, m i J。 -/
theorem SmSmH2.mprA {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, SmSmH2 σ (m i)) :
    SmSmH2 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kGt σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
/-- 选取 C 使 m * lamBinEnt m ≤ δ * (m : ℝ) ^ 3 + C。 -/
theorem mulLePow_70 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * lamBinEnt m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * lamBinEnt k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (valNonneg22 k)
    rw [lamBinEnt]
    nlinarith
  · have : (m : ℝ) * lamBinEnt m ≤ k * lamBinEnt k :=
      mul_le_mul (by exact_mod_cast h) (monotone4 h) (valNonneg22 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith
/-- 逐步推得积的等式。 -/
theorem SmSmH2.filterCondGtZero (h : SmSmH2 σ m) : FilterCond_4 σ (fun J => m J * lamBinEnt (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .aAux (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := mulLePow_70 hε
  filter_upwards [h, lamBd2 σ, cLeMul σ C hε] with J hJA pos hMulEqMulLeMulOfNonnegRight
  have := mul_le_mul_of_nonneg_left (hJA.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]
/-- 化简后得到 lamBinEnt (m J) ≤ ε * σ.u J。 -/
theorem SmSmH2.logBd25 (h : SmSmH2 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lamBinEnt (m J) ≤ ε * σ.u J := by
  filter_upwards [h.filterCondGtZero ε hε] with J hJA
  refine le_trans ?_ (hJA.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (by exact_mod_cast pos)
/-- 逐步推得 (m J : ℝ) ≤ Real.exp (ε * σ.u J)。 -/
theorem SmSmH2.expBd9 (h : SmSmH2 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.logBd25 hε, lamBd2 σ] with J hJA pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) hJA
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end SmSmH2
/-- 限制 |(c J : ℝ)| 的上界。 -/
def FilterExpCond_4 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
/-- 规定指数函数所需满足的全称条件。 -/
def FilterExpCond (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp ((a + ε) * σ.u J))
section FilterExpCond
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}
/-- 用线性估计证明 C ≤ Real.exp (ε * σ.u J)。 -/
theorem cLeExp (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (cLeMul σ C hε).mono fun J hJA => by linarith [Real.add_one_le_exp (ε * σ.u J)]
/-- 改写后证明左端表达式等于 Real.exp ((a + b + ε) * u)。 -/
theorem expEq_92 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf
/-- 化简后得到 FilterExpCond_4 σ 0 fun _ => x。 -/
theorem xGt (σ : UltrafilterFilterAtTopExpNonnegData) (x : ℚ) : FilterExpCond_4 σ 0 fun _ => x := fun ε hε => by
  simpa using cLeExp σ _ hε
/-- 利用单调性证明和的等式。 -/
theorem FilterExpCond_4.mul (h : FilterExpCond_4 σ a c) (h' : FilterExpCond_4 σ b c') : FilterExpCond_4 σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← expEq_92]
  gcongr
/-- 用线性估计证明 FilterExpCond_4 σ a c。 -/
theorem filterUpwardsLog_2 (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    FilterExpCond_4 σ a c := fun ε hε => by
  filter_upwards [h, cLeMul σ (Real.log 2) hε] with J h hJA
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith
/-- 用线性估计证明FilterExpCond_4的等式。 -/
theorem expGt_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCond_4 σ ϑ fun J => expAux_19 (σ.u J) ϑ :=
  filterUpwardsLog_2 (fun _ => expPos_2 _ _) <| (lamBd2 σ).mono fun J hJA => by
    linarith [(abs_le.1 (logBound_138 hJA.le ϑ)).2]
/-- 用线性估计证明FilterExpCond_4的等式。 -/
theorem expGt_7 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCond_4 σ (-ϑ) fun J => (expAux_19 (σ.u J) ϑ)⁻¹ :=
  filterUpwardsLog_2 (fun _ => inv_pos.2 (expPos_2 _ _)) <| (lamBd2 σ).mono fun J hJA => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (logBound_138 hJA.le ϑ)).1]
/-- 利用单调性证明 FilterExpCond σ b g。 -/
theorem FilterExpCond.mono (h : FilterExpCond σ a g) (le : a ≤ b) : FilterExpCond σ b g := fun ε hε => by
  filter_upwards [h ε hε, lamBd2 σ] with J h pos k i
  exact (h k i).trans (by gcongr)
/-- 利用单调性证明 FilterExpCond σ a g。 -/
theorem filterUpwardsLamBound (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (a * σ.u J))) : FilterExpCond σ a g :=
  fun ε hε => by
    filter_upwards [h, lamBd2 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)
/-- 逐步推得 FilterExpCond σ 0 g。 -/
theorem filterUpwardsZeroAdd {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : FilterExpCond σ 0 g := fun ε hε => by
  filter_upwards [cLeExp σ C hε] with J hJA k i
  rw [zero_add]
  exact (h J k i).trans hJA
/-- 化简后得到矩阵的等式。 -/
theorem matrixGt_19 : FilterExpCond σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]
/-- 分情况证明 FilterExpCond σ 0 fun J => selA ℚ (f J)。 -/
theorem selGt_2 (f : ∀ J, κ J → ι J) : FilterExpCond σ 0 fun J => selA ℚ (f J) :=
  filterUpwardsZeroAdd (C := 1) fun J k i => by unfold selA; split_ifs <;> simp
/-- 证明 FilterExpCond σ 0 fun _ => p。 -/
theorem pGt {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : FilterExpCond σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact filterUpwardsZeroAdd fun _ k i => hC ⟨(k, i), rfl⟩
/-- 证明FilterExpCond的等式。 -/
theorem FilterExpCond.transposeGt (h : FilterExpCond σ a g) : FilterExpCond σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hJA k i => hJA i k
/-- 改写后证明和的等式。 -/
theorem FilterExpCond.smul (hc : FilterExpCond_4 σ a c) (h : FilterExpCond σ b g) : FilterExpCond σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← expEq_92]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)
/-- 用线性估计证明 FilterExpCond σ a fun J => g J + g' J。 -/
theorem FilterExpCond.add (h : FilterExpCond σ a g) (h' : FilterExpCond σ a g') : FilterExpCond σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), cLeExp σ 2 (half_pos hε)] with J h h' two k i
  have e := expEq_92 a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]
/-- 利用单调性证明和的等式。 -/
theorem FilterExpCond.mul [∀ J, Fintype (κ J)] (cardGt2 : SmSmH2 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : FilterExpCond σ a s) (h : FilterExpCond σ b g) : FilterExpCond σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', cardGt2.expBd9 (half_pos hε)] with J hs h hm k i
  have e := expEq_92 (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← expEq_92]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr
/-- 证明矩阵的等式。 -/
theorem FilterExpCond.matrixGt_21 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : FilterExpCond σ a g) (h' : FilterExpCond σ a g') :
    FilterExpCond σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]
/-- 证明矩阵的等式。 -/
theorem FilterExpCond.matGt2 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, FilterExpCond σ a (g i)) : FilterExpCond σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ hJA k p => hJA p.1 k p.2
end FilterExpCond
end WordFromColsTheory
end APF
end
end

/- P.M43336 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
/-- 将 ι、S 等组织成一组数据。 -/
structure smSMon (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.StepGen (S J)
  cardGt2 : SmSmH2 σ fun J => Fintype.card (ι J)
/-- 以 T 定义此量。 -/
private abbrev fieldProjectionType43336 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType43336 实例。 -/
instance fieldProjection43336Aux1Part0 : fieldProjectionType43336 @smSMon.fin := @smSMon.fin
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
namespace smSMon
/-- 以 ∀ J, Matrix ρ (X.ι J) ℚ 定义此量。 -/
abbrev matrixSymplecticGroup (X : smSMon A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ
/-- 化简后得到有限类型的基数的等式。 -/
theorem cardGt_14 (X Y : smSMon A σ) : SmSmH2 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.cardGt2.add Y.cardGt2
/-- 化简后得到有限类型的基数的等式。 -/
theorem cardGt_17 (X : κ → smSMon A σ) : SmSmH2 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using SmSmH2.mprA Finset.univ fun i => (X i).cardGt2
/-- 给出 top 的逐点定义。 -/
abbrev top (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) (ρ : Type) [Fintype ρ] : smSMon A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => sub24, kGt σ _⟩
/-- 给出 xGtCols 的逐点定义。 -/
abbrev xGtCols (X Y : smSMon A σ) : smSMon A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => dirSp (X.S J) (Y.S J), fun J => smsSubmodules (X.word J) (Y.word J), cardGt_14 X Y⟩
/-- 给出 matGt2 的逐点定义。 -/
abbrev matGt2 (X : κ → smSMon A σ) : smSMon A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).comap (selA ℚ (Sigma.mk i)),
    fun J => smsSub fun i => comapSmSub _ ((X i).word J), cardGt_17 X⟩
/-- 逐步推得x的等价条件。 -/
theorem matrixGtIff {X : κ → smSMon A σ} {J : ℕ} {x} :
    x ∈ ((matGt2 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (infIff (M := A.M.toSMS)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact comapSmIff2
end smSMon
/-- 以 fun J => of fun j p => t p.1 J j p.2 定义此量。 -/
def detNeZero2 {X : κ → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) : (smSMon.matGt2 X).matrixSymplecticGroup ρ := fun J => of fun j p => t p.1 J j p.2
omit [Fintype ρ] in
/-- 逐点验证和式的等式。 -/
theorem arithmeticActionEq_91 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    arAct A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, arAct A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [arEqSum, Finset.sum_apply, Fintype.sum_sigma, of_apply]
omit [Fintype ρ] in
/-- 证明和式的等式。 -/
theorem arithmeticActionEq_127 {X : κ → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    arAct A.M.W (detNeZero2 t J) x = ∑ i, arAct A.M.W (t i J) fun a => x ⟨i, a⟩ := arithmeticActionEq_91 (fun i => t i J) x
open Classical in
/-- 以 expAux_19 (σ.u J) (-φ) • 1 定义此量。 -/
def matrixAux_241 (σ : UltrafilterFilterAtTopExpNonnegData) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := expAux_19 (σ.u J) (-φ) • 1
open Classical in
omit [Fintype ρ] in
/-- 化简后得到matrixAux_241的等式。 -/
theorem matrixEq_384 (φ : ℝ) (J : ℕ) (k j : ρ) : matrixAux_241 σ ρ φ J k j = if k = j then expAux_19 (σ.u J) (-φ) else 0 := by
  simp [matrixAux_241, Matrix.one_apply]
/-- 求出 arAct A.M.W (matrixAux_241 σ ρ φ J) x 的等价表达式。 -/
theorem arithmeticActionEq_34 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : arAct A.M.W (matrixAux_241 σ ρ φ J) x = expAux_19 (σ.u J) (-φ) • x := by
  classical
  rw [matrixAux_241, actE, arEqEval]
/-- 要求存在满足矩阵条件的 g。 -/
def MatrixFilterCond (a : ℝ) (X' : smSMon A σ) (t' : X'.matrixSymplecticGroup ρ) (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, FilterExpCond σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    arAct A.M.W (g J) x ∈ (X.S J).1 ∧ arAct A.M.W (t' J) x = arAct A.M.W (t J) (arAct A.M.W (g J) x)
section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : smSMon A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ} {t'' : X''.matrixSymplecticGroup ρ} {s : Y.matrixSymplecticGroup ρ}
/-- 化简后得到 MatrixFilterCond 0 X' t' X t。 -/
theorem MatrixFilterCond.ofForall (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ arAct A.M.W (t' J) x = arAct A.M.W (t J) (x ∘ f J)) : MatrixFilterCond 0 X' t' X t :=
  ⟨_, selGt_2 f, .of_forall fun J x hx => by simpa only [arAct7] using h J x hx⟩
/-- 改写后证明 MatrixFilterCond 0 X t' X t。 -/
theorem MatrixFilterCond.ofeqA {t t' : X.matrixSymplecticGroup ρ} (h : ∀ J, t' J = t J) : MatrixFilterCond 0 X t' X t :=
  .ofForall (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩
/-- 证明 MatrixFilterCond 0 X t X t。 -/
theorem MatrixFilterCond.reflA (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : MatrixFilterCond 0 X t X t := .ofeqA fun _ => rfl
/-- 证明 MatrixFilterCond b X' t' X t。 -/
theorem MatrixFilterCond.mono (h : MatrixFilterCond a X' t' X t) (le : a ≤ b) : MatrixFilterCond b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩
/-- 改写后证明 MatrixFilterCond (a + b) X'' t'' X t。 -/
theorem MatrixFilterCond.trans' (h' : MatrixFilterCond a X'' t'' X' t') (h : MatrixFilterCond b X' t' X t) : MatrixFilterCond (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.cardGt2 n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [arActE, e']
  exact h _ m'
/-- 证明 MatrixFilterCond a X'' t'' X t。 -/
theorem MatrixFilterCond.trans (h' : MatrixFilterCond a X'' t'' X' t') (h : MatrixFilterCond 0 X' t' X t) : MatrixFilterCond a X'' t'' X t :=
  (add_zero) a ▸ h'.trans' h
/-- 化简后得到 MatrixFilterCond a X' (fun _ => 0) X t。 -/
theorem MatrixFilterCond.aevalIff : MatrixFilterCond a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrixGt_19, .of_forall fun J x _ => by simp⟩
/-- 改写后证明矩阵的等式。 -/
theorem MatrixFilterCond.add {t₁ t₂ : X'.matrixSymplecticGroup ρ} (h₁ : MatrixFilterCond a X' t₁ X t) (h₂ : MatrixFilterCond a X' t₂ X t) :
    MatrixFilterCond a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [arAct5, arAct5, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩
/-- 用归纳法证明矩阵的归属条件。 -/
theorem MatrixFilterCond.mprA {I : Type} (s : Finset I) {t' : I → X'.matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCond a X' (t' i) X t) :
    MatrixFilterCond a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using MatrixFilterCond.aevalIff
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
/-- 改写后证明 MatrixFilterCond a X t' X t。 -/
theorem MatrixFilterCond.squareAlt {t t' : X.matrixSymplecticGroup ρ} {c : ℕ → ℚ} (hc : FilterExpCond_4 σ a c) (h : ∀ J, t' J = c J • t J) :
    MatrixFilterCond a X t' X t := by
  refine ⟨_, add_zero a ▸ (selGt_2 fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, actE, actE, arAct7, map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩
/-- 改写后证明矩阵的等式。 -/
theorem MatrixFilterCond.mul [Fintype ρ] (h : MatrixFilterCond a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    MatrixFilterCond a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJA x hx => ⟨(hJA x hx).1, by rw [arActE, arActE, (hJA x hx).2]⟩⟩
/-- 改写后证明矩阵的等式。 -/
theorem MatrixFilterCond.smul (h : MatrixFilterCond a X' t' X t) (c : ℕ → ℚ) : MatrixFilterCond a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJA x hx => ⟨(hJA x hx).1, by rw [actE, actE, (hJA x hx).2]⟩⟩
/-- 改写后证明矩阵的等式。 -/
theorem MatrixFilterCond.xGtCols (h' : MatrixFilterCond a X' t' X t) (h'' : MatrixFilterCond a X'' t'' X t) :
    MatrixFilterCond a (X'.xGtCols X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.matrixGt_21 n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := dirIffInl.1 hx
  rw [arAct6, arAct6, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩
/-- 改写后证明关于矩阵的断言。 -/
theorem MatrixFilterCond.matGt2 {X' : κ → smSMon A σ} {t' : ∀ i, (X' i).matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCond a (X' i) (t' i) X t) :
    MatrixFilterCond a (smSMon.matGt2 X') (detNeZero2 t') X t := by
  choose g n h using h
  refine ⟨_, FilterExpCond.matGt2 n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [arithmeticActionEq_127, arithmeticActionEq_91 fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (smSMon.matrixGtIff.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (smSMon.matrixGtIff.1 hx i)).2⟩
/-- 利用外延性证明矩阵的等式。 -/
theorem MatrixFilterCond.fromColsGt (X Y : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCond 0 X t (X.xGtCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arAct A.M.W (selA ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [arEqSum, selA]
  rw [e, arAct6]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩
/-- 利用外延性证明矩阵的等式。 -/
theorem MatrixFilterCond.fromColsGt_2 (X Y : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCond 0 Y s (X.xGtCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arAct A.M.W (selA ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [arEqSum, selA]
  rw [e, arAct6]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩
/-- 分情况证明关于矩阵的断言。 -/
theorem MatrixFilterCond.mvPId12 (X : κ → smSMon A σ) (t : ∀ i, (X i).matrixSymplecticGroup ρ) (i : κ) : MatrixFilterCond 0 (X i) (t i) (smSMon.matGt2 X) (detNeZero2 t) := by
  classical
  refine ⟨_, (selGt_2 fun J => Sigma.mk (β := fun i => (X i).ι J) i).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => arAct A.M.W (selA ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [arEqSum, selA]
    · simp [arEqSum, selA, h]
  rw [arithmeticActionEq_127, smSMon.matrixGtIff]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus
end WordFromColsTheory
end APF
end
end

/- P.M06565 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} (d : ArakDeg A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
/-- 利用外延性证明矩阵的等式。 -/
theorem matEqRel [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.localReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') =
      (A.pl ℓ).T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
  have cast : matZ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [Matrix.one_apply]
  rw [localReal, cast, A.realize_directSum, directSumSubmsId, directSumSubmsId, SMS.Sub.matEqS, SMS.Sub.matEqS, SMS.Sub.matEqS,
    SMS.Sub.matEqS]
/-- 逐步推得矩阵的比较关系。 -/
theorem fromColsBound_3 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : ratIm s (X ⊓ X') = ratIm s X ⊓ ratIm s X') :
    A.localReal ℓ s X + A.localReal ℓ s X' + A.localReal ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (dirSp (ratIm s X) (ratIm s X')) ≤
      A.localReal ℓ s (X ⊔ X') + A.localReal ℓ s (X ⊓ X') + A.localReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') := by
  set T := (A.pl ℓ).T.toMSys
  have cNePow := T.rel5 (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X')
  have meet : T.rel (A.realize ℓ (ratIm s X) ⊓ A.realize ℓ (ratIm s X')) ((A.realize ℓ X).map s ⊓ (A.realize ℓ X').map s) ≤
      A.localReal ℓ s (X ⊓ X') := by
    rw [← comapMatEq, ← h, localReal, comapMatEq ℓ X X']
    exact T.relBd _ (leInfInfLeLeftLe _ _ _)
  have join : T.rel (A.realize ℓ (ratIm s X ⊔ ratIm s X')) (A.realize ℓ (ratIm s X) ⊔ A.realize ℓ (ratIm s X')) +
      T.rel (A.realize ℓ (ratIm s X) ⊔ A.realize ℓ (ratIm s X')) ((A.realize ℓ X).map s ⊔ (A.realize ℓ X').map s) ≤
      A.localReal ℓ s (X ⊔ X') + T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X'))
      (sup_le ((A.realize ℓ).mono le_sup_left) ((A.realize ℓ).mono le_sup_right)), ← SMS.Sub.subSubmodules, ← SMS.Sub.subSubmodules]
    exact (T.relBd2 _ ((A.realize ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.relBd5 _ _ _) _)
  rw [matEqRel, matEqRel, show A.localReal ℓ s X + A.localReal ℓ s X' = _ from cNePow, add_right_comm,
    (add_right_comm) (A.localReal _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet
include d in
/-- 改写后证明对数的比较关系。 -/
theorem primesBound_2 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.StepGen X)
    (hX' : A.StepGen X') (h : ratIm s (X ⊓ X') = ratIm s X ⊓ ratIm s X') :
    A.globalDefect s X + A.globalDefect s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ (ratIm s X) (ratIm s X') ≤
      A.globalDefect s (X ⊔ X') + A.globalDefect s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ X X' := by
  have sum : A.globalReal s X + A.globalReal s X' + A.globalReal (fromCols (1 : Matrix κ κ ℤ) 1) (dirSp (ratIm s X) (ratIm s X')) ≤
      A.globalReal s (X ⊔ X') + A.globalReal s (X ⊓ X') + A.globalReal (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') := by
    simp only [globalReal, ← tsum_add, ← mul_add]
    exact tsum_le_tsum fun ℓ => mul_le_mul_right (fromColsBound_3 ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (smsSubmodules (sub16 (matZ ℚ s) hX) (sub16 (matZ ℚ s) hX'))
  have f₄ := d.summable s _ (smsSup hX hX')
  have f₅ := d.summable s _ (smsInf hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (smsSubmodules hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← primesReal f₁, ← primesReal f₂, ← primesReal f₃, ← primesReal f₄, ← primesReal f₅, ← primesReal f₆] at this
  simpa only [mat86, globalDefect] using this
/-- 改写后证明 ratIm (mat195 t) X = X.map t。 -/
theorem isUnitNeEq (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : ratIm (mat195 t) X = X.map t := by
  rw [ratIm, matEqMat, smulSmulEq (IsUnit.mk0 _ (by exact_mod_cast (valPos34 t).ne'))]
/-- 求出 d.suppGtLog S₀ t U + d.deg U 的等价表达式。 -/
theorem degEq_11 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.suppGtLog S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap t) - d.deg (S₀ ⊓ SMS.Sub.comap t ⊥) +
      A.globalDefect (mat195 t) (S₀ ⊓ U.comap t) - FMS.rank U * Real.log (denMat t) := by
  have hkerAux : restrictedKernel (mat195 t) (S₀ ⊓ U.comap t) = S₀ ⊓ SMS.Sub.comap t ⊥ := by
    rw [restrictedKernel, matEqMat, comapSm6 (IsUnit.mk0 _ (by exact_mod_cast (valPos34 t).ne')), inf_assoc,
      ← SMS.Sub.comapSmId3, inf_bot_eq]
  rw [ArakDeg.suppGtLog, ArakDeg.ratDefect, ArakDeg.intDefect, hkerAux, isUnitNeEq, comapEqU ht]
  ring
/-- 用线性估计证明对数的比较关系。 -/
theorem degBoundAux_3 (h₀ : A.StepGen S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.StepGen U) (hU' : A.StepGen U') :
    (d.suppGtLog S₀ t U + d.deg U) + (d.suppGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.suppGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.suppGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').comap t = (S₀ ⊓ U.comap t) ⊓ (S₀ ⊓ U'.comap t) := by
    rw [SMS.Sub.comapSmId3, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').comap t = (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) := by
    have hle : (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : SMS.Sub.comap t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (monotoneSetoid t bot_le)))
    conv_lhs => rw [← comapEqU ht U, ← comapEqU ht U', ← SMS.Sub.subSubmodules, SMS.Sub.algEqI, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have cNePow := primesBound_2 d (mat195 t) (comapSubm10 (t := t) h₀ hU) (comapSubm10 (t := t) h₀ hU')
    (by rw [← meet, isUnitNeEq, isUnitNeEq, isUnitNeEq, comapEqU ht, comapEqU ht, comapEqU ht])
  have sup := d.degBd (comapSubm10 (t := t) h₀ hU) (comapSubm10 (t := t) h₀ hU')
  have logAbs := congrArg (· * Real.log (denMat t)) (FMS.rankinf U U')
  rw [isUnitNeEq, isUnitNeEq, comapEqU ht, comapEqU ht] at cNePow
  simp only [degEq_11 d ht, meet, join]
  linarith
end FromSum
end APF
end
end

/- P.M22145 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}
/-- 证明有限类型的基数的比较关系。 -/
theorem triA (hS : A.StepGen S) (hS' : A.StepGen S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratDefect S t₁ + d.ratDefect S' t₂ - lamBinEnt (Fintype.card ι + Fintype.card ι') ≤
      d.ratDefect (dirSp S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  FromSum.triA d hS hS' t₃ h₁ h₂
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
/-- 证明 d.suppGtLog S₀ t ⊥ = 0。 -/
theorem suppGtLog_bot (h₀ : A.StepGen S₀) : d.suppGtLog S₀ t ⊥ = 0 :=
  d.valEqZero62 (FromSum.smsSub6 h₀ t) (le_bot_iff.1 (SMS.Sub.comapSmIff3.2 inf_le_right))
/-- 改写后证明 d.suppGtLog S₀ t ⊤ = d.ratDefect S₀ t。 -/
theorem topEq_25 : d.suppGtLog S₀ t ⊤ = d.ratDefect S₀ t := by
  rw [suppGtLog, SMS.Sub.subEqTop2, inf_top_eq]
/-- 证明对数的比较关系。 -/
theorem degBoundAux_3 (h₀ : A.StepGen S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.StepGen U) (hU' : A.StepGen U') :
    (d.suppGtLog S₀ t U + d.deg U) + (d.suppGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.suppGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.suppGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) :=
  FromSum.degBoundAux_3 d h₀ ht hU hU'
/-- 选取 C 使 0 ≤ C。 -/
theorem oneLeLog4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
    d.ratDefect (sub37 z R) (mat110 x R) ≤ z.mom1 * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 * R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx⟩
end ArakDeg
end APF
end
end

/- P.M52287 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : ArakDeg A)
  {a : ℝ} {X X' : smSMon A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ}
/-- 以 d.ratDefect (X.S J) (t J) 定义此量。 -/
def intE (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (J : ℕ) : ℝ := d.ratDefect (X.S J) (t J)
/-- 要求 ((X.S J).map (t J) : A.M.Sub ρ) = ⊤。 -/
def PowModel (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤
/-- 证明 PowModel X t。 -/
theorem MatrixFilterCond.smMem2 (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') : PowModel X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩
/-- 求出 FMS.rank (⊤ : A.M.Sub ρ) 的等价表达式。 -/
theorem subEqCard (A : AGG) (ρ : Type) [Fintype ρ] : FMS.rank (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FMS.rankmass, A.mass, mul_one]
/-- 逐步推得有限类型的基数的等式。 -/
theorem MatrixFilterCond.integralEqGt_2 (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') :
    FilterCond_4 σ (intE d X' t') fun J => intE d X t J + Fintype.card ρ * a * σ.u J := by
  have algebraicNumbersIffAdjoin := h.smMem2 full
  obtain ⟨g, n, h⟩ := h
  refine .aAux (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, algebraicNumbersIffAdjoin, n ε hε, (X.cardGt2.add X'.cardGt2).logBd25 hε] with J h full algebraicNumbersIffAdjoin n lamBinEnt
  have := d.optionLeftEqZero (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (comapSmIff3.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, (h x hx).2, sub_self])
    (full.trans algebraicNumbersIffAdjoin.symm)
  rw [algebraicNumbersIffAdjoin, subEqCard, Real.log_exp] at this
  unfold intE
  linarith
/-- 化简后得到 x' ≤ x + Fintype.card ρ * a。 -/
theorem MatrixFilterCond.limBd (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => intE d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => intE d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.integralEqGt_2 d full).limBd h' (by simpa only [add_div] using h''.add (tendstoGtMul_2 σ _))
/-- 化简后得到关于FilterCond_4的断言。 -/
theorem MatrixFilterCond.integralEq_7 (h : MatrixFilterCond 0 X' t' X t) (full : PowModel X' t') : FilterCond_4 σ (intE d X' t') (intE d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.integralEqGt_2 d full
/-- 用线性估计证明和的等式。 -/
theorem integralEqGt {s : X'.matrixSymplecticGroup ρ'} (w : X'.matrixSymplecticGroup ρ) (full : PowModel X t) (algebraicNumbersIffAdjoin : PowModel X' s) :
    FilterCond_4 σ (fun J => intE d X t J + intE d X' s J) (intE d (X.xGtCols X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, algebraicNumbersIffAdjoin, (X.cardGt2.add X'.cardGt2).logBd25 hε] with J full algebraicNumbersIffAdjoin lamBinEnt
  have := d.triA (X.word J) (X'.word J) (w J) full algebraicNumbersIffAdjoin
  unfold intE
  linarith
/-- 利用外延性证明 d.ratDefect S' t' = d.ratDefect S t。 -/
theorem submodSystemSubEq {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.StepGen S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.ratDefect S' t' = d.ratDefect S t := by
  have key : ∀ z : ι → A.M.W, arAct A.M.W (reindexMat ℚ e) z = fun k => z (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i h => by simp [reindexMat, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = reindexSp e S := aEqB fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl ρ) hS]
/-- 改写后证明关于PowModel的断言。 -/
theorem fullTop (φ : ℝ) : PowModel (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := .of_forall fun J => by
  classical
  rw [matrixAux_241, smulSmulEq (expPos_2 _ _).ne'.isUnit, SMS.Sub.matEqS]
/-- 改写后证明极限的等式。 -/
theorem tendstoGtIntegralEq_2 (φ : ℝ) :
    Tendsto (fun J => intE d (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendstoGtLog_9 σ (-φ)).const_mul _).congr fun J => ?_
  have pos := expPos_2 (σ.u J) (-φ)
  rw [intE, matrixAux_241, d.add31 sub24 _ pos.ne', d.matEqZero11 sub24, SMS.Sub.matEqS, subEqCard, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]
omit [Fintype ρ] in
/-- 改写后证明矩阵的等式。 -/
theorem MatrixFilterCond.belowMax (t : X.matrixSymplecticGroup ρ) (ϑ sumSubtypeAddSumSubtype : ℝ) :
    MatrixFilterCond (sumSubtypeAddSumSubtype - ϑ) X (fun J => expAux_19 (σ.u J) sumSubtypeAddSumSubtype • t J) X fun J => expAux_19 (σ.u J) ϑ • t J :=
  .squareAlt ((expGt_9 σ sumSubtypeAddSumSubtype).mul (expGt_7 σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (expPos_2 _ _).ne']
/-- 用线性估计证明关于矩阵的断言。 -/
theorem topMatrix_2 (φ φ' : ℝ) : MatrixFilterCond (φ - φ') (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ') (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  classical
  exact (MatrixFilterCond.belowMax (X := smSMon.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
/-- 用线性估计证明关于矩阵的断言。 -/
theorem FilterExpCond.topMatrix {c : ℝ} (h : FilterExpCond σ c t) : MatrixFilterCond 0 X t (smSMon.top A σ ρ) (matrixAux_241 σ ρ (-c)) := by
  refine ⟨_, (h.smul (expGt_7 σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [arithmeticActionEq_34, actE, smul_smul, mul_inv_cancel₀ (expPos_2 _ _).ne', one_smul]
/-- 证明极限的等式。 -/
theorem tendstoGtIntegralEq_3 {φ φ' : ℝ} (h : MatrixFilterCond 0 (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) X t)
    (h' : MatrixFilterCond 0 X t (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ')) :
    Tendsto (fun J => intE d X t J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => intE d X t J / σ.u J)) :=
  tendstoGt_20 (h.integralEq_7 d (fullTop φ)) (h'.integralEq_7 d (h.smMem2 (fullTop φ)))
    (tendstoGtIntegralEq_2 d φ) (tendstoGtIntegralEq_2 d φ')
end WordFromColsTheory
end APF
end
end

/- P.M74341 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}
section monotoneL
variable {X X' : smSMon A σ} {t : X.matrixSymplecticGroup Unit} {t' : X'.matrixSymplecticGroup Unit}
/-- 给出 single2 的逐点定义。 -/
def single2 (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : X.matrixSymplecticGroup ρ := fun J => of fun j i => v j * t J () i
omit [Fintype ρ] in
/-- 利用外延性证明积的等式。 -/
theorem singleEqEqMul (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : single2 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [single2, Matrix.mul_apply]
omit [Fintype ρ] in
/-- 化简后得到关于矩阵的断言。 -/
theorem MatrixFilterCond.single2 (h : MatrixFilterCond a X' t' X t) (v : ρ → ℤ) : MatrixFilterCond a X' (single2 v t') X (single2 v t) := by
  simpa only [singleEqEqMul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)
/-- 化简后得到 FilterExpCond σ a (single2 v t)。 -/
theorem FilterExpCond.single2 (h : FilterExpCond σ a t) (v : ρ → ℤ) : FilterExpCond σ a (single2 v t) := by
  simpa only [singleEqEqMul, zero_add] using (pGt (of fun j (_ : Unit) => (v j : ℚ))).mul (kGt σ _) h
/-- 改写后证明矩阵的等式。 -/
theorem topSingleEq (v : ρ → ℤ) (φ : ℝ) :
    MatrixFilterCond 0 (smSMon.top A σ Unit) (single2 (X := smSMon.top A σ Unit) v (matrixAux_241 σ Unit φ)) (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  refine ⟨_, pGt (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [singleEqEqMul, arActE, arithmeticActionEq_34, arithmeticActionEq_34, map_smul]
/-- 利用外延性证明关于矩阵的断言。 -/
theorem topMatrix_5 [DecidableEq ρ] {φ : ℝ} {s : X.matrixSymplecticGroup ρ} (h : ∀ j, MatrixFilterCond a (smSMon.top A σ Unit)
    (single2 (X := smSMon.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)) X s) :
    MatrixFilterCond a (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) X s := by
  let col (j : ρ) := single2 (X := smSMon.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)
  have one : ∀ j, MatrixFilterCond 0 (smSMon.top A σ ρ) (fun J => col j J * selA ℚ fun _ : Unit => j) (smSMon.top A σ Unit) (col j) :=
    fun j => .ofForall (fun _ _ => j) fun J x _ => ⟨xMemSub _, by rw [arActE, arAct7]⟩
  have sum := MatrixFilterCond.mprA Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, single2, matrixAux_241, selA, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]
end monotoneL
variable {X : κ → smSMon A σ} {X' : κ' → smSMon A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {t' : ∀ i, (X' i).matrixSymplecticGroup Unit}
/-- 给出 evalEqZero_3 的逐点定义。 -/
def evalEqZero_3 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (smSMon.matGt2 X).matrixSymplecticGroup ρ := detNeZero2 fun i => single2 (v · i) (t i)
/-- 用smSMon.matGt2定义 matrixGtTop。 -/
abbrev matrixGtTop (ρ : Type) [Fintype ρ] (X : κ → smSMon A σ) : smSMon A σ := (smSMon.matGt2 X).xGtCols (smSMon.top A σ ρ)
/-- 给出 subA 的逐点定义。 -/
def subA (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (matrixGtTop ρ X).matrixSymplecticGroup ρ :=
  fun J => fromCols (evalEqZero_3 v t J) (matrixAux_241 σ ρ φ J)
/-- 逐步推得x的等价条件。 -/
theorem inlIff_6 {J : ℕ} {x} :
    x ∈ ((matrixGtTop ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (xMemSub _)).trans smSMon.matrixGtIff
/-- 证明关于矩阵的断言。 -/
theorem matrixGt_43 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (smSMon.matGt2 X) (evalEqZero_3 v t) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt _ (smSMon.top A σ ρ) _ _
/-- 证明关于矩阵的断言。 -/
theorem topMatrix_4 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt_2 _ (smSMon.top A σ ρ) _ _
/-- 逐步推得关于矩阵的断言。 -/
theorem singleEq_46 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    MatrixFilterCond 0 (X i) (single2 (v · i) (t i)) (matrixGtTop ρ X) (subA φ v t) :=
  (MatrixFilterCond.mvPId12 X (fun i => single2 (v · i) (t i)) i).trans (matrixGt_43 φ v)
/-- 证明 PowModel (matrixGtTop ρ X) (subA φ v t)。 -/
theorem fullAux_3 (φ : ℝ) (v : Matrix ρ κ ℤ) : PowModel (matrixGtTop ρ X) (subA φ v t) := (topMatrix_4 φ v).smMem2 (fullTop φ)
/-- 证明关于矩阵的断言。 -/
theorem matGt10 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : smSMon A σ} {s : Y.matrixSymplecticGroup ρ}
    (h : ∀ i, MatrixFilterCond a (X i) (single2 (v · i) (t i)) Y s) (h' : MatrixFilterCond a (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) Y s) :
    MatrixFilterCond a (matrixGtTop ρ X) (subA φ v t) Y s :=
  (MatrixFilterCond.matGt2 h).xGtCols h'
/-- 用线性估计证明关于矩阵的断言。 -/
theorem topMatrix_3 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, FilterExpCond σ c (t i)) (hc : -c ≤ φ) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ v t) (smSMon.top A σ ρ) (matrixAux_241 σ ρ (-c)) :=
  matGt10 (fun i => ((h i).single2 _).topMatrix) ((topMatrix_2 _ _).mono (by linarith))
/-- 分情况证明关于矩阵的断言。 -/
theorem matrixGtTopMatrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → MatrixFilterCond a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    MatrixFilterCond a (matrixGtTop ρ X') (subA φ' (v * q) t') (matrixGtTop ρ X) (subA φ v t) := by
  refine matGt10 (fun i' => ?_) (((topMatrix_2 φ φ').mono hφ).trans (topMatrix_4 φ v))
  have term : ∀ i, MatrixFilterCond a (X' i') (fun J => (q i i' : ℚ) • single2 (v · i) (t' i') J) (matrixGtTop ρ X) (subA φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using MatrixFilterCond.aevalIff
    · have := (MatrixFilterCond.squareAlt (xGt σ (q i i')) fun _ => rfl).trans' ((h i i' hq).single2 (v · i))
      rw [zero_add] at this
      exact this.trans (singleEq_46 φ v i)
  convert MatrixFilterCond.mprA Finset.univ term using 2 with J
  ext j k
  simp [single2, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]
/-- 逐步推得矩阵的等式。 -/
theorem fromColsGtInl [DecidableEq ρ] {X : κ ⊕ ρ → smSMon A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, MatrixFilterCond 0 (X (.inr j)) (t (.inr j)) (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ))
    (h' : ∀ j, MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) ∧
    MatrixFilterCond 0 (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) := by
  refine ⟨matGt10 ?_ (((topMatrix_2 φ φ').mono (by linarith)).trans (topMatrix_4 φ v)),
    matGt10 (fun i => singleEq_46 φ' (fromCols v 1) (.inl i))
      (topMatrix_5 fun j => ((h' j).single2 _).trans (singleEq_46 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact singleEq_46 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).single2 _).trans (topSingleEq _ φ)).trans (topMatrix_4 φ v)
/-- 利用外延性证明关于积的断言。 -/
theorem filterCondIntegralEq (d : ArakDeg A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    FilterCond_4 σ (intE d (matrixGtTop ρ X) (subA φ (p * v) t)) (intE d (matrixGtTop ρ X) (subA φ v t)) := by
  have le : MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ (p * v) t) (matrixGtTop ρ X) fun J => matZ ℚ p * subA φ v t J := by
    refine matGt10 (fun i => .trans (.ofeqA fun J => ?_) ((singleEq_46 φ v i).mul fun _ => matZ ℚ p))
      (.trans ⟨_, pGt (matZ ℚ p'), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
        ((topMatrix_4 φ v).mul fun _ => matZ ℚ p))
    · ext j k
      simp [single2, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : matZ ℚ p * matZ ℚ p' = 1 := by
        rw [matZ, matZ, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [arActE, arithmeticActionEq_34, arithmeticActionEq_34, map_smul, arAct4, this, arEqEval]
  have isUnitSubring : (matZ ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.integralEq_7 d (fullAux_3 φ _)).trans fun ε hε => ?_
  filter_upwards [fullAux_3 (t := t) φ v, cLeMul σ 0 hε] with J full hJA
  rw [intE, d.mulEqLog ((matrixGtTop ρ X).word J) full (isUnitSubring ▸ one_ne_zero), isUnitSubring]
  simpa [intE] using hJA
/-- 逐步推得intE的等式。 -/
theorem integralEqEq_16 (d : ArakDeg A) {X : κ ⊕ κ' → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    intE d (matrixGtTop (ρ ⊕ ρ') X) (subA φ (fromBlocks v w 0 v') t) J =
      intE d ((matrixGtTop ρ fun i => X (.inl i)).xGtCols (matrixGtTop ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (subA φ v (fun i => t (.inl i)) J) (fromCols (evalEqZero_3 w (fun i => t (.inr i)) J) 0) 0
          (subA φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine submodSystemSubEq d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (smSMon.word _ J) (fun x => ?_) ?_
  · refine inlIff_6.trans (Sum.forall.trans (dirIffInl.trans ?_).symm)
    exact and_congr (inlIff_6 (X := fun i => X (.inl i))) (inlIff_6 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [subA, evalEqZero_3, detNeZero2, single2, matrixEq_384]
end WordFromColsTheory
end APF
end
end

/- P.M12190 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 证明 expAux_19 u ϑ 为正。 -/
theorem valuePos_42 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := WordFromColsTheory.expPos_2 u ϑ
/-- 给出 |Real.log (expAux_19 u ϑ) - ϑ * u| 的上界。 -/
theorem logBound_154 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  WordFromColsTheory.logBound_138 hu ϑ
/-- 将 m、S 等组织成一组数据。 -/
structure SubMatrixWordWordData (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.StepGen (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))
namespace SubMatrixWordWordData
open AGG WordFromColsTheory
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
/-- 要求存在满足指数函数条件的 g。 -/
def Le (l' l : SubMatrixWordWordData A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SMS.Sub.comap (l'.t J - l.t J * g J) ⊥
/-- 化简后得到有限类型的基数的等式。 -/
private theorem cardGt2 (l : SubMatrixWordWordData A σ) : WordFromColsTheory.SmSmH2 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, WordFromColsTheory.SmSmH2] using l.rank
/-- 给出 eval2 的逐点定义。 -/
private abbrev eval2 (l : SubMatrixWordWordData A σ) : smSMon A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.cardGt2⟩
/-- 给出 Le l' l 的充要条件。 -/
private theorem aevalEqIff_2 {l' l : SubMatrixWordWordData A σ} : Le l' l ↔ MatrixFilterCond 0 l'.eval2 l'.t l.eval2 l.t := by
  refine exists_congr fun g => and_congr (by simp only [FilterExpCond, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [SMS.Sub.comapSmIff]
  simp only [SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
/-- 选取 c 使 FilterExpCond σ c l.t。 -/
private theorem existsNormImp (l : SubMatrixWordWordData A σ) : ∃ c, FilterExpCond σ c l.t := l.norm.imp fun _ => filterUpwardsLamBound
/-- 证明 Le l l。 -/
theorem Le.reflA (l : SubMatrixWordWordData A σ) : Le l l := aevalEqIff_2.2 (.reflA _ _)
/-- 逐步推得 Le l₁ l₃。 -/
theorem Le.trans {l₁ l₂ l₃ : SubMatrixWordWordData A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  aevalEqIff_2.2 ((aevalEqIff_2.1 h).trans (aevalEqIff_2.1 h'))
/-- 为类型推断提供 Preorder 实例。 -/
instance : Preorder (SubMatrixWordWordData A σ) where
  le := Le
  le_refl := Le.reflA
  le_trans _ _ _ := Le.trans
/-- 构造满足指数函数条件的 c。 -/
theorem existsFilterSubmatrix {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      StepLog2 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ hJA k _ => hJA k _
/-- 给出 srMap 的逐点定义。 -/
def srMap {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.StepGen (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) : SubMatrixWordWordData A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => reindexSp (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => sub16 _ (word J), rank, existsFilterSubmatrix norm⟩
/-- 选取 c 使 (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J。 -/
theorem filterLeMul2 (σ : UltrafilterFilterAtTopExpNonnegData) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := kGt σ _
/-- 构造满足指数函数条件的 c。 -/
theorem existsFilterMatrix (σ : UltrafilterFilterAtTopExpNonnegData) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
/-- 给出 midFldGt 的逐点定义。 -/
def midFldGt (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : SubMatrixWordWordData A σ :=
  srMap (ι := fun _ => Unit) S (fun _ => 1) h (filterLeMul2 σ) (existsFilterMatrix σ)
/-- 以 midFldGt (fun _ => ⊤) fun _ => sub24 定义此量。 -/
def o : SubMatrixWordWordData A σ := midFldGt (fun _ => ⊤) fun _ => sub24
/-- 构造满足指数函数条件的 c。 -/
theorem existsFilterExp (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (expAux_19 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.existsNormImp
  ⟨_, h.smul (expGt_9 σ ϑ) 1 one_pos⟩
/-- 给出 mvPPoly2 的逐点定义。 -/
def mvPPoly2 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, l.S, fun J => expAux_19 (σ.u J) ϑ • l.t J, l.word, l.rank, existsFilterExp ϑ l⟩
/-- 给出 valStrictBd 的逐点定义。 -/
def valStrictBd (g : ℕ → renamingGroup MAI) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => actApp _ (l.word J), l.rank, l.norm⟩
/-- 要求存在 φ 使 mvPPoly2 (-φ) o ≤ l。 -/
def WordCond (l : SubMatrixWordWordData A σ) : Prop := ∃ φ, mvPPoly2 (-φ) o ≤ l
/-- 逐步推得关于矩阵的断言。 -/
private theorem aevalEqTop_2 (φ : ℝ) :
    MatrixFilterCond 0 (mvPPoly2 (-φ) (o : SubMatrixWordWordData A σ)).eval2 (mvPPoly2 (-φ) o).t (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) :=
  .ofForall (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SMS.Sub.xMemSub _, by
    rw [arithmeticActionEq_34]
    exact (actE _ _ x).trans (congrArg _ ((arAct18 _ _ _ x).trans (arEqEval _)))⟩
/-- 逐步推得关于矩阵的断言。 -/
private theorem topAevalEq (φ : ℝ) :
    MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) (mvPPoly2 (-φ) (o : SubMatrixWordWordData A σ)).eval2 (mvPPoly2 (-φ) o).t :=
  .ofForall (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SMS.Sub.xMemSub _, arAct10 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [arithmeticActionEq_34]
      refine ((actE _ _ _).trans (congrArg _ ((arAct18 _ _ _ _).trans ?_))).symm
      exact arEqEval (R := ℚ) x⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
/-- 根据条件分段定义 sub87。 -/
def sub87 (ρ : Type) [Fintype ρ] (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  dirSp (⨅ i, ((l i).S J).comap fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
/-- 给出 matrixAux_418 的逐点定义。 -/
def matrixAux_418 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (expAux_19 (σ.u J) (-φ) • 1)
variable (d : ArakDeg A)
/-- 给出 r 的逐点定义。 -/
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℝ :=
  Fintype.card ρ * φ + ultralimit σ.𝒰 fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J
/-- 证明 A.StepGen (sub87 ρ l J)。 -/
theorem wordAux_4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.StepGen (sub87 ρ l J) :=
  smsSubmodules (smsSub fun i => comapSmSub _ ((l i).word J)) sub24
/-- 给出 integralEqAevalEq 的逐点定义。 -/
private abbrev integralEqAevalEq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℕ → ℝ :=
  intE d (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)
/-- 利用外延性证明左端表达式等于 integralEqAevalEq d φ v l J。 -/
private theorem matrixEq_554 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) = integralEqAevalEq d φ v l J := by
  have : sub87 ρ l J = (matrixGtTop ρ fun i => (l i).eval2).S J := by
    refine congrArg (dirSp · ⊤) (iInf_congr fun i => congrArg (SMS.Sub.comap · _) ?_)
    ext a p
    simp [selA]
  rw [this]
  rfl
/-- 逐步推得极限的等式。 -/
private theorem tendstoGtCard_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => integralEqAevalEq d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).existsNormImp
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, matrixEq_554]
  exact tendstoGtIntegralEq_3 d (topMatrix_4 φ v) (topMatrix_3 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
/-- 给出 r d φ' v' l' 的上界。 -/
private theorem heightBound_7 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → SubMatrixWordWordData A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → SubMatrixWordWordData A σ} (h : MatrixFilterCond a (matrixGtTop ρ fun i => (l' i).eval2) (subA φ' v' fun i => (l' i).t)
      (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.limBd d (fullAux_3 φ' v') (tendstoGtCard_2 d φ' v' l') (tendstoGtCard_2 d φ v l)]
/-- 化简后得到极限的等式。 -/
theorem tendstoGtMatrix_9 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [matrixEq_554] using tendstoGtCard_2 d φ v l
/-- 求出 r d φ v (fun i => valStrictBd g (l i)) 的等价表达式。 -/
theorem actAppGt (g : ℕ → renamingGroup MAI) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v (fun i => valStrictBd g (l i)) = r d φ v l := by
  have sub : ∀ J, sub87 ρ (fun i => valStrictBd g (l i)) J = (A.act.hom (g J)).app _ (sub87 ρ l J) := fun J => by
    rw [sub87, sub87, SMS.Hom.app9, SMS.Hom.appEqTop, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (dirSp · ⊤) (((A.act.hom (g J)).appEqInf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).app_comap _ _
  refine congrArg (_ + ultralimit σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.actEq_9 (g J) (wordAux_4 l J) _
end Family
/-- 化简后得到极限的等式。 -/
theorem tendstoGtMul {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendstoGt_13 (f := fun _ => 0) (fun ε hε => ?_) (SmSmH2.filterCondGtZero h) (by simp)
  filter_upwards [cLeMul σ 0 hε] with J hJA using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (valNonneg22 _)) hJA
/-- 证明关于矩阵的断言。 -/
private theorem aevalEq_293 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCond ϑ (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t l.eval2 l.t :=
  .squareAlt (X := l.eval2) (expGt_9 σ ϑ) fun _ => rfl
/-- 证明关于矩阵的断言。 -/
private theorem aevalEq_413 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCond (-ϑ) l.eval2 l.t (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t :=
  .squareAlt (X := l.eval2) (expGt_7 σ ϑ) fun _ => (inv_smul_smul₀ (valuePos_42 _ _).ne' _).symm
variable (d : ArakDeg A)
/-- 证明关于矩阵的断言。 -/
theorem monotone6 (ϑ : ℝ) : Monotone (mvPPoly2 ϑ : SubMatrixWordWordData A σ → SubMatrixWordWordData A σ) :=
  fun _ _ h => aevalEqIff_2.2 ((aevalEqIff_2.1 h).smul _)
/-- 用线性估计证明和的比较关系。 -/
theorem addBd27 (ϑ sumSubtypeAddSumSubtype : ℝ) (l : SubMatrixWordWordData A σ) : mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) ≤ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ∧ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ≤ mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) :=
  ⟨aevalEqIff_2.2 ((((aevalEq_293 sumSubtypeAddSumSubtype _).trans' (aevalEq_293 ϑ l)).trans' (aevalEq_413 (ϑ + sumSubtypeAddSumSubtype) l)).mono (by linarith)),
    aevalEqIff_2.2 ((((aevalEq_293 (ϑ + sumSubtypeAddSumSubtype) l).trans' (aevalEq_413 ϑ l)).trans' (aevalEq_413 sumSubtypeAddSumSubtype _)).mono (by linarith))⟩
/-- 证明 mvPPoly2 0 l ≤ l。 -/
theorem lBd (l : SubMatrixWordWordData A σ) : mvPPoly2 0 l ≤ l := aevalEqIff_2.2 (aevalEq_293 0 l)
/-- 证明 l ≤ mvPPoly2 ϑ l。 -/
theorem lBd2 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : SubMatrixWordWordData A σ) : l ≤ mvPPoly2 ϑ l := aevalEqIff_2.2 ((aevalEq_413 ϑ l).mono (neg_nonpos.2 h))
/-- 用线性估计证明 r d φ v l = 0。 -/
private theorem valueEqZero_546 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → SubMatrixWordWordData A σ}
    (h : ∀ i, FilterExpCond σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendstoGtCard_2 d φ v l
  have h₁ := (topMatrix_4 φ v).limBd d (fullTop φ) (tendstoGtIntegralEq_2 d φ) lim
  have h₂ := (topMatrix_3 (X := fun i => (l i).eval2) v h (neg_neg φ).le).limBd d (fullAux_3 φ v) lim
    (tendstoGtIntegralEq_2 d _)
  linarith
/-- 证明 r d φ v l = 0。 -/
theorem valEqZero86 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v l = 0 := valueEqZero_546 d v isEmptyElim
/-- 用线性估计证明左端表达式等于 r d φ v l + Fintype.card ρ * (φ' - φ)。 -/
theorem matEqCard3 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPPoly2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := fromColsGtInl (X := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).eval2)
    (t := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).t) h v (fun _ => aevalEqTop_2 φ) fun _ => topAevalEq φ
  linarith [heightBound_7 d (l := l) h₁, heightBound_7 d (l' := l) h₂]
/-- 求出 r d (φ - ϑ) v (fun i => mvPPoly2 ϑ (l i)) 的等价表达式。 -/
theorem subE32 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d (φ - ϑ) v (fun i => mvPPoly2 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := heightBound_7 d (l := l) (l' := fun i => mvPPoly2 ϑ (l i)) (matrixGtTopMatrix (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_293 ϑ (l i)) (by linarith))
  have h₂ := heightBound_7 d (l := fun i => mvPPoly2 ϑ (l i)) (l' := l) (matrixGtTopMatrix (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_413 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
/-- 利用外延性证明左端表达式等于 r d φ v l + r d φ v' l'。 -/
theorem matEqAdd7 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, integralEqAevalEq d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J := by
    intro J
    refine (integralEqEq_16 d _ φ v 0 v' J).trans (.trans (congrArg (d.ratDefect _) ?_)
      (d.matEqAdd5 (smSMon.word _ J) (smSMon.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendstoGtCard_2 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))]
/-- 化简后得到 r d φ (v * q) l' ≤ r d φ v l。 -/
theorem mulBd37 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using heightBound_7 d (matrixGtTopMatrix (φ := φ) (φ' := φ) v q (fun i i' hq => aevalEqIff_2.1 (h i i' hq)) (sub_self φ).le)
/-- 给出 r d φ v l + r d φ v' l' 的上界。 -/
theorem addLeMat3 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have triA : FilterCond_4 σ (fun J => integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J)
      (integralEqAevalEq d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [integralEqAevalEq, integralEqAevalEq, integralEqAevalEq, funext (integralEqEq_16 d _ φ v w v')]
    exact integralEqGt d _ (fullAux_3 φ v) (fullAux_3 φ v')
  have := triA.limBd (by simpa only [add_div] using (tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))
    (tendstoGtCard_2 d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
/-- 用反证法证明 r d φ (p * v) l ≤ r d φ v l。 -/
theorem mulBd36 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → SubMatrixWordWordData A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := addLeMat3 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := mulBd37 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (filterCondIntegralEq d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).limBd
    (tendstoGtCard_2 d φ _ l) (tendstoGtCard_2 d φ _ l)
  have h₄ := mulBd37 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := matEqAdd7 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [valEqZero86 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
/-- 证明极限的等式。 -/
theorem tendstoGtBot (l : SubMatrixWordWordData A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.existsNormImp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (valueEqZero_546 d _ fun _ => hc.mono (le_neg.1 hφ)).symm
/-- 给出 liEqInl 的逐点定义。 -/
def liEqInl (σ : UltrafilterFilterAtTopExpNonnegData) : PreShift (SubMatrixWordWordData A σ) where
  o := o
  sh := mvPPoly2
  monotone6 := monotone6
  addBd27 := addBd27
  lBd := lBd
  lBd2 := lBd2
  r φ := fun v l => r d φ v l
  valEqZero86 := valEqZero86 d
  matEqCard3 := matEqCard3 d
  subE32 := subE32 d
  matEqAdd7 := matEqAdd7 d
  mulBd37 := mulBd37 d
  mulBd36 := mulBd36 d
  addLeMat3 := addLeMat3 d
  tendstoGtBot := tendstoGtBot d
variable {d} (R : (liEqInl d σ).Real)
/-- 选取 a 使 a.app g (R.U l) = R.U (valStrictBd g l)。 -/
theorem subEqApp : ∃ a : R.C.Action (ℕ → renamingGroup MAI), ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l) := by
  refine R.subEqApp valStrictBd (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => actAppGt d g φ
  · simp only [valStrictBd, Pi.one_apply, A.act.one]
  · simp only [valStrictBd, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [liEqInl, valStrictBd, o, midFldGt, srMap]
    congr
    exact funext fun J => ((A.act.hom (g J)).app_map _ _).trans (congrArg _ (A.act.hom (g J)).appEqTop)
/-- 选取 φ 使 mvPPoly2 (-φ) o ≤ l。 -/
private theorem WordCond.topBound_14 {l : SubMatrixWordWordData A σ} (h : l.WordCond) :
    ∃ φ, mvPPoly2 (-φ) o ≤ l ∧ MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) l.eval2 l.t :=
  h.imp fun φ hφ => ⟨hφ, (topAevalEq φ).trans (aevalEqIff_2.1 hφ)⟩
/-- 证明 ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤。 -/
theorem WordCond.subEqTop_9 {l : SubMatrixWordWordData A σ} (h : l.WordCond) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.topBound_14
  hφ.smMem2 (fullTop φ)
/-- 利用外延性证明 R.U l ∈ R.C.L Unit 等条件。 -/
theorem WordCond.U {l : SubMatrixWordWordData A σ} (h : l.WordCond) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale (-φ) R.C.o) ∧
    Tendsto (fun J => d.ratDefect (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.topBound_14
  obtain ⟨c, hc⟩ := l.existsNormImp
  have hMemEq : R.C.o ∈ R.C.C Unit := R.unitA ▸ R.mem _
  have hWord_2 : ∀ ψ, R.U (mvPPoly2 (-ψ) o) = R.C.scale ψ R.C.o := fun ψ => by
    rw [← R.unitA]
    exact (R.hEq6 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.scale φ R.C.o ≤ R.U l := hWord_2 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.scale (-c) R.C.o :=
    hWord_2 (-c) ▸ R.mono (aevalEqIff_2.2 ((hc.topMatrix (X := l.eval2)).trans (topAevalEq (-c))))
  have shift13 : R.C.subA φ (R.U l) = R.U l := by rwa [CSys.subA, CSys.nId, sup_eq_left]
  refine ⟨shift13 ▸ R.C.sup_scale_mem_L φ _ (R.mem l), ⟨max φ c, (CSys.subNonnegLe (le_max_left _ _) hMemEq).trans low,
    high.trans (CSys.subNonnegLe (neg_le_neg (le_max_right _ _)) hMemEq)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : SMS.Sub.isUnitGtElim v (fun _ => R.U l) = R.U l := by
    rw [SMS.Sub.isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
    exact SMS.Sub.matEqS (R.U l)
  have one : ∀ J, single2 (X := l.eval2) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [single2, v]
  have up := (MatrixFilterCond.ofeqA fun J => (one J).symm).trans
    (singleEq_46 (X := fun _ => l.eval2) (t := fun _ => l.t) φ v ())
  have down := matGt10 (X := fun _ => l.eval2) (t := fun _ => l.t) (v := v) (fun _ => .ofeqA one) floor
  rw [← shift13, ← span, R.value]
  exact tendstoGt_13 (down.integralEq_7 d (fullAux_3 φ v)) (up.integralEq_7 d (floor.smMem2 (fullTop φ)))
    (tendstoGtCard_2 d φ v fun _ => l)
end SubMatrixWordWordData
end APF
end
end

/- P.M14304 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 证明 σ.u J 为正。 -/
theorem UltrafilterFilterAtTopExpNonnegData.atTopA (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoGtHyperfilter.eventually_gt_atTop 0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
/-- 逐点验证 x ∈ (reindexSp e S).1 ↔ x ∘ e ∈ S.1。 -/
theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSp e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, APF.arAct A.M.W (reindexMat ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [arEqSum, reindexMat, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩
/-- 利用外延性证明 d.ratDefect S' t' = d.ratDefect S t。 -/
theorem submodSystemSubEq (d : ArakDeg A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.StepGen S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.ratDefect S' t' = d.ratDefect S t := by
  have h₁ : S' = reindexSp e S := SMS.Sub.ext fun x => (hm x).trans iffSub.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl κ) hS]
/-- 要求 APF.arAct A.M.W g x ∈ S.1 等条件。 -/
def NullH (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, APF.arAct A.M.W g x ∈ S.1 ∧ APF.arAct A.M.W t' x = APF.arAct A.M.W t (APF.arAct A.M.W g x)
variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}
/-- 改写后证明积的等价条件。 -/
theorem nullCondIffSub {g : Matrix ι ι' ℚ} : NullH g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SMS.Sub.comap (t' - t * g) ⊥ := by
  rw [SMS.Sub.comapSmIff]
  simp only [NullH, SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
/-- 逐点验证NullH的等价条件。 -/
theorem nullCondIff_2 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    NullH g (reindexSp e S') (t'.submatrix id e.symm) S t ↔ NullH (g.submatrix id e) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx
/-- 化简后得到NullH的等价条件。 -/
theorem nullCondIff_3 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    NullH g S' t' (reindexSp e S) (t.submatrix id e.symm) ↔ NullH (g.submatrix e id) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm
section BelowA
variable {ι ι' κ κ' : ℕ → Type}
/-- 要求满足 StepLog2 (g J) (Real.exp (ε * σ.u J))。 -/
def MatDer (σ : UltrafilterFilterAtTopExpNonnegData) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))
/-- 证明 MatDer σ g。 -/
theorem filterUpwardsAtTop {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : MatDer σ g := by
  intro ε hε
  filter_upwards [σ.atTopA] with J hJA k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))
/-- 分情况证明 MatDer σ fun J => selA ℚ (f J)。 -/
theorem selGt (f : ∀ J, ι J → ι' J) : MatDer σ fun J => selA ℚ (f J) :=
  filterUpwardsAtTop fun J k i => by unfold selA; split_ifs <;> simp
/-- 化简后得到矩阵的等式。 -/
theorem matrixGt_11 : MatDer σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := filterUpwardsAtTop fun J k i => by simp
/-- 化简后得到 MatDer σ fun J => -g J。 -/
theorem MatDer.exAlgClos {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) : MatDer σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J hJA k i => by simpa using hJA k i
/-- 证明矩阵的等式。 -/
theorem MatDer.matrixGt_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : MatDer σ g)
    (h' : MatDer σ g') : MatDer σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J hJA hJ' k i
  cases k with
  | inl k => exact hJA k i
  | inr k => exact hJ' k i
/-- 证明MatDer的等式。 -/
theorem MatDer.submatrixGt {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : MatDer σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ hJA _ _ => hJA _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]
/-- 要求存在 g 使 Matrix (ι J) (ι' J) ℚ, MatDer σ g。 -/
def BelowA (σ : UltrafilterFilterAtTopExpNonnegData) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, MatDer σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), NullH (g J) (S' J) (t' J) (S J) (t J)
/-- 化简后得到 l' ≤ l ↔ BelowA σ l'.S l'.t l.S l.t。 -/
theorem belowIff_5 {l' l : SubMatrixWordWordData A σ} : l' ≤ l ↔ BelowA σ l'.S l'.t l.S l.t := by
  simp only [BelowA, nullCondIffSub]
  rfl
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}
/-- 化简后得到BelowA的等价条件。 -/
theorem belowIff_6 (e : ∀ J, ι' J ≃ κ' J) :
    BelowA σ (fun J => reindexSp (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun _ => id) fun J => e J, h.mono fun J => (nullCondIff_2 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun _ => id) fun J => (e J).symm, h.mono fun J hJA => (nullCondIff_2 (e J)).2 ?_⟩
    simpa using hJA
/-- 化简后得到BelowA的等价条件。 -/
theorem belowIff_9 (e : ∀ J, ι J ≃ κ J) :
    BelowA σ S' t' (fun J => reindexSp (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun J => e J) fun _ => id, h.mono fun J => (nullCondIff_3 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun J => (e J).symm) fun _ => id, h.mono fun J hJA => (nullCondIff_3 (e J)).2 ?_⟩
    simpa using hJA
/-- 逐步推得srMap的等价条件。 -/
theorem belowIff_3 {w r n} {l : SubMatrixWordWordData A σ} : srMap S t w r n ≤ l ↔ BelowA σ S t l.S l.t :=
  belowIff_5.trans (belowIff_6 _)
/-- 逐步推得l的等价条件。 -/
theorem belowIff_7 {w r n} {l : SubMatrixWordWordData A σ} : l ≤ srMap S t w r n ↔ BelowA σ l.S l.t S t :=
  belowIff_5.trans (belowIff_9 _)
/-- 逐步推得矩阵的等价条件。 -/
theorem belowIff_4 {w r n w' r' n'} : (srMap S' t' w' r' n' : SubMatrixWordWordData A σ) ≤ srMap S t w r n ↔ BelowA σ S' t' S t :=
  belowIff_3.trans (belowIff_9 _)
/-- 逐步推得mvPPoly2的等价条件。 -/
theorem belowIff {φ : ℝ} {l : SubMatrixWordWordData A σ} : mvPPoly2 (-φ) o ≤ l ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => expAux_19 (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)
/-- 逐步推得矩阵的等价条件。 -/
theorem belowIff_2 {φ : ℝ} {w r n} : mvPPoly2 (-φ) o ≤ (srMap S t w r n : SubMatrixWordWordData A σ) ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) S t :=
  belowIff.trans (belowIff_9 _)
/-- 证明左端表达式等于 d.ratDefect (S J) (t J)。 -/
theorem equivFinEquivEq (d : ArakDeg A) {w r n} (J : ℕ) :
    d.ratDefect ((srMap S t w r n : SubMatrixWordWordData A σ).S J) ((srMap S t w r n : SubMatrixWordWordData A σ).t J) = d.ratDefect (S J) (t J) :=
  d.submatId6 (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end BelowA
section Window
variable {κ : Type} [Fintype κ]
/-- 逐点验证x的等价条件。 -/
theorem inlIff4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) (x) :
    x ∈ (sub87 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [sub87, SMS.Sub.dirIffInl, ← Finset.inf_univ_eq_iInf, and_iff_left (SMS.Sub.xMemSub _)]
  refine (SMS.Sub.infIff (M := A.M.toSMS)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SMS.Sub.sysActIff.trans ?_
  congr! 1
  funext a
  simp [APF.arAct]
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 改写后证明极限的等式。 -/
theorem tendstoGtMatrix_20 (φ : ℝ) (l : κ → SubMatrixWordWordData A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SMS.Sub.isUnitGtElim (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => SMS.Sub.matEqS (R.U (l i)) ▸ congrArg (SMS.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendstoGtMatrix_9 d φ _ l).congr fun J => ?_
  congr 1
  refine (submodSystemSubEq d ((e J).sumCongr (Equiv.refl Unit)) (wordAux_4 l J) (fun x => ?_) ?_).symm
  · rw [inlIff4, SMS.Sub.dirIffInl, and_iff_left (SMS.Sub.xMemSub _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixAux_418, ht, Matrix.fromCols]
/-- 逐点验证极限的等式。 -/
theorem tendstoGtMatrix_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U (srMap S t w r n))))) := by
  have h := tendstoGtMatrix_20 R φ (fun _ : Unit => srMap S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ iffSub.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm
/-- 改写后证明极限的等式。 -/
theorem tendstoGtMatrix_11 (φ : ℝ) (l l' : SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.ratDefect (dirSp (dirSp (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendstoGtMatrix_20 R φ (fun b => cond b l l') e (fun J => dirSp (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window
end SubMatrixWordWordData
end APF
end
end

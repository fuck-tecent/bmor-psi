import Conjectures.Goldbach.AlreadSlopeTwo.ImageEstimates2
import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates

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

/-! 在各个素数处比较子模与其像的秩，用行列式和互素条件估计局部次数的损失。 -/

section -- P.M04220
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 要求 RelMatrixSubMixedEmbeddingData A.B 等条件。 -/ def ArFm28 (A : SmMask) : Prop := RelMatrixSubMixedEmbeddingData A.B ∧ MatrixSubCond_2 A.dg
/-- 用对数定义 degLog。 -/ def degLog (A : SmMask) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.grpPrimes q S n
/-- 用维数定义 logFinrank_10。 -/ def logFinrank_10 (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * logFinrank_6 F + 2 * (lamBinEnt m + m * (1 + Real.log (Module.finrank ℚ F)))
/-- 用存在条件刻画与和有关的性质。 -/ def ArithAllDegreesFormCond_45 {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop := ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m
/-- 要求存在 m 使 ¬ ℓ ∣ m。 -/ def ArithAllDegreesFormCond_72 {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u
/-- 要求存在满足矩阵条件的 t、t'。 -/ def IsCoprimeMatrixCond : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ BinFm.monomialRow (s, Q) e = BinFm.monomialRow ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * BinFm.linMat Q (-s) e = BinFm.linMat (1 : R) 0 e * t e
/-- 要求存在满足矩阵条件的 r。 -/ def MatrixCond_38 : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r : Matrix (Fin e) (Fin (e + 1)) R,
  r * BinFm.linMat Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e, r i j = s ^ a * Q ^ (e - 1 - a)
/-- 规定 A.logAux_2 q n y 的等价表达式。 -/
def PrimesIntegralEqCond_7 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ), (A.natNeEval2 q).intE n = 0 → A.IsFinGenerated y →
  BinFm.IntStep y R → A.logAux_2 q n y = -∑ j ∈ Finset.range (2 * R), degLog A q n (y.step ((R : ℝ) - j))
/-- 要求以 degLog A q n (E.sections (2 * E.sumR)) 为上界。 -/
def PrimesIntegralEqCond_6 : Prop := ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (q : Nat.Primes) (n : A.X q), (A.natNeEval2 q).intE n = 0 →
  ∑ v, -A.logAux_2 q n (E.z v) - 720 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ degLog A q n (E.sections (2 * E.sumR))
/-- 规定共轭绝对值所需满足的全称条件。 -/ def PrimesSubCond_22 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (s : A.psIdl) (Q e : ℕ) (S : A.M.Sub (Fin e)), ArFm28 A →
  A.B.IsStable q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toGsGeo.StepGen S →
  degLog A q n (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    degLog A q n S - FMS.rank S * Real.log Q + logFinrank_10 A.F (2 * e + 1) e
/-- 规定共轭绝对值所需满足的全称条件。 -/ def PrimesSubCond_21 : Prop := ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (s : A.psIdl) (Q j : ℕ) (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), ArFm28 A → A.B.IsStable q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q →
  A.B.toGsGeo.StepGen S → q ∉ 𝔓 → let t := BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)
  degLog A q n S - degLog A q n (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)) -
      degLog A q n (S.map (mvPolyFractionRing t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.relGrpOver_4 ℓ t S).toReal ≤
    j * Real.log Q * FMS.rank (S.map (mvPolyFractionRing t) : A.M.Sub Unit) + logFinrank_10 A.F (j + 2) 1
/-- 给出 subAux_103 的逐点定义。 -/ def subAux_103 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ) : (A.natNeEval2 ℓ).T.toSMS.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.grpOver ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natNeEval2 ℓ).T.o
/-- 规定素进赋值所需满足的全称条件。 -/ def PrimesSubCond_17 : Prop := ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ) (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (FMS.rank U - FMS.rank (Z i)) 0) ≤ (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (subAux_103 A ℓ a Z r)
/-- 规定矩阵所需满足的全称条件。 -/ def PrimesSubCond_8 : Prop := ∀ (A : SmMask) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.psIdl) (Y : Fin k → (A.natNeEval2 ℓ).T.toSMS.Sub Unit)
  (X : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.natNeEval2 ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (Y v) ≤ (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) X
/-- 规定素数所需满足的全称条件。 -/ def PrimesStepCond_2 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.MvPBall k R H N z) (ℓ : Nat.Primes) (s a : A.psIdl) (Q e : ℕ) (v : Fin k),
  ArithAllDegreesFormCond_72 ℓ a (s - N v * Q) → A.B.op ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) e) (A.B.grpOver ℓ (C.E.sections e)) ≤
    subAux_103 A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)
/-- 用存在条件刻画与素进赋值有关的性质。 -/ def NumFieldPairwiseCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ), (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧ (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F), (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ ArithAllDegreesFormCond_72 ℓ (a ℓ v) (u v)) ∧ (∀ ℓ : Nat.Primes, Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      logNorm (u v) - k * X ≤ x ∧ x ≤ logNorm (u v)
/-- 规定半径所需满足的全称条件。 -/ def RangeMaxCond : Prop := ∀ (A : SmMask) (y z : A.M.F) (R' R : ℕ), BinFm.IntStep y R' → BinFm.IntStep z R →
  (R' + y.mom1) * (R - z.mom1) - radius y.negShift * radius z.negShift ≤ ∑ j ∈ Finset.range (2 * R'), ∑ i ∈ Finset.range (2 * R),
    max (FMS.rank (y.step ((R' : ℝ) - j)) - FMS.rank (z.step ((R : ℝ) - i))) 0
/-- 要求 A.IsFinGenerated (arFm2 C s Q) 等条件。 -/
def SubmodSystemSubCond_3 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.MvPBall k R H N z) (s : A.psIdl) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
  A.IsFinGenerated (arFm2 C s Q) ∧ BinFm.IntStep (arFm2 C s Q) (k * R) ∧ (arFm2 C s Q).mom1 = ∑ v, (z v).mom1 ∧
  (∀ j : ℕ, C.E.sections (j + 1) ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) j)) ∧
    (C.E.sections (j + 1)).map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) = (arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (FMS.rank (C.E.sections j) - j * FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    radius (arFm2 C s Q) ^ 2 - (k * R : ℝ) ^ 2
/-- 要求存在满足对数条件的 𝔓。 -/
def IsCoprimePrimesCond : Prop := ∀ (A : SmMask) {k R H N z} (C : A.MvPBall k R H N z) (s : A.psIdl) (Q : ℕ), ArFm28 A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ), (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, logNorm (s - (N v : A.psIdl) * (Q : A.psIdl)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤ logNorm (s - (N v : A.psIdl) * (Q : A.psIdl))) ∧
    ∑ v, x v * ((k * R + (arFm2 C s Q).mom1) * (R - (z v).mom1) - radius (arFm2 C s Q).negShift * radius (z v).negShift) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal
/-- 要求存在 f 使 A.BelowA f g。 -/ def PrimesBelowCond_2 : Prop := ∀ (A : SmMask) {k R H N z} (C : A.MvPBall k R H N z), ∃ (f : A.PrA → ℝ) (g : Nat.Primes → ℝ),
  A.BelowA f g ∧ PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 2000 k R H)) ∧
  ∀ (P : A.PrA) (s : A.psIdl) (Q : ℕ) (σ : WittVectorSubfieldCarrier P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : WittVectorSubfieldCarrier P.1) → Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.reduceFil P (arFm2 C s Q))
      (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 σ)) ^ 2 ≤ 4 * (k * R) * f P
/-- 要求满足 PrimesSubCond_22。 -/ def MatrixCondCond_9 : Prop := IsCoprimeMatrixCond → MatrixCond_38 → PrimesSubCond_22
/-- 要求满足 PrimesSubCond_21。 -/ def ArithAllDegreesFormCond_73 : Prop := IsCoprimeMatrixCond → PrimesSubCond_21
/-- 要求满足 IsCoprimePrimesCond。 -/
def ArithAllDegreesFormCond_74 : Prop := PrimesSubCond_17 → PrimesSubCond_8 → PrimesStepCond_2 → NumFieldPairwiseCond → RangeMaxCond → SubmodSystemSubCond_3 →
  IsCoprimePrimesCond
/-- 要求满足 FinSupportMonomMvPolyData A 2000。 -/
def ArithAllDegreesFormCond_65 : Prop := PrimesIntegralEqCond_7 → PrimesIntegralEqCond_6 → PrimesSubCond_22 → PrimesSubCond_21 → SubmodSystemSubCond_3 →
  IsCoprimePrimesCond → PrimesBelowCond_2 → ∀ A : SmMask, ArFm28 A → FinSupportMonomMvPolyData A 2000
/-- 由 A₀ 推出 NumFieldCond_14。 -/ theorem frobBGt (h : NumFieldCond_23) (bGt : ∀ A : SmMask, ArFm28 A → FinSupportMonomMvPolyData A 2000) : NumFieldCond_14 :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, bGt _ ⟨h₁, h₂⟩⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M39846
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace ArithAllDegreesFormCond_65
/-- 逐步推得 ¬ (p : ℤ) ∣ Algebra.norm ℤ u。 -/ theorem normDivisibility_2 {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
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
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx
/-- 用线性估计证明 Q / 2 ≤ w (s - c) 等条件。 -/ theorem subLeLog_4 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ} {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) : Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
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
/-- 用反证法证明对数的比较关系。 -/ theorem logBound_309 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ logNorm (s - (c : 𝓞 F)) ∧ logNorm (s - (c : 𝓞 F)) ≤ Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w ((s : F) - c) ^ w.mult := by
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
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤ (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← hpowA]
    gcongr with w
    linarith [(hb w).2]
  unfold logNorm Arithmetic.intHt
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
/-- 证明 radius y ≤ R。 -/ theorem filterLeB {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y ≤ R :=
  (suppMonomialIff.2 hy).exComputableCase.filterLeB R.cast_nonneg A.eNNRealLeMetric.le
/-- 逐步推得 radius y.negShift ≤ R。 -/ theorem rBd2 {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y.negShift ≤ R :=
  (L2F.rBd2 (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)
/-- 逐步推得 |y.mom1| ≤ R。 -/ theorem rBd5 {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : |y.mom1| ≤ R :=
  (L2F.sqEqNonnegLe (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)
/-- 给出 -∑ v, x v * M v 的上界。 -/ theorem sumBound_129 {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L) (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith
/-- 逐步推得维数的比较关系。 -/ theorem logBd9 (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), logFinrank_10 F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K), logFinrank_10 F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * lamBinEnt (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with starAux_9
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have hmgAux : 0 ≤ lamBinEnt (4 * K + 1) := by
    unfold lamBinEnt
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), logFinrank_10 F (j + 2) 1 + logFinrank_10 F (2 * j + 1) j ≤ 30 * K * l ^ 2 + 4 * lamBinEnt (4 * K + 1) := fun j hj => by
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
/-- 给出 (K : ℝ) * lamBinEnt (4 * K + 1) 的上界。 -/ theorem addLeLog_17 (K : ℕ) : (K : ℝ) * lamBinEnt (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEnt (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [lamBinEnt, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith
/-- 用反证法证明关于互素性的断言。 -/ theorem isCoprime2 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ} (hq : q.Prime)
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
/-- 改写后证明 A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥。 -/ theorem subEqBot (A : SmMask) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] : A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm
end ArithAllDegreesFormCond_65
open ArithAllDegreesFormCond_65 in
/-- 逐步推得条件 ArithAllDegreesFormCond_65。 -/ theorem cardCond_21 : ArithAllDegreesFormCond_65 := by
  intro hclosedAux midAux_2 hDiv hVolumeBound cardCond htraceAux hRed A hA
  refine ⟨fun C s Q hs hQ => ⟨(cardCond A C s Q hs hQ).1, (cardCond A C s Q hs hQ).2.1⟩, ?_, fun C => hRed A C⟩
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
  have injectiveWord : ∀ e, A.B.toGsGeo.StepGen (C.E.sections e) := fun e => (C.E.submSys2 (fun v => (C.E.fin v).2) e e).2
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
  have step : ∀ j : ℕ, -degLog A q n ((arFm2 C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤ degLog A q n (C.E.sections j) - degLog A q n (C.E.sections (j + 1)) -
      Real.log Q * (FMS.rank (C.E.sections j) - j * FMS.rank ((arFm2 C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal +
      (logFinrank_10 A.F (j + 2) 1 + logFinrank_10 A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := natBd j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at A1
  have addLeMultiplicative : ∑ j ∈ Finset.range (2 * (k * R)), degLog A q n (C.E.sections j) -
      ∑ j ∈ Finset.range (2 * (k * R)), degLog A q n (C.E.sections (j + 1)) = degLog A q n (C.E.sections 0) - degLog A q n (C.E.sections (2 * (k * R))) := by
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
  have hM : ∀ v, |(k * R + f.mom1) * (R - (z v).mom1) - radius f.negShift * radius (z v).negShift| ≤ 5 * (k * R) * R := fun v => by
    have a1 : |k * R + f.mom1| ≤ 2 * (k * R) := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).mom1| ≤ 2 * R := (abs_sub _ _).trans (by rw [abs_of_nonneg hR0Aux]; linarith [rBd5 (hSupportMonomEq_3 v)])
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
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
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
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) = 5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have hLogEqBy_115 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L + ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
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
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) := Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left hk2Aux (mul_nonneg (sq_nonneg (R : ℝ)) hL0Aux)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have hErrBd : 0 ≤ log7 2000 k R H := by unfold log7; positivity
  have hAddEqLeMulOfOneLeLeft : log7 2000 k R H ≤ (k + 1) * log7 2000 k R H := le_mul_of_one_le_left hErrBd (by linarith)
  have toIntegerAux : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * logFinrank_5 A.F := by unfold logFinrank_5; positivity
  have hLogEq_88 : log7 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold log7; ring
  have hPowEqLog_4 : ((k : ℝ) * R) ^ 2 * logFinrank_5 A.F = 100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold logFinrank_5; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at hMulEq_132
  rw [← hLogLePow_12]
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M20209
open NumberField UniqueFactorizationMonoid
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
section Dedekind
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
/-- 改写后证明 ((normalizedFactors I).filter p).prod ∣ I。 -/ private lemma normalizedFactorsDvdI (p : Ideal R → Prop) [DecidablePred p] {I : Ideal R} (hI : I ≠ 0) :
    ((normalizedFactors I).filter p).prod ∣ I := by
  have h := prod_normalizedFactors hI
  rw [associated_iff_eq] at h
  conv_rhs => rw [← h]
  exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
/-- 证明左端表达式等于 (normalizedFactors I).filter p。 -/ private lemma normalizedFactorsEq (p : Ideal R → Prop) [DecidablePred p] (I : Ideal R) :
    normalizedFactors ((normalizedFactors I).filter p).prod = (normalizedFactors I).filter p :=
  normalizedFactors_prod_of_prime fun q hq => prime_of_normalized_factor q (Multiset.mem_of_mem_filter hq)
/-- 证明 ((normalizedFactors I).filter p).prod 非零。 -/ private lemma normalizedFactorsNeZero (p : Ideal R → Prop) [DecidablePred p] {I : Ideal R} (hI : I ≠ 0) :
    ((normalizedFactors I).filter p).prod ≠ 0 := ne_zero_of_dvd_ne_zero hI (normalizedFactorsDvdI p hI)
/-- 改写后证明 p 𝔪。 -/ private lemma idealIsPrime (p : Ideal R → Prop) [DecidablePred p] {I 𝔪 : Ideal R} (hIdealDivisibility : 𝔪.IsMaximal)
    (h : ((normalizedFactors I).filter p).prod ≤ 𝔪) : p 𝔪 := by
  obtain ⟨q, hq, hIdealIsPrime_2⟩ := (Ideal.IsPrime.multiset_prod_le hIdealDivisibility.isPrime).1 h
  have hprime := prime_of_normalized_factor q (Multiset.mem_of_mem_filter hq)
  have hmax : q.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
  rw [← hmax.eq_of_le hIdealDivisibility.ne_top hIdealIsPrime_2]
  exact Multiset.of_mem_filter hq
variable {k : ℕ} [DecidableEq (Ideal R)] (U : Fin k → Ideal R) (hU : ∀ v, U v ≠ 0) (w : Ideal R → Fin k)
  (hw : ∀ 𝔭 v, (normalizedFactors (U v)).count 𝔭 ≤ (normalizedFactors (U (w 𝔭))).count 𝔭)
include hU hw
/-- 分情况证明normalizedFactors的等式。 -/ private lemma normalizedFactorsDvdG {v v' : Fin k} {G : Ideal R} (hG : G ≤ U v ⊔ U v') :
    ((normalizedFactors (U v)).filter (w · = v')).prod ∣ G := by
  rw [Ideal.dvd_iff_le]
  refine hG.trans (sup_le (Ideal.le_of_dvd (normalizedFactorsDvdI _ (hU v))) (Ideal.le_of_dvd ?_))
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (normalizedFactorsNeZero _ (hU v)) (hU v'), normalizedFactorsEq, Multiset.le_iff_count]
  intro 𝔭
  rw [Multiset.count_filter]
  split_ifs with h
  · rw [← h]
    exact hw 𝔭 v
  · exact Nat.zero_le _
/-- 分情况证明连乘积的归属条件。 -/ private lemma normalizedFactorsDivisibility (G : Fin k → Fin k → Ideal R) (hG0Aux : ∀ v v', G v v' ≠ 0)
    (hG : ∀ v v', v ≠ v' → G v v' ≤ U v ⊔ U v') (v : Fin k) : U v ∣ ((normalizedFactors (U v)).filter (w · = v)).prod * ∏ v' ∈ Finset.univ.erase v, G v v' := by
  have ha := normalizedFactorsNeZero (w · = v) (hU v)
  have hP : ∏ v' ∈ Finset.univ.erase v, G v v' ≠ 0 := Finset.prod_ne_zero_iff.2 fun v' _ => hG0Aux v v'
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (hU v) (mul_ne_zero ha hP), normalizedFactors_mul ha hP, normalizedFactorsEq, Multiset.le_iff_count]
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
/-- 求出 Ideal.absNorm (Ideal.span {(D : 𝓞 F)}) 的等价表达式。 -/ private lemma idealEqNatAbs (D : ℤ) :
    Ideal.absNorm (Ideal.span {(D : 𝓞 F)}) = D.natAbs ^ Module.finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 F)) D, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow]
/-- 改写后证明 Ideal.span {(ℓ : 𝓞 F)} ≠ ⊤。 -/ private lemma idealNeTop_2 (ℓ : ℕ) [Fact ℓ.Prime] : Ideal.span {(ℓ : 𝓞 F)} ≠ ⊤ := by
  intro h
  have h1 := Ideal.absNorm_eq_one_iff.2 h
  rw [← Int.cast_natCast, idealEqNatAbs, Int.natAbs_natCast, pow_eq_one_iff] at h1
  rcases h1 with h1 | h1
  · exact (Fact.out : ℓ.Prime).one_lt.ne' h1
  · exact (Module.finrank_pos (R := ℚ) (M := F)).ne' h1
/-- 改写后证明 ¬ ℓ ∣ Ideal.absNorm I。 -/ private lemma idealDivisibility_3 (ℓ : ℕ) [Fact ℓ.Prime] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (h : I ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤) : ¬ ℓ ∣ Ideal.absNorm I := by
  intro hd
  have : Finite (𝓞 F ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' ℓ hd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : (ℓ : 𝓞 F) * y ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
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
/-- 选取 a 使 a ≠ 0。 -/ private lemma uNeIdeal_3 (ℓ : ℕ) [Fact ℓ.Prime] {𝔞 : Ideal (𝓞 F)} (hValBd : 𝔞 ≠ 0) :
    ∃ (a : 𝓞 F) (𝔟 : Ideal (𝓞 F)), a ≠ 0 ∧ 𝔟 ≠ ⊥ ∧ Ideal.span {a} = 𝔞 * 𝔟 ∧ 𝔟 ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
  have hL : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : 𝔞 * Ideal.span {(ℓ : 𝓞 F)} ≤ 𝔞)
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
/-- 求出 Arithmetic.AllDegreesForm.logNorm x 的等价表达式。 -/ private lemma arithmeticEqLog_2 {x : 𝓞 F} (hx : x ≠ 0) :
    Arithmetic.AllDegreesForm.logNorm x = Real.log (Ideal.absNorm (Ideal.span {x})) / Module.finrank ℚ F := by
  have h0 : Algebra.norm ℤ x ≠ 0 := by
    rw [← Int.natAbs_ne_zero, ← Ideal.absNorm_span_singleton, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs h0
  rw [Arithmetic.AllDegreesForm.logNorm, Arithmetic.intHt, max_eq_right h1, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
end Field
/-- 给出 primesAux_17 的逐点定义。 -/ private def primesAux_17 : Nat.Primes ↪ ℕ := ⟨fun ℓ => (ℓ : ℕ), fun _ _ h => Subtype.ext h⟩
/-- 以 Real.log m 为上界。 -/ private lemma infLeC (𝔓 : Finset Nat.Primes) (m : ℕ) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) ≤ Real.log m := by
  have e : ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) = ∑ p ∈ 𝔓.map primesAux_17, Real.log p * (m.factorization p : ℝ) := by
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
/-- 改写后证明左端表达式等于 Real.log m。 -/ private lemma logE5 (𝔓 : Finset Nat.Primes) {m : ℕ} (h : ∀ p ∈ m.primeFactors, ∃ ℓ ∈ 𝔓, (ℓ : ℕ) = p) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) = Real.log m := by
  have e : ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) = ∑ p ∈ 𝔓.map primesAux_17, Real.log p * (m.factorization p : ℝ) := by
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
/-- 改写后证明对数的比较关系。 -/ private lemma logBound_350 (𝔓 : Finset Nat.Primes) {a b c : ℕ} (hb : b ≠ 0) (hc : c ≠ 0) (h : a ∣ b * c) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (a.factorization ℓ : ℝ) ≤
      ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (b.factorization ℓ : ℝ) + ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (c.factorization ℓ : ℝ) := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hb hc) h
  have hle := (Nat.factorization_le_iff_dvd ha (mul_ne_zero hb hc)).2 h
  rw [Nat.factorization_mul hb hc] at hle
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  exact_mod_cast hle ℓ
/-- 用反证法证明条件 NumFieldPairwiseCond。 -/ theorem isEmptyOrNonemptyIsEmptyElim_2 : NumFieldPairwiseCond := by
  intro F _ _ k u X hu hX hD
  classical
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨∅, fun _ v => isEmptyElim v, fun ℓ hℓ => absurd hℓ (Finset.notMem_empty ℓ), fun _ v => isEmptyElim v, fun _ v => isEmptyElim v, fun v => isEmptyElim v⟩
  have hnpos : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set U : Fin k → Ideal (𝓞 F) := fun v => Ideal.span {u v} with hUdef
  have hU : ∀ v, U v ≠ 0 := fun v => by
    rw [hUdef, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hu v
  have hmax : ∀ 𝔭 : Ideal (𝓞 F), ∃ w, ∀ v, (normalizedFactors (U v)).count 𝔭 ≤ (normalizedFactors (U w)).count 𝔭 := fun 𝔭 => by
    obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ (fun v => (normalizedFactors (U v)).count 𝔭)
      Finset.univ_nonempty
    exact ⟨w, fun v => hw v (Finset.mem_univ v)⟩
  choose w hw using hmax
  have hD' : ∀ v v', ∃ D : ℤ, v ≠ v' → D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧ (D : 𝓞 F) ∈ Ideal.span {u v, u v'} := fun v v' => by
      by_cases h : v = v'
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨D, hD⟩ := hD h
        exact ⟨D, fun _ => hD⟩
  choose D hAdjoinMembership using hD'
  set G : Fin k → Fin k → Ideal (𝓞 F) := fun v v' => if v = v' then 1 else Ideal.span {(D v v' : 𝓞 F)} with hGdef
  have hG0Aux : ∀ v v', G v v' ≠ 0 := fun v v' => by
    by_cases h : v = v'
    · simp [hGdef, h]
    · simp only [hGdef, h, ↓reduceIte, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Int.cast_eq_zero]
      exact (hAdjoinMembership v v' h).1
  have hG : ∀ v v', v ≠ v' → G v v' ≤ U v ⊔ U v' := fun v v' h => by
    simp only [hGdef, hUdef, h, ↓reduceIte]
    rw [Ideal.span_singleton_le_iff_mem, ← Ideal.span_insert]
    exact (hAdjoinMembership v v' h).2.2
  set A : Fin k → Ideal (𝓞 F) := fun v => ((normalizedFactors (U v)).filter (w · = v)).prod
  have hA0Aux : ∀ v, A v ≠ 0 := fun v => normalizedFactorsNeZero _ (hU v)
  have hIdealEqBy_8 : ∀ v, A v ∣ U v := fun v => normalizedFactorsDvdI _ (hU v)
  have hUnivEq_13 : ∀ v, U v ∣ A v * ∏ v' ∈ Finset.univ.erase v, G v v' := normalizedFactorsDivisibility U hU w hw G hG0Aux hG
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
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, ← Ideal.span_singleton_mul_span_singleton, ha, mul_comm (Ideal.span _)]
    exact mul_dvd_mul (hIdealEqBy_8 v) (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.absNorm_mem _)))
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
    have hIdealEqNorm : Ideal.absNorm (U v) = (Algebra.norm ℤ (u v)).natAbs := Ideal.absNorm_span_singleton _
    have hAn : Ideal.absNorm (A v) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact hA0Aux v
    have hSumMemRange : Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v') ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact Finset.prod_ne_zero_iff.2 fun v' _ => hG0Aux v v'
    have hpad : ∀ ℓ : Nat.Primes, padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) = (Ideal.absNorm (A v)).factorization ℓ := fun ℓ => by
      have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
      have hb : Ideal.absNorm (𝔟 ℓ v) ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact hSubmodDistinct_6 ℓ v
      rw [padicValInt, ← Ideal.absNorm_span_singleton, ha, map_mul, ← Nat.factorization_def _ ℓ.2, Nat.factorization_mul hAn hb, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (idealDivisibility_3 (ℓ : ℕ) (hSubmodDistinct_6 ℓ v) (hConstBd ℓ v)), add_zero]
    have hx : ∑ ℓ ∈ T.subtype Nat.Prime, Real.log ((ℓ : ℕ) : ℝ) * ((padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) : ℝ) / (Module.finrank ℚ F : ℝ)) =
        (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) * ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) / (Module.finrank ℚ F : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [hpad ℓ, mul_div_assoc]
    have diffExp : Arithmetic.AllDegreesForm.logNorm (u v) = Real.log (Ideal.absNorm (U v)) / (Module.finrank ℚ F : ℝ) := arithmeticEqLog_2 (hu v)
    have wittVector_115 : Real.log (Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v')) ≤ k * ((Module.finrank ℚ F : ℝ) * X) := by
      rw [map_prod, Nat.cast_prod, Real.log_prod fun v' _ => by
        have h : Ideal.absNorm (G v v') ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact hG0Aux v v'
        exact_mod_cast h]
      calc ∑ v' ∈ Finset.univ.erase v, Real.log (Ideal.absNorm (G v v'))
          ≤ ∑ v' ∈ Finset.univ.erase v, (Module.finrank ℚ F : ℝ) * X := Finset.sum_le_sum fun v' hv' => by
            have h := Ne.symm (Finset.ne_of_mem_erase hv')
            simp only [hGdef, h, ↓reduceIte]
            rw [idealEqNatAbs, Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
            exact mul_le_mul_of_nonneg_left (hAdjoinMembership v v' h).2.1 (Nat.cast_nonneg _)
        _ ≤ ∑ finrankAux_32 : Fin k, (Module.finrank ℚ F : ℝ) * X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
              mul_nonneg (Nat.cast_nonneg _) hX
        _ = k * ((Module.finrank ℚ F : ℝ) * X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS : Real.log (Ideal.absNorm (U v)) ≤ (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) * ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) +
          Real.log (Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v')) := by
      rw [← logE5 (T.subtype Nat.Prime) (m := Ideal.absNorm (U v)) fun p hp => ?_]
      · refine (logBound_350 _ hAn hSumMemRange ?_).trans (add_le_add le_rfl (infLeC _ _))
        rw [← map_mul]
        exact map_dvd _ (hUnivEq_13 v)
      · rw [hIdealEqNorm] at hp
        have hp' : p ∈ T := Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hp⟩
        exact ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, Finset.mem_subtype.2 hp', rfl⟩
    have hupAux : (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) * ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) ≤ Real.log (Ideal.absNorm (U v)) := by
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

section -- P.M47784
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF RMA
namespace RangeMaxCond
/-- 改写后证明左端表达式等于 min c c'。 -/ private theorem iocEqMin {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) = (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc, measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]
/-- 改写后证明积的等式。 -/ private theorem integrableIoc_2 (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) = (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
/-- 利用外延性证明和式的比较关系。 -/ private theorem minNonneg {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) := integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrableIoc_2 (c k) (c l)).const_mul (u k * u l)).congr (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrableIoc_2 (c k) (c l)).const_mul (u k * u l)).congr (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← iocEqMin (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring
/-- 改写后证明 let u : Option (ℕ ⊕ ℕ) → ℝ。 -/ private theorem elimRangeMap (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1) (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) - (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m, min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have hbAux : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl, Sum.elim_inr, ha', ha'', hb', hbAux, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring
/-- 以 x * y 为上界。 -/ private theorem rangeLeMul_8 (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1) (hb0Aux : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m, min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) - (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) - (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have distBd4 : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := minNonneg ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, hb0Aux])
    rw [elimRangeMap a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero distBd4
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]
/-- 用归纳法证明和式的归属条件。 -/ private theorem rangeEq_103 {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') = ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j := Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring
/-- 改写后证明 max (p - q) 0 = p - min p q。 -/ private theorem maxEqMin (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]
variable {A : SmMask}
/-- 改写后证明 0 ≤ FMS.rank (y.step s) 等条件。 -/ private theorem stepNonneg (y : A.M.F) (s : ℝ) : 0 ≤ FMS.rank (y.step s) ∧ FMS.rank (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (FMS.strictrank.monotone le_top).trans_eq ?_⟩
  rw [FMS.rankmass, A.eNNRealLeMetric]
  simp
/-- 利用单调性证明秩的等式。 -/ private theorem monotoneGtStep_2 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ => FMS.rank (y.step ((R : ℝ) - j)) :=
  fun _ _ h => FMS.strictrank.monotone (y.anti (by gcongr))
/-- 求出 radius y.negShift ^ 2 的等价表达式。 -/ private theorem powEqRange_4 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) :
    radius y.negShift ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R), min (FMS.rank (y.step ((R : ℝ) - j))) (FMS.rank (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), FMS.rank (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.addEqRange
  have norm := hy.powEqRk
  rw [A.eNNRealLeMetric] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R), (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * FMS.rank (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * FMS.rank (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), FMS.rank (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [L2F.pow3 (show APF.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric), rangeEq_103 (monotoneGtStep_2 y R), coeff, ← mean, norm]
  ring
end RangeMaxCond
open RangeMaxCond in
/-- 用线性估计证明条件 RangeMaxCond。 -/ theorem mulOneStep : RangeMaxCond := by
  intro A y z R' R hy hz
  have my := hy.addEqRange
  have idealMvPolynomial := hz.addEqRange
  rw [A.eNNRealLeMetric, mul_one] at my idealMvPolynomial
  have evalEqFderiv := rangeLeMul_8 (fun j => FMS.rank (y.step ((R' : ℝ) - j))) (fun i => FMS.rank (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (stepNonneg y _).1) (fun j => (stepNonneg y _).2) (fun i => (stepNonneg z _).1)
    (fun i => (stepNonneg z _).2) (valNN y.negShift) (valNN z.negShift) (powEqRange_4 hy) (powEqRange_4 hz)
  simp only [maxEqMin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← my, ← idealMvPolynomial] at evalEqFderiv
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [evalEqFderiv]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M08238
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF NumberField
variable {A : SmMask} {ℓ : Nat.Primes}
/-- 给出 subAux_170 的逐点定义。 -/ private def subAux_170 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (i : ℕ) : (A.natNeEval2 ℓ).T.toSMS.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.natNeEval2 ℓ).T.o
/-- 改写后证明 A.B.op ℓ t S ≤ A.B.op ℓ t S'。 -/
private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl) {S S' : (A.natNeEval2 ℓ).T.toSMS.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left
/-- 改写后证明 A.B.grpOver ℓ S ≤ (A.natNeEval2 ℓ).T.o。 -/ private theorem subMonoLe (S : A.M.Sub Unit) : A.B.grpOver ℓ S ≤ (A.natNeEval2 ℓ).T.o := by
  rw [A.B.realize_eq_pl, ← (A.natNeEval2 ℓ).realizeTop]
  exact (A.natNeEval2 ℓ).realize.mono le_top
/-- 利用外延性证明矩阵的等式。 -/ private theorem matrixEq_392 (b c : A.psIdl) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
  ext
  simp [Matrix.mul_apply]
/-- 利用外延性证明左端表达式等于 (c : A.F) • (1 : Matrix Unit Unit A.F)。 -/ private theorem matrixEq_517 (c : A.psIdl) :
    mvPolyFractionRing (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [mvPolyFractionRing]
/-- 以 A.B.grpOver ℓ S 为上界。 -/ private theorem matrixBound_69 (c : A.psIdl) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ S) ≤ A.B.grpOver ℓ S := by
  refine (A.B.matrixSub_2 ℓ _ S).trans ((A.B.grpOver ℓ).mono ?_)
  rw [matrixEq_517]
  exact (SMS.Sub.matLeS _ _ S).trans_eq (SMS.Sub.matEqS S)
/-- 以 (A.natNeEval2 ℓ).T.o 为上界。 -/
private theorem isoBound (c : A.psIdl) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.natNeEval2 ℓ).T.o ≤ (A.natNeEval2 ℓ).T.o := by
  have h := matrixBound_69 (ℓ := ℓ) c ⊤
  rwa [A.B.realize_eq_pl, (A.natNeEval2 ℓ).realizeTop] at h
/-- 给出 subAux_170 A ℓ a j 的上界。 -/ private theorem existsEqAddOfLePowAddLe (a : A.psIdl) {i j : ℕ} (h : i ≤ j) : subAux_170 A ℓ a j ≤ subAux_170 A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [subAux_170, subAux_170, pow_add, ← matrixEq_392, A.B.op_mul]
  exact opSupSupEqRightLe _ (isoBound _)
/-- 给出 subAux_103 A ℓ a Z r 的上界。 -/ private theorem addBound_116 (a : A.psIdl) {Z : ℕ → A.M.Sub Unit} (hZImpl : Monotone Z) {i r : ℕ} (hi : i < r) :
    subAux_103 A ℓ a Z r ≤ A.B.grpOver ℓ (Z i) ⊔ subAux_170 A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (existsEqAddOfLePowAddLe a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((matrixBound_69 _ _).trans ((A.B.grpOver ℓ).mono (hZImpl hj)))
  · exact le_sup_of_le_right ((opSupSupEqRightLe _ (subMonoLe _)).trans (existsEqAddOfLePowAddLe a hj))
/-- 改写后证明左端表达式等于 n * padicValInt ℓ (Algebra.norm ℤ a)。 -/ private theorem padicValIntEq_6 (a : A.psIdl) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
/-- 逐步推得素进赋值的等式。 -/ private theorem relEqENNReal_36 (a : A.psIdl) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ S ⊓ subAux_170 A ℓ a i) (subAux_170 A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FMS.rank S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FMS.rank S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)) (FMS.valNonneg5 S)
  have scalar : ∀ n : ℕ, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ S) (subAux_170 A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [subAux_170, A.B.hADistinct ℓ (a ^ n) S (pow_ne_zero n ha), padicValIntEq_6 a n]
    simp only [c, SmMask.dim]
    ring_nf
  have hle : subAux_170 A ℓ a (i + 1) ≤ subAux_170 A ℓ a i := existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have key := (A.natNeEval2 ℓ).T.rel_add (A := A.B.grpOver ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.grpOver ℓ S ⊓ subAux_170 A ℓ a i ⊓ subAux_170 A ℓ a (i + 1) = A.B.grpOver ℓ S ⊓ subAux_170 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.natNeEval2 ℓ).T.rel_inf, (A.natNeEval2 ℓ).T.rel_inf, ← e, (A.natNeEval2 ℓ).T.rel_inf, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm
/-- 逐步推得素进赋值的比较关系。 -/ private theorem eNNRealLeRel_8 (a : A.psIdl) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FMS.rank U - FMS.rank (Z i)) 0) ≤
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U ⊓ subAux_170 A ℓ a i)
        (A.B.grpOver ℓ (Z i) ⊔ subAux_170 A ℓ a (i + 1)) := by
  set P := A.B.grpOver ℓ U ⊓ subAux_170 A ℓ a i
  set Y := A.B.grpOver ℓ (Z i)
  set C := subAux_170 A ℓ a (i + 1)
  have hvAux : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  have hC : C ≤ subAux_170 A ℓ a i := existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have triA := (A.natNeEval2 ℓ).T.relBd2 P (Y ⊓ subAux_170 A ℓ a i ⊔ C) C
  rw [(A.natNeEval2 ℓ).T.relE, relEqENNReal_36 a ha U i, relEqENNReal_36 a ha (Z i) i] at triA
  have hmodAux : Y ⊓ subAux_170 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ subAux_170 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.natNeEval2 ℓ).T.rel P (Y ⊓ subAux_170 A ℓ a i ⊔ C) = (A.natNeEval2 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.natNeEval2 ℓ).T.rel3 ?_
    rw [hmodAux, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ subAux_170 A ℓ a i)]
  rw [hP] at triA
  refine le_trans ?_ (tsub_le_iff_right.2 triA)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg hvAux (FMS.valNonneg5 _))]
  rcases le_total (FMS.rank U - FMS.rank (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]
/-- 用归纳法证明条件 PrimesSubCond_17。 -/ theorem subAnti : PrimesSubCond_17 := by
  intro A ℓ a Z r U ha hZImpl
  set X := subAux_103 A ℓ a Z r
  set V := A.B.grpOver ℓ U
  set W : ℕ → (A.natNeEval2 ℓ).T.toSMS.Sub Unit := fun i => V ⊓ (X ⊔ subAux_170 A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (existsEqAddOfLePowAddLe a h) _)
  have chain : ∀ n, (A.natNeEval2 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.natNeEval2 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FMS.rank U - FMS.rank (Z i)) 0) ≤
      (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ subAux_170 A ℓ a (i + 1) ≤ X ⊔ subAux_170 A ℓ a i := sup_le_sup_left (existsEqAddOfLePowAddLe a (Nat.le_succ i)) _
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
  have hvAux : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hvAux (le_max_right _ _)]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ ∑ i ∈ Finset.range r, (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.natNeEval2 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.natNeEval2 ℓ).T.relBd3 inf_le_left X
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M09434
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace ArithAllDegreesFormCond_74
/-- 借助整数运算证明关于乘方的断言。 -/ theorem memIdeal {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : ArithAllDegreesFormCond_45 ℓ a b) (n : ℕ) :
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
/-- 证明左端元素属于 Ideal.span ({s - M * Q, s - M' * Q} : Set R)。 -/ theorem subMemIdeal_2 {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy
/-- 选取 c 使 0 ≤ c。 -/ theorem ptsLeEval {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩
/-- 证明 A.B.relGrpOver_4 ℓ t S ≠ ∞。 -/ theorem comonNe {A : SmMask} (comonAux : MatrixSubCond_2 A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.psIdl) (S : A.M.Sub ι) (hS : A.B.StepGen S) (ℓ : Nat.Primes) : A.B.relGrpOver_4 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := ptsLeEval fun p i => varLocalHeight (t p i)
  exact (comonAux t S c ∅ hS hc hle).1 ℓ
/-- 以 subAux_103 A ℓ a Z r 为上界。 -/ theorem matrixBound_189 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natNeEval2 ℓ).T.o ≤ subAux_103 A ℓ a Z r := le_sup_right
/-- 逐步推得素进赋值的比较关系。 -/ theorem eNNRealLeRel_4 (comonAux_2 : PrimesSubCond_17) (comonAux_3 : PrimesSubCond_8) (hVal : PrimesStepCond_2) {A : SmMask} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (ℓ : Nat.Primes) (s : A.psIdl) (Q e : ℕ)
    (a : Fin k → A.psIdl) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ ArithAllDegreesFormCond_72 ℓ (a v) (s - N v * Q))
    (hcoAux : Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R), max (FMS.rank U - FMS.rank ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (A.B.op ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) e) (A.B.grpOver ℓ (C.E.sections e))) := by
  refine (Finset.sum_le_sum fun v _ => comonAux_2 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact comonAux_3 A ℓ k (fun v => a v ^ (2 * R)) (fun v => subAux_103 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => memIdeal ℓ.2 (hcoAux hvw) (2 * R))
    fun v => ⟨matrixBound_189 _ _ _ _ _, hVal A C ℓ s (a v) Q e v (ha v).2⟩
end ArithAllDegreesFormCond_74
open ArithAllDegreesFormCond_74 in
/-- 逐步推得条件 ArithAllDegreesFormCond_74。 -/ theorem subNeZeroLog : ArithAllDegreesFormCond_74 := by
  intro comonAux_2 comonAux_3 hVal cardCond_67 cardCond_68 cardCond A k R H N z C s Q coreAux_99 hNeA hQ hSMemQ
  obtain ⟨-, comonAux⟩ := coreAux_99
  set u : Fin k → A.psIdl := fun v => s - (N v : A.psIdl) * (Q : A.psIdl)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (hNeA v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧ (D : A.psIdl) ∈ Ideal.span {u v, u w} := by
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
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F), hdivAux, hx, ?_⟩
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
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓, ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := comonNe comonAux (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))
      (C.E.submSys2 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := eNNRealLeRel_4 comonAux_2 comonAux_3 hVal C ℓ s Q (j + 1) (a ℓ) ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (hcoAux ℓ)
    rw [← (existsSmall j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (existsSmall j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (arFm2 C s Q).mom1) * (R - (z v).mom1) - radius (arFm2 C s Q).negShift * radius (z v).negShift ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := cardCond_68 A (arFm2 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (diffExp ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ * ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank ((z v).step ((R : ℝ) - i))) 0) ≤ ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (diffExp ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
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

section -- P.M93947
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 求出 (Matrix.of fun _ _ : Unit => c) * t 的等价表达式。 -/ private theorem matrixEq_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]
/-- 利用外延性证明矩阵的等式。 -/ private theorem matrixEq_387 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]
/-- 求出 BinFm.monomialRow (u, w) e 的等价表达式。 -/ private theorem supportMonomEqMatrix {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    BinFm.monomialRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • BinFm.coordA R e i := by
  ext x c
  simp [BinFm.monomialRow, BinFm.coordA, Matrix.sum_apply, Fin.val_inj]
/-- 给出 (BinFm.piSp V).map (BinFm.coordA K e i) 的上界。 -/
private theorem supportMonomBound_2 {K : Type} [Field K] {M : FMS.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (BinFm.piSp V).map (BinFm.coordA K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinFm.iffEquiv V x).1 hx i
  convert hx' using 1
  funext k
  simp [arEqSum, BinFm.coordA, Fin.val_inj]
variable (A : SmMask) (ℓ : Nat.Primes)
/-- 改写后证明 A.B.op ℓ t S ≤ A.B.op ℓ t S'。 -/
private theorem opSupSupEqRightLeForMatrix2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl) {S S' : (A.natNeEval2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left
/-- 给出 A.B.op ℓ t (A.B.grpOver ℓ S) 的上界。 -/ private theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.psIdl) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.grpOver ℓ S) ≤ (A.natNeEval2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natNeEval2 ℓ).realizeTop, ← A.B.realize_eq_pl]
  exact (A.B.grpOver ℓ).mono le_top
/-- 以 V 为上界。 -/ private theorem matrixLeV (c : A.psIdl) (V : A.M.Sub Unit) : V.map (mvPolyFractionRing (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arAct A.M.W (mvPolyFractionRing (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [arEqSum]
  rw [e]
  exact V.1.smul_mem _ hx
/-- 以 A.B.grpOver ℓ V 为上界。 -/ private theorem matrixLeGrpOver (c : A.psIdl) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V) ≤ A.B.grpOver ℓ V := (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono (matrixLeV A _ _))
/-- 利用外延性证明左端表达式等于 A.B.grpOver ℓ V。 -/ private theorem matrixEqGrpOver_2 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.grpOver ℓ V) = A.B.grpOver ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.psIdl)) = matZ A.psIdl ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hvAux : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrixAux_101, A.B.normLeN ℓ _ (A.B.isPurerank ℓ V).1.1 _ hm0, hvAux, Nat.cast_zero, CSys.sId (A.B.isPurerank ℓ V).1.1]
/-- 逐步推得矩阵的等式。 -/ private theorem matrixEq_822 (c d : A.psIdl) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.psIdl) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V) = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.grpOver ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.grpOver ℓ V)) := by rw [matrixEqGrpOver_2 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.grpOver ℓ V) := (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.grpOver ℓ V) := by rw [← matrixEq_387, mul_comm, h]
/-- 用归纳法证明条件 PrimesStepCond_2。 -/ theorem subStep : PrimesStepCond_2 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.psIdl := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hZImpl
  set g : Matrix (Fin 2) (Fin 2) A.psIdl := !![1, (N v : A.psIdl); 0, 1] with hg
  set srMvP2 : Fin e → Matrix Unit (Fin e) A.psIdl := fun i => BinFm.coordA A.psIdl e i * BinFm.symMat g e with hCf
  have hG : C.E.sections e ≤ (BinFm.piSp fun j : Fin e => Z j).map (BinFm.symMat (matZ A.F (PrimesMass.exMvIdeal (N v))) e) := by
    have h0 : C.E.sections e ≤ (BinFm.piSp fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (BinFm.symMat (C.E.g v) e) :=
      iInf_le (fun w => (BinFm.piSp fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (BinFm.symMat (C.E.g w) e)) v
    rwa [C.E.cast v, C.exIsFac v, C.lab v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (srMvP2 i) (A.B.grpOver ℓ (C.E.sections e)) ≤ A.B.grpOver ℓ (Z i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono ((SMS.Sub.monoE _ hG).trans ?_))
    have hgn : matZ A.F (PrimesMass.exMvIdeal (N v)) * g.map (algebraMap A.psIdl A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matZ, PrimesMass.exMvIdeal, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (BinFm.coordA A.psIdl e i).map (algebraMap A.psIdl A.F) = BinFm.coordA A.F e i := by
      ext x c
      simp [BinFm.coordA, apply_ite (algebraMap A.psIdl A.F)]
    have ht : mvPolyFractionRing (srMvP2 i) * BinFm.symMat (matZ A.F (PrimesMass.exMvIdeal (N v))) e = BinFm.coordA A.F e i := by
      rw [mvPolyFractionRing, Matrix.map_mul, hc, BinFm.mat35, Matrix.mul_assoc, ← BinFm.matE16, hgn, BinFm.matEqOne3, Matrix.mul_one]
    rw [SMS.Sub.hIdL, ht]
    exact supportMonomBound_2 _ i
  have htRank : BinFm.monomialRow (s, (Q : A.psIdl)) e = ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.psIdl) ^ (e - 1 - i)) * srMvP2 i := by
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
  have hcmImpl : ∀ i : ℕ, ((m ^ i : ℕ) : A.psIdl) * (u ^ i * (Q : A.psIdl) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.psIdl) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [htRank]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.grpOver ℓ (C.E.sections e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.psIdl)) (o := Fin e), A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLeForMatrix2 A ℓ _ (grpOverBound_7 A ℓ _ _))
  rw [A.B.op_mul]
  refine (opSupSupEqRightLeForMatrix2 A ℓ _ (coef i)).trans ?_
  rw [matrixEq_822 A ℓ _ _ (hm' i) (hcmImpl i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [matrixEq_387, A.B.op_mul]
    refine le_sup_of_le_left ((opSupSupEqRightLeForMatrix2 A ℓ _ (matrixLeGrpOver A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.grpOver ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.psIdl) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, matrixEq_387, A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLeForMatrix2 A ℓ _ (grpOverBound_7 A ℓ _ _))
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M36885
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF NumberField
/-- 以 Matrix.of fun _ _ => c 定义此量。 -/ private abbrev matrixAux_189 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c
/-- 求出 matrixAux_189 (a * b) 的等价表达式。 -/
private theorem matrixEq_392ForMatrix1 {R : Type} [CommRing R] (a b : R) : matrixAux_189 (a * b) = matrixAux_189 a * matrixAux_189 b := by
  ext i j
  simp [Matrix.mul_apply]
/-- 求出 matrixAux_189 (a + b) 的等价表达式。 -/
private theorem matrixEq_791 {R : Type} [CommRing R] (a b : R) : matrixAux_189 (a + b) = matrixAux_189 a + matrixAux_189 b := by
  ext i j
  simp
/-- 改写后证明 A.B.op ℓ t S ≤ A.B.op ℓ t S'。 -/
private theorem opSupSupEqRightLeForMatrix1 (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    {S S' : (A.natNeEval2 ℓ).T.toSMS.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left
/-- 以 A.B.grpOver ℓ U 为上界。 -/ private theorem matrixBound_69ForMatrix1 (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixAux_189 c) (A.B.grpOver ℓ U) ≤ A.B.grpOver ℓ U := by
  refine (A.B.matrixSub_2 ℓ _ U).trans ((A.B.grpOver ℓ).mono ?_)
  have e : mvPolyFractionRing (matrixAux_189 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (SMS.Sub.matLeS _ _ U).trans (SMS.Sub.matEqS U).le
/-- 求出 A.B.grpOver ℓ (⊤ : A.M.Sub Unit) 的等价表达式。 -/
private theorem grpOverEq_29 (A : SmMask) (ℓ : Nat.Primes) : A.B.grpOver ℓ (⊤ : A.M.Sub Unit) = (A.natNeEval2 ℓ).T.o := by
  rw [A.B.realize_eq_pl]
  exact (A.natNeEval2 ℓ).realizeTop
/-- 改写后证明 A.B.grpOver ℓ U ≤ (A.natNeEval2 ℓ).T.o。 -/
private theorem subMonoLeForMatrix1 (A : SmMask) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.grpOver ℓ U ≤ (A.natNeEval2 ℓ).T.o := by
  rw [← grpOverEq_29 A ℓ]
  exact (A.B.grpOver ℓ).mono le_top
/-- 以 (A.natNeEval2 ℓ).T.o 为上界。 -/ private theorem isoBoundForMatrix1 (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) :
    A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o ≤ (A.natNeEval2 ℓ).T.o := by
  rw [← grpOverEq_29 A ℓ]
  exact matrixBound_69ForMatrix1 A ℓ c ⊤
/-- 利用外延性证明左端表达式等于 A.B.grpOver ℓ U。 -/ private theorem matrixEqGrpOver (A : SmMask) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixAux_189 (m : A.psIdl)) (A.B.grpOver ℓ U) = A.B.grpOver ℓ U := by
  have e : matrixAux_189 (m : A.psIdl) = matZ A.psIdl ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.grpOver ℓ U ∈ (A.natNeEval2 ℓ).T.C Unit := (A.B.isPurerank ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have hvAux : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrixAux_101, A.B.normLeN ℓ _ hC _ hm0, hvAux, Nat.cast_zero]
  exact CSys.sId hC
/-- 给出 A.B.op ℓ (matrixAux_189 c) S 的上界。 -/ private theorem matrixBound_173 (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) {S : (A.natNeEval2 ℓ).T.toSMS.Sub Unit}
    (h : S ≤ (A.natNeEval2 ℓ).T.o) : A.B.op ℓ (matrixAux_189 c) S ≤ A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o := opSupSupEqRightLeForMatrix1 A ℓ _ h
/-- 给出 A.B.grpOver ℓ U 的上界。 -/ private theorem grpOverBound_16 (A : SmMask) (ℓ : Nat.Primes) (α β : A.psIdl) (hαβ : ArithAllDegreesFormCond_45 ℓ α β)
    (Y Z : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (hY : A.B.op ℓ (matrixAux_189 α) (A.natNeEval2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixAux_189 β) (A.natNeEval2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) : A.B.grpOver ℓ U ≤ (A.B.grpOver ℓ U ⊓ Y) ⊔ (A.B.grpOver ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.psIdl) (W : (A.natNeEval2 ℓ).T.toSMS.Sub Unit), A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o ≤ W →
      A.B.op ℓ (matrixAux_189 (d * c)) (A.B.grpOver ℓ U) ≤ A.B.grpOver ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (matrixBound_69ForMatrix1 A ℓ _ U) ?_
    rw [mul_comm, matrixEq_392ForMatrix1, A.B.op_mul]
    exact (matrixBound_173 A ℓ c ((matrixBound_69ForMatrix1 A ℓ d U).trans (subMonoLeForMatrix1 A ℓ U))).trans hW
  calc A.B.grpOver ℓ U = A.B.op ℓ (matrixAux_189 (m : A.psIdl)) (A.B.grpOver ℓ U) := (matrixEqGrpOver A ℓ m hm U).symm
    _ = A.B.op ℓ (matrixAux_189 (x * α) + matrixAux_189 (y * β)) (A.B.grpOver ℓ U) := by rw [← matrixEq_791, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z hZImpl))
/-- 改写后证明下确界的等式。 -/ private theorem relEq_81 (A : SmMask) (ℓ : Nat.Primes) (α β : A.psIdl) (hαβ : ArithAllDegreesFormCond_45 ℓ α β)
    (Y Z : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (hY : A.B.op ℓ (matrixAux_189 α) (A.natNeEval2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixAux_189 β) (A.natNeEval2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) Y + (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) Z = (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (Y ⊓ Z) := by
  have cNePow := (A.natNeEval2 ℓ).T.rel5 (A := A.B.grpOver ℓ U) (B := A.B.grpOver ℓ U) (a := A.B.grpOver ℓ U ⊓ Y)
    (b := A.B.grpOver ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.natNeEval2 ℓ).T.rel_inf, (A.natNeEval2 ℓ).T.rel_inf, sup_idem, inf_idem,
    (A.natNeEval2 ℓ).T.rel_eq_zero_of_le (grpOverBound_16 A ℓ α β hαβ Y Z hY hZImpl U), zero_add] at cNePow
  rw [cNePow, ← (A.natNeEval2 ℓ).T.rel_inf (A.B.grpOver ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]
/-- 改写后证明 ArithAllDegreesFormCond_45 ℓ a (b * c)。 -/
private theorem hmPrime {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : ArithAllDegreesFormCond_45 ℓ a b)
    (hc : ArithAllDegreesFormCond_45 ℓ a c) : ArithAllDegreesFormCond_45 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring
/-- 化简后得到 ArithAllDegreesFormCond_45 ℓ a 1。 -/ private theorem oneLtNe {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : ArithAllDegreesFormCond_45 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩
/-- 用归纳法证明条件 PrimesSubCond_8。 -/ theorem relGrpOver_8 : PrimesSubCond_8 := by
  intro A ℓ k a Y X U hcoAux hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (Y v) =
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U) (s.inf Y) ∧ A.B.op ℓ (matrixAux_189 (∏ v ∈ s, a v)) (A.natNeEval2 ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_top], le_top⟩
    | insert v s hvAux ih =>
      have hcop : ArithAllDegreesFormCond_45 ℓ (a v) (∏ w ∈ s, a w) := Finset.prod_induction _ _ (fun _ _ => hmPrime ℓ) (oneLtNe ℓ _)
          fun w hw => hcoAux (fun e => hvAux (e ▸ hw))
      rw [Finset.sum_insert hvAux, Finset.inf_insert, Finset.prod_insert hvAux, ih.1]
      refine ⟨relEq_81 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [matrixEq_392ForMatrix1, A.B.op_mul]
        exact (opSupSupEqRightLeForMatrix1 A ℓ _ (isoBoundForMatrix1 A ℓ _)).trans (hY v).1
      · rw [mul_comm, matrixEq_392ForMatrix1, A.B.op_mul]
        exact (opSupSupEqRightLeForMatrix1 A ℓ _ (isoBoundForMatrix1 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.natNeEval2 ℓ).T.relBd _ (Finset.le_inf fun v _ => (hY v).2)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M75328
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace ArithAllDegreesFormCond_73
variable {A : SmMask}
/-- 以 j * Real.log Q 为上界。 -/ theorem supportMonomLeLog {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    varLocalHeight (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1) () i) ≤ j * Real.log Q := by
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have listHeightLog_2 : house ((Q : A.psIdl) : A.F) = Q := by
    rw [show ((Q : A.psIdl) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1) () i : A.psIdl) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [BinFm.monomialRow, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.psIdl) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.psIdl) : A.F) ^ (j + 1 - 1 - i) := (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [listHeightLog_2, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [varLocalHeight, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hQ1Aux) key)
/-- 求出 mvPolyFractionRing (a * b) 的等价表达式。 -/ theorem mulEq_230 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.psIdl) (b : Matrix κ ι A.psIdl) :
    mvPolyFractionRing (a * b) = mvPolyFractionRing a * mvPolyFractionRing b := Matrix.map_mul
/-- 求出 mvPolyFractionRing (matZ A.psIdl t) 的等价表达式。 -/
theorem matrixEq_108 {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ A.psIdl t) = matZ A.F t := by
  ext k i
  simp [matZ, mvPolyFractionRing]
/-- 利用外延性证明BinFm.monomialRow的等式。 -/
theorem supportMonomEq_17 (e : ℕ) : BinFm.monomialRow ((0 : A.psIdl), (1 : A.psIdl)) e = matZ A.psIdl (BinFm.monomialRow ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [BinFm.monomialRow, matZ]
/-- 给出 A.B.grpPrimes q S n 的上界。 -/ theorem submodSystemBound_5 (homMove : IsCoprimeMatrixCond) (himageA : ArFm28 A) {q : Nat.Primes} {n : A.X q}
    (matrixCond_91 : A.B.IsStable q n) {s : A.psIdl} {Q j : ℕ} (hc : IsCoprime s (Q : A.psIdl)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.relGrpOver_4 q (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) S ≠ ∞) :
    A.B.grpPrimes q S n ≤ A.B.grpPrimes q (S ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.grpPrimes q (S.map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.relGrpOver_4 q (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homMove A.psIdl s Q hc
  obtain ⟨hinv, htRank, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := BinFm.monomialRow ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (mvPolyFractionRing (m (j + 1)))
  have ht' : t = matZ A.psIdl e₀ * m (j + 1) := by rw [htRank, supportMonomEq_17]
  have hfieldImpl : mvPolyFractionRing t = matZ A.F e₀ * mvPolyFractionRing (m (j + 1)) := by rw [ht', mulEq_230, matrixEq_108]
  have himage : (S.map (mvPolyFractionRing t) : A.M.Sub Unit) = S₁.map (matZ A.F e₀) := by
    rw [hfieldImpl, SMS.Sub.hIdL]
  have hSubmodSystemEq_2 : (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)).map (mvPolyFractionRing (m (j + 1))) =
      S₁ ⊓ SMS.Sub.comap (matZ A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [hfieldImpl, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]
  have hS := himageA.1.hMulEq_2 q (m (j + 1)) (m' (j + 1)) S n hinv matrixCond_91
  have hK := himageA.1.hMulEq_2 q (m (j + 1)) (m' (j + 1)) (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)) n
    hinv matrixCond_91
  rw [hSubmodSystemEq_2] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.grpOver q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot]
  have hGrpOverEq_12 : A.B.grpOver q (S₁ ⊓ SMS.Sub.comap (matZ A.F e₀) (⊥ : A.M.Sub Unit)) = A.B.grpOver q S₁ ⊓ SMS.Sub.comap e₀ ⊥ := by
    rw [A.B.grpOverE, hbot]
  have hle : (A.B.grpOver q S₁).map e₀ ≤ A.B.grpOver q (S₁.map (matZ A.F e₀)) := by
    have h := A.B.matrixSub_2 q (matZ A.psIdl e₀) S₁
    rwa [A.B.matrixAux_101, matrixEq_108] at h
  have hopAux : A.B.op q t (A.B.grpOver q S) ≤ (A.B.grpOver q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrixAux_101]
    exact SMS.Sub.monoE _ (A.B.matrixSub_2 q _ S)
  have hrel : (A.natNeEval2 q).T.rel (A.B.grpOver q (S₁.map (matZ A.F e₀))) ((A.B.grpOver q S₁).map e₀) ≤ A.B.relGrpOver_4 q t S := by
    rw [NumFieldPrimesPlaceDegData.relGrpOver_4, himage]
    exact RelEdist.relBd _ _ hopAux
  have hmainA := CSys.smsBd2 e₀ (A.B.isPurerank q S₁).1 (hGrpOverEq_12 ▸ (A.B.isPurerank q _).1)
    (A.B.isPurerank q (S₁.map (matZ A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [NumFieldPrimesPlaceDegData.grpPrimes]
  rw [hGrpOverEq_12]
  linarith [ENNReal.toReal_mono hfin hrel]
end ArithAllDegreesFormCond_73
open ArithAllDegreesFormCond_73 in
/-- 用多项式估计证明条件 ArithAllDegreesFormCond_73。 -/ theorem logInsert : ArithAllDegreesFormCond_73 := by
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

section -- P.M85555
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace SubmodSystemSubCond_3
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
/-- 化简后得到 C.E.degNeEval v (a, b) = a - (N v : A.F) * b。 -/
theorem algMap21 (C : A.MvPBall k R H N z) (v : Fin k) (a b : A.F) : C.E.degNeEval v (a, b) = a - (N v : A.F) * b := by
  simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal]
  ring
/-- 改写后证明 C.E.saMvP ((s : A.F), (Q : A.F))。 -/ theorem exMvPEval (C : A.MvPBall k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.saMvP ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [algMap21, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))
/-- 改写后证明 C.E.saMvP (-a, -b)。 -/ theorem extIffLinearCombination (C : A.MvPBall k R H N z) {a b : A.F} (hp : C.E.saMvP (a, b)) : C.E.saMvP (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [algMap21] at h ⊢
    linear_combination -h
/-- 化简后得到 C.E.sumR = k * R。 -/ theorem mulEq_120 (C : A.MvPBall k R H N z) : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
/-- 改写后证明左端表达式等于 BinFm.monomialRow ((s : A.F), (Q : A.F)) e。 -/ theorem supportMonomEq_22 (s : A.psIdl) (Q e : ℕ) :
    mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) e) = BinFm.monomialRow ((s : A.F), (Q : A.F)) e := by
  rw [mvPolyFractionRing, BinFm.mat69]
  simp
/-- 改写后证明左端表达式等于 BinFm.linMat (Q : A.F) (-(s : A.F)) e。 -/ theorem supportMonomEq_15 (s : A.psIdl) (Q e : ℕ) :
    mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e) = BinFm.linMat (Q : A.F) (-(s : A.F)) e := by
  rw [mvPolyFractionRing, BinFm.mat130]
  simp
/-- 改写后证明 A.IsFinGenerated (C.E.rHBd p)。 -/ theorem fin (C : A.MvPBall k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : A.IsFinGenerated (C.E.rHBd p) := by
  rw [← C.E.stepVarEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinFm.Data.stepE4, C.E.isSaturatedE _ hp.1]
  exact SMS.GeneratedBy.map _ (C.E.submSys2 (fun v => (C.E.fin v).2) _ _).1
/-- 改写后证明 BinFm.IntStep (C.E.rHBd p) (k * R)。 -/
theorem mulGeVal (C : A.MvPBall k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : BinFm.IntStep (C.E.rHBd p) (k * R) := by
  rw [← C.E.stepVarEq hp, ← mulEq_120 C]
  exact C.E.oneInfty hp.1
/-- 改写后证明 (C.E.rHBd p).mom1 = ∑ v, (z v).mom1。 -/
theorem eNNRealLeBall (C : A.MvPBall k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : (C.E.rHBd p).mom1 = ∑ v, (z v).mom1 := by
  rw [← C.E.stepVarEq hp, C.E.sum3 hp.1]
  simp [C.lab]
/-- 改写后证明下确界的等式。 -/ theorem idealEqRH (C : A.MvPBall k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.sections (j + 1) ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) j)) := by
  have hp := exMvPEval C hs hQ
  rw [supportMonomEq_22, supportMonomEq_15, BinFm.smsSub2 hp.1, ← C.E.comapSmId5 (extIffLinearCombination C hp) j, SMS.Sub.comapEqSub, inf_comm]
/-- 借助整数运算证明和的等式。 -/ theorem suppEqStep (C : A.MvPBall k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.sections (j + 1)).map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) = (arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := exMvPEval C hs hQ
  have idx : C.E.sectionAt ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [BinFm.Data.sectionAt, mulEq_120, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [arFm2, C.E.stepEqComapNe hp, supportMonomEq_22]
  exact congrArg (fun e => (C.E.sections e).map (BinFm.monomialRow ((s : A.F), (Q : A.F)) e)) idx.symm
/-- 用归纳法证明左端表达式等于 ∑ i ∈ Finset.range n, (n - 1 - i) * a i。 -/ private theorem range26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- 改写后证明左端表达式等于 radius (C.E.rHBd p) ^ 2 - (k * R : ℝ) ^ 2。 -/ theorem rangeEqPow_10 (C : A.MvPBall k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FMS.rank (C.E.sections j) - j * FMS.rank ((C.E.rHBd p).step ((k * R : ℕ) - (j : ℝ)))) =
      radius (C.E.rHBd p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.range12 hp.1, C.E.stepVarEq hp, mulEq_120 C]
  rw [(mulGeVal C hp).powEqRk, A.eNNRealLeMetric, mul_one, Finset.sum_sub_distrib, range26, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring
end SubmodSystemSubCond_3
/-- 由 C 推出 SubmodSystemSubCond_3。 -/ theorem finAux_8 : SubmodSystemSubCond_3 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := SubmodSystemSubCond_3.exMvPEval C hs hQ
  ⟨SubmodSystemSubCond_3.fin C hp, SubmodSystemSubCond_3.mulGeVal C hp, SubmodSystemSubCond_3.eNNRealLeBall C hp,
    fun j => ⟨SubmodSystemSubCond_3.idealEqRH C hs hQ j, SubmodSystemSubCond_3.suppEqStep C hs hQ j⟩, SubmodSystemSubCond_3.rangeEqPow_10 C hp⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M10446
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF RMA Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesIntegralEqCond_7
/-- 改写后证明 A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0。 -/
theorem subEqZero5 (A : SmMask) (q : Nat.Primes) (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明 A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0。 -/ theorem subEqZero4 (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).realizeTop, top]
  exact mul_eq_zero_of_right _ hn
/-- 改写后证明 degLog A q n (⊥ : A.M.Sub Unit) = 0。 -/ theorem degLogEqZero_2 (A : SmMask) (q : Nat.Primes) (n : A.X q) : degLog A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero5 A q n, mul_zero, add_zero]
  exact A.degEqZero
/-- 改写后证明 degLog A q n (⊤ : A.M.Sub Unit) = 0。 -/ theorem degLogEqZero (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    degLog A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero4 A q hn, mul_zero, add_zero]
  exact A.degEqZero2
/-- 求出 A.logAux_2 q n y 的等价表达式。 -/ theorem degLogEq (A : SmMask) (q : Nat.Primes) {n : A.X q} {y : A.M.F} (hn : (A.natNeEval2 q).intE n = 0)
    (hy : A.IsFinGenerated y) : A.logAux_2 q n y = -∫ a, degLog A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.grpPrimes q (y.step a) n :=
    (L2F.intgGtStep3 hy.1 (fun S => A.B.grpPrimes q S n) (subEqZero5 A q n) (subEqZero4 A q hn)).const_mul _
  have hIntegralClosureMvPoly : (A.natNeEval2 q).b y n = ∫ a, A.B.grpPrimes q (y.step a) n := by
    simp only [(A.natNeEval2 q).grpOver2 y hy.1 n hn, NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.intgGtDeg hy
  simp only [SmMask.logAux_2, SmMask.D, degLog, hIntegralClosureMvPoly]
  rw [integral_add hd hb, integral_const_mul]
  simp only [SmMask.idlEqP]
  ring
/-- 求出 ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i 的等价表达式。 -/ theorem iocEqRange2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]
end PrimesIntegralEqCond_7
open PrimesIntegralEqCond_7 in
/-- 改写后证明条件 PrimesIntegralEqCond_7。 -/ theorem degLogStep : PrimesIntegralEqCond_7 := by
  intro A q n y R hn hy hR
  rw [degLogEq A q hn hy, hR.stepEqIoc (degLog A q n) (degLogEqZero_2 A q n) (degLogEqZero A q hn), iocEqRange2 R fun a => degLog A q n (y.step a)]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M80499
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF
namespace MatrixCond_38
/-- 根据条件分段定义 matrixAux_632。 -/ def matrixAux_632 {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0
/-- 求出 (r * BinFm.linMat α β e) i k 的等价表达式。 -/ theorem suppEqSucc {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) : (r * BinFm.linMat α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, BinFm.linMat, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, h₁, h₂, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
end MatrixCond_38
open MatrixCond_38 in
/-- 分情况证明条件 MatrixCond_38。 -/ theorem matrixCond_33 : MatrixCond_38 := by
  intro R _ s Q e
  refine ⟨matrixAux_632 s Q e, ?_, ?_⟩
  · ext i k
    rw [suppEqSucc]
    simp only [matrixAux_632, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have hNeA : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right hNeA, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have hNeA : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hNeA]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [matrixAux_632, ite_eq_left h]⟩
    · exact Or.inl (by simp only [matrixAux_632, ite_eq_right h])
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M70978
open Polynomial Matrix
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF.BinFm
/-- 求出 symMat g (e + 1) * linMat α β e 的等价表达式。 -/ private theorem matrixEq_674 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    symMat g (e + 1) * linMat α β e = linMat (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symMat g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * rowPoly g 0 + C β * rowPoly g 1 := by
    simp only [rowPoly, map_add, map_mul]
    ring
  ext i j
  have hc : (polyMat (C α * rowPoly g 0 + C β * rowPoly g 1) e (e + 1) * symMat g e) i j = (polyMat (C α * rowPoly g 0 + C β * rowPoly g 1) e (e + 1) *ᵥ
        ValNat.prodGt e (rowPoly g 0 ^ (j : ℕ) * rowPoly g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [mat30 (α * g 0 0 + β * g 1 0), hl, hc, ValNat.matEqProdGt _ (ValNat.matLtE g j), suppEqSucc]
  simp only [symMat, ValNat.prodGt, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (fun Q : Polynomial R => Q.coeff i) (by ring)
/-- 利用外延性证明条件 IsCoprimeMatrixCond。 -/ theorem matrixMatrix_7 : IsCoprimeMatrixCond := by
  intro R _ s Q hSMemQ
  obtain ⟨u, v, huv⟩ := hSMemQ
  refine ⟨fun e => symMat !![v, s; -u, Q] e, fun e => symMat !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← matE16, hg, matEqOne3]
  · rw [mat38]
    simp
  · rw [matrixEq_674]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

section -- P.M36216
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace PrimesSupportMonomCond_7
variable (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明 A.B.grpPrimes ℓ (⊥ : A.M.Sub Unit) n = 0。 -/ theorem subEqZero5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明 A.B.grpPrimes ℓ (⊤ : A.M.Sub Unit) n = 0。 -/ theorem subEqZero4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natNeEval2 ℓ).intE n = 0) :
    A.B.grpPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).realizeTop, top]
  exact mul_eq_zero_of_right _ hn
/-- 求出 (A.natNeEval2 ℓ).b y n 的等价表达式。 -/ theorem ioc3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IntStep y R) {n : A.X ℓ} (hn : (A.natNeEval2 ℓ).intE n = 0) :
    (A.natNeEval2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpPrimes ℓ (y.step i) n := by
  rw [(A.natNeEval2 ℓ).grpOver2 y ((suppMonomialIff.2 hy).finFldRange one_pos) n hn]
  simp only [← A.B.realize_eq_pl]
  exact hy.stepEqIoc (fun S => A.B.grpPrimes ℓ S n) (subEqZero5 A ℓ n) (subEqZero4 A ℓ hn)
/-- 求出 matZ A.F (PadicPure.ev u e) 的等价表达式。 -/ theorem matrixEq_728 (u : ℤ) (e : ℕ) : matZ A.F (PadicPure.ev u e) = monomialRow ((u : A.F), 1) e := by
  ext r i
  simp [monomialRow]
/-- 借助整数运算证明和式的归属条件。 -/ theorem iocEqRange3 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, f (E.sectionAt i) =
    ∑ e ∈ Finset.range (2 * E.sumR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.sumR - i).toNat) (fun e => E.sumR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.sectionAt, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)
/-- 逐步推得左端表达式等于 E.sumR + ∑ v, (E.z v).mom1。 -/ theorem rangeEqSum2 : ∑ e ∈ Finset.range (2 * E.sumR), E.matZMod (e + 1) = E.sumR + ∑ v, (E.z v).mom1 := by
  have largeAux := E.addEqSum2 0
  have zero : FMS.rank (E.sections 0) = 0 := by rw [SMS.Sub.sId2 (E.sections 0) ⊥, FMS.rank_bot]
  rw [zero_add (2 * E.sumR)] at largeAux
  refine (Finset.sum_range_sub (fun e => FMS.rank (E.sections e)) _).trans ?_
  rw [zero, largeAux, A.eNNRealLeMetric, Finset.sum_add_distrib]
  simp [Data.sumR, add_comm]
/-- 逐点验证 (E.saturatedHull 0).matUnder 1 z R = 0。 -/ theorem valEqZero243 (z : A.M.F) (R : ℕ) : (E.saturatedHull 0).matUnder 1 z R = 0 := by
  have e : E.saturatedHull 0 = SatF.const ⊥ := SatF.ext (funext fun e' => (E.bot3 e').trans (SatF.constEqBot2 e').symm)
  rw [e, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqBot6, bot_inf_eq, FMS.rank_bot, FMS.rank_bot, mul_zero, sub_zero]
/-- 逐点验证 (E.saturatedHull e).matUnder 1 z R = z.mom1。 -/ theorem topConstEq {z : A.M.F} {R : ℕ} (hz : IntStep z R) {e : ℕ} (he : 2 * E.sumR < e) :
    (E.saturatedHull e).matUnder 1 z R = z.mom1 := by
  have top : E.saturatedHull e = SatF.const ⊤ := SatF.ext (funext fun e' => (E.top5 he e').trans (SatF.constEqTop e').symm)
  rw [top, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqTop, top_inf_eq, mulEqPr, sum7,
    Fin.sum_univ_eq_sum_range fun i => FMS.rank (z.step (R - i)), ← hz.addEqRange, FMS.mass, add_sub_cancel_right]
/-- 求出 (E.h A.eNNRealLeMetric).matUnder 1 z R 的等价表达式。 -/ theorem massEqRange {z : A.M.F} {R : ℕ} (hz : IntStep z R) : (E.h A.eNNRealLeMetric).matUnder 1 z R =
    ∑ e ∈ Finset.range (2 * E.sumR), (E.saturatedHull (e + 1)).matUnder 1 z R - E.sumR * z.mom1 := by
  have ae : (fun a : ℝ => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R - if a < 0 then z.mom1 else 0) =ᵐ[volume]
      fun a => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R - if a ≤ 0 then z.mom1 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, (if (i : ℝ) ≤ 0 then z.mom1 else 0) = E.sumR * z.mom1 := by
    have : (Finset.Ioc (-(E.sumR : ℤ)) E.sumR).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.sumR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [intEqIoc one_pos (r := E.sumR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, iocEqRange3 A E fun e => (E.saturatedHull e).matUnder 1 z R]
  · simp only [div_one, one_mul, Data.sectionAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.sumR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [topConstEq A E hz (by rw [Data.sectionAt]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.sectionAt a = 0 by rw [Data.sectionAt]; omega, valEqZero243, ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]
end PrimesSupportMonomCond_7
open PrimesSupportMonomCond_7 in
/-- 改写后证明条件 PrimesSupportMonomCond_7。 -/ theorem finLab (h : PrimesSupportMonomCond) : PrimesSupportMonomCond_7 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have lab := E.oneInfty hoff.1
  rw [E.stepVarEq hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.sumR)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [ioc3 A ℓ lab ((A.natNeEval2 ℓ).intgIdL _ 0).2.1]
  simp only [E.stepEqComapNe hoff, ← matrixEq_728]
  rw [iocEqRange3 A E fun e => A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (PadicPure.ev u e))) _, massEqRange A E hz, rangeToReal]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, rangeEqSum2 A E]
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

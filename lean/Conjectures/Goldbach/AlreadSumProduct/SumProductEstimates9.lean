import Conjectures.Goldbach.AlreadSumProduct.PadicValuations
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates3
import Conjectures.Goldbach.AlreadSumProduct.DegreeOneCharPStep2
import Conjectures.Goldbach.AlreadSumProduct.WittCoordinateIdeals
import Conjectures.Goldbach.AlreadSumProduct.ParameterDependence
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination6
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates4
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution4
import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution5
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates5
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates6

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 用有界高度点的数量及例外集的大小排除局部聚集。在给定乘积后估计无穷位大小分类的条件熵。控制局部坐标代换产生的次数变化。 -/

/- P.M92750 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain
namespace TsumEqFinsumNormEqProdTheory
variable {L : Type} [Field L] [NumberField L]
/-- 证明 valIdL w (a * b) = valIdL w a + valIdL w b。 -/ theorem orderEq_2 (w : PrA L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : valIdL w (a * b) = valIdL w a + valIdL w b := by
  unfold valIdL
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring
/-- 给出 valIdL w (∏ i ∈ s, f i) 的等价表达式。 -/ theorem cardGt_6 {ι : Type} (w : PrA L) (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    valIdL w (∏ i ∈ s, f i) = ∑ i ∈ s, valIdL w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valIdL]
  | insert a s hasAux ih =>
    rw [Finset.prod_insert hasAux, Finset.sum_insert hasAux,
      orderEq_2 w (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
/-- 证明 valIdL w (n : L) = 0。 -/ theorem valuationEqEqZero {w : PrA L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : ¬ q ∣ n) :
    valIdL w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have hvalAux : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [valIdL, hvalAux]
/-- 给出 valIdL w (n : L) 的等价表达式。 -/ theorem valuationEqEqPadicValNat {w : PrA L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : n ≠ 0) :
    valIdL w (n : L) = padicValNat q n * valIdL w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have hq0Aux : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hpowA : valIdL w ((q : L) ^ k) = k * valIdL w (q : L) := by
    unfold valIdL
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, orderEq_2 w (pow_ne_zero k hq0Aux) (Nat.cast_ne_zero.2 hm0), hpowA,
    valuationEqEqZero hq hm, Nat.padicValNat_def, Nat.multiplicity_mul (pow_ne_zero k hq.1.ne_zero) hm0,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hm]
  simp
/-- 给出 valIdL w (r : L) 的等价表达式。 -/ theorem valuationEqEqPadicValRat_2 {w : PrA L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    valIdL w (r : L) = padicValRat q r * valIdL w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : valIdL w (r.num : L) = valIdL w (r.num.natAbs : L) := by
    unfold valIdL
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have hdivAux : valIdL w (r : L) = valIdL w (r.num : L) - valIdL w (r.den : L) := by
    rw [Rat.cast_def]
    unfold valIdL
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [hdivAux, habs, valuationEqEqPadicValNat hq hnum, valuationEqEqPadicValNat hq r.den_nz, padicValRat, padicValInt,
    Nat.padicValNat_def, Nat.padicValNat_def]
  push_cast
  ring
/-- 证明 valIdL w (q : L) 非零。 -/ theorem valueNeZero_150 {w : PrA L} {q : ℕ} (hq : Over w q) : valIdL w (q : L) ≠ 0 := by
  have hq0Aux : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have diffExp := (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hq0Aux) one_ne_zero).2 hlt
  rw [WithZero.log_one] at diffExp
  unfold valIdL
  omega
variable [IsGalois ℚ L]
/-- 化简左端为 padicValRat q (Algebra.norm ℚ y)。 -/ theorem sumEqPadicValRat_2 {w : PrA L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, pMemIdeal w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hsum : ∑ g : L ≃ₐ[ℚ] L, valIdL w (g y) = padicValRat q (Algebra.norm ℚ y) * valIdL w (q : L) := by
    rw [← cardGt_6 w _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
      eq_ratCast, valuationEqEqPadicValRat_2 hq hN]
  have hNeA : (valIdL w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (valueNeZero_150 hq)
  rw [finsum_eq_sum_of_fintype]
  unfold pMemIdeal
  rw [← Finset.sum_div, ← Int.cast_sum, hsum, Int.cast_mul, mul_div_cancel_right₀ _ hNeA]
/-- 将左端的有限支撑和写成右端的对数。 -/ theorem primesEqLog (w : Nat.Primes → PrA L) (hw : ∀ q : Nat.Primes, Over (w q) q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, pMemIdeal (w q) q (g y) * Real.log q =
      Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have htermA : ∀ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, pMemIdeal (w q) q (g y) * Real.log q =
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, sumEqPadicValRat_2 (hw q) hy]
  have hfin : (Function.support fun q : Nat.Primes =>
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ)).Finite :=
    (IntegerPointTransfer.TsumEqFinsumMemDivisorsTheory.primesDistinct hN).subset fun q hq h => hq (by simp [h])
  have hsum := (IntegerPointTransfer.TsumEqFinsumMemDivisorsTheory.hasSumGtPadicValRat hN).tsum_eq
  rw [tsum_eq_finsum hfin] at hsum
  rw [finsum_congr htermA, hsum]
/-- 给出有限支撑和的等价表达式。 -/ theorem logEq_211 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g y)‖ = -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_neg_distrib,
    ← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast,
    Complex.norm_ratCast]
end TsumEqFinsumNormEqProdTheory
open TsumEqFinsumNormEqProdTheory in
/-- 证明条件 NumFieldIsGaloisCond_13。 -/ theorem unfoldPrimesLog : NumFieldIsGaloisCond_13 := by
  intro L _ _ _ w τ y hw hy
  unfold primesLog_2
  simp only [id]
  rw [primesEqLog w hw hy, logEq_211 τ hy, add_neg_cancel, zero_div]
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M95473 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
section MvPowerSeriesCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}
/-- 化简左端为 (valuationLtOne_15 p f).det。 -/ private theorem matrixGtPderiv (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (valuationLtOne_15 p f).det := by
  rw [RingHom.map_det]
  rfl
/-- 证明 analyticAtMatrix p v 为正。 -/ private theorem valuePos_77 {m : ℕ} (v : Fin s × Fin m) : 0 < analyticAtMatrix p v := by
  unfold analyticAtMatrix
  have := (Fact.out : p.Prime).pos
  positivity
/-- 以 g 作为总次数的上界。 -/ private theorem totalDegreeLeG {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (valuationLtOne_15 p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((pderivEqZero l (f i)).trans (hf i))
open Classical in
/-- 区分条件成立与否，分段定义 pre。 -/ private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0
/-- 证明 algebraMap R F (pre r) = r。 -/ private theorem algebraMapEqR {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec
/-- 证明 pre (0 : F) = (0 : R)。 -/ private theorem preEq_2 {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebraMapEqR ⟨0, map_zero _⟩, map_zero])
end MvPowerSeriesCond
section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 证明所列各项赋值条件。 -/ private theorem fractionRingMvPoly_4 {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (valuationLtOne_15 p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    arithmeticAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (submodAux_137 (FractionRing (MvPolynomial (Fin (t + 1)) K))) (analyticAtMatrix p) 1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      arithmeticAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (carrierAlgebraMap (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det)
          (analyticAtMatrix p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      arithmeticAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvPolyAux_29 (dep4 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det hΔ)
          (analyticAtMatrix p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hd0Aux : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (mvPolyWittVector_2 F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (mvPolyWittVector_2 F (t + 1) m)).injective p
  set S := mvPolyWittVector_2 F (t + 1) m with hS
  have hcSImpl : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have hLtAux_10 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (submodAux_137 F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((valuationLtOne_15 p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using adjugateLeMul (valuationLtOne_15 p f) (totalDegreeLeG f hf) i l
  have hinv : ∀ k i l, algebraMapDet p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((valuationLtOne_15 p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [algebraMapDet, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd0Aux, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), mvPolyAux_74 (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [mvPolyAux_74, hk, dite_true]
  have hCastPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hToNatEqAlgebraMap : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (carrierAlgebraMap (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have hPowEqAlgebraMap_2 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (dep4 (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have hMulDistinct_2 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have hNatBd : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneSubmod F) _ _)
    (fun r => by rw [hcSImpl]; exact mvPolyMembership_4 _ _ (hLtAux_10 _ le_rfl)) 0 1 0 0
    (fun l => mvPolyMembership_4 _ _ (hLtAux_10 _ le_rfl))
    (fun k i l => mvPolyMembership_4 _ _ (hLtAux_10 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert mvPolyMembership_3 (submodAux_137 F) (analyticAtMatrix p) 1 (l, ⟨k, hk⟩) using 2
      simp [analyticAtMatrix])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneAux_17 Δ) _ _)
      (fun r => by
        rw [hcSImpl]
        exact mvPolyMembership_4 _ _ (hToNatEqAlgebraMap _ (algebraMap K R r) le_rfl (by simp [hMulDistinct_2])))
      0 2 1 1
      (fun l => mvPolyMembership_4 _ _ (hToNatEqAlgebraMap _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => mvPolyMembership_4 _ _ (by
        rw [hNatBd]
        exact hToNatEqAlgebraMap _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotoneMvPoly_2 (monotoneAux_17 Δ) _ _ ?_
          (mvPolyMembership_3 (carrierAlgebraMap (L := F) Δ) (analyticAtMatrix p) 0 _)
        have := hCastPos k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine powMembership_6 (F := F) p f g hf m _ (monotoneMvPoly_2 (monotoneDep Δ hΔ) _ _)
      (fun r => by
        rw [hcSImpl]
        exact mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ 0 (algebraMap K R r) (by simp [hMulDistinct_2])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => mvPolyMembership_4 _ _ (hPowEqAlgebraMap_2 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((valuationLtOne_15 p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((valuationLtOne_15 p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [hCastPos k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine monotoneMvPoly_2 (monotoneDep Δ hΔ) _ _ ?_
          (mvPolyMembership_3 (dep4 (L := F) Δ hΔ) (analyticAtMatrix p) 0 _)
        have := hCastPos k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i
end Bounds
section hexistsAux
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 给出代入值的等价表达式。 -/ private theorem fractionRingMvPoly_5 {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (valuationLtOne_15 p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (valuationLtOne_15 p f).det ^ (2 * analyticAtMatrix p v)) *
        arithmeticAux_85 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det ^ (2 * analyticAtMatrix p v) * (x v.1).coeff (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  obtain ⟨hι, hgen⟩ := letIAux_6 p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let unitGt : Fin (t + 1) × Fin m → U := fun v' =>
    (mvPolyWittVector p K (specCommRingCat p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have hRenameEq_4 : rename (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * analyticAtMatrix p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ unitGt (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2
  have hMvPolyEq_11 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have hContinuousAtEqContinuousAtConst : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, hMvPolyEq_11, aeval_X]
  have hMatrixEq_18 : ∀ v', ψ (unitGt v') = (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have hmapAux := wittVectorEqSubfield p ψ (specCommRingCat p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (specCommRingCat p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact hMvPolyEq_11 l n
    rw [hx] at hmapAux
    rw [← hmapAux, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun prodEqZero : Fin (t + 1) × ℕ => (x prodEqZero.1).coeff prodEqZero.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← hMvPolyEq_11, ← map_pow, ← map_mul, hRenameEq_4, ← AlgHom.coe_toRingHom, eval₂_comp_left, hContinuousAtEqContinuousAtConst]
  congr 1
  funext v'
  exact hMatrixEq_18 v'
end hexistsAux
/-- 证明条件 PrimeCharPCond_29。 -/ theorem eqZeroOrPos_3 : PrimeCharPCond_29 := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hHexists : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A),
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det := by
    intro A _ _ x
    rw [coeffEqAeval_3, matrixGtPderiv]
  by_cases hΔ : (valuationLtOne_15 p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [hHexists, hΔ, map_zero, zero_pow (by have := valuePos_77 (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (valuationLtOne_15 p f).det with hPeriodPairEq_2
  set d : F := algebraMap R F Δ with hd
  have hCastPos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := detLeCard_2 (valuationLtOne_15 p f) (fun _ => g) (totalDegreeLeG f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hWdef : ∀ v : Fin (t + 1) × Fin m,
      ((analyticAtMatrix p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := fun v => by
    simp [analyticAtMatrix]
  let ξ : Fin (t + 1) × Fin m → mvPolyWittVector_2 F (t + 1) m := fun v => arithmeticAux_85 (F := F) p f m v.2 v.1
  let finIdx : Fin (t + 1) × Fin m → mvPolyWittVector_2 F (t + 1) m := fun v => C (d ^ (2 * analyticAtMatrix p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have integerAux_16 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' integerAux_16, pow_add, Nat.add_sub_cancel' integerAux_16]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (finIdx v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * analyticAtMatrix p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := hCastPos v.2
      have hw := hWdef v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → mvPolyWittVector_2 R (t + 1) m := fun v =>
    ∑ b ∈ (finIdx v).support, monomial b (pre ((finIdx v).coeff b))
  have hPowerSeriesEq_3 : ∀ v b, (η v).coeff b = pre ((finIdx v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, preEq_2 hinj]
  have hAlgebraMapEq_72 : ∀ v, map (algebraMap R F) (η v) = finIdx v := fun v => by
    ext b
    rw [coeff_map, hPowerSeriesEq_3, algebraMapEqR (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, hPowerSeriesEq_3] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, preEq_2 hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [hWdef] at h1
    push_cast at h1 ⊢
    linarith
  · rw [hPowerSeriesEq_3]
    have hr := (fractionRingMvPoly_4 f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * analyticAtMatrix p v) = algebraMap R F (pre ((finIdx v).coeff b)) := by
      rw [algebraMapEqR (hexists v b)]
      change _ = (C (d ^ (2 * analyticAtMatrix p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases totalDegreeEqZero_3 Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((finIdx v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * analyticAtMatrix p v : ℕ) : ℤ) := by
        have hw := hWdef v
        have hq := hCastPos v.2
        have hLe_2 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * analyticAtMatrix p v ≤ 4 * (t + 1 + 1) * (g + 1) * analyticAtMatrix p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [hHexists]
    exact fractionRingMvPoly_5 f m hΔ η hAlgebraMapEq_72 A x v
end Arithmetic.V.SubIffFam
end
end

/- P.M44024 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.SubIffFam.PrimeCharPCond_9
section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]
/-- 区分条件成立与否，分段定义 mvPolyElimInr_7。 -/ private def mvPolyElimInr_7 (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
    (v : inrE fun _ : ι => m + 1) : MvPolynomial (inrE fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (coeffAux_4 (m := m) x v)
  else mvPolyElimInr_3 T x (expAux_29 (m := m) ρ v.1.1 v.1.2)
omit [Fact p.Prime] in
/-- 给出代入值的等价表达式。 -/ private theorem evalEqAdd_2 (T : Finset ι) (x : Pt p ι Ω) (q : MatCoeffCarrier K (m + 1) ι) :
    eval (coeffAux_4 x) (mvPolyElimInr_3 T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [mvPolyElimInr_3, ev, aeval_X]
    split_ifs <;> simp [coeffAux_4]
omit [Fact p.Prime] in
/-- 证明条件 mvPolyElimInr_3。 -/ private theorem aevalX_3 (T : Finset ι) (x : Pt p ι Ω) (u : inrE fun _ : ι => m + 1) :
    mvPolyElimInr_3 (K := K) T x (X u) = if u.1.1 ∈ T then C (coeffAux_4 x u) else X u :=
  aeval_X _ _
omit [Fact p.Prime] in
/-- 归纳得 pderiv w (mvPolyElimInr_3 T x q) = 0。 -/ private theorem pderivEqZero_9 (T : Finset ι) (x : Pt p ι Ω)
    (q : MatCoeffCarrier K (m + 1) ι) {w : inrE fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (mvPolyElimInr_3 T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, aevalX_3]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]
omit [Fact p.Prime] in
/-- 给出 pderiv w (mvPolyElimInr_3 T x q) 的等价表达式。 -/ private theorem pderivEq_11 (T : Finset ι) (x : Pt p ι Ω)
    (q : MatCoeffCarrier K (m + 1) ι) {w : inrE fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (mvPolyElimInr_3 T x q) = mvPolyElimInr_3 T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, aevalX_3]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]
omit [DecidableEq ι] in
/-- 给出 (mvPolyWittVector p K y F).coeff j 的等价表达式。 -/ private theorem coeffEq_44 {S : Type} [CommRing S] [Algebra K S] {y y' : Pt p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (mvPolyWittVector p K y F).coeff j = (mvPolyWittVector p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (mvPolyWittVector p K y F) =
      WittVector.truncate (j + 1) (mvPolyWittVector p K y' F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this
omit [DecidableEq ι] in
/-- 化简左端为 0。 -/ private theorem pderivExp (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : inrE fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (expAux_29 (m := m) ρ i j) = 0 := by
  classical
  set ψ : MatCoeffCarrier K (m + 1) ι →ₐ[K] MatCoeffCarrier K (m + 1) ι := aeval fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (expAux_29 (m := m) ρ i j) = expAux_29 (m := m) ρ i j := by
    have e1 : ψ (expAux_29 (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)) =
        mvPolyWittVector p K (fun l => WittVector.map ψ.toRingHom (aevalId p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [mvPolyWittVector, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, expAux_29]
    refine coeffEq_44 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : inrE (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]
/-- 证明左端非零。 -/ private theorem matrixNeZero_31 [CharP K p] [Fintype ι] [Fintype (inrE fun _ : ι => m + 1)]
    [DecidableEq (inrE fun _ : ι => m + 1)] (wittVector_118 : PrimeCharPCond_39)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : Pt p ι Ω)
    (hEt : AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : inrE (fun _ : ι => m + 1) =>
      eval (coeffAux_4 x) (pderiv w (mvPolyElimInr_7 T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (inrE fun _ : ι => m + 1) =>
    eval (coeffAux_4 x) (pderiv w (mvPolyElimInr_7 T ρ x v)) with hM
  have pderiv11 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (inrE fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w hvAux
    simp [hM, mvPolyElimInr_7, hvAux, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (inrE fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (expAux_29 (m := m) ρ v.1.1 v.1.2)) := by
    intro v w hvAux
    simp only [hM, Matrix.of_apply, mvPolyElimInr_7, ite_eq_right hvAux]
    split_ifs with hw
    · rw [pderivEqZero_9 T x _ hw, map_zero]
    · rw [pderivEq_11 T x _ hw, evalEqAdd_2]
  let b : (inrE fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have hlev : ∀ v : (inrE fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases hvAux : v.1.1 ∈ T
    · rw [hT v w hvAux, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w hvAux]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right hvAux, ite_eq_right hw] at hvw
          have := hlev v; have := hlev w
          omega
        rw [pderivExp ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let matrixFderiv : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have reflAux_10 : matrixFderiv.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := hEt.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, matrixFderiv, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v hvAux
    have h1 := hlev v
    have h2 := hlev v₀
    simp only [b] at hvAux
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at hvAux ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have hvAux : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (hvAux v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (hvAux v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (matrixFderiv.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (hvAux v).1, ite_eq_right (hvAux w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (hvAux ⟨_, hvb⟩).2
      obtain rfl : j' = L := (hvAux ⟨_, hwb⟩).2
      exact wittVector_118 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show matrixFderiv.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix matrixFderiv from rfl,
      ← RingHom.map_det]
    exact fun h => reflAux_10 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))
omit [DecidableEq ι] in
/-- 选取满足所列约束的 s。 -/ private theorem existsMvPolySupported [CharP K p] [Fintype ι] (wittVector_118 : PrimeCharPCond_39)
    (wittVector_117 : PrimeInjectiveCond_2) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
    (hEqAux : ∀ i ∉ T, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0)
    (hEt : AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : MatCoeffCarrier K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : MatCoeffCarrier K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := inrE fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := mulMemIdeal (mvPolyElimInr_7 (m := m) T ρ x) (coeffAux_4 x)
    (fun v => by
      unfold mvPolyElimInr_7
      split_ifs with h
      · simp
      · rw [evalEqAdd_2, expAux_29, aevalEqEqCoeff x (ρ v.1.1) v.2]
        simpa using hEqAux v.1.1 h v.1.2 v.2)
    (matrixNeZero_31 wittVector_118 T ρ x hEt)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (coeffAux_4 (m := m) x v) else X v
  have hWittVector_2 : ∀ q : MatCoeffCarrier K (m + 1) ι, σ (mvPolyElimInr_3 T x q) = mvPolyElimInr_3 T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [mvPolyElimInr_3, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have hEvalEq_18 : ∀ q, eval (coeffAux_4 x) (σ q) = eval (coeffAux_4 x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine wittVector_117 p m K Ω ι T x hInj G f (σ s₀) (by rwa [hEvalEq_18]) ?_
  have h1 := hmul (mvPolyElimInr_3 T x f) (by rw [evalEqAdd_2, hf])
  have h2 : σ (s₀ * mvPolyElimInr_3 T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (mvPolyElimInr_7 (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, hWittVector_2, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold mvPolyElimInr_7
  split_ifs with h
  · simp [σ, h]
  · rw [hWittVector_2]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩
end Key
/-- 证明条件 ArithCondCond_9。 -/ theorem charPCharPOfInjectiveAlgebraMap_2 : ArithCondCond_9 := by
  intro wittVector_118 wittVector_117 ihxAux_2 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J hEqAux hEt hInj hSubmodCompletionWitt t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with hLamBd4
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, rowAux (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', mvPolyWittVector, MvPolynomial.eval_map] using hEqAux i hi
  have h2 : AevalPderivCond T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v hvAux hkerAux => hEt.2 v hvAux fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact hEt.1 i hi
    · have := hkerAux i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, mvPolyWittVector] using hSubmodCompletionWitt i hi k
  obtain ⟨x', hgateAux, hAb⟩ := ihxAux_2 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', hgateAux, fun f hf => ?_⟩
  obtain ⟨s, hs, hsfImpl⟩ := existsMvPolySupported wittVector_118 wittVector_117 T ρ x hEqAux hEt hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (idealAux_11 (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change HermiteH p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [aevalEqEqCoeff x' (ρ i) hj]
    have := hAb i hi j (by omega)
    convert this using 2
    simp only [ρ', mvPolyWittVector, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : HermiteH p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle hsfImpl
  rw [map_mul] at hmem
  refine HermiteH.aAux ?_ hmem
  rw [constantCoeffEqAdd_2 hgateAux]
  exact hs
end Arithmetic.V.SubIffFam
end
end

/- P.M67610 -/
section
namespace Arithmetic.V.SubIffFam
/-- 证明条件 ArithCond_28。 -/ theorem arithmeticCond_17 : ArithCond_28 :=
  charPCharPOfInjectiveAlgebraMap_2 charPCharPOfInjectiveAlgebraMap htmemToRingHom
end Arithmetic.V.SubIffFam
end

/- P.M55419 -/
section
namespace Arithmetic.V.SubIffFam
/-- 由 monotoneLeRfl 推出 MonotoneCondCond。 -/ theorem arithmeticAux_17 : MonotoneCondCond := monotoneLeRfl
/-- 由 unfoldLtOrGe 推出 PrimeENNRealCond。 -/ theorem arithmeticAux_164 : PrimeENNRealCond := unfoldLtOrGe
/-- 由 hZtopHtail 推出 ComputableAddSubgroupCond。 -/ theorem heightOneSpectrumVal_7 : ComputableAddSubgroupCond :=
  hZtopHtail
    (fun p _ => Arithmetic.submoduleMatrix.elim2.arithmeticSubmodMatrix_33 p (Arithmetic.submoduleMatrix.elim2.primeArith_2 p)
      (Arithmetic.submoduleMatrix.elim2.primeArith_3 p) (Arithmetic.submoduleMatrix.elim2.primeArith_5 p))
    arithmeticAux_164
/-- 由 eqZeroOrPos_3 推出 PrimeCharPCond_29。 -/ theorem arithmeticAux_101 : PrimeCharPCond_29 := eqZeroOrPos_3
/-- 由 arithmeticAux_81 推出 PrimeCharPCond_24。 -/ theorem arithmeticSubmodMatrix_7 : PrimeCharPCond_24 :=
  arithmeticAux_81
    (fun p _ K _ _ => ⟨Arithmetic.submoduleMatrix.elim2.coordBlowupSubst p K,
      Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_5 p K Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree,
      Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_6 p K (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeAux_4 p) Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree,
      Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_4 p K (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeAux_4 p) Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree⟩)
    heightOneSpectrumVal_7 arithmeticAux_101
/-- 由 aevalWittVector 推出 PrimeShiftCond。 -/ theorem arithmeticAux_143 : PrimeShiftCond := aevalWittVector
/-- 由 aevalX 推出 PrimeCharPCond_4。 -/ theorem aevalX_2 : PrimeCharPCond_4 := aevalX
/-- 由 aevalCoeff_2 推出 PrimeCharPCond_58。 -/ theorem aevalCoeff_4 : PrimeCharPCond_58 := aevalCoeff_2 aevalX_2
/-- 由 arithmeticCond_17 推出 PrimeCharPCond_9。 -/ theorem aevalCoeff : PrimeCharPCond_9 := arithmeticCond_17 aevalCoeff_4
/-- 由 subalgebraCharP 推出 PrimeCharPCond_13。 -/ theorem evalEq_25 : PrimeCharPCond_13 := subalgebraCharP aevalX_2 arithmeticAux_143
/-- 由 hlengthCharP 推出 PrimeCharPCond_61。 -/ theorem aevalCoeff_3 : PrimeCharPCond_61 := hlengthCharP aevalX_2 arithmeticAux_143 aevalCoeff_4
/-- 由 outPrime_9 推出 FromBlocksDetCondition。 -/ theorem polyAux_3 : FromBlocksDetCondition := outPrime_9
/-- 由 univCoeffEq 推出 PrimeCharPCond_12。 -/ theorem aevalXArith : PrimeCharPCond_12 := univCoeffEq aevalX_2 arithmeticAux_143
/-- 由 hspanCharP 推出 PrimeCharPCond_7。 -/ theorem evalEqAevalCoeff : PrimeCharPCond_7 :=
  hspanCharP evalEq_25 aevalCoeff_3 polyAux_3 aevalXArith
end Arithmetic.V.SubIffFam
end

/- P.M23267 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Corollaries.SumProduct.SumPiFinsetApplyMapOrderEmbOfFinTheory
open scoped Classical
/-- 以无穷位贡献 log 2 和各有限位的加权偏差控制同组元素之商的平均高度。 -/ private theorem clsLeAffineHeight {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ) (K₁ : ℝ) (R₀ : ℕ)
    (hNeA : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ) (hValueNonneg_64 : ∀ Γ, 0 ≤ wt Γ) (hClsEqOne : ∑ Γ ∈ cls, wt Γ = 1)
    (hEvalE7 : ∀ Γ ∈ cls, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, signedOrder q c = signedOrder q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c')
    (hm : ∀ q ∈ S, ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q) :
    ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) := by
  set d : ℝ := (finrank ℚ K : ℝ) with hSubEqD
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have diffExp : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ logNorm q := fun q => Real.log_natCast_nonneg _
  set g : Finset K → K → ℝ := fun Γ c => ∑ q ∈ S, logNorm q * |(signedOrder q c : ℝ) - m q Γ| with finitePlaceLog_9
  have hLogEqBy_10 : ∀ Γ : Finset K, (∑ c ∈ Γ, g Γ c) / #Γ =
      ∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ) := by
    intro Γ
    rw [finitePlaceLog_9]
    simp only
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have hMap_294 : ∀ Γ ∈ cls, (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * (∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ)) / d := by
    intro Γ hΓ
    obtain ⟨hCls_9, h0⟩ := hNeA Γ hΓ
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast hCls_9.card_pos
    have pair27 : ∀ c₀ ∈ Γ, ∀ c ∈ Γ, affineHeight (c / c₀) ≤ Real.log 2 + (g Γ c + g Γ c₀) / d := by
      intro c₀ hc₀ c hc
      have h := hcDivNeZero K S c₀ c (fun h => h0 (h ▸ hc₀)) (fun h => h0 (h ▸ hc)) (hEvalE7 Γ hΓ c₀ hc₀ c hc).1
        (hEvalE7 Γ hΓ c hc c₀ hc₀).2
      rw [← hSubEqD] at h
      refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hd.le))
      rw [finitePlaceLog_9]
      simp only
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      have := abs_sub_le (signedOrder q c : ℝ) (m q Γ) (signedOrder q c₀)
      rw [abs_sub_comm (m q Γ : ℝ)] at this
      nlinarith [diffExp q]
    have hsum : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀) ≤
        ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) :=
      sum_le_sum fun c₀ hc₀ => sum_le_sum fun c hc => pair27 c₀ hc₀ c hc
    have hcomp : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      ring
    rw [← hLogEqBy_10, div_le_iff₀ (by positivity)]
    have : (Real.log 2 + 2 * ((∑ c ∈ Γ, g Γ c) / #Γ) / d) * (#Γ : ℝ) ^ 2 =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      field_simp
    linarith
  calc ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2
      ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum fun Γ hΓ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hMap_294 Γ (mem_filter.1 hΓ).1) (hValueNonneg_64 Γ)
    _ ≤ ∑ Γ ∈ cls, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => mul_nonneg (hValueNonneg_64 Γ) ?_
        have : 0 ≤ ∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ) :=
          sum_nonneg fun q _ => mul_nonneg (diffExp q) (div_nonneg (sum_nonneg fun c _ => abs_nonneg _)
            (Nat.cast_nonneg _))
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
    _ = Real.log 2 + 2 * (∑ q ∈ S, logNorm q * ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ) / d := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hClsEqOne, one_mul]
        congr 1
        have e : ∀ Γ ∈ cls, wt Γ * (2 * (∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ)) / d) =
            2 * (∑ q ∈ S, logNorm q * (wt Γ * (∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ)) / d := by
          intro Γ _
          rw [show ∑ q ∈ S, logNorm q * (wt Γ * (∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ) =
              wt Γ * ∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ) from by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring]
          ring
        rw [sum_congr rfl e, ← sum_div, ← mul_sum, sum_comm]
        simp_rw [← mul_sum]
    _ ≤ Real.log 2 + 2 * (∑ q ∈ S, logNorm q * (K₁ * Δ q)) / d := by
        gcongr with q hq
        · exact diffExp q
        · exact hm q hq
    _ = Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) := by
        simp only [mul_sum, sum_div]
        congr 1
        exact sum_congr rfl fun q _ => by ring
/-- 固定分母，用有界高度点的数目给出大集合中商的平均高度下界。 -/ private theorem affineHeightBound_22 {K : Type} [Field K] [NumberField K] (Γ : Finset K) (H : ℝ) (M : ℕ)
    (hH : 0 ≤ H) (h0 : (0 : K) ∉ Γ) (hNeA : Γ.Nonempty)
    (hM : ∀ U : Finset K, (∀ x ∈ U, affineHeight x ≤ H) → #U ≤ M) (hΓ : 2 * M ≤ #Γ) :
    H / 2 ≤ (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hg : ∀ x : K, 0 ≤ affineHeight x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hProdPosEq : (0 : ℝ) < #Γ := by exact_mod_cast hNeA.card_pos
  have key : ∀ c₀ ∈ Γ, (#Γ : ℝ) * H / 2 ≤ ∑ c ∈ Γ, affineHeight (c / c₀) := by
    intro c₀ hc₀
    have hPowerSeriesDistinct_2 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
    have finsuppSingle_53 : #(Γ.filter fun c => affineHeight (c / c₀) ≤ H) ≤ M := by
      have hinj : Set.InjOn (fun c => c / c₀) (Γ.filter fun c => affineHeight (c / c₀) ≤ H : Set K) := by
        intro x _ y _ hxy
        simpa [div_left_inj' hPowerSeriesDistinct_2] using hxy
      rw [← card_image_of_injOn hinj]
      apply hM
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hc).2
    have hsplit := card_filter_add_card_filter_not (s := Γ) (fun c => affineHeight (c / c₀) ≤ H)
    have exp151 : ((#Γ : ℝ) - M) * H ≤ ∑ c ∈ Γ with ¬ affineHeight (c / c₀) ≤ H, affineHeight (c / c₀) := by
      have h1 : ∑ c ∈ Γ with ¬ affineHeight (c / c₀) ≤ H, H ≤ ∑ c ∈ Γ with ¬ affineHeight (c / c₀) ≤ H, affineHeight (c / c₀) :=
        sum_le_sum fun c hc => le_of_lt (not_le.1 (mem_filter.1 hc).2)
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : (#Γ : ℝ) - M ≤ #(Γ.filter fun c => ¬ affineHeight (c / c₀) ≤ H) := by
        have e1 : (#Γ : ℝ) = #(Γ.filter fun c => affineHeight (c / c₀) ≤ H) + #(Γ.filter fun c => ¬ affineHeight (c / c₀) ≤ H) := by
          exact_mod_cast hsplit.symm
        have e2 : (#(Γ.filter fun c => affineHeight (c / c₀) ≤ H) : ℝ) ≤ M := by exact_mod_cast finsuppSingle_53
        linarith
      nlinarith
    have hrestA : ∑ c ∈ Γ with ¬ affineHeight (c / c₀) ≤ H, affineHeight (c / c₀) ≤ ∑ c ∈ Γ, affineHeight (c / c₀) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hg _
    have hM2 : (2 * M : ℝ) ≤ #Γ := by exact_mod_cast hΓ
    nlinarith
  have hallAux : (#Γ : ℝ) * (#Γ * H / 2) ≤ ∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀) := by
    have := sum_le_sum key
    rwa [sum_const, nsmul_eq_mul] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith
/-- 用非例外点的赋值和估计限制平均高度，与大集合的高度下界矛盾。 -/ private theorem notLogLogPos (r : ℕ) (κ K₁ A ε clsAux_21 : ℝ) (k E M D R₀ : ℕ) (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hA : 0 ≤ A) (hPowEq_24 : ε = κ ^ 2 / (384 * K₁)) (hValueNonneg_126 : 0 ≤ clsAux_21)
    (hk : 8 * (r + 16 * A * K₁ / κ + 1) / κ ≤ k)
    (hSU : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ k' ≤ k,
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (s : K) (u : Fin k' → K) (T : ℝ), 0 ≤ T → s ≠ 0 →
      (∀ j, u j ≠ 0 ∧ u j ≠ 1) → (∀ q ∉ S, signedOrder q s = 0 ∧ ∀ j, signedOrder q (u j) = 0) → affineHeight s ≤ T →
      (∀ j, affineHeight (u j) ≤ T) → ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (signedOrder q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤
          ∑ q ∈ S, logNorm q + A * T + ε * ∑ j, affineHeight (u j) + clsAux_21)
    (hM : ∀ (K : Type) [Field K] [NumberField K] (U : Finset K), finrank ℚ K ≤ r →
      (∀ x ∈ U, affineHeight x ≤ 8 * (Real.log 2 + 2 * K₁ * (8 * (A + ε * k) * Real.log 2 / κ + clsAux_21)) + 1) → #U ≤ M)
    (hD : ∀ (K : Type) [Field K] [CharZero K] (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (hOneBound_53 : 1 ≤ R₀) (hMulBound_64 : 2 * M ≤ R₀) (realAux_181 : 4 * ((D : ℝ) + k) / κ ≤ R₀)
    (K : Type) [Field K] [NumberField K] (hdegAux : finrank ℚ K ≤ r) : ¬ WeightedCluster K κ K₁ R₀ := by
  have hε : 0 < ε := by rw [hPowEq_24]; positivity
  have hLog3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ₁ : ℝ := 8 * (A + ε * k) * Real.log 2 / κ + clsAux_21 with logAux_190
  have hSizeLePow : 0 ≤ ρ₁ := by positivity
  set H₀ : ℝ := Real.log 2 + 2 * K₁ * ρ₁ with logAux_188
  have memSpanPair : 0 ≤ H₀ := by positivity
  clear_value ρ₁ H₀
  rintro ⟨cls, wt, S, Δ, m, hNeA, hValueNonneg_64, hClsEqOne, hEvalE7, hbig, hS⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hdr : (finrank ℚ K : ℝ) ≤ r := by exact_mod_cast hdegAux
  have hLogBound_38 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ logNorm q := fun q => Real.log_natCast_nonneg _
  -- 以素理想的对数范数加权各位尺度，除以域次数，使总量可与绝对高度比较。
  set ρ : ℝ := (∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K with faAux_2
  have kAux : 0 ≤ ρ := div_nonneg (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hLogBound_38 q)) hd.le
  set H₁ : ℝ := Real.log 2 + 2 * K₁ * ρ with logAux_187
  have hH₁ : 0 < H₁ := by positivity
  set T : ℝ := 8 * H₁ / κ with hSubmatrixSucc
  have hT : 0 < T := by positivity
  clear_value ρ H₁ T
  set B : ℝ := r * ρ + A * T + ε * k * T + clsAux_21 with maxAux_117
  have hB : 0 ≤ B := by positivity
  clear_value B
  have hLogEqBy_91 : ∑ q ∈ S, logNorm q ≤ r * ρ := by
    have h1 : ∑ q ∈ S, logNorm q ≤ ∑ q ∈ S, (Δ q : ℝ) * logNorm q :=
      sum_le_sum fun q hq => le_mul_of_one_le_left (hLogBound_38 q) (by exact_mod_cast (hS q hq).1)
    have h2 : ∑ q ∈ S, (Δ q : ℝ) * logNorm q = finrank ℚ K * ρ := by
      rw [faAux_2]; field_simp
    nlinarith
  have hunits : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, signedOrder q s = 0 ∧ ∀ j, signedOrder q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (signedOrder q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤ B := by
    intro k' hk' s u hs hu factAux_2 hsTImpl logNumField_3 hexc
    have h := hSU K hdegAux k' hk' S s u T hT.le hs hu factAux_2 hsTImpl logNumField_3 hexc
    have hsum : ∑ j, affineHeight (u j) ≤ k * T := by
      have h3 := sum_le_card_nsmul univ (fun j => affineHeight (u j)) T fun j _ => logNumField_3 j
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (k' : ℝ) * T ≤ k * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hT.le
      linarith
    have hPowStrictBound_2 : ε * ∑ j, affineHeight (u j) ≤ ε * k * T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hε.le
    linarith
  set B' : ℝ := B + k * ρ / 3 * ((D + k) / R₀) with clsAux_20
  set β : ℝ := 2 * k * ρ / (3 * T) with hKAux_3
  have hB' : 0 ≤ B' := by positivity
  have hβ : 0 ≤ β := by positivity
  clear_value B' β
  have hMap_294 : ∀ Γ ∈ cls.filter fun Γ => R₀ ≤ #Γ,
      (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) ≤
        B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2) := by
    intro Γ hΓ
    obtain ⟨hQuotientEqCircleMap, hAddEq_29⟩ := mem_filter.1 hΓ
    obtain ⟨hCls_9, h0⟩ := hNeA Γ hQuotientEqCircleMap
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast hCls_9.card_pos
    have hc : ∀ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / #Γ) ≤
        B' + β * ((∑ c ∈ Γ, affineHeight (c / c₀)) / #Γ) := fun c₀ hc₀ => by
      rw [clsAux_20, hKAux_3]
      exact sumLeAffineHeight S Δ Γ c₀ k E D R₀ ρ T B h0 hc₀
        (fun c hc q hq => (hEvalE7 Γ hQuotientEqCircleMap c hc c₀ hc₀).1 q hq) hAddEq_29 hOneBound_53 faAux_2 hT hB
        (fun U R hR hU => hD K U R hR hU) hunits
    have e1 : (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / #Γ)) / #Γ := by
      rw [← mul_sum, ← sum_div]; field_simp
    have e2 : B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (B' + β * ((∑ c ∈ Γ, affineHeight (c / c₀)) / #Γ))) / #Γ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (sum_le_sum hc) hn.le
  have hClsEq_2 := normFinrankLeCls cls wt S Δ κ R₀ hNeA fun q hq => (hS q hq).2.2
  have hClsEq_3 := clsLeAffineHeight cls wt S Δ m K₁ R₀ hNeA hValueNonneg_64 hClsEqOne hEvalE7 fun q hq => (hS q hq).2.1
  rw [← faAux_2] at hClsEq_2 hClsEq_3
  rw [← logAux_187] at hClsEq_3
  have withTopAux_6 : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤ 1 :=
    hClsEqOne ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => hValueNonneg_64 Γ
  have hCombE : (k : ℝ) * (κ * ρ / 3) ≤ B' + β * H₁ := by
    calc (k : ℝ) * (κ * ρ / 3)
        ≤ k * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hClsEq_2 (Nat.cast_nonneg _)
      _ = ∑ Γ ∈ cls with R₀ ≤ #Γ,
            wt Γ * ((k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2)) := by
          rw [mul_sum]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2)) :=
          sum_le_sum fun Γ hΓ => mul_le_mul_of_nonneg_left (hMap_294 Γ hΓ) (hValueNonneg_64 Γ)
      _ = B' * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ +
            β * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ B' * 1 + β * H₁ :=
          (add_le_add) (mul_le_mul_of_nonneg_left withTopAux_6 hB') (mul_le_mul_of_nonneg_left hClsEq_3 hβ)
      _ = B' + β * H₁ := by ring
  have hHBound_2 : β * H₁ = k * κ * ρ / 12 := by
    rw [hKAux_3, hSubmatrixSucc]; field_simp; ring
  have hValueEqZero_19 : k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * κ * ρ / 12 := by
    have hR : (0 : ℝ) < R₀ := by exact_mod_cast hOneBound_53
    have h1 : ((D : ℝ) + k) / R₀ ≤ κ / 4 := by
      rw [div_le_iff₀ hR]
      rw [div_le_iff₀ hκ] at realAux_181
      linarith
    calc k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * ρ / 3 * (κ / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * κ * ρ / 12 := by ring
  have hMulEqLog_4 : ε * k * T = 8 * ε * k * Real.log 2 / κ + k * κ * ρ / 24 := by
    rw [hPowEq_24, hSubmatrixSucc, logAux_187]; field_simp; ring
  have hMulNonneg_2 : A * T = 8 * A * Real.log 2 / κ + 16 * A * K₁ / κ * ρ := by
    rw [hSubmatrixSucc, logAux_187]; field_simp; ring
  have hk' : (r : ℝ) + 16 * A * K₁ / κ + 1 ≤ k * κ / 8 := by
    rw [div_le_iff₀ hκ] at hk
    linarith
  have hBallEqBallSubsetBall : ρ ≤ ρ₁ := by
    have h1 : (k : ℝ) * κ * ρ / 6 ≤ B := by
      have := hCombE
      rw [clsAux_20, hHBound_2] at this
      linarith [hValueEqZero_19]
    rw [maxAux_117, hMulEqLog_4, hMulNonneg_2] at h1
    have h2 := mul_le_mul_of_nonneg_right hk' kAux
    rw [logAux_190]
    have h3 : 8 * ε * k * Real.log 2 / κ + 8 * A * Real.log 2 / κ = 8 * (A + ε * k) * Real.log 2 / κ := by ring
    linarith
  have hupAux : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 ≤ H₀ := by
    refine hClsEq_3.trans ?_
    rw [logAux_188]
    have := mul_le_mul_of_nonneg_left hBallEqBallSubsetBall (by positivity : (0 : ℝ) ≤ 2 * K₁)
    linarith
  have hlowAux : (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨hQuotientEqCircleMap, hAddEq_29⟩ := mem_filter.1 hΓ
    obtain ⟨hCls_9, h0⟩ := hNeA Γ hQuotientEqCircleMap
    have h := affineHeightBound_22 Γ (8 * H₀ + 1) M (by positivity) h0 hCls_9
      (fun U hU => hM K U hdegAux hU) (hMulBound_64.trans hAddEq_29)
    rw [mul_div_assoc]
    calc (8 * H₀ + 1) / 2 * wt Γ = wt Γ * ((8 * H₀ + 1) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hValueNonneg_64 Γ)
  have h8Aux : (8 * H₀ + 1) / 2 * (1 / 4) ≤ (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ :=
    mul_le_mul_of_nonneg_left hbig (by positivity)
  linarith
/-- 取 k 为 u 的五次方的 656 倍，使例外点计数与高度界都能在同一门槛下使用。 -/ theorem excludeCluster : ClusterExclusion := by
  intro hN supportedAux_2 G hU u g hu hg hDerivativeEq_2 K _ _ hdegAux
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at hDerivativeEq_2 ⊢
  -- 坐标数 k 远小于门槛指数 g，故基数门槛能够同时控制高度较小的点与例外点。
  obtain ⟨k, hk⟩ : ∃ k, k = 656 * u ^ 5 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 2 ^ (E + 2) ^ g := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (E + 2) ^ (k + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ P := ⟨_, rfl⟩
  rw [← hR₀]
  have hPowEqLeSelfPow_12 : u ≤ u ^ 5 := Nat.le_self_pow (by norm_num) u
  have hPowEqPowLePowRight_174 : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu (by norm_num)
  have hPowEqOneLePow_46 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ hu
  have hKLeG : k + 4 ≤ g := by omega
  have hCls_2 : 2000 ≤ E := by omega
  have natural41 : 2 * 2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1)) ≤ R₀ := by
    rw [hR₀, ← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : (u + 1) ^ 3 ≤ E := by
      have : (u + 1) ^ 3 ≤ (2 * u) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h8Aux : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
      omega
    have h2 : 10 * E * (E ^ 2 + 1) + 1 ≤ (E + 2) ^ 4 := by nlinarith [Nat.mul_le_mul_right (E ^ 3) hCls_2]
    have h3 : (E + 2) ^ 4 ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 10 * (u + 1) ^ 3 * (E ^ 2 + 1) ≤ 10 * E * (E ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h1)
    omega
  have hRMembership : 4 * (D + k) * u ≤ R₀ := by
    have numAux_6 : E + 2 ≤ P := hP ▸ Nat.le_self_pow (by omega) _
    have hdAux : P < D := hD ▸ Nat.lt_two_pow_self
    have hValueNeZero_24 : 2 * P ≤ (E + 2) ^ g := by
      calc 2 * P ≤ (E + 2) * P := Nat.mul_le_mul_right _ (by omega)
        _ = (E + 2) ^ (k + 4) := by rw [hP]; ring
        _ ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) hKLeG
    have hDD : D * D ≤ R₀ := by
      rw [hD, hR₀, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hAddBound_22 : k ≤ D := by omega
    have hMulEq_489 : 8 * u ≤ D := by omega
    nlinarith [Nat.mul_le_mul_right u hAddBound_22, Nat.mul_le_mul_left D hMulEq_489]
  have hx : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hx0 : (0 : ℝ) < u := by linarith
  have hx2 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx3 : (u : ℝ) ^ 3 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx1 : (u : ℝ) ≤ (u : ℝ) ^ 5 := by simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 5)
  have hValueEqZero_15 : (k : ℝ) = 656 * (u : ℝ) ^ 5 := by rw [hk]; push_cast; ring
  have hMulBound_24 : (g : ℝ) = 2000 * (u : ℝ) ^ 5 := by rw [hg]; push_cast; ring
  have hAlgMapMem : 2000 * (u : ℝ) ^ 5 ≤ E := by rw [← hMulBound_24]; exact_mod_cast hDerivativeEq_2
  have hdivAux : ∀ a : ℝ, a / (1 / (u : ℝ)) = a * u := fun a => by rw [div_div_eq_mul_div, div_one]
  have hL1Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hL0Aux : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine notLogLogPos u (1 / u) u (4 * (u : ℝ) ^ 2 + 1) (1 / (384 * (u : ℝ) ^ 3)) (2 * (u : ℝ) ^ 2 + 2 * k + E)
    k E (2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1))) D R₀ (by positivity) hx0 (by positivity)
    (by field_simp) (by positivity) ?_ ?_ ?_ ?_ (hR₀ ▸ Nat.one_le_two_pow) natural41 ?_ K hdegAux
  · rw [hdivAux, hdivAux, hValueEqZero_15]
    nlinarith
  · intro K' _ _ coeffAux_54 k' hk' S s v T hT hs hvAux hCNeAdd hsTImpl hvT hexc
    have h3 : 3 ≤ 1 / (384 * (u : ℝ) ^ 3) * g := by
      rw [hMulBound_24, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    have h := hU u k' g _ (by omega) (by omega) h3 K' coeffAux_54 S s v T hT hs hvAux hCNeAdd hsTImpl hvT (hE ▸ hexc)
    have hHkEq : (k' : ℝ) ≤ k := by exact_mod_cast hk'
    rw [← hE] at h
    linarith
  · intro K' _ _ U coeffAux_54 hUbImpl
    refine hN u (E ^ 2) K' U coeffAux_54 fun y hy => (hUbImpl y hy).trans ?_
    have hPowEqPowLeOfLeOne : 1 / (384 * (u : ℝ) ^ 3) * k = 41 / 24 * (u : ℝ) ^ 2 := by rw [hValueEqZero_15]; field_simp; ring
    rw [hPowEqPowLeOfLeOne, hdivAux, hValueEqZero_15]
    have hA : 0 ≤ 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * (u : ℝ) := by positivity
    have locAux_63 := mul_le_mul_of_nonneg_left hL1Aux hA
    have hρ : 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * Real.log 2 * u +
        (2 * (u : ℝ) ^ 2 + 2 * (656 * (u : ℝ) ^ 5) + E) ≤ 2 * E := by nlinarith
    have hE0 : (2000 : ℝ) ≤ E := by nlinarith
    push_cast
    nlinarith
  · intro K' _ _ U R hR hUInclusion
    have h := supportedAux_2 E (k + 1) K' U R hR hUInclusion
    rwa [show k + 1 + 2 = k + 3 by ring, ← hP, ← hD] at h
  · rw [hdivAux]
    exact_mod_cast hRMembership
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M19668 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField
open scoped Pointwise Classical
/-- 用对数定义 logMax_16。 -/ def logMax_16 (c η : ℝ) : ℝ :=
  1 / (η / 210) + 4 / (η * (η / 210) * Real.log 2) + 2 * Real.log (c + 1) / ((η / 210) * Real.log 2) +
    8 / (η / 210) + (max ((32 / (η / 210)) ^ 2) 1) / Real.log 2
/-- 证明 0 < logMax_16 c η 等条件。 -/ theorem logMaxLeLog (c η : ℝ) (hc : 0 < c) (hη : 0 < η) (hOneBd22 : η ≤ 1) :
    0 < logMax_16 c η ∧ ∀ (d r : ℕ) (m : ℝ), r ≤ d → logMax_16 c η * (d + 1) * Real.log (2 * d + 2) ≤ m →
      Real.log 2 + r * Real.log (c * m ^ 2 + 1) + (d + 1) * Real.exp (-(η / 4 * m)) * m ≤ η / 70 * m := by
  unfold logMax_16
  set ε : ℝ := η / 210 with hε
  have hε0 : 0 < ε := by positivity
  have hl2Aux : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T : ℝ := (32 / ε) ^ 2 with hTdef
  have hT : ∀ b : ℝ, T ≤ b → ‖Real.log b‖ ≤ ε / 16 * ‖id b‖ := by
    intro b hb
    have h32 : 1 ≤ 32 / ε := by rw [le_div_iff₀ hε0, hε]; linarith
    have cofNorm : 1 ≤ T := by rw [hTdef]; nlinarith
    have hb1 : 1 ≤ b := cofNorm.trans hb
    have hb0Aux : 0 < b := by linarith
    simp only [id, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.log_nonneg hb1), abs_of_nonneg hb0Aux.le]
    have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0Aux
    have diffExp : Real.log b ≤ 2 * Real.sqrt b := by
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log (Real.sqrt b) = Real.log b / 2 := Real.log_sqrt hb0Aux.le
      linarith
    have hsTImpl : Real.sqrt T = 32 / ε := by rw [hTdef]; exact Real.sqrt_sq (by positivity)
    have hsbAux : 32 / ε ≤ Real.sqrt b := hsTImpl ▸ Real.sqrt_le_sqrt hb
    have hSqrtEqDivLeIff : 32 ≤ ε * Real.sqrt b := by rwa [div_le_iff₀' hε0] at hsbAux
    have hbsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb0Aux.le
    nlinarith
  set L : ℝ := Real.log (c + 1) with hL
  have hL0Aux : 0 ≤ L := Real.log_nonneg (by linarith)
  set C₀ : ℝ := 1 / ε + 4 / (η * ε * Real.log 2) + 2 * L / (ε * Real.log 2) + 8 / ε + (max T 1) / Real.log 2
    with hC₀
  have h1 : 1 / ε ≤ C₀ := by
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) hl2Aux.le
    linarith
  have h2 : 4 / (η * ε * Real.log 2) ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) hl2Aux.le
    linarith
  have h3 : 2 * L / (ε * Real.log 2) ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) hl2Aux.le
    linarith
  have h4 : 8 / ε ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) hl2Aux.le
    linarith
  have h5 : (max T 1) / Real.log 2 ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    linarith
  have hC0Aux : 0 < C₀ := lt_of_lt_of_le (by positivity) h1
  refine ⟨hC0Aux, fun d r m hrd hm => ?_⟩
  have hd : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hLogEqLogExp : Real.log (2 * r + 2) ≤ Real.log (2 * d + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hLogEqLogLeLog_33 : Real.log 2 ≤ Real.log (2 * r + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hMLeR_2 : C₀ * (r + 1) * Real.log (2 * r + 2) ≤ m := by
    refine le_trans ?_ hm
    have : (r + 1 : ℝ) * Real.log (2 * r + 2) ≤ (d + 1) * Real.log (2 * d + 2) :=
      mul_le_mul (by linarith) hLogEqLogExp (hl2Aux.le.trans hLogEqLogLeLog_33) (by positivity)
    calc C₀ * (r + 1) * Real.log (2 * r + 2) = C₀ * ((r + 1) * Real.log (2 * r + 2)) := by ring
      _ ≤ C₀ * ((d + 1) * Real.log (2 * d + 2)) := mul_le_mul_of_nonneg_left this hC0Aux.le
      _ = C₀ * (d + 1) * Real.log (2 * d + 2) := by ring
  have hLogEqBy_322 : C₀ * (d + 1) * Real.log 2 ≤ m := by
    refine le_trans ?_ hm
    have : Real.log 2 ≤ Real.log (2 * d + 2) :=
      Real.log_le_log (by norm_num) (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    have : 0 ≤ C₀ * (d + 1) := by positivity
    exact mul_le_mul_of_nonneg_left ‹_› this
  have hd0Aux : (0 : ℝ) ≤ d := d.cast_nonneg
  have hmC : C₀ * Real.log 2 ≤ m := by
    refine le_trans ?_ hLogEqBy_322
    have : C₀ * Real.log 2 * 1 ≤ C₀ * Real.log 2 * (d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hm0 : 0 ≤ m := le_trans (by positivity) hmC
  have ha : Real.log 2 ≤ ε * m := by
    have : 1 / ε * Real.log 2 ≤ m := le_trans (mul_le_mul_of_nonneg_right h1 hl2Aux.le) hmC
    have h' : Real.log 2 = ε * (1 / ε * Real.log 2) := by field_simp
    rw [h']
    exact mul_le_mul_of_nonneg_left this hε0.le
  have hb : (d + 1) * Real.exp (-(η / 4 * m)) * m ≤ ε * m := by
    refine mul_le_mul_of_nonneg_right ?_ hm0
    have hx : (d + 1) / ε ≤ η / 4 * m := by
      have : 4 / (η * ε * Real.log 2) * (d + 1) * Real.log 2 ≤ m :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hl2Aux.le) hLogEqBy_322
      have e : 4 / (η * ε * Real.log 2) * (d + 1) * Real.log 2 = 4 / η * ((d + 1) / ε) := by
        field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ η / 4 by positivity)
      have e2 : η / 4 * (4 / η * ((d + 1) / ε)) = (d + 1) / ε := by field_simp
      linarith
    have hexpAux : η / 4 * m < Real.exp (η / 4 * m) := by
      linarith [Real.add_one_le_exp (η / 4 * m)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have : d + 1 ≤ ε * (η / 4 * m) := by
      rw [div_le_iff₀ hε0] at hx; linarith
    calc (d : ℝ) + 1 ≤ ε * (η / 4 * m) := this
      _ ≤ ε * Real.exp (η / 4 * m) := mul_le_mul_of_nonneg_left hexpAux.le hε0.le
  have hc' : r * Real.log (c * m ^ 2 + 1) ≤ ε * m := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]; positivity
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    set t : ℝ := m / (r + 1) with ht
    have hFinrankEq_2 : (0 : ℝ) < r + 1 := by positivity
    have hmt : m = (r + 1) * t := by rw [ht]; field_simp
    have ht0Aux : 0 ≤ t := by positivity
    have hLogEq_184 : C₀ * Real.log (2 * r + 2) ≤ t := by
      rw [ht, le_div_iff₀ hFinrankEq_2]; linarith
    have logAux_152 : Real.log (c * m ^ 2 + 1) ≤ L + 2 * Real.log (m + 1) := by
      rw [hL, ← Real.log_rpow (by linarith) 2, ← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [show ((m + 1) ^ (2 : ℝ)) = (m + 1) ^ 2 by norm_cast]
      have : 0 ≤ 2 * c * m + c + m ^ 2 + 2 * m := by positivity
      linarith
    have log153 : Real.log (m + 1) ≤ Real.log (r + 1) + Real.log (t + 1) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [hmt]
      have : 0 ≤ r * 1 := by positivity
      linarith
    have hlr : Real.log (r + 1) ≤ ε / 8 * t := by
      have e1 : Real.log (r + 1) ≤ Real.log (2 * r + 2) := Real.log_le_log (by positivity) (by linarith)
      have : 8 / ε * Real.log (2 * r + 2) ≤ t :=
        le_trans (mul_le_mul_of_nonneg_right h4 (hl2Aux.le.trans hLogEqLogLeLog_33)) hLogEq_184
      have e2 : ε / 8 * (8 / ε * Real.log (2 * r + 2)) = Real.log (2 * r + 2) := by field_simp
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ε / 8 by positivity)
      linarith
    have hlt : Real.log (t + 1) ≤ ε / 8 * t := by
      have htT : max T 1 ≤ t := by
        have : max T 1 / Real.log 2 * Real.log 2 ≤ t :=
          le_trans (mul_le_mul_of_nonneg_right h5 hl2Aux.le)
            (le_trans (mul_le_mul_of_nonneg_left hLogEqLogLeLog_33 hC0Aux.le) hLogEq_184)
        rwa [div_mul_cancel₀ _ hl2Aux.ne'] at this
      have cofNorm : T ≤ t + 1 := by linarith [le_max_left T 1]
      have ht1Aux : 1 ≤ t := le_trans (le_max_right T 1) htT
      have := hT (t + 1) cofNorm
      simp only [id, Real.norm_eq_abs] at this
      rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at this
      have : ε * 1 ≤ ε * t := mul_le_mul_of_nonneg_left ht1Aux hε0.le
      linarith
    have hAevalDistinct : r * L ≤ ε / 2 * m := by
      have : 2 * L / (ε * Real.log 2) * (r + 1) * Real.log 2 ≤ m := by
        refine le_trans ?_ hMLeR_2
        have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ r + 1 by positivity)
        exact mul_le_mul this hLogEqLogLeLog_33 hl2Aux.le (by positivity)
      have e : 2 * L / (ε * Real.log 2) * (r + 1) * Real.log 2 = 2 / ε * (L * (r + 1)) := by
        field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ε / 2 by positivity)
      have e2 : ε / 2 * (2 / ε * (L * (r + 1))) = L * (r + 1) := by field_simp
      rw [e2] at this
      linarith
    have hrm : r * (2 * Real.log (m + 1)) ≤ ε / 2 * m := by
      have : 2 * Real.log (m + 1) ≤ ε / 2 * t := by linarith
      calc r * (2 * Real.log (m + 1)) ≤ r * (ε / 2 * t) := mul_le_mul_of_nonneg_left this hr0
        _ ≤ (r + 1) * (ε / 2 * t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 * m := by rw [hmt]; ring
    calc r * Real.log (c * m ^ 2 + 1) ≤ r * (L + 2 * Real.log (m + 1)) :=
          mul_le_mul_of_nonneg_left logAux_152 hr0
      _ ≤ ε * m := by rw [mul_add]; linarith
  have : η / 70 * m = 3 * (ε * m) := by rw [hε]; ring
  rw [this]
  linarith
open ImageUncurryProdAddMemAddTheory in
/-- 估计基数的上界。 -/ private theorem filterLeLog_3 (hD : NcardLogCond_2) {K : Type} [Field K] [NumberField K] (θ : ℝ) (hθ : 0 < θ)
    (hIcoMem : θ < 1 / 4) (A B C : Finset K) (N : ℕ) (hAN : #A ≤ N) (hBN : #B ≤ N) (hCNImpl : #C ≤ N) (y : K × K) : #(((A ×ˢ B ×ˢ C).filter fun ω => InfinitePlaceLogbCond θ A B C ω.1 ω.2.1 ω.2.2 ∧ (ω.1 * ω.2.2, ω.2.1) = y).image
      fun ω => Quotient.mk (dyadicClasses K) ω.2.2) ≤
      (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ Fintype.card (InfinitePlace K) := by
  set s := (A ×ˢ B ×ˢ C).filter fun ω => InfinitePlaceLogbCond θ A B C ω.1 ω.2.1 ω.2.2 ∧ (ω.1 * ω.2.2, ω.2.1) = y
  rcases s.eq_empty_or_nonempty with hs | ⟨dim29, hSubalgebraEq_6⟩
  · rw [hs]; simp
  obtain ⟨hMemFilter_10, -, hy₀⟩ := (mem_filter.1 hSubalgebraEq_6)
  obtain ⟨ha₀, hb₀, hc₀⟩ : dim29.1 ∈ A ∧ dim29.2.1 ∈ B ∧ dim29.2.2 ∈ C := by simpa [mem_product] using hMemFilter_10
  have hfin := fun w => ncardLeLog_2 hD θ hθ hIcoMem A B C N hAN hBN hCNImpl w ha₀ hb₀ hc₀
  let F : K → InfinitePlace K → ℤ := fun c w => ⌊Real.logb 2 (w c)⌋
  have h1 : #(s.image fun ω => Quotient.mk (dyadicClasses K) ω.2.2) ≤ #(s.image fun ω => F ω.2.2) := by
    refine Finset.card_le_card_of_injOn (fun q => F q.out) ?_ ?_
    · intro q hq
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 hq
      exact mem_image.2 ⟨ω, hω, (Quotient.mk_out (s := dyadicClasses K) ω.2.2).symm⟩
    · intro q _ q' _ h
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound h
  have h2 : (s.image fun ω => F ω.2.2) ⊆ Fintype.piFinset fun w => (hfin w).1.toFinset := by
    intro f hf
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hf
    obtain ⟨-, hG, hy⟩ := mem_filter.1 hω
    have e := hy.trans hy₀.symm
    have e1 : ω.1 * ω.2.2 = dim29.1 * dim29.2.2 := congrArg Prod.fst e
    have e2 : ω.2.1 = dim29.2.1 := congrArg Prod.snd e
    rw [Fintype.mem_piFinset]
    intro w
    rw [Set.Finite.mem_toFinset]
    have := hG w
    unfold imageEmbeddingFilterEmbedding at this ⊢
    rwa [e1, e2] at this
  have h3 : ∀ w, (hfin w).1.toFinset.card ≤ ⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1 := by
    intro w
    rw [← Set.ncard_eq_toFinset_card _ (hfin w).1]
    exact (Nat.le_floor (hfin w).2).trans (Nat.le_succ _)
  calc #(s.image fun ω => Quotient.mk (dyadicClasses K) ω.2.2) ≤ #(s.image fun ω => F ω.2.2) := h1
    _ ≤ #(Fintype.piFinset fun w => (hfin w).1.toFinset) := card_le_card h2
    _ = ∏ w, (hfin w).1.toFinset.card := Fintype.card_piFinset _
    _ ≤ (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ (Finset.univ : Finset (InfinitePlace K)).card :=
      Finset.prod_le_pow_card _ _ _ (fun w _ => h3 w)
    _ = (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ Fintype.card (InfinitePlace K) := by
      rw [Finset.card_univ]
/-- 以 10 ^ 8 * (s : ℝ) ^ 2 作为左端的上界。 -/ theorem logMaxLePow_2 (s : ℕ) (η : ℝ) (hOneBd22 : η ≤ 1) (hSupportMembership_2 : 1 ≤ η * s) :
    logMax_16 (50 / (Real.exp (-(60 * Real.log 36 / η)) / 2) ^ 2) η ≤ 10 ^ 8 * (s : ℝ) ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hη : 0 < η := by
    rcases lt_or_ge 0 η with h | h
    · exact h
    · nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / η := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hη]; linarith
  have hus : u ≤ s := by rw [hu, div_le_iff₀ hη]; linarith
  have hl2Aux := Real.log_two_gt_d9
  have hLogEqLogPos_3 : 0 < Real.log 2 := by linarith
  have hLogEqLogLeSubOneOfPos_8 : Real.log 36 ≤ 35 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 36); linarith
  have hLogEqLogNonneg_129 : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
  have hLogEqBy_334 : Real.log 201 ≤ 200 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201); linarith
  set a := 60 * Real.log 36 / η with ha
  have ha0 : 0 ≤ a := by positivity
  have hau : a ≤ 2100 * u := by
    have e : a = 60 * Real.log 36 * u := by rw [ha, hu]; ring
    rw [e]; nlinarith
  have hExpEqOneLeExp_3 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have e0 : 50 / (Real.exp (-a) / 2) ^ 2 = 200 * Real.exp a ^ 2 := by
    rw [Real.exp_neg]; field_simp; ring
  have hL : Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) ≤ 4400 * u := by
    rw [e0]
    have h1 : Real.log (200 * Real.exp a ^ 2 + 1) ≤ Real.log (201 * Real.exp a ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h2 : Real.log (201 * Real.exp a ^ 2) = Real.log 201 + 2 * a := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]; push_cast; ring
    linarith
  have hL0Aux : 0 ≤ Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) := Real.log_nonneg (by
    have : 0 ≤ 50 / (Real.exp (-a) / 2) ^ 2 := by positivity
    linarith)
  set L := Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) with hLdef
  unfold logMax_16
  rw [← hLdef]
  have e1 : 1 / (η / 210) = 210 * u := by rw [hu]; field_simp
  have e2 : 4 / (η * (η / 210) * Real.log 2) = 840 * u ^ 2 / Real.log 2 := by rw [hu]; field_simp; ring
  have e3A : 2 * L / (η / 210 * Real.log 2) = 420 * u * L / Real.log 2 := by rw [hu]; field_simp; ring
  have e4 : 8 / (η / 210) = 1680 * u := by rw [hu]; field_simp; ring
  have e5 : 32 / (η / 210) = 6720 * u := by rw [hu]; field_simp; ring
  rw [e1, e2, e3A, e4, e5]
  have hmax : max ((6720 * u) ^ 2) 1 = (6720 * u) ^ 2 := max_eq_left (by nlinarith)
  rw [hmax]
  have hnum : 840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2 ≤ 47007240 * (s : ℝ) ^ 2 := by
    have h1 : u * L ≤ s * (4400 * s) := mul_le_mul hus (hL.trans (by linarith)) hL0Aux hs0
    have h2 : u ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hus 2
    nlinarith
  have hdivAux : (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 ≤ 4700724000 / 69 * (s : ℝ) ^ 2 := by
    calc (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 ≤ 47007240 * (s : ℝ) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hnum hLogEqLogPos_3.le
      _ ≤ 47007240 * (s : ℝ) ^ 2 / (69 / 100) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 4700724000 / 69 * (s : ℝ) ^ 2 := by ring
  have hsum : 210 * u + 840 * u ^ 2 / Real.log 2 + 420 * u * L / Real.log 2 + 1680 * u +
      (6720 * u) ^ 2 / Real.log 2 = 1890 * u + (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 := by ring
  rw [hsum]
  have hss : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have hs2Aux : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
  linarith
open ImageUncurryProdAddMemAddTheory UniformConcaveOnNegMulLogTheory in
/-- 将各无穷位的尺度分类合并，控制已知乘积后右因子分类的熵。 -/ theorem quotientEntropyBound : QuotientEntropyBound := by
  intro s η hOneBd22 hSupportMembership_2 K _ _ A B C N hA hB hC rpowDefOfPos hC0Aux hAN hBN hCNImpl diffExp hsum
  have hD : NcardLogCond_2 := inlInrLog_2
  have hη : 0 < η := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 η with h | h
    · exact h
    · nlinarith
  set θ : ℝ := Real.exp (-(60 * Real.log 36 / η)) / 2 with eNNRealOfReal_14
  have hValuePos_26 : 0 < θ := by positivity
  have hLogEqLogLeSubOneOfPos_8 : 0 < Real.log 36 := Real.log_pos (by norm_num)
  have hLe_81 : θ < 1 / 4 := by
    have : Real.exp (-(60 * Real.log 36 / η)) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
      have h1 : Real.log 2 < Real.log 36 := Real.log_lt_log (by norm_num) (by norm_num)
      have h2 : Real.log 36 ≤ 60 * Real.log 36 / η := by
        rw [le_div_iff₀ hη]; nlinarith
      linarith
    rw [eNNRealOfReal_14]; linarith
  have hLogEq_197 : Real.log (1 / (2 * θ)) = 60 * Real.log 36 / η := by
    rw [eNNRealOfReal_14, show 2 * (Real.exp (-(60 * Real.log 36 / η)) / 2) = Real.exp (-(60 * Real.log 36 / η)) by ring,
      one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  obtain ⟨-, hbound⟩ := logMaxLeLog (50 / θ ^ 2) η (by positivity) hη hOneBd22
  have hFinrankEq_3 : logMax_16 (50 / θ ^ 2) η * (Module.finrank ℚ K + 1) * Real.log (2 * Module.finrank ℚ K + 2) ≤
      Real.log N := by
    refine le_trans ?_ diffExp
    have hd : (0 : ℝ) ≤ Module.finrank ℚ K + 1 := by positivity
    have hl : 0 ≤ Real.log (2 * Module.finrank ℚ K + 2) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (logMaxLePow_2 s η hOneBd22 hSupportMembership_2) hd) hl
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (hA.card_pos.trans_le hAN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hm0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have realAux_115 : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ (N : ℝ) ^ (η / 4) := by
    rw [hLogEq_197, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hNpos]
    apply le_of_eq
    congr 1
    field_simp
    ring
  set μ := FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C) with hμ
  have hIsProbabilityMeasureEqUnfold := matrixLeCard_13 hD η θ hη hValuePos_26 hLe_81 A B C N hA hB hC hC0Aux hAN hBN hCNImpl hsum realAux_115
  set k := ⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ with hk
  set r := Fintype.card (InfinitePlace K) with hr
  have hallAux : #(μ.supp.image fun ω => Quotient.mk (dyadicClasses K) ω.2.2) ≤ N := by
    refine le_trans ?_ hCNImpl
    refine le_trans (card_le_card ?_) (card_image_le (s := C) (f := Quotient.mk (dyadicClasses K)))
    intro q hq
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hq
    exact mem_image_of_mem _ (mem_product.1 (mem_product.1 hω).2).2
  have hmainA := logBound_322 μ (matrixAux_213 _ (hA.product (hB.product hC)))
    (fun ω => Quotient.mk (dyadicClasses K) ω.2.2) (fun ω => (ω.1 * ω.2.2, ω.2.1))
    (fun ω => InfinitePlaceLogbCond θ A B C ω.1 ω.2.1 ω.2.2) ((k + 1) ^ r) N (Nat.one_le_pow _ _ k.succ_pos)
    (fun y => by convert filterLeLog_3 hD θ hValuePos_26 hLe_81 A B C N hAN hBN hCNImpl y; rfl) (by convert hallAux)
  have hind := matrixEq_557 A B C hA hB hC (fun p => Quotient.mk (dyadicClasses K) p.2)
    (fun p => p.1 * p.2)
  have hrd : r ≤ Module.finrank ℚ K := by
    rw [hr, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  have hfin := hbound (Module.finrank ℚ K) r (Real.log N) hrd hFinrankEq_3
  have hk1Aux : ((k + 1 : ℕ) : ℝ) ≤ 50 / θ ^ 2 * Real.log N ^ 2 + 1 := by
    push_cast
    have : (k : ℝ) ≤ 50 * Real.log N ^ 2 / θ ^ 2 := Nat.floor_le (by positivity)
    rw [show 50 / θ ^ 2 * Real.log N ^ 2 = 50 * Real.log N ^ 2 / θ ^ 2 by ring]
    linarith
  have hMeasureLeAdd : Real.log (((k + 1) ^ r : ℕ) : ℝ) ≤ r * Real.log (50 / θ ^ 2 * Real.log N ^ 2 + 1) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hk1Aux) (Nat.cast_nonneg _)
  have hP : μ.massOf (fun ω => ¬ InfinitePlaceLogbCond θ A B C ω.1 ω.2.1 ω.2.2) * Real.log N ≤
      (Module.finrank ℚ K + 1) * Real.exp (-(η / 4 * Real.log N)) * Real.log N := by
    refine mul_le_mul_of_nonneg_right (hIsProbabilityMeasureEqUnfold.trans ?_) hm0
    rw [Real.rpow_def_of_pos hNpos, show Real.log N * -(η / 4) = -(η / 4 * Real.log N) by ring]
    have : (r : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hrd
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  calc μ.condEntropy (fun ω => Quotient.mk (dyadicClasses K) ω.2.2) (fun ω => ω.1 * ω.2.2)
      = μ.condEntropy (fun ω => Quotient.mk (dyadicClasses K) ω.2.2) (fun ω => (ω.1 * ω.2.2, ω.2.1)) := hind.symm
    _ ≤ Real.log 2 + Real.log (((k + 1) ^ r : ℕ) : ℝ) +
        μ.massOf (fun ω => ¬ InfinitePlaceLogbCond θ A B C ω.1 ω.2.1 ω.2.2) * Real.log N := hmainA
    _ ≤ η / 70 * Real.log N := by linarith
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M38159 -/
section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open AbcStatement
/-- 塔高增加一等于对前一层取二的幂。 -/ theorem towerEq_2 (j x : ℕ) : tower (j + 1) x = 2 ^ tower j x := rfl
/-- 对塔高归纳，得到关于初值的单调性。 -/ theorem monotoneTower (j : ℕ) {x y : ℕ} (h : x ≤ y) : tower j x ≤ tower j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih
/-- 逐层用二的幂控制原数。 -/ theorem yLeTower (j x : ℕ) : x ≤ tower j x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [towerEq_2]; exact ih.trans Nat.lt_two_pow_self.le
/-- 将两段迭代的复合写成塔高相加。 -/ theorem towerEq (i j x : ℕ) : tower (i + j) x = tower i (tower j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.add_right_comm, towerEq_2, towerEq_2, ih]
/-- 同时增大层数和初值不会减小结果。 -/ theorem towerBoundAux {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) : tower i x ≤ tower j y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, towerEq]
  exact (monotoneTower i hxy).trans (yLeTower k _)
/-- 只要至少一层，初值加一足以吸收因子二。 -/ theorem towerBoundAux_7 : ∀ j, 1 ≤ j → ∀ x, 2 * tower j x ≤ tower j (x + 1)
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, x => by rw [towerEq_2, towerEq_2]; exact (pow_succ' 2 x).symm.le
  | j + 2, _, x => by
    show 2 * 2 ^ tower (j + 1) x ≤ 2 ^ tower (j + 1) (x + 1)
    rw [← pow_succ']
    have h1 := towerBoundAux_7 (j + 1) (by omega) x
    have h2 : 1 ≤ tower (j + 1) x := by
      have := @Nat.one_le_two_pow (tower j x)
      rwa [← towerEq_2] at this
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 至少两层时，初值加一足以控制原值的平方。 -/ theorem towerBoundAux_16 (j : ℕ) (hj : 2 ≤ j) (x : ℕ) : tower j x ^ 2 ≤ tower j (x + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [towerEq_2, towerEq_2, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by have := towerBoundAux_7 i (by omega) x; omega)
/-- 两个数同受幂塔控制时，用初值加一控制其积。 -/ theorem towerBoundAux_13 (j : ℕ) (hj : 2 ≤ j) {x y z : ℕ} (hy : y ≤ tower j x) (hz : z ≤ tower j x) :
    y * z ≤ tower j (x + 1) :=
  (Nat.mul_le_mul hy hz).trans ((sq _).symm.le.trans (towerBoundAux_16 j hj x))
/-- 将参数 u、g 和高度估计的五层塔逐级代入，验证提取所需的规模不超过九层塔。 -/ private theorem towerBoundAux_39 (d n u g : ℕ) (hu : u = tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d)) (hg : g = 2000 * u ^ 5) :
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (tower 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      tower 9 (10 ^ 9 * (n + 1) ^ 2 + d) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * 10 ^ 8 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  -- 先把 g 代入五层塔。逐次提高初值，控制外层各次乘方和乘积。
  obtain ⟨E, hE⟩ : ∃ E, E = tower 5 (10 ^ 8 * (g + 1) ^ 3) := ⟨_, rfl⟩
  rw [← ha] at hu
  rw [← hE]
  have ha' : a = 300000000 * (n + 1) ^ 2 + d := by rw [ha]; norm_num
  have hn : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hna : 10 * (n + 1) ≤ a := by omega
  have hLogEqBy_92 : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  refine le_trans ?_ (monotoneTower 9 (show a + 10 ≤ 10 ^ 9 * (n + 1) ^ 2 + d by rw [hLogEqBy_92]; omega))
  have exp148 : tower 3 1 = 16 := rfl
  have hPowEqPowLePowLeft_20 : 16 ≤ u := by rw [hu, ← exp148]; exact monotoneTower 3 (by omega)
  have hTowerEq_2 : ∀ y x, y ≤ tower 3 x → y ^ 2 ≤ tower 3 (x + 1) := fun y x h =>
    (Nat.pow_le_pow_left h 2).trans (towerBoundAux_16 3 (by norm_num) x)
  have hu2 : u + 2 ≤ tower 3 (a + 1) := by
    have := towerBoundAux_7 3 (by norm_num) a
    rw [← hu] at this; omega
  have hc3 : (u + 2) ^ 3 ≤ tower 3 (a + 3) := by
    have h4 : ((u + 2) ^ 2) ^ 2 ≤ tower 3 (a + 3) := hTowerEq_2 _ _ (hTowerEq_2 _ _ hu2)
    calc (u + 2) ^ 3 ≤ ((u + 2) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ tower 3 (a + 3) := h4
  have hCardEqBy_14 : g + 1 ≤ tower 3 (a + 3) := by
    have h1 : 4096 ≤ u ^ 3 := (by norm_num : 4096 = 16 ^ 3).le.trans (Nat.pow_le_pow_left hPowEqPowLePowLeft_20 3)
    have h2 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h3 : 4096 * u ^ 5 ≤ u ^ 3 * u ^ 5 := Nat.mul_le_mul_right _ h1
    have h4 : ((u ^ 2) ^ 2) ^ 2 ≤ tower 3 (a + 3) := hTowerEq_2 _ _ (hTowerEq_2 _ _ (hTowerEq_2 _ _ hu.le))
    have h5 : u ^ 3 * u ^ 5 = ((u ^ 2) ^ 2) ^ 2 := by ring
    rw [hg]; omega
  have hV : 10 ^ 8 * (g + 1) ^ 3 ≤ tower 3 (a + 5) := by
    have h1 : 10 ^ 8 ≤ g + 1 := by
      have : 16 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left hPowEqPowLePowLeft_20 5
      have hPowEq_625 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
      have hPowEq_469 : (16 : ℕ) ^ 5 = 1048576 := by norm_num
      rw [hPowEq_625, hg]; omega
    have h2 : 10 ^ 8 * (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 :=
      calc 10 ^ 8 * (g + 1) ^ 3 ≤ (g + 1) * (g + 1) ^ 3 := Nat.mul_le_mul_right _ h1
        _ = ((g + 1) ^ 2) ^ 2 := by ring
    exact h2.trans (hTowerEq_2 _ _ (hTowerEq_2 _ _ hCardEqBy_14))
  have hPowEq_16 : E ≤ tower 8 (a + 5) := by
    have := towerEq 5 3 (a + 5)
    rw [hE]; exact (monotoneTower 5 hV).trans this.ge
  have hE2Aux : E + 2 ≤ tower 8 (a + 6) := by
    have h1 : 2 * tower 8 (a + 5) ≤ tower 8 (a + 6) := towerBoundAux_7 8 (by norm_num) (a + 5)
    have h2 : 2 ≤ tower 8 (a + 5) := (by omega : 2 ≤ a + 5).trans (yLeTower 8 _)
    omega
  have hPowEqAddMem_2 : g ≤ tower 7 (a + 6) := by
    have := towerBoundAux (show 3 ≤ 7 by norm_num) (show a + 3 ≤ a + 6 by omega)
    omega
  have natural39 : (E + 2) ^ g ≤ tower 8 (a + 7) :=
    calc (E + 2) ^ g ≤ tower 8 (a + 6) ^ g := Nat.pow_le_pow_left hE2Aux g
      _ = 2 ^ (tower 7 (a + 6) * g) := by rw [show tower 8 (a + 6) = 2 ^ tower 7 (a + 6) from rfl, ← pow_mul]
      _ ≤ 2 ^ tower 7 (a + 7) := Nat.pow_le_pow_right (by norm_num) (towerBoundAux_13 7 (by norm_num) le_rfl hPowEqAddMem_2)
      _ = tower 8 (a + 7) := rfl
  have hR : 2 ^ (E + 2) ^ g ≤ tower 9 (a + 7) := Nat.pow_le_pow_right (by norm_num) natural39
  have h10Aux : 10 * 2 ^ (E + 2) ^ g ≤ tower 9 (a + 8) :=
    towerBoundAux_13 9 (by norm_num) ((by omega : 10 ≤ a + 7).trans (yLeTower 9 _)) hR
  have hpowA : (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ tower 9 (a + 9) :=
    calc (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ tower 9 (a + 8) ^ (10 * (n + 1)) := Nat.pow_le_pow_left h10Aux _
      _ = 2 ^ (tower 8 (a + 8) * (10 * (n + 1))) := by
          rw [show tower 9 (a + 8) = 2 ^ tower 8 (a + 8) from rfl, ← pow_mul]
      _ ≤ 2 ^ tower 8 (a + 9) := Nat.pow_le_pow_right (by norm_num)
          (towerBoundAux_13 8 (by norm_num) le_rfl (hna.trans ((by omega : a ≤ a + 8).trans (yLeTower 8 _))))
      _ = tower 9 (a + 9) := rfl
  have hOneBd24 : 2 ^ (u + 2) ^ 3 ≤ tower 9 (a + 9) :=
    (Nat.pow_le_pow_right (by norm_num) hc3).trans (towerBoundAux (show 4 ≤ 9 by norm_num) (by omega))
  exact towerBoundAux_13 9 (by norm_num) hOneBd24 hpowA
/-- 约去精度下标中的减一与加一，以第八层的平方界控制 h 次幂。 -/ private theorem towerBoundAux_3 (h d n : ℕ) (hh : 2 ≤ h) :
    (2 * tower 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
      tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  have hpos : 0 < h ^ 2 * (n + 1) := Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n)
  rw [Nat.sub_add_cancel hpos, show 10 ^ 9 * (h ^ 2 * (n + 1)) ^ 2 + d = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d by ring]
  -- 把精度换算后的共同初值记为 c，以下只需证明初值增加一即可吸收系数。
  obtain ⟨c, hc⟩ : ∃ c, c = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  rw [← hc]
  have hContDiffOnEq : h + 1 ≤ c := by
    have h1 : h ^ 4 ≤ h ^ 4 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : h ≤ h ^ 4 := Nat.le_self_pow (by norm_num) h
    rw [hc]; nlinarith
  have hhT : h + 1 ≤ tower 8 c := hContDiffOnEq.trans (yLeTower 8 c)
  rw [show tower 9 c = 2 ^ tower 8 c from rfl, show tower 9 (c + 1) = 2 ^ tower 8 (c + 1) from rfl, ← pow_succ',
    ← pow_mul]
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
    (Nat.pow_le_pow_right (by norm_num) (towerBoundAux_16 8 (by norm_num) c))
  nlinarith [Nat.mul_le_mul_left (tower 8 c) hhT]
/-- 汇集单调性及三集合、多重和积两步所需的幂塔界。 -/ theorem towerComparisons : TowerComparisons :=
  ⟨fun j _ _ h => monotoneTower j h, yLeTower, towerBoundAux_39, towerBoundAux_3⟩
end Corollaries.SumProduct.ExplicitConstantsForm
end

end

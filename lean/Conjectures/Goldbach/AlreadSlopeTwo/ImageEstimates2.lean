import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality4
import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality5
import Conjectures.Goldbach.AlreadSlopeTwo.ImageEstimates
import Conjectures.Goldbach.AlreadSlopeTwo.IntegralShears
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders6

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

/-! 比较素数处约化的像，估计局部误差对整体界的贡献。 选取共轭绝对值受控的整环生成元，把约化后的估计提升到仿射高度。 通过整基把数域上的线性作用写成有理矩阵，比较限制标量前后的秩与大小。 -/

section -- P.M57320
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 relativeFinrank)
variable [CardAbs]
namespace CardPrimeCond_5
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 逐点验证ev的等式。 -/ theorem subfieldValues [Fintype ι] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (F : psIdl (ResGeo.PFC p) fun _ : ι => n) : ev (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (supId (κ := κ) (φ := Unit) (s := s) p n F) = ev (ResGeo.PFC p) (fun _ : ι => n) z F := by
  unfold supId ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [valuesAux, Pt.valBd3, elimTraceEnd_2, elimInrSubgroup, subgroupAux_11]
/-- 化简后得到l的归属条件。 -/
theorem valuesAux_3 [Fintype ι] [Fintype κ] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ subgroupAux_10 κ i, valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i)) l = valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [elimTraceEnd_2, hl, le_trans hl hij]
    · rfl
  simp only [valuesAux, Pt.valBd3, key]
/-- 借助整数运算证明 (0 : ℝ) < CardAbs.sz k。 -/ theorem sizePos (k : ℕ) : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
end CardPrimeCond_5
open CardPrimeCond_5 in
/-- 用反证法证明条件 CardPrimeCond_5。 -/ theorem leIffValLeVal : CardPrimeCond_5 := by
  intro h1 lamAux_79 hloc h2 h9Aux h10Aux ι κ _ _ n s k hι hκ hn0Aux hnk hAddLeL p _ z ρ pl g τ γ x N dp dq hρ hp hN hPowBd4
    hdpImpl hMatBd hOneBound_44 elimSym_2 F hF
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p _ τ γ _ z s F hF hNeA
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hAddLeL.le
  have hθ := hAddLeL.pos
  have hCountEq := hAddLeL.count
  have hLeIffValLeVal_2 := oneStrictBound_12 k s hk hsk
  have hPowEqBy_19 : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardAbs.sz k := by
    have := CardAbs.facBd k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNpos : 0 < N := lt_of_lt_of_le (sizePos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set eisensteinSeriesUpperHalfPlane := valuesAux (s := s) (k := k) n z ρ pl with hyv
  have hLeIffValLeVal := h9Aux ι κ n s k hι hκ hn0Aux hnk hAddLeL p z ρ pl g τ γ x N elimSym_2 (fun c => (hρ c).1) hp hN hPowBd4
    i' (fun _ => G) (fun _ => hG)
  have htRank : ev (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, subfieldValues z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Aux
  have hE := lamAux_79 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (.inr (.inl L)) (intermediateFieldAux_2 k s) (sgElim κ n x i')
    (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := Unit) (s := s) p n G) htRank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (sm6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldAux_2 k s)) :
      sm6 (IhCases (sgA ι κ Unit s) (elim6 ι s (trEnd ι n s k)))) = submodSubgroup_2 κ n L := by
    simp only [submodSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Aux h1 hloc h2 ι κ n s k hι hκ hn0Aux hnk hAddLeL p z ρ pl x N dp dq hρ hp hN hPowBd4
    hdpImpl hMatBd hOneBound_44 i'
  have hMem_22 : submodDep_8 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submodSubgroup_2 κ n i') ≤ submodDep_8 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submodSubgroup_2 κ n L) := by
    have hsub : subgroupAux_10 (ι := ι) (φ := Unit) κ i' ⊆ subgroupAux_10 (ι := ι) (φ := Unit) κ L := by
      rw [show subgroupAux_10 (ι := ι) (φ := Unit) κ L = Finset.univ from univMemFilter hs]; exact Finset.subset_univ _
    have hc := hloc p (subgroupAux_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl i'))) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (subgroupAux_10 (ι := ι) (φ := Unit) κ i') (subgroupAux_10 (ι := ι) (φ := Unit) κ L) (intermediateFieldAux_2 k s * N)
      (fun l hl j _ => by rw [hyv, valuesAux_3 z ρ pl i' L hiL l hl]) hsub
    exact Submodule.comap_mono hc
  have hcomapA := h1 p (subgroupAux_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submodSubgroup_2 κ n L) (submodSubgroup_2 κ n i') (sgElim κ n x i')
  have hzeroA := hcomapA.2.2.2.2.1 hMem_22
  have htriAux := hcomapA.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (inrE (subgroupAux_11 ι κ Unit n s)) : ℝ) ≤ N := (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (K := ResGeo.PFC p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupAux_11 ι κ Unit n s) hNpos
  have hlowAux : (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ Unit n s)) ≤
      (Module.finrank (ResGeo.PFC p) (smDep6 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 (intermediateFieldAux_2 k s * N)) : ℝ) /
        Module.finrank (ResGeo.PFC p) (DualCarrier p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N) := (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have bAux_3 : arTuple k s (i' : ℕ) / (CardAbs.sz k : ℝ) ≤ arTuple k s s / (CardAbs.sz k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (sizePos k).le
  linarith
end Arithmetic.ConstTuple.RuleSystem.Over
end
end

section -- P.M00431
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
section
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)
/-- 改写后证明A.localReal的等式。 -/ private theorem valueEqZero_787 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hpmAux : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.localReal p (matrixAux_293 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := mulEqAdd_20 E S p hx hy0
  rw [← hy, eNNRealEq_6 E S p hm, padicValInt.eq_zero_of_not_dvd hpmAux] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1
/-- 用归纳法证明乘方的等式。 -/ private theorem powEqMul_36 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.localReal p (matrixAux_293 ω ι (x ^ k)) (E.st.e ι S) = k * A.localReal p (matrixAux_293 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := eNNRealEq_6 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, mulEqAdd_20 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end
/-- 利用外延性证明条件 ArithAllDegreesFormCond_48。 -/ theorem charPrime : ArithAllDegreesFormCond_48 := by
  intro char unifEqRoot A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) = _
  have hw : A.StepGen (E.st.e ι S) := (unifEqRoot A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hd0Aux : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hLogEqLogPos_8 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hMem_24, hβ⟩ := powEq_101 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have filter54 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := valueEqZero_787 E S ℓ filter54 hm hMem_24 hβ
  have hPowNePowNeZero_5 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hMMembership : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.localReal p (matrixAux_293 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine valueEqZero_787 E S p hα0 hPowNePowNeZero_5 ?_ hMMembership
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNormEqBy_20 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hMMembership
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank, pow_mul]
  have hNormEqBy_23 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNormEqBy_20
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hNormEqBy_23
  have hElimEqWithZero : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have hNormEqPow_2 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hLogEq_40 : logNorm α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [logNorm, intHt, hNormEqPow_2, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := finrankEq_17 E S char hw hα0
  rw [AGG.globalDefect, tsum_eq_single ℓ (fun p hp => by rw [AGG.toRealE, tα p hp, ENNReal.toReal_zero, mul_zero]), AGG.toRealE, hLogEq_40] at hτ
  have hα' : (A.localReal ℓ (matrixAux_293 ω ι α) (E.st.e ι S)).toReal = j * FMS.rank S := by
    field_simp at hτ
    nlinarith [hτ]
  have hpowA := powEqMul_36 E S ℓ ha h
  rw [hab, mulEqAdd_20 E S ℓ hα0 filter54, tβ, add_zero] at hpowA
  have hRealEqTrue : (h : ℝ) * (A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S)).toReal = j * FMS.rank S := by
    rw [← hα', hpowA, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hMulMemO : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact hMem_24 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNormNeNormNeZeroIff : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hvAux : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 filter54), hElimEqWithZero,
      padicValInt.eq_zero_of_not_dvd hMulMemO, add_zero, padicValInt, Int.natAbs_pow, padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S)).toReal = padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FMS.rank S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hvAux
    apply mul_left_cancel₀ hh'.ne'
    rw [hRealEqTrue, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (topDistinct E S hw ℓ a)]
end Arithmetic.AllDegreesForm
end

section -- P.M05496
namespace Arithmetic.AllDegreesForm
/-- 由 frobGood 推出 NumFieldCond_33。 -/ theorem primeCharPrime (prime : NumFieldPrimesCond_2) : NumFieldCond_33 :=
  frobGood finrankFinrankPos_4 closedClosed cardCardNeZero basisCond basisFinrank_3 normNormNeZeroIff prime
    submodSystem_10 charPrime normNatAbs hprimePrime polynomialEqAct primeMatrix powerAct_2 goodDegFinrank
end Arithmetic.AllDegreesForm
end

section -- P.M64991
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} {B : NumFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData
/-- 改写后证明 B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X。 -/ private theorem matrixEqX (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (X : (B.pl ℓ).T.toSMS.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.matrixAux_101 ℓ (1 : Matrix ι ι ℤ) X
  rw [SMS.Sub.matEqS] at h
  simpa [matZ] using h
/-- 改写后证明 B.op ℓ t' (B.op ℓ t X) = X。 -/ private theorem xEq_19 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (X : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, httAux, matrixEqX]
/-- 改写后证明 B.op ℓ t X ≤ B.op ℓ t Y。 -/ private theorem opSupSupEqRightLe (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toSMS.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left
/-- 给出 subAux_157 的逐点定义。 -/ private def subAux_157 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) : (B.pl ℓ).T.toSMS.Sub ι ≃o (B.pl ℓ).T.toSMS.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := xEq_19 ℓ httAux
  right_inv := xEq_19 ℓ (mul_eq_one_comm.1 httAux)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, opSupSupEqRightLe ℓ t⟩
    simpa only [Equiv.coe_fn_mk, xEq_19 ℓ httAux] using opSupSupEqRightLe ℓ t' h
/-- 求出 B.grpOver ℓ (S.map (mvPolyFractionRing t)) 的等价表达式。 -/ private theorem toLinMap (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (S : B.M.Sub ι) : B.grpOver ℓ (S.map (mvPolyFractionRing t)) = B.op ℓ t (B.grpOver ℓ S) := by
  refine le_antisymm ?_ (B.matrixSub_2 ℓ t S)
  have hS : (S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t') = S := by
    rw [SMS.Sub.hIdL, mvPolyFractionRing, mvPolyFractionRing, ← Matrix.map_mul, httAux, Matrix.map_one _ (map_zero _) (map_one _), SMS.Sub.matEqS]
  calc B.grpOver ℓ (S.map (mvPolyFractionRing t))
      = B.op ℓ t (B.op ℓ t' (B.grpOver ℓ (S.map (mvPolyFractionRing t)))) := (xEq_19 ℓ (mul_eq_one_comm.1 httAux) _).symm
    _ ≤ B.op ℓ t (B.grpOver ℓ ((S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t'))) := opSupSupEqRightLe ℓ t (B.matrixSub_2 ℓ t' _)
    _ = B.op ℓ t (B.grpOver ℓ S) := by rw [hS]
/-- 由双向不等式得到左端表达式等于 (B.pl ℓ).T.rel X Y。 -/
private theorem primesMatrix_6 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (httAux : t' * t = 1) (X Y : (B.pl ℓ).T.toSMS.Sub ι) : (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.primesMatrix ℓ t X Y) ?_
  have := h.primesMatrix ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [xEq_19 ℓ httAux, xEq_19 ℓ httAux] at this
/-- 由双向不等式得到 B.op ℓ t (n.pt.1.pow ι) = n.pt.1.pow ι。 -/ private theorem powMemSubmod_6 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httAux : t' * t = 1) (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) = n.pt.1.pow ι := by
  refine le_antisymm (B.matrixMatrixEqSumSingleLe ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) := (xEq_19 ℓ (mul_eq_one_comm.1 httAux) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := opSupSupEqRightLe ℓ t (B.matrixMatrixEqSumSingleLe ℓ t' n hn)
/-- 逐点验证左端表达式等于 B.grpPrimes ℓ S n。 -/ theorem primesMatrix_3 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (httAux : t' * t = 1) (hn : B.IsStable ℓ n) :
    B.grpPrimes ℓ (S.map (mvPolyFractionRing t) : B.M.Sub ι) n = B.grpPrimes ℓ S n := by
  have hX := (B.isPurerank ℓ S).1.1
  unfold NumFieldPrimesPlaceDegData.grpPrimes CSys.limTop2
  rw [toLinMap ℓ httAux]
  congr 1
  funext φ
  unfold CSys.comapNe
  rw [← h.primesMatrix_2 ℓ t (-φ) hX]
  conv_lhs => rw [← powMemSubmod_6 ℓ httAux n hn]
  have hinf := (subAux_157 ℓ httAux).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.scale (-φ) (B.grpOver ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, primesMatrix_6 h ℓ httAux, primesMatrix_6 h ℓ httAux]
end BasisFinrankSubMixedEmbeddingData
end Arithmetic.AllDegreesForm
end
end

section -- P.M64953
namespace Arithmetic.AllDegreesForm
/-- 由 h 推出 NumFieldBasisCond_8。 -/ theorem primesMatrix_5 : NumFieldBasisCond_8 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.primesMatrix ℓ t X Y, fun ℓ _ _ _ t t' S n httAux hn => h.primesMatrix_3 ℓ t t' S n httAux hn, fun ℓ y hy => h.primesMatrixCond ℓ y hy⟩
end Arithmetic.AllDegreesForm
end

section -- P.M11131
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesIntegralEqCond_2
/-- 给出 |(if hMap_8 = ℓ then (-1 : ℝ) else 0)| 的上界。 -/ theorem logLogPos_7 (ℓ hMap_8 : Nat.Primes) :
    |(if hMap_8 = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log hMap_8 := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
end PrimesIntegralEqCond_2
/-- 用线性估计证明条件 PrimesIntegralEqCond_2。 -/ theorem hyLeMaxLeft (merge : SubPrimesCond) (sup : SummableNeTopOfTsumNeTopTheory.PrimesSubCond_7) : PrimesIntegralEqCond_2 := by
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
  rw [CardIocSumNonposTheory.stepE5 A ℓ xEqZero.1 hn, CardIocSumNonposTheory.stepE5 A ℓ sr8.1 hn, CardIocSumNonposTheory.stepE5 A ℓ (xEqZero.box sr8).1 hn,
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

section -- P.M38490
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SupportMonomBelowCond
/-- 用积分定义 measureRes。 -/ def measureRes (A : SmMask) (P : A.PrA) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))
/-- 用线性估计证明极化配对的比较关系。 -/ theorem distLeMeasureRes (A : SmMask) (P : A.PrA) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ^ 2 ≤ 4 * R * measureRes A P y z ∧
      cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z ≤ 2 * R * measureRes A P y z := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have hAddEqBy_67 : StepLog (APF.RMA.box y z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos idealMvPolynomial
  have m₁ : StepLog (A.reduceFil P (APF.RMA.box y z)) 1 ((R + R : ℕ) : ℝ) := suppMonomialIff.2 (A.suppRes P (suppMonomialIff.1 hAddEqBy_67))
  have m₂ : StepLog (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) 1 ((R : ℝ) + R) := (suppMonomialIff.2 (A.suppRes P hy)).box one_pos (suppMonomialIff.2 (A.suppRes P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := L2F.distLeMes m₁.exComputableCase m₂.exComputableCase
  rw [powEqMat, A.res3 P, A.res3 P, A.res3 P, powEqMat] at h₂
  unfold measureRes
  constructor <;> linarith
end SupportMonomBelowCond
open SupportMonomBelowCond in
/-- 逐步推得条件 SupportMonomBelowCond。 -/ theorem primesCastNonneg (l1 : PrimesSupportMonomCond_4) : SupportMonomBelowCond := by
  intro A y z R _ xEqZero sr8 hy hz
  have hPrimesEq_3 := fun (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) => l1 A y z R P s xEqZero sr8 hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.matBd4 P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.reduceFil ⟨P, τ⟩ (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z)) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * measureRes A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (distLeMeasureRes A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, measureRes A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.scalarIm P y z)) := mul_le_mul_of_nonneg_left (hPrimesEq_3 P s) (by positivity)
      _ = A.dim * (8 * R * A.B.scalarIm P y z) := by ring
  · calc ∑ τ ∈ s, (cPair (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z) - cPair y z)
        ≤ ∑ τ ∈ s, 2 * R * measureRes A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (distLeMeasureRes A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, measureRes A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.scalarIm P y z)) := mul_le_mul_of_nonneg_left (hPrimesEq_3 P s) (by positivity)
      _ = A.dim * (4 * R * A.B.scalarIm P y z) := by ring
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M20353
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm
namespace PrimesSubCond_18
/-- 改写后证明 T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W。 -/ private theorem relEq_58 {T : CSys} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.relE B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.relE, sup_comm B, T.rel9 le_sup_right]
/-- 给出 ENNReal.ofReal (c * (x - y)) 的上界。 -/ private theorem eNNRealLeRel_3 {T : CSys} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) : ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := relEq_58 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using AddNeTopLeAdd.relBd23 B S S' (S' ⊔ W)
end PrimesSubCond_18
open PrimesSubCond_18 in
/-- 逐步推得条件 PrimesSubCond_18。 -/ theorem hUMatrix (h : SubSummableCond) : PrimesSubCond_18 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.grpOver ℓ U' ≤ A.B.grpOver ℓ (U ⊔ U') := (A.B.grpOver ℓ).monotone le_sup_right
  have hGrpOverEq_13 : A.B.grpOver ℓ U ≤ A.B.grpOver ℓ (U ⊔ U') := (A.B.grpOver ℓ).monotone le_sup_left
  have key := eNNRealLeRel_3 (S := A.B.grpOver ℓ U) le hc (FMS.valNonneg5 U') (A.B.hADistinct ℓ a (U ⊔ U') ha)
    (A.B.hADistinct ℓ a U' ha)
  have hRelNeHU : T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have hRelDistinct : T.rel (A.B.grpOver ℓ U) (A.B.grpOver ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.relBd3 hGrpOverEq_13 _).trans (T.relBd _ le_sup_right))
    exact (A.B.hADistinct ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hRelDistinct, hRelNeHU⟩), ENNReal.toReal_add hRelDistinct hRelNeHU] at key
  rw [RLat.relEqSub2, FMS.subCardEq, FMS.subCardEq]
  exact key
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M21742
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 求出 A.B.grpOver q (S ⊓ S') 的等价表达式。 -/ private theorem comapMatEq (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.grpOver q (S ⊓ S') = A.B.grpOver q S ⊓ A.B.grpOver q S' := by
  classical
  simpa only [InfRows.matEqOne10, SMS.Sub.comapIffVal4] using A.B.grpOverE q 1 S S'
/-- 利用外延性证明矩阵的等式。 -/ private theorem matEqRel (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') = (A.B.pl q).T.rel (A.B.grpOver q (S ⊔ S')) (A.B.grpOver q S ⊔ A.B.grpOver q S') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [NumFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS]
/-- 改写后证明上确界的不等关系。 -/ private theorem relNe15 (A : SmMask) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.SubBotBotCases S)
    (hS' : A.SubBotBotCases S') : (A.B.pl q).T.rel (A.B.grpOver q (S ⊔ S')) (A.B.grpOver q S ⊔ A.B.grpOver q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') (SMS.GeneratedBy.dirSubmodules hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← matEqRel]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])
/-- 化简后得到条件 PrimesSubCond_7。 -/ theorem hSClosed : PrimesSubCond_7 := by
  intro A q S S' n hS hS'
  simp only [NumFieldPrimesPlaceDegData.grpPrimes, NumFieldPrimesPlaceDegData.locJoinDefect, comapMatEq]
  exact CSys.relLeS (A.B.isPurerank q S).1 (A.B.isPurerank q S').1 (A.B.isPurerank q _).1
    ((A.B.grpOver q).mono.le_map_sup S S') (relNe15 A q hS hS') n.pt.2
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

section -- P.M18458
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm
namespace NumFieldPrimesCond_4
/-- 求出 Real.log n 的等价表达式。 -/ theorem logEqIndepCond (n : ℕ) :
    Real.log n = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 n, Real.log ℓ * (multiplicity (ℓ : ℕ) n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (multiplicity p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]
/-- 由定义直接得到 padicValInt p z = multiplicity p z.natAbs。 -/ theorem padicValIntEqPadicValNat (p : ℕ) (z : ℤ) : padicValInt p z = multiplicity p z.natAbs := rfl
/-- 化简后得到 intHt z = Real.log z.natAbs。 -/ theorem logEq_17 {z : ℤ} (hz : z ≠ 0) : intHt z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [intHt, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]
end NumFieldPrimesCond_4
open NumFieldPrimesCond_4 in
/-- 分情况证明条件 NumFieldPrimesCond_4。 -/ theorem logIdeal_2 : NumFieldPrimesCond_4 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have diffExp : logNorm a = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs, Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [logNorm, logEq_17 hz, logEqIndepCond, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValIntEqPadicValNat, mul_div_assoc]
  refine ⟨diffExp, ?_⟩
  rw [normFinrankPadicValInt, diffExp]
  by_cases hq : q ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have hvAux : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValIntEqPadicValNat]
      refine multiplicity_eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, hvAux]
    simp
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M63768
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms
namespace SubSummableCond
/-- 利用外延性证明矩阵的等式。 -/ theorem matEqRel (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') = (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [NumFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS]
/-- 证明矩阵的不等关系。 -/ theorem primesENNRealDistinct_2 (A : SmMask) {U U' : A.M.Sub Unit} (hU : A.SubBotBotCases U) (hU' : A.SubBotBotCases U') :
    A.B.globalReal (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') ≠ ∞ := A.dg.summable _ _ (SMS.GeneratedBy.dirSubmodules hU hU')
/-- 改写后证明 f ℓ ≠ ∞。 -/ theorem eNNRealOfRealNe {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) : f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
/-- 改写后证明对数的等式。 -/ theorem summableGtLog_6 {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
end SubSummableCond
open SubSummableCond in
/-- 化简后得到条件 SubSummableCond。 -/ theorem finSummable : SubSummableCond := by
  intro A U U' hU hU'
  have h := primesENNRealDistinct_2 A hU hU'
  simp only [NumFieldPrimesPlaceDegData.globalReal, matEqRel] at h
  exact ⟨eNNRealOfRealNe h, summableGtLog_6 h⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M60467
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF
namespace PrimesSubCond_15
/-- 改写后证明 T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W。 -/ theorem relEq_58 {T : CSys} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.relE X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.relE Y W, sup_comm X W, T.rel9 (le_sup_right : W ≤ Y ⊔ W) X]
end PrimesSubCond_15
/-- 逐步推得条件 PrimesSubCond_15。 -/ theorem grpOverMono : PrimesSubCond_15 := by
  intro A ℓ a U U' ha
  have hY : A.B.grpOver ℓ (U ⊓ U') ≤ A.B.grpOver ℓ U := (A.B.grpOver ℓ).mono inf_le_left
  have hY' : A.B.grpOver ℓ (U ⊓ U') ≤ A.B.grpOver ℓ U' := (A.B.grpOver ℓ).mono inf_le_right
  have split := PrimesSubCond_15.relEq_58 hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o)
  rw [A.B.hADistinct ℓ a U ha, A.B.hADistinct ℓ a _ ha] at split
  have finite : (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U)
      (A.B.grpOver ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (FMS.valNonneg5 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (FMS.valNonneg5 _))] at real
  calc A.B.relReal2 ℓ a U U'
      ≤ ((A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U)
          (A.B.grpOver ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.natNeEval2 ℓ).T.relBd _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RLat.rel U U' := by
        rw [RLat.rel, FMS.subCardEq, FMS.subCardEq, mul_sub]
        linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M07396
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SubSummableCond
/-- 利用外延性证明矩阵的等式。 -/ theorem matrixEqRel_3 (A : SmMask) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.directSum S') =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [NumFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS,
    SMS.Sub.matEqS, SMS.Sub.matEqS, SMS.Sub.matEqS]
/-- 求出 Real.log ℓ * A.B.locJoinDefect ℓ S S' 的等价表达式。 -/ theorem logEqENNReal (A : SmMask) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.locJoinDefect ℓ S S' = (ENNReal.ofReal (Real.log ℓ) *
        A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.directSum S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrixEqRel_3]
  rfl
end SubSummableCond
/-- 化简后得到条件 SubSummableCond。 -/ theorem finSummable : SubSummableCond := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.directSum S')
    (SMS.GeneratedBy.dirSubmodules h h')
  simpa only [SubSummableCond.logEqENNReal] using ENNReal.summable_toReal fin
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

section -- P.M51671
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms
namespace ArithAllDegreesFormCond_54
/-- 证明素进赋值的比较关系。 -/ theorem logNonneg5 {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
end ArithAllDegreesFormCond_54
open ArithAllDegreesFormCond_54 in
/-- 逐步推得条件 ArithAllDegreesFormCond_54。 -/ theorem relRelNonneg : ArithAllDegreesFormCond_54 := by
  intro le errCond A q a U U' ha
  have hsum := (errCond A.F q a ha).1
  have hrel : 0 ≤ RLat.rel U U' := RLat.relNonneg U U'
  refine ⟨?_, ?_⟩
  · unfold NumFieldPrimesPlaceDegData.indepCondNorm
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold NumFieldPrimesPlaceDegData.indepCondNorm
    calc _ ≤ ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) * RLat.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (logNonneg5 ℓ a) hrel)
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M71012
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesSupportMonomCond_4
/-- 证明 StepLog (A.reduceFil P y) δ R。 -/ theorem res11 (A : SmMask) (P : A.PrA) {y : A.M.F} {δ R : ℝ} (hy : StepLog y δ R) : StepLog (A.reduceFil P y) δ R :=
  hy.isoOfDistEq _ _ _
/-- 改写后证明和式的归属条件。 -/ theorem measureEqIoc (A : SmMask) (P : A.PrA) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) = 2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        RLat.rel ((A.reduceFil P (APF.RMA.box y z)).step (i : ℝ)) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)).step (i : ℝ)) := by
  have my : StepLog y 1 R := suppMonomialIff.2 hy
  have idealMvPolynomial : StepLog z 1 R := suppMonomialIff.2 hz
  have hw := res11 A P (my.box one_pos idealMvPolynomial)
  have hw' := (res11 A P my).box one_pos (res11 A P idealMvPolynomial)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [L2F.mesEqRel (by simp only [SmMask.resE2, L2F.addE]), intEqIoc one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => RLat.relEqZero (by rw [hw'.exComputableCase.low a (two ▸ ha)]; exact le_top))
      (fun a ha => RLat.relEqZero (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]
end PrimesSupportMonomCond_4
open PrimesSupportMonomCond_4 in
/-- 改写后证明条件 PrimesSupportMonomCond_4。 -/ theorem boundSumLeSum (step : PrimesSupportMonomCond_5) (eq : PrimesSupportMonomCond_3) : PrimesSupportMonomCond_4 := by
  intro A y z R P s xEqZero sr8 hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i xEqZero sr8 hy hz
  rw [← Finset.mul_sum] at bound
  simp only [measureEqIoc A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M14738
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms
namespace PrimesSubCond_13
/-- 改写后证明 a.toReal ≤ b.toReal + c.toReal + e.toReal。 -/ theorem toRealBound_2 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he
/-- 改写后证明矩阵的不等关系。 -/ theorem relNeTop {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelEdist.relBd _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top
end PrimesSubCond_13
open PrimesSubCond_13 in
/-- 在给定条件下推出 PrimesSubCond_13。 -/ theorem hUUnfoldMap : SubSummableCond → PrimesSubCond_13 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold NumFieldPrimesPlaceDegData.relReal2 NumFieldPrimesPlaceDegData.locJoinDefect
  exact toRealBound_2 (AddNeTopLeAdd.relBd23 _ _ _ _)
    (relNeTop A.B ℓ ha U V) (relNeTop A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M14961
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
variable {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A₀ F)
/-- 改写后证明矩阵的不等关系。 -/ private theorem relNeTop (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelEdist.relBd _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top
/-- 给出 B.relReal2 ℓ a U hGt_10 的上界。 -/ private theorem addBound_429 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' hGt_10 : B.M.Sub Unit) :
    B.relReal2 ℓ a U hGt_10 ≤ B.relReal2 ℓ a U U' + B.relReal2 ℓ a U' hGt_10 := by
  unfold NumFieldPrimesPlaceDegData.relReal2
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.grpOver ℓ U' ⊔ o) (B.grpOver ℓ hGt_10 ⊔ o) ≤ (B.pl ℓ).T.rel (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) := by
    have h := RelEdist.relLeReal (B.pl ℓ).T.toMSys (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ hGt_10 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) :=
    (RelEdist.relBd2 _ _ (B.grpOver ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (relNeTop B ℓ ha U U') (relNeTop B ℓ ha U' hGt_10)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨relNeTop B ℓ ha U U', relNeTop B ℓ ha U' hGt_10⟩) hle
/-- 改写后证明条件 PrimesSubCond_12。 -/ theorem unfoldSumAddDistrib : PrimesSubCond_12 := by
  intro A q a U U' hGt_10 ha
  unfold NumFieldPrimesPlaceDegData.indepCondNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (addBound_429 A.B ℓ ha U U' hGt_10) (Real.log_natCast_nonneg _)
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M11871
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SumLeTsumHTheory
/-- 用线性估计证明 A.B.boundCondPrimesLog q S T 非负。 -/ theorem valueNonneg_120 (A : SmMask) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ S T) : 0 ≤ A.B.boundCondPrimesLog q S T := by
  have h' : Real.log q * A.B.locJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.locJoinDefect ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold NumFieldPrimesPlaceDegData.boundCondPrimesLog NumFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith
end SumLeTsumHTheory
/-- 用线性估计证明条件 PrimesSubCond_3。 -/ theorem valueNonnegSummable (deg : SummableNeTopOfTsumNeTopTheory.SubCond_5) (summable : SummableNeTopOfTsumNeTopTheory.SubSummableCond)
    (hAux_4 : SummableNeTopOfTsumNeTopTheory.PrimesSubCond_7) : PrimesSubCond_3 := by
  intro A q n S T hS hT
  refine ⟨SumLeTsumHTheory.valueNonneg_120 A q (summable A S T hS hT), ?_⟩
  have hdegAux := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (hAux_4 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold SmMask.poly2 NumFieldPrimesPlaceDegData.boundCondPrimesLog
  linarith [hb, hdegAux]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M27560
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SupportMonomDerivationCond
variable (A : SmMask)
/-- 求出 (A.B.derivationAux_8 y).step a 的等价表达式。 -/ theorem derivationEqStep (y : A.A₀.M.F) (a : ℝ) : (A.B.derivationAux_8 y).step a = A.B.ext (y.step a) := rfl
/-- 改写后证明 A.IsFinGenerated (A.B.derivationAux_8 y)。 -/ theorem derivationAux_23 {y : A.A₀.M.F} (hy : A.A₀.IsFinGenerated y) : A.IsFinGenerated (A.B.derivationAux_8 y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [derivationEqStep]
    exact A.B.hMap_44 _ (hy.2 a)
/-- 利用外延性证明 BinFm.IntStep (A.B.derivationAux_8 y) R。 -/ theorem derivationAux_60 {y : A.A₀.M.F} {R : ℕ} (h : BinFm.IntStep y R) : BinFm.IntStep (A.B.derivationAux_8 y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top, (congrArg A.B.ext h.2.2).trans (L2F.bot2 A.B.ext A.B.hEqAux_11)⟩
/-- 化简后得到 A.D (A.B.derivationAux_8 y) = A.d₀.D y。 -/ theorem derivationEq_59 {y : A.A₀.M.F} (hy : A.A₀.IsFinGenerated y) : A.D (A.B.derivationAux_8 y) = A.d₀.D y := by
  simp only [SmMask.D, ArakDeg.D, SmMask.idlEqP, derivationEqStep]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => A.dg.hDegEq _ (hy.2 a))
end SupportMonomDerivationCond
/-- 由 A 推出 SupportMonomDerivationCond。 -/ theorem derivationDerivationEq : SupportMonomDerivationCond := fun A _ _ hy h =>
  ⟨SupportMonomDerivationCond.derivationAux_23 A hy, SupportMonomDerivationCond.derivationAux_60 A h, (SupportMonomDerivationCond.derivationEq_59 A hy).le⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M38871
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 求出 T.limTop2 (a.app g S) (a.app g n) 的等价表达式。 -/ private theorem appEq_41 {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2
  congr 1
  funext φ
  have hX : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.scaleC _ _ hS)
  simp only [SMS.Sub.nId]
  rw [← a.scale g _ S hS, ← a.degLeN g hn (T.scaleC _ _ hS)]
  unfold CSys.comapNe
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]
/-- 求出 A.B.grpPrimes q (A.cardPos2 g T) (g • n) 的等价表达式。 -/ private theorem unfoldAppEqEq (A : SmMask) (q : Nat.Primes) (g : sgEquiv) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.grpPrimes q (A.cardPos2 g T) (g • n) = A.B.grpPrimes q T n := by
  unfold NumFieldPrimesPlaceDegData.grpPrimes
  rw [← A.B.localAct_realize q g Unit T]
  exact appEq_41 (A.B.localAct q) g (A.B.isPurerank q T).1.1 ((A.natNeEval2 q).T.L_le_C _ n.pt.2)
/-- 改写后证明条件 PrimesSubgroupEquivCond_3。 -/ theorem polynomialLog : PrimesSubgroupEquivCond_3 := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [SmMask.poly2, SmMask.poly2, A.cardPosEq g hT, unfoldAppEqEq]
  · rw [SmMask.logAux_2, SmMask.logAux_2]
    change A.D (A.toGsGeo.actFil g y) - Real.log q * (A.natNeEval2 q).b (A.toGsGeo.actFil g y) (g • n) = _
    rw [A.actAbsEq g hy, (A.placeEq q g y y n).2]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M57696
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SubBelowCond
/-- 以 Real.log ℓ * A.B.locJoinDefect ℓ U U' 为上界。 -/ private theorem logNonneg_37 (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.locJoinDefect ℓ U U' := mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 证明 A.B.withZeroMultiplicative U U' 非负。 -/ private theorem valueNonneg_75 (A : SmMask) (U U' : A.M.Sub Unit) : 0 ≤ A.B.withZeroMultiplicative U U' :=
  tsum_nonneg fun ℓ => logNonneg_37 A ℓ U U'
end SubBelowCond
open SubBelowCond in
/-- 用线性估计证明条件 SubBelowCond。 -/ theorem partsHU (parts : Box.SubCondCond_3) : SubBelowCond := by
  obtain ⟨hdegAux, hsum, hred⟩ := parts
  intro A U U' hU hU'
  have hsup := hdegAux A U U' hU hU'
  have hs := A.sMonNonpos (A.smsSup hU hU')
  have hi := A.sMonNonpos (A.smsInf hU hU')
  have inl59 := valueNonneg_75 A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, hred A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤ A.B.withZeroMultiplicative U U' := (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => logNonneg_37 A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.locJoinDefect ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M00404
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由 assemble 推出 PrimesSubCond_4。 -/
theorem assembleAux (assemble : ArithAllDegreesFormCond_54) (le : PrimesSubCond_15) (errCond : NumFieldPrimesCond_4) : PrimesSubCond_4 := assemble le errCond
/-- 由 assemble 推出 PrimesSubCond_5。 -/ theorem assembleSup (assemble : ArithAllDegreesFormCond_68) (matrixMapOne : PrimesSubCond_11) (summable : SubSummableCond)
    (hMap_306 : SubSummableCond → PrimesSubCond_16) (sup : SubSummableCond → PrimesSubCond_13)
    (inf : PrimesSubCond_11 → SubSummableCond → PrimesSubCond_14) (lower : SubSummableCond → PrimesSubCond_18) (errCond : NumFieldPrimesCond_4) : PrimesSubCond_5 :=
  assemble (sup summable) (inf matrixMapOne summable) (lower summable) errCond (hMap_306 summable)
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end

section -- P.M65892
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms
/-- 用线性估计证明条件 PrimesSubCond_16。 -/ theorem hUInsert (h : SubSummableCond) : PrimesSubCond_16 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.locJoinDefect ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold NumFieldPrimesPlaceDegData.boundCondPrimesLog NumFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M45883
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesSupportMonomCond_3
variable {A : SmMask}
/-- 改写后证明左端表达式等于 relGrpOver_6 A ℓ y z R i。 -/ theorem convEq_4 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : StepLog y 1 R) (hz : StepLog z 1 R) (i : ℤ) :
    (ConvIndexTheory.convA R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ = relGrpOver_6 A ℓ y z R i := by
  have h := hy.stepEqIcc one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [ConvIndexTheory.InrInlH3.index, ConvIndexTheory.PrimesScalarColumnImageCond.convE, ConvIndexTheory.PrimesScalarColumnImageCond.convEqIcc, relGrpOver_6, h, NumRk10.conv]
end PrimesSupportMonomCond_3
/-- 改写后证明条件 PrimesSupportMonomCond_3。 -/ theorem hyHz (cellA : ConvIndexTheory.PrimesScalarColumnImageCond) : PrimesSupportMonomCond_3 := by
  intro A ℓ y z R hy hz
  have hy' : StepLog y 1 R := suppMonomialIff.2 hy
  have hz' : StepLog z 1 R := suppMonomialIff.2 hz
  rw [cellA A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [PrimesSupportMonomCond_3.convEq_4 ℓ hy' hz' i]
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M38488
open MeasureTheory
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SupportMonomStepCond
/-- 改写后证明 y.step a = y.step l。 -/ theorem stepEq_71 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]
/-- 改写后证明左端表达式等于 -A.idlEqP (y.step l)。 -/ theorem iocEqStep {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.idlEqP (y.step a) = -A.idlEqP (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a ha => by rw [stepEq_71 hl l ha], setIntegral_const]
  simp
end SupportMonomStepCond
/-- 逐步推得条件 SupportMonomStepCond。 -/ theorem stepNegNonneg : SupportMonomStepCond := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.idlEqP (y.step a) := fun a => neg_nonneg.2 (A.sMonNonpos (hy.2 a))
  calc -A.idlEqP (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.idlEqP (y.step a) := (SupportMonomStepCond.iocEqStep hl l).symm
    _ ≤ ∫ a, -A.idlEqP (y.step a) := setIntegral_le_integral (A.intgGtDeg hy).neg (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [SmMask.D, integral_neg]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M44846
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 改写后证明条件 PrimesSubCond_11。 -/ theorem matrixMapOne : PrimesSubCond_11 := by
  intro A ℓ U U'
  have h := A.B.grpOverE ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SMS.Sub.comapIffVal4] using h
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M41461
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由 A 推出 PrimesMatrixCond_6。 -/ theorem arithmeticAux_122 : PrimesMatrixCond_6 := fun A q x Θ T => Arithmetic.E.ValMvP.matrixBound_52 (A.natNeEval2 q) x Θ T
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M89303
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
/-- 由 A 推出 LogLog。 -/ theorem sumRed (sum : SupportMonomScalarColumnImage) (red : SupportMonomBelowCond) : LogLog :=
  fun A y z R hR xEqZero sr8 hy hz => ⟨sum A y z R hR xEqZero sr8 hy hz, (red A y z R hR xEqZero sr8 hy hz).1, (red A y z R hR xEqZero sr8 hy hz).2⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end

section -- P.M42322
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SubValCondCond
variable {A : SmMask}
/-- 求出 A.B.grpOver ℓ (S ⊓ S') 的等价表达式。 -/ theorem comapMatEq (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.grpOver ℓ (S ⊓ S') = A.B.grpOver ℓ S ⊓ A.B.grpOver ℓ S' := by
  have h1 : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, SMS.Sub.comapIffVal4] using A.B.grpOverE ℓ 1 S S'
/-- 利用外延性证明矩阵的等式。 -/ theorem matEqRel2 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') = (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  have : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [matZ]
  rw [NumFieldPrimesPlaceDegData.localReal, this, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.directSumSubmsId]
  simp only [SMS.Sub.matEqS]
/-- 化简后得到上确界的等式。 -/ theorem relGt_8 {S S' : A.M.Sub Unit} (h : A.SubBotBotCases S) (h' : A.SubBotBotCases S') :
    PrimesReal fun ℓ => (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  simp only [← matEqRel2]
  exact A.dg.summable _ _ (SMS.GeneratedBy.dirSubmodules h h')
/-- 证明 (cutWtGt S).index ℓ = 0。 -/ theorem indexEqZero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutWtGt S).index ℓ = 0 :=
  (A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl
/-- 证明 (cutWtGt S).ValH。 -/ theorem val12 {S : A.M.Sub Unit} (h : A.SubBotBotCases S) : (cutWtGt S).ValH :=
  ⟨h, fun _ => le_rfl, PrimesReal.aevalIff.mono fun ℓ => (indexEqZero S ℓ).le⟩
variable {a b : InrInlH3 A}
/-- 求出 (a ⊔ b).index ℓ + (a ⊓ b).index ℓ 的等价表达式。 -/ theorem indexEq_11 (ha : a.ValH) (hb : b.ValH) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ = a.index ℓ + b.index ℓ + (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (a.1 ⊔ b.1)) (A.B.grpOver ℓ a.1 ⊔ A.B.grpOver ℓ b.1) := by
  have hle : A.B.grpOver ℓ a.1 ⊔ A.B.grpOver ℓ b.1 ≤ A.B.grpOver ℓ (a.1 ⊔ b.1) := (A.B.grpOver ℓ).mono.le_map_sup _ _
  simp only [InrInlH3.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [comapMatEq, (A.natNeEval2 ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc, ← (A.natNeEval2 ℓ).T.rel5 (ha.le ℓ) (hb.le ℓ), add_comm]
/-- 逐步推得 (a ⊔ b).ValH。 -/ theorem ValH.smEqTop (ha : a.ValH) (hb : b.ValH) : (a ⊔ b).ValH where
  word := SMS.GeneratedBy.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.grpOver ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (relGt_8 ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (indexEq_11 ha hb ℓ).le
/-- 逐步推得 (a ⊓ b).ValH。 -/ theorem ValH.degLeN (ha : a.ValH) (hb : b.ValH) : (a ⊓ b).ValH where
  word := SMS.GeneratedBy.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (comapMatEq ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (relGt_8 ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (indexEq_11 ha hb ℓ).le
/-- 逐步推得和式的等式。 -/ theorem indexEq_6 (ha : a.ValH) (hb : b.ValH) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) : ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ a.1 b.1 := by
  have hs := relGt_8 ha.word hb.word
  have hsup := ValH.smEqTop ha hb
  have hinf := ValH.degLeN ha hb
  rw [← (hsup.fin.summGtToReal hw).tsum_add (hinf.fin.summGtToReal hw), ← (ha.fin.summGtToReal hw).tsum_add (hb.fin.summGtToReal hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summGtToReal hw).add (hb.fin.summGtToReal hw)).tsum_add (hs.summGtToReal hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.comapTop ℓ) (hinf.fin.comapTop ℓ), indexEq_11 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).comapTop ℓ) (hs.comapTop ℓ),
    ENNReal.toReal_add (ha.fin.comapTop ℓ) (hb.fin.comapTop ℓ), mul_add, mul_add]
  rfl
end SubValCondCond
open SubValCondCond in
/-- 由 h 推出 SubValCondCond。 -/ theorem valuationCondVal : SubValCondCond := fun _ =>
  ⟨fun _ h => val12 h, fun _ _ ha hb =>
    ⟨ValH.smEqTop ha hb, ValH.degLeN ha hb, fun _ _ hw => indexEq_6 ha hb hw⟩⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

section -- P.M33469
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF RMA Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 求出 ∑ i ∈ Finset.Ioc m k, f i 的等价表达式。 -/ private theorem iocEq_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]
/-- 求出 ∑ i ∈ Finset.Ioc m n, f (i + c) 的等价表达式。 -/ private theorem iocEq_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl
/-- 改写后证明和的比较关系。 -/ private theorem stepEq_31 {A : SmMask} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) = if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AMAlg.step10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]
/-- 逐步推得条件 SubStepCond。 -/ theorem supportMonomNatAbs : SubStepCond := by
  intro A y R hy a L χ h₀ h₁
  have toExt19 : BinFm.IntStep y (R + L + a.natAbs) := hy.lam2 (by omega)
  have hrM : BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) := (Ultralimits.AMAlg.suppMonomial10 a L hy).lam2 (by omega)
  have hyI := toExt19.stepEqIoc χ h₀ h₁
  have hCircleMapEq_2 : ∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) = ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapEq_2
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M → ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCond_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 := Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exComputableCase.high _ hj', h₀]
    have hyS := iocEq_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocEqEq_2 := iocEq_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocEqEq := iocEq_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocEq_7 (fun i => χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocEq_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) = ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepEq_31, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) = ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepEq_31, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|), χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|), χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a]) (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapEq_2).symm
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

section -- P.M75743
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SubPrimesCond
variable {A : SmMask}
/-- 用归纳法证明 InrInlH3.ValH (convA r Y Z i)。 -/ theorem convVal (good : SubValCondCond) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.SubBotBotCases (Y j) ∧ A.SubBotBotCases (Z j)) (i : ℤ) : InrInlH3.ValH (convA r Y Z i) := by
  have hNeA : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold convA NumRk10.conv
  rw [← Finset.sup'_eq_sup hNeA]
  exact Finset.sup'_induction hNeA _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1
/-- 改写后证明和式的归属条件。 -/ theorem hasGtIm (good : SubValCondCond) (cellA : PrimesScalarColumnImageCond) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : StepLog y δ R) (hz : StepLog z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) : HasSum (fun ℓ => w ℓ * A.B.scalarIm ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((convVal good (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) i).fin.summGtToReal
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [cellA A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]
end SubPrimesCond
open SubPrimesCond in
/-- 清除分母后证明条件 SubPrimesCond。 -/ theorem hyLeRfl (good : SubValCondCond) (polyLeLog : SubPrimesCond_2) (cellA : PrimesScalarColumnImageCond) : SubPrimesCond := by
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

section -- P.M78190
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
namespace SupportMonomSummableCond
variable {A : SmMask}
/-- 求出 relGrpOver_6 A ℓ y z R i 的等价表达式。 -/ theorem convEq_3 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R)
    (i : ℤ) : relGrpOver_6 A ℓ y z R i = (convA R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (suppMonomialIff.2 hy).stepEqIcc one_pos (suppMonomialIff.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [relGrpOver_6, InrInlH3.index, PrimesScalarColumnImageCond.convE, PrimesScalarColumnImageCond.convEqIcc, h, NumRk10.conv]
end SupportMonomSummableCond
open SupportMonomSummableCond in
/-- 化简后得到条件 SupportMonomSummableCond。 -/ theorem goodStep (good : ConvIndexTheory.SubValCondCond) : SupportMonomSummableCond := by
  intro A y z R i xEqZero sr8 hy hz
  have hg := SubPrimesCond.convVal good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨xEqZero.2 _, sr8.2 _⟩) i
  simp only [convEq_3 _ hy hz]
  exact ⟨hg.fin.comapTop, hg.fin.summGtLog4⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M49793
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesSubCond_14
variable {T : CSys}
/-- 给出 T.rel X (Y ⊓ Y') 的上界。 -/ theorem relBd14 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.relBd2 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.relBd7 X Y Y') le_rfl
/-- 以 T.rel B (S ⊔ S') 为上界。 -/ theorem relBd35 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (cNePow : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) : T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel5 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.relE, T.relE, ← sup_sup_distrib_right, T.relE, T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)), T.relE, ← cNePow, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.relBd3 le W)
  have triA := T.relBd2 B (S ⊔ S') W
  rw [key, add_comm] at triA
  exact (ENNReal.add_le_add_iff_right fin).1 triA
end PrimesSubCond_14
open PrimesSubCond_14 in
/-- 逐步推得条件 PrimesSubCond_14。 -/ theorem hUScalar (hb : PrimesSubCond_11) (h : SubSummableCond) : PrimesSubCond_14 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.hADistinct ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * FMS.rank S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FMS.valNonneg5 S)
  have cNePow : (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U ⊓ A.B.grpOver ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, FMS.rankinf]
  have hSubRel : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.grpOver ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.relBd _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.relBd2 (A.B.grpOver ℓ V)
      ((A.B.grpOver ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓ (A.B.grpOver ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (relBd14 _ _ _) (relBd35 ((A.B.grpOver ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) cNePow)))
  rw [← hb A ℓ U U'] at bound
  unfold NumFieldPrimesPlaceDegData.relReal2 NumFieldPrimesPlaceDegData.locJoinDefect
  rw [← ENNReal.toReal_add (hSubRel _ _) (hSubRel _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M26553
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SubBelowCond_2
/-- 利用外延性证明左端表达式等于 Matrix.fromCols 1 1。 -/ theorem mat150 (K : Type) [CommRing K] :
    matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp
/-- 改写后证明矩阵的不等关系。 -/ theorem matNe (A : SmMask) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.SubBotBotCases U) (h' : A.SubBotBotCases U') :
    A.B.localReal P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') (SMS.GeneratedBy.dirSubmodules h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
/-- 改写后证明矩阵的等式。 -/ theorem matrixEqRel_4 (A : SmMask) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localReal P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') = (A.B.pl P).T.rel (A.B.grpOver P (U ⊔ U')) (A.B.grpOver P U ⊔ A.B.grpOver P U') := by
  rw [NumFieldPrimesPlaceDegData.localReal, mat150, SMS.Sub.directSumSubmsId, A.B.realize_directSum, SMS.Sub.directSumSubmsId]
  simp only [SMS.Sub.matEqS]
/-- 改写后证明上确界的等式。 -/ theorem polynomialEqEqFinrankBound_2 (A : SmMask) (P : A.PrA) (U U' : A.M.Sub Unit) :
    RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U') = ((A.rkBd P).M.rel (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')).toReal := by
  have le : A.polyE P U ⊔ A.polyE P U' ≤ A.polyE P (U ⊔ U') := (A.polyE P).mono.le_map_sup U U'
  rw [FMS.subE3 le, FMS.relEqSub le]
/-- 用线性估计证明下确界的等式。 -/ theorem polynomialEqEq_30 (A : SmMask) (P : A.PrA) (U U' : A.M.Sub Unit) :
    RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U') = RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U') := by
  have le₁ : A.polyE P U ⊔ A.polyE P U' ≤ A.polyE P (U ⊔ U') := (A.polyE P).mono.le_map_sup U U'
  have le₂ : A.polyE P (U ⊓ U') ≤ A.polyE P U ⊓ A.polyE P U' := (A.polyE P).mono.map_inf_le U U'
  rw [RLat.supInfCommEq, FMS.subE3 le₁, FMS.subE3 le₂]
  have above := RLat.val_sup_add_val_inf U U'
  have below := RLat.val_sup_add_val_inf (A.polyE P U) (A.polyE P U')
  simp only [FMS.subCardEq, A.finrankBoundPolynomialIdentity] at above below ⊢
  linarith
/-- 以 A.dim * A.B.locJoinDefect P U U' 为上界。 -/ theorem infLeHt (A : SmMask) {U U' : A.M.Sub Unit} (h : A.SubBotBotCases U) (h' : A.SubBotBotCases U') (P : Nat.Primes)
    (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) :
    ∑ τ ∈ s, RLat.rkDist (A.polyE ⟨P, τ⟩ (U ⊔ U')) (A.polyE ⟨P, τ⟩ U ⊔ A.polyE ⟨P, τ⟩ U') ≤ A.dim * A.B.locJoinDefect P U U' := by
  have bound := A.B.polyIdBd P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U')
  have fin := matNe A P h h'
  rw [← NumFieldPrimesPlaceDegData.localReal] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast, matrixEqRel_4] at real
  simp only [mat150, SMS.Sub.directSumSubmsId, A.B.poly3, SMS.Sub.matEqS] at real
  rw [Finset.sum_congr rfl fun τ _ => polynomialEqEqFinrankBound_2 A ⟨P, τ⟩ U U']
  exact real
end SubBelowCond_2
open SubBelowCond_2 in
/-- 化简后得到条件 SubBelowCond_2。 -/ theorem supBelow : SubBelowCond_2 := by
  intro A U U' h h'
  have sup : A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U') :=
    ⟨fun P => by simp only [polynomialEqEqFinrankBound_2]; exact ENNReal.toReal_nonneg, infLeHt A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [polynomialEqEq_30] using sup
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M35203
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF RMA Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesIntegralEqCond_5
/-- 改写后证明 (A.natNeEval2 q).b 0 n = 0。 -/ theorem boundedDegreeMvPoly_7 (A : SmMask) (q : Nat.Primes) (n : A.X q) : (A.natNeEval2 q).b 0 n = 0 := by
  have h := (A.natNeEval2 q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h
/-- 给出 |A.poly2 q n T - A.poly2 q n' T| 的上界。 -/ theorem polynomialLog_2 (A : SmMask) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n' := by
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := CSys.ClCmp.distUnit (T := (A.natNeEval2 q).T) (A.B.isPurerank q T).1 n n'
  rw [SmMask.poly2, SmMask.poly2, show A.idlEqP T + Real.log q * A.B.grpPrimes q T n - (A.idlEqP T + Real.log q * A.B.grpPrimes q T n') =
      Real.log q * (A.B.grpPrimes q T n - A.B.grpPrimes q T n') by ring, abs_mul, abs_of_nonneg diffExp]
  exact mul_le_mul_of_nonneg_left h diffExp
/-- 给出 |A.logAux_2 q n y - A.logAux_2 q n' y| 的上界。 -/ theorem logDist (A : SmMask) (q : Nat.Primes) (n n' : A.X q) (hn : (A.natNeEval2 q).intE n = 0)
    (hn' : (A.natNeEval2 q).intE n' = 0) (y : A.M.F) :
    |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n') := by
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.natNeEval2 q).intgIdL y 0).2.2.2.2 n n' hn hn'
  rw [boundedDegreeMvPoly_7, boundedDegreeMvPoly_7, sub_zero, sub_zero, L2F.valEqZero42] at h
  rw [SmMask.logAux_2, SmMask.logAux_2, show A.D y - Real.log q * (A.natNeEval2 q).b y n - (A.D y - Real.log q * (A.natNeEval2 q).b y n') =
      -(Real.log q * ((A.natNeEval2 q).b y n - (A.natNeEval2 q).b y n')) by ring, abs_neg, abs_mul, abs_of_nonneg diffExp]
  exact mul_le_mul_of_nonneg_left h diffExp
/-- 给出 |A.B.grpPrimes q S n - A.B.grpPrimes q T n| 的上界。 -/
theorem distSubZero_2 (A : SmMask) (q : Nat.Primes) (n : A.X q) (hn : (A.natNeEval2 q).intE n = 0) (S T : A.M.Sub Unit) :
    |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o := by
  have h := ((A.natNeEval2 q).intgIdL (L2F.ofLatEl S) (L2F.ofLatEl T)).2.2.2.2 n L2Pt.o hn (A.natNeEval2 q).intEqZero
  rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, sub_zero, sub_zero, PrimesSubCond_6.rangeStepGrpOverEq A q n S hn,
    PrimesSubCond_6.rangeStepGrpOverEq A q n T hn] at h
  have hc : dist (L2F.ofLatEl S).negShift (L2F.ofLatEl T).negShift ≤ √(RLat.rkDist S T) := by
    refine (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one _ _).trans_eq ?_
    rw [← L2F.dist19, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
end PrimesIntegralEqCond_5
/-- 由 A 推出 PrimesIntegralEqCond_5。 -/ theorem hnPolyLog : PrimesIntegralEqCond_5 := fun A q n n' hn hn' =>
  ⟨PrimesIntegralEqCond_5.polynomialLog_2 A q n n', PrimesIntegralEqCond_5.logDist A q n n' hn hn', PrimesIntegralEqCond_5.distSubZero_2 A q n hn⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M89011
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
/-- 由 valueNonnegSummable 推出 PrimesSubCond_3。 -/ theorem finSummableHSClosed : PrimesSubCond_3 :=
  valueNonnegSummable subCond_2 finSummable hSClosed
/-- 由 subBound_19 推出 PrimesIntegralEqCond_3。 -/ theorem subBound_26 : PrimesIntegralEqCond_3 := subBound_19 supportMonomNatAbs
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end

section -- P.M50312
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SupportMonomScalarColumnImage
/-- 证明 A.B.scalarIm ℓ y z 非负。 -/ theorem scalarNonneg (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.scalarIm ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg
/-- 化简后得到对数的等式。 -/ theorem summGtLog2 (eq : PrimesSupportMonomCond_3) (fin : SupportMonomSummableCond) {A : SmMask} {y z : A.M.F} {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.scalarIm ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i xEqZero sr8 hy hz).2
/-- 求出 ∫ a, A.idlEqP (y.step a) 的等价表达式。 -/ theorem stepEqIoc_3 {A : SmMask} {y : A.M.F} {R : ℝ} (hy : StepLog y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.idlEqP (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.idlEqP (y.step (i * 1)) :=
  StepLog.stepEqIoc one_pos hy A.idlEqP A.degEqZero A.degEqZero2 (by rwa [mul_one])
/-- 用线性估计证明对数的比较关系。 -/ theorem primesLeLog (merge : ConvIndexTheory.SubPrimesCond) (sup : SummableNeTopOfTsumNeTopTheory.SubCond_5) {A : SmMask} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y R) (hz : BinFm.IntStep z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.scalarIm ℓ y z ≤ A.D y + A.D z - A.D (APF.RMA.box y z) + 96 * R * Real.log (2 * R) := by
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
end SupportMonomScalarColumnImage
open SupportMonomScalarColumnImage in
/-- 用多项式估计证明条件 SupportMonomScalarColumnImage。 -/
theorem finSumLeTsum (merge : ConvIndexTheory.SubPrimesCond) (sup : SummableNeTopOfTsumNeTopTheory.SubCond_5) (eq : PrimesSupportMonomCond_3)
    (fin : SupportMonomSummableCond) : SupportMonomScalarColumnImage := by
  intro A y z R hR xEqZero sr8 hy hz
  refine ⟨fun ℓ => scalarNonneg A ℓ y z, fun s => ?_⟩
  have hs := (summGtLog2 eq fin xEqZero sr8 hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg A ℓ y z)
  have ht := primesLeLog merge sup hR xEqZero sr8 hy hz
  have diffExp : 0 ≤ (R : ℝ) * Real.log (2 * R) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.scalarIm _ y z)]
  nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M05628
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
variable {A : SmMask}
/-- 逐点验证 cutWtGt (⊥ : A.M.Sub Unit) = ⊥。 -/ private theorem subEqBot13 : cutWtGt (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.realize_eq_pl ℓ ⊥).trans (A.natNeEval2 ℓ).subEqBot)
/-- 证明 (cutWtGt : A.M.Sub Unit → InrInlH3 A) 的单调性。 -/ private theorem monotoneSub2 : Monotone (cutWtGt : A.M.Sub Unit → InrInlH3 A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.grpOver ℓ).mono h⟩
/-- 证明 (cutWtGt S).index ℓ = 0。 -/ private theorem indexEqZero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutWtGt S).index ℓ = 0 :=
  (A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl
/-- 改写后证明AntiTopInfLeRightLe的等式。 -/ private theorem monotoneAntitoneGt {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : NumRk10.AntiTopInfLeRightLe r Y) :
    NumRk10.AntiTopInfLeRightLe r fun j => cutWtGt (Y j) :=
  ⟨monotoneSub2.comp_antitone hY.anti, fun j => monotoneSub2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot13]⟩
/-- 证明 (convA r Y Z i).1 = NumRk10.conv r Y Z i。 -/ private theorem convE {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convA r Y Z i).1 = NumRk10.conv r Y Z i := Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.1) (fun _ _ => rfl) rfl
/-- 用线性估计证明条件 SubPrimesCond_2。 -/ theorem goodKey (good : SubValCondCond) : SubPrimesCond_2 := by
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

section -- P.M93381
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms
namespace ArithAllDegreesFormCond_68
/-- 给出 ∑ ℓ ∈ s, Real.log ℓ * f ℓ 的上界。 -/ theorem logBound_173 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ := Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end ArithAllDegreesFormCond_68
open ArithAllDegreesFormCond_68 in
/-- 用线性估计证明条件 ArithAllDegreesFormCond_68。 -/ theorem supInf : ArithAllDegreesFormCond_68 := by
  intro sup inf lower errCond hMap_306 A q a U U' V ha hU hU'
  classical
  set s := (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := hMap_306 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.indepCondNorm q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a W W' := fun W W' => by
    simp only [NumFieldPrimesPlaceDegData.indepCondNorm, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a (U ⊔ U') V ≤ ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact logBound_173 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V (U ⊓ U') ≤ ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact logBound_173 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have primeCond_24 := (errCond A.F q a ha).2
    have key : normFinrankPadicValInt q a * RLat.rel U U' ≤ ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      rw [primeCond_24, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M28719
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由 assembleAux 推出 PrimesSubCond_4。 -/ theorem constantFamilyComparisonConstant_4 : PrimesSubCond_4 :=
  assembleAux relRelNonneg grpOverMono logIdeal_2
/-- 由 assembleSup 推出 PrimesSubCond_5。 -/ theorem assembleSupFinSummable : PrimesSubCond_5 :=
  assembleSup supInf matrixMapOne finSummable hUInsert hUUnfoldMap hUScalar hUMatrix logIdeal_2
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end

section -- P.M95461
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.E.ValMvP
/-- 用多项式估计证明条件 PrimesSupportMonomCond_2。 -/ theorem submodHN_2 (evalEqEvalDistinct : ConvIndexTheory.PrimesIntegralEqCond_2) : PrimesSupportMonomCond_2 := by
  intro A q w Θ R N m sm37 hMvPolyEq_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.natNeEval2 q).intE ((A.natNeEval2 q).isUnitIffEval (m • w)) = 0 := ((A.natNeEval2 q).intgIdL (m • w) (m • w)).2.1
  have toSm3 : StepLog ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLog Θ 1 ((N * R : ℕ) : ℝ) := (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := evalEqEvalDistinct A one_pos (sm37.smul _) hMvPolyEq_24 toSm3 mΘ q _ hvol
  have h1 := ((A.natNeEval2 q).matEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.natNeEval2 q).distBd13 (APF.RMA.box ((N : ℝ≥0) • w) Θ) ((A.natNeEval2 q).isUnitIffEval (m • w)))).2
  rw [(A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.natNeEval2 q).natAbsEqMul m 0 Θ ((A.natNeEval2 q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N : ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, negAddRevEq, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixEq_28 := mulLePow_26 (W := radius w.negShift) (B := radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift) (I := cPair w.negShift Θ.negShift)
    (T := radius Θ.negShift) hN' hsq
  unfold NumFieldPrimesPlaceDegData.matrixSupportMonom
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.natNeEval2 q).b Θ ((A.natNeEval2 q).isUnitIffEval (m • w)) ≤ A.B.scalarIm q ((N : ℝ≥0) • w) Θ
      + m * radius w.negShift * radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift - N * m * radius w.negShift ^ 2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatrixEq_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.negShift ^ 2 / (2 * N)) = m * m * (radius Θ.negShift ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M45627
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 逐步推得 (p : R) ^ (k + 1) ∣ x ^ p - y ^ p。 -/ private theorem powDivisibility_23 {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : R) ∣ x - y := (dvd_pow_self _ (by omega)).trans h
  have h2 := mul_dvd_mul h (dvd_geom_sum₂_self h1)
  rw [← geom_sum₂_mul, pow_succ, mul_comm _ (x - y)]
  exact h2
omit [NumberField 𝔽] in
/-- 改写后证明左端元素属于 RingHom.ker (Pair.rkBd ⟨P, τ⟩)。 -/ private theorem ringHomMembership_3 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) :
    ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker (Pair.rkBd ⟨P, τ⟩) := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _
/-- 改写后证明与核有关的存在性结论。 -/ private theorem powMemRingHom (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) (a : 𝓞 𝔽) :
    ∃ y, a - y ^ (P : ℕ) ∈ RingHom.ker (Pair.rkBd ⟨P, τ⟩) := by
  set 𝔭 := RingHom.ker (Pair.rkBd ⟨P, τ⟩)
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := ringHomMembership_3 P τ
  have hNeA : 𝔭 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hP
    exact P.2.ne_zero (by exact_mod_cast hP)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := 𝔭.finiteQuotientOfFreeOfNeBot hNeA
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨z, hz⟩ := surjective_frobenius (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) (Ideal.Quotient.mk 𝔭 a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, ← hz, frobenius_def]
/-- 用归纳法证明 τ = τ'。 -/ theorem ringHomKerEq (P : Nat.Primes) (τ τ' : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) (h : ∀ a, (τ a).coeff 0 = (τ' a).coeff 0) :
    τ = τ' := by
  set 𝔭 := RingHom.ker (Pair.rkBd ⟨P, τ⟩)
  have hcoeff : ∀ x y : WittVectorSubfieldCarrier P, (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y =>
    map_sub (WittVector.constantCoeff) x y
  have hmem : ∀ m, m ∈ 𝔭 ↔ (τ m).coeff 0 = 0 := fun m => Iff.rfl
  have hdvd : ∀ m ∈ 𝔭, ((P : ℕ) : WittVectorSubfieldCarrier P) ∣ τ' m := fun m hm => by
    rw [← Ideal.mem_span_singleton, WittVectorSubfieldCarrier.idealIffCoeff, ← h m]
    exact (hmem m).1 hm
  obtain ⟨s, hs, hsmImpl⟩ : ∃ s ∉ 𝔭, ∀ m ∈ 𝔭, ∃ z, s * m = (P : ℕ) * z := by
    have hle : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).2 (ringHomMembership_3 P τ)
    obtain ⟨J, hJA⟩ := Ideal.dvd_iff_le.2 hle
    have hPair : ¬ J ≤ 𝔭 := fun hJpImpl => ringHomNotMem P τ (by
      have h1 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := hJA ▸ Ideal.mem_span_singleton_self _
      rw [sq]
      exact Ideal.mul_mono_right hJpImpl h1)
    obtain ⟨s, hsJImpl, hs⟩ := Set.not_subset.1 hPair
    refine ⟨s, hs, fun m hm => ?_⟩
    have h1 : m * s ∈ Ideal.span {((P : ℕ) : 𝓞 𝔽)} := hJA ▸ Ideal.mul_mem_mul hm hsJImpl
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨z, by rw [mul_comm s, ← hz, mul_comm]⟩
  have hunit : IsUnit (τ s) := (WittVectorSubfieldCarrier.isUnitIffCoeff P _).2 fun h0 => hs ((hmem s).2 h0)
  have key : ∀ k : ℕ, ∀ a, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1) ∣ τ a - τ' a := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, WittVectorSubfieldCarrier.idealIffCoeff, hcoeff, h, sub_self]
    | succ k ih =>
      have hm : ∀ m ∈ 𝔭, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1 + 1) ∣ τ m - τ' m := by
        intro m hm
        obtain ⟨z, hz⟩ := hsmImpl m hm
        have h1 : ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1 + 1) ∣ τ s * τ m - τ' s * τ' m := by
          rw [← map_mul, ← map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub, pow_succ' _ (k + 1)]
          exact mul_dvd_mul_left _ (ih z)
        have h2 : ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1 + 1) ∣ (τ s - τ' s) * τ' m := by
          rw [pow_succ]
          exact mul_dvd_mul (ih s) (hdvd m hm)
        have h3 : τ s * (τ m - τ' m) = (τ s * τ m - τ' s * τ' m) - (τ s - τ' s) * τ' m := by ring
        have h4 := dvd_sub h1 h2
        rw [← h3] at h4
        exact hunit.dvd_mul_left.1 h4
      intro a
      obtain ⟨y, hy⟩ := powMemRingHom P τ a
      have e : τ a - τ' a = (τ y ^ (P : ℕ) - τ' y ^ (P : ℕ)) + (τ (a - y ^ (P : ℕ)) - τ' (a - y ^ (P : ℕ))) := by
        simp only [map_sub, map_pow]
        ring
      rw [e]
      exact dvd_add (powDivisibility_23 _ _ (by omega) (ih y)) (hm _ hy)
  refine RingHom.ext fun a => sub_eq_zero.1 (WittVectorSubfieldCarrier.xEqZero_25 P _ fun k => ?_)
  exact (pow_dvd_pow _ k.le_succ).trans (key k a)
end Arithmetic.AllDegreesForm
end
end

section -- P.M83097
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 由 P 推出 NumFieldPrimesCond_2。 -/ theorem arithmeticAllDegreesForm_13 : NumFieldPrimesCond_2 := fun _ _ _ P =>
  ⟨fun τ => ringHomNotMem P τ, fun τ τ' h => ringHomKerEq P τ τ' h⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M43251
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 将 mono、and 等组织成一组数据。 -/ structure MonoAndAllPData {A : SmMask} {n : ℕ} (S : SubRead A n) : Prop where
  mono : ∀ {m m' q q'}, S.EvalGtNcard m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcard m' q'
  and : ∀ {m m' q q'}, S.EvalGtNcard m q → S.EvalGtNcard m' q' → S.EvalGtNcard (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.PrA → Prop), (∀ i ∈ s, S.EvalGtNcard m (r i)) → S.EvalGtNcard (s.card * m) fun P => ∀ i ∈ s, r i P
  cardAux_4 : ∀ {m q}, S.EvalGtNcard m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.EvalGtNcard 0 q
  hMulGt : ∀ {f g} {X ε : ℝ}, A.BelowA f g → PrimePadicValNatCond g X → 0 < ε → S.EvalGtNcard (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, PrimePadicValNatCond g X → 0 < ε → S.EvalGtNcard (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.psIdl) (X : ℝ), u ≠ 0 → logNorm u ≤ X → S.EvalGtNcard (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.EvalGtNcard 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.psIdl) (X : ℝ), M ≠ 0 → logNorm M ≤ X → S.EvalGtNcard (2 * X) fun P =>
    ∀ (u : A.psIdl) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - S.real18) ≤ normFinrankPadicValInt P.1 (u ^ G)
/-- 要求满足 MonoAndAllPData S。 -/ def NumFieldCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n), MonoAndAllPData S
/-- 要求 0 ≤ logNorm x 等条件。 -/ def NumFieldExpCond_2 : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ logNorm x ∧ logNorm x ≤ varLocalHeight x ∧
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ varLocalHeight x + varLocalHeight y + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ (y ≠ 0 → x ∣ y → logNorm x ≤ logNorm y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → varLocalHeight (N : 𝓞 F) ≤ X) ∧ 0 ≤ logFinrank_2 F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, varLocalHeight (f i) ≤ X) →
    varLocalHeight (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ varLocalHeight (∏ i, f i) ≤ Fintype.card ι * X
/-- 规定极化配对所需满足的全称条件。 -/ def HtTransferA : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (y y' : A.M.F), S.SmH y → S.SmH y' →
  A.D (APF.RMA.box y y') ≤ A.D y + A.D y' + S.lamBinEnt ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.EvalGtNcard S.lamBinEntropy_2 fun P => A.B.scalarIm P.1 y y' ≤ S.η ∧
    dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ≤ S.algIndepEqZero ∧
    dist y y' ≤ dist (A.reduceFil P y) (A.reduceFil P y') + S.algIndepEqZero ∧ cPair (A.reduceFil P y) (A.reduceFil P y') ≤ cPair y y' + S.algIndepEqZero ^ 2 / 2
/-- 规定和式所需满足的全称条件。 -/ def ArithAllDegreesFormCond_12 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ valLtOne S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) ∧ valLtOne S a a = 0
/-- 将 metric、fix 等组织成一组数据。 -/ structure MetricDistPData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = valLtOne S a b ∧ radius (S.mvPEqEval w a P E) = valLtOne S a 0 ∧ (S.mvPEqEval w a P E).mom1 = 0 ∧
    cPair (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : sgEquiv), (∀ α, moveVar h (E α) = E α) → h • S.mvPEqEval w a P E = S.mvPEqEval w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → MatrixCond_2 P (w ∘ f) ∧ S.mvPEqEval w a P E = S.mvPEqEval (w ∘ f) b P E
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.psIdl), SmLiftH top bot → MatrixCond_2 P (matrixAux_31 top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) →
      S.mvPEqEval (matrixAux_31 top bot c w) a P E = S.mvPEqEval w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.mvPEqEval w a P E).truncate x) (S.mvPEqEval w a P E) ≤ 2 * valLtOne S a 0 ^ 2 / x
/-- 要求满足 MetricDistPData S P w E。 -/
def TypCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜), P ∈ S.W → MatrixCond_2 P w → LocU (fun ω α => E α ω) → MetricDistPData S P w E
/-- 将 opTgt、smul 等组织成一组数据。 -/ structure SubmodDistSmulPData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) : Prop where
  opTgt : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.MatrixCondZModCond P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.MatrixCondZModCond P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.MatrixCondZModCond P Z w b y' e' p → dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ≤ t →
    S.MatrixCondZModCond P Z w (a + b) (APF.RMA.box y y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) (φ : (𝒜' → ℤ) → 𝒜 → ℤ) (w' : σ → 𝒜' → A.psIdl) (g : sgEquiv)
    (p' : ℝ), (∀ α, Loc (Z α)) → saMvP (submodAux_21 g Z) (eNNRealId φ Z') p' → TopBotCond φ w w' → S.MatrixCondZModCond P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w' : σ → 𝒜' → A.psIdl) (g : sgEquiv)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) Z E p) → saMvP (submodAux_21 g (eNNRealId φ Z)) Z' p' →
    TopBotCond φ w' w → p + p' + p'' ≤ 1 / 2 → S.MatrixCondZModCond P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.binBd (p + p' + p'')) p''
/-- 要求满足 SubmodDistSmulPData S P Z w a y e p。 -/
def SubmodDecCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W → S.MatrixCondZModCond P Z w a y e p → SubmodDistSmulPData S P Z w a y e p
/-- 用存在条件刻画与指数函数有关的性质。 -/ def SubmodFamCond : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (x : ℝ), LocMes Z z 0 →
  (∀ {A : SmMask} {n : ℕ} (S : SubRead A n), (∀ α, x ≤ z α) → S.FamA Z (2 * Fintype.card 𝒜 * Real.exp (n * S.real18 - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) → (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
/-- 规定对数所需满足的全称条件。 -/ def SubmodElimCond : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → sm16) (z z₁ : 𝒜 → ℝ) (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → LocMes Z (Sum.elim z₁ fun α => z α - Real.log u) 0 → (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  LocMes (eNNRealId (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
/-- 规定半径所需满足的全称条件。 -/ def SubmodFamCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ), S.FamA Z p → S.SmH y → S.SmH y' →
  S.SmBd Z w a y e p m → S.SmBd Z w b y' e' p m' → m + m' + S.lamBinEntropy_2 < S.card →
  |dist y y' - valLtOne S a b| ≤ e + e' + S.algIndepEqZero ∧ |cPair y.negShift y'.negShift - singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
    e * valLtOne S b 0 + e' * (valLtOne S a 0 + 2 * e) + S.algIndepEqZero ^ 2 / 2 ∧ |radius y.negShift - valLtOne S a 0| ≤ e ∧ |radius y - valLtOne S a 0| ≤ e ∧ |y.mom1| ≤ e
/-- 要求存在满足有限类型的基数条件的 x。 -/
def SubmodCardCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ) (p m : ℝ),
  (∀ i, A.FamInter R (D i) (y i)) → Fintype.card ι * R ≤ S.ratFuncSubmodule → ∑ i, (D i + S.lamBinEnt) ≤ S.TrdegOverCondition →
  S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧ ∀ i, S.MatrixCondZModCond P Z w (a i) (y i) (e i) p) → ∃ x, A.FamInter (Fintype.card ι * R) (∑ i, (D i + S.lamBinEnt)) x ∧
    S.SmBd Z w (∑ i, a i) x (∑ i, (e i + S.algIndepEqZero)) p (m + Fintype.card ι * S.lamBinEntropy_2)
/-- 规定维特向量所需满足的全称条件。 -/ def PminInjectiveCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z)
  (s : A.psIdl) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + logAux_6 S.c₀ k R H ≤ X → varLocalHeight s + H + 1 ≤ T →
  S.EvalGtNcard (4 * (k * R) * X / S.η + 2 * k * T) fun P => Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.reduceFil P (C.rHBd s))
      (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 (P.2 s))) ≤ √(4 * (k * R) * S.η)
/-- 规定矩阵所需满足的全称条件。 -/
def SubmodTopCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.MvPBall k R H N z) (s : A.psIdl) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) → (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (eNNRealLeMetric n S.κ (fun j => a (top β, j)) - eNNRealLeMetric n S.κ fun j => a (bot β, j)) ≤ μ → (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + logAux_6 S.c₀ k R H ≤ X → varLocalHeight s + H + 1 ≤ T →
  S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧ ∀ v, S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N v) w) a (z v) e p) →
  S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.rHBd s) (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))
/-- 将 rep、mono 等组织成一组数据。 -/ structure SubmodRepMonoPData {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → sm16) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) a y e p m, S.SmBd F w a y e p m → S.NatDegreeBddDegreeCond_2 F y e p m
  mono : ∀ y e p m e' p' m', S.NatDegreeBddDegreeCond_2 F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.NatDegreeBddDegreeCond_2 F y e' p' m'
  box : ∀ y y' e e' p m m', S.NatDegreeBddDegreeCond_2 F y e p m → S.NatDegreeBddDegreeCond_2 F y' e' p m' → S.SmH y → S.SmH y' →
    S.NatDegreeBddDegreeCond_2 F (APF.RMA.box y y') (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : L2F.PrimesPmin φ), LipschitzWith 1 φ → S.NatDegreeBddDegreeCond_2 F y e p m → S.NatDegreeBddDegreeCond_2 F (L2F.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : sgEquiv) y e p p' m, (∀ α, Loc (F α)) → saMvP (submodAux_21 g F) (eNNRealId φ F) p' → ValFinty ψ →
    (∀ v, ψ (φ v) = v) → S.NatDegreeBddDegreeCond_2 F y e (p + p') m → S.NatDegreeBddDegreeCond_2 F (g⁻¹ • y) e p m
  sym : ∀ I (g : sgEquiv) y e p m m', S.NatDegreeBddDegreeCond_2 F y e p m → S.LeadInlCarrier I F g p m' → S.SmBd2 I (g • y) (2 * (radius y.negShift + e)) e (m + m')
/-- 要求满足 SubmodRepMonoPData S F。 -/
def SubmodLocCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → sm16), SubmodRepMonoPData S F
/-- 规定距离所需满足的全称条件。 -/ def SubmodLocCond_4 : Prop := ∀ {K : Type} [Field K] (W : GsGeo K) {Γ : Type} (E : MSS → Γ) (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : sgEquiv, moveVar h E = E → h • x = x) → (∀ g : sgEquiv, Indep (moveVar g E) E → dist x (g • x) ≤ δ) →
  (∀ h : sgEquiv, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : sgEquiv, Indep (moveVar g E) E →
    Indep (moveVar g' (ResGeo.pairV (moveVar g E) E)) (ResGeo.pairV (moveVar g E) E) → dist (APF.RMA.box x (g • x)) (g' • (APF.RMA.box x (g • x))) ≤ √2 * δ
/-- 用存在条件刻画与距离有关的性质。 -/ def SubgroupEquivCardCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (I : Finset MAI) (y : A.M.F) (δ e m : ℝ), S.SmH y → S.SmBd2 I y δ e m →
  (∃ g : sgEquiv, E.UnivFilterH.DisjointRenamingCond I g ∧ S.SmBd2 I (APF.RMA.box y (g • y)) (√2 * δ) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)) ∧
  (m + S.lamBinEntropy_2 < S.card → ∀ h : sgEquiv, dist y (h • y) ≤ 2 * δ + 2 * e + S.algIndepEqZero)
/-- 限制 Φ y 的上界。 -/ def SubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (I : Finset MAI) (Φ : A.M.F → ℝ) {j₀ : ℕ} (h : Fin j₀ → sgEquiv) (a₀ a₁ a' μ : ℝ),
  S.SubgroupEquivBoxPminData I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.FamInter ρ D y →
  2 ^ j * ρ ≤ S.ratFuncSubmodule → 2 ^ j * (D + S.lamBinEnt) ≤ S.TrdegOverCondition → S.SmBd2 I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.lamBinEntropy_2 < S.card →
  Φ y ≤ (a₀ + j * a') * radius y.negShift + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.algIndepEqZero)) + μ
/-- 规定半径所需满足的全称条件。 -/ def PlaceMatrixCond : Prop := ∀ {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) (x x' T : L2F 𝔏) (c : ℝ),
  v.b x' (v.isUnitIffEval x) - cPair x.negShift x'.negShift ≤ c → v.b x (v.isUnitIffEval x') - cPair x'.negShift x.negShift ≤ c →
  (v.b T (v.isUnitIffEval x) + v.b T (v.isUnitIffEval x')) / 2 - radius T.negShift * √(2 * c + radius x.negShift * √c) ≤ v.b T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x')))
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M47110
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 用维数定义 logFinrank_5。 -/ def logFinrank_5 (F : Type) [Field F] [NumberField F] : ℝ := 100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
/-- 以 C.E.rHBd ((s : A.F), (Q : A.F)) 定义此量。 -/
def arFm2 {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (s : A.psIdl) (Q : ℕ) : A.M.F := C.E.rHBd ((s : A.F), (Q : A.F))
/-- 将 fin、mvP4 等组织成一组数据。 -/ structure FinSupportMonomMvPolyData (A : SmMask) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.MvPBall k R H N z) (s : A.psIdl) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q → A.IsFinGenerated (arFm2 C s Q) ∧ BinFm.IntStep (arFm2 C s Q) (k * R)
  mvP4 : ∀ {k R H N z} (C : A.MvPBall k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.psIdl) (y : A.M.F), A.IsFinGenerated y → BinFm.IntStep y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.psIdl) ^ m) → 2 * house (s : A.F) ≤ ((q : ℕ) : ℝ) ^ m →
    A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval y) (arFm2 C s (q ^ m)) ≤ ∑ v, A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval y) (z v) +
      m * Real.log (q : ℕ) * (radius (arFm2 C s (q ^ m)).negShift * (∑ v, radius (z v).negShift - radius (arFm2 C s (q ^ m)).negShift)) +
      (k + 1) * log7 c k R H + (k * R : ℝ) ^ 2 * logFinrank_5 A.F
  red : ∀ {k R H N z} (C : A.MvPBall k R H N z), ∃ (f : A.PrA → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 c k R H)) ∧ ∀ (P : A.PrA) (s : A.psIdl) (Q : ℕ) (σ : WittVectorSubfieldCarrier P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : WittVectorSubfieldCarrier P.1) → Q * σ = P.2 s → (∀ v, IsUnit (σ - (N v : WittVectorSubfieldCarrier P.1))) →
      dist (A.reduceFil P (arFm2 C s Q))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 σ)) ^ 2 ≤ 4 * (k * R) * f P
/-- 用存在条件刻画与弗罗贝尼乌斯作用有关的性质。 -/ def NumFieldCond_14 : Prop := ∀ (A₀ : AGG) (d₀ : ArakDeg A₀) (F : Type) [Field F] [NumberField F], IsFrobeniusRankInvariant A₀ →
  ∃ (B : NumFieldPrimesPlaceDegData A₀ F) (dg : NumFieldDegSubDegData d₀ B), FinSupportMonomMvPolyData ⟨F, A₀, d₀, B, dg⟩ 2000
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M82805
open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperatorsTheory.ExpBd.CastNonnegBigOperatorsTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
/-- 用线性估计证明条件 ArithCond_112。 -/ theorem arithmeticCond_56 : ArithCond_112 := by
  intro _hV isAffineOpen_4 fibreAux_2 hF
  obtain ⟨-, -, -, -, onePtD, -, hunitAux_4, -, corollariesAux_535⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ hD hs htsAux
  obtain ⟨hk0Aux, zeroLeCardDistinct⟩ := hk
  have ht0Aux : (0 : ℝ) ≤ t := by
    have h1 := hB.hPowBd14.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact HtsPminTheory.sEval F S b C J t t a e p m s hN hB ht0Aux le_rfl ha hk0Aux zeroLeCardDistinct hH hρ hD htsAux
    (corollariesAux_535 n S.κ _ _ S.hValueNonneg_3 hI).2
    (onePtD F S s hy hs).2.2.2
    (fun T hT hp => (hunitAux_4 F S s a e p m T hn hαγ hL hy hR hI hk0Aux hp hs hT).1)
end Arithmetic.E.PminBigOperatorsTheory.ExpBd.CastNonnegBigOperatorsTheory
end

section -- P.M11885
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH
/-- 由 offData_2 推出 SubmodCondCond。 -/ theorem offDataArith : SubmodCondCond :=
  offData_2 arithmeticElimInr arithmeticAux_83 arithmeticFilter_2
    ExpBd.Datum.arithmeticFilter_4
    ExpBd.Datum.castAux_25
    ExpBd.SubmodSupportMonomCond.arithmeticFilter_8
    ExpBd.SubmodSupportMonomCond.offData_3
    ExpBd.MassSqrtSqTheory.arithmeticFilter_5
    ExpBd.SubmodPrimesCond.arithmeticFilter_7
    ExpBd.NumFieldFinrankCond_14.formMonic
    ExpBd.SubmodPminCond.completionEqGoodReduction
    ExpBd.SubmodLocCond_3.arithmeticFilter_6
/-- 由 arithmeticAux_149 推出 ArithCond_74。 -/ theorem arithmeticAux_71 : ArithCond_74 :=
  arithmeticAux_149 arithmeticElimInr arithmeticAux_83 arithmeticFilter_2 offDataArith ExpBd.CastNonnegBigOperatorsTheory.arithmeticCond_56
end Arithmetic.E.PminBigOperatorsTheory
end

section -- P.M34622
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP Arithmetic.AllDegreesForm
/-- 要求存在满足维特向量条件的 π。 -/ def PrimeDepCond_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), WittMod p c → ∃ π : ∀ N : ℝ, psIdl (APF.ResGeo.PFC p) dep →ₗ[APF.ResGeo.PFC p] DualCarrier p dep (APF.ResGeo.PFC p) N,
    DepSurjDep p dep (APF.ResGeo.PFC p) π (dep23 p dep c (APF.ResGeo.PFC p)) ∧
      ∀ y : ι → WittVectorSubfieldCarrier p, MvPolyConstantCoeffCond π (depAux_26 dep c (APF.ResGeo.PFC p) y) y
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M22500
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP Arithmetic.AllDegreesForm
/-- 由 p 推出 PrimeDepCond_14。 -/ theorem depSubfield_9 (hF : PrimeDepCond_27) (hL : PrimeDepCond_31) : PrimeDepCond_14 := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := exPowInt (p := p)
  obtain ⟨π, hπ, hENNRealEqBy⟩ := hF p dep c hc
  refine ⟨π, dep23 p dep c (APF.ResGeo.PFC p), depAux_26 dep c (APF.ResGeo.PFC p), hπ, hENNRealEqBy, ?_⟩
  intro A _ _ D t ht hCutEqMin
  obtain ⟨ϱ, ν, hl, htrAux⟩ := hL p dep (APF.ResGeo.PFC p) c hc A D t ht hCutEqMin
  exact ⟨ϱ, ν, hl, fun x y hxy => htrAux x y hxy⟩
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M33004
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 给出 matrixFinrankEq 的逐点定义。 -/ def matrixFinrankEq (ξ : SubmodZModCarrier W n) (E : G.mat2 dep → MSS → ZMod (p ^ n)) (y : ι → WittVectorSubfieldCarrier p)
    (T : Finset (WCP.inrE dep)) : W.M.F := ξ E (Matrix.of (G.rkE dep y fun α => Pi.single α 1)) (G.wt dep (eval3 T) 0)
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

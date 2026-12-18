import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials7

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

/- P.M22142 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]
/-- 由leftMulMatrix构造matrixFinrank_5。 -/
def matrixFinrank_5 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) :
    Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)
/-- 逐点定义matrixFinrank_6。 -/
def matrixFinrank_6 (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K :=
  Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)
variable (P : ℕ) [Fact P.Prime] [CharP K P]
include P in
/-- 改写后证明RingHom.ker不等。 -/
private theorem ringHomNeBot (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)
/-- 由ker_isPrime推出RingHom.ker。 -/
private theorem ringHomKer_11 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ
/-- 由finiteQuotient推出Finite。 -/
private theorem ringHomKer_18 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ
omit [NumberField 𝔽] [Fact P.Prime] in
/-- 改写后证明CharP。 -/
private theorem charPRingHom (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]
/-- 改写后证明所需的f存在。 -/
theorem cardEqPow_4 (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) =
    P ^ f := by
  have := ringHomKer_11 (ringHomNeBot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := ringHomKer_18 (ringHomNeBot P τ)
  have := charPRingHom P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩
/-- 用反证法证明所需的c存在。 -/
theorem powDistinct_2 (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    {i j : ℕ}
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
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le,
      map_pow, map_pow, RingHom.kerLift_mk]
    exact (h c).symm
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have hNeA := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 𝔽 ⧸ RingHom.ker τ)
      (Nat.sub_ne_zero_of_lt hlt) hP
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots hNeA).2 (by simp [hR x]))
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.sub_ne_zero_of_lt hlt) hP,
      Finset.card_univ,
    ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))
end Arithmetic.AllDegreesForm.PairSubCond
end
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]
/-- 整理多项式得Ideal.absNorm。 -/
private theorem idealDivisibility_2 {J : Ideal (𝓞 𝔽)} (hJ0Aux : J ≠ ⊥)
    (hJA : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have hNeA : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero hNeA
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hAlgebraicNumbersDivisibility : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := hJA ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, iooCarrier_5⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [iooCarrier_5, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w hAlgebraicNumbersDivisibility)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx
omit [Fact P.Prime] in
/-- 改写后证明绝对范数恒等式。 -/
private theorem idealEqFinrank_6 :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
/-- 由整数约束推出Ideal.span不等。 -/
private theorem idealDistinct_4 :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := idealEqFinrank_6 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := idealEqFinrank_6 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this
/-- 改写后证明所需的x存在。 -/
private theorem xNePadicValNat {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      multiplicity P (Ideal.absNorm (Ideal.span {x})) = multiplicity P (Ideal.absNorm I) := by
  obtain ⟨hPb, hEvalGtElim⟩ := idealDistinct_4 (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hL0Aux : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [hL0Aux, sup_bot_eq] at hcop
    exact hEvalGtElim hcop
  have hL0Aux : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hltCore : Ideal.absNorm L ≠ 0 := fun h => hL0Aux (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    idealDivisibility_2 P hL0Aux (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI hltCore, padicValNat.eq_zero_of_not_dvd hnd, add_zero]
/-- 由整数约束推出所需的a存在。 -/
theorem aNePadicValInt (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := idealDistinct_4 (𝔽 := 𝔽) P
  have hMvPolyEq_4 : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr hMvPolyEq_4
  have hker0 : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have hvAux : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) =
      multiplicity P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := xNePadicValNat P hker0
  obtain ⟨J, hJA⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ0Aux : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hJA
    exact hPb hJA
  obtain ⟨b, hb, hb0Aux, hbv⟩ := xNePadicValNat P hJ0Aux
  refine ⟨a, b, ha0, hb0Aux, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [hvAux, hav, hnorm, padicValNat.prime_pow]
  · have real56 : Ideal.absNorm J ≠ 0 := fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
    have coeff52 := congrArg (multiplicity P) (idealEqFinrank_6 (𝔽 := 𝔽) P)
    rw [hJA, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) real56,
      padicValNat.prime_pow, padicValNat.prime_pow] at coeff52
    rw [hvAux, hbv]
    omega
  · intro c hc
    rw [hJA, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb
end Arithmetic.AllDegreesForm.PairSubCond
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]
/-- 用反证法证明所需的C存在。 -/
theorem matrixFinrankEq_2 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) {f : ℕ}
    (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {b : 𝓞 𝔽}
    (hb : ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)}) :
    ∃ C : Matrix (Fin (finrank ℚ 𝔽)) (Fin f) K, matrixFinrank_5 ω b = C * matrixFinrank_6 P ω τ f := by
  classical
  let I : Ideal (𝓞 𝔽) := RingHom.ker τ
  let signType3 : 𝓞 𝔽 ⧸ I →+* K := RingHom.kerLift τ
  have hInjectiveEqRingHom : Function.Injective signType3 := RingHom.kerLift_injective τ
  have : CharP (𝓞 𝔽 ⧸ I) P := ⟨fun x => by
    rw [← map_eq_zero_iff signType3 hInjectiveEqRingHom, map_natCast, CharP.cast_eq_zero_iff K P]⟩
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have : Finite (𝓞 𝔽 ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hf]; positivity)
  let : Fintype (𝓞 𝔽 ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ I) := ZMod.algebra _ P
  let : Algebra (ZMod P) K := ZMod.algebra _ P
  have hdim : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ I) = f := by
    have h := Module.card_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ I)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hf] at h
    exact (Nat.pow_right_injective hP h).symm
  let e := (Module.finBasis (ZMod P) (𝓞 𝔽 ⧸ I)).constr K (M' := K)
  have : FiniteDimensional K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := LinearEquiv.finiteDimensional e
  have hrank : Module.finrank K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) = f := by
    rw [← e.finrank_eq, Module.finrank_fin_fun, hdim]
  let ψ : Fin f → (𝓞 𝔽 ⧸ I →+* K) := fun k => (iterateFrobenius K P k).comp signType3
  let χ : Fin f → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun k => (ψ k).toAddMonoidHom.toZModLinearMap P
  have hψ : ∀ k (c : 𝓞 𝔽), ψ k (Ideal.Quotient.mk I c) = τ c ^ P ^ (k : ℕ) := fun k c => by
    simp only [ψ, RingHom.comp_apply, iterateFrobenius_def]
    rfl
  have hinj : Function.Injective fun k => ((ψ k : 𝓞 𝔽 ⧸ I →+* K) : 𝓞 𝔽 ⧸ I →* K) := by
    intro i j hij
    by_contra hNeA
    obtain ⟨c, hc⟩ := powDistinct_2 P τ hf i.isLt j.isLt (fun h => hNeA (Fin.ext h))
    have := DFunLike.congr_fun hij (Ideal.Quotient.mk I c)
    change ψ i (Ideal.Quotient.mk I c) = ψ j (Ideal.Quotient.mk I c) at this
    rw [hψ, hψ] at this
    exact hc this
  have hind : LinearIndependent K χ := by
    have h1 := (linearIndependent_monoidHom (𝓞 𝔽 ⧸ I) K).comp _ hinj
    refine LinearIndependent.of_comp (LinearMap.ltoFun (ZMod P) (𝓞 𝔽 ⧸ I) K K) ?_
    convert h1 using 1
    ext k x
    rfl
  have htop := hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank])
  let g : Fin (finrank ℚ 𝔽) → (𝓞 𝔽 →ₗ[ℤ] K) := fun i =>
    ((Int.castAddHom K).comp ((Finsupp.applyAddHom i).comp
      (ω.repr.toAddMonoidHom.comp (AddMonoidHom.mulLeft b)))).toIntLinearMap
  have hg : ∀ i c, g i c = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hkerAux : ∀ i, I.restrictScalars ℤ ≤ LinearMap.ker (g i) := by
    intro i c hc
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hb c hc)
    rw [LinearMap.mem_ker, hg, ← ha, mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  let row : Fin (finrank ℚ 𝔽) → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun i =>
    (((I.restrictScalars ℤ).liftQ (g i) (hkerAux i)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ
          I).symm.toLinearMap).toAddMonoidHom.toZModLinearMap P
  have mulLeAdd : ∀ i c, row i (Ideal.Quotient.mk I c) = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hmem : ∀ i, ∃ C : Fin f → K, ∑ k, C k • χ k = row i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (htop ▸ Submodule.mem_top)
  choose C hC using hmem
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  have h := LinearMap.congr_fun (hC i) (Ideal.Quotient.mk I (ω j))
  rw [mulLeAdd, LinearMap.sum_apply] at h
  simp only [matrixFinrank_5, matrixFinrank_6, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Matrix.mul_apply,
    Matrix.of_apply, ← h, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hψ]
  rfl
end Arithmetic.AllDegreesForm.PairSubCond
section
open scoped Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm.PairSubCond
open APF Matrix
variable {K : Type} [Field K] {M : FMS.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]
/-- 按条件分段定义mat108。 -/
def mat108 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0
/-- 要求X.map的上界。 -/
def DerMid (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X
/-- 改写后证明和式的上界。 -/
theorem addBd21 {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arAct5]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
/-- 改写后证明X.map的上界。 -/
theorem matLeS {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩
/-- 改写后证明DerMid。 -/
theorem oneKroneckerOneSubmSystem [DecidableEq n] (X : M.Sub (ι × n)) : DerMid X 1 := by
  rw [DerMid, one_kronecker_one, SMS.Sub.matEqS]
/-- 改写后证明DerMid。 -/
theorem DerMid.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerMid X T) (h' : DerMid X T') :
    DerMid X (T + T') := by
  rw [DerMid, kronecker_add]
  exact (addBd21 _ _ X).trans (sup_le h h')
/-- 改写后证明DerMid。 -/
theorem DerMid.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : DerMid X T) (s : K) :
    DerMid X (s • T) := by
  rw [DerMid, kronecker_smul]
  exact (matLeS s _ X).trans h
/-- 改写后证明乘积恒等式。 -/
theorem matrixEq_697 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]
/-- 改写后证明DerMid。 -/
theorem DerMid.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerMid X T) (h' : DerMid X T') :
    DerMid X (T * T') := by
  rw [DerMid, matrixEq_697, ← SMS.Sub.hIdL]
  exact (SMS.Sub.monoE _ h').trans h
section EndSubmCond
variable {f : ℕ} (V : Matrix (Fin f) n K)
/-- 改写后证明乘积恒等式。 -/
theorem matrixEqDiagonal_2 [DecidableEq n] : V * (1 : Matrix n n K) =
    diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]
/-- 改写后证明乘积恒等式。 -/
theorem mulEqDiagonal_11 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]
/-- 改写后证明乘积恒等式。 -/
theorem addEqDiagonal {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]
/-- 分情形证明乘积恒等式。 -/
theorem mulEqDiagonal_12 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]
end EndSubmCond
variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)
/-- 用归纳法证明所需的D存在。 -/
theorem isIntegralDistinct_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, DerMid X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k =>
      (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, DerMid X D ∧ V * D =
      diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, oneKroneckerOneSubmSystem X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hVD⟩ := ih
      have h1 := addEqDiagonal V (hχ (c i j)) (mulEqDiagonal_12 V (-χ j (c i j)) (matrixEqDiagonal_2 V))
      have h2 := mulEqDiagonal_11 V (mulEqDiagonal_12 V (χ i (c i j) - χ j (c i j))⁻¹ h1) hVD
      refine ⟨_, (((hX _).add ((oneKroneckerOneSubmSystem X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, hVD⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, hVD.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have hNeA := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hNeA
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])
/-- 化简后证明arAct恒等式。 -/
theorem arithActionEq_96 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arAct M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arAct M.W (mat108 ι (V i)) x k := by
  simp only [arEqSum, kroneckerMap_apply, mat108, of_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp
omit [Fintype ι] [Fintype n] in
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_723 (s : K) (v : n → K) : mat108 ι (fun l => s * v l) = s • mat108 ι v := by
  ext k p
  simp only [mat108, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 逐点验证X.map恒等式。 -/
theorem matrixEqSubmSystem_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = SMS.Sub.pi fun i => X.map (mat108 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine SMS.Sub.smsIff.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (arithActionEq_96 V x k i).symm
  · intro z hz
    have hz' := fun i => SMS.Sub.smsIff.1 hz i
    choose y hy hyz using hz'
    choose D hD hVD using isIntegralDistinct_3 ρ V χ c X hX hχ hc
    refine ⟨∑ i, arAct M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, arAct M.W ((1 : Matrix ι ι K) ⊗ₖ V) (arAct M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i))
        (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • arAct M.W (mat108 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l =>
          (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← arActE, ← matrixEq_697, hVD i, arithActionEq_96, row, matrixEq_723, actE,
          Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]
/-- 改写后证明秩恒等式。 -/
theorem matrixEq_309 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, FMS.rank (X.map (mat108 ι (V i))) := by
  rw [matrixEqSubmSystem_3 ρ V χ c X hX hχ hc, FMS.smsEqSum]
/-- 由线性关系推出秩的上界。 -/
theorem matrixBound_74 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0)
    (modAux : DerMid X A) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤
        FMS.rank X := by
  have h := FMS.rankMapKer ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ SMS.Sub.comap ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf modAux (SMS.Sub.comapSmIff.1 ?_)
    rw [SMS.Sub.hIdL, ← matrixEq_697, hA, kronecker_zero, SMS.Sub.matEqBot]
  linarith [FMS.strictrank.monotone hle]
/-- 改写后证明秩的上界。 -/
theorem matrixBound_64 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K}
    (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, matrixEq_697, ← SMS.Sub.hIdL]
  exact FMS.subBd3 _ _
end Arithmetic.AllDegreesForm.PairSubCond
end
end
end

/- P.M02612 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
  [DecidableEq ι]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem matrixEq_207 (b : Basis n R S) (c : S) :
    funcGtCardEq b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [funcGtCardEq, h, Matrix.one_apply]
/-- 分情形证明乘积恒等式。 -/
private theorem matrixEq_651 [Fintype ι] (b : Basis n R S) (c c' : S) :
    funcGtCardEq b (c • (1 : Matrix ι ι S)) * funcGtCardEq b (c' • (1 : Matrix ι ι S)) =
      funcGtCardEq b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [matrixEq_207, matrixEq_207, matrixEq_207, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem algebraMapEqMatrix [Fintype ι] (b : Basis n R S) (r : R) :
    funcGtCardEq b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [matrixEq_207, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 =
      i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]
end Regular
section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]
/-- 改写后证明b.repr恒等式。 -/
private theorem reprEq_3 (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]
/-- 用外延性验证matZ恒等式。 -/
private theorem matrixEq_607 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽)
    (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : matZ ℚ (funcGtCardEq ω t) = funcGtCardEq b (mvPolyFractionRing t) := by
  ext k i
  simp only [matZ, funcGtCardEq, mvPolyFractionRing, Matrix.map_apply, Matrix.of_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, reprEq_3 ω b hb]
end Cast
/-- 分情形证明mvPolyFractionRing恒等式。 -/
private theorem matrixEq_269 {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [mvPolyFractionRing, h]
/-- 分情形证明matZ恒等式。 -/
private theorem matrixEq_165 {ι : Type} [DecidableEq ι] (q : ℤ) :
    matZ ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte,
        smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]
section Index
variable {A : AGG} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)
/-- 由Matrix推出A.realize恒等式。 -/
private theorem grpOverEq_26 {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.realize ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.realize_inf_comap ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [matrixEq_165, SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4,
      top_inf_eq,
    APF.AGG.subE2] at h
/-- 改写后证明A.localReal恒等式。 -/
private theorem relEq_83 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (S : A.M.Sub κ)
    (ht : S.map (matZ ℚ t) = S) (hs : S.map (matZ ℚ s) = S) :
    A.localReal ℓ t S = (A.pl ℓ).T.rel (A.realize ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have algebraicClosureAux_18 : (A.realize ℓ S).map t ≤ A.realize ℓ S := (A.map_realize_le ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.realize ℓ S).map s ≤ A.realize ℓ S := (A.map_realize_le ℓ s S).trans_eq (by rw [hs])
  have hPrimrecSuccEqZero_3 : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.isPurerank ℓ S).1).2.1
  have range117 : (A.realize ℓ S).map t = A.realize ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf algebraicClosureAux_18 (SMS.Sub.monoE t hPrimrecSuccEqZero_3)) ?_
    have hc : (A.realize ℓ S).comap t ≤ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← SMS.Sub.comapEqV]
      exact SMS.Sub.monotoneSetoid t (SMS.Sub.comapSmIff.1 hXs)
    have hinAux : (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap t ≤ A.realize ℓ S :=
      (inf_le_inf_left _ hc).trans (grpOverEq_26 ℓ hq S).ge
    rw [inf_comm, ← SMS.Sub.comapSm2]
    exact SMS.Sub.monoE t hinAux
  rw [APF.AGG.localReal, ht]
  refine RelEdist.rel3 (A.pl ℓ).T.toMSys ?_
  rw [inf_eq_right.2 algebraicClosureAux_18, range117]
/-- 用外延性验证和式恒等式。 -/
private theorem addEqENNReal {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (htsAux : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (matZ ℚ t) = S) :
    A.localReal ℓ s S + A.localReal ℓ t S = ENNReal.ofReal (padicValInt ℓ q * FMS.rank S) := by
  have hkerAux : SMS.Sub.comap (matZ ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc SMS.Sub.comap (matZ ℚ s) ⊥ ≤ SMS.Sub.comap (matZ ℚ s) (SMS.Sub.comap (matZ ℚ t) ⊥) :=
          SMS.Sub.monotoneSetoid _ bot_le
      _ = SMS.Sub.comap (matZ ℚ (t * s)) ⊥ := by
          rw [SMS.Sub.comapEqV]
          congr 1
          ext i j
          simp [matZ, Matrix.mul_apply]
      _ = ⊥ := by
        rw [htsAux, matrixEq_165, SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit,
            SMS.Sub.comapIffVal4]
  have h := APF.AGG.relEqEvalNe ℓ s t S
  have himgAux : APF.AGG.ratIm t S = S := ht
  have honeA : A.localReal ℓ (1 : Matrix κ κ ℤ) S = 0 := APF.AGG.localImInverse ℓ (Matrix.mul_one 1) S
  have himg1 : APF.AGG.ratIm (1 : Matrix κ κ ℤ) S = S := by
    show S.map (matZ ℚ 1) = S
    rw [matZ, Matrix.map_one _ Int.cast_zero Int.cast_one, SMS.Sub.matEqS]
  have hk : APF.AGG.restrictedKernel s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [hkerAux, inf_bot_eq]
  rw [himgAux, hk, APF.AGG.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hst,
    APF.AGG.localzsmul ℓ hq, honeA, zero_add, himg1] at h
  exact h.symm
end Index
section Lipschitz
variable {L : Type} [Lattice L] [RLat L]
/-- 由线性关系推出差的上界。 -/
private theorem subLeMul_7 {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * RLat.rkDist x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * RLat.rkDist x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [RLat.rkDist]
    linarith
  have h₂ : F y - F x ≤ c * RLat.rkDist x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [RLat.rkDist]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩
/-- 由多项式不等式推出乘积恒等式。 -/
private theorem leLePosLeAddEq {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (hvAux : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * RLat.rkDist x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ RLat.rkDist x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ RLat.rkDist x y :=
        (RLat.subBd y x).trans_eq (RLat.supInfCommEq y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hvAux])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := RLat.valNonneg8 x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ hvAux]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))
end Lipschitz
/-- 整理多项式得该结论。 -/
theorem normNatAbs : ArithAllDegreesFormCond_43 := by
  intro unifEqRoot hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with circleMapAux_6
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [circleMapAux_6] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [circleMapAux_6] using h
  obtain ⟨a', ha'⟩ := hdvd
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have hvAux : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by
    simp [circleMapAux_6, padicValInt, Int.natAbs_abs]
  set t := funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with adicAbvAddLeMax_2
  set s := funcGtCardEq ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with hs_defCore
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [hs_defCore, adicAbvAddLeMax_2, matrixEq_651, mul_comm, ← ha', hqc, algebraMapEqMatrix]
  have htsAux : t * s = q • 1 := by
    rw [hs_defCore, adicAbvAddLeMax_2, matrixEq_651, ← ha', hqc, algebraMapEqMatrix]
  have edgeAux_6 : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (matZ ℚ (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [matrixEq_607 ω E.b E.b_eq, matrixEq_269, ← E.st.map,
        SMS.Sub.smulSmulEq hc'.isUnit,
      SMS.Sub.matEqS]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.localReal ℓ s (E.st.e ι S) + A.localReal ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * FMS.rank S) := by
    intro S
    rw [addEqENNReal ℓ hq hst htsAux _ (edgeAux_6 a ha S), E.st.logAbs, hd, mul_assoc]
  have hSubAux_3 : ∀ S : E.B.M.Sub ι, A.localReal ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hSubAux_2 : ∀ S : E.B.M.Sub ι, A.localReal ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matZ ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matZ ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.localReal ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [relEq_83 ℓ hq hwu _ (hu S) (hw' S), relEq_83 ℓ hq hwu _ (hu S') (hw' S')]
    exact RelEdist.relBd3 _ ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have hHmonoEq_6 := hmono hst (edgeAux_6 a ha) (edgeAux_6 a' hSubtypeDistinct)
  have hHmonoEq_10 := hmono htsAux (edgeAux_6 a' hSubtypeDistinct) (edgeAux_6 a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.localReal ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.localReal ℓ s (E.st.e ι S)).toReal with hG
  have monicAux_34 : Monotone F := fun S S' h => ENNReal.toReal_mono (hSubAux_3 S') (hHmonoEq_6 h)
  have monicAux_33 : Monotone G := fun S S' h => ENNReal.toReal_mono (hSubAux_2 S') (hHmonoEq_10 h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (hSubAux_2 S) (hSubAux_3 S),
        ENNReal.toReal_ofReal (mul_nonneg hc (FMS.valNonneg5 S))] at h
    rw [FMS.subCardEq, ← h, hF, hG]
    ring
  have hlip := subLeMul_7 monicAux_34 monicAux_33 hFG
  have injectiveWord : ∀ S', E.B.StepGen S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal
        (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 S')),
      FMS.subCardEq]
  have key := leLePosLeAddEq hc (Nat.cast_nonneg _) hlip _ injectiveWord
      (fun S ε hε => (unifEqRoot A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (hSubAux_3 S)]
  change ENNReal.ofReal (F S) = _
  rw [key, FMS.subCardEq]
end Arithmetic.AllDegreesForm
end
section
open scoped Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Matrix PairSubCond
namespace SmulEqSmulLe
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
/-- 分情形证明matZ恒等式。 -/
theorem matrixEq_643 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : 𝓞 𝔽) :
    matZ K (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ matrixFinrank_5 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq, matZ, matrixFinrank_5, Matrix.one_apply]
  · simp [funcGtCardEq, matZ, matrixFinrank_5, Matrix.one_apply, h]
/-- 用外延性验证funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardEq b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]
/-- 改写后证明和式恒等式。 -/
theorem reprEq_18 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixFinrank_7 {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]
    (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : matrixFinrank_6 P ω τ f * matrixFinrank_5 (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * matrixFinrank_6 P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [matrixFinrank_6, matrixFinrank_5, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, reprEq_18 ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]
end SmulEqSmulLe
open SmulEqSmulLe in
/-- 用归纳法证明该结论。 -/
theorem hprimePrime : ArithAllDegreesFormCond_42 := by
  intro hprime hscAux A 𝔽 _ _ ω E isIntegralAux_184 π ι _ S
  classical
  obtain ⟨P, hSmulLe⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* AlgClosZMod P := Pair.rkBd ⟨P, hSmulLe⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 hSmulLe
  obtain ⟨f, rEqZero, hf⟩ := cardEqPow_4 (P : ℕ) τ
  obtain ⟨a, b, ha0, hb0Aux, valuationAux_89, hva, hvb, hbker⟩ := aNePadicValInt (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := matrixFinrankEq_2 (P : ℕ) ω τ hf hbker
  set V := matrixFinrank_6 (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [mvPolyFractionRing, h]
    rw [e, actE, arEqEval]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [mvPolyFractionRing, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, actE, arEqEval, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have valuationEq_58 : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map
      (matZ ℚ (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, matrixOfApplyEq ω E.b_eq]
  have hstab : ∀ c, DerMid X (matrixFinrank_5 ω c) := by
    intro c
    rw [DerMid, ← matrixEq_643]
    refine (A.map_red_le_and_rel_le P _ _).1.trans ?_
    rw [valuationEq_58]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have hMatrixBound_15 : ∀ c : 𝓞 𝔽, c ≠ 0 → FMS.rank X - FMS.rank
      (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S := by
    intro c hc
    have h2 := (A.map_red_le_and_rel_le P (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [valuationEq_58, smul_eq c hc, matrixEq_643] at h2
    have hidx := hscAux A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X)
        (B := X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : FMS.rank X = ((A.res P).M.rel X
        (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c))).toReal +
        FMS.rank (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) := by
      rw [FMS.rank, hsplit, ENNReal.toReal_add (FMS.relNe _ _) (FMS.relNe _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have hFinrankEq_31 : FMS.rank X = (finrank ℚ 𝔽 : ℝ) * FMS.rank S := by
    rw [hX, A.rank_red, E.st.logAbs, Fintype.card_fin]
  have hLogEqMulZero : 0 ≤ FMS.rank S := ENNReal.toReal_nonneg
  have mulLeAdd : ∀ i : ℕ, FMS.rank (X.map (mat108 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [mat108, matrixFinrank, hτ]
    | succ i ih =>
      rw [← ih, ← isIntegralAux_184 P (mat108 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [mat108, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (powDistinct_2 (P : ℕ) τ hf i.2 j.2
        (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (powDistinct_2 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := matrixEq_309 (matrixFinrank_5 (K := AlgClosZMod P) ω) V
      (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (matrixFinrank_7 ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, FMS.rank (X.map (mat108 ι (V i))) = L := fun i => mulLeAdd i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hVa : V * matrixFinrank_5 (K := AlgClosZMod P) ω a = 0 := by
    rw [hV, matrixFinrank_7, valuationAux_89]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have hupAux := matrixBound_74 V X hVa (hstab a)
  have hca := hMatrixBound_15 a ha0
  have hlowAux := matrixBound_64 X C V hC
  have hcb := hMatrixBound_15 b hb0Aux
  have hPadicValIntEq_2 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have hPadicValIntEq_3 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast rEqZero
  show FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) = FMS.rank S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * FMS.rank S := by nlinarith
  have h2 : (f : ℝ) * FMS.rank S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')
end Arithmetic.AllDegreesForm
end
end
end

/- P.M33876 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
namespace MatrixDetCond_10
/-- 化简后证明范数恒等式。 -/
private lemma equivEqNorm {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : ℂ) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
end MatrixDetCond_10
/-- 逐步推得MatrixDetCond_10。 -/
theorem htermEquiv : MatrixDetCond_10 := by
  intro s N K m hK hN
  have htermA : ∀ σ : Equiv.Perm (Fin s),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ ≤ ∏ i, K * m i := by
    intro σ
    rw [MatrixDetCond_10.equivEqNorm, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hN (σ i) i)
  calc ‖N.det‖ = ‖∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := by
        rw [Matrix.det_apply']
    _ ≤ ∑ σ : Equiv.Perm (Fin s), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (σ i) i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), ∏ i, K * m i := Finset.sum_le_sum fun σ _ => htermA σ
    _ = s.factorial * K ^ s * ∏ a', m a' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
end Arithmetic.VariantsCore.PrAxioms.MvPolyEffectiveFormCond
end
end
end

/- P.M92272 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 由多项式不等式推出对数的上界。 -/
theorem clogLeExp_2 (d : ℕ) (hd : 2 ≤ d) :
    36 * (((d + d : ℕ) : ℝ) ^ (Nat.clog 2 (d + d) + 1) * Real.exp
        (Real.log (d + d : ℕ) * (1 + Real.log (d + d : ℕ) / 2))) *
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
    have h : ((2 : ℝ) ^ c.pred) < ((d + d : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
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
  rw [hpowA, hpowA, ← Real.exp_log (by norm_num : (0 : ℝ) < 36), ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add,
    Real.exp_le_exp]
  push_cast
  have hL0Aux : 0 ≤ L := by rw [hL]; linarith
  have key : t * (2 * c * L) ≤ 2 * L * (t + L) := by nlinarith [mul_le_mul_of_nonneg_right hc hL0Aux]
  rw [hL] at key ⊢
  nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ t), sq_nonneg (l - t),
      mul_pos (by linarith : (0 : ℝ) < t) (by linarith : (0 : ℝ) < l)]
end Arithmetic.AllDegreesForm
end
end

/- P.M44110 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH
/-- 要求SubmFamCond_4。 -/
def HeightTransferCond_32 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmFamCond_4
/-- 要求SubmFamCond_3。 -/
def HeightTransferCond_38 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmFamCond_3
/-- 要求SubmMatrixCond_8。 -/
def HeightTransferCond_29 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmMatrixCond_8
/-- 要求HtTransferA。 -/
def HeightTransferCond_36 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA
/-- 要求SubmPrimesCond_2。 -/
def HeightTransferCond_28 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmPrimesCond_2
/-- 要求PrimesSubmCond。 -/
def HeightTransferCond_31 : Prop := SubmCondZSubm → MaxCondCardCondCond → PrimesSubmCond
/-- 要求ArithInlCondCond。 -/
def HeightTransferCond_35 : Prop := SubmCondZSubm → MaxCondCardCondCond → ArithInlCondCond
/-- 要求ArithInlCondCond_3。 -/
def HeightTransferCond_51 : Prop := SubmCondZSubm → MaxCondCardCondCond → ArithInlCondCond_3
/-- 要求SubmSizesCond_2。 -/
def HeightTransferCond_42 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmPrimesCond_2 → ArithInlCondCond_3 → SubmSizesCond_2
/-- 要求SubmSizesCond。 -/
def HeightTransferCond_30 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA → SubmPrimesCond_2 → ArithInlCondCond_3 → SubmSizesCond_2 → SubmSizesCond
/-- 要求SubmCond_23。 -/
def SubmCondCond_17 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_23
/-- 要求SubmCond_37。 -/
def SubmCondCond_20 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_37
/-- 要求SubmLocCond_7。 -/
def SubmCondCond_31 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmLocCond_7
/-- 要求该结论。 -/
def HeightTransferCond_46 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmLocCond_7 → SubmSubgroupEquivCond_6
/-- 要求SubmCond_33。 -/
def HeightTransferCond_44 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_33
/-- 要求SubmDistCond_2。 -/
def HeightTransferCond_37 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmDistCond_2
/-- 要求SubmDistCond_3。 -/
def HeightTransferCond_40 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmDistCond_3
/-- 要求SubmPrimesCond_3。 -/
def HeightTransferCond_49 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmPrimesCond_3
/-- 要求SubmCond_34。 -/
def HeightTransferCond_47 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA → SubmCond_34
/-- 要求SubmMCond_2。 -/
def HeightTransferCond_48 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA → SubmMCond_2
/-- 要求SubmCond_44。 -/
def SubmCondCond_26 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_37 → SubmCond_44
/-- 要求SubmRangeCond。 -/
def HeightTransferCond_41 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmRangeCond
/-- 要求SubmExpCond_2。 -/
def HeightTransferCond_39 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmExpCond_2
/-- 要求SubmExpCond_4。 -/
def HeightTransferCond_43 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmExpCond_4
/-- 要求SubmCond_45。 -/
def HeightTransferCond_45 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_34 → SubmCond_45
/-- 要求SubmCond_31。 -/
def HeightTransferCond_34 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_31
/-- 要求SubmMCond_3。 -/
def HeightTransferCond_33 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA → PrimesSubmCond → SubmMCond_2 → SubmMCond_3
/-- 要求SubmMCond_4。 -/
def SubmMCondSubm : Prop := SubmCondZSubm → MaxCondCardCondCond → PrimesSubmCond → SubmMCond_4
/-- 要求SubmCond_43。 -/
def SubmCondSubmCond : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_43
/-- 要求SubmPrimesCond_4。 -/
def SubmMCondCond_2 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmPrimesCond_4
/-- 要求SubmMCond。 -/
def SubmMCondCond : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmMCond_3 → SubmMCond_4 → SubmMCond
/-- 要求该结论。 -/
def ArithInlCondCond_7 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubgroupEquivSupportMonomial
/-- 要求该结论。 -/
def ArithInlCondCond_6 : Prop := SubmCondZSubm → MaxCondCardCondCond → SupportMonomialCond_4
/-- 要求该结论。 -/
def ArithInlCondCond_4 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmContainsSpecialLinear_4
/-- 要求该结论。 -/
def ArithInlCondCond_5 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmContainsSpecialLinear_3
end Arithmetic.E.InlH
end

/- P.M83151 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.PowSqLe
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 清分母后证明指数的上界。 -/
theorem expLeCard2 {n : ℕ} {σ : Type} [Fintype σ] (J t memOfValuationLeOne : ℝ) (z : σ → ℝ)
    (hJA : 20 ≤ J) (diffExp : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hValueNonneg_30 : memOfValuationLeOne = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ J⁻¹ := by
  have hJ0Aux : 0 < J := by linarith
  have hLog9 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0Aux : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have htermA : ∀ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * memOfValuationLeOne - z α ≤ -(3 * Real.log J) := by
      rw [hValueNonneg_30]
      have := hz α
      nlinarith [mul_nonneg ht0Aux (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => htermA α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one hJ0Aux]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hJ0Aux.le)
    _ = J⁻¹ := one_mul _
/-- 由线性关系推出该结论。 -/
theorem hclosureHcard_2 (hR : HeightTransferSubmCond) : SubmContainsSpecialLinear_4 := by
  obtain ⟨hclosureCore, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := hclosureCore S Z z π hC
  have hs := expLeCard2 (n := n) J t S.memOfValuationLeOne z hB.powBd9 hB.logBd7 hB.hLe_6.2.1 hN.memOfValuationLeOne hz hcard
  unfold GradedFam PrimesPmin.EvalGtNcard at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP logHt8 => ?_⟩
  obtain ⟨E, hE1, hE2Core⟩ := hq P hP logHt8
  exact ⟨E, hE1, hE2Core.trans (by linarith)⟩
/-- 由hR推出ArithInlCondCond_4。 -/
theorem hclosureHcard : ArithInlCondCond_4 := fun _ _ hR => hclosureHcard_2 hR
/-- 用反证法证明幂的上界。 -/
theorem tol (J : ℝ) (hJA : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have hJ0Aux : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg hJ0Aux.le _
  have hpowA : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]
  have h6Aux : s ^ 6 = J⁻¹ := by
    rw [hpowA, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [hpowA, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [hpowA, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hJA
  have hExpBd9 : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [h6Aux] at this
    norm_num at this
    linarith
  have zModCastHom_3 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← h6Aux, ← pow_mul, ← pow_add]
  have memComplSingletonIff_2 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans hExpBd9
  rw [← h2, ← h3, zModCastHom_3]
  have hs2Core : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left memComplSingletonIff_2 hs2Core, mul_le_mul_of_nonneg_left hExpBd9 hs2Core]
  · nlinarith [mul_le_mul_of_nonneg_left hExpBd9 hs0]
/-- 整理多项式得htKCore恒等式。 -/
theorem cardEq_129 {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    htKCore S z a = (1 + S.hL) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + S.reprAux * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) := by
  unfold htKCore
  congr 1
  simp only [Ultralimits.eNNRealLeMetric, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
/-- 整理多项式得和式恒等式。 -/
theorem eNNRealEq_2 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, eNNRealLeMetric n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n,
        (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- 清分母后证明该结论。 -/
theorem hcardCastNonneg (hW : MaxCondCardCondCond) (hR : HeightTransferSubmCond) : SubmContainsSpecialLinear_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hNS⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, hBoundedDegreeMemUniv, -, symplecticGroupAux_18, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, htrAux, hCardEqBy⟩ := hNS S b C J t hN hB
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTol := hB.hLe_6.2.1
  have hLog12 : 20 ≤ t := by linarith
  have ht1Aux : 1 ≤ t := by linarith
  have ht0Aux : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.hBBd2
  have hJpow : t ^ (10 * (b + 30)) ≤ J := hB.hPowLeJ_3
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hJpow
  have hJBound_4 : 400 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2)
        (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have hTranscendentalDistinct_2 : (0 : ℝ) ≤ t ^ b := by positivity
  have hL1Aux : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one hTranscendentalDistinct_2).le
  have hL0Aux : (0 : ℝ) ≤ S.lam := S.lam.2
  have hPowEqOneLePow_36 : 1 ≤ t ^ b := one_le_pow₀ ht1Aux
  obtain ⟨hTol_4, hTol_3⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg hJ0Aux.le _
  have listHeightLog : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hJ0Aux.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ listHeightLog
  have hz' : ∀ α, z α ∈ S.sizes ∧ SizedCore (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have hq0Aux : 0 ≤ S.realAux_14 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.realAux_14.1; have := le_max_right π 0; linarith
  have hq1Aux : S.realAux_14 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.realAux_14.2; linarith
  have coeffAux_59 : S.realAux_14 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.naturalAux_4
  have hr : ∀ x, ⌈(a x : ℝ) * S.naturalAux_4⌉₊ + 1 ≤ ⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg ht0Aux 3) (Nat.cast_nonneg S.naturalAux_4))
    have h2 : t ^ 3 * (S.naturalAux_4 : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.naturalAux_4 : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤
      t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
        t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ ht1Aux (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ J := hJpow
  have htbAux : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have isLtAux_6 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1) ≤ S.ratFuncSubmodule := by
    rw [hN.ratFuncSubmodule]; exact Nat.le_floor (hKr.trans htbAux)
  have hByEq_26 : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
    have h1 : (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.ratFuncSubmodule]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
    calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (S.ratFuncSubmodule : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, onePtD, hCardEq_16, hD, hunitAux_4⟩ := hBoundedDegreeMemUniv S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr isLtAux_6 coeffAux_59
  have hLogEqMulNonneg_2 : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hSqrtEqMulNonneg : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one hSqrtEqMulNonneg).2 hsq
  have hTol_2 : 0 ≤ 3 / √t := by positivity
  have hValueNonneg_22 := S.hValueNonneg_3
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.zilberHeights.2.1.trans hN.zilberHeights.2.2.2
  set L : ℝ := (S.lam : ℝ) with hLdef
  set M : ℝ := ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α with hMdefA
  have hsplit := cardEq_129 S z a
  rw [← hMdefA, hLogEqMulNonneg_2] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht1Aux hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ hTranscendentalDistinct_2 hL1Aux 2
  have hALeL : S.reprAux * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.reprAux * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.reprAux.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have hR0Aux : (0 : ℝ) ≤ (S.ratFuncSubmodule : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ hR0Aux
      have := mul_le_mul_of_nonneg_left hByEq_26 (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have finsuppSingle_53 : S.reprAux * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h9Aux : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ ht1Aux (by norm_num)
    have hClosedBallMembership : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have hJLeIsRing := mul_le_mul_of_nonneg_right this hJ0Aux.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have e3A : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have hPowEqBy_229 : htKCore S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [hMdefA, eNNRealEq_2]
    have htermA : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have hz0Aux : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 hz0Aux (by positivity)
      exact mul_le_mul hj hκ hValueNonneg_22 ht0Aux
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) :=
            Finset.sum_le_sum fun x _ => htermA x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have hPowEqBy_291 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ hL0Aux (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hJpow
  have hPowEqBy_170 : htKCore S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ ht1Aux)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have addBound_7 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hLog12 3
        norm_num at this; linarith
      have idealMembershipAddBound : 1 ≤ t ^ 4 := one_le_pow₀ ht1Aux
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
          (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have hLogHeightEq_3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left hPowEqBy_291 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have q1A := mul_le_mul_of_nonneg_left idealMembershipAddBound (sq_nonneg (t ^ b))
        have q2A := mul_le_mul_of_nonneg_right addBound_7 hA
        linarith
      have := mul_le_mul_of_nonneg_right (hLogHeightEq_3.trans this) hJ0Aux.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 hJ0Aux.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hJBound_4 (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, onePtD, hCardEq_16.mono (Nat.le_floor hKr), ⟨onePtD, hCardEq_16.mono isLtAux_6, ?_⟩, hD.trans hPowEqBy_229, ?_⟩
  · rw [hN.TrdegOverCondition]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine symplecticGroupAux_18 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hunitAux_4 ?_ le_rfl ?_
    ·
      have hf := hCardEqBy _ hq0Aux hq1Aux
      have hELeL := hN.eL
      have hTranscendentalEqRestrictScalars : S.algIndepEqZero ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by norm_num)
        linarith
      have hAnalyticAtEqFunProp : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hLog12
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ ht1Aux (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right hLog12 this
        linarith
      set genSubgroupEquiv : ℝ := ∑ x, (a x : ℝ) with hIsRatBound
      calc genSubgroupEquiv * (S.eL + S.binBd (S.realAux_14 + max π 0 + J ^ (-1 / 3 : ℝ))) +
            (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero)
          ≤ genSubgroupEquiv * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            (add_le_add) (mul_le_mul_of_nonneg_left (add_le_add hELeL hf) ha0) hAnalyticAtEqFunProp
        _ = 4 * genSubgroupEquiv * L / t ^ 3 + genSubgroupEquiv * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * genSubgroupEquiv * L / t ^ 3 + genSubgroupEquiv * L * (1 / t ^ 4) + L / t ^ 4 :=
            (add_le_add) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hL0Aux))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + genSubgroupEquiv) / t ^ 4) := by
            rw [← Finset.sum_div, ← hIsRatBound]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hPowEqBy_170 this
      linarith
/-- 由hW推出ArithInlCondCond_5。 -/
theorem arithInlCond_3 : ArithInlCondCond_5 := fun _ hW hR => hcardCastNonneg hW hR
end Arithmetic.E.InlH.WinWt.PowSqLe
end
end

/- P.M18023 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmPrimesCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 由定义得ResGeo.LocU。 -/
theorem evalAddMonoidHomZMod_2 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod q}
    (h : ResGeo.LocU (fun ω α => E α ω)) (β : σ) : ResGeo.LocU (E β) :=
  h.comp (ResGeo.cardEqSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c =>
      ⟨fun _ => c, rfl⟩)
section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 逐点验证q.1恒等式。 -/
theorem subsingletonElimGt_2 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hF : ResGeo.LocU (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl
/-- 改写后证明距离的上界。 -/
theorem distLeSum_8 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : ResGeo.LocU (fun ω α => E α ω)) (hEImpl : ResGeo.LocU (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(ResGeo.H fun ω => E β ω - E' β ω) := by
  rw [subsingletonElimGt_2 hz E a β hE, subsingletonElimGt_2 hz E' a β hEImpl]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (evalAddMonoidHomZMod_2 hE β) (evalAddMonoidHomZMod_2 hEImpl β)
/-- 用归纳法证明距离的上界。 -/
theorem distLeSum_7 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : ResGeo.LocU (fun ω α => E α ω)) (hEImpl : ResGeo.LocU (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) *
        √(ResGeo.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0)
      (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i →
          (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ hEImpl hc, show E ∘ i = E' ∘ i from funext fun x => x.elim,
          dist_self]
      simp
    | insert β s hβ ih =>
      have hspCore : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [hspCore, hz.add E _ _ hE, hz.add E' _ _ hEImpl, Finset.sum_insert hβ]
      exact (distBd _ _ _ _).trans (add_le_add (distLeSum_8 hz E E' a β hE hEImpl) ih)
  simpa using hsplit Finset.univ
end
/-- 由线性关系推出该结论。 -/
theorem hEHu : HeightTransferCond_28 := by
  intro hV isAffineOpen_4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPAux_6, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE hEImpl hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', hpr'⟩ := hEImpl
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have hConstantCoeffEqZero_3 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr'
  have diffExp : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.memOfValuationLeOne := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, ResGeo.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.memOfValuationLeOne) := by
    intro α
    have h1 := hPAux_6 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', hpr'⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left diffExp (add_nonneg hp0 hConstantCoeffEqZero_3)
    linarith
  refine (distLeSum_7 (S.lam3 P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.memOfValuationLeOne)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.binBd (p + p') := by
        rw [PrimesPmin.binBd, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring
end Arithmetic.E.InlH.WinWt.SubmPrimesCond_2
end
end

/- P.M72367 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.EqSelfIffTrueSqrtEqZero
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 分情形证明cardEqT恒等式。 -/
lemma unfoldIfPosEq (κ : ℝ) (x y : σ × Fin n) : cardEqT σ n κ x y = cardEqT σ n κ y x := by
  unfold cardEqT
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]
/-- 整理多项式得singleLe恒等式。 -/
lemma unfoldSumCommEq (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) : singleLe S a b = singleLe S b a := by
  unfold singleLe
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [unfoldIfPosEq]; ring
/-- 整理多项式得差恒等式。 -/
lemma subEqAdd (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) :
    singleLe S (fun x => a x - b x) (fun x => a x - b x) = singleLe S a a + singleLe S b b - 2 * singleLe S a b := by
  have h : singleLe S (fun x => a x - b x) (fun x => a x - b x) =
      singleLe S a a - singleLe S a b - singleLe S b a + singleLe S b b := by
    simp only [singleLe, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]; ring
/-- 整理多项式得RMA.cPair恒等式。 -/
lemma matEqPow {X : Type*} [MetricSpace X] [RMA X] (x : X) : RMA.cPair x x = RMA.radius x ^ 2 := by
  unfold RMA.cPair; rw [dist_self]; ring
/-- 逐点验证PrimesSubmCond。 -/
theorem gramAux_4 : PrimesSubmCond := by
  intro A d n S σ _ _ P E a b hP hU
  have hZImpl := S.lam3 P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      RMA.cPair (S.ζ P E u) (S.ζ P E v) = singleLe S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => hZImpl.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      RMA.radius (S.ζ P E u) ^ 2 = singleLe S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, matEqPow]
  have hs := subEqAdd S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = singleLe S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold RMA.cPair; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold valLtOne; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold valLtOne
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold RMA.radius; exact dist_nonneg)]
/-- 整理多项式得和式恒等式。 -/
lemma row (S : PrimesPmin d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]
/-- 由多项式不等式推出singleLe的上界。 -/
lemma multiplicativeIff (S : PrimesPmin d n) (c : σ × Fin n → ℝ) :
    singleLe S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  have step : singleLe S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold singleLe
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
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring
/-- 分情形证明ArithInlCondCond。 -/
theorem keyUnfold : ArithInlCondCond := by
  intro A d n S σ _ _ a b
  have key := multiplicativeIff S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valLtOne
  by_cases h0 : 0 ≤ singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR
/-- 由gramAux_4推出该结论。 -/
theorem gramKeyUnfold : HeightTransferCond_31 := fun _ _ => gramAux_4
/-- 由keyUnfold推出该结论。 -/
theorem keyUnfold_2 : HeightTransferCond_35 := fun _ _ => keyUnfold
end Arithmetic.E.InlH.WinWt.EqSelfIffTrueSqrtEqZero
end
end

/- P.M08720 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmFamCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
section EvalGtNcard
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
/-- 由线性关系推出S.EvalGtNcard等条件同时成立。 -/
theorem addGt_50 {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.EvalGtNcard m q) (h' : S.EvalGtNcard m' q') :
    S.EvalGtNcard (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
    exact_mod_cast Finset.card_union_le B B'
  linarith
/-- 用反证法证明所需的P存在。 -/
theorem existsPushNegCard {m : ℝ} {q : Nat.Primes → Prop} (h : S.EvalGtNcard m q) (hlt : m < S.W.card) :
    ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra hNeA
  push_neg at hNeA
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact hNeA P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith
end EvalGtNcard
/-- 改写后证明该结论。 -/
theorem hyDist : HeightTransferCond_45 := by
  intro _ _ hTB A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hTB S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : LocU (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.reduceFil P ((APF.RMA.box (y) (y')))) (S.ζ P E (a + b)) ≤ _
  rw [(S.lam3 P hP).add E a b hU]
  exact t
/-- 改写后证明SubmMCondSubm。 -/
theorem mAddGt : SubmMCondSubm := by
  intro _ _ extAux_22 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := existsPushNegCard S (addGt_50 S h hF) hlt
  have hd : dist (A.reduceFil P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : LocU (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := extAux_22 S P E a a hP hU
  have hm : (S.ζ P E a).mom1 = 0 := (S.lam3 P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← AGG.res3 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
      rw [show y.negShift = y.shift (-y.mom1) from rfl, AGG.res9, ← AGG.resE2 P y]
      rfl
    have hz : (S.ζ P E a).negShift = S.ζ P E a := by
      rw [show (S.ζ P E a).negShift = (S.ζ P E a).shift (-(S.ζ P E a).mom1) from rfl, hm, neg_zero]
      simp
    rw [← AGG.res3 P y.negShift, hc, ← hn, ← hz]
    exact (key _ _).trans ((L2F.distBd2 (L := (A.res P).M.Sub Unit)
        (A.res P).mass _ _).trans hd)
  · have t := L2F.subLeDist2 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P y)
        (S.ζ P E a)
    rw [AGG.resE2, hm, sub_zero] at t
    exact t.trans hd
/-- 由线性关系推出该结论。 -/
theorem mHy_3 : HeightTransferCond_33 := by
  intro _ _ hTr extAux_22 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    existsPushNegCard S (addGt_50 S (addGt_50 S (addGt_50 S h h') hF) (hTr S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.reduceFil P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.reduceFil P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : LocU (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, hgam⟩ := extAux_22 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := extAux_22 S P E b a hP hU
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (AGG.distBd3 (A := A) P).dist_le_mul y y'
  have hMatrixBoundEq_2 := AGG.matBd4 (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFil P y) (A.reduceFil P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← hgam]
    have i1A := matLeDist2 (A.reduceFil P y) (A.reduceFil P y') (S.ζ P E b)
    have i2A := matLeDist2 (S.ζ P E b) (A.reduceFil P y) (S.ζ P E a)
    rw [matE (S.ζ P E b) (A.reduceFil P y), matE (S.ζ P E b) (S.ζ P E a), hnb] at i2A
    rw [AGG.res3] at i1A
    have hg : 0 ≤ valLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.reduceFil P y') (S.ζ P E b) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valNN _)
    have prodEqMul : valLtOne S b 0 * dist (A.reduceFil P y) (S.ζ P E a) ≤ e * valLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have j1A := abs_le.1 i1A
    have j2A := abs_le.1 i2A
    rw [abs_le]
    constructor <;> linarith [j1A.1, j1A.2, j2A.1, j2A.2]
end Arithmetic.E.InlH.WinWt.SubmFamCond_2
end
end

/- P.M70352 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmSizesCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 逐点验证SubmSizesCond_2。 -/
theorem hCompAux (hV : SubmCondZSubm) (hZN : SubmPrimesCond_2) : SubmSizesCond_2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hHComp_3, -, -, -, oneInfty2, hZAux, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz hZImpl hp
  have hz0Aux : 0 ≤ z α := S.hZNonneg _ hz
  obtain ⟨g, hg⟩ := hHComp_3 (Z α) (z α) π hZImpl hz0Aux
  obtain ⟨fL, lL, matrixIdentityToLieHom, hL⟩ := S.sizesLift (z α) hz j
  obtain ⟨y, xEqZero, valueEqZero_14, ny, ly⟩ := TransIsLtOne.exAlgRange d (fL.valStrictBd g) ξ
  refine ⟨y, xEqZero, ly _ (TransIsLtOne.mapTopBot lL g), ?_, ?_⟩
  · rw [d.actAbsEq g fL] at valueEqZero_14
    exact valueEqZero_14.trans (mul_le_mul_of_nonneg_left matrixIdentityToLieHom ξ.coe_nonneg)
  intro P hP E hE
  have hZP := S.lam3 P hP
  obtain ⟨subalgebraAux_4, hE0, hSubalgebra_3⟩ := hL P hP
  have loc : Loc (ResGeo.sm60 (z α) 0) := ⟨_, ResGeo.dependsSm (z α) 0⟩
  have h1 := hZAux _ _ _ _ hE0 (fun _ => loc) g
  have hoff : saMvP (submAux_21 g fun _ : Unit => ResGeo.sm60 (z α) 0) (fun _ : Unit => Z α) π := by
    unfold saMvP submAux_21
    simpa using hg
  have h1Core := oneInfty2 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (IsBigAsymptotics.only α)
  have opTgt := hZN S (fun _ : Unit => Z α) P (fun u => moveVar g (subalgebraAux_4 u)) (E ∘ IsBigAsymptotics.only α)
      (S.realAux_14 + π) p
    (Pi.single ((), j) 1) hP h1Core h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at opTgt
  have valuationEqOne_5 : g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1) =
      S.ζ P (fun u => moveVar g (subalgebraAux_4 u)) (Pi.single ((), j) 1) :=
    hZP.zMod_5 subalgebraAux_4 _ g hE0.1
  have logDetEqMax : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ IsBigAsymptotics.only α) (Pi.single ((), j) 1) :=
    IsBigAsymptotics.single23 hZP hE.1 (α, j) 1
  have smA : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← hZP.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j)) =
      ξ • (A.res P).actFil g (A.reduceFil P (S.lift (z α) j)) := by
    rw [AGG.resE, AGG.res5]
  have t1 : dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) ≤ 2 :=
    ((AGG.distBd3 P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j)))
      (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [GsGeo.arLeftMat, ((A.res P).isoAux2 g).dist_eq]
    exact hSubalgebra_3
  have t2 : dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.binBd (S.realAux_14 + π + p) := by
    rw [logDetEqMax]
    calc _ ≤ dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j)))
          (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1))
              (S.ζ P (E ∘ IsBigAsymptotics.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.binBd (S.realAux_14 + π + p) := by
          exact add_le_add iso (by rw [valuationEqOne_5]; exact opTgt)
  calc dist (A.reduceFil P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) +
        dist (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.binBd (S.realAux_14 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, smA, RMA.distE]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.binBd (S.realAux_14 + π + p)) + 2 := by ring
/-- 由hV推出该结论。 -/
theorem hCompAux_2 : HeightTransferCond_42 := fun hV _ hZN _ => hCompAux hV hZN
end Arithmetic.E.InlH.WinWt.SubmSizesCond_2
end
end

/- P.M06163 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH
/-- 由hTransfer_4推出该结论。 -/
theorem transferHeightTransfer_2 (hV : SubmCondZSubm) (hW : MaxCondCardCondCond)
    (transferAux_37 : HeightTransferCond_32)
    (transferAux_27 : HeightTransferCond_38)
    (transferAux_21 : HeightTransferCond_29)
    (transferAux_8 : HeightTransferCond_36)
    (transferAux_24 : HeightTransferCond_28)
    (transferAux_6 : HeightTransferCond_31)
    (transferAux_15 : HeightTransferCond_35)
    (transferAux_5 : HeightTransferCond_51)
    (transferAux_20 : HeightTransferCond_42)
    (transferAux_9 : HeightTransferCond_30)
    (transferAux_38 : SubmCondCond_17)
    (transferAux_10 : SubmCondCond_20)
    (transferAux_7 : SubmCondCond_31)
    (transferAux_34 : HeightTransferCond_46)
    (transferAux_35 : HeightTransferCond_44)
    (transferAux_32 : HeightTransferCond_37)
    (transferAux_26 : HeightTransferCond_40)
    (transferAux_13 : HeightTransferCond_49)
    (transferAux_28 : HeightTransferCond_47)
    (transferAux_31 : HeightTransferCond_48)
    (transferAux_30 : SubmCondCond_26)
    (transferAux_12 : HeightTransferCond_41)
    (transferAux_25 : HeightTransferCond_39)
    (transferAux_19 : HeightTransferCond_43)
    (transferAux_29 : HeightTransferCond_45)
    (transferAux_17 : HeightTransferCond_34)
    (transferAux_14 : HeightTransferCond_33)
    (transferAux_23 : SubmMCondSubm)
    (transferAux_36 : SubmCondSubmCond)
    (transferAux_18 : SubmMCondCond_2)
    (transferAux_22 : SubmMCondCond)
    (transferAux_4 : ArithInlCondCond_7)
    (transferAux_11 : ArithInlCondCond_6) :
    HeightTransferSubmCond := by
  have hTransfer_4 : SubmFamCond_4 := transferAux_37 hV hW
  have hTransfer_3 : SubmFamCond_3 := transferAux_27 hV hW
  have hTransfer_6 : SubmMatrixCond_8 := transferAux_21 hV hW
  have transfer : HtTransferA := transferAux_8 hV hW
  have hTransfer_8 : SubmPrimesCond_2 := transferAux_24 hV hW
  have gramAux_4 : PrimesSubmCond := transferAux_6 hV hW
  have keyUnfold : ArithInlCondCond := transferAux_15 hV hW
  have zModZeta : ArithInlCondCond_3 := transferAux_5 hV hW
  have hCompAux : SubmSizesCond_2 := transferAux_20 hV hW hTransfer_8 zModZeta
  have hTransferEq_2 : SubmSizesCond := transferAux_9 hV hW transfer hTransfer_8 zModZeta hCompAux
  have submCond_8 : SubmCond_23 := transferAux_38 hV hW
  have liftRes : SubmCond_37 := transferAux_10 hV hW
  have hTransfer_10 : SubmLocCond_7 := transferAux_7 hV hW
  have hTransfer : SubmSubgroupEquivCond_6 := transferAux_34 hV hW hTransfer_10
  have subAddCancel : SubmCond_33 := transferAux_35 hV hW
  have distDistLeMul : SubmDistCond_2 := transferAux_32 hV hW
  have distTriangle : SubmDistCond_3 := transferAux_26 hV hW
  have hTransfer_9 : SubmPrimesCond_3 := transferAux_13 hV hW
  have hyHB_2 : SubmCond_34 := transferAux_28 hV hW transfer
  have mHy : SubmMCond_2 := transferAux_31 hV hW transfer
  have hLiftResEq : SubmCond_44 := transferAux_30 hV hW liftRes
  have hTransfer_2 : SubmRangeCond := transferAux_12 hV hW
  have hTransfer_7 : SubmExpCond_2 := transferAux_25 hV hW
  have hTransfer_5 : SubmExpCond_4 := transferAux_19 hV hW
  have hSubmCondEq_7 : SubmCond_45 := transferAux_29 hV hW hyHB_2
  have hSubmCondEq_2 : SubmCond_31 := transferAux_17 hV hW
  have hTransferEq : SubmMCond_3 := transferAux_14 hV hW transfer gramAux_4 mHy
  have hGramEq : SubmMCond_4 := transferAux_23 hV hW gramAux_4
  have hSubmCondEq_8 : SubmCond_43 := transferAux_36 hV hW
  have distLeMul_48 : SubmPrimesCond_4 := transferAux_18 hV hW
  have hSubmMCondEq : SubmMCond := transferAux_22 hV hW hTransferEq hGramEq
  have arithInlCond_2 : SubgroupEquivSupportMonomial := transferAux_4 hV hW
  have smulLeOfEq : SupportMonomialCond_4 := transferAux_11 hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
/-- 由transferAux_16推出ArithInlCondCond_2。 -/
theorem arithInlCond (hV : SubmCondZSubm) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmCond) (transferAux_16 : ArithInlCondCond_4)
    (transferAux_33 : ArithInlCondCond_5) :
    ArithInlCondCond_2 :=
  ⟨transferAux_16 hV hW hR, transferAux_33 hV hW hR⟩
end Arithmetic.E.InlH
end

/- P.M00386 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.UnitSpecIsUnitOfDvdUnit
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 改写后证明该结论。 -/
theorem castAbs : HeightTransferCond_39 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, hZMod_20, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, -, -, -, hLevelEq, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T hNeA hβ hT hlev
  have transcendentalZMod := hLevelEq S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' hEImpl
    obtain ⟨E, hE, rfl⟩ := hZMod_20 ((P : ℕ) ^ n) Z E' p α γ β χ hNeA hu hEImpl
    show dist (A.reduceFil P y) (S.ζ P _ a) ≤ e
    rw [(S.lam3 P hP).mvPDvdEval E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) hNeA hu hE.1 hlev]
    exact h1 E hE
  · intro h
    refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.reduceFil P y) (S.ζ P _ a) ≤ e := h1 _ (botAux_3 ((P : ℕ) ^ n) Z E p α γ β χ hE hNeA hu)
    rwa [(S.lam3 P hP).mvPDvdEval E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) hNeA hu hE.1 hlev] at h2
/-- 逐点验证该结论。 -/
theorem castAbs_2 : HeightTransferCond_43 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstAux, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, -, -, -, hLevelEq, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have transcendentalZMod := hLevelEq S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' hEImpl
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
      ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := hconstAux ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ hEImpl hsurj hcomp
  have hEqCore : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E'
        α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [hEqCore] at h2
  show dist (A.reduceFil P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE
end Arithmetic.E.InlH.WinWt.UnitSpecIsUnitOfDvdUnit
end
end

/- P.M11536 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmSizesCond
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA Arithmetic.E Arithmetic.E.InlH
/-- 由线性关系推出该结论。 -/
theorem hcardAux_2 : HeightTransferCond_30 := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hclosedAux, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r hZImpl hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (⌈(a x : ℝ) * S.naturalAux_4⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.reprAux) ∧
      ∀ P ∈ S.W, ∀ E, ZModCond ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFil P y) (S.ζ P E (Pi.single x (a x))) ≤
            a x * (S.eL + S.binBd (S.realAux_14 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (hZImpl x.1).1 (hZImpl x.1).2 hπ
  choose y xEqZero ly algebraMapEq_8 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.ratFuncSubmodule := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, core14, hY⟩ := exErrMonomial d y S.hA (r := r) S.one_le xEqZero
      (fun x => (ly x).lam2 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at core14
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ htKCore S z a := by
    rw [Finset.card_univ, htKCore]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => algebraMapEq_8 x
    linarith
  have hY0Aux := d.valNonneg4 hY.fin
  have hM := hclosedAux S err (htKCore S z a) S.η hY.valueNonneg_13 S.hValuePos_2 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, core14, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, hgood⟩ := hM
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hErrBd := hgood P hP logHt8
  have hz := S.lam3 P hP
  have pairEq : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) pairEq
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have htermA : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
      dist (A.reduceFil P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.binBd (S.realAux_14 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.ratFuncSubmodule : ℝ) * err P) ≤ S.algIndepEqZero :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hErrBd (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have existsBasisRepr : dist (A.reduceFil P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
          dist (A.reduceFil P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.ratFuncSubmodule : ℝ) * err P) := red
  rw [Finset.card_univ] at existsBasisRepr
  calc dist (A.reduceFil P Y) (S.ζ P E a) ≤ _ := existsBasisRepr
    _ ≤ _ := add_le_add htermA hcs
    _ = _ := by ring
end Arithmetic.E.InlH.WinWt.SubmSizesCond
end
end

/- P.M87892 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmCond_34
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 由线性关系推出SubmCond_34。 -/
theorem hyHB_2 (hT : HtTransferA) : SubmCond_34 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHt8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHt8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHt8
    have t := (hc P hP hdimLe).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') (w P E) (w' P E)
    have triA := dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (w P E) (w' P E)))
    linarith
/-- 用反证法证明SubmMCond_2。 -/
theorem mHy (hT : HtTransferA) : SubmMCond_2 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, logHt8⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra hNeA
    push_neg at hNeA
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => hNeA P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at logHt8
  obtain ⟨⟨⟨hP1, hP2⟩, hdimLe⟩, modularGroup⟩ := logHt8
  obtain ⟨E, hE⟩ := hf P hP hdimLe
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP modularGroup).2.2.1
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y y'
  have dDvdT : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have submMemSupRightMem := dist_triangle4 (w P E) (A.reduceFil P y) (A.reduceFil P y') (w' P E)
  have mulEqZero_8 := dist_triangle4 (A.reduceFil P y) (w P E) (w' P E) (A.reduceFil P y')
  rw [dist_comm (w P E) (A.reduceFil P y)] at submMemSupRightMem
  rw [dist_comm (w' P E) (A.reduceFil P y')] at mulEqZero_8
  rw [abs_le]
  constructor <;> linarith
/-- 由hT推出该结论。 -/
theorem arithInlCond_9 : HeightTransferCond_47 := fun _ _ hT => hyHB_2 hT
/-- 由hT推出该结论。 -/
theorem mHy_4 : HeightTransferCond_48 := fun _ _ hT => mHy hT
end Arithmetic.E.InlH.WinWt.SubmCond_34
end
end

/- P.M03142 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.FamA
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得幂的上界。 -/
theorem powLeExp2 (n : ℕ) {memOfValuationLeOne : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ memOfValuationLeOne) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * memOfValuationLeOne) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp memOfValuationLeOne := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp memOfValuationLeOne ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * memOfValuationLeOne) := by rw [← Real.exp_nat_mul]
/-- 借助单调性证明该结论。 -/
theorem unfoldFam_2 : HeightTransferCond_32 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hclosedAux_4, hEx, -, -, -, -, -, -, -, -, -, primesCond_5, -,
      -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold GradedFam
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := hclosedAux_4 Z z π hC _ hq
  obtain ⟨E, hE⟩ := hEx ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, primesCond_5 _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact powLeExp2 n P (S.hP P hP).2
/-- 由hV推出该结论。 -/
theorem unfoldFam_3 : HeightTransferCond_38 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, -, -, -, -, -, -, -, -,
      -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMulEqOne_2, hCoeffEqMulPos, -, -, -, -, transcendentalZMod, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold GradedFam at hF ⊢
  refine hMulEqOne_2 S _ _ _ _ (hCoeffEqMulPos S _ _ _ _ hF (transcendentalZMod S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, botAux_3 _ Z E p α γ β χ hE hαγ hu⟩
/-- 逐点验证该结论。 -/
theorem unfoldFam : HeightTransferCond_29 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstAux, -, -, -, -, -, -, -, -, -,
      -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMulEqOne_2, hCoeffEqMulPos, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold GradedFam at hF ⊢
  refine hMulEqOne_2 S _ _ _ _ (hCoeffEqMulPos S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, hconstAux _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE
      (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]
end Arithmetic.E.InlH.WinWt.FamA
end
end

/- P.M75531 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.InlH.WinWt.HtTransferA
open Arithmetic.E Arithmetic.E.InlH APF APF.Ultralimits RMA
/-- 由多项式不等式推出HtTransferA。 -/
theorem transfer : HtTransferA := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨xEqZero, ly, algebraMapEq_8⟩ := hy
  obtain ⟨closeA, hHy_3, hHy_2⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.scalarIm P y y' with hB
  have hsum := APF.Ultralimits.BddDeg.scalarLePow d S.hA S.one_le xEqZero closeA ly hHy_3 B
  have hD0 := d.valNonneg4 (xEqZero.box closeA)
  have hη := S.hValuePos_2
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.scalarIm P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := APF.Ultralimits.PrimesCard2.logBd26 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP logHt8 => ?_⟩
  · unfold PrimesPmin.lamBinEntropy_2
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.scalarIm P y y' ≤ S.η := not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := suppMonomialIff.2 ly
    have hMsE := suppMonomialIff.2 hHy_3
    obtain ⟨h1, h2⟩ := d.distLeIm one_pos xEqZero closeA my hMsE P
    have c0 := AGG.scalarNonneg P y y'
    have hR0Aux : (0 : ℝ) ≤ S.ratFuncSubmodule := Nat.cast_nonneg _
    have hSumEqDivLeIff : 0 ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
    have htrAux : S.algIndepEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt hSumEqDivLeIff
    have hTraceIntermediateField : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
    have key : 8 * (S.ratFuncSubmodule : ℝ) * A.scalarIm P y y' ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [RMA.cPair, AGG.res3] at h2'
    have d0 := dist_nonneg (x := A.reduceFil P y) (y := A.reduceFil P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')))
          = √(dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.ratFuncSubmodule : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.algIndepEqZero := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFil P y) (A.reduceFil P y') ^ 2 + S.algIndepEqZero ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 hTraceIntermediateField]
    · nlinarith
/-- 由transfer推出该结论。 -/
theorem transferAux_3 : HeightTransferCond_36 := fun _ _ => transfer
end Arithmetic.E.InlH.WinWt.HtTransferA
end

/- P.M36131 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.DistLeMulMass
open APF Arithmetic.E Arithmetic.E.InlH
/-- 由e'推出SubmCond_23。 -/
theorem submCond_8 : SubmCond_23 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (h P hP logHt8 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩
/-- 改写后证明SubmCond_37。 -/
theorem liftRes : SubmCond_37 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [APF.ResGeo.Lift.res6]
  exact (L2F.distBd2 (show APF.totalRank ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
      (h P hP logHt8 E hE)
/-- 由zModAddBound推出SubmCond_33。 -/
theorem subAddCancel (hV : SubmCondZSubm) : SubmCond_33 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, zModAddBound, _, _, _, _, _, unfoldLeTrans_2,
      _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => h P hP logHt8 E ?_⟩
  have := zModAddBound _ Z' Z E (p - π) π hE (unfoldLeTrans_2 Z Z' π hoff)
  rwa [sub_add_cancel] at this
/-- 由线性关系推出SubmDistCond_2。 -/
theorem distDistLeMul : SubmDistCond_2 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (AGG.distBd3 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (w P E), h P hP logHt8 E hE]
/-- 由线性关系推出SubmDistCond_3。 -/
theorem distTriangle : SubmDistCond_3 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  linarith [dist_triangle (A.reduceFil P y) (w P E) (w' P E), h P hP logHt8 E hE, hw P hP E hE.1]
/-- 由submCond_8推出SubmCondCond_17。 -/
theorem liftResDistTriangle_2 : SubmCondCond_17 := fun _ _ => submCond_8
/-- 由liftRes推出SubmCondCond_20。 -/
theorem liftResDistTriangle : SubmCondCond_20 := fun _ _ => liftRes
/-- 由hV推出该结论。 -/
theorem distTriangle_2 : HeightTransferCond_44 := fun hV _ => subAddCancel hV
/-- 由distDistLeMul推出该结论。 -/
theorem distTriangle_4 : HeightTransferCond_37 := fun _ _ => distDistLeMul
/-- 由distTriangle推出该结论。 -/
theorem distTriangle_3 : HeightTransferCond_40 := fun _ _ => distTriangle
end Arithmetic.E.InlH.WinWt.DistLeMulMass
end

/- P.M79714 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.HCompMean
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 化简后证明SubmCondCond_26。 -/
theorem lamMean : SubmCondCond_26 := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  have hm : (S.ζ P E a).mom1 = 0 := (S.lam3 P hP).mean E a hE.1
  have hc : (S.ζ P E a).negShift = S.ζ P E a := by
    simp only [L2F.negShift, hm, neg_zero, L2F.natAbsEqX]
  dsimp only at h1 ⊢
  rwa [hc] at h1
/-- 由hV推出该结论。 -/
theorem hCompHE : HeightTransferCond_41 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -,
      -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hEImpl := hComp _ Z E p hE i
  have h1 := hq P hP logHt8 (E ∘ i) hEImpl
  dsimp only at h1 ⊢
  rwa [(S.lam3 P hP).sub E i a hE.1 ha]
/-- 改写后证明该结论。 -/
theorem dsimpResEq : HeightTransferCond_34 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  dsimp only at h1 ⊢
  rw [AGG.resE, (S.lam3 P hP).smul E ξ a hE.1, RMA.distE]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg
/-- 由线性关系推出SubmCondSubmCond。 -/
theorem dsimpDist : SubmCondSubmCond := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  have h2 := S.opTgt P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.reduceFil P y) (S.ζ' P E a)
      ≤ dist (A.reduceFil P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.eXA * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith
end Arithmetic.E.InlH.WinWt.HCompMean
end
end

/- P.M32689 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmMCond
open APF Arithmetic.E Arithmetic.E.InlH RMA
/-- 由线性关系推出SubmMCondCond。 -/
theorem mHy_2 : SubmMCondCond := by
  intro _ _ valRingAux_116 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' hMulEq_27 mHy_5 hF hcard
  have h2 := (valRingAux_116 S Z a b y y' e e' p m m' m'' hy hy' hMulEq_27 mHy_5 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have hPderivEq : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have hByEq_2 : 0 ≤ S.lamBinEntropy_2 := by
    have hD : 0 ≤ S.TrdegOverCondition := (d.valNonneg4 hMulEq_27.1).trans hMulEq_27.2.2
    unfold PrimesPmin.lamBinEntropy_2
    exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.hValuePos_2.le
  have hymCore := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have hMEq_2 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have hprodA : |y.mom1 * y'.mom1| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul hymCore hMEq_2 (abs_nonneg _) ((abs_nonneg _).trans hymCore)
  rw [L2F.matE23 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp hprodA
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
end Arithmetic.E.InlH.WinWt.SubmMCond
end

/- P.M53353 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmSubgroupEquivCond_6
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.InlH
/-- 逐点验证SubmCondCond_31。 -/
theorem submEEq : SubmCondCond_31 := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hZAux, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP logHt8 g E hE => ?_⟩
  have hZImpl : submAux_21 g⁻¹ (submAux_21 g Z) = Z := funext fun α => ResGeo.ILeSqLe.eIdL g (Z α)
  have hEImpl : ZModCond ((P : ℕ) ^ n) Z (fun α => moveVar g⁻¹ (E α)) p := by
    have := hZAux _ (submAux_21 g Z) E p hE (fun α => (hL α).locA g) g⁻¹
    rwa [hZImpl] at this
  have hEE : (fun α => moveVar g (moveVar g⁻¹ (E α))) = E := funext fun α => by
    simpa using ResGeo.ILeSqLe.eIdL g⁻¹ (E α)
  have key := hw P hP (fun α => moveVar g⁻¹ (E α)) g hEImpl.1
  rw [hEE] at key
  have hred : A.reduceFil P (g • y) = g • A.reduceFil P y := AGG.res5 P g y
  rw [← key, hred, dist_smul]
  exact hT P hP logHt8 _ hEImpl
/-- 由hA推出该结论。 -/
theorem arithInlCond_6 : HeightTransferCond_46 := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP logHt8 E hE => h' P hP logHt8 g E hE⟩
end Arithmetic.E.InlH.WinWt.SubmSubgroupEquivCond_6
end

/- P.M47076 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal
namespace Arithmetic.E.InlH.WinWt.SmH
open APF Arithmetic.E Arithmetic.E.InlH
/-- 由hF推出该结论。 -/
theorem arithInlCond_2 : SubgroupEquivSupportMonomial := by
  intro A d y R g hF hI
  exact ⟨hF.valStrictBd g, APF.Ultralimits.TransIsLtOne.mapTopBot hI g, d.actAbsEq g hF⟩
/-- 改写后证明该结论。 -/
theorem smulLeOfEq : SupportMonomialCond_4 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.natAbsEqMul2 (k : ℝ≥0) 0 y
  rw [APF.L2F.natAbsEqX] at h
  rw [h, NNReal.coe_natCast]
/-- 由arithInlCond_2推出ArithInlCondCond_7。 -/
theorem arithInlCond_8 : ArithInlCondCond_7 := fun _ _ => arithInlCond_2
/-- 由smulLeOfEq推出ArithInlCondCond_6。 -/
theorem arithInlCond_7 : ArithInlCondCond_6 := fun _ _ => smulLeOfEq
end Arithmetic.E.InlH.WinWt.SmH
end

/- P.M87947 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmPrimesCond_3
open Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得该结论。 -/
theorem hBCard_2 : HeightTransferCond_49 := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHt8
    obtain ⟨hs, hc⟩ := hM P hP logHt8.2
    exact hT P hP logHt8.1 _ (hH _ Z E p Y (Φ P) hE hs hc)
end Arithmetic.E.InlH.WinWt.SubmPrimesCond_3
end

/- P.M81756 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmPrimesCond_4
open Arithmetic.E Arithmetic.E.InlH
/-- 改写后证明SubmPrimesCond_4。 -/
theorem distLeMul_48 : SubmPrimesCond_4 := by
  intro A d n S σ _ _ Z w y e p m f mvPolynomialPowerSeries hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP logHt8 E hE)
/-- 由distLeMul_48推出SubmMCondCond_2。 -/
theorem arithInlCond_4 : SubmMCondCond_2 := fun _ _ => distLeMul_48
end Arithmetic.E.InlH.WinWt.SubmPrimesCond_4
end

/- P.M60342 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.ArithInlCondCond_3
open Arithmetic.E Arithmetic.E.InlH
/-- 由hP推出ArithInlCondCond_3。 -/
theorem zModZeta : ArithInlCondCond_3 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.lam3 P hP).zMod_5 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.zMod_5 E a g hU
/-- 由zModZeta推出该结论。 -/
theorem arithInlCond_5 : HeightTransferCond_51 := fun _ _ => zModZeta
end Arithmetic.E.InlH.WinWt.ArithInlCondCond_3
end

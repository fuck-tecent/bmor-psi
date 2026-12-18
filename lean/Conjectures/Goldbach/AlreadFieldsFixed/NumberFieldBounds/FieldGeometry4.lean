import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeContinuity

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

/-! 选取整数环的基，将有理数上的高斯几何和素数处的作用转移到数域。 -/

/- P.M22142 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]

def matrixFinrank_5 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) :
    Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)

def matrixFinrank_6 (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K :=
  Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)

variable (P : ℕ) [Fact P.Prime] [CharP K P]

include P in
private theorem ringHomNeBot (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)

private theorem ringHomKer_11 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ

private theorem ringHomKer_18 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ

omit [NumberField 𝔽] [Fact P.Prime] in
private theorem charPRingHom (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]

theorem cardEqPow_4 (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) =
    P ^ f := by
  have := ringHomKer_11 (ringHomNeBot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := ringHomKer_18 (ringHomNeBot P τ)
  have := charPRingHom P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

/-- 选取 c 使 τ c ^ P ^ i ≠ τ c ^ P ^ j。 -/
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
  have hdeg : 1 < P ^ (j - i) := one_lt_pow₀ hP (Nat.sub_ne_zero_of_lt hlt)
  have hNeA := Polynomial.X_pow_sub_X_ne_zero (R := 𝓞 𝔽 ⧸ RingHom.ker τ) hdeg
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots hNeA).2 (by simp [hR x]))
  rw [Polynomial.natDegree_X_pow_sub_X hdeg,
      Finset.card_univ,
    ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))

end Arithmetic.AllDegreesForm.PairSubCond

end

namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

/-- 逐步推得 ¬ P ∣ Ideal.absNorm J。 -/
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
  have hAlgNumbersDivisibility : (P : 𝓞 𝔽) * y ∈ J := by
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
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w hAlgNumbersDivisibility)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx

omit [Fact P.Prime] in
private theorem idealEqFinrank_6 :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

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

/-- 选取 x 使 x ≠ 0。 -/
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
  have hltA : Ideal.absNorm L ≠ 0 := fun h => hL0Aux (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    idealDivisibility_2 P hL0Aux (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, Nat.multiplicity_mul hnI hltA, multiplicity_eq_zero_of_not_dvd hnd, add_zero]

/-- 构造满足素进赋值条件的 a、b。 -/
theorem aNePadicValInt (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (_hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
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
  · rw [hvAux, hav, hnorm, Nat.multiplicity_prime_pow]
  · have real56 : Ideal.absNorm J ≠ 0 := fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
    have coeff52 := congrArg (multiplicity P) (idealEqFinrank_6 (𝔽 := 𝔽) P)
    rw [hJA, map_mul, hnorm, Nat.multiplicity_mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) real56,
      Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow] at coeff52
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

/-- 用反证法证明与维数有关的存在性结论。 -/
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

def mat108 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def DerMid (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem addBd21 {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arAct5]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem matLeS {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem oneKroneckerOneSubmodSystem [DecidableEq n] (X : M.Sub (ι × n)) : DerMid X 1 := by
  rw [DerMid, one_kronecker_one, SMS.Sub.matEqS]

theorem DerMid.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerMid X T) (h' : DerMid X T') :
    DerMid X (T + T') := by
  rw [DerMid, kronecker_add]
  exact (addBd21 _ _ X).trans (sup_le h h')

theorem DerMid.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : DerMid X T) (s : K) :
    DerMid X (s • T) := by
  rw [DerMid, kronecker_smul]
  exact (matLeS s _ X).trans h

theorem matrixEq_697 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem DerMid.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerMid X T) (h' : DerMid X T') :
    DerMid X (T * T') := by
  rw [DerMid, matrixEq_697, ← SMS.Sub.hIdL]
  exact (SMS.Sub.monoE _ h').trans h

section EndSubmodCond
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem matrixEqDiagonal_2 [DecidableEq n] : V * (1 : Matrix n n K) =
    diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem mulEqDiagonal_11 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem addEqDiagonal {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem mulEqDiagonal_12 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end EndSubmodCond

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

/-- 选取 D 使 DerMid X D。 -/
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
    | empty => exact ⟨1, oneKroneckerOneSubmodSystem X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hVD⟩ := ih
      have h1 := addEqDiagonal V (hχ (c i j)) (mulEqDiagonal_12 V (-χ j (c i j)) (matrixEqDiagonal_2 V))
      have h2 := mulEqDiagonal_11 V (mulEqDiagonal_12 V (χ i (c i j) - χ j (c i j))⁻¹ h1) hVD
      refine ⟨_, (((hX _).add ((oneKroneckerOneSubmodSystem X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, hVD⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, hVD.trans ?_⟩
  congr 2
  funext k
  -- 按条件 hk 是否成立分支。
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have hNeA := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hNeA
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem arithmeticActionEq_96 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arAct M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arAct M.W (mat108 ι (V i)) x k := by
  simp only [arEqSum, kroneckerMap_apply, mat108, of_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem matrixEq_723 (s : K) (v : n → K) : mat108 ι (fun l => s * v l) = s • mat108 ι v := by
  ext k p
  simp only [mat108, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- 逐点验证矩阵的等式。 -/
theorem matrixEqSubmodSystem_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = SMS.Sub.pi fun i => X.map (mat108 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine SMS.Sub.smsIff.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (arithmeticActionEq_96 V x k i).symm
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
      rw [← arActE, ← matrixEq_697, hVD i, arithmeticActionEq_96, row, matrixEq_723, actE,
          Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem matrixEq_309 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, FMS.rank (X.map (mat108 ι (V i))) := by
  rw [matrixEqSubmodSystem_3 ρ V χ c X hX hχ hc, FMS.smsEqSum]

theorem matrixBound_74 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0)
    (modA : DerMid X A) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤
        FMS.rank X := by
  have h := FMS.rankMapKer ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ SMS.Sub.comap ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf modA (SMS.Sub.comapSmIff.1 ?_)
    rw [SMS.Sub.hIdL, ← matrixEq_697, hA, kronecker_zero, SMS.Sub.matEqBot]
  linarith [FMS.strictrank.monotone hle]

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
section
section

open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open APF NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
  [DecidableEq ι]

private theorem matrixEq_207 (b : Basis n R S) (c : S) :
    funcGtCardEq b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [funcGtCardEq, h, Matrix.one_apply]

private theorem matrixEq_651 [Fintype ι] (b : Basis n R S) (c c' : S) :
    funcGtCardEq b (c • (1 : Matrix ι ι S)) * funcGtCardEq b (c' • (1 : Matrix ι ι S)) =
      funcGtCardEq b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [matrixEq_207, matrixEq_207, matrixEq_207, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem algebraMapEqMatrix [Fintype ι] (b : Basis n R S) (r : R) :
    funcGtCardEq b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [matrixEq_207, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 =
      i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem reprEq_3 (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem matrixEq_607 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽)
    (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : matZ ℚ (funcGtCardEq ω t) = funcGtCardEq b (mvPolyFractionRing t) := by
  ext k i
  simp only [matZ, funcGtCardEq, mvPolyFractionRing, Matrix.map_apply, Matrix.of_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, reprEq_3 ω b hb]

end Cast

private theorem matrixEq_269 {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [mvPolyFractionRing, h]

private theorem matrixEq_165 {ι : Type} [DecidableEq ι] (q : ℤ) :
    matZ ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte,
        smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : AGG} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem grpOverEq_26 {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.realize ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.realize_inf_comap ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [matrixEq_165, SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4,
      top_inf_eq,
    APF.AGG.subE2] at h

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

/-- 求出 A.localReal ℓ s S + A.localReal ℓ t S 的等价表达式。 -/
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

/-- 逐步推得 |F x - F y| ≤ c * RLat.rkDist x y。 -/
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

/-- 改写后证明条件 ArithAllDegreesFormCond_43。 -/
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
  set s := funcGtCardEq ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with hs_defImpl
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [hs_defImpl, adicAbvAddLeMax_2, matrixEq_651, mul_comm, ← ha', hqc, algebraMapEqMatrix]
  have htsAux : t * s = q • 1 := by
    rw [hs_defImpl, adicAbvAddLeMax_2, matrixEq_651, ← ha', hqc, algebraMapEqMatrix]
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

namespace SmulEqSmulLeTheory

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem matrixEq_643 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : 𝓞 𝔽) :
    matZ K (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ matrixFinrank_5 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq, matZ, matrixFinrank_5, Matrix.one_apply]
  · simp [funcGtCardEq, matZ, matrixFinrank_5, Matrix.one_apply, h]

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

theorem reprEq_18 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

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

end SmulEqSmulLeTheory

open SmulEqSmulLeTheory in
/-- 用归纳法证明条件 ArithAllDegreesFormCond_42。 -/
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

/- P.M31520 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module

private def mat255 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type)
    [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem algebraMapEqMatrixLocal31520 {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n]
    [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    funcGtCardEq b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  BasisProd.mat234 b t

private theorem submodSystemEq_50 {M : FMS.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SMS.Sub.pi fun _ : J => B).comap (Matrix.blockDiagonal fun _ : J => t) = SMS.Sub.pi fun _ : J =>
        B.comap t :=
  SMS.Sub.ext fun x => by simp only [SMS.Sub.sysActIff, SMS.Sub.smsIff, BasisProd.arAct46]

namespace NumFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω)

private theorem cardPos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔
    S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FMS.rank (S ⊓ T) = FMS.rank S := by
    have h3 := congrArg FMS.rank h1
    rw [E.st.logAbs, E.st.logAbs] at h3
    exact mul_left_cancel₀ cardPos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FMS.strictrank hlt).ne h2)

private theorem injectiveAux_7 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.iffOrderHomClassMono.1 h.le) (E.iffOrderHomClassMono.1 h.ge)

private theorem botEq_17 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.injectiveAux_7 (by rw [map_bot (E.st.e ι), E.zEqW]; exact SMS.Sub.subEqBot10)

private theorem algebraMapEq_42 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) =
    E.ext ι U ⊓ E.ext ι V :=
  E.injectiveAux_7 (by rw [map_inf (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SMS.Sub.subE8 (fun _ => U) fun _ => V)

private theorem injectiveMapSupEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) =
    E.ext ι U ⊔ E.ext ι V :=
  E.injectiveAux_7 (by rw [map_sup (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SMS.Sub.sub10 (fun _ => U) fun _ => V)

private theorem evalEqEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveAux_7 (by rw [E.st.map, E.zEqW, E.zEqW, algebraMapEqMatrixLocal31520, BasisProd.subE30])

private theorem comapSubmodEq_51 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap t) = (E.ext κ U).comap (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveAux_7 (by rw [E.st.comap, E.zEqW, E.zEqW, algebraMapEqMatrixLocal31520, submodSystemEq_50])

private theorem keySumConstEq {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FMS.rank (E.ext ι U) =
    FMS.rank U := by
  have h := E.st.logAbs (E.ext ι U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ cardPos.ne' h).symm

private theorem reprEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) :
    RLat.rkDist (E.ext ι U) (E.ext ι V) = RLat.rkDist U V := by
  rw [RLat.rkDist, RLat.rkDist, ← E.injectiveMapSupEq, ← E.algebraMapEq_42, FMS.subCardEq, FMS.subCardEq,
      FMS.subCardEq,
    FMS.subCardEq, E.keySumConstEq, E.keySumConstEq]

private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact S.1.smul_mem c hx

private theorem reprEq_26 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

/-- 求出 (E.ext _ (E.st.e ι S)).map (mat255 E.b ι) 的等价表达式。 -/
private theorem matrixEqS_3 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (mat255 E.b ι) = S := by
  refine E.injectiveAux_7 ?_
  rw [E.st.map, E.zEqW]
  -- 分两个方向证明不等式，再由反对称性得到相等。
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hvAux, rfl⟩
    have key : APF.arAct A.M.W (funcGtCardEq E.b (mat255 E.b ι)) v =
        ∑ m, APF.arAct A.M.W (funcGtCardEq E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [arEqSum, Finset.sum_apply, funcGtCardEq, mat255, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel,
            Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (funcGtCardEq E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrixLeS_2 _ S)
    exact hle ⟨_, SMS.Sub.smsIff.1 hvAux m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, SMS.Sub.smsIff.2 fun m =>
        (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [arEqSum, funcGtCardEq, mat255, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), reprEq_26, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem submodSystemFinrank {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : SMS.GeneratedBy E.B.stepSubsps ι S) :
    SMS.GeneratedBy A.stepSubsps (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.zEqW]
    exact SMS.GeneratedBy.prodSubms fun _ => SMS.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact SMS.GeneratedBy.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem submodSystem_3 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : SMS.GeneratedBy A.stepSubsps ι U) :
    SMS.GeneratedBy E.B.stepSubsps ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact SMS.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.botEq_17]; exact SMS.GeneratedBy.bot _
  | inf _ _ a b => rw [E.algebraMapEq_42]; exact a.inf b
  | sup _ _ a b => rw [E.injectiveMapSupEq]; exact a.sup b
  | map t _ a => rw [E.evalEqEq_2]; exact a.map _
  | comap t _ a => rw [E.comapSubmodEq_51]; exact a.comap _

private theorem smsStrictBd {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', SMS.GeneratedBy E.B.stepSubsps ι S' ∧ RLat.rkDist S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (mat255 E.b ι), (E.submodSystem_3 hY).map _, ?_⟩
  calc RLat.rkDist S ((E.ext _ Y).map (mat255 E.b ι))
      = RLat.rkDist ((E.ext _ (E.st.e ι S)).map (mat255 E.b ι))
          ((E.ext _ Y).map (mat255 E.b ι)) := by
        rw [E.matrixEqS_3]
    _ ≤ RLat.rkDist (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FMS.subBd7 _ _ _
    _ = RLat.rkDist (E.st.e ι S) Y := E.reprEq _ _
    _ < ε := hd

end NumFieldBasisFinrankActData

theorem submodSystem_10 : SubCondCond := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.submodSystemFinrank h, fun _ _ _ h => E.submodSystem_3 h, fun _ _ S ε hε =>
      E.smsStrictBd S ε hε⟩

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding modularCard
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma minkowskiBoundEqENNReal (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def minkowskiBoundToReal (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma oneBound_144 : 1 ≤ minkowskiBoundToReal 𝔽 := by
  unfold minkowskiBoundToReal
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma normBoundAux_11 {x : 𝓞 𝔽} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

/-- 选取 y 使 y ≠ 0。 -/
private lemma yNeHouse {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (minkowskiBoundToReal 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 :
          ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with hXEq_2
  have hN : 1 ≤ N := normBoundAux_11 hx
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with htdef
  have ht0Aux : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne',
        Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽))
        (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, hXEq_2]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [minkowskiBoundEqENNReal, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow ht0Aux, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 =
          ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ ht0Aux] at this
    exact this.le

private lemma powEqMul_28 (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, powEqMul_28 χ hmul ha k]
      push_cast
      ring

private lemma logEq_20 {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : intHt q = Real.log |(q : ℝ)| := by
  rw [intHt, max_eq_right hq]

/-- 用反证法证明 χ a ≤ c * logNorm a。 -/
private lemma normFinrankBound (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (hbdAux : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * varLocalHeight a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * logNorm a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := normBoundAux_11 ha
  set M := minkowskiBoundToReal 𝔽
  have hM : 1 ≤ M := oneBound_144
  have diffExp : logNorm a = Real.log N / d := by
    rw [logNorm, logEq_20 hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := yNeHouse (pow_ne_zero k ha)
    have hz0Aux : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) hz0Aux, powEqMul_28 χ hmul ha k]
      linarith [(hbdAux z hz0Aux).1]
    have integerAux_15 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [integerAux_15] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have honeA : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : varLocalHeight y ≤ (Real.log M + k * Real.log N) / d := by
      rw [varLocalHeight]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le honeA hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (hbdAux y hy0).2
    have h4 : c * varLocalHeight y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) =
        c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [diffExp]
  -- 假设相反的条件 hlt，以下推出矛盾。
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

/-- 由双向不等式得到条件 NumFieldNormFinrankCond_2。 -/
theorem normNormNeZeroIff : NumFieldNormFinrankCond_2 := by
  intro 𝔽 _ _ χ c C hc hmul hbdAux hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have hn0Aux : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := normBoundAux_11 ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have hDPos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hb0Aux : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact hn0Aux hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hDPos).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ hn0Aux h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha hb0Aux, ← hb, hint n hn0Aux, logEq_20 hN]
  have hMinkowskiBound := normFinrankBound χ c C hc hmul hbdAux hb0Aux
  have hLeRflEq_11 := normFinrankBound χ c C hc hmul hbdAux ha
  have hlb : logNorm b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [logNorm, hnb, logEq_20 (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : logNorm a = Real.log |(n : ℝ)| / d := by
    rw [logNorm, ← hn, logEq_20 hN]
  rw [hlb] at hMinkowskiBound
  rw [hla] at hLeRflEq_11 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast hDPos
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hMinkowskiBound
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) =
      c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm hLeRflEq_11
  linarith

end Arithmetic.AllDegreesForm
end

/- P.M75867 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF Module

namespace ToRealInvInvNeTopTheory
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : FMS.{0} ℚ)

def LeftMulMatrixCarrier (_b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (LeftMulMatrixCarrier b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (LeftMulMatrixCarrier b M) := inferInstanceAs (Module ℚ (n → M.W))

def endAux_14 : 𝔽 →+* Module.End ℚ (LeftMulMatrixCarrier b M) where
  toFun a := arAct M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, arActEqMap]; rfl
  map_mul' a c := by rw [map_mul, arAct12]; rfl
  map_zero' := by rw [map_zero, arEqZero2]; rfl
  map_add' a c := by rw [map_add, arAct26]; rfl

instance : Module 𝔽 (LeftMulMatrixCarrier b M) := Module.compHom _ (endAux_14 b M)

instance : IsScalarTower ℚ 𝔽 (LeftMulMatrixCarrier b M) :=
  ⟨fun q a w => by
    change (arAct M.W (Algebra.leftMulMatrix b (q • a))) w =
        q • (arAct M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, arAct22]
    rfl⟩

variable {ι κ : Type}

def mat137 (y : ι → LeftMulMatrixCarrier b M) : ι × n → M.W := fun p => y p.1 p.2

def leftMulMatrixAux (x : ι × n → M.W) : ι → LeftMulMatrixCarrier b M := fun i k => x (i, k)

def toFunMapAdd_9 (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → LeftMulMatrixCarrier b M) where
  toFun := leftMulMatrixAux b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def submodAux_197 (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (toFunMapAdd_9 b M ι)

theorem submodIff_27 {A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} {x : ι × n → M.W} :
    x ∈ submodAux_197 b M A ↔ leftMulMatrixAux b M x ∈ A := Iff.rfl

theorem matrixEqArithAction_3 [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → LeftMulMatrixCarrier b M) :
    mat137 b M (arAct (LeftMulMatrixCarrier b M) t y) = arAct M.W (funcGtCardEq b t) (mat137 b M y) := by
  funext p
  calc mat137 b M (arAct (LeftMulMatrixCarrier b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : LeftMulMatrixCarrier b M) := rfl
    _ = ∑ i, ∑ l, funcGtCardEq b t p (i, l) • mat137 b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2)
          (fun i => (t p.1 i • y i : LeftMulMatrixCarrier b M))
        Finset.univ).trans rfl
    _ = arAct M.W (funcGtCardEq b t) (mat137 b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => funcGtCardEq b t p q • mat137 b M y q).symm.trans rfl

theorem submodIff_19 {A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} : submodAux_197 b M A ≤ submodAux_197 b M B ↔
    A ≤ B :=
  ⟨fun h y hy => @h (mat137 b M y) hy, fun h _ hx => h hx⟩

theorem botEq_14 : submodAux_197 b M (⊥ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊥ := by
  ext x
  rw [submodIff_27, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem topEq_16 : submodAux_197 b M (⊤ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem submodEq_33 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submodAux_197 b M (A ⊓ B) = submodAux_197 b M A ⊓ submodAux_197 b M B := by
  ext x
  exact Iff.rfl

theorem submodEq_39 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submodAux_197 b M (A ⊔ B) = submodAux_197 b M A ⊔ submodAux_197 b M B := by
  ext x
  rw [submodIff_27, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨mat137 b M y, hy, mat137 b M z, hz, congrArg (mat137 b M) e⟩
  · rintro ⟨u, hu, v, hvAux, rfl⟩
    exact ⟨leftMulMatrixAux b M u, hu, leftMulMatrixAux b M v, hvAux, rfl⟩

theorem submodEq_43 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submodAux_197 b M (A.map (arAct (LeftMulMatrixCarrier b M) t)) =
        (submodAux_197 b M A).map (arAct M.W (funcGtCardEq b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨mat137 b M y, hy, ?_⟩
    rw [← matrixEqArithAction_3, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨leftMulMatrixAux b M z, hz, congrArg (leftMulMatrixAux b M) (matrixEqArithAction_3 b M t (leftMulMatrixAux b M z))⟩

theorem submodEq_38 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (B : Submodule 𝔽 (κ → LeftMulMatrixCarrier b M)) :
    submodAux_197 b M (B.comap (arAct (LeftMulMatrixCarrier b M) t)) =
        (submodAux_197 b M B).comap (arAct M.W (funcGtCardEq b t)) := by
  ext x
  have e := congrArg (leftMulMatrixAux b M) (matrixEqArithAction_3 b M t (leftMulMatrixAux b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def submodAux_455 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → LeftMulMatrixCarrier b M) :=
  { carrier := {y | mat137 b M y ∈ S}
  , add_mem' hy hz := S.add_mem hy hz
    zero_mem' := S.zero_mem
    smul_mem' a y hy := by
      have h := hS a ⟨_, hy, rfl⟩
      rw [← matrixEqArithAction_3, actE, arEqEval] at h
      exact h }

theorem submodEqS_3 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
        submodAux_197 b M (submodAux_455 b M S hS) = S := by
  ext x
  exact Iff.rfl

/-- 改写后证明矩阵的归属条件。 -/
theorem rangeGt : SmBotInfBotMem 𝔽 (LeftMulMatrixCarrier b M) fun ι => {A | submodAux_197 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change submodAux_197 b M ⊥ ∈ M.D (ι × n)
    rw [botEq_14]
    exact M.bot_mem _
  inf_mem hA hB := by
    change submodAux_197 b M _ ∈ M.D _
    rw [submodEq_33]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change submodAux_197 b M _ ∈ M.D _
    rw [submodEq_39]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change submodAux_197 b M _ ∈ M.D _
    rw [submodEq_43]
    exact M.map_mem _ hA
  aMemComap t _ hB := by
    change submodAux_197 b M _ ∈ M.D _
    rw [submodEq_38]
    exact M.comap_mem _ hB

def submodSystem_9 : SMS.{0} 𝔽 := SMS.srMap (LeftMulMatrixCarrier b M) (fun ι => {A | submodAux_197 b M A ∈ M.D (ι × n)})
    (rangeGt b M)

def subAux_151 (A : (submodSystem_9 b M).Sub ι) : M.Sub (ι × n) := ⟨submodAux_197 b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem iffSubmodIff_2 {A B : (submodSystem_9 b M).Sub ι} : subAux_151 b M A ≤ subAux_151 b M B ↔
    A ≤ B :=
  submodIff_19 b M

theorem monotoneAux_47 : Monotone (subAux_151 b M (ι := ι)) :=
  fun _ _ h => (iffSubmodIff_2 b M).2 h

theorem subtypeSubmodEqEq_7 (A B : (submodSystem_9 b M).Sub ι) :
    subAux_151 b M (A ⊔ B) = subAux_151 b M A ⊔ subAux_151 b M B :=
        Subtype.ext (submodEq_39 b M A.1 B.1)

theorem subtypeSubmodEqEq_8 (A B : (submodSystem_9 b M).Sub ι) :
    subAux_151 b M (A ⊓ B) = subAux_151 b M A ⊓ subAux_151 b M B :=
        Subtype.ext (submodEq_33 b M A.1 B.1)

theorem submodSystemEqBot_4 : subAux_151 b M (⊥ : (submodSystem_9 b M).Sub ι) = ⊥ :=
  Subtype.ext (botEq_14 b M)

theorem submodSystemEqTop_2 : subAux_151 b M (⊤ : (submodSystem_9 b M).Sub ι) = ⊤ :=
  Subtype.ext (topEq_16 b M)

theorem subtypeSubmodEqEq_6 (t : Matrix κ ι 𝔽) (A : (submodSystem_9 b M).Sub ι) :
    subAux_151 b M (A.map t) = (subAux_151 b M A).map (funcGtCardEq b t) :=
        Subtype.ext (submodEq_43 b M t A.1)

theorem comapSubmodEq_73 (t : Matrix κ ι 𝔽) (B : (submodSystem_9 b M).Sub κ) :
    subAux_151 b M (B.comap t) = (subAux_151 b M B).comap (funcGtCardEq b t) :=
        Subtype.ext (submodEq_38 b M t B.1)

theorem submodBound_55 [DecidableEq ι] (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) (a : 𝔽) :
    (submodAux_197 b M A).map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ submodAux_197 b M A := by
  rw [← submodEq_43]
  refine (submodIff_19 b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [actE, arEqEval]
  exact A.smul_mem a hy

theorem matrixBound_203 [DecidableEq ι] (A : (submodSystem_9 b M).Sub ι) (a : 𝔽) :
    (subAux_151 b M A).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ subAux_151 b M A :=
  submodBound_55 b M A.1 a

theorem sEq_52 [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', subAux_151 b M S' = S :=
  ⟨⟨submodAux_455 b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (submodEqS_3 b M S.1 hS)) S.2⟩,
    Subtype.ext (submodEqS_3 b M S.1 hS)⟩

theorem bBound_15 {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.relBd2 _ (A k) B).trans ?_))
  rw [add_comm, ← M.toMSys.relE (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toMSys.relBd B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem bEq_21 {A : ℕ → (submodSystem_9 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (subAux_151 b M (A k)) B + M.rel B (subAux_151 b M (A k))) atTop
        (𝓝 0)) :
    ∃ B', subAux_151 b M B' = B := by
  classical
  exact sEq_52 b M B fun a =>
      bBound_15 M (fun k => matrixBound_203 b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem cardNeZero_10 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem cardDistinct_2 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem eNNRealMulISupNe {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) :
    (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (cardNeZero_10 n)])

def cardRel (A B : (submodSystem_9 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subAux_151 b M A) (subAux_151 b M B)

omit [Fintype ι] [Fintype κ] in
theorem towGt : SMSMap2 (submodSystem_9 b M) fun A B => cardRel b M A B where
  relEqZero h := by rw [cardRel, M.rel_eq_zero_of_le ((iffSubmodIff_2 b M).2 h), mul_zero]
  hRelE A B := by rw [cardRel, cardRel, subtypeSubmodEqEq_8, M.rel_inf]
  rel_add h h' := by
    rw [cardRel, cardRel, cardRel,
        M.rel_add ((iffSubmodIff_2 b M).2 h) ((iffSubmodIff_2 b M).2 h'),
      mul_add]
  rel_map t A B := by rw [cardRel, cardRel, subtypeSubmodEqEq_7, subtypeSubmodEqEq_6, comapSubmodEq_73,
                        M.rel_map]

def submodSystemCardRel : MSys.{0} 𝔽 := MSys.srMap (submodSystem_9 b M) (fun A B => cardRel b M A B)
    (towGt b M)

omit [Fintype ι] [Fintype κ] in
/-- 逐步推得 StrictMap2 (submodSystemCardRel b M)。 -/
theorem strictMulEqZero : StrictMap2 (submodSystemCardRel b M) where
  strict h := (iffSubmodIff_2 b M).1 (M.strict
      ((mul_eq_zero.1 h).resolve_left (cardNeZero_10 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => subAux_151 b M (A k))
            ((monotoneAux_47 b M).comp mono)
          (eNNRealMulISupNe n (f := fun k => M.rel (subAux_151 b M (A k)) (subAux_151 b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := bEq_21 b M (A := A) (B := B)
            (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => subAux_151 b M (A k))
          ((monotoneAux_47 b M).comp_antitone anti)
          (eNNRealMulISupNe n (f := fun k => M.rel (subAux_151 b M (A 0)) (subAux_151 b M (A k))) fin)
        obtain ⟨B', rfl⟩ := bEq_21 b M (A := A) (B := B)
            (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (cardDistinct_2 b) (FMS.relNe _ _)

def leftMulMatrixAux_2 : FMS.{0} 𝔽 := FMS.srMap (submodSystemCardRel b M) (strictMulEqZero b M)

omit [Fintype κ] in
theorem cardEq_110 (S : (leftMulMatrixAux_2 b M).Sub ι) :
    FMS.rank (subAux_151 b M S) = Fintype.card n * FMS.rank S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subAux_151 b M S) (subAux_151 b M ⊥)).toReal
  rw [submodSystemEqBot_4, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def toFunMapSup : BasisBddLatticeHomSubActData b M (leftMulMatrixAux_2 b M) where
  e _ _ :=
    { toFun := subAux_151 b M
      map_sup' := subtypeSubmodEqEq_7 b M
      map_inf' := subtypeSubmodEqEq_8 b M
      map_top' := submodSystemEqTop_2 b M
      map_bot' := submodSystemEqBot_4 b M }
  logAbs S := cardEq_110 b M S
  map t S := subtypeSubmodEqEq_6 b M t S
  comap t S := comapSubmodEq_73 b M t S
  gEqInl S hS := sEq_52 b M S hS

end ToRealInvInvNeTopTheory

open ToRealInvInvNeTopTheory in
theorem basisCond : BasisCond :=
  fun _ _ _ _ _ _ b M => ⟨leftMulMatrixAux_2 b M, ⟨toFunMapSup b M⟩⟩

end Arithmetic.AllDegreesForm
end
end

/- P.M39597 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module

namespace SymmCompSelfSelfCompSymmTheory

private theorem mul45 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matEqOne10 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matZ R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem sel2 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matZ R (selA ℤ f) =
    selA R f :=
  mulLin2 (Int.castRingHom R) f

private theorem matrixEq_642 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matZ R (Matrix.transpose (selA ℤ f)) = Matrix.transpose (selA R f) := by
  show (Matrix.transpose (selA ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (sel2 R f)

private theorem selEqOne (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    selA R e.symm * selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]

private theorem selEqOne_3 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    selA R e * selA R e.symm = 1 := by
  rw [selE, e.symm_comp_self, one6]

private theorem redEq_16 (A : AGG) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (htsAux : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (matZ ℚ t)) = (A.red P X).map (matZ _ t) := by
  refine le_antisymm ?_ (A.map_red_le_and_rel_le P t X).1
  have h := (A.map_red_le_and_rel_le P s (X.map (matZ ℚ t))).1
  rw [SMS.Sub.hIdL, ← mul45, hst, matEqOne10, SMS.Sub.matEqS] at h
  calc A.red P (X.map (matZ ℚ t))
      = ((A.red P (X.map (matZ ℚ t))).map (matZ _ s)).map (matZ _ t) := by
        rw [SMS.Sub.hIdL, ← mul45, htsAux, matEqOne10, SMS.Sub.matEqS]
    _ ≤ (A.red P X).map (matZ _ t) := SMS.Sub.monoE _ h

private theorem redEq_20 (A : AGG) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.comap (selA ℚ e)) = (A.red P Z).comap (selA _ e) := by
  classical
  rw [← SMS.Sub.comapSmE (selEqOne ℚ e) (selEqOne_3 ℚ e),
    ← SMS.Sub.comapSmE (selEqOne _ e) (selEqOne_3 _ e), ← sel2,
    redEq_16 A P (selEqOne_3 ℤ e) (selEqOne ℤ e), sel2]

private theorem selEq_3 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : funcGtCardEq b (selA S f) =
        selA R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [funcGtCardEq, selA]
    · simp [funcGtCardEq, selA, h', Ne.symm h']
  · simp [funcGtCardEq, selA, h]

private theorem arithmeticActionEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (AlgClosZMod π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : arAct W (matrixFinrank ω π ι) x i = ∑ j,
        π.rkBd (ω j) • x (i, j) := by
  classical
  rw [arEqSum, Fintype.sum_prod_type]
  simp [matrixFinrank, ite_smul]

private theorem reprEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : AlgClosZMod π.1) * π.rkBd (ω a) = π.rkBd y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem matrixFinrankEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (funcGtCardEq ω t) = t.map π.rkBd * matrixFinrank ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [matrixFinrank, funcGtCardEq, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← reprEqFinrankBound ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem matrixOfApplyEq {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardEq E.b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem arithmeticActionEq_130 {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    arAct W (Matrix.transpose (selA R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [arEqSum]
  by_cases h : j' = j
  · subst h; simp [selA, Matrix.transpose_apply]
  · simp [selA, Matrix.transpose_apply, h]

/-- 分情况证明A.red的等式。 -/
private theorem redEqSubmSys (A : AGG) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (SMS.Sub.pi fun _ : J => U) = SMS.Sub.pi fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine SMS.Sub.smsIff.2 fun j => ?_
    have hU : (SMS.Sub.pi fun _ : J => U).map (selA ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [arAct7]
      exact SMS.Sub.smsIff.1 hy j
    have hle : (A.red P (SMS.Sub.pi fun _ : J => U)).map (selA _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← sel2]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [sel2]
    have := hle ⟨x, hx, rfl⟩
    rwa [arAct7] at this
  · intro x hx
    have hx' : x = ∑ j, arAct (A.res P).M.W (Matrix.transpose (selA (AlgClosZMod P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, arithmeticActionEq_130]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (selA ℚ fun i : ι => (i, j))) ≤ SMS.Sub.pi fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine SMS.Sub.smsIff.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [arithmeticActionEq_130] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [arithmeticActionEq_130, h]
    have hle : (A.red P U).map (Matrix.transpose (selA _ fun i : ι => (i, j))) ≤
        A.red P (SMS.Sub.pi fun _ : J => U) := by
      rw [← matrixEq_642]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [matrixEq_642]
    exact hle ⟨_, SMS.Sub.smsIff.1 hx j, rfl⟩

/-- 逐点验证维数的等式。 -/
private theorem submodSystemEqV {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : SMS.{0} (AlgClosZMod π.1)} (V : M.Sub Unit) :
    (SMS.Sub.pi fun _ : Fin (finrank ℚ 𝔽) => V).map (matrixFinrank ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : arAct M.W (matrixFinrank ω π Unit) x = ∑ j, π.rkBd (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [arithmeticActionEqFinrankBound]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (SMS.Sub.smsIff.1 hx j)
  · intro v hvAux
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : AlgClosZMod π.1) • v p.1, SMS.Sub.smsIff.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) hvAux
    · funext i
      rw [arithmeticActionEqFinrankBound]
      calc ∑ j, π.rkBd (ω j) • ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) * π.rkBd (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [reprEqFinrankBound, map_one, one_smul]

/-- 逐点验证左端表达式等于 (E.polyE π S).directSum (E.polyE π S')。 -/
private theorem poly3 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.polyE π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polyE π S).directSum (E.polyE π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.directSum S') = ((E.st.e ι S).directSum (E.st.e κ S')).comap (selA ℚ e) := by
    rw [SMS.Sub.dirEqComap, map_inf, E.st.comap, E.st.comap, selEq_3, selEq_3]
    refine SMS.Sub.ext fun x => ?_
    simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.comapSmIff2, SMS.Sub.dirIffInl]
    rfl
  simp only [NumFieldBasisFinrankActData.polyE]
  rw [hY, redEq_20, A.red_directSum]
  refine SMS.Sub.ext fun y => ?_
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := SMS.Sub.dirIffInl.1 (SMS.Sub.comapSmIff2.1 hx)
    refine SMS.Sub.dirIffInl.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [arithmeticActionEqFinrankBound, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', hvAux, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact SMS.Sub.comapSmIff2.2 (SMS.Sub.dirIffInl.2 ⟨hu, hvAux⟩)
    · funext s
      rcases s with i | k
      · calc _ = arAct _ (matrixFinrank ω π ι) u i := by rw [arithmeticActionEqFinrankBound, arithmeticActionEqFinrankBound]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = arAct _ (matrixFinrank ω π κ) u' k := by rw [arithmeticActionEqFinrankBound, arithmeticActionEqFinrankBound]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end SymmCompSelfSelfCompSymmTheory

open SymmCompSelfSelfCompSymmTheory in
theorem polynomialEqAct : ArithAllDegreesFormCond_38 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => poly3 E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [NumFieldBasisFinrankActData.polyE]
    rw [E.act, A.red_act, ← ((A.res π.1).act.hom g).app_map]
  · simp only [NumFieldBasisFinrankActData.polyE]
    rw [E.st.map, matrixOfApplyEq]
    calc ((A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)).map (t.map π.rkBd)
        = ((A.red π.1 (E.st.e ι S)).map (matZ _ (funcGtCardEq ω t))).map (matrixFinrank ω π κ) := by
          rw [SMS.Sub.hIdL, SMS.Sub.hIdL, matrixFinrankEqFinrankBound]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (matZ ℚ (funcGtCardEq ω t)))).map (matrixFinrank ω π κ) :=
          SMS.Sub.monoE _ (A.map_red_le_and_rel_le π.1 _ _).1
  · simp only [NumFieldBasisFinrankActData.polyE]
    rw [E.zEqW, redEqSubmSys, submodSystemEqV]

end Arithmetic.AllDegreesForm
end
end

/- P.M03917 -/
section
section

open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open APF SMS

section flatAux_17
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrixEq_281 (t : Matrix κ ι R) : matrixAux_109 n t = mat307 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixAux_109, mat307, h]
  · simp [matrixAux_109, mat307, h, Ne.symm h]

omit [Fintype n] in
theorem matrixEq_724 (t : Matrix κ ι R) :
    mat307 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [mat307, Matrix.kroneckerMap_apply]
  · simp [mat307, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem matrixEq_793 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    mat307 n (s * t) = mat307 n s * mat307 n t := by
  rw [matrixEq_724, matrixEq_724, matrixEq_724, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

omit [Fintype n] in
theorem matrixEqOne_81 [DecidableEq ι] : mat307 n (1 : Matrix ι ι R) = 1 := by
  rw [matrixEq_724, Matrix.one_kronecker_one]

theorem matrixEqOne_47 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    mat307 n s * mat307 n t = 1 := by
  rw [← matrixEq_793, h, matrixEqOne_81]
end flatAux_17

section Flat
variable {R : Type} [CommRing R] {M : SMS R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]

def subAux_106 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.exSubalgAlgIndep n).Sub Unit :=
  flat.symm (U.pow (Unit × n))

theorem flatEq_9 (U : M.Sub Unit) : flat ((subAux_106 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => flatIffElim.trans <|
      (Sub.evalSm3 (M := M.exSubalgAlgIndep n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (flatIff (B := U.pow (Unit × n))).trans Sub.evalSm3).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.evalSm3.symm

theorem flatEq_4 (A : (M.exSubalgAlgIndep n).Sub ι) (B : (M.exSubalgAlgIndep n).Sub κ) :
    flat (A.directSum B) = ((flat A).directSum (flat B)).comap
        (selA R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => flatIffElim.trans <|
      (Sub.dirIffInl (M := M.exSubalgAlgIndep n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.comapSmIff2.trans Sub.dirIffInl)

omit [Fintype ι] in
theorem selEqOne [DecidableEq ι] (e : κ ≃ ι) : selA R e.symm * selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]
end Flat

end Arithmetic.AllDegreesForm

end

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF SMS

section UFRep
variable {n : Type} [Fintype n] [Nonempty n]

theorem cardNeZero_12 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem cardDistinct_3 : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem cardIff_4 {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem cardIff_5 {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, cardNeZero_12 (n := n)]

theorem cardEqA_2 (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel cardNeZero_12 cardDistinct_3

theorem tendstoIff {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [cardEqA_2] using ENNReal.Tendsto.const_mul h
        (Or.inr (cardDistinct_3 (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (cardNeZero_12 (n := n)))
end UFRep

section CMS
variable (N : CMS.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def relFlat {ι : Type} [Fintype ι] (A B : (N.toSMS.exSubalgAlgIndep n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem relFlat_2 : SMSMap2 (N.toSMS.exSubalgAlgIndep n) (relFlat N n) where
  relEqZero h := by rw [relFlat, N.rel_eq_zero_of_le (flat.monotone h), ENNReal.zero_div]
  hRelE A B := by rw [relFlat, relFlat, OrderIso.map_inf, N.rel_inf]
  rel_add h h' := by
    rw [relFlat, relFlat, relFlat, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [relFlat, relFlat, OrderIso.map_sup, flatmap, flat2, N.rel_map]

/-- 给出 exSubalgAlgIndep 的逐点定义。 -/
def CMS.exSubalgAlgIndep : CMS.{0} ℤ where
  toMSys := MSys.srMap (N.toSMS.exSubalgAlgIndep n) (relFlat N n) (relFlat_2 N n)
  strict h := flat.le_iff_le.1 (N.strict (cardIff_4.1 h))
  complete :=
    { up := fun A mono fin => by
        have powLeAck : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB
      down := fun A anti fin => by
        have powLeAck : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB }

end CMS

section Equiv
variable (N : LatSys.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem LatSys.comapSubmodMembership_2 (e : κ ≃ ι) {X : N.toSMS.Sub κ} (hX : X ∈ N.L κ) :
    X.comap (selA ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selEqOne e)).2 X hX

theorem LatSys.shiftEq_23 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, LatSys.comapSubmodMembership_2 N e X.2⟩).1 =
        (N.shift s κ X).1.comap (selA ℤ e) := by
  classical
  exact (N.shift_map_and_comap s _ _ (selEqOne e) X).2

theorem LatSys.shiftEq_4 (s : ℝ) {X Y : N.toSMS.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section LatSys
variable (N : LatSys.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def sublatticeSub_5 (ι : Type) [Fintype ι] : Sublattice ((N.toSMS.exSubalgAlgIndep n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIffFlat {ι : Type} [Fintype ι] {A : (N.toSMS.exSubalgAlgIndep n).Sub ι} :
    A ∈ sublatticeSub_5 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def sublatticeSub_11 (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def sublatticeSub_7 (s : ℝ) (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o sublatticeSub_5 N n ι :=
  (sublatticeSub_11 N n ι).trans ((N.shift s (ι × n)).trans (sublatticeSub_11 N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem flatEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    flat (sublatticeSub_7 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_11 N n ι (sublatticeSub_7 N n s ι A) = N.shift s (ι × n) (sublatticeSub_11 N n ι A) :=
  (sublatticeSub_11 N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flatEq_8 (ι : Type) [Fintype ι] : flat ((subAux_106 n N.o).pow ι) = N.o.pow (ι × n) :=
  flatEq_9 N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_3 (ι : Type) [Fintype ι] : (subAux_106 n N.o).pow ι ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, flatEq_8]
  exact N.pow_mem _

omit [DecidableEq n] in
theorem relFlatDistinct (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι) :
    relFlat N.toCMS n A ((subAux_106 n N.o).pow ι) ≠ ∞ ∧
        relFlat N.toCMS n ((subAux_106 n N.o).pow ι) A ≠ ∞ := by
  rw [relFlat, relFlat, flatEq_8, cardIff_5, cardIff_5]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem comapSubmodMemSublatticeSub (t : Matrix κ ι ℤ) (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A ⊓ B.comap t ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_inf, flat2]
  exact N.inf_comap_mem _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_5 (t : Matrix κ ι ℤ) (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A.map t ⊔ B ∈ sublatticeSub_5 N n κ := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatmap]
  exact N.map_sup_mem _ _ hA _ hB

omit [Nonempty n] in
theorem sublatticeSubMembership_16 [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ sublatticeSub_5 N n ι, A.map t ∈ sublatticeSub_5 N n κ) ∧ ∀ A ∈ sublatticeSub_5 N n ι,
        A.comap s ∈ sublatticeSub_5 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [sublatticeSubIffFlat, flatmap]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).1 _ hA
  · rw [sublatticeSubIffFlat, flat2]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem directSumSubmodsMemSublattice_2 (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ)
    (hB : B ∈ sublatticeSub_5 N n κ) : A.directSum B ∈ sublatticeSub_5 N n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat, flatEq_4]
  exact LatSys.comapSubmodMembership_2 N _ (N.directSum_mem _ hA _ hB)

omit [DecidableEq n] in
theorem bMemSublatticeSub (A : ℕ → (N.toSMS.exSubalgAlgIndep n).Sub ι) (B : (N.toSMS.exSubalgAlgIndep n).Sub ι)
    (hA : ∀ k, A k ∈ sublatticeSub_5 N n ι)
    (hB : Tendsto (fun k => relFlat N.toCMS n (A k) B + relFlat N.toCMS n B (A k)) atTop (𝓝 0)) :
    B ∈ sublatticeSub_5 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendstoIff (n := n)).1 ?_)
  simpa only [relFlat, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubEq_6 (s t : ℝ) (ι : Type) [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_7 N n (s + t) ι A = sublatticeSub_7 N n s ι (sublatticeSub_7 N n t ι A) :=
  (sublatticeSub_11 N n ι).injective <| by rw [sublatticeSubEqShift, sublatticeSubEqShift, sublatticeSubEqShift,
                                    N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem relFlatEq (s : ℝ) (ι : Type) [Fintype ι] (A B : sublatticeSub_5 N n ι) :
    relFlat N.toCMS n (sublatticeSub_7 N n s ι A).1 (sublatticeSub_7 N n s ι B).1 =
        relFlat N.toCMS n A.1 B.1 := by
  rw [relFlat, relFlat, flatEqShift, flatEqShift, N.rel_shift_shift]

omit [DecidableEq n] in
theorem sublatticeSubEqENNReal_2 (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (subAux_106 n N.o).pow ι ≤ (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ∧
      relFlat N.toCMS n (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ((subAux_106 n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((subAux_106 n N.o).pow ι), sublatticeSubMembership_3 N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.pow_mem (ι × n)⟩).1 :=
          LatSys.shiftEq_4 N s (flatEq_8 ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [flatEqShift, e, flatEq_8]
    exact (N.pow_le_shift_and_rel_eq s (ι × n) hs).1
  · rw [relFlat, flatEqShift, e, flatEq_8, (N.pow_le_shift_and_rel_eq s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right cardNeZero_12 cardDistinct_3]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubEq_3 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s κ ⟨_, sublatticeSubMembership_5 N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1.map t ⊔ (sublatticeSub_7 N n s κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N s (by rw [OrderIso.map_sup, flatmap]) _
    (N.map_sup_mem (mat307 n t) _ A.2 _ B.2)).trans
    ((N.shift_map_sup s (mat307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flatmap, flatEqShift, flatEqShift]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubEq_2 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s ι ⟨_, comapSubmodMemSublatticeSub N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1 ⊓ (sublatticeSub_7 N n s κ B).1.comap t := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N s (by rw [OrderIso.map_inf, flat2]) _
    (N.inf_comap_mem (mat307 n t) _ A.2 _ B.2)).trans
    ((N.shift_inf_comap s (mat307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat2, flatEqShift, flatEqShift]

omit [Nonempty n] in
theorem sublatticeSubEq_4 (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : sublatticeSub_5 N n ι) :
    (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).1 A.1 A.2⟩).1 =
        (sublatticeSub_7 N n r ι A).1.map t ∧
      (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).2 A.1 A.2⟩).1 =
          (sublatticeSub_7 N n r ι A).1.comap s := by
  have h' := matrixEqOne_47 (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [flatEqShift]
    refine (LatSys.shiftEq_4 N r (flatmap t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flatmap, flatEqShift]
  · rw [flatEqShift]
    refine (LatSys.shiftEq_4 N r (flat2 s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat2, flatEqShift]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubEq_5 (r : ℝ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n r (ι ⊕ κ) ⟨_, directSumSubmodsMemSublattice_2 N n A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n r ι A).1.directSum (sublatticeSub_7 N n r κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N r (flatEq_4 A.1 B.1) _
    (LatSys.comapSubmodMembership_2 N _ (N.directSum_mem (flat A.1) A.2 (flat B.1) B.2))).trans
    ((LatSys.shiftEq_23 N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.directSum_mem (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.shift_directSum r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flatEq_4, flatEqShift, flatEqShift]

/-- 给出 exSubalgAlgIndep 的逐点定义。 -/
def LatSys.exSubalgAlgIndep : LatSys.{0} ℤ where
  toCMS := CMS.exSubalgAlgIndep N.toCMS n
  o := subAux_106 n N.o
  L := sublatticeSub_5 N n
  pow_mem := sublatticeSubMembership_3 N n
  fin := relFlatDistinct N n
  inf_comap_mem := comapSubmodMemSublatticeSub N n
  map_sup_mem := sublatticeSubMembership_5 N n
  map_mem' := sublatticeSubMembership_16 N n
  directSum_mem := directSumSubmodsMemSublattice_2 N n
  closed := bMemSublatticeSub N n
  shift := sublatticeSub_7 N n
  shift_add := sublatticeSubEq_6 N n
  rel_shift_shift := relFlatEq N n
  pow_le_shift_and_rel_eq := sublatticeSubEqENNReal_2 N n
  shift_map_sup := fun s {_ _} [_] [_] t A B => sublatticeSubEq_3 N n s t A B
  shift_inf_comap := fun s {_ _} [_] [_] t A B => sublatticeSubEq_2 N n s t A B
  shift_map_and_comap := fun r {_ _} [_] [_] [_] t s h A => sublatticeSubEq_4 N n r t s h A
  shift_directSum := fun r {_ _} [_] [_] A B => sublatticeSubEq_5 N n r A B

end LatSys

end Arithmetic.AllDegreesForm

end

end
end

/- P.M50729 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
open scoped Kronecker

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n]
  (ω : Basis n ℤ (𝓞 𝔽))
  (ι : Type) [DecidableEq ι]

def matrixAux_293 (a : 𝓞 𝔽) : Matrix (ι × n) (ι × n) ℤ := funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))

private theorem leftMulScalarKronecker {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis n R S) (x : S) :
    funcGtCardEq b (x • (1 : Matrix ι ι S)) = (1 : Matrix ι ι R) ⊗ₖ Algebra.leftMulMatrix b x := by
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq, Matrix.kroneckerMap_apply]
  · simp [funcGtCardEq, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

variable {ι}

omit [DecidableEq n] in
private theorem reprEq_22 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (x : 𝓞 𝔽) (k : n) :
    b.repr (x : 𝔽) k = ω.repr x k := by
  have hx : (x : 𝔽) = ∑ j, ((ω.repr x j : ℤ) : ℚ) • b j := by
    have h := congrArg (algebraMap (𝓞 𝔽) 𝔽) (ω.sum_repr x)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hb, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [hx, b.repr_sum_self]

private theorem leftMulMatrixEq_5 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matZ ℚ (Algebra.leftMulMatrix ω a) = Algebra.leftMulMatrix b (a : 𝔽) := by
  ext k i
  simp only [matZ, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← reprEq_22 ω hb (a * ω i)]
  rfl

variable [Fintype ι]

theorem matrixEq_342 (a b : 𝓞 𝔽) : matrixAux_293 ω ι (a * b) =
    matrixAux_293 ω ι a * matrixAux_293 ω ι b := by
  simp only [matrixAux_293, leftMulScalarKronecker, map_mul]
  rw [← Matrix.mul_kronecker_mul, one_mul]

theorem matrixEq_294 (q : ℤ) : matrixAux_293 ω ι (q : 𝓞 𝔽) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  have hq : (q : 𝓞 𝔽) = q • (1 : 𝓞 𝔽) := by simp
  rw [matrixAux_293, leftMulScalarKronecker, hq, map_zsmul, map_one, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]

theorem matrixEq_313 (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matZ ℚ (matrixAux_293 ω ι a) = funcGtCardEq b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) := by
  rw [matrixAux_293, leftMulScalarKronecker, leftMulScalarKronecker, ← leftMulMatrixEq_5 ω hb]
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [matZ, Matrix.kroneckerMap_apply]
  · simp [matZ, Matrix.kroneckerMap_apply, h]

/-- 逐点验证 (matrixAux_293 ω ι a).mulVec 的单射性。 -/
theorem injectiveMatrix_15 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    Function.Injective (matrixAux_293 ω ι a).mulVec := by
  set L := Algebra.leftMulMatrix ω a
  have hL : ∀ u : n → ℤ, L.mulVec u = ω.equivFun (a * ω.equivFun.symm u) := by
    intro u
    conv_lhs => rw [← ω.equivFun.apply_symm_apply u]
    simp only [Basis.equivFun_apply]
    exact Algebra.leftMulMatrix_mulVec_repr ω a _
  have mulLeAdd : ∀ (v : ι × n → ℤ) (k : ι) (k' : n),
      (matrixAux_293 ω ι a).mulVec v (k, k') = L.mulVec (fun i' => v (k, i')) k' := by
    intro v k k'
    simp [matrixAux_293, leftMulScalarKronecker, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]
  intro v w hvw
  funext ⟨k, k'⟩
  have hk : L.mulVec (fun i' => v (k, i')) = L.mulVec (fun i' => w (k, i')) := by
    funext k''
    rw [← mulLeAdd, ← mulLeAdd, hvw]
  rw [hL, hL] at hk
  have := ω.equivFun.symm.injective (mul_left_cancel₀ ha (ω.equivFun.injective hk))
  exact congrFun this k'

private theorem univSupLeB {κ μ : Type} [Fintype κ] [Fintype μ] {t : Matrix κ μ ℤ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ k i, |(t k i : ℝ)| ≤ B) : (maxAbs t : ℝ) ≤ B := by
  have hle : maxAbs t ≤ ⌊B⌋₊ :=
    Finset.sup_le fun p _ => Nat.le_floor (by rw [Nat.cast_natAbs]; exact_mod_cast h p.1 p.2)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB)

omit [DecidableEq n] in
/-- 选取 C 使 0 ≤ C。 -/
private theorem reprNonneg_4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 𝔽) (k : n), |(ω.repr x k : ℝ)| ≤
    C * house (x : 𝔽) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α : 𝓞 𝔽) (i : 𝔽 →+* ℂ),
      ‖((((integralBasis 𝔽).reindex (equivReindex 𝔽).symm).repr α i : ℚ) : ℂ)‖ ≤
        c * house (algebraMap (𝓞 𝔽) 𝔽 α) := ⟨_, house.basis_repr_norm_le_const_mul_house 𝔽⟩
  set BaseVarArithActionCond := RingOfIntegers.basis 𝔽
  set c' := max c 0
  have hAlgebraMapMemO : ∀ (x : 𝓞 𝔽) j, |(BaseVarArithActionCond.repr x j : ℝ)| ≤ c' * house (x : 𝔽) := by
    intro x j
    have h := hc x ((equivReindex 𝔽).symm j)
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        integralBasis_repr_apply] at h
    have h' : |(BaseVarArithActionCond.repr x j : ℝ)| ≤ c * house (x : 𝔽) := by
      simpa [Complex.norm_intCast] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  set D : ℝ := ∑ j, ∑ k, |(ω.repr (BaseVarArithActionCond j) k : ℝ)|
  have hD : 0 ≤ D := by positivity
  refine ⟨c' * D, mul_nonneg (le_max_right _ _) hD, fun x k => ?_⟩
  have hsum : (ω.repr x k : ℝ) = ∑ j, (BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k := by
    have h := congrArg (fun y => ω.repr y k) (BaseVarArithActionCond.sum_repr x)
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    push_cast
    rfl
  have hh : 0 ≤ c' * house (x : 𝔽) := mul_nonneg (le_max_right _ _) (house_nonneg _)
  rw [hsum]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |∑ j, (BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k|
      ≤ ∑ j, |(BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c' * house (x : 𝔽) * |(ω.repr (BaseVarArithActionCond j) k : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hAlgebraMapMemO x j) (abs_nonneg _)
    _ = c' * house (x : 𝔽) * ∑ j, |(ω.repr (BaseVarArithActionCond j) k : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ c' * house (x : 𝔽) * D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh
        exact Finset.single_le_sum (f := fun k => |(ω.repr (BaseVarArithActionCond j) k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = c' * D * house (x : 𝔽) := by ring

/-- 构造满足对数条件的 C。 -/
theorem logLeAdd_3 :
    ∃ C : ℝ, ∀ a : 𝓞 𝔽, a ≠ 0 → Real.log (maxAbs (matrixAux_293 ω ι a)) ≤ varLocalHeight a + C := by
  obtain ⟨C₁, hC₁, hrep⟩ := reprNonneg_4 ω
  set W : ℝ := ∑ j, house ((ω j : 𝓞 𝔽) : 𝔽)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => house_nonneg _
  set K : ℝ := C₁ * W + 1 with hLog4
  have hK : 1 ≤ K := by have := mul_nonneg hC₁ hW; linarith
  refine ⟨Real.log K, fun a _ => ?_⟩
  have hentry : ∀ p q, |(matrixAux_293 ω ι a p q : ℝ)| ≤ K * house (a : 𝔽) := by
    rintro ⟨k, k'⟩ ⟨i, i'⟩
    have hw : house ((ω i' : 𝓞 𝔽) : 𝔽) ≤ W :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 𝔽) : 𝔽)) (fun _ _ => house_nonneg _)
        (Finset.mem_univ i')
    have hprodA : house (((a * ω i' : 𝓞 𝔽)) : 𝔽) ≤ house (a : 𝔽) * W := by
      have := house_mul_le (a : 𝔽) ((ω i' : 𝓞 𝔽) : 𝔽)
      push_cast
      exact this.trans (mul_le_mul_of_nonneg_left hw (house_nonneg _))
    have isPrimeMemOrMem := house_nonneg (a : 𝔽)
    by_cases h : k = i
    · subst h
      have e : matrixAux_293 ω ι a (k, k') (k, i') = ω.repr (a * ω i') k' := by
        simp [matrixAux_293, leftMulScalarKronecker, Matrix.kroneckerMap_apply,
            Algebra.leftMulMatrix_eq_repr_mul]
      rw [e]
      calc |(ω.repr (a * ω i') k' : ℝ)| ≤ C₁ * house (((a * ω i' : 𝓞 𝔽)) : 𝔽) := hrep _ _
        _ ≤ C₁ * (house (a : 𝔽) * W) := mul_le_mul_of_nonneg_left hprodA hC₁
        _ = (C₁ * W) * house (a : 𝔽) := by ring
        _ ≤ K * house (a : 𝔽) := mul_le_mul_of_nonneg_right (by rw [hLog4]; linarith) isPrimeMemOrMem
    · have e : matrixAux_293 ω ι a (k, k') (i, i') = 0 := by
        simp [matrixAux_293, leftMulScalarKronecker, Matrix.kroneckerMap_apply, h]
      rw [e]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) isPrimeMemOrMem
  have hsup := univSupLeB (mul_nonneg (by linarith) (house_nonneg (a : 𝔽))) hentry
  have hlh : 0 ≤ varLocalHeight a := Real.log_nonneg (le_max_left _ _)
  have realAux_80 : 0 ≤ Real.log K := Real.log_nonneg hK
  rcases (Nat.cast_nonneg (α := ℝ) (maxAbs (matrixAux_293 ω ι a))).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    linarith
  · have isPrimeMemOrMem : 0 < house (a : 𝔽) := by
      by_contra hle
      push Not at hle
      have : K * house (a : 𝔽) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    calc Real.log (maxAbs (matrixAux_293 ω ι a)) ≤ Real.log (K * house (a : 𝔽)) :=
          Real.log_le_log hpos hsup
      _ = Real.log K + Real.log (house (a : 𝔽)) := Real.log_mul (by linarith) isPrimeMemOrMem.ne'
      _ ≤ Real.log K + varLocalHeight a := by
          gcongr
          exact Real.log_le_log isPrimeMemOrMem (le_max_right _ _)
      _ = varLocalHeight a + Real.log K := add_comm _ _

theorem cardBd11 {κ μ : Type} [Fintype κ] [Fintype μ] (g : Matrix κ μ ℤ) :
    logCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card μ) := by
  classical
  unfold logCost
  calc ∑ k, Real.log (1 + ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ))
      ≤ ∑ _k : κ, Real.log (1 + Fintype.card μ) := by
        refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
        have := Finset.card_filter_le (Finset.univ : Finset μ) fun i => g k i ≠ 0
        rw [Finset.card_univ] at this
        gcongr
    _ = Fintype.card κ * Real.log (1 + Fintype.card μ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Arithmetic.AllDegreesForm
end
end

/- P.M88399 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem evalDistinctEq_15 {a : 𝓞 𝔽} (ha : a ≠ 0) : AGG.ratIm (matrixAux_293 ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [AGG.ratIm, matrixEq_313 ω E.b E.b_eq (ι := ι), ← E.st.map, SMS.Sub.smulSmulEq (IsUnit.mk0 _ ha'),
    SMS.Sub.matEqS]

/-- 分情况证明维数的等式。 -/
private theorem submodSystemEqBot_5 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : matZ ℚ (matrixAux_293 ω ι b) * matZ ℚ (matrixAux_293 ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : matZ ℚ (matrixAux_293 ω ι b * matrixAux_293 ω ι a) =
        matZ ℚ (matrixAux_293 ω ι b) * matZ ℚ (matrixAux_293 ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← matrixEq_342, mul_comm, ← hb, matrixEq_294]
    ext i j
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι b)) ⊥) :=
        SMS.Sub.monotoneSetoid _ bot_le
    _ = ⊥ := by
        rw [SMS.Sub.comapEqV, hinv, SMS.Sub.comapSm6 (IsUnit.mk0 _ hN), SMS.Sub.comapIffVal4]

theorem mulEqAdd_20 (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.localReal ℓ (matrixAux_293 ω ι (a * b)) (E.st.e ι S) =
      A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) + A.localReal ℓ (matrixAux_293 ω ι b) (E.st.e ι S) := by
  have h := AGG.relEqEvalNe ℓ (matrixAux_293 ω ι a) (matrixAux_293 ω ι b) (E.st.e ι S)
  rw [evalDistinctEq_15 E S hb, AGG.restrictedKernel, submodSystemEqBot_5 ha, inf_bot_eq, AGG.subEqBot,
    (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, ← matrixEq_342] at h
  exact h

theorem eNNRealEq_6 (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.localReal ℓ (matrixAux_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * FMS.rank S)) := by
  have h1 : matZ ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [matZ, Matrix.one_apply]
  rw [matrixEq_294, AGG.localzsmul ℓ hq, AGG.localImInverse ℓ (Matrix.one_mul 1), zero_add, AGG.ratIm, h1,
    SMS.Sub.matEqS, E.st.logAbs, Fintype.card_fin]

theorem topDistinct (hS : A.StepGen (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := nonempDeg A
  exact AGG.matNe ℓ (d.summable _ _ hS)

/-- 利用外延性证明左端表达式等于 finrank ℚ 𝔽 * FMS.rank S * logNorm a。 -/
theorem finrankEq_17 (char : NumFieldNormFinrankCond_2) (hS : A.StepGen (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.globalDefect (matrixAux_293 ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * FMS.rank S * logNorm a := by
  obtain ⟨d⟩ := nonempDeg A
  have hlg : FMS.rank (E.st.e ι S) = finrank ℚ 𝔽 * FMS.rank S := by rw [E.st.logAbs, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := logLeAdd_3 ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := FMS.rank (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.globalDefect (matrixAux_293 ω ι x) (E.st.e ι S)) (FMS.rank (E.st.e ι S)) C (FMS.valNonneg5 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [AGG.globalDefect]
    rw [← (AGG.summGtLog (d.summable _ _ hS)).tsum_add (AGG.summGtLog (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [AGG.toRealE, AGG.toRealE, AGG.toRealE, mulEqAdd_20 E S p hx hy,
      ENNReal.toReal_add (topDistinct E S hS p x) (topDistinct E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have himgAux := d.ratIm (matrixAux_293 ω ι x) (E.st.e ι S) hS (injectiveMatrix_15 ω hx)
    rw [evalDistinctEq_15 E S hx] at himgAux
    have h1 := hC₁ x hx
    have h2 := cardBd11 (matrixAux_293 ω ι x)
    have h3 : FMS.rank (E.st.e ι S) * Real.log (maxAbs (matrixAux_293 ω ι x)) ≤ FMS.rank (E.st.e ι S) * (varLocalHeight x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (FMS.valNonneg5 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : matZ ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [matZ, Matrix.one_apply]
    have h0 : A.globalReal (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [AGG.globalReal, AGG.localImInverse _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have hq1Aux : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.globalDefect (matrixAux_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [AGG.primesReal (d.summable _ _ hS), matrixEq_294, AGG.primesReal2 hq, h0, zero_add, AGG.ratIm, h1,
      SMS.Sub.matEqS, ENNReal.toReal_ofReal (mul_nonneg (FMS.valNonneg5 _) (Real.log_nonneg hq1Aux)), intHt,
      max_eq_right hq1Aux]

end Arithmetic.AllDegreesForm
end
end

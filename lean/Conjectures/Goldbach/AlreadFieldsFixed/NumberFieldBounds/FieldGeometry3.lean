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

/- P.M60283 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

private lemma WittVectorSubfieldCarrier.coeffNeZero_2 (P : Nat.Primes) {x : WittVectorSubfieldCarrier P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : WittVectorSubfieldCarrier P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem WittVectorSubfieldCarrier.idealIffCoeff (P : Nat.Primes) (x : WittVectorSubfieldCarrier P) :
    x ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (WittVectorSubfieldCarrier.coeffNeZero_2 P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : WittVectorSubfieldCarrier P), mul_assoc]
      exact dvd_mul_right _ _

theorem WittVectorSubfieldCarrier.isUnitIffCoeff (P : Nat.Primes) (x : WittVectorSubfieldCarrier P) : IsUnit x ↔
    x.coeff 0 ≠ 0 :=
  ⟨WittVectorSubfieldCarrier.coeffNeZero_2 P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

/-- 用反证法证明 x = 0。 -/
theorem WittVectorSubfieldCarrier.xEqZero_25 (P : Nat.Primes) (x : WittVectorSubfieldCarrier P)
    (h : ∀ k : ℕ, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : WittVectorSubfieldCarrier P) ≠ 0 := WittVector.p_ne_zero _ _
  have hdvd : ((P : ℕ) : WittVectorSubfieldCarrier P) ∣ (b : WittVectorSubfieldCarrier P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
/-- 改写后证明左端元素不属于 RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2。 -/
theorem ringHomNotMem (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2 := by
  intro hP
  have hmapAux : (RingHom.ker (Pair.rkBd ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, WittVectorSubfieldCarrier.idealIffCoeff]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hmapAux 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : WittVectorSubfieldCarrier P).coeff 0 = 0 :=
    (WittVectorSubfieldCarrier.idealIffCoeff P _).mp (Ideal.mem_span_singleton_self _)
  have hNeA : ((P : ℕ) : WittVectorSubfieldCarrier P) ≠ 0 :=
    WittVector.p_ne_zero (P : ℕ) _
  have honeA : ((P : ℕ) : WittVectorSubfieldCarrier P) * w = 1 := by
    refine (mul_left_cancel₀ hNeA ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (WittVectorSubfieldCarrier.isUnitIffCoeff P _).mp (IsUnit.of_mul_eq_one _ honeA) hz

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem powDivisibility_23 {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : R) ∣ x - y := (dvd_pow_self _ (by omega)).trans h
  have h2 := mul_dvd_mul h (dvd_geom_sum₂_self h1)
  rw [← geom_sum₂_mul, pow_succ, mul_comm _ (x - y)]
  exact h2

omit [NumberField 𝔽] in
private theorem ringHomMembership_3 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) :
    ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker (Pair.rkBd ⟨P, τ⟩) := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

private theorem powMemRingHom (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) (a : 𝓞 𝔽) :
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

/-- 用归纳法证明 τ = τ'。 -/
theorem ringHomKerEq (P : Nat.Primes) (τ τ' : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P)
    (h : ∀ a, (τ a).coeff 0 = (τ' a).coeff 0) :
    τ = τ' := by
  set 𝔭 := RingHom.ker (Pair.rkBd ⟨P, τ⟩)
  have hcoeff : ∀ x y : WittVectorSubfieldCarrier P, (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y =>
    map_sub (WittVector.constantCoeff) x y
  have hmem : ∀ m, m ∈ 𝔭 ↔ (τ m).coeff 0 = 0 := fun m => Iff.rfl
  have hdvd : ∀ m ∈ 𝔭, ((P : ℕ) : WittVectorSubfieldCarrier P) ∣ τ' m := fun m hm => by
    rw [← Ideal.mem_span_singleton, WittVectorSubfieldCarrier.idealIffCoeff, ← h m]
    exact (hmem m).1 hm
  obtain ⟨s, hs, hsmImpl⟩ : ∃ s ∉ 𝔭, ∀ m ∈ 𝔭, ∃ z, s * m = (P : ℕ) * z := by
    have hle : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).2 (ringHomMembership_3 P τ)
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
  have hunit : IsUnit (τ s) := (WittVectorSubfieldCarrier.isUnitIffCoeff P _).2 fun h0 =>
      hs ((hmem s).2 h0)
  have key : ∀ k : ℕ, ∀ a, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1) ∣ τ a - τ' a := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, WittVectorSubfieldCarrier.idealIffCoeff, hcoeff, h,
        sub_self]
    | succ k ih =>
      have hm : ∀ m ∈ 𝔭, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1 + 1) ∣ τ m - τ' m := by
        intro m hm
        obtain ⟨z, hz⟩ := hsmImpl m hm
        have h1 : ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1 + 1) ∣ τ s * τ m - τ' s * τ' m := by
          rw [← map_mul, ← map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub,
            pow_succ' _ (k + 1)]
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
      have e : τ a - τ' a = (τ y ^ (P : ℕ) - τ' y ^ (P : ℕ)) +
          (τ (a - y ^ (P : ℕ)) - τ' (a - y ^ (P : ℕ))) := by
        simp only [map_sub, map_pow]
        ring
      rw [e]
      exact dvd_add (powDivisibility_23 _ _ (by omega) (ih y)) (hm _ hy)
  refine RingHom.ext fun a => sub_eq_zero.1 (WittVectorSubfieldCarrier.xEqZero_25 P _ fun k => ?_)
  exact (pow_dvd_pow _ k.le_succ).trans (key k a)

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

theorem arithmeticAllDegreesForm_13 : NumFieldPrimesCond_2 := fun _ _ _ P =>
  ⟨fun τ => ringHomNotMem P τ, fun τ τ' h => ringHomKerEq P τ τ' h⟩

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

/-- 构造满足理想条件的 J。 -/
theorem idealEqRingHom_2 (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P)
    (hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2) :
    ∃ (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽), Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J ∧ ¬ J ≤
        RingHom.ker ψ ∧ θ ∈ J ∧
      ψ θ ≠ 0 ∧ ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q) := by
  classical
  set 𝔭 := RingHom.ker ψ with hWeightedHomogComponent
  have hMvPolyEq_4 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_natCast]
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact CharP.cast_eq_zero (AlgClosZMod P) (P : ℕ)
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hNeA : 𝔭 ≠ ⊥ := fun h => hP0 (by rw [h] at hMvPolyEq_4; simpa using hMvPolyEq_4)
  obtain ⟨J, hJA⟩ : 𝔭 ∣ Ideal.span {((P : ℕ) : 𝓞 𝔽)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hMvPolyEq_4)
  have hPair : ¬ J ≤ 𝔭 := by
    intro h
    apply hP
    have : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 ^ 2 := by
      rw [hJA, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  obtain ⟨j, hjJImpl, hj⟩ := IsConcreteLE.not_le_iff_exists.mp hPair
  have hj0 : ψ j ≠ 0 := fun h => hj (RingHom.mem_ker.mpr h)
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 hNeA
  have : Finite ψ.range := Finite.of_equiv _ (RingHom.quotientKerEquivRange ψ).toEquiv
  have hF : IsField ψ.range := Finite.isField_of_domain _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ψ.range)ˣ)
  have hRangeNeSubtype : (⟨ψ j, j, rfl⟩ : ψ.range) ≠ 0 := fun h => hj0 (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hRangeNeSubtype
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp ((g : ψ.range) * u).2
  have hgjAux : ψ (t * j) = (g : ψ.range) := by
    rw [map_mul, ht]
    have := congrArg Subtype.val hu
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [Subring.coe_mul, mul_assoc, mul_comm (u : AlgClosZMod P), this, mul_one]
  refine ⟨J, t * j, hJA, hPair, J.mul_mem_left t hjJImpl, ?_, fun x => ?_⟩
  · rw [hgjAux]; exact fun h => g.ne_zero (Subtype.ext h)
  · by_cases hx : ψ x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxF : (⟨ψ x, x, rfl⟩ : ψ.range) ≠ 0 := fun h => hx (congrArg Subtype.val h)
      obtain ⟨v, hvAux⟩ := hF.mul_inv_cancel hxF
      obtain ⟨k, hk⟩ :=
        (mem_powers_iff_mem_zpowers).mpr (hg (Units.mkOfMulEqOne _ _ hvAux))
      refine ⟨X ^ k, ?_⟩
      have := congrArg (fun w : (ψ.range)ˣ => ((w : ψ.range) : AlgClosZMod P)) hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Subring.coe_pow] at this
      simp [map_pow, hgjAux, this]

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
open scoped TensorProduct

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma algebraMapEqN {I : Ideal ℤ} {X : Type*} [Ring X] [Algebra (ℤ ⧸ I) X] (n : ℤ) :
    algebraMap (ℤ ⧸ I) X (Ideal.Quotient.mk I n) = n := by
  rw [← RingHom.comp_apply,
    RingHom.ext_int ((algebraMap (ℤ ⧸ I) X).comp (Ideal.Quotient.mk I)) (Int.castRingHom X)]
  rfl

private lemma linearMapEq_26 (I : Ideal ℤ) (S : Type*) [CommRing S] [Module.Free ℤ S]
    [Module.Finite ℤ S] [Module.Free (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))]
    [Module.Finite (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))] (θ : S) :
    (LinearMap.mul ℤ S θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      (LinearMap.mul (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S)) (Ideal.Quotient.mk _ θ)).charpoly := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  rw [← algebraMap_int_eq, ← LinearMap.charpoly_baseChange, ← e.symm.toLinearEquiv.charpoly_conj]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : e (Ideal.Quotient.mk _ s) = (1 : ℤ ⧸ I) ⊗ₜ[ℤ] s := rfl
  have h2 : e.symm ((1 : ℤ ⧸ I) ⊗ₜ[ℤ] (θ * s)) = Ideal.Quotient.mk _ (θ * s) :=
      e.symm_apply_eq.mpr rfl
  rw [LinearEquiv.conj_apply_apply]
  erw [h1, LinearMap.baseChange_tmul, LinearMap.mul_apply', h2]
  rw [LinearMap.mul_apply', map_mul]

/-- 用反证法证明特征多项式的不等关系。 -/
theorem linearMapNeZero (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hJA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hRingHomBound : ¬ J ≤ RingHom.ker ψ) (hθ : θ ∈ J)
    (hValueNeZero_46 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) :
    ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).IsRoot (ψ θ) ∧
      ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).derivative.eval
          (ψ θ) ≠ 0 := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set I : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hI
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime P
  let : Field (ℤ ⧸ I) := Ideal.Quotient.field I
  have : Finite (ℤ ⧸ I) := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod P).symm.toEquiv
  set 𝔭 := RingHom.ker ψ with hWeightedHomogComponent
  have hmem : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := by
    rw [← hJA]
    exact Ideal.mem_span_singleton_self _
  have hIdealEq_26 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := (Ideal.mul_le_left (I := 𝔭) (J := J)) hmem
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := fun h => by
    have h' := congrArg (algebraMap (𝓞 𝔽) 𝔽) h
    rw [map_natCast, map_zero] at h'
    exact P.2.ne_zero (Nat.cast_eq_zero.mp h')
  have hIsMaximalEqBy : 𝔭.IsMaximal := by
    refine Ideal.IsPrime.isMaximal (RingHom.ker_isPrime ψ) fun h => hP0 ?_
    rwa [h, Ideal.mem_bot] at hIdealEq_26
  have hsup : 𝔭 ⊔ J = ⊤ := by
    by_contra h
    exact hRingHomBound ((hIsMaximalEqBy.eq_of_le h le_sup_left) ▸ le_sup_right)
  have hcop : IsCoprime 𝔭 J := Ideal.isCoprime_iff_sup_eq.mpr hsup
  have hIS : I.map (algebraMap ℤ (𝓞 𝔽)) = 𝔭 ⊓ J := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast, hJA, Ideal.mul_eq_inf_of_isCoprime hcop]
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_left))
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_right))
  let e : (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) ≃ₐ[ℤ ⧸ I] (𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J) :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hIS).trans
      (Ideal.quotientInfEquivQuotientProd 𝔭 J hcop)) fun x => by
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [algebraMapEqN, algebraMapEqN, map_intCast]
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) :=
    Module.Finite.equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (𝓞 𝔽) I).symm.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) ((𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J)) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) :=
    Module.Finite.of_surjective (LinearMap.fst (ℤ ⧸ I) _ (𝓞 𝔽 ⧸ J)) Prod.fst_surjective
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) :=
    Module.Finite.of_surjective (LinearMap.snd (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) _) Prod.snd_surjective
  let : Field (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  set t : 𝓞 𝔽 ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 θ with ht
  have ht0Aux : t ≠ 0 := fun h => hValueNeZero_46 <| by
    rwa [ht, Ideal.Quotient.eq_zero_iff_mem, hWeightedHomogComponent, RingHom.mem_ker] at h
  have htJ : Ideal.Quotient.mk J θ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hθ
  have hint : IsIntegral (ℤ ⧸ I) t := IsIntegral.of_finite _ t
  have hadj : Algebra.adjoin (ℤ ⧸ I) {t} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := hgen y
    have hy : Ideal.Quotient.mk 𝔭 y = aeval t q := by
      rw [ht, ← Ideal.Quotient.mkₐ_eq_mk ℤ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq, RingHom.mem_ker, map_sub, hq, sub_self]
    rw [hy, ← Polynomial.aeval_map_algebraMap (ℤ ⧸ I)]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  have hF : (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).charpoly = minpoly (ℤ ⧸ I) t := by
    have h := charpoly_leftMulMatrix (PowerBasis.ofAdjoinEqTop hint hadj)
    rwa [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix, PowerBasis.ofAdjoinEqTop_gen,
      Algebra.coe_lmul_eq_mul] at h
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := by
    rw [linearMapEq_26, ← e.toLinearEquiv.charpoly_conj]
    have hconj : e.toLinearEquiv.conj (LinearMap.mul (ℤ ⧸ I) _ (Ideal.Quotient.mk _ θ)) =
        (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).prodMap 0 := by
      have he : e (Ideal.Quotient.mk _ θ) = (t, 0) := by
        refine Prod.ext ?_ ?_
        · exact Ideal.quotientInfEquivQuotientProd_fst 𝔭 J hcop _
        · exact (Ideal.quotientInfEquivQuotientProd_snd 𝔭 J hcop _).trans htJ
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply]
      simp only [AlgEquiv.toLinearEquiv_apply, LinearMap.mul_apply']
      rw [map_mul, he]
      erw [AlgEquiv.apply_symm_apply]
      exact Prod.ext rfl (zero_mul _)
    rw [hconj, LinearMap.charpoly_prodMap, hF, LinearMap.charpoly_zero]
  let φ : 𝓞 𝔽 ⧸ 𝔭 →+* AlgClosZMod P := RingHom.kerLift ψ
  have hcast : Int.castRingHom (AlgClosZMod P) =
      (φ.comp (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).comp (Int.castRingHom (ℤ ⧸ I)) := RingHom.ext_int _ _
  have hAddEqSubmod : ψ θ = φ t := (RingHom.kerLift_mk ψ θ).symm
  have hmapAux : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P)) =
      ((minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J)).map
        (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).map φ := by
    rw [hcast, ← Polynomial.map_map, ← Polynomial.map_map, hχ]
  have hsep : (minpoly (ℤ ⧸ I) t).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  rw [hmapAux, hAddEqSubmod]
  constructor
  · refine Polynomial.IsRoot.map φ ?_
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, minpoly.aeval,
      zero_mul]
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom,
      map_ne_zero_iff _ φ.injective, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.derivative_mul,
      map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_pow, Polynomial.aeval_X]
    exact mul_ne_zero (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)) (pow_ne_zero _ ht0Aux)

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

/-- 选取 b 使 aeval b f = 0。 -/
theorem aevalEqCoeff_5 (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : AlgClosZMod P)
    (hy : (f.map (Int.castRingHom (AlgClosZMod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (AlgClosZMod P))).derivative.eval y ≠ 0) :
    ∃ b : WittVectorSubfieldCarrier P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : WittVectorSubfieldCarrier P), ((h.map (Int.castRingHom (WittVectorSubfieldCarrier P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (AlgClosZMod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (WittVectorSubfieldCarrier P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (WittVectorSubfieldCarrier P)))
      (Int.castRingHom (AlgClosZMod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (WittVectorSubfieldCarrier P)[X] := f.map (Int.castRingHom (WittVectorSubfieldCarrier P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := AlgClosZMod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)})
      (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub

end Arithmetic.AllDegreesForm

end
end

/- P.M00915 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma matrixEqCharpoly {R n o : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal fun k =>
      (M k).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hk]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal]
  rfl

open IntermediateField in
private lemma linearMapEqMinpoly_2 (x : 𝔽) :
    ∃ r : ℕ, (LinearMap.mul ℚ 𝔽 x).charpoly = minpoly ℚ x ^ r := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  let c := Module.Free.chooseBasis ℚ⟮x⟯ 𝔽
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℚ⟮x⟯ 𝔽), ?_⟩
  have hgen : algebraMap ℚ⟮x⟯ 𝔽 pb.gen = x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have hminAux : minpoly ℚ pb.gen = minpoly ℚ x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  rw [← LinearMap.charpoly_toMatrix _ (pb.basis.smulTower c)]
  have hmat : LinearMap.toMatrix (pb.basis.smulTower c) (pb.basis.smulTower c)
      (LinearMap.mul ℚ 𝔽 x) = Algebra.leftMulMatrix (pb.basis.smulTower c) x := rfl
  have hSumEqZero : Algebra.leftMulMatrix (pb.basis.smulTower c) x =
      Matrix.blockDiagonal fun _ => Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [← Algebra.smulTower_leftMulMatrix_algebraMap (S := ℚ⟮x⟯) (T := 𝔽), hgen]
  rw [hmat, hSumEqZero, matrixEqCharpoly, Finset.prod_const, Finset.card_univ,
    charpoly_leftMulMatrix, hminAux]

private lemma linearMapEq_28 (θ : 𝓞 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom ℚ) =
      (LinearMap.mul ℚ 𝔽 (θ : 𝔽)).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (RingOfIntegers.basis 𝔽),
    ← LinearMap.charpoly_toMatrix _ (integralBasis 𝔽), ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', integralBasis_apply]
  rw [show (θ : 𝔽) * algebraMap (𝓞 𝔽) 𝔽 (RingOfIntegers.basis 𝔽 j) =
      algebraMap (𝓞 𝔽) 𝔽 (θ * RingOfIntegers.basis 𝔽 j) by simp, integralBasis_repr_apply]
  simp

/-- 求出 (minpoly ℚ (θ : 𝔽)).natDegree 的等价表达式。 -/
theorem minpolyEqFinrank_2 (P : Nat.Primes) (θ : 𝓞 𝔽) (y : AlgClosZMod P)
    (hy : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).IsRoot y)
    (hy' : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).derivative.eval
        y ≠ 0) :
    (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽 := by
  obtain ⟨r, hr⟩ := linearMapEqMinpoly_2 (θ : 𝔽)
  set m := minpoly ℤ (θ : 𝔽)
  have hMLeIntermediateField : minpoly ℚ (θ : 𝔽) = m.map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ)]
    rfl
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = m ^ r := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [linearMapEq_28, hr, hMLeIntermediateField, Polynomial.map_pow]
  rw [hχ, Polynomial.map_pow] at hy hy'
  set smAux8 := m.map (Int.castRingHom (AlgClosZMod P))
  have hr1 : r = 1 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · simp at hy
      · rfl
    · exfalso
      apply hy'
      have subringEq_57 : smAux8.eval y = 0 := by
        rw [IsRoot, eval_pow] at hy
        exact pow_eq_zero_iff (by omega) |>.mp hy
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      simp [derivative_pow, subringEq_57]
  subst hr1
  rw [← LinearMap.charpoly_natDegree (LinearMap.mul ℚ 𝔽 (θ : 𝔽)), hr, pow_one]

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma charZeroAux_4 (P : Nat.Primes) : CharZero (WittVectorSubfieldCarrier P) := by
  refine ⟨fun m n h => ?_⟩
  have hf : Function.Injective (WittVector.map (algebraMap (ZMod P) _) : WittVector P (ZMod P) →
      WittVectorSubfieldCarrier P) :=
    WittVector.map_injective _ (algebraMap (ZMod P) _).injective
  apply Nat.cast_injective (R := ℤ_[(P : ℕ)])
  apply (WittVector.equiv (P : ℕ)).symm.injective
  apply hf
  simpa only [map_natCast] using h

private lemma linearMapEqMinpoly (θ : 𝓞 𝔽) (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (algebraMap ℤ ℚ) = minpoly ℚ (θ : 𝔽) := by
  set χ := (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly with linearMapCharpoly
  have hχ : χ.Monic := LinearMap.charpoly_monic _
  have oneLeExpExp : aeval θ χ = 0 := by
    have h := LinearMap.aeval_self_charpoly (LinearMap.mul ℤ (𝓞 𝔽) θ)
    have h' : Algebra.lmul ℤ (𝓞 𝔽) (aeval θ χ) = 0 := by
      rw [← aeval_algHom_apply]
      exact h
    simpa using congrArg (fun g => g 1) h'
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hχ.map _) ?_ ?_
  · apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, oneLeExpExp, map_zero]
  · rw [hχ.natDegree_map, LinearMap.charpoly_natDegree, RingOfIntegers.rank, hθ]

/-- 改写后证明 +* WittVectorSubfieldCarrier P, τ θ = β。 -/
theorem existsCharZeroFractionRing (P : Nat.Primes) (θ : 𝓞 𝔽)
    (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽)
    (β : WittVectorSubfieldCarrier P) (hβ : aeval β (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = 0) : ∃ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P,
        τ θ = β := by
  have := charZeroAux_4 P
  let L := FractionRing (WittVectorSubfieldCarrier P)
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  have htop : Algebra.adjoin ℚ {(θ : 𝔽)} = ⊤ := by
    have h1 : IntermediateField.adjoin ℚ {(θ : 𝔽)} = ⊤ :=
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : 𝔽)).2 hθ
    rw [← IntermediateField.adjoin_toSubalgebra, h1, IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop' hint htop
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen hint htop
  have hMulMemLattice_3 : aeval (algebraMap (WittVectorSubfieldCarrier P) L β) (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, ← linearMapEqMinpoly θ hθ, aeval_def, eval₂_map,
      Subsingleton.elim ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L), ← aeval_def,
      aeval_algebraMap_apply, hβ, map_zero]
  let φ : 𝔽 →ₐ[ℚ] L := pb.lift _ hMulMemLattice_3
  have hAevalEq_50 : φ θ = algebraMap (WittVectorSubfieldCarrier P) L β := by
    rw [← hgen]
    exact pb.lift_gen _ hMulMemLattice_3
  have hmem : ∀ x : 𝓞 𝔽, ∃ w : WittVectorSubfieldCarrier P, algebraMap (WittVectorSubfieldCarrier P) L w = φ x := by
    intro x
    obtain ⟨p, hp, hpx⟩ := RingOfIntegers.isIntegral_coe x
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨p.map (Int.castRingHom (WittVectorSubfieldCarrier P)), hp.map _, ?_⟩
    have h := Polynomial.hom_eval₂ p (algebraMap ℤ 𝔽) (φ : 𝔽 →+* L) (x : 𝔽)
    rw [hpx, map_zero] at h
    rw [eval₂_map, Subsingleton.elim ((algebraMap (WittVectorSubfieldCarrier P) L).comp (Int.castRingHom (WittVectorSubfieldCarrier P)))
      ((φ : 𝔽 →+* L).comp (algebraMap ℤ 𝔽))]
    exact h.symm
  choose g hg using hmem
  have inj := IsFractionRing.injective (WittVectorSubfieldCarrier P) L
  refine ⟨{ toFun := g,
             map_one' := inj (by rw [hg]; simp),
             map_mul' := fun x y => inj (by rw [map_mul, hg, hg, hg]; simp),
             map_zero' := inj (by rw [hg]; simp),
             map_add' := fun x y => inj (by rw [map_add, hg, hg, hg]; simp) }, inj ?_⟩
  change algebraMap (WittVectorSubfieldCarrier P) L (g θ) = _
  rw [hg, hAevalEq_50]

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
/-- 利用外延性证明 φ = ψ。 -/
theorem mapNatCastCharPEq (P : Nat.Primes) (φ ψ : 𝓞 𝔽 →+* AlgClosZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hJA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hθ : θ ∈ J) (hValueNeZero_46 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) (h : φ θ = ψ θ) : φ = ψ := by
  have hP : φ ((P : ℕ) : 𝓞 𝔽) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (AlgClosZMod P) (P : ℕ)
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hspanA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hP
  rw [hJA, hprime.mul_le] at hspanA
  have hle : RingHom.ker ψ ≤ RingHom.ker φ := by
    rcases hspanA with h1 | h2
    · exact h1
    · exact absurd (h ▸ (RingHom.mem_ker).1 (h2 hθ)).symm (Ne.symm hValueNeZero_46)
  have hcomm : ∀ q : ℤ[X], φ (aeval θ q) = ψ (aeval θ q) := by
    intro q
    rw [show φ (aeval θ q) = φ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply, show ψ (aeval θ q) = ψ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply]
    exact congrArg (fun t => aeval t q) h
  ext x
  obtain ⟨q, hq⟩ := hgen x
  have hmem : x - aeval θ q ∈ RingHom.ker φ :=
      hle ((RingHom.mem_ker).2 (by rw [map_sub, hq, sub_self]))
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  rw [hmem, hcomm, hq]

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

theorem linearMapCharpolyMonic : NumFieldPrimesCond_3 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, hJA, hRingHomBound, hθ, hValueNeZero_46, hgen⟩ := idealEqRingHom_2 P ψ hP
  obtain ⟨hr, hd⟩ := linearMapNeZero P ψ J θ hJA hRingHomBound hθ hValueNeZero_46 hgen
  obtain ⟨β, hβ, filter54⟩ := aevalEqCoeff_5 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := existsCharZeroFractionRing P θ (minpolyEqFinrank_2 P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, mapNatCastCharPEq P _ ψ J θ hJA hθ hValueNeZero_46 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, filter54]

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem cardLeFinrank_6 (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) : s.card ≤
    finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) ≃ (𝓞 𝔽 →ₐ[ℤ] WittVectorSubfieldCarrier P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] WittVectorSubfieldCarrier P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (WittVectorSubfieldCarrier P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

/-- 利用外延性证明 (P : ℕ) ^ s.card ∣ Ideal.absNorm 𝔭。 -/
theorem cardDvdIdeal (P : Nat.Primes) (𝔭 : Ideal (𝓞 𝔽)) (s : Finset (𝓞 𝔽 →+* AlgClosZMod P))
    (hs : ∀ ψ ∈ s, RingHom.ker ψ = 𝔭) : (P : ℕ) ^ s.card ∣ Ideal.absNorm 𝔭 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨mat953, hEvalEqZero_2⟩
  · simp
  have hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hle : ∀ ψ ∈ s, 𝔭 ≤ RingHom.ker ψ := fun ψ hψ => (hs ψ hψ).ge
  set g₀ : 𝓞 𝔽 ⧸ 𝔭 →+* AlgClosZMod P := Ideal.Quotient.lift 𝔭 mat953 (fun a ha => hle mat953 hEvalEqZero_2 ha)
  have hInjectiveEqBy_13 : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hs mat953 hEvalEqZero_2]
    exact hx
  have hchar : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := ⟨fun x => by
    rw [← map_eq_zero_iff g₀ hInjectiveEqBy_13, map_natCast, CharP.cast_eq_zero_iff (AlgClosZMod P) (P : ℕ)]⟩
  have hMvPolyEq_4 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  have hNeA : 𝔭 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hMvPolyEq_4
    exact P.2.ne_zero hMvPolyEq_4
  have hnorm : Ideal.absNorm 𝔭 = Nat.card (𝓞 𝔽 ⧸ 𝔭) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
    rw [← hnorm]; exact (Ideal.absNorm_eq_zero_iff).not.mpr hNeA)
  let : Algebra (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := (ZMod.castHom dvd_rfl (𝓞 𝔽 ⧸ 𝔭)).toAlgebra
  have : Module.Finite (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := Module.Finite.of_finite
  let F : s → (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] AlgClosZMod P := fun ψ =>
    { Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha) with
      commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod
        ((Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha)).comp
          (algebraMap (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭))) (algebraMap (ZMod (P : ℕ)) (AlgClosZMod P))) r }
  have hF : Function.Injective F := by
    intro ψ φ h
    apply Subtype.ext
    ext a
    have := congrArg (fun f : (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] AlgClosZMod P => f (Ideal.Quotient.mk 𝔭 a)) h
    exact this
  have hcard : s.card ≤ Module.finrank (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := by
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_le_card_of_injective F hF).trans (card_algHom_le_finrank _ _ _)
  rw [hnorm, Module.natCard_eq_pow_finrank (K := ZMod (P : ℕ)), Nat.card_zmod]
  exact Nat.pow_dvd_pow _ hcard

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
private lemma pairEqZero (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) (a : 𝓞 𝔽)
    (h : ¬ IsUnit (τ a)) : Pair.rkBd ⟨P, τ⟩ a = 0 := by
  by_contra h'
  exact h (WittVector.isUnit_of_coeff_zero_ne_zero (τ a) (by simpa [Pair.rkBd] using h'))

/-- 给出 s.card 的上界。 -/
theorem cardLePadicValInt (prime : NumFieldPrimesCond_2) (P : Nat.Primes) (a : 𝓞 𝔽)
    (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P))
    (ha : a ≠ 0) (hs : ∀ τ ∈ s, ¬ IsUnit (τ a)) : s.card ≤ padicValInt P (Algebra.norm ℤ a) := by
  classical
  let ψ : (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) → (𝓞 𝔽 →+* AlgClosZMod P) := fun τ => Pair.rkBd ⟨P, τ⟩
  have hinj : Set.InjOn ψ s := fun τ _ τ' _ h => (prime 𝔽 P).2 τ τ' fun x => by
    simpa [ψ, Pair.rkBd] using congrArg (fun f => f x) h
  let K := s.image fun τ => RingHom.ker (ψ τ)
  have hmem : ∀ 𝔭 ∈ K, a ∈ 𝔭 ∧ Prime 𝔭 := by
    intro 𝔭 hWeightedHomogComponent
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hWeightedHomogComponent
    have hRingHomEq_7 : a ∈ RingHom.ker (ψ τ) := RingHom.mem_ker.2
        (pairEqZero P τ a (hs τ hτ))
    refine ⟨hRingHomEq_7, Ideal.prime_of_isPrime ?_ (RingHom.ker_isPrime _)⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hRingHomEq_7
    exact ha hRingHomEq_7
  have hcard : s.card = ∑ 𝔭 ∈ K, (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card :=
    Finset.card_eq_sum_card_image _ s
  have hdivAux : ∀ 𝔭 ∈ K, (P : ℕ) ^ (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card ∣
      Ideal.absNorm 𝔭 := by
    intro 𝔭 _
    have h := cardDvdIdeal P 𝔭 ((s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).image ψ) (by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hτ).2)
    rwa [Finset.card_image_of_injOn (hinj.mono fun τ hτ => (Finset.mem_filter.1 hτ).1)] at h
  have hprodA : ∏ 𝔭 ∈ K, 𝔭 ∣ Ideal.span {a} :=
    Finset.prod_primes_dvd _ (fun 𝔭 h => (hmem 𝔭 h).2)
      fun 𝔭 h => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem 𝔭 h).1)
  have hnorm : (P : ℕ) ^ s.card ∣ (Algebra.norm ℤ a).natAbs := by
    rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Ideal.absNorm_span_singleton]
    refine (Finset.prod_dvd_prod_of_dvd _ _ hdivAux).trans ?_
    rw [← map_prod]
    exact map_dvd Ideal.absNorm hprodA
  have hNeA : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  exact ((padicValInt_dvd_iff s.card _).1
      (Int.natCast_dvd.2 (by simpa using hnorm))).resolve_left hNeA

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

/-- 改写后证明判别式的归属条件。 -/
private lemma isDedekindDomainDvdDiscr (P : Nat.Primes) :
    ((P : ℕ) : ℤ) ^ (∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)) ∣ discr 𝔽 := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hSpanEq
  have hp0 : p ≠ ⊥ := by simpa [hSpanEq] using P.2.ne_zero
  have hIsMaxEqIdeal : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hmem : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsPrime ∧ q.LiesOver p :=
    fun q hq => (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  have hNeA : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ≠ ⊥ := fun q hq => by
    obtain ⟨_, _⟩ := hmem q hq
    exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 q
  have hmax : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsMaximal := fun q hq =>
    (hmem q hq).1.isMaximal (hNeA q hq)
  have hdvd : ∏ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ^ (q.ramificationIdx ℤ - 1) ∣
      differentIdeal ℤ (𝓞 𝔽) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have := hmax a ha
      have := hmax b hb
      exact (Ideal.isCoprime_of_isMaximal hab).pow
    · intro q hq
      obtain ⟨_, _⟩ := hmem q hq
      refine pow_sub_one_dvd_differentIdeal ℤ q _ hp0 ?_
      rw [Ideal.dvd_iff_le, ← Ideal.ramificationIdx'_eq_ramificationIdx p q hp0]
      exact Ideal.le_pow_ramificationIdx'
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [NumberField.absNorm_differentIdeal 𝔽 (𝓞 𝔽), map_prod] at hnorm
  rw [Finset.prod_congr rfl (g := fun q => (P : ℕ) ^ (q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)))
    (fun q hq => by
      obtain ⟨_, hlo⟩ := hmem q hq
      have : q.LiesOver (Ideal.span {(((P : ℕ) : ℕ) : ℤ)}) := hlo
      rw [map_pow, ← Ideal.pow_inertiaDeg (P : ℕ) q, ← pow_mul]),
    Finset.prod_pow_eq_pow_sum] at hnorm
  exact_mod_cast Int.natCast_dvd.mpr hnorm

/-- 以 2 * padicValInt P (discr 𝔽) 为上界。 -/
theorem isDedekindDomainLePadicValInt (P : Nat.Primes) :
    ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ) ≤
          2 * padicValInt P (discr 𝔽) := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hSpanEq
  have hp0 : p ≠ ⊥ := by simpa [hSpanEq] using P.2.ne_zero
  have hIsMaxEqIdeal : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hpS : p.map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hvalAux : ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1) ≤ padicValInt P (discr 𝔽) := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact ((padicValInt_dvd_iff _ _).mp (isDedekindDomainDvdDiscr P)).resolve_left
      (NumberField.discr_ne_zero 𝔽)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) ((Finset.mul_sum _ _ _).symm.le.trans
    (Nat.mul_le_mul_left 2 hvalAux))
  have : q.LiesOver p := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq).2
  have he : q.ramificationIdx ℤ ≠ 0 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count p q hpS]
    exact (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)).ne'
  generalize q.ramificationIdx ℤ = e at *
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.zero_le (k * q.inertiaDeg ℤ)]

end Arithmetic.AllDegreesForm

end
end

/- P.M03921 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem isPrimeMemQ (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)) :
    q.IsPrime ∧ q.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ∧ ((P : ℕ) : 𝓞 𝔽) ∈ q := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hp0 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simp [P.2.ne_zero]
  obtain ⟨hpr, hlo⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  refine ⟨hpr, hlo, ?_⟩
  have h : ((P : ℕ) : ℤ) ∈ q.under ℤ := by
    rw [← Ideal.over_def q (Ideal.span {((P : ℕ) : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  simpa using h

/-- 改写后证明 ((P : ℕ) : 𝓞 𝔽) ∉ q ^ 2。 -/
private theorem powNotMem_2 (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) : ((P : ℕ) : 𝓞 𝔽) ∉ q ^ 2 := by
  obtain ⟨hpr, hlo, hP⟩ := isPrimeMemQ P hq
  have hS : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) =
      Ideal.span {((P : ℕ) : 𝓞 𝔽)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hS0 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := by
    rw [hS]
    simp [P.2.ne_zero]
  have hq0Aux : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  intro hsq
  have hdvd : q ^ 2 ∣ (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) := by
    rw [hS, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hsq
  have h2 := le_emultiplicity_of_pow_dvd hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hq0Aux hpr).irreducible hS0,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ q hS0,
        he] at h2
  norm_num at h2

/-- 选取 s 使 s.card = q.inertiaDeg ℤ。 -/
private theorem cardEqInertiaDeg (lift : NumFieldPrimesCond_3) (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) :
    ∃ s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P), s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s,
        RingHom.ker (Pair.rkBd ⟨P, τ⟩) = q := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hsq := powNotMem_2 P hq he
  obtain ⟨hpr, hlo, hP⟩ := isPrimeMemQ P hq
  have hq0Aux : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  have : q.IsMaximal := hpr.isMaximal hq0Aux
  let : Field (𝓞 𝔽 ⧸ q) := Ideal.Quotient.field q
  have : CharP (𝓞 𝔽 ⧸ q) P := by
    refine (CharP.charP_iff_prime_eq_zero P.2).mpr ?_
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hP
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ q) := ZMod.algebra _ _
  have : Module.Finite (ZMod P) (𝓞 𝔽 ⧸ q) := Module.Finite.of_finite
  have hf : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ q) = q.inertiaDeg ℤ := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ q)
    have h2 := Ideal.pow_inertiaDeg (P : ℕ) q
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h1, Nat.card_zmod] at h2
    exact Nat.pow_right_injective P.2.two_le h2.symm
  let ψ : (𝓞 𝔽 ⧸ q →ₐ[ZMod P] AlgClosZMod P) → (𝓞 𝔽 →+* AlgClosZMod P) := fun φ =>
    (φ : 𝓞 𝔽 ⧸ q →+* AlgClosZMod P).comp (Ideal.Quotient.mk q)
  have hkerAux : ∀ φ, RingHom.ker (ψ φ) = q := by
    intro φ
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot (φ : 𝓞 𝔽 ⧸ q →+* AlgClosZMod P)).mp
        (RingHom.injective _),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hψ : Function.Injective ψ := by
    intro φ₁ φ₂ h
    refine AlgHom.toRingHom_injective (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h y
  have hlift : ∀ φ, ∃ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, Pair.rkBd ⟨P, τ⟩ = ψ φ := fun φ =>
    lift 𝔽 P (ψ φ) (by rw [hkerAux]; exact hsq)
  choose t ht using hlift
  have hInjectiveEq_9 : Function.Injective t := fun φ₁ φ₂ h => hψ (by rw [← ht, ← ht, h])
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hInjectiveEq_9, Finset.card_univ, AlgHom.card, hf]
  · intro τ hτ
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hτ
    rw [ht, hkerAux]

/-- 构造满足理想条件的 s。 -/
theorem isDedekindDomainLeCard (lift : NumFieldPrimesCond_3) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P),
      ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
        (if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) ≤ s.card := by
  classical
  let S := (IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)).filter
    (fun q => q.ramificationIdx ℤ = 1)
  have key : ∀ q ∈ S, ∃ s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P),
      s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s, RingHom.ker (Pair.rkBd ⟨P, τ⟩) = q := fun q hq =>
    cardEqInertiaDeg lift P (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  choose F hF using key
  refine ⟨S.attach.biUnion fun q => F q.1 q.2, ?_⟩
  rw [Finset.card_biUnion, ← Finset.sum_filter, ← Finset.sum_attach S]
  · exact le_of_eq (Finset.sum_congr rfl fun q _ => (hF q.1 q.2).1.symm)
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun τ h1 h2 => hab (Subtype.ext ?_)
    rw [← (hF a.1 a.2).2 τ h1, (hF b.1 b.2).2 τ h2]

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

/-- 构造满足判别式条件的 s。 -/
theorem finrankLeCard_6 (lift : NumFieldPrimesCond_3) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P), finrank ℚ 𝔽 ≤ s.card + 2 * padicValInt P (discr 𝔽) := by
  classical
  obtain ⟨s, hs⟩ := isDedekindDomainLeCard (𝔽 := 𝔽) lift P
  refine ⟨s, ?_⟩
  have hr := isDedekindDomainLePadicValInt (𝔽 := 𝔽) P
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hp
  have hprime : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hp0 : p ≠ ⊥ := by
    rw [hp, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast P.2.ne_zero
  have : p.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have : p.IsMaximal := this.isMaximal hp0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 𝔽)
  rw [RingOfIntegers.rank] at hsum
  rw [← hsum]
  have hsub : ∑ q : p.primesOver (𝓞 𝔽), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ := by
    rw [Finset.sum_subtype (IsDedekindDomain.primesOverFinset p (𝓞 𝔽))
      (fun q => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽))]
  rw [hsub]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ
      ≤ ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
          ((if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) +
            (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        split_ifs with h
        · simp [h]
        · simp
    _ = _ := Finset.sum_add_distrib
    _ ≤ s.card + 2 * padicValInt P (discr 𝔽) := Nat.add_le_add hs hr

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial

theorem primeLift : SubCondCond_2 := fun prime lift _ _ _ =>
  ⟨fun P s => cardLeFinrank_6 P s, fun P => finrankLeCard_6 lift P,
    fun P a s ha hs => cardLePadicValInt prime P a s ha hs⟩

end Arithmetic.AllDegreesForm

end
end

/- P.M17923 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

namespace StableProdCongrApplyTheory

section wordAux_7
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem arithmeticActionEq_70 [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    arAct W (matZ R (matrixAux_109 n t)) y = fun p => arAct W (matZ R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [arEqSum, arEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [matZ, matrixAux_109, Ne.symm hc]) (by simp)]
  simp [matZ, matrixAux_109]

theorem selAux (f : κ → ι) : matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, selA, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem prodCongrEq (e : ι ≃ κ) : matrixAux_109 n (reindexMat ℤ e) = reindexMat ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, reindexMat, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end wordAux_7

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem matrixOfApplyEq_2 (t : Matrix κ ι ℤ) : funcGtCardEq b (matZ 𝔽 t) = matZ ℚ (matrixAux_109 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [funcGtCardEq, matZ, Matrix.of_apply, Matrix.map_apply, matrixAux_109]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem sel2 (R : Type) [CommRing R] (f : κ → ι) : matZ R (selA ℤ f) = selA R f := mulLin2 (Int.castRingHom R) f

theorem applyCastEq (R : Type) [CommRing R] (e : ι ≃ κ) : matZ R (reindexMat ℤ e) = reindexMat R e := by
  funext k i; simp [matZ, reindexMat, apply_ite (Int.cast : ℤ → R)]

theorem selEq_3 (f : κ → ι) : funcGtCardEq b (selA 𝔽 f) = selA ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← sel2, matrixOfApplyEq_2, selAux, sel2]

end Regular

section Stable
variable {A : AGG} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FMS.{0} 𝔽} (st : BasisBddLatticeHomSubActData b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem directSumSubmodsEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') =
      AGG.reindexSp (Equiv.sumProdDistrib ι κ n).symm (AGG.dirSp (st.e ι S) (st.e κ S')) := by
  have h : (S.directSum S' : N.Sub (ι ⊕ κ)) = S.comap (selA 𝔽 Sum.inl) ⊓ S'.comap (selA 𝔽 Sum.inr) :=
    SMS.Sub.aEqB fun x => by
      simp only [SMS.Sub.dirIffInl, SMS.Sub.iffIff, SMS.Sub.sysActIff, arAct7]; rfl
  rw [h, map_inf, st.comap, st.comap, selEq_3, selEq_3]
  refine SMS.Sub.aEqB fun x => ?_
  simp only [SMS.Sub.iffIff, SMS.Sub.sysActIff, arAct7, MatCalculus.iffSub, SMS.Sub.dirIffInl]
  rfl

end Stable

theorem equivEq_11 {A : AGG} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.globalDefect (projLeftMat (ι × n) (κ × n)) (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) = A.globalDefect (matrixAux_109 n (projLeftMat ι κ)) X := by
  have h : (matrixAux_109 n (projLeftMat ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      projLeftMat (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixAux_109, projLeftMat, eq_comm]
    · simp [matrixAux_109, projLeftMat]
  rw [← h]
  exact WordComm.submatId10 _ _ _ _

section NumHt
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem leAntisymmSupLeEq_3 [Nonempty n] (g : Matrix κ ι ℤ) : maxAbs (matrixAux_109 n g) = maxAbs g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixAux_109, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixAux_109 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixAux_109]

omit [Fintype κ] in
theorem mulVecEq_3 (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixAux_109 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixAux_109, ite_mul]

omit [Fintype κ] in
theorem injectiveMulVec_6 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_109 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← mulVecEq_3, ← mulVecEq_3, h]
  exact congrFun (hg h') i

/-- 求出 logCost (matrixAux_109 n g) 的等价表达式。 -/
theorem cardEq_50 (g : Matrix κ ι ℤ) : logCost (matrixAux_109 n g) = Fintype.card n * logCost g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixAux_109 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixAux_109]
    · intro i h
      simp_all [matrixAux_109]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixAux_109]
    · intro i _
      rfl
  unfold logCost
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end NumHt

section LamInsertRangeParData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumFieldPrimesPlaceDegData A 𝔽} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include parAux_2

theorem summRankNe (d : ArakDeg A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.StepGen S) : B.globalReal t S ≠ ∞ := by
  have h := d.summable (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) (parAux_2.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.globalReal (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) = finrank ℚ 𝔽 * B.globalReal t S := by
    simp only [AGG.globalReal, ← parAux_2.tau, NumFieldPrimesPlaceDegData.globalReal, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end LamInsertRangeParData

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def matrixAux_597 (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem reprEq_3 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem matrixOfApplyEq {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardEq b (mvPolyFractionRing g) = matZ ℚ (matrixAux_597 ω g) := by
  funext k i
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, matrixAux_597, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    reprEq_3 ω hb]

omit [NumberField 𝔽] in
theorem matrixEqRepr_2 (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixAux_597 ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hvAux : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hvAux] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, matrixAux_597]

omit [NumberField 𝔽] in
theorem injectiveMatrix_16 {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_597 ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← matrixEqRepr_2, ← matrixEqRepr_2, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem cardBd11 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    logCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold logCost
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem valueNonneg_84 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem valueNonneg_48 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ logRootDiscr 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

end Bounds

section Main
variable {A : AGG} (d : ArakDeg A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumFieldPrimesPlaceDegData A 𝔽} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω) (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B)

theorem finrankStrictBound_4 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

end Main

end StableProdCongrApplyTheory

end Arithmetic.AllDegreesForm
end
end

/- P.M24180 -/
section
open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

def logFinrank_6 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def InfinitePlaceDiscrCond {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def NumFieldFractionalIdealCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), InfinitePlaceDiscrCond x ε I ∧ InfinitePlaceDiscrCond x ε I'

def NormedAddCommGroupInnerProduct_5 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def ReprExpCond {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def NumFieldBasisCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e

section Laws
variable {A : AGG} {F : Type} [Field F] [NumberField F]

structure BasisFinrankSubMixedEmbeddingData {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : NumFieldPrimesPlaceDegData A F) extends NumFieldBasisFinrankActData_2 (ω := ω) B where
  pow : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  hGrpOverEq_5 : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.grpOver ℓ S) = A.realize ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (funcGtCardEq ω t)

namespace NumFieldPrimesPlaceDegData
variable (B : NumFieldPrimesPlaceDegData A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def relGrpOver_4 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.grpOver ℓ (S.map (mvPolyFractionRing t))) (B.op ℓ t (B.grpOver ℓ S))
def IsStable (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end NumFieldPrimesPlaceDegData

structure RelMatrixSubMixedEmbeddingData (B : NumFieldPrimesPlaceDegData A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  hMulEq_2 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.IsStable ℓ n → B.grpPrimes ℓ (S.map (mvPolyFractionRing t) : B.M.Sub ι) n = B.grpPrimes ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.IsFinGenerated y → B.IsStable ℓ ((B.pl ℓ).isUnitIffEval y)

def MatrixSubCond_2 {d : ArakDeg A} {B : NumFieldPrimesPlaceDegData A F} (dg : NumFieldDegSubDegData d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.StepGen S →
    0 ≤ c → (∀ k i, varLocalHeight (t k i) ≤ c) → (∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (mvPolyFractionRing t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal ≤ FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEnt (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def NumFieldCond_23 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F], IsFrobeniusRankInvariant A →
  ∃ (B : NumFieldPrimesPlaceDegData A F) (dg : NumFieldDegSubDegData d B), RelMatrixSubMixedEmbeddingData B ∧ MatrixSubCond_2 dg

def ClosedCondSubCondCond : Prop := NormedAddCommGroupInnerProduct_11 → NormedAddCommGroupInnerProduct_12 → NormedAddCommGroupInnerProduct_10 → MatrixCastCond_3 →
  NormedAddCommGroupInnerProduct_5
def NumFieldBasisCond_6 : Prop := NumFieldFractionalIdealCond_4 → NormedAddCommGroupInnerProduct_5 → NumFieldBasisCond_7
def NumFieldBasisCond : Prop := ClosedCond_3 → ClosedSubgroupEquivCond → NumFieldBasisCond_5 fun {A} {𝔽} _ _ {ω} E => E.SubCond_3 →
  (E.PrimesSubCond_9 fun _ _ _ => True) → E.PairSubCond → E.PairSubCond_2 → E.PrimesMatrixCond_9 →
  ∃ B : NumFieldPrimesPlaceDegData A 𝔽, Nonempty (BasisFinrankSubMixedEmbeddingData (ω := ω) B)
def NumFieldBasisCond_8 : Prop := ∀ (A : AGG) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : NumFieldPrimesPlaceDegData A F), BasisFinrankSubMixedEmbeddingData (ω := ω) B → RelMatrixSubMixedEmbeddingData B
def NumFieldBasisCond_3 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : NumFieldPrimesPlaceDegData A F), ReprExpCond e → BasisFinrankSubMixedEmbeddingData (ω := ω) B → ∃ dg : NumFieldDegSubDegData d B, MatrixSubCond_2 dg

theorem frobBasis (finsuppEqAdd : NumFieldBasisCond_7) (power : ClosedCond_3) (act : ClosedSubgroupEquivCond) (midNumbers : BasisCond)
    (filterLoc : BasisCondNumFieldCond) (char : NumFieldNormFinrankCond_2) (prime : NumFieldPrimesCond_2) (unifEqRoot : SubCondCond) (equivPerm : ArithAllDegreesFormCond_48)
    (mulBd : ArithAllDegreesFormCond_43) (pderivGt : ArithAllDegreesFormCond_42) (rw : ArithAllDegreesFormCond_38) (sm2 : ArithAllDegreesFormCond_49) (powers : NumFieldBasisCond)
    (mixedEmbeddingAux : NumFieldBasisCond_8) (degree : NumFieldBasisCond_3) : NumFieldCond_23 := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := filterLoc midNumbers A.toGsGeo F ω
  have index := mulBd unifEqRoot (equivPerm char unifEqRoot)
  obtain ⟨B, ⟨parAux_2⟩⟩ := powers power act A F ω E (unifEqRoot A F ω E) (index A F ω E) (pderivGt prime index A F ω E frob)
    (rw A F ω E) (sm2 prime A F ω E)
  obtain ⟨e, he⟩ := finsuppEqAdd F
  obtain ⟨dg, torsionPoints⟩ := degree A d F ω e B he parAux_2
  exact ⟨B, dg, mixedEmbeddingAux A F ω B parAux_2, torsionPoints⟩

end Arithmetic.AllDegreesForm
end
end

/- P.M74569 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

abbrev withLpEuclidean := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)

def mvPDvdEval (x : mixedSpace F) (ε : ℝ) : F × F →+ withLpEuclidean F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel

def infinitePlaceIsReal_3 (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w :
      {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem euclideanEqInfinitePlace (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

set_option maxHeartbeats 600000 in
private theorem normAtPlaceLeEuclidean (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [euclideanEqInfinitePlace]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨w, hw⟩ : {v : InfinitePlace F // v.IsReal}))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨w, hw'⟩ : {v : InfinitePlace F // v.IsComplex}))

private theorem euclideanBound (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) :
    ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, euclideanEqInfinitePlace, euclideanEqInfinitePlace, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)

private theorem normLeWithLp (u v : euclidean.mixedSpace F) :
    ‖u‖ ≤ ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ ∧ ‖v‖ ≤
        ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v) : withLpEuclidean F)
  change _ = ‖u‖ ^ 2 + ‖v‖ ^ 2 at h
  constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ?_ <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem maxLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (a b : F) (w : InfinitePlace F) :
    max (ε * w a) (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε) ≤
        ‖mvPDvdEval F x ε (a, b)‖ := by
  simp only [mvPDvdEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine max_le ?_ ?_
  · calc ε * w a = normAtPlace w (ε • mixedEmbedding F a) := by
          rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos hε]
      _ ≤ ‖(euclidean.toMixed F).symm (ε • mixedEmbedding F a)‖ := normAtPlaceLeEuclidean _ w
      _ ≤ _ := (normLeWithLp _ _).1
  · calc normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε
          = normAtPlace w (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a)) := by
          rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
      _ ≤ ‖(euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))‖ :=
          normAtPlaceLeEuclidean _ w
      _ ≤ _ := (normLeWithLp _ _).2

private theorem withLpBound {u v u' v' : euclidean.mixedSpace F} {h : ℝ} (hh : 0 ≤ h)
    (hu : ‖u'‖ ≤ h * ‖u‖) (hvAux : ‖v'‖ ≤ h * ‖v‖) :
    ‖(WithLp.toLp 2 (u', v') : withLpEuclidean F)‖ ≤ h * ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u', v')),
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v))]
  change ‖u'‖ ^ 2 + ‖v'‖ ^ 2 ≤ h ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  rw [mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) (pow_le_pow_left₀ (norm_nonneg _) hvAux 2)

/-- 给出 ‖mvPDvdEval F x ε (c * a, c * b)‖ 的上界。 -/
theorem normLeHouse_4 (x : mixedSpace F) (ε : ℝ) (c a b : F) :
    ‖mvPDvdEval F x ε (c * a, c * b)‖ ≤ house c * ‖mvPDvdEval F x ε (a, b)‖ := by
  have hc : ∀ w, normAtPlace w (mixedEmbedding F c) ≤ house c := fun w => by
    rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house c _
  simp only [mvPDvdEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul]
  refine withLpBound (house_nonneg c) ?_ ?_
  · rw [← mul_smul_comm]
    exact euclideanBound _ _ (house_nonneg c) hc
  · rw [mul_left_comm x, ← mul_add, ← mul_smul_comm]
    exact euclideanBound _ _ (house_nonneg c) hc

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

theorem mixedEmbeddingEqTrace (a b : F) :
    infinitePlaceIsReal_3 F (mixedEmbedding F a) (mixedEmbedding F b) =
        ((Algebra.trace ℚ F (a * b) : ℚ) : ℝ) := by
  rw [traceEqInfinitePlace, InfinitePlace.sum_eq_sum_add_sum, infinitePlaceIsReal_3]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [InfinitePlace.mult_isReal, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal,
      ← InfinitePlace.embedding_of_isReal_apply w.2 (a * b), map_mul, Complex.ofReal_re]
    push_cast
    ring
  · rw [InfinitePlace.mult_isComplex, mixedEmbedding_apply_isComplex,
        mixedEmbedding_apply_isComplex, map_mul]
    push_cast
    ring

private def mixedSpaceAux_3 (u : mixedSpace F) : mixedSpace F →ₗ[ℝ] ℝ where
  toFun := infinitePlaceIsReal_3 F u
  map_add' v v' := by
    simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
      Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply,
      Finset.mul_sum, mul_add, Complex.real_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · ring
    · rw [mul_left_comm, Complex.re_ofReal_mul]
      ring

private theorem subEq_166 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u - u') v = infinitePlaceIsReal_3 F u v - infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Complex.sub_re, mul_sub,
    Finset.sum_sub_distrib]
  ring

private theorem zEqZero_5 (z : mixedSpace F) (h : ∀ v, infinitePlaceIsReal_3 F z v = 0) : z = 0 := by
  have hz := h (fun w => z.1 w, fun w => (starRingEnd ℂ) (z.2 w))
  simp only [infinitePlaceIsReal_3, Complex.mul_conj, Complex.ofReal_re] at hz
  have h1 : ∀ w ∈ Finset.univ, 0 ≤ z.1 w * z.1 w := fun w _ => mul_self_nonneg _
  have h2 : ∀ w ∈ Finset.univ, 0 ≤ 2 * Complex.normSq (z.2 w) := fun w _ =>
    mul_nonneg zero_le_two (Complex.normSq_nonneg _)
  obtain ⟨hr, hc⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2)).mp hz
  rw [Finset.sum_eq_zero_iff_of_nonneg h1] at hr
  rw [Finset.sum_eq_zero_iff_of_nonneg h2] at hc
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact mul_self_eq_zero.mp (hr w (Finset.mem_univ w))
  · have := hc w (Finset.mem_univ w)
    rw [mul_eq_zero, Complex.normSq_eq_zero] at this
    exact this.resolve_left two_ne_zero

/-- 选取 α 使 mixedEmbedding F α = u。 -/
theorem mixedEmbeddingEqU (u : mixedSpace F)
    (h : ∀ b : 𝓞 F, ∃ m : ℤ, infinitePlaceIsReal_3 F u (mixedEmbedding F (b : F)) = m) :
    ∃ α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F), mixedEmbedding F α = u := by
  set ω := integralBasis F
  choose m hm using fun i => h (RingOfIntegers.basis F i)
  have hnd := traceForm_nondegenerate ℚ F
  set α : F := ∑ i, (m i : ℚ) • (Algebra.traceForm ℚ F).dualBasis hnd ω i
  have hα : ∀ j, Algebra.trace ℚ F (α * ω j) = m j := by
    intro j
    rw [← Algebra.traceForm_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left]
    rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, smul_eq_mul, mul_one]
  have hzeroA : mixedSpaceAux_3 (mixedEmbedding F α - u) = 0 := (latticeBasis F).ext fun i => by
    rw [LinearMap.zero_apply, mixedSpaceAux_3, LinearMap.coe_mk, AddHom.coe_mk, subEq_166,
      latticeBasis_apply, mixedEmbeddingEqTrace, hα, integralBasis_apply, hm i]
    push_cast
    exact sub_self _
  have hIsUnitEqMatrix_2 : mixedEmbedding F α = u := sub_eq_zero.mp <| zEqZero_5 _ fun v => by
    simpa [mixedSpaceAux_3] using LinearMap.congr_fun hzeroA v
  refine ⟨α, ?_, hIsUnitEqMatrix_2⟩
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨n, hn⟩ := h b
  rw [← hIsUnitEqMatrix_2, mixedEmbeddingEqTrace] at hn
  exact ⟨n, by rw [Algebra.traceForm_apply]; exact_mod_cast hn.symm⟩

end Arithmetic.AllDegreesForm

end
end

/- P.M77580 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def mixedSpaceAux_2 (z : mixedSpace F) : mixedSpace F :=
  (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem innerEqMixedSpace (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) =
        infinitePlaceIsReal_3 F (mixedSpaceAux_2 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [infinitePlaceIsReal_3, mixedSpaceAux_2, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem addEq_440 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u + u') v = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem addEq_528 (u v v' : mixedSpace F) :
    infinitePlaceIsReal_3 F u (v + v') = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u v' := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

private theorem mulEq_829 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F (c • u) v = c * infinitePlaceIsReal_3 F u v := by
  simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem mulEq_427 (u x v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (x * v) = infinitePlaceIsReal_3 F (x * u) v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem injectiveMixedSpace : Function.Injective (mixedSpaceAux_2 (F := F)) := by
  intro z z' h
  simp only [mixedSpaceAux_2, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj₀ two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem mulCommEq (u v : mixedSpace F) : infinitePlaceIsReal_3 F u v = infinitePlaceIsReal_3 F v u := by
  simp only [infinitePlaceIsReal_3, mul_comm]

private theorem valueEqZero_698 (u : mixedSpace F) : infinitePlaceIsReal_3 F u 0 = 0 := by
  simp [infinitePlaceIsReal_3]

private theorem normEqInfinitePlace_4 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem euclideanLeNorm (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (mixedSpaceAux_2 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [normEqInfinitePlace_4, normEqInfinitePlace_4 z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [mixedSpaceAux_2, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
private theorem mulEq_660 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (c • v) = c * infinitePlaceIsReal_3 F u v := by
  rw [mulCommEq, mulEq_829, mulCommEq]

/-- 选取 a 使 (a ≠ 0 ∨ b ≠ 0)。 -/
theorem fractionalIdealLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε)
    (y : withLpEuclidean F) (hy : y ≠ 0)
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (Submodule.span ℤ
        (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖mvPDvdEval F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := mixedSpaceAux_2 (e y₁)
  set q := mixedSpaceAux_2 (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (mvPDvdEval F x ε (a, b)) =
      infinitePlaceIsReal_3 F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + infinitePlaceIsReal_3 F (ε⁻¹ • q)
          (mixedEmbedding F b) := by
    intro a b
    have hs : mvPDvdEval F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, innerEqMixedSpace, innerEqMixedSpace]
    change infinitePlaceIsReal_3 F p _ + infinitePlaceIsReal_3 F q _ = _
    simp only [addEq_440, addEq_528, mulEq_829, mulEq_660]
    rw [mulEq_427 q x]
    ring
  have hmem : ∀ a b : 𝓞 F, mvPDvdEval F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := mixedEmbeddingEqU (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  obtain ⟨β, hβ, integerAux_18⟩ := mixedEmbeddingEqU (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [integerAux_18, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have hsizeAux_3 : mvPDvdEval F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : mvPDvdEval F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coeToSubmodule.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coeToSubmodule.mpr hα)), β,
      hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have hq0Aux : q = mixedSpaceAux_2 (e 0) := by simp [hq, hα0, mixedSpaceAux_2]; rfl
    have hp0 : p = mixedSpaceAux_2 (e 0) := by simp [hp, hα0, h2, mixedSpaceAux_2]; rfl
    have hy1 : y₁ = 0 := e.injective (injectiveMixedSpace hp0)
    have hy2 : y₂ = 0 := e.injective (injectiveMixedSpace hq0Aux)
    apply hy
    have hyyAux : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [hyyAux, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hsizeAux_3, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := euclideanLeNorm y₁
    have h2 := euclideanLeNorm y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]

end Arithmetic.AllDegreesForm
end
end

/- P.M15145 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def mixedSpaceAux_4 (x : mixedSpace F) (ε : ℝ) :
    mixedSpace F × mixedSpace F →ₗ[ℝ] withLpEuclidean F where
  toFun q := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • q.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (q.2 + x * q.1)))
  map_add' q r := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add, map_add]
      abel
  map_smul' c q := by
    rw [← WithLp.toLp_smul]
    congr 1
    ext1
    · simp [smul_comm c ε]
    · simp [smul_add, smul_comm c ε⁻¹]

private theorem injectiveMixedSpace_2 (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (mixedSpaceAux_4 x ε) := by
  intro q r h
  have h' := congrArg WithLp.ofLp h
  simp only [mixedSpaceAux_4, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq] at h'
  obtain ⟨h1, h2⟩ := h'
  have h1Impl : q.1 = r.1 := smul_right_injective _ hε h1
  have h2' : q.2 + x * q.1 = r.2 + x * r.1 := smul_right_injective _ (inv_ne_zero hε) h2
  rw [h1Impl] at h2'
  exact Prod.ext h1Impl (add_right_cancel h2')

private theorem submodIff_53 {N M : Type*} [AddCommGroup N] [AddCommGroup M] {ι : Type*}
    (v : Basis ι ℤ N) (Ψ : N →+ M) (z : M) :
    z ∈ Submodule.span ℤ (Set.range fun i => Ψ (v i)) ↔ ∃ p, Ψ p = z := by
  have h : (Set.range fun i => Ψ (v i)) = Ψ.toIntLinearMap '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
  rfl

private def addMonoidHomProdMap : 𝓞 F × 𝓞 F →+ F × F :=
  AddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom (algebraMap (𝓞 F) F).toAddMonoidHom

/-- 改写后证明LinearIndependent的等式。 -/
theorem linearIndependentEqBot (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) {ι : Type}
    (v : Basis ι ℤ (𝓞 F × 𝓞 F)) :
    LinearIndependent ℝ fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F)) := by
  have : Finite ι := Module.Finite.finite_basis v
  have : Fintype ι := Fintype.ofFinite ι
  let Φ : 𝓞 F × 𝓞 F →+ mixedSpace F × mixedSpace F :=
    AddMonoidHom.prodMap (mixedEmbedding F).toAddMonoidHom
        (mixedEmbedding F).toAddMonoidHom |>.comp addMonoidHomProdMap
  have hw : LinearIndependent ℝ fun i => Φ (v i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · have hZImpl : ∀ p, Φ p ∈ Submodule.span ℝ (Set.range fun i => Φ (v i)) := fun p =>
        Submodule.span_le_restrictScalars ℤ ℝ _ ((submodIff_53 v Φ _).mpr ⟨p, rfl⟩)
      let B := (latticeBasis F).prod (latticeBasis F)
      rw [← B.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases j with j | j
      · have hj : B (Sum.inl j) = Φ (RingOfIntegers.basis F j, 0) := by
          simp [B, Φ, addMonoidHomProdMap, integralBasis_apply]
        rw [hj]
        exact hZImpl _
      · have hj : B (Sum.inr j) = Φ (0, RingOfIntegers.basis F j) := by
          simp [B, Φ, addMonoidHomProdMap, integralBasis_apply]
        rw [hj]
        exact hZImpl _
    · rw [← Module.finrank_eq_card_basis v, Module.finrank_prod, Module.finrank_prod,
        RingOfIntegers.rank, mixedEmbedding.finrank]
  exact hw.map' (mixedSpaceAux_4 x ε) (LinearMap.ker_eq_bot.mpr (injectiveMixedSpace_2 x hε))

theorem submodIff_33 (x : mixedSpace F) (ε : ℝ) {ι : Type} (v : Basis ι ℤ (𝓞 F × 𝓞 F))
    (z : withLpEuclidean F) :
    z ∈ Submodule.span ℤ (Set.range fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F))) ↔
      ∃ p : 𝓞 F × 𝓞 F, mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) = z :=
  submodIff_53 v ((mvPDvdEval F x ε).comp addMonoidHomProdMap) z

end Arithmetic.AllDegreesForm
end
end

/- P.M59846 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

/-- 逐步推得绝对范数的比较关系。 -/
theorem oneLeDiscr {x : mixedSpace F} {ε : ℝ} {I : FractionalIdeal (𝓞 F)⁰ F} (hε : 0 < ε)
    (h : InfinitePlaceDiscrCond x ε I) {a b : F} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ 6 / (√|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)) ^ (finrank ℚ F : ℝ)⁻¹ * ‖mvPDvdEval F x
        ε (a, b)‖ := by
  have hI : I ≠ 0 := by
    rintro rfl
    rcases hab with h0 | h0
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 ha)
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 hb)
  have hN : (0 : ℝ) < (FractionalIdeal.absNorm I : ℚ) := by
    have h1 : (FractionalIdeal.absNorm I : ℚ) ≠ 0 :=
        fun h0 => hI (FractionalIdeal.absNorm_eq_zero_iff.1 h0)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h1)
  have hD : (0 : ℝ) < √|(discr F : ℝ)| :=
      Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero F))
  set s := √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) with hs_defImpl
  have hs : 0 < s := mul_pos hD hN
  obtain ⟨w, hw⟩ := h a ha b hb hab
  set M := max (ε * w a) (mixedEmbedding.normAtPlace w
      (mixedEmbedding F b + x * mixedEmbedding F a) / ε)
  have hM : M ≤ ‖mvPDvdEval F x ε (a, b)‖ := maxLeNorm x hε a b w
  have hM0Aux : 0 ≤ M := le_max_of_le_left (mul_nonneg hε.le (apply_nonneg _ _))
  have hd : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have oneLeExpExp : s ^ (finrank ℚ F : ℝ)⁻¹ ≤ 6 * M := by
    calc s ^ (finrank ℚ F : ℝ)⁻¹ ≤ ((6 * M) ^ finrank ℚ F) ^ (finrank ℚ F : ℝ)⁻¹ :=
          Real.rpow_le_rpow hs.le hw (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = 6 * M := Real.pow_rpow_inv_natCast (by positivity) hd
  have hpos : 0 < s ^ (finrank ℚ F : ℝ)⁻¹ := Real.rpow_pos_of_pos hs _
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  linarith

end Arithmetic.AllDegreesForm
end
end

/- P.M04525 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

namespace BasisENNRealTheory

abbrev ComputableIrr (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def matrixFinrank_3 (ι : Type) : Matrix (ι × ComputableIrr F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def matrixFinrank_4 (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × ComputableIrr F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def matrixAux_198 {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × ComputableIrr F) (ι × ComputableIrr F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem reprEq_21 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem reprEq_17 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem reprEq_24 (x : 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem reprEq_23 (x : 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem reprEq_12 (v : 𝓞 F × 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [reprEq_24, reprEq_23, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem reprEq_9 (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : ComputableIrr F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem matrixFinrankEqOne [DecidableEq ι] : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      reprEq_21, reprEq_17, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem matrixFinrankEqOne_2 [DecidableEq ι] : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    reprEq_12, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem matrixFinrankEqMatrix (t : Matrix κ ι (𝓞 F)) :
    matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t) = matrixAux_198 e t * matrixFinrank_3 ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [matrixFinrank_3, matrixAux_198, funcGtCardEq, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, reprEq_24, reprEq_23, reprEq_9, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem matrixEq_192 (t : Matrix κ ι ℤ) : funcGtCardEq ω (matZ (𝓞 F) t) = matrixAux_109 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [funcGtCardEq, matZ, matrixAux_109, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem matrixEq_228 (t : Matrix κ ι ℤ) : matrixAux_198 e (matZ (𝓞 F) t) = matrixAux_109 (ComputableIrr F) t := by
  ext k i
  simp only [matrixAux_198, matZ, matrixAux_109, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

/-- 逐点验证 (matrixAux_198 e g).mulVec 的单射性。 -/
theorem injectiveMatrix_18 {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_198 e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : matrixAux_198 e g = matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω g) 0 0 (funcGtCardEq ω g) *
      matrixFinrank_4 ω e ι := by
    rw [matrixFinrankEqMatrix, Matrix.mul_assoc, matrixFinrankEqOne_2, Matrix.mul_one]
  have hR : Function.Injective (funcGtCardEq ω g).mulVec := StableProdCongrApplyTheory.injectiveMatrix_16 ω hg
  have hB : Function.Injective (Matrix.fromBlocks (funcGtCardEq ω g) 0 0 (funcGtCardEq ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (matrixFinrank_3 ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne] using congrArg (matrixFinrank_4 ω e κ).mulVec h
  have hC' : Function.Injective (matrixFinrank_4 ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne_2] using congrArg (matrixFinrank_3 ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem matrixExp (he : ReprExpCond e) (t : Matrix κ ι (𝓞 F)) (k : κ × ComputableIrr F) (i : ι × ComputableIrr F) :
    |(matrixAux_198 e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
end
end

/- P.M71744 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

namespace BasisENNRealTheory

private theorem comapSubmodEqSubmodSystem_2 {R : Type} [CommRing R] {M : SMS.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.comap a).directSum (X'.comap a') = SMS.Sub.comap (Matrix.fromBlocks a 0 0 a') (X.directSum X') :=
  SMS.Sub.ext fun x => by
    simp only [SMS.Sub.dirIffInl, SMS.Sub.sysActIff, arEqElim2, arEqZero, add_zero, zero_add]
    rfl

variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

def subAux_51 (S : B.M.Sub ι) : A.M.Sub (ι × ComputableIrr F) :=
  AGG.ratIm (matrixFinrank_3 ω e ι) (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S))

omit [Fintype κ] in
private theorem submodSystemEqBot_3 :
    SMS.Sub.comap (matZ ℚ (matrixFinrank_3 ω e ι)) (⊥ : A.M.Sub (ι × ComputableIrr F)) = ⊥ := by
  classical
  exact SMS.Sub.comapSmEqBot (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8])

omit [Fintype κ] in
private theorem submodSystemEq_30 (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SMS.Sub.map (matZ ℚ (matrixFinrank_3 ω e ι)) Z =
        SMS.Sub.comap (matZ ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SMS.Sub.comapSmE (by rw [← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8])
    (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8]) Z

private theorem evalDistinctEq_13 {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    AGG.dirSp (AGG.ratIm t X) (AGG.ratIm t X) =
        AGG.ratIm (Matrix.fromBlocks t 0 0 t) (AGG.dirSp X X) := by
  dsimp only [AGG.dirSp, AGG.ratIm]
  rw [MatCalculus.mat140, SMS.Sub.dirSubmodules6]

theorem subEqEvalDistinct (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (mvPolyFractionRing t) : B.M.Sub κ) =
        AGG.ratIm (matrixAux_198 e t) (subAux_51 parAux_2 e S) := by
  unfold subAux_51
  rw [parAux_2.st.map, StableProdCongrApplyTheory.matrixOfApplyEq ω parAux_2.b_eq, ← MatCalculus.evalNeE,
      ← matrixFinrankEqMatrix,
    MatCalculus.evalNeE]
  exact congrArg _ (evalDistinctEq_13 _ _)

theorem matrixEqEvalDistinct_2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (matZ F t) : B.M.Sub κ) =
        AGG.ratIm (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) := by
  have h : (matZ F t : Matrix κ ι F) = mvPolyFractionRing (matZ (𝓞 F) t) := by ext; simp [mvPolyFractionRing, matZ]
  rw [h, subEqEvalDistinct, matrixEq_228]

theorem matrixEqProdCongr (f : ι ≃ κ) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (reindexMat F f) : B.M.Sub κ) =
      AGG.reindexSp (f.prodCongr (Equiv.refl (ComputableIrr F))) (subAux_51 parAux_2 e S) := by
  rw [← StableProdCongrApplyTheory.applyCastEq, matrixEqEvalDistinct_2, StableProdCongrApplyTheory.prodCongrEq, AGG.ratIm,
    StableProdCongrApplyTheory.applyCastEq]

/-- 逐步推得subAux_51的等式。 -/
theorem comapSubmodEqSubmodSystem (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    subAux_51 parAux_2 e (S.comap (matZ F t) : B.M.Sub ι) =
      SMS.Sub.comap (matZ ℚ (matrixAux_109 (ComputableIrr F) t)) (subAux_51 parAux_2 e S) := by
  classical
  have hV := matrixFinrankEqMatrix ω e (matZ (𝓞 F) t)
  rw [matrixEq_192, matrixEq_228] at hV
  have hN : Matrix.fromBlocks (matrixAux_109 (Fin (finrank ℚ F)) t) 0 0 (matrixAux_109 (Fin (finrank ℚ F)) t) *
      matrixFinrank_4 ω e ι = matrixFinrank_4 ω e κ * matrixAux_109 (ComputableIrr F) t := by
    calc _ = matrixFinrank_4 ω e κ * (matrixFinrank_3 ω e κ * Matrix.fromBlocks
          (matrixAux_109 (Fin (finrank ℚ F)) t) 0 0
            (matrixAux_109 (Fin (finrank ℚ F)) t)) * matrixFinrank_4 ω e ι := by
          rw [← Matrix.mul_assoc, matrixFinrankEqOne, Matrix.one_mul]
      _ = matrixFinrank_4 ω e κ * matrixAux_109 (ComputableIrr F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, matrixFinrankEqOne_2,
              Matrix.mul_one]
  unfold subAux_51
  dsimp only [AGG.dirSp, AGG.ratIm]
  rw [parAux_2.st.comap, StableProdCongrApplyTheory.matrixOfApplyEq_2, comapSubmodEqSubmodSystem_2, ← MatCalculus.mat140,
      submodSystemEq_30,
    submodSystemEq_30, SMS.Sub.comapEqV, SMS.Sub.comapEqV, ← MatCalculus.cast3, ← MatCalculus.cast3, hN]

theorem submodSystemEqMatrix (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) =
      AGG.restrictedKernel (matrixAux_198 e t) (subAux_51 parAux_2 e S) := by
  have hX : parAux_2.st.e ι (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) =
      AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S) := by
    rw [map_inf, parAux_2.st.comap, map_bot, StableProdCongrApplyTheory.matrixOfApplyEq ω parAux_2.b_eq]
    rfl
  have hZImpl : AGG.dirSp (AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S))
      (AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S)) =
      AGG.restrictedKernel (matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t))
        (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S)) := by
    dsimp only [AGG.dirSp, AGG.restrictedKernel]
    rw [MatCalculus.cast3, ← SMS.Sub.comapEqV, submodSystemEqBot_3,
      MatCalculus.mat140, MatCalculus.dirEqComap2]
  unfold subAux_51
  rw [hX, hZImpl, matrixFinrankEqMatrix, MatCalculus.evalNe4]

theorem finrankEq_10 (S : B.M.Sub ι) : FMS.rank (subAux_51 parAux_2 e S) =
    2 * (finrank ℚ F : ℝ) * FMS.rank S := by
  have h := FMS.rankMapKer (matZ ℚ (matrixFinrank_3 ω e ι)) (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S))
  rw [submodSystemEqBot_3, inf_bot_eq, FMS.rank_bot, add_zero, FMS.rank_directSum, parAux_2.st.logAbs,
    Fintype.card_fin] at h
  rw [subAux_51, AGG.ratIm, ← h]
  ring

theorem wordAux_2 {S : B.M.Sub ι} (hS : B.StepGen S) : A.StepGen (subAux_51 parAux_2 e S) :=
  AGG.sub16 _ (AGG.smsSubmodules (parAux_2.word ι S hS) (parAux_2.word ι S hS))

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
end
end

/- P.M72821 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

namespace BasisENNRealTheory

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']

private theorem arithmeticActionEq_95 (f : ι → ι') (y : ι' × ComputableIrr F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arAct W (matZ ℚ (matrixFinrank_4 ω e ι')) y (Sum.inl (f a.1, a.2)) =
      arAct W (matZ ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [arEqSum, matZ, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem arithmeticActionEq_93 (f : ι → ι') (y : ι' × ComputableIrr F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arAct W (matZ ℚ (matrixFinrank_4 ω e ι')) y (Sum.inr (f a.1, a.2)) =
      arAct W (matZ ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [arEqSum, matZ, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem submodSystemEq_34 {M : SMS.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SMS.Sub.map (matZ ℚ (matrixFinrank_3 ω e ι)) Z =
        SMS.Sub.comap (matZ ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SMS.Sub.comapSmE (by rw [← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8])
    (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8]) Z

end Helpers

private theorem arithmeticActionMembership_15 {M : SMS.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => arAct M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => arAct M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [arEqSum, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem directSumSubmodsEqEquiv_2 (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    subAux_51 parAux_2 e (S.directSum S' : B.M.Sub (ι ⊕ κ)) =
      AGG.reindexSp (Equiv.sumProdDistrib ι κ (ComputableIrr F)).symm
          (AGG.dirSp (subAux_51 parAux_2 e S) (subAux_51 parAux_2 e S')) := by
  unfold subAux_51
  rw [StableProdCongrApplyTheory.directSumSubmodsEqEquiv parAux_2.st]
  dsimp only [AGG.ratIm, AGG.dirSp]
  rw [submodSystemEq_34, submodSystemEq_34, submodSystemEq_34]
  refine SMS.Sub.aEqB fun y => ?_
  rw [MatCalculus.iffSub, SMS.Sub.dirIffInl, SMS.Sub.sysActIff, SMS.Sub.sysActIff, SMS.Sub.sysActIff,
      SMS.Sub.dirIffInl,
    SMS.Sub.dirIffInl, SMS.Sub.dirIffInl, MatCalculus.iffSub, MatCalculus.iffSub, SMS.Sub.dirIffInl,
        SMS.Sub.dirIffInl]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    arithmeticActionEq_95 ω e (Sum.inl : ι → ι ⊕ κ),
        arithmeticActionEq_95 ω e (Sum.inr : κ → ι ⊕ κ),
    arithmeticActionEq_93 ω e (Sum.inl : ι → ι ⊕ κ),
        arithmeticActionEq_93 ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem actEq_8 (g : renamingGroup MAI) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (subAux_51 parAux_2 e S) := by
  unfold subAux_51
  rw [parAux_2.act, ← WordComm.app23]
  exact ((A.act.hom g).app_map _ _).symm

/-- 改写后证明subAux_51的等式。 -/
theorem submodSystemEq_25 (U : A.M.Sub Unit) : subAux_51 parAux_2 e (B.ext U) = SMS.Sub.pi fun _ :
    ComputableIrr F => U := by
  classical
  unfold subAux_51
  rw [parAux_2.zEqW]
  dsimp only [AGG.ratIm, AGG.dirSp]
  rw [submodSystemEq_34]
  refine SMS.Sub.aEqB fun y => ?_
  rw [SMS.Sub.sysActIff, SMS.Sub.dirIffInl, SMS.Sub.smsIff, SMS.Sub.smsIff, SMS.Sub.smsIff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => arAct A.M.W (matZ ℚ (matrixFinrank_4 ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : arAct A.M.W (matZ ℚ (matrixFinrank_3 ω e Unit))
        (arAct A.M.W (matZ ℚ (matrixFinrank_4 ω e Unit)) y) = y := by
      rw [arAct4, ← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8, arEqEval]
    rw [← hy]
    exact arithmeticActionMembership_15 U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => arithmeticActionMembership_15 U _ y hz (Sum.inl ((), q)),
      fun q => arithmeticActionMembership_15 U _ y hz (Sum.inr ((), q))⟩

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
end
end

/- P.M95301 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

namespace BasisENNRealTheory

variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit parAux_2 in
theorem logBound_319 (he : ReprExpCond e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, varLocalHeight (g k i) ≤ c) :
    Real.log (maxAbs (matrixAux_198 e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have hNeA : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (StableProdCongrApplyTheory.valueNonneg_84 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × ComputableIrr F) × (ι × ComputableIrr F) => (matrixAux_198 e g p.1 p.2).natAbs)
  rw [maxAbs, hp]
  rcases Nat.eq_zero_or_pos (matrixAux_198 e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (matrixExp e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (varLocalHeight (g p.1.1 p.2.1)) := by
    rw [varLocalHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

/-- 逐步推得维数的比较关系。 -/
theorem degBoundAux_9 (d : ArakDeg A) (he : ReprExpCond e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.StepGen S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, varLocalHeight (g k i) ≤ c) :
    d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (mvPolyFractionRing g) : B.M.Sub ι) = S := SMS.Sub.aEqB fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := subAux_51 parAux_2 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := wordAux_2 parAux_2 e hS
  have h := d.ratIm (matrixAux_198 e g) Y hY (injectiveMatrix_18 e hg)
  rw [← subEqEvalDistinct parAux_2 e g S] at h
  have hUnfoldE := WordComm.valNonneg29 (matrixAux_198 e g) hY
  have hlg : FMS.rank Y ≤ m * (D + D) := by
    refine (FMS.strictrank.monotone le_top).trans_eq ?_
    rw [FMS.rankmass, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (StableProdCongrApplyTheory.valueNonneg_84 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hLogNonneg : 0 ≤ Real.log (maxAbs (matrixAux_198 e g)) := Real.log_natCast_nonneg _
  have diffExp := logBound_319 e he g c hc
  have hmgAux := StableProdCongrApplyTheory.cardBd11 (matrixAux_198 e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at hmgAux
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hOneLeLogDiscr : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have hprodA : FMS.rank Y * Real.log (maxAbs (matrixAux_198 e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg diffExp hLogNonneg (by positivity)
  have hMLeD : 0 ≤ m * (D + D) := by positivity
  have hAddEqAddMul_2 : logCost (matrixAux_198 e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    hmgAux.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) hMLeD)
  have hr := StableProdCongrApplyTheory.valueNonneg_48 F
  have hr' : 0 ≤ m * (D + D) * logRootDiscr F := mul_nonneg hMLeD hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold logFinrank_2
  nlinarith

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
end
end

/- P.M66626 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard

namespace BasisENNRealTheory

variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumFieldPrimesPlaceDegData A F} (parAux_2 : NumFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

/-- 改写后证明积的等式。 -/
theorem matrixEqMul_32 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.localReal ℓ (matrixAux_198 e t) (subAux_51 parAux_2 e S) =
        2 * A.localReal ℓ (funcGtCardEq ω t) (parAux_2.st.e ι S) := by
  classical
  have hV : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := matrixFinrankEqOne ω e
  have hV' : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := matrixFinrankEqOne_2 ω e
  have hVLeK : matrixFinrank_4 ω e κ * matrixFinrank_3 ω e κ = 1 := matrixFinrankEqOne ω e
  have hPowLePowLeftEq : matZ ℚ (matrixFinrank_4 ω e ι) * matZ ℚ (matrixFinrank_3 ω e ι) = 1 := by
    rw [← MatCalculus.cast3, hV, MatCalculus.one8]
  have hMatrixFinrankEq : matZ ℚ (matrixFinrank_3 ω e ι) * matZ ℚ (matrixFinrank_4 ω e ι) = 1 := by
    rw [← MatCalculus.cast3, hV', MatCalculus.one8]
  have hMatrixFinrankEq_2 : matZ ℚ (matrixFinrank_4 ω e κ) * matZ ℚ (matrixFinrank_3 ω e κ) = 1 := by
    rw [← MatCalculus.cast3, hVLeK, MatCalculus.one8]
  have hc := matrixFinrankEqMatrix ω e t
  set Z := AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S)
  have ha := AGG.relEqEvalNe ℓ (matrixAux_198 e t) (matrixFinrank_3 ω e ι) Z
  have hb := AGG.relEqEvalNe ℓ (matrixFinrank_3 ω e κ)
      (Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t)) Z
  rw [AGG.localImInverse ℓ hV, add_zero] at ha
  rw [AGG.localImInverse ℓ hVLeK, zero_add] at hb
  have hkbAux : AGG.restrictedKernel (matrixFinrank_3 ω e κ)
      (AGG.ratIm (Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t)) Z) = ⊥ := by
    rw [AGG.restrictedKernel, SMS.Sub.comapSmEqBot hMatrixFinrankEq_2, inf_bot_eq]
  rw [hkbAux, AGG.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hc] at hb
  have hka : AGG.restrictedKernel (matrixAux_198 e t) (AGG.ratIm (matrixFinrank_3 ω e ι) Z) =
      AGG.ratIm (matrixFinrank_3 ω e ι) (AGG.restrictedKernel (matrixAux_198 e t * matrixFinrank_3 ω e ι) Z) := by
    rw [AGG.ratIm, AGG.ratIm, SMS.Sub.comapSmE hMatrixFinrankEq hPowLePowLeftEq, SMS.Sub.comapSmE hMatrixFinrankEq hPowLePowLeftEq, AGG.restrictedKernel,
        AGG.restrictedKernel,
      SMS.Sub.comapSmId3, SMS.Sub.comapEqV, MatCalculus.cast3, Matrix.mul_assoc, hMatrixFinrankEq, Matrix.mul_one]
  rw [hka, AGG.grpOver3 ℓ hV, (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, add_zero] at ha
  show A.localReal ℓ (matrixAux_198 e t) (AGG.ratIm (matrixFinrank_3 ω e ι) Z) = _
  rw [← ha, hb, AGG.localDiagonal, two_mul]

theorem matrixEqFinrank_3 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.localReal ℓ (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) = 2 * finrank ℚ F * B.localReal ℓ t S := by
  have h := matrixEqMul_32 parAux_2 e ℓ (matZ (𝓞 F) t) S
  rw [matrixEq_228, matrixEq_192, ← parAux_2.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit parAux_2 e in
theorem primesMatrix_4 (rkEqSm : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S =
        A.localReal ℓ (funcGtCardEq ω t) (rkEqSm.st.e ι S) := by
  have hp := (rkEqSm.pow ℓ).rel (B.grpOver ℓ (S.map (mvPolyFractionRing t))) (B.op ℓ t (B.grpOver ℓ S))
  rw [Fintype.card_fin, rkEqSm.hGrpOverEq_5, rkEqSm.e_op, rkEqSm.hGrpOverEq_5, rkEqSm.st.map,
      StableProdCongrApplyTheory.matrixOfApplyEq ω rkEqSm.b_eq] at hp
  exact hp

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
end
end

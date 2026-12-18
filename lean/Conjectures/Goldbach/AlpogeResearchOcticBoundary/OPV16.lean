import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.RegCanon2Lam -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace regCanon_2

theorem multiplicativeIdentity_23 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem multiplicativeIff (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem primrecSuccIdentity {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  change -(ofLex (Multiplicative.toAdd a + Multiplicative.toAdd b)).2 = _
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  simp only [primrecSucc, one_ne_zero, ↓reduceDIte]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem multiplicativeIdentity_32 {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (hg : g ≠ 0) :
    u g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -primrecSucc (u g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  have h := multiplicativeIdentity_23 (u g) ((Valuation.ne_zero_iff u).mpr hg)
  rwa [hu.1 g] at h

theorem powBoundInProof_53 {u : Valuation F Γ} (hu : PlaceImpl K u) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    u g ≤ u h ↔ primrecSucc (u h) ≤ primrecSucc (u g) := by
  have e1 := multiplicativeIdentity_32 hu hg
  have e2 := multiplicativeIdentity_32 hu hh
  constructor
  · intro h1
    rw [e1, e2, multiplicativeIff] at h1
    omega
  · intro h1
    rw [e1, e2, multiplicativeIff]
    omega

theorem algebraMapEqOne_17 {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := (octic_map_nonzero _).mpr hc
  rw [multiplicativeIdentity_32 hu h0, hu.2 c]
  rfl

theorem algebraMapLeOne_29 {u : Valuation F Γ} (hu : PlaceImpl K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [algebraMapEqOne_17 hu hc]

theorem primrecSuccIff_11 {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (hg : g ≠ 0) :
    u g < 1 ↔ 0 < primrecSucc (u g) := by
  have h2 : u 1 ≤ u g ↔ primrecSucc (u g) ≤ primrecSucc (u 1) := powBoundInProof_53 hu one_ne_zero hg
  rw [map_one, normRightCongrRight] at h2
  rw [← not_le, h2]
  omega

theorem primrecSuccIdentity_6 {u : Valuation F Γ} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    primrecSucc (u (g * h)) = primrecSucc (u g) + primrecSucc (u h) := by
  rw [map_mul, primrecSuccIdentity ((Valuation.ne_zero_iff u).mpr hg) ((Valuation.ne_zero_iff u).mpr hh)]

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def lam {x : F} (hx : Transcendental K x) : RatFunc K →ₐ[K] F :=
  RatFunc.liftAlgHom (aeval x) (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
    intro h0
    exact nonZeroDivisors.ne_zero hP
      ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))))

theorem injectiveLam {x : F} (hx : Transcendental K x) : Function.Injective (lam hx) :=
  RatFunc.liftAlgHom_injective _ (transcendental_iff_injective.mp hx)

theorem lamEqAeval_4 {x : F} (hx : Transcendental K x) (P : K[X]) :
    lam hx (algebraMap K[X] (RatFunc K) P) = aeval x P := by
  have h := RatFunc.liftAlgHom_apply_div (K := K) (aeval x)
    (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
      intro h0
      exact nonZeroDivisors.ne_zero hP
        ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero])))) P 1
  simp only [map_one, div_one] at h
  exact h

theorem lamEqX {x : F} (hx : Transcendental K x) : lam hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, lamEqAeval_4, aeval_X]

theorem lamEqAlgebraMap_4 {x : F} (hx : Transcendental K x) (c : K) :
    lam hx (RatFunc.C c) = algebraMap K F c := by
  rw [← RatFunc.algebraMap_eq_C]
  exact AlgHom.commutes _ _

theorem lamEqAeval_3 {x : F} (hx : Transcendental K x) (r : RatFunc K) :
    lam hx r = aeval x r.num / aeval x r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, lamEqAeval_4, lamEqAeval_4]

theorem aevalNeZero_41 {x : F} (hx : Transcendental K x) {P : K[X]} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  intro h0
  exact hP ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))

theorem natDegreeBound_8 (P Q W : K[X]) (hQ : Q ≠ 0) (hW : W.natDegree ≤ 1) :
    P ^ 2 + W * P * Q - X ^ 3 * Q ^ 2 ≠ 0 := by
  intro h
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 3 + 2 * Q.natDegree := by
    rw [natDegree_mul (by simp) (pow_ne_zero _ hQ), natDegree_X_pow, natDegree_pow]
  have hL : P ^ 2 + W * P * Q = X ^ 3 * Q ^ 2 := by linear_combination h
  have h2 : (P ^ 2).natDegree = 2 * P.natDegree := by rw [natDegree_pow]
  have h3 : (W * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree := by
    calc (W * P * Q).natDegree ≤ (W * P).natDegree + Q.natDegree := natDegree_mul_le
      _ ≤ W.natDegree + P.natDegree + Q.natDegree := by
          have := natDegree_mul_le (p := W) (q := P); omega
      _ ≤ _ := by omega
  rcases lt_or_ge (W * P * Q).natDegree (P ^ 2).natDegree with hlt | hgeImpl
  · have := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hL, hR, h2] at this
    omega
  · have := natDegree_add_le (P ^ 2) (W * P * Q)
    rw [hL, hR, max_eq_right hgeImpl] at this
    omega

variable {D : Derivation K F F} {α : K} {x y : F}

theorem lamNeY (hd : NumberFieldSmoothCurveCondition_2 D α x y) (r : RatFunc K) : lam hd.free r ≠ y := by
  intro hr
  have h1 : r ^ 2 + (algebraMap K (RatFunc K) α * RatFunc.X + 1) * r - RatFunc.X ^ 3 = 0 := by
    apply injectiveLam hd.free
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, AlgHom.commutes, lamEqX, hr]
    linear_combination hd.eq
  have hQ : r.denom ≠ 0 := r.denom_ne_zero
  have hQ' : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by
    simpa using hQ
  apply natDegreeBound_8 r.num r.denom (C α * X + 1) hQ (by compute_degree)
  apply (IsFractionRing.injective K[X] (RatFunc K))
  rw [← RatFunc.num_div_denom r] at h1
  field_simp at h1
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]
  simp only [RatFunc.algebraMap_eq_C] at h1 ⊢
  linear_combination h1

theorem pEqZero (hd : NumberFieldSmoothCurveCondition_2 D α x y) (a b : RatFunc K)
    (h : lam hd.free a + lam hd.free b * y = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨(map_eq_zero_iff _ (injectiveLam hd.free)).mp h, rfl⟩
  · exfalso
    apply lamNeY hd (-a / b)
    have hb' : lam hd.free b ≠ 0 := (map_ne_zero_iff _ (injectiveLam hd.free)).mpr hb
    rw [map_div₀, map_neg]
    field_simp
    linear_combination -h

theorem algebraMapNeZero_2 [CharZero K] (hd : NumberFieldSmoothCurveCondition_2 D α x y) : 2 * y + algebraMap K F α * x + 1 ≠ 0 := by
  intro h
  have := (pEqZero hd (algebraMap K (RatFunc K) α * RatFunc.X + 1) 2
    (by simp only [map_add, map_mul, AlgHom.commutes, lamEqX, map_one, map_ofNat]
        linear_combination h)).2
  exact two_ne_zero this

theorem algebraMapIdentity_8 [CharZero K] (hd : NumberFieldSmoothCurveCondition_2 D α x y) : D y = 3 * x ^ 2 - algebraMap K F α * y := by
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field] at h
  apply mul_left_cancel₀ (algebraMapNeZero_2 hd)
  push_cast at h
  linear_combination h
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem isUnitGtElim (hd : NumberFieldSmoothCurveCondition_2 D α x y) (g : F) :
    ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y := by
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [lamEqX, lamEqAlgebraMap_4]
  let S : Subalgebra K F :=
    { carrier := {g | ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a * c + b * d * RatFunc.X ^ 3,
          a * d + b * c - b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1), ?_⟩
        simp only [map_add, map_mul, map_sub, map_pow, lamEqX, hW]
        linear_combination (lam hd.free b * lam hd.free d) * hd.eq, add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
      algebraMap_mem' := fun c => ⟨algebraMap K (RatFunc K) c, 0, by simp [lamEqAlgebraMap_4]⟩ }
  have hinv : ∀ g ∈ S, g⁻¹ ∈ S := by
    rintro _ ⟨a, b, rfl⟩
    by_cases h0 : lam hd.free a + lam hd.free b * y = 0
    · rw [h0, inv_zero]
      exact ⟨0, 0, by simp⟩
    have hc : lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y ≠ 0 := by
      intro h1
      obtain ⟨h2, h3⟩ := pEqZero hd _ _ h1
      have hb : b = 0 := neg_eq_zero.mp h3
      rw [hb, zero_mul, sub_zero] at h2
      apply h0
      rw [h2, hb]
      simp
    have hN : lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) = (lam hd.free a + lam hd.free b * y) *
        (lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
          lam hd.free (-b) * y) := by
      simp only [map_sub, map_mul, map_pow, map_neg, lamEqX, hW]
      linear_combination (lam hd.free b) ^ 2 * hd.eq
    refine ⟨(a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) /
        (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      -b / (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      ?_⟩
    rw [map_div₀, map_div₀, hN, div_mul_eq_mul_div, ← add_div]
    field_simp
    rw [eq_comm, div_self]
    rwa [mul_comm y]
  have hle : K⟮x, y⟯ ≤ S.toIntermediateField hinv := by
    rw [adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨RatFunc.X, 0, by simp [lamEqX]⟩
    · exact ⟨0, 1, by simp⟩
  have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
  obtain ⟨a, b, h⟩ := hle hg
  exact ⟨a, b, h⟩

def fractionRingAlgebraMap (r : RatFunc K) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (derivative r.num) * algebraMap K[X] (RatFunc K) r.denom -
    algebraMap K[X] (RatFunc K) r.num * algebraMap K[X] (RatFunc K) (derivative r.denom)) /
    algebraMap K[X] (RatFunc K) r.denom ^ 2

theorem lamIdentity_121 {x : F} (hx : Transcendental K x) (D : Derivation K F F) (r : RatFunc K) :
    D (lam hx r) = lam hx (fractionRingAlgebraMap r) * D x := by
  have hQ : aeval x r.denom ≠ 0 := aevalNeZero_41 hx r.denom_ne_zero
  rw [lamEqAeval_3, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [fractionRingAlgebraMap, map_div₀, map_sub, map_mul, map_pow, lamEqAeval_4, smul_eq_mul]
  field_simp

theorem rEqAlgebraMap [CharZero K] (r : RatFunc K) (h : fractionRingAlgebraMap r = 0) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hQ : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by simpa using r.denom_ne_zero
  have h1 : derivative r.num * r.denom - r.num * derivative r.denom = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [fractionRingAlgebraMap, div_eq_zero_iff] at h
    rcases h with h | h
    · simpa [map_sub, map_mul] using h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hQ
  have h2 : r.denom ∣ derivative r.denom * r.num :=
    ⟨derivative r.num, by linear_combination -h1⟩
  have h3 : r.denom ∣ derivative r.denom :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_right h2
  have h4 : derivative r.denom = 0 := Polynomial.dvd_derivative_iff.mp h3
  have h5 : derivative r.num = 0 := by
    rw [h4, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right r.denom_ne_zero
  have h6Impl := Polynomial.derivative_eq_zero.mp h5
  have h7 := Polynomial.derivative_eq_zero.mp h4
  have h8Impl : r.denom = 1 := (Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h7
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [h8Impl, eq_C_of_natDegree_eq_zero h6Impl, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem pEqZero_29 (P Q f : K[X]) (c : K) (_hQ : Q ≠ 0) (hf : f.natDegree = 3)
    (h : P ^ 2 * f = C c * Q ^ 2) : P = 0 := by
  by_contra hP
  have rEqZero : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf
    omega
  have hL : (P ^ 2 * f).natDegree = 2 * P.natDegree + 3 := by
    rw [natDegree_mul (pow_ne_zero _ hP) rEqZero, natDegree_pow, hf]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ hP) rEqZero h
  · have hR : (C c * Q ^ 2).natDegree = 2 * Q.natDegree := by
      rw [natDegree_C_mul hc, natDegree_pow]
    rw [h, hR] at hL
    omega

theorem ratFuncEqZero_3 : fractionRingAlgebraMap (0 : RatFunc K) = 0 := by simp [fractionRingAlgebraMap]

theorem gEqAlgebraMap [CharZero K] (hd : NumberFieldSmoothCurveCondition_2 D α x y) (g : F) (hg : D g = 0) :
    ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := isUnitGtElim hd g
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [lamEqX, lamEqAlgebraMap_4]
  have he := algebraMapNeZero_2 hd
  have key : lam hd.free (fractionRingAlgebraMap a * (algebraMap K (RatFunc K) α * RatFunc.X + 1) +
      2 * RatFunc.X ^ 3 * fractionRingAlgebraMap b + 3 * RatFunc.X ^ 2 * b) +
      lam hd.free (2 * fractionRingAlgebraMap a - (algebraMap K (RatFunc K) α * RatFunc.X + 1) * fractionRingAlgebraMap b -
        algebraMap K (RatFunc K) α * b) * y = 0 := by
    rw [← hg]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, lamIdentity_121 hd.free D, hd.field, algebraMapIdentity_8 hd,
      map_mul, map_sub, map_pow, map_ofNat, lamEqX, hW, AlgHom.commutes]
    linear_combination (-2 * lam hd.free (fractionRingAlgebraMap b)) * hd.eq
  obtain ⟨k1Impl, k2Impl⟩ := pEqZero hd _ _ key
  have K1 := congrArg (lam hd.free) k1Impl
  have K2 := congrArg (lam hd.free) k2Impl
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, lamEqX, hW, AlgHom.commutes,
    map_zero] at K1 K2
  have h4 : D (4 : F) = 0 := by
    have := D.map_algebraMap (4 : K)
    rwa [map_ofNat] at this
  have hD0 : D (lam hd.free (b ^ 2 * ((algebraMap K (RatFunc K) α * RatFunc.X + 1) ^ 2 +
      4 * RatFunc.X ^ 3))) = 0 := by
    simp only [map_mul, map_pow, map_add, map_ofNat, hW, lamEqX]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, smul_eq_mul,
      nsmul_eq_mul, lamIdentity_121 hd.free D, hd.field, Derivation.map_algebraMap,
      Derivation.map_one_eq_zero, h4]
    push_cast
    linear_combination (4 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b) * K1 -
      (2 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b * (algebraMap K F α * x + 1)) * K2
  rw [lamIdentity_121 hd.free D, hd.field] at hD0
  have hr := (map_eq_zero_iff _ (injectiveLam hd.free)).mp ((mul_eq_zero.mp hD0).resolve_right he)
  obtain ⟨c, hc⟩ := rEqAlgebraMap _ hr
  have hb : b = 0 := by
    have hQ' : algebraMap K[X] (RatFunc K) b.denom ≠ 0 := by simpa using b.denom_ne_zero
    have aevalEqEvalEval : b.num ^ 2 * ((C α * X + 1) ^ 2 + 4 * X ^ 3) = C c * b.denom ^ 2 := by
      apply RatFunc.algebraMap_injective K
      rw [← RatFunc.num_div_denom b] at hc
      field_simp at hc
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      simp only [RatFunc.algebraMap_eq_C] at hc
      linear_combination hc
    have := pEqZero_29 _ _ _ c b.denom_ne_zero (by compute_degree!) aevalEqEvalEval
    exact RatFunc.num_eq_zero_iff.mp this
  subst hb
  have ha : fractionRingAlgebraMap a = 0 := by
    have : (2 : RatFunc K) * fractionRingAlgebraMap a = 0 := by
      simp only [ratFuncEqZero_3, mul_zero, sub_zero] at k2Impl
      linear_combination k2Impl
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  obtain ⟨c, rfl⟩ := rEqAlgebraMap a ha
  exact ⟨c, by simp [lamEqAlgebraMap_4]⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuationLeH {u : Valuation F Γ} (hu : PlaceImpl K u) {p q : F} (hp : u p ≤ 1) (hq : u q ≤ 1) :
    ∀ a ∈ Algebra.adjoin K {p, q}, u a ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => exact algebraMapLeOne_29 hu c
  | add a b _ _ ha hb => exact (u.map_add a b).trans (max_le ha hb)
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_le_one' ha hb

theorem adjoinMembership_30 (D : Derivation K F F) {p q : F} (hp : D p ∈ Algebra.adjoin K {p, q})
    (hq : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ a ∈ Algebra.adjoin K {p, q}, D a ∈ Algebra.adjoin K {p, q} := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => rw [D.map_algebraMap]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem adjoinEqAlgebraMap {p q : F} (p0 q0 : K) :
    ∀ a ∈ Algebra.adjoin K {p, q}, ∃ c : K, ∃ A ∈ Algebra.adjoin K {p, q},
      ∃ B ∈ Algebra.adjoin K {p, q},
      a = algebraMap K F c + (p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨p0, 1, one_mem _, 0, zero_mem _, by ring⟩
    · exact ⟨q0, 0, zero_mem _, 1, one_mem _, by ring⟩
  | algebraMap c => exact ⟨c, 0, zero_mem _, 0, zero_mem _, by ring⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    exact ⟨c + c', A + A', add_mem hA hA', B + B', add_mem hB hB', by rw [map_add]; ring⟩
  | mul a b _ hb' ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    refine ⟨c * c', A * (algebraMap K F c' + (p - algebraMap K F p0) * A' +
        (q - algebraMap K F q0) * B') + algebraMap K F c * A', add_mem (mul_mem hA hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hA'),
      B * (algebraMap K F c' + (p - algebraMap K F p0) * A' + (q - algebraMap K F q0) * B') +
        algebraMap K F c * B', add_mem (mul_mem hB hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hB'), ?_⟩
    rw [map_mul]
    ring

theorem mulLtOne_14 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem oneBound_265 {u : Valuation F Γ} (hu : PlaceImpl K u) {p : F} {p0 : K}
    (h : u (p - algebraMap K F p0) ≤ 1) : u p ≤ 1 := by
  have e : p = (p - algebraMap K F p0) + algebraMap K F p0 := by ring
  rw [e]
  exact (u.map_add _ _).trans (max_le h (algebraMapLeOne_29 hu p0))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem chartImpl {u : Valuation F Γ} (hu : PlaceImpl K u) (D : Derivation K F F) {p q π : F}
    {p0 q0 : K} (hplImpl : u (p - algebraMap K F p0) < 1) (algebraMapInProof_162 : u (q - algebraMap K F q0) < 1)
    (hValueNeZero : π ≠ 0) (hπ : u π < 1) {S1 T1 S2Impl T2Impl : F}
    (hS1 : S1 ∈ Algebra.adjoin K {p, q}) (coefficientNormInProof : T1 ∈ Algebra.adjoin K {p, q})
    (hS2 : S2Impl ∈ Algebra.adjoin K {p, q}) (hT2Impl : T2Impl ∈ Algebra.adjoin K {p, q})
    (hu1 : u S1 = 1) (hu2 : u S2Impl = 1)
    (h1 : (p - algebraMap K F p0) * S1 = π * T1) (h2 : (q - algebraMap K F q0) * S2Impl = π * T2Impl)
    (hValuationIdentity : ∀ g, ∃ a ∈ Algebra.adjoin K {p, q}, ∃ b ∈ Algebra.adjoin K {p, q}, g = a / b)
    (hAdjoinMembership : D p ∈ Algebra.adjoin K {p, q}) (hAdjoinMembership_3 : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hle := valuationLeH hu (oneBound_265 hu hplImpl.le) (oneBound_265 hu algebraMapInProof_162.le)
  have hm : ∀ a ∈ Algebra.adjoin K {p, q}, u a < 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a * s = π * a' := by
    intro a ha hlt
    obtain ⟨c, A, hA, B, hB, rfl⟩ := adjoinEqAlgebraMap p0 q0 a ha
    have hc : c = 0 := by
      by_contra hc
      have hrestImpl : u ((p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B) < 1 := by
        apply lt_of_le_of_lt (u.map_add _ _)
        apply max_lt
        · rw [map_mul]; exact mulLtOne_14 hplImpl (hle A hA)
        · rw [map_mul]; exact mulLtOne_14 algebraMapInProof_162 (hle B hB)
      have hclImpl : u (algebraMap K F c) < 1 := by
        have e : algebraMap K F c = (algebraMap K F c + (p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) - ((p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) := by ring
        rw [e]
        exact lt_of_le_of_lt (u.map_sub _ _) (max_lt hlt hrestImpl)
      rw [algebraMapEqOne_17 hu hc] at hclImpl
      exact lt_irrefl _ hclImpl
    subst hc
    refine ⟨T1 * A * S2Impl + T2Impl * B * S1, add_mem (mul_mem (mul_mem coefficientNormInProof hA) hS2) (mul_mem (mul_mem hT2Impl hB) hS1),
      S1 * S2Impl, mul_mem hS1 hS2, by rw [map_mul, hu1, hu2, one_mul], ?_⟩
    rw [map_zero, zero_add]
    linear_combination (A * S2Impl) * h1 + (B * S1) * h2
  have subgroupZMod_3 : ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 → 0 ≤ primrecSucc (u b) := fun b hb hb0Impl => by
    have h := (powBoundInProof_53 hu hb0Impl one_ne_zero).mp (by rw [map_one]; exact hle b hb)
    rwa [map_one, normRightCongrRight] at h
  have hPrimrecSuccIdentity_13 : 0 < primrecSucc (u π) := (primrecSuccIff_11 hu hValueNeZero).mp hπ
  have hdesc : ∀ n : ℕ, ∀ a ∈ Algebra.adjoin K {p, q}, ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 →
      primrecSucc (u b) ≤ n → u (a / b) ≤ 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a / b = a' / s := by
    intro n
    induction n with
    | zero =>
      intro a ha b hb hb0Impl hn _
      refine ⟨a, ha, b, hb, ?_, rfl⟩
      apply le_antisymm (hle b hb)
      have := (powBoundInProof_53 hu one_ne_zero hb0Impl).mpr (by rw [map_one, normRightCongrRight]; omega)
      rwa [map_one] at this
    | succ n ih =>
      intro a ha b hb hb0Impl hn hab
      by_cases hb1 : u b = 1
      · exact ⟨a, ha, b, hb, hb1, rfl⟩
      have hValuationIdentity_42 : u b < 1 := lt_of_le_of_ne (hle b hb) hb1
      obtain ⟨b', hb', s, hs, hus, hbs⟩ := hm b hb hValuationIdentity_42
      have hs0 : s ≠ 0 := by
        intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
      have hMaxEqLeMaxRight : b' ≠ 0 := by
        intro h; rw [h, mul_zero] at hbs; exact mul_ne_zero hb0Impl hs0 hbs
      by_cases ha0 : a = 0
      · exact ⟨0, zero_mem _, 1, one_mem _, by rw [map_one], by rw [ha0, zero_div, zero_div]⟩
      have halt : u a < 1 := by
        have e : u a = u (a / b) * u b := by rw [← map_mul, div_mul_cancel₀ _ hb0Impl]
        rw [e, mul_comm]
        exact mulLtOne_14 hValuationIdentity_42 hab
      obtain ⟨a', ha', s', hs', hHmonoIdentity_2, hasImpl⟩ := hm a ha halt
      have hFinitePlaceIdentity_2 : s' ≠ 0 := by
        intro h; rw [h, map_zero] at hHmonoIdentity_2; exact zero_ne_one hHmonoIdentity_2
      have heq : a / b = (a' * s) / (s' * b') := by
        rw [div_eq_div_iff hb0Impl (mul_ne_zero hFinitePlaceIdentity_2 hMaxEqLeMaxRight)]
        apply mul_left_cancel₀ hValueNeZero
        linear_combination (π * b') * hasImpl - (π * a') * hbs
      have hPrimrecSuccIdentity_50 : primrecSucc (u b) = primrecSucc (u π) + primrecSucc (u b') := by
        have := congrArg (fun z => primrecSucc (u z)) hbs
        rw [primrecSuccIdentity_6 hb0Impl hs0, primrecSuccIdentity_6 hValueNeZero hMaxEqLeMaxRight, hus, normRightCongrRight, add_zero] at this
        exact this
      rw [heq]
      refine ih (a' * s) (mul_mem ha' hs) (s' * b') (mul_mem hs' hb') (mul_ne_zero hFinitePlaceIdentity_2 hMaxEqLeMaxRight)
        ?_ (heq ▸ hab)
      rw [primrecSuccIdentity_6 hFinitePlaceIdentity_2 hMaxEqLeMaxRight, hHmonoIdentity_2, normRightCongrRight, zero_add]
      omega
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := hValuationIdentity g
  by_cases hb0Impl : b = 0
  · rw [hb0Impl, div_zero, map_zero, map_zero]
    exact zero_le
  obtain ⟨a', ha', s, hs, hus, he⟩ :=
    hdesc (primrecSucc (u b)).toNat a ha b hb hb0Impl (by have := subgroupZMod_3 b hb hb0Impl; omega) hg
  have hs0 : s ≠ 0 := by
    intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
  rw [he, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul]
  have hinv : u (s⁻¹ ^ 2) = 1 := by rw [map_pow, map_inv₀, hus, inv_one, one_pow]
  rw [hinv, one_mul]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact mul_le_one' (hle s hs) (hle _ (adjoinMembership_30 D hAdjoinMembership hAdjoinMembership_3 a' ha'))
  · rw [map_mul]; exact mul_le_one' (hle a' ha') (hle _ (adjoinMembership_30 D hAdjoinMembership hAdjoinMembership_3 s hs))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem primrecSuccIff_55 {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (hg : g ≠ 0) :
    1 < u g ↔ primrecSucc (u g) < 0 := by
  have h2 : u g ≤ u 1 ↔ primrecSucc (u 1) ≤ primrecSucc (u g) := powBoundInProof_53 hu hg one_ne_zero
  rw [map_one, normRightCongrRight] at h2
  rw [← not_le, h2]
  omega

theorem oneBound_422 {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (h : u (g * g) ≤ u g) : u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (powBoundInProof_53 hu (mul_ne_zero hg hg) hg).mp h
  rw [primrecSuccIdentity_6 hg hg] at h1
  have h2 := (powBoundInProof_53 hu hg one_ne_zero).mpr (by rw [map_one, normRightCongrRight]; omega)
  rwa [map_one] at h2

theorem oneBound_244 {u : Valuation F Γ} (hu : PlaceImpl K u) {g : F} (h : u (g * g * g) ≤ u g) :
    u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (powBoundInProof_53 hu (mul_ne_zero (mul_ne_zero hg hg) hg) hg).mp h
  rw [primrecSuccIdentity_6 (mul_ne_zero hg hg) hg, primrecSuccIdentity_6 hg hg] at h1
  have h2 := (powBoundInProof_53 hu hg one_ne_zero).mpr (by rw [map_one, normRightCongrRight]; omega)
  rwa [map_one] at h2

variable {D : Derivation K F F} {α : K} {x y : F}

theorem powNeZero_39 {α x0 y0Impl : K} (hα : α ^ 3 ≠ 27) (h0 : y0Impl ^ 2 + α * x0 * y0Impl + y0Impl = x0 ^ 3)
    (h1 : 2 * y0Impl + α * x0 + 1 = 0) : 3 * x0 ^ 2 - α * y0Impl ≠ 0 := by
  intro h2
  have hx3 : x0 ^ 3 = -y0Impl ^ 2 := by linear_combination y0Impl * h1 - h0
  have hy : y0Impl * (y0Impl - 1) = 0 := by linear_combination -(x0 * h2) - y0Impl * h1 + 3 * hx3
  rcases mul_eq_zero.mp hy with hy | hy
  · subst hy
    have : x0 = 0 := by
      have : x0 ^ 3 = 0 := by linear_combination hx3
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst this
    norm_num at h1
  · have hy1 : y0Impl = 1 := by linear_combination hy
    subst hy1
    apply hα
    have hax : α * x0 = -3 :=     by linear_combination h1
    have : (α * x0) ^ 3 = α ^     3 * x0 ^ 3 := by ring
    rw [hax, hx3] at this
    linear_combination this

theorem powBoundInProof_137 {u : Valuation F Γ} (hu : PlaceImpl K u) (hd : NumberFieldSmoothCurveCondition_2 D α x y) (hx : u x ≤ 1) :
    u y ≤ 1 := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hy)
  apply oneBound_422 hu
  have e : y * y = x ^ 3 - (algebraMap K F α * x + 1) * y := by linear_combination hd.eq
  rw [e]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le
  · rw [map_mul]
    apply mul_le_of_le_one_left'
    refine (u.map_add _ _).trans (max_le ?_ (by rw [map_one]))
    rw [map_mul]; exact mul_le_one' (algebraMapLeOne_29 hu α) hx

theorem oneStrictBound_83 {u : Valuation F Γ} (hu : PlaceImpl K u) (hd : NumberFieldSmoothCurveCondition_2 D α x y) (hx : 1 < u x) :
    1 < u y := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hx)
  apply oneBound_244 hu
  have e : x * x * x = y * y + (algebraMap K F α * x + 1) * y := by linear_combination -hd.eq
  rw [e]
  refine (u.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact (mul_le_one' hy hy).trans hx.le
  · rw [map_mul]
    refine (mul_le_of_le_one_right' hy).trans ?_
    refine (u.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (algebraMapLeOne_29 hu α)
    · rw [map_one]; exact hx.le
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem mulStrictBound_43 {u : Valuation F Γ} (hu : PlaceImpl K u) (hd : NumberFieldSmoothCurveCondition_2 D α x y) (hx : 1 < u x) :
    u (y⁻¹) < 1 ∧ u (x * y⁻¹) < 1 := by
  have hy := oneStrictBound_83 hu hd hx
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have hPrimrecSuccIdentity_12 : 0 < primrecSucc (u y⁻¹) := by
    have h1 := primrecSuccIdentity_6 (u := u) hs0 hy0
    rw [inv_mul_cancel₀ hy0, map_one, normRightCongrRight] at h1
    have := (primrecSuccIff_55 hu hy0).mp hy
    omega
  have hs : u y⁻¹ < 1 := (primrecSuccIff_11 hu hs0).mpr hPrimrecSuccIdentity_12
  refine ⟨hs, ?_⟩
  have ht0Impl : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  by_contra ht
  push Not at ht
  have hPrimrecSuccEqZero_12 : primrecSucc (u (x * y⁻¹)) ≤ 0 := by
    have := (powBoundInProof_53 hu one_ne_zero ht0Impl).mp (by rwa [map_one])
    rwa [map_one, normRightCongrRight] at this
  have e : x * y⁻¹ * (x * y⁻¹) * x = 1 + algebraMap K F α * (x * y⁻¹) + y⁻¹ := by
    field_simp
    linear_combination -hd.eq
  have hle : u (x * y⁻¹ * (x * y⁻¹) * x) ≤ u (x * y⁻¹) := by
    rw [e]
    refine (u.map_add _ _).trans (max_le ((u.map_add _ _).trans (max_le (by rwa [map_one]) ?_))
      (hs.le.trans ht))
    rw [map_mul]
    exact mul_le_of_le_one_left' (algebraMapLeOne_29 hu α)
  have h1 := (powBoundInProof_53 hu (mul_ne_zero (mul_ne_zero ht0Impl ht0Impl) hx0) ht0Impl).mp hle
  rw [primrecSuccIdentity_6 (mul_ne_zero ht0Impl ht0Impl) hx0, primrecSuccIdentity_6 ht0Impl ht0Impl] at h1
  have := (primrecSuccIff_55 hu hx0).mp hx
  omega

theorem aevalEqOne_16 [IsAlgClosed K] {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx1 : u x ≤ 1)
    (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree ≤ n → P ≠ 0 → u (aeval x P) = 1 := by
  have hlinImpl : ∀ c : K, u (x - algebraMap K F c) = 1 := fun c =>
    le_antisymm ((u.map_sub _ _).trans (max_le hx1 (algebraMapLeOne_29 hu c))) (not_lt.mp (hx c))
  intro n
  induction n with
  | zero =>
    intro P hP hP0
    rw [eq_C_of_natDegree_le_zero hP, aeval_C]
    apply algebraMapEqOne_17 hu
    intro h0
    apply hP0
    rw [eq_C_of_natDegree_le_zero hP, h0, C_0]
  | succ n ih =>
    intro P hP hP0
    by_cases hd : P.natDegree = 0
    · exact ih P (by omega) hP0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
      (by rw [degree_eq_natDegree hP0]; exact_mod_cast hd)
    have hSubringGtMvPolynomial := mul_divByMonic_eq_iff_isRoot.mpr hr
    have hAevalGtElim : P /ₘ (X - C r) ≠ 0 := by
      intro h; rw [h, mul_zero] at hSubringGtMvPolynomial; exact hP0 hSubringGtMvPolynomial.symm
    have hNatDegreeLeN_2 : (P /ₘ (X - C r)).natDegree ≤ n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
    rw [← hSubringGtMvPolynomial, map_mul, map_mul, ih _ hNatDegreeLeN_2 hAevalGtElim, map_sub, aeval_X, aeval_C, hlinImpl, mul_one]

theorem oneBound_309 [IsAlgClosed K] {u : Valuation F Γ} (hu : PlaceImpl K u) (hd : NumberFieldSmoothCurveCondition_2 D α x y)
    (hx1 : u x ≤ 1) (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) (g : F) : u g ≤ 1 := by
  have hlam : ∀ r : RatFunc K, u (lam hd.free r) ≤ 1 := by
    intro r
    by_cases hr : r = 0
    · simp [hr]
    rw [lamEqAeval_3, map_div₀, aevalEqOne_16 hu hx1 hx _ _ le_rfl (mt RatFunc.num_eq_zero_iff.mp hr),
      aevalEqOne_16 hu hx1 hx _ _ le_rfl r.denom_ne_zero, div_one]
  obtain ⟨a, b, rfl⟩ := isUnitGtElim hd g
  refine (u.map_add _ _).trans (max_le (hlam a) ?_)
  rw [map_mul]
  exact mul_le_one' (hlam b) (powBoundInProof_137 hu hd hx1)

theorem powEqAlgebraMap_16 [IsAlgClosed K] {u : Valuation F Γ} (hu : PlaceImpl K u) (hd : NumberFieldSmoothCurveCondition_2 D α x y)
    {x0 : K} (hx0 : u (x - algebraMap K F x0) < 1) :
    ∃ y0Impl : K, y0Impl ^ 2 + α * x0 * y0Impl + y0Impl = x0 ^ 3 ∧ u (y - algebraMap K F y0Impl) < 1 := by
  have hx1 : u x ≤ 1 := oneBound_265 hu hx0.le
  have hy1 : u y ≤ 1 := powBoundInProof_137 hu hd hx1
  have hdegImpl : (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]).degree = 2 := by
    compute_degree!
  obtain ⟨y1Impl, hIsAlgClosedExistsRoot_2⟩ := IsAlgClosed.exists_root
    (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]) (by rw [hdegImpl]; norm_num)
  have h1 : y1Impl ^ 2 + α * x0 * y1Impl + y1Impl = x0 ^ 3 := by
    simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hIsAlgClosedExistsRoot_2
    linear_combination hIsAlgClosedExistsRoot_2
  have h2 : (-(α * x0 + 1) - y1Impl) ^ 2 + α * x0 * (-(α * x0 + 1) - y1Impl) + (-(α * x0 + 1) - y1Impl) =
      x0 ^ 3 := by linear_combination h1
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hymImpl : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have hle := valuationLeH hu hx1 hy1
  have hprodImpl : (y - algebraMap K F y1Impl) * (y - algebraMap K F (-(α * x0 + 1) - y1Impl)) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * y) := by
    have H1 := congrArg (algebraMap K F) h1
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_one] at H1 ⊢
    linear_combination hd.eq - H1
  have finsuppSingle_53 : u ((y - algebraMap K F y1Impl) * (y - algebraMap K F (-(α * x0 + 1) - y1Impl))) < 1 := by
    rw [hprodImpl, map_mul]
    exact mulLtOne_14 hx0 (hle _ (sub_mem (add_mem (add_mem (pow_mem hxm 2)
      (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2)) (mul_mem (hc α) hymImpl)))
  by_cases hlt : u (y - algebraMap K F y1Impl) < 1
  · exact ⟨y1Impl, h1, hlt⟩
  · refine ⟨_, h2, ?_⟩
    have heq : u (y - algebraMap K F y1Impl) = 1 :=
      le_antisymm (hle _ (sub_mem hymImpl (hc y1Impl))) (not_lt.mp hlt)
    rw [map_mul, heq, one_mul] at finsuppSingle_53
    exact finsuppSingle_53
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem valuationEqAdd {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) {h : F}
    (hh : u h < 1) : u (algebraMap K F c + h) = 1 := by
  rw [u.map_add_eq_of_lt_left (by rwa [algebraMapEqOne_17 hu hc]), algebraMapEqOne_17 hu hc]

theorem oneBound_400 [CharZero K] (hα : α ^ 3 ≠ 27) {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hd : NumberFieldSmoothCurveCondition_2 D α x y) {x0 y0Impl : K} (h0 : y0Impl ^ 2 + α * x0 * y0Impl + y0Impl = x0 ^ 3)
    (hx0 : u (x - algebraMap K F x0) < 1) (hy0 : u (y - algebraMap K F y0Impl) < 1) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hymImpl : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have H0 := congrArg (algebraMap K F) h0
  simp only [map_add, map_mul, map_pow] at H0
  have hValuationIdentity : ∀ g, ∃ a ∈ Algebra.adjoin K {x, y}, ∃ b ∈ Algebra.adjoin K {x, y}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    exact mem_adjoin_iff_div.mp hg
  have hDx : D x ∈ Algebra.adjoin K {x, y} := by
    rw [hd.field]
    exact add_mem (add_mem (mul_mem (by simp) hymImpl) (mul_mem (hc α) hxm)) (one_mem _)
  have hDy : D y ∈ Algebra.adjoin K {x, y} := by
    rw [algebraMapIdentity_8 hd]
    exact sub_mem (mul_mem (by simp) (pow_mem hxm 2)) (mul_mem (hc α) hymImpl)
  have hValueNonneg_37 : x - algebraMap K F x0 ≠ 0 := by
    intro h
    apply aevalNeZero_41 hd.free (X_sub_C_ne_zero x0)
    simpa using h
  have hSubtypeDistinct_2 : y - algebraMap K F y0Impl ≠ 0 := by
    intro h
    apply lamNeY hd (RatFunc.C y0Impl)
    rw [lamEqAlgebraMap_4]
    linear_combination -h
  have hAB : (y - algebraMap K F y0Impl) * (y + algebraMap K F y0Impl + algebraMap K F α * x + 1) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F y0Impl) := by
    linear_combination hd.eq - H0
  have isCoprimeAlgebraMap_2 : y + algebraMap K F y0Impl + algebraMap K F α * x + 1 ∈ Algebra.adjoin K {x, y} := add_mem (add_mem (add_mem hymImpl (hc y0Impl)) (mul_mem (hc α) hxm)) (one_mem _)
  have hMatrixBound_2 : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
      algebraMap K F α * algebraMap K F y0Impl ∈ Algebra.adjoin K {x, y} :=
    sub_mem (add_mem (add_mem (pow_mem hxm 2) (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2))
      (mul_mem (hc α) (hc y0Impl))
  have hle := valuationLeH hu (oneBound_265 hu hx0.le) (oneBound_265 hu hy0.le)
  by_cases he : 2 * y0Impl + α * x0 + 1 = 0
  · have hB1 : u (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F y0Impl) = 1 := by
      have e : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
          algebraMap K F α * algebraMap K F y0Impl = algebraMap K F (3 * x0 ^ 2 - α * y0Impl) +
          (x - algebraMap K F x0) * (x + 2 * algebraMap K F x0) := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [e]
      refine valuationEqAdd hu (powNeZero_39 hα h0 he) ?_
      rw [map_mul]
      exact mulLtOne_14 hx0 (hle _ (add_mem hxm (mul_mem (by simp) (hc x0))))
    exact chartImpl hu D hx0 hy0 hSubtypeDistinct_2 hy0 hMatrixBound_2 isCoprimeAlgebraMap_2 (one_mem _) (one_mem _) hB1 (map_one u)
      hAB.symm (by ring) hValuationIdentity hDx hDy
  · have hA1 : u (y + algebraMap K F y0Impl + algebraMap K F α * x + 1) = 1 := by
      have e : y + algebraMap K F y0Impl + algebraMap K F α * x + 1 =
          algebraMap K F (2 * y0Impl + α * x0 + 1) + ((y - algebraMap K F y0Impl) +
          algebraMap K F α * (x - algebraMap K F x0)) := by
        simp only [map_add, map_mul, map_one, map_ofNat]; ring
      rw [e]
      refine valuationEqAdd hu he ((u.map_add _ _).trans_lt (max_lt hy0 ?_))
      rw [map_mul, mul_comm]
      exact mulLtOne_14 hx0 (algebraMapLeOne_29 hu α)
    exact chartImpl hu D hx0 hy0 hValueNonneg_37 hx0 (one_mem _) (one_mem _) isCoprimeAlgebraMap_2 hMatrixBound_2 (map_one u) hA1
      (by ring) hAB hValuationIdentity hDx hDy
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem oneBound_389 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u) (hd : NumberFieldSmoothCurveCondition_2 D α x y)
    (hx : 1 < u x) : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  obtain ⟨hs, ht⟩ := mulStrictBound_43 hu hd hx
  have hy0 : y ≠ 0 := by
    have hy := oneStrictBound_83 hu hd hx
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have ht0Impl : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  have htm : x * y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have hsmImpl : y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have finrankEqSubmodule : ∀ a ∈ Algebra.adjoin K {x, y}, ∃ n : ℕ,
      a * y⁻¹ ^ n ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨1, by rw [pow_one]; exact htm⟩
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hy0]; exact one_mem _⟩
    | algebraMap c => exact ⟨0, by rw [pow_zero, mul_one]; exact hc c⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : (a + b) * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * y⁻¹ ^ m + b * y⁻¹ ^ m * y⁻¹ ^ n := by ring
      rw [e]
      exact add_mem (mul_mem hn (pow_mem hsmImpl m)) (mul_mem hm (pow_mem hsmImpl n))
    | mul a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : a * b * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * (b * y⁻¹ ^ m) := by ring
      rw [e]
      exact mul_mem hn hm
  have hValuationIdentity : ∀ g, ∃ a ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹},
      ∃ b ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.mp hg
    obtain ⟨n, hn⟩ := finrankEqSubmodule a ha
    obtain ⟨m, hm⟩ := finrankEqSubmodule b hb
    refine ⟨a * y⁻¹ ^ n * y⁻¹ ^ m, mul_mem hn (pow_mem hsmImpl m),
      b * y⁻¹ ^ m * y⁻¹ ^ n, mul_mem hm (pow_mem hsmImpl n), ?_⟩
    field_simp
  have hDs : D y⁻¹ = -3 * (x * y⁻¹) ^ 2 + algebraMap K F α * y⁻¹ := by
    rw [Derivation.leibniz_inv, algebraMapIdentity_8 hd, smul_eq_mul]
    field_simp
    ring
  have hDt : D (x * y⁻¹) = -1 - algebraMap K F α * (x * y⁻¹) - 2 * y⁻¹ := by
    rw [Derivation.leibniz, hDs, hd.field, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination 3 * hd.eq
  have hAdjoinEqBy_7 : D (x * y⁻¹) ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [hDt]
    exact sub_mem (sub_mem (neg_mem (one_mem _)) (mul_mem (hc α) htm))
      (mul_mem (by simp) hsmImpl)
  have hDsm : D y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [hDs]
    exact add_mem (mul_mem (by simp) (pow_mem htm 2)) (mul_mem (hc α) hsmImpl)
  have hS : u (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) = 1 := by
    rw [add_assoc]
    apply u.map_one_add_of_lt
    refine (u.map_add _ _).trans_lt (max_lt ?_ hs)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (algebraMapLeOne_29 hu α)) ht
  have h2 : (y⁻¹ - algebraMap K F 0) * (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) =
      x * y⁻¹ * (x * y⁻¹) ^ 2 := by
    rw [map_zero, sub_zero]
    field_simp
    linear_combination hd.eq
  exact chartImpl hu D (p0 := 0) (q0 := 0) (by simpa using ht) (by simpa using hs) ht0Impl ht
    (one_mem _) (one_mem _)
    (add_mem (add_mem (one_mem _) (mul_mem (hc α) htm)) hsmImpl) (pow_mem htm 2)
    (map_one u) hS (by simp) h2 hValuationIdentity hAdjoinEqBy_7 hDsm

theorem regCanon [CharZero K] [IsAlgClosed K] (hα : α ^ 3 ≠ 27) (hd : NumberFieldSmoothCurveCondition_2 D α x y) :
    ∀ u, PlaceImpl K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  intro u hu g hg
  by_cases hx : u x ≤ 1
  · by_cases hc : ∃ c : K, u (x - algebraMap K F c) < 1
    · obtain ⟨x0, hx0⟩ := hc
      obtain ⟨y0Impl, h0, hy0⟩ := powEqAlgebraMap_16 hu hd hx0
      exact oneBound_400 hα hu hd h0 hx0 hy0 g hg
    · exact oneBound_309 hu hd hx (fun c h => hc ⟨c, h⟩) _
  · exact oneBound_389 hu hd (not_le.mp hx) g hg
end

def valuationIdentity_5 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun n => toLex ((0 : ℝ), n)
      map_zero' := rfl
      map_add' := fun a b => by rw [← toLex_add, Prod.mk_add_mk, add_zero] }

theorem monotoneValuationIdentity : Monotone valuationIdentity_5 := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) ≤
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem primrecSuccEqMultiplicative_2 (a : Multiplicative ℤ) : primrecSucc ((valuationIdentity_5 a : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    -Multiplicative.toAdd a := by
  simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem mapped_apply (v : Valuation F (WithZero (Multiplicative ℤ))) (x : F) :
    (v.map ⟨WithZero.map' valuationIdentity_5, WithZero.map'_mono monotoneValuationIdentity⟩) x =
      (WithZero.map' valuationIdentity_5) (v x) := rfl

theorem placeWithZero_2 (v : Valuation F (WithZero (Multiplicative ℤ)))
    (hvImpl : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) :
    PlaceImpl K (v.map ⟨WithZero.map' valuationIdentity_5, WithZero.map'_mono monotoneValuationIdentity⟩) := by
  constructor
  · intro g
    rw [mapped_apply]
    rcases eq_or_ne (v g) 0 with h | h
    · rw [h, map_zero]; simp [logLeNatAbs]
    · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp h
      rw [← ha, WithZero.map'_coe]
      simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rfl
  · intro c
    rw [mapped_apply]
    rcases eq_or_ne c 0 with h | h
    · rw [h, map_zero, map_zero, map_zero]; simp [primrecSucc]
    · rw [hvImpl c h, map_one]; exact normRightCongrRight

theorem withZeroLtOne_2 (v : Valuation F (WithZero (Multiplicative ℤ)))
    (hvImpl : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) {z : F} (hz : z ≠ 0) (h : v z < 1) :
    v.map ⟨WithZero.map' valuationIdentity_5, WithZero.map'_mono monotoneValuationIdentity⟩ z < 1 := by
  rw [primrecSuccIff_11 (placeWithZero_2 v hvImpl) hz, mapped_apply]
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hz)
  rw [← ha, WithZero.map'_coe, primrecSuccEqMultiplicative_2]
  rw [← ha, ← WithZero.coe_one, WithZero.coe_lt_coe] at h
  have : Multiplicative.toAdd a < 0 := h
  omega

theorem lamIdentity_122 {x z : F} (hx : Transcendental K x) (hz : Transcendental K z) (w : RatFunc K)
    (hw : lam hz w = x) (r : RatFunc K) : ∃ r' : RatFunc K, lam hx r = lam hz r' := by
  refine ⟨aeval w r.num / aeval w r.denom, ?_⟩
  rw [lamEqAeval_3, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hw]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuationEqIdeal [CharZero K] {z y : F} (hz : Transcendental K z)
    (hfin : ∀ g : F, ∃ r s : RatFunc K, g = lam hz r + lam hz s * y) :
    ∃ u : Valuation F Γ, PlaceImpl K u ∧ u z < 1 := by
  let _ : Algebra K[X] F := (aeval z).toRingHom.toAlgebra
  let _ : Algebra (RatFunc K) F := (lam hz).toRingHom.toAlgebra
  have _ : IsScalarTower K[X] (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun P => (lamEqAeval_4 hz P).symm)
  have _ : FiniteDimensional (RatFunc K) F := by
    refine Module.finite_def.mpr ⟨{1, y}, ?_⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨r, s, rfl⟩ := hfin g
    simp only [Finset.coe_insert, Finset.coe_singleton]
    refine Submodule.add_mem _ ?_ ?_
    · have e : lam hz r = r • (1 : F) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : lam hz s * y = s • y := by rw [Algebra.smul_def]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have _ : Algebra.IsSeparable (RatFunc K) F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := integralClosure.isDedekindDomain K[X] (RatFunc K) F
  have := integralClosure.isFractionRing_of_finite_extension (A := K[X]) (RatFunc K) F
  have hBBound_8 : IsIntegral K[X] z := by
    have e : z = algebraMap K[X] F X := by
      change z = aeval z X
      rw [aeval_X]
    rw [e]
    exact isIntegral_algebraMap
  have hz0Impl : z ≠ 0 := fun h => hz (by rw [h]; exact isAlgebraic_zero)
  let onePoint_3 : integralClosure K[X] F := ⟨z, hBBound_8⟩
  have hnuImpl : ¬ IsUnit onePoint_3 := by
    rintro ⟨w, hw⟩
    have h1 : z * ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).1 = 1 := by
      have := congrArg Subtype.val w.mul_inv
      rw [hw] at this
      exact this
    have hint : IsIntegral K[X] z⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).2
    have hint' : IsIntegral K[X] (RatFunc.X⁻¹ : RatFunc K) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom K[X] (RatFunc K) F) (injectiveLam hz)]
      convert hint
      change lam hz RatFunc.X⁻¹ = z⁻¹
      rw [map_inv₀, lamEqX]
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
    have hdimLe_2 : P * X = 1 := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, hP, RatFunc.algebraMap_X, map_one, inv_mul_cancel₀ RatFunc.X_ne_zero]
    have := congrArg (eval 0) hdimLe_2
    simp at this
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {onePoint_3})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact hnuImpl)
  have hMb : M ≠ ⊥ := by
    intro h
    have := hle (Ideal.mem_span_singleton_self onePoint_3)
    rw [h, Ideal.mem_bot] at this
    exact hz0Impl (congrArg Subtype.val this)
  let P : IsDedekindDomain.HeightOneSpectrum (integralClosure K[X] F) := ⟨M, hM.isPrime, hMb⟩
  have hvc : ∀ c : K, c ≠ 0 → P.valuation F (algebraMap K F c) = 1 := by
    have hle1 : ∀ c : K, P.valuation F (algebraMap K F c) ≤ 1 := by
      intro c
      have hCBound_2 : IsIntegral K[X] (algebraMap K F c) := by
        have e : algebraMap K F c = algebraMap K[X] F (C c) := by
          change algebraMap K F c = aeval z (C c)
          rw [aeval_C]
        rw [e]
        exact isIntegral_algebraMap
      exact P.valuation_le_one ⟨_, hCBound_2⟩
    intro c hc
    have hmul : P.valuation F (algebraMap K F c) * P.valuation F (algebraMap K F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    apply le_antisymm (hle1 c)
    rw [← hmul]
    exact mul_le_of_le_one_right' (hle1 c⁻¹)
  refine ⟨_, placeWithZero_2 _ hvc, withZeroLtOne_2 _ hvc hz0Impl ?_⟩
  exact (P.valuation_lt_one_iff_mem onePoint_3).mpr (hle (Ideal.mem_span_singleton_self onePoint_3))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

def prodGt (hd : NumberFieldSmoothCurveCondition_2 D α x y) (g : F) : RatFunc K × RatFunc K :=
  ((isUnitGtElim hd g).choose, (isUnitGtElim hd g).choose_spec.choose)

theorem gEqLam (hd : NumberFieldSmoothCurveCondition_2 D α x y) (g : F) :
    g = lam hd.free (prodGt hd g).1 + lam hd.free (prodGt hd g).2 * y :=
  (isUnitGtElim hd g).choose_spec.choose_spec

theorem coeffIdentity_49 (hd : NumberFieldSmoothCurveCondition_2 D α x y) (a b : RatFunc K) :
    prodGt hd (lam hd.free a + lam hd.free b * y) = (a, b) := by
  have h := gEqLam hd (lam hd.free a + lam hd.free b * y)
  have h2 := pEqZero hd (a - (prodGt hd (lam hd.free a + lam hd.free b * y)).1)
    (b - (prodGt hd (lam hd.free a + lam hd.free b * y)).2)
    (by rw [map_sub, map_sub]; linear_combination h)
  ext
  · exact (sub_eq_zero.mp h2.1).symm
  · exact (sub_eq_zero.mp h2.2).symm

def conj (hd : NumberFieldSmoothCurveCondition_2 D α x y) (g : F) : F :=
  lam hd.free ((prodGt hd g).1 - (prodGt hd g).2 * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
    lam hd.free (-(prodGt hd g).2) * y

theorem conjEqLam (hd : NumberFieldSmoothCurveCondition_2 D α x y) (a b : RatFunc K) :
    conj hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y := by
  rw [conj, coeffIdentity_49]

def sig (hd : NumberFieldSmoothCurveCondition_2 D α x y) : F →+* F where
  toFun := conj hd
  map_one' := by
    have h := conjEqLam hd 1 0
    simp only [map_one, map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_zero' := by
    have h := conjEqLam hd 0 0
    simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_add' g h := by
    rw [gEqLam hd g, gEqLam hd h]
    have e : lam hd.free (prodGt hd g).1 + lam hd.free (prodGt hd g).2 * y +
        (lam hd.free (prodGt hd h).1 + lam hd.free (prodGt hd h).2 * y) =
        lam hd.free ((prodGt hd g).1 + (prodGt hd h).1) + lam hd.free ((prodGt hd g).2 + (prodGt hd h).2) * y := by
      simp only [map_add]; ring
    rw [e, conjEqLam, conjEqLam, conjEqLam]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  map_mul' g h := by
    rw [gEqLam hd g, gEqLam hd h]
    have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
        algebraMap K F α * x + 1 := by simp [lamEqX, lamEqAlgebraMap_4]
    set a := (prodGt hd g).1
    set b := (prodGt hd g).2
    set c := (prodGt hd h).1
    set d := (prodGt hd h).2
    have e : (lam hd.free a + lam hd.free b * y) * (lam hd.free c + lam hd.free d * y) =
        lam hd.free (a * c + b * d * RatFunc.X ^ 3) + lam hd.free (a * d + b * c -
          b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) * y := by
      simp only [map_add, map_mul, map_sub, map_pow, lamEqX, hW]
      linear_combination (lam hd.free b * lam hd.free d) * hd.eq
    rw [e, conjEqLam, conjEqLam, conjEqLam]
    simp only [map_add, map_mul, map_sub, map_pow, map_neg, lamEqX, hW]
    linear_combination (-(lam hd.free b * lam hd.free d)) * hd.eq

theorem sigEqAlgebraMap (hd : NumberFieldSmoothCurveCondition_2 D α x y) (c : K) :
    sig hd (algebraMap K F c) = algebraMap K F c := by
  have h := conjEqLam hd (algebraMap K (RatFunc K) c) 0
  simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero, AlgHom.commutes] at h
  exact h

theorem lamIdentity_70 (hd : NumberFieldSmoothCurveCondition_2 D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) + sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (2 * a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) := by
  change _ + conj hd _ = _
  rw [conjEqLam]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

theorem lamIdentity_50 (hd : NumberFieldSmoothCurveCondition_2 D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) * sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) := by
  change _ * conj hd _ = _
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [lamEqX, lamEqAlgebraMap_4]
  rw [conjEqLam]
  simp only [map_sub, map_mul, map_pow, map_neg, lamEqX, hW]
  linear_combination -(lam hd.free b) ^ 2 * hd.eq

theorem placeComap (hd : NumberFieldSmoothCurveCondition_2 D α x y) {u : Valuation F Γ} (hu : PlaceImpl K u) :
    PlaceImpl K (u.comap (sig hd)) :=
  ⟨fun g => hu.1 _, fun c => by rw [Valuation.comap_apply, sigEqAlgebraMap]; exact hu.2 c⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem factorialBound_10 {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : u x ≤ 1) (P : K[X]) :
    u (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact algebraMapLeOne_29 hu a
  | add p q hp hq => rw [map_add]; exact (u.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow]
    exact mul_le_one' (algebraMapLeOne_29 hu a) (pow_le_one' hx _)

theorem oneLtAeval {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : 1 < u x) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree = n + 1 → 1 < u (aeval x P) := by
  have step : ∀ P : K[X], 1 ≤ u (aeval x (divX P)) → 1 < u (aeval x P) := by
    intro P hQ
    have e := X_mul_divX_add P
    have h1 : 1 < u (x * aeval x (divX P)) := by
      rw [map_mul]
      exact lt_of_lt_of_le hx (le_mul_of_one_le_right' hQ)
    rw [← e, map_add, map_mul, aeval_X, aeval_C,
      u.map_add_eq_of_lt_left (lt_of_le_of_lt (algebraMapLeOne_29 hu _) h1)]
    exact h1
  intro n
  induction n with
  | zero =>
    intro P hP
    apply step
    have hQ : (divX P).natDegree = 0 := by rw [natDegree_divX_eq_natDegree_tsub_one, hP]
    have hAevalGtElim : divX P ≠ 0 := by
      intro h
      have e := X_mul_divX_add P
      rw [h, mul_zero, zero_add] at e
      rw [← e, natDegree_C] at hP
      omega
    rw [eq_C_of_natDegree_eq_zero hQ, aeval_C, algebraMapEqOne_17 hu]
    intro h0
    apply hAevalGtElim
    rw [eq_C_of_natDegree_eq_zero hQ, h0, C_0]
  | succ n ih =>
    intro P hP
    apply step
    exact (ih _ (by rw [natDegree_divX_eq_natDegree_tsub_one, hP]; rfl)).le

theorem placeLtOne_3 [CharZero K] (hd : NumberFieldSmoothCurveCondition_2 D α x y) (a : K) :
    ∃ u : Valuation F Γ, PlaceImpl K u ∧ u (x - algebraMap K F a) < 1 := by
  have hz : Transcendental K (x - algebraMap K F a) := fun h => hd.free (by
    have := h.add (isAlgebraic_algebraMap (A := F) a)
    rwa [sub_add_cancel] at this)
  have hw : lam hz (RatFunc.X + RatFunc.C a) = x := by
    rw [map_add, lamEqX, lamEqAlgebraMap_4, sub_add_cancel]
  apply valuationEqIdeal hz (y := y)
  intro g
  obtain ⟨r, s, rfl⟩ := isUnitGtElim hd g
  obtain ⟨r', hr'⟩ := lamIdentity_122 hd.free hz _ hw r
  obtain ⟨s', hs'⟩ := lamIdentity_122 hd.free hz _ hw s
  exact ⟨r', s', by rw [hr', hs']⟩

theorem valuationSubringBound_4 [CharZero K] (hd : NumberFieldSmoothCurveCondition_2 D α x y) :
    ∃ u : Valuation F Γ, PlaceImpl K u ∧ 1 < u x := by
  have hz : Transcendental K x⁻¹ := fun h => hd.free (IsAlgebraic.inv_iff.mp h)
  have hw : lam hz RatFunc.X⁻¹ = x := by rw [map_inv₀, lamEqX, inv_inv]
  obtain ⟨u, hu, tendstoAtTop_26⟩ : ∃ u : Valuation F Γ, PlaceImpl K u ∧ u x⁻¹ < 1 := by
    apply valuationEqIdeal hz (y := y)
    intro g
    obtain ⟨r, s, rfl⟩ := isUnitGtElim hd g
    obtain ⟨r', hr'⟩ := lamIdentity_122 hd.free hz _ hw r
    obtain ⟨s', hs'⟩ := lamIdentity_122 hd.free hz _ hw s
    exact ⟨r', s', by rw [hr', hs']⟩
  refine ⟨u, hu, ?_⟩
  have hx0 : x ≠ 0 := fun h => hd.free (by rw [h]; exact isAlgebraic_zero)
  have h1 := (primrecSuccIff_11 hu (inv_ne_zero hx0)).mp tendstoAtTop_26
  have h2 := primrecSuccIdentity_6 (u := u) (inv_ne_zero hx0) hx0
  rw [inv_mul_cancel₀ hx0, map_one, normRightCongrRight] at h2
  exact (primrecSuccIff_55 hu hx0).mpr (by omega)

theorem rEqAlgebraMap_3 [CharZero K] [IsAlgClosed K] (hd : NumberFieldSmoothCurveCondition_2 D α x y) (r : RatFunc K)
    (h : ∀ u : Valuation F Γ, PlaceImpl K u → u (lam hd.free r) ≤ 1) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hden : r.denom = 1 := by
    by_contra hNeInProof
    have hd0Impl : r.denom.natDegree ≠ 0 := fun h0 =>
      hNeInProof ((Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h0)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r.denom
      (by rw [degree_eq_natDegree r.denom_ne_zero]; exact_mod_cast hd0Impl)
    obtain ⟨u, hu, hua⟩ := placeLtOne_3 hd a
    have hx1 : u x ≤ 1 := oneBound_265 hu hua.le
    have hAevalEqBy_22 : u (aeval x r.denom) < 1 := by
      rw [← mul_divByMonic_eq_iff_isRoot.mpr ha, map_mul, map_mul, map_sub, aeval_X, aeval_C]
      exact mulLtOne_14 hua (factorialBound_10 hu hx1 _)
    have hna : r.num.eval a ≠ 0 := by
      intro h0
      obtain ⟨p, q, hpq⟩ := RatFunc.isCoprime_num_denom r
      have := congrArg (eval a) hpq
      rw [eval_add, eval_mul, eval_mul, h0, ha.eq_zero, eval_one] at this
      simp at this
    have hnum : u (aeval x r.num) = 1 := by
      have oneLeExpExp : (r.num - C (r.num.eval a)).IsRoot a := by simp [IsRoot]
      have e := mul_divByMonic_eq_iff_isRoot.mpr oneLeExpExp
      have e2 : aeval x r.num = algebraMap K F (r.num.eval a) + (x - algebraMap K F a) *
          aeval x ((r.num - C (r.num.eval a)) /ₘ (X - C a)) := by
        have := congrArg (aeval x) e
        simp only [map_mul, map_sub, aeval_X, aeval_C] at this
        rw [this]
        ring
      rw [e2]
      exact valuationEqAdd hu hna (by rw [map_mul]; exact mulLtOne_14 hua (factorialBound_10 hu hx1 _))
    have e3Impl : aeval x r.num = lam hd.free r * aeval x r.denom := by
      rw [lamEqAeval_3]
      field_simp [aevalNeZero_41 hd.free r.denom_ne_zero]
    have hlt : u (aeval x r.num) < 1 := by
      rw [e3Impl, map_mul, mul_comm]
      exact mulLtOne_14 hAevalEqBy_22 (h u hu)
    rw [hnum] at hlt
    exact lt_irrefl _ hlt
  have hNumNeRatFunc : r.num.natDegree = 0 := by
    by_contra hNeInProof
    obtain ⟨u, hu, tendstoAtTop_26⟩ := valuationSubringBound_4 hd
    have hgt := oneLtAeval hu tendstoAtTop_26 (r.num.natDegree - 1) r.num (by omega)
    have hl := h u hu
    rw [lamEqAeval_3, hden, map_one, div_one] at hl
    exact absurd hgt (not_lt.mpr hl)
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [hden, eq_C_of_natDegree_eq_zero hNumNeRatFunc, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]

theorem cNeAlgebraMap_2 [CharZero K] [IsAlgClosed K] (hd : NumberFieldSmoothCurveCondition_2 D α x y) (g : F)
    (hg : ∀ u : Valuation F Γ, PlaceImpl K u → u g ≤ 1) : ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := isUnitGtElim hd g
  have hs : ∀ u : Valuation F Γ, PlaceImpl K u →
      u (sig hd (lam hd.free a + lam hd.free b * y)) ≤ 1 :=
    fun u hu => hg (u.comap (sig hd)) (placeComap hd hu)
  obtain ⟨t, ht⟩ := rEqAlgebraMap_3 hd _ (fun u hu => by
    rw [← lamIdentity_70 hd]
    exact (u.map_add _ _).trans (max_le (hg u hu) (hs u hu)))
  obtain ⟨n, hn⟩ := rEqAlgebraMap_3 hd _ (fun u hu => by
    rw [← lamIdentity_50 hd, map_mul]
    exact mul_le_one' (hg u hu) (hs u hu))
  have htrImpl := lamIdentity_70 hd a b
  have hnm := lamIdentity_50 hd a b
  rw [ht, AlgHom.commutes] at htrImpl
  rw [hn, AlgHom.commutes] at hnm
  have hdegImpl : (X ^ 2 - C t * X + C n : K[X]).degree = 2 := by compute_degree!
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root (X ^ 2 - C t * X + C n : K[X])
    (by rw [hdegImpl]; norm_num)
  have hr : r1 ^ 2 - t * r1 + n = 0 := by
    simpa [IsRoot] using hr1
  have hR := congrArg (algebraMap K F) hr
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hR
  have hfac : (lam hd.free a + lam hd.free b * y - algebraMap K F r1) *
      (lam hd.free a + lam hd.free b * y - algebraMap K F (t - r1)) = 0 := by
    rw [map_sub]
    linear_combination (lam hd.free a + lam hd.free b * y) * htrImpl - hnm - hR
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨r1, sub_eq_zero.mp h⟩
  · exact ⟨t - r1, sub_eq_zero.mp h⟩
end

end regCanon_2

theorem regCanon_2 : OverValuationConditionCondition := by
  intro p _ F _ _ D α x y hd hα
  exact ⟨regCanon_2.gEqAlgebraMap hd, regCanon_2.regCanon hα hd, regCanon_2.cNeAlgebraMap_2 hd⟩

end Arithmetic.PadicValuationGraphs
end
end

/- Source module PadicValuationGraphs.PadicAlgClMapAddLe -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace padicAlgCl_8

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]

structure NormedFieldValuationMaxPadicAlgCl (K : Type) [NormedField K] [Algebra K F] (w : Valuation F Γ) (π : Γ) (e : F → F) :
    Prop where
  add : ∀ g h, w (e (g + h) - e g - e h) ≤ π * max (w g) (w h)
  mul : ∀ g h, w (e (g * h) - g * e h - h * e g) ≤ π * (w g * w h)
  coeffEqSupport : ∀ t : K, e (algebraMap K F t) = 0

variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem NormedFieldValuationMaxPadicAlgCl.aevalIff (h : NormedFieldValuationMaxPadicAlgCl K w π e) : e 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem NormedFieldValuationMaxPadicAlgCl.mprInProof (h : NormedFieldValuationMaxPadicAlgCl K w π e) {ι : Type} (s : Finset ι) (f : ι → F) (r : Γ)
    (h1 : ∀ i ∈ s, w (f i) ≤ r) (h2 : ∀ i ∈ s, w (e (f i)) ≤ π * r) :
    w (e (∑ i ∈ s, f i)) ≤ π * r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.aevalIff, Valuation.map_zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ r :=
      w.map_sum_le (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have e1 := h.add (f a) (∑ i ∈ s, f i)
    have hidImpl : e (f a + ∑ i ∈ s, f i) = (e (f a + ∑ i ∈ s, f i) - e (f a) - e (∑ i ∈ s, f i))
        + e (f a) + e (∑ i ∈ s, f i) := by ring
    rw [hidImpl]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) (h2 a (Finset.mem_insert_self a s)))
      (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h2 i (Finset.mem_insert_of_mem hi)))
    exact mul_le_mul_right (max_le (h1 a (Finset.mem_insert_self a s)) hs) π

theorem NormedFieldValuationMaxPadicAlgCl.pow (h : NormedFieldValuationMaxPadicAlgCl K w π e) {z : F} (hz : w z ≤ 1) (hValueEqZero_24 : e z = 0) (n : ℕ) :
    w (e (z ^ n)) ≤ π := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap K F), h.coeffEqSupport, Valuation.map_zero]; exact zero_le
  | succ n ih =>
    have e1 := h.mul (z ^ n) z
    rw [hValueEqZero_24, mul_zero, sub_zero] at e1
    have hidImpl : e (z ^ (n + 1)) = (e (z ^ n * z) - z * e (z ^ n)) + z * e (z ^ n) := by
      rw [pow_succ]; ring
    rw [hidImpl]
    refine w.map_add_le (e1.trans ?_) ?_
    · calc π * (w (z ^ n) * w z) ≤ π * 1 :=
            mul_le_mul_right (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz n) hz) π
        _ = π := mul_one π
    · rw [map_mul]
      calc w z * w (e (z ^ n)) ≤ 1 * π := mul_le_mul' hz ih
        _ = π := one_mul π

theorem NormedFieldValuationMaxPadicAlgCl.starRingEndEqPadicAlgCl (h : NormedFieldValuationMaxPadicAlgCl K w π e) {z : F} (hz : w z ≤ 1) (hValueEqZero_24 : e z = 0) (P : K[X]) :
    w (e (aeval z P)) ≤ π * P.support.sup fun n => w (algebraMap K F (P.coeff n)) := by
  set r := P.support.sup fun n => w (algebraMap K F (P.coeff n)) with hr
  have hle : ∀ i ∈ P.support, w (algebraMap K F (P.coeff i)) ≤ r := fun i hi =>
    Finset.le_sup (f := fun n => w (algebraMap K F (P.coeff n))) hi
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  refine h.mprInProof _ _ r (fun i hi => ?_) (fun i hi => ?_)
  · rw [map_mul, map_pow]
    calc w (algebraMap K F (P.coeff i)) * w z ^ i ≤ r * 1 :=
          mul_le_mul' (hle i hi) (pow_le_one' hz i)
      _ = r := mul_one r
  · have e1 := h.mul (algebraMap K F (P.coeff i)) (z ^ i)
    rw [h.coeffEqSupport, mul_zero, sub_zero] at e1
    have hidImpl : e (algebraMap K F (P.coeff i) * z ^ i) =
        (e (algebraMap K F (P.coeff i) * z ^ i) - algebraMap K F (P.coeff i) * e (z ^ i)) +
          algebraMap K F (P.coeff i) * e (z ^ i) := by ring
    rw [hidImpl]
    refine w.map_add_le (e1.trans ?_) ?_
    · refine mul_le_mul_right ?_ π
      calc w (algebraMap K F (P.coeff i)) * w (z ^ i) ≤ r * 1 :=
            mul_le_mul' (hle i hi) (by rw [map_pow]; exact pow_le_one' hz i)
        _ = r := mul_one r
    · rw [map_mul, mul_comm]
      exact mul_le_mul' (h.pow hz hValueEqZero_24 i) (hle i hi)

theorem NormedFieldValuationMaxPadicAlgCl.evalLePow (h : NormedFieldValuationMaxPadicAlgCl K w π e) {g k : F} (hk : k ≠ 0) (hg : w (e g) ≤ π * w g)
    (hk' : w (e k) ≤ π * w k) : w (e (g / k)) ≤ π * w (g / k) := by
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g hk).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have hwk : w k ≠ 0 := (Valuation.ne_zero_iff w).2 hk
  have key : w (k * e (g / k)) ≤ w k * (π * w (g / k)) := by
    have hidImpl : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
    rw [hidImpl]
    refine w.map_sub_le (w.map_sub_le ?_ ?_) ?_
    · calc w (e g) ≤ π * w g := hg
        _ = w k * (π * w (g / k)) := by rw [hgq, map_mul, mul_left_comm, ← hgq]
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ w (g / k) * (π * w k) := mul_le_mul_right hk' _
        _ = w k * (π * w (g / k)) := by ac_rfl
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ = w k * (π * w (g / k)) := mul_left_comm _ _ _
  rw [map_mul] at key
  calc w (e (g / k)) = (w k)⁻¹ * (w k * w (e (g / k))) := (inv_mul_cancel_left₀ hwk _).symm
    _ ≤ (w k)⁻¹ * (w k * (π * w (g / k))) := mul_le_mul_right key _
    _ = π * w (g / k) := inv_mul_cancel_left₀ hwk _

end padicAlgCl_8

namespace padicAlgCl_8

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem NormedFieldValuationMaxPadicAlgCl.differentialEqAevalAeval (h : NormedFieldValuationMaxPadicAlgCl K w π e) (x : Fin 3 → F)
    (hI : ∀ A : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) → w (MvPolynomial.aeval x A) ≤ 1)
    (hx : ∀ n, e (x n) = MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K)) * e (x 2))
    (hx1 : ∀ n, w (MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K))) ≤ 1)
    (hxw : ∀ n, w (x n) ≤ 1) (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (e (MvPolynomial.aeval x A) - MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2)) ≤ π ∧
      w (MvPolynomial.aeval x (MvPolynomial.pderiv 2 A)) ≤ 1 := by
  induction A using MvPolynomial.induction_on'' with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, sub_zero, h.coeffEqSupport]
    exact ⟨zero_le, zero_le⟩
  | monomial_add a b f ha hb hf hm =>
    have hfaImpl : f.coeff a = 0 := by simpa using ha
    have argInProof_12 : ∀ m, ‖f.coeff m‖ ≤ 1 := by
      intro m
      by_cases charZeroSubEqZero : m = a
      · subst charZeroSubEqZero; simp [hfaImpl]
      · have := hA m
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm charZeroSubEqZero),
          zero_add] at this
    have isCoprimeAlgebraMap_2 : ∀ m, ‖(MvPolynomial.monomial a b).coeff m‖ ≤ 1 := by
      intro m
      rw [MvPolynomial.coeff_monomial]
      split_ifs with charZeroSubEqZero
      · subst charZeroSubEqZero
        have := hA a
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl, hfaImpl, add_zero] at this
      · simp
    obtain ⟨hm1, hm2Impl⟩ := hm isCoprimeAlgebraMap_2
    obtain ⟨hf1, hf2⟩ := hf argInProof_12
    set M := MvPolynomial.aeval x (MvPolynomial.monomial a b)
    set f' := MvPolynomial.aeval x f
    set matrixInProof_35 := MvPolynomial.aeval x (MvPolynomial.pderiv 2 (MvPolynomial.monomial a b))
    set differentiableOnGtEval := MvPolynomial.aeval x (MvPolynomial.pderiv 2 f)
    have hsum : MvPolynomial.aeval x (MvPolynomial.monomial a b + f) = M + f' := map_add _ _ _
    have hMvPolynomialIdentity_28 : MvPolynomial.aeval x (MvPolynomial.pderiv 2 (MvPolynomial.monomial a b + f)) =
        matrixInProof_35 + differentiableOnGtEval := by rw [map_add, map_add]
    rw [hsum, hMvPolynomialIdentity_28]
    refine ⟨?_, w.map_add_le hm2Impl hf2⟩
    have e1 := h.add M f'
    have hidImpl : e (M + f') - (matrixInProof_35 + differentiableOnGtEval) * e (x 2) =
        (e (M + f') - e M - e f') + (e M - matrixInProof_35 * e (x 2)) + (e f' - differentiableOnGtEval * e (x 2)) := by ring
    rw [hidImpl]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) hm1) hf1
    calc π * max (w M) (w f') ≤ π * 1 := mul_le_mul_right (max_le (hI _ isCoprimeAlgebraMap_2) (hI _ argInProof_12)) π
      _ = π := mul_one π
  | mul_X q n hq =>
    have hALeAdd : ∀ m, ‖q.coeff m‖ ≤ 1 := by
      intro m
      have := hA (m + Finsupp.single n 1)
      rwa [MvPolynomial.coeff_mul_X] at this
    obtain ⟨hq1Impl, hq2Impl⟩ := hq hALeAdd
    have hqw := hI q hALeAdd
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      MvPolynomial.aeval_X]
    set Q := MvPolynomial.aeval x q
    set matrixLog_2 := MvPolynomial.aeval x (MvPolynomial.pderiv 2 q)
    set dX := MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K))
    refine ⟨?_, w.map_add_le ?_ ?_⟩
    · have e1 := h.mul Q (x n)
      rw [hx n] at e1
      have hidImpl : e (Q * x n) - (Q * dX + x n * matrixLog_2) * e (x 2) =
          (e (Q * x n) - Q * (dX * e (x 2)) - x n * e Q) + x n * (e Q - matrixLog_2 * e (x 2)) := by ring
      rw [hidImpl]
      refine w.map_add_le (e1.trans ?_) ?_
      · calc π * (w Q * w (x n)) ≤ π * 1 := mul_le_mul_right (mul_le_one' hqw (hxw n)) π
          _ = π := mul_one π
      · rw [map_mul]
        calc w (x n) * w (e Q - matrixLog_2 * e (x 2)) ≤ 1 * π := mul_le_mul' (hxw n) hq1Impl
          _ = π := one_mul π
    · rw [map_mul]; exact mul_le_one' hqw (hx1 n)
    · rw [map_mul]; exact mul_le_one' (hxw n) hq2Impl

theorem aevalIdentity_42 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a b : L)
    (A : MvPolynomial (Fin 3) R) :
    derivative (MvPolynomial.aeval ![C a, C b, (X : L[X])] A) =
      MvPolynomial.aeval ![C a, C b, (X : L[X])] (MvPolynomial.pderiv 2 A) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, map_add,
      derivative_mul, hA]
    fin_cases n <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem mvPolynomialIdentity_23 {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] (a b : L) (t : F) (A : MvPolynomial (Fin 3) K) :
    aeval t (MvPolynomial.aeval ![C a, C b, (X : L[X])] A) =
      MvPolynomial.aeval ![algebraMap L F a, algebraMap L F b, t] A := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, hA]
    fin_cases n <;> simp

theorem mvPolynomialIdentity_18 {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] (a b : L) (A : MvPolynomial (Fin 3) K) :
    (MvPolynomial.aeval ![C a, C b, (X : L[X])] A).map (algebraMap L F) =
      MvPolynomial.aeval ![C (algebraMap L F a), C (algebraMap L F b), (X : F[X])] A := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, hA, Polynomial.map_mul]
    fin_cases n <;> simp

end padicAlgCl_8

namespace padicAlgCl_8

theorem mvPolynomialNeZero_67 {K F : Type} [NormedField K] [CharZero K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z η : F) (Φ : MvPolynomial (Fin 3) K)
    (mvPolynomialInProof_1021 : ∀ P : K[X], w (aeval z P) = P.support.sup fun n => w (algebraMap K F (P.coeff n)))
    (gen : K⟮z, η⟯ = ⊤) (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (root : η = MvPolynomial.aeval ![z, 0, η] Φ)
    (least : (X - MvPolynomial.aeval ![C z, C 0, X] Φ : F[X]).natDegree = finrank K⟮z⟯ F) :
    1 - MvPolynomial.aeval ![z, 0, η] (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have : CharZero K⟮z⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮z⟯).injective
  set lowOnePoint : K⟮z⟯ := AdjoinSimple.gen K z
  set g : (K⟮z⟯)[X] := X - MvPolynomial.aeval ![C lowOnePoint, C 0, X] Φ with hg
  have hIntermediateFieldMembership : algebraMap K⟮z⟯ F lowOnePoint = z := rfl
  have hmapImpl : g.map (algebraMap K⟮z⟯ F) = X - MvPolynomial.aeval ![C z, C 0, X] Φ := by
    rw [hg, Polynomial.map_sub, Polynomial.map_X, mvPolynomialIdentity_18, hIntermediateFieldMembership, map_zero]
  have hdegImpl : g.natDegree = finrank K⟮z⟯ F := by
    rw [← least, ← hmapImpl, Polynomial.natDegree_map]
  have logHeightLeFinrank : ∀ t : F, aeval t g = t - MvPolynomial.aeval ![z, 0, t] Φ := by
    intro t; rw [hg, map_sub, aeval_X, mvPolynomialIdentity_23, hIntermediateFieldMembership, map_zero]
  have hAevalIdentity_42 : ∀ t : F, aeval t (derivative g) =
      1 - MvPolynomial.aeval ![z, 0, t] (MvPolynomial.pderiv 2 Φ) := by
    intro t; rw [hg, derivative_sub, derivative_X, aevalIdentity_42, map_sub, map_one, mvPolynomialIdentity_23, hIntermediateFieldMembership,
      map_zero]
  have hEqInProof_45 : aeval η g = 0 := by rw [logHeightLeFinrank, ← root, sub_self]
  rw [← hAevalIdentity_42]
  by_cases hg0 : g = 0
  · exfalso
    have h0 := hAevalIdentity_42 0
    rw [hg0, derivative_zero, map_zero] at h0
    set B := MvPolynomial.pderiv 2 Φ
    set P : K[X] := MvPolynomial.aeval ![(X : K[X]), 0, 0] B with hP
    have hPz : MvPolynomial.aeval ![z, 0, 0] B = aeval z P := by
      rw [hP, MvPolynomial.comp_aeval_apply]
      have : (fun i => aeval z (![(X : K[X]), 0, 0] i)) = ![z, 0, 0] := by
        funext i; fin_cases i <;> simp
      rw [this]
    have hP0 : P.coeff 0 = Φ.coeff (Finsupp.single 2 1) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hP,
        MvPolynomial.comp_aeval_apply]
      have : (fun i => (aeval (0 : K)) (![(X : K[X]), 0, 0] i)) = 0 := by
        funext i; fin_cases i <;> simp
      rw [this, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
      simp
    have hc : (1 - P).coeff 0 ≠ 0 := by
      rw [coeff_sub, AddMonoidAlgebra.coeff_one_zero, hP0, sub_ne_zero]
      intro h1; rw [← h1, norm_one] at one; exact lt_irrefl _ one
    have hw : w (aeval z (1 - P)) ≠ 0 := by
      rw [mvPolynomialInProof_1021]
      intro h2
      have h3 := Finset.le_sup (f := fun n => w (algebraMap K F ((1 - P).coeff n)))
        (mem_support_iff.2 hc)
      rw [h2] at h3
      exact ((Valuation.ne_zero_iff w).2 ((octic_map_nonzero _).2 hc)) (le_antisymm h3 zero_le)
    apply hw
    rw [map_sub, map_one, ← hPz, ← h0, Valuation.map_zero]
  · have hint : IsIntegral K⟮z⟯ η := IsAlgebraic.isIntegral ⟨g, hg0, hEqInProof_45⟩
    obtain ⟨q, hq⟩ := minpoly.dvd K⟮z⟯ η hEqInProof_45
    have htop : K⟮z⟯⟮η⟯ = ⊤ := by
      have h := adjoin_simple_adjoin_simple K (α := z) η
      rw [gen] at h
      rw [eq_top_iff]; intro y _
      have : y ∈ (K⟮z⟯⟮η⟯).restrictScalars K := by rw [h]; trivial
      exact this
    have hMinpolyIdentity_10 : (minpoly K⟮z⟯ η).natDegree = finrank K⟮z⟯ F := by
      rw [← adjoin.finrank hint, htop, finrank_top']
    have hμ0 : minpoly K⟮z⟯ η ≠ 0 := minpoly.ne_zero hint
    have hq0Impl : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hg0 hq
    have hPolynomialIntegral : q.natDegree = 0 := by
      have := congrArg natDegree hq
      rw [natDegree_mul hμ0 hq0Impl, hdegImpl, ← hMinpolyIdentity_10] at this
      omega
    rw [hq, derivative_mul, eq_C_of_natDegree_eq_zero hPolynomialIntegral, derivative_C, mul_zero, add_zero,
      map_mul, aeval_C]
    refine mul_ne_zero ?_ ?_
    · exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
        (minpoly.aeval K⟮z⟯ η)
    · rw [Ne, map_eq_zero]
      intro h0; apply hq0Impl
      rw [eq_C_of_natDegree_eq_zero hPolynomialIntegral, h0, C_0]

end padicAlgCl_8
theorem padicAlgCl_8 : OverValuationCondition_4 := by
  intro p _ F _ _ D z η Φ w δ δ' he padicAlgCl_22 hDz _ _ mvPolynomialInProof_1021 hloc hδ hLe_2 hcst
  obtain ⟨φ, hφ⟩ : ∃ φ : F, φ = (δ' z - δ z) / D z := ⟨_, rfl⟩
  refine ⟨φ, ?_⟩
  obtain ⟨e, measurableEquivPiFinSuccAbove⟩ : ∃ e : F → F, ∀ g, e g = δ' g - δ g - φ * D g := ⟨_, fun _ => rfl⟩
  have hE : padicAlgCl_8.NormedFieldValuationMaxPadicAlgCl (PadicAlgCl p) w (w p) e :=
    { add := fun g h => by
        have hidImpl : e (g + h) - e g - e h =
            (δ' (g + h) - δ' g - δ' h) - (δ (g + h) - δ g - δ h) := by
          simp only [measurableEquivPiFinSuccAbove, map_add]; ring
        rw [hidImpl]; exact w.map_sub_le (hLe_2.add g h) (hδ.add g h)
      mul := fun g h => by
        have hidImpl : e (g * h) - g * e h - h * e g =
            (δ' (g * h) - g * δ' h - h * δ' g) - (δ (g * h) - g * δ h - h * δ g) := by
          simp only [measurableEquivPiFinSuccAbove, Derivation.leibniz, smul_eq_mul]; ring
        rw [hidImpl]; exact w.map_sub_le (hLe_2.mul g h) (hδ.mul g h)
      coeffEqSupport := fun t => by rw [measurableEquivPiFinSuccAbove, hcst t, sub_self, Derivation.map_algebraMap, mul_zero,
        sub_zero] }
  have hValueEqZero_24 : e z = 0 := by rw [measurableEquivPiFinSuccAbove, hφ, div_mul_cancel₀ _ hDz, sub_self]
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F 0 / z, η] := ⟨_, rfl⟩
  have univGtEval : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have hMvPolynomialIdentity_56 : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  have hI : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      w (MvPolynomial.aeval x A) ≤ 1 := fun A hA =>
    hloc _ ⟨A, 1, hA, univGtEval, hMvPolynomialIdentity_56, by rw [hx, map_one, div_one]⟩
  have hxe : ∀ n, e (x n) = MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p))) *
        e (x 2) := by
    intro n; fin_cases n <;> simp [hx, hValueEqZero_24, MvPolynomial.pderiv_X, hE.aevalIff]
  have hx1 : ∀ n, w (MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p)))) ≤ 1 := by
    intro n; fin_cases n <;> simp [MvPolynomial.pderiv_X]
  have hxw : ∀ n, w (x n) ≤ 1 := by
    intro n
    have := hI (MvPolynomial.X n) (fun m => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at this
  have hx2 : x 2 = η := by rw [hx]; rfl
  have hzw : w z ≤ 1 := by have := hxw 0; rwa [hx] at this
  have chain := hE.differentialEqAevalAeval x hI hxe hx1 hxw
  set U := MvPolynomial.aeval x (MvPolynomial.pderiv 2 Φ) with hU
  have h1 : w (e η - U * e η) ≤ w p := by
    have := (chain Φ he.int).1
    rwa [show MvPolynomial.aeval x Φ = η by rw [hx]; exact he.root.symm, hx2] at this
  have hUne : 1 - U ≠ 0 := by
    have oneLeExpExp := he.root
    rw [map_zero, zero_div] at oneLeExpExp
    have hIsLeastSubsetS := he.least
    rw [map_zero, zero_div] at hIsLeastSubsetS
    have := padicAlgCl_8.mvPolynomialNeZero_67 w z η Φ mvPolynomialInProof_1021 he.gen he.one oneLeExpExp hIsLeastSubsetS
    rwa [hU, hx, map_zero, zero_div]
  have hBint : ∀ m, ‖(1 - MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (univGtEval m) ?_)
    rw [norm_neg, norm_mul]
    have h2 : ‖((m 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
      push_cast at this; exact this
    calc _ ≤ 1 * 1 := mul_le_mul (he.int _) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB0 : ‖(1 - MvPolynomial.pderiv 2 Φ).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, sub_eq_add_neg]
    simp only [AddMonoidAlgebra.coeff_one_zero, zero_add, Finsupp.coe_zero, Pi.zero_apply,
      CharP.cast_eq_zero, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, norm_neg]
    · exact max_eq_left he.one.le
    · rw [norm_one, norm_neg]; exact he.one.ne'
  have hUinv : w (1 - U)⁻¹ ≤ 1 := by
    refine hloc _ ⟨1, 1 - MvPolynomial.pderiv 2 Φ, univGtEval, hBint, hB0, ?_⟩
    rw [map_one, map_sub, map_one, one_div, hU, hx]
  have hExpEqExpLeExp_5 : w (e η) ≤ w p := by
    have hidImpl : e η = (1 - U)⁻¹ * (e η - U * e η) := by
      rw [show e η - U * e η = (1 - U) * e η by ring, inv_mul_cancel_left₀ hUne]
    rw [hidImpl, map_mul]
    calc _ ≤ 1 * w p := mul_le_mul' hUinv h1
      _ = w p := one_mul _
  have finsuppSingle_53 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      w (e (MvPolynomial.aeval x A)) ≤ w p := by
    intro A hA
    obtain ⟨c1, c2⟩ := chain A hA
    have hidImpl : e (MvPolynomial.aeval x A) =
        (e (MvPolynomial.aeval x A) - MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2)) +
          MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2) := by ring
    rw [hidImpl]
    refine w.map_add_le c1 ?_
    rw [map_mul, hx2]
    calc _ ≤ 1 * w p := mul_le_mul' c2 hExpEqExpLeExp_5
      _ = w p := one_mul _
  have hZModGt : ∀ u ∈ detLog z (0 : PadicAlgCl p) η, w (e u) ≤ w p := by
    rintro u ⟨A, B, hA, hB, hB0', rfl⟩
    rw [← hx]
    by_cases hunitInProof_5 : MvPolynomial.aeval x B = 0
    · rw [hunitInProof_5, div_zero, hE.aevalIff, Valuation.map_zero]; exact zero_le
    have hMvPolynomialNeValuation : w (MvPolynomial.aeval x B) ≠ 0 := (Valuation.ne_zero_iff w).2 hunitInProof_5
    have hwB : w (MvPolynomial.aeval x B) = 1 := by
      refine le_antisymm (hI B hB) ?_
      have := hloc _ ⟨1, B, univGtEval, hB, hB0', rfl⟩
      rw [← hx, map_one, one_div, map_inv₀] at this
      calc 1 = w (MvPolynomial.aeval x B) * (w (MvPolynomial.aeval x B))⁻¹ :=
            (mul_inv_cancel₀ hMvPolynomialNeValuation).symm
        _ ≤ w (MvPolynomial.aeval x B) * 1 := mul_le_mul_right this _
        _ = _ := mul_one _
    have hu1 : w (MvPolynomial.aeval x A / MvPolynomial.aeval x B) ≤ 1 :=
      hloc _ ⟨A, B, hA, hB, hB0', by rw [hx]⟩
    have e1 := hE.mul (MvPolynomial.aeval x A / MvPolynomial.aeval x B) (MvPolynomial.aeval x B)
    rw [div_mul_cancel₀ _ hunitInProof_5] at e1
    set u := MvPolynomial.aeval x A / MvPolynomial.aeval x B
    set b := MvPolynomial.aeval x B
    have hidImpl : b * e u = e (MvPolynomial.aeval x A) - u * e b -
        (e (MvPolynomial.aeval x A) - u * e b - b * e u) := by ring
    have key : w (b * e u) ≤ w p := by
      rw [hidImpl]
      refine w.map_sub_le (w.map_sub_le (finsuppSingle_53 A hA) ?_) ?_
      · rw [map_mul]
        calc _ ≤ 1 * w p := mul_le_mul' hu1 (finsuppSingle_53 B hB)
          _ = w p := one_mul _
      · calc _ ≤ w p * (w u * w b) := e1
          _ ≤ w p * (1 * 1) := mul_le_mul_right (mul_le_mul' hu1 hwB.le) _
          _ = w p := by rw [mul_one, mul_one]
    rwa [map_mul, hwB, one_mul] at key
  intro g
  rw [← measurableEquivPiFinSuccAbove]
  by_cases hg : g = 0
  · rw [hg, hE.aevalIff, Valuation.map_zero]; exact zero_le
  obtain ⟨P, Q, -, hP, hQ, hu, hu'⟩ := padicAlgCl_22 g hg
  have hPz : aeval z P ≠ 0 := fun h => he.free ⟨P, hP, h⟩
  have hQz : aeval z Q ≠ 0 := fun h => he.free ⟨Q, hQ, h⟩
  have aevalEqEvalEval : ∀ R : (PadicAlgCl p)[X], w (e (aeval z R)) ≤ w p * w (aeval z R) := fun R => by
    rw [mvPolynomialInProof_1021 R]; exact hE.starRingEndEqPadicAlgCl hzw hValueEqZero_24 R
  have hR := hE.evalLePow hQz (aevalEqEvalEval P) (aevalEqEvalEval Q)
  have heuImpl := hZModGt _ hu
  have hAlgebraMapIdentity_150 := hloc _ hu
  have hHuIdentity_7 := hloc _ hu'
  have hu0 : g * aeval z Q / aeval z P ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hgu : g = g * aeval z Q / aeval z P * (aeval z P / aeval z Q) := by
    field_simp
  have hinv : aeval z P / (g * aeval z Q) = (g * aeval z Q / aeval z P)⁻¹ := (inv_div _ _).symm
  rw [hinv, map_inv₀] at hHuIdentity_7
  generalize g * aeval z Q / aeval z P = u at hgu heuImpl hAlgebraMapIdentity_150 hHuIdentity_7 hu0
  generalize aeval z P / aeval z Q = r at hgu hR
  have hValuationDistinct_63 : w u ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hwu : w u = 1 := by
    refine le_antisymm hAlgebraMapIdentity_150 ?_
    calc 1 = w u * (w u)⁻¹ := (mul_inv_cancel₀ hValuationDistinct_63).symm
      _ ≤ w u * 1 := mul_le_mul_right hHuIdentity_7 _
      _ = w u := mul_one _
  subst hgu
  have e1 := hE.mul u r
  have hidImpl : e (u * r) = (e (u * r) - u * e r - r * e u) + u * e r + r * e u := by ring
  rw [hidImpl, map_mul w u r, hwu, one_mul]
  rw [hwu, one_mul] at e1
  refine w.map_add_le (w.map_add_le e1 ?_) ?_
  · rw [map_mul, hwu, one_mul]; exact hR
  · rw [map_mul, mul_comm]; exact mul_le_mul' heuImpl le_rfl

end Arithmetic.PadicValuationGraphs
end
end

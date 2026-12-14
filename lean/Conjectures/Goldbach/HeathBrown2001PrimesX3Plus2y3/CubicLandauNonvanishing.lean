import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicDedekindContinuation

/-!
# Landau Nonvanishing at `s = 1` for Real-Quadratic Cubic Ray-Class L-Functions (Case B)

Proves nonvanishing at `s = 1` for Case B real-quadratic ray-class characters `χ : RayChar M`
(`χ.isNontrivial`, `¬ χ.sq.isNontrivial`, `sqShift χ = 0`) given a holomorphic continuation
of `rayHeckeL χ 0 0` to `{Re(s) > 1/3}` (or `{Re(s) > 0}`):

1. Case B character algebra: `χ(fundUnit) = 1`, `χ(-1) ∈ {1, -1}`, and
   `rayGrossenchar χ 0 0 z ∈ {1, -1, 0}` for all `z : CubicInt`.
2. Dirichlet product `ζ_K(s) * L(s, χ, 0, 0) = ∑ a(n) * n^(-s)` for `Re(s) > 1`, where
   `a(n)` is a nonnegative real (in fact natural) number and `a(m^2) ≥ idealNormCount m`
   for every `m ≥ 1`.
3. General Landau theorem for nonnegative Dirichlet series: if `∑ a(n) * n^(-s)` with
   `a(n) ≥ 0` extends holomorphically to `{Re(s) > σ₀}` with `σ₀ < σ₁ < 2`, then
   `∑ a(n) * n^(-σ₁)` converges.
4. Divergence of `∑ idealNormCount m * m^(-1)` from the simple pole of `ζ_K(s)` at `s = 1`,
   yielding `rayHeckeLExt χ 0 0 1 ≠ 0` for Case B (unconditionally for even `χ`, and
   conditionally on `exists_holomorphic_ext_rayHeckeL_odd` for odd `χ`).
-/

namespace HeathBrown2001

open Complex Filter Topology BigOperators
open scoped Classical

/-! ## Section 1: Case B Character Algebra -/

/-- For a Case B character (`¬ χ.sq.isNontrivial` and `sqShift χ = 0`),
    `χ(fundUnit) = 1`. -/
lemma caseB_fundUnit_eq_one {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hsq : ¬ χ.sq.isNontrivial) (hsh : sqShift χ = 0) :
    χ.val CubicInt.fundUnit = 1 := by
  have hsq_fu : χ.sq.val CubicInt.fundUnit = 1 := by
    rw [rayGrossenchar_trivial_eq_of_not_isNontrivial hM hsq]
    have hfu1 : CubicInt.fundUnit.norm.natAbs = 1 := by
      unfold CubicInt.fundUnit CubicInt.norm; norm_num
    have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by
      rw [hfu1]; exact Nat.coprime_one_left M
    unfold RayChar.trivial; dsimp only; split_ifs; rfl
  have hth_sq : thetaOf χ.sq = 0 := by
    unfold thetaOf; rw [hsq_fu, Complex.arg_one]; simp
  have hth : thetaOf χ = 0 := by
    have h2 := two_mul_thetaOf_eq χ
    rw [hsh, hth_sq] at h2
    simp at h2
    linarith
  have hspec := thetaOf_spec χ
  rw [hth] at hspec
  simpa using hspec

/-- For any ray character `χ`, `χ(-1) = 1 ∨ χ(-1) = -1`. -/
lemma caseB_neg_one_eq_one_or_neg_one {M : ℕ} (χ : RayChar M) :
    χ.val (-1) = 1 ∨ χ.val (-1) = -1 := by
  have hsq : (χ.val (-1)) ^ 2 = 1 := χ.val_neg_one_sq
  exact sq_eq_one_iff.mp hsq

/-- For a Case B character, `rayGrossenchar χ 0 0 z` takes values in `{1, -1, 0}`. -/
lemma caseB_rayGrossenchar_values {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hsq : ¬ χ.sq.isNontrivial) (hsh : sqShift χ = 0) (z : CubicInt) :
    rayGrossenchar χ 0 0 z = 1 ∨ rayGrossenchar χ 0 0 z = -1 ∨ rayGrossenchar χ 0 0 z = 0 := by
  have hsq_eq : (rayGrossenchar χ 0 0 z) ^ 2 = rayGrossenchar (RayChar.trivial M) 0 0 z := by
    rw [rayGrossenchar_sq χ 0 0 z, hsh]
    simp only [mul_zero, zero_add]
    exact rayGrossenchar_eq_trivial_of_not_isNontrivial hM hsq 0 0 z
  by_cases hz : z = 0
  · subst hz
    right; right
    unfold rayGrossenchar grossencharReal; simp
  · by_cases hcop : Nat.Coprime z.norm.natAbs M
    · have htriv1 : rayGrossenchar (RayChar.trivial M) 0 0 z = 1 := by
        have hfu1 : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
          unfold RayChar.trivial; dsimp only
          have h1 : CubicInt.fundUnit.norm.natAbs = 1 := by
            unfold CubicInt.fundUnit CubicInt.norm; norm_num
          have hc : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by
            rw [h1]; exact Nat.coprime_one_left M
          split_ifs; rfl
        have hneg1 : (RayChar.trivial M).val (-1) = 1 := by
          unfold RayChar.trivial; dsimp only
          have h1 : (-1 : CubicInt).norm.natAbs = 1 := by
            unfold CubicInt.norm; norm_num
          have hc : Nat.Coprime (-1 : CubicInt).norm.natAbs M := by
            rw [h1]; exact Nat.coprime_one_left M
          split_ifs; rfl
        rw [rayGrossenchar_zero_zero_eq_val hfu1 hneg1 hz]
        unfold RayChar.trivial; dsimp only; split_ifs; rfl
      rw [htriv1] at hsq_eq
      rcases sq_eq_one_iff.mp hsq_eq with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)
    · right; right
      unfold rayGrossenchar
      rw [χ.eq_zero_of_not_coprime z hcop, zero_mul]

/-! ## Section 2: Dirichlet Product `ζ_K(s) * L(s, χ, 0, 0)` -/

/-- Dirichlet convolution coefficient of `ζ_K(s) * L(s, χ, 0, 0)`. -/
noncomputable def landauConvCoeff {M : ℕ} (χ : RayChar M) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (idealNormCount d : ℂ) * rayIdealCoeff χ 0 0 (n / d)

lemma landauConvCoeff_zero {M : ℕ} (χ : RayChar M) :
    landauConvCoeff χ 0 = 0 := by
  unfold landauConvCoeff; simp

/-- Prime-power local sum `∑_{r = 0}^e c^r` for `c ∈ {1, -1, 0}` is a natural number,
    and is at least `1` whenever `e` is even. -/
private lemma local_geom_sum_nat_of_values {c : ℂ} (hc : c = 1 ∨ c = -1 ∨ c = 0) (e : ℕ) :
    ∃ m : ℕ, (∑ r ∈ Finset.range (e + 1), c ^ r) = (m : ℂ) ∧ (Even e → 1 ≤ m) := by
  rcases hc with rfl | rfl | rfl
  · refine ⟨e + 1, ?_, fun _ => Nat.succ_pos e⟩
    simp
  · refine ⟨if Even e then 1 else 0, ?_, fun he => by simp [he]⟩
    induction e with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hnot : ¬ Even (k + 1) := by
          rcases hk with ⟨t, rfl⟩; intro ⟨u, hu⟩; omega
        have hpow : (-1 : ℂ) ^ (k + 1) = -1 := by
          rcases hk with ⟨t, rfl⟩
          rw [pow_succ, ← two_mul, pow_mul]; norm_num
        simp [hk, hnot, hpow]
      · have hev : Even (k + 1) := by
          have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          rcases hodd with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
        have hpow : (-1 : ℂ) ^ (k + 1) = 1 := by
          rcases hev with ⟨t, ht⟩
          rw [ht, ← two_mul, pow_mul]; norm_num
        simp [hk, hev, hpow]
  · refine ⟨1, ?_, fun _ => le_rfl⟩
    rw [Finset.sum_range_succ']
    simp

/-- For a fundamental-domain element `w`, the divisor sum `∑_{z₁ * z₂ ~ w} ψ(z₂)`
    factors over canonical primes dividing `w`. -/
private lemma divisor_sum_eq_prod_canonPrimes {M : ℕ} (χ : RayChar M) {n : ℕ} (_hn : 1 ≤ n)
    {w : CubicInt} (hw : w ∈ idealNormFinset n) :
    (∑ p ∈ (fundDomainFinset (n : ℝ) ×ˢ fundDomainFinset (n : ℝ)).filter
        (fun p => canonRep (p.1 * p.2) = w),
      rayGrossenchar χ 0 0 p.2) =
    ∏ π ∈ canonPrimesLe n,
      ∑ r ∈ Finset.range (canonMultiplicity π w + 1), (rayGrossenchar χ 0 0 π) ^ r := by
  set S : Finset CubicInt := canonPrimesLe n
  have hS : ∀ π ∈ S, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
  have hw_fd : w ∈ fundDomainFinset (n : ℝ) := (Finset.mem_filter.mp hw).1
  have hw_dom : inFundDomain w := (mem_fundDomainFinset.mp hw_fd).1
  have hw_norm : w.norm.natAbs = n := (Finset.mem_filter.mp hw).2
  have hw_fac : w = canonRep (∏ π ∈ S, π ^ canonMultiplicity π w) :=
    eq_canonRep_prod_canonPrimesLe hw_fd
  -- Rewrite RHS as sum over `k ∈ Fintype.piFinset (fun π : S => Finset.range (canonMultiplicity π w + 1))`.
  have hRHS : (∏ π ∈ S, ∑ r ∈ Finset.range (canonMultiplicity π w + 1), (rayGrossenchar χ 0 0 π) ^ r) =
      ∑ k ∈ Fintype.piFinset (fun π : S => Finset.range (canonMultiplicity π.1 w + 1)),
        ∏ π : S, (rayGrossenchar χ 0 0 π.1) ^ (k π) := by
    rw [← Finset.prod_coe_sort S]
    exact Finset.prod_univ_sum (fun π : S => Finset.range (canonMultiplicity π.1 w + 1))
      (fun π r => (rayGrossenchar χ 0 0 π.1) ^ r)
  rw [hRHS]
  -- Bijection between `k` and pairs `(z₁, z₂)` in `fundDomainFinset n` with `canonRep (z₁ * z₂) = w`.
  let toPair : (S → ℕ) → CubicInt × CubicInt := fun k =>
    (canonRep (∏ π : S, (π : CubicInt) ^ (canonMultiplicity π.1 w - k π)),
     canonRep (∏ π : S, (π : CubicInt) ^ (k π)))
  refine (Finset.sum_bij (fun k _ => toPair k) ?_ ?_ ?_ ?_).symm
  · intro k hk
    have hk_le : ∀ π : S, k π ≤ canonMultiplicity π.1 w := fun π =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk π))
    set p1 : CubicInt := ∏ π : S, (π : CubicInt) ^ (canonMultiplicity π.1 w - k π)
    set p2 : CubicInt := ∏ π : S, (π : CubicInt) ^ (k π)
    set pw : CubicInt := ∏ π ∈ S, π ^ canonMultiplicity π w
    have hprod_ne1 : p1 ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun π _ => pow_ne_zero _ (hS π.1 π.2).2.ne_zero
    have hprod_ne2 : p2 ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun π _ => pow_ne_zero _ (hS π.1 π.2).2.ne_zero
    have hprod_new : pw ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (hS π hπ).2.ne_zero
    have hmul_eq : p1 * p2 = pw := by
      dsimp only [p1, p2, pw]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun π _ => ?_
      rw [← pow_add, Nat.sub_add_cancel (hk_le π)]
    set z1 : CubicInt := canonRep p1
    set z2 : CubicInt := canonRep p2
    have htoPair : toPair k = (z1, z2) := rfl
    have hdom1 : inFundDomain z1 := canonRep_inFundDomain hprod_ne1
    have hdom2 : inFundDomain z2 := canonRep_inFundDomain hprod_ne2
    have hne1 : z1 ≠ 0 := canonRep_ne_zero hprod_ne1
    have hne2 : z2 ≠ 0 := canonRep_ne_zero hprod_ne2
    have hne12 : z1 * z2 ≠ 0 := mul_ne_zero hne1 hne2
    have hassoc : Associated (z1 * z2) w := by
      have h12 : Associated (z1 * z2) pw := by
        rw [← hmul_eq]
        exact Associated.mul_mul (canonRep_associated hprod_ne1) (canonRep_associated hprod_ne2)
      have hw_assoc : Associated pw w := by
        have h' : Associated pw (canonRep pw) := (canonRep_associated hprod_new).symm
        rwa [← hw_fac] at h'
      exact h12.trans hw_assoc
    have hcr : canonRep (z1 * z2) = w := by
      exact (existsUnique_associated_inFundDomain (z1 * z2) hne12).unique
        ⟨canonRep_associated hne12, canonRep_inFundDomain hne12⟩ ⟨hassoc.symm, hw_dom⟩
    have hnorm_prod : z1.norm.natAbs * z2.norm.natAbs = n := by
      rw [← Int.natAbs_mul, ← CubicInt.norm_mul, ← canonRep_norm_natAbs, hcr, hw_norm]
    have hpos1 : 0 < z1.norm := norm_pos_of_inFundDomain hdom1
    have hpos2 : 0 < z2.norm := norm_pos_of_inFundDomain hdom2
    have hna1_pos : 1 ≤ z1.norm.natAbs := by omega
    have hna2_pos : 1 ≤ z2.norm.natAbs := by omega
    have hle1 : z1.norm.natAbs ≤ n := by
      calc z1.norm.natAbs = z1.norm.natAbs * 1 := (mul_one _).symm
        _ ≤ z1.norm.natAbs * z2.norm.natAbs := Nat.mul_le_mul_left _ hna2_pos
        _ = n := hnorm_prod
    have hle2 : z2.norm.natAbs ≤ n := by
      calc z2.norm.natAbs = 1 * z2.norm.natAbs := (one_mul _).symm
        _ ≤ z1.norm.natAbs * z2.norm.natAbs := Nat.mul_le_mul_right _ hna1_pos
        _ = n := hnorm_prod
    rw [htoPair, Finset.mem_filter, Finset.mem_product, mem_fundDomainFinset, mem_fundDomainFinset]
    refine ⟨⟨⟨hdom1, ?_⟩, ⟨hdom2, ?_⟩⟩, hcr⟩
    · have h1z : (z1.norm.natAbs : ℤ) = z1.norm := Int.natAbs_of_nonneg hpos1.le
      have h1r : (z1.norm : ℝ) = (z1.norm.natAbs : ℝ) := by rw [← Int.cast_natCast, h1z]
      rw [h1r]; exact_mod_cast hle1
    · have h2z : (z2.norm.natAbs : ℤ) = z2.norm := Int.natAbs_of_nonneg hpos2.le
      have h2r : (z2.norm : ℝ) = (z2.norm.natAbs : ℝ) := by rw [← Int.cast_natCast, h2z]
      rw [h2r]; exact_mod_cast hle2
  · intro k₁ _ k₂ _ heq
    have h2 : (toPair k₁).2 = (toPair k₂).2 := congrArg Prod.snd heq
    let e₁ : CubicInt → ℕ := fun π => if h : π ∈ S then k₁ ⟨π, h⟩ else 0
    let e₂ : CubicInt → ℕ := fun π => if h : π ∈ S then k₂ ⟨π, h⟩ else 0
    have hp1 : ∏ π : S, (π : CubicInt) ^ (k₁ π) = ∏ π ∈ S, π ^ (e₁ π) := by
      rw [← Finset.prod_attach S]; exact Finset.prod_congr rfl fun π _ => by simp [e₁, π.2]
    have hp2 : ∏ π : S, (π : CubicInt) ^ (k₂ π) = ∏ π ∈ S, π ^ (e₂ π) := by
      rw [← Finset.prod_attach S]; exact Finset.prod_congr rfl fun π _ => by simp [e₂, π.2]
    have hcr : canonRep (∏ π ∈ S, π ^ (e₁ π)) = canonRep (∏ π ∈ S, π ^ (e₂ π)) := by
      simpa only [toPair, hp1, hp2] using h2
    have hagree := canonRep_prod_pow_injective hS hcr
    funext π
    have := hagree π.1 π.2
    simpa [e₁, e₂, π.2] using this
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hcr⟩
    have hdom1 := (mem_fundDomainFinset.mp hp1).1
    have hdom2 := (mem_fundDomainFinset.mp hp2).1
    have hne1 : p.1 ≠ 0 := ne_zero_of_inFundDomain hdom1
    have hne2 : p.2 ≠ 0 := ne_zero_of_inFundDomain hdom2
    have hne12 : p.1 * p.2 ≠ 0 := mul_ne_zero hne1 hne2
    have hmult_add : ∀ π : CubicInt, canonMultiplicity π p.1 + canonMultiplicity π p.2 = canonMultiplicity π w := by
      intro π
      rw [← canonMultiplicity_mul hne1 hne2, ← hcr]
      exact (canonMultiplicity_eq_of_associated (canonRep_ne_zero hne12) hne12 (canonRep_associated hne12)).symm
    refine ⟨fun π : S => canonMultiplicity π.1 p.2, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro π
      rw [Finset.mem_range]
      have := hmult_add π.1
      omega
    · have hp1_fac := eq_canonRep_prod_canonPrimesLe hp1
      have hp2_fac := eq_canonRep_prod_canonPrimesLe hp2
      ext1
      · dsimp only [toPair]
        conv_rhs => rw [hp1_fac]
        congr 1
        rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun π _ => ?_
        have := hmult_add π.1
        congr 1; omega
      · dsimp only [toPair]
        conv_rhs => rw [hp2_fac]
        congr 1
        rw [← Finset.prod_coe_sort S]
  · intro k _
    dsimp only [toPair]
    rw [rayGrossenchar_canonRep]
    have hmul_prod : ∀ (T : Finset S),
        rayGrossenchar χ 0 0 (∏ π ∈ T, (π.1 : CubicInt) ^ (k π)) =
        ∏ π ∈ T, (rayGrossenchar χ 0 0 π.1) ^ (k π) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [rayGrossenchar_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, rayGrossenchar_mul, ih]
        congr 1
        induction (k a) with
        | zero => simp [rayGrossenchar_one]
        | succ m ihm => rw [pow_succ, pow_succ, rayGrossenchar_mul, ihm]
    exact (hmul_prod Finset.univ).symm

/-- For Case B characters, `landauConvCoeff χ n` is a natural number cast `(aNat n : ℂ)`
    for every `n : ℕ`, and `idealNormCount m ≤ aNat (m ^ 2)` for every `m ≥ 1`. -/
theorem caseB_landauConvCoeff_nat_and_sq_ge {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hsq : ¬ χ.sq.isNontrivial) (hsh : sqShift χ = 0) :
    ∃ aNat : ℕ → ℕ,
      aNat 0 = 0 ∧
      (∀ n : ℕ, landauConvCoeff χ n = (aNat n : ℂ)) ∧
      (∀ m : ℕ, 1 ≤ m → idealNormCount m ≤ aNat (m ^ 2)) := by
  -- First express `landauConvCoeff χ n` for `n ≥ 1` as a sum over `w ∈ idealNormFinset n`
  -- of `∏ π ∈ canonPrimesLe n, ∑ r ∈ range (canonMultiplicity π w + 1), ψ(π)^r`.
  have hfactor : ∀ n : ℕ, 1 ≤ n →
      landauConvCoeff χ n =
      ∑ w ∈ idealNormFinset n,
        ∏ π ∈ canonPrimesLe n,
          ∑ r ∈ Finset.range (canonMultiplicity π w + 1), (rayGrossenchar χ 0 0 π) ^ r := by
    intro n hn
    -- Expand `landauConvCoeff χ n` as a sum over pairs `(z₁, z₂)` in `fundDomainFinset n` with `N(z₁)*N(z₂) = n`.
    have hexpand : landauConvCoeff χ n =
        ∑ p ∈ (fundDomainFinset (n : ℝ) ×ˢ fundDomainFinset (n : ℝ)).filter
            (fun p => p.1.norm.natAbs * p.2.norm.natAbs = n),
          rayGrossenchar χ 0 0 p.2 := by
      unfold landauConvCoeff idealNormCount rayIdealCoeff
      have h1 : ∀ d ∈ n.divisors,
          ((idealNormFinset d).card : ℂ) * (∑ z₂ ∈ idealNormFinset (n / d), rayGrossenchar χ 0 0 z₂) =
          ∑ p ∈ idealNormFinset d ×ˢ idealNormFinset (n / d), rayGrossenchar χ 0 0 p.2 := by
        intro d _
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨z₁, z₂⟩
        simp only [Finset.mem_biUnion, Finset.mem_product, idealNormFinset, Finset.mem_filter,
          Nat.mem_divisors]
        constructor
        · rintro ⟨d, ⟨hdvd, _⟩, ⟨⟨hz1_fd, hz1_n⟩, ⟨hz2_fd, hz2_n⟩⟩⟩
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
          have hnd_le : n / d ≤ n := Nat.div_le_self n d
          have hprod : z₁.norm.natAbs * z₂.norm.natAbs = n := by
            rw [hz1_n, hz2_n]; exact Nat.mul_div_cancel' hdvd
          refine ⟨⟨?_, ?_⟩, hprod⟩
          · rw [mem_fundDomainFinset] at hz1_fd ⊢
            exact ⟨hz1_fd.1, hz1_fd.2.trans (by exact_mod_cast hd_le)⟩
          · rw [mem_fundDomainFinset] at hz2_fd ⊢
            exact ⟨hz2_fd.1, hz2_fd.2.trans (by exact_mod_cast hnd_le)⟩
        · rintro ⟨⟨hz1_fd, hz2_fd⟩, hprod⟩
          refine ⟨z₁.norm.natAbs, ⟨⟨z₂.norm.natAbs, hprod.symm⟩, by omega⟩, ⟨?_, ?_⟩⟩
          · rw [mem_fundDomainFinset] at hz1_fd ⊢
            have hpos1 := norm_pos_of_inFundDomain hz1_fd.1
            have h1z : (z₁.norm.natAbs : ℤ) = z₁.norm := Int.natAbs_of_nonneg hpos1.le
            have h1r : (z₁.norm : ℝ) = (z₁.norm.natAbs : ℝ) := by rw [← Int.cast_natCast, h1z]
            exact ⟨⟨hz1_fd.1, h1r.le⟩, rfl⟩
          · rw [mem_fundDomainFinset] at hz2_fd ⊢
            have hpos1 := norm_pos_of_inFundDomain (mem_fundDomainFinset.mp hz1_fd).1
            have hna1_pos : 0 < z₁.norm.natAbs := by omega
            have hdiv : n / z₁.norm.natAbs = z₂.norm.natAbs := by
              rw [← hprod, Nat.mul_div_cancel_left _ hna1_pos]
            have hpos2 := norm_pos_of_inFundDomain hz2_fd.1
            have h2z : (z₂.norm.natAbs : ℤ) = z₂.norm := Int.natAbs_of_nonneg hpos2.le
            have h2r : (z₂.norm : ℝ) = (z₂.norm.natAbs : ℝ) := by rw [← Int.cast_natCast, h2z]
            rw [hdiv]
            exact ⟨⟨hz2_fd.1, h2r.le⟩, rfl⟩
      · intro d₁ _ d₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_product, idealNormFinset,
          Finset.mem_filter]
        rintro ⟨z₁, z₂⟩ ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
        exact hne (h1.symm.trans h2)
    rw [hexpand]
    -- Partition the pairs by `w = canonRep (p.1 * p.2) ∈ idealNormFinset n`.
    have hpart : (fundDomainFinset (n : ℝ) ×ˢ fundDomainFinset (n : ℝ)).filter
          (fun p => p.1.norm.natAbs * p.2.norm.natAbs = n) =
        (idealNormFinset n).biUnion (fun w =>
          (fundDomainFinset (n : ℝ) ×ˢ fundDomainFinset (n : ℝ)).filter
            (fun p => canonRep (p.1 * p.2) = w)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, idealNormFinset, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hprod⟩
        have hne1 : p.1 ≠ 0 := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp hp1).1
        have hne2 : p.2 ≠ 0 := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp hp2).1
        have hdom_cr : inFundDomain (canonRep (p.1 * p.2)) :=
          canonRep_inFundDomain (mul_ne_zero hne1 hne2)
        have hnorm_cr : (canonRep (p.1 * p.2)).norm.natAbs = n := by
          rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul, hprod]
        refine ⟨canonRep (p.1 * p.2), ⟨?_, hnorm_cr⟩, ⟨⟨hp1, hp2⟩, rfl⟩⟩
        rw [mem_fundDomainFinset]
        have hpos := norm_pos_of_inFundDomain hdom_cr
        have hz : ((canonRep (p.1 * p.2)).norm.natAbs : ℤ) = (canonRep (p.1 * p.2)).norm :=
          Int.natAbs_of_nonneg hpos.le
        have hr : ((canonRep (p.1 * p.2)).norm : ℝ) = (n : ℝ) := by
          rw [← hnorm_cr, ← Int.cast_natCast, hz]
        exact ⟨hdom_cr, hr.le⟩
      · rintro ⟨w, ⟨_, hw_n⟩, ⟨⟨hp1, hp2⟩, hcr⟩⟩
        refine ⟨⟨hp1, hp2⟩, ?_⟩
        rw [← Int.natAbs_mul, ← CubicInt.norm_mul, ← canonRep_norm_natAbs, hcr, hw_n]
    rw [hpart, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun w hw => divisor_sum_eq_prod_canonPrimes χ hn hw
    · intro w₁ _ w₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro p h1 h2
      exact hne (h1.2.symm.trans h2.2)
  -- Define `bNat n w : ℕ` for each `w ∈ idealNormFinset n` via `local_geom_sum_nat_of_values`.
  have hloc : ∀ (π : CubicInt) (e : ℕ),
      ∃ m : ℕ, (∑ r ∈ Finset.range (e + 1), (rayGrossenchar χ 0 0 π) ^ r) = (m : ℂ) ∧
        (Even e → 1 ≤ m) := fun π e =>
    local_geom_sum_nat_of_values (caseB_rayGrossenchar_values hM hsq hsh π) e
  let fNat : CubicInt → ℕ → ℕ := fun π e => (hloc π e).choose
  have hfNat_eq : ∀ π e, (∑ r ∈ Finset.range (e + 1), (rayGrossenchar χ 0 0 π) ^ r) = (fNat π e : ℂ) :=
    fun π e => (hloc π e).choose_spec.1
  have hfNat_even : ∀ π e, Even e → 1 ≤ fNat π e :=
    fun π e he => (hloc π e).choose_spec.2 he
  let bNat : ℕ → CubicInt → ℕ := fun n w => ∏ π ∈ canonPrimesLe n, fNat π (canonMultiplicity π w)
  let aNat : ℕ → ℕ := fun n => if n = 0 then 0 else ∑ w ∈ idealNormFinset n, bNat n w
  refine ⟨aNat, by simp [aNat], ?_, ?_⟩
  · intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [aNat, landauConvCoeff_zero]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [hfactor n hn1]
      dsimp only [aNat, bNat]
      simp only [hn0, ↓reduceIte, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun π _ => hfNat_eq π (canonMultiplicity π w)
  · intro m hm
    have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    dsimp only [aNat]
    simp only [hm2_ne, ↓reduceIte]
    -- Map `z ∈ idealNormFinset m` injectively into `idealNormFinset (m^2)` via `z ↦ canonRep (z^2)`.
    let sqMap : CubicInt → CubicInt := fun z => canonRep (z ^ 2)
    have hsq_mem : ∀ z ∈ idealNormFinset m, sqMap z ∈ idealNormFinset (m ^ 2) := by
      intro z hz
      have hdom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
      have hzn := (Finset.mem_filter.mp hz).2
      have hne : z ≠ 0 := ne_zero_of_inFundDomain hdom
      have hdom2 : inFundDomain (sqMap z) := canonRep_inFundDomain (pow_ne_zero 2 hne)
      have hnorm2 : (sqMap z).norm.natAbs = m ^ 2 := by
        dsimp only [sqMap]
        rw [canonRep_norm_natAbs, pow_two, CubicInt.norm_mul, Int.natAbs_mul, hzn, ← pow_two]
      rw [idealNormFinset, Finset.mem_filter, mem_fundDomainFinset]
      have hpos2 := norm_pos_of_inFundDomain hdom2
      have hz2 : ((sqMap z).norm.natAbs : ℤ) = (sqMap z).norm := Int.natAbs_of_nonneg hpos2.le
      have hr2 : ((sqMap z).norm : ℝ) = ((m ^ 2 : ℕ) : ℝ) := by
        rw [← hnorm2, ← Int.cast_natCast, hz2]
      exact ⟨⟨hdom2, hr2.le⟩, hnorm2⟩
    have hsq_inj : Set.InjOn sqMap (idealNormFinset m) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hz₁_fd := (Finset.mem_filter.mp hz₁).1
      have hz₂_fd := (Finset.mem_filter.mp hz₂).1
      have hne1 : z₁ ≠ 0 := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp hz₁_fd).1
      have hne2 : z₂ ≠ 0 := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp hz₂_fd).1
      have hmult_eq : ∀ π : CubicInt, canonMultiplicity π z₁ = canonMultiplicity π z₂ := by
        intro π
        have h1 : canonMultiplicity π (sqMap z₁) = 2 * canonMultiplicity π z₁ := by
          dsimp only [sqMap]
          rw [canonMultiplicity_eq_of_associated (canonRep_ne_zero (pow_ne_zero 2 hne1))
            (pow_ne_zero 2 hne1) (canonRep_associated (pow_ne_zero 2 hne1)),
            canonMultiplicity_pow hne1 2]
        have h2 : canonMultiplicity π (sqMap z₂) = 2 * canonMultiplicity π z₂ := by
          dsimp only [sqMap]
          rw [canonMultiplicity_eq_of_associated (canonRep_ne_zero (pow_ne_zero 2 hne2))
            (pow_ne_zero 2 hne2) (canonRep_associated (pow_ne_zero 2 hne2)),
            canonMultiplicity_pow hne2 2]
        rw [heq] at h1
        omega
      rw [eq_canonRep_prod_canonPrimesLe hz₁_fd, eq_canonRep_prod_canonPrimesLe hz₂_fd]
      congr 1
      exact Finset.prod_congr rfl fun π _ => by rw [hmult_eq π]
    have hsq_ge1 : ∀ z ∈ idealNormFinset m, 1 ≤ bNat (m ^ 2) (sqMap z) := by
      intro z hz
      have hne : z ≠ 0 := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
      dsimp only [bNat]
      refine Finset.one_le_prod fun π _ => hfNat_even π _ ?_
      have h1 : canonMultiplicity π (sqMap z) = 2 * canonMultiplicity π z := by
        dsimp only [sqMap]
        rw [canonMultiplicity_eq_of_associated (canonRep_ne_zero (pow_ne_zero 2 hne))
          (pow_ne_zero 2 hne) (canonRep_associated (pow_ne_zero 2 hne)),
          canonMultiplicity_pow hne 2]
      rw [h1]
      exact even_two_mul _
    unfold idealNormCount
    calc (idealNormFinset m).card
        = ∑ _z ∈ idealNormFinset m, 1 := by simp
      _ ≤ ∑ z ∈ idealNormFinset m, bNat (m ^ 2) (sqMap z) := Finset.sum_le_sum hsq_ge1
      _ = ∑ w ∈ (idealNormFinset m).image sqMap, bNat (m ^ 2) w :=
          (Finset.sum_image (fun a ha b hb h => hsq_inj ha hb h)).symm
      _ ≤ ∑ w ∈ idealNormFinset (m ^ 2), bNat (m ^ 2) w :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hsq_mem)

/-- Generic Dirichlet series multiplication: the Cauchy-Dirichlet product of two
    absolutely convergent Dirichlet series converges to the product of their sums. -/
private lemma dirichlet_mul_hasSum {f g : ℕ → ℂ} {s : ℂ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : Summable fun n : ℕ => f n * (n : ℂ) ^ (-s))
    (hg : Summable fun n : ℕ => g n * (n : ℂ) ^ (-s)) :
    HasSum (fun n : ℕ => (∑ d ∈ n.divisors, f d * g (n / d)) * (n : ℂ) ^ (-s))
      ((∑' n : ℕ, f n * (n : ℂ) ^ (-s)) * (∑' n : ℕ, g n * (n : ℂ) ^ (-s))) := by
  have hprod_norm : Summable (fun p : ℕ × ℕ =>
      ‖(f p.1 * (p.1 : ℂ) ^ (-s)) * (g p.2 * (p.2 : ℂ) ^ (-s))‖) := by
    have h1 := Summable.mul_of_nonneg hf.norm hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    convert h1 using 1
    ext p; rw [norm_mul]
  have hmul : HasSum (fun p : ℕ × ℕ =>
      (f p.1 * (p.1 : ℂ) ^ (-s)) * (g p.2 * (p.2 : ℂ) ^ (-s)))
      ((∑' n : ℕ, f n * (n : ℂ) ^ (-s)) * (∑' n : ℕ, g n * (n : ℂ) ^ (-s))) := by
    rw [tsum_mul_tsum_of_summable_norm hf.norm hg.norm]
    exact hprod_norm.of_norm.hasSum
  let gmul : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hfiber : ∀ n : ℕ,
      HasSum (fun p : ↑(gmul ⁻¹' {n}) =>
          (f p.1.1 * (p.1.1 : ℂ) ^ (-s)) * (g p.1.2 * (p.1.2 : ℂ) ^ (-s)))
        ((∑ d ∈ n.divisors, f d * g (n / d)) * (n : ℂ) ^ (-s)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.divisors_zero, Finset.sum_empty, zero_mul]
      have hzero : ∀ p : ↑(gmul ⁻¹' {0}),
          (f p.1.1 * (p.1.1 : ℂ) ^ (-s)) * (g p.1.2 * (p.1.2 : ℂ) ^ (-s)) = 0 := by
        rintro ⟨⟨a, b⟩, hab⟩
        have hab' : a * b = 0 := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hab)
        rcases mul_eq_zero.mp hab' with rfl | rfl <;> simp [hf0, hg0]
      simp_rw [hzero]
      exact hasSum_zero
    · let e : n.divisors ≃ ↑(gmul ⁻¹' {n}) :=
        { toFun := fun d => ⟨(d.1, n / d.1), by
            show d.1 * (n / d.1) = n
            exact Nat.mul_div_cancel' (Nat.mem_divisors.mp d.2).1⟩
          invFun := fun p => ⟨p.1.1, by
            have hab' : p.1.1 * p.1.2 = n := Set.mem_singleton_iff.mp (Set.mem_preimage.mp p.2)
            exact Nat.mem_divisors.mpr ⟨⟨p.1.2, hab'.symm⟩, hn⟩⟩
          left_inv := fun ⟨d, hd⟩ => by ext; rfl
          right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            have hab' : a * b = n := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hab)
            ext
            · rfl
            · dsimp only
              have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by
                subst h; simp at hab'; exact hn hab'.symm
              rw [← hab', Nat.mul_div_cancel_left b ha0] }
      refine (e.hasSum_iff).mp ?_
      dsimp only [Function.comp_def, e]
      have heq_sum : (∑ d : n.divisors,
          (f d.1 * (d.1 : ℂ) ^ (-s)) * (g (n / d.1) * ((n / d.1 : ℕ) : ℂ) ^ (-s))) =
          (∑ d ∈ n.divisors, f d * g (n / d)) * (n : ℂ) ^ (-s) := by
        rw [Finset.sum_mul, ← Finset.sum_coe_sort n.divisors]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hdvd : d.1 ∣ n := (Nat.mem_divisors.mp d.2).1
        have hcpow : (d.1 : ℂ) ^ (-s) * ((n / d.1 : ℕ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            ← Complex.ofReal_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, Complex.ofReal_natCast]
        calc (f d.1 * (d.1 : ℂ) ^ (-s)) * (g (n / d.1) * ((n / d.1 : ℕ) : ℂ) ^ (-s))
            = f d.1 * g (n / d.1) * ((d.1 : ℂ) ^ (-s) * ((n / d.1 : ℕ) : ℂ) ^ (-s)) :=
                mul_mul_mul_comm _ _ _ _
          _ = f d.1 * g (n / d.1) * (n : ℂ) ^ (-s) := by rw [hcpow]
      rw [← heq_sum]
      exact hasSum_fintype (fun d : n.divisors =>
        (f d.1 * (d.1 : ℂ) ^ (-s)) * (g (n / d.1) * ((n / d.1 : ℕ) : ℂ) ^ (-s)))
  have hfib := hmul.tsum_fiberwise gmul
  have hfun : (fun c : ℕ => ∑' (b : ↑(gmul ⁻¹' {c})),
      (f b.1.1 * (b.1.1 : ℂ) ^ (-s)) * (g b.1.2 * (b.1.2 : ℂ) ^ (-s))) =
      (fun n : ℕ => (∑ d ∈ n.divisors, f d * g (n / d)) * (n : ℂ) ^ (-s)) :=
    funext fun n => (hfiber n).tsum_eq
  rwa [hfun] at hfib

/-- On `{Re(s) > 1}`, the Dirichlet product `ζ_K(s) * L(s, χ, 0, 0)` equals
    `∑' n, landauConvCoeff χ n * n^(-s)` with absolute convergence. -/
theorem rayHeckeL_mul_eq_tsum_landauConvCoeff {M : ℕ} (χ : RayChar M)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => landauConvCoeff χ n * (n : ℂ) ^ (-s)) ∧
    rayHeckeL (RayChar.trivial 1) 0 0 s * rayHeckeL χ 0 0 s =
      ∑' n : ℕ, landauConvCoeff χ n * (n : ℂ) ^ (-s) := by
  have hcoeff1 : ∀ n : ℕ, rayIdealCoeff (RayChar.trivial 1) 0 0 n = (idealNormCount n : ℂ) := by
    intro n
    unfold rayIdealCoeff idealNormCount
    have h1 : ∀ z ∈ idealNormFinset n, rayGrossenchar (RayChar.trivial 1) 0 0 z = 1 := fun z hz => by
      have hdom : inFundDomain z := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
      rw [rayGrossenchar_zero_zero_eq_val (by unfold RayChar.trivial; simp)
        (by unfold RayChar.trivial; simp) (ne_zero_of_inFundDomain hdom)]
      unfold RayChar.trivial; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmain := dirichlet_mul_hasSum
    (rayIdealCoeff_zero (RayChar.trivial 1) 0 0)
    (rayIdealCoeff_zero χ 0 0)
    (summable_rayHeckeL (RayChar.trivial 1) 0 0 hs)
    (summable_rayHeckeL χ 0 0 hs)
  have hconv : (fun n : ℕ => (∑ d ∈ n.divisors,
      rayIdealCoeff (RayChar.trivial 1) 0 0 d * rayIdealCoeff χ 0 0 (n / d)) * (n : ℂ) ^ (-s)) =
      (fun n : ℕ => landauConvCoeff χ n * (n : ℂ) ^ (-s)) := by
    ext n
    unfold landauConvCoeff
    congr 1
    refine Finset.sum_congr rfl fun d _ => by rw [hcoeff1 d]
  rw [hconv] at hmain
  exact ⟨hmain.summable, hmain.tsum_eq.symm⟩

/-! ## Section 3: General Landau Nonnegative Dirichlet Series Theorem -/

/-- Elementary bound `(log n)^k ≤ C * n^α` for all `n ≥ 1`, `k : ℕ`, `α > 0`. -/
private lemma log_pow_le_mul_rpow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (Real.log (n : ℝ)) ^ k ≤ C * (n : ℝ) ^ α := by
  cases k with
  | zero =>
    refine ⟨1, one_pos, fun n hn => ?_⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.one_le_rpow h1 hα.le
  | succ m =>
    set β : ℝ := α / ((m + 1 : ℕ) : ℝ)
    have hβ : 0 < β := div_pos hα (by positivity)
    refine ⟨(1 / β) ^ (m + 1), by positivity, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have h1 : Real.log (n : ℝ) ≤ (1 / β) * (n : ℝ) ^ β := by
      have hle := Real.add_one_le_exp (β * Real.log (n : ℝ))
      have hexp : Real.exp (β * Real.log (n : ℝ)) = (n : ℝ) ^ β := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      rw [hexp] at hle
      have hmul : β * Real.log (n : ℝ) ≤ (n : ℝ) ^ β := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]
      linarith
    calc (Real.log (n : ℝ)) ^ (m + 1)
        ≤ ((1 / β) * (n : ℝ) ^ β) ^ (m + 1) := pow_le_pow_left₀ hlog_nn h1 (m + 1)
      _ = (1 / β) ^ (m + 1) * ((n : ℝ) ^ β) ^ (m + 1) := mul_pow _ _ _
      _ = (1 / β) ^ (m + 1) * (n : ℝ) ^ α := by
          congr 1
          rw [← Real.rpow_natCast ((n : ℝ) ^ β) (m + 1), ← Real.rpow_mul hn_pos.le]
          congr 1
          dsimp only [β]
          field_simp

/-- Term-by-term `k`-th derivative of a Dirichlet series `F(s) = ∑' n, a n * n^(-s)`
    with `a n ≥ 0` on `{Re(s) > 1}`. -/
private lemma iteratedDeriv_dirichlet_nonneg
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha_nn : ∀ n : ℕ, 0 ≤ a n)
    {F : ℂ → ℂ}
    (hF_sum : ∀ s : ℂ, 1 < s.re → Summable (fun n : ℕ => (a n : ℂ) * (n : ℂ) ^ (-s)))
    (hF_eq : ∀ s : ℂ, 1 < s.re → F s = ∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-s)) :
    ∀ (k : ℕ) (s : ℂ), 1 < s.re →
      Summable (fun n : ℕ => (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ k * (n : ℂ) ^ (-s)) ∧
      iteratedDeriv k F s = ∑' n : ℕ, (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ k * (n : ℂ) ^ (-s) := by
  have ha_real_sum : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ => a n * (n : ℝ) ^ (-σ)) := by
    intro σ hσ
    have h1 := (hF_sum (σ : ℂ) (by simpa using hσ)).norm
    refine h1.congr fun n => ?_
    cases n with
    | zero => simp [ha0]
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn _),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
        Complex.neg_re, Complex.ofReal_re]
  have hlog_sum : ∀ (k : ℕ) (σ : ℝ), 1 < σ →
      Summable (fun n : ℕ => a n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ)) := by
    intro k σ hσ
    set α : ℝ := (σ - 1) / 2
    have hα : 0 < α := by dsimp only [α]; linarith
    obtain ⟨C, hCpos, hC⟩ := log_pow_le_mul_rpow hα k
    have hσ' : 1 < σ - α := by dsimp only [α]; linarith
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) ((ha_real_sum (σ - α) hσ').mul_left C)
    · cases n with
      | zero => simp [ha0]
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        exact mul_nonneg (mul_nonneg (ha_nn _) (pow_nonneg (Real.log_nonneg h1) k)) (by positivity)
    · cases n with
      | zero => simp [ha0]
      | succ m =>
        have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        calc a (m + 1) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ k * ((m + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ a (m + 1) * (C * ((m + 1 : ℕ) : ℝ) ^ α) * ((m + 1 : ℕ) : ℝ) ^ (-σ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC (m + 1) hm1) (ha_nn _)) (by positivity)
          _ = C * (a (m + 1) * (((m + 1 : ℕ) : ℝ) ^ α * ((m + 1 : ℕ) : ℝ) ^ (-σ))) := by ring
          _ = C * (a (m + 1) * ((m + 1 : ℕ) : ℝ) ^ (-(σ - α))) := by
              congr 2; rw [← Real.rpow_add hm_pos]; congr 1; ring
  have hterm_sum : ∀ (k : ℕ) (s : ℂ), 1 < s.re →
      Summable (fun n : ℕ => (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ k * (n : ℂ) ^ (-s)) := by
    intro k s hs
    rw [← summable_norm_iff]
    refine (hlog_sum k s.re hs).congr fun n => ?_
    cases n with
    | zero => simp [ha0]
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha_nn _), abs_of_nonneg (Real.log_nonneg h1),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re]
  intro k
  induction k with
  | zero =>
    intro s hs
    refine ⟨by simpa using hF_sum s hs, ?_⟩
    simpa [iteratedDeriv_zero] using hF_eq s hs
  | succ k ih =>
    intro s hs
    refine ⟨hterm_sum (k + 1) s hs, ?_⟩
    rw [iteratedDeriv_succ]
    set σ : ℝ := (1 + s.re) / 2
    have hσ1 : 1 < σ := by dsimp only [σ]; linarith
    have hσs : σ < s.re := by dsimp only [σ]; linarith
    set r : ℝ := (s.re - σ) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    -- Show `iteratedDeriv k F` agrees with `fun w => ∑' n, ...` on `Metric.ball s r`.
    have hball_re : ∀ w ∈ Metric.ball s r, σ < w.re := by
      intro w hw
      have hdist : ‖w - s‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      have h1 : |w.re - s.re| ≤ ‖w - s‖ := by simpa using Complex.abs_re_le_norm (w - s)
      dsimp only [r] at hdist
      linarith [(abs_le.mp (h1.trans hdist.le)).1]
    have heq_nhds : iteratedDeriv k F =ᶠ[nhds s]
        (fun w : ℂ => ∑' n : ℕ, (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ k * (n : ℂ) ^ (-w)) := by
      filter_upwards [Metric.ball_mem_nhds s hr_pos] with w hw
      exact (ih w (by linarith [hball_re w hw])).2
    rw [Filter.EventuallyEq.deriv_eq heq_nhds]
    -- Apply `hasDerivAt_tsum` on `Metric.ball s r`.
    have hderiv_each : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball s r →
        HasDerivAt (fun z : ℂ => (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ k * (n : ℂ) ^ (-z))
          ((a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ (k + 1) * (n : ℂ) ^ (-w)) w := by
      intro n w _
      cases n with
      | zero =>
        simp only [ha0, Complex.ofReal_zero, zero_mul]
        exact hasDerivAt_const w 0
      | succ m =>
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hcp : HasDerivAt (fun z : ℂ => ((m + 1 : ℕ) : ℂ) ^ (-z))
            (((m + 1 : ℕ) : ℂ) ^ (-w) * Complex.log ((m + 1 : ℕ) : ℂ) * (-1)) w := by
          have h1 := HasDerivAt.const_cpow (hasDerivAt_neg w) (Or.inl hm_ne)
          simpa [mul_comm, mul_left_comm, mul_assoc] using h1
        have hlog_eq : Complex.log ((m + 1 : ℕ) : ℂ) = (Real.log ((m + 1 : ℕ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hm_pos.le]
        have h2 := hcp.const_mul ((a (m + 1) : ℂ) * (-(Real.log ((m + 1 : ℕ) : ℝ) : ℂ)) ^ k)
        convert h2 using 1
        rw [hlog_eq, pow_succ]
        ring
    have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball s r →
        ‖(a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ (k + 1) * (n : ℂ) ^ (-w)‖ ≤
        a n * (Real.log (n : ℝ)) ^ (k + 1) * (n : ℝ) ^ (-σ) := by
      intro n w hw
      cases n with
      | zero => simp [ha0]
      | succ m =>
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha_nn _), abs_of_nonneg (Real.log_nonneg hm_ge1),
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith [hball_re w hw]))
          (mul_nonneg (ha_nn _) (pow_nonneg (Real.log_nonneg hm_ge1) _))
    have htsum_deriv : HasDerivAt
        (fun w : ℂ => ∑' n : ℕ, (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ k * (n : ℂ) ^ (-w))
        (∑' n : ℕ, (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ (k + 1) * (n : ℂ) ^ (-s)) s :=
      hasDerivAt_tsum_of_isPreconnected
        (g := fun (n : ℕ) (w : ℂ) => (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ k * (n : ℂ) ^ (-w))
        (g' := fun (n : ℕ) (w : ℂ) => (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ (k + 1) * (n : ℂ) ^ (-w))
        (hlog_sum (k + 1) σ hσ1) Metric.isOpen_ball
        (convex_ball s r).isPreconnected hderiv_each hbound
        (Metric.mem_ball_self hr_pos) (hterm_sum k s hs) (Metric.mem_ball_self hr_pos)
    exact htsum_deriv.deriv

/-- **Landau's Nonnegative Dirichlet Series Theorem**:
    If `a : ℕ → ℝ` satisfies `a 0 = 0`, `a n ≥ 0`, and `F(s) = ∑' n, a(n) * n^(-s)` on
    `{Re(s) > 1}` extends holomorphically to `{Re(s) > σ₀}` with `σ₀ < σ₁ < 2`, then
    `∑' n, a(n) * n^(-σ₁)` converges. -/
theorem landau_nonneg_dirichlet_summable
    {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha_nn : ∀ n : ℕ, 0 ≤ a n)
    {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ < σ₁) (hσ₁ : σ₁ < 2)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F {s : ℂ | σ₀ < s.re})
    (hF_sum : ∀ s : ℂ, 1 < s.re → Summable (fun n : ℕ => (a n : ℂ) * (n : ℂ) ^ (-s)))
    (hF_eq : ∀ s : ℂ, 1 < s.re → F s = ∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-s)) :
    Summable (fun n : ℕ => a n * (n : ℝ) ^ (-σ₁)) := by
  -- Step 1: Power series expansion of `F` at `2 : ℂ` on a ball containing `(σ₁ : ℂ)`.
  let R : NNReal := ⟨((2 - σ₁) + (2 - σ₀)) / 2, by linarith⟩
  have hR_val : (R : ℝ) = ((2 - σ₁) + (2 - σ₀)) / 2 := rfl
  have hR_pos : (0 : NNReal) < R := by exact_mod_cast (show (0 : ℝ) < (R : ℝ) by rw [hR_val]; linarith)
  have hR_posR : (0 : ℝ) < (R : ℝ) := by rw [hR_val]; linarith
  have hR_gt : 2 - σ₁ < (R : ℝ) := by rw [hR_val]; linarith
  have hR_lt : (R : ℝ) < 2 - σ₀ := by rw [hR_val]; linarith
  have hball_sub : Metric.closedBall (2 : ℂ) (R : ℝ) ⊆ {s : ℂ | σ₀ < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ ≤ (R : ℝ) := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hs
    have hre : |s.re - 2| ≤ ‖s - 2‖ := by simpa using Complex.abs_re_le_norm (s - 2)
    have hge : -(R : ℝ) ≤ s.re - 2 := by linarith [(abs_le.mp (hre.trans hdist)).1]
    change σ₀ < s.re
    linarith
  have hdiff_ball : DifferentiableOn ℂ F (Metric.closedBall (2 : ℂ) (R : ℝ)) :=
    hF_diff.mono hball_sub
  have hfps := hdiff_ball.hasFPowerSeriesOnBall hR_pos
  have hmem : (σ₁ : ℂ) - 2 ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR_posR]
    rw [show (σ₁ : ℂ) - 2 = ((σ₁ - 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have htaylor := hfps.hasSum hmem
  -- Simplify the Taylor series terms at `2 + ((σ₁ : ℂ) - 2) = (σ₁ : ℂ)`.
  have htaylor' : HasSum (fun k : ℕ =>
      (iteratedDeriv k F 2 / (k.factorial : ℂ)) * ((σ₁ : ℂ) - 2) ^ k) (F (σ₁ : ℂ)) := by
    have h1 := htaylor
    rw [add_sub_cancel] at h1
    refine h1.congr_fun fun k => ?_
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
      div_eq_mul_inv]
    have hiter : iteratedDeriv k F 2 =
        (k.factorial : ℂ) * (cauchyPowerSeries F 2 R).coeff k := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      have h2 := hfps.factorial_smul (1 : ℂ) k
      rw [← h2]
      simp only [FormalMultilinearSeries.coeff, nsmul_eq_mul]
      rfl
    rw [hiter]
    have hne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hne]
  -- Step 2: Substitute `iteratedDeriv k F 2` and take real parts.
  set δ : ℝ := 2 - σ₁
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let c : ℕ → ℝ := fun k =>
    ∑' n : ℕ, a n * ((δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-(2 : ℝ))
  have hc_term_sum : ∀ k : ℕ,
      Summable (fun n : ℕ => a n * ((δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-(2 : ℝ))) := by
    intro k
    have h1 := (iteratedDeriv_dirichlet_nonneg ha0 ha_nn hF_sum hF_eq k 2 (by norm_num)).1.norm
    have h2 := h1.mul_left (δ ^ k / (k.factorial : ℝ))
    refine h2.congr fun n => ?_
    cases n with
    | zero => simp [ha0]
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha_nn _), abs_of_nonneg (Real.log_nonneg hm_ge1),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re,
        Complex.re_ofNat, mul_pow]
      ring
  have htaylor_re : HasSum c (F (σ₁ : ℂ)).re := by
    have hre := Complex.hasSum_re htaylor'
    refine hre.congr_fun fun k => ?_
    obtain ⟨hsum_k, hiter_k⟩ := iteratedDeriv_dirichlet_nonneg ha0 ha_nn hF_sum hF_eq k 2 (by norm_num)
    rw [hiter_k, div_eq_mul_inv, mul_assoc, ← tsum_mul_right]
    have hcongr : (fun n : ℕ => (a n : ℂ) * (-(Real.log (n : ℝ) : ℂ)) ^ k * (n : ℂ) ^ (-(2 : ℂ)) *
          ((k.factorial : ℂ)⁻¹ * ((σ₁ : ℂ) - 2) ^ k)) =
        (fun n : ℕ => ((a n * ((δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ)) := by
      ext n
      cases n with
      | zero => simp [ha0]
      | succ m =>
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hcp : ((m + 1 : ℕ) : ℂ) ^ (-(2 : ℂ)) = ((((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, show -(2 : ℂ) = ((-(2 : ℝ) : ℝ) : ℂ) by norm_num,
            Complex.ofReal_cpow hm_pos.le]
        have hpow_eq : (-(Real.log ((m + 1 : ℕ) : ℝ) : ℂ)) ^ k * ((σ₁ : ℂ) - 2) ^ k =
            (((δ * Real.log ((m + 1 : ℕ) : ℝ)) ^ k : ℝ) : ℂ) := by
          rw [← mul_pow]
          push_cast
          congr 1
          dsimp only [δ]; push_cast; ring
        rw [hcp]
        calc (a (m + 1) : ℂ) * (-(Real.log ((m + 1 : ℕ) : ℝ) : ℂ)) ^ k *
              ((((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) * ((k.factorial : ℂ)⁻¹ * ((σ₁ : ℂ) - 2) ^ k)
            = (a (m + 1) : ℂ) * ((-(Real.log ((m + 1 : ℕ) : ℝ) : ℂ)) ^ k * ((σ₁ : ℂ) - 2) ^ k) *
              (k.factorial : ℂ)⁻¹ * ((((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by ring
          _ = (a (m + 1) : ℂ) * (((δ * Real.log ((m + 1 : ℕ) : ℝ)) ^ k : ℝ) : ℂ) *
              (k.factorial : ℂ)⁻¹ * ((((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by rw [hpow_eq]
          _ = _ := by push_cast; ring
    rw [hcongr, ← Complex.ofReal_tsum, Complex.ofReal_re]
  -- Step 3: Finite truncated sum bound for `∑ n ∈ range N, a n * n^(-σ₁)`.
  have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k => by
    refine tsum_nonneg fun n => ?_
    cases n with
    | zero => simp [ha0]
    | succ m =>
      have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg hm_ge1
      have ha_m : 0 ≤ a (m + 1) := ha_nn (m + 1)
      positivity
  have hpart_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n * (n : ℝ) ^ (-σ₁) ≤ (F (σ₁ : ℂ)).re := by
    intro N
    have hK_le : ∀ K : ℕ,
        ∑ n ∈ Finset.range N,
          a n * (n : ℝ) ^ (-(2 : ℝ)) *
            (∑ k ∈ Finset.range K, (δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)) ≤
        (F (σ₁ : ℂ)).re := by
      intro K
      have hswap : (∑ n ∈ Finset.range N,
            a n * (n : ℝ) ^ (-(2 : ℝ)) *
              (∑ k ∈ Finset.range K, (δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ))) =
          ∑ k ∈ Finset.range K,
            ∑ n ∈ Finset.range N,
              a n * ((δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-(2 : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring
      rw [hswap]
      have hle_c : (∑ k ∈ Finset.range K,
            ∑ n ∈ Finset.range N,
              a n * ((δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-(2 : ℝ))) ≤
          ∑ k ∈ Finset.range K, c k := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact (hc_term_sum k).sum_le_tsum (Finset.range N) fun n _ => by
          cases n with
          | zero => simp [ha0]
          | succ m =>
            have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg hm_ge1
            have ha_m : 0 ≤ a (m + 1) := ha_nn (m + 1)
            positivity
      exact hle_c.trans (htaylor_re.summable.sum_le_tsum (Finset.range K) (fun k _ => hc_nn k) |>.trans_eq htaylor_re.tsum_eq)
    have htend : Tendsto (fun K : ℕ =>
        ∑ n ∈ Finset.range N,
          a n * (n : ℝ) ^ (-(2 : ℝ)) *
            (∑ k ∈ Finset.range K, (δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)))
        atTop (nhds (∑ n ∈ Finset.range N, a n * (n : ℝ) ^ (-σ₁))) := by
      have hterm : ∀ n : ℕ, Tendsto (fun K : ℕ =>
          a n * (n : ℝ) ^ (-(2 : ℝ)) *
            (∑ k ∈ Finset.range K, (δ * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)))
          atTop (nhds (a n * (n : ℝ) ^ (-σ₁))) := by
        intro n
        cases n with
        | zero =>
          simp only [ha0, zero_mul]
          exact tendsto_const_nhds
        | succ m =>
          have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hexp_lim : Tendsto (fun K : ℕ =>
              ∑ k ∈ Finset.range K, (δ * Real.log ((m + 1 : ℕ) : ℝ)) ^ k / (k.factorial : ℝ))
              atTop (nhds (Real.exp (δ * Real.log ((m + 1 : ℕ) : ℝ)))) := by
            have h1 := (NormedSpace.expSeries_div_hasSum_exp
              (δ * Real.log ((m + 1 : ℕ) : ℝ))).tendsto_sum_nat
            rw [← Real.exp_eq_exp_ℝ] at h1
            refine h1.congr fun K => Finset.sum_congr rfl fun k _ => ?_
            simp [div_eq_inv_mul]
          have hmul_lim := hexp_lim.const_mul (a (m + 1) * ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))
          convert hmul_lim using 1
          rw [mul_assoc]
          congr 1
          have hexp_eq : Real.exp (δ * Real.log ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) ^ δ := by
            rw [Real.rpow_def_of_pos hm_pos, mul_comm]
          rw [hexp_eq, ← Real.rpow_add hm_pos, show -(2 : ℝ) + δ = -σ₁ by dsimp only [δ]; ring]
      clear hK_le
      induction N with
      | zero => simp
      | succ M ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hterm M)
    exact le_of_tendsto htend (Eventually.of_forall hK_le)
  exact summable_of_sum_range_le (fun n => mul_nonneg (ha_nn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hpart_le

/-! ## Section 4: Pole Divergence of `ζ_K` and Case B Nonvanishing -/

/-- `∑ idealNormCount m * m^(-1)` diverges because `ζ_K(s)` has a simple pole at `s = 1`
    with positive residue `rayPrincipalResidue 1 > 0`. -/
theorem not_summable_idealNormCount_inv :
    ¬ Summable (fun m : ℕ => (idealNormCount m : ℝ) * (m : ℝ) ^ (-(1 : ℝ))) := by
  intro hsum
  set S : ℝ := ∑' m : ℕ, (idealNormCount m : ℝ) * (m : ℝ) ^ (-(1 : ℝ))
  let σseq : ℕ → ℝ := fun n => 1 + 1 / ((n + 1 : ℕ) : ℝ)
  have hσ_gt1 : ∀ n : ℕ, 1 < σseq n := fun n => by
    dsimp only [σseq]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
  have hσ_tend : Tendsto σseq atTop (nhds 1) := by
    simpa [σseq] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hδ_tend : Tendsto (fun n : ℕ => σseq n - 1) atTop (nhds 0) := by
    simpa [sub_self] using hσ_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))
  -- On `σ > 1`, `‖ζ_K(σ)‖ ≤ S`.
  have hbound : ∀ n : ℕ, ‖rayHeckeL (RayChar.trivial 1) 0 0 (σseq n : ℂ)‖ ≤ S := by
    intro n
    have hσ1 : 1 < ((σseq n : ℂ)).re := by simpa using hσ_gt1 n
    unfold rayHeckeL
    refine (norm_tsum_le_tsum_norm (summable_rayHeckeL (RayChar.trivial 1) 0 0 hσ1).norm).trans ?_
    refine Summable.tsum_le_tsum (fun m => ?_) (summable_rayHeckeL (RayChar.trivial 1) 0 0 hσ1).norm hsum
    cases m with
    | zero => simp [rayIdealCoeff_zero]
    | succ k =>
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
        Complex.neg_re, Complex.ofReal_re]
      calc ‖rayIdealCoeff (RayChar.trivial 1) 0 0 (k + 1)‖ * ((k + 1 : ℕ) : ℝ) ^ (-(σseq n))
          ≤ (idealNormCount (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(σseq n)) :=
            mul_le_mul_of_nonneg_right (norm_rayIdealCoeff_le _ 0 0 _) (by positivity)
        _ ≤ (idealNormCount (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith [hσ_gt1 n]))
              (Nat.cast_nonneg _)
  -- Hence `(σ_n - 1) * ‖ζ_K(σ_n)‖ → 0`.
  have hzero : Tendsto (fun n : ℕ => (σseq n - 1) * ‖rayHeckeL (RayChar.trivial 1) 0 0 (σseq n : ℂ)‖)
      atTop (nhds 0) := by
    refine squeeze_zero (fun n => mul_nonneg (by linarith [hσ_gt1 n]) (norm_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left (hbound n) (by linarith [hσ_gt1 n])) ?_
    simpa using hδ_tend.mul_const S
  -- On the other hand, `(σ_n - 1) * rayHeckeLExt (RayChar.trivial 1) 0 0 σ_n → rayPrincipalResidue 1 > 0`.
  have htriv_not : ¬ ((RayChar.trivial 1).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
    refine not_or.mpr ⟨?_, not_not.mpr rfl⟩
    rintro ⟨r, hr, hne⟩
    have hcop : Nat.Coprime r.norm.natAbs 1 := (Finset.mem_filter.mp hr).2
    have h1 : (RayChar.trivial 1).val r = 1 := by unfold RayChar.trivial; dsimp only; split_ifs; rfl
    exact hne h1
  have hlim_pole : Tendsto (fun n : ℕ =>
      ((σseq n - 1 : ℝ) : ℂ) * rayHeckeLExt (RayChar.trivial 1) 0 0 (σseq n : ℂ))
      atTop (nhds (rayPrincipalResidue 1 : ℂ)) := by
    have hσC_tend : Tendsto (fun n : ℕ => (σseq n : ℂ)) atTop (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).comp hσ_tend, Eventually.of_forall fun n => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; have := congrArg Complex.re h; simp at this; linarith [hσ_gt1 n]
    have hzeta_res : Tendsto (fun n : ℕ => ((σseq n : ℂ) - 1) * riemannZeta (σseq n : ℂ))
        atTop (nhds 1) := riemannZeta_residue_one.comp hσC_tend
    have hrem_cont : ContinuousAt (rayHeckeLRemainder (RayChar.trivial 1) 0 0) 1 := by
      have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      exact ((differentiableOn_rayHeckeLRemainder le_rfl (RayChar.trivial 1) 0 0).differentiableAt
        (hU_open.mem_nhds (by simp; norm_num))).continuousAt
    have hrem_tend : Tendsto (fun n : ℕ =>
        ((σseq n - 1 : ℝ) : ℂ) * rayHeckeLRemainder (RayChar.trivial 1) 0 0 (σseq n : ℂ))
        atTop (nhds 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hδ_tend).mul
        (hrem_cont.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).comp hσ_tend))
    have hmain := (hzeta_res.const_mul (rayPrincipalResidue 1 : ℂ)).add hrem_tend
    simp only [mul_one, add_zero] at hmain
    convert hmain using 1
    ext n; simp only [rayHeckeLExt, htriv_not, ↓reduceIte]; push_cast; ring
  have hlim_norm : Tendsto (fun n : ℕ => (σseq n - 1) * ‖rayHeckeL (RayChar.trivial 1) 0 0 (σseq n : ℂ)‖)
      atTop (nhds (rayPrincipalResidue 1)) := by
    have h1 := hlim_pole.norm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rayPrincipalResidue_pos le_rfl)] at h1
    refine h1.congr fun n => ?_
    rw [rayHeckeLExt_eq_of_re_gt_one le_rfl _ 0 0 (by simpa using hσ_gt1 n),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hσ_gt1 n])]
  have hres0 : rayPrincipalResidue 1 = 0 := tendsto_nhds_unique hlim_norm hzero
  linarith [rayPrincipalResidue_pos le_rfl]

/-- **Main Theorem (Case B Nonvanishing at `s = 1` from Continuation to `{Re(s) > 1/3}`)**:
    If `χ : RayChar M` (`M ≥ 1`) is a Case B real-quadratic ray character
    (`χ.isNontrivial`, `¬ χ.sq.isNontrivial`, `sqShift χ = 0`) and `rayHeckeL χ 0 0`
    admits a holomorphic continuation to `{Re(s) > 1/3}`, then `rayHeckeLExt χ 0 0 1 ≠ 0`. -/
theorem rayHeckeLExt_ne_zero_of_caseB_of_continuation
    {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (hnt : χ.isNontrivial) (hsq : ¬ χ.sq.isNontrivial) (hsh : sqShift χ = 0)
    (hcont : ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {s : ℂ | (1 : ℝ) / 3 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → L s = rayHeckeL χ 0 0 s) :
    rayHeckeLExt χ 0 0 1 ≠ 0 := by
  intro hzero
  obtain ⟨L, hL_diff, hL_eq⟩ := hcont
  obtain ⟨H, hH_diff, hH_eq⟩ := exists_meromorphic_ext_dedekindZetaCubic
  -- Step 1: By the identity theorem on `{Re(s) > 2/3}`, `L 1 = rayHeckeLExt χ 0 0 1 = 0`.
  have hL1 : L 1 = 0 := by
    set U : Set ℂ := {s : ℂ | (2 : ℝ) / 3 < s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_conn : IsPreconnected U :=
      (convex_halfSpace_re_gt ((2 : ℝ) / 3)).isPreconnected
    have hL_an : AnalyticOnNhd ℂ L U :=
      (hL_diff.mono (fun s hs => by change (1 : ℝ) / 3 < s.re; change (2 : ℝ) / 3 < s.re at hs; linarith)).analyticOnNhd hU_open
    have hExt_an : AnalyticOnNhd ℂ (rayHeckeLExt χ 0 0) U := by
      have hdiff : DifferentiableOn ℂ (rayHeckeLExt χ 0 0) U := fun s hs =>
        (differentiableAt_rayHeckeLExt_nontrivial hM χ 0 0 (Or.inl hnt) hs).differentiableWithinAt
      exact hdiff.analyticOnNhd hU_open
    have hev : L =ᶠ[nhds (2 : ℂ)] rayHeckeLExt χ 0 0 := by
      have hV_open : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hV_open.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with s hs
      rw [hL_eq s hs, rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hs]
    have heqOn := hL_an.eqOn_of_preconnected_of_eventuallyEq hExt_an hU_conn (by simp [U]; norm_num) hev
    have h1 := heqOn (show (1 : ℂ) ∈ U by simp [U]; norm_num)
    rw [h1, hzero]
  -- Step 2: `F(s) = H(s) * dslope L 1 s` is holomorphic on `{Re(s) > 1/3}` and equals
  -- `ζ_K(s) * L(s, χ, 0, 0)` on `{Re(s) > 1}`.
  set V : Set ℂ := {s : ℂ | (1 : ℝ) / 3 < s.re}
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have h1V : (1 : ℂ) ∈ V := by simp [V]; norm_num
  have hdslope_diff : DifferentiableOn ℂ (dslope L 1) V :=
    (Complex.differentiableOn_dslope (hV_open.mem_nhds h1V)).mpr hL_diff
  let F : ℂ → ℂ := fun s => H s * dslope L 1 s
  have hF_diff : DifferentiableOn ℂ F V :=
    (hH_diff.mono (fun s hs => by change 0 < s.re; change (1 : ℝ) / 3 < s.re at hs; linarith)).mul hdslope_diff
  obtain ⟨aNat, ha0, ha_eq, ha_sq⟩ := caseB_landauConvCoeff_nat_and_sq_ge hM hsq hsh
  let a : ℕ → ℝ := fun n => (aNat n : ℝ)
  have hF_sum : ∀ s : ℂ, 1 < s.re → Summable (fun n : ℕ => (a n : ℂ) * (n : ℂ) ^ (-s)) := by
    intro s hs
    refine (rayHeckeL_mul_eq_tsum_landauConvCoeff χ hs).1.congr fun n => ?_
    rw [ha_eq n]; simp [a]
  have hF_eq : ∀ s : ℂ, 1 < s.re → F s = ∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-s) := by
    intro s hs
    have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; exact lt_irrefl 1 hs
    dsimp only [F]
    rw [hH_eq s hs, dslope_of_ne L hne1, slope_def_field, hL1, sub_zero, hL_eq s hs]
    have hcancel : (s - 1) * rayHeckeL (RayChar.trivial 1) 0 0 s * (rayHeckeL χ 0 0 s / (s - 1)) =
        rayHeckeL (RayChar.trivial 1) 0 0 s * rayHeckeL χ 0 0 s := by
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne1
      field_simp [hs1]
    rw [hcancel, (rayHeckeL_mul_eq_tsum_landauConvCoeff χ hs).2]
    refine tsum_congr fun n => ?_
    rw [ha_eq n]; simp [a]
  -- Step 3: Apply Landau's theorem at `σ₁ = 1/2 ∈ (1/3, 2)`.
  have hlandau : Summable (fun n : ℕ => a n * (n : ℝ) ^ (-((1 : ℝ) / 2))) :=
    landau_nonneg_dirichlet_summable (by simp [ha0]) (fun n => Nat.cast_nonneg _)
      (by norm_num : (1 : ℝ) / 3 < (1 : ℝ) / 2) (by norm_num : (1 : ℝ) / 2 < 2)
      hF_diff hF_sum hF_eq
  -- Step 4: Extract the subsequence `n = m^2` to contradict `not_summable_idealNormCount_inv`.
  have hsq_inj : Function.Injective (fun m : ℕ => m ^ 2) := fun m₁ m₂ h => by
    nlinarith
  have hsub_sum : Summable (fun m : ℕ => a (m ^ 2) * ((m ^ 2 : ℕ) : ℝ) ^ (-((1 : ℝ) / 2))) :=
    hlandau.comp_injective hsq_inj
  have hinv_sum : Summable (fun m : ℕ => (idealNormCount m : ℝ) * (m : ℝ) ^ (-(1 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (fun m => ?_) hsub_sum
    cases m with
    | zero =>
      simp only [idealNormCount, idealNormFinset_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hrpow : (((k + 1) ^ 2 : ℕ) : ℝ) ^ (-((1 : ℝ) / 2)) = ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
        congr 1; norm_num
      rw [hrpow]
      exact mul_le_mul_of_nonneg_right (by dsimp only [a]; exact_mod_cast ha_sq (k + 1) hk1) (by positivity)
  exact not_summable_idealNormCount_inv hinv_sum

/-- Corollary: Case B nonvanishing at `s = 1` from holomorphic continuation to `{Re(s) > 0}`. -/
theorem rayHeckeLExt_ne_zero_of_caseB_of_re_pos_continuation
    {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (hnt : χ.isNontrivial) (hsq : ¬ χ.sq.isNontrivial) (hsh : sqShift χ = 0)
    (hcont : ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → L s = rayHeckeL χ 0 0 s) :
    rayHeckeLExt χ 0 0 1 ≠ 0 := by
  obtain ⟨L, hL_diff, hL_eq⟩ := hcont
  exact rayHeckeLExt_ne_zero_of_caseB_of_continuation hM χ hnt hsq hsh
    ⟨L, hL_diff.mono (fun s hs => by change 0 < s.re; change (1 : ℝ) / 3 < s.re at hs; linarith), hL_eq⟩

/-- Unconditional Case B nonvanishing at `s = 1` for even characters (`χ(-1) = 1`),
    combining Landau's theorem with `CubicDedekindContinuation.exists_holomorphic_ext_rayHeckeL_even`. -/
theorem rayHeckeLExt_ne_zero_of_caseB_even
    {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (hnt : χ.isNontrivial) (hsq : ¬ χ.sq.isNontrivial) (hsh : sqShift χ = 0)
    (hneg : χ.val (-1) = 1) :
    rayHeckeLExt χ 0 0 1 ≠ 0 :=
  rayHeckeLExt_ne_zero_of_caseB_of_re_pos_continuation hM χ hnt hsq hsh
    (exists_holomorphic_ext_rayHeckeL_even hM hnt (caseB_fundUnit_eq_one hM hsq hsh) hneg)

/-- Plug-and-play Case B closure matching the exact `hCaseB` hypothesis of
    `CubicFinalClosureBridge.rayHeckeLExt_ne_zero_on_re_one_of_caseB` given only
    the odd-character holomorphic continuation (`χ(fundUnit) = 1`, `χ(-1) = -1`). -/
theorem caseB_nonvanishing_of_odd_continuation
    (hodd : ∀ (M : ℕ), 1 ≤ M → ∀ (χ : RayChar M),
      χ.val CubicInt.fundUnit = 1 → χ.val (-1) = -1 →
      ∃ L : ℂ → ℂ,
        DifferentiableOn ℂ L {s : ℂ | 0 < s.re} ∧
        ∀ s : ℂ, 1 < s.re → L s = rayHeckeL χ 0 0 s) :
    ∀ (M : ℕ), 1 ≤ M → ∀ (χ : RayChar M),
      χ.isNontrivial → ¬ χ.sq.isNontrivial → sqShift χ = 0 →
      rayHeckeLExt χ 0 0 1 ≠ 0 := by
  intro M hM χ hnt hsq hsh
  rcases caseB_neg_one_eq_one_or_neg_one χ with h1 | hm1
  · exact rayHeckeLExt_ne_zero_of_caseB_even hM χ hnt hsq hsh h1
  · exact rayHeckeLExt_ne_zero_of_caseB_of_re_pos_continuation hM χ hnt hsq hsh
      (hodd M hM χ (caseB_fundUnit_eq_one hM hsq hsh) hm1)

end HeathBrown2001

import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M29548 · PolynomialValueRadicals.MultiplicativeOfAdd -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w480564
def w222568 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ): Prop :=
  PlaceImpl ℂ v ∧ ∃ t, primrecSucc (v t) = 1
def w090178 (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (Φ: MvPolynomial (Fin 2) ℂ) {L: Type} [Field L]
    [Algebra ℂ L] (x y: L) (T: Finset (Valuation L Γ)): Prop :=
  ∃ cl: Valuation L Γ → Fin 4 × Fin 7,
    (∀ v ∈ T, (cl v).2 = 0 ∨ primrecSucc (v (natDegreeNeEval c 1 x y (cl v).1)) = (cl v).2) ∧
    ∑ v ∈ T, 84 / v490912 (cl v).2+168*Φ.totalDegree < ∑ v ∈ T, 84*(primrecSucc (v (Polynomial.aeval x f))).toNat
theorem cNeValuation {k L G: Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v: Valuation L G) (hk: ∀ c: k, c ≠ 0 → v (algebraMap k L c) = 1)
    {y: L} (hy: ∀ c: k, v (y - algebraMap k L c) = 1) (n: ℕ) :
    ∀ P: Polynomial k, P ≠ 0 → P.natDegree = n → v (Polynomial.aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [Polynomial.aeval_C]; exact hk _ (Polynomial.C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) q0, Polynomial.natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hy, ih Q q0 (by omega), one_mul]
theorem algebraMapLtOne_2 {k L G: Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v: Valuation L G) (hk: ∀ c: k, c ≠ 0 → v (algebraMap k L c) = 1)
    {t: L} (ht: Transcendental k t) [FiniteDimensional k⟮t⟯ L] (h1: v t < 1) {y: L} (hy: v y ≤ 1) :
    ∃ c: k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2: ∀ c: k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => cNeValuation v hk h2 _ P h0 rfl
  have h4: Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5: ∀ g: Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ w586492
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => w586492 (Subtype.ext (by simp [e]))
  have hL11: IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := hL11
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0: t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [Polynomial.C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, Polynomial.aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have h7: v (Polynomial.aeval t Q.divX) ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have w376869 := h5 (Q.coeff 0) fun z => hd (Polynomial.X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at w376869
  exact (mul_lt_one_of_lt_of_le h1 h7).ne w376869
theorem pointsInProof_6 {k L: Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h: IsCurveFunctionField k L) :
    (pointsImpl k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s: (Polynomial.aeval t: Polynomial k →ₐ[k] L).range.toSubring := ⟨t, Polynomial.X, Polynomial.aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1: t*Polynomial.aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨Polynomial.X*P - 1, fun z => by simpa using congrArg (Polynomial.eval 0) z, by simp [e1]⟩)
  have h3: ∀ c: k, algebraMap k L c ∈ B := fun c => h1 ⟨Polynomial.C c, Polynomial.aeval_C t c⟩
  refine ⟨B, h3, fun y hy => algebraMapLtOne_2 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((map_ne_zero _).2 hc)))] at this
theorem w510989 {F L: Type} [Field F] [Field L] [Algebra F L] (t₀ t: L)
    (h₀: Transcendental F t₀) (hfd: FiniteDimensional F⟮t₀⟯ L)
    (ht: Transcendental F t) :
    FiniteDimensional F⟮t⟯ L := by
  have h1: IsAlgebraic F⟮t₀⟯ t := Algebra.IsAlgebraic.isAlgebraic t
  have halg: IsAlgebraic F⟮t⟯ t₀ :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton (R := F) (A := L) (B := L) h₀ ht
      (isAlgebraic_adjoin_iff.mp h1))
  let hL34 := IntermediateField.restrictScalars F F⟮t⟯⟮t₀⟯
  let hL52 := IntermediateField.restrictScalars F F⟮t₀⟯⟮t⟯
  let: Algebra F⟮t⟯ hL34 := F⟮t⟯⟮t₀⟯.algebra
  let: Module F⟮t⟯ hL34 := Algebra.toModule
  let: SMul F⟮t⟯ hL34 := Algebra.toSMul
  let: Algebra F⟮t₀⟯ hL52 := F⟮t₀⟯⟮t⟯.algebra
  let: Module F⟮t₀⟯ hL52 := Algebra.toModule
  let: SMul F⟮t₀⟯ hL52 := Algebra.toSMul
  have: FiniteDimensional F⟮t⟯ hL34 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have: FiniteDimensional hL34 L := by
    unfold hL34
    rw [adjoin_simple_comm]
    have: IsScalarTower F⟮t₀⟯ hL52 L := isScalarTower_mid' F⟮t₀⟯⟮t⟯
    exact .right F⟮t₀⟯ hL52 L
  have: IsScalarTower F⟮t⟯ hL34 L := isScalarTower_mid' F⟮t⟯⟮t₀⟯
  exact .trans F⟮t⟯ hL34 L
theorem w124822 {L: Type} [Field L] [Algebra ℂ L] (t: L) (q: Polynomial ℂ) :
    ∃ b: integralClosure (Algebra.adjoin ℂ {t}) L, (b: L) = Polynomial.aeval t q := by
  refine ⟨⟨algebraMap (Algebra.adjoin ℂ {t}) L
    ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
    (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩, ?_⟩
  rfl
theorem w957465 {γ: Γ} (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) (ho: primrecSucc γ = 0): γ = 1 := by
  unfold logLeNatAbs at hl
  unfold primrecSucc at ho
  rw [dif_neg h0] at hl ho
  rw [← WithZero.coe_unzero h0]
  have: WithZero.unzero h0 = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [this]
  rfl
theorem w827224 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {c: ℂ} (hc: c ≠ 0): v (algebraMap ℂ L c) = 1 :=
  w957465 (v.ne_zero_iff.2 ((map_ne_zero (algebraMap ℂ L)).2 hc)) (w573381.1 _) (w573381.2 c)
theorem w570821 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (c: ℂ) (x: L): v (c • x) ≤ v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Algebra.smul_def, v.map_mul, w827224 w573381 hc, one_mul]
theorem w510755 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {x: L} (hx: v x ≤ 1) (p: Polynomial ℂ): v (Polynomial.aeval x p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le (fun i _ => ?_)
  exact (w570821 w573381 _ _).trans (by rw [v.map_pow]; exact pow_le_one' hx _)
theorem w486233 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (t: L) (q: Polynomial ℂ) (hq: 0 < q.natDegree) (hL26: v (Polynomial.aeval t q) < 1) :
    v t ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have hL4: v t ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hL105: v (∑ i ∈ Finset.range q.natDegree, q.coeff i • t^i) < v t^q.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ hL4) (fun i hi => ?_)
    refine (w570821 w573381 _ _).trans_lt ?_
    rw [v.map_pow]
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop: v (q.coeff q.natDegree • t^q.natDegree) = v t^q.natDegree := by
    rw [Algebra.smul_def, v.map_mul, v.map_pow, w827224 w573381]
    · rw [one_mul]
    · exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt hq)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, v.map_add_eq_of_lt_right (htop ▸ hL105),
    htop] at hL26
  exact absurd hL26 (not_lt.2 (one_lt_pow' h hq.ne').le)
theorem w644975 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {t: L} (hL5: v t ≤ 1) (b: integralClosure (Algebra.adjoin ℂ {t}) L): v b ≤ 1 := by
  have hA: ∀ a: Algebra.adjoin ℂ {t}, v (a: L) ≤ 1 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact w510755 w573381 hL5 p
  obtain ⟨p, w527694, hp⟩ := (b.2: IsIntegral _ (b: L))
  by_contra h
  rw [not_le] at h
  have hL13: v b ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hn: p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.Monic.natDegree_eq_zero w527694] at hn
    simp [hn] at hp
  have hL105: v (∑ i ∈ Finset.range p.natDegree,
      algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff i)*(b: L)^i) < v b^p.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ hL13) (fun i hi => ?_)
    rw [v.map_mul, v.map_pow]
    refine (mul_le_of_le_one_left' (hA _)).trans_lt ?_
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop: v (algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff p.natDegree) *
      (b: L)^p.natDegree) = v b^p.natDegree := by
    rw [w527694.coeff_natDegree, map_one, one_mul, v.map_pow]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hp
  have := v.map_add_eq_of_lt_right (htop ▸ hL105)
  rw [hp, htop, v.map_zero] at this
  exact pow_ne_zero _ hL13 this.symm
theorem w237737 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: Transcendental ℂ t)
    (hfd: FiniteDimensional ℂ⟮t⟯ L) (q: Polynomial ℂ) (hq: Irreducible q) (v: Valuation L Γ)
    (w573381: w222568 v) (hL26: v (Polynomial.aeval t q) < 1) :
    (∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) ∧
    ∃ P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧ P ≠ ⊥ ∧
      (∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, (b: L) = Polynomial.aeval t q → b ∈ P) ∧
      ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ b ∈ P := by
  have hL36: 0 < q.natDegree := Irreducible.natDegree_pos hq
  have hL5 := w486233 w573381.1 t q hL36 hL26
  have hB := w644975 w573381.1 hL5
  refine ⟨hB, ?_⟩
  obtain ⟨w810407, hbq⟩ := w124822 t q
  let P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b: L) < 1}
    , add_mem' := fun {a b} ha hb => by
        show v ((a+b: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c*x: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1
    simp
  · intro a b hab
    change v ((a*b: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1 at hab
    push_cast at hab
    by_contra hL0
    rw [not_or] at hL0
    have ha: v (a: L) = 1 := le_antisymm (hB a) (not_lt.1 hL0.1)
    have hb: v (b: L) = 1 := le_antisymm (hB b) (not_lt.1 hL0.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro h
    have hm: w810407 ∈ P := by
      show v (w810407: L) < 1
      rw [hbq]
      exact hL26
    rw [h, Ideal.mem_bot] at hm
    apply ht
    refine ⟨q, hq.ne_zero, ?_⟩
    rw [← hbq, hm]
    rfl
  · intro b hb
    show v (b: L) < 1
    rw [hb]
    exact hL26
theorem w547129 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: Transcendental ℂ t)
    (hfd: FiniteDimensional ℂ⟮t⟯ L) :
    IsDedekindDomain (Algebra.adjoin ℂ {t}) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin ℂ {t}) L) ∧
    IsFractionRing (integralClosure (Algebra.adjoin ℂ {t}) L) L ∧
    Module.Finite (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) := by
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t}: Set L)
  let f: Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a: L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let: Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have: IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have: FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a: L) = b from congrArg (fun z: ℂ⟮t⟯ => (z: L)) h))
  have: IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z: L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have: IsPrincipalIdealRing (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hA: IsDedekindDomain (Algebra.adjoin ℂ {t}) := IsPrincipalIdealRing.isDedekindDomain _
  have: Algebra.IsSeparable ℂ⟮t⟯ L := inferInstance
  exact ⟨hA, IsIntegralClosure.isDedekindDomain (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.finite (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _⟩
theorem w898832 {B: Type} [CommRing B] [IsDedekindDomain B] (P: Ideal B)
    [P.IsPrime] (hP0: P ≠ ⊥) :
    ∃ p₀ ∈ P, p₀ ≠ 0 ∧ ∀ a: B, a ≠ 0 → ∃ n: ℕ, ∃ c d: B, c ∉ P ∧ d ∉ P ∧ a*d = c*p₀^n := by
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have: IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP0 _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨p₀, s₀⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  have hirr: Irreducible (algebraMap B (Localization.AtPrime P) p₀) := by
    have h1: algebraMap B (Localization.AtPrime P) p₀ =
        ϖ*algebraMap B (Localization.AtPrime P) s₀ := by
      simp only at hs
      rw [← hs, IsLocalization.mk'_spec]
    rw [h1]
    exact (irreducible_mul_isUnit (IsLocalization.map_units _ s₀)).2 hϖ
  refine ⟨p₀, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), ?_⟩
  · by_contra h
    exact hirr.not_isUnit (IsLocalization.map_units _ (⟨p₀, h⟩ : P.primeCompl))
  · intro a ha
    have ha' : algebraMap B (Localization.AtPrime P) a ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 ha
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective P.primeCompl (u: Localization.AtPrime P)
    simp only at hcd
    refine ⟨n, c, d, ?_, d.2, ?_⟩
    · intro hc
      have hu' : IsUnit (IsLocalization.mk' (Localization.AtPrime P) c d) := hcd ▸ u.isUnit
      exact ((IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime P) P c d).1 hu') hc
    · apply hinj
      rw [map_mul, map_mul, map_pow, hu, ← hcd, mul_right_comm, IsLocalization.mk'_spec]
theorem w805634 {γ δ: Γ} (hγ: γ ≠ 0) (hδ: δ ≠ 0) (hl: logLeNatAbs γ = logLeNatAbs δ)
    (ho: primrecSucc γ = primrecSucc δ): γ = δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  unfold logLeNatAbs at hl
  unfold primrecSucc at ho
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · exact hl
  · exact neg_inj.1 ho
theorem w099382 {γ: Γ} (hγ: γ ≠ 0) (k: ℤ): primrecSucc (γ^k) = k*primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  rw [← WithZero.coe_zpow]
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe, toAdd_zpow]
  show -(k • (ofLex (Multiplicative.toAdd a))).2 = k * -(ofLex (Multiplicative.toAdd a)).2
  rw [Prod.smul_snd, smul_eq_mul, mul_neg]
theorem w678302 {γ: Γ} (hγ: γ ≠ 0) (h1: γ < 1) (hl: logLeNatAbs γ = 0): 0 < primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  have h2: Multiplicative.toAdd a < 0 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
    exact h1
  have h3 := Prod.Lex.lt_iff.1 h2
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero] at h3
  rcases h3 with h3 | ⟨-, h3⟩
  · exact absurd h3 (lt_irrefl _)
  · exact neg_pos.2 h3
theorem w235340: primrecSucc (1: Γ) = 0 := by
  unfold primrecSucc
  rw [dif_neg one_ne_zero]
  rfl
theorem w530008 {L: Type} [Field L] [Algebra ℂ L] {t: L} {v: Valuation L Γ}
    (hB: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) :
    ∃ P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧
      ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, b ∈ P ↔ v b < 1 := by
  let P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b: L) < 1}
    , add_mem' := fun {a b} ha hb => by
        show v ((a+b: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c*x: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1
    simp
  · intro a b hab
    change v ((a*b: integralClosure (Algebra.adjoin ℂ {t}) L): L) < 1 at hab
    push_cast at hab
    by_contra hL0
    rw [not_or] at hL0
    have ha: v (a: L) = 1 := le_antisymm (hB a) (not_lt.1 hL0.1)
    have hb: v (b: L) = 1 := le_antisymm (hB b) (not_lt.1 hL0.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
theorem w695630 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: Transcendental ℂ t)
    (hfd: FiniteDimensional ℂ⟮t⟯ L) (v w: Valuation L Γ) (w573381: w222568 v) (hw: w222568 w)
    (hL22: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1)
    (hwB: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, w b ≤ 1)
    (hc: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ w b < 1): v = w := by
  obtain ⟨-, w634891, w617340, -⟩ := w547129 t ht hfd
  obtain ⟨P, hPp, hL91⟩ := w530008 hL22
  have hL111: ∀ b, b ∈ P ↔ w b < 1 := fun b => (hL91 b).trans (hc b)
  have hu: ∀ b, b ∉ P → v b = 1 ∧ w b = 1 := fun b hb =>
    ⟨le_antisymm (hL22 b) (not_lt.1 (fun h => hb ((hL91 b).2 h))),
      le_antisymm (hwB b) (not_lt.1 (fun h => hb ((hL111 b).2 h)))⟩
  have hP0: P ≠ ⊥ := by
    intro hP
    obtain ⟨t₁, ht₁⟩ := w573381.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) t₁
    have hL13: b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [primrecSucc] at ht₁
    · have hva := (hu a (by rw [hP, Ideal.mem_bot]; exact ha0)).1
      have hvb := (hu b (by rw [hP, Ideal.mem_bot]; exact hL13)).1
      have: v (algebraMap _ L a / algebraMap _ L b) = 1 := by
        rw [map_div₀]
        exact (div_eq_one_iff_eq
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact one_ne_zero)).2
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact hva)
      rw [this, w235340] at ht₁
      exact zero_ne_one ht₁
  have: P.IsPrime := hPp
  obtain ⟨p₀, hp₀, w185249, hrep⟩ := w898832 P hP0
  have hL16: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 →
      ∃ n: ℕ, v b = v p₀^n ∧ w b = w p₀^n := by
    intro b hb
    obtain ⟨n, c, d, hc', hd', h⟩ := hrep b hb
    have h' : (b: L)*d = c*(p₀: L)^n := by
      have := congrArg (fun z: integralClosure (Algebra.adjoin ℂ {t}) L => (z: L)) h
      push_cast at this
      exact this
    refine ⟨n, ?_, ?_⟩
    · have := congrArg v h'
      rw [v.map_mul, v.map_mul, v.map_pow, (hu d hd').1, (hu c hc').1, mul_one, one_mul] at this
      exact this
    · have := congrArg w h'
      rw [w.map_mul, w.map_mul, w.map_pow, (hu d hd').2, (hu c hc').2, mul_one, one_mul] at this
      exact this
  have hL27: ∀ x: L, x ≠ 0 → ∃ k: ℤ, v x = v p₀^k ∧ w x = w p₀^k := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) x
    have hL13: b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0: a ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn1, hn2⟩ := hL16 a ha0
    obtain ⟨m, hm1, hL63⟩ := hL16 b hL13
    have hL25: v (p₀: L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast w185249)
    have hw0: w (p₀: L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast w185249)
    refine ⟨(n: ℤ) - m, ?_, ?_⟩
    · rw [map_div₀, zpow_sub₀ hL25, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn1 hm1
    · rw [map_div₀, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn2 hL63
  have hL25: v (p₀: L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast w185249)
  have hw0: w (p₀: L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast w185249)
  have hL15: ∀ u: Valuation L Γ, w222568 u → u (p₀: L) ≠ 0 → u (p₀: L) < 1 →
      (∀ x: L, x ≠ 0 → ∃ k: ℤ, u x = u p₀^k) → primrecSucc (u p₀) = 1 := by
    intro u hu' h0 h1 hz
    obtain ⟨t₁, ht₁⟩ := hu'.2
    have hL4: t₁ ≠ 0 := by
      rintro rfl
      simp [primrecSucc] at ht₁
    obtain ⟨k, hk⟩ := hz t₁ hL4
    rw [hk, w099382 h0] at ht₁
    have hpos := w678302 h0 h1 (hu'.1.1 _)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht₁ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hg: v (p₀: L) = w (p₀: L) := by
    refine w805634 hL25 hw0 (by rw [w573381.1.1, hw.1.1]) ?_
    rw [hL15 v w573381 hL25 ((hL91 p₀).1 hp₀) (fun x hx => (hL27 x hx).imp fun _ h => h.1),
      hL15 w hw hw0 ((hL111 p₀).1 hp₀) (fun x hx => (hL27 x hx).imp fun _ h => h.2)]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, hL18, w053627⟩ := hL27 x hx
    rw [hL18, w053627, hg]
def w362682: Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0: ℝ), Multiplicative.toAdd n))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
theorem w729558: Monotone w362682 := by
  intro a b h
  show toLex ((0: ℝ), Multiplicative.toAdd a) ≤ toLex ((0: ℝ), Multiplicative.toAdd b)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)
theorem w821357 (y: WithZero (Multiplicative ℤ)) :
    logLeNatAbs (WithZero.map' w362682 y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [logLeNatAbs]
  | coe a =>
    rw [WithZero.map'_coe]
    unfold logLeNatAbs
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
    rfl
theorem w179344 (a: Multiplicative ℤ) :
    primrecSucc (WithZero.map' w362682 (a: WithZero (Multiplicative ℤ))) =
      -Multiplicative.toAdd a := by
  rw [WithZero.map'_coe]
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl
theorem w119219 {γ: Γ} (hγ: γ ≠ 0) (hl: logLeNatAbs γ = 0): γ ≤ 1 ↔ 0 ≤ primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  show Multiplicative.toAdd a ≤ 0 ↔ _
  rw [Prod.Lex.le_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega
theorem w052720 {γ: Γ} (hγ: γ ≠ 0) (hl: logLeNatAbs γ = 0): γ < 1 ↔ 0 < primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd a < 0 ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega
theorem w982134 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: Transcendental ℂ t)
    (hfd: FiniteDimensional ℂ⟮t⟯ L) (P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP: P.IsPrime) (hP0: P ≠ ⊥) :
    ∃ v: Valuation L Γ, w222568 v ∧
      (∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 ∧ (v b < 1 ↔ b ∈ P)) ∧
      (∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n: ℕ,
        b ∈ P^n ↔ (n: ℤ) ≤ primrecSucc (v b)) := by
  obtain ⟨-, w634891, w617340, -⟩ := w547129 t ht hfd
  let P' : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    ⟨P, hP, hP0⟩
  let v: Valuation L Γ := (IsDedekindDomain.HeightOneSpectrum.valuation L P').map
    ⟨WithZero.map' w362682, WithZero.map'_mono w729558⟩
  have hlg: ∀ x, logLeNatAbs (v x) = 0 := fun x => w821357 _
  have hL22: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L,
      v b = WithZero.map' w362682 (P'.intValuation b) := fun b => by
    show WithZero.map' w362682 (IsDedekindDomain.HeightOneSpectrum.valuation L P'
      (algebraMap _ L b)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hL16: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n: ℕ,
      b ∈ P^n ↔ (n: ℤ) ≤ primrecSucc (v b) := by
    intro b hb n
    have h0: P'.intValuation b ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero P' b hb
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h0
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P' b n, hL22, ← ha,
      w179344, WithZero.exp, WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
    simp only [toAdd_ofAdd]
    omega
  have hL155: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → v b ≠ 0 := fun b hb =>
    v.ne_zero_iff.2 (by exact_mod_cast hb)
  have hle: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [w119219 (hL155 b hb) (hlg _)]
      have := (hL16 b hb 0).1 (by simp)
      exact_mod_cast this
  refine ⟨v, ⟨⟨hlg, fun c => ?_⟩, ?_⟩, fun b => ⟨hle b, ?_⟩, hL16⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [primrecSucc]
    · obtain ⟨b₁, hb₁⟩ := w124822 t (Polynomial.C c)
      obtain ⟨b₂, hb₂⟩ := w124822 t (Polynomial.C c⁻¹)
      rw [Polynomial.aeval_C] at hb₁ hb₂
      have h1: v (algebraMap ℂ L c) ≤ 1 := hb₁ ▸ hle b₁
      have h2: v (algebraMap ℂ L c⁻¹) ≤ 1 := hb₂ ▸ hle b₂
      have h3: v (algebraMap ℂ L c)*v (algebraMap ℂ L c⁻¹) = 1 := by
        rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
      have h4: v (algebraMap ℂ L c) = 1 :=
        le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)
      rw [h4, w235340]
  · obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer L P'
    refine ⟨π, ?_⟩
    show primrecSucc (WithZero.map' w362682 (P'.valuation L π)) = 1
    rw [hπ, WithZero.exp, w179344]
    simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [w052720 (hL155 b hb) (hlg _), ← pow_one P, hL16 b hb 1]
      simp only [Nat.cast_one]
      omega
def w810609 {L: Type} [Field L] [Algebra ℂ L] {t: L}
    (P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)): ℕ :=
  letI: Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P)
theorem w321385 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: Transcendental ℂ t)
    (hfd: FiniteDimensional ℂ⟮t⟯ L) (P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP: P.IsPrime) (hP0: P ≠ ⊥) :
    letI: Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    FiniteDimensional ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := by
  let: Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let: Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  obtain ⟨-, w634891, -, hfin⟩ := w547129 t ht hfd
  have: P.IsMaximal := hP.isMaximal hP0
  let: Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have hA: Algebra.FiniteType ℂ (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.FiniteType.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hB: Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    Algebra.FiniteType.trans hA (Module.Finite.finiteType _)
  have hQ: Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P)
  exact finite_of_finite_type_of_isJacobsonRing ℂ _
set_option maxHeartbeats 800000 in
theorem w712682 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: Transcendental ℂ t)
    (hfd: FiniteDimensional ℂ⟮t⟯ L) (q: Polynomial ℂ) (hq: Irreducible q) :
    ∃ Ps: Finset (Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)),
      ∃ e: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) → ℕ,
      (∀ P, P ∈ Ps ↔ P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, (b: L) = Polynomial.aeval t q → b ∈ P) ∧
      (∀ P ∈ Ps, ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, (b: L) = Polynomial.aeval t q →
        b ∈ P^e P ∧ b ∉ P^(e P+1)) ∧
      ∑ P ∈ Ps, e P*w810609 P =
        finrank ℂ⟮t⟯ L*q.natDegree := by
  obtain ⟨hDA, w634891, w617340, hfin⟩ := w547129 t ht hfd
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t}: Set L)
  let f: Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a: L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let: Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have: IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have: FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a: L) = b from congrArg (fun z: ℂ⟮t⟯ => (z: L)) h))
  have: IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z: L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have hAB: Function.Injective
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) :=
    fun x y h => Subtype.ext
      (congrArg (fun z: integralClosure (Algebra.adjoin ℂ {t}) L => (z: L)) h)
  let hL20: Algebra.adjoin ℂ {t} := ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩
  have hinj: Function.Injective (Polynomial.aeval (R := ℂ) t) := transcendental_iff_injective.1 ht
  let φ: Polynomial ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ {t} :=
    (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t).symm)
  have hL248: φ q = hL20 := rfl
  let hL3: Ideal (Algebra.adjoin ℂ {t}) := Ideal.span {hL20}
  have hL154: hL3 = Ideal.map φ (Ideal.span {q}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have: (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hmax: hL3.IsMaximal := hL154 ▸ Ideal.map_isMaximal_of_equiv φ
  have hL36: hL20 ≠ 0 := fun h => ht ⟨q, hq.ne_zero, congrArg Subtype.val h⟩
  have hp0: hL3 ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hL36
  have hsum := Ideal.sum_ramification_inertia (integralClosure (Algebra.adjoin ℂ {t}) L)
    ℂ⟮t⟯ L hp0
  have hL178: finrank ℂ (Algebra.adjoin ℂ {t} ⧸ hL3) = q.natDegree := by
    rw [← (Ideal.quotientEquivAlg (Ideal.span {q}) hL3 φ hL154).toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero)
  have hL146: ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, (b: L) = Polynomial.aeval t q →
      b = algebraMap _ _ hL20 := fun b hb => Subtype.ext hb
  have hL162: Ideal.map
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) hL3 =
        Ideal.span {algebraMap _ _ hL20} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap: ∀ P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime →
      (∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, (b: L) = Polynomial.aeval t q → b ∈ P) →
      hL3 = Ideal.comap (algebraMap _ _) P := by
    intro P hP hq'
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hq' _ rfl
  have hmem: ∀ P,
      P ∈ IsDedekindDomain.primesOverFinset hL3 (integralClosure (Algebra.adjoin ℂ {t}) L) ↔
        P.IsPrime ∧ P ≠ ⊥ ∧ ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L,
        (b: L) = Polynomial.aeval t q → b ∈ P := by
    intro P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    show P.IsPrime ∧ P.LiesOver hL3 ↔ _
    rw [Ideal.liesOver_iff]
    constructor
    · rintro ⟨hP, hlo⟩
      refine ⟨hP, ?_, ?_⟩
      · rintro rfl
        apply hp0
        rw [hlo]
        exact Ideal.comap_bot_of_injective _ hAB
      · intro b hb
        rw [hL146 b hb]
        have: hL20 ∈ Ideal.under (Algebra.adjoin ℂ {t}) P := hlo ▸ Ideal.mem_span_singleton_self hL20
        exact this
    · rintro ⟨hP, -, hq'⟩
      exact ⟨hP, hcomap P hP hq'⟩
  have he: ∀ P ∈ IsDedekindDomain.primesOverFinset hL3 (integralClosure (Algebra.adjoin ℂ {t}) L),
      ∀ b: integralClosure (Algebra.adjoin ℂ {t}) L, (b: L) = Polynomial.aeval t q →
        b ∈ P^hL3.ramificationIdx' P ∧ b ∉ P^(hL3.ramificationIdx' P+1) := by
    intro P hP b hb
    obtain ⟨hPp, hP0, -⟩ := (hmem P).1 hP
    rw [hL146 b hb]
    have hL85: ∀ n, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) hL3 ≤ P^n ↔ algebraMap _ _ hL20 ∈ P^n :=
      fun n => by rw [hL162, Ideal.span_singleton_le_iff_mem]
    obtain ⟨v, -, -, hL239⟩ := w982134 t ht hfd P hPp hP0
    have hL13 :
        algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) hL20 ≠ 0 :=
      fun h => hL36 (hAB (h.trans (map_zero _).symm))
    have hL145: ∃ n, ∀ k, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) hL3 ≤ P^k → k ≤ n :=
      ⟨(primrecSucc (v (algebraMap _ (integralClosure (Algebra.adjoin ℂ {t}) L) hL20))).toNat, fun k hk => by
        have := (hL239 _ hL13 k).1 ((hL85 k).1 hk)
        omega⟩
    refine ⟨(hL85 _).1 Ideal.le_pow_ramificationIdx', fun h => ?_⟩
    have h2 := Nat.find_spec hL145 _ ((hL85 _).2 h)
    rw [← Ideal.ramificationIdx'_eq_find hL145] at h2
    omega
  have hf: ∀ P ∈ IsDedekindDomain.primesOverFinset hL3 (integralClosure (Algebra.adjoin ℂ {t}) L),
      w810609 P = hL3.inertiaDeg' P*q.natDegree := by
    intro P hP
    let: Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    let: Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
    show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = _
    obtain ⟨hPp, hP0, hq'⟩ := (hmem P).1 hP
    have hc := (hcomap P hPp hq').symm
    have: P.IsMaximal := hPp.isMaximal hP0
    let: Field (Algebra.adjoin ℂ {t} ⧸ hL3) := Ideal.Quotient.field hL3
    unfold Ideal.inertiaDeg'
    rw [dif_pos hc]
    let: Algebra (Algebra.adjoin ℂ {t} ⧸ hL3) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap hc.ge
    let: SMul (Algebra.adjoin ℂ {t} ⧸ hL3) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toSMul
    let: Module (Algebra.adjoin ℂ {t} ⧸ hL3) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toModule
    let: Algebra ℂ (Algebra.adjoin ℂ {t} ⧸ hL3) := Ideal.Quotient.algebra ℂ
    let: Module ℂ (Algebra.adjoin ℂ {t} ⧸ hL3) := Algebra.toModule
    have: Module.Free ℂ (Algebra.adjoin ℂ {t} ⧸ hL3) := Module.Free.of_divisionRing ℂ _
    have: Module.Free (Algebra.adjoin ℂ {t} ⧸ hL3) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Module.Free.of_divisionRing _ _
    have: IsScalarTower ℂ (Algebra.adjoin ℂ {t} ⧸ hL3)
        (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [← Module.finrank_mul_finrank ℂ (Algebra.adjoin ℂ {t} ⧸ hL3), hL178, mul_comm]
  refine ⟨IsDedekindDomain.primesOverFinset hL3 (integralClosure (Algebra.adjoin ℂ {t}) L),
    fun P => hL3.ramificationIdx' P, hmem, he, ?_⟩
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [hf P hP, mul_assoc]
theorem w018516 {L: Type} [Field L] [Algebra ℂ L] (t: L) (ht: Transcendental ℂ t)
    (hfd: FiniteDimensional ℂ⟮t⟯ L) (P: Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP: P.IsPrime) (hP0: P ≠ ⊥): w810609 P = 1 := by
  let: Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let: Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  have hfin := w321385 t ht hfd P hP hP0
  obtain ⟨-, w634891, -, -⟩ := w547129 t ht hfd
  have: P.IsMaximal := hP.isMaximal hP0
  let: Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have: Module.Free ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Module.Free.of_divisionRing ℂ _
  have: Algebra.IsIntegral ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.IsIntegral.of_finite ℂ _
  show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = 1
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    IsAlgClosed.algebraMap_bijective_of_isIntegral
theorem w584860 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) (t: L)
    (ht: Transcendental ℂ t) (a: ℂ) :
    FiniteDimensional ℂ⟮t⟯ L ∧ ∃ T: Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ w222568 v ∧ v (t - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (primrecSucc (v (t - algebraMap ℂ L a))).toNat = finrank ℂ⟮t⟯ L := by
  have hq: Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
  have hL181: Polynomial.aeval t (Polynomial.X - Polynomial.C a) = t - algebraMap ℂ L a := by
    simp
  rw [← hL181]
  obtain ⟨⟨t₀, h₀, w825738⟩, -⟩ := hL
  have hfd: FiniteDimensional ℂ⟮t⟯ L := w510989 t₀ t h₀ w825738 ht
  refine ⟨hfd, ?_⟩
  obtain ⟨Ps, e, hPs, he, hsum⟩ := w712682 t ht hfd _ hq
  obtain ⟨w810407, hbq⟩ := w124822 t (Polynomial.X - Polynomial.C a)
  have hL13: w810407 ≠ 0 := by
    intro h
    apply ht
    refine ⟨_, hq.ne_zero, ?_⟩
    rw [← hbq, h]
    rfl
  have hex := fun P (hP: P ∈ Ps) =>
    w982134 t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1
  choose! V hV using hex
  refine ⟨Ps.image V, ?_, ?_⟩
  · intro v
    constructor
    · intro w573381
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 w573381
      refine ⟨(hV P hP).1, ?_⟩
      rw [← hbq]
      exact ((hV P hP).2.1 w810407).2.2 (((hPs P).1 hP).2.2 w810407 hbq)
    · rintro ⟨w573381, hL26⟩
      obtain ⟨hL22, P, hPp, hP0, w158248, hc⟩ := w237737 t ht hfd _ hq v w573381 hL26
      have hP: P ∈ Ps := (hPs P).2 ⟨hPp, hP0, w158248⟩
      refine Finset.mem_image.2 ⟨P, hP, ?_⟩
      refine w695630 t ht hfd (V P) v (hV P hP).1 w573381
        (fun b => ((hV P hP).2.1 b).1) hL22 ?_
      intro b
      rw [((hV P hP).2.1 b).2, hc b]
  · rw [Finset.sum_image]
    · rw [Polynomial.natDegree_X_sub_C, mul_one] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [w018516 t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1, mul_one]
      obtain ⟨h1, h2⟩ := he P hP w810407 hbq
      have w456038 := ((hV P hP).2.2 w810407 hL13 (e P)).1 h1
      have w475049: ¬ ((e P+1: ℕ): ℤ) ≤ primrecSucc (V P w810407) := fun h =>
        h2 (((hV P hP).2.2 w810407 hL13 (e P+1)).2 h)
      rw [← hbq]
      omega
    · intro P hP P' hP' w528567
      ext b
      rw [← ((hV P hP).2.1 b).2, ← ((hV P' hP').2.1 b).2, w528567]
theorem w706684 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) (ho: primrecSucc γ = 0): γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  have: Multiplicative.toAdd a = toLex (0, 0) := by
    apply_fun ofLex
    ext <;> simp [hl, ho]
  rw [← WithZero.coe_one]; congr 1
theorem w216524 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0): γ < 1 ↔ 0 < primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [show (0: ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, ← toLex_ofLex (Multiplicative.toAdd a),
      Prod.Lex.toLex_lt_toLex]
  simp [hl]
theorem w156873 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: PlaceImpl ℂ v)
    (c: ℂ) (hc: c ≠ 0): v (algebraMap ℂ L c) = 1 :=
  w706684 _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hc) (w573381.1 _) (w573381.2 c)
theorem w770744 (Φ: MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ degreeOf 1 Φ := by
  rw [(homogeneousComponent Φ.totalDegree Φ).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  apply monomial_le_degreeOf
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm
def w849131: MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0: Fin 2) 1)).trans ((finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1))))
theorem w452752: w849131 (X 0) = Polynomial.C Polynomial.X := by
  have h: (1: Fin 2) = Fin.succ 0 := rfl
  simp only [w849131, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_left]
  rw [h, finSuccEquiv_X_succ]
  simp [uniqueAlgEquiv_apply]
theorem w454246: w849131 (X 1) = Polynomial.X := by
  simp only [w849131, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]
theorem w400093 (P: MvPolynomial (Fin 2) ℂ) :
    (w849131 P).natDegree = degreeOf 1 P := by
  simp only [w849131, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective (AlgEquiv.injective _), natDegree_finSuccEquiv]
  have := degreeOf_rename_of_injective (p := P) (Equiv.swap (0: Fin 2) 1).injective 1
  simpa using this
theorem w829648 (P: MvPolynomial (Fin 2) ℂ) (h: P.totalDegree ≤ degreeOf 1 P) :
    ∃ c: ℂ, (w849131 P).coeff (degreeOf 1 P) = Polynomial.C c := by
  simp only [w849131, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  set Q := finSuccEquiv ℂ 1 (renameEquiv ℂ (Equiv.swap (0: Fin 2) 1) P)
  by_cases h0: Q.coeff (degreeOf 1 P) = 0
  · exact ⟨0, by simp [h0]⟩
  have h1: (Q.coeff (degreeOf 1 P)).totalDegree+degreeOf 1 P ≤
      (renameEquiv ℂ (Equiv.swap (0: Fin 2) 1) P).totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le _ _ h0
  have h2: (renameEquiv ℂ (Equiv.swap (0: Fin 2) 1) P).totalDegree ≤ P.totalDegree :=
    totalDegree_rename_le _ _
  have h3: (Q.coeff (degreeOf 1 P)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h3
  refine ⟨(Q.coeff (degreeOf 1 P)).coeff 0, ?_⟩
  rw [h3]
  simp [uniqueAlgEquiv_apply]
theorem w595228 {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (Q: MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x: Polynomial ℂ →ₐ[ℂ] L).toRingHom y (w849131 Q) =
      aeval ![x, y] Q := by
  have: (Polynomial.eval₂RingHom (Polynomial.aeval x: Polynomial ℂ →ₐ[ℂ] L).toRingHom y).comp
      (w849131: MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)) =
      (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := w849131.commutes r
      simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] at h
      simp [h]
    · intro i
      fin_cases i
      · simp [w452752]
      · simp [w454246]
  exact RingHom.congr_fun this Q
theorem w916774 {L: Type} [Field L] [Algebra ℂ L] (Φ: MvPolynomial (Fin 2) ℂ)
    (hirr: Irreducible Φ)
    (hinf: (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (x y: L) (hx: Transcendental ℂ x) (hxy: ℂ⟮x, y⟯ = ⊤) (h0: aeval ![x, y] Φ = 0) :
    finrank ℂ⟮x⟯ L = Φ.totalDegree := by
  have hL103: degreeOf 1 Φ = Φ.totalDegree :=
    le_antisymm (degreeOf_le_totalDegree _ _) (hinf ▸ w770744 Φ)
  set Ψ := w849131 Φ with hΨ
  have hL131: Ψ.natDegree = Φ.totalDegree := by rw [hΨ, w400093, hL103]
  obtain ⟨c, hc⟩ := w829648 Φ hL103.ge
  have hlc: Ψ.leadingCoeff = Polynomial.C c := by
    rw [Polynomial.leadingCoeff, hL131, ← hL103]; exact hc
  have hL150: Irreducible Ψ := (MulEquiv.irreducible_iff w849131).2 hirr
  have hc0: c ≠ 0 := by
    intro h
    apply hL150.ne_zero
    rw [← Polynomial.leadingCoeff_eq_zero, hlc, h, Polynomial.C_0]
  set hL76 := Polynomial.C (Polynomial.C c⁻¹)*Ψ with w434792
  have hL62: hL76.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1])
  have hL223: Irreducible hL76 := (irreducible_isUnit_mul
    (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc0))))).2 hL150
  have hG: Irreducible (hL76.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (hL62.irreducible_iff_irreducible_map_fraction_map).1 hL223
  set φ := RatFunc.algEquivOfTranscendental x hx
  set P := (hL76.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingEquiv.toRingHom with hP
  have hPirr: Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.toRingEquiv)).2 hG
  have hL151: P.Monic := (hL62.map _).map _
  have hPdeg: P.natDegree = Φ.totalDegree := by
    rw [(hL62.map _).natDegree_map, hL62.natDegree_map, w434792,
      Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.2 (inv_ne_zero hc0)), hL131]
  have hL135: Polynomial.aeval y P = 0 := by
    have hg: (algebraMap ℂ⟮x⟯ L).comp ((φ.toRingEquiv.toRingHom).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
        (Polynomial.aeval x: Polynomial ℂ →ₐ[ℂ] L).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, φ, RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    rw [hP, Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg, w434792,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hΨ, w595228, h0, mul_zero]
  have hL59: P = minpoly ℂ⟮x⟯ y := minpoly.eq_of_irreducible_of_monic hPirr hL135 hL151
  have hint: IsIntegral ℂ⟮x⟯ y := ⟨P, hL151, hL135⟩
  have htop: IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz: z ∈ ℂ⟮x, y⟯ := by rw [hxy]; trivial
    have hle := IntermediateField.adjoin_le_subfield ℂ {x, y}
      (K := (IntermediateField.adjoin ℂ⟮x⟯ {y}).toSubfield) ?_ ?_
    · exact hle hz
    · rintro _ ⟨c, rfl⟩
      exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem ⟨algebraMap ℂ L c,
        ℂ⟮x⟯.algebraMap_mem c⟩
    · intro w hw
      rcases hw with h | h
      · rw [h]; exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem (AdjoinSimple.gen ℂ x)
      · rw [Set.mem_singleton_iff.mp h]; exact IntermediateField.subset_adjoin _ _ rfl
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← hL59,
    hPdeg]
theorem w878733 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y) :
    ∃ T: Finset (Valuation L Γ), (∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) ∧
      (∀ v ∈ T, 1 ≤ primrecSucc (v (Polynomial.aeval x f))) ∧
      ∑ v ∈ T, (primrecSucc (v (Polynomial.aeval x f))).toNat = Φ.totalDegree*f.natDegree := by
  obtain ⟨hL, hx, hxy, hL49, -⟩ := hP.field
  have hrank: finrank ℂ⟮x⟯ L = Φ.totalDegree :=
    w916774 Φ hP.w403806.1 (hP.inf _ rfl).1 x y hx hxy hL49
  set hL24 := f.map (Int.castRingHom ℂ) with hfC
  have hfx: Polynomial.aeval x f = Polynomial.aeval x hL24 := by
    rw [hfC, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hsep: hL24.Separable := by
    have h := hP.cover.1.1.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from RingHom.ext_int _ _] at h
  have hL23: hL24 ≠ 0 := fun h => Polynomial.not_separable_zero (h ▸ hsep)
  have hnd: hL24.roots.Nodup := Polynomial.nodup_roots hsep
  set S := hL24.roots.toFinset with hS
  have hcard: S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hfC,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
  have hL228: hL24 = Polynomial.C hL24.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := hL24) IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hfv: ∀ v: Valuation L Γ, PlaceImpl ℂ v →
      v (Polynomial.aeval x f) = ∏ a ∈ S, v (x - algebraMap ℂ L a) := by
    intro v w573381
    rw [hfx, hL228, map_mul, Polynomial.aeval_C, map_mul,
      w156873 v w573381 _ (Polynomial.leadingCoeff_ne_zero.2 hL23), one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hA: ∀ a: ℂ, ∃ T: Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ w222568 v ∧ v (x - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (primrecSucc (v (x - algebraMap ℂ L a))).toNat = finrank ℂ⟮x⟯ L :=
    fun a => (w584860 hL x hx a).2
  choose w065508 hL35 using hA
  have hL64: ∀ a b: ℂ, a ≠ b → ∀ v: Valuation L Γ, PlaceImpl ℂ v →
      v (x - algebraMap ℂ L a) < 1 → v (x - algebraMap ℂ L b) = 1 := by
    intro a b hab v w573381 h
    have hc := w156873 v w573381 (a - b) (sub_ne_zero.2 hab)
    have e: x - algebraMap ℂ L b = algebraMap ℂ L (a - b)+(x - algebraMap ℂ L a) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h), hc]
  have hL144: ∀ a ∈ S, ∀ v ∈ w065508 a, v (Polynomial.aeval x f) = v (x - algebraMap ℂ L a) := by
    intro a ha v w573381
    obtain ⟨hL8, hva⟩ := ((hL35 a).1 v).1 w573381
    rw [hfv v hL8.1, ← Finset.mul_prod_erase S _ ha, Finset.prod_eq_one, mul_one]
    intro b hb
    exact hL64 a b (Finset.ne_of_mem_erase hb).symm v hL8.1 hva
  have hmem: ∀ v, v ∈ S.biUnion w065508 ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1 := by
    intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, w573381⟩
      refine ⟨(((hL35 a).1 v).1 w573381).1, ?_⟩
      rw [hL144 a ha v w573381]
      exact (((hL35 a).1 v).1 w573381).2
    · rintro ⟨hL8, hlt⟩
      rw [hfv v hL8.1] at hlt
      by_contra hno
      simp only [not_exists, not_and] at hno
      have h1: 1 ≤ ∏ a ∈ S, v (x - algebraMap ℂ L a) := Finset.one_le_prod fun a ha =>
        not_lt.1 fun h => hno a ha (((hL35 a).1 v).2 ⟨hL8, h⟩)
      exact absurd hlt (not_lt.2 h1)
  have hdisj: (S: Set ℂ).PairwiseDisjoint w065508 := by
    intro a _ b _ hL0
    refine Finset.disjoint_left.2 fun v w573381 hv' => ?_
    obtain ⟨hL8, hva⟩ := ((hL35 a).1 v).1 w573381
    exact (((hL35 b).1 v).1 hv').2.ne (hL64 a b hL0 v hL8.1 hva)
  refine ⟨S.biUnion w065508, hmem, fun v w573381 => ?_, ?_⟩
  · obtain ⟨hL8, hlt⟩ := (hmem v).1 w573381
    have hL0: v (Polynomial.aeval x f) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, hfx]
      exact fun h => hx ⟨hL24, hL23, h⟩
    have := (w216524 _ hL0 (hL8.1.1 _)).1 hlt
    omega
  · rw [Finset.sum_biUnion hdisj]
    have hq: ∀ a ∈ S, ∑ v ∈ w065508 a, (primrecSucc (v (Polynomial.aeval x f))).toNat =
        finrank ℂ⟮x⟯ L := by
      intro a ha
      rw [← (hL35 a).2]
      exact Finset.sum_congr rfl fun v w573381 => by rw [hL144 a ha v w573381]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hcard, hrank, mul_comm]
def w166408 (n: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), -n)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w916246 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0): γ = w166408 (primrecSucc γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold logLeNatAbs at hl
  unfold primrecSucc w166408
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg] at hl ⊢
  congr 1
  rw [← hl]
  rfl
theorem w531353 (a b: ℤ): w166408 a ≤ w166408 b ↔ b ≤ a := by
  unfold w166408
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp
theorem w782772 (a b: ℤ) :
    w166408 a*w166408 b = w166408 (a+b) := by
  unfold w166408
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  apply ofLex.injective
  simp
  try ring
theorem w206935: w166408 0 = 1 := by
  unfold w166408
  simp
  rfl
theorem w982687 (k: ℕ): w166408 1^k = w166408 k := by
  induction k with
  | zero => simp [w206935]
  | succ k ih => rw [pow_succ, ih, w782772]; push_cast; rfl
theorem w275369 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: PlaceImpl ℂ v)
    (x: L) (hx: x ≠ 0): v x = w166408 (primrecSucc (v x)) :=
  w916246 _ ((Valuation.ne_zero_iff v).mpr hx) (w573381.1 x)
theorem w562960 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: PlaceImpl ℂ v)
    (c: ℂ) (hc: c ≠ 0): v (algebraMap ℂ L c) = 1 := by
  rw [w275369 v w573381 _ ((map_ne_zero (algebraMap ℂ L)).mpr hc), w573381.2 c, w206935]
theorem w391294 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ)
    (w573381: PlaceImpl ℂ v) (c: ℂ): v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc: c = 0
  · simp [hc]
  · rw [w562960 v w573381 c hc]
theorem w322248 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: PlaceImpl ℂ v)
    (π: L) (hπ: primrecSucc (v π) = 1): π ≠ 0 ∧ v π = w166408 1 := by
  have h0: π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  exact ⟨h0, by rw [w275369 v w573381 π h0, hπ]⟩
theorem w760915 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: PlaceImpl ℂ v)
    (π: L) (hπ: primrecSucc (v π) = 1) (x: L) (hx: v x < 1): v x ≤ v π := by
  by_cases h0: x = 0
  · simp [h0]
  obtain ⟨n, hn⟩ : ∃ n, v x = w166408 n := ⟨_, w275369 v w573381 x h0⟩
  rw [(w322248 v w573381 π hπ).2, hn, w531353]
  rw [hn, ← w206935] at hx
  have: ¬ n ≤ 0 := fun h => (not_le.mpr hx) ((w531353 _ _).mpr h)
  omega
theorem w193173 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: PlaceImpl ℂ v)
    (π: L) (hπ: primrecSucc (v π) = 1) (x: L) (hx: x ≠ 0): ∃ c: ℕ, v π^c ≤ v x := by
  obtain ⟨n, hn⟩ : ∃ n, v x = w166408 n := ⟨_, w275369 v w573381 x hx⟩
  refine ⟨n.toNat, ?_⟩
  rw [(w322248 v w573381 π hπ).2, w982687, hn, w531353]
  omega
theorem w500429 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ)
    (w573381: PlaceImpl ℂ v) (π: L) (hπ: primrecSucc (v π) = 1) (a b: ℕ) (hab: a ≤ b) :
    v π^b ≤ v π^a := by
  rw [(w322248 v w573381 π hπ).2, w982687, w982687, w531353]
  exact_mod_cast hab
theorem w187679 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ)
    (w573381: PlaceImpl ℂ v) (π: L) (hπ: primrecSucc (v π) = 1): v π < 1 := by
  rw [(w322248 v w573381 π hπ).2, ← w206935]
  refine lt_of_le_of_ne ((w531353 _ _).mpr (by norm_num)) (fun e => ?_)
  have := (w531353 0 1).mp e.ge
  omega
def w564806 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: PlaceImpl ℂ v) :
    Subalgebra ℂ L :=
  { carrier := {x | v x ≤ 1}
    mul_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq, map_mul] at *
      exact mul_le_one' ha hb
    one_mem' := by simp
  , add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
    zero_mem' := by simp
    algebraMap_mem' c := w391294 v w573381 c }
theorem w923398 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ)
    (w573381: PlaceImpl ℂ v) (x: L) (hx: v x ≤ 1) (g: Polynomial ℂ) :
    v (Polynomial.aeval x g) ≤ 1 := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : w564806 v w573381) g).2
  have e: ((Polynomial.aeval (⟨x, hx⟩ : w564806 v w573381) g: w564806 v w573381): L) =
      Polynomial.aeval x g :=
    (Polynomial.aeval_algHom_apply (w564806 v w573381).val _ g).symm
  rw [← e]
  exact h
def w519316 {A: Type} [CommRing A] [Algebra ℂ A] (p0 y: A) :
    Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.aeval p0).toRingHom y
theorem w497474 {A: Type} [CommRing A] [Algebra ℂ A] (p0 y: A) (g: Polynomial ℂ) :
    w519316 p0 y (Polynomial.C g) = Polynomial.aeval p0 g := by
  simp [w519316]
theorem w399265 {A B: Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ: A →ₐ[ℂ] B) (p0 y: A) (P: Polynomial (Polynomial ℂ)) :
    φ (w519316 p0 y P) = w519316 (φ p0) (φ y) P := by
  show φ.toRingHom (Polynomial.eval₂ (Polynomial.aeval p0).toRingHom y P) =
    Polynomial.eval₂ (Polynomial.aeval (φ p0)).toRingHom (φ y) P
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp
theorem w103815 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ)
    (w573381: PlaceImpl ℂ v) (x y: L) (hx: v x ≤ 1) (hy: v y ≤ 1) (P: Polynomial (Polynomial ℂ)) :
    v (w519316 x y P) ≤ 1 := by
  have h := (w519316 (⟨x, hx⟩ : w564806 v w573381) ⟨y, hy⟩ P).2
  have e := w399265 (w564806 v w573381).val ⟨x, hx⟩ ⟨y, hy⟩ P
  have e2: w519316 x y P =
      ((w519316 (⟨x, hx⟩ : w564806 v w573381) ⟨y, hy⟩ P: w564806 v w573381): L) :=
    e.symm
  rw [e2]
  exact h
theorem w456989 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ)
    (w573381: PlaceImpl ℂ v) (p0 x y: L) (hp: v p0 ≤ 1) (hx: v x ≤ 1) (hy: v y ≤ 1)
    (P: Polynomial (Polynomial ℂ)) :
    v (w519316 p0 x P - w519316 p0 y P) ≤ v (x - y) := by
  set O := w564806 v w573381
  let f: Polynomial ℂ →+* O := (Polynomial.aeval (⟨p0, hp⟩ : O)).toRingHom
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : O) ⟨y, hy⟩ (P.map f)
  have e: ∀ z: O, w519316 p0 (z: L) P = (((P.map f).eval z: O): L) := by
    intro z
    have := w399265 O.val ⟨p0, hp⟩ z P
    rw [← Polynomial.eval₂_eq_eval_map]
    exact this.symm
  have e1 := e ⟨x, hx⟩
  have e2 := e ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, ← Subalgebra.coe_sub, hk, Subalgebra.coe_mul, map_mul]
  exact mul_le_of_le_one_right' k.2
theorem w776914 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ)
    (w573381: PlaceImpl ℂ v) (π: L) (hπ: primrecSucc (v π) = 1)
    (hres: ∀ w, v w ≤ 1 → ∃ c: ℂ, v (w - algebraMap ℂ L c) < 1) (N: ℕ) :
    ∀ w, v w ≤ 1 → ∃ U: Polynomial ℂ, v (w - Polynomial.aeval π U) ≤ v π^N := by
  obtain ⟨hL9, -⟩ := w322248 v w573381 π hπ
  have hpos: 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hL9)
  induction N with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw⟩
  | succ N ih =>
    intro w hw
    obtain ⟨g, hg⟩ := hres w hw
    have hle := w760915 v w573381 π hπ _ hg
    have hL153: π*((w - algebraMap ℂ L g) / π) = w - algebraMap ℂ L g := by
      field_simp
    have hw' : v ((w - algebraMap ℂ L g) / π) ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, hL153, mul_one]
      exact hle
    obtain ⟨U, hU⟩ := ih _ hw'
    refine ⟨Polynomial.C g+Polynomial.X*U, ?_⟩
    have e: w - Polynomial.aeval π (Polynomial.C g+Polynomial.X*U) =
        π*((w - algebraMap ℂ L g) / π - Polynomial.aeval π U) := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, hL153]
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl hU
theorem w850297 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ)
    (w573381: PlaceImpl ℂ v) (π: L) (hπ: primrecSucc (v π) = 1) :
    ∀ N: ℕ, ∀ G: Polynomial ℂ, v (Polynomial.aeval π G) ≤ v π^(N+1) →
      v (Polynomial.aeval π (Polynomial.derivative G)) ≤ v π^N := by
  obtain ⟨hL9, -⟩ := w322248 v w573381 π hπ
  have hpos: 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hL9)
  have hϖ := w187679 v w573381 π hπ
  have hint: ∀ G: Polynomial ℂ, v (Polynomial.aeval π G) ≤ 1 :=
    fun G => w923398 v w573381 π (le_of_lt hϖ) G
  intro N
  induction N with
  | zero =>
    intro G _
    simpa using hint _
  | succ n ih =>
    intro G hG
    have hL132 := Polynomial.X_mul_divX_add G
    have hL40: Polynomial.aeval π G =
        π*Polynomial.aeval π G.divX+algebraMap ℂ L (G.coeff 0) := by
      conv_lhs => rw [← hL132]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have hL177: Polynomial.derivative G =
        G.divX+Polynomial.X*Polynomial.derivative G.divX := by
      conv_lhs => rw [← hL132]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, one_mul, add_zero]
    have hL198: v π^(n+1+1) ≤ v π := by
      simpa using w500429 v w573381 π hπ 1 (n+1+1) (by omega)
    have h0: G.coeff 0 = 0 := by
      by_contra hc
      have e: algebraMap ℂ L (G.coeff 0) =
          Polynomial.aeval π G - π*Polynomial.aeval π G.divX := by
        rw [hL40]
        ring
      have h1: v (algebraMap ℂ L (G.coeff 0)) < 1 := by
        rw [e]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (hG.trans hL198) hϖ) ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hϖ
      rw [w562960 v w573381 _ hc] at h1
      exact lt_irrefl _ h1
    have h1: v (Polynomial.aeval π G.divX) ≤ v π^(n+1) := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, ← pow_succ']
      have e: π*Polynomial.aeval π G.divX = Polynomial.aeval π G := by
        rw [hL40, h0, map_zero, add_zero]
      rw [e]
      exact hG
    have h2 := ih G.divX h1
    rw [hL177, map_add, map_mul, Polynomial.aeval_X]
    refine (v.map_add _ _).trans (max_le h1 ?_)
    rw [map_mul, pow_succ']
    exact mul_le_mul' le_rfl h2
theorem w716709 (P: Polynomial (Polynomial ℂ)) :
    ∃ P' : Polynomial (Polynomial ℂ), ∀ (A: Type) [CommRing A] [Algebra ℂ A]
      (δ: Derivation ℂ A A) (p0 y: A),
      δ (w519316 p0 y P) = w519316 p0 y P' * δ p0 +
        w519316 p0 y (Polynomial.derivative P)*δ y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    intro A _ _ δ p0 y
    rw [map_add, map_add, Polynomial.derivative_add, map_add, map_add, hp' A δ p0 y,
      hq' A δ p0 y]
    ring
  | monomial n a =>
    refine ⟨Polynomial.monomial n (Polynomial.derivative a), ?_⟩
    intro A _ _ δ p0 y
    simp only [w519316, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring
theorem w410516 {L: Type} [Field L] [Algebra ℂ L] (π: L)
    (p: Polynomial ℂ⟮π⟯): ∃ (P: Polynomial (Polynomial ℂ)) (s: Polynomial ℂ),
      Polynomial.aeval π s ≠ 0 ∧ P.map (Polynomial.aeval π).toRingHom =
        Polynomial.C (Polynomial.aeval π s)*p.map (algebraMap ℂ⟮π⟯ L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨colIdentityMemValuationSubring, s1, hs1, e1⟩ := hp
    obtain ⟨BinaryPolynomialImpl, s2, w344415, e2⟩ := hq
    refine ⟨Polynomial.C s2*colIdentityMemValuationSubring+Polynomial.C s1*BinaryPolynomialImpl, s1*s2, by simp [hs1, w344415], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial n c =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (c: L)).mp c.2
    by_cases hs: Polynomial.aeval π s = 0
    · have hc: c = 0 := by
        apply Subtype.ext
        simp [hrs, hs]
      refine ⟨0, 1, by simp, ?_⟩
      simp [hc]
    · refine ⟨Polynomial.monomial n r, s, hs, ?_⟩
      simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.algebraMap_apply, hrs]
      field_simp
theorem w280564 {L: Type} [Field L] [Algebra ℂ L] (π: L) (hπ: Transcendental ℂ π)
    (hfin: FiniteDimensional ℂ⟮π⟯ L) (u: L) :
    ∃ P: Polynomial (Polynomial ℂ), w519316 π u P = 0 ∧
      w519316 π u (Polynomial.derivative P) ≠ 0 := by
  have hex: ∃ n, ∃ P: Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ w519316 π u P = 0 ∧ P.natDegree = n := by
    obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℂ⟮π⟯) u
    obtain ⟨P, s, hs, hP⟩ := w410516 π p
    refine ⟨P.natDegree, P, ?_, ?_, rfl⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hP
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact hs (Polynomial.C_eq_zero.mp h)
      · exact hp0 (Polynomial.map_injective _ (algebraMap ℂ⟮π⟯ L).injective (by simpa using h))
    · have e: w519316 π u P = (P.map (Polynomial.aeval π).toRingHom).eval u := by
        simp only [w519316, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
      rw [e, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpu,
        mul_zero]
  classical
  obtain ⟨P, hP0, w577635, w773064⟩ := Nat.find_spec hex
  refine ⟨P, w577635, fun hd => ?_⟩
  have hL113: P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, w497474] at w577635
    apply hπ
    refine ⟨P.coeff 0, ?_, w577635⟩
    intro hc
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hL212: Polynomial.derivative P ≠ 0 :=
    fun h => hL113 (Polynomial.derivative_eq_zero.mp h)
  have hlt: (Polynomial.derivative P).natDegree < Nat.find hex := by
    rw [← w773064]
    exact Polynomial.natDegree_derivative_lt hL113
  exact Nat.find_min hex hlt ⟨_, hL212, hd, rfl⟩
theorem w881530 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) (v: Valuation L Γ)
    (w573381: w222568 v) (π: L) (hπ: primrecSucc (v π) = 1) (D: Derivation ℂ L L) (u: L) (hu: v u ≤ 1) :
    v (D u) ≤ v (D π) := by
  have hL12: PlaceImpl ℂ v := w573381.1
  have hϖ := w187679 v hL12 π hπ
  have hL19: v π ≤ 1 := le_of_lt hϖ
  have hL54: Transcendental ℂ π := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 π halg
    have := hL12.2 c
    rw [hc, hπ] at this
    exact one_ne_zero this
  have hfin: FiniteDimensional ℂ⟮π⟯ L := (w584860 hL π hL54 0).1
  have hres: ∀ w, v w ≤ 1 → ∃ c: ℂ, v (w - algebraMap ℂ L c) < 1 := fun w hw =>
    algebraMapLtOne_2 v (fun c hc => w562960 v hL12 c hc) hL54 hϖ hw
  obtain ⟨P, hP0, w513159⟩ := w280564 π hL54 hfin u
  obtain ⟨c, hc⟩ := w193173 v hL12 π hπ _ w513159
  obtain ⟨U, hU⟩ := w776914 v hL12 π hπ hres (c+1) u hu
  obtain ⟨P', hP'⟩ := w716709 P
  have hLc := hP' L D π u
  rw [hP0, map_zero] at hLc
  have hBc := hP' (Polynomial ℂ) Polynomial.derivative' Polynomial.X U
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hBc
  have hL98: v (Polynomial.aeval π U) ≤ 1 := w923398 v hL12 π hL19 U
  have hL99: ∀ R, Polynomial.aeval π (w519316 Polynomial.X U R) =
      w519316 π (Polynomial.aeval π U) R := by
    intro R
    have := w399265 (Polynomial.aeval π: Polynomial ℂ →ₐ[ℂ] L) Polynomial.X U R
    rwa [Polynomial.aeval_X] at this
  have hQ: v (Polynomial.aeval π (w519316 Polynomial.X U P)) ≤ v π^(c+1) := by
    rw [hL99, ← sub_zero (w519316 π (Polynomial.aeval π U) P), ← hP0]
    refine (w456989 v hL12 π _ u hL19 hL98 hu P).trans ?_
    rw [Valuation.map_sub_swap]
    exact hU
  have hL109 := w850297 v hL12 π hπ c _ hQ
  rw [hBc, map_add, map_mul, hL99, hL99] at hL109
  have hs: v (Polynomial.aeval π (Polynomial.derivative U)) ≤ 1 :=
    w923398 v hL12 π hL19 _
  have ha := w456989 v hL12 π u _ hL19 hu hL98 P'
  have hb := w456989 v hL12 π u _ hL19 hu hL98 (Polynomial.derivative P)
  have hL16: v π^(c+1) ≤ v π^c := w500429 v hL12 π hπ _ _ (by omega)
  set s := Polynomial.aeval π (Polynomial.derivative U)
  set a := w519316 π u P'
  set b := w519316 π u (Polynomial.derivative P)
  set a' := w519316 π (Polynomial.aeval π U) P'
  set b' := w519316 π (Polynomial.aeval π U) (Polynomial.derivative P)
  have hr: v (a+b*s) ≤ v π^c := by
    have e: a+b*s = (a - a')+(b - b')*s+(a' + b' * s) := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) hL109)
    · exact (ha.trans hU).trans hL16
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hs).trans ((hb.trans hU).trans hL16)
  have hL13: b ≠ 0 := w513159
  have e1: b*((a+b*s) / b) = a+b*s := by field_simp
  have hL167: D u = (s - (a+b*s) / b)*D π := by
    apply mul_left_cancel₀ hL13
    linear_combination (-1: L)*hLc+D π*e1
  rw [hL167, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine (v.map_sub _ _).trans (max_le hs ?_)
  have hvb: 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hL13)
  rw [← mul_le_mul_iff_right₀ hvb, ← map_mul, e1, mul_one]
  exact hr.trans hc
theorem w870651 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) (ho: primrecSucc γ = 0): γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl' : (ofLex (Multiplicative.toAdd g)).1 = 0 := by simpa [logLeNatAbs] using hl
  have ho' : (ofLex (Multiplicative.toAdd g)).2 = 0 := by simpa [primrecSucc] using ho
  have hg: g = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl'
    · simpa using ho'
  rw [hg]
  rfl
theorem w501523 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: w222568 v)
    (c: ℂ): v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc: c = 0
  · simp [hc]
  · have h0: v (algebraMap ℂ L c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).mpr hc
    rw [w870651 _ h0 (w573381.1.1 _) (w573381.1.2 c)]
theorem w193476 (K: Type) [Field K] :
    ∃ d: Derivation K (RatFunc K) (RatFunc K), d RatFunc.X = 1 := by
  have: Algebra.FormallyEtale (Polynomial K) (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (Polynomial K) (RatFunc K)
  let g: Ω[Polynomial K⁄K] →ₗ[Polynomial K] RatFunc K :=
    (Algebra.linearMap (Polynomial K) (RatFunc K)).comp
      (KaehlerDifferential.polynomialEquiv K).toLinearMap
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D K (RatFunc K)), ?_⟩
  change hb.lift g (KaehlerDifferential.D K (RatFunc K) RatFunc.X) = 1
  rw [← RatFunc.algebraMap_X,
    ← KaehlerDifferential.map_D K K (Polynomial K) (RatFunc K), hb.lift_eq]
  simp [g, KaehlerDifferential.polynomialEquiv_D]
theorem w573865 {L: Type} [Field L] [Algebra ℂ L] (x: L) (hx: Transcendental ℂ x)
    [FiniteDimensional ℂ⟮x⟯ L]: ∃ E: Derivation ℂ L L, E x = 1 := by
  obtain ⟨d, hd⟩ := w193476 ℂ
  let e := RatFunc.algEquivOfTranscendental x hx
  let d' : Derivation ℂ ℂ⟮x⟯ ℂ⟮x⟯ := Derivation.mk'
    ((e.toLinearEquiv.toLinearMap.comp d.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap)
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  have hL186: ∀ c: ℂ, d' (algebraMap ℂ ℂ⟮x⟯ c) = 0 := fun c => d'.map_algebraMap c
  have hL171: d' (IntermediateField.AdjoinSimple.gen ℂ x) = 1 := by
    change e (d (e.symm _)) = 1
    rw [RatFunc.algEquivOfTranscendental_symm_gen, hd, map_one]
  let: Differential ℂ⟮x⟯ :=
    ⟨Derivation.mk' d'.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => d'.leibniz a b)⟩
  let := Differential.differentialFiniteDimensional ℂ⟮x⟯ L
  have := Differential.differentialAlgebraFiniteDimensional (F := ℂ⟮x⟯) (K := L)
  have hE: ∀ u: ℂ⟮x⟯, (Differential.deriv: Derivation ℤ L L) (algebraMap ℂ⟮x⟯ L u) =
      algebraMap ℂ⟮x⟯ L (d' u) := fun u => by
    rw [DifferentialAlgebra.deriv_algebraMap]
    rfl
  have hc: ∀ c: ℂ, (Differential.deriv: Derivation ℤ L L) (algebraMap ℂ L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hE, hL186, map_zero]
  refine ⟨Derivation.mk'
    { toFun := (Differential.deriv: Derivation ℤ L L)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c u => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => Derivation.leibniz _ a b), ?_⟩
  change (Differential.deriv: Derivation ℤ L L) x = 1
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℂ x, hE, hL171, map_one]
theorem w908026 {L: Type} [Field L] [Algebra ℂ L] (x: L) (F: Derivation ℂ L L)
    (hF: F x = 0): ∀ c ∈ ℂ⟮x⟯, F c = 0 := by
  let K0: IntermediateField ℂ L :=
    { carrier := {u | F u = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by simp
    , add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.map_add, ha, hb, add_zero]
      zero_mem' := by simp
      algebraMap_mem' := fun c => F.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [F.leibniz_inv, ha, smul_zero] }
  have hle: ℂ⟮x⟯ ≤ K0 := IntermediateField.adjoin_simple_le_iff.mpr hF
  exact fun c hc => hle hc
theorem w165151 {L: Type} [Field L] [Algebra ℂ L] (x: L) [FiniteDimensional ℂ⟮x⟯ L]
    (F: Derivation ℂ L L) (hF: F x = 0) (u: L): F u = 0 := by
  have hk := w908026 x F hF
  let F' : Derivation ℂ⟮x⟯ L L := Derivation.mk'
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun c u => by
        rw [Algebra.smul_def, F.leibniz, show F (algebraMap ℂ⟮x⟯ L c) = 0 from hk _ c.2]
        simp [Algebra.smul_def] }
    (fun a b => F.leibniz a b)
  have hu: IsIntegral ℂ⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hsep: (minpoly ℂ⟮x⟯ u).Separable := (minpoly.irreducible hu).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval ℂ⟮x⟯ u)
  have h := F'.map_aeval (minpoly ℂ⟮x⟯ u) u
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  have h2: F' u = F u := rfl
  rw [h2] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd
theorem w168510 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) (x: L)
    (hx: Transcendental ℂ x) :
    (∃ E: Derivation ℂ L L, E x = 1) ∧ ∀ E: Derivation ℂ L L, E x = 1 →
      (∀ ω: Ω[L⁄ℂ], ω = E.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ L x) ∧
      ∀ ω ∈ regularDifferentials ℂ L, ∀ v: Valuation L Γ, w222568 v → ∀ π: L, primrecSucc (v π) = 1 →
        v (E.liftKaehlerDifferential ω) ≤ v (E π) := by
  have hfin: FiniteDimensional ℂ⟮x⟯ L := (w584860 hL x hx 0).1
  refine ⟨w573865 x hx, fun E hE => ?_⟩
  have hL211: ∀ u: L, KaehlerDifferential.D ℂ L u = E u • KaehlerDifferential.D ℂ L x := by
    intro u
    let G: Derivation ℂ L Ω[L⁄ℂ] := KaehlerDifferential.D ℂ L -
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)).compDer E
    have hG: ∀ φ: Module.Dual L Ω[L⁄ℂ], φ (G u) = 0 := by
      intro φ
      have := w165151 x (φ.compDer G) (by simp [G, hE]) u
      simpa using this
    have := (Module.forall_dual_apply_eq_zero_iff L (G u)).mp hG
    simpa [G, sub_eq_zero] using this
  have w759487: (LinearMap.id: Ω[L⁄ℂ] →ₗ[L] Ω[L⁄ℂ]) =
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)) ∘ₗ
        E.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext u
    simp [hL211 u, hE]
  refine ⟨fun ω => ?_, ?_⟩
  · have := congrArg (fun f => f ω) w759487
    simpa using this
  intro ω hω v w573381 π hπ
  have hO: ∀ c: ℂ, algebraMap ℂ L c ∈ v.valuationSubring := fun c =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (w501523 v w573381 c)
  have h1 := (Submodule.mem_iInf _).mp hω v.valuationSubring
  have h2 := (Submodule.mem_iInf _).mp h1 hO
  clear h1 hω
  induction h2 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
    have hc' : v c ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hc
    have hu' : v u ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hu
    exact (mul_le_of_le_one_left' hc').trans (w881530 hL v w573381 π hπ E u hu')
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  | smul a b _ hb =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (w501523 v w573381 a)).trans hb
theorem w680952 {γ: Γ} (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) (ho: primrecSucc γ = 0): γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  have h1: ofLex (Multiplicative.toAdd a) = ((0: ℝ), (0: ℤ)) := Prod.ext hl (by omega)
  have h3: a = 1 := by
    change Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd a))) = 1
    rw [h1]
    rfl
  rw [h3]
  rfl
theorem w469435 {γ: Γ} (hl: logLeNatAbs γ = 0) (ho: primrecSucc γ = 1): γ < 1 := by
  by_cases h0: γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change toLex (ofLex (Multiplicative.toAdd a)) < toLex ((0: ℝ), (0: ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩
theorem w087959 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: w222568 v)
    (c: ℂ) (hc: c ≠ 0): v (algebraMap ℂ L c) = 1 := by
  refine w680952 ?_ (w573381.1.1 _) (w573381.1.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap ℂ L).injective]
  exact hc
theorem w760344 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: w222568 v) (c: ℂ): v (algebraMap ℂ L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (w087959 w573381 c hc).le
theorem w963796 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L)
    {v: Valuation L Γ} (w573381: w222568 v) (z: L) (hz: v z ≤ 1) :
    ∃ c: ℂ, v (z - algebraMap ℂ L c) < 1 := by
  obtain ⟨π, hπ⟩ := w573381.2
  have hL19: v π < 1 := w469435 (w573381.1.1 π) hπ
  have hL1: Transcendental ℂ π := by
    intro ha
    obtain ⟨c, hc⟩ := hL.2 π ha
    have h0 := w573381.1.2 c
    rw [hc, hπ] at h0
    exact one_ne_zero h0
  have := (w584860 hL π hL1 0).1
  exact algebraMapLtOne_2 v (fun c hc => w087959 w573381 c hc) hL1 hL19 hz
theorem w658548 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) (v: Valuation L Γ)
    (w573381: w222568 v) (x y: L) (hx: v x ≤ 1) (hy: v y ≤ 1) :
    ∃ x0 hL2: ℂ, ∀ P: MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P) < 1 ↔ MvPolynomial.eval ![x0, hL2] P = 0 := by
  obtain ⟨x0, hx0⟩ := w963796 hL w573381 x hx
  obtain ⟨hL2, hy0⟩ := w963796 hL w573381 y hy
  have hz: ∀ i: Fin 2, v (![x, y] i) ≤ 1 := fun i => by
    fin_cases i
    · simpa using hx
    · simpa using hy
  have hL236: ∀ i: Fin 2, v (![x, y] i - algebraMap ℂ L (![x0, hL2] i)) < 1 := fun i => by
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have key: ∀ P: MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] P)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have e: MvPolynomial.aeval ![x, y] (p+q) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] (p+q))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] p)) +
            (MvPolynomial.aeval ![x, y] q - algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] q)) := by
        simp only [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hp hq)
    | mul_X p i hp =>
      have e: MvPolynomial.aeval ![x, y] (p*MvPolynomial.X i) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] (p*MvPolynomial.X i))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] p)) *
              ![x, y] i +
            algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] p) *
              (![x, y] i - algebraMap ℂ L (![x0, hL2] i)) := by
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
      rw [e]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ v (MvPolynomial.aeval ![x, y] p -
              algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] p))*1 :=
              mul_le_mul' le_rfl (hz i)
          _ < 1 := by rwa [mul_one]
      · rw [map_mul]
        calc _ ≤ 1*v (![x, y] i - algebraMap ℂ L (![x0, hL2] i)) :=
              mul_le_mul' (w760344 w573381 _) le_rfl
          _ < 1 := by rw [one_mul]; exact hL236 i
  refine ⟨x0, hL2, fun P => ?_⟩
  have hk := key P
  constructor
  · intro h
    by_contra hL0
    have e1 := w087959 w573381 _ hL0
    have e2: algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] P) = MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, hL2] P)) := by ring
    have := lt_of_le_of_lt (v.map_sub _ _) (max_lt h hk)
    rw [← e2, e1] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, map_zero, sub_zero] at hk
    exact hk
def w565265 (k: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), -k)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w533952 (k: ℤ): primrecSucc (w565265 k) = k := by
  unfold primrecSucc w565265
  simp
theorem w640247 (k l: ℤ): w565265 k < w565265 l ↔ l < k := by
  unfold w565265
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp
theorem w892906 (k l: ℤ) :
    w565265 (k+l) = w565265 k*w565265 l := by
  unfold w565265
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rw [← toLex_add, Prod.mk_add_mk, add_zero]
theorem w335029 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a: L} (ha: a ≠ 0): v a = w565265 (primrecSucc (v a)) := by
  have h0: v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hlg := w573381.1 a
  rw [← hz] at hlg ⊢
  unfold logLeNatAbs at hlg
  unfold primrecSucc w565265
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg ⊢
  rw [neg_neg, ← hlg]
  rfl
theorem w197831 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a b: L} (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (v (a*b)) = primrecSucc (v a)+primrecSucc (v b) := by
  rw [map_mul, w335029 w573381 ha, w335029 w573381 hb, ← w892906]
  simp only [w533952]
theorem w168997 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a b: L} (ha: a ≠ 0) (hb: b ≠ 0): v a < v b ↔ primrecSucc (v b) < primrecSucc (v a) := by
  rw [w335029 w573381 ha, w335029 w573381 hb, w640247, w533952,
    w533952]
theorem w390963 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a b: L} (ha: a ≠ 0) (hb: b ≠ 0): v a ≤ v b ↔ primrecSucc (v b) ≤ primrecSucc (v a) := by
  rw [← not_lt, ← not_lt, w168997 w573381 hb ha]
theorem w925696 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a b: L} (ha: a ≠ 0) (hb: b ≠ 0): v a = v b ↔ primrecSucc (v a) = primrecSucc (v b) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [w335029 w573381 ha, w335029 w573381 hb, h]
theorem w445004: primrecSucc (1: Γ) = 0 := by
  have: (1: Γ) = w565265 0 := by
    unfold w565265
    simp
    rfl
  rw [this, w533952]
theorem w007907 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a: L} (ha: a ≠ 0): v a < 1 ↔ 0 < primrecSucc (v a) := by
  have h := w168997 w573381 ha one_ne_zero
  rwa [map_one, w445004] at h
theorem w611841 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a: L} (ha: a ≠ 0): v a ≤ 1 ↔ 0 ≤ primrecSucc (v a) := by
  have h := w390963 w573381 ha one_ne_zero
  rwa [map_one, w445004] at h
theorem w221825 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a: L} (ha: a ≠ 0): v a = 1 ↔ primrecSucc (v a) = 0 := by
  have h := w925696 w573381 ha one_ne_zero
  rwa [map_one, w445004] at h
theorem w510010 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a: L} (ha: a ≠ 0) (n: ℕ): primrecSucc (v (a^n)) = n*primrecSucc (v a) := by
  induction n with
  | zero => simp [w445004]
  | succ n ih =>
    rw [pow_succ, w197831 w573381 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring
theorem w855627 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a: L} (ha: a ≠ 0): primrecSucc (v a⁻¹) = - primrecSucc (v a) := by
  have h := w197831 w573381 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, w445004] at h
  omega
theorem w846226 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {c: ℂ} (hc: c ≠ 0): v (algebraMap ℂ L c) = 1 := by
  rw [w221825 w573381 ((map_ne_zero _).mpr hc)]
  exact w573381.2 c
theorem w537282 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) (c: ℂ): v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc: c = 0
  · simp [hc]
  · exact (w846226 w573381 hc).le
theorem w031458 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L)
    {v: Valuation L Γ} (w573381: w222568 v) {π: L} (hπ: primrecSucc (v π) = 1) (D: Derivation ℂ L L)
    {g: L} (hg: g ≠ 0) (hm: 1 ≤ primrecSucc (v g)) :
    (D π = 0 → D g = 0) ∧
      (D π ≠ 0 → D g ≠ 0 ∧ primrecSucc (v (D g)) = primrecSucc (v g) - 1+primrecSucc (v (D π))) := by
  have hp := w573381.1
  have hL9: π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  obtain ⟨m, hm'⟩ : ∃ m: ℕ, primrecSucc (v g) = (m: ℤ)+1 := ⟨(primrecSucc (v g) - 1).toNat, by omega⟩
  have hL67: π^m ≠ 0 := pow_ne_zero _ hL9
  have hL68: π^(m+1) ≠ 0 := pow_ne_zero _ hL9
  set w := g / π^(m+1) with hw
  have hw0: w ≠ 0 := div_ne_zero hg hL68
  have hL147: g = π^(m+1)*w := by rw [hw]; field_simp
  have hL116: primrecSucc (v w) = 0 := by
    have := w197831 hp hL68 hw0
    rw [← hL147, w510010 hp hL9, hπ] at this
    push_cast at this
    omega
  have hL37: v w ≤ 1 := (w611841 hp hw0).mpr hL116.ge
  have hC := w881530 hL v w573381 π hπ D w hL37
  have hL110: D g = ((m+1: ℕ): L)*π^m*w*D π+π^(m+1)*D w := by
    rw [hL147, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  constructor
  · intro h0
    rw [h0, map_zero] at hC
    have: D w = 0 := (Valuation.zero_iff v).mp (le_antisymm hC zero_le')
    rw [hL110, h0, this]
    ring
  · intro h0
    have hn1: ((m+1: ℕ): L) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℂ L)).mpr
        (show ((m+1: ℕ): ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
      rwa [map_natCast] at this
    have hL73: ((m+1: ℕ): L)*π^m*w*D π ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 hL67) hw0) h0
    have hL176: primrecSucc (v (((m+1: ℕ): L))) = 0 := by
      have h1 := w846226 hp (c := ((m+1: ℕ): ℂ)) (by exact_mod_cast Nat.succ_ne_zero m)
      rw [map_natCast] at h1
      rw [h1, w445004]
    have hL137: primrecSucc (v (((m+1: ℕ): L)*π^m*w*D π)) = m+primrecSucc (v (D π)) := by
      rw [w197831 hp (mul_ne_zero (mul_ne_zero hn1 hL67) hw0) h0,
        w197831 hp (mul_ne_zero hn1 hL67) hw0, w197831 hp hn1 hL67,
        w510010 hp hL9, hπ, hL116, hL176]
      ring
    have hlt: v (π^(m+1)*D w) < v (((m+1: ℕ): L)*π^m*w*D π) := by
      by_cases hL60: D w = 0
      · rw [hL60, mul_zero, map_zero]
        exact (Valuation.pos_iff v).mpr hL73
      · rw [w168997 hp (mul_ne_zero hL68 hL60) hL73, hL137,
          w197831 hp hL68 hL60, w510010 hp hL9, hπ]
        have := (w390963 hp hL60 h0).mp hC
        push_cast
        linarith
    have hL41: v (D g) = v (((m+1: ℕ): L)*π^m*w*D π) := by
      rw [hL110]
      exact Valuation.map_add_eq_of_lt_left v hlt
    have hL130: D g ≠ 0 := by
      intro h
      rw [h, map_zero] at hL41
      exact hL73 ((Valuation.zero_iff v).mp hL41.symm)
    refine ⟨hL130, ?_⟩
    rw [(w925696 hp hL130 hL73).mp hL41, hL137, hm']
    ring
def w442090 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v) :
    Subalgebra ℂ L :=
  { carrier := {a | v a ≤ 1}
    mul_mem' {a b} ha hb := by
      simp only [Set.mem_setOf_eq, map_mul] at *
      exact mul_le_one' ha hb
  , add_mem' {a b} ha hb := (Valuation.map_add v a b).trans (max_le ha hb)
    algebraMap_mem' c := w537282 w573381 c }
theorem w926392 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) (p: Polynomial ℂ) {t: L} (ht: v t ≤ 1) :
    v (Polynomial.aeval t p) ≤ 1 := by
  have h: Polynomial.aeval t p ∈ w442090 w573381 :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
      (Polynomial.aeval_mem_adjoin_singleton ℂ t)
  exact h
theorem w397768 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {p: Polynomial ℂ} (hp: p.Separable) {t: L} (ht: v t ≤ 1)
    (hL175: v (Polynomial.aeval t p) < 1) :
    v (Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
  obtain ⟨a, b, hab⟩ := hp
  have h := congrArg (Polynomial.aeval t) hab
  simp only [map_add, map_mul, map_one] at h
  have h1: v (Polynomial.aeval t a*Polynomial.aeval t p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w926392 w573381 a ht)) hL175
  have hb := w926392 w573381 b ht
  have hd := w926392 w573381 (Polynomial.derivative p) ht
  have h2: v (Polynomial.aeval t b*Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
    by_contra hL0
    have hlt := lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hb hd) hL0
    have := Valuation.map_add_lt v h1 hlt
    rw [h, map_one] at this
    exact lt_irrefl _ this
  rw [map_mul] at h2
  apply le_antisymm hd
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have := lt_of_le_of_lt (mul_le_of_le_one_left' hb) hlt
  rw [h2] at this
  exact lt_irrefl _ this
theorem w558187 {L: Type} [Field L] [Algebra ℂ L] (D: Derivation ℂ L L) (a b: L)
    (P: MvPolynomial (Fin 2) ℂ) :
    D (aeval ![a, b] P) = aeval ![a, b] (pderiv 0 P)*D a+aeval ![a, b] (pderiv 1 P)*D b := by
  induction P using MvPolynomial.induction_on
  next c =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    simp
  next p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  next p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring
theorem w628633 {L: Type} [Field L] [Algebra ℂ L] (a b: L)
    (P: MvPolynomial (Fin 2) ℂ): aeval ![a, b] P ∈ Algebra.adjoin ℂ ({a, b}: Set L) := by
  induction P using MvPolynomial.induction_on
  next c =>
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℂ ({a, b}: Set L)) c
  next p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  next p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert a {b})
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert_of_mem a (Set.mem_singleton b))
theorem w298659 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L)
    {v: Valuation L Γ} (w573381: w222568 v) {π: L} (hπ: primrecSucc (v π) = 1) {a b: L}
    (hab: ℂ⟮a, b⟯ = ⊤) (ha: v a ≤ 1) (hb: v b ≤ 1) (G: MvPolynomial (Fin 2) ℂ)
    (hG: aeval ![a, b] G = 0) (hL29: v (aeval ![a, b] (pderiv 1 G)) = 1)
    (hL17: Derivation ℂ L L) (hL28: hL17 a = 1) {q: Polynomial ℂ} (hq: q.Separable)
    (hL36: Polynomial.aeval a q ≠ 0) (hqa: v (Polynomial.aeval a q) < 1) :
    primrecSucc (v (Polynomial.aeval a q)) = 1 ∧ hL17 π ≠ 0 ∧ primrecSucc (v (hL17 π)) = 0 := by
  have hp := w573381.1
  have hL9: π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  set φ := aeval ![a, b] (pderiv 1 G) with hφ
  have hL106: φ ≠ 0 := by
    intro h
    rw [h, map_zero] at hL29
    exact zero_ne_one hL29
  set R := Algebra.adjoin ℂ ({a, b}: Set L) with hR
  have hL101: ∀ r ∈ R, v r ≤ 1 := by
    intro r hr
    have hle: R ≤ w442090 hp := Algebra.adjoin_le (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
    exact hle hr
  set D: Derivation ℂ L L := φ • hL17 with hD
  have hL53: ∀ g, D g = φ*hL17 g := fun g => rfl
  have hL174: φ*hL17 b = - aeval ![a, b] (pderiv 0 G) := by
    have h := w558187 hL17 a b G
    rw [hG, map_zero, hL28] at h
    linear_combination -h
  have hL169: ∀ r ∈ R, D r ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [hL53, hL28, mul_one]
        exact w628633 _ _ _
      · rw [hL53, hL174]
        exact neg_mem (w628633 _ _ _)
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  set t := Polynomial.aeval a q with ht
  have hL254: t ∈ R := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
    (Polynomial.aeval_mem_adjoin_singleton ℂ a)
  have hL66: D t = φ*Polynomial.aeval a (Polynomial.derivative q) := by
    rw [hL53, ht, Derivation.map_aeval, hL28, smul_eq_mul, mul_one]
  have hq' := w397768 hp hq ha hqa
  have hL80: v (D t) = 1 := by rw [hL66, map_mul, hL29, hq', one_mul]
  have hL120: D t ≠ 0 := by
    intro h
    rw [h, map_zero] at hL80
    exact zero_ne_one hL80
  have hL255: primrecSucc (v (D t)) = 0 := (w221825 hp hL120).mp hL80
  have he: 1 ≤ primrecSucc (v t) := (w007907 hp hL36).mp hqa
  obtain ⟨hz, hnz⟩ := w031458 hL w573381 hπ D hL36 he
  have hL90: D π ≠ 0 := fun h => hL120 (hz h)
  have hL97: primrecSucc (v (D π)) = 1 - primrecSucc (v t) := by
    have := (hnz hL90).2
    omega
  have hL58: ∀ n: ℕ, ∀ A ∈ R, A ≠ 0 → primrecSucc (v A) = n → primrecSucc (v t) ∣ (n: ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA hL45 hAn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨_, h2⟩ := w031458 hL w573381 hπ D hL45 (by omega)
        obtain ⟨hL126, w676547⟩ := h2 hL90
        have hL152 := hL169 A hA
        have hL173: 0 ≤ primrecSucc (v (D A)) := (w611841 hp hL126).mp (hL101 _ hL152)
        rw [w676547, hAn, hL97] at hL173
        obtain ⟨k, hL18, w053627⟩ : ∃ k: ℕ, (k: ℤ) = n - primrecSucc (v t) ∧ k < n :=
          ⟨(n - primrecSucc (v t)).toNat, by omega, by omega⟩
        have h3 := ih k w053627 (D A) hL152 hL126 (by rw [w676547, hAn, hL97, hL18]; ring)
        have h4 := dvd_add h3 (dvd_refl (primrecSucc (v t)))
        rwa [hL18, sub_add_cancel] at h4
  have hL82: π ∈ ℂ⟮a, b⟯ := by
    rw [hab]
    exact IntermediateField.mem_top
  obtain ⟨A, hA, B, hB, hAB⟩ := IntermediateField.mem_adjoin_iff_div.mp hL82
  have hB0: B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact hL9 hAB
  have hL45: A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact hL9 hAB
  have hL244: primrecSucc (v π) = primrecSucc (v A) - primrecSucc (v B) := by
    rw [hAB, div_eq_mul_inv, w197831 hp hL45 (inv_ne_zero hB0),
      w855627 hp hB0]
    ring
  have hA1 := (w611841 hp hL45).mp (hL101 A hA)
  have hB1 := (w611841 hp hB0).mp (hL101 B hB)
  have gam_3 := hL58 (primrecSucc (v A)).toNat A hA hL45 (Int.toNat_of_nonneg hA1).symm
  have hL118 := hL58 (primrecSucc (v B)).toNat B hB hB0 (Int.toNat_of_nonneg hB1).symm
  rw [Int.toNat_of_nonneg hA1] at gam_3
  rw [Int.toNat_of_nonneg hB1] at hL118
  have he1: primrecSucc (v t) ∣ 1 := by
    rw [← hπ, hL244]
    exact dvd_sub gam_3 hL118
  have hte: primrecSucc (v t) = 1 := Int.eq_one_of_dvd_one (by omega) he1
  have hL128: hL17 π ≠ 0 := by
    intro h
    apply hL90
    rw [hL53, h, mul_zero]
  refine ⟨hte, hL128, ?_⟩
  have h5 := w197831 hp hL106 hL128
  rw [← hL53, hL97, hte, (w221825 hp hL106).mp hL29] at h5
  omega
theorem w899585 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) (P: MvPolynomial (Fin 2) ℂ) {a b: L} (ha: v a ≤ 1) (hb: v b ≤ 1) :
    v (aeval ![a, b] P) ≤ 1 := by
  have hle: Algebra.adjoin ℂ ({a, b}: Set L) ≤ w442090 w573381 := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb)
  exact hle (w628633 a b P)
theorem w386216 {B: Type} [CommRing B] [Algebra ℂ B] (a b: B) (p: Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp
theorem w057303 {B: Type} [CommRing B] [Algebra ℂ B] (a b: B) (p: Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 1: MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp
theorem w316732 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {p: Polynomial ℂ} (hp: p ≠ 0) {t: L} (ht: 1 < v t) :
    1 ≤ v (Polynomial.aeval t p) := by
  have hL4: t ≠ 0 := by
    rintro rfl
    simp at ht
  have hY: primrecSucc (v t) < 0 := by
    have h3 := (w168997 w573381 one_ne_zero hL4).mp (by rwa [map_one])
    rwa [map_one, w445004] at h3
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hL218: p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hT: t^p.natDegree ≠ 0 := pow_ne_zero _ hL4
  have hlead: v (p.coeff p.natDegree • t^p.natDegree) = v (t^p.natDegree) := by
    rw [Algebra.smul_def, map_mul, w846226 w573381 hL218, one_mul]
  have hlt: v (∑ i ∈ Finset.range p.natDegree, p.coeff i • t^i) <
      v (p.coeff p.natDegree • t^p.natDegree) := by
    rw [hlead]
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT)
    intro i hi
    refine lt_of_le_of_lt (b := v (t^i)) ?_ ?_
    · rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (w537282 w573381 _)
    · rw [w168997 w573381 (pow_ne_zero _ hL4) hT, w510010 w573381 hL4,
        w510010 w573381 hL4]
      have hi' := Finset.mem_range.mp hi
      have h5: (0: ℤ) < (p.natDegree: ℤ) - (i: ℤ) := by omega
      nlinarith [mul_neg_of_pos_of_neg h5 hY]
  rw [Valuation.map_add_eq_of_lt_right v hlt, hlead, ← map_one v,
    w390963 w573381 one_ne_zero hT, map_one, w445004, w510010 w573381 hL4]
  nlinarith
theorem w457117 (a b: ℂ) (p: Polynomial ℂ) :
    MvPolynomial.eval ![a, b] (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval a p := by
  rw [← w386216 a b p]
  rfl
theorem w800834 {L: Type} [Field L] [Algebra ℂ L] (Φ: MvPolynomial (Fin 2) ℂ) (a b: L) :
    aeval ![a, b] Φ = ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m)*(a^m 0*b^m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]
theorem w631382 (Φ: MvPolynomial (Fin 2) ℂ) {m: Fin 2 →₀ ℕ} (hm: m ∈ Φ.support) :
    m 0+m 1 ≤ Φ.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
def w019835 (Φ: MvPolynomial (Fin 2) ℂ): Polynomial ℂ :=
  aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ)
theorem w213883 (Φ: MvPolynomial (Fin 2) ℂ) :
    w019835 Φ = ∑ m ∈ Φ.support with m 0+m 1 = Φ.totalDegree,
      Polynomial.C (Φ.coeff m)*Polynomial.X^m 1 := by
  unfold w019835
  rw [homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr
  · ext m
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  · intro m _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]
theorem w795375 (Φ: MvPolynomial (Fin 2) ℂ) (hirr: Irreducible Φ)
    (hL7: (w019835 Φ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hc: (w019835 Φ).coeff Φ.totalDegree = 0 := by
    rw [w213883, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · simp only [Finset.mem_filter] at hm
      have hm0: m 0 = 0 := by omega
      have hms: m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp [hm0, h]
      rw [hms, h0]
    · rfl
  have htop: w019835 Φ = 0 := by
    by_contra hL0
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr hL0
    rw [Polynomial.leadingCoeff, hL7, hc] at h1
    exact h1 rfl
  have hD: Φ.totalDegree = 0 := by rw [← hL7, htop, Polynomial.natDegree_zero]
  have hΦ: Φ = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD]
    rw [hD, Finsupp.single_zero] at h0
    rw [h0, map_zero]
  rw [hΦ] at hirr
  exact not_irreducible_zero hirr
theorem w268558 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) (Φ: MvPolynomial (Fin 2) ℂ)
    (hc: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {x y: L} (h: aeval ![x, y] Φ = 0)
    (hx: x ≠ 0): ¬ (1 < v y ∧ v x < v y) := by
  rintro ⟨h1, h2⟩
  have hy: y ≠ 0 := by
    rintro rfl
    simp at h1
  set D := Φ.totalDegree with hD
  set ms := Finsupp.single (1: Fin 2) D with w841483
  have hms: ms ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hc
  rw [w800834, ← Finset.add_sum_erase _ _ hms] at h
  have hL157: algebraMap ℂ L (Φ.coeff ms) ≠ 0 := (map_ne_zero _).mpr hc
  have hL172: primrecSucc (v (algebraMap ℂ L (Φ.coeff ms))) = 0 := by
    rw [w846226 w573381 hc, w445004]
  have hL42: algebraMap ℂ L (Φ.coeff ms)*(x^ms 0*y^ms 1) =
      algebraMap ℂ L (Φ.coeff ms)*y^D := by
    simp [ms]
  have hY: primrecSucc (v y) < 0 := by
    have h3 := (w168997 w573381 one_ne_zero hy).mp (by rwa [map_one])
    rwa [map_one, w445004] at h3
  have hXY: primrecSucc (v y) < primrecSucc (v x) := (w168997 w573381 hx hy).mp h2
  have hL92: algebraMap ℂ L (Φ.coeff ms)*y^D ≠ 0 := mul_ne_zero hL157 (pow_ne_zero _ hy)
  have hlt: v (∑ m ∈ Φ.support.erase ms, algebraMap ℂ L (Φ.coeff m)*(x^m 0*y^m 1)) <
      v (algebraMap ℂ L (Φ.coeff ms)*y^D) := by
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hL92)
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have hL0 := Finset.ne_of_mem_erase hm
    have hL7 := w631382 Φ hm'
    have hxy0: x^m 0*y^m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine lt_of_le_of_lt (b := v (x^m 0*y^m 1)) ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_left' (w537282 w573381 _)
    · rw [w168997 w573381 hxy0 hL92, w197831 w573381 hL157 (pow_ne_zero _ hy),
        w197831 w573381 (pow_ne_zero _ hx) (pow_ne_zero _ hy), w510010 w573381 hx,
        w510010 w573381 hy, w510010 w573381 hy, hL172]
      rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
      · have hm1: m 1 < D := by
          rcases Nat.lt_or_ge (m 1) D with h4 | h4
          · exact h4
          · exfalso
            apply hL0
            ext i
            fin_cases i <;> simp [ms, h0]; omega
        have h5: (0: ℤ) < (D: ℤ) - (m 1: ℤ) := by omega
        rw [h0]
        push_cast
        nlinarith [mul_neg_of_pos_of_neg h5 hY]
      · have h5: (0: ℤ) < (m 0: ℤ) := by omega
        have hL11: (0: ℤ) ≤ (D: ℤ) - (m 0: ℤ) - (m 1: ℤ) := by omega
        nlinarith [mul_pos h5 (sub_pos.mpr hXY), mul_nonpos_of_nonneg_of_nonpos hL11 hY.le]
  rw [hL42] at h
  have h3 := Valuation.map_add_eq_of_lt_left v hlt
  rw [h, map_zero] at h3
  exact hL92 ((Valuation.zero_iff v).mp h3.symm)
theorem w506324 {L: Type} [Field L] [Algebra ℂ L] (Φ: MvPolynomial (Fin 2) ℂ) {x y: L}
    (hx: x ≠ 0) (h: aeval ![x, y] Φ = 0): ∃ H: MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (y*x⁻¹) (w019835 Φ)+x⁻¹*aeval ![x⁻¹, y*x⁻¹] H = 0 := by
  set D := Φ.totalDegree with hD
  refine ⟨∑ m ∈ Φ.support with ¬ (m 0+m 1 = D),
    MvPolynomial.C (Φ.coeff m)*X 0^(D - (m 0+m 1) - 1)*X 1^(m 1), ?_⟩
  have hL94: ∑ m ∈ Φ.support,
      (x⁻¹)^D*(algebraMap ℂ L (Φ.coeff m)*(x^m 0*y^m 1)) = 0 := by
    rw [← Finset.mul_sum, ← w800834, h, mul_zero]
  rw [← hL94, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 0+m 1 = D)
    (fun m => (x⁻¹)^D*(algebraMap ℂ L (Φ.coeff m)*(x^m 0*y^m 1))), w213883,
    map_sum, map_sum, Finset.mul_sum]
  have hxx: ∀ k: ℕ, x⁻¹^k*x^k = 1 := fun k => by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hD, ← hm.2]
    linear_combination (-(algebraMap ℂ L (Φ.coeff m))*y^m 1*x⁻¹^m 1)*hxx (m 0)
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    have hL7 := w631382 Φ hm.1
    obtain ⟨k, hk⟩ : ∃ k, D = m 0+m 1+k+1 := ⟨D - (m 0+m 1) - 1, by omega⟩
    have hk' : D - (m 0+m 1) - 1 = k := by omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hk', hk]
    linear_combination
      (-(algebraMap ℂ L (Φ.coeff m))*y^m 1*x⁻¹^m 1*x⁻¹^k*x⁻¹)*hxx (m 0)
theorem w394775 {L: Type} [Field L] [Algebra ℂ L] (f: Polynomial ℤ)
    (hf: (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable ∧
      ∀ z: L, Polynomial.aeval z (f.map (Int.castRingHom ℂ)) = Polynomial.aeval z f := by
  refine ⟨?_, fun z => ?_⟩
  · have h: f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [h]
    exact hf.map
  · rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
end w480564
end Arithmetic.LevelSeven.Field
end
end

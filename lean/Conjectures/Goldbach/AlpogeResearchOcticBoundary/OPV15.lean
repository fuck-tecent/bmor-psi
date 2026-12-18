import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.ValuationWithZero -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace unfoldModel

structure SubringSubmoduleCondition_2 {K F : Type} [Field K] [Field F] [Algebra K F] (W : WeierstrassCurve K)
    (D : Derivation K F F) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F W.a₁ * x * y + algebraMap K F W.a₃ * y =
    x ^ 3 + algebraMap K F W.a₂ * x ^ 2 + algebraMap K F W.a₄ * x + algebraMap K F W.a₆
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F W.a₁ * x + algebraMap K F W.a₃

def weierstrassCurve_3 {K : Type} [Field K] (α : K) : WeierstrassCurve K := ⟨α, 0, 1, 0, 0⟩

theorem weierstrassCurveEqPow_17 {K : Type} [Field K] (α : K) : (weierstrassCurve_3 α).Δ = α ^ 3 - 27 := by
  simp only [weierstrassCurve_3, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem weierstrassCurveEqPow_15 {K : Type} [Field K] (α : K) : (weierstrassCurve_3 α).c₄ = α * (α ^ 3 - 24) := by
  simp only [weierstrassCurve_3, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem mulEqPow_90 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    W.j * W.Δ = W.c₄ ^ 3 := by
  rw [WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', mul_right_comm, Units.inv_mul, one_mul]

theorem weierstrassCurveMapZero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : SubringSubmoduleCondition_2 (weierstrassCurve_3 α) D x y) : NumberFieldSmoothCurveCondition_2 D α x y where
  eq := by
    have h1 := h.eq
    simp only [weierstrassCurve_3, map_zero, map_one, zero_mul, add_zero, one_mul] at h1
    linear_combination h1
  free := h.free
  gen := h.gen
  field := by simpa only [weierstrassCurve_3, map_one] using h.field

theorem aevalIdentity_56 {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c)) (t : L) (P : k[X]) :
    j (aeval t P) = aeval (j t) (P.map e) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext c
  simp [hj]

theorem overNotMemW {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L}
    (hO : O ∈ pointsImpl k L) {t : L} (ht : Transcendental k t) : ∃ g, g ∉ O := by
  by_cases hOMembership_3 : t ∈ O
  · obtain ⟨c, hc⟩ := hO.2 t hOMembership_3
    have h0 : t - algebraMap k L c ≠ 0 := by
      intro h
      apply ht
      rw [sub_eq_zero] at h
      rw [h]
      exact isAlgebraic_algebraMap c
    refine ⟨(t - algebraMap k L c)⁻¹, fun hm => ?_⟩
    have h1 := (O.valuation_le_one_iff _).2 hm
    rw [map_inv₀] at h1
    have hpos : 0 < O.valuation (t - algebraMap k L c) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
    exact not_lt.2 ((inv_le_one₀ hpos).1 h1) hc
  · exact ⟨t, hOMembership_3⟩

theorem powNeAlgebraMap_3 {K : Type} [Field K] (g : K[X]) (hg : g.natDegree = 3)
    (b : RatFunc K) : b ^ 2 ≠ algebraMap K[X] (RatFunc K) g := by
  intro hb
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have listHeightLog : algebraMap K[X] (RatFunc K) g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hg0
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    exact listHeightLog (by rw [← hb]; ring)
  have h1 := congrArg RatFunc.intDegree hb
  rw [pow_two, RatFunc.intDegree_mul hb0Impl hb0Impl, RatFunc.intDegree_polynomial, hg] at h1
  omega

theorem aevalEqAlgebraMap_49 {K : Type} [Field K] (q : K[X]) :
    aeval (RatFunc.X : RatFunc K) q = algebraMap K[X] (RatFunc K) q := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem existsRatFuncAlgebraMap (K : Type) [Field K] (g : K[X]) (hg : g.natDegree = 3) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (X Y : F), TranscendentalAevalCondition g X Y := by
  obtain ⟨p, hp⟩ : ∃ p : (RatFunc K)[X], p = X ^ 2 - C (algebraMap K[X] (RatFunc K) g) :=
    ⟨_, rfl⟩
  have hirr : Irreducible p := hp ▸ irreducible_X_pow_sub_C_of_prime Nat.prime_two
    (powNeAlgebraMap_3 g hg)
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hp0 : p ≠ 0 := hirr.ne_zero
  have hinj : Function.Injective (algebraMap (RatFunc K) (AdjoinRoot p)) :=
    (algebraMap (RatFunc K) (AdjoinRoot p)).injective
  obtain ⟨x, hxd⟩ : ∃ x : AdjoinRoot p, x = algebraMap (RatFunc K) (AdjoinRoot p) RatFunc.X :=
    ⟨_, rfl⟩
  have hx : Transcendental K x := by
    rw [hxd]
    exact (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have aevalEqEvalEval : ∀ q : K[X], algebraMap (RatFunc K) (AdjoinRoot p) (algebraMap K[X] (RatFunc K) q)
      = aeval x q := by
    intro q
    rw [hxd, aeval_algebraMap_apply, aevalEqAlgebraMap_49]
  have hkeyImpl : ∀ r : RatFunc K, ((RatFunc.algEquivOfTranscendental x hx r : K⟮x⟯) : AdjoinRoot p)
      = algebraMap (RatFunc K) (AdjoinRoot p) r := by
    intro r
    rw [RatFunc.algEquivOfTranscendental_apply]
    conv_rhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, aevalEqEvalEval, aevalEqEvalEval]
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, x, AdjoinRoot.root p, hx, ?_, ?_, ?_⟩
  · suffices hz : ∀ z, z ∈ K⟮x, AdjoinRoot.root p⟯ from eq_top_iff.2 fun z _ => hz z
    intro z
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    induction q using Polynomial.induction_on' with
    | add q1Impl q2Impl h1 h2 =>
      rw [map_add]
      exact add_mem h1 h2
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine mul_mem ?_ (pow_mem (subset_adjoin K _ (by simp)) _)
      have hm : AdjoinRoot.of p a ∈ K⟮x⟯ := by
        rw [← AdjoinRoot.algebraMap_eq, ← hkeyImpl a]
        exact SetLike.coe_mem _
      exact adjoin.mono K _ _ (by simp) hm
  · have e2 : aeval (AdjoinRoot.root p) (X ^ 2 - C (algebraMap K[X] (RatFunc K) g)) = 0 := by
      rw [AdjoinRoot.aeval_eq, ← hp, AdjoinRoot.mk_self]
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, aevalEqEvalEval] at e2
    exact e2
  · have hr : finrank (RatFunc K) (AdjoinRoot p) = 2 := by
      rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim, hp,
        natDegree_X_pow_sub_C]
    rw [← hr]
    exact (Algebra.finrank_eq_of_equiv_equiv (RatFunc.algEquivOfTranscendental x hx).toRingEquiv
      (RingEquiv.refl _) (RingHom.ext fun r => hkeyImpl r)).symm

theorem algebraMapEqX_15 {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (t : L) (ht : Transcendental k t) (X : F)
    (hX : Transcendental K X) :
    ∃ φ : k⟮t⟯ →+* F, (∀ c, φ (algebraMap k k⟮t⟯ c) = algebraMap K F (e c)) ∧
      φ (AdjoinSimple.gen k t) = X := by
  let g : k[X] →+* F := eval₂RingHom ((algebraMap K F).comp e) X
  have hg : ∀ P : k[X], g P = aeval X (P.map e) := by
    intro P
    simp only [g, coe_eval₂RingHom, aeval_def, eval₂_map]
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    rw [hg] at hP
    have h0 : P.map e = 0 := (transcendental_iff_injective.1 hX).eq_iff.1 (by rw [hP, map_zero])
    exact (Polynomial.map_eq_zero_iff e.injective).1 h0
  refine ⟨(IsFractionRing.lift (K := RatFunc k) hinj).comp
    (RatFunc.algEquivOfTranscendental t ht).symm.toRingEquiv.toRingHom, ?_, ?_⟩
  · intro c
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), IsFractionRing.lift_algebraMap, hg]
    simp
  · simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
      RatFunc.algEquivOfTranscendental_symm_gen]
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap, hg]
    simp

theorem algebraMapIdentity_316 {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (f : k[X]) (t y : L) (X Y : F) (h : TranscendentalAevalCondition f t y)
    (h' : TranscendentalAevalCondition (f.map e) X Y) :
    ∃ j : L →+* F, (∀ c, j (algebraMap k L c) = algebraMap K F (e c)) ∧ j t = X ∧ j y = Y := by
  obtain ⟨ht, hgen, hyf, hdegImpl⟩ := h
  obtain ⟨φ, hφc, hφt⟩ := algebraMapEqX_15 e t ht X h'.1
  let _ : Algebra k⟮t⟯ F := φ.toAlgebra
  have hfin : FiniteDimensional k⟮t⟯ L := Module.finite_of_finrank_eq_succ hdegImpl
  have hyi : IsIntegral k⟮t⟯ y := IsIntegral.of_finite k⟮t⟯ y
  have htop : k⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  let pb := (IntermediateField.adjoin.powerBasis hyi).map
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have hpb : pb.gen = y := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  let finiteTypeEqSpec : k⟮t⟯ := aeval (AdjoinSimple.gen k t) f
  have hq : minpoly k⟮t⟯ y = Polynomial.X ^ 2 - C finiteTypeEqSpec := by
    have hm : (Polynomial.X ^ 2 - C finiteTypeEqSpec : k⟮t⟯[X]).Monic := by
      apply Polynomial.monic_X_pow_sub_C
      norm_num
    have oneLeExpExp : aeval y (Polynomial.X ^ 2 - C finiteTypeEqSpec : k⟮t⟯[X]) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, finiteTypeEqSpec]
      rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hyf, sub_self]
    have hd : (minpoly k⟮t⟯ y).natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank hyi, htop, IntermediateField.finrank_top', hdegImpl]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyi) hm
      (minpoly.dvd _ _ oneLeExpExp) ?_).symm
    rw [hd, Polynomial.natDegree_X_pow_sub_C]
  have hY : aeval Y (minpoly k⟮t⟯ pb.gen) = 0 := by
    rw [hpb, hq]
    simp only [map_sub, map_pow, aeval_X, aeval_C, RingHom.algebraMap_toAlgebra, finiteTypeEqSpec]
    rw [aevalIdentity_56 e φ hφc, hφt, h'.2.2.1, sub_self]
  refine ⟨(pb.lift Y hY).toRingHom, ?_, ?_, ?_⟩
  · intro c
    rw [IsScalarTower.algebraMap_apply k k⟮t⟯ L]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      RingHom.algebraMap_toAlgebra, hφc]
  · have h1 : (pb.lift Y hY) (algebraMap k⟮t⟯ L (AdjoinSimple.gen k t)) = X := by
      rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra, hφt]
    rw [AdjoinSimple.algebraMap_gen] at h1
    exact h1
  · have : y = pb.gen := hpb.symm
    rw [this]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerBasis.lift_gen]

def aevalDerivative_6 {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K) (a b : k[X]) : K :=
  (aeval τ (derivative a) * aeval τ b - aeval τ a * aeval τ (derivative b)) / aeval τ b ^ 2

theorem aevalDerivativeIdentity {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K)
    (hτ : Transcendental k τ) (a b c e : k[X]) (hb : aeval τ b ≠ 0) (he : aeval τ e ≠ 0)
    (h : aeval τ a / aeval τ b = aeval τ c / aeval τ e) :
    aevalDerivative_6 τ a b = aevalDerivative_6 τ c e := by
  have hinj : Function.Injective (aeval τ : k[X] →ₐ[k] K) := transcendental_iff_injective.1 hτ
  have h1 : a * e = c * b := by
    apply hinj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hb he).1 h
  have h2 := congrArg (fun p => aeval τ p) (congrArg derivative h1)
  simp only [derivative_mul, map_add, map_mul] at h2
  have h1Impl := congrArg (fun p => aeval τ p) h1
  simp only [map_mul] at h1Impl
  unfold aevalDerivative_6
  rw [div_eq_div_iff (pow_ne_zero _ hb) (pow_ne_zero _ he)]
  linear_combination (aeval τ b * aeval τ e) * h2 -
    (aeval τ (derivative b) * aeval τ e + aeval τ b * aeval τ (derivative e)) * h1Impl

theorem aevalDerivativeEqAeval {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K)
    (a b c e : k[X]) (hb : aeval τ b ≠ 0) (he : aeval τ e ≠ 0) :
    aevalDerivative_6 τ (a * c) (b * e) = aeval τ a / aeval τ b * aevalDerivative_6 τ c e +
      aeval τ c / aeval τ e * aevalDerivative_6 τ a b := by
  unfold aevalDerivative_6
  simp only [derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem aevalDerivativeIdentity_2 {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K)
    (a b c e : k[X]) (hb : aeval τ b ≠ 0) (he : aeval τ e ≠ 0) :
    aevalDerivative_6 τ (a * e + c * b) (b * e) = aevalDerivative_6 τ a b + aevalDerivative_6 τ c e := by
  unfold aevalDerivative_6
  simp only [derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem oneIdentity_250 {k K : Type} [Field k] [Field K] [Algebra k K] (τ : K)
    (hτ : Transcendental k τ)
    (hrep : ∀ g : K, ∃ r s : k[X], aeval τ s ≠ 0 ∧ g = aeval τ r / aeval τ s) :
    ∃ d : Derivation k K K, d τ = 1 := by
  choose r s hs hg using hrep
  have key : ∀ g (a b : k[X]), aeval τ b ≠ 0 → g = aeval τ a / aeval τ b →
      aevalDerivative_6 τ (r g) (s g) = aevalDerivative_6 τ a b := fun g a b hb hMulLeB_2 =>
    aevalDerivativeIdentity τ hτ _ _ _ _ (hs g) hb ((hg g).symm.trans hMulLeB_2)
  let dl : K →ₗ[k] K :=
    { toFun := fun g => aevalDerivative_6 τ (r g) (s g)
      map_add' := by
        intro g1 g2
        change aevalDerivative_6 τ (r (g1 + g2)) (s (g1 + g2)) =
          aevalDerivative_6 τ (r g1) (s g1) + aevalDerivative_6 τ (r g2) (s g2)
        have h1 := hs g1
        have h2 := hs g2
        rw [key (g1 + g2) (r g1 * s g2 + r g2 * s g1) (s g1 * s g2)
          (by rw [map_mul]; exact mul_ne_zero h1 h2)
          (by conv_lhs => rw [hg g1, hg g2]
              simp only [map_add, map_mul]
              field_simp),
          aevalDerivativeIdentity_2 τ _ _ _ _ h1 h2]
      map_smul' := by
        intro c g
        change aevalDerivative_6 τ (r (c • g)) (s (c • g)) = c • aevalDerivative_6 τ (r g) (s g)
        have h1 := hs g
        rw [key (c • g) (C c * r g) (s g) h1
          (by conv_lhs => rw [Algebra.smul_def, hg g]
              rw [map_mul, aeval_C]
              ring)]
        unfold aevalDerivative_6
        simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, aeval_C,
          Algebra.smul_def]
        field_simp }
  refine ⟨Derivation.mk' dl ?_, ?_⟩
  · intro g1 g2
    change aevalDerivative_6 τ (r (g1 * g2)) (s (g1 * g2)) =
      g1 • aevalDerivative_6 τ (r g2) (s g2) + g2 • aevalDerivative_6 τ (r g1) (s g1)
    rw [key (g1 * g2) (r g1 * r g2) (s g1 * s g2)
      (by rw [map_mul]; exact mul_ne_zero (hs g1) (hs g2))
      (by rw [map_mul, map_mul, mul_div_mul_comm, ← hg, ← hg]),
      aevalDerivativeEqAeval τ _ _ _ _ (hs g1) (hs g2), ← hg g1, ← hg g2, smul_eq_mul, smul_eq_mul]
  · change aevalDerivative_6 τ (r τ) (s τ) = 1
    rw [key τ X 1 (by simp) (by simp)]
    simp [aevalDerivative_6]

theorem adjoinSimpleEqOne {k L : Type} [Field k] [Field L] [Algebra k L] (t : L)
    (ht : Transcendental k t) :
    ∃ d : Derivation k k⟮t⟯ k⟮t⟯, d (AdjoinSimple.gen k t) = 1 := by
  set τ := AdjoinSimple.gen k t
  have hmapImpl : ∀ p : k[X], algebraMap k⟮t⟯ L (aeval τ p) = aeval t p := fun p => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hinj := (algebraMap k⟮t⟯ L).injective
  refine oneIdentity_250 τ ?_ ?_
  · rw [transcendental_iff_injective] at ht ⊢
    intro p q hpq
    apply ht
    rw [← hmapImpl, ← hmapImpl, hpq]
  · intro g
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (g : L)).1 g.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      apply hinj
      change (g : L) = _
      rw [hrs, hs, div_zero]
      simp
    · refine ⟨r, s, fun h0 => hs ?_, ?_⟩
      · rw [← hmapImpl, h0, map_zero]
      · apply hinj
        rw [map_div₀, hmapImpl, hmapImpl]
        exact hrs

theorem aevalIdentity_646 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] (f : k[X])
    (t y : L) (h : TranscendentalAevalCondition f t y) :
    ∃ E : Derivation k L L, E t = 2 * y ∧ E y = aeval t (derivative f) := by
  obtain ⟨d, hd⟩ := adjoinSimpleEqOne t h.1
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : FiniteDimensional k⟮t⟯ L := Module.finite_of_finrank_pos (by rw [h.2.2.2]; norm_num)
  let : Differential k⟮t⟯ := ⟨d.restrictScalars ℤ⟩
  let : Differential L := Differential.differentialFiniteDimensional k⟮t⟯ L
  have : DifferentialAlgebra k⟮t⟯ L := Differential.differentialAlgebraFiniteDimensional
  set D : Derivation ℤ L L := Differential.deriv
  have hDa : ∀ a : k⟮t⟯, D (algebraMap k⟮t⟯ L a) = algebraMap k⟮t⟯ L (d a) := fun a =>
    DifferentialAlgebra.deriv_algebraMap a
  have hk : ∀ c : k, D (algebraMap k L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply k k⟮t⟯ L, hDa, d.map_algebraMap, map_zero]
  let D' : Derivation k L L := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, D.leibniz, hk, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def] }
    (fun a b => D.leibniz a b)
  have hRatFunc : D' t = 1 := by
    change D t = 1
    rw [← AdjoinSimple.algebraMap_gen k t, hDa, hd, map_one]
  have hy := congrArg D' h.2.2.1
  rw [Derivation.leibniz_pow, Derivation.map_aeval, hRatFunc] at hy
  refine ⟨(2 * y) • D', ?_, ?_⟩
  · rw [smul_apply, hRatFunc, smul_eq_mul, mul_one]
  · rw [smul_apply, smul_eq_mul]
    simp only [nsmul_eq_mul, smul_eq_mul, mul_one, Nat.cast_ofNat] at hy
    linear_combination hy

theorem intermediateFieldCarrierEq {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c)) (t y : L) (hgen : k⟮t, y⟯ = ⊤)
    (E : Derivation k L L) (D : Derivation K F F) (ht : D (j t) = j (E t))
    (hy : D (j y) = j (E y)) : ∀ g, D (j g) = j (E g) := by
  let S : IntermediateField k L :=
    { carrier := {g | D (j g) = j (E g)}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, hb, map_add, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, Derivation.map_one_eq_zero, map_zero], add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, ha, hb, map_add, map_add]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
      algebraMap_mem' := by
        intro c
        simp only [Set.mem_ofPred_eq]
        rw [hj, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, ha, smul_eq_mul,
          smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  have hle : k⟮t, y⟯ ≤ S := by
    rw [adjoin_le_iff]
    intro g hg
    rcases hg with rfl | hg
    · exact ht
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hy
  intro g
  exact hle (hgen ▸ IntermediateField.mem_top : g ∈ k⟮t, y⟯)

theorem yNotMem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (g : K[X]) (X Y : F)
    (h : TranscendentalAevalCondition g X Y) : Y ∉ K⟮X⟯ := by
  intro hY
  have h1 : (K⟮X⟯)⟮Y⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    exact ⟨⟨Y, hY⟩, rfl⟩
  have h2 : (K⟮X⟯)⟮Y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact h.2.1
  have h3 := IntermediateField.bot_eq_top_iff_finrank_eq_one.1 (h1.symm.trans h2)
  have h4 := h.2.2.2
  omega

theorem gEqAdd {k L : Type} [Field k] [Field L] [Algebra k L] (f : k[X]) (t y : L)
    (h : TranscendentalAevalCondition f t y) (g : L) : ∃ a b : k⟮t⟯, g = (a : L) + (b : L) * y := by
  have hy := yNotMem_2 f t y h
  have hli : LinearIndependent k⟮t⟯ ![(1 : L), y] := by
    rw [LinearIndependent.pair_iff]
    intro s u hsuImpl
    rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, mul_one] at hsuImpl
    have hu : u = 0 := by
      by_contra hu
      have hu' : (u : L) ≠ 0 := fun h0 => hu (by exact_mod_cast h0)
      apply hy
      have hyv : y = -((s : L) / (u : L)) := by
        field_simp
        linear_combination hsuImpl
      rw [hyv]
      exact (k⟮t⟯).neg_mem ((k⟮t⟯).div_mem s.2 u.2)
    refine ⟨?_, hu⟩
    rw [hu] at hsuImpl
    simpa using hsuImpl
  have hfin : FiniteDimensional k⟮t⟯ L := FiniteDimensional.of_finrank_pos (by rw [h.2.2.2]; omega)
  have hspImpl := hli.span_eq_top_of_card_eq_finrank' (by rw [h.2.2.2]; rfl)
  have hg : g ∈ Submodule.span k⟮t⟯ (Set.range ![(1 : L), y]) := by rw [hspImpl]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).1 hg
  refine ⟨c 0, c 1, ?_⟩
  rw [← hc, Fin.sum_univ_two]
  simp [Algebra.smul_def]

theorem sNeAeval {k L : Type} [Field k] [Field L] [Algebra k L] (t : L) (a : k⟮t⟯) :
    ∃ r s : k[X], s ≠ 0 ∧ (a : L) = aeval t r / aeval t s := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (a : L)).1 a.2
  by_cases hs : s = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    rw [hrs, hs]
    simp
  · exact ⟨r, s, hs, hrs⟩

theorem rNeAeval_3 {k L : Type} [Field k] [Field L] [Algebra k L] (t : L)
    (ht : Transcendental k t) {n : ℕ} (a : Fin n → k⟮t⟯) :
    ∃ R : k[X], R ≠ 0 ∧ ∀ i, ∃ P : k[X], aeval t R * (a i : L) = aeval t P := by
  choose r s hs hrs using fun i => sNeAeval t (a i)
  refine ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => hs i, fun i => ?_⟩
  refine ⟨r i * ∏ l ∈ Finset.univ.erase i, s l, ?_⟩
  have hsi : aeval t (s i) ≠ 0 := fun h0 => hs i (transcendental_iff.1 ht _ h0)
  rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), hrs i, map_mul, map_mul]
  field_simp

theorem aevalIdentity_659 {k L : Type} [Field k] [Field L] [Algebra k L] (f : k[X]) (t y : L)
    (h : TranscendentalAevalCondition f t y) {n : ℕ} (g : Fin n → L) :
    ∃ R : k[X], R ≠ 0 ∧ ∃ P Q : Fin n → k[X],
      ∀ i, aeval t R * g i = aeval t (P i) + aeval t (Q i) * y := by
  choose a b hab using fun i => gEqAdd f t y h (g i)
  obtain ⟨R1Impl, hR1, hP⟩ := rNeAeval_3 t h.1 a
  obtain ⟨R2Impl, hR2Impl, hQ⟩ := rNeAeval_3 t h.1 b
  choose P hP using hP
  choose Q hQ using hQ
  refine ⟨R1Impl * R2Impl, mul_ne_zero hR1 hR2Impl, fun i => P i * R2Impl, fun i => Q i * R1Impl, fun i => ?_⟩
  rw [hab i, map_mul, map_mul, map_mul]
  linear_combination (aeval t R2Impl) * hP i + aeval t R1Impl * y * hQ i

theorem pEqZero_18 {k K : Type} [Field k] [Field K] (e : k →+* K) (n : ℕ) (c : Fin n → K)
    (hc : ∀ a : Fin n → k, ∑ i, e (a i) * c i = 0 → a = 0) (P : Fin n → k[X])
    (hP : ∑ i, C (c i) * (P i).map e = 0) : P = 0 := by
  have hm : ∀ m, (fun i => (P i).coeff m) = 0 := by
    intro m
    apply hc
    have h1 := congrArg (fun p => AddMonoidAlgebra.coeff p m) hP
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  funext i
  ext m
  simpa using congrFun (hm m) i

theorem gEqZero_14 {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (f : k[X]) (t y : L) (X Y : F) (h : TranscendentalAevalCondition f t y)
    (h' : TranscendentalAevalCondition (f.map e) X Y) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c)) (hjtImpl : j t = X) (hjy : j y = Y)
    (n : ℕ) (c : Fin n → K) (hc : ∀ a : Fin n → k, ∑ i, e (a i) * c i = 0 → a = 0)
    (g : Fin n → L) (hs : ∑ i, algebraMap K F (c i) * j (g i) = 0) : g = 0 := by
  subst hjtImpl hjy
  obtain ⟨R, hR, P, Q, hPQ⟩ := aevalIdentity_659 f t y h g
  have hAB : aeval (j t) (∑ i, C (c i) * (P i).map e) +
      aeval (j t) (∑ i, C (c i) * (Q i).map e) * j y = 0 := by
    have h0 : j (aeval t R) * ∑ i, algebraMap K F (c i) * j (g i) = 0 := by rw [hs, mul_zero]
    rw [← h0, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := congrArg j (hPQ i)
    simp only [map_mul, map_add] at hi
    simp only [map_mul, aeval_C]
    rw [← aevalIdentity_56 e j hj, ← aevalIdentity_56 e j hj]
    linear_combination -(algebraMap K F (c i)) * hi
  have hY := yNotMem_2 (f.map e) (j t) (j y) h'
  have hB0 : aeval (j t) (∑ i, C (c i) * (Q i).map e) = 0 := by
    by_contra hB0
    apply hY
    rw [IntermediateField.mem_adjoin_simple_iff]
    refine ⟨-(∑ i, C (c i) * (P i).map e), ∑ i, C (c i) * (Q i).map e, ?_⟩
    rw [map_neg]
    field_simp
    linear_combination hAB
  have hA0Impl : aeval (j t) (∑ i, C (c i) * (P i).map e) = 0 := by
    rw [hB0, zero_mul, add_zero] at hAB
    exact hAB
  have hP0 := pEqZero_18 e n c hc P (transcendental_iff.1 h'.1 _ hA0Impl)
  have hAevalGtElim := pEqZero_18 e n c hc Q (transcendental_iff.1 h'.1 _ hB0)
  have hR0Impl : aeval t R ≠ 0 := fun h0 => hR (transcendental_iff.1 h.1 _ h0)
  funext i
  have hi := hPQ i
  rw [hP0, hAevalGtElim] at hi
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, mul_eq_zero] at hi
  exact hi.resolve_left hR0Impl

theorem valuationNeOne_2 {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c))
    (hLdNonneg : ∀ (n : ℕ) (c : Fin n → K), (∀ a : Fin n → k, ∑ i, e (a i) * c i = 0 → a = 0) →
      ∀ g : Fin n → L, ∑ i, algebraMap K F (c i) * j (g i) = 0 → g = 0)
    (O : ValuationSubring L) (hO : ∀ c : k, algebraMap k L c ∈ O) :
    ∀ (n : ℕ) (c : Fin n → K) (m : Fin n → L), (∀ i, O.valuation (m i) < 1) →
      ∑ i, algebraMap K F (c i) * j (m i) ≠ 1 := by
  have hc1 : ∀ x : k, O.valuation (algebraMap k L x) ≤ 1 :=
    fun x => (O.valuation_le_one_iff _).2 (hO x)
  have hcmImpl : ∀ (x : k) (y : L), O.valuation y < 1 → O.valuation (algebraMap k L x * y) < 1 :=
    fun x y hy => by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc1 x)) hy
  intro n
  induction n with
  | zero => intro c m _; simp
  | succ n ih =>
    intro c m hm hsum
    have hDepPos_3 : ∃ a : Fin (n + 2) → k,
        ∑ i, e (a i) * (Fin.cons 1 c : Fin (n + 2) → K) i = 0 ∧ a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 := hLdNonneg (n + 2) (Fin.cons 1 c) hcon (Fin.cons (-1) m) (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, map_one, map_neg, one_mul, hsum]
        ring)
      have h1 := congrFun h0 0
      simp at h1
    obtain ⟨a, ha, ha0⟩ := hDepPos_3
    rw [Fin.sum_univ_succ] at ha
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one] at ha
    obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), a p.succ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp only [hcon, map_zero, zero_mul, Finset.sum_const_zero, add_zero, map_eq_zero] at ha
      apply ha0
      ext i
      induction i using Fin.cases with
      | zero => simp [ha]
      | succ i => simp [hcon i]
    rw [Fin.sum_univ_succAbove _ p] at ha
    rw [Fin.sum_univ_succAbove _ p] at hsum
    set r := a p.succ with hr
    obtain ⟨u, starProjectionInProof⟩ : ∃ u : L, u = 1 + algebraMap k L (a 0 / r) * m p := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : Fin n → L,
        ∀ i, x i = m (p.succAbove i) - algebraMap k L (a (p.succAbove i).succ / r) * m p :=
      ⟨_, fun _ => rfl⟩
    have hu : O.valuation u = 1 := by
      rw [starProjectionInProof]
      exact O.valuation.map_one_add_of_lt (hcmImpl _ _ (hm p))
    have hu0 : u ≠ 0 := fun h => by
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have torsionPoints_2 : algebraMap K F (e r) ≠ 0 := (octic_map_nonzero _).2 ((octic_map_nonzero _).2 hp)
    have hCardLeR : algebraMap K F (e r) * (algebraMap K F (e r))⁻¹ = 1 := mul_inv_cancel₀ torsionPoints_2
    have ha' := congrArg (algebraMap K F) ha
    simp only [map_add, map_mul, map_sum, map_zero] at ha'
    have hs : ∑ i, algebraMap K F (c (p.succAbove i)) * j (x i) =
        ∑ i, algebraMap K F (c (p.succAbove i)) * j (m (p.succAbove i)) -
          (∑ i, algebraMap K F (e (a (p.succAbove i).succ)) * algebraMap K F (c (p.succAbove i)))
            * j (m p) / algebraMap K F (e r) := by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx, map_sub, map_mul, hj, map_div₀, map_div₀]
      ring
    have hkeyImpl : j u = ∑ i, algebraMap K F (c (p.succAbove i)) * j (x i) := by
      rw [hs, starProjectionInProof, map_add, map_one, map_mul, hj, map_div₀, map_div₀]
      linear_combination (j (m p) / algebraMap K F (e r)) * ha' - hsum
        - (algebraMap K F (c p) * j (m p)) * hCardLeR
    have hjuImpl : j u ≠ 0 := (octic_map_nonzero j).2 hu0
    refine ih (fun i => c (p.succAbove i)) (fun i => x i / u) (fun i => ?_) ?_
    · rw [Valuation.map_div, hu, div_one, hx]
      exact Valuation.map_sub_lt _ (hm _) (hcmImpl _ _ (hm p))
    · simp only [map_div₀, mul_div_assoc']
      rw [← Finset.sum_div, ← hkeyImpl, div_self hjuImpl]

theorem algebraMapNeOne {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c))
    (hLdNonneg : ∀ (n : ℕ) (c : Fin n → K), (∀ a : Fin n → k, ∑ i, e (a i) * c i = 0 → a = 0) →
      ∀ g : Fin n → L, ∑ i, algebraMap K F (c i) * j (g i) = 0 → g = 0)
    (O : ValuationSubring L) (hO : ∀ c : k, algebraMap k L c ∈ O)
    (n : ℕ) (c : Fin n → K) (m : Fin n → L) (hm : ∀ i, O.valuation (m i) < 1) :
    ∑ i, algebraMap K F (c i) * j (m i) ≠ 1 := by
  exact valuationNeOne_2 e j hj hLdNonneg O hO n c m hm

theorem mulMemSubmodule_55 {K L F : Type} [Field K] [Field L] [Field F] [Algebra K F]
    (j : L →+* F) (O : ValuationSubring L) (a : F)
    (ha : a ∈ Subring.closure (Set.range (algebraMap K F) ∪ j '' O)) (x : F)
    (hx : x ∈ Submodule.span K (j '' {m | O.valuation m < 1})) :
    a * x ∈ Submodule.span K (j '' {m | O.valuation m < 1}) := by
  induction ha using Subring.closure_induction generalizing x with
  | mem y hy =>
    rcases hy with ⟨c, rfl⟩ | ⟨o, ho, rfl⟩
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ c hx
    · induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨m, hm, rfl⟩ := hz
        refine Submodule.subset_span ⟨o * m, ?_, by rw [map_mul]⟩
        change O.valuation (o * m) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff o).2 ho)) hm
      | zero => simp
      | add z w _ _ hz hw => rw [mul_add]; exact Submodule.add_mem _ hz hw
      | smul c z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz
  | zero => simp
  | one => simpa using hx
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ (ha x hx) (hb x hx)
  | neg a _ ha => rw [neg_mul]; exact Submodule.neg_mem _ (ha x hx)
  | mul a b _ _ ha hb => rw [mul_assoc]; exact ha _ (hb x hx)

theorem algebraMapIff_41 {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [Algebra k L]
    [Algebra K F] (e : k →+* K) (j : L →+* F)
    (_hj : ∀ c, j (algebraMap k L c) = algebraMap K F (e c)) (O : ValuationSubring L)
    (h1 : ∀ (n : ℕ) (c : Fin n → K) (m : Fin n → L), (∀ i, O.valuation (m i) < 1) →
      ∑ i, algebraMap K F (c i) * j (m i) ≠ 1) :
    ∃ V : ValuationSubring F, (∀ c : K, algebraMap K F c ∈ V) ∧ ∀ g, j g ∈ V ↔ g ∈ O := by
  classical
  set A := Subring.closure (Set.range (algebraMap K F) ∪ j '' O) with hA
  set T := Submodule.span K (j '' {m | O.valuation m < 1}) with hT
  let I : Ideal A := Ideal.span {a : A | ∃ m, O.valuation m < 1 ∧ (a : F) = j m}
  have hMvPolynomialLeMax : ∀ o ∈ O, j o ∈ A := fun o ho => Subring.subset_closure (Or.inr ⟨o, ho, rfl⟩)
  have hIT : ∀ y ∈ I, (y : F) ∈ T := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, hm, hz⟩ := hz
      rw [hz]
      exact Submodule.subset_span ⟨m, hm, rfl⟩
    | zero => simp
    | add z w _ _ hz hw => rw [Subring.coe_add]; exact Submodule.add_mem _ hz hw
    | smul r z _ hz =>
      rw [smul_eq_mul, Subring.coe_mul]
      exact mulMemSubmodule_55 j O r r.2 z hz
  have hI : I ≠ ⊤ := by
    intro htop
    have hEncardEqLtOfLeOfLt : (1 : F) ∈ T := by
      have := hIT 1 (htop ▸ Submodule.mem_top)
      simpa using this
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hEncardEqLtOfLeOfLt
    choose m hm hjm using fun i => (g i).2
    apply h1 n c m hm
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hjm]
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨B, fun c => hAB (Subring.subset_closure (Or.inl ⟨c, rfl⟩)),
    fun g => ⟨fun hg => ?_, fun hg => hAB (hMvPolynomialLeMax g hg)⟩⟩
  by_contra hValuationBound_2
  have hvImpl : 1 < O.valuation g := not_le.1 (fun h => hValuationBound_2 ((O.valuation_le_one_iff g).1 h))
  have hg0 : g ≠ 0 := fun h => hValuationBound_2 (h ▸ O.zero_mem)
  have hviImpl : O.valuation g⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvImpl
  have hgi : g⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hviImpl.le
  have hmem : j g⁻¹ ∈ B.nonunits :=
    hIB ⟨⟨j g⁻¹, hMvPolynomialLeMax _ hgi⟩, Ideal.subset_span ⟨g⁻¹, hviImpl, rfl⟩, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hmem
  have h2 := (B.valuation_le_one_iff (j g)).2 hg
  have h3 : B.valuation (j g⁻¹ * j g) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) hmem
  rw [← map_mul, inv_mul_cancel₀ hg0, map_one, map_one] at h3
  exact lt_irrefl _ h3

theorem aevalMemP_2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht : t ∈ P)
    (p : k[X]) : aeval t p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hk a) (pow_mem ht n)

theorem valuationEqOne_136 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {c : k} (hc : c ≠ 0) :
    P.valuation (algebraMap k L c) = 1 := by
  have h1 := (P.valuation_le_one_iff _).2 (hk c)
  have h2 := (P.valuation_le_one_iff _).2 (hk c⁻¹)
  have h0 : 0 < P.valuation (algebraMap k L c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (octic_map_nonzero _).2 hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem valuationEqOne_181 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : p.coeff 0 ≠ 0) :
    P.valuation (aeval t p) = 1 := by
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := p)
  have hsplit : aeval t p = algebraMap k L (p.coeff 0) + t * aeval t r := by
    have e : p = C (p.coeff 0) + X * r := by rw [← hr]; ring
    conv_lhs => rw [e]
    simp
  have htP : t ∈ P := (P.valuation_le_one_iff _).1 ht.le
  have hr1 : P.valuation (aeval t r) ≤ 1 :=
    (P.valuation_le_one_iff _).2 (aevalMemP_2 P hk htP r)
  have hlt : P.valuation (t * aeval t r) < P.valuation (algebraMap k L (p.coeff 0)) := by
    rw [valuationEqOne_136 P hk hp, map_mul]
    exact (mul_le_of_le_one_right' hr1).trans_lt ht
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ hlt, valuationEqOne_136 P hk hp]

theorem valuationIdentity_213 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : aeval t p ≠ 0) :
    ∃ n : ℕ, P.valuation (aeval t p) = P.valuation t ^ n := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (by simp)
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  generalize rootMultiplicity 0 p = n at hq
  refine ⟨n, ?_⟩
  have hq0Impl : q.coeff 0 ≠ 0 := by
    intro h; apply hdvd; simpa [X_dvd_iff] using h
  rw [hq]
  simp only [map_mul, map_pow, aeval_X, map_zero, sub_zero]
  rw [valuationEqOne_181 P hk ht q hq0Impl, mul_one]

theorem valuationIdentity_173 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (a : L) (ha : a ∈ k⟮t⟯) (ha0 : a ≠ 0) :
    ∃ m n : ℕ, P.valuation a * P.valuation t ^ m = P.valuation t ^ n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  have hs : aeval t s ≠ 0 := by intro h; apply ha0; rw [h, div_zero]
  have hr : aeval t r ≠ 0 := by intro h; apply ha0; rw [h, zero_div]
  obtain ⟨m, hm⟩ := valuationIdentity_213 P hk ht s hs
  obtain ⟨n, hn⟩ := valuationIdentity_213 P hk ht r hr
  refine ⟨m, n, ?_⟩
  rw [← hm, ← hn, ← map_mul, div_mul_cancel₀ _ hs]

theorem sumNeZero_13 {L : Type} [Field L] (P : ValuationSubring L) {ι : Type}
    [Fintype ι] (y : ι → L) (hy : ∃ i, y i ≠ 0)
    (hd : ∀ i j, i ≠ j → y i ≠ 0 → y j ≠ 0 → P.valuation (y i) ≠ P.valuation (y j)) :
    ∑ i, y i ≠ 0 := by
  obtain ⟨i0, hi0Impl⟩ := hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => P.valuation (y i))
    ⟨i0, Finset.mem_univ _⟩
  have hyi : y i ≠ 0 := by
    intro h
    have := hi i0 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact hi0Impl ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hpos : 0 < P.valuation (y i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hyi)
  have hlt : P.valuation (∑ j ∈ Finset.univ.erase i, y j) < P.valuation (y i) := by
    apply Valuation.map_sum_lt _ hpos.ne'
    intro j hj
    rcases eq_or_ne (y j) 0 with h | h
    · rw [h, map_zero]; exact hpos
    · exact lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hd j i (Finset.ne_of_mem_erase hj) h hyi)
  intro h
  have e := Valuation.map_add_eq_of_lt_left P.valuation hlt
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), h, map_zero] at e
  exact hyi ((Valuation.zero_iff _).1 e.symm)

theorem iNeValuation_2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (x : Fin (finrank k⟮t⟯ L + 1) → L)
    (hx : ∀ i, x i ≠ 0) : ∃ i j, i ≠ j ∧ ∃ m n : ℕ,
      P.valuation (x i) * P.valuation t ^ m = P.valuation (x j) * P.valuation t ^ n := by
  by_contra hcon
  push Not at hcon
  set v := P.valuation with hvImpl
  have hli : LinearIndependent k⟮t⟯ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hNeInProof
    push Not at hNeInProof
    apply sumNeZero_13 P (fun i => (g i : L) * x i)
    · obtain ⟨i, hi⟩ := hNeInProof
      exact ⟨i, mul_ne_zero (by simpa using hi) (hx i)⟩
    · intro i j hij hyi hyjImpl heq
      have hgi : (g i : L) ≠ 0 := left_ne_zero_of_mul hyi
      have hgjImpl : (g j : L) ≠ 0 := left_ne_zero_of_mul hyjImpl
      obtain ⟨scaledDifferentialMinor, subringInProof_24, hi⟩ := valuationIdentity_173 P hk ht _ (g i).2 hgi
      obtain ⟨measurableGtMvPolynomial, matrixCons, hj⟩ := valuationIdentity_173 P hk ht _ (g j).2 hgjImpl
      rw [map_mul, map_mul] at heq
      apply hcon i j hij (subringInProof_24 + measurableGtMvPolynomial) (matrixCons + scaledDifferentialMinor)
      calc v (x i) * v t ^ (subringInProof_24 + measurableGtMvPolynomial)
          = v (x i) * (v (g i : L) * v t ^ scaledDifferentialMinor) * v t ^ measurableGtMvPolynomial := by rw [hi, pow_add, mul_assoc]
        _ = (v (g i : L) * v (x i)) * (v t ^ scaledDifferentialMinor * v t ^ measurableGtMvPolynomial) := by ac_rfl
        _ = (v (g j : L) * v (x j)) * (v t ^ scaledDifferentialMinor * v t ^ measurableGtMvPolynomial) := by rw [heq]
        _ = v (x j) * (v (g j : L) * v t ^ measurableGtMvPolynomial) * v t ^ scaledDifferentialMinor := by ac_rfl
        _ = v (x j) * v t ^ (matrixCons + scaledDifferentialMinor) := by rw [hj, pow_add, mul_assoc]
    · exact hg
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem powStrictBound_128 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (hSubMemIdeal_2 : γ ≤ 1) (ha : γ ≤ a) (hb1 : b < 1) {m n : ℕ} (hmn : m < n) :
    b * γ ^ n < a * γ ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hd : γ ^ (d + 1) ≤ γ := by
    calc γ ^ (d + 1) = γ ^ d * γ := pow_succ _ _
      _ ≤ 1 * γ := mul_le_mul_left (pow_le_one' hSubMemIdeal_2 d) γ
      _ = γ := one_mul γ
  have h1 : b * γ ^ (d + 1) < a := by
    calc b * γ ^ (d + 1) < 1 * γ ^ (d + 1) := mul_lt_mul_of_pos_right hb1 (pow_pos hγ _)
      _ = γ ^ (d + 1) := one_mul _
      _ ≤ a := hd.trans ha
  rw [show m + d + 1 = (d + 1) + m by omega, pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (pow_pos hγ m)

theorem aEqB_129 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (ha : γ ≤ a) (hb : γ ≤ b) (ha1Impl : a < 1) (hb1 : b < 1) {m n : ℕ}
    (h : a * γ ^ m = b * γ ^ n) : a = b := by
  have hSubMemIdeal_2 : γ ≤ 1 := ha.trans ha1Impl.le
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd h (ne_of_gt (powStrictBound_128 hγ hSubMemIdeal_2 ha hb1 hmn))
  · exact mul_right_cancel₀ (pow_ne_zero _ hγ.ne') h
  · exact absurd h (ne_of_lt (powStrictBound_128 hγ hSubMemIdeal_2 hb ha1Impl hmn))

theorem powLeC_3 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ c : Γ}
    (hγ : 0 < γ) (hSubMemIdeal_2 : γ ≤ 1) (hc : 0 < c) (hc1 : c < 1) {i j m n : ℕ} (hij : i < j)
    (h : c ^ i * γ ^ m = c ^ j * γ ^ n) : ∃ N : ℕ, γ ^ N ≤ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h' : γ ^ m = c ^ (d + 1) * γ ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero i hc.ne')
    rw [h, show i + d + 1 = i + (d + 1) by omega, pow_add, mul_assoc]
  have hle : γ ^ m ≤ c * γ ^ n := by
    rw [h']
    have hcd : c ^ (d + 1) ≤ c := by
      calc c ^ (d + 1) = c ^ d * c := pow_succ _ _
        _ ≤ 1 * c := mul_le_mul_left (pow_le_one' hc1.le d) c
        _ = c := one_mul c
    exact mul_le_mul_left hcd _
  rcases le_or_gt n m with hnm | hnm
  · refine ⟨m - n, ?_⟩
    have e : γ ^ m = γ ^ (m - n) * γ ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [e] at hle
    exact le_of_mul_le_mul_right hle (pow_pos hγ n)
  · exfalso
    have h1 : c * γ ^ n < γ ^ n := by
      calc c * γ ^ n < 1 * γ ^ n := mul_lt_mul_of_pos_right hc1 (pow_pos hγ n)
        _ = γ ^ n := one_mul _
    have h2 : γ ^ n ≤ γ ^ m := pow_le_pow_right_of_le_one' hSubMemIdeal_2 hnm.le
    exact absurd (hle.trans_lt h1) (not_lt.2 h2)

theorem valuationBound_143 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht0Impl : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (f : L) (rEqZero : f ≠ 0)
    (hf : P.valuation f < 1) : ∃ N : ℕ, P.valuation t ^ N ≤ P.valuation f := by
  obtain ⟨i, j, hij, m, n, h⟩ :=
    iNeValuation_2 P hk ht (fun i => f ^ (i : ℕ)) (fun i => pow_ne_zero _ rEqZero)
  simp only [map_pow] at h
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0Impl)
  have hc : 0 < P.valuation f := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 rEqZero)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · exact powLeC_3 hγ ht.le hc hf hlt h
  · exact powLeC_3 hγ ht.le hc hf hlt h.symm

theorem valueGroupEqValuation_8 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht0Impl : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] :
    {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have hspImpl : ∀ i : ℕ, ∃ f : L, P.valuation f = (e i : P.ValueGroup) := fun i => by
    obtain ⟨f, hf, -⟩ := (e i).2
    exact ⟨f, hf⟩
  choose f hf using hspImpl
  have hmem : ∀ i, P.valuation t ≤ P.valuation (f i) ∧ P.valuation (f i) < 1 := fun i => by
    obtain ⟨_, _, h1, h2⟩ := (e i).2
    rw [hf]
    exact ⟨h1, h2⟩
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0Impl)
  have hNeInProof : ∀ i, f i ≠ 0 := fun i =>
    (Valuation.ne_zero_iff _).1 (hγ.trans_le (hmem i).1).ne'
  obtain ⟨i, j, hij, m, n, h⟩ :=
    iNeValuation_2 P hk ht (fun i => f (i : ℕ)) (fun i => hNeInProof i)
  apply hij
  apply Fin.val_injective
  apply e.injective
  apply Subtype.ext
  rw [← hf, ← hf]
  exact aEqB_129 hγ (hmem i).1 (hmem j).1 (hmem i).2 (hmem j).2 h

theorem valuationBound_107 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hfin : {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite)
    (hValueNeZero : 0 < P.valuation π) (primrecSuccPolynomial : P.valuation π < 1) :
    ∃ M : ℕ, P.valuation π ^ M ≤ P.valuation t := by
  by_contra hcon
  push Not at hcon
  have hanti := pow_right_strictAnti₀ hValueNeZero primrecSuccPolynomial
  apply Set.infinite_range_of_injective (f := fun M : ℕ => P.valuation π ^ (M + 1))
    (hanti.injective.comp (add_left_injective 1))
  apply hfin.subset
  rintro _ ⟨M, rfl⟩
  refine ⟨π ^ (M + 1), map_pow _ _ _, (hcon _).le, ?_⟩
  have := hanti (Nat.succ_pos M)
  simpa using this

theorem valuationIdentity_154 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hValuationBound_3 : P.valuation t ≤ P.valuation π) (hValueNeZero : 0 < P.valuation π)
    (hmax : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π) (K : ℕ) :
    ∀ f : L, P.valuation π ^ K ≤ P.valuation f → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
  induction K with
  | zero =>
    intro f h1 h2
    rw [pow_zero] at h1
    exact absurd h2 (not_lt.2 h1)
  | succ K ih =>
    intro f hK hf1
    by_cases hfπ : P.valuation π ≤ P.valuation f
    · exact ⟨1, by rw [pow_one]; exact le_antisymm (hmax f (hValuationBound_3.trans hfπ) hf1) hfπ⟩
    · push Not at hfπ
      have hValuationDistinct_4 : π ≠ 0 := (Valuation.ne_zero_iff _).1 hValueNeZero.ne'
      obtain ⟨n, hn⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ hValueNeZero, ← pow_succ]; exact hK)
        (by rw [map_div₀, div_lt_one₀ hValueNeZero]; exact hfπ)
      refine ⟨n + 1, ?_⟩
      have e : f = f / π * π := (div_mul_cancel₀ f hValuationDistinct_4).symm
      rw [e, map_mul, hn, pow_succ]

theorem finiteDimensionalInProof_24 {k L : Type} [Field k] [Field L] [Algebra k L] (t0 : L)
    (ht0Impl : Transcendental k t0) (hfin : FiniteDimensional k⟮t0⟯ L) (t : L)
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  have : Algebra.IsAlgebraic k⟮t0⟯ L := Algebra.IsAlgebraic.of_finite k⟮t0⟯ L
  have halg : IsAlgebraic k⟮t⟯ t0 :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton ht0Impl ht
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let intermediateFieldRestrictScalars_2 := IntermediateField.restrictScalars k k⟮t⟯⟮t0⟯
  let intermediateFieldRestrictScalars := IntermediateField.restrictScalars k k⟮t0⟯⟮t⟯
  let : Algebra k⟮t⟯ intermediateFieldRestrictScalars_2 := k⟮t⟯⟮t0⟯.algebra
  let : Module k⟮t⟯ intermediateFieldRestrictScalars_2 := Algebra.toModule
  let : SMul k⟮t⟯ intermediateFieldRestrictScalars_2 := Algebra.toSMul
  let : Algebra k⟮t0⟯ intermediateFieldRestrictScalars := k⟮t0⟯⟮t⟯.algebra
  let : Module k⟮t0⟯ intermediateFieldRestrictScalars := Algebra.toModule
  let : SMul k⟮t0⟯ intermediateFieldRestrictScalars := Algebra.toSMul
  have : FiniteDimensional k⟮t⟯ intermediateFieldRestrictScalars_2 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional intermediateFieldRestrictScalars_2 L := by
    unfold intermediateFieldRestrictScalars_2
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮t0⟯ intermediateFieldRestrictScalars L := isScalarTower_mid' k⟮t0⟯⟮t⟯
    exact .right k⟮t0⟯ intermediateFieldRestrictScalars L
  have : IsScalarTower k⟮t⟯ intermediateFieldRestrictScalars_2 L := isScalarTower_mid' k⟮t⟯⟮t0⟯
  exact .trans k⟮t⟯ intermediateFieldRestrictScalars_2 L

theorem tNeValuation_2 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (g : K[X]) (X Y : F) (h : TranscendentalAevalCondition g X Y) (V : ValuationSubring F)
    (hV : ∀ c : K, algebraMap K F c ∈ V) (hNeInProof : V ≠ ⊤) :
    ∃ t : F, t ≠ 0 ∧ V.valuation t < 1 ∧ FiniteDimensional K⟮t⟯ F := by
  obtain ⟨s, hs⟩ : ∃ s : F, s ∉ V := by
    by_contra hcon
    push Not at hcon
    exact hNeInProof (top_unique fun x _ => hcon x)
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ V.zero_mem)
  have hlt : 1 < V.valuation s := by
    rw [← not_le, V.valuation_le_one_iff]
    exact hs
  have ht : Transcendental K s⁻¹ := by
    intro halg
    have hint : IsIntegral K s⁻¹ := halg.isIntegral
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K s⁻¹
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint))
    apply hs
    have e : s = algebraMap K F c⁻¹ := by rw [map_inv₀, hc, inv_inv]
    rw [e]
    exact hV _
  have hX : FiniteDimensional K⟮X⟯ F :=
    Module.finite_of_finrank_pos (by rw [h.2.2.2]; norm_num)
  refine ⟨s⁻¹, inv_ne_zero hs0, ?_, finiteDimensionalInProof_24 X h.1 hX s⁻¹ ht⟩
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hlt

theorem valuationEqOne_216 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (g : K[X]) (X Y : F) (h : TranscendentalAevalCondition g X Y) (V : ValuationSubring F)
    (hV : ∀ c : K, algebraMap K F c ∈ V) (hNeInProof : V ≠ ⊤) :
    ∃ π : F, π ≠ 0 ∧ V.valuation π < 1 ∧
      ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1 := by
  obtain ⟨t, ht0Impl, ht, hfin⟩ := tNeValuation_2 g X Y h V hV hNeInProof
  have hk : ∀ c : K, algebraMap K F c ∈ V := hV
  have hγ : 0 < V.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0Impl)
  obtain ⟨a, ⟨π, hMvPolynomial_3, hValuationBound_3, primrecSuccPolynomial⟩, hmax⟩ := Set.exists_max_image _ id
    (valueGroupEqValuation_8 V hk ht0Impl ht) ⟨V.valuation t, t, rfl, le_rfl, ht⟩
  subst hMvPolynomial_3
  have hValueNeZero : 0 < V.valuation π := hγ.trans_le hValuationBound_3
  have hmax' : ∀ f : F, V.valuation t ≤ V.valuation f → V.valuation f < 1 →
      V.valuation f ≤ V.valuation π := fun f h1 h2 => hmax _ ⟨f, rfl, h1, h2⟩
  obtain ⟨M, hM⟩ := valuationBound_107 V (valueGroupEqValuation_8 V hk ht0Impl ht) hValueNeZero primrecSuccPolynomial
  have hlowImpl : ∀ f : F, f ≠ 0 → V.valuation f < 1 →
      ∃ n : ℕ, V.valuation f = V.valuation π ^ n := by
    intro f rEqZero hf1
    obtain ⟨N, hN⟩ := valuationBound_143 V hk ht0Impl ht f rEqZero hf1
    apply valuationIdentity_154 V hValuationBound_3 hValueNeZero hmax' (M * N) f _ hf1
    calc V.valuation π ^ (M * N) = (V.valuation π ^ M) ^ N := pow_mul _ _ _
      _ ≤ V.valuation t ^ N := pow_le_pow_left' hM N
      _ ≤ V.valuation f := hN
  refine ⟨π, (Valuation.ne_zero_iff _).1 hValueNeZero.ne', primrecSuccPolynomial, ?_⟩
  intro f rEqZero
  rcases lt_trichotomy (V.valuation f) 1 with h | h | h
  · obtain ⟨n, hn⟩ := hlowImpl f rEqZero h
    refine ⟨-(n : ℤ), ?_⟩
    rw [map_mul, map_zpow₀, hn, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hValueNeZero.ne')]
  · exact ⟨0, by rw [zpow_zero, mul_one, h]⟩
  · have hf' : V.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, hn⟩ := hlowImpl f⁻¹ (inv_ne_zero rEqZero) hf'
    refine ⟨n, ?_⟩
    rw [map_inv₀] at hn
    rw [map_mul, map_zpow₀, zpow_natCast, ← hn, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 rEqZero)]

def toFunToLex_8 : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex ((0 : ℝ), n)
  map_zero' := rfl
  map_add' a b := by
    show ((0 : ℝ), a + b) = ((0 : ℝ), a) + ((0 : ℝ), b)
    simp

def withZeroMultiplicative_7 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex_8)

theorem withZeroEqMultiplicative_3 (k : ℤ) :
    withZeroMultiplicative_7 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem strictMonoInProof_4 : StrictMono withZeroMultiplicative_7 := by
  intro x y h
  rcases eq_or_ne y 0 with rfl | hy
  · exact absurd h (not_lt_zero)
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]; exact WithZero.zero_lt_coe _
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [WithZero.coe_lt_coe] at h
  simp only [withZeroMultiplicative_7, WithZero.map'_coe, WithZero.coe_lt_coe]
  show toLex ((0 : ℝ), Multiplicative.toAdd a) < toLex ((0 : ℝ), Multiplicative.toAdd b)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem monotoneInProof_66 : Monotone withZeroMultiplicative_7 := strictMonoInProof_4.monotone

theorem valueEqZero_897 (x : WithZero (Multiplicative ℤ)) : logLeNatAbs (withZeroMultiplicative_7 x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [logLeNatAbs]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  simp only [withZeroMultiplicative_7, WithZero.map'_coe]
  rw [logLeNatAbs, dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem primrecSuccIdentity_202 (k : ℤ) : primrecSucc (withZeroMultiplicative_7 (WithZero.exp k)) = -k := by
  rw [withZeroEqMultiplicative_3, primrecSucc, dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem iffMapOneStrictMono {x : WithZero (Multiplicative ℤ)} :
    withZeroMultiplicative_7 x ≤ 1 ↔ x ≤ 1 := by
  rw [← map_one withZeroMultiplicative_7]; exact strictMonoInProof_4.le_iff_le

def unfoldModel_2 {F : Type} [Field F] (V : ValuationSubring F) (π : F)
    (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) (a : F) : ℤ :=
  if h : a = 0 then 0 else Classical.choose (hu a h)

theorem valuationIdentity_127 {F : Type} [Field F] (V : ValuationSubring F) (π : F)
    (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) {a : F} (ha : a ≠ 0) :
    V.valuation a = V.valuation π ^ (-unfoldModel_2 V π hu a) := by
  have h := Classical.choose_spec (hu a ha)
  rw [map_mul, map_zpow₀] at h
  rw [unfoldModel_2, dite_eq_right ha, zpow_neg]
  exact eq_inv_of_mul_eq_one_left h

theorem valuationIff_66 {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hValueNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (i k : ℤ) :
    V.valuation π ^ i ≤ V.valuation π ^ k ↔ k ≤ i :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hValueNeZero)) hπ

theorem valuationIdentityValuationIffEq {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hValueNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1)
    {a : F} (ha : a ≠ 0) {k : ℤ} (hk : V.valuation a = V.valuation π ^ k) :
    unfoldModel_2 V π hu a = -k := by
  rw [valuationIdentity_127 V π hu ha] at hk
  have h1 := (valuationIff_66 V hValueNeZero hπ _ _).1 hk.le
  have h2 := (valuationIff_66 V hValueNeZero hπ _ _).1 hk.ge
  omega

theorem valuationIff_64 {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hValueNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    V.valuation a ≤ V.valuation b ↔ unfoldModel_2 V π hu a ≤ unfoldModel_2 V π hu b := by
  rw [valuationIdentity_127 V π hu ha, valuationIdentity_127 V π hu hb, valuationIff_66 V hValueNeZero hπ]
  exact neg_le_neg_iff

theorem valueEqZero_1258 {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hValueNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) :
    unfoldModel_2 V π hu 1 = 0 := by
  have h : V.valuation 1 = V.valuation π ^ (0 : ℤ) := by rw [map_one, zpow_zero]
  rw [valuationIdentityValuationIffEq V hValueNeZero hπ hu one_ne_zero h, neg_zero]

theorem mulEqAdd_153 {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hValueNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    unfoldModel_2 V π hu (a * b) = unfoldModel_2 V π hu a + unfoldModel_2 V π hu b := by
  have hg : V.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hValueNeZero
  have h : V.valuation (a * b) = V.valuation π ^
      (-unfoldModel_2 V π hu a + -unfoldModel_2 V π hu b) := by
    rw [map_mul, zpow_add₀ hg, ← valuationIdentity_127 V π hu ha, ← valuationIdentity_127 V π hu hb]
  rw [valuationIdentityValuationIffEq V hValueNeZero hπ hu (mul_ne_zero ha hb) h]
  omega

def withZeroMultiplicative_10 {F : Type} [Field F] (V : ValuationSubring F) (π : F)
    (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) (a : F) :
    WithZero (Multiplicative ℤ) :=
  if a = 0 then 0 else WithZero.exp (unfoldModel_2 V π hu a)

def valuationWithZero_2 {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hValueNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) :
    Valuation F (WithZero (Multiplicative ℤ)) where
  toFun := withZeroMultiplicative_10 V π hu
  map_zero' := by simp [withZeroMultiplicative_10]
  map_one' := by
    show withZeroMultiplicative_10 V π hu 1 = 1
    rw [withZeroMultiplicative_10, ite_eq_right one_ne_zero, valueEqZero_1258 V hValueNeZero hπ hu, WithZero.exp_zero]
  map_mul' a b := by
    show withZeroMultiplicative_10 V π hu (a * b) = withZeroMultiplicative_10 V π hu a * withZeroMultiplicative_10 V π hu b
    by_cases ha : a = 0
    · simp [withZeroMultiplicative_10, ha]
    by_cases hb : b = 0
    · simp [withZeroMultiplicative_10, hb]
    rw [withZeroMultiplicative_10, withZeroMultiplicative_10, withZeroMultiplicative_10, ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha,
      ite_eq_right hb, mulEqAdd_153 V hValueNeZero hπ hu ha hb, WithZero.exp_add]
  map_add_le_max' a b := by
    show withZeroMultiplicative_10 V π hu (a + b) ≤ max (withZeroMultiplicative_10 V π hu a) (withZeroMultiplicative_10 V π hu b)
    by_cases ha : a = 0
    · simp [withZeroMultiplicative_10, ha]
    by_cases hb : b = 0
    · simp [withZeroMultiplicative_10, hb]
    by_cases hab : a + b = 0
    · rw [withZeroMultiplicative_10, ite_eq_left hab]
      exact zero_le
    rw [withZeroMultiplicative_10, withZeroMultiplicative_10, withZeroMultiplicative_10, ite_eq_right ha, ite_eq_right hb, ite_eq_right hab]
    rcases le_max_iff.1 (V.valuation.map_add a b) with h | h
    · exact le_max_of_le_left
        (WithZero.exp_le_exp.2 ((valuationIff_64 V hValueNeZero hπ hu hab ha).1 h))
    · exact le_max_of_le_right
        (WithZero.exp_le_exp.2 ((valuationIff_64 V hValueNeZero hπ hu hab hb).1 h))

theorem unfoldModelEq {F : Type} [Field F] (V : ValuationSubring F) {π : F} (hValueNeZero : π ≠ 0)
    (hπ : V.valuation π < 1) (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1)
    (a : F) : valuationWithZero_2 V hValueNeZero hπ hu a = withZeroMultiplicative_10 V π hu a :=
  rfl

theorem placeIff_4 {K F : Type} [Field K] [Field F] [Algebra K F] (V : ValuationSubring F)
    (hV : ∀ c : K, algebraMap K F c ∈ V) (π : F) (hValueNeZero : π ≠ 0) (hπ : V.valuation π < 1)
    (hu : ∀ a : F, a ≠ 0 → ∃ n : ℤ, V.valuation (a * π ^ n) = 1) :
    ∃ u : Valuation F Γ, PlaceImpl K u ∧ ∀ a, u a ≤ 1 ↔ a ∈ V := by
  have app (x : F) : ((valuationWithZero_2 V hValueNeZero hπ hu).map ⟨withZeroMultiplicative_7, monotoneInProof_66⟩) x =
      withZeroMultiplicative_7 ((valuationWithZero_2 V hValueNeZero hπ hu) x) := rfl
  refine ⟨(valuationWithZero_2 V hValueNeZero hπ hu).map ⟨withZeroMultiplicative_7, monotoneInProof_66⟩,
    ⟨fun g => ?_, fun c => ?_⟩, fun a => ?_⟩
  · rw [app]
    exact valueEqZero_897 _
  · rw [app, unfoldModelEq]
    by_cases hc : algebraMap K F c = 0
    · rw [withZeroMultiplicative_10, ite_eq_left hc, map_zero, primrecSucc, dite_eq_left rfl]
    have hle : V.valuation (algebraMap K F c) ≤ 1 := (V.valuation_le_one_iff _).2 (hV c)
    have hinv : (V.valuation (algebraMap K F c))⁻¹ ≤ 1 := by
      rw [← map_inv₀, ← map_inv₀]
      exact (V.valuation_le_one_iff _).2 (hV c⁻¹)
    have hpos : 0 < V.valuation (algebraMap K F c) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
    have h1 : V.valuation (algebraMap K F c) = V.valuation π ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact le_antisymm hle ((inv_le_one₀ hpos).1 hinv)
    rw [withZeroMultiplicative_10, ite_eq_right hc, valuationIdentityValuationIffEq V hValueNeZero hπ hu hc h1, primrecSuccIdentity_202]
    simp
  · rw [app, iffMapOneStrictMono, unfoldModelEq,
      ← V.valuation_le_one_iff]
    by_cases ha : a = 0
    · simp [withZeroMultiplicative_10, ha]
    have h := valuationIff_64 V hValueNeZero hπ hu ha one_ne_zero
    rw [map_one, valueEqZero_1258 V hValueNeZero hπ hu] at h
    have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := WithZero.exp_zero.symm
    rw [withZeroMultiplicative_10, ite_eq_right ha, e0, WithZero.exp_le_exp, h]

theorem existsWeierstrassCurveIsElliptic {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    (g : K[X]) (hsq : Squarefree g) (hg : g.natDegree = 3) (X Y : F) (h : TranscendentalAevalCondition g X Y)
    (D : Derivation K F F) (hD : D X = 2 * Y) :
    ∃ (W : WeierstrassCurve K) (x y : F), W.IsElliptic ∧ SubringSubmoduleCondition_2 W D x y := by
  set a := g.coeff 3 with mvPowerSeriesSlice
  set b := g.coeff 2 with hcposInProof_3
  set c := g.coeff 1 with submoduleInProof_696
  set d := g.coeff 0 with hSubEqD
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have ha : a ≠ 0 := by
    rw [mvPowerSeriesSlice, ← hg]
    exact leadingCoeff_ne_zero.2 hg0
  have hgPImpl : g = C a * Polynomial.X ^ 3 + C b * Polynomial.X ^ 2 + C c * Polynomial.X + C d := by
    conv_lhs => rw [g.as_sum_range' 4 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
    ring
  let P : Cubic K := ⟨a, b, c, d⟩
  have boundedDegree_141 : P.toPoly = g := by
    rw [hgPImpl]
    rfl
  have hRootEqBy : (Cubic.map (RingHom.id K) P).roots.Nodup := by
    rw [Cubic.map_roots, Polynomial.map_id, boundedDegree_141]
    exact nodup_roots (PerfectField.separable_iff_squarefree.2 hsq)
  have hdisc : P.discr ≠ 0 :=
    (Cubic.discr_ne_zero_iff_roots_nodup (φ := RingHom.id K) ha
      (IsAlgClosed.splits _)).2 hRootEqBy
  let W : WeierstrassCurve K := ⟨0, b, 0, a * c, a ^ 2 * d⟩
  have hΔ : W.Δ = 16 * a ^ 2 * P.discr := by
    simp only [W, P, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, Cubic.discr]
    ring
  have hW : W.IsElliptic := by
    refine ⟨IsUnit.mk0 _ ?_⟩
    rw [hΔ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hdisc
  have hY : Y ^ 2 = algebraMap K F a * X ^ 3 + algebraMap K F b * X ^ 2 +
      algebraMap K F c * X + algebraMap K F d := by
    rw [h.2.2.1, hgPImpl]
    simp [aeval_def, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_X_pow]
  have haF : algebraMap K F a ≠ 0 := (octic_map_nonzero _).2 ha
  refine ⟨W, algebraMap K F a * X, algebraMap K F a * Y, hW, ?_, ?_, ?_, ?_⟩
  · simp only [W, map_zero, zero_mul, add_zero, map_mul, map_pow]
    linear_combination (algebraMap K F a) ^ 2 * hY
  · intro halg
    apply h.1
    have h1 : X = algebraMap K F a⁻¹ * (algebraMap K F a * X) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    rw [h1]
    exact (isAlgebraic_algebraMap _).mul halg
  · rw [eq_top_iff, ← h.2.1, adjoin_le_iff]
    have key : ∀ w : F, algebraMap K F a * w ∈ K⟮algebraMap K F a * X, algebraMap K F a * Y⟯ →
        w ∈ K⟮algebraMap K F a * X, algebraMap K F a * Y⟯ := by
      intro w hw
      have h2 := mul_mem (IntermediateField.algebraMap_mem _ a⁻¹) hw
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at h2
    intro z hz
    rcases hz with rfl | hz
    · exact key _ (subset_adjoin _ _ (by simp))
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact key _ (subset_adjoin _ _ (by simp))
  · simp only [W, map_zero, zero_mul, add_zero, Derivation.leibniz, Derivation.map_algebraMap,
      hD, smul_eq_mul]
    ring

theorem existsWeierstrassCurveExistsVariable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (hj : W.j = W'.j)
    (D : Derivation K F F) (x y : F) (h : SubringSubmoduleCondition_2 W D x y) :
    ∃ (κ : K) (x' y' : F), κ ≠ 0 ∧ SubringSubmoduleCondition_2 W' (κ • D) x' y' := by
  obtain ⟨C, rfl⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W W' hj
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : Kˣ) : K) = (C.u : K)⁻¹ := Units.val_inv_eq_inv_val _
  obtain ⟨x', hx⟩ : ∃ x' : F, x = algebraMap K F ((C.u : K) ^ 2) * x' + algebraMap K F C.r :=
    ⟨(x - algebraMap K F C.r) / algebraMap K F ((C.u : K) ^ 2), by
      have := (octic_map_nonzero (algebraMap K F)).2 (pow_ne_zero 2 hu)
      field_simp
      ring⟩
  obtain ⟨y', hy⟩ : ∃ y' : F, y = algebraMap K F ((C.u : K) ^ 3) * y' +
      algebraMap K F ((C.u : K) ^ 2 * C.s) * x' + algebraMap K F C.t :=
    ⟨(y - algebraMap K F ((C.u : K) ^ 2 * C.s) * x' - algebraMap K F C.t) /
      algebraMap K F ((C.u : K) ^ 3), by
      have := (octic_map_nonzero (algebraMap K F)).2 (pow_ne_zero 3 hu)
      field_simp
      ring⟩
  have hDx : D x = algebraMap K F ((C.u : K) ^ 2) * D x' := by
    rw [hx, D.map_add, D.map_algebraMap, add_zero, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  refine ⟨(C.u : K)⁻¹, x', y', inv_ne_zero hu, ⟨?_, ?_, ?_, ?_⟩⟩
  · have h1 := h.eq
    rw [hx, hy] at h1
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, hinv, map_mul, map_pow, map_inv₀, map_add, map_sub,
      map_ofNat] at h1 ⊢
    field_simp
    linear_combination h1
  · intro halg
    apply h.free
    rw [hx]
    exact ((isAlgebraic_algebraMap _).mul halg).add (isAlgebraic_algebraMap _)
  · rw [eq_top_iff, ← h.gen, IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · rw [hx]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_pair_left K x' y')) (IntermediateField.algebraMap_mem _ _)
    · rw [hy]
      exact add_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_pair_right K x' y')) (mul_mem
          (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_pair_left K x' y')))
        (IntermediateField.algebraMap_mem _ _)
  · have h2 := h.field
    rw [hDx, hx, hy] at h2
    rw [smul_apply, Algebra.smul_def]
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃, hinv,
      map_mul, map_pow, map_inv₀, map_add, map_ofNat] at h2 ⊢
    field_simp
    linear_combination h2

end unfoldModel

theorem unfoldModel : RegularModelCondition := by
  intro hA
  unfold ModelInProof AbsoluteValueCastCondition
  intro p _ k L _ _ _ _ e f t y hp3 hsq hdegImpl hD
  have coeffInProof_54 : (f.map e).natDegree = 3 := by rw [natDegree_map]; exact hdegImpl
  have hSqrtEqSqrtNonneg : Squarefree (f.map e) :=
    PerfectField.separable_iff_squarefree.1 ((PerfectField.separable_iff_squarefree.2 hsq).map)
  obtain ⟨F, _, _, X, Y, hF⟩ := Arithmetic.PadicValuationGraphs.unfoldModel.existsRatFuncAlgebraMap (PadicAlgCl p) (f.map e) coeffInProof_54
  obtain ⟨j, hjc, hjtImpl, hjy⟩ := Arithmetic.PadicValuationGraphs.unfoldModel.algebraMapIdentity_316 e f t y X Y hD hF
  obtain ⟨E, hEt, hValueEqZero_43⟩ := Arithmetic.PadicValuationGraphs.unfoldModel.aevalIdentity_646 f t y hD
  obtain ⟨D0Impl, hArithmeticUnfoldModel, hArithmeticUnfoldModel_2⟩ := Arithmetic.PadicValuationGraphs.unfoldModel.aevalIdentity_646 (f.map e) X Y hF
  have hcomm : ∀ g, D0Impl (j g) = j (E g) := by
    refine Arithmetic.PadicValuationGraphs.unfoldModel.intermediateFieldCarrierEq e j hjc t y hD.2.1 E D0Impl ?_ ?_
    · rw [hjtImpl, hArithmeticUnfoldModel, hEt, map_mul, map_ofNat, hjy]
    · rw [hjy, hArithmeticUnfoldModel_2, hValueEqZero_43, Arithmetic.PadicValuationGraphs.unfoldModel.aevalIdentity_56 e j hjc, hjtImpl, derivative_map]
  obtain ⟨W, x1, y1Impl, hW, hdiscInProof_2⟩ :=
    Arithmetic.PadicValuationGraphs.unfoldModel.existsWeierstrassCurveIsElliptic (f.map e) hSqrtEqSqrtNonneg coeffInProof_54 X Y hF D0Impl hArithmeticUnfoldModel
  obtain ⟨α, hT, hα⟩ := hA p W.j hp3
  have memComplSingletonIff_3 : α ^ 3 - 27 ≠ 0 := by
    intro h0
    have h3 : α ^ 3 = 27 := sub_eq_zero.1 h0
    rw [h0, mul_zero, h3] at hα
    norm_num at hα
  have hW' : (Arithmetic.PadicValuationGraphs.unfoldModel.weierstrassCurve_3 α).IsElliptic :=
    ⟨by rw [Arithmetic.PadicValuationGraphs.unfoldModel.weierstrassCurveEqPow_17]; exact memComplSingletonIff_3.isUnit⟩
  have hjj : W.j = (Arithmetic.PadicValuationGraphs.unfoldModel.weierstrassCurve_3 α).j := by
    apply mul_right_cancel₀ memComplSingletonIff_3
    rw [hα, ← Arithmetic.PadicValuationGraphs.unfoldModel.weierstrassCurveEqPow_17, Arithmetic.PadicValuationGraphs.unfoldModel.mulEqPow_90,
      Arithmetic.PadicValuationGraphs.unfoldModel.weierstrassCurveEqPow_15]
    ring
  obtain ⟨κ, x, y', hκ, hBoxConditionGtAlgebraMap⟩ :=
    Arithmetic.PadicValuationGraphs.unfoldModel.existsWeierstrassCurveExistsVariable W (Arithmetic.PadicValuationGraphs.unfoldModel.weierstrassCurve_3 α) hjj D0Impl x1 y1Impl hdiscInProof_2
  refine ⟨F, inferInstance, inferInstance, κ • D0Impl, j, κ, E,
    ⟨α, x, y', hT, Arithmetic.PadicValuationGraphs.unfoldModel.weierstrassCurveMapZero hBoxConditionGtAlgebraMap⟩, hjc, hκ, ?_, ?_⟩
  · intro g
    rw [smul_apply, hcomm, Algebra.smul_def]
  · intro O hO
    have hLdNonneg := Arithmetic.PadicValuationGraphs.unfoldModel.gEqZero_14 e f t y X Y hD hF j hjc hjtImpl hjy
    obtain ⟨V, hVK, hVdisj⟩ := Arithmetic.PadicValuationGraphs.unfoldModel.algebraMapIff_41 e j hjc O
      (Arithmetic.PadicValuationGraphs.unfoldModel.algebraMapNeOne e j hjc hLdNonneg O hO.1)
    obtain ⟨g, hg⟩ := Arithmetic.PadicValuationGraphs.unfoldModel.overNotMemW hO hD.1
    have hNeInProof : V ≠ ⊤ := by
      intro hV
      apply hg
      rw [← hVdisj, hV]
      exact ValuationSubring.mem_top _
    obtain ⟨π, hValueNeZero, primrecSuccPolynomial, hVMembership_2⟩ :=
      Arithmetic.PadicValuationGraphs.unfoldModel.valuationEqOne_216 (f.map e) X Y hF V hVK hNeInProof
    obtain ⟨u, hu, huV⟩ := Arithmetic.PadicValuationGraphs.unfoldModel.placeIff_4 V hVK π hValueNeZero primrecSuccPolynomial hVMembership_2
    exact ⟨u, hu, fun g => (huV (j g)).trans (hVdisj g)⟩

end Arithmetic.PadicValuationGraphs
end
end

/- Source module PadicValuationGraphs.PadicAlgClNonemptySupportIff -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace sigmaAnd

def mk (a : ℝ) (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def E (x : Γ) (s : ℝ) : ℝ := logLeNatAbs x + primrecSucc x * s

lemma valueNeZero_152 (a : ℝ) (n : ℤ) : mk a n ≠ 0 := WithZero.coe_ne_zero

lemma multiplicativeEqR (a : ℝ) (n : ℤ) : logLeNatAbs (mk a n) = a := by
  simp [logLeNatAbs, mk]

lemma primrecSuccIdentity_3 (a : ℝ) (n : ℤ) : primrecSucc (mk a n) = n := by
  simp [primrecSucc, mk]

lemma multiplicativeIdentity {x : Γ} (hx : x ≠ 0) : x = mk (logLeNatAbs x) (primrecSucc x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [logLeNatAbs, primrecSucc, mk, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  congr 1

lemma mulEqAdd_5 (a b : ℝ) (n m : ℤ) : mk a n * mk b m = mk (a + b) (n + m) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rfl

lemma iffWithZeroCoeLeCoe {a b : ℝ} {n m : ℤ} : mk a n ≤ mk b m ↔ a < b ∨ (a = b ∧ m ≤ n) := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex,
    neg_le_neg_iff]

lemma toLexIff {a b : ℝ} {n m : ℤ} : mk a n < mk b m ↔ a < b ∨ (a = b ∧ m < n) := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex,
    neg_lt_neg_iff]

lemma valuationEq : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl


lemma mulBoundInProof_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, mulEqAdd_5, multiplicativeEqR, multiplicativeEqR, multiplicativeEqR]

lemma primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, mulEqAdd_5, primrecSuccIdentity_3, primrecSuccIdentity_3, primrecSuccIdentity_3]

lemma mulEqAdd_151 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) : E (x * y) s = E x s + E y s := by
  simp only [E, mulBoundInProof_5 hx hy, primrecSuccIdentity hx hy]; push_cast; ring

lemma invEqOfMulEqOneRightEq (a : ℝ) (n : ℤ) : (mk a n)⁻¹ = mk (-a) (-n) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [mulEqAdd_5, valuationEq]; simp

lemma subIdentity_67 {x : Γ} (hx : x ≠ 0) (s : ℝ) : E x⁻¹ s = - E x s := by
  rw [multiplicativeIdentity hx, invEqOfMulEqOneRightEq]; simp only [E, multiplicativeEqR, primrecSuccIdentity_3]; push_cast; ring

lemma iffUnfoldNegLeNegIff_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : primrecSucc x = primrecSucc y) : x ≤ y ↔ logLeNatAbs x ≤ logLeNatAbs y := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, iffWithZeroCoeLeCoe, multiplicativeEqR, multiplicativeEqR, h]
  constructor
  · rintro (h | ⟨h, -⟩) <;> linarith
  · intro h'; rcases h'.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩

lemma iffNotLe_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : primrecSucc x = primrecSucc y) : x < y ↔ logLeNatAbs x < logLeNatAbs y := by
  rw [← not_le, ← not_le, iffUnfoldNegLeNegIff_2 hy hx h.symm]

lemma iffSigmaAnd {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : primrecSucc x = primrecSucc y) : x = y ↔ logLeNatAbs x = logLeNatAbs y := by
  constructor
  · rintro rfl; rfl
  · intro h'; rw [multiplicativeIdentity hx, multiplicativeIdentity hy, h, h']

lemma nhdsWithinIio {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), E x s < E y s := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, toLexIff] at h
  rcases h with h | ⟨h1, h2⟩
  · have hc : Filter.Tendsto (fun s : ℝ => (logLeNatAbs y - logLeNatAbs x) + ((primrecSucc y : ℝ) - primrecSucc x) * s)
        (nhds 0) (nhds ((logLeNatAbs y - logLeNatAbs x) + ((primrecSucc y : ℝ) - primrecSucc x) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    have := hc.eventually_const_lt
      (show (0 : ℝ) < logLeNatAbs y - logLeNatAbs x + ((primrecSucc y : ℝ) - primrecSucc x) * 0 by simp; linarith)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    simp only [E]; linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp only [E, h1]
    have : ((primrecSucc x : ℝ) - primrecSucc y) * s < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr h2) hs
    nlinarith

lemma logInvEq {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = - logLeNatAbs x := by
  rw [multiplicativeIdentity hx, invEqOfMulEqOneRightEq, multiplicativeEqR, multiplicativeEqR]

lemma primrecSuccIdentity_4 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = - primrecSucc x := by
  rw [multiplicativeIdentity hx, invEqOfMulEqOneRightEq, primrecSuccIdentity_3, primrecSuccIdentity_3]

lemma primrecSuccIdentity_2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => rw [pow_zero, valuationEq, primrecSuccIdentity_3]; simp
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ hx) hx, ih]; push_cast; ring

def Val {p : ℕ} [Fact p.Prime] (γ : Γ) : Prop :=
  ∃ t : PadicAlgCl p, t ≠ 0 ∧ logLeNatAbs γ = Real.log ‖t‖

section
variable {p : ℕ} [Fact p.Prime]

lemma valInProof_15 {t : PadicAlgCl p} (ht : t ≠ 0) : Val (p := p) (mk (Real.log ‖t‖) 0) :=
  ⟨t, ht, multiplicativeEqR _ _⟩

lemma valuationEqOne : Val (p := p) 1 := ⟨1, one_ne_zero, by rw [valuationEq, multiplicativeEqR]; simp⟩

lemma algebraMapInProof_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Val (p := p) x) (h2 : Val (p := p) y) :
    Val (p := p) (x * y) := by
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := h2
  refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
  rw [mulBoundInProof_5 hx hy, e, e', norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ht')]

lemma eqOrNeInvZeroEq {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) : Val (p := p) x⁻¹ := by
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [logInvEq hx, e, norm_inv, Real.log_inv]⟩

lemma valuationEqUnder {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) (n : ℕ) : Val (p := p) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact valuationEqOne
  | succ n ih => rw [pow_succ]; exact algebraMapInProof_2 (pow_ne_zero _ hx) hx ih h1

lemma valSup (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → Γ) (h : ∀ n ∈ s, Val (p := p) (f n)) :
    Val (p := p) (s.sup f) := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs f
  rw [e]; exact h i hi

end

section
variable {p : ℕ} [Fact p.Prime]

lemma padicAlgClPos : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma padicAlgClLtOne : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_lt_one_of_one_lt₀ h1

lemma rLtNorm_2 (r : ℝ) (hr : r < 1) :
    ∃ σ : PadicAlgCl p, r < ‖σ‖ ∧ ‖σ‖ < 1 := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨p, lt_of_le_of_lt h0 padicAlgClPos, padicAlgClLtOne⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (padicAlgClPos (p := p)) hr
  have inlInr : N ≠ 0 := by
    rintro rfl; simp at hN; linarith [padicAlgClLtOne (p := p)]
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero inlInr)
  have hn : ‖σ‖ ^ N = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hσ]
  refine ⟨σ, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (norm_nonneg σ) h N
    linarith
  · by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := N) h
    linarith [padicAlgClLtOne (p := p)]

variable (p) in
def filterPadicAlgCl : Filter (PadicAlgCl p) := Filter.comap (fun σ => ‖σ‖) (nhdsWithin 1 (Set.Iio 1))

instance : (filterPadicAlgCl p).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨σ, h1, h2⟩ := rLtNorm_2 (p := p) r hr
  exact ⟨σ, hsub ⟨h1, h2⟩⟩

lemma normStrictBound_20 {c : PadicAlgCl p} (hc : ‖c‖ < 1) : ∀ᶠ σ in filterPadicAlgCl p, ‖c‖ < ‖σ‖ ∧ ‖σ‖ < 1 :=
  Filter.Eventually.comap (Ioo_mem_nhdsLT hc) _

lemma filterGtLog : Filter.Tendsto (fun σ : PadicAlgCl p => Real.log ‖σ‖) (filterPadicAlgCl p)
    (nhdsWithin 0 (Set.Iio 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.comp (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
  · filter_upwards [normStrictBound_20 (c := (0 : PadicAlgCl p)) (by simp)] with σ hσ
    simp only [norm_zero] at hσ
    exact Real.log_neg hσ.1 hσ.2

lemma iffMinpolyRootSet (P : PadicAlgCl p → Prop) (h : ∀ᶠ σ in filterPadicAlgCl p, P σ) :
    ∃ r < 1, ∀ σ, r < ‖σ‖ → ‖σ‖ < 1 → P σ := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r, hr, hsubImpl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  exact ⟨r, hr, fun σ h1 h2 => hsub (hsubImpl ⟨h1, h2⟩)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}

def idealMembership (b : Bool) (c σ : PadicAlgCl p) : PadicAlgCl p := if b then σ else c / σ

def evalEqZero_3 (H : submoduleInProof_22 D z c) (b : Bool) (σ : PadicAlgCl p) : Valuation F Γ := H.v 0 (idealMembership b c σ)

def twoNeZeroSub (b : Bool) (c : PadicAlgCl p) : Γ := if b then mk 0 1 else mk (Real.log ‖c‖) (-1)

lemma idealMembership_29 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) : IntegralIdentityLogCondition c 0 (idealMembership b c σ) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · cases b
    · exact div_ne_zero (hb rfl) hσ
    · exact hσ
  · cases b
    · simp only [idealMembership, Bool.false_eq_true, ite_false, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hσ)).mpr h1
    · exact h2
  · cases b
    · have hc : 0 < ‖c‖ := norm_pos_iff.mpr (hb rfl)
      simp only [idealMembership, Bool.false_eq_true, ite_false, norm_div, norm_zero]
      rw [lt_max_iff]; right
      rw [lt_div_iff₀ (norm_pos_iff.mpr hσ)]
      nlinarith
    · simp only [idealMembership, ite_true, norm_zero]
      exact lt_max_of_lt_right h1

lemma logIdentity_217 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖) :
    Real.log ‖idealMembership b c σ‖ = E (twoNeZeroSub b c) (Real.log ‖σ‖) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  cases b
  · simp only [idealMembership, twoNeZeroSub, Bool.false_eq_true, ite_false, norm_div, E, multiplicativeEqR, primrecSuccIdentity_3]
    rw [Real.log_div (norm_ne_zero_iff.mpr (hb rfl)) (norm_ne_zero_iff.mpr hσ)]
    push_cast; ring
  · simp [idealMembership, twoNeZeroSub, E, multiplicativeEqR, primrecSuccIdentity_3]

lemma aevalXSupportXEq (H : submoduleInProof_22 D z c) {ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c 0 ρ) : H.v 0 ρ z = H.v 0 ρ ((algebraMap (PadicAlgCl p) F) ρ) := by
  have h := H.algebraicIndependentIdentity 0 ρ hA X
  simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
    sub_zero] at h
  have hρ : H.v 0 ρ ((algebraMap (PadicAlgCl p) F) ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hA.2.1)
  rw [map_div₀, div_eq_one_iff_eq hρ] at h
  exact h

lemma aevalEqSupport_22 (H : submoduleInProof_22 D z c) {ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c 0 ρ) (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) = P.support.sup fun n => H.v 0 ρ ((algebraMap (PadicAlgCl p) F) (P.coeff n) * z ^ n) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hLamBound_4 : ((algebraMap (PadicAlgCl p) F) ρ) ≠ 0 := (octic_map_nonzero _).mpr hρ
  have h := H.algebraicIndependentIdentity 0 ρ hA (P.comp (C ρ * X))
  have e1 : aeval ((z - (algebraMap (PadicAlgCl p) F) 0) / (algebraMap (PadicAlgCl p) F) ρ) (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]; congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have e2 : (P.comp (C ρ * X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, hρ]
  rw [e1, e2] at h
  rw [h]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, aevalXSupportXEq H hA]

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

variable (b) in
def ValuationSubringAbsoluteValueData (g : F) (γ : Γ) : Prop :=
  g ≠ 0 ∧ γ ≠ 0 ∧ ∀ᶠ σ in filterPadicAlgCl p, logLeNatAbs (evalEqZero_3 H b σ g) = E γ (Real.log ‖σ‖)

include H hb in
lemma subIff_20 : ∀ᶠ σ in filterPadicAlgCl p, IntegralIdentityLogCondition c 0 (idealMembership b c σ) ∧ ‖c‖ < ‖σ‖ := by
  filter_upwards [normStrictBound_20 H.thin] with σ hσ
  exact ⟨idealMembership_29 hb hσ.1 hσ.2, hσ.1⟩

lemma valueNeZero_360 {σ : PadicAlgCl p} {g : F} (hg : g ≠ 0) : evalEqZero_3 H b σ g ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hg

lemma primrecSuccEqZero_30 (σ : PadicAlgCl p) (g : F) : primrecSucc (evalEqZero_3 H b σ g) = 0 := H.real _ _ g

lemma filterUpwardsEventuallyLt {g h : F} {γ γ' : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (hh : ValuationSubringAbsoluteValueData H b h γ')
    (hlt : γ < γ') : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ g < evalEqZero_3 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2, filterGtLog.eventually (nhdsWithinIio hg.2.1 hh.2.1 hlt)]
    with σ h1 h2 h3
  rw [iffNotLe_2 (valueNeZero_360 H hg.1) (valueNeZero_360 H hh.1) (by rw [primrecSuccEqZero_30, primrecSuccEqZero_30]), h1, h2]
  exact h3

lemma filterUpwardsEq {g h : F} {γ : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (hh : ValuationSubringAbsoluteValueData H b h γ) :
    ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ g = evalEqZero_3 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [iffSigmaAnd (valueNeZero_360 H hg.1) (valueNeZero_360 H hh.1) (by rw [primrecSuccEqZero_30, primrecSuccEqZero_30]), h1, h2]

lemma ltOrEqMonoLe {g h : F} {γ γ' : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (hh : ValuationSubringAbsoluteValueData H b h γ')
    (hle : γ ≤ γ') : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ g ≤ evalEqZero_3 H b σ h := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (filterUpwardsEventuallyLt H hg hh hlt).mono fun _ h => h.le
  · exact (filterUpwardsEq H hg hh).mono fun _ h => h.le

lemma ltTrichotomyAbsurdEq {g : F} {γ γ' : Γ} (h1 : ValuationSubringAbsoluteValueData H b g γ) (h2 : ValuationSubringAbsoluteValueData H b g γ') :
    γ = γ' := by
  rcases lt_trichotomy γ γ' with h | h | h
  · obtain ⟨σ, hσ⟩ := (filterUpwardsEventuallyLt H h1 h2 h).exists; exact absurd hσ (lt_irrefl _)
  · exact h
  · obtain ⟨σ, hσ⟩ := (filterUpwardsEventuallyLt H h2 h1 h).exists; exact absurd hσ (lt_irrefl _)

lemma logInProof_142 {t : PadicAlgCl p} (ht : t ≠ 0) :
    ValuationSubringAbsoluteValueData H b ((algebraMap (PadicAlgCl p) F) t) (mk (Real.log ‖t‖) 0) := by
  refine ⟨(octic_map_nonzero _).mpr ht, valueNeZero_152 _ _, Filter.Eventually.of_forall fun σ => ?_⟩
  simp only [evalEqZero_3, H.norm, E, multiplicativeEqR, primrecSuccIdentity_3]; simp

include hb in
lemma keyLog_2 : ValuationSubringAbsoluteValueData H b z (twoNeZeroSub b c) := by
  have key : ∀ᶠ σ in filterPadicAlgCl p, logLeNatAbs (evalEqZero_3 H b σ z) = E (twoNeZeroSub b c) (Real.log ‖σ‖) := by
    filter_upwards [subIff_20 H hb] with σ hσ
    simp only [evalEqZero_3]; rw [aevalXSupportXEq H hσ.1, H.norm, logIdentity_217 hb hσ.2]
  refine ⟨?_, by unfold twoNeZeroSub; split <;> exact valueNeZero_152 _ _, key⟩
  rintro rfl
  obtain ⟨σ, hσ⟩ := (subIff_20 H hb).exists
  have := aevalXSupportXEq H hσ.1
  rw [map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hσ.1.2.1) this.symm

lemma mulNeZeroFilterUpwards {g h : F} {γ γ' : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (hh : ValuationSubringAbsoluteValueData H b h γ') :
    ValuationSubringAbsoluteValueData H b (g * h) (γ * γ') := by
  refine ⟨mul_ne_zero hg.1 hh.1, mul_ne_zero hg.2.1 hh.2.1, ?_⟩
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [map_mul, mulBoundInProof_5 (valueNeZero_360 H hg.1) (valueNeZero_360 H hh.1), h1, h2, mulEqAdd_151 hg.2.1 hh.2.1]

lemma invNeZeroFilterUpwards {g : F} {γ : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) : ValuationSubringAbsoluteValueData H b g⁻¹ γ⁻¹ := by
  refine ⟨inv_ne_zero hg.1, inv_ne_zero hg.2.1, ?_⟩
  filter_upwards [hg.2.2] with σ h1
  rw [map_inv₀, logInvEq (valueNeZero_360 H hg.1), h1, subIdentity_67 hg.2.1]

lemma oneNeZeroFilter : ValuationSubringAbsoluteValueData H b 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, Filter.Eventually.of_forall fun σ => ?_⟩
  rw [map_one, valuationEq]; simp [E, multiplicativeEqR, primrecSuccIdentity_3]

lemma powZeroSucc_2 {g : F} {γ : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (n : ℕ) : ValuationSubringAbsoluteValueData H b (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact oneNeZeroFilter H
  | succ n ih => simp only [pow_succ]; exact mulNeZeroFilterUpwards H ih hg

lemma supInProof_5 {x : F} (s : Finset ℕ) (hs : s.Nonempty) (y : ℕ → F) (γ : ℕ → Γ)
    (hy : ∀ n ∈ s, ValuationSubringAbsoluteValueData H b (y n) (γ n))
    (hx : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x = s.sup fun n => evalEqZero_3 H b σ (y n)) :
    ValuationSubringAbsoluteValueData H b x (s.sup γ) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s γ hs
  have hsup : s.sup γ = γ m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  have logHeightLeFinrank : ∀ᶠ σ in filterPadicAlgCl p, ∀ n ∈ s, evalEqZero_3 H b σ (y n) ≤ evalEqZero_3 H b σ (y m) :=
    (Filter.eventually_all_finset s).mpr fun n hn =>
      ltOrEqMonoLe H (hy n hn) (hy m hm) (hmax n hn)
  have hxm : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x = evalEqZero_3 H b σ (y m) := by
    filter_upwards [hx, logHeightLeFinrank] with σ h1 h2
    rw [h1]
    exact le_antisymm (Finset.sup_le h2) (Finset.le_sup (f := fun n => evalEqZero_3 H b σ (y n)) hm)
  rw [hsup]
  refine ⟨?_, (hy m hm).2.1, ?_⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := hxm.exists
    rw [map_zero] at hσ
    exact valueNeZero_360 H (hy m hm).1 hσ.symm
  · filter_upwards [hxm, (hy m hm).2.2] with σ h1 h2
    rw [h1, h2]

lemma valInProof_34 (hb : b = false → c ≠ 0) : Val (p := p) (twoNeZeroSub b c) := by
  cases b
  · exact ⟨c, hb rfl, by simp [twoNeZeroSub, multiplicativeEqR]⟩
  · exact ⟨1, one_ne_zero, by simp [twoNeZeroSub, multiplicativeEqR]⟩

lemma valueNeZero_400 : twoNeZeroSub b c ≠ 0 := by unfold twoNeZeroSub; split <;> exact valueNeZero_152 _ _

def subringInProof_22 (b : Bool) (c : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : Γ :=
  P.support.sup fun n => mk (Real.log ‖P.coeff n‖) 0 * twoNeZeroSub b c ^ n

include hb in
lemma aevalSubring {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : ValuationSubringAbsoluteValueData H b (aeval z P) (subringInProof_22 b c P) := by
  refine supInProof_5 H P.support (nonempty_support_iff.mpr hP) (fun n => (algebraMap (PadicAlgCl p) F) (P.coeff n) * z ^ n) _
    (fun n hn => mulNeZeroFilterUpwards H (logInProof_142 H (Polynomial.mem_support_iff.mp hn))
      (powZeroSucc_2 H (keyLog_2 H hb) n)) ?_
  filter_upwards [subIff_20 H hb] with σ hσ
  exact aevalEqSupport_22 H hσ.1 P

include hb in
lemma valInProof_22 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : Val (p := p) (subringInProof_22 b c P) :=
  valSup _ (nonempty_support_iff.mpr hP) _ fun n hn =>
    algebraMapInProof_2 (valueNeZero_152 _ _) (pow_ne_zero _ valueNeZero_400)
      (valInProof_15 (Polynomial.mem_support_iff.mp hn)) (valuationEqUnder valueNeZero_400 (valInProof_34 hb) n)

include hb in
lemma existsVal_4 {g : F} (hg : g ≠ 0) : ∃ γ, ValuationSubringAbsoluteValueData H b g γ ∧ Val (p := p) γ := by
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨hValueNonneg_29, algebraMapInProof_146⟩ := (subIff_20 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ algebraMapInProof_146.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ algebraMapInProof_146.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hP : P ≠ 0 := by rintro rfl; simp at hPz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with starProjectionInProof
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hu : ValuationSubringAbsoluteValueData H b u 1 := by
    refine ⟨hu0, one_ne_zero, ?_⟩
    filter_upwards [subIff_20 H hb] with σ hσ
    have h := h1 0 _ hσ.1
    have e : u = (u - 1) + 1 := by ring
    have h' : evalEqZero_3 H b σ u = 1 := by
      simp only [evalEqZero_3]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
    rw [h', valuationEq]; simp [E, multiplicativeEqR, primrecSuccIdentity_3]
  have hg' : g = u * aeval z P * (aeval z Q)⁻¹ := by
    rw [starProjectionInProof]; field_simp
  refine ⟨1 * subringInProof_22 b c P * (subringInProof_22 b c Q)⁻¹, ?_, ?_⟩
  · rw [hg']
    exact mulNeZeroFilterUpwards H (mulNeZeroFilterUpwards H hu (aevalSubring H hb hP)) (invNeZeroFilterUpwards H (aevalSubring H hb hQ))
  · have hP0 := (aevalSubring H hb hP).2.1
    have hAevalGtElim := (aevalSubring H hb hQ).2.1
    exact algebraMapInProof_2 (mul_ne_zero one_ne_zero hP0) (inv_ne_zero hAevalGtElim)
      (algebraMapInProof_2 one_ne_zero hP0 valuationEqOne (valInProof_22 hb hP)) (eqOrNeInvZeroEq hAevalGtElim (valInProof_22 hb hQ))

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

variable (b) in
def wfDvdMonoidComap (g : F) : Γ := if h : ∃ γ, ValuationSubringAbsoluteValueData H b g γ then h.choose else 0

include hb in
lemma existsValDiteTrue {g : F} (hg : g ≠ 0) : ValuationSubringAbsoluteValueData H b g (wfDvdMonoidComap H b g) := by
  have h : ∃ γ, ValuationSubringAbsoluteValueData H b g γ := let ⟨γ, h, _⟩ := existsVal_4 H hb hg; ⟨γ, h⟩
  simp only [wfDvdMonoidComap, h, dite_true]; exact h.choose_spec

lemma subfieldEqAevalIdentity : wfDvdMonoidComap H b 0 = 0 := by
  have : ¬ ∃ γ, ValuationSubringAbsoluteValueData H b 0 γ := fun ⟨_, h⟩ => h.1 rfl
  simp only [wfDvdMonoidComap, this, dite_false]

include hb in
lemma sigmaAndEq {g : F} {γ : Γ} (h : ValuationSubringAbsoluteValueData H b g γ) : wfDvdMonoidComap H b g = γ :=
  ltTrichotomyAbsurdEq H (existsValDiteTrue H hb h.1) h

include hb in
lemma zeroLeMapZeroLe {x y : F} (h : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x ≤ evalEqZero_3 H b σ y) :
    wfDvdMonoidComap H b x ≤ wfDvdMonoidComap H b y := by
  by_cases hx : x = 0
  · rw [hx, subfieldEqAevalIdentity]; exact zero_le
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero, le_zero_iff] at hσ
    exact absurd hσ (valueNeZero_360 H hx)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (filterUpwardsEventuallyLt H (existsValDiteTrue H hb hy) (existsValDiteTrue H hb hx) hc)).exists
  exact absurd h1 (not_le.mpr h2)

include hb in
lemma mapZeroAbsurdLt_4 {x y : F} (h : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x < evalEqZero_3 H b σ y) :
    wfDvdMonoidComap H b x < wfDvdMonoidComap H b y := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero] at hσ
    exact absurd hσ not_lt_zero
  by_cases hx : x = 0
  · rw [hx, subfieldEqAevalIdentity]; exact zero_lt_iff.mpr (existsValDiteTrue H hb hy).2.1
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (ltOrEqMonoLe H (existsValDiteTrue H hb hy) (existsValDiteTrue H hb hx) hc)).exists
  exact absurd h1 (not_lt.mpr h2)

include hb in
lemma filterEventuallyLe {x y : F} (h : wfDvdMonoidComap H b x ≤ wfDvdMonoidComap H b y) :
    ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x ≤ evalEqZero_3 H b σ y := by
  by_cases hx : x = 0
  · subst hx; exact Filter.Eventually.of_forall fun σ => by rw [map_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy; rw [subfieldEqAevalIdentity, le_zero_iff] at h; exact absurd h (existsValDiteTrue H hb hx).2.1
  exact ltOrEqMonoLe H (existsValDiteTrue H hb hx) (existsValDiteTrue H hb hy) h

variable (b) in
include hb in
def sigmaInProof : Valuation F Γ where
  toFun := wfDvdMonoidComap H b
  map_zero' := subfieldEqAevalIdentity H
  map_one' := sigmaAndEq H hb (oneNeZeroFilter H)
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg, subfieldEqAevalIdentity]
    by_cases hh : h = 0
    · simp [hh, subfieldEqAevalIdentity]
    exact sigmaAndEq H hb (mulNeZeroFilterUpwards H (existsValDiteTrue H hb hg) (existsValDiteTrue H hb hh))
  map_add_le_max' g h := by
    rcases le_total (wfDvdMonoidComap H b g) (wfDvdMonoidComap H b h) with hgh | hgh
    · refine le_trans (zeroLeMapZeroLe H hb ?_) (le_max_right _ _)
      filter_upwards [filterEventuallyLe H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le hσ le_rfl)
    · refine le_trans (zeroLeMapZeroLe H hb ?_) (le_max_left _ _)
      filter_upwards [filterEventuallyLe H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le le_rfl hσ)

lemma sigmaIdentity_5 (g : F) : sigmaInProof H b hb g = wfDvdMonoidComap H b g := rfl

lemma sigmaEqLog {t : PadicAlgCl p} (ht : t ≠ 0) : sigmaInProof H b hb ((algebraMap (PadicAlgCl p) F) t) = mk (Real.log ‖t‖) 0 :=
  sigmaAndEq H hb (logInProof_142 H ht)

lemma sigmaIdentity_4 : sigmaInProof H b hb z = twoNeZeroSub b c := sigmaAndEq H hb (keyLog_2 H hb)

lemma sigmaEqSupport {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    sigmaInProof H b hb (aeval z P) = P.support.sup fun n => sigmaInProof H b hb ((algebraMap (PadicAlgCl p) F) (P.coeff n)) * sigmaInProof H b hb z ^ n := by
  rw [sigmaIdentity_5, sigmaAndEq H hb (aevalSubring H hb hP), subringInProof_22]
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [sigmaEqLog H hb (Polynomial.mem_support_iff.mp hn), sigmaIdentity_4]

lemma primrecSuccNeZero_2 : primrecSucc (twoNeZeroSub b c) ≠ 0 := by
  unfold twoNeZeroSub; split <;> simp [primrecSuccIdentity_3]

lemma sigmaStrictBound {P Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0)
    (hle : sigmaInProof H b hb (aeval z P) ≤ sigmaInProof H b hb (aeval z Q)) :
    ∃ t, sigmaInProof H b hb (aeval z P - (algebraMap (PadicAlgCl p) F) t * aeval z Q) < sigmaInProof H b hb (aeval z Q) := by
  set W := sigmaInProof H b hb with hW
  have hAevalEqZeroLtIff : W (aeval z Q) ≠ 0 := by
    rw [hW, sigmaIdentity_5, sigmaAndEq H hb (aevalSubring H hb hQ)]; exact (aevalSubring H hb hQ).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt⟩
  have hz : W z ≠ 0 := by rw [hW, sigmaIdentity_4]; exact valueNeZero_400
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Q.support
    (fun n => W ((algebraMap (PadicAlgCl p) F) (Q.coeff n)) * W z ^ n) (nonempty_support_iff.mpr hQ)
  have hQj : W (aeval z Q) = W ((algebraMap (PadicAlgCl p) F) (Q.coeff j)) * W z ^ j := by
    rw [hW, sigmaEqSupport H hb hQ]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun n => W ((algebraMap (PadicAlgCl p) F) (Q.coeff n)) * W z ^ n) hj)
  have depBound_2 : ∀ R : (PadicAlgCl p)[X], ∀ n,
      W ((algebraMap (PadicAlgCl p) F) (R.coeff n)) * W z ^ n ≤ W (aeval z R) := by
    intro R n
    by_cases hn : R.coeff n = 0
    · rw [hn, map_zero, map_zero, zero_mul]; exact zero_le
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [hW, sigmaEqSupport H hb hR]
    exact Finset.le_sup (f := fun n => W ((algebraMap (PadicAlgCl p) F) (R.coeff n)) * W z ^ n)
      (Polynomial.mem_support_iff.mpr hn)
  have hCoeffNePolynomial : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hpos : ∀ n : ℕ, 0 < W z ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hz)
  have hQc : 0 < W ((algebraMap (PadicAlgCl p) F) (Q.coeff j)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hCoeffNePolynomial))
  set t := P.coeff j / Q.coeff j with adicAbvAddLeMax_2
  have ht : W ((algebraMap (PadicAlgCl p) F) t) ≤ 1 := by
    have h1 := depBound_2 P j
    rw [heq, hQj, mul_le_mul_iff_left₀ (hpos j)] at h1
    have e : (algebraMap (PadicAlgCl p) F) (P.coeff j) = (algebraMap (PadicAlgCl p) F) t * (algebraMap (PadicAlgCl p) F) (Q.coeff j) := by
      rw [← map_mul, adicAbvAddLeMax_2, div_mul_cancel₀ _ hCoeffNePolynomial]
    rw [e, map_mul] at h1
    have h2 : W ((algebraMap (PadicAlgCl p) F) t) * W ((algebraMap (PadicAlgCl p) F) (Q.coeff j)) ≤ 1 * W ((algebraMap (PadicAlgCl p) F) (Q.coeff j)) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ hQc).mp h2
  set R := P - C t * Q with maxInProof_118
  have toExtInProof_20 : aeval z R = aeval z P - (algebraMap (PadicAlgCl p) F) t * aeval z Q := by
    simp [maxInProof_118, map_sub, map_mul, aeval_C]
  refine ⟨t, ?_⟩
  rw [← toExtInProof_20]
  by_cases hR0Impl : R = 0
  · rw [hR0Impl, map_zero, map_zero]; exact zero_lt_iff.mpr hAevalEqZeroLtIff
  have htermImpl : ∀ n ∈ R.support, W ((algebraMap (PadicAlgCl p) F) (R.coeff n)) * W z ^ n < W (aeval z Q) := by
    intro n hn
    have hn' : R.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have hcoefImpl : (algebraMap (PadicAlgCl p) F) (R.coeff n) = (algebraMap (PadicAlgCl p) F) (P.coeff n) - (algebraMap (PadicAlgCl p) F) t * (algebraMap (PadicAlgCl p) F) (Q.coeff n) := by
      rw [maxInProof_118, coeff_sub, coeff_C_mul, map_sub, map_mul]
    have hnj : n ≠ j := by
      rintro rfl; apply hn'
      rw [maxInProof_118, coeff_sub, coeff_C_mul, adicAbvAddLeMax_2, div_mul_cancel₀ _ hCoeffNePolynomial, sub_self]
    have hA : W ((algebraMap (PadicAlgCl p) F) (P.coeff n)) * W z ^ n ≤ W (aeval z Q) := heq ▸ depBound_2 P n
    have hB : W ((algebraMap (PadicAlgCl p) F) t * (algebraMap (PadicAlgCl p) F) (Q.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [map_mul, mul_assoc]; exact le_trans (mul_le_of_le_one_left' ht) (depBound_2 Q n)
    have hle' : W ((algebraMap (PadicAlgCl p) F) (R.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [hcoefImpl]
      rcases le_total (W ((algebraMap (PadicAlgCl p) F) (P.coeff n))) (W ((algebraMap (PadicAlgCl p) F) t * (algebraMap (PadicAlgCl p) F) (Q.coeff n))) with h | h
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le h le_rfl))) hB
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le le_rfl h))) hA
    refine lt_of_le_of_ne hle' fun h => hnj ?_
    have hc0 : W ((algebraMap (PadicAlgCl p) F) (R.coeff n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((octic_map_nonzero _).mpr hn')
    have subgroupZMod_3 := congrArg primrecSucc h
    rw [hQj, primrecSuccIdentity hc0 (pow_ne_zero _ hz), primrecSuccIdentity hQc.ne' (pow_ne_zero _ hz),
      primrecSuccIdentity_2 hz, primrecSuccIdentity_2 hz, hW, sigmaEqLog H hb hn', sigmaEqLog H hb hCoeffNePolynomial, primrecSuccIdentity_3, primrecSuccIdentity_3,
      sigmaIdentity_4] at subgroupZMod_3
    have := primrecSuccNeZero_2 (b := b) (c := c)
    simp only [zero_add] at subgroupZMod_3
    exact_mod_cast mul_right_cancel₀ this subgroupZMod_3
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup R.support (nonempty_support_iff.mpr hR0Impl)
    (fun n => W ((algebraMap (PadicAlgCl p) F) (R.coeff n)) * W z ^ n)
  rw [hW, sigmaEqSupport H hb hR0Impl, ← hW, e]
  exact htermImpl m hm

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

lemma sigmaBound {x y : F} (h : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x ≤ evalEqZero_3 H b σ y) :
    sigmaInProof H b hb x ≤ sigmaInProof H b hb y := zeroLeMapZeroLe H hb h

lemma sigmaAndLe {x y : F} (h : sigmaInProof H b hb x ≤ sigmaInProof H b hb y) :
    ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x ≤ evalEqZero_3 H b σ y := filterEventuallyLe H hb h

lemma injectiveGt (g : F) (hg1 : sigmaInProof H b hb g ≤ 1) : ∃ t, sigmaInProof H b hb (g - (algebraMap (PadicAlgCl p) F) t) < 1 := by
  set W := sigmaInProof H b hb with hW
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero, sub_zero, map_zero]; exact zero_lt_one' Γ⟩
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨hValueNonneg_29, algebraMapInProof_146⟩ := (subIff_20 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ algebraMapInProof_146.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ algebraMapInProof_146.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with starProjectionInProof
  have hu1 : W (u - 1) < 1 := by
    have := mapZeroAbsurdLt_4 H hb (x := u - 1) (y := 1)
      (by filter_upwards [subIff_20 H hb] with σ hσ; rw [map_one]; exact h1 0 _ hσ.1)
    exact lt_of_lt_of_eq this (sigmaAndEq H hb (oneNeZeroFilter H))
  have hu : W u = 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hg' : g = u * (aeval z P / aeval z Q) := by rw [starProjectionInProof]; field_simp
  have hPQ : W (aeval z P / aeval z Q) ≤ 1 := by rwa [hg', map_mul, hu, one_mul] at hg1
  have hAevalEqZeroLtIff : 0 < W (aeval z Q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hQz)
  have hle : W (aeval z P) ≤ W (aeval z Q) := by
    rw [map_div₀] at hPQ
    have := (mul_le_mul_iff_left₀ hAevalEqZeroLtIff).mpr hPQ
    rwa [div_mul_cancel₀ _ hAevalEqZeroLtIff.ne', one_mul] at this
  obtain ⟨t, ht⟩ := sigmaStrictBound H hb hQ hle
  refine ⟨t, ?_⟩
  have e : g - (algebraMap (PadicAlgCl p) F) t = (u - 1) * (aeval z P / aeval z Q) +
      (aeval z P - (algebraMap (PadicAlgCl p) F) t * aeval z Q) * (aeval z Q)⁻¹ := by
    rw [hg']; field_simp; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ) hu1
  · rw [map_mul, map_inv₀, mul_inv_lt_iff₀ hAevalEqZeroLtIff, one_mul]; exact ht

end

end sigmaAnd


theorem sigmaAnd : RestrictIsOpenBaseSecData := by
  intro p _ F _ _ D l z c H b hb
  refine ⟨sigmaAnd.sigmaInProof H.tosubmoduleInProof_22 b hb, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, hP⟩ := sigmaAnd.iffMinpolyRootSet _
      ((sigmaAnd.existsValDiteTrue H.tosubmoduleInProof_22 hb hg).2.2.and (sigmaAnd.subIff_20 H.tosubmoduleInProof_22 hb))
    refine ⟨r, hr, fun ρ hA hRStrictBound_2 => ?_⟩
    have hCBound_4 : ‖c‖ < ‖ρ‖ := by
      have := hA.2.2.2; rwa [norm_zero, max_eq_right (norm_nonneg ρ)] at this
    have kInProof : ρ ≠ 0 := hA.2.1
    have hσ1 : ‖if b then ρ else c / ρ‖ < 1 := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr kInProof)).mpr hCBound_4
      · exact hA.2.2.1
    have e : sigmaAnd.idealMembership b c (if b then ρ else c / ρ) = ρ := by
      cases b
      · simp [sigmaAnd.idealMembership, div_div_cancel₀ (hb rfl)]
      · simp [sigmaAnd.idealMembership]
    have h := (hP _ hRStrictBound_2 hσ1).1
    simp only [sigmaAnd.evalEqZero_3, e] at h
    rw [h]; rfl
  · have hap : ∀ᶠ σ in sigmaAnd.filterPadicAlgCl p,
        IsHomogeneousSubalgebraCondition p (sigmaAnd.evalEqZero_3 H.tosubmoduleInProof_22 b σ) (H.δ 0) := by
      filter_upwards [sigmaAnd.subIff_20 H.tosubmoduleInProof_22 hb] with σ hσ
      exact H.ap 0 _ hσ.1
    refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
    · rcases le_total (sigmaAnd.sigmaInProof H.tosubmoduleInProof_22 b hb g) (sigmaAnd.sigmaInProof H.tosubmoduleInProof_22 b hb h)
        with hgh | hgh
      · rw [max_eq_right hgh, ← map_mul]
        refine sigmaAnd.sigmaBound H.tosubmoduleInProof_22 hb ?_
        filter_upwards [hap, sigmaAnd.sigmaAndLe H.tosubmoduleInProof_22 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_right hσ, ← map_mul] at this
      · rw [max_eq_left hgh, ← map_mul]
        refine sigmaAnd.sigmaBound H.tosubmoduleInProof_22 hb ?_
        filter_upwards [hap, sigmaAnd.sigmaAndLe H.tosubmoduleInProof_22 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_left hσ, ← map_mul] at this
    · rw [← map_mul, ← map_mul]
      refine sigmaAnd.sigmaBound H.tosubmoduleInProof_22 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.mul g h
      rwa [← map_mul, ← map_mul] at this
    · rw [← map_mul]
      refine sigmaAnd.sigmaBound H.tosubmoduleInProof_22 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.prime
      rwa [← map_mul] at this
  · intro g
    by_cases hg : g = 0
    · refine ⟨0, ?_, by simp [hg]⟩
      rw [hg, map_zero]; simp [logLeNatAbs]
    · obtain ⟨γ, hγ, t, ht, e⟩ := sigmaAnd.existsVal_4 H.tosubmoduleInProof_22 hb hg
      refine ⟨t, ?_, by simp [ht, hg]⟩
      rw [sigmaAnd.sigmaIdentity_5, sigmaAnd.sigmaAndEq H.tosubmoduleInProof_22 hb hγ, e]
  · exact fun g hg => sigmaAnd.injectiveGt H.tosubmoduleInProof_22 hb g hg

end Arithmetic.PadicValuationGraphs
end
end

/- Source module PadicValuationGraphs.PadicAlgClNatDegree -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace padicAlgClNatDegree

theorem mEqProd {p : ℕ} [Fact p.Prime] (m : Multiset (PadicAlgCl p))
    (h : ∀ x ∈ m, ‖x‖ < 1) : m = 0 ∨ ‖m.prod‖ < 1 := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    right
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, norm_mul]
    rcases ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)) with hs | hs
    · simpa [hs] using ha
    · calc ‖a‖ * ‖s.prod‖ ≤ ‖a‖ * 1 :=
            mul_le_mul_of_nonneg_left hs.le (norm_nonneg a)
        _ < 1 := by simpa using ha

theorem padicAlgClEqOne_7 {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) : ‖(729 : PadicAlgCl p)‖ = 1 := by
  have h : (729 : PadicAlgCl p) = (((729 : ℕ) : ℚ_[p]) : PadicAlgCl p) := by
    rw [map_natCast]; norm_num
  rw [h, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  have h3 : Nat.Coprime p 3 := (Nat.coprime_primes (Fact.out) Nat.prime_three).2 hp
  have h6Impl := Nat.Coprime.pow_right 6 h3
  norm_num at h6Impl
  exact h6Impl

end padicAlgClNatDegree

theorem padicAlgClNatDegree : PrimePadicAlgClCondition_2 := by
  intro p _ j hp
  set Q : (PadicAlgCl p)[X] := (X + C 27) * (X + C 3) ^ 3 - C j * X with hQ
  have hdegImpl : Q.natDegree = 4 := by rw [hQ]; compute_degree!
  have hmonImpl : Q.Monic := by rw [hQ]; monicity!
  have splitsMinpoly : Q.Splits := IsAlgClosed.splits Q
  have h0 := splitsMinpoly.coeff_zero_eq_prod_roots_of_monic hmonImpl
  have hc : Q.coeff 0 = 729 := by
    rw [coeff_zero_eq_eval_zero, hQ]; simp; norm_num
  have hn : ‖Q.roots.prod‖ = 1 := by
    have := congrArg norm h0
    rw [hc, padicAlgClNatDegree.padicAlgClEqOne_7 hp, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul] at this
    exact this.symm
  obtain ⟨γ, minConditionMatrix, hγ⟩ : ∃ γ ∈ Q.roots, 1 ≤ ‖γ‖ := by
    by_contra hcon
    push Not at hcon
    rcases padicAlgClNatDegree.mEqProd Q.roots hcon with h | h
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q (by
        rw [degree_eq_natDegree hmonImpl.ne_zero, hdegImpl]; decide)
      have hm := (mem_roots hmonImpl.ne_zero).2 hx
      rw [h] at hm
      simp at hm
    · linarith
  have heq : (γ + 27) * (γ + 3) ^ 3 - j * γ = 0 := by
    have := (mem_roots hmonImpl.ne_zero).1 minConditionMatrix
    simpa [hQ] using this
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (γ + 27) (by norm_num : 0 < 3)
  refine ⟨α, ?_, ?_⟩
  · have h3 : ‖α ^ 3 - 27‖ = ‖γ‖ := by rw [hα, add_sub_cancel_right]
    by_cases hα1 : 1 < ‖α‖
    · exact Or.inr hα1
    · push Not at hα1
      refine Or.inl ⟨hα1, le_antisymm ?_ (h3 ▸ hγ)⟩
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hα1
      · rw [norm_neg]; simpa using IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
  · rw [hα]; linear_combination (-1 : PadicAlgCl p) * heq

end Arithmetic.PadicValuationGraphs
end
end

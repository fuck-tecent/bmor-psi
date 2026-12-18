import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlreadFourTerm.Bounds.AuxiliaryPolynomial1

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M39045 · PolynomialValueRadicals.Submodule -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w123870
theorem w833426 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} (hP: v932501 n c f Φ L x y): w835462 n f x y ∧ w360380 n x y := by
  obtain ⟨hde, hdn, S, cf, hS, hy⟩ := w649439 hP
  have hL5: f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
  have hf: f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hL5
  exact ⟨w820156 x y _ hde hdn hP.field.2.1 hf S cf hS hy,
    w014680 x y _ hde hdn S cf hS hy⟩
theorem w899222 {L: Type} [Field L] [Algebra ℂ L] [Algebra (Polynomial ℂ) L] {x y: L}
    (halg: ∀ g: (Polynomial ℂ), algebraMap (Polynomial ℂ) L g = Polynomial.aeval x g)
    (hx: Transcendental ℂ x) (hxy: ℂ⟮x, y⟯ = ⊤) (hy: IsAlgebraic ℂ⟮x⟯ y) :
    IsDedekindDomain (integralClosure (Polynomial ℂ) L) ∧
      IsFractionRing (integralClosure (Polynomial ℂ) L) L := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let _: Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  let e' : RatFunc ℂ ≃ₐ[(Polynomial ℂ)] ℂ⟮x⟯ :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e.toRingHom (EquivLike.bijective e))
      (fun g => rfl)
  have: IsFractionRing (Polynomial ℂ) ℂ⟮x⟯ := IsLocalization.isLocalization_of_algEquiv _ e'
  have: IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L := IsScalarTower.of_algebraMap_eq (fun g => by
    rw [halg, RingHom.algebraMap_toAlgebra]
    show Polynomial.aeval x g = ((e (algebraMap (Polynomial ℂ) (RatFunc ℂ) g): ℂ⟮x⟯): L)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp)
  have: FiniteDimensional ℂ⟮x⟯ L := by
    have h1: FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
    have h2: ℂ⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz: z ∈ ℂ⟮x, y⟯ := hxy ▸ trivial
      have hle: ℂ⟮x, y⟯ ≤ (ℂ⟮x⟯⟮y⟯).restrictScalars ℂ := by
        rw [adjoin_le_iff]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact IntermediateField.algebraMap_mem (ℂ⟮x⟯⟮y⟯) ⟨x, mem_adjoin_simple_self ℂ x⟩
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact mem_adjoin_simple_self _ _
      exact (mem_restrictScalars ℂ).mp (hle hz)
    rw [h2] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := ℂ⟮x⟯) (E := L)).toLinearEquiv
  exact ⟨integralClosure.isDedekindDomain (Polynomial ℂ) ℂ⟮x⟯ L,
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) ℂ⟮x⟯ L _⟩
theorem w156938 {L: Type} [Field L] [Algebra ℂ L] {x y: L} {P: MvPolynomial (Fin 2) ℂ}
    (hx: Transcendental ℂ x) (hP: P ≠ 0) (h0: MvPolynomial.aeval ![x, y] P = 0) :
    IsAlgebraic ℂ⟮x⟯ y := by
  let hL52: ℂ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℂ x⟩
  let ρ: MvPolynomial (Fin 2) ℂ →+* Polynomial (ℂ⟮x⟯) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C hL52, Polynomial.X]
  have key: ∀ (t: L) (Q: MvPolynomial (Fin 2) ℂ),
      Polynomial.eval₂ (algebraMap ℂ⟮x⟯ L) t (ρ Q) =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, t] Q := by
    intro t Q
    have h := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℂ⟮x⟯ L) t)
      (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C hL52, Polynomial.X] Q
    rw [Polynomial.coe_eval₂RingHom] at h
    refine h.trans ?_
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      fin_cases i <;> simp [hL52]
  refine ⟨ρ P, ?_, ?_⟩
  · intro hQ
    apply hP
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let pr: (Polynomial ℂ) := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)] P
    have e1: Polynomial.aeval x pr =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, algebraMap ℂ L (v 1)] P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.aeval x).toRingHom Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    have h1: Polynomial.aeval x pr = 0 := by
      rw [e1, ← key, hQ, Polynomial.eval₂_zero]
    have h2: pr = 0 := by
      by_contra hL0
      exact hx ⟨pr, hL0, h1⟩
    have e2: Polynomial.eval (v 0) pr = MvPolynomial.eval v P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (v 0)) Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      show _ = MvPolynomial.eval₂ (RingHom.id ℂ) v P
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    rw [← e2, h2, Polynomial.eval_zero]
  · rw [Polynomial.aeval_def, key, ← MvPolynomial.aeval_def]
    exact h0
theorem w684399 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} {T: Finset (Valuation L Γ)} (hP: v932501 n c f Φ L x y) (hT: w591434 f x T): w698872 f x T := by
  intro u w hu hw m hL56
  let alg: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx: Transcendental ℂ x := hP.field.2.1
  obtain ⟨hL203, w257526⟩ :=
    w899222 (L := L) (y := y) (fun g => rfl) hx hP.field.2.2.1
      (w156938 hx hP.w403806.1.ne_zero hP.field.2.2.2.1)
  have hfx: Polynomial.aeval x f =
      algebraMap (Polynomial ℂ) L (f.map (algebraMap ℤ ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ x f).symm
  have hfint: w098652 x (Polynomial.aeval x f) := by
    rw [hfx]
    exact isIntegral_algebraMap
  by_cases hu0: u = 0
  · exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [hu0]⟩
  let U: integralClosure (Polynomial ℂ) L := ⟨u, hu⟩
  let W: integralClosure (Polynomial ℂ) L := ⟨w, hw⟩
  let G: integralClosure (Polynomial ℂ) L := ⟨_, hfint⟩
  have hL53: U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hL63: G ≠ 0 := by
    intro h
    have h0: Polynomial.aeval x f = 0 := congrArg Subtype.val h
    have hL5: f ≠ 0 := by
      rintro rfl
      have hs := hP.cover.1.1
      rw [Polynomial.map_zero] at hs
      exact Polynomial.not_separable_zero hs
    have hm0: f.map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr hL5
    exact hx ⟨_, hm0, (Polynomial.aeval_map_algebraMap ℂ x f).trans h0⟩
  obtain ⟨b, c, hbc⟩ := w496061 hL53 (pow_ne_zero m hL63) (w := W) (fun P w282145 => by
    have hL136: G ∈ P.asIdeal := P.isPrime.mem_of_pow_mem m w282145
    obtain ⟨hlg, ⟨t, ht⟩, hL23, hlt, -⟩ := w533778 (L := L) P
    have hL19: w236138 L P ∈ T := by
      refine (hT _).mpr ⟨⟨hlg, fun q => ?_⟩, ⟨t, ht⟩, hlt G hL136⟩
      rcases eq_or_ne q 0 with rfl | hq
      · rw [map_zero, map_zero]
        simp [primrecSucc]
      have hL185: w098652 x (algebraMap ℂ L q) := by
        rw [← Polynomial.aeval_C x q]
        exact isIntegral_algebraMap
      have hL166: w098652 x (algebraMap ℂ L q⁻¹) := by
        rw [← Polynomial.aeval_C x q⁻¹]
        exact isIntegral_algebraMap
      let Q: integralClosure (Polynomial ℂ) L := ⟨_, hL185⟩
      let Q' : integralClosure (Polynomial ℂ) L := ⟨_, hL166⟩
      have hL45: Q*Q' = 1 := by
        apply Subtype.ext
        change algebraMap ℂ L q*algebraMap ℂ L q⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      have hL27: Q ≠ 0 := fun h => by
        rw [h, zero_mul] at hL45
        exact zero_ne_one hL45
      have h1 := hL23 Q hL27
      change primrecSucc (w236138 L P (algebraMap ℂ L q)) = _ at h1
      rw [h1, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd ?_
      rw [Ideal.dvd_span_singleton]
      exact fun h => P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.of_mul_eq_one _ hL45))
    rcases hL56 _ hL19 with h | ⟨hw0, hwu⟩ | hfu
    · exact absurd h hu0
    · have hL87: W ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      refine Or.inl ⟨hL87, ?_⟩
      have e1 := hL23 W hL87
      have e2 := hL23 U hL53
      change primrecSucc (w236138 L P w) = _ at e1
      change primrecSucc (w236138 L P u) = _ at e2
      rw [e1, e2] at hwu
      exact_mod_cast hwu
    · refine Or.inr ?_
      have e1 := hL23 G hL63
      have e2 := hL23 U hL53
      change primrecSucc (w236138 L P (Polynomial.aeval x f)) = _ at e1
      change primrecSucc (w236138 L P u) = _ at e2
      rw [e1, e2] at hfu
      rw [← Ideal.span_singleton_pow, FiniteMultiplicity.multiplicity_pow P.prime
        (FiniteMultiplicity.of_prime_left P.prime (by simpa using hL63))]
      exact_mod_cast hfu)
  refine ⟨b, c, b.2, c.2, ?_⟩
  have h := congrArg Subtype.val hbc
  simpa using h
theorem w042014 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (q: ℂ) (hq: q ≠ 0): v (algebraMap ℂ L q) = 1 :=
  ((w025021 w573381.1).2.2.2.2.2.1 _ ((map_ne_zero (algebraMap ℂ L)).mpr hq)).mpr (w573381.2 q)
theorem w792548 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (q: ℂ): v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq: q = 0
  · simp [hq]
  · exact (w042014 w573381 q hq).le
theorem w135173 {L: Type} [Field L] [Algebra ℂ L] (f: Polynomial ℤ) (x: L) :
    Polynomial.aeval x f = ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _
theorem w004799 {L: Type} [Field L] [Algebra ℂ L] (f: Polynomial ℤ) (x: L) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
theorem w882751 {f: Polynomial ℤ} (hf: (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have h := hf.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at h
theorem w405757 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {v: Valuation L Γ} (hf: (f.map (Int.castRingHom ℂ)).Separable) (w573381: PlaceImpl ℂ v)
    (hfx: v (Polynomial.aeval x f) < 1) (e: L) (he: w098652 x e): v e ≤ 1 := by
  classical
  have hq := w792548 w573381
  have hx: v x ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hfq: f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
    have key := w753764 v ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)) x
      (fun i => by rw [Polynomial.coeff_map]; exact hq _)
      (by
        rw [Polynomial.leadingCoeff_map]
        exact w042014 w573381 _ (Polynomial.leadingCoeff_ne_zero.mpr hfq)) hcon
    rw [← w135173] at key
    have h1: (1: Γ) ≤ v x^((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).natDegree :=
      one_le_pow_of_one_le' hcon.le _
    rw [← key] at h1
    exact absurd hfx (not_lt.mpr h1)
  have hP: ∀ P: Polynomial ℂ, v (Polynomial.aeval x P) ≤ 1 := by
    intro P
    rw [Polynomial.aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hq _) (pow_le_one' hx _)
  obtain ⟨p, hL57, hpe⟩ := he
  have hL130: Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 := hpe
  by_contra hcon
  rw [not_le] at hcon
  have key := w753764 v (p.map (Polynomial.aeval x).toRingHom) e
    (fun i => by rw [Polynomial.coeff_map]; exact hP _)
    (by rw [(hL57.map _).leadingCoeff, map_one]) hcon
  rw [← Polynomial.eval₂_eq_eval_map, hL130, map_zero] at key
  exact (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hcon))) key.symm
theorem w436977 {L: Type} [Field L] [Algebra ℂ L] {x: L} (hx: Transcendental ℂ x)
    {c: Polynomial ℂ} (hc: c ≠ 0): Polynomial.aeval x c ≠ 0 :=
  fun h => hc (transcendental_iff.mp hx c h)
theorem w518009 {L: Type} [Field L] [Algebra ℂ L] {x: L} {v: Valuation L Γ}
    (hx: Transcendental ℂ x) (w573381: PlaceImpl ℂ v) {a b: Polynomial ℂ} (ha: a ≠ 0) (hb: b ≠ 0) :
    primrecSucc (v (Polynomial.aeval x (a*b))) =
      primrecSucc (v (Polynomial.aeval x a))+primrecSucc (v (Polynomial.aeval x b)) := by
  rw [map_mul]
  exact (w025021 w573381.1).2.1 _ _ (w436977 hx ha) (w436977 hx hb)
theorem w722055 {L: Type} [Field L] [Algebra ℂ L] {x: L} {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {c: Polynomial ℂ} (hc: IsUnit c): primrecSucc (v (Polynomial.aeval x c)) = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hc
  rw [Polynomial.aeval_C]
  exact w573381.2 r
theorem w205316 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {v: Valuation L Γ} (hf: (f.map (Int.castRingHom ℂ)).Separable) (w573381: PlaceImpl ℂ v)
    (hfx: v (Polynomial.aeval x f) < 1) (q: Polynomial ℂ): v (Polynomial.aeval x q) ≤ 1 :=
  w405757 hf w573381 hfx (Polynomial.aeval x q)
    (@isIntegral_algebraMap (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra q)
theorem w883631 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {v: Valuation L Γ} (hf: (f.map (Int.castRingHom ℂ)).Separable) (w573381: PlaceImpl ℂ v)
    (hfx: v (Polynomial.aeval x f) < 1) {a b: Polynomial ℂ} (hab: IsCoprime a b)
    (ha: 0 < primrecSucc (v (Polynomial.aeval x a))): primrecSucc (v (Polynomial.aeval x b)) ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨u, w, h⟩ := hab
  have hA := w025021 w573381.1
  have hL0: ∀ q: Polynomial ℂ, 0 < primrecSucc (v (Polynomial.aeval x q)) →
      Polynomial.aeval x q ≠ 0 := by
    intro q hq h0
    rw [h0, map_zero, w646587] at hq
    exact lt_irrefl 0 hq
  have key: ∀ q r: Polynomial ℂ, 0 < primrecSucc (v (Polynomial.aeval x q)) →
      v (Polynomial.aeval x (r*q)) < 1 := by
    intro q r hq
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w205316 hf w573381 hfx r))
      ((hA.2.2.2.2.1 _ (hL0 q hq)).mpr hq)
  have h1 := Valuation.map_add_lt v (key a u ha) (key b w hb)
  have h2: Polynomial.aeval x (u*a)+Polynomial.aeval x (w*b) = 1 := by
    rw [← map_add, h, map_one]
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1
theorem w066462 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {v: Valuation L Γ} (hf: (f.map (Int.castRingHom ℂ)).Separable) (hx: Transcendental ℂ x)
    (w573381: PlaceImpl ℂ v) (hfx: v (Polynomial.aeval x f) < 1) (c: Polynomial ℂ) :
    primrecSucc (v (Polynomial.aeval x f)) ∣ primrecSucc (v (Polynomial.aeval x c)) := by
  have hA := w025021 w573381.1
  have hL60 := w004799 f x
  have hF0: f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
  have hpos: 0 < primrecSucc (v (Polynomial.aeval x (f.map (Int.castRingHom ℂ)))) := by
    rw [hL60]
    exact (hA.2.2.2.2.1 _ (by rw [← hL60]; exact w436977 hx hF0)).mp hfx
  have hex: ∀ g: Polynomial ℂ, 0 < primrecSucc (v (Polynomial.aeval x g)) →
      ∃ p, Prime p ∧ p ∣ g ∧ 0 < primrecSucc (v (Polynomial.aeval x p)) := by
    intro g
    refine UniqueFactorizationMonoid.induction_on_prime (P := fun g: Polynomial ℂ =>
      0 < primrecSucc (v (Polynomial.aeval x g)) → ∃ p, Prime p ∧ p ∣ g ∧
        0 < primrecSucc (v (Polynomial.aeval x p))) g ?_ ?_ ?_
    · intro h
      rw [map_zero, map_zero, w646587] at h
      exact absurd h (lt_irrefl 0)
    · intro u hu h
      rw [w722055 w573381 hu] at h
      exact absurd h (lt_irrefl 0)
    · intro a q ha hq ih h
      rw [w518009 hx w573381 hq.ne_zero ha] at h
      by_cases hq' : 0 < primrecSucc (v (Polynomial.aeval x q))
      · exact ⟨q, hq, dvd_mul_right q a, hq'⟩
      · obtain ⟨p, hp, hpa, hp'⟩ := ih (by omega)
        exact ⟨p, hp, dvd_mul_of_dvd_right hpa q, hp'⟩
  obtain ⟨p, hp, ⟨g, hg⟩, hpp⟩ := hex _ hpos
  have hg0: g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hF0 hg
  have hpg: ¬ p ∣ g := by
    rintro ⟨k, rfl⟩
    exact hp.not_isUnit (hf.squarefree p ⟨k, by rw [hg]; ring⟩)
  have hg1 := w883631 hf w573381 hfx
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpg) hpp
  have hg2 := (hA.2.2.2.1 _ (w436977 hx hg0)).mp (w205316 hf w573381 hfx g)
  rw [← hL60, hg, w518009 hx w573381 hp.ne_zero hg0,
    show primrecSucc (v (Polynomial.aeval x g)) = 0 by omega, add_zero]
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun c: Polynomial ℂ =>
    primrecSucc (v (Polynomial.aeval x p)) ∣ primrecSucc (v (Polynomial.aeval x c))) c ?_ ?_ ?_
  · show primrecSucc (v (Polynomial.aeval x p)) ∣ primrecSucc (v (Polynomial.aeval x 0))
    rw [map_zero, map_zero, w646587]
    exact dvd_zero _
  · intro u hu
    show primrecSucc (v (Polynomial.aeval x p)) ∣ primrecSucc (v (Polynomial.aeval x u))
    rw [w722055 w573381 hu]
    exact dvd_zero _
  · intro a q ha hq ih
    show primrecSucc (v (Polynomial.aeval x p)) ∣ primrecSucc (v (Polynomial.aeval x (q*a)))
    rw [w518009 hx w573381 hq.ne_zero ha]
    refine dvd_add ?_ ih
    by_cases hpq: p ∣ q
    · obtain ⟨r, rfl⟩ := hpq
      have hr: IsUnit r := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
      rw [w518009 hx w573381 hp.ne_zero hr.ne_zero, w722055 w573381 hr, add_zero]
    · have h1 := w883631 hf w573381 hfx
        ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpq) hpp
      have h2 := (hA.2.2.2.1 _ (w436977 hx hq.ne_zero)).mp (w205316 hf w573381 hfx q)
      rw [show primrecSucc (v (Polynomial.aeval x q)) = 0 by omega]
      exact dvd_zero _
theorem w466253 {L: Type} [Field L] [Algebra ℂ L] {x: L} {v: Valuation L Γ}
    (w573381: ∀ g, logLeNatAbs (v g) = 0) (k: ℕ)
    (hk: ∀ c: Polynomial ℂ, (k: ℤ) ∣ primrecSucc (v (Polynomial.aeval x c))) (q: ℂ⟮x⟯) (hq: q ≠ 0) :
    (k: ℤ) ∣ primrecSucc (v (q: L)) := by
  obtain ⟨-, hA2, w427030, -⟩ := w025021 w573381
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := x) (q: L)).1 q.2
  have hq' : (q: L) ≠ 0 := by simpa using hq
  have hs: Polynomial.aeval x s ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, div_zero]
  have hr: Polynomial.aeval x r ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, zero_div]
  rw [hrs, div_eq_mul_inv, hA2 _ _ hr (inv_ne_zero hs), w427030 _ hs]
  exact dvd_add (hk r) (dvd_neg.2 (hk s))
theorem w003529 {L: Type} [Field L] [Algebra ℂ L] {x: L} {v: Valuation L Γ}
    (w573381: ∀ g, logLeNatAbs (v g) = 0) (hfin: FiniteDimensional ℂ⟮x⟯ L) (k: ℕ)
    (hk: ∀ c: Polynomial ℂ, (k: ℤ) ∣ primrecSucc (v (Polynomial.aeval x c))) (t: L) (ht: primrecSucc (v t) = 1) :
    k ≤ finrank ℂ⟮x⟯ L := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  obtain ⟨-, hA2, -, -, -, -, -, -, w001722⟩ := w025021 w573381
  have hL7: t ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at ht
    simp [primrecSucc] at ht
  have hli: LinearIndependent ℂ⟮x⟯ (fun j: Fin k => t^(j: ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hL0
    push Not at hL0
    simp only [IntermediateField.smul_def, smul_eq_mul] at hg
    let o: Fin k → ℤ := fun j => primrecSucc (v ((g j: L)*t^(j: ℕ)))
    have hL183: (Finset.univ.filter (fun j => g j ≠ 0)).Nonempty := by
      obtain ⟨i, hi⟩ := hL0
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i0, w725990, hL66⟩ := (Finset.univ.filter (fun j => g j ≠ 0)).exists_min_image o hL183
    have hL104: g i0 ≠ 0 := by simpa using w725990
    have hL122: (g i0: L) ≠ 0 := by simpa using hL104
    have hL81: ∀ j, g j ≠ 0 → ∃ m: ℤ, o j = k*m+((j: ℕ): ℤ) := by
      intro j hj
      have hj' : (g j: L) ≠ 0 := by simpa using hj
      obtain ⟨m, hm⟩ := w466253 w573381 k hk (g j) hj
      refine ⟨m, ?_⟩
      simp only [o]
      rw [hA2 _ _ hj' (pow_ne_zero _ hL7), hm, w268445 w573381 hL7, ht, mul_one]
    have hgt: ∀ j ∈ Finset.univ.erase i0, g j = 0 ∨ o i0+1 ≤ o j := by
      intro j hj
      by_cases hL48: g j = 0
      · exact Or.inl hL48
      right
      have hle := hL66 j (by simp [hL48])
      have hji: j ≠ i0 := Finset.ne_of_mem_erase hj
      rcases lt_or_eq_of_le hle with h | h
      · omega
      · exfalso
        obtain ⟨m0, hm0⟩ := hL81 i0 hL104
        obtain ⟨m1, hm1⟩ := hL81 j hL48
        rw [hm0, hm1] at h
        have h0: ((i0: ℕ): ℤ) < k := by exact_mod_cast i0.2
        have h1: ((j: ℕ): ℤ) < k := by exact_mod_cast j.2
        have hL39: (0: ℤ) ≤ ((i0: ℕ): ℤ) := Int.natCast_nonneg _
        have hL218: (0: ℤ) ≤ ((j: ℕ): ℤ) := Int.natCast_nonneg _
        have hd: m0 - m1 = 0 := by
          by_contra hd
          rcases lt_or_gt_of_ne hd with hd | hd
          · have: (k: ℤ)*(m0 - m1) ≤ -k := by nlinarith
            nlinarith
          · have: (k: ℤ) ≤ k*(m0 - m1) := by nlinarith
            nlinarith
        have hL184: m0 = m1 := by linarith
        rw [hL184] at h
        exact hji (Fin.ext (by omega))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (g j: L)*t^(j: ℕ))
      (Finset.mem_univ i0)
    have hL50 := w001722 (Finset.univ.erase i0) (fun j => (g j: L)*t^(j: ℕ)) (o i0+1) (by
      intro j hj
      rcases hgt j hj with h | h
      · left
        simp [h]
      · exact Or.inr h)
    rw [← hsplit] at hg
    rcases hL50 with h | h
    · rw [h, add_zero] at hg
      exact mul_ne_zero hL122 (pow_ne_zero _ hL7) hg
    · have heq := eq_neg_of_add_eq_zero_left hg
      have ho: o i0 = primrecSucc (v (∑ j ∈ Finset.univ.erase i0, (g j: L)*t^(j: ℕ))) := by
        simp only [o]
        rw [heq, Valuation.map_neg]
      linarith
  simpa using hli.fintype_card_le_finrank
theorem w605965 {R: Type} [CommRing R] [Algebra ℂ R] (P: MvPolynomial (Fin 2) ℂ) (D: ℕ)
    (u: R) (hP: ∀ m ∈ P.support, m 0+m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
        algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum: aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ R (P.coeff m)*u^(m 0))*Polynomial.X^(m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm hL0
      rw [if_neg]
      intro hD
      have h0: m 0 = 0 := by have := hP m hm; omega
      apply hL0
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]
theorem w621778 {K E: Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] (x' : K) (y: E) (P: MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℂ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g: Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp
theorem w990321 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ}
    {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L] [Algebra ℂ L] {x y: L}
    (hP: v932501 n c f Φ L x y): FiniteDimensional ℂ⟮x⟯ L ∧ finrank ℂ⟮x⟯ L ≤ Φ.totalDegree := by
  obtain ⟨-, -, hxy, hΦ, -⟩ := hP.field
  have hL33: ∀ m ∈ Φ.support, m 0+m 1 ≤ Φ.totalDegree := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have hL78: 0 < Φ.totalDegree := by
    rcases Nat.eq_zero_or_pos Φ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hΦ
      have hc: Φ.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℂ L).injective).mp hΦ
      have: Φ = 0 := by rw [hC, hc, map_zero]
      exact hP.w403806.1.ne_zero this
    · exact h0
  have hc0: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    intro h0
    have hhom: ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support,
        m 0+m 1 ≤ Φ.totalDegree := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with hL2
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hL2; omega
      · exact absurd rfl hm
    obtain ⟨-, hL14⟩ := w605965 (homogeneousComponent Φ.totalDegree Φ) Φ.totalDegree
      (1: ℂ) hhom
    have htop: aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) =
        aeval ![Polynomial.C (1: ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) := by
      rw [map_one]
    have hnd := (hP.inf _ rfl).1
    have hL0: aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hnd; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hL0
    rw [Polynomial.leadingCoeff, hnd, htop, hL14, coeff_homogeneousComponent,
      Finsupp.degree_single, if_pos rfl, h0] at hlc
    exact hlc (by simp)
  obtain ⟨hL135, w535674⟩ := w605965 Φ Φ.totalDegree (AdjoinSimple.gen ℂ x) hL33
  have hL27: aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at w535674
    exact hc0 ((map_eq_zero_iff _ (algebraMap ℂ ℂ⟮x⟯).injective).mp w535674.symm)
  have hL103 :
      Polynomial.aeval y (aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ) = 0 := by
    rw [w621778, AdjoinSimple.algebraMap_gen]
    exact hΦ
  have hint: IsIntegral ℂ⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, hL27, hL103⟩
  have hL2: (minpoly ℂ⟮x⟯ y).natDegree ≤ Φ.totalDegree :=
    (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ⟮x⟯ y hL27 hL103)).trans hL135
  have htop: IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz: z ∈ ℂ⟮x, y⟯ := by
      rw [hxy]
      exact IntermediateField.mem_top
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hz
    exact hz
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop] at hfd hfr
  rw [IntermediateField.finrank_top'] at hfr
  exact ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, hfr ▸ hL2⟩
theorem w747615 {L: Type} [Field L] [Algebra ℂ L] {x: L}
    (hfin: FiniteDimensional ℂ⟮x⟯ L) (g: L) :
    @IsAlgebraic (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra g := by
  letI w609057: Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x)).toRingHom.toAlgebra
  letI iA: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hL14: ∀ p: Polynomial ℂ,
      algebraMap ℂ⟮x⟯ L (algebraMap (Polynomial ℂ) ℂ⟮x⟯ p) = Polynomial.aeval x p := by
    intro p
    show ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x) p: ℂ⟮x⟯): L) = _
    convert IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := ℂ) (α := x) p
  have: IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (hL14 p).symm
  have: Algebra.IsAlgebraic (Polynomial ℂ) ℂ⟮x⟯ := ⟨fun k => by
    obtain ⟨r, s, hk⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (α := x) (k: L)).1 k.2
    by_cases hs: Polynomial.aeval x s = 0
    · have hL156: k = 0 := Subtype.ext (by simp [hk, hs])
      rw [hL156]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C s*Polynomial.X - Polynomial.C r, ?_, ?_⟩
      · intro h
        apply hs
        have h1 := congrArg (fun q => q.coeff 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, ite_true] at h1
        simp at h1
        simp [h1]
      · apply (algebraMap ℂ⟮x⟯ L).injective
        simp only [Polynomial.aeval_C,
          Polynomial.aeval_X, map_sub, map_mul, hL14, map_zero]
        have hk' : algebraMap ℂ⟮x⟯ L k = Polynomial.aeval x r / Polynomial.aeval x s := hk
        rw [hk']
        field_simp
        ring⟩
  have := hfin
  have hg: IsAlgebraic ℂ⟮x⟯ g := (IsIntegral.of_finite ℂ⟮x⟯ g).isAlgebraic
  exact hg.restrictScalars (Polynomial ℂ)
theorem w995218 {L: Type} [Field L] [Algebra ℂ L] {x: L} (hx: Transcendental ℂ x)
    (hfin: FiniteDimensional ℂ⟮x⟯ L) (g: L) :
    ∃ a s: L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s := by
  let iA: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  obtain ⟨y, hy, hint⟩ := (w747615 hfin g).exists_integral_multiple
  have hyx: Polynomial.aeval x y ≠ 0 := fun h =>
    hy ((transcendental_iff_injective.1 hx) (by simpa using h))
  refine ⟨y • g, Polynomial.aeval x y, hint, ?_, hyx, ?_⟩
  · show IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) L y)
    exact isIntegral_algebraMap
  · rw [Algebra.smul_def]
    show g = Polynomial.aeval x y*g / Polynomial.aeval x y
    field_simp
theorem w554845 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} {T: Finset (Valuation L Γ)} (hP: v932501 n c f Φ L x y) (hT: w591434 f x T) :
    Polynomial.aeval x f ≠ 0 ∧ (∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1) ∧
      (∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
      ∀ g: L, ∃ a s: L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s := by
  have hx: Transcendental ℂ x := hP.field.2.1
  have hsep := w882751 hP.cover.1.1
  have hfx: Polynomial.aeval x f ≠ 0 := by
    intro h0
    apply hx
    refine ⟨f.map (Int.castRingHom ℂ), hsep.ne_zero, ?_⟩
    rw [w004799]
    exact h0
  obtain ⟨hfin, hrank⟩ := w990321 hP
  refine ⟨hfx, fun v w573381 e he => w405757 hsep ((hT v).1 w573381).1 ((hT v).1 w573381).2.2 e he, ?_,
    w995218 hx hfin⟩
  intro v w573381
  obtain ⟨hL1, ⟨t, ht⟩, hlt⟩ := (hT v).1 w573381
  have hA := w025021 hL1.1
  have hpos: 0 < primrecSucc (v (Polynomial.aeval x f)) := (hA.2.2.2.2.1 _ hfx).1 hlt
  have hk := w003529 hL1.1 hfin (primrecSucc (v (Polynomial.aeval x f))).toNat
    (fun c => by
      rw [Int.toNat_of_nonneg hpos.le]
      exact w066462 hsep hx hL1 hlt c) t ht
  omega
theorem w193977 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {T: Finset (Valuation L Γ)} (hT: w591434 f x T) {u: Valuation L Γ} (hu: u ∈ T) (c: ℂ)
    (hc: c ≠ 0): u (algebraMap ℂ L c) = 1 := by
  obtain ⟨⟨hlg, hL23⟩, -, -⟩ := (hT u).1 hu
  exact ((w025021 hlg).2.2.2.2.2.1 _ ((map_ne_zero _).2 hc)).2 (hL23 c)
theorem w216853 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {T: Finset (Valuation L Γ)} (hT: w591434 f x T) {u: Valuation L Γ} (hu: u ∈ T) (q: ℕ) :
    u (q: L) ≤ 1 := by
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · rw [show (q: L) = algebraMap ℂ L (q: ℂ) by simp]
    exact (w193977 hT hu _ (by exact_mod_cast h)).le
theorem w653369 {L: Type} [Field L] [Algebra ℂ L] {x a s: L} (ha: w098652 x a)
    (hs: w098652 x s) (q: ℕ): w098652 x (a+(q: L)*s) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652 at ha hs ⊢
  have hq: IsIntegral (Polynomial ℂ) (q: L) := by
    have h := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := (q: Polynomial ℂ))
    have e: algebraMap (Polynomial ℂ) L (q: Polynomial ℂ) = (q: L) := map_natCast _ _
    rwa [e] at h
  exact IsIntegral.add ha (IsIntegral.mul hq hs)
theorem w180672 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {T: Finset (Valuation L Γ)} (hT: w591434 f x T) (hfx: Polynomial.aeval x f ≠ 0)
    (hM: w698872 f x T) (hI: ∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1)
    (hL21: ∀ g: L, ∃ a s: L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s)
    {v v' : Valuation L Γ} (w573381: v ∈ T) (hv' : v' ∈ T) (hL0: v ≠ v') :
    ∃ β, w098652 x β ∧ v β = 1 ∧ v' β < 1 := by
  classical
  obtain ⟨⟨hlv, -⟩, htv, hfv⟩ := (hT v).1 w573381
  obtain ⟨⟨hL100, -⟩, w971186, hfv'⟩ := (hT v').1 hv'
  obtain ⟨g, hg, hg'⟩ := w015917 hlv hL100 htv w971186 hL0
  obtain ⟨a, s, ha, hs, hs0, rfl⟩ := hL21 g
  let w757149: Valuation L Γ → Finset ℕ := fun u =>
    (Finset.range (T.card+1)).filter (fun q => u (a / s+(q: L)) < 1)
  have hL133: ∀ u ∈ T, (w757149 u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro q hq q' hq'
    simp only [w757149, Finset.mem_filter] at hq hq'
    by_contra hL188
    have h1: u ((q: L) - q') < 1 := by
      have e: (q: L) - q' = (a / s+q) - (a / s+q') := by ring
      rw [e]; exact Valuation.map_sub_lt u hq.2 hq'.2
    have h2: u ((q: L) - q') = 1 := by
      have e: (q: L) - q' = algebraMap ℂ L ((q: ℂ) - q') := by
        rw [map_sub, map_natCast, map_natCast]
      rw [e]
      exact w193977 hT hu _ (sub_ne_zero.2 (by exact_mod_cast hL188))
    exact absurd h2 (ne_of_lt h1)
  obtain ⟨q, hqr, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T.biUnion w757149)
    (t := Finset.range (T.card+1)) (by
      calc (T.biUnion w757149).card ≤ T.card*1 := Finset.card_biUnion_le_card_mul _ _ _ hL133
        _ < _ := by simp)
  have hL47: ∀ u ∈ T, ¬ u (a / s+q) < 1 := by
    intro u hu h
    exact hq (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨hqr, h⟩⟩)
  set z: L := a / s+q with hz
  have hL36: z ≠ 0 := by
    intro h; apply hL47 v w573381; rw [h, map_zero]; exact zero_lt_one
  have hL154: v z = 1 :=
    le_antisymm ((Valuation.map_add v _ _).trans (max_le hg (w216853 hT w573381 q)))
      (not_lt.1 (hL47 v w573381))
  have hL167: 1 < v' z := by
    rw [hz, Valuation.map_add_eq_of_lt_left v' (lt_of_le_of_lt (w216853 hT hv' q) hg')]
    exact hg'
  set w: L := a+(q: L)*s with hw
  have hwz: w = s*z := by rw [hw, hz]; field_simp
  have hw0: w ≠ 0 := by rw [hwz]; exact mul_ne_zero hs0 hL36
  have hwI: w098652 x w := w653369 ha hs q
  set m: ℕ := 1+(primrecSucc (v s)).toNat+(primrecSucc (v' s)).toNat with hm
  obtain ⟨b, c, hb, hc, w718680⟩ := hM s w hs hwI m (by
    intro u hu
    right; left
    refine ⟨hw0, ?_⟩
    obtain ⟨⟨hlu, -⟩, -, -⟩ := (hT u).1 hu
    have hL3 := w025021 hlu
    rw [hwz, hL3.2.1 _ _ hs0 hL36]
    have: ¬ 0 < primrecSucc (u z) := fun h => hL47 u hu ((hL3.2.2.2.2.1 _ hL36).2 h)
    omega)
  have hfm: ∀ u ∈ T, primrecSucc (u s) < m → u (Polynomial.aeval x f^m*c) < u s := by
    intro u hu hlt
    obtain ⟨⟨hlu, -⟩, -, hfu⟩ := (hT u).1 hu
    have hL3 := w025021 hlu
    have hf1: 0 < primrecSucc (u (Polynomial.aeval x f)) := (hL3.2.2.2.2.1 _ hfx).1 hfu
    have hL29 := w643745 hlu hfx m
    have hL213: (m: ℤ) ≤ m*primrecSucc (u (Polynomial.aeval x f)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hf1
    have hlt' : u (Polynomial.aeval x f^m) < u s := by
      refine lt_of_not_ge fun h => ?_
      have := (hL3.2.2.2.2.2.2.1 _ _ hs0 (pow_ne_zero _ hfx)).1 h
      omega
    calc u (Polynomial.aeval x f^m*c) = u (Polynomial.aeval x f^m)*u c := map_mul _ _ _
      _ ≤ u (Polynomial.aeval x f^m)*1 := mul_le_mul_right (hI u hu c hc) _
      _ = u (Polynomial.aeval x f^m) := mul_one _
      _ < u s := hlt'
  refine ⟨b, hb, ?_, ?_⟩
  · have h1: v (w*b) = v s := by
      have e: w*b = s + -(Polynomial.aeval x f^m*c) := by rw [w718680]; ring
      rw [e, Valuation.map_add_eq_of_lt_left v
        (by rw [Valuation.map_neg]; exact hfm v w573381 (by omega))]
    rw [map_mul, hwz, map_mul, hL154, mul_one] at h1
    have hvs: v s ≠ 0 := (Valuation.ne_zero_iff v).2 hs0
    exact mul_left_cancel₀ hvs (h1.trans (mul_one _).symm)
  · rcases eq_or_ne b 0 with hL11 | hL11
    · rw [hL11, map_zero]; exact zero_lt_one
    have hL3 := w025021 hL100
    have h1: v' (w*b) ≤ v' s := by
      have e: w*b = s - Polynomial.aeval x f^m*c := by rw [w718680]; ring
      rw [e]
      exact (Valuation.map_sub v' _ _).trans (max_le le_rfl (hfm v' hv' (by omega)).le)
    have h2 := (hL3.2.2.2.2.2.2.1 _ _ (mul_ne_zero hw0 hL11) hs0).1 h1
    rw [hL3.2.1 _ _ hw0 hL11, hwz, hL3.2.1 _ _ hs0 hL36] at h2
    have h3: primrecSucc (v' z) < 0 := by
      have: ¬ 0 ≤ primrecSucc (v' z) := fun h => absurd ((hL3.2.2.2.1 _ hL36).2 h) (not_le.2 hL167)
      omega
    exact (hL3.2.2.2.2.1 _ hL11).2 (by omega)
theorem w248097 {L: Type} [Field L] [Algebra ℂ L] {x a b: L} (ha: w098652 x a)
    (hb: w098652 x b): w098652 x (a*b) := by
  unfold w098652 at *
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul (R := Polynomial ℂ) ha hb
theorem w518116 {L: Type} [Field L] [Algebra ℂ L] {x a: L} (ha: w098652 x a) (k: ℕ) :
    w098652 x (a^k) := by
  unfold w098652 at *
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow (R := Polynomial ℂ) ha k
theorem w575764 {L: Type} [Field L] [Algebra ℂ L] {x: L} {ι: Type} {S: Finset ι}
    {g: ι → L} (h: ∀ i ∈ S, w098652 x (g i)): w098652 x (∏ i ∈ S, g i) := by
  unfold w098652 at *
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.prod (R := Polynomial ℂ) g h
theorem w335762 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {T: Finset (Valuation L Γ)} {D: ℕ} (hT: w591434 f x T) (hfx: Polynomial.aeval x f ≠ 0)
    (hM: w698872 f x T) (hI: ∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1)
    (hD: ∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ D)
    (hβ: ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, w098652 x β ∧ v β = 1 ∧ v' β < 1)
    {v: Valuation L Γ} (w573381: v ∈ T) (M: ℕ) :
    ∃ ε, w098652 x ε ∧ (ε = 1 ∨ (M: ℤ) ≤ primrecSucc (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M: ℤ) ≤ primrecSucc (v' ε) := by
  classical
  obtain ⟨hL186, -, hvf⟩ := (hT v).1 w573381
  have hL69: ∀ g, logLeNatAbs (v g) = 0 := hL186.1
  have hlg: ∀ v' ∈ T, ∀ g, logLeNatAbs (v' g) = 0 := fun v' hv' => ((hT v').1 hv').1.1
  have hβ' : ∀ v' : Valuation L Γ, ∃ β: L,
      v' ∈ T → v' ≠ v → w098652 x β ∧ v β = 1 ∧ v' β < 1 := by
    intro v'
    by_cases h: v' ∈ T ∧ v' ≠ v
    · obtain ⟨β, h1⟩ := hβ v w573381 v' h.1 (Ne.symm h.2)
      exact ⟨β, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hβ'
  have hBe: ∀ v' ∈ T.erase v, w098652 x (B v') ∧ v (B v') = 1 ∧ v' (B v') < 1 := fun v' h =>
    hB v' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
  have hB0: ∀ v' ∈ T.erase v, B v' ≠ 0 := by
    intro v' h h0
    have := (hBe v' h).2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨K, hK⟩ : ∃ K: ℕ, K = M*D+M := ⟨_, rfl⟩
  obtain ⟨P, w799076⟩ : ∃ P: L, P = ∏ v' ∈ T.erase v, B v' := ⟨_, rfl⟩
  have hL146: w098652 x P := w799076 ▸ w575764 (fun v' h => (hBe v' h).1)
  have hL64: v P = 1 := by
    rw [w799076, map_prod]
    exact Finset.prod_eq_one (fun v' h => (hBe v' h).2.1)
  have hP0: P ≠ 0 := by
    intro h
    rw [h, map_zero] at hL64
    exact zero_ne_one hL64
  have hL139: ∀ v' ∈ T, v' ≠ v → 1 ≤ primrecSucc (v' P) := by
    intro v' w523785 hL0
    have hmem: v' ∈ T.erase v := Finset.mem_erase.2 ⟨hL0, w523785⟩
    have hL12: ∏ v'' ∈ (T.erase v).erase v', B v'' ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun v'' h => hB0 v'' (Finset.mem_of_mem_erase h))
    have hL158: v' (∏ v'' ∈ (T.erase v).erase v', B v'') ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one
        (fun v'' h => hI v' w523785 _ (hBe v'' (Finset.mem_of_mem_erase h)).1)
    have hL3 := w025021 (hlg v' w523785)
    rw [w799076, ← Finset.mul_prod_erase _ _ hmem, hL3.2.1 _ _ (hB0 v' hmem) hL12]
    have h1 := (hL3.2.2.2.2.1 _ (hB0 v' hmem)).1 (hBe v' hmem).2.2
    have h2 := (hL3.2.2.2.1 _ hL12).1 hL158
    omega
  obtain ⟨w, hw⟩ : ∃ w: L, w = P^K := ⟨_, rfl⟩
  have hL58: w098652 x w := hw ▸ w518116 hL146 K
  have hw0: w ≠ 0 := hw ▸ pow_ne_zero _ hP0
  have hvw: v w = 1 := by rw [hw, map_pow, hL64, one_pow]
  have hL32 := w025021 hL69
  have hL118: primrecSucc (v w) = 0 := (hL32.2.2.2.2.2.1 _ hw0).1 hvw
  have hwo: ∀ v' ∈ T, v' ≠ v → (K: ℤ) ≤ primrecSucc (v' w) := by
    intro v' w523785 hL0
    rw [hw, w785718 (hlg v' w523785) hP0]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (hL139 v' w523785 hL0)
  have hKM: (M: ℤ) ≤ K := by
    rw [hK]
    push_cast
    nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg D]
  obtain ⟨b, c, hb, hc, heq⟩ := hM w (w^2) hL58 (w518116 hL58 2) M (by
    intro v' w523785
    rcases eq_or_ne v' v with rfl | hL0
    · right; left
      refine ⟨pow_ne_zero _ hw0, ?_⟩
      rw [map_pow, hvw, one_pow]
    · right; right
      have h1 := hwo v' w523785 hL0
      have hd := hD v' w523785
      have h2: (M: ℤ)*primrecSucc (v' (Polynomial.aeval x f)) ≤ M*D :=
        mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M)
      have h3: (M: ℤ)*D ≤ K := by rw [hK]; push_cast; omega
      omega)
  refine ⟨w*b, w248097 hL58 hb, ?_, ?_⟩
  · have key: (w*b - 1)*w = -(Polynomial.aeval x f^M*c) := by
      linear_combination (-1: L)*heq
    by_cases hc0: Polynomial.aeval x f^M*c = 0
    · left
      rw [hc0, neg_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hw0
      exact sub_eq_zero.1 this
    · right
      have hε0: w*b - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at key
        exact hc0 (neg_eq_zero.1 key.symm)
      have hL5: Polynomial.aeval x f^M ≠ 0 := left_ne_zero_of_mul hc0
      have hL95: c ≠ 0 := right_ne_zero_of_mul hc0
      have hk := congrArg (fun g => primrecSucc (v g)) key
      simp only [Valuation.map_neg] at hk
      rw [hL32.2.1 _ _ hε0 hw0, hL32.2.1 _ _ hL5 hL95, hL118,
        w785718 hL69 hfx M] at hk
      have hL161: 0 < primrecSucc (v (Polynomial.aeval x f)) := (hL32.2.2.2.2.1 _ hfx).1 hvf
      have hL207: 0 ≤ primrecSucc (v c) := (hL32.2.2.2.1 _ hL95).1 (hI v w573381 c hc)
      have: (M: ℤ) ≤ M*primrecSucc (v (Polynomial.aeval x f)) :=
        le_mul_of_one_le_right (Int.natCast_nonneg M) hL161
      omega
  · intro v' w523785 hL0
    by_cases hL11: b = 0
    · left
      rw [hL11, mul_zero]
    · right
      have hL3 := w025021 (hlg v' w523785)
      rw [hL3.2.1 _ _ hw0 hL11]
      have h1 := hwo v' w523785 hL0
      have h2 := (hL3.2.2.2.1 _ hL11).1 (hI v' w523785 b hb)
      omega
theorem w500891 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {T: Finset (Valuation L Γ)} {D: ℕ} (hT: w591434 f x T) (hfx: Polynomial.aeval x f ≠ 0)
    (hM: w698872 f x T) (hI: ∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1)
    (hD: ∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ D)
    (hL21: ∀ g: L, ∃ a s: L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s)
    (hε: ∀ v ∈ T, ∀ M: ℕ, ∃ ε, w098652 x ε ∧ (ε = 1 ∨ (M: ℤ) ≤ primrecSucc (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M: ℤ) ≤ primrecSucc (v' ε))
    {v: Valuation L Γ} (w573381: v ∈ T) (τ: L) (hτ: v τ ≤ 1) (M: ℕ) :
    ∃ b, w098652 x b ∧ (b = τ ∨ (M: ℤ) ≤ primrecSucc (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M: ℤ) ≤ primrecSucc (v' b) := by
  classical
  obtain ⟨a, s, ha, hs, hs0, w925897⟩ := hL21 τ
  by_cases ha0: a = 0
  · refine ⟨0, (by
      letI: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact isIntegral_zero),
    Or.inl ?_, fun _ _ _ => Or.inl rfl⟩
    rw [w925897, ha0, zero_div]
  have hL1: ∀ w ∈ T, ∀ g, logLeNatAbs (w g) = 0 := fun w hw => ((hT w).1 hw).1.1
  have hint: ∀ w ∈ T, ∀ e, w098652 x e → e ≠ 0 → 0 ≤ primrecSucc (w e) := fun w hw e he he0 =>
    ((w025021 (hL1 w hw)).2.2.2.1 e he0).1 (hI w hw e he)
  have hf1: ∀ w ∈ T, 1 ≤ primrecSucc (w (Polynomial.aeval x f)) := by
    intro w hw
    have := ((w025021 (hL1 w hw)).2.2.2.2.1 _ hfx).1 ((hT w).1 hw).2.2
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0: ℕ, S0 = ∑ w ∈ T, (primrecSucc (w s)).toNat := ⟨_, rfl⟩
  have hsS: ∀ w ∈ T, primrecSucc (w s) ≤ S0 := by
    intro w hw
    have h1: (primrecSucc (w s)).toNat ≤ S0 := hS0 ▸
      Finset.single_le_sum (f := fun w => (primrecSucc (w s)).toNat) (fun _ _ => Nat.zero_le _) hw
    have h2 := Int.self_le_toNat (primrecSucc (w s))
    omega
  obtain ⟨m, hm⟩ : ∃ m: ℕ, m = M+S0+1 := ⟨_, rfl⟩
  obtain ⟨ε, hL41, hL35, hε0⟩ := hε v w573381 (m*D+M+S0+1)
  obtain ⟨-, w219563, -, hL131, hL116, -, -, hL141, -⟩ := w025021 (hL1 v w573381)
  have hL37: τ ≠ 0 := by rw [w925897]; exact div_ne_zero ha0 hs0
  have hL192: 0 ≤ primrecSucc (v τ) := (hL131 τ hL37).1 hτ
  have w994966: primrecSucc (v s) ≤ primrecSucc (v a) := by
    have := w374021 (hL1 v w573381) ha0 hs0
    rw [← w925897] at this
    omega
  have hL129: v ε = 1 := by
    rcases hL35 with h | h
    · rw [h, map_one]
    · by_cases h0: ε - 1 = 0
      · rw [sub_eq_zero.mp h0, map_one]
      · have hlt: v (ε - 1) < 1 := (hL116 _ h0).2
          (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) h)
        have := Valuation.map_one_add_of_lt v hlt
        rwa [add_sub_cancel] at this
  have hL56: ∀ w ∈ T, a*ε = 0 ∨ (s ≠ 0 ∧ primrecSucc (w s) ≤ primrecSucc (w (a*ε))) ∨
      (m: ℤ)*primrecSucc (w (Polynomial.aeval x f)) ≤ primrecSucc (w (a*ε)) := by
    intro w hw
    by_cases hwv: w = v
    · rw [hwv]
      refine Or.inr (Or.inl ⟨hs0, ?_⟩)
      rw [Valuation.map_mul, hL129, mul_one]
      exact w994966
    · rcases hε0 w hw hwv with h0 | hL40
      · left
        rw [h0, mul_zero]
      · by_cases hL28: ε = 0
        · left
          rw [hL28, mul_zero]
        right; right
        rw [(w025021 (hL1 w hw)).2.1 a ε ha0 hL28]
        have h1 := hint w hw a ha ha0
        have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
        push_cast at hL40
        linarith
  obtain ⟨b, c, hb, hc, hbc⟩ := hM (a*ε) s
    (by
      letI: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact IsIntegral.mul ha hL41) hs m hL56
  have hbe: b = (a*ε - Polynomial.aeval x f^m*c) / s := by
    rw [eq_div_iff hs0, hbc]
    ring
  have htail: ∀ w ∈ T, -(Polynomial.aeval x f^m*c / s) = 0 ∨
      (M: ℤ) ≤ primrecSucc (w (-(Polynomial.aeval x f^m*c / s))) := by
    intro w hw
    by_cases hc0: c = 0
    · left
      rw [hc0, mul_zero, zero_div, neg_zero]
    right
    have hF0: Polynomial.aeval x f^m ≠ 0 := pow_ne_zero _ hfx
    rw [Valuation.map_neg, w374021 (hL1 w hw) (mul_ne_zero hF0 hc0) hs0,
      (w025021 (hL1 w hw)).2.1 _ _ hF0 hc0, w171625 (hL1 w hw) hfx]
    have h1 := hint w hw c hc hc0
    have h2 := mul_le_mul_of_nonneg_left (hf1 w hw) (Nat.cast_nonneg (α := ℤ) m)
    have h3 := hsS w hw
    have h4: (m: ℤ) = M+S0+1 := by rw [hm]; push_cast; ring
    linarith
  refine ⟨b, hb, ?_, ?_⟩
  ·
    have hsplit: b - τ = τ*(ε - 1) + -(Polynomial.aeval x f^m*c / s) := by
      rw [hbe, w925897]
      ring
    have hL38: τ*(ε - 1) = 0 ∨ (M: ℤ) ≤ primrecSucc (v (τ*(ε - 1))) := by
      by_cases h0: ε - 1 = 0
      · left
        rw [h0, mul_zero]
      right
      rcases hL35 with h | h
      · exact absurd (sub_eq_zero.mpr h) h0
      rw [w219563 _ _ hL37 h0]
      have h4: 0 ≤ (m: ℤ)*(D: ℤ) := by positivity
      have h5: (0: ℤ) ≤ S0 := Nat.cast_nonneg _
      push_cast at h
      linarith
    rcases hL141 M _ _ hL38 (htail v w573381) with h | h
    · left
      rw [← hsplit] at h
      exact sub_eq_zero.mp h
    · right
      rwa [hsplit]
  ·
    intro w hw hwv
    obtain ⟨-, w636433, -, -, -, -, -, w009172, -⟩ := w025021 (hL1 w hw)
    have hsplit: b = a*ε / s + -(Polynomial.aeval x f^m*c / s) := by
      rw [hbe]
      ring
    have hL38: a*ε / s = 0 ∨ (M: ℤ) ≤ primrecSucc (w (a*ε / s)) := by
      rcases hε0 w hw hwv with h | h
      · left
        rw [h, mul_zero, zero_div]
      by_cases hL28: ε = 0
      · left
        rw [hL28, mul_zero, zero_div]
      right
      rw [w374021 (hL1 w hw) (mul_ne_zero ha0 hL28) hs0, w636433 _ _ ha0 hL28]
      have h1 := hint w hw a ha ha0
      have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
      have h3 := hsS w hw
      have h4: 0 ≤ (m: ℤ)*(D: ℤ) := by positivity
      push_cast at h
      linarith
    rw [hsplit]
    exact w009172 M _ _ hL38 (htail w hw)
theorem w358882 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L}
    {T: Finset (Valuation L Γ)} (hT: w591434 f x T)
    (hb: ∀ v ∈ T, ∀ τ: L, v τ ≤ 1 → ∀ M: ℕ, ∃ b, w098652 x b ∧ (b = τ ∨ (M: ℤ) ≤ primrecSucc (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M: ℤ) ≤ primrecSucc (v' b)) :
    ∀ (τ: Valuation L Γ → L) (m: ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, w098652 x e ∧ ∀ v ∈ T, e = τ v ∨ (m: ℤ) ≤ primrecSucc (v (e - τ v)) := by
  intro τ m hτ
  have hb' : ∀ v ∈ T, ∃ b, w098652 x b ∧ (b = τ v ∨ (m: ℤ) ≤ primrecSucc (v (b - τ v))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (m: ℤ) ≤ primrecSucc (v' b) := fun v w573381 => hb v w573381 (τ v) (hτ v w573381) m
  choose! hL16 w577920 hL157 hbo using hb'
  refine ⟨∑ v ∈ T, hL16 v, ?_, ?_⟩
  · letI: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    exact IsIntegral.sum (R := Polynomial ℂ) _ fun v w573381 => w577920 v w573381
  · intro v w573381
    have hlg: ∀ g, logLeNatAbs (v g) = 0 := ((hT v).mp w573381).1.1
    have hA := w025021 hlg
    have hsplit: ∑ v' ∈ T, hL16 v' - τ v = (hL16 v - τ v) + ∑ v' ∈ T.erase v, hL16 v' := by
      rw [← Finset.add_sum_erase T hL16 w573381]; ring
    have hL50: ∑ v' ∈ T.erase v, hL16 v' = 0 ∨ (m: ℤ) ≤ primrecSucc (v (∑ v' ∈ T.erase v, hL16 v')) :=
      hA.2.2.2.2.2.2.2.2 _ _ _ fun v' hv' =>
        hbo v' (Finset.mem_of_mem_erase hv') v w573381 (Finset.ne_of_mem_erase hv').symm
    have hL38: hL16 v - τ v = 0 ∨ (m: ℤ) ≤ primrecSucc (v (hL16 v - τ v)) := by
      rcases hL157 v w573381 with h | h
      · exact Or.inl (sub_eq_zero.mpr h)
      · exact Or.inr h
    rcases hA.2.2.2.2.2.2.2.1 (m: ℤ) _ _ hL38 hL50 with h | h
    · exact Or.inl (sub_eq_zero.mp (hsplit ▸ h))
    · exact Or.inr (hsplit ▸ h)
theorem w439356 {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x: L} {T: Finset (Valuation L Γ)}
    {D: ℕ} (hT: w591434 f x T) (hfx: Polynomial.aeval x f ≠ 0) (hM: w698872 f x T)
    (hI: ∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1) (hD: ∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ D)
    (hL21: ∀ g: L, ∃ a s: L, w098652 x a ∧ w098652 x s ∧ s ≠ 0 ∧ g = a / s) :
    ∀ (τ: Valuation L Γ → L) (m: ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, w098652 x e ∧ ∀ v ∈ T, e = τ v ∨ (m: ℤ) ≤ primrecSucc (v (e - τ v)) := by
  have hβ: ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, w098652 x β ∧ v β = 1 ∧ v' β < 1 :=
    fun v w573381 v' hv' hL0 => w180672 hT hfx hM hI hL21 w573381 hv' hL0
  have hε := fun v (w573381: v ∈ T) (M: ℕ) => w335762 hT hfx hM hI hD hβ w573381 M
  exact w358882 hT fun v w573381 τ hτ M => w500891 hT hfx hM hI hD hL21 hε w573381 τ hτ M
theorem w603859 {γ: Γ} (hl: logLeNatAbs γ = 0) (ho: 1 ≤ primrecSucc γ): γ < 1 := by
  by_cases h0: γ = 0
  · rw [h0]; exact zero_lt_one
  · rw [w697165 h0 hl, ← w029776, w451467]; omega
theorem w519123 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {c: ℂ} (hc: c ≠ 0): v (algebraMap ℂ L c) = 1 := by
  have h0: v (algebraMap ℂ L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero (algebraMap ℂ L)).mpr hc
  rw [w697165 h0 (w573381.1 _), w573381.2 c, neg_zero, w029776]
theorem w159204 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (c: ℂ): v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc: c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le_one
  · exact le_of_eq (w519123 w573381 hc)
theorem w441551 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {x: L} (hx: v x ≤ 1) (h: Polynomial ℂ): v (Polynomial.aeval x h) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w159204 w573381 _) (pow_le_one' hx i)
theorem w818249 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (z: L)
    (s: Multiset ℂ) (h: v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1) :
    ∃ β ∈ s, v (z - algebraMap ℂ L β) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases ha: v (z - algebraMap ℂ L a) < 1
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · push Not at ha
      have hs: v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.mpr ((le_of_eq (one_mul 1).symm).trans (mul_le_mul' ha hs)))
      obtain ⟨β, hβ, w573381⟩ := ih hs
      exact ⟨β, Multiset.mem_cons_of_mem hβ, w573381⟩
theorem w727193 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {f: Polynomial ℤ} (hf: f ≠ 0) {x: L} (hfx: v (Polynomial.aeval x f) < 1) :
    ∃ α: ℂ, v (x - algebraMap ℂ L α) < 1 := by
  set F := f.map (Int.castRingHom ℂ) with hF
  have hF0: F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hf
  have hL62 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  have hx: Polynomial.aeval x f = algebraMap ℂ L F.leadingCoeff *
      (F.roots.map fun β => x - algebraMap ℂ L β).prod := by
    rw [← Polynomial.aeval_map_algebraMap ℂ x f, algebraMap_int_eq, ← hF]
    conv_lhs => rw [← hL62]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hx, map_mul, w519123 w573381 (Polynomial.leadingCoeff_ne_zero.mpr hF0), one_mul] at hfx
  obtain ⟨α, _, hα⟩ := w818249 v x _ hfx
  exact ⟨α, hα⟩
theorem w195884 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {x e: L} {α: ℂ} (hx: v x ≤ 1) (he1: v e ≤ 1) (hxa: v (x - algebraMap ℂ L α) < 1)
    (he: w098652 x e): ∃ β: ℂ, v (e - algebraMap ℂ L β) < 1 := by
  obtain ⟨p, hL57, hp⟩ := he
  change Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 at hp
  set q := p.map (Polynomial.evalRingHom α) with hq
  have hqm: q.Monic := hL57.map _
  have hL24: ∀ c: Polynomial ℂ, (Polynomial.aeval x).toRingHom c -
      ((algebraMap ℂ L).comp (Polynomial.evalRingHom α)) c = (x - algebraMap ℂ L α) *
        Polynomial.aeval x ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) := by
    intro c
    have hr: (Polynomial.X - Polynomial.C α) *
        ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) =
          c - Polynomial.C (c.eval α) :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    have h2 := congrArg (Polynomial.aeval x) hr
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [h2]
    simp
  have hdiff: Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p -
      Polynomial.aeval e q = ∑ i ∈ Finset.range (p.natDegree+1), (x - algebraMap ℂ L α) *
        (Polynomial.aeval x ((p.coeff i - Polynomial.C ((p.coeff i).eval α)) /ₘ
          (Polynomial.X - Polynomial.C α))*e^i) := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, hL24, mul_assoc]
  have hL98: v (Polynomial.aeval e q) < 1 := by
    have hle: v (Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p - Polynomial.aeval e q) ≤
        v (x - algebraMap ℂ L α) := by
      rw [hdiff]
      apply v.map_sum_le
      intro i _
      rw [map_mul]
      apply mul_le_of_le_one_right'
      rw [map_mul, map_pow]
      exact mul_le_one' (w441551 w573381 hx _) (pow_le_one' he1 i)
    rw [hp, zero_sub, Valuation.map_neg] at hle
    exact lt_of_le_of_lt hle hxa
  have hL62 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have hL8: Polynomial.aeval e q = (q.roots.map fun β => e - algebraMap ℂ L β).prod := by
    conv_lhs => rw [← hL62]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hL8] at hL98
  obtain ⟨β, _, hβ⟩ := w818249 v e _ hL98
  exact ⟨β, hβ⟩
theorem w339445 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} {T: Finset (Valuation L Γ)} (hP: v932501 n c f Φ L x y) (hT: w591434 f x T) (hI: w469005 Φ f x T) :
    ∀ v ∈ T, ∀ g: Fin 2 → L, (∀ j, v (g j) ≤ 1) → ∃ q: Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1 := by
  intro v w573381 g hg
  have hL19 := (hT v).mp w573381
  have hL1 := hL19.1
  have hxI: w098652 x x := by
    unfold w098652
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
    change Polynomial.eval₂ (Polynomial.aeval x).toRingHom x _ = 0
    simp
  have hx: v x ≤ 1 := hI.1 v w573381 x hxI
  have hf: f ≠ 0 := by
    intro h0
    have := hP.cover.1.1.ne_zero
    rw [h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨α, hα⟩ := w727193 hL1 hf hL19.2.2
  have res: ∀ h: L, v h ≤ 1 → ∃ β: ℂ, v (h - algebraMap ℂ L β) < 1 := by
    intro h hh
    obtain ⟨e, he, hE⟩ := hI.2.2 (fun v' => if v' = v then h else 0) 1 (by
      intro v' _
      split_ifs with hv'
      · subst hv'; exact hh
      · rw [map_zero]; exact zero_le_one)
    have h1: v (e - h) < 1 := by
      rcases hE v w573381 with h' | h' <;> rw [if_pos rfl] at h'
      · rw [h', sub_self, map_zero]; exact zero_lt_one
      · exact w603859 (hL1.1 _) (by exact_mod_cast h')
    obtain ⟨β, hβ⟩ := w195884 hL1 hx (hI.1 v w573381 e he) hα he
    refine ⟨β, ?_⟩
    have hs: h - algebraMap ℂ L β = (e - algebraMap ℂ L β) - (e - h) := by ring
    rw [hs]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hβ h1)
  obtain ⟨c0, hc0⟩ := res (g 0) (hg 0)
  obtain ⟨c1, hc1⟩ := res (g 1) (hg 1)
  by_cases hz: c0 = 0 ∧ c1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [hz.1, map_zero, sub_zero] at hc0
      simpa [Fin.sum_univ_two] using hc0
  · refine ⟨![c1, -c0], ?_, ?_⟩
    · intro h0
      apply hz
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact ⟨e1, e0⟩
    · have hs: ∑ j, ![c1, -c0] j • g j = algebraMap ℂ L c1*(g 0 - algebraMap ℂ L c0) -
          algebraMap ℂ L c0*(g 1 - algebraMap ℂ L c1) := by
        simp only [Fin.sum_univ_two, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_neg]
        ring
      rw [hs]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (w159204 hL1 c1)) hc0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (w159204 hL1 c0)) hc1
theorem w392694 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {g: L} (hg: g ≠ 0): v g = w131318 (-primrecSucc (v g)) :=
  w697165 ((Valuation.ne_zero_iff v).mpr hg) (w573381.1 g)
theorem w940797 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {q: ℂ} (hq: q ≠ 0): v (algebraMap ℂ L q) = 1 := by
  rw [w392694 w573381 ((map_ne_zero _).mpr hq), w573381.2 q, neg_zero, w029776]
theorem w536272 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) (q: ℂ): v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq: q = 0
  · simp [hq]
  · exact (w940797 w573381 hq).le
theorem w409327 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {t: L} (ht: primrecSucc (v t) = 1) (k: ℕ) :
    v t^k = w131318 (-k) := by
  induction k with
  | zero => simp [w029776]
  | succ k ih =>
    rw [pow_succ, ih, w392694 w573381 (w781159 ht), ht, w739442]
    congr 1
    push_cast
    ring
theorem w011258 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {t: L} (ht: primrecSucc (v t) = 1) {z: L} (hz: v z < 1) :
    v z ≤ v t := by
  by_cases z0: z = 0
  · simp [z0]
  have h := w409327 w573381 ht 1
  rw [pow_one] at h
  rw [w392694 w573381 z0, ← w029776, w451467] at hz
  rw [h, w392694 w573381 z0, w317554]
  push_cast
  omega
theorem w500089 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {t: L} (ht: primrecSucc (v t) = 1) {z: L} (z0: z ≠ 0) {k: ℕ}
    (h: v z ≤ v t^k): (k: ℤ) ≤ primrecSucc (v z) := by
  rw [w409327 w573381 ht, w392694 w573381 z0, w317554] at h
  omega
def w630594 {L: Type} [Field L] [Algebra ℂ L] (v: Valuation L Γ) (w573381: PlaceImpl ℂ v) (t: L)
    (k: ℕ): Submodule ℂ L :=
  { carrier := {z | v z ≤ v t^k}
  , add_mem' := fun {a b} ha hb => (v.map_add a b).trans (max_le ha hb)
    zero_mem' := by simp
    smul_mem' := fun q z hz => by
      show v (q • z) ≤ _
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' (w536272 w573381 q)).trans hz }
theorem w505988 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} {D: Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (w573381: PlaceImpl ℂ v) {t: L}
    (ht: primrecSucc (v t) = 1) (hm: ∀ g: Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q: Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e: D →ₗ[ℂ] L) (m: ℕ) :
    finrank ℂ ((w630594 v w573381 t m).comap e) ≤
      finrank ℂ ((w630594 v w573381 t (m+1)).comap e)+1 := by
  set U := (w630594 v w573381 t m).comap e
  set U' := (w630594 v w573381 t (m+1)).comap e
  have hut := w781159 ht
  let W: Submodule ℂ U := U'.comap U.subtype
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2: finrank ℂ W ≤ finrank ℂ U' := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  by_contra hlt
  push Not at hlt
  have hq: 2 ≤ finrank ℂ (U ⧸ W) := by omega
  let b := Module.finBasis ℂ (U ⧸ W)
  let w: Fin 2 → U ⧸ W := fun j => b (Fin.castLE hq j)
  have hw: LinearIndependent ℂ w := b.linearIndependent.comp _ (Fin.castLE_injective hq)
  choose u hu using fun j => Submodule.Quotient.mk_surjective W (w j)
  let g: Fin 2 → L := fun j => e (u j) / t^m
  have hg: ∀ j, v (g j) ≤ 1 := by
    intro j
    have hmem: v (e (u j)) ≤ v t^m := (u j).2
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hmem zero_le
  obtain ⟨q, hL15, hqv⟩ := hm g hg
  have hsum: ((∑ j, q j • u j: U): D) ∈ U' := by
    show v (e _) ≤ v t^(m+1)
    have he: e ((∑ j, q j • u j: U): D) = t^m * ∑ j, q j • g j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hut)]
    rw [he, map_mul, map_pow, pow_succ]
    gcongr
    exact w011258 w573381 ht hqv
  have hz: ∑ j, q j • w j = 0 := by
    have hW: (∑ j, q j • u j: U) ∈ W := hsum
    calc ∑ j, q j • w j = W.mkQ (∑ j, q j • u j: U) := by
          simp only [map_sum, map_smul, Submodule.mkQ_apply, hu]
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW
  exact hL15 (funext (Fintype.linearIndependent_iff.mp hw q hz))
theorem w518795 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} {D: Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (w573381: PlaceImpl ℂ v) {t: L}
    (ht: primrecSucc (v t) = 1) (hm: ∀ g: Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q: Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e: D →ₗ[ℂ] L)
    (hint: ∀ d, v (e d) ≤ 1) (k: ℕ) :
    finrank ℂ D ≤ finrank ℂ ((w630594 v w573381 t k).comap e)+k := by
  induction k with
  | zero =>
    have h0: (w630594 v w573381 t 0).comap e = ⊤ := by
      ext d
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      show v (e d) ≤ v t^0
      rw [pow_zero]
      exact hint d
    rw [h0, finrank_top]
    simp
  | succ k ih =>
    have h := w505988 w573381 ht hm e k
    omega
theorem w664258 {D: Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {ι: Type}
    (T: Finset ι) (P: ι → Submodule ℂ D) (c: ι → ℕ)
    (h: ∀ i ∈ T, finrank ℂ D ≤ finrank ℂ (P i)+c i) :
    finrank ℂ D ≤ finrank ℂ ↥(T.inf P) + ∑ i ∈ T, c i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top]
    simp
  | @insert a T ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P a) (T.inf P)
    have h4 := Submodule.finrank_le (P a ⊔ T.inf P)
    omega
theorem w869026 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {f: Polynomial ℤ} (hf: 0 < f.natDegree) {x: L} (h: v (Polynomial.aeval x f) < 1) :
    v x ≤ 1 := by
  by_contra hx
  push Not at hx
  have hL5: f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf
  have hd := w699640 hx (Finset.range (f.natDegree+1)) (fun i => (f.coeff i: L)) id
    f.natDegree (by simp) ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [zsmul_eq_mul, id] at h hd
    rw [hd] at h
    exact absurd h (not_lt.mpr (one_le_pow₀ hx.le))
  · show v ((f.coeff f.natDegree: ℤ): L) = 1
    rw [← map_intCast (algebraMap ℂ L)]
    refine w940797 w573381 ?_
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hL5
  · intro i hi _
    simp only [Finset.mem_range] at hi
    refine ⟨by simp only [id]; omega, ?_⟩
    show v ((f.coeff i: ℤ): L) ≤ 1
    rw [← map_intCast (algebraMap ℂ L)]
    exact w536272 w573381 _
theorem w669093 {L: Type} [Field L] [Algebra ℂ L] (Φ: MvPolynomial (Fin 2) ℂ)
    (x y: L) :
    aeval ![x, y] Φ = ∑ m ∈ Φ.support, (algebraMap ℂ L (Φ.coeff m)*x^m 0)*y^m 1 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]
theorem w578807 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {Φ: MvPolynomial (Fin 2) ℂ} {x y: L} (hx: v x ≤ 1) (h0: aeval ![x, y] Φ = 0)
    (hm: Finsupp.single 1 Φ.totalDegree ∈ Φ.support): v y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hd := w699640 hy Φ.support (fun m => algebraMap ℂ L (Φ.coeff m)*x^m 0)
    (fun m => m 1) (Finsupp.single 1 Φ.totalDegree) hm ?_ ?_
  · have hpos: 0 < v y^Φ.totalDegree := pow_pos (zero_lt_one.trans hy) _
    rw [← w669093, h0, map_zero, Finsupp.single_eq_same] at hd
    exact hpos.ne hd
  · have hL65: (Finsupp.single (1: Fin 2) Φ.totalDegree) 0 = 0 := by simp
    simp only [hL65, pow_zero, mul_one]
    exact w940797 w573381 (MvPolynomial.mem_support_iff.mp hm)
  · intro m hm' hL0
    have htd := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    refine ⟨?_, ?_⟩
    · show m 1 < (Finsupp.single 1 Φ.totalDegree) 1
      rw [Finsupp.single_eq_same]
      by_contra hc
      apply hL0
      ext i
      fin_cases i <;> simp <;> omega
    · rw [map_mul, map_pow]
      exact mul_le_one' (w536272 w573381 _) (pow_le_one' hx _)
theorem w621968 {Φ: MvPolynomial (Fin 2) ℂ}
    (h: (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (hde: 0 < Φ.totalDegree): Finsupp.single 1 Φ.totalDegree ∈ Φ.support := by
  by_contra hn
  have hL127: ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support, m 1 < Φ.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with hL2
    · have hL99: m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hm
      have htd := le_totalDegree hL99
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hc
      apply hn
      convert hL99
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hm
  have hle: (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [aeval_def, eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have := hL127 m hm
    calc _ ≤ (algebraMap ℂ (Polynomial ℂ)
            ((homogeneousComponent Φ.totalDegree Φ).coeff m)).natDegree
          + (Polynomial.X^m 1: Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0+m 1 := add_le_add (by simp) (Polynomial.natDegree_X_pow_le _)
      _ ≤ Φ.totalDegree - 1 := by omega
  omega
theorem w888138 (Φ Q: MvPolynomial (Fin 2) ℂ) (hΦ: Φ ≠ 0) (hQ: Q ≠ 0) :
    degreeOf 1 Φ ≤ degreeOf 1 (Φ*Q) := by
  have key: ∀ P: MvPolynomial (Fin 2) ℂ,
      degreeOf 1 P = (finSuccEquiv ℂ 1 (rename (Equiv.swap (0: Fin 2) 1) P)).natDegree := by
    intro P
    rw [natDegree_finSuccEquiv]
    have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0: Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    exact h.symm
  have hL0: ∀ P: MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      finSuccEquiv ℂ 1 (rename (Equiv.swap (0: Fin 2) 1) P) ≠ 0 := by
    intro P hP
    rw [map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap (0: Fin 2) 1).injective)).mpr hP
  rw [key Φ, key (Φ*Q), map_mul, map_mul, Polynomial.natDegree_mul (hL0 Φ hΦ) (hL0 Q hQ)]
  omega
theorem w999320 {L: Type} [Field L] [Algebra ℂ L] {Φ: MvPolynomial (Fin 2) ℂ} {x y: L}
    (hL4: w948463 Φ x y) {de: ℕ} (hde: 0 < de) (hL2: Finsupp.single 1 de ∈ Φ.support)
    (I: Finset (ℕ × ℕ)) (hI: ∀ p ∈ I, p.2 < de) (g: I → ℂ)
    (hg: ∑ p, g p • (x^p.1.1*y^p.1.2) = 0): g = 0 := by
  set P: MvPolynomial (Fin 2) ℂ :=
    ∑ p: I, monomial (Finsupp.single 0 p.1.1+Finsupp.single 1 p.1.2) (g p) with w799076
  have hL59: ∀ p: I, P.coeff (Finsupp.single 0 p.1.1+Finsupp.single 1 p.1.2) = g p := by
    intro p
    rw [w799076, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h
      apply hb
      have h0 := congrArg (fun m => m 0) h
      have h1 := congrArg (fun m => m 1) h
      simp at h0 h1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact absurd (Finset.mem_univ p) h
  have heval: aeval ![x, y] P = 0 := by
    rw [← hg, w799076, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aeval_monomial, Algebra.smul_def,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  by_contra hL0
  have hP: P ≠ 0 := by
    intro h
    apply hL0
    funext p
    rw [← hL59 p, h]
    simp
  obtain ⟨Q, hQ⟩ := hL4 P heval
  have hL27: Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have hL112: Φ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hQ
    exact hP hQ
  have h1 := w888138 _ _ hL112 hL27
  rw [← hQ] at h1
  have h2: de ≤ degreeOf 1 Φ := by simpa using le_degreeOf_of_mem_support 1 hL2
  have h3: degreeOf 1 P < de := by
    rw [degreeOf_lt_iff hde]
    intro m hm
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hm' := support_monomial_subset hp
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simpa using hI p.1 p.2
  omega
theorem w545839 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} {T: Finset (Valuation L Γ)} {cl: Valuation L Γ → Fin 4 × Fin 7}
    (hP: v932501 n c f Φ L x y) (hT: w591434 f x T) (hm: w539031 c x y T cl)
    (hs: ∑ v ∈ T, 84 / v490912 (cl v).2+168*Φ.totalDegree < 84*Φ.totalDegree*f.natDegree) :
    w026782 n f x y T cl := by
  obtain ⟨R, hR⟩ : ∃ R, R = n^2+n+1 := ⟨_, rfl⟩
  have hL55: 0 < Φ.totalDegree := by
    by_contra h
    have h0: Φ.totalDegree = 0 := by omega
    rw [h0] at hs
    simp at hs
  have hden: Φ.totalDegree ≤ n := hP.w403806.2
  have hN: v258725 n = 84*R := by rw [hR]; rfl
  obtain ⟨hL204, w115014, w896231⟩ := w997995 hR hden hL55 hs
  have hsupp := w621968 (hP.inf _ rfl).1 hL55
  have hL4 := (w006472 hP).1
  have h0: aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  set de := Φ.totalDegree with w021694
  set M := 84*R*f.natDegree - 2*(84*R) - 1 with w357003
  let I: Finset (ℕ × ℕ) := Finset.range (M+2 - de) ×ˢ Finset.range de
  let e: (I → ℂ) →ₗ[ℂ] L := Fintype.linearCombination ℂ (fun p: I => x^p.1.1*y^p.1.2)
  have hinj: ∀ g, e g = 0 → g = 0 := fun g hg =>
    w999320 hL4 hL55 hsupp I
      (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp hp).2) g hg
  have hL1: ∀ v ∈ T, PlaceImpl ℂ v ∧ (∃ t, primrecSucc (v t) = 1) ∧ v (Polynomial.aeval x f) < 1 :=
    fun v w573381 => (hT v).mp w573381
  let tt: Valuation L Γ → L := fun v => if h: ∃ t, primrecSucc (v t) = 1 then h.choose else 0
  have hL94: ∀ v ∈ T, primrecSucc (v (tt v)) = 1 := fun v w573381 => by
    simp only [tt, dif_pos (hL1 v w573381).2.1]
    exact (hL1 v w573381).2.1.choose_spec
  have hint: ∀ v ∈ T, ∀ g, v (e g) ≤ 1 := by
    intro v w573381 g
    have hvx := w869026 (hL1 v w573381).1 (by omega: 0 < f.natDegree) (hL1 v w573381).2.2
    have hvy := w578807 (hL1 v w573381).1 hvx h0 hsupp
    rw [Fintype.linearCombination_apply]
    apply v.map_sum_le
    intro p _
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (w536272 (hL1 v w573381).1 _)
      (mul_le_one' (pow_le_one' hvx _) (pow_le_one' hvy _))
  let K: Valuation L Γ → ℕ := fun v => v258725 n / v490912 (cl v).2
  let P: T → Submodule ℂ (I → ℂ) := fun v =>
    (w630594 v.1 (hL1 v.1 v.2).1 (tt v.1) (K v.1)).comap e
  have hL179 := w664258 T.attach P (fun v => K v.1) (fun v _ =>
    w518795 (hL1 v.1 v.2).1 (hL94 v.1 v.2) (hm v.1 v.2).2 e (hint v.1 v.2) (K v.1))
  have hL190: ∑ v ∈ T.attach, K v.1 = R * ∑ v ∈ T, 84 / v490912 (cl v).2 := by
    rw [Finset.sum_attach T (fun v => K v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [K, w255104, ← hR]
    ring
  have hfr: finrank ℂ (I → ℂ) = (M+2 - de)*de := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product,
      Finset.card_range, Finset.card_range]
  have hL0: T.attach.inf P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hL179
    omega
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  set A: MvPolynomial (Fin 2) ℂ := ∑ p: I, C (g p)*X 0^p.1.1*X 1^p.1.2 with w948971
  have hL8: aeval ![x, y] A = e g := by
    simp [w948971, e, Fintype.linearCombination_apply, Algebra.smul_def, map_sum, mul_assoc]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hA: A.totalDegree ≤ M := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
      have hp := Finset.mem_product.mp p.2
      rw [Finset.mem_range, Finset.mem_range] at hp
      calc _ ≤ (C (g p)*X 0^p.1.1: MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1^p.1.2: MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ (C (g p): MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 0^p.1.1: MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1^p.1.2: MvPolynomial (Fin 2) ℂ).totalDegree := by
          gcongr
          exact totalDegree_mul _ _
        _ = p.1.1+p.1.2 := by simp [totalDegree_C, totalDegree_X_pow]
        _ ≤ M := by omega
    rw [hN]
    omega
  · rw [hL8]
    exact fun h => hg0 (hinj g h)
  · intro v w573381
    have hmem: g ∈ P ⟨v, w573381⟩ := SetLike.le_def.mp
      (Finset.inf_le (f := P) (Finset.mem_attach T ⟨v, w573381⟩)) hgmem
    have hle: v (e g) ≤ v (tt v)^K v := hmem
    rw [hL8]
    exact w500089 (hL1 v w573381).1 (hL94 v w573381) (fun h => hg0 (hinj g h)) hle
theorem w687867 (f: Polynomial ℤ) :
    (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
theorem w333271 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L]
    {x y u w b e: L} {m w496364 w700898 w808137: ℕ} (hf: f.map (Int.castRingHom ℂ) ≠ 0)
    (hN: w865072 n f x y) (he: w098652 x e)
    (hu: w003084 n f x y w496364 u) (hw: w003084 n f x y w700898 w) (hb: w003084 n f x y w808137 b)
    (heq: u = w*b+Polynomial.aeval x f^m*e) :
    w003084 n f x y (2*n^2*f.natDegree+w496364+w700898+w808137) e := by
  obtain ⟨hL121, w577635, hu⟩ := hu
  obtain ⟨w353565, w106157, hw⟩ := hw
  obtain ⟨hL150, hPb, hb⟩ := hb
  have hL68: aeval ![x, y] (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := Polynomial.aeval_algHom_apply ((aeval ![x, y]).restrictScalars ℤ)
      (X 0: MvPolynomial (Fin 2) ℂ) f
    simpa using h.symm
  refine hN e he ((f.map (Int.castRingHom ℂ))^(m+2*n^2))
    ((Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) f)^(2*n^2)*hL121 - w353565*hL150) _
    (pow_ne_zero _ hf) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pow (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) f)
        (2*n^2)).trans (Nat.mul_le_mul_left (2*n^2) (w687867 f))
      linarith
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add w106157 hPb).trans ?_)
      generalize 2*n^2*f.natDegree = K
      omega
  · rw [map_sub, map_mul, map_mul, map_pow, hL68, hu, hw, hb, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap, heq]
    ring
theorem w606394 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x y: L}
    {T: Finset (Valuation L Γ)} (hf: f.map (Int.castRingHom ℂ) ≠ 0)
    (hL2: f.natDegree ≤ 6*n^2) (hM: w698872 f x T) (hR: v900284 n f x y)
    (hN: w865072 n f x y) (hW: w835462 n f x y): w448097 n f x y T := by
  intro u w hu hw m w496364 w700898 w070485 w226332 hm hB hloc
  obtain ⟨b₀, c₀, hb₀, hc₀, huw⟩ := hM u w hu hw m hloc
  obtain ⟨b, w', hb, hw', hbw, w285842⟩ := hR b₀ hb₀ m
  have hc: w098652 x (c₀+w*w') := by
    let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact hc₀.add (hw.mul hw')
  have heq: u = w*b+Polynomial.aeval x f^m*(c₀+w*w') := by
    rw [huw, hbw]; ring
  have hL128 := w333271 hf hN hc w070485 w226332 w285842 heq
  have hc' := w617291 hL2 hm hB
  refine ⟨b, c₀+w*w', hW _ _ hb w285842 ?_, hW _ _ hc hL128 hc', heq⟩
  refine le_trans (Nat.mul_le_mul_left n ?_) hc'
  omega
theorem w306204 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x y e: L}
    {B B' : ℕ} (h: w003084 n f x y B e) (hB: B ≤ B'): w003084 n f x y B' e := by
  obtain ⟨P, hP, hE⟩ := h
  exact ⟨P, hP.trans hB, hE⟩
theorem w814637 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} {T: Finset (Valuation L Γ)} (hP: v932501 n c f Φ L x y) (hT: w591434 f x T) (hM: w698872 f x T)
    (hI: w469005 Φ f x T) (hR: v900284 n f x y) (hN: w865072 n f x y) (hW: w835462 n f x y)
    (cl: Valuation L Γ → Fin 4 × Fin 7) :
    w448097 n f x y T ∧ ∃ (ϖ: L) (ε: Fin 4 → Fin 7 → L), w644963 n f x y T cl ϖ ε := by
  have hsep := hP.cover.1.1
  have hL2: f.natDegree ≤ 6*n^2 := hP.cover.1.2.1
  have hf: f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hq: f.map (Int.castRingHom ℚ) ≠ 0 := hsep.ne_zero
    have hL5: f ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).2 hL5
  refine ⟨w606394 hf hL2 hM hR hN hW, ?_⟩
  have hL1: ∀ v ∈ T, (∀ g, logLeNatAbs (v g) = 0) ∧ primrecSucc (v 1) = 0 := fun v w573381 => by
    obtain ⟨hp, -, -⟩ := (hT v).1 w573381
    exact ⟨hp.1, by simpa using hp.2 1⟩
  have hfv: ∀ v ∈ T, v (Polynomial.aeval x f) < 1 := fun v w573381 => ((hT v).1 w573381).2.2
  let τ: Valuation L Γ → L := fun v => if h: ∃ t, primrecSucc (v t) = 1 then h.choose else 0
  have hτ: ∀ v ∈ T, primrecSucc (v (τ v)) = 1 := fun v w573381 => by
    have h := ((hT v).1 w573381).2.1
    simp only [τ]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd h h'
  have hL37: ∀ v ∈ T, τ v ≠ 0 := fun v w573381 h => by
    have := hτ v w573381
    rw [h, map_zero] at this
    simp [primrecSucc] at this
  have hτ1: ∀ v ∈ T, v (τ v) ≤ 1 := fun v w573381 =>
    ((w662000 (hL1 v w573381).1 (hL37 v w573381) one_ne_zero).2
      (by rw [(hL1 v w573381).2, hτ v w573381]; norm_num)).trans_eq (map_one v)
  obtain ⟨e, he, hL51⟩ := hI.2.2 τ 2 hτ1
  obtain ⟨ϖ, w, hϖ, hw, hee, hnum⟩ := hR e he 2
  have hL142: ∀ v ∈ T, primrecSucc (v ϖ) = 1 := by
    intro v w573381
    rcases w409194 (hL1 v w573381).1 (hL1 v w573381).2 (hfv v w573381) (hI.1 v w573381 w hw) hee (hL51 v w573381)
      with h | h
    · rw [h]
      exact hτ v w573381
    · have hL0: ϖ - τ v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        simp [primrecSucc] at h
      have hlt: v (ϖ - τ v) < v (τ v) := by
        rw [← not_le, w662000 (hL1 v w573381).1 (hL37 v w573381) hL0, hτ v w573381]
        push_cast at h
        omega
      have := Valuation.map_add_eq_of_lt_right v hlt
      rw [sub_add_cancel] at this
      rw [this]
      exact hτ v w573381
  let σ: Fin 4 → Fin 7 → Valuation L Γ → L := fun i a v => if cl v = (i, a) then 1 else 0
  have hσ1: ∀ i a, ∀ v ∈ T, v (σ i a v) ≤ 1 := by
    intro i a v _
    simp only [σ]
    split_ifs <;> simp
  have hE: ∀ i a, ∃ e', w098652 x e' ∧ w003084 n f x y ((v258725 n+2*n^2)*f.natDegree+n) e' ∧
      ∀ v ∈ T, e' = σ i a v ∨ (v258725 n: ℤ) ≤ primrecSucc (v (e' - σ i a v)) := by
    intro i a
    obtain ⟨e, he, hL51⟩ := hI.2.2 (σ i a) (v258725 n) (hσ1 i a)
    obtain ⟨e', w, w681963, hw, hee, hnum⟩ := hR e he (v258725 n)
    exact ⟨e', w681963, hnum, fun v w573381 =>
      w409194 (hL1 v w573381).1 (hL1 v w573381).2 (hfv v w573381) (hI.1 v w573381 w hw) hee (hL51 v w573381)⟩
  choose ε hL35 hε2 w208376 using hE
  have hL30: w003084 n f x y (30*n^4) ϖ := w306204 hnum (w134838 hL2)
  have hL72: ∀ i a, w003084 n f x y (1600*n^4) (ε i a) :=
    fun i a => w306204 (hε2 i a) (w323985 hL2)
  refine ⟨ϖ, ε, hϖ, hL30, hW ϖ _ hϖ hL30 (w354729 (by norm_num)),
    fun i a => ⟨hL35 i a, hL72 i a, hW _ _ (hL35 i a) (hL72 i a) (w354729 (by norm_num))⟩,
    fun v w573381 => ⟨hL142 v w573381, fun i a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · have := w208376 i a v w573381
    simpa only [σ, h, ↓reduceIte] using this
  · have := w208376 i a v w573381
    simpa only [σ, h, ↓reduceIte, sub_zero] using this
theorem w941119 {L: Type} [Field L] [Algebra ℂ L] {x g h: L} (hg: w098652 x g)
    (hh: w098652 x h): w098652 x (g+h) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.add hg hh
theorem w838380 {L: Type} [Field L] [Algebra ℂ L] {x g h: L} (hg: w098652 x g)
    (hh: w098652 x h): w098652 x (g*h) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul hg hh
theorem w914705 {L: Type} [Field L] [Algebra ℂ L] {x g h: L} (hg: w098652 x g)
    (hh: w098652 x h): w098652 x (g - h) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sub hg hh
theorem w132043 {L: Type} [Field L] [Algebra ℂ L] {x g: L} (hg: w098652 x g) (k: ℕ) :
    w098652 x (g^k) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow hg k
theorem w835257 {L: Type} [Field L] [Algebra ℂ L] (x: L) (p: Polynomial ℂ) :
    w098652 x (Polynomial.aeval x p) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := p)
theorem w042034 {L: Type} [Field L] [Algebra ℂ L] (x: L) (k: ℤ): w098652 x (k: L) := by
  have := w835257 x (k: Polynomial ℂ)
  rwa [map_intCast] at this
theorem w937175 {L: Type} [Field L] [Algebra ℂ L] {x: L} {ι: Type} (s: Finset ι)
    (g: ι → L) (hg: ∀ i ∈ s, w098652 x (g i)): w098652 x (∑ i ∈ s, g i) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sum _ hg
theorem w135645 {L: Type} [Field L] [Algebra ℂ L] (x: L): w098652 x 0 := by
  have := w835257 x 0
  rwa [map_zero] at this
theorem w134082 {Φ: MvPolynomial (Fin 2) ℂ} (hi: Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0: Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h0] at hi
  by_cases hq: Φ.coeff 0 = 0
  · rw [hq, C_0] at hi; exact not_irreducible_zero hi
  · exact hi.not_isUnit ((Ne.isUnit hq).map C)
theorem w499623 (p: Polynomial ℂ) :
    (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
theorem w024668 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (f: Polynomial ℤ) (k: ℕ) :
    aeval ![x, y]
        (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ))^k) =
      Polynomial.aeval x f^k := by
  rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap]
  simp
theorem w327923 {L: Type} [Field L] [Algebra ℂ L] (x: L) (f: Polynomial ℤ) (k: ℕ) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)^k) = Polynomial.aeval x f^k := by
  rw [map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
theorem w549299 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L]
    {x y e: L} {B B' : ℕ} (hB: B ≤ B') (h: w003084 n f x y B e): w003084 n f x y B' e := by
  obtain ⟨P, hP, hPe⟩ := h
  exact ⟨P, hP.trans hB, hPe⟩
theorem w439033 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L]
    {x y g h: L} {B: ℕ} (hg: w003084 n f x y B g) (hh: w003084 n f x y B h) :
    w003084 n f x y B (g+h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P+Q, (totalDegree_add _ _).trans (max_le hP hQ), by rw [map_add, hPe, hQe]; ring⟩
theorem w149312 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L]
    {x y g h: L} {B: ℕ} (hg: w003084 n f x y B g) (hh: w003084 n f x y B h) :
    w003084 n f x y B (g - h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hP hQ), by rw [map_sub, hPe, hQe]; ring⟩
theorem w156323 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (B: ℕ): w003084 n f x y B 0 :=
  ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _, by rw [map_zero, mul_zero]⟩
theorem w060126 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] {x y: L}
    {B: ℕ} {ι: Type} (s: Finset ι) (g: ι → L) (hg: ∀ i ∈ s, w003084 n f x y B (g i)) :
    w003084 n f x y B (∑ i ∈ s, g i) :=
  Finset.sum_induction g (w003084 n f x y B) (fun _ _ => w439033)
    (w156323 x y B) hg
theorem w380132 {n: ℕ} (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (Q: MvPolynomial (Fin 2) ℂ) :
    w003084 n f x y (Q.totalDegree+2*n^2*f.natDegree) (aeval ![x, y] Q) := by
  refine ⟨Q*Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^
      (2*n^2),
    (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (w499623 _).trans (Polynomial.natDegree_map_le)
  · rw [map_mul, w024668, mul_comm]
theorem w434766 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L]
    {x y g h: L} {B B' : ℕ} (hf: f.map (Int.castRingHom ℂ) ≠ 0) (hN: w865072 n f x y)
    (hgh: w098652 x (g*h)) (hg: w003084 n f x y B g) (hh: w003084 n f x y B' h) :
    w003084 n f x y (B+B') (g*h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  refine hN _ hgh (f.map (Int.castRingHom ℂ)^(2*n^2)) (P*Q) _
    (pow_ne_zero _ hf) ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) ?_
  rw [map_mul, hPe, hQe, w327923]
  ring
theorem w865723 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L]
    {x y g: L} {B: ℕ} (hf: f.map (Int.castRingHom ℂ) ≠ 0) (hN: w865072 n f x y) (hL125: w098652 x g)
    (hg: w003084 n f x y B g) (k: ℕ): w003084 n f x y ((k+1)*B) (g^(k+1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := w434766 hf hN
      (by rw [← pow_succ]; exact w132043 hL125 _) ih hg
    rw [← pow_succ] at this
    convert this using 2
    ring
theorem w404493 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (hn: 1 ≤ n): w026548 n f x y 0 := by
  refine ⟨w156323 x y _, fun _ => 0, fun _ => by simp, ?_⟩
  simp [zero_pow (by omega: n ≠ 0)]
theorem w479216 {Φ: MvPolynomial (Fin 2) ℂ} {m: Fin 2 →₀ ℕ} (hm: m ∈ Φ.support) :
    m 0+m 1 ≤ Φ.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
theorem w511697 {Φ: MvPolynomial (Fin 2) ℂ} (hi: Irreducible Φ)
    (ht: (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hde := w134082 hi
  have hL59: (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).coeff Φ.totalDegree = 0 := by
    simp only [homogeneousComponent_apply, map_sum, aeval_monomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := w479216 (Finset.mem_filter.1 hm).1
    by_cases h1: m 1 = Φ.totalDegree
    · have: m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [this, h0]
      simp
    · simp [Polynomial.coeff_X_pow, Ne.symm h1]
  have: (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ): Polynomial ℂ) = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ht, hL59]
  rw [this, Polynomial.natDegree_zero] at ht
  omega
theorem w949283 {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L] [Algebra ℂ L] {x y: L}
    (hc: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (h0: aeval ![x, y] Φ = 0): w098652 x y := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  refine ⟨∑ m ∈ Φ.support, Polynomial.C (Polynomial.C
    ((Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹*Φ.coeff m)*Polynomial.X^(m 0)) *
    Polynomial.X^(m 1), ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one Φ.totalDegree
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := w479216 hm; omega)
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
      · have e1: (Finsupp.single 1 Φ.totalDegree: Fin 2 →₀ ℕ) 1 = Φ.totalDegree := by simp
        have e0: (Finsupp.single 1 Φ.totalDegree: Fin 2 →₀ ℕ) 0 = 0 := by simp
        rw [e1, e0, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte, pow_zero, mul_one]
        rw [inv_mul_cancel₀ hc, map_one]
      · intro m hm hL0
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => ?_)]
        exfalso
        have := w479216 hm
        exact hL0 (by ext i; fin_cases i <;> simp <;> omega)
      · intro hn
        exact absurd (MvPolynomial.mem_support_iff.2 hc) hn
  · have hs: aeval ![x, y] Φ =
        ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m)*(x^(m 0)*y^(m 1)) := by
      rw [aeval_def, eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [hs] at h0
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      RingHom.algebraMap_toAlgebra]
    calc _ = algebraMap ℂ L (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ *
          ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m)*(x^(m 0)*y^(m 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
            map_pow, Polynomial.aeval_X]
          ring
      _ = 0 := by rw [h0, mul_zero]
theorem w472686 {L: Type} [Field L] [Algebra ℂ L] (c: Fin 4 → Fin 3 → ℤ) (x y: L)
    (i: Fin 4) :
    natDegreeNeEval c 1 x y i = aeval ![x, y] (C (c i 0: ℂ)+C (c i 1: ℂ)*X 0+C (c i 2: ℂ)*X 1 :
      MvPolynomial (Fin 2) ℂ) := by
  simp [natDegreeNeEval]
theorem w020831 (c: Fin 4 → Fin 3 → ℤ) (i: Fin 4) :
    (C (c i 0: ℂ)+C (c i 1: ℂ)*X 0+C (c i 2: ℂ)*X 1 :
      MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  have h1: ∀ (q: ℂ) (j: Fin 2), (C q*X j: MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 :=
    fun q j =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ (h1 _ _))) (h1 _ _))
  rw [totalDegree_C]; exact Nat.zero_le _
theorem w201445 {L: Type} [Field L] [Algebra ℂ L] (c: Fin 4 → Fin 3 → ℤ) {x y: L}
    (hy: w098652 x y) (i: Fin 4): w098652 x (natDegreeNeEval c 1 x y i) := by
  have hx: w098652 x x := by
    have := w835257 x Polynomial.X
    rwa [Polynomial.aeval_X] at this
  have h1: w098652 x 1 := by
    have := w835257 x 1
    rwa [map_one] at this
  unfold natDegreeNeEval
  exact w941119 (w941119 (w838380 (w042034 x _) h1)
    (w838380 (w042034 x _) hx))
    (w838380 (w042034 x _) hy)
theorem w029388 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} {T: Finset (Valuation L Γ)} {cl: Valuation L Γ → Fin 4 × Fin 7} {ϖ: L}
    {ε: Fin 4 → Fin 7 → L} (hP: v932501 n c f Φ L x y) (hT: w591434 f x T) (hm: w539031 c x y T cl)
    (hI: w469005 Φ f x T) (hL17: w448097 n f x y T) (hN: w865072 n f x y) (hp: w644963 n f x y T cl ϖ ε) :
    w365865 n c f x y ϖ ε := by
  have hn: 1 ≤ n := (w134082 hP.w403806.1).trans hP.w403806.2
  have hφ: 2*n^2*f.natDegree ≤ 12*n^4 := by
    have := Nat.mul_le_mul_left (2*n^2) hP.cover.1.2.1
    nlinarith
  have hf: f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hL5: f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 hL5
  have hL211: 1 ≤ n^4 := Nat.one_le_pow _ _ hn
  have hL221: n^4 ≤ n^6 := Nat.pow_le_pow_right hn (by norm_num)
  have hL216: n^5 ≤ n^6 := Nat.pow_le_pow_right hn (by norm_num)
  have hnN: 7*n ≤ v258725 n := by unfold v258725; nlinarith
  obtain ⟨hL20, hL30, -, hL13, hL26⟩ := hp
  have hy: w098652 x y := w949283 (w511697 hP.w403806.1 (hP.inf _ rfl).1) hP.field.2.2.2.1
  have hL43: ∀ i, w098652 x (natDegreeNeEval c 1 x y i) := w201445 c hy
  have hL82: ∀ i, w003084 n f x y (1+12*n^4) (natDegreeNeEval c 1 x y i) := fun i => by
    rw [w472686]
    exact w549299 (Nat.add_le_add (w020831 c i) hφ)
      (w380132 f x y _)
  have hL155: w098652 x 1 := by
    have := w835257 x 1
    rwa [map_one] at this
  have hL138: w003084 n f x y (1600*n^4) 1 := by
    have := w380132 (n := n) f x y 1
    rw [map_one, totalDegree_one, zero_add] at this
    exact w549299 (by omega) this
  have hL1: ∀ v ∈ T, ∀ g, logLeNatAbs (v g) = 0 := fun v w573381 => ((hT v).1 w573381).1.1
  have hfo: ∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ n := fun v w573381 =>
    (hI.2.1 v w573381).trans (by exact_mod_cast hP.w403806.2)
  have hL25: ∀ v ∈ T, w252062 v 1 ϖ := fun v w573381 => Or.inr (hL26 v w573381).1.ge
  have hz: ∀ v ∈ T, ∀ e, w098652 x e → w252062 v 0 e := fun v w573381 e he =>
    w508569 (hL1 v w573381) (hI.1 v w573381 e he)
  obtain ⟨_b, γ, _hb, hγ, w609581⟩ := hL17 (ϖ^n) 0 (w132043 hL20 n)
    (w135645 x) 1 (n*(30*n^4)) 0
    (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n - 1, by omega⟩
      exact w865723 hf hN hL20 hL30 k)
    (w156323 x y 0) (by unfold v258725; nlinarith) (by nlinarith)
    (fun v w573381 => w056846 (w325198 (hL25 v w573381) n)
      (by have := hfo v w573381; push_cast; linarith))
  have hsum: ∀ v ∈ T, w252062 v (v258725 n) ((∑ i, ∑ a, ε i a) - 1) := by
    intro v w573381
    have h1: ∑ i: Fin 4, ∑ a: Fin 7, (if (i, a) = cl v then (1: L) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun i a => if (i, a) = cl v then (1: L) else 0)]
      simp
    have h2: (∑ i, ∑ a, ε i a) - 1 =
        ∑ i, ∑ a, (ε i a - if (i, a) = cl v then (1: L) else 0) := by
      simp only [Finset.sum_sub_distrib, h1]
    rw [h2]
    refine w268030 (hL1 v w573381) _ _ fun i _ => w268030 (hL1 v w573381) _ _ fun a _ => ?_
    by_cases h: (i, a) = cl v
    · simp only [h, ↓reduceIte]
      rcases ((hL26 v w573381).2 i a).1 h.symm with h1 | h1
      · exact Or.inl (by rw [h1, sub_self])
      · exact Or.inr h1
    · simp only [h, ↓reduceIte, sub_zero]
      exact ((hL26 v w573381).2 i a).2 (Ne.symm h)
  obtain ⟨_b', η, w212117, hη, w341945⟩ := hL17 ((∑ i, ∑ a, ε i a) - 1) 0
    (w914705
      (w937175 _ _ fun i _ => w937175 _ _ fun a _ => (hL13 i a).1) hL155)
    (w135645 x) 1 (1600*n^4) 0
    (w149312 (w060126 _ _ fun i _ => w060126 _ _ fun a _ =>
      (hL13 i a).2.1) hL138)
    (w156323 x y 0) (by unfold v258725; nlinarith) (by nlinarith)
    (fun v w573381 => w056846 (hsum v w573381) (by have := hfo v w573381; push_cast; linarith))
  have hE: ∀ i a, ∃ e: Fin 4 → L, (∀ j, w026548 n f x y (e j)) ∧ (a ≠ 0 →
      ε i a*natDegreeNeEval c 1 x y i = ϖ*e 0+Polynomial.aeval x f*e 1 ∧
      ε i a*ϖ^(a: ℕ) = natDegreeNeEval c 1 x y i*e 2+Polynomial.aeval x f^7*e 3) := by
    intro i a
    by_cases ha: a = 0
    · exact ⟨0, fun _ => w404493 x y hn, fun h => absurd ha h⟩
    have hL202: (1: ℤ) ≤ ((a: ℕ): ℤ) := by
      have: (a: ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      omega
    have hL214: (a: ℕ) ≤ 6 := Nat.lt_succ_iff.1 a.isLt
    obtain ⟨k, hk⟩ : ∃ k, (a: ℕ) = k+1 := ⟨(a: ℕ) - 1, by omega⟩
    have hL170: w003084 n f x y (180*n^4) (ϖ^(a: ℕ)) := by
      rw [hk]
      exact w549299 (by nlinarith) (w865723 hf hN hL20 hL30 k)
    have hL22: ∀ v ∈ T, cl v = (i, a) → primrecSucc (v (natDegreeNeEval c 1 x y i)) = ((a: ℕ): ℤ) := by
      intro v w573381 h
      have hl := (hm v w573381).1
      rw [h] at hl
      exact hl.resolve_left ha
    obtain ⟨w747348, c1, hb1, hc1, h1⟩ := hL17 (ε i a*natDegreeNeEval c 1 x y i) ϖ
      (w838380 (hL13 i a).1 (hL43 i)) hL20 1 (1600*n^4+(1+12*n^4)) (30*n^4)
      (w434766 hf hN (w838380 (hL13 i a).1 (hL43 i)) (hL13 i a).2.1 (hL82 i))
      hL30 (by unfold v258725; nlinarith) (by nlinarith) (fun v w573381 => by
        refine w967533 ?_ (w709935 (v := v) (by rw [(hL26 v w573381).1]; norm_num))
        rw [(hL26 v w573381).1]
        by_cases h: cl v = (i, a)
        · refine w895586 (by linarith) (w496379 (hz v w573381 _ (hL13 i a).1)
            (Or.inr (hL22 v w573381 h).ge: w252062 v ((a: ℕ): ℤ) (natDegreeNeEval c 1 x y i)))
        · refine w895586 ?_
            (w496379 (((hL26 v w573381).2 i a).2 h) (hz v w573381 _ (hL43 i)))
          have: 7*(n: ℤ) ≤ v258725 n := by exact_mod_cast hnN
          linarith)
    obtain ⟨hL159, c2, hb2, w009678, h2⟩ := hL17 (ε i a*ϖ^(a: ℕ)) (natDegreeNeEval c 1 x y i)
      (w838380 (hL13 i a).1 (w132043 hL20 _)) (hL43 i) 7
      (1600*n^4+180*n^4) (1+12*n^4)
      (w434766 hf hN (w838380 (hL13 i a).1 (w132043 hL20 _))
        (hL13 i a).2.1 hL170) (hL82 i)
      (by unfold v258725; nlinarith) (by nlinarith) (fun v w573381 => by
        by_cases h: cl v = (i, a)
        · refine w967533 ?_ (w709935 (v := v) (by rw [hL22 v w573381 h]; omega))
          rw [hL22 v w573381 h]
          refine w895586 (by linarith) (w496379 (hz v w573381 _ (hL13 i a).1)
            (w325198 (hL25 v w573381) (a: ℕ)))
        · refine w056846 (w895586 ?_ (w496379 (((hL26 v w573381).2 i a).2 h)
            (w325198 (hL25 v w573381) (a: ℕ)))) (le_refl _)
          have := hfo v w573381
          have: 7*(n: ℤ) ≤ v258725 n := by exact_mod_cast hnN
          push_cast
          linarith)
    refine ⟨![w747348, c1, hL159, c2], fun j => ?_, fun _ => ⟨?_, ?_⟩⟩
    · fin_cases j
      · exact hb1
      · exact hc1
      · exact hb2
      · exact w009678
    · rw [h1, pow_one]; rfl
    · rw [h2]; rfl
  choose E hE using hE
  refine ⟨γ, η, E, hγ, hη, fun i a j => (hE i a).1 j, ?_, ?_, fun i a ha => (hE i a).2 ha⟩
  · linear_combination w609581
  · linear_combination w341945
theorem w688225 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {g: L} (hg: v g ≤ 1): 0 ≤ primrecSucc (v g) := by
  by_cases h0: v g = 0
  · simp [primrecSucc, h0]
  obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hl := w573381.1 g
  rw [← ht] at hg hl ⊢
  have h1: (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
  rw [h1, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one, Prod.Lex.le_iff,
    ofLex_zero] at hg
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases hg with hg | ⟨-, hg⟩
  · rw [hl] at hg
    exact absurd hg (lt_irrefl _)
  · simp only [Prod.snd_zero] at hg
    omega
theorem w589604 {R: Type} [CommRing R] [Algebra ℂ R] (P: MvPolynomial (Fin 2) ℂ)
    (u: R) (D: ℕ) (hP: ∀ m ∈ P.support, m 0+m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
      algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum: aeval ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support,
        Polynomial.C (algebraMap ℂ R (P.coeff m)*u^m 0)*Polynomial.X^m 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Polynomial.C_mul, Polynomial.C_pow]
    simp
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm: Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' hL0
      split_ifs with hD
      · exfalso
        apply hL0
        have h0: m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0: m 0 = 0 := by have := hP m hm'; omega
      have: m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl
theorem w324716 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ}
    {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L] [Algebra ℂ L] {x y: L}
    (hP: v932501 n c f Φ L x y): w098652 x y := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652
  set D := Φ.totalDegree with hD
  have hc0: Φ.coeff (Finsupp.single 1 D) ≠ 0 := by
    intro h0
    have hL2: Finsupp.degree (Finsupp.single (1: Fin 2) D) = D := by simp
    have htop := w589604 (R := ℂ) (homogeneousComponent D Φ) 1 D (fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with h
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
        omega
      · exact absurd rfl hm)
    rw [Polynomial.C_1] at htop
    obtain ⟨hnd, hsep, -⟩ := hP.inf _ rfl
    rw [coeff_homogeneousComponent, ite_eq_left_iff.2 (fun h => absurd hL2 h),
      Algebra.algebraMap_self_apply, h0] at htop
    rw [← hD] at hnd hsep
    have h2: (aeval ![1, Polynomial.X] (homogeneousComponent D Φ) :
        Polynomial ℂ).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hnd]
      exact htop.2
    rw [Polynomial.leadingCoeff_eq_zero] at h2
    exact Polynomial.not_separable_zero (h2 ▸ hsep)
  let ι: MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hι: Polynomial.aeval y (ι Φ) = aeval ![x, y] Φ := by
    have hh: (Polynomial.aeval y: Polynomial (Polynomial ℂ) →ₐ[Polynomial ℂ] L).toRingHom.comp
        ι.toRingHom = (aeval ![x, y]: MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        fin_cases i <;> simp [ι, RingHom.algebraMap_toAlgebra]
    exact congrArg (fun φ => φ Φ) hh
  obtain ⟨hle, hL14⟩ := w589604 (R := Polynomial ℂ) Φ Polynomial.X D
    (fun m hm => w757514 hm)
  have hL0: (ι Φ).coeff D ≠ 0 := by
    simp only [ι]
    rw [hL14, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa using hc0
  have hL110: (ι Φ).natDegree = D := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hL0
  have hlc: (ι Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 D)) := by
    rw [Polynomial.leadingCoeff, hL110]
    simp only [ι]
    rw [hL14, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hint := isIntegral_leadingCoeff_smul (ι Φ) y (by rw [hι]; exact hP.field.2.2.2.1)
  rw [hlc] at hint
  have := hint.smul (Polynomial.C (Φ.coeff (Finsupp.single 1 D))⁻¹)
  rwa [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_smul] at this
theorem w069430 {L: Type} [Field L] [Algebra ℂ L] {x y: L} (hy: w098652 x y)
    (A: MvPolynomial (Fin 2) ℂ): w098652 x (aeval ![x, y] A) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652 at hy ⊢
  have hx: IsIntegral (Polynomial ℂ) x := by
    have: algebraMap (Polynomial ℂ) L Polynomial.X = x := by simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  induction A using MvPolynomial.induction_on with
  | C q =>
    have: algebraMap (Polynomial ℂ) L (Polynomial.C q) =
        aeval ![x, y] (C q: MvPolynomial (Fin 2) ℂ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i <;> simpa
theorem w464715 {L: Type} [Field L] [Algebra ℂ L] {x e e' : L} (h: w098652 x e)
    (h' : w098652 x e'): w098652 x (e*e') := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652 at h h' ⊢
  exact h.mul h'
theorem w270286 {L: Type} [Field L] [Algebra ℂ L] {x e: L} (h: w098652 x e) (k: ℕ) :
    w098652 x (e^k) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold w098652 at h ⊢
  exact h.pow k
theorem w240806 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} {T: Finset (Valuation L Γ)} {cl: Valuation L Γ → Fin 4 × Fin 7} {ϖ: L}
    {ε: Fin 4 → Fin 7 → L} (hP: v932501 n c f Φ L x y) (hT: w591434 f x T) (hI: w469005 Φ f x T)
    (hL17: w448097 n f x y T) (hN: w865072 n f x y) (hA: w026782 n f x y T cl) (hL49: w360380 n x y)
    (hp: w644963 n f x y T cl ϖ ε): w361960 n f x y ϖ ε := by
  obtain ⟨A, w526915, w671926, hAv⟩ := hA
  obtain ⟨U, r, hr, w767853, w365926, w547085⟩ := hL49 A w671926
  obtain ⟨hL20, ⟨hL169, w174494, w114221⟩, -, hε, w573381⟩ := hp
  obtain ⟨hn, hDA, w170015, w801617, w198179, w815254⟩ := w354635 w526915 hP.cover.1.2.1
  have hAI: w098652 x (aeval ![x, y] A) := w069430 (w324716 hP) A
  have hL5: f ≠ 0 := by
    rintro rfl
    simp at w526915
  have hfm: f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 hL5
  have hL119: Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
    rw [← algebraMap_int_eq]
    exact Polynomial.aeval_map_algebraMap ℂ x f
  have key: ∀ i a, ∃ e0 e1: L, w026548 n f x y e0 ∧ w026548 n f x y e1 ∧
      ε i a*aeval ![x, y] A = ϖ^(v258725 n / v490912 a)*e0+Polynomial.aeval x f^v258725 n*e1 := by
    intro i a
    obtain ⟨hL41, ⟨hL176, hPε, w115246⟩, -⟩ := hε i a
    have hm1: 1 ≤ v490912 a := by fin_cases a <;> simp [v490912]
    have hL200: v490912 a ≤ 7 := by fin_cases a <;> simp [v490912]
    have hL217: 84 ≤ v258725 n := by unfold v258725; omega
    generalize hk: v258725 n / v490912 a = k
    have hL89: 1 ≤ k := by
      rw [← hk]
      exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
    have hL101: k ≤ v258725 n := hk ▸ Nat.div_le_self _ _
    have hL162: w003084 n f x y (k*(30*n^4)) (ϖ^k) := by
      refine hN (ϖ^k) (w270286 hL20 k)
        ((f.map (Int.castRingHom ℂ))^(2*n^2*(k - 1))) (hL169^k) _
        (pow_ne_zero _ hfm) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ w174494)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k - 1, by omega⟩
      rw [map_pow, w114221, map_pow, hL119, Nat.add_sub_cancel]
      ring
    have hL151: w003084 n f x y (1600*n^4+A.totalDegree) (ε i a*aeval ![x, y] A) :=
      ⟨hL176*A, (totalDegree_mul _ _).trans (Nat.add_le_add_right hPε _),
        by rw [map_mul, w115246]; ring⟩
    have hsum: 1600*n^4+A.totalDegree+k*(30*n^4) ≤ 10^5*n^6 := by
      have hL189: n^4 ≤ n^6 := Nat.pow_le_pow_right hn (by norm_num)
      have hL212: k*(30*n^4) ≤ 7560*n^6 := by
        calc k*(30*n^4) ≤ (252*n^2)*(30*n^4) :=
              Nat.mul_le_mul_right _ (hL101.trans w815254)
          _ = 7560*n^6 := by ring
      omega
    have hL111: ∀ v ∈ T, ε i a*aeval ![x, y] A = 0 ∨
        (ϖ^k ≠ 0 ∧ primrecSucc (v (ϖ^k)) ≤ primrecSucc (v (ε i a*aeval ![x, y] A))) ∨
        ((v258725 n: ℕ): ℤ)*primrecSucc (v (Polynomial.aeval x f)) ≤ primrecSucc (v (ε i a*aeval ![x, y] A)) := by
      intro v hL19
      by_cases hu: ε i a*aeval ![x, y] A = 0
      · exact Or.inl hu
      right; left
      have hL96: ε i a ≠ 0 := left_ne_zero_of_mul hu
      obtain ⟨hL25, hL22⟩ := w573381 v hL19
      have hL83: v ϖ ≠ 0 := by
        intro h
        rw [h] at hL25
        simp [primrecSucc] at hL25
      have hL120: ϖ ≠ 0 := (Valuation.ne_zero_iff v).1 hL83
      refine ⟨pow_ne_zero _ hL120, ?_⟩
      have hL123: PlaceImpl ℂ v := ((hT v).1 hL19).1
      rw [map_pow, w332082 hL83, hL25, map_mul,
        w415840 ((Valuation.ne_zero_iff v).2 hL96) ((Valuation.ne_zero_iff v).2 w671926)]
      have hε0: 0 ≤ primrecSucc (v (ε i a)) := w688225 hL123 (hI.1 v hL19 _ hL41)
      have hL46 := hAv v hL19
      by_cases hc: cl v = (i, a)
      · rw [hc] at hL46
        simp only at hL46
        rw [hk] at hL46
        push_cast
        linarith
      · rcases (hL22 i a).2 hc with h | h
        · exact absurd h hL96
        · have hk' : (k: ℤ) ≤ v258725 n := by exact_mod_cast hL101
          have: (0: ℤ) ≤ ((v258725 n / v490912 (cl v).2: ℕ): ℤ) := by positivity
          push_cast
          linarith
    obtain ⟨e0, e1, he0, he1, he⟩ := hL17 _ _ (w464715 hL41 hAI)
      (w270286 hL20 k) (v258725 n) _ _ hL151 hL162 le_rfl hsum hL111
    exact ⟨e0, e1, he0, he1, he⟩
  choose w465394 w926895 w076856 w400209 hE using key
  refine ⟨A, U, r, fun i a j => ![w465394 i a, w926895 i a] j, ?_, w170015, w365926.trans w801617, w526915, hr,
    w547085.trans w198179, w767853, ?_⟩
  · intro i a j
    fin_cases j
    · exact w076856 i a
    · exact w400209 i a
  · intro i a
    simpa using hE i a
end w123870
theorem w107560: w806347 := by
  intro n c f Φ L _ _ x y hP w614938
  obtain ⟨T, cl, hT, hL22, hs⟩ := w614938
  have hA := w123870.w006472 hP
  have hD := w123870.w984913 hP
  obtain ⟨hR, hN⟩ := w123870.w819336 hP hA.1 hD
  obtain ⟨hW, hL49⟩ := w123870.w833426 hP
  have hM := w123870.w684399 hP hT
  obtain ⟨hfx, hI0, hL12, hL21⟩ := w123870.w554845 hP hT
  have hI: w123870.w469005 Φ f x T := ⟨hI0, hL12, w123870.w439356 hT hfx hM hI0 hL12 hL21⟩
  have hres := w123870.w339445 hP hT hI
  have hm: w123870.w539031 c x y T cl := fun v w573381 => ⟨hL22 v w573381, hres v w573381⟩
  have hC := w123870.w545839 hP hT hm hs
  obtain ⟨hL17, ϖ, ε, hp⟩ := w123870.w814637 hP hT hM hI hR hN hW cl
  exact hA.2 ⟨ϖ, ε, hp.2.2.1, fun i a => (hp.2.2.2.1 i a).2.2,
    w123870.w029388 hP hT hm hI hL17 hN hp, w123870.w240806 hP hT hI hL17 hN hC hL49 hp⟩
end Arithmetic.LevelSeven.Field
end
end

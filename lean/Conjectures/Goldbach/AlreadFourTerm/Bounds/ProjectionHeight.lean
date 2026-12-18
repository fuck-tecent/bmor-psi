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

/- P.M26683 · PolynomialValueRadicals.ConstantZero -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w846737
theorem w810320 {k: Type} [Field k] (m: Fin 2 →₀ ℕ) (a: k) :
    monomial m a = C a*X 0^m 0*X 1^m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
theorem w876437 (m: Fin 2 →₀ ℕ): Finsupp.degree m = m 0+m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
def w589363 {k: Type} [Field k] (Q: MvPolynomial (Fin 2) k): Polynomial k :=
  aeval ![1, Polynomial.X] (homogeneousComponent Q.totalDegree Q)
def v458770 {k: Type} [Field k]: MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  aeval ![Polynomial.X, Polynomial.X*Polynomial.C Polynomial.X]
theorem w179974 {k: Type} [Field k] (m: Fin 2 →₀ ℕ) (a: k) :
    aeval ![1, Polynomial.X] (monomial m a) = Polynomial.C a*Polynomial.X^m 1 := by
  rw [w810320]
  simp [Polynomial.algebraMap_eq]
theorem w424574 {k: Type} [Field k] (Q: MvPolynomial (Fin 2) k) (d: ℕ) :
    (v458770 Q).coeff d = aeval ![1, Polynomial.X] (homogeneousComponent d Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a (w876437 m))]
    have e: v458770 (monomial m a) =
        Polynomial.C (Polynomial.C a*Polynomial.X^m 1)*Polynomial.X^(m 0+m 1) := by
      rw [w810320]
      simp [v458770, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [w179974]
    · simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]
theorem w742341 {k: Type} [Field k] (Q: MvPolynomial (Fin 2) k) :
    w589363 Q = (v458770 Q).coeff Q.totalDegree := (w424574 Q _).symm
theorem w171566 {k: Type} [Field k] (Q: MvPolynomial (Fin 2) k) :
    (v458770 Q).natDegree ≤ Q.totalDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [w424574, homogeneousComponent_eq_zero _ _ hN, map_zero]
theorem w567552 {k: Type} [Field k] (R: MvPolynomial (Fin 2) k) (N: ℕ)
    (h: ∀ m ∈ R.support, m 1 ≤ N) :
    (aeval ![(1: Polynomial k), Polynomial.X] R).natDegree ≤ N := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [w179974]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h m hm)
theorem w396049 {k: Type} [Field k] (Q: MvPolynomial (Fin 2) k) :
    (w589363 Q).natDegree ≤ Q.totalDegree := by
  refine w567552 _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · rw [w876437] at h
    omega
  · exact absurd rfl hm
theorem w134841 {k: Type} [Field k] (Q: MvPolynomial (Fin 2) k) :
    (w589363 Q).natDegree ≤ degreeOf 1 Q := by
  refine w567552 _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · exact monomial_le_degreeOf 1 (mem_support_iff.2 hm)
  · exact absurd rfl hm
theorem w012170 {k: Type} [Field k] (Φ G: MvPolynomial (Fin 2) k) (hΦ: Φ ≠ 0) (hG: G ≠ 0)
    (hn: (w589363 (Φ*G)).natDegree = (Φ*G).totalDegree) :
    (w589363 Φ).natDegree = Φ.totalDegree ∧ w589363 Φ ∣ w589363 (Φ*G) := by
  have hd := totalDegree_mul_of_isDomain hΦ hG
  have h1 := w396049 Φ
  have h2 := w396049 G
  by_cases h0: w589363 (Φ*G) = 0
  · rw [h0, Polynomial.natDegree_zero] at hn
    exact ⟨by omega, h0 ▸ dvd_zero _⟩
  have hsP: (v458770 (Φ*G)).natDegree = (Φ*G).totalDegree :=
    le_antisymm (w171566 _) (Polynomial.le_natDegree_of_ne_zero (by rw [← w742341]; exact h0))
  have hL20: v458770 Φ ≠ 0 := fun h => h0 (by rw [w742341, map_mul, h, zero_mul, Polynomial.coeff_zero])
  have hsG: v458770 G ≠ 0 := fun h => h0 (by rw [w742341, map_mul, h, mul_zero, Polynomial.coeff_zero])
  have hm := Polynomial.natDegree_mul hL20 hsG
  rw [← map_mul, hsP, hd] at hm
  have h3 := w171566 Φ
  have h4 := w171566 G
  have hL11: (v458770 Φ).natDegree = Φ.totalDegree := by omega
  have hL18: (v458770 G).natDegree = G.totalDegree := by omega
  have hL15: w589363 Φ = (v458770 Φ).leadingCoeff := by rw [w742341, Polynomial.leadingCoeff, hL11]
  have hL21: w589363 G = (v458770 G).leadingCoeff := by rw [w742341, Polynomial.leadingCoeff, hL18]
  have w188036: w589363 (Φ*G) = (v458770 (Φ*G)).leadingCoeff := by
    rw [w742341, Polynomial.leadingCoeff, hsP]
  rw [map_mul, Polynomial.leadingCoeff_mul, ← hL15, ← hL21] at w188036
  have hL1: w589363 Φ ≠ 0 := fun h => h0 (by rw [w188036, h, zero_mul])
  have hL3: w589363 G ≠ 0 := fun h => h0 (by rw [w188036, h, mul_zero])
  have hn' := Polynomial.natDegree_mul hL1 hL3
  rw [← w188036, hn, hd] at hn'
  exact ⟨by omega, ⟨w589363 G, w188036⟩⟩
theorem w668019 {k: Type} [Field k] {r: ℕ} (Φ: Fin r → MvPolynomial (Fin 2) k)
    (h: ∀ j, Φ j ≠ 0): (∏ j, Φ j).totalDegree = ∑ j, (Φ j).totalDegree := by
  have key: ∀ s: Finset (Fin r), (∏ j ∈ s, Φ j).totalDegree = ∑ j ∈ s, (Φ j).totalDegree := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        totalDegree_mul_of_isDomain (h j) (Finset.prod_ne_zero_iff.2 fun i _ => h i), ih]
  exact key _
theorem w267254 {k: Type} [Field k] (Φ: MvPolynomial (Fin 2) k) (hΦ: Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  push Not at h
  have e := totalDegree_eq_zero_iff_eq_C.1 (by omega: Φ.totalDegree = 0)
  apply hΦ.not_isUnit
  rw [e]
  refine (isUnit_iff_ne_zero.2 fun h0 => hΦ.ne_zero ?_).map C
  rw [e, h0, map_zero]
section
variable (P: MvPolynomial (Fin 2) ℂ) [hP: Fact (Irreducible P)]
local instance w088662: (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).2
    (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP.out)
abbrev w858269 := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}
abbrev w326116 := FractionRing (w858269 P)
abbrev ι: MvPolynomial (Fin 2) ℂ →+* w326116 P :=
  (algebraMap (w858269 P) (w326116 P)).comp (Ideal.Quotient.mk _)
theorem w150681 (g: w326116 P): ∃ p q, ι P q ≠ 0 ∧ g = ι P p / ι P q := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := w858269 P) g
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_, rfl⟩
  show algebraMap (w858269 P) (w326116 P) (Ideal.Quotient.mk _ q) ≠ 0
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
omit hP in
theorem w477337 (p: MvPolynomial (Fin 2) ℂ): ι P p = 0 ↔ P ∣ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  simp only [ι, RingHom.coe_comp, Function.comp_apply]
  exact (IsFractionRing.injective (w858269 P) (w326116 P)).eq_iff' (map_zero _)
omit hP in
theorem w359622 (c: ℂ): ι P (C c) = algebraMap ℂ (w326116 P) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (w858269 P) (w326116 P)]
  rfl
theorem w903254: ℂ⟮ι P (X 0), ι P (X 1)⟯ = ⊤ := by
  have h: ∀ p, ι P p ∈ ℂ⟮ι P (X 0), ι P (X 1)⟯ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [w359622]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
      fin_cases i <;> simp
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨p, q, -, rfl⟩ := w150681 P g
  exact div_mem (h p) (h q)
theorem w721981 (ht: Transcendental ℂ (ι P (X 0))): FiniteDimensional ℂ⟮ι P (X 0)⟯ (w326116 P) := by
  set x := ι P (X 0) with hx
  set y := ι P (X 1) with hy
  let σ: Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let φ: MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ⟮x⟯ := aeval fun _ => AdjoinSimple.gen ℂ x
  have hL12: Transcendental ℂ (AdjoinSimple.gen ℂ x) := by
    rw [← transcendental_algebraMap_iff (algebraMap ℂ⟮x⟯ (w326116 P)).injective,
      AdjoinSimple.algebraMap_gen]
    exact ht
  have hφ: Function.Injective φ :=
    (algebraicIndependent_unique_type_iff (x := fun _: Fin 1 => AdjoinSimple.gen ℂ x)).2 hL12
  let hL0: MvPolynomial (Fin 2) ℂ →ₐ[ℂ] w326116 P :=
    ((Polynomial.aeval y).restrictScalars ℂ).comp ((Polynomial.mapAlgHom φ).comp
      ((finSuccEquiv ℂ 1).toAlgHom.comp (rename σ)))
  have hL4: (hL0: MvPolynomial (Fin 2) ℂ →+* w326116 P) = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [show (C a: MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact (w359622 P a).symm
    · intro i
      fin_cases i
      · simp only [hL0, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e: (Equiv.swap (0: Fin 2) 1) 0 = Fin.succ (0: Fin 1) := by decide
        erw [e, finSuccEquiv_X_succ]
        simp [φ]
        rfl
      · simp only [hL0, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e: (Equiv.swap (0: Fin 2) 1) 1 = 0 := by decide
        erw [e, finSuccEquiv_X_zero]
        simp
        rfl
  let Q: Polynomial ℂ⟮x⟯ := Polynomial.map φ.toRingHom (finSuccEquiv ℂ 1 (rename σ P))
  have hQ: Q ≠ 0 := by
    intro h0
    have hP0: finSuccEquiv ℂ 1 (rename σ P) = 0 :=
      Polynomial.map_injective _ hφ (by rw [Polynomial.map_zero]; exact h0)
    have: P = 0 := rename_injective σ σ.injective
      ((finSuccEquiv ℂ 1).injective (by rw [hP0, map_zero, map_zero]))
    exact hP.out.ne_zero this
  have halg: IsAlgebraic ℂ⟮x⟯ y := by
    refine ⟨Q, hQ, ?_⟩
    have h1: hL0 P = ι P P := by rw [← hL4]; rfl
    have h2: ι P P = 0 := (w477337 P P).2 dvd_rfl
    rw [← h2, ← h1]
    rfl
  have htop: ℂ⟮x⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact w903254 P
  have hfin: FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional halg.isIntegral
  rw [htop] at hfin
  exact (topEquiv (F := ℂ⟮x⟯) (E := w326116 P)).toLinearEquiv.finiteDimensional
omit hP in
theorem w265354 (p: MvPolynomial (Fin 2) ℂ): aeval ![ι P (X 0), ι P (X 1)] p = ι P p := by
  have: (aeval ![ι P (X 0), ι P (X 1)]: MvPolynomial (Fin 2) ℂ →ₐ[ℂ] w326116 P).toRingHom = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [w359622]
    · intro i
      fin_cases i <;> simp
  exact congrArg (fun φ: MvPolynomial (Fin 2) ℂ →+* w326116 P => φ p) this
theorem v417229 (z: w326116 P) (hz: IsAlgebraic ℂ z): ∃ c: ℂ, algebraMap ℂ (w326116 P) c = z := by
  have hi: IsIntegral ℂ z := hz.isIntegral
  have h1: (minpoly ℂ z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi))
  exact minpoly.natDegree_eq_one_iff.1 h1
theorem w671201 (p: Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) p) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  have hsub: (p.coeff i • (X 0: MvPolynomial (Fin 2) ℂ)^i).support ⊆
      {Finsupp.single 0 i} := by
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    exact support_monomial_subset
  rw [Finset.mem_singleton.1 (hsub hi), Finsupp.single_apply]
  simp
theorem w136766 (hn: (w589363 P).natDegree = P.totalDegree) (hpos: 1 ≤ P.totalDegree) :
    Transcendental ℂ (ι P (X 0)) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hp0
  have e0 := Polynomial.aeval_algHom_apply (aeval ![ι P (X 0), ι P (X 1)])
    (X 0: MvPolynomial (Fin 2) ℂ) p
  simp only [aeval_X, Matrix.cons_val_zero] at e0
  rw [e0, w265354, w477337] at hp
  obtain ⟨G, hG⟩ := hp
  have hQ: Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) p ≠ 0 :=
    fun h => hp0 ((transcendental_iff.1 (transcendental_X ℂ (0: Fin 2))) p h)
  have hL3: G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hQ hG
  have hd := degreeOf_mul_eq (n := (1: Fin 2)) hP.out.ne_zero hL3
  rw [← hG, w671201] at hd
  have := w134841 P
  omega
end
theorem w831741 {R S: Type} [CommRing R] [CommRing S] {φ: R →+* S} (Q: MvPolynomial (Fin 2) R)
    (hφ: Function.Injective φ): (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hφ]
theorem w440814 {R S: Type} [CommRing R] [CommRing S] (φ: R →+* S) (Q: MvPolynomial (Fin 2) R)
    (d: ℕ): homogeneousComponent d (map φ Q) = map φ (homogeneousComponent d Q) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp
theorem w713835 (Ψ: MvPolynomial (Fin 2) ℤ) :
    w589363 (map (Int.castRingHom ℂ) Ψ) = (top Ψ).map (algebraMap ℚ ℂ) := by
  have hinj: Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [w589363, w831741 _ hinj, w440814, top]
  set hL0: MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
    (aeval ![(1: Polynomial ℚ), Polynomial.X]).toRingHom with hL4
  set hL2: MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
    (aeval ![(1: Polynomial ℂ), Polynomial.X]).toRingHom.comp (map (Int.castRingHom ℂ)) with w392273
  have h: hL0 = hL2 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int (hL0.comp C) (hL2.comp C)) a
    · intro i
      fin_cases i <;> simp [hL0, hL2]
  exact (congrArg (fun g => g (homogeneousComponent Ψ.totalDegree Ψ)) h).symm
def w051849 (K: Type) [Field K] (a b c: ℤ): MvPolynomial (Fin 2) K :=
  C (a: K)+C (b: K)*X 0+C (c: K)*X 1
theorem w695088 {K: Type} [Field K] (a b c: ℤ): (w051849 K a b c).totalDegree ≤ 1 := by
  unfold w051849
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans zero_le_one
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
theorem w145426 {K: Type} [Field K] [CharZero K] (a b c: ℤ) (r: K) (h: w051849 K a b c = C r) :
    b = 0 ∧ c = 0 := by
  have e1 := congrArg (eval ![(0: K), 0]) h
  have e2 := congrArg (eval ![(1: K), 0]) h
  have w694113 := congrArg (eval ![(0: K), 1]) h
  simp only [w051849, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero] at e1 e2 w694113
  constructor
  · exact_mod_cast (show (b: K) = 0 by linear_combination e2 - e1)
  · exact_mod_cast (show (c: K) = 0 by linear_combination w694113 - e1)
theorem w307719 {F: Type} [Field F] [CharZero F] (x y: F) (a b c: ℤ) :
    aeval ![x, y] (w051849 ℚ a b c) = (a: F)+b*x+c*y := by
  simp [w051849]
theorem w197032 (a b c: ℤ): map (algebraMap ℚ ℂ) (w051849 ℚ a b c) = w051849 ℂ a b c := by
  simp [w051849]
theorem w746789 (Ψ: MvPolynomial (Fin 2) ℤ) :
    map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) Ψ) = map (Int.castRingHom ℂ) Ψ := by
  rw [MvPolynomial.map_map]
  congr 1
theorem w433610 (R: MvPolynomial (Fin 2) ℚ) (u v: Polynomial ℚ) :
    aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)] (map (algebraMap ℚ ℂ) R) =
      (aeval ![u, v] R).map (algebraMap ℚ ℂ) := by
  set hL0: MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]).toRingHom.comp
      (map (algebraMap ℚ ℂ)) with hL4
  set hL2: MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp (aeval ![u, v]).toRingHom with w392273
  have h: hL0 = hL2 := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat (hL0.comp C) (hL2.comp C)) r
    · intro i
      fin_cases i <;> simp [hL0, hL2]
  exact congrArg (fun g => g R) h
theorem w077081 {K: Type} [Field K] (ℓ P: MvPolynomial (Fin 2) K) (u v: Polynomial K)
    (j: Polynomial K →ₐ[K] MvPolynomial (Fin 2) K) (h0: ℓ ∣ X 0 - j u) (h1: ℓ ∣ X 1 - j v)
    (hP: aeval ![u, v] P = 0): ℓ ∣ P := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have key: (Ideal.Quotient.mkₐ K (Ideal.span {ℓ})) =
      ((Ideal.Quotient.mkₐ K (Ideal.span {ℓ})).comp j).comp (aeval ![u, v]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h0
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h1
  have := congrArg (fun φ => φ P) key
  simp only [AlgHom.comp_apply, hP, map_zero, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this
theorem v901826 (a b c: ℤ) (hbc: ¬ (b = 0 ∧ c = 0)) :
    ∃ (u v: Polynomial ℚ) (j: Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ),
      w051849 ℚ a b c ∣ X 0 - j u ∧ w051849 ℚ a b c ∣ X 1 - j v ∧ aeval ![u, v] (w051849 ℚ a b c) = 0 := by
  by_cases hc: c = 0
  · subst hc
    have hb: b ≠ 0 := fun h => hbc ⟨h, rfl⟩
    have hb' : (b: ℚ) ≠ 0 := by exact_mod_cast hb
    have e1: C (b: ℚ)*C (b: ℚ)⁻¹ = (1: MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    have e2: Polynomial.C (b: ℚ)*Polynomial.C (b: ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    refine ⟨Polynomial.C (-(a: ℚ) / b), Polynomial.X, Polynomial.aeval (X 1), ⟨C (b: ℚ)⁻¹, ?_⟩,
      ⟨0, by simp⟩, ?_⟩
    · simp only [w051849, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_mul,
        map_neg, Int.cast_zero, map_zero, zero_mul, add_zero]
      linear_combination (-(X 0: MvPolynomial (Fin 2) ℚ))*e1
    · simp only [w051849, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Polynomial.algebraMap_eq, div_eq_mul_inv, Int.cast_zero, map_zero, zero_mul, add_zero,
        map_neg]
      linear_combination (-(Polynomial.C (a: ℚ)))*e2
  · have hc' : (c: ℚ) ≠ 0 := by exact_mod_cast hc
    have e1: C (c: ℚ)*C (c: ℚ)⁻¹ = (1: MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    have e2: Polynomial.C (c: ℚ)*Polynomial.C (c: ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    refine ⟨Polynomial.X, Polynomial.C (-(a: ℚ) / c)+Polynomial.C (-(b: ℚ) / c)*Polynomial.X,
      Polynomial.aeval (X 0), ⟨0, by simp⟩, ⟨C (c: ℚ)⁻¹, ?_⟩, ?_⟩
    · simp only [w051849, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(X 1: MvPolynomial (Fin 2) ℚ))*e1
    · simp only [w051849, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(Polynomial.C (a: ℚ)+Polynomial.C (b: ℚ)*Polynomial.X))*e2
theorem w135957 {F: Type} [Field F] [CharZero F] (Ψ: MvPolynomial (Fin 2) ℤ)
    (hirr: Irreducible (map (Int.castRingHom ℚ) Ψ)) (x y: F) (hL13: aeval ![x, y] Ψ = 0)
    (Φ: MvPolynomial (Fin 2) ℂ) (hΦ: ¬ IsUnit Φ) (hdvd: Φ ∣ map (Int.castRingHom ℂ) Ψ)
    (a b c: ℤ) (w573381: (a: F)+b*x+c*y ≠ 0): ¬ Φ ∣ w051849 ℂ a b c := by
  intro hl
  by_cases hbc: b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have ha: (a: ℂ) ≠ 0 := by
      intro h
      apply w573381
      have: a = 0 := by exact_mod_cast h
      simp [this]
    apply hΦ
    refine isUnit_of_dvd_unit hl ?_
    have e: w051849 ℂ a 0 0 = C (a: ℂ) := by simp [w051849]
    rw [e]
    exact (isUnit_iff_ne_zero.2 ha).map C
  have hL7: w051849 ℂ a b c ≠ 0 := fun h0 => hbc (w145426 (K := ℂ) a b c 0 (by rw [h0, map_zero]))
  obtain ⟨G', hG'⟩ := hl
  have hL1: Φ ≠ 0 := by rintro rfl; rw [zero_mul] at hG'; exact hL7 hG'
  have hL8: G' ≠ 0 := by rintro rfl; rw [mul_zero] at hG'; exact hL7 hG'
  have hd := totalDegree_mul_of_isDomain hL1 hL8
  rw [← hG'] at hd
  have hL26 := w695088 (K := ℂ) a b c
  have hpos: 1 ≤ Φ.totalDegree := by
    by_contra h
    push Not at h
    have e := totalDegree_eq_zero_iff_eq_C.1 (by omega: Φ.totalDegree = 0)
    apply hΦ
    rw [e]
    refine (isUnit_iff_ne_zero.2 fun h0 => hL1 ?_).map C
    rw [e, h0, map_zero]
  obtain ⟨g, w779249⟩ : ∃ g, G' = C g := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  have hg: g ≠ 0 := by rintro rfl; apply hL8; rw [w779249, map_zero]
  have hL19: w051849 ℂ a b c ∣ map (Int.castRingHom ℂ) Ψ := by
    refine dvd_trans ⟨C g⁻¹, ?_⟩ hdvd
    rw [hG', w779249, mul_assoc, ← map_mul, mul_inv_cancel₀ hg, map_one, mul_one]
  obtain ⟨u, v, j, h0, h1, hℓ⟩ := v901826 a b c hbc
  have hρ: aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]
      (map (Int.castRingHom ℂ) Ψ) = 0 := by
    obtain ⟨H, hH⟩ := hL19
    rw [hH, map_mul, ← w197032, w433610, hℓ, Polynomial.map_zero, zero_mul]
  rw [← w746789, w433610] at hρ
  have hL24: aeval ![u, v] (map (Int.castRingHom ℚ) Ψ) = 0 :=
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by rw [hρ, Polynomial.map_zero])
  obtain ⟨H, hH⟩ := w077081 _ _ u v j h0 h1 hL24
  rcases hirr.isUnit_or_isUnit hH with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    exact hbc (w145426 a b c r hr)
  · obtain ⟨r, hr0, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    apply w573381
    have e := congrArg (aeval ![x, y]) hH
    rw [← algebraMap_int_eq, aeval_map_algebraMap, hL13, map_mul, hr, aeval_C, w307719] at e
    have hr' : algebraMap ℚ F r ≠ 0 := (map_ne_zero _).2 hr0.ne_zero
    exact (mul_eq_zero.1 e.symm).resolve_right hr'
theorem w848993 {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ G P: MvPolynomial (Fin 2) ℂ}
    (h: v665085 c f P) (hP: Φ*G = P): v665085 c f Φ := by
  intro x y h0 h1
  subst hP
  apply h x y (by rw [map_mul, h0, zero_mul])
  rcases h1 with h1 | h1
  · left
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h0, h1]
    ring
  · exact Or.inr h1
theorem w530248 {R: Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (P: R)
    (h0: P ≠ 0) (h1: ¬ IsUnit P): ∃ l: List R, l.prod = P ∧ ∀ q ∈ l, Irreducible q := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h0
  have hL25: UniqueFactorizationMonoid.factors P ≠ 0 := by
    intro h
    apply h1
    rw [h, Multiset.prod_zero, one_mul] at hu
    rw [← hu]
    exact u.isUnit
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hL25
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hirr: ∀ q ∈ UniqueFactorizationMonoid.factors P, Irreducible q :=
    fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨(a*u) :: t.toList, ?_, ?_⟩
  · rw [List.prod_cons, Multiset.prod_toList, ← hu, ht, Multiset.prod_cons]
    ring
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Associated.irreducible ⟨u, rfl⟩ (hirr a ha)
    · exact hirr q (by rw [ht]; exact Multiset.mem_cons_of_mem (Multiset.mem_toList.1 hq))
local instance (P : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible P)] : (Ideal.span {P}).IsPrime := w088662 P
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem w798933 {F: Type} [Field F] [NumberField F] {n: ℕ} {Ψ: MvPolynomial (Fin 2) ℤ}
    {c: Fin 4 → Fin 3 → ℤ} {s: Fin 4 → F} {b x y: F} (hF: Frame n Ψ c s b x y)
    {f: Polynomial ℤ} (hf: v721114 n f) (hcov: v665085 c f (map (Int.castRingHom ℂ) Ψ))
    (hP0: map (Int.castRingHom ℂ) Ψ ≠ 0) {Φ G: MvPolynomial (Fin 2) ℂ} (hΦ: Irreducible Φ)
    (hG: Φ*G = map (Int.castRingHom ℂ) Ψ) :
    ∃ (L: Type) (_: Field L) (_: Algebra ℂ L) (x y: L), v932501 n c f Φ L x y := by
  have: Fact (Irreducible Φ) := ⟨hΦ⟩
  have hL1 := hΦ.ne_zero
  have hL3: G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hP0 hG.symm
  have hinj: Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hL22: (w589363 (Φ*G)).natDegree = (Φ*G).totalDegree := by
    rw [hG, w713835, Polynomial.natDegree_map, w831741 _ hinj]
    exact hF.inf.1
  obtain ⟨hL10, hdvd⟩ := w012170 Φ G hL1 hL3 hL22
  rw [hG, w713835] at hdvd
  have hpos := w267254 Φ hΦ
  have hL14: Φ.totalDegree ≤ n := by
    have h1 := totalDegree_mul_of_isDomain hL1 hL3
    rw [hG, w831741 _ hinj] at h1
    have h2 := hF.size.1.1
    omega
  have hL5 := w136766 Φ hL10 hpos
  refine ⟨w326116 Φ, inferInstance, inferInstance, ι Φ (X 0), ι Φ (X 1),
    ⟨⟨hΦ, hL14⟩, ?_, hF.gEqInl, ⟨hf, w848993 hcov hG⟩, ?_⟩⟩
  · intro t ht
    rw [ht]
    refine ⟨hL10, (hF.inf.2.1.map (f := algebraMap ℚ ℂ)).of_dvd hdvd, fun i => ?_⟩
    have h3 := (hF.inf.2.2 i).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    rw [Polynomial.coe_mapRingHom] at h3
    have h4 := h3.of_isCoprime_of_dvd_left hdvd
    convert h4 using 2 <;> simp [natDegreeNeEval, w589363]
  · have hι: ∀ a b' c' : ℤ, ι Φ (w051849 ℂ a b' c') =
        (a: w326116 Φ)*1+b' * ι Φ (X 0)+c' * ι Φ (X 1) := by
      intro a b' c'
      simp [w051849]
    have w573381: ∀ a b' c' : ℤ, (a: F)+b' * x+c' * y ≠ 0 →
        (a: w326116 Φ)*1+b' * ι Φ (X 0)+c' * ι Φ (X 1) ≠ 0 := by
      intro a b' c' h h0
      rw [← hι, w477337] at h0
      exact w135957 Ψ hF.w403806 x y hF.point.2.2 Φ hΦ.not_isUnit ⟨G, hG.symm⟩ a b' c' h h0
    refine ⟨⟨⟨_, hL5, w721981 Φ hL5⟩, v417229 Φ⟩, hL5, w903254 Φ,
      by rw [w265354, (w477337 Φ Φ).2 dvd_rfl], ?_, fun i => ?_, fun i j hij => ?_⟩
    · have e: ∀ j, (∑ i, (c i j: w326116 Φ)) = 0 := fun j => by
        rw [← Int.cast_sum, hF.sum j, Int.cast_zero]
      simp only [natDegreeNeEval, Finset.sum_add_distrib, ← Finset.sum_mul, e, zero_mul, add_zero]
    · refine w573381 _ _ _ fun h => hF.point.1.2.1 i ?_
      rw [hF.point.2.1 i]
      simp only [natDegreeNeEval, mul_one]
      rw [h, mul_zero]
    · have h4 := w573381 (c i 0+c j 0) (c i 1+c j 1) (c i 2+c j 2) (fun h => by
        apply hF.point.1.2.2 i j hij
        rw [hF.point.2.1 i, hF.point.2.1 j]
        simp only [natDegreeNeEval]
        push_cast at h
        linear_combination b*h)
      intro h5
      apply h4
      simp only [natDegreeNeEval] at h5
      push_cast
      linear_combination h5
end w846737
theorem w846737: v265048 := by
  intro F _ _ n Ψ c s b x y hF f hf hcov
  have hL9: Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hL16: Ψ ≠ 0 := by
    rintro rfl
    exact hF.w403806.ne_zero (map_zero _)
  have hP0: map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h
    exact hL16 (map_injective _ hL9 (by rw [h, map_zero]))
  have hL23: (map (Int.castRingHom ℂ) Ψ).totalDegree = Ψ.totalDegree :=
    w846737.w831741 _ hL9
  have hpos: 1 ≤ Ψ.totalDegree := by
    have := w846737.w267254 _ hF.w403806
    rwa [w846737.w831741 _ Int.cast_injective] at this
  have hL17: ¬ IsUnit (map (Int.castRingHom ℂ) Ψ) := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have: (map (Int.castRingHom ℂ) Ψ).totalDegree = 0 := by rw [hr, totalDegree_C]
    omega
  obtain ⟨l, w818430, w483934⟩ := w846737.w530248 _ hP0 hL17
  have hL6: ∏ j: Fin l.length, l.get j = map (Int.castRingHom ℂ) Ψ := by
    rw [← Fin.prod_ofFn, List.ofFn_get, w818430]
  have hmem: ∀ j: Fin l.length, Irreducible (l.get j) := fun j => w483934 _ (List.get_mem l j)
  refine ⟨l.length, ?_, fun j => l.get j, hL6, fun j => ?_⟩
  · have hsum := w846737.w668019 (fun j => l.get j) fun j => (hmem j).ne_zero
    rw [hL6, hL23] at hsum
    calc l.length = ∑ _j: Fin l.length, 1 := by simp
      _ ≤ ∑ j: Fin l.length, (l.get j).totalDegree :=
        Finset.sum_le_sum fun j _ => w846737.w267254 _ (hmem j)
      _ = Ψ.totalDegree := hsum.symm
      _ ≤ n := hF.size.1.1
  · obtain ⟨G, hG⟩ := Finset.dvd_prod_of_mem (fun j => l.get j) (Finset.mem_univ j)
    rw [hL6] at hG
    exact w846737.w798933 hF hf hcov hP0 (hmem j) hG.symm
end Arithmetic.LevelSeven.Field
end
end

/- P.M60259 · PolynomialValueRadicals.CenterInvariant -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w754596
variable {F: Type} [Field F] [NumberField F]
lemma v171196 (w: FinitePlace F) (a b: F) :
    w a ≤ w b ↔ w.maximalIdeal.valuation F a ≤ w.maximalIdeal.valuation F b := by
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le
lemma v599491 (w: FinitePlace F) (a b: F) :
    w a < w b ↔ w.maximalIdeal.valuation F a < w.maximalIdeal.valuation F b := by
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).lt_iff_lt
lemma w023496 (w: FinitePlace F) (q: F)
    (h: w.maximalIdeal.valuation F q ≤ WithZero.exp (-7: ℤ)) :
    w q*(Ideal.absNorm w.maximalIdeal.asIdeal: ℝ)^7 ≤ 1 := by
  have hm := (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).monotone h
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at hm
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']
  change _ ≤ _^(-7: ℤ) at hm
  have hN: (0: ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal: ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).trans' one_pos
  have hc := NNReal.coe_le_coe.2 hm
  push_cast at hc
  calc _ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal: ℝ)^(-7: ℤ) *
        (Ideal.absNorm w.maximalIdeal.asIdeal: ℝ)^7 :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 1 := by rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (by positivity)]
lemma w949289 (s: Fin 4 → F) (hs: ∀ i, s i ≠ 0) :
    {w: FinitePlace F | ∃ i, w (s i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hs i)).subset ?_
  rintro w ⟨i, hi⟩
  exact Set.mem_iUnion.2 ⟨i, Function.mem_mulSupport.2 hi⟩
def w805518 (s: Fin 4 → F) (v: HeightOneSpectrum (𝓞 F)): Prop :=
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7: ℤ) < v.valuation F (s i / s j)
def detLog (s: Fin 4 → F) (w: FinitePlace F) (i: Fin 4): ℝ := Real.log (⨆ k, w (s k / s i))
lemma w738520 (s: Fin 4 → F) (hs: ∀ i, s i ≠ 0) (w: FinitePlace F) (i: Fin 4) :
    1 ≤ ⨆ k, w (s k / s i) :=
  le_ciSup_of_le (Set.finite_range _).bddAbove i (by rw [div_self (hs i), map_one])
lemma w459548 (s: Fin 4 → F) (hs: ∀ i, s i ≠ 0) (w: FinitePlace F) (i: Fin 4) :
    0 ≤ detLog s w i :=
  Real.log_nonneg (w738520 s hs w i)
lemma w604872 (y: Fin 4 → F) (i₀: Fin 4) (h1: y i₀ = 1)
    (S: Finset (FinitePlace F)) (hS: ∀ w ∉ S, ⨆ k, w (y k) = 1) :
    ∑ w ∈ S, Real.log (⨆ k, w (y k)) ≤ logHeight y := by
  have hy: y ≠ 0 := fun h => one_ne_zero (h1.symm.trans (congrFun h i₀))
  have hinf: ∀ v: InfinitePlace F, 1 ≤ ⨆ k, v (y k) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by rw [h1, map_one])
  have hfin: ∀ w: FinitePlace F, 1 ≤ ⨆ k, w (y k) := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by rw [h1, map_one])
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    finprod_eq_prod_of_mulSupport_subset (s := S) _
      (fun w hw => by_contra fun h => hw (hS w h))]
  have hA: 1 ≤ ∏ v: InfinitePlace F, (⨆ k, v (y k))^v.mult :=
    Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hinf v)
  have hB: 0 < ∏ w ∈ S, ⨆ k, w (y k) := Finset.prod_pos fun w _ => zero_lt_one.trans_le (hfin w)
  rw [Real.log_mul (zero_lt_one.trans_le hA).ne' hB.ne',
    Real.log_prod (fun w _ => (zero_lt_one.trans_le (hfin w)).ne')]
  have := Real.log_nonneg hA
  linarith
lemma w648800 (s: Fin 4 → F) (hs: ∀ i, s i ≠ 0) (i: Fin 4) (S: Finset (FinitePlace F))
    (hS: ∀ w, (∃ i, w (s i) ≠ 1) → w ∈ S) :
    ∑ w ∈ S, detLog s w i ≤ logHeight s := by
  have h := w604872 (fun k => s k / s i) i (div_self (hs i)) S (by
    intro w hw
    have hk: ∀ k, w (s k) = 1 := fun k => by
      by_contra h
      exact hw (hS w ⟨k, h⟩)
    simp [map_div₀, hk])
  have heq: logHeight (fun k => s k / s i) = logHeight s := by
    rw [show (fun k => s k / s i) = (s i)⁻¹ • s by funext k; simp [div_eq_inv_mul],
      logHeight_smul_eq_logHeight _ (inv_ne_zero (hs i))]
  unfold detLog
  linarith
lemma w757149 (s: Fin 4 → F) (hs: ∀ i, s i ≠ 0) (w: FinitePlace F) (i: Fin 4)
    (hi: w (s i) ≠ w (s 0)) (hW: ¬ w805518 s w.maximalIdeal) :
    7*Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ∑ i, detLog s w i := by
  obtain ⟨j, hj⟩ := Finite.exists_max (fun k => w (s k))
  obtain ⟨a, ha⟩ : ∃ a, w (s a) < w (s j) := by
    by_contra! H
    exact hi ((le_antisymm (hj i) (H i)).trans (le_antisymm (hj 0) (H 0)).symm)
  have hpj: 0 < w (s j) := FinitePlace.pos_iff.2 (hs j)
  have hlt: w.maximalIdeal.valuation F (s a / s j) < 1 := by
    have: w (s a / s j) < w 1 := by
      rw [map_div₀, map_one, div_lt_one hpj]
      exact ha
    rwa [v599491, Valuation.map_one] at this
  have hle: w.maximalIdeal.valuation F (s a / s j) ≤ WithZero.exp (-7: ℤ) := by
    by_contra! h7
    exact hW ⟨a, j, fun k => (v171196 w _ _).1 (hj k), hlt, h7⟩
  have h7 := w023496 w _ hle
  have hpos: 0 < w (s a / s j) := FinitePlace.pos_iff.2 (div_ne_zero (hs a) (hs j))
  have hN: (0: ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal: ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).trans' one_pos
  have h1: (Ideal.absNorm w.maximalIdeal.asIdeal: ℝ)^7 ≤ w (s j / s a) := by
    rw [show s j / s a = (s a / s j)⁻¹ by rw [inv_div], map_inv₀, ← one_div, le_div_iff₀ hpos]
    linarith [mul_comm (w (s a / s j)) ((Ideal.absNorm w.maximalIdeal.asIdeal: ℝ)^7)]
  have h2: w (s j / s a) ≤ ⨆ k, w (s k / s a) :=
    le_ciSup (Set.finite_range (fun k => w (s k / s a))).bddAbove j
  have h3: 7*Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ detLog s w a := by
    unfold detLog
    calc 7*Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        = Real.log ((Ideal.absNorm w.maximalIdeal.asIdeal: ℝ)^7) := by
          rw [Real.log_pow]; norm_num
      _ ≤ _ := Real.log_le_log (by positivity) (h1.trans h2)
  exact h3.trans (Finset.single_le_sum (fun k _ => w459548 s hs w k) (Finset.mem_univ a))
lemma v233583 (s: Fin 4 → F) (hs: ∀ i, s i ≠ 0) (P: FinitePlace F → Prop)
    (hP: ∀ w, P w → ∃ i, w (s i) ≠ w (s 0)) :
    (∑ᶠ (w: FinitePlace F) (_: P w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      smallOrderWeight s+4 / 7*logHeight s := by
  set S := (w949289 s hs).toFinset with w677583
  have hS: ∀ w, (∃ i, w (s i) ≠ 1) → w ∈ S := fun w hw => (Set.Finite.mem_toFinset _).2 hw
  have hL2: ∀ w, P w → w ∈ S := by
    intro w hw
    obtain ⟨i, hi⟩ := hP w hw
    apply hS
    by_contra! H
    exact hi ((H i).trans (H 0).symm)
  have hL0: ∀ w: FinitePlace F, w805518 s w.maximalIdeal → w ∈ S := by
    rintro w ⟨i, j, -, hlt, -⟩
    apply hS
    by_contra! H
    have := (v599491 w (s i / s j) 1).2 (by rwa [Valuation.map_one])
    rw [map_div₀, H i, H j, map_one] at this
    norm_num at this
  have hN: ∀ w: FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm _).le)
  have e1: (∑ᶠ (w: FinitePlace F) (_: P w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
      ∑ w ∈ S.filter P, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    finsum_cond_eq_sum_of_cond_iff _ fun {w} _ => by
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hL2 w h, h⟩, fun h => h.2⟩
  have e2: smallOrderWeight s = ∑ w ∈ S.filter (fun w => w805518 s w.maximalIdeal),
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    change v655071 (w805518 s) = _
    unfold v655071
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum]
    simp only [FinitePlace.equivHeightOneSpectrum_apply]
    exact finsum_cond_eq_sum_of_cond_iff _ fun {w} _ => by
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hL0 w h, h⟩, fun h => h.2⟩
  rw [e1, e2, ← Finset.sum_filter_add_sum_filter_not (S.filter P)
    (fun w => w805518 s w.maximalIdeal)]
  have i1Impl: ∑ w ∈ (S.filter P).filter (fun w => w805518 s w.maximalIdeal),
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ w ∈ S.filter (fun w => w805518 s w.maximalIdeal),
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => hN w
    intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1.1, hw.2⟩
  have hL4: 7 * ∑ w ∈ (S.filter P).filter (fun w => ¬ w805518 s w.maximalIdeal),
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ 4*logHeight s := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ w ∈ (S.filter P).filter (fun w => ¬ w805518 s w.maximalIdeal), ∑ i, detLog s w i :=
          Finset.sum_le_sum fun w hw => by
            simp only [Finset.mem_filter] at hw
            obtain ⟨i, hi⟩ := hP w hw.1.2
            exact w757149 s hs w i hi hw.2
      _ ≤ ∑ w ∈ S, ∑ i, detLog s w i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun w _ _ => Finset.sum_nonneg fun i _ => w459548 s hs w i
      _ = ∑ i, ∑ w ∈ S, detLog s w i := Finset.sum_comm
      _ ≤ ∑ _i: Fin 4, logHeight s := Finset.sum_le_sum fun i _ => w648800 s hs i S hS
      _ = 4*logHeight s := by simp
  linarith
def algebraMapLeMul: Fin 4 × Fin 3 → F := fun p =>
  (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]: Fin 4 → Fin 3 → F) p.1 p.2
lemma w822826: logHeight (algebraMapLeMul (F := F)) = 0 := by
  have hL3: (algebraMapLeMul (F := F)) ≠ 0 := fun h => by
    have := congrFun h (0, 0)
    simp [algebraMapLeMul] at this
  have h1: ∀ f: AbsoluteValue F ℝ, ⨆ p, f (algebraMapLeMul p) = 1 := by
    intro f
    apply le_antisymm
    · apply ciSup_le
      intro p
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [algebraMapLeMul]
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove (0, 0) (by simp [algebraMapLeMul])
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hL3]
  simp only [FinitePlace.coe_apply, InfinitePlace.coe_apply, h1]
  simp
lemma w345552 (s: Fin 4 → F) (hs: IsNondegenerateZeroSum s) :
    logHeight s ≤ logHeight (Fin.cons 1 ![s 1 / s 0, s 2 / s 0]: Fin (2+1) → F) +
      finrank ℚ F*Real.log 3 := by
  have h0: s 0 ≠ 0 := hs.2.1 0
  have hsum := hs.1
  simp only [Fin.sum_univ_four] at hsum
  have key: (fun j => ∑ i, algebraMapLeMul (j, i) *
      (Fin.cons 1 ![s 1 / s 0, s 2 / s 0]: Fin (2+1) → F) i) = (s 0)⁻¹ • s := by
    funext j
    fin_cases j <;> simp [algebraMapLeMul, Fin.sum_univ_three] <;> field_simp <;> linear_combination -hsum
  have h := logHeight_linearMap_apply_le (algebraMapLeMul (F := F))
    (Fin.cons 1 ![s 1 / s 0, s 2 / s 0]: Fin (2+1) → F)
  rw [key, logHeight_smul_eq_logHeight _ (inv_ne_zero h0), w822826,
    totalWeight_eq_finrank] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat, add_zero] at h
  linarith
end w754596
theorem w754596: w932892 := by
  intro e C hT F _ _ s hs
  have h0: s 0 ≠ 0 := hs.2.1 0
  have hsum := hs.1
  simp only [Fin.sum_univ_four] at hsum
  rcases hT 3 2 (by norm_num) F ![s 1 / s 0, s 2 / s 0] with hH | hB
  · exact Or.inl hH
  right
  have hA := w754596.w345552 s hs
  have hK := w754596.v233583 s hs.2.1
    (fun w: FinitePlace F => w (1 + ∑ i, ![s 1 / s 0, s 2 / s 0] i) ≠ 1 ∨
      ∃ i, w (![s 1 / s 0, s 2 / s 0] i) ≠ 1) (by
    rintro w (h | ⟨i, h⟩)
    · refine ⟨3, fun h3 => h ?_⟩
      have: 1 + ∑ i, ![s 1 / s 0, s 2 / s 0] i = -(s 3 / s 0) := by
        simp [Fin.sum_univ_two]
        field_simp
        linear_combination hsum
      rw [this, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply, map_div₀, h3,
        div_self (FinitePlace.pos_iff.2 h0).ne']
    · fin_cases i
      · refine ⟨1, fun h1 => h ?_⟩
        simp [map_div₀, h1, div_self (FinitePlace.pos_iff.2 h0).ne']
      · refine ⟨2, fun h1 => h ?_⟩
        simp [map_div₀, h1, div_self (FinitePlace.pos_iff.2 h0).ne'])
  have hW: 0 ≤ smallOrderWeight s := finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
  have hdisc: (1: ℝ) ≤ |(discr F: ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hD: 0 ≤ (C 3 (finrank ℚ F): ℝ)*(1+Real.log |(discr F: ℝ)|) :=
    mul_nonneg (by positivity) (by linarith [Real.log_nonneg hdisc])
  have hL1: Real.log 3 < 2 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num: (0: ℝ) < 3) (by norm_num)
    linarith
  have hd: (0: ℝ) ≤ finrank ℚ F := by positivity
  have hl := mul_le_mul_of_nonneg_left hL1.le hd
  rw [show (1+1 / ((3: ℕ)+1: ℝ)) = 5 / 4 by norm_num] at hB
  linarith
end Arithmetic.LevelSeven.Field
end
end

/- P.M82770 · PolynomialValueRadicals.ExistsLift -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w262877
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w984606 {ι k K: Type*} [Field k] [Field K] [Algebra k K] {a: ι → K}
    {F p: MvPolynomial ι k} (hF: Irreducible F) (i: ι)
    (H: AlgebraicIndependent k fun x: {j | j ≠ i} ↦ a x) (hFa: aeval a F = 0)
    (hpa: aeval a p = 0): F ∣ p := by
  classical
  have hc: a '' {i}ᶜ = Set.range (fun x: {j | j ≠ i} ↦ a x) := by ext; simp
  let d: {j // j ≠ i} ≃ {j | j ≠ i} := .subtypeEquivRight (by simp)
  let hL5 := (renameEquiv k d).trans <|
    H.aevalEquiv.trans (Subalgebra.equivOfEq _ _ congr(Algebra.adjoin k $hc.symm))
  let E := ((renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k _)).trans
      (Polynomial.mapAlgEquiv hL5)
  have hE: ∀ q, toPolynomialAdjoinImageCompl q a i = E q := by
    intro q
    unfold toPolynomialAdjoinImageCompl
    simp only [E, AlgEquiv.trans_apply]
    rw [Polynomial.coe_mapAlgEquiv, Polynomial.coe_mapAlgHom]
    refine congrFun (congrArg Polynomial.map ?_) _
    ext <;> simp [d, hL5]
  have: UniqueFactorizationMonoid (Algebra.adjoin k (a '' {i}ᶜ)) :=
    hL5.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hirr: Irreducible (E F) := hE F ▸ irreducible_toPolynomialAdjoinImageCompl hF i H
  have hL6: Polynomial.aeval (a i) (E F) = 0 :=
    hE F ▸ aeval_toPolynomialAdjoinImageCompl_eq_zero hFa i
  have hL8: Polynomial.aeval (a i) (E p) = 0 :=
    hE p ▸ aeval_toPolynomialAdjoinImageCompl_eq_zero hpa i
  have hL13: (E F).natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hL6
    have h1: (E F).coeff 0 = 0 := Subtype.ext (by simpa using hL6)
    apply hirr.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h1, map_zero]
  have hprim := hirr.isPrimitive hL13
  have hL12: Irreducible ((E F).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hirr
  have hL15: Polynomial.aeval (a i) ((E F).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ))))
        = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hL6
  have hL14: Polynomial.aeval (a i) ((E p).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ))))
        = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hL8
  obtain ⟨Q, hQ⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map
    ((Dvd.intro _ (minpoly.eq_of_irreducible hL12 hL15)).trans (minpoly.dvd _ (a i) hL14))
  refine ⟨E.symm Q, E.injective ?_⟩
  rw [map_mul, E.apply_symm_apply, ← hQ]
theorem v768555 {A B M: Type*} [CommRing A] [CommRing B] [Field M] [IsAlgClosed M]
    [Algebra A B] [Algebra.IsIntegral A B] (hinj: Function.Injective (algebraMap A B))
    (φ: A →+* M): ∃ ψ: B →+* M, ∀ r, ψ (algebraMap A B r) = φ r := by
  classical
  have hP: (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B)
    (RingHom.ker φ) ⊥ (by
      intro r hr
      have h0: algebraMap A B r = 0 := hr
      rw [hinj (h0.trans (map_zero _).symm)]
      exact zero_mem _)
  have := hQ
  let χ: A ⧸ Q.comap (algebraMap A B) →+* M := Ideal.Quotient.lift _ φ (fun r hr => by
    rw [← RingHom.mem_ker, ← hQP]; exact hr)
  have hχ: Function.Injective χ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change r ∈ Q.under A
    rw [hQP]
    exact hz
  let _: Algebra (A ⧸ Q.comap (algebraMap A B)) M := χ.toAlgebra
  have: Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) M :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hχ
  have: Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Ideal.quotientMap_injective)
  let g: (B ⧸ Q) →ₐ[A ⧸ Q.comap (algebraMap A B)] M := IsAlgClosed.lift
  refine ⟨(g: B ⧸ Q →+* M).comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1: Ideal.Quotient.mk Q (algebraMap A B r) =
      algebraMap (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, RingHom.coe_coe, g.commutes]
  rfl
theorem w467220 {L M: Type} {A: Type*} [Field L] [Field M] [IsAlgClosed M] [CommRing A]
    [Algebra A L]
    (hA: Function.Injective (algebraMap A L)) (φ: A →+* M) (u: Fin 4 → A)
    (h: BoxCondition_2 fun i => algebraMap A L (u i)): BoxCondition_2 fun i => φ (u i) := by
  obtain ⟨σ, α, A₁, B₁, C₁, E₁, hα, hA₁, hB₁, hC₁, w371426, h1, h2⟩ := h
  have hi: ∀ (t: L) (m: ℕ) (r: A), 0 < m → t^m = algebraMap A L r →
      t ∈ integralClosure A L := fun t m r hm ht => IsIntegral.of_pow hm (by
        rw [ht]; exact isIntegral_algebraMap)
  have hinj: Function.Injective (algebraMap A (integralClosure A L)) := by
    intro r s hrs
    exact hA (congrArg (fun z: integralClosure A L => (z: L)) hrs)
  obtain ⟨ψ, hψ⟩ := v768555 hinj φ
  have key: ∀ (z: integralClosure A L) (m: ℕ) (r: A), (z: L)^m = algebraMap A L r →
      ψ z^m = φ r := by
    intro z m r hz
    rw [← hψ r, ← map_pow]
    congr 1
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hz)
  obtain ⟨zα, rfl⟩ : ∃ z: integralClosure A L, (z: L) = α :=
    ⟨⟨α, hi α 4 2 (by norm_num) (by rw [hα, map_ofNat])⟩, rfl⟩
  obtain ⟨hL4, rfl⟩ : ∃ z: integralClosure A L, (z: L) = A₁ :=
    ⟨⟨A₁, hi A₁ 8 (u (σ 0)) (by norm_num) hA₁⟩, rfl⟩
  obtain ⟨hL3, rfl⟩ : ∃ z: integralClosure A L, (z: L) = B₁ :=
    ⟨⟨B₁, hi B₁ 8 (u (σ 1)) (by norm_num) hB₁⟩, rfl⟩
  obtain ⟨w977481, rfl⟩ : ∃ z: integralClosure A L, (z: L) = C₁ :=
    ⟨⟨C₁, hi C₁ 8 (-u (σ 2)) (by norm_num) (by rw [hC₁, map_neg])⟩, rfl⟩
  obtain ⟨hL2, rfl⟩ : ∃ z: integralClosure A L, (z: L) = E₁ :=
    ⟨⟨E₁, hi E₁ 8 (-u (σ 3)) (by norm_num) (by rw [w371426, map_neg])⟩, rfl⟩
  have r1: hL4^2+hL3^2 = zα*w977481*hL2 := Subtype.ext (by push_cast; exact h1)
  have r2: w977481^2+hL2^2 = zα*hL4*hL3 := Subtype.ext (by push_cast; exact h2)
  refine ⟨σ, ψ zα, ψ hL4, ψ hL3, ψ w977481, ψ hL2, ?_, key hL4 8 _ hA₁, key hL3 8 _ hB₁, ?_, ?_, ?_, ?_⟩
  · rw [key zα 4 2 (by rw [hα, map_ofNat]), map_ofNat]
  · rw [key w977481 8 (-u (σ 2)) (by rw [hC₁, map_neg]), map_neg]
  · rw [key hL2 8 (-u (σ 3)) (by rw [w371426, map_neg]), map_neg]
  · simpa only [map_add, map_mul, map_pow] using congrArg ψ r1
  · simpa only [map_add, map_mul, map_pow] using congrArg ψ r2
theorem w624245 {M: Type} [Field M] [IsAlgClosed M] (b: M) (u: Fin 4 → M) (h: BoxCondition_2 u) :
    BoxCondition_2 fun i => b*u i := by
  obtain ⟨σ, α, A₁, B₁, C₁, E₁, hα, hA₁, hB₁, hC₁, w371426, h1, h2⟩ := h
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq b (by norm_num: 0 < 8)
  refine ⟨σ, α, β*A₁, β*B₁, β*C₁, β*E₁, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hβ, hA₁]
  · rw [mul_pow, hβ, hB₁]
  · rw [mul_pow, hβ, hC₁, mul_neg]
  · rw [mul_pow, hβ, w371426, mul_neg]
  · linear_combination β^2*h1
  · linear_combination β^2*h2
end w262877
theorem w262877: w733592 := by
  intro F _ _ n Ψ c s b x y hfr L _ _ w229205 w904413 hx hΨ w408410
  classical
  let a: Fin 2 → L := ![w229205, w904413]
  have hL9: aeval a (map (Int.castRingHom ℚ) Ψ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hΨ
  have hL10: aeval ![x, y] (map (Int.castRingHom ℚ) Ψ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hfr.point.2.2
  have hind: AlgebraicIndependent ℚ fun j: {j: Fin 2 | j ≠ 1} ↦ a j := by
    have: Subsingleton {j: Fin 2 | j ≠ 1} := ⟨fun u v => by
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, w573381⟩
      apply Subtype.ext
      fin_cases u <;> fin_cases v <;> first | rfl | exact absurd rfl hu | exact absurd rfl w573381⟩
    rw [algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {j: Fin 2 | j ≠ 1})]
    exact hx
  have hL11: ∀ p: MvPolynomial (Fin 2) ℚ, aeval a p = 0 → aeval ![x, y] p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := w262877.w984606 hfr.w403806 1 hind hL9 hp
    rw [map_mul, hL10, zero_mul]
  let hL0: MvPolynomial (Fin 2) ℚ →+* (aeval a: MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).range :=
    (aeval a: MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).rangeRestrict.toRingHom
  have hsurj: Function.Surjective hL0 := AlgHom.rangeRestrict_surjective _
  let hL1: MvPolynomial (Fin 2) ℚ →+* AlgebraicClosure F :=
    (algebraMap F (AlgebraicClosure F)).comp
      (aeval ![x, y]: MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F).toRingHom
  have hle: RingHom.ker hL0 ≤ RingHom.ker hL1 := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have h0: aeval a p = 0 := congrArg Subtype.val hp
    simp [hL1, hL11 p h0]
  let φ := hL0.liftOfRightInverse _ (Function.rightInverse_surjInv hsurj) ⟨hL1, hle⟩
  have hφ: ∀ p, φ (hL0 p) = hL1 p := fun p =>
    hL0.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurj) ⟨hL1, hle⟩ p
  let pl: Fin 4 → MvPolynomial (Fin 2) ℚ := fun i =>
    C (c i 0: ℚ)+C (c i 1: ℚ)*X 0+C (c i 2: ℚ)*X 1
  have hL7: ∀ {R: Type} [Field R] [CharZero R] (u v: R) i,
      aeval ![u, v] (pl i) = natDegreeNeEval c 1 u v i := by
    intro R _ _ u v i
    simp [pl, natDegreeNeEval]
  have hL16: BoxCondition_2 fun i => algebraMap (aeval a: MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).range L
      (hL0 (pl i)) := by
    convert w408410 using 2 with i
    exact hL7 w229205 w904413 i
  have hY := w262877.w624245 (algebraMap F (AlgebraicClosure F) b) _
    (w262877.w467220 Subtype.val_injective φ (fun i => hL0 (pl i)) hL16)
  convert hY using 2 with i
  rw [hfr.point.2.1 i, map_mul, hφ]
  simp only [hL1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hL7 x y i]
end Arithmetic.LevelSeven.Field
end
end

/- P.M12869 · PolynomialValueRadicals.ArithmeticCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w780122
def v689195 {K: Type} [Field K] [NumberField K] (s: Fin 4 → K) (v: HeightOneSpectrum (𝓞 K)) :
    Prop :=
  ∃ i j, (∀ k, v.valuation K (s k) ≤ v.valuation K (s j)) ∧ v.valuation K (s i / s j) < 1 ∧
    WithZero.exp (-7: ℤ) < v.valuation K (s i / s j)
theorem w694172 {K: Type} [Field K] [NumberField K] (x: K) (hx: x ≠ 0) :
    {v: HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun v w573381 => ?_
  rcases lt_or_gt_of_ne (show v.valuation K x ≠ 1 from w573381) with h | h
  · right
    show 1 < v.valuation K x⁻¹
    rw [(v.valuation K).one_lt_val_iff (inv_ne_zero hx), inv_inv]
    exact h
  · left
    exact h
theorem w679907 {K: Type} [Field K] [NumberField K] (s: Fin 4 → K) (hs: ∀ k, s k ≠ 0) :
    {v: HeightOneSpectrum (𝓞 K) | v689195 s v}.Finite := by
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    w694172 (s i / s j) (div_ne_zero (hs i) (hs j))).subset fun v w573381 => ?_
  obtain ⟨i, j, -, h, -⟩ := w573381
  exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h.ne⟩⟩
variable {F M: Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
instance w819949 (w: HeightOneSpectrum (𝓞 M)) :
    w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal :=
  ⟨rfl⟩
theorem w388328 (s: Fin 4 → F) (w: HeightOneSpectrum (𝓞 M))
    (h: v689195 (fun k => algebraMap F M (s k)) w): v689195 s (w.under (𝓞 F)) := by
  obtain ⟨i, j, h1, h2, h3⟩ := h
  set v := w.under (𝓞 F)
  have he: (w.asIdeal.ramificationIdx (𝓞 F)) ≠ 0 :=
    (Ideal.ramificationIdx_pos (𝓞 F) w.asIdeal).ne'
  have w573381: ∀ x: F, w.valuation M (algebraMap F M x) =
      v.valuation F x^w.asIdeal.ramificationIdx (𝓞 F) := fun x =>
    (HeightOneSpectrum.valuation_liesOver M v w x).symm
  rw [← map_div₀, w573381] at h2 h3
  have h2' : v.valuation F (s i / s j) < 1 :=
    (pow_lt_pow_iff_left₀ zero_le zero_le he).1 (by rwa [one_pow])
  refine ⟨i, j, fun k => ?_, h2', ?_⟩
  · have := h1 k
    rw [w573381, w573381] at this
    exact (pow_le_pow_iff_left₀ zero_le zero_le he).1 this
  · exact h3.trans_le (pow_le_of_le_one zero_le h2'.le he)
theorem w326524 (v: HeightOneSpectrum (𝓞 F)) (A: Finset (HeightOneSpectrum (𝓞 M))) :
    ∑ w ∈ A with w.under (𝓞 F) = v, Real.log (Ideal.absNorm w.asIdeal) ≤
      finrank F M*Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hL1: 0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _
  have hL0: ∀ w ∈ A.filter (fun w => w.under (𝓞 F) = v),
      Real.log (Ideal.absNorm w.asIdeal) =
        (w.asIdeal.inertiaDeg (𝓞 F): ℝ)*Real.log (Ideal.absNorm v.asIdeal) := by
    intro w hw
    have hwv: w.under (𝓞 F) = v := (Finset.mem_filter.1 hw).2
    subst hwv
    rw [← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal, Nat.cast_pow,
      Real.log_pow]
  rw [Finset.sum_congr rfl hL0, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hL1
  have key := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 M)
  have hrank: finrank (𝓞 F) (𝓞 M) = finrank F M :=
    (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M) M).symm
  rw [← hrank, ← key, Nat.cast_sum]
  let g: HeightOneSpectrum (𝓞 M) → Ideal (𝓞 M) := fun w => w.asIdeal
  calc ∑ w ∈ A.filter (fun w => w.under (𝓞 F) = v), (w.asIdeal.inertiaDeg (𝓞 F): ℝ)
      = ∑ P ∈ (A.filter (fun w => w.under (𝓞 F) = v)).image g, (P.inertiaDeg (𝓞 F): ℝ) := by
        rw [Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h]
    _ ≤ ∑ P ∈ Finset.univ.map (Function.Embedding.subtype (· ∈ v.asIdeal.primesOver (𝓞 M))),
          (P.inertiaDeg (𝓞 F): ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hP
          have hwv: w.under (𝓞 F) = v := (Finset.mem_filter.1 hw).2
          subst hwv
          exact Finset.mem_map.2 ⟨⟨w.asIdeal, w.isPrime, inferInstance⟩, Finset.mem_univ _, rfl⟩
        · intros
          positivity
    _ = ∑ q: v.asIdeal.primesOver (𝓞 M), (q.1.inertiaDeg (𝓞 F): ℝ) := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ q: v.asIdeal.primesOver (𝓞 M),
          ((q.1.ramificationIdx (𝓞 F)*q.1.inertiaDeg (𝓞 F): ℕ): ℝ) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have := q.2.1
        have he := Ideal.ramificationIdx_pos (𝓞 F) q.1
        push_cast
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast he)
theorem v708517 (s: Fin 4 → F) (hs: ∀ k, s k ≠ 0) :
    v655071 (v689195 fun k => algebraMap F M (s k)) ≤ finrank F M*v655071 (v689195 s) := by
  classical
  have hF := w679907 s hs
  have hM := w679907 (fun k => algebraMap F M (s k)) fun k => by
    simpa using hs k
  change ∑ᶠ (w) (_: w ∈ {w | v689195 (fun k => algebraMap F M (s k)) w}), _ ≤
    _ * ∑ᶠ (v) (_: v ∈ {v | v689195 s v}), _
  rw [finsum_mem_eq_finite_toFinset_sum _ hM, finsum_mem_eq_finite_toFinset_sum _ hF,
    Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 F))
      (t := hF.toFinset) fun w hw => by
        simpa using w388328 s w (by simpa using hw)]
  exact Finset.sum_le_sum fun v _ => w326524 v _
end w780122
open w780122 in
theorem w780122: w766825 := by
  intro F M _ _ _ _ i s hs
  let: Algebra F M := i.toAlgebra
  have h := v708517 (M := M) s hs
  change v655071 (v689195 fun k => algebraMap F M (s k)) / finrank ℚ M ≤ v655071 (v689195 s) / finrank ℚ F
  have hF: (0: ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hL2: (0: ℝ) < finrank F M := Nat.cast_pos.2 Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ F M, Nat.cast_mul, div_le_div_iff₀ (mul_pos hF hL2) hF]
  nlinarith [mul_le_mul_of_nonneg_right h hF.le]
end Arithmetic.LevelSeven.Field
end
end

/- P.M59884 · PolynomialValueRadicals.CountCondition -/
section
namespace Arithmetic.LevelSeven.Field
open MvPolynomial Arithmetic.LevelSeven.DegreeBounds NumberField Height Module
theorem w049934 {R S: Type} [CommRing R] [CommRing S] (i: R →+* S) (c: Fin 4 → Fin 3 → ℤ) (x y: R) (k: Fin 4) :
    i (natDegreeNeEval c 1 x y k) = natDegreeNeEval c 1 (i x) (i y) k := by simp [natDegreeNeEval]
theorem w149298 {R S: Type} [CommRing R] [CommRing S] (i: R →+* S) {Ψ: MvPolynomial (Fin 2) ℤ} {x y: R}
    (h: aeval ![x, y] Ψ = 0): aeval ![i x, i y] Ψ = 0 := by
  have := congrArg i.toIntAlgHom h
  rw [map_zero, comp_aeval_apply] at this
  convert this using 3
  ext k; fin_cases k <;> rfl
theorem w849280 {n J: ℕ} (hn: 3 ≤ n): 2*(J+w354734 n)^6+(J+w354734 n)^3+w354734 n+(3*n+2)+20 ≤ (J+w354734 n)^7 := by
  have a: 9*n ≤ w354734 n := Nat.le_self_pow (by norm_num) _
  have b: J+w354734 n ≤ (J+w354734 n)^6 := Nat.le_self_pow (by norm_num) _
  have c: (J+w354734 n)^3 ≤ (J+w354734 n)^6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d: (J+w354734 n)^6*6 ≤ (J+w354734 n)^7 := Nat.mul_le_mul_left _ (by omega)
  omega
theorem w739288: w893810 := by
  intro e C G G' A hT hL w512847 hC hU h1 h2 h3 h4 h5 w911673 h7 w376869 hL5 hL8 w206190 h12 F _ _ s p
  refine or_iff_not_imp_left.2 fun no => ?_
  have l: 0 ≤ Real.log |(discr F: ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have finsuppStrictBound: 0 ≤ smallOrderWeight s := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have d0: (0: ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have sh := h2 F (e 3)
  have hL1: 3 ≤ (e 3+3)^3 := (Nat.le_add_left 3 _).trans (Nat.le_self_pow (by norm_num) _)
  generalize (e 3+3)^3 = n at sh hL1 ⊢
  have hL6: (5: ℝ) ≤ v258725 n := by exact_mod_cast (by unfold v258725; omega: 5 ≤ v258725 n)
  have num: (2*(w771071 G n+w354734 n)^6+(w771071 G n+w354734 n)^3+w354734 n+(3*n+2)+20: ℝ) ≤ (w771071 G n+w354734 n)^7 := by
    exact_mod_cast w849280 hL1
  unfold bound
  generalize hS: ((Finset.range (6*n^2+1) ×ˢ Finset.range (finrank ℚ F*w771071 G n+1)).sup fun p =>
    A p.1 (w123713 n) p.2 (2*v258725 n)) = S
  suffices h: logHeight s ≤ 2*v258725 n*smallOrderWeight s+(5*C 3 (finrank ℚ F)+finrank ℚ F*(2*v258725 n*S *
      (1+G' (finrank ℚ F*w771071 G n)*(1+w771071 G n))))*(1+Real.log |(discr F: ℝ)|) +
      finrank ℚ F*(2*(w771071 G n+w354734 n)^6+(w771071 G n+w354734 n)^3+w354734 n+(3*n+2)+20) by
    have a := mul_le_mul_of_nonneg_left num d0.le
    have b: (0: ℝ) ≤ finrank ℚ F*(w771071 G n+w354734 n)^7*Real.log |(discr F: ℝ)| := by positivity
    push_cast; linarith
  have p1: (0: ℝ) ≤ C 3 (finrank ℚ F)*(1+Real.log |(discr F: ℝ)|) := by positivity
  have p2: (0: ℝ) ≤ finrank ℚ F*(v258725 n*S*(1+G' (finrank ℚ F*w771071 G n)*(1+w771071 G n))) *
    (1+Real.log |(discr F: ℝ)|) := by positivity
  have hL9: (0: ℝ) ≤ finrank ℚ F*(w771071 G n+w354734 n)^6 := by positivity
  have hL11: (0: ℝ) ≤ finrank ℚ F*(w771071 G n+w354734 n)^3 := by positivity
  have hL14: (0: ℝ) ≤ finrank ℚ F*w354734 n := by positivity
  have hL15: (0: ℝ) ≤ finrank ℚ F*n := by positivity
  have hL16 := mul_le_mul_of_nonneg_right hL6 finsuppStrictBound
  obtain ⟨H, H0, hH, hs⟩ | h := h1 e C hT F s p
  swap
  · linarith
  obtain ⟨Ψ, c, b, x, y, fr⟩ := sh H s H0 hH hs p
  obtain ⟨f, w942729, w321856⟩ := h3 F n Ψ c s b x y fr
  obtain ⟨c1, c2⟩ := h12 F n Ψ c s b x y fr
  have hx: logHeight₁ x = finrank ℚ F*ht x := (mul_div_cancel₀ _ d0.ne').symm
  by_cases z: Polynomial.aeval x f = 0
  · have := mul_le_mul_of_nonneg_left (c2 f w942729 z) d0.le
    linarith
  obtain ⟨r, hr, Φ, hΦ, part⟩ := h4 F n Ψ c s b x y fr f w942729 w321856
  obtain ⟨E, _, _, w392112, r', -, Φ', w763155, cert⟩ := w376869 F n Ψ c s b x y fr G f w512847 w942729 ⟨r, hr, Φ, hΦ, fun j => by
    obtain ⟨L, _, _, X, Y, P⟩ := part j
    refine w911673 _ _ _ _ L X Y P ((h5 _ _ _ _ L X Y P).resolve_right fun o => no ?_)
    have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    refine h7 F n Ψ c s b x y fr (AlgebraicClosure L) (algebraMap L _ X) (algebraMap L _ Y)
      ((transcendental_algebraMap_iff (algebraMap L _).injective).2 (P.field.2.1.of_tower_top ℚ))
      (w149298 _ ?_) (funext (w049934 (algebraMap L (AlgebraicClosure L)) c X Y) ▸ o)
    rw [← aeval_map_algebraMap ℂ, algebraMap_int_eq, ← hΦ, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) P.field.2.2.2.1⟩
  obtain ⟨M, _, _, i, i', sM⟩ := hC _ F E (Nat.mul_le_mul_left _ w392112.1)
  have hL3: Frame n Ψ c (i ∘ s) (i b) (i x) (i y) := ⟨fr.size, fr.w403806, fr.inf, fr.sum, fr.gEqInl,
    ⟨⟨by simp only [Function.comp_apply, ← map_sum, p.1, map_zero], fun k => (map_ne_zero i).2 (p.2.1 k),
      fun j k h => by simpa only [Function.comp_apply, ← map_add] using (map_ne_zero i).2 (p.2.2 j k h)⟩,
      fun k => by rw [Function.comp_apply, fr.point.2.1, map_mul, w049934], w149298 i fr.point.2.2⟩⟩
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, eval ![i x, i y] (map i' (Φ' j)) = 0 := by
    rw [← Finset.prod_eq_zero_iff, ← map_prod, ← map_prod, w763155, map_map, eval_map,
      RingHom.ext_int (i'.comp _) (algebraMap ℤ M)]
    exact hL3.point.2.2
  have hL4: Polynomial.aeval (i x) f ≠ 0 := by
    rw [show Polynomial.aeval (i x) f = i (Polynomial.aeval x f) from Polynomial.aeval_algHom_apply i.toIntAlgHom x f]
    exact (map_ne_zero i).2 z
  have hL0 := w206190 M n Ψ c _ _ _ _ hL3 (w771071 G n) f _ w942729 hj (hL5 n c f E M i' _ _ _ (fun q hq => (hU E M i' q).trans_le
    ((div_le_self (zero_le_logHeight₁ q) (by exact_mod_cast finrank_pos)).trans hq)) (cert j)) hL4
  have ae: Polynomial.aeval (i x) (f.map (Int.castRingHom ℚ)) = Polynomial.aeval (i x) f :=
    Polynomial.aeval_map_algebraMap ℚ _ f
  have ln := hL f w942729.1 (w123713 n) _ (2*v258725 n) w942729.2.2 M rfl (i x) (ae ▸ hL4)
  rw [ae, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at ln
  rw [hU F M i x] at hL0 ln
  rcases hL0 with hL0 | hL0
  · have := mul_le_mul_of_nonneg_left hL0 d0.le
    linarith
  have hL12: 0 ≤ Real.log |(discr M: ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero M))
  have a1: (A f.natDegree (w123713 n) (finrank ℚ M) (2*v258725 n): ℝ)*(1+Real.log |(discr M: ℝ)|) ≤
      S*((1+G' (finrank ℚ F*w771071 G n)*(1+w771071 G n))*(1+Real.log |(discr F: ℝ)|)) := by
    refine mul_le_mul (Nat.cast_le.2 (hS ▸ Finset.le_sup (f := fun p: ℕ × ℕ => A p.1 (w123713 n) p.2 (2*v258725 n))
      (b := (f.natDegree, finrank ℚ M)) (Finset.mem_product.2 ⟨Finset.mem_range_succ_iff.2 w942729.2.1,
        Finset.mem_range_succ_iff.2 sM.1⟩))) ?_ (by positivity) (by positivity)
    have g: (0: ℝ) ≤ G' (finrank ℚ F*w771071 G n) := by positivity
    have a := mul_le_mul_of_nonneg_left w392112.2 g
    have b: (0: ℝ) ≤ G' (finrank ℚ F*w771071 G n)*w771071 G n*Real.log |(discr F: ℝ)| := by positivity
    have := sM.2
    linarith
  have hL2: (0: ℝ) ≤ v258725 n := by positivity
  have a2 := mul_le_mul_of_nonneg_left (ln.trans (add_le_add le_rfl a1)) hL2
  have a3 := mul_le_mul_of_nonneg_left (hL8 F M i s p.2.1) hL2
  have hL13: (v258725 n: ℝ)*(1 / (((2*v258725 n: ℕ): ℝ)+1))*ht x ≤ 1 / 2*ht x :=
    mul_le_mul_of_nonneg_right (by rw [mul_one_div, div_le_iff₀ (by positivity)]; push_cast; linarith)
      (div_nonneg (zero_le_logHeight₁ x) d0.le)
  rw [mul_div_assoc, mul_div_assoc] at hL0
  have hL7: ht x ≤ 2*(v258725 n*(smallOrderWeight s / finrank ℚ F))+2*(w771071 G n+w354734 n)^6+2*(v258725 n*(S *
      ((1+G' (finrank ℚ F*w771071 G n)*(1+w771071 G n))*(1+Real.log |(discr F: ℝ)|)))) := by linarith
  have hL10 := mul_le_mul_of_nonneg_left hL7 d0.le
  have a7: finrank ℚ F*(v258725 n*(smallOrderWeight s / finrank ℚ F)) = v258725 n*smallOrderWeight s := by field_simp
  linarith
end Arithmetic.LevelSeven.Field
end

/- P.M55367 · PolynomialValueRadicals.Reduce -/
section
noncomputable section
namespace Arithmetic.LevelSeven.DegreeBounds
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
open Classical MvPolynomial IntermediateField NumberField Height Module
namespace w203735
lemma w216470 (a: ℤ): (a % 2 = 0 ∧ a^2 % 4 = 0) ∨ (a % 2 = 1 ∧ a^2 % 4 = 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · left
    have: (2*k)^2 = 4*k^2 := by ring
    rw [this]; omega
  · right
    have: (2*k+1)^2 = 4*(k^2+k)+1 := by ring
    rw [this]; omega
lemma w968440 (a: ℤ) (h: a % 2 = 1): ∃ t, a^2 = 8*t+1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2*k+1 := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  exact ⟨t, by rw [hk]; linear_combination 4*ht⟩
lemma w270659 (a: ℤ) (h: a % 2 = 1): IsCoprime a 2 :=
  ⟨1, -(a / 2), by omega⟩
lemma w086176 {a b: ℤ} (h: IsCoprime a b) (ha: a % 2 = 0) (hb: b % 2 = 0) :
    False := by
  have := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
  rcases Int.isUnit_iff.mp this with h2 | h2 <;> norm_num at h2
lemma w704132 {a b c: ℤ} (h: IsCoprime a b) (hab: a*b = c^2) (ha: 0 < a) :
    ∃ a0, a = a0^2 := by
  obtain ⟨a0, h0 | h0⟩ := Int.sq_of_isCoprime h hab
  · exact ⟨a0, h0⟩
  · nlinarith [sq_nonneg a0]
lemma w178598 {e M Y: ℤ} (he: e ≠ 0) (h: e^2*M = Y^2): ∃ t, M = t^2 := by
  have hd: e^2 ∣ Y^2 := ⟨M, h.symm⟩
  obtain ⟨t, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
  refine ⟨t, ?_⟩
  have: e^2*(M - t^2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) he
  · linarith
lemma reduce (m n k: ℤ) (hmn: IsCoprime m n) (hn: n ≠ 0) (hpos: 0 < m^2 - n^2)
    (hk: (m^2 - n^2)*(m^2+7*n^2) = k^2) :
    ∃ x y d z: ℤ, IsCoprime x y ∧ y ≠ 0 ∧ y % 2 = 0 ∧ x^2 ≤ m^2 ∧
      x^2 - y^2 = d^2 ∧ x^2+7*y^2 = z^2 := by
  have hL17: IsCoprime (m^2) n := hmn.pow_left
  have hL52: 0 ≤ n^2 := sq_nonneg n
  by_cases hodd: m % 2 = 1 ∧ n % 2 = 1
  · obtain ⟨t1, w038255⟩ := w968440 m hodd.1
    obtain ⟨t2, w342257⟩ := w968440 n hodd.2
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = t1 - t2 := ⟨_, rfl⟩
    have w376869: m^2 - n^2 = 8*κ := by rw [hκ]; linarith
    have hL22: m^2+7*n^2 = 8*(κ+n^2) := by linarith
    have hL38: 0 < κ := by linarith
    have hL26: (8: ℤ)^2 ∣ k^2 := ⟨κ*(κ+n^2), by rw [← hk, w376869, hL22]; ring⟩
    obtain ⟨k', rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hL26
    have hL18: κ*(κ+n^2) = k' ^ 2 := by
      have hL24: (64: ℤ)*(κ*(κ+n^2)) = 64*k' ^ 2 := by
        rw [w376869, hL22] at hk; linear_combination hk
      exact mul_left_cancel₀ (by norm_num) hL24
    have hcop: IsCoprime κ (κ+n^2) := by
      have h1: IsCoprime (8*κ) n := by
        have := hL17.add_mul_left_left (-n)
        rwa [show m^2+n * -n = 8*κ by linarith] at this
      have h2: IsCoprime κ n := h1.of_isCoprime_of_dvd_left (dvd_mul_left κ 8)
      have h3: IsCoprime κ (n^2) := h2.pow_right
      have := h3.add_mul_right_right 1
      rwa [show n^2+1*κ = κ+n^2 by ring] at this
    obtain ⟨a0, ha0⟩ := w704132 hcop hL18 hL38
    obtain ⟨hL6, w055743⟩ := w704132 hcop.symm (by rw [mul_comm]; exact hL18) (by positivity)
    refine ⟨hL6, a0, n, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have: IsCoprime (a0^2) (hL6^2) := by rw [← ha0, ← w055743]; exact hcop
      exact ((this.of_isCoprime_of_dvd_left (dvd_pow_self a0 two_ne_zero)).of_isCoprime_of_dvd_right
        (dvd_pow_self hL6 two_ne_zero)).symm
    · rintro rfl; simp at ha0; linarith
    · have := w216470 a0; have := w216470 hL6; have := w216470 n
      omega
    · linarith
    · linarith
    · linarith
  · have hX: (m^2 - n^2) % 2 = 1 := by
      have := w216470 m; have := w216470 n
      have hL7: ¬ (m % 2 = 0 ∧ n % 2 = 0) := fun h => w086176 hmn h.1 h.2
      omega
    have hc: IsCoprime (m^2 - n^2) (m^2+7*n^2) := by
      have c1: IsCoprime (m^2 - n^2) n := by
        have := hL17.add_mul_left_left (-n)
        rwa [show m^2+n * -n = m^2 - n^2 by ring] at this
      have c2: IsCoprime (m^2 - n^2) (2^3) := (w270659 _ hX).pow_right
      have hL45: IsCoprime (m^2 - n^2) (2^3*n^2) := c2.mul_right c1.pow_right
      have := hL45.add_mul_right_right 1
      rwa [show 2^3*n^2+1*(m^2 - n^2) = m^2+7*n^2 by ring] at this
    obtain ⟨d0, w579870⟩ := w704132 hc hk hpos
    obtain ⟨z0, w333658⟩ := w704132 hc.symm (by rw [mul_comm]; exact hk) (by positivity)
    refine ⟨m, n, d0, z0, hmn, hn, ?_, le_refl _, w579870, w333658⟩
    have := w216470 m; have := w216470 n; have := w216470 d0
    omega
lemma w921599 {X y Z: ℤ} (hL2: IsCoprime X y) (hL8: Z^2 = X^2+7*y^2) :
    IsCoprime X Z := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpX w903077
  have hX: (p: ℤ) ∣ X := Int.natCast_dvd.mpr hpX
  have hZ' : (p: ℤ) ∣ Z := Int.natCast_dvd.mpr w903077
  have hunit: ∀ w: ℤ, (p: ℤ) ∣ w → IsCoprime X w → False := by
    intro w hw hc
    have := hc.isUnit_of_dvd' hX hw
    rw [Int.isUnit_iff] at this
    rcases this with h | h
    · have: p = 1 := by exact_mod_cast h
      exact hp.one_lt.ne' this
    · have: (0: ℤ) ≤ p := by positivity
      omega
  have h7: (p: ℤ) ∣ 7*y^2 := by
    have: 7*y^2 = Z*Z - X*X := by linear_combination -hL8
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hZ' _) (dvd_mul_of_dvd_left hX _)
  rcases Int.Prime.dvd_mul hp h7 with h | h
  · have hL28: p = 7 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp (by simpa using h)
    subst hL28
    obtain ⟨X', rfl⟩ := hX
    obtain ⟨Z', rfl⟩ := hZ'
    have hy2: ((7: ℕ): ℤ) ∣ y^2 := ⟨Z' ^ 2 - X' ^ 2, by
      push_cast at hL8 ⊢
      have h' : 7*(y^2 - 7*(Z' ^ 2 - X' ^ 2)) = 0 := by linear_combination -hL8
      omega⟩
    exact hunit y (Int.Prime.dvd_pow' hp hy2) hL2
  · have hy: (p: ℤ) ∣ y := Int.Prime.dvd_pow' hp (Int.natCast_dvd.mpr h)
    exact hunit y hy hL2
theorem w691511 (N: ℕ): ∀ m n k: ℤ, m.natAbs = N → IsCoprime m n → n ≠ 0 →
    (m^2 - n^2)*(m^2+7*n^2) = k^2 → m^2 = n^2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m n k hN hmn hn hk
  by_contra hL7
  have hpos: 0 < m^2 - n^2 := by
    rcases lt_or_gt_of_ne hL7 with h | h
    · exfalso
      have h7: 0 < m^2+7*n^2 := by positivity
      nlinarith [sq_nonneg k]
    · linarith
  obtain ⟨x, y, d, z, hxy, hy0, w556797, hxm, hd, hz⟩ := reduce m n k hmn hn hpos hk
  obtain ⟨X, w836095⟩ : ∃ X, X = |x| := ⟨_, rfl⟩
  have hX2: X^2 = x^2 := by rw [w836095]; exact sq_abs x
  have hL2: IsCoprime X y := by
    rcases abs_choice x with h | h <;> rw [w836095, h]
    exacts [hxy, hxy.neg_left]
  have hL56: X % 2 = 1 := by
    by_contra h
    exact w086176 hL2 (by omega) w556797
  have hL47: 0 < X := by
    have: 0 ≤ X := by rw [w836095]; exact abs_nonneg x
    omega
  have hdy: IsCoprime d y := by
    have h1: IsCoprime (X^2) y := hL2.pow_left
    rw [show X^2 = d^2+y*y by linear_combination hX2+hd] at h1
    exact (h1.of_add_mul_left_left).of_isCoprime_of_dvd_left (dvd_pow_self d two_ne_zero)
  have hL33: d % 2 = 1 := by
    have := w216470 d; have := w216470 X; have := w216470 y
    have: d^2+y^2 = X^2 := by linear_combination -hX2 - hd
    omega
  have hL31: PythagoreanTriple d y X := by
    unfold PythagoreanTriple; linear_combination -hX2 - hd
  obtain ⟨g, h, w375690, hyg, w393345, hgh, w484628, -⟩ := PythagoreanTriple.coprime_classification' hL31
    (Int.isCoprime_iff_gcd_eq_one.mp hdy) hL33 hL47
  have hg0: g ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have hL21: h ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have hL49: X % 4 = 1 := by
    have := w216470 g; have := w216470 h
    omega
  obtain ⟨Z, w508491⟩ : ∃ Z, Z = |z| := ⟨_, rfl⟩
  have hZ2: Z^2 = X^2+7*y^2 := by
    rw [w508491, sq_abs]; linear_combination -hz - hX2
  have hL55: 0 < y^2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy0))
  have hL48: 0 ≤ Z := by rw [w508491]; exact abs_nonneg z
  have hL51: X < Z := by nlinarith
  have hL53: Z % 2 = 1 := by
    have := w216470 Z; have := w216470 X; have := w216470 y
    omega
  obtain ⟨P, hP⟩ : ∃ P, Z - X = 2*P := ⟨(Z - X) / 2, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Z+X = 2*Q := ⟨(Z+X) / 2, by omega⟩
  have hXe: X = Q - P := by linarith
  have hL23: Z = P+Q := by linarith
  have hP0: 0 < P := by linarith
  have hL34: 0 < Q := by linarith
  have hPQ: P*Q = 7*(g*h)^2 := by
    have h4: 4*(P*Q) = 4*(7*(g*h)^2) := by
      have h' := hZ2
      rw [hXe, hL23, hyg] at h'; linear_combination h'
    exact mul_left_cancel₀ (by norm_num) h4
  have hL15: IsCoprime P Q := by
    obtain ⟨a, b, hab⟩ := w921599 hL2 hZ2
    exact ⟨b - a, a+b, by rw [hXe, hL23] at hab; linear_combination hab⟩
  have h7: Prime (7: ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hsplit: ∃ i j: ℤ, X = i^2 - 7*j^2 ∧ i*j = g*h ∧ IsCoprime i j ∧ i ≠ 0 := by
    rcases h7.dvd_or_dvd ⟨(g*h)^2, hPQ⟩ with ⟨P', rfl⟩ | ⟨Q', rfl⟩
    · have h1: P' * Q = (g*h)^2 := by
        have: 7*(P' * Q) = 7*(g*h)^2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc: IsCoprime P' Q := hL15.of_isCoprime_of_dvd_left (dvd_mul_left P' 7)
      obtain ⟨hL0, hj0⟩ := w704132 hc h1 (by linarith)
      obtain ⟨i0, w802658⟩ := w704132 hc.symm (by rw [mul_comm]; exact h1) hL34
      have hsq: (i0*hL0)^2 = (g*h)^2 := by rw [mul_pow, ← w802658, ← hj0, ← h1]; ring
      have hij: IsCoprime i0 hL0 := by
        have: IsCoprime (i0^2) (hL0^2) := by rw [← w802658, ← hj0]; exact hc.symm
        exact
          (this.of_isCoprime_of_dvd_left (dvd_pow_self i0 two_ne_zero)).of_isCoprime_of_dvd_right
          (dvd_pow_self hL0 two_ne_zero)
      have hL11: i0 ≠ 0 := by rintro rfl; simp at w802658; linarith
      rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact ⟨i0, hL0, by rw [hXe, w802658, hj0], he, hij, hL11⟩
      · exact ⟨i0, -hL0, by rw [hXe, w802658, hj0]; ring, by linear_combination -he, hij.neg_right, hL11⟩
    · exfalso
      have h1: P*Q' = (g*h)^2 := by
        have: 7*(P*Q') = 7*(g*h)^2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc: IsCoprime P Q' := hL15.of_isCoprime_of_dvd_right (dvd_mul_left Q' 7)
      obtain ⟨i0, w802658⟩ := w704132 hc h1 hP0
      obtain ⟨hL0, hj0⟩ := w704132 hc.symm (by rw [mul_comm]; exact h1) (by linarith)
      have hL16: X = 7*hL0^2 - i0^2 := by rw [hXe, w802658, hj0]
      have := w216470 i0; have := w216470 hL0
      omega
  obtain ⟨i, j, hL16, hij, -, w802658⟩ := hsplit
  obtain ⟨e, k, ⟨f, rfl⟩, ⟨l, rfl⟩, rfl⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show i ∣ g*h from ⟨j, hij.symm⟩)
  have he0: e ≠ 0 := left_ne_zero_of_mul w802658
  have hj: j = f*l := by
    have: (e*k)*(j - f*l) = 0 := by linear_combination hij
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' w802658
    · linarith
  subst hj
  have heq: e^2*(k^2 - f^2) = l^2*(k^2+7*f^2) := by
    linear_combination w393345 - hL16
  have hL10: f ≠ 0 := right_ne_zero_of_mul hg0
  have hL35: l ≠ 0 := right_ne_zero_of_mul hL21
  obtain ⟨t, ht⟩ := w178598 he0 (show e^2*((k^2 - f^2)*(k^2+7*f^2)) =
    (l*(k^2+7*f^2))^2 by linear_combination (k^2+7*f^2)*heq)
  have hkf: IsCoprime k f := by
    have hc: IsCoprime (e*f) (k*l) := Int.isCoprime_iff_gcd_eq_one.mpr hgh
    exact ((hc.of_isCoprime_of_dvd_left (dvd_mul_left f e)).of_isCoprime_of_dvd_right
      (dvd_mul_right k l)).symm
  have hL50: k^2 ≤ (k*l)^2 :=
    Int.natAbs_le_iff_sq_le.mp (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right k l) hL21)
  have hg1: 0 < (e*f)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg0))
  have hL54: (k*l)^2 < X^2 := by
    rw [w393345]; nlinarith [sq_nonneg (k*l), sq_nonneg ((k*l)^2)]
  have hL42: k^2 < m^2 := by linarith
  have hlt: k.natAbs < N := by rw [← hN]; exact Int.natAbs_lt_iff_sq_lt.mpr hL42
  have hL30 := ih _ hlt k f t rfl hkf hL10 ht
  rw [hL30, sub_self, mul_zero] at heq
  have hf2: 0 < f^2 := lt_of_le_of_ne (sq_nonneg f) (Ne.symm (pow_ne_zero 2 hL10))
  have: l^2*(f^2+7*f^2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hL35) (by
      have w376869: 0 < f^2+7*f^2 := by linarith
      exact w376869.ne')
  exact this heq.symm
lemma w460011 (t: ℚ): t^2 ≠ 2 := by
  intro h
  have hs: IsSquare ((2: ℤ): ℚ) := ⟨t, by push_cast; rw [← h]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp hs
  have h1: r ≤ 1 := by nlinarith
  have h2: -1 ≤ r := by nlinarith
  interval_cases r <;> norm_num at hr
lemma w617949 (t v: ℚ) (h: (t^2 - 1)*(t^2+7) = v^2): t^2 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m: ℤ, m = t.num := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n: ℤ, n = t.den := ⟨_, rfl⟩
  have hL13: n ≠ 0 := by rw [hn]; exact_mod_cast t.den_nz
  have hL29: (n: ℚ) ≠ 0 := by exact_mod_cast hL13
  have hmt: (m: ℚ) = t*n := by rw [hm, hn]; push_cast; exact (Rat.mul_den_eq_num t).symm
  have hsq: IsSquare (((m^2 - n^2)*(m^2+7*n^2): ℤ): ℚ) :=
    ⟨v*n^2, by push_cast; rw [hmt]; linear_combination (n: ℚ)^4*h⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hcop: IsCoprime m n := by
    rw [Int.isCoprime_iff_nat_coprime, hm, hn, Int.natAbs_natCast]; exact t.reduced
  have hmn := w691511 _ m n k rfl hcop hL13 (by rw [hk]; ring)
  have h' : (m: ℚ)^2 = (n: ℚ)^2 := by exact_mod_cast hmn
  rw [hmt] at h'
  have h2: (n: ℚ)^2*(t^2 - 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) hL29
  · linarith
lemma w565946 (w be d n: ℚ) (hbe: be ≠ 0) (e1: be^2 = (w^2 - 4*w+2)^2*n)
    (e2: d^2 = w*(w - 4)*(w - 2)^2*n) :
    w ≠ 1 ∧ (w ≠ 2 → ∃ r, w*(w - 4) = r^2) := by
  have hL57: 0 < be^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hbe))
  refine ⟨?_, fun w503105 => ?_⟩
  · rintro rfl
    norm_num at e1 e2
    nlinarith [sq_nonneg d]
  · have hq: w^2 - 4*w+2 ≠ 0 := by
      intro h0
      have: be^2 = 0 := by rw [e1, h0]; ring
      exact hbe (pow_eq_zero_iff two_ne_zero |>.mp this)
    have hL32: (w - 2)*be ≠ 0 := mul_ne_zero (sub_ne_zero.mpr w503105) hbe
    refine ⟨d*(w^2 - 4*w+2) / ((w - 2)*be), ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hL32)]
    linear_combination w*(w - 4)*(w - 2)^2*e1 - (w^2 - 4*w+2)^2*e2
lemma w754697 (w be d d' n n' : ℚ) (hbe: be ≠ 0) (hw0: w ≠ 0)
    (e1: be^2 = (w^2 - 4*w+2)^2*n) (e2: d^2 = w*(w - 4)*(w - 2)^2*n)
    (hL3: be^2 = ((2 / w)^2 - 4*(2 / w)+2)^2*n')
    (hL4: d' ^ 2 = (2 / w)*(2 / w - 4)*(2 / w - 2)^2*n'): False := by
  obtain ⟨h1, h2⟩ := w565946 w be d n hbe e1 e2
  obtain ⟨hL44, h2'⟩ := w565946 (2 / w) be d' n' hbe hL3 hL4
  have w503105: w ≠ 2 := by rintro rfl; norm_num at hL44
  obtain ⟨r, hr⟩ := h2 w503105
  obtain ⟨s, hs⟩ := h2' (by
    intro h
    apply h1
    rw [div_eq_iff hw0] at h
    linarith)
  have ht: (s*w / 2)^2 = 1 - 2*w := by
    have: s^2*w^2 = 4 - 8*w := by
      rw [← hs]; field_simp; ring
    linear_combination this / 4
  have := w617949 (s*w / 2) (2*r) (by rw [ht]; linear_combination 4*hr)
  rw [ht] at this
  exact hw0 (by linarith)
lemma w441101 {R: Type*} [CommRing R] (x y W: R) (h: (x+y)^2 = W*x*y) :
    (x^4+y^4)^2 = (W^2 - 4*W+2)^2*(x^4*y^4) ∧
    (x^4 - y^4)^2 = W*(W - 4)*(W - 2)^2*(x^4*y^4) := by
  have h1: x^4+y^4 = (W^2 - 4*W+2)*(x^2*y^2) := by
    linear_combination (x^2+y^2+(W - 2)*x*y)*h
  constructor
  · rw [h1]; ring
  · linear_combination (x^4+y^4+(W^2 - 4*W+2)*(x^2*y^2))*h1
lemma w157600 {R: Type*} [Field R] [CharZero R] (W: R) (be d n: ℚ) (hbe: be ≠ 0)
    (e1: (be: R)^2 = (W^2 - 4*W+2)^2*n)
    (e2: (d: R)^2 = W*(W - 4)*(W - 2)^2*n) (hW: W^2+2 = 0): False := by
  have h: ((8*d^2 - 9*be^2: ℚ): R) = 0 := by
    push_cast
    linear_combination 8*e2 - 9*e1+(n: R)*(-W^2+8*W - 18)*hW
  have h' : (8*d^2 - 9*be^2: ℚ) = 0 := by exact_mod_cast h
  apply w460011 (4*d / (3*be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero three_ne_zero hbe))]
  linear_combination 2*h'
lemma w431142 {R: Type*} [Field R] [CharZero R] (W: R) (be d n: ℚ) (hbe: be ≠ 0)
    (e1: (be: R)^2 = (W^2 - 4*W+2)^2*n)
    (e2: (d: R)^2 = W*(W - 4)*(W - 2)^2*n) (hW: W^2 - 4*W+8 = 0) :
    False := by
  have h: ((9*d^2 - 8*be^2: ℚ): R) = 0 := by
    push_cast
    linear_combination 9*e2 - 8*e1+(n: R)*(W^2 - 4*W - 4)*hW
  have h' : (9*d^2 - 8*be^2: ℚ) = 0 := by exact_mod_cast h
  apply w460011 (3*d / (2*be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hbe))]
  linear_combination h'
lemma heightOfSplit {R: Type*} [Field R] [CharZero R] (W W' : R) (be d d' n n' : ℚ) (hbe: be ≠ 0)
    (hL1: W*W' = 2)
    (e1: (be: R)^2 = (W^2 - 4*W+2)^2*n)
    (e2: (d: R)^2 = W*(W - 4)*(W - 2)^2*n)
    (hL3: (be: R)^2 = (W' ^ 2 - 4*W' + 2)^2*n')
    (hL4: (d' : R)^2 = W' * (W' - 4)*(W' - 2)^2*n'): False := by
  have hL20: (be: R)^2 ≠ 0 := pow_ne_zero 2 (Rat.cast_ne_zero.mpr hbe)
  have hL9: W ≠ 0 := by rintro rfl; simp at hL1
  have hq: W^2 - 4*W+2 ≠ 0 := by intro h0; apply hL20; rw [e1, h0]; ring
  have hn: (n: R) ≠ 0 := by intro h0; apply hL20; rw [e1, h0]; ring
  have hx: (W' ^ 2 - 4*W' + 2)*W^2 = 2*(W^2 - 4*W+2) := by
    linear_combination (W' * W+2 - 4*W)*hL1
  have hL36: W^4*n = 4*n' := by
    have key: (W^2 - 4*W+2)^2*(W^4*n - 4*n') = 0 := by
      linear_combination (-W^4)*e1+W^4*hL3 +
        (n' : R)*((W' ^ 2 - 4*W' + 2)*W^2+2*(W^2 - 4*W+2))*hx
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hq
    · linear_combination h
  obtain ⟨ρ, hρ⟩ : ∃ ρ: ℚ, W^4 = ρ := ⟨4*n' / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination hL36⟩
  obtain ⟨τ, hτ⟩ : ∃ τ: ℚ, (W^2 - 4*W+2)^2 = τ := ⟨be^2 / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination -e1⟩
  obtain ⟨c, hc⟩ : ∃ c: ℚ, 2*W^3 - 5*W^2+4*W = c := ⟨(ρ+4 - τ) / 4, by
    push_cast; linear_combination (1 / 4: R)*hρ - (1 / 4: R)*hτ⟩
  have hL19: ((2*c^2 - 40*c+34*ρ+64: ℚ): R)*W +
      ((5*c^2 - 4*c*ρ - 16*c - 45*ρ: ℚ): R) = 0 := by
    push_cast
    linear_combination (4*(c: R)+45 - 34*W)*hρ +
      (16 - 5*(c: R)+(20 - 2*(c: R))*W+17*W^2)*hc
  by_cases hL: (2*c^2 - 40*c+34*ρ+64: ℚ) = 0
  · have hf: 4*(W^2+2)*(W^2 - 4*W+8)*(2*W^2 - 2*W+1) = 0 := by
      have h0: ((2*c^2 - 40*c+34*ρ+64: ℚ): R) = 0 := by rw [hL]; simp
      push_cast at h0
      linear_combination h0+(2*((c: R)+(2*W^3 - 5*W^2+4*W)) - 40)*hc +
        34*hρ
    rcases mul_eq_zero.mp hf with hf | hf
    · rcases mul_eq_zero.mp hf with hf | hf
      · rcases mul_eq_zero.mp hf with hf | hf
        · norm_num at hf
        · exact w157600 W be d n hbe e1 e2 hf
      · exact w431142 W be d n hbe e1 e2 hf
    · have w376869: (W' ^ 2 - 4*W' + 8)*W^2 = 0 := by
        linear_combination 4*hf+(W' * W+2 - 4*W)*hL1
      rcases mul_eq_zero.mp w376869 with w376869 | w376869
      · exact w431142 W' be d' n' hbe hL3 hL4 w376869
      · exact hL9 (pow_eq_zero_iff two_ne_zero |>.mp w376869)
  · obtain ⟨w, hw⟩ : ∃ w: ℚ, W = w :=
      ⟨-(5*c^2 - 4*c*ρ - 16*c - 45*ρ) / (2*c^2 - 40*c+34*ρ+64), by
        rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hL)]
        push_cast at hL19 ⊢
        linear_combination hL19⟩
    have hw0: w ≠ 0 := by rintro rfl; simp at hw; exact hL9 hw
    have hW' : W' = ((2 / w: ℚ): R) := by
      push_cast; rw [← hw, eq_div_iff hL9]; linear_combination hL1
    rw [hw] at e1 e2
    rw [hW'] at hL3 hL4
    exact w754697 w be d d' n n' hbe hw0 (by exact_mod_cast e1) (by exact_mod_cast e2)
      (by exact_mod_cast hL3) (by exact_mod_cast hL4)
end w203735
theorem w203735: w737251 := by
  intro R _ _ u hu hY
  obtain ⟨σ, α, A, B, C, E, hα, hA, hB, hC, hE, h1, h2⟩ := hY
  obtain ⟨hsum, hL7, w286148⟩ := hu
  beta_reduce at hA hB hC hE
  have hs: u (σ 0)+u (σ 1)+u (σ 2)+u (σ 3) = 0 := by
    rw [← hsum, ← Equiv.sum_comp σ u, Fin.sum_univ_four]
  have hL25: (u (σ 0): R)+u (σ 1)+u (σ 2)+u (σ 3) = 0 := by exact_mod_cast hs
  have hbe: u (σ 0)+u (σ 1) ≠ 0 := w286148 _ _ (σ.injective.ne (by decide))
  have hL5: ∀ i, (u i: R) ≠ 0 := fun i => Rat.cast_ne_zero.mpr (hL7 i)
  have hL39: A ≠ 0 := by rintro rfl; apply hL5 (σ 0); linear_combination -hA
  have hB0: B ≠ 0 := by rintro rfl; apply hL5 (σ 1); linear_combination -hB
  have hL43: C ≠ 0 := by rintro rfl; apply hL5 (σ 2); linear_combination hC
  have hL27: E ≠ 0 := by rintro rfl; apply hL5 (σ 3); linear_combination hE
  have hAB: A^2*B^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hL39) (pow_ne_zero 2 hB0)
  have hCE: C^2*E^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hL43) (pow_ne_zero 2 hL27)
  obtain ⟨W, w591657⟩ : ∃ W: R, W = α^2*A^2*B^2 / (C^2*E^2) := ⟨_, rfl⟩
  obtain ⟨W', w793955⟩ : ∃ W' : R, W' = α^2*C^2*E^2 / (A^2*B^2) := ⟨_, rfl⟩
  have hL1: W*W' = 2 := by
    rw [w591657, w793955, div_mul_div_comm, div_eq_iff (mul_ne_zero hCE hAB)]
    linear_combination (A^2*B^2*C^2*E^2)*hα
  have hxy: (C^2+E^2)^2 = W*C^2*E^2 := by
    rw [h2, w591657, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hCE]; ring
  have hab: (A^2+B^2)^2 = W' * A^2*B^2 := by
    rw [h1, w793955, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hAB]; ring
  obtain ⟨hL12, w105579⟩ := w203735.w441101 (C^2) (E^2) W hxy
  obtain ⟨hL14, w344523⟩ := w203735.w441101 (A^2) (B^2) W' hab
  have hL37: (C^2)^4 = -(u (σ 2): R) := by rw [← hC]; ring
  have hL41: (E^2)^4 = -(u (σ 3): R) := by rw [← hE]; ring
  have hL46: (A^2)^4 = (u (σ 0): R) := by rw [← hA]; ring
  have hL40: (B^2)^4 = (u (σ 1): R) := by rw [← hB]; ring
  rw [hL37, hL41] at hL12 w105579
  rw [hL46, hL40] at hL14 w344523
  apply w203735.heightOfSplit W W' (u (σ 0)+u (σ 1)) (u (σ 2) - u (σ 3)) (u (σ 0) - u (σ 1))
    (u (σ 2)*u (σ 3)) (u (σ 0)*u (σ 1)) hbe hL1
  · push_cast
    linear_combination hL12+((u (σ 0): R)+u (σ 1) - u (σ 2) - u (σ 3))*hL25
  · push_cast; linear_combination w105579
  · push_cast; linear_combination hL14
  · push_cast; linear_combination w344523
end Arithmetic.LevelSeven.DegreeBounds
end
end

/- P.M40390 · PolynomialValueRadicals.NatAbsBound -/
section
namespace Arithmetic.FourTermBounds
open Classical Arithmetic.LevelSeven Arithmetic.LevelSeven.DegreeBounds NumberField IsDedekindDomain Height Rat.HeightOneSpectrum
theorem w812782 (v: HeightOneSpectrum (𝓞 ℚ)): v.asIdeal = Ideal.span {(natGenerator v: 𝓞 ℚ)} := by
  ext x
  rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), ← span_natGenerator,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    map_natCast]
theorem w005303 (v: HeightOneSpectrum (𝓞 ℚ)) (z: ℤ) (n: ℕ) :
    v.valuation ℚ z ≤ WithZero.exp (-(n: ℤ)) ↔ (natGenerator v: ℤ)^n ∣ z := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  refine (v.valuation_of_algebraMap (K := ℚ) (z: 𝓞 ℚ) ▸ v.intValuation_le_pow_iff_mem z n).trans ?_
  rw [w812782, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_pow, map_natCast, map_intCast, Int.cast_id]
theorem v708517 {P: HeightOneSpectrum (𝓞 ℚ) → Prop} {T: Finset ℕ} (hT: ∀ l ∈ T, l ≠ 0)
    (key: ∀ v, P v → natGenerator v ∈ T): Field.v655071 P ≤ Real.log (T.prod id: ℕ) := by
  have inj: Function.Injective (natGenerator (R := 𝓞 ℚ)) := fun v w h =>
    HeightOneSpectrum.ext (by rw [w812782 v, w812782 w, h])
  have fin: {v | P v}.Finite := (T.finite_toSet.preimage inj.injOn).subset key
  have e: Field.v655071 P = ∑ l ∈ fin.toFinset.image natGenerator, Real.log l := by
    rw [Finset.sum_image inj.injOn]
    refine (finsum_mem_eq_finite_toFinset_sum _ fin).trans (Finset.sum_congr rfl fun v _ => ?_)
    rw [w812782, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  rw [e, Nat.cast_prod, Real.log_prod (f := fun l => ((id l: ℕ): ℝ)) fun l hl => Nat.cast_ne_zero.2 (hT l hl)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.2 fun v w573381 => key v (fin.mem_toFinset.1 w573381)) fun l _ _ => Real.log_natCast_nonneg l
theorem w863605 {s: Fin 4 → ℤ} (hs: ∀ i, s i ≠ 0) (hg: Finset.univ.gcd s = 1) :
    Field.smallOrderWeight (fun i => (s i: ℚ)) ≤ Real.log (v925712 s) := by
  refine v708517 (fun l hl => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero) ?_
  rintro v ⟨i, j, h1, h2, h3⟩
  have lt: ∀ z: ℤ, v.valuation ℚ z < 1 → (natGenerator v: ℤ) ∣ z := fun z h => by
    rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)] at h
    have := (v.valuation_lt_one_iff_mem (K := ℚ) (z: 𝓞 ℚ)).1 h
    rwa [w812782, Ideal.mem_span_singleton, ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast,
      map_intCast, Int.cast_id] at this
  have e: v.valuation ℚ (s j: ℚ) = 1 := le_antisymm (by simpa using (w005303 v (s j) 0).2 (by simp))
    (not_lt.1 fun h => (Nat.prime_iff_prime_int.1 (prime_natGenerator v)).not_dvd_one
      (hg ▸ Finset.dvd_gcd fun k _ => lt _ ((h1 k).trans_lt h)))
  rw [map_div₀, e, div_one] at h2 h3
  exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨prime_natGenerator v, Int.natCast_dvd.1
    ((lt _ h2).trans (Finset.dvd_prod_of_mem s (Finset.mem_univ i))),
    Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ => hs k)⟩, i, lt _ h2,
    fun h => h3.not_ge ((w005303 v (s i) 7).2 h)⟩
theorem w404213 (c x: Fin 4 → ℤ) (k: Fin 4 → ℕ) (hk: ∀ i, 7 ≤ k i) (g: ℤ)
    (s' : Fin 4 → ℤ) (hs: ∀ i, c i*x i^k i = g*s' i) (l: ℤ) (hl: Prime l)
    (hlc: ¬ l ∣ ∏ i, c i) (hlg: ¬ l ∣ g) (i: Fin 4) (hli: l ∣ s' i): l^7 ∣ s' i := by
  have hci: ¬ l ∣ c i := fun h => hlc (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  have h1: l ∣ c i*x i^k i := by rw [hs i]; exact Dvd.dvd.mul_left hli g
  have h2: l ∣ x i := hl.dvd_of_dvd_pow ((hl.dvd_or_dvd h1).resolve_left hci)
  have h3: l^7 ∣ g*s' i := by
    rw [← hs i]
    exact Dvd.dvd.mul_left ((pow_dvd_pow_of_dvd h2 7).trans (pow_dvd_pow _ (hk i))) _
  have hcop: IsCoprime (l^7) g := ((Prime.coprime_iff_not_dvd hl).2 hlg).pow_left
  exact hcop.dvd_of_dvd_mul_left h3
theorem w746539 (x: Fin 4 → ℤ) (k: Fin 4 → ℕ) (hx: Finset.univ.gcd x = 1) :
    Finset.univ.gcd (fun i => x i^k i) = 1 := by
  set d := Finset.univ.gcd (fun i => x i^k i) with hd
  have hL7: 0 ≤ d := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  by_cases h1: d.natAbs = 1
  · have := Int.natAbs_of_nonneg hL7
    omega
  obtain ⟨p, hp, hpd⟩ := Int.exists_prime_and_dvd h1
  have hpx: p ∣ Finset.univ.gcd x := Finset.dvd_gcd fun i _ =>
    hp.dvd_of_dvd_pow (hpd.trans (Finset.gcd_dvd (f := fun i => x i^k i) (Finset.mem_univ i)))
  rw [hx] at hpx
  exact absurd (isUnit_of_dvd_one hpx) hp.not_isUnit
variable {A B: ℕ} (h: ∀ s: Fin 4 → ℚ, IsNondegenerateZeroSum s → logHeight s ≤ A*Field.smallOrderWeight s+B)
include h
theorem w705966 (s: Fin 4 → ℤ) (hp: IsNondegenerateZeroSum s) (hg: Finset.univ.gcd s = 1) (i: Fin 4) :
    (s i).natAbs ≤ 3^B*v925712 s^A := by
  have w: (0: ℝ) < v925712 s := Nat.cast_pos.2 (Finset.prod_pos fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).pos)
  have a := h (fun i => (s i: ℚ)) ⟨(Int.cast_sum _ _).symm.trans (Int.cast_eq_zero.2 hp.1),
    fun i => Int.cast_ne_zero.2 (hp.2.1 i), fun i j e => (Int.cast_add _ _).symm.trans_ne
      (Int.cast_ne_zero.2 (hp.2.2 i j e))⟩
  have b := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
  have c: Real.log ((s i).natAbs: ℝ) ≤ Real.log ((⨆ i, |s i| : ℤ): ℝ) :=
    Real.log_le_log (Nat.cast_pos.2 (Int.natAbs_pos.2 (hp.2.1 i))) (by
      rw [Nat.cast_natAbs]; exact Int.cast_le.2 (le_ciSup (Finite.bddAbove_range fun i => |s i|) i))
  have d: 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
  have e := mul_le_mul_of_nonneg_left (w863605 hp.2.1 hg) (Nat.cast_nonneg A)
  have f := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg B)
  refine (Nat.cast_le (α := ℝ)).1 ((Real.log_le_log_iff (Nat.cast_pos.2 (Int.natAbs_pos.2 (hp.2.1 i)))
    (by push_cast; positivity)).1 ?_)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  exact (c.trans (b.symm.trans_le a)).trans (by linarith)
theorem v623652 (c x: Fin 4 → ℤ) (k: Fin 4 → ℕ) (hk: ∀ i, 7 ≤ k i) (hP: IsNondegenerateZeroSum fun i => c i*x i^k i)
    (hx: Finset.univ.gcd x = 1) (i: Fin 4): (c i*x i^k i).natAbs ≤ 3^B*(∏ i, c i).natAbs^(A+1) := by
  set s: Fin 4 → ℤ := fun i => c i*x i^k i with w333378
  obtain ⟨s', hs', hg1⟩ := Finset.extract_gcd s Finset.univ_nonempty
  set g := Finset.univ.gcd s with w697879
  have hs: ∀ i, c i*x i^k i = g*s' i := fun i => hs' i (Finset.mem_univ i)
  have hg0: g ≠ 0 := by
    intro h
    apply hP.2.1 0
    show c 0*x 0^k 0 = 0
    rw [hs, h, zero_mul]
  have hc0: ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_mul (hP.2.1 i)
  have hL2: ∏ i, c i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hc0 i
  have hy := w746539 x k hx
  have hL3: g ∣ ∏ i, c i := by
    have h1: ∀ j ∈ (Finset.univ: Finset (Fin 4)), g ∣ (∏ i, c i)*x j^k j := by
      intro j _
      have h2: g ∣ c j*x j^k j := Finset.gcd_dvd (f := s) (Finset.mem_univ j)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      calc g ∣ (∏ i ∈ Finset.univ.erase j, c i)*(c j*x j^k j) := Dvd.dvd.mul_left h2 _
        _ = c j*(∏ i ∈ Finset.univ.erase j, c i)*x j^k j := by ring
    have h3 := Finset.dvd_gcd h1
    rw [Finset.gcd_mul_left, hy, mul_one, dvd_normalize_iff] at h3
    exact h3
  have hL4: IsNondegenerateZeroSum s' := by
    refine ⟨?_, ?_, ?_⟩
    · have h := hP.1
      have: ∑ i, (fun i => c i*x i^k i) i = g * ∑ i, s' i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hs i
      rw [this] at h
      exact (mul_eq_zero.1 h).resolve_left hg0
    · intro j hj
      apply hP.2.1 j
      show c j*x j^k j = 0
      rw [hs, hj, mul_zero]
    · intro a b hab h
      apply hP.2.2 a b hab
      show c a*x a^k a+c b*x b^k b = 0
      rw [hs, hs, ← mul_add, h, mul_zero]
  have hL5: ∀ l: ℕ, l ∈ (∏ i, s' i).natAbs.primeFactors.filter
      (fun l: ℕ => ∃ i, (l: ℤ) ∣ s' i ∧ ¬ (l: ℤ)^7 ∣ s' i) → (l: ℤ) ∣ ∏ i, c i := by
    intro l hl
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hl
    obtain ⟨⟨hL0, -, -⟩, j, hj1, hj2⟩ := hl
    by_contra hlc
    exact hj2 (w404213 c x k hk g s' hs l
      (Nat.prime_iff_prime_int.1 hL0) hlc (fun h => hlc (h.trans hL3)) j hj1)
  have hL8: v925712 s' ∣ (∏ i, c i).natAbs := by
    refine (Finset.prod_dvd_prod_of_subset _ (∏ i, c i).natAbs.primeFactors id ?_).trans
      (Nat.prod_primeFactors_dvd _)
    intro l hl
    have hL0: l.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hl).1).1
    exact Nat.mem_primeFactors.2 ⟨hL0, Int.natCast_dvd.1 (hL5 l hl), Int.natAbs_ne_zero.2 hL2⟩
  have hL1: 0 < (∏ i, c i).natAbs := Int.natAbs_pos.2 hL2
  have hw: v925712 s' ≤ (∏ i, c i).natAbs := Nat.le_of_dvd hL1 hL8
  have hL6: g.natAbs ≤ (∏ i, c i).natAbs := Nat.le_of_dvd hL1 (Int.natAbs_dvd_natAbs.2 hL3)
  calc (c i*x i^k i).natAbs = g.natAbs*(s' i).natAbs := by rw [← Int.natAbs_mul, hs]
    _ ≤ (∏ i, c i).natAbs*(3^B*v925712 s' ^ A) := Nat.mul_le_mul hL6 (w705966 h s' hL4 hg1 i)
    _ ≤ (∏ i, c i).natAbs*(3^B*(∏ i, c i).natAbs^A) := by gcongr
    _ = _ := by ring
end Arithmetic.FourTermBounds
end

/- P.M70134 · PolynomialValueRadicals.HeightOneSpectrumSupport -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open NumberField IsDedekindDomain TwoAdicEighthPowers
open Classical Height Module
namespace w058713
theorem w413764 (u: WithZero (Multiplicative ℤ)) (hu0: u ≠ 0) (hu1: u ≤ 1) (n: ℕ) (hn: 7 ≤ n) :
    (u^n = 1 ∨ u^n ≤ WithZero.exp (-7: ℤ)) ∧ (u^n = WithZero.exp (-8: ℤ) → n = 8) := by
  obtain ⟨a, rfl⟩ : ∃ a: ℤ, u = WithZero.exp a := ⟨WithZero.log u, (WithZero.exp_log hu0).symm⟩
  have ha: a ≤ 0 := by
    rw [← WithZero.exp_zero] at hu1
    exact WithZero.exp_le_exp.mp hu1
  have hn' : (7: ℤ) ≤ n := by exact_mod_cast hn
  rw [← WithZero.exp_nsmul]
  refine ⟨?_, fun h => ?_⟩
  · rcases eq_or_lt_of_le ha with h0 | h0
    · left
      simp [h0]
    · right
      rw [WithZero.exp_le_exp, nsmul_eq_mul]
      nlinarith
  · rw [WithZero.exp_inj, nsmul_eq_mul] at h
    have h1: -1 ≤ a := by nlinarith
    have h2: a ≠ 0 := by
      rintro rfl
      simp at h
    have h3: a = -1 := by omega
    subst h3
    omega
theorem v708517 {F: Type} [Field F] [NumberField F] (P: HeightOneSpectrum (𝓞 F) → Prop)
    (T: Set (HeightOneSpectrum (𝓞 F))) (hT: T.Finite) (h: ∀ v, P v → v ∈ T) :
    v655071 P ≤ ∑ v ∈ hT.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
  have hsub: {v | P v} ⊆ T := h
  calc v655071 P = ∑ᶠ (v) (_: v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) := rfl
    _ = ∑ v ∈ (hT.subset hsub).toFinset, Real.log (Ideal.absNorm v.asIdeal) :=
        finsum_mem_eq_finite_toFinset_sum _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Set.Finite.toFinset_subset_toFinset.mpr hsub) fun _ _ _ => Real.log_natCast_nonneg _
theorem v093008 {F: Type} [Field F] [NumberField F] (v: HeightOneSpectrum (𝓞 F)) (c: F)
    (hc: c ≠ 0) (h1: ¬ 1 < v.valuation F c) (h2: ¬ 1 < v.valuation F c⁻¹) :
    v.valuation F c = 1 := by
  have hc' : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  rw [map_inv₀, not_lt, inv_le_one₀ (zero_lt_iff.mpr hc')] at h2
  exact le_antisymm (not_lt.mp h1) h2
theorem w725666 {F: Type} [Field F] [NumberField F] (v: HeightOneSpectrum (𝓞 F))
    (c x: Fin 4 → F) (n: Fin 4 → ℕ) (hc: ∀ i, v.valuation F (c i) = 1) (i: Fin 4) :
    v.valuation F (c i*x i^n i / (c 0*x 0^n 0)) =
      v.valuation F (x i)^n i*(v.valuation F (x 0)^n 0)⁻¹ := by
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hc, hc, one_mul, one_mul, div_eq_mul_inv]
end w058713
theorem w058713: w549503 := by
  intro e C G G' A hW hO F _ _ S c hS
  classical
  set T: Set (HeightOneSpectrum (𝓞 F)) := S ∪ ⋃ i, (HeightOneSpectrum.Support (𝓞 F) (c i) ∪
    HeightOneSpectrum.Support (𝓞 F) (c i)⁻¹) with hT
  have hL3: T.Finite := hS.union (Set.finite_iUnion fun i =>
    (HeightOneSpectrum.Support.finite _ _).union (HeightOneSpectrum.Support.finite _ _))
  set w700898: ℝ := ∑ v ∈ hL3.toFinset, Real.log (Ideal.absNorm v.asIdeal) with w573568
  set B: ℝ := ((2*Arithmetic.LevelSeven.DegreeBounds.v258725 ((e 3+3)^3): ℕ): ℝ)*w700898 +
    (bound (C 3 (finrank ℚ F)) ((e 3+3)^3) (finrank ℚ F) G G' A: ℝ) *
      (1+Real.log |(discr F: ℝ)|) with hB
  refine Set.Finite.subset ((Set.finite_iUnion fun i => hO F T i hL3).union
    (Set.Finite.pi (t := fun _: Fin 4 => {y: F | logHeight₁ y ≤ B})
      fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)) ?_
  rintro s ⟨hL2, x, n, ⟨hL1, w245624⟩, hsx, hprim⟩
  have hd: c 0*x 0^n 0 ≠ 0 := by
    intro h
    apply hL2.2.1 0
    rw [(hsx 0).2, h, div_zero]
  have hs0: s 0 = 1 := by rw [(hsx 0).2, div_self hd]
  have hcx: ∀ i, c i ≠ 0 ∧ x i ≠ 0 := by
    intro i
    have hni: n i ≠ 0 := by have := (hsx i).1; omega
    constructor
    · intro h
      apply hL2.2.1 i
      rw [(hsx i).2, h, zero_mul, zero_div]
    · intro h
      apply hL2.2.1 i
      rw [(hsx i).2, h, zero_pow hni, mul_zero, zero_div]
  have hloc: ∀ v ∉ T, (∀ i, v.valuation F (s i) =
      v.valuation F (x i)^n i*(v.valuation F (x 0)^n 0)⁻¹) ∧
      (∀ i, v.valuation F (x i) ≠ 0 ∧ v.valuation F (x i) ≤ 1) ∧
      (∃ k, v.valuation F (x k)^n k = 1) ∧ v.valuation F (x 0)^n 0 ≠ 0 := by
    intro v w573381
    have hL8: v ∉ S := fun h => w573381 (Or.inl h)
    have hc1: ∀ i, v.valuation F (c i) = 1 := by
      intro i
      refine w058713.v093008 v (c i) (hcx i).1 (fun h => w573381 ?_) (fun h => w573381 ?_)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl h⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr h⟩)
    have hsup := hprim v hL8
    have hx1: ∀ i, v.valuation F (x i) ≤ 1 := by
      intro i
      rw [← hsup]
      exact Finset.le_sup (f := fun i => v.valuation F (x i)) (Finset.mem_univ i)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v.valuation F (x i))
    refine ⟨fun i => by rw [(hsx i).2]; exact w058713.w725666 v c x n hc1 i,
      fun i => ⟨(Valuation.ne_zero_iff _).mpr (hcx i).2, hx1 i⟩, ⟨k, ?_⟩,
      pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hcx 0).2)⟩
    have hL6: v.valuation F (x k) = 1 := hk.symm.trans hsup
    rw [hL6, one_pow]
  have hL11: smallOrderWeight s ≤ w700898 := by
    unfold smallOrderWeight
    apply w058713.v708517 _ T hL3
    intro v w573381
    by_contra hL9
    obtain ⟨hL0, hu, ⟨k, hk⟩, hD⟩ := hloc v hL9
    obtain ⟨i, j, hmax, hlt, hgt⟩ := w573381
    have hL10: (v.valuation F (x 0)^n 0)⁻¹ ≠ 0 := inv_ne_zero hD
    have hL5: v.valuation F (x j)^n j = 1 := by
      refine le_antisymm (pow_le_one₀ zero_le (hu j).2) ?_
      have := mul_le_mul_left (hmax k) (v.valuation F (x 0)^n 0)
      rw [hL0 k, hL0 j, inv_mul_cancel_right₀ hD, inv_mul_cancel_right₀ hD, hk] at this
      exact this
    have hq: v.valuation F (s i / s j) = v.valuation F (x i)^n i := by
      rw [map_div₀, hL0 i, hL0 j, hL5, one_mul, mul_div_assoc, div_self hL10, mul_one]
    rw [hq] at hlt hgt
    rcases (w058713.w413764 _ (hu i).1 (hu i).2 (n i) (hsx i).1).1 with h | h
    · exact absurd h (ne_of_lt hlt)
    · exact absurd h (not_le.mpr hgt)
  have hL4: ∀ v ∉ T, v.valuation F (s hL1) ≠
      WithZero.exp (-8: ℤ)*Finset.univ.sup fun j => v.valuation F (s j) := by
    intro v w573381
    obtain ⟨hL0, hx, ⟨k, hk⟩, hD⟩ := hloc v w573381
    have hsup: (Finset.univ.sup fun j => v.valuation F (s j)) =
        (v.valuation F (x 0)^n 0)⁻¹ := by
      refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
      · rw [hL0 j]
        calc _ ≤ 1*(v.valuation F (x 0)^n 0)⁻¹ :=
              mul_le_mul_left (pow_le_one₀ zero_le (hx j).2) _
          _ = _ := one_mul _
      · calc (v.valuation F (x 0)^n 0)⁻¹ = v.valuation F (s k) := by rw [hL0 k, hk, one_mul]
          _ ≤ _ := Finset.le_sup (f := fun j => v.valuation F (s j)) (Finset.mem_univ k)
    rw [hsup, hL0 hL1]
    intro h
    exact w245624 ((w058713.w413764 _ (hx hL1).1 (hx hL1).2 _ (hsx hL1).1).2
      (mul_right_cancel₀ (inv_ne_zero hD) h))
  rcases hW F s hL2 with hY | hY
  · exact Or.inl (Set.mem_iUnion.mpr ⟨hL1, hs0, hL2, hY, hL4⟩)
  · have hlh: logHeight s ≤ B := hY.trans (by rw [hB]; gcongr)
    refine Or.inr (Set.mem_univ_pi.mpr fun j => ?_)
    show logHeight₁ (s j) ≤ B
    refine le_trans ?_ hlh
    have hL7: ![s j, 1] = s ∘ ![j, 0] := by
      funext k
      fin_cases k <;> simp [hs0]
    rw [logHeight₁_eq_logHeight, hL7]
    exact logHeight_comp_le _ _
end Arithmetic.LevelSeven.Field
end
end

/- P.M06116 · PolynomialValueRadicals.PowIdentity -/
section
namespace Arithmetic.FourTermBounds
open Classical Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.LevelSeven.Field.w058713 NumberField IsDedekindDomain Height
variable {F: Type} [Field F] [NumberField F] {c: Fin 4 → F} {N: ℕ}
theorem w900915 (hc: ∀ i, c i ≠ 0): {v: HeightOneSpectrum (𝓞 F) | ∃ i, v.valuation F (c i) ≠ 1}.Finite :=
  (Set.finite_iUnion fun i => (HeightOneSpectrum.Support.finite (𝓞 F) (c i)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) (c i)⁻¹)).subset fun v ⟨i, h⟩ => Set.mem_iUnion.2 ⟨i, by_contra fun z =>
      h (v093008 v _ (hc i) (fun a => z (.inl a)) fun a => z (.inr a))⟩
theorem v455516 (hN: 7 ≤ N) {x: Fin 4 → F} {t: F} (h: ∀ i, c i*x i^N / t ≠ 0) {v: HeightOneSpectrum (𝓞 F)}
    (w573381: ¬ ∃ i, v.valuation F (c i) ≠ 1) {i j: Fin 4} {y: WithZero (Multiplicative ℤ)}
    (e: v.valuation F (c i*x i^N / t / (c j*x j^N / t)) = y) (h1: y ≤ 1) :
    (y = 1 ∨ y ≤ WithZero.exp (-7: ℤ)) ∧ (y = WithZero.exp (-8: ℤ) → N = 8) := by
  have x0: ∀ i, x i ≠ 0 := fun i z => h i (by rw [z, zero_pow (by omega), mul_zero, zero_div])
  have c1: ∀ i, v.valuation F (c i) = 1 := fun i => by_contra fun z => w573381 ⟨i, z⟩
  rw [div_div_div_cancel_right₀ (div_ne_zero_iff.1 (h 0)).2, mul_div_mul_comm, ← div_pow, map_mul, map_div₀, c1, c1,
    div_one, one_mul, map_pow] at e
  subst e
  exact w413764 _ ((Valuation.ne_zero_iff _).2 (div_ne_zero (x0 i) (x0 j)))
    ((pow_le_one_iff_of_nonneg zero_le (by omega)).1 h1) N hN
end Arithmetic.FourTermBounds
end

/- P.M84602 · PolynomialValueRadicals.PowEqUniv -/
section
namespace Arithmetic.LevelSeven
theorem w105475 (n: ℕ): ∃ x y z w: ℤ, x^2+x*y - y^2 = 5*z^2 ∧ x^2 - x*y - y^2 = w^2 ∧
    Even x ∧ Odd y ∧ ¬ 3 ∣ y ∧ 3^(n+1) ∣ x+y := by
  induction n with
  | zero => exact ⟨2, 1, 1, 1, by decide⟩
  | succ n h =>
    obtain ⟨x, y, z, w, h1, h2, ex, hL0, w501625, h3⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, x = 3*k - y := have ⟨k, hk⟩ := (dvd_pow_self 3 n.succ_ne_zero).trans h3; ⟨k, by omega⟩
    generalize hx: 3*k - y = x at *
    refine ⟨-x*(x^8 - 6*x^4*y^4+12*x^2*y^6 - 3*y^8),
      y*(3*(x^8 - 4*x^6*y^2+2*x^4*y^4) - y^8),
      z*(x^8 - 4*x^6*y^2+10*x^4*y^4 - 4*x^2*y^6+y^8 -
        2*x*y*(x^6+x^4*y^2 - x^2*y^4 - y^6)),
      w*(x^8 - 4*x^6*y^2+10*x^4*y^4 - 4*x^2*y^6+y^8 +
        2*x*y*(x^6+x^4*y^2 - x^2*y^4 - y^6)),
      by rw [mul_pow z, ← mul_assoc 5, ← h1]; ring, by rw [mul_pow w, ← h2]; ring, ex.neg.mul_right _,
      hL0.mul (Even.sub_odd ?_ hL0.pow), fun c => w501625 ((Int.prime_three.dvd_or_dvd c).elim id fun c => ?_), ?_⟩
    · convert ex.mul_right (3*(x^7 - 4*x^5*y^2+2*x^3*y^4)) using 1; ring
    · exact Int.prime_three.dvd_of_dvd_pow ((dvd_sub_right (dvd_mul_right 3 _)).1 c)
    · have: (3: ℤ) ∣ -((x+y)*(x^7 - 5*x^6*y+9*x^5*y^2 - x^4*y^3 - 13*x^3*y^4 +
          21*x^2*y^5 - 17*x*y^6+13*y^7) - 3*(4*y^8)) :=
        ((Dvd.dvd.mul_right ⟨k, by omega⟩ _).sub (dvd_mul_right _ _)).neg_right
      rw [pow_succ]
      exact (mul_dvd_mul h3 this).trans (dvd_of_eq (by ring))
theorem w610824: {v: Fin 4 → ℤ | 125*v 0^6+v 1^6+2*v 2^6 = 2*v 3^6 ∧ (∀ i, v i ≠ 0) ∧
    Finset.univ.gcd v = 1}.Infinite := by
  refine Set.Infinite.of_image (fun v => (v 3+v 2).natAbs) (Set.infinite_of_forall_exists_gt fun n => ?_)
  obtain ⟨x, y, z, w, h1, h2, ex, hL0, w501625, h3⟩ := w105475 n
  obtain ⟨v, w573381, g⟩ := Finset.extract_gcd ![z, w, y, x] Finset.univ_nonempty
  generalize Finset.univ.gcd ![z, w, y, x] = d at w573381
  obtain rfl: z = d*v 0 := w573381 0 (Finset.mem_univ _)
  obtain rfl: w = d*v 1 := w573381 1 (Finset.mem_univ _)
  obtain rfl: y = d*v 2 := w573381 2 (Finset.mem_univ _)
  obtain rfl: x = d*v 3 := w573381 3 (Finset.mem_univ _)
  have d0: d ≠ 0 := by rintro rfl; simp at w501625
  have w802905 := ((ex.pow_of_ne_zero two_ne_zero).add (ex.mul_right (d*v 2))).sub_odd (hL0.pow (n := 2))
  have w538570 := ((ex.pow_of_ne_zero two_ne_zero).sub (ex.mul_right (d*v 2))).sub_odd (hL0.pow (n := 2))
  have hL1 := ex.add_odd hL0
  rw [← mul_add] at h3 hL1
  have h4 := Int.prime_three.pow_dvd_of_dvd_mul_left _ (fun c => w501625 (c.mul_right _)) h3
  refine ⟨_, ⟨v, ⟨mul_left_cancel₀ (pow_ne_zero 6 d0) ?_, fun i c => ?_, g⟩, rfl⟩, ?_⟩
  · rw [show d^6*(125*v 0^6+v 1^6+2*v 2^6) =
      (5*(d*v 0)^2)^3+((d*v 1)^2)^3+2*(d*v 2)^6 by ring, ← h1, ← h2]; ring
  · fin_cases i
    · rw [h1, show v 0 = 0 from c] at w802905; simp at w802905
    · rw [h2, show v 1 = 0 from c] at w538570; simp at w538570
    · rw [show v 2 = 0 from c] at w501625; simp at w501625
    · rw [show v 3 = 0 from c, zero_add] at h3; exact w501625 ((dvd_pow_self 3 n.succ_ne_zero).trans h3)
  · have := Nat.le_of_dvd (Int.natAbs_pos.2 fun c => by rw [c] at hL1; simp at hL1) (Int.natAbs_dvd_natAbs.2 h4)
    rw [Int.natAbs_pow] at this
    exact (n.lt_succ_self.trans (Nat.lt_pow_self (by norm_num))).trans_le this
end Arithmetic.LevelSeven
end

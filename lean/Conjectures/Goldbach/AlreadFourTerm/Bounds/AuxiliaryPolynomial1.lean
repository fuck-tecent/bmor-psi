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

/- P.M39045 · PolynomialValueRadicals.Submodule -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w123870
def w098652 {L: Type} [Field L] [Algebra ℂ L] (x e: L): Prop :=
  @IsIntegral (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra e
def w003084 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L) (B: ℕ) (e: L): Prop :=
  ∃ P: MvPolynomial (Fin 2) ℂ, P.totalDegree ≤ B ∧ aeval ![x, y] P = Polynomial.aeval x f^(2*n^2)*e
def w026548 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y e: L): Prop :=
  w003084 n f x y (w354734 n) e ∧ ∃ r: Fin n → Polynomial ℂ, (∀ j, (r j).natDegree ≤ w354734 n) ∧
    e^n + ∑ j, Polynomial.aeval x (r j)*e^(j: ℕ) = 0
def w365865 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y ϖ: L)
    (ε: Fin 4 → Fin 7 → L): Prop :=
  ∃ (γ η: L) (E: Fin 4 → Fin 7 → Fin 4 → L), w026548 n f x y γ ∧ w026548 n f x y η ∧
    (∀ i a j, w026548 n f x y (E i a j)) ∧ ϖ^n = Polynomial.aeval x f*γ ∧
    ∑ i, ∑ a, ε i a = 1+Polynomial.aeval x f*η ∧
    ∀ i a, a ≠ 0 → ε i a*natDegreeNeEval c 1 x y i = ϖ*E i a 0+Polynomial.aeval x f*E i a 1 ∧
      ε i a*ϖ^(a: ℕ) = natDegreeNeEval c 1 x y i*E i a 2+Polynomial.aeval x f^7*E i a 3
def w361960 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y ϖ: L) (ε: Fin 4 → Fin 7 → L) :
    Prop :=
  ∃ (A U: MvPolynomial (Fin 2) ℂ) (r: Polynomial ℂ) (E: Fin 4 → Fin 7 → Fin 2 → L),
    (∀ i a j, w026548 n f x y (E i a j)) ∧ A.totalDegree ≤ w354734 n ∧ U.totalDegree ≤ w354734 n ∧
    A.totalDegree+2*v258725 n < v258725 n*f.natDegree ∧ r.Monic ∧ r.natDegree ≤ w354734 n ∧
    aeval ![x, y] U*aeval ![x, y] A = Polynomial.aeval x r ∧
    ∀ i a, ε i a*aeval ![x, y] A = ϖ^(v258725 n / v490912 a)*E i a 0+Polynomial.aeval x f^v258725 n*E i a 1
def w882319 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L) :
    Prop :=
  ∃ (ϖ: L) (ε: Fin 4 → Fin 7 → L), w026548 n f x y ϖ ∧ (∀ i a, w026548 n f x y (ε i a)) ∧
    w365865 n c f x y ϖ ε ∧ w361960 n f x y ϖ ε
def w948463 (Φ: MvPolynomial (Fin 2) ℂ) {L: Type} [Field L] [Algebra ℂ L] (x y: L): Prop :=
  ∀ P: MvPolynomial (Fin 2) ℂ, aeval ![x, y] P = 0 → Φ ∣ P
def w763522 (n: ℕ) (Φ: MvPolynomial (Fin 2) ℂ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L]
    (x y: L): Prop :=
  ∀ e, w098652 x e → ∃ P: MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < Φ.totalDegree) ∧
    aeval ![x, y] P = Polynomial.aeval x f^(2*n^2)*e
def v900284 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L): Prop :=
  ∀ e, w098652 x e → ∀ m: ℕ, ∃ e' w, w098652 x e' ∧ w098652 x w ∧ e = e' + Polynomial.aeval x f^m*w ∧
    w003084 n f x y ((m+2*n^2)*f.natDegree+n) e'
def w865072 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L): Prop :=
  ∀ e, w098652 x e → ∀ (G: Polynomial ℂ) (Q: MvPolynomial (Fin 2) ℂ) (B: ℕ), G ≠ 0 → Q.totalDegree ≤ B →
    aeval ![x, y] Q = Polynomial.aeval x G*(Polynomial.aeval x f^(2*n^2)*e) → w003084 n f x y B e
def w835462 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L): Prop :=
  ∀ e (D: ℕ), w098652 x e → w003084 n f x y D e → n*(D+n) ≤ w354734 n → w026548 n f x y e
def w360380 (n: ℕ) {L: Type} [Field L] [Algebra ℂ L] (x y: L): Prop :=
  ∀ A: MvPolynomial (Fin 2) ℂ, aeval ![x, y] A ≠ 0 → ∃ (U: MvPolynomial (Fin 2) ℂ) (r: Polynomial ℂ),
    r.Monic ∧ aeval ![x, y] U*aeval ![x, y] A = Polynomial.aeval x r ∧
    U.totalDegree ≤ 2*n*(A.totalDegree+n) ∧ r.natDegree ≤ n*(A.totalDegree+n)
def w591434 (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x: L) (T: Finset (Valuation L Γ)): Prop :=
  ∀ v, v ∈ T ↔ PlaceImpl ℂ v ∧ (∃ t, primrecSucc (v t) = 1) ∧ v (Polynomial.aeval x f) < 1
def w539031 (c: Fin 4 → Fin 3 → ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L) (T: Finset (Valuation L Γ))
    (cl: Valuation L Γ → Fin 4 × Fin 7): Prop :=
  ∀ v ∈ T, ((cl v).2 = 0 ∨ primrecSucc (v (natDegreeNeEval c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g: Fin 2 → L,
    (∀ j, v (g j) ≤ 1) → ∃ q: Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1
def w698872 (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x: L) (T: Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w: L, w098652 x u → w098652 x w → ∀ m: ℕ, (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ primrecSucc (v w) ≤ primrecSucc (v u)) ∨
    (m: ℤ)*primrecSucc (v (Polynomial.aeval x f)) ≤ primrecSucc (v u)) →
    ∃ b c, w098652 x b ∧ w098652 x c ∧ u = w*b+Polynomial.aeval x f^m*c
def w469005 (Φ: MvPolynomial (Fin 2) ℂ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x: L)
    (T: Finset (Valuation L Γ)): Prop :=
  (∀ v ∈ T, ∀ e, w098652 x e → v e ≤ 1) ∧ (∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
  ∀ (τ: Valuation L Γ → L) (m: ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
    ∃ e, w098652 x e ∧ ∀ v ∈ T, e = τ v ∨ (m: ℤ) ≤ primrecSucc (v (e - τ v))
def w026782 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L) (T: Finset (Valuation L Γ))
    (cl: Valuation L Γ → Fin 4 × Fin 7): Prop :=
  ∃ A: MvPolynomial (Fin 2) ℂ, A.totalDegree+2*v258725 n < v258725 n*f.natDegree ∧ aeval ![x, y] A ≠ 0 ∧
    ∀ v ∈ T, ((v258725 n / v490912 (cl v).2: ℕ): ℤ) ≤ primrecSucc (v (aeval ![x, y] A))
def w448097 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L) (T: Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w: L, w098652 x u → w098652 x w → ∀ m w496364 w700898: ℕ, w003084 n f x y w496364 u → w003084 n f x y w700898 w → m ≤ v258725 n →
    w496364+w700898 ≤ 10^5*n^6 → (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ primrecSucc (v w) ≤ primrecSucc (v u)) ∨
      (m: ℤ)*primrecSucc (v (Polynomial.aeval x f)) ≤ primrecSucc (v u)) →
    ∃ b c, w026548 n f x y b ∧ w026548 n f x y c ∧ u = w*b+Polynomial.aeval x f^m*c
def w644963 (n: ℕ) (f: Polynomial ℤ) {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (T: Finset (Valuation L Γ)) (cl: Valuation L Γ → Fin 4 × Fin 7) (ϖ: L) (ε: Fin 4 → Fin 7 → L): Prop :=
  w098652 x ϖ ∧ w003084 n f x y (30*n^4) ϖ ∧ w026548 n f x y ϖ ∧
  (∀ i a, w098652 x (ε i a) ∧ w003084 n f x y (1600*n^4) (ε i a) ∧ w026548 n f x y (ε i a)) ∧
  ∀ v ∈ T, primrecSucc (v ϖ) = 1 ∧ ∀ i a, (cl v = (i, a) → ε i a = 1 ∨ (v258725 n: ℤ) ≤ primrecSucc (v (ε i a - 1))) ∧
    (cl v ≠ (i, a) → ε i a = 0 ∨ (v258725 n: ℤ) ≤ primrecSucc (v (ε i a)))
theorem w969858 (m: Fin 2 →₀ ℕ): (m.sum fun _ e => e) = m 0+m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
theorem w684711 {R L: Type} [CommRing R] [Field L] [Algebra R L] (x y: L)
    (Q: MvPolynomial (Fin 2) R) :
    aeval ![x, y] Q = ∑ s ∈ Q.support, algebraMap R L (Q.coeff s)*(x^(s 0)*y^(s 1)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]
theorem w079414 {R: Type} [CommSemiring R] (Q: MvPolynomial (Fin 2) R)
    (s: Fin 2 →₀ ℕ) (hs: s ∈ Q.support): s 0+s 1 ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
theorem w496061 {R: Type} [CommRing R] [IsDedekindDomain R] {u w g: R} (hu: u ≠ 0)
    (hg: g ≠ 0) (h: ∀ P: IsDedekindDomain.HeightOneSpectrum R, g ∈ P.asIdeal →
      (w ≠ 0 ∧ multiplicity P.asIdeal (Ideal.span {w}) ≤ multiplicity P.asIdeal (Ideal.span {u})) ∨
      multiplicity P.asIdeal (Ideal.span {g}) ≤ multiplicity P.asIdeal (Ideal.span {u})) :
    ∃ b c, u = w*b+g*c := by
  have hgs: Ideal.span {g} ≠ ⊥ := by simpa using hg
  have hus: Ideal.span {u} ≠ ⊥ := by simpa using hu
  have hI: Ideal.span {w} ⊔ Ideal.span {g} ≠ ⊥ := ne_bot_of_le_ne_bot hgs le_sup_right
  have hdvd: Ideal.span {w} ⊔ Ideal.span {g} ∣ Ideal.span {u} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hus,
      Multiset.le_iff_count]
    intro K
    by_cases hK: K ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {w} ⊔ Ideal.span {g})
    · have hpr: Prime K := UniqueFactorizationMonoid.prime_of_normalized_factor K hK
      have hL109: K ≠ ⊥ := hpr.ne_zero
      let P: IsDedekindDomain.HeightOneSpectrum R := ⟨K, Ideal.isPrime_of_prime hpr, hL109⟩
      change Multiset.count P.asIdeal _ ≤ Multiset.count P.asIdeal _
      rw [P.count_normalizedFactors_eq_multiplicity hI,
        P.count_normalizedFactors_eq_multiplicity hus]
      have hL180 := P.multiplicity_le_of_ideal_ge
        (le_sup_right: Ideal.span {g} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hgs
      by_cases hL76: g ∈ P.asIdeal
      · rcases h P hL76 with ⟨hw, hwu⟩ | hgu
        · have hws: Ideal.span {w} ≠ ⊥ := by simpa using hw
          exact (P.multiplicity_le_of_ideal_ge
            (le_sup_left: Ideal.span {w} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hws).trans hwu
        · exact hL180.trans hgu
      · have h0: multiplicity P.asIdeal (Ideal.span {g}) = 0 := by
          refine multiplicity_eq_zero_of_not_dvd ?_
          rw [Ideal.dvd_span_singleton]
          exact hL76
        omega
    · rw [Multiset.count_eq_zero.mpr hK]
      exact Nat.zero_le _
  have hmem: u ∈ Ideal.span {w} ⊔ Ideal.span {g} :=
    Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨b, c, by rw [← hyz]; ring⟩
def w771032: ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex (0, k)
  map_zero' := rfl
  map_add' a b := by
    rw [← toLex_add, Prod.mk_add_mk, add_zero]
def w337256: WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative w771032)
theorem w793008 (k: ℤ) :
    w337256 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0: ℝ), k)): Multiplicative (ℝ ×ₗ ℤ)): Γ) :=
  rfl
theorem w378588 (k: ℤ): primrecSucc (w337256 (WithZero.exp k)) = -k ∧
    logLeNatAbs (w337256 (WithZero.exp k)) = 0 := by
  rw [w793008]
  constructor
  · simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
  · simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
theorem w184253: Monotone w337256 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_le
  have hb: b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at hab ⊢
  rw [WithZero.exp_le_exp] at hab
  rw [w793008, w793008, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, hab⟩
theorem w334984 {a: WithZero (Multiplicative ℤ)} (ha: a < 1): w337256 a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]
    exact zero_lt_one
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← map_one w337256, ← WithZero.exp_zero, w793008, w793008,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, ha⟩
def w236138 {R: Type} (L: Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P: IsDedekindDomain.HeightOneSpectrum R): Valuation L Γ :=
  (P.valuation L).map ⟨w337256, w184253⟩
theorem w533778 {R L: Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P: IsDedekindDomain.HeightOneSpectrum R) :
    (∀ g, logLeNatAbs (w236138 L P g) = 0) ∧ (∃ t, primrecSucc (w236138 L P t) = 1) ∧
    (∀ r: R, r ≠ 0 →
      primrecSucc (w236138 L P (algebraMap R L r)) = multiplicity P.asIdeal (Ideal.span {r})) ∧
    (∀ r: R, r ∈ P.asIdeal → w236138 L P (algebraMap R L r) < 1) ∧
    (∀ r: R, w236138 L P (algebraMap R L r) ≤ 1) := by
  refine ⟨fun g => ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [w236138, Valuation.map_apply]
    rcases eq_or_ne (P.valuation L g) 0 with h | h
    · rw [h, map_zero]
      simp [logLeNatAbs]
    · rw [← WithZero.exp_log h]
      exact (w378588 _).2
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
    refine ⟨π, ?_⟩
    rw [w236138, Valuation.map_apply, hπ]
    change primrecSucc (w337256 (WithZero.exp (-1 : ℤ))) = _
    rw [(w378588 _).1]
    rfl
  · rw [w236138, Valuation.map_apply, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hr]
    change primrecSucc (w337256 (WithZero.exp (-((multiplicity P.asIdeal (Ideal.span {r}) : ℕ) : ℤ)))) = _
    rw [(w378588 _).1, neg_neg]
  · rw [w236138, Valuation.map_apply]
    exact w334984 ((P.valuation_lt_one_iff_mem (K := L) r).mpr hr)
  · rw [w236138, Valuation.map_apply, ← map_one w337256]
    exact w184253 (P.valuation_le_one (K := L) r)
theorem w463318 (r: ℝ) (k: ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, k)): Multiplicative (ℝ ×ₗ ℤ)): Γ) = -k := by
  unfold primrecSucc
  rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe]
  simp
theorem w102976 (a b: ℤ) :
    ((Multiplicative.ofAdd (toLex ((0: ℝ), a)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0: ℝ), b)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp
theorem w941312 (a b: ℤ) :
    ((Multiplicative.ofAdd (toLex ((0: ℝ), a)): Multiplicative (ℝ ×ₗ ℤ)): Γ) <
      ((Multiplicative.ofAdd (toLex ((0: ℝ), b)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp
theorem w648220 (a b: ℤ) :
    ((Multiplicative.ofAdd (toLex ((0: ℝ), a)): Multiplicative (ℝ ×ₗ ℤ)): Γ) *
      ((Multiplicative.ofAdd (toLex ((0: ℝ), b)): Multiplicative (ℝ ×ₗ ℤ)): Γ) =
      ((Multiplicative.ofAdd (toLex ((0: ℝ), a+b)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp
theorem w020660 :
    (1: Γ) = ((Multiplicative.ofAdd (toLex ((0: ℝ), (0: ℤ))): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  rw [← WithZero.coe_one]
  rfl
theorem w628947 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0: ℝ), -primrecSucc γ)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨⟨r, k⟩, rfl⟩ : ∃ q: ℝ × ℤ, u = Multiplicative.ofAdd (toLex q) :=
    ⟨ofLex (Multiplicative.toAdd u), by simp⟩
  have hr: r = 0 := by
    unfold logLeNatAbs at hl
    rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe] at hl
    simpa using hl
  subst hr
  rw [w463318]
  simp
theorem w207010 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) (g: L)
    (hg: g ≠ 0): ∃ k: ℤ, v g =
      ((Multiplicative.ofAdd (toLex ((0: ℝ), -k)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ∧ primrecSucc (v g) = k :=
  ⟨primrecSucc (v g), w628947 (v g) ((Valuation.ne_zero_iff v).mpr hg) (w573381 g), rfl⟩
theorem w587178 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) (g: L)
    (M: ℤ): (g = 0 ∨ M ≤ primrecSucc (v g)) ↔
      v g ≤ ((Multiplicative.ofAdd (toLex ((0: ℝ), -M)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  by_cases hg: g = 0
  · subst hg
    simp
  · obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    rw [hk', hk, w102976]
    simp only [hg, false_or]
    omega
theorem w025021 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) :
    (∀ g: L, g ≠ 0 →
      v g = ((Multiplicative.ofAdd (toLex ((0: ℝ), -primrecSucc (v g))): Multiplicative (ℝ ×ₗ ℤ)): Γ)) ∧
    (∀ g h: L, g ≠ 0 → h ≠ 0 → primrecSucc (v (g*h)) = primrecSucc (v g)+primrecSucc (v h)) ∧
    (∀ g: L, g ≠ 0 → primrecSucc (v g⁻¹) = -primrecSucc (v g)) ∧
    (∀ g: L, g ≠ 0 → (v g ≤ 1 ↔ 0 ≤ primrecSucc (v g))) ∧
    (∀ g: L, g ≠ 0 → (v g < 1 ↔ 0 < primrecSucc (v g))) ∧
    (∀ g: L, g ≠ 0 → (v g = 1 ↔ primrecSucc (v g) = 0)) ∧
    (∀ g h: L, g ≠ 0 → h ≠ 0 → (v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g))) ∧
    (∀ (M: ℤ) (g h: L), (g = 0 ∨ M ≤ primrecSucc (v g)) → (h = 0 ∨ M ≤ primrecSucc (v h)) →
      g+h = 0 ∨ M ≤ primrecSucc (v (g+h))) ∧
    ∀ {ι: Type} (S: Finset ι) (g: ι → L) (M: ℤ), (∀ i ∈ S, g i = 0 ∨ M ≤ primrecSucc (v (g i))) →
      ∑ i ∈ S, g i = 0 ∨ M ≤ primrecSucc (v (∑ i ∈ S, g i)) := by
  refine ⟨fun g hg => w628947 (v g) ((Valuation.ne_zero_iff v).mpr hg) (w573381 g), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    obtain ⟨l, hl, hl'⟩ := w207010 w573381 h hh
    rw [hk', hl', map_mul, hk, hl, w648220, w463318]
    ring
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    obtain ⟨l, hl, hl'⟩ := w207010 w573381 g⁻¹ (inv_ne_zero hg)
    have h1: v (g⁻¹*g) = 1 := by rw [inv_mul_cancel₀ hg, map_one]
    rw [map_mul, hl, hk, w648220, w020660, WithZero.coe_inj,
      Multiplicative.ofAdd.injective.eq_iff, toLex_inj] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [hk', hl']
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    rw [hk', hk, w020660, w102976]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    rw [hk', hk, w020660, w941312]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    rw [hk', hk, w020660, WithZero.coe_inj, Multiplicative.ofAdd.injective.eq_iff, toLex_inj]
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := w207010 w573381 g hg
    obtain ⟨l, hl, hl'⟩ := w207010 w573381 h hh
    rw [hk', hl', hk, hl, w102976]
    omega
  · intro M g h hg hh
    exact (w587178 w573381 _ M).2
      (v.map_add_le ((w587178 w573381 g M).1 hg) ((w587178 w573381 h M).1 hh))
  · intro ι S g M hS
    exact (w587178 w573381 _ M).2
      (v.map_sum_le fun i hi => (w587178 w573381 (g i) M).1 (hS i hi))
theorem w753764 {L: Type} [Field L] (v: Valuation L Γ) (g: Polynomial L) (z: L)
    (hc: ∀ i, v (g.coeff i) ≤ 1) (hl: v g.leadingCoeff = 1) (hz: 1 < v z) :
    v (g.eval z) = v z^g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead: v (g.coeff g.natDegree*z^g.natDegree) = v z^g.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  rw [← hlead]
  apply Valuation.map_add_eq_of_lt_right
  rw [hlead]
  apply v.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (g.coeff i)*v z^i ≤ v z^i := mul_le_of_le_one_left' (hc i)
    _ < v z^g.natDegree := pow_lt_pow_right₀ hz hi
theorem w646587: primrecSucc (0: Γ) = 0 := by
  simp [primrecSucc]
theorem w268445 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0)
    {t: L} (hL7: t ≠ 0) (j: ℕ): primrecSucc (v (t^j)) = (j: ℤ)*primrecSucc (v t) := by
  obtain ⟨-, hA2, -⟩ := w025021 w573381
  induction j with
  | zero =>
    have h1 := hA2 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [pow_succ, hA2 _ _ (pow_ne_zero _ hL7) hL7, ih]
    push_cast
    ring
theorem w842090 {R: Type} [CommRing R] (P: MvPolynomial (Fin 2) ℤ) (D: ℕ) (u: R)
    (hP: ∀ m ∈ P.support, m 0+m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D = (P.coeff (Finsupp.single 1 D): R) := by
  have hsum: aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C ((P.coeff m: R)*u^(m 0))*Polynomial.X^(m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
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
theorem w592530 {K E: Type} [Field K] [Field E] [Algebra K E] (x' : K) (y: E)
    (P: MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℤ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g: Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp
theorem w519022 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0)
    (g: L) (hg: g ≠ 0) (n: ℕ): primrecSucc (v (g^n)) = n*primrecSucc (v g) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ((w025021 w573381).2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ n ih =>
    rw [pow_succ, (w025021 w573381).2.1 _ _ (pow_ne_zero n hg) hg, ih]
    push_cast
    ring
theorem w732558 {L: Type} [Field L] {v v' : Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0)
    (hv' : ∀ g, logLeNatAbs (v' g) = 0) (h: ∀ g, v g ≤ 1 → v' g ≤ 1) (g k: L) (hg: g ≠ 0) (hk: k ≠ 0)
    (hle: primrecSucc (v k) ≤ primrecSucc (v g)): primrecSucc (v' k) ≤ primrecSucc (v' g) := by
  obtain ⟨-, m1, i1Impl, l1, -⟩ := w025021 w573381
  obtain ⟨-, w066881, w399631, l2Impl, -⟩ := w025021 hv'
  have hk' : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hgk: g*k⁻¹ ≠ 0 := mul_ne_zero hg hk'
  have h1: v (g*k⁻¹) ≤ 1 := by
    rw [l1 _ hgk, m1 _ _ hg hk', i1Impl _ hk]
    omega
  have h2 := (l2Impl _ hgk).1 (h _ h1)
  rw [w066881 _ _ hg hk', w399631 _ hk] at h2
  omega
theorem w015917 {L: Type} [Field L] {v v' : Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0)
    (hv' : ∀ g, logLeNatAbs (v' g) = 0) (ht: ∃ t, primrecSucc (v t) = 1) (ht' : ∃ t, primrecSucc (v' t) = 1) (hL0: v ≠ v') :
    ∃ g, v g ≤ 1 ∧ 1 < v' g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', ht'⟩ := ht'
  have hL7: t ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at ht
  have hL177: t' ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at ht'
  obtain ⟨e1, -, i1Impl, l1, -⟩ := w025021 w573381
  obtain ⟨e2, -, w399631, l2Impl, -⟩ := w025021 hv'
  have hk: 0 ≤ primrecSucc (v' t) := (l2Impl t hL7).1 (hcon t ((l1 t hL7).2 (by omega)))
  have pos: ∀ g: L, g ≠ 0 → ∀ n: ℕ, primrecSucc (v g) = n → primrecSucc (v' g) = n*primrecSucc (v' t) := by
    intro g hg n hn
    have hp := pow_ne_zero n hL7
    have q: primrecSucc (v (t^n)) = n := by rw [w519022 w573381 t hL7, ht, mul_one]
    have a1 := w732558 w573381 hv' hcon g (t^n) hg hp (le_of_eq (q.trans hn.symm))
    have a2 := w732558 w573381 hv' hcon (t^n) g hp hg (le_of_eq (hn.trans q.symm))
    rw [w519022 hv' t hL7] at a1 a2
    exact le_antisymm a2 a1
  have key: ∀ g: L, g ≠ 0 → primrecSucc (v' g) = primrecSucc (v' t)*primrecSucc (v g) := by
    intro g hg
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (primrecSucc (v g))
    · rw [pos g hg n hn, hn]
      ring
    · have hi := pos g⁻¹ (inv_ne_zero hg) n (by rw [i1Impl g hg, hn, neg_neg])
      rw [w399631 g hg] at hi
      rw [hn]
      linear_combination (-1: ℤ)*hi
  have hL89: primrecSucc (v' t) = 1 := by
    have := key t' hL177
    rw [ht'] at this
    exact Int.eq_one_of_mul_eq_one_right hk this.symm
  apply hL0
  apply Valuation.ext
  intro g
  by_cases hg: g = 0
  · simp [hg]
  · have e: primrecSucc (v' g) = primrecSucc (v g) := by rw [key g hg, hL89, one_mul]
    rw [e1 g hg, e2 g hg, e]
theorem w643745 {L: Type} [Field L] {u: Valuation L Γ} (hu: ∀ g, logLeNatAbs (u g) = 0)
    {z: L} (hz: z ≠ 0) (m: ℕ): primrecSucc (u (z^m)) = m*primrecSucc (u z) := by
  induction m with
  | zero =>
    simpa using ((w025021 hu).2.2.2.2.2.1 1 one_ne_zero).1 (map_one u)
  | succ k ih =>
    rw [pow_succ, (w025021 hu).2.1 _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast; ring
theorem w785718 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0)
    {g: L} (hg: g ≠ 0) (k: ℕ): primrecSucc (v (g^k)) = k*primrecSucc (v g) := by
  have hL3 := w025021 w573381
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (hL3.2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ k ih =>
    rw [pow_succ, hL3.2.1 _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring
theorem w171625 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0)
    {g: L} (hg: g ≠ 0) (k: ℕ): primrecSucc (v (g^k)) = k*primrecSucc (v g) := by
  obtain ⟨-, hmul, -⟩ := w025021 w573381
  induction k with
  | zero =>
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring
theorem w374021 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0)
    {g h: L} (hg: g ≠ 0) (hh: h ≠ 0): primrecSucc (v (g / h)) = primrecSucc (v g) - primrecSucc (v h) := by
  obtain ⟨-, hmul, hinv, -⟩ := w025021 w573381
  rw [div_eq_mul_inv, hmul _ _ hg (inv_ne_zero hh), hinv _ hh]
  ring
def w131318 (a: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), a)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w317554 {a b: ℤ}: w131318 a ≤ w131318 b ↔ a ≤ b := by
  simp [w131318, Prod.Lex.toLex_le_toLex]
theorem w451467 {a b: ℤ}: w131318 a < w131318 b ↔ a < b := by
  simp [w131318, Prod.Lex.toLex_lt_toLex]
theorem w739442 (a b: ℤ): w131318 a*w131318 b = w131318 (a+b) := by
  simp only [w131318, ← WithZero.coe_mul, ← ofAdd_add]
  rw [show toLex ((0: ℝ), a)+toLex ((0: ℝ), b) = toLex ((0: ℝ)+0, a+b) from rfl, add_zero]
theorem w029776: w131318 0 = 1 := rfl
theorem w697165 {γ: Γ} (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0): γ = w131318 (-primrecSucc γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, not_false_eq_true, dite_eq_right,
    WithZero.unzero_coe] at hl ⊢
  simp only [neg_neg, w131318]
  congr 1
  have hu: u = Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd u)).1, (ofLex (Multiplicative.toAdd u)).2)) := rfl
  conv_lhs => rw [hu]
  rw [hl]
theorem w781159 {L: Type} [Field L] {v: Valuation L Γ}
    {t: L} (ht: primrecSucc (v t) = 1): t ≠ 0 := by
  rintro rfl
  simp [primrecSucc] at ht
theorem w699640 {L: Type} [Field L] {v: Valuation L Γ} {z: L} (hz: 1 < v z) {ι: Type}
    (s: Finset ι) (b: ι → L) (k: ι → ℕ) (i0: ι) (hL66: i0 ∈ s) (hL11: v (b i0) = 1)
    (hb: ∀ i ∈ s, i ≠ i0 → k i < k i0 ∧ v (b i) ≤ 1) :
    v (∑ i ∈ s, b i*z^k i) = v z^k i0 := by
  rw [← Finset.add_sum_erase s _ hL66]
  have hlead: v (b i0*z^k i0) = v z^k i0 := by rw [map_mul, hL11, one_mul, map_pow]
  rw [v.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hz) _)
  intro i hi
  obtain ⟨hk, w521748⟩ := hb i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [map_mul, map_pow]
  calc v (b i)*v z^k i ≤ 1*v z^k i := by gcongr
    _ = v z^k i := one_mul _
    _ < v z^k i0 := pow_lt_pow_right₀ hz hk
theorem w255104 (n: ℕ) (a: Fin 7): v258725 n / v490912 a = 84 / v490912 a*(n^2+n+1) := by
  unfold v258725
  generalize n^2+n+1 = R
  fin_cases a <;> simp [v490912] <;> omega
theorem w997995 {R S de F n: ℕ} (hR: R = n^2+n+1) (hde: de ≤ n) (h1: 0 < de)
    (hs: S+168*de < 84*de*F) :
    R*S < (84*R*F - 2*(84*R) - 1+2 - de)*de ∧
      84*R*F - 2*(84*R) - 1+2*(84*R) < 84*R*F ∧ 3 ≤ F := by
  have hF: 3 ≤ F := by
    by_contra h
    push Not at h
    have: 84*de*F ≤ 84*de*2 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, rfl⟩ : ∃ G, F = G+3 := ⟨F - 3, by omega⟩
  have e0: 84*R*(G+3) = 84*(R*G)+252*R := by ring
  have e1: 84*de*(G+3) = 84*(de*G)+252*de := by ring
  rw [e1] at hs
  rw [e0]
  have hR1: n ≤ R := by rw [hR]; omega
  have hL117: de*de < R+de := by
    have: de*de ≤ n*n := Nat.mul_le_mul hde hde
    rw [hR]
    nlinarith
  refine ⟨?_, by omega, by omega⟩
  have e2: 84*(R*G)+252*R - 2*(84*R) - 1+2 - de =
      84*(R*G)+84*R+1 - de := by
    omega
  rw [e2]
  have hL147: de ≤ 84*(R*G)+84*R+1 := by omega
  zify [hL147]
  have hS: (S: ℤ)+1 ≤ 84*(de*G)+84*de := by
    exact_mod_cast (by omega: S+1 ≤ 84*(de*G)+84*de)
  have hL209: (de: ℤ)*de < R+de := by exact_mod_cast hL117
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity: (0: ℤ) ≤ R)]
theorem w617291 {n d m w496364 w700898: ℕ} (hd: d ≤ 6*n^2) (hm: m ≤ v258725 n)
    (hB: w496364+w700898 ≤ 10^5*n^6) :
    n*(2*n^2*d+w496364+w700898+((m+2*n^2)*d+n)+n) ≤ w354734 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold w354734
  unfold v258725 at hm
  have hL80: m*d ≤ (84*(n^2+n+1))*(6*n^2) := Nat.mul_le_mul hm hd
  have hL206: n^2*d ≤ n^2*(6*n^2) := Nat.mul_le_mul_left _ hd
  have p1: n ≤ n^6 := by
    calc n = n^1 := (pow_one n).symm
      _ ≤ n^6 := Nat.pow_le_pow_right hn (by norm_num)
  have p2: n^2 ≤ n^6 := Nat.pow_le_pow_right hn (by norm_num)
  have hL191: n^3 ≤ n^6 := Nat.pow_le_pow_right hn (by norm_num)
  have hL194: n^4 ≤ n^6 := Nat.pow_le_pow_right hn (by norm_num)
  have hL165: 2*n^2*d+w496364+w700898+((m+2*n^2)*d+n)+n ≤ 101600*n^6 := by
    nlinarith
  calc n*(2*n^2*d+w496364+w700898+((m+2*n^2)*d+n)+n)
      ≤ n*(101600*n^6) := Nat.mul_le_mul_left _ hL165
    _ ≤ (9*n)^7 := by ring_nf; nlinarith [Nat.zero_le (n^7)]
theorem w474051 (a b: Γ) (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [primrecSucc, ← WithZero.coe_mul, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]
theorem w945038 (a b: Γ) (ha: a ≠ 0) (hb: b ≠ 0) (hl: logLeNatAbs a = logLeNatAbs b) :
    a ≤ b ↔ primrecSucc b ≤ primrecSucc a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff, hl]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩
theorem w662000 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) {g h: L}
    (hg: g ≠ 0) (hh: h ≠ 0): v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g) :=
  w945038 _ _ ((Valuation.ne_zero_iff v).2 hg) ((Valuation.ne_zero_iff v).2 hh)
    ((w573381 g).trans (w573381 h).symm)
theorem w198155 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) {g h: L}
    {k: ℤ} (hg: g = 0 ∨ k ≤ primrecSucc (v g)) (hh: h = 0 ∨ k ≤ primrecSucc (v h)) :
    g+h = 0 ∨ k ≤ primrecSucc (v (g+h)) := by
  by_cases hg0: g = 0
  · subst hg0
    simpa using hh
  by_cases hL6: h = 0
  · subst hL6
    simpa using hg
  by_cases hs: g+h = 0
  · exact Or.inl hs
  right
  have hg' := hg.resolve_left hg0
  have hh' := hh.resolve_left hL6
  rcases le_max_iff.1 (v.map_add g h) with hm | hm
  · exact hg'.trans ((w662000 w573381 hs hg0).1 hm)
  · exact hh'.trans ((w662000 w573381 hs hL6).1 hm)
theorem w409194 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0)
    (h1: primrecSucc (v 1) = 0) {F e e' w τ: L} {k: ℕ} (hF: v F < 1) (hw: v w ≤ 1)
    (he: e = e' + F^k*w) (ha: e = τ ∨ (k: ℤ) ≤ primrecSucc (v (e - τ))) :
    e' = τ ∨ (k: ℤ) ≤ primrecSucc (v (e' - τ)) := by
  have hk: F^k*w = 0 ∨ (k: ℤ) ≤ primrecSucc (v (F^k*w)) := by
    by_cases h0: F^k*w = 0
    · exact Or.inl h0
    right
    have hL93: F^k ≠ 0 := left_ne_zero_of_mul h0
    have hw0: w ≠ 0 := right_ne_zero_of_mul h0
    rw [map_mul,
      w474051 _ _ ((Valuation.ne_zero_iff v).2 hL93) ((Valuation.ne_zero_iff v).2 hw0)]
    have hw' : 0 ≤ primrecSucc (v w) := by
      have := (w662000 w573381 hw0 one_ne_zero).1 (hw.trans_eq (map_one v).symm)
      rwa [h1] at this
    have hL29: ∀ j: ℕ, F^j ≠ 0 → (j: ℤ) ≤ primrecSucc (v (F^j)) := by
      intro j
      induction j with
      | zero => intro _; rw [pow_zero, h1]; simp
      | succ j ih =>
        intro hj
        have hF0: F ≠ 0 := fun h => hj (by simp [h])
        have hj' : F^j ≠ 0 := pow_ne_zero _ hF0
        rw [pow_succ, map_mul,
          w474051 _ _ ((Valuation.ne_zero_iff v).2 hj') ((Valuation.ne_zero_iff v).2 hF0)]
        have hL195: 1 ≤ primrecSucc (v F) := by
          by_contra hc
          have: v 1 ≤ v F := (w662000 w573381 one_ne_zero hF0).2 (by rw [h1]; omega)
          rw [map_one] at this
          exact absurd hF (not_lt.2 this)
        push_cast
        linarith [ih hj']
    linarith [hL29 k hL93]
  have hsub: e' - τ = (e - τ) + -(F^k*w) := by rw [he]; ring
  have hg: e - τ = 0 ∨ (k: ℤ) ≤ primrecSucc (v (e - τ)) := by
    rcases ha with h | h
    · left; rw [h, sub_self]
    · right; exact h
  have hh: -(F^k*w) = 0 ∨ (k: ℤ) ≤ primrecSucc (v (-(F^k*w))) := by
    rcases hk with h | h
    · left; rw [h, neg_zero]
    · right; rwa [Valuation.map_neg]
  rcases w198155 w573381 hg hh with h | h
  · left
    rw [← hsub] at h
    exact sub_eq_zero.1 h
  · right
    rwa [← hsub] at h
theorem w134838 {n d: ℕ} (hd: d ≤ 6*n^2): (2+2*n^2)*d+n ≤ 30*n^4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1: n ≤ n^4 := by
    calc n = n^1 := (pow_one n).symm
      _ ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2: n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (2+2*n^2)*d+n ≤ (2+2*n^2)*(6*n^2)+n := by gcongr
    _ ≤ 30*n^4 := by nlinarith
theorem w323985 {n d: ℕ} (hd: d ≤ 6*n^2) :
    (v258725 n+2*n^2)*d+n ≤ 1600*n^4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1: n ≤ n^4 := by
    calc n = n^1 := (pow_one n).symm
      _ ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2: n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
  have h3: n^3 ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (v258725 n+2*n^2)*d+n ≤ (v258725 n+2*n^2)*(6*n^2)+n := by gcongr
    _ ≤ 1600*n^4 := by unfold v258725; nlinarith
theorem w354729 {n C: ℕ} (hC: C ≤ 1600): n*(C*n^4+n) ≤ w354734 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h5: n^5 ≤ n^7 := Nat.pow_le_pow_right hn (by norm_num)
  have h2: n^2 ≤ n^7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4: C*n^5 ≤ 1600*n^5 := Nat.mul_le_mul_right _ hC
  unfold w354734
  rw [mul_pow]
  nlinarith
theorem w454788 (a: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a: Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]
theorem w100715 (a: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a: Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]
theorem w548717 {γ δ: Γ} (hγ: γ ≠ 0) (hδ: δ ≠ 0) (hL86: logLeNatAbs γ = 0) (hL84: logLeNatAbs δ = 0) :
    γ ≤ δ ↔ primrecSucc δ ≤ primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [w100715] at hL86 hL84
  rw [w454788, w454788, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, hL86, hL84]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩
theorem w180573 {γ δ: Γ} (hγ: γ ≠ 0) (hδ: δ ≠ 0): primrecSucc (γ*δ) = primrecSucc γ+primrecSucc δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, w454788, w454788, w454788, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring
theorem w737067: primrecSucc (1: Γ) = 0 := by
  rw [← WithZero.coe_one, w454788, toAdd_one, ofLex_zero]
  rfl
def w252062 {L: Type} [Field L] (v: Valuation L Γ) (N: ℤ) (g: L): Prop :=
  g = 0 ∨ N ≤ primrecSucc (v g)
theorem w895586 {L: Type} [Field L] {v: Valuation L Γ} {M N: ℤ} {g: L} (h: M ≤ N)
    (hg: w252062 v N g): w252062 v M g :=
  hg.imp id fun h' => le_trans h h'
theorem w461833 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) {g h: L}
    (hg: g ≠ 0) (hh: h ≠ 0) (hle: v g ≤ v h): primrecSucc (v h) ≤ primrecSucc (v g) :=
  (w548717 ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh) (w573381 g) (w573381 h)).1 hle
theorem w843642 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) {N: ℤ}
    {g h: L} (hg: w252062 v N g) (hh: w252062 v N h): w252062 v N (g+h) := by
  by_cases hs: g+h = 0
  · exact Or.inl hs
  by_cases hg0: g = 0
  · rw [hg0, zero_add]; exact hh
  by_cases hL6: h = 0
  · rw [hL6, add_zero]; exact hg
  have hg' : N ≤ primrecSucc (v g) := hg.resolve_left hg0
  have hh' : N ≤ primrecSucc (v h) := hh.resolve_left hL6
  have hm := v.map_add g h
  rcases le_total (v g) (v h) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_trans hh' (w461833 w573381 hs hL6 hm))
  · rw [max_eq_left hle] at hm
    exact Or.inr (le_trans hg' (w461833 w573381 hs hg0 hm))
theorem w592591 {L: Type} [Field L] {v: Valuation L Γ} {N: ℤ} {g: L}
    (hg: w252062 v N g): w252062 v N (-g) := by
  rcases hg with hg | hg
  · exact Or.inl (by rw [hg, neg_zero])
  · exact Or.inr (by rw [Valuation.map_neg]; exact hg)
theorem w911931 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) {N: ℤ}
    {g h: L} (hg: w252062 v N g) (hh: w252062 v N h): w252062 v N (g - h) := by
  rw [sub_eq_add_neg]; exact w843642 w573381 hg (w592591 hh)
theorem w268030 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) {N: ℤ}
    {ι: Type} (s: Finset ι) (g: ι → L) (hg: ∀ i ∈ s, w252062 v N (g i)) :
    w252062 v N (∑ i ∈ s, g i) :=
  Finset.sum_induction g (w252062 v N) (fun _ _ => w843642 w573381) (Or.inl rfl) hg
theorem w496379 {L: Type} [Field L] {v: Valuation L Γ} {M N: ℤ} {g h: L}
    (hg: w252062 v M g) (hh: w252062 v N h): w252062 v (M+N) (g*h) := by
  by_cases hg0: g = 0
  · exact Or.inl (by rw [hg0, zero_mul])
  by_cases hL6: h = 0
  · exact Or.inl (by rw [hL6, mul_zero])
  refine Or.inr ?_
  rw [v.map_mul, w180573 ((v.ne_zero_iff).2 hg0) ((v.ne_zero_iff).2 hL6)]
  exact add_le_add (hg.resolve_left hg0) (hh.resolve_left hL6)
theorem w325198 {L: Type} [Field L] {v: Valuation L Γ} {N: ℤ} {g: L}
    (hg: w252062 v N g) (k: ℕ): w252062 v (k*N) (g^k) := by
  induction k with
  | zero => exact Or.inr (by rw [pow_zero, v.map_one, w737067]; simp)
  | succ k ih =>
    rw [pow_succ]
    have := w496379 ih hg
    rwa [show (k: ℤ)*N+N = ((k+1: ℕ): ℤ)*N by push_cast; ring] at this
theorem w508569 {L: Type} [Field L] {v: Valuation L Γ} (w573381: ∀ g, logLeNatAbs (v g) = 0) {g: L}
    (hg: v g ≤ 1): w252062 v 0 g := by
  by_cases hg0: g = 0
  · exact Or.inl hg0
  refine Or.inr ?_
  have := w461833 w573381 hg0 one_ne_zero (by rwa [v.map_one])
  rwa [v.map_one, w737067] at this
theorem w709935 {L: Type} [Field L] {v: Valuation L Γ} {g: L} (h: primrecSucc (v g) ≠ 0) :
    g ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact h (by simp [primrecSucc])
theorem w056846 {L: Type} [Field L] {v: Valuation L Γ} {N: ℤ} {u w F: L} {m: ℕ}
    (hu: w252062 v N u) (hm: (m: ℤ)*primrecSucc (v F) ≤ N) :
    u = 0 ∨ (w ≠ 0 ∧ primrecSucc (v w) ≤ primrecSucc (v u)) ∨ (m: ℤ)*primrecSucc (v F) ≤ primrecSucc (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inr (hm.trans h))
theorem w967533 {L: Type} [Field L] {v: Valuation L Γ} {u w F: L} {m: ℕ}
    (hu: w252062 v (primrecSucc (v w)) u) (hw: w ≠ 0) :
    u = 0 ∨ (w ≠ 0 ∧ primrecSucc (v w) ≤ primrecSucc (v u)) ∨ (m: ℤ)*primrecSucc (v F) ≤ primrecSucc (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inl ⟨hw, h⟩)
theorem w415840 {γ δ: Γ} (hγ: γ ≠ 0) (hδ: δ ≠ 0): primrecSucc (γ*δ) = primrecSucc γ+primrecSucc δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring
theorem w332082 {γ: Γ} (hγ: γ ≠ 0) (k: ℕ): primrecSucc (γ^k) = k*primrecSucc γ := by
  induction k with
  | zero =>
    have h1: (1: Γ) = ((1: Multiplicative (ℝ ×ₗ ℤ)): Γ) := rfl
    simp only [pow_zero, h1, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one,
      ofLex_zero, Prod.snd_zero]
    simp
  | succ k ih =>
    rw [pow_succ, w415840 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring
theorem w902353 {R: Type} [CommRing R] (P: MvPolynomial (Fin 2) ℤ) (u: R) (D: ℕ)
    (hP: ∀ m ∈ P.support, m 0+m 1 ≤ D) :
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).coeff D =
      (P.coeff (Finsupp.single 1 D): R) := by
  have hsum: eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support, Polynomial.C ((P.coeff m: R)*u^m 0)*Polynomial.X^m 1 := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Polynomial.C_mul, Polynomial.C_pow, map_intCast]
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
  · rw [MvPolynomial.notMem_support_iff.1 hm, Int.cast_zero]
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
theorem w757514 {R: Type} [CommSemiring R] {P: MvPolynomial (Fin 2) R} {m: Fin 2 →₀ ℕ}
    (hm: m ∈ P.support): m 0+m 1 ≤ P.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
theorem w354635 {n D w673381: ℕ} (hD: D+2*v258725 n < v258725 n*w673381) (hf: w673381 ≤ 6*n^2) :
    1 ≤ n ∧ D ≤ 1512*n^4 ∧ D ≤ w354734 n ∧ 2*n*(D+n) ≤ w354734 n ∧ n*(D+n) ≤ w354734 n ∧
      v258725 n ≤ 252*n^2 := by
  have hn: 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hf
      simp [hf] at hD
    · exact h
  have h3: v258725 n ≤ 252*n^2 := by
    unfold v258725
    nlinarith
  have hA: D ≤ 1512*n^4 := by
    have: v258725 n*w673381 ≤ 252*n^2*(6*n^2) := Nat.mul_le_mul h3 hf
    nlinarith
  have hL197: n^4 ≤ n^7 := Nat.pow_le_pow_right hn (by norm_num)
  have hL208: n^5 ≤ n^7 := Nat.pow_le_pow_right hn (by norm_num)
  have hL193: n ≤ n^4 := by
    calc n = n^1 := (pow_one n).symm
      _ ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
  have hL54: w354734 n = 4782969*n^7 := by unfold w354734; ring
  have hU: 2*n*(D+n) ≤ 3026*n^5 := by
    have: D+n ≤ 1513*n^4 := by omega
    calc 2*n*(D+n) ≤ 2*n*(1513*n^4) := Nat.mul_le_mul_left _ this
      _ = 3026*n^5 := by ring
  refine ⟨hn, hA, ?_, ?_, ?_, h3⟩
  · rw [hL54]; omega
  · rw [hL54]; omega
  · rw [hL54]
    have: n*(D+n) ≤ 2*n*(D+n) := by nlinarith
    omega
theorem irreducibleDividesOfCommonRoot {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (y : L) {p q : Polynomial K} (hq : Irreducible q)
    (h1 : Polynomial.eval₂ φ y q = 0) (h2 : Polynomial.eval₂ φ y p = 0) : q ∣ p := by
  by_contra hnd
  obtain ⟨A, B, hAB⟩ := hq.coprime_iff_not_dvd.mpr hnd
  have he := congrArg (Polynomial.eval₂ φ y) hAB
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h1, h2,
    Polynomial.eval₂_one, mul_zero, mul_zero, zero_add] at he
  exact zero_ne_one he
theorem primitiveDividesOfCommonRoot {R K L : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* L) (hi : Function.Injective φ) (y : L)
    {p q : Polynomial R} (hq : Irreducible q)
    (h1 : Polynomial.eval₂ φ y q = 0) (h2 : Polynomial.eval₂ φ y p = 0) : q ∣ p := by
  have hd : q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [Polynomial.eval₂_C] at h1
    have hr : r = 0 := hi (by rw [h1, map_zero])
    exact hq.ne_zero (by rw [hr, Polynomial.C_0])
  have hprim : q.IsPrimitive := hq.isPrimitive hd
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map K]
  have hg : ((IsFractionRing.lift hi : K →+* L).comp (algebraMap R K)) = φ :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hi r
  apply irreducibleDividesOfCommonRoot (IsFractionRing.lift hi : K →+* L) y
    (hprim.irreducible_iff_irreducible_map_fraction_map.mp hq)
  · rw [Polynomial.eval₂_map, hg, h1]
  · rw [Polynomial.eval₂_map, hg, h2]
theorem w484590 {L: Type} [Field L] [Algebra ℂ L] {x y: L} (hx: Transcendental ℂ x)
    {q: Polynomial (Polynomial ℂ)} (hq: Irreducible q)
    (hL15: Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0)
    {p: Polynomial (Polynomial ℂ)} (hp: Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0) :
    q ∣ p := by
  have hinj: Function.Injective (Polynomial.aeval (R := ℂ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  exact primitiveDividesOfCommonRoot (K := FractionRing (Polynomial ℂ))
    (Polynomial.aeval x).toRingHom hinj y hq hL15 hp
theorem w950261 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (Q: MvPolynomial (Fin 2) ℂ) :
    aeval ![x, y] Q = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    fin_cases i
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]
theorem w116078 {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L] [Algebra ℂ L] {x y: L}
    (hirr: Irreducible Φ) (hx: Transcendental ℂ x) (hΦ: aeval ![x, y] Φ = 0): w948463 Φ x y := by
  intro P hPz
  have hL173: Irreducible ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Φ) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm).mpr hirr
  rw [w950261] at hΦ hPz
  have h := map_dvd (Polynomial.Bivariate.equivMvPolynomial ℂ) (w484590 hx hL173 hΦ hPz)
  simpa using h
theorem w613962 {L: Type} [Field L] [Algebra ℂ L] (f: Polynomial ℤ) (x y: L) :
    aeval ![x, y] (DegreeBounds.up f ℂ) = Polynomial.aeval x f := by
  have := Polynomial.aeval_algHom_apply ((MvPolynomial.aeval ![x, y]).restrictScalars ℤ)
    (X 0: MvPolynomial (Fin 2) ℂ) f
  simpa [DegreeBounds.up] using this.symm
theorem w931663 {L: Type} [Field L] [Algebra ℂ L] (r: Polynomial ℂ) (x y: L) :
    aeval ![x, y] (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) r) = Polynomial.aeval x r := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (X 0: MvPolynomial (Fin 2) ℂ) r
  simpa using this.symm
theorem w436515 {L: Type} [Field L] [Algebra ℂ L] (c: Fin 4 → Fin 3 → ℤ) (x y: L)
    (i: Fin 4) :
    aeval ![x, y] (natDegreeNeEval c 1 (X 0: MvPolynomial (Fin 2) ℂ) (X 1) i) = natDegreeNeEval c 1 x y i := by
  simp [natDegreeNeEval]
theorem w354361 (r: Polynomial ℂ) :
    (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) r).totalDegree ≤ r.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
theorem w426768 {n: ℕ} {Φ: MvPolynomial (Fin 2) ℂ} (hirr: Irreducible Φ)
    (hd: Φ.totalDegree ≤ n): 1 ≤ n := by
  by_contra h0
  have hL39: Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp hL39] at hirr
  by_cases hq: Φ.coeff 0 = 0
  · rw [hq, C_0] at hirr
    exact hirr.ne_zero rfl
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)
theorem w519467 {n: ℕ} {Φ: MvPolynomial (Fin 2) ℂ} {f: Polynomial ℤ} {L: Type} [Field L]
    [Algebra ℂ L] {x y e: L} (hL4: w948463 Φ x y) (he: w026548 n f x y e) :
    ∃ P, w112121 n f Φ (fun _ => True) P ∧
      aeval ![x, y] P = Polynomial.aeval x f^(2*n^2)*e := by
  obtain ⟨⟨P, hL18, hP⟩, r, hrd, w795422⟩ := he
  refine ⟨P, ⟨⟨hL18, fun _ => trivial⟩, r,
    fun j => ⟨(w354361 _).trans (hrd j), fun _ => trivial⟩, hL4 _ ?_⟩, hP⟩
  simp only [map_add, map_sum, map_mul, map_pow, hP, w613962, w931663]
  generalize Polynomial.aeval x f^(2*n^2) = φ
  have key: ∀ j: Fin n, Polynomial.aeval x (r j)*(φ*e)^(j: ℕ)*φ^(n - j) =
      φ^n*(Polynomial.aeval x (r j)*e^(j: ℕ)) := by
    intro j
    rw [← pow_mul_pow_sub φ j.2.le]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, mul_pow, ← mul_add, w795422, mul_zero]
theorem w006472 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} (hP: v932501 n c f Φ L x y) :
    w948463 Φ x y ∧ (w882319 n c f x y → v692232 n c f Φ fun _ => True) := by
  have hL4: w948463 Φ x y := w116078 hP.w403806.1 hP.field.2.1 hP.field.2.2.2.1
  refine ⟨hL4, fun h => ?_⟩
  obtain ⟨ϖ, ε, hϖ, hε, ⟨γ, η, E, hγ, hη, hE, hL29, hsum, hrel⟩,
    ⟨A, U, r, E', hL168, hA, hU, hAN, hr, hrd, w767853, w198626⟩⟩ := h
  have hn := w426768 hP.w403806.1 hP.w403806.2
  obtain ⟨π, w335621, hπ⟩ := w519467 hL4 hϖ
  obtain ⟨g, w198414, hg⟩ := w519467 hL4 hγ
  obtain ⟨hh, w187950, w527667⟩ := w519467 hL4 hη
  choose w462545 w268735 w325738 using fun i a => w519467 hL4 (hε i a)
  choose w697783 w392276 w631487 using fun i a j => w519467 hL4 (hE i a j)
  choose w375998 w198192 hNB using fun i a j => w519467 hL4 (hL168 i a j)
  refine ⟨π, g, hh, A, U, r, fun i a => ![w462545 i a, w697783 i a 0, w697783 i a 1, w697783 i a 2, w697783 i a 3, w375998 i a 0,
    w375998 i a 1], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hA, fun _ => trivial⟩, ⟨hU, fun _ => trivial⟩, hAN, hr,
    ⟨(w354361 r).trans hrd, fun _ => trivial⟩, hL4 _ ?_, hL4 _ ?_, hL4 _ ?_,
    fun i a => ⟨fun ha => ⟨hL4 _ ?_, hL4 _ ?_⟩, hL4 _ ?_⟩⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  · intro i a j
    fin_cases j <;> simp [w268735, w392276, w198192]
  · simp only [map_sub, map_mul, w931663, w767853, sub_self]
  · simp only [map_sub, map_mul, map_pow, w613962, hπ, hg]
    generalize Polynomial.aeval x f^(2*n^2) = φ
    have hφ: φ^n = φ*φ^(n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    linear_combination φ^n*hL29+Polynomial.aeval x f*γ*hφ
  · simp only [map_sub, map_mul, map_pow, map_sum, w613962, w527667, Matrix.cons_val_zero, w325738]
    simp only [← Finset.mul_sum]
    generalize Polynomial.aeval x f^(2*n^2) = φ
    linear_combination φ*hsum
  · simp [w613962, w436515, hπ, w325738, w631487]
    generalize Polynomial.aeval x f^(2*n^2) = φ
    linear_combination φ^2*(hrel i a ha).1
  · simp [w613962, w436515, hπ, w325738, w631487]
    generalize Polynomial.aeval x f^(2*n^2) = φ
    linear_combination φ^((a: ℕ)+1)*(hrel i a ha).2
  · simp [w613962, hπ, w325738, hNB]
    generalize Polynomial.aeval x f^(2*n^2) = φ
    linear_combination φ^(v258725 n / v490912 a+1)*w198626 i a
def w998442 (Φ: MvPolynomial (Fin 2) ℂ): Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Φ
theorem w558363 {F: Type} [Field F] [Algebra ℂ F] (Φ: MvPolynomial (Fin 2) ℂ) (x y: F) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (w998442 Φ) =
      MvPolynomial.aeval ![x, y] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [w998442, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp_all [w998442]
  | mul_X p i hp =>
    simp only [w998442, map_mul] at hp ⊢
    rw [Polynomial.eval₂_mul, hp]
    fin_cases i <;> simp
theorem w735282 (Φ: MvPolynomial (Fin 2) ℂ) :
    w998442 (pderiv 1 Φ) = Polynomial.derivative (w998442 Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [w998442, Polynomial.algebraMap_apply]
  | add p q hp hq => simp_all [w998442]
  | mul_X p i hp =>
    simp only [w998442, map_mul, Derivation.leibniz, map_add, smul_eq_mul] at hp ⊢
    rw [Polynomial.derivative_mul, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring
theorem w616244 (Φ: MvPolynomial (Fin 2) ℂ) (j: ℕ) :
    (w998442 Φ).coeff j = ∑ m ∈ Φ.support,
      if m 1 = j then Polynomial.C (Φ.coeff m)*Polynomial.X^(m 0) else 0 := by
  conv_lhs => rw [w998442, MvPolynomial.as_sum Φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · simp [Polynomial.smul_eq_C_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp
theorem w128017 {Φ: MvPolynomial (Fin 2) ℂ} {m: Fin 2 →₀ ℕ} (hm: m ∈ Φ.support) :
    m 0+m 1 ≤ Φ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
theorem w288577 (Φ: MvPolynomial (Fin 2) ℂ) (j: ℕ) :
    ((w998442 Φ).coeff j).natDegree ≤ Φ.totalDegree - j := by
  rw [w616244]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with h
  · have := w128017 hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp
theorem w225724 (Φ: MvPolynomial (Fin 2) ℂ) (j: ℕ) (hj: Φ.totalDegree < j) :
    (w998442 Φ).coeff j = 0 := by
  rw [w616244]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := w128017 hm
  rw [ite_eq_right (by omega)]
theorem w976260 (Φ: MvPolynomial (Fin 2) ℂ) :
    (w998442 Φ).coeff Φ.totalDegree =
      Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [w616244]
  have key: ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := w128017 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  by_cases hs: Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm hL0
      rw [ite_eq_right fun h => hL0 (key m hm h)]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]; simp
    · intro m hm
      rw [ite_eq_right fun h => hs (key m hm h ▸ hm)]
theorem w637987 (Φ: MvPolynomial (Fin 2) ℂ) :
    (aeval ![(1: Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).coeff Φ.totalDegree =
      Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  have key: ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := w128017 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  have term: ∀ m: Fin 2 →₀ ℕ, (MvPolynomial.aeval ![(1: Polynomial ℂ), Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m))).coeff Φ.totalDegree =
      if m 1 = Φ.totalDegree then Φ.coeff m else 0 := by
    intro m
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [term]
  by_cases hs: Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm hL0
      rw [ite_eq_right fun h => hL0 (key m (Finset.mem_filter.mp hm).1 h)]
    · intro h; exfalso; apply h
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      simp [Finsupp.degree_single]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).1
      rw [ite_eq_right fun h => hs (key m hm' h ▸ hm')]
theorem w492763 {Φ: MvPolynomial (Fin 2) ℂ} (h: Irreducible Φ) :
    0 < Φ.totalDegree := by
  by_contra h0
  have hL39: Φ.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hL39
  rw [hL39] at h
  by_cases ha: Φ.coeff 0 = 0
  · rw [ha, map_zero] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)
theorem w285289 {Φ: MvPolynomial (Fin 2) ℂ}
    (hinf: (aeval ![(1: Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).natDegree = Φ.totalDegree)
    (hd: 0 < Φ.totalDegree): Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  have h0: aeval ![(1: Polynomial ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have := Polynomial.leadingCoeff_ne_zero.mpr h0
  rwa [Polynomial.leadingCoeff, hinf, w637987] at this
theorem w966931 {Φ: MvPolynomial (Fin 2) ℂ}
    (hc: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (w998442 Φ).natDegree = Φ.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact w225724 Φ j (by exact_mod_cast hj)
  · rw [w976260]; exact Polynomial.C_ne_zero.mpr hc
theorem w742821 {Φ: MvPolynomial (Fin 2) ℂ}
    (hc: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (w998442 Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [Polynomial.leadingCoeff, w966931 hc, w976260]
theorem w010206 {Φ: MvPolynomial (Fin 2) ℂ}
    (hc: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) *
      w998442 Φ).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [w742821 hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
theorem w929581 {k D: ℕ} (M: Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h: ∀ i j, (M i j).natDegree ≤ D): M.det.natDegree ≤ k*D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i: Fin k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = k*D := by simp
theorem w136138 (Φ: MvPolynomial (Fin 2) ℂ) :
    ((w998442 Φ).resultant (Polynomial.derivative (w998442 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1)).natDegree ≤ (Φ.totalDegree+(Φ.totalDegree - 1))*Φ.totalDegree := by
  refine w929581 _ fun i j => ?_
  have hG: ∀ m, ((w998442 Φ).coeff m).natDegree ≤ Φ.totalDegree :=
    fun m => (w288577 Φ m).trans (Nat.sub_le _ _)
  have hG' : ∀ m, ((Polynomial.derivative (w998442 Φ)).coeff m).natDegree ≤ Φ.totalDegree := by
    intro m
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have: ((m: Polynomial ℂ)+1).natDegree = 0 := by
      rw [show ((m: Polynomial ℂ)+1) = ((m+1: ℕ): Polynomial ℂ) by push_cast; ring]
      exact Polynomial.natDegree_natCast _
    rw [this, add_zero]; exact hG _
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG' _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · simp
theorem w752934 {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ}
    (hC: v665085 c f Φ) (hc: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (θ: ℂ)
    (h: Polynomial.aeval θ ((w998442 Φ).resultant (Polynomial.derivative (w998442 Φ))
      Φ.totalDegree (Φ.totalDegree - 1)) = 0): Polynomial.aeval θ f = 0 := by
  set ev: Polynomial ℂ →+* ℂ := (Polynomial.aeval θ).toRingHom with hL8
  set G := w998442 Φ with hG
  have hlc: ev G.leadingCoeff ≠ 0 := by
    rw [w742821 hc, hL8]
    simpa using hc
  have hL2: (G.map ev).natDegree = Φ.totalDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, w966931 hc]
  have h0: (G.map ev).resultant (Polynomial.derivative (G.map ev)) Φ.totalDegree
      (Φ.totalDegree - 1) = 0 := by
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]; exact h
  rw [← hL2, Polynomial.resultant_eq_prod_eval _ _ _ ?_ (IsAlgClosed.splits _)] at h0
  swap
  · exact (Polynomial.natDegree_derivative_le _).trans (by rw [hL2])
  have hL102: (G.map ev).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc]; exact hlc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.mp h1).1 hL102
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
  have hL0: G.map ev ≠ 0 := fun h => hL102 (by rw [h, Polynomial.leadingCoeff_zero])
  have hL140 := (Polynomial.mem_roots hL0).mp hr
  have e1: MvPolynomial.aeval ![θ, r] Φ = 0 := by
    have := w558363 Φ θ r
    rw [← Polynomial.eval_map] at this
    convert this.symm.trans hL140 using 2
  have e2: MvPolynomial.aeval ![θ, r] (pderiv 1 Φ) = 0 := by
    have := w558363 (pderiv 1 Φ) θ r
    rw [w735282, ← Polynomial.eval_map, ← Polynomial.derivative_map] at this
    convert this.symm.trans hr0 using 2
  have hL171: MvPolynomial.eval ![θ, r] Φ = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e1
  have hL134: MvPolynomial.eval ![θ, r] (pderiv 1 Φ) = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e2
  exact hC θ r hL171 (Or.inl hL134)
theorem w864782 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ}
    {Φ: MvPolynomial (Fin 2) ℂ} (hC: v665085 c f Φ) (hL5: f.map (Int.castRingHom ℂ) ≠ 0)
    (hc: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0)
    (hdn: (Φ.totalDegree+(Φ.totalDegree - 1))*Φ.totalDegree ≤ 2*n^2) :
    (w998442 Φ).resultant (Polynomial.derivative (w998442 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ≠ 0 ∧
    (w998442 Φ).resultant (Polynomial.derivative (w998442 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ∣ (f.map (Int.castRingHom ℂ))^(2*n^2) := by
  set R := (w998442 Φ).resultant (Polynomial.derivative (w998442 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) with hR
  set w249014 := f.map (Int.castRingHom ℂ) with hfc
  have hmem: ∀ θ: ℂ, R.IsRoot θ → θ ∈ w249014.roots := by
    intro θ h
    have h' : Polynomial.aeval θ R = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact h
    have := w752934 hC hc θ h'
    rw [Polynomial.mem_roots hL5, Polynomial.IsRoot, hfc, ← algebraMap_int_eq,
      Polynomial.eval_map_algebraMap]
    exact this
  have hL12: R ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset w249014.roots.toFinset
    exact hθ (Multiset.mem_toFinset.mpr (hmem θ (by rw [h0]; simp)))
  refine ⟨hL12, ?_⟩
  refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) hL12 ?_
  rw [Multiset.le_iff_count]
  intro θ
  by_cases hθ: θ ∈ R.roots
  · have h2 := Multiset.one_le_count_iff_mem.mpr (hmem θ ((Polynomial.mem_roots hL12).mp hθ))
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    calc Multiset.count θ R.roots ≤ Multiset.card R.roots := Multiset.count_le_card _ _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ 2*n^2 := (w136138 Φ).trans hdn
      _ ≤ 2*n^2*_ := Nat.le_mul_of_pos_right _ h2
  · rw [Multiset.count_eq_zero.mpr hθ]; exact Nat.zero_le _
theorem w982769 {L: Type} [Field L] [Algebra ℂ L] {x y: L} (hx: Transcendental ℂ x)
    (hgen: ℂ⟮x, y⟯ = ⊤) (hL9: Polynomial (Polynomial ℂ)) (hL61: hL9.Monic)
    (hL34: Polynomial.eval₂ (Polynomial.aeval x).toRingHom y hL9 = 0) (H: Polynomial (Polynomial ℂ))
    (hL145: Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H = 0) (e: L) (he: w098652 x e) :
    ∃ P: Polynomial (Polynomial ℂ), Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.derivative H)*e := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hL8: ∀ P: Polynomial (Polynomial ℂ),
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = Polynomial.aeval y P := fun P => rfl
  have: FaithfulSMul (Polynomial ℂ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hx)
  let _: Algebra (RatFunc ℂ) L := RatFunc.liftAlgebra ℂ L
  have: IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := RatFunc.isScalarTower_liftAlgebra ℂ L
  have hyA: IsIntegral (Polynomial ℂ) y := ⟨hL9, hL61, hL34⟩
  have hL77: IsIntegral (RatFunc ℂ) y := hyA.tower_top
  have hL97: ∀ p: Polynomial ℂ, Polynomial.aeval x p ∈ (RatFunc ℂ)⟮y⟯ := by
    intro p
    have: Polynomial.aeval x p =
        algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have htop: (RatFunc ℂ)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz: z ∈ ℂ⟮x, y⟯ := by rw [hgen]; trivial
    let E: IntermediateField ℂ L := ((RatFunc ℂ)⟮y⟯).toSubfield.toIntermediateField
      (fun q => by
        have h := hL97 (Polynomial.C q)
        rw [Polynomial.aeval_C] at h
        exact h)
    have hle: ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · change w ∈ (RatFunc ℂ)⟮y⟯
        have h := hL97 Polynomial.X
        rwa [Polynomial.aeval_X] at h
      · rw [Set.mem_singleton_iff] at hw; subst hw
        change w ∈ (RatFunc ℂ)⟮w⟯
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle hz
  have hadj: Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hL77.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have: FiniteDimensional (RatFunc ℂ) L := (PowerBasis.ofAdjoinEqTop hL77 hadj).finite
  have hL163 := traceForm_dualSubmodule_adjoin (Polynomial ℂ) (RatFunc ℂ) hadj hyA
  have hL75: e ∈ (Algebra.traceForm (RatFunc ℂ) L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Polynomial ℂ) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hw' : IsIntegral (Polynomial ℂ) w := adjoin_le_integralClosure hyA hw
    have hL178: IsIntegral (Polynomial ℂ) (e*w) := IsIntegral.mul he hw'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hL178)
  rw [hL163, Submodule.mem_smul_pointwise_iff_exists] at hL75
  obtain ⟨z, hz, w629826⟩ := hL75
  have hsep: (minpoly (RatFunc ℂ) y).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) y
  have hL0 := hsep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) y)
  have hL182 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) hyA
  rw [hL182, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at hL0 w629826
  have hz' : Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial ℂ) y))*e = z := by
    rw [← w629826, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL0, one_mul]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hyA (p := H) hL145
  have hL152 := minpoly.aeval (Polynomial ℂ) y
  have hL175: Polynomial.aeval y (Polynomial.derivative H)*e = Polynomial.aeval y h*z := by
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, hL152, zero_mul, add_zero, ← hz']
    ring
  have hmem: Polynomial.aeval y h*z ∈ Algebra.adjoin (Polynomial ℂ) {y} :=
    Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton _ _) hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, by rw [hL8, hL8]; exact hP.trans hL175.symm⟩
theorem w630536 (a: Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) a) = 0 := by
  refine Nat.le_zero.mp ?_
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (degreeOf_add_le _ _ _).trans (max_le hp hq)
  | monomial k r =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    rw [degreeOf_X]; simp
theorem w151776 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (Q: Polynomial (Polynomial ℂ))
    (d: ℕ) (hQ: Q.natDegree < d): ∃ P: MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < d) ∧
      aeval ![x, y] P = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Q := by
  refine ⟨∑ j ∈ Finset.range d,
    Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (Q.coeff j)*X 1^j, ?_, ?_⟩
  · intro m hm
    have h1: degreeOf 1 (∑ j ∈ Finset.range d,
        Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (Q.coeff j)*X 1^j) ≤ d - 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [w630536, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X, Finset.mem_range] at *
      simp only [↓reduceIte, mul_one]
      omega
    have := monomial_le_degreeOf 1 hm
    have hd: 0 < d := by omega
    omega
  · conv_rhs => rw [Polynomial.as_sum_range' Q d hQ]
    rw [Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp
theorem w984913 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} (hP: v932501 n c f Φ L x y): w763522 n Φ f x y := by
  intro e he
  obtain ⟨-, hx, hgen, hΦ, -⟩ := hP.field
  have hd := w492763 hP.w403806.1
  have hc := w285289 (hP.inf _ rfl).1 hd
  have hL153: Φ.totalDegree ≤ n := hP.w403806.2
  have hdn: (Φ.totalDegree+(Φ.totalDegree - 1))*Φ.totalDegree ≤ 2*n^2 := by
    have h1: Φ.totalDegree+(Φ.totalDegree - 1) ≤ 2*n := by omega
    calc (Φ.totalDegree+(Φ.totalDegree - 1))*Φ.totalDegree ≤ (2*n)*n :=
          Nat.mul_le_mul h1 hL153
      _ = 2*n^2 := by ring
  have hL5: f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hf: f = 0 := (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).mp h
    exact hP.cover.1.1.ne_zero (by rw [hf, Polynomial.map_zero])
  set φ: Polynomial ℂ →+* L := (Polynomial.aeval x).toRingHom with hφ
  set G := w998442 Φ with hG
  set hL9 := Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹)*G
    with hL61
  have hL71: hL9.Monic := w010206 hc
  have hL34: Polynomial.eval₂ φ y G = 0 := by
    rw [hφ, hG, w558363]; exact hΦ
  have hL42: Polynomial.eval₂ φ y hL9 = 0 := by rw [hL61, Polynomial.eval₂_mul, hL34, mul_zero]
  obtain ⟨colIdentityMemValuationSubring, hP1⟩ := w982769 hx hgen hL9 hL71 hL42 G hL34 e he
  obtain ⟨hL12, W, hW⟩ := w864782 (n := n) hP.cover.2 hL5 hc hdn
  have hL67: G.natDegree = Φ.totalDegree := w966931 hc
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (Polynomial.derivative G) (m := Φ.totalDegree) (n := Φ.totalDegree - 1) hL67.le
    ((Polynomial.natDegree_derivative_le G).trans (by rw [hL67])) (Or.inl (by omega))
  have hres := congrArg (Polynomial.eval₂ φ y) hpq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hL34, zero_mul, zero_add,
    Polynomial.eval₂_C] at hres
  have hfx: Polynomial.aeval x f^(2*n^2) =
      φ ((f.map (Int.castRingHom ℂ))^(2*n^2)) := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap]
  have key: Polynomial.aeval x f^(2*n^2)*e =
      Polynomial.eval₂ φ y (Polynomial.C W*q*colIdentityMemValuationSubring) := by
    rw [hfx, hW, map_mul, ← hres, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hP1]
    ring
  set BinaryPolynomialImpl := Polynomial.C W*q*colIdentityMemValuationSubring
  have hL107: hL9 ≠ 1 := by
    intro h1; rw [h1, Polynomial.eval₂_one] at hL42; exact one_ne_zero hL42
  have hlt: (Polynomial.modByMonic BinaryPolynomialImpl hL9).natDegree < Φ.totalDegree :=
    (Polynomial.natDegree_modByMonic_lt BinaryPolynomialImpl hL71 hL107).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans hL67.le)
  have hL124: Polynomial.eval₂ φ y (Polynomial.modByMonic BinaryPolynomialImpl hL9) = Polynomial.eval₂ φ y BinaryPolynomialImpl := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div BinaryPolynomialImpl hL9]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hL42, zero_mul, add_zero]
  obtain ⟨P, hPs, hPe⟩ := w151776 x y (Polynomial.modByMonic BinaryPolynomialImpl hL9) Φ.totalDegree hlt
  exact ⟨P, hPs, by rw [hPe, hL124, key]⟩
theorem w086156 (P: MvPolynomial (Fin 2) ℂ) (D: ℕ) (hL18: P.totalDegree ≤ D)
    (hc: P.coeff (Finsupp.single 1 D) ≠ 0): ∀ (k: ℕ) (m: Fin 2 →₀ ℕ) (a: ℂ) (B: ℕ), m 1 = k →
    m 0+m 1 ≤ B → ∃ H R: MvPolynomial (Fin 2) ℂ, monomial m a = P*H+R ∧
      R.totalDegree ≤ B ∧ ∀ m' ∈ R.support, m' 1 < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m a B hk hB
  by_cases hlt: m 1 < D
  · refine ⟨0, monomial m a, by ring, ?_, ?_⟩
    · exact (totalDegree_monomial_le m a).trans ((w969858 m).le.trans hB)
    · intro m' hm'
      have := support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlt
  · rw [not_lt] at hlt
    set c0 := P.coeff (Finsupp.single 1 D) with hc0
    set m' := m - Finsupp.single 1 D with hm'
    have hm: m = m' + Finsupp.single 1 D :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hlt)).symm
    have hL196: m' 0 = m 0 := by simp [hm']
    have hL201: m' 1 = m 1 - D := by simp [hm']
    set hL10 := P - monomial (Finsupp.single 1 D) c0 with w895930
    have hL105: P = monomial (Finsupp.single 1 D) c0+hL10 := by rw [w895930]; ring
    have hL106: monomial m a = P*monomial m' (a / c0) -
        ∑ b ∈ hL10.support, monomial (m' + b) (a / c0*hL10.coeff b) := by
      have h1: hL10*monomial m' (a / c0) =
          ∑ b ∈ hL10.support, monomial (m' + b) (a / c0*hL10.coeff b) := by
        conv_lhs => rw [hL10.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [monomial_mul_monomial, add_comm b m', mul_comm (hL10.coeff b)]
      rw [← h1, hL105, add_mul, add_sub_cancel_right, monomial_mul_monomial, add_comm (Finsupp.single 1 D) m', ← hm, mul_div_cancel₀ a hc]
    have hL24: ∀ b ∈ hL10.support, ∃ H R: MvPolynomial (Fin 2) ℂ,
        monomial (m' + b) (a / c0*hL10.coeff b) = P*H+R ∧ R.totalDegree ≤ B ∧
          ∀ m'' ∈ R.support, m'' 1 < D := by
      intro b hb
      have hL85: b ≠ Finsupp.single 1 D := by
        intro h
        rw [MvPolynomial.mem_support_iff, w895930, coeff_sub, coeff_monomial, if_pos h.symm, h, hc0,
          sub_self] at hb
        exact hb rfl
      have hbs: b ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hb ⊢
        rwa [w895930, coeff_sub, coeff_monomial, if_neg (Ne.symm hL85), sub_zero] at hb
      have hL215: b 0+b 1 ≤ D := by
        have := le_totalDegree hbs
        rw [w969858] at this
        omega
      have hb1: b 1 < D := by
        by_contra hcon
        apply hL85
        ext i
        fin_cases i
        · simp; omega
        · simp; omega
      refine ih ((m' + b) 1) ?_ _ _ B rfl ?_
      · simp only [Finsupp.add_apply]; omega
      · simp only [Finsupp.add_apply]; omega
    choose! w810378 w358701 w921091 w528665 hRs using hL24
    refine ⟨monomial m' (a / c0) - ∑ b ∈ hL10.support, w810378 b, -∑ b ∈ hL10.support, w358701 b, ?_, ?_, ?_⟩
    · rw [hL106, Finset.sum_congr rfl w921091, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [totalDegree_neg]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => w528665 b hb)
    · intro m'' w272399
      rw [support_neg] at w272399
      obtain ⟨b, hb, w367314⟩ := Finset.mem_biUnion.1 (support_sum w272399)
      exact hRs b hb m'' w367314
theorem w171063 (P: MvPolynomial (Fin 2) ℂ) (D: ℕ) (hL18: P.totalDegree ≤ D)
    (hc: P.coeff (Finsupp.single 1 D) ≠ 0) (Q: MvPolynomial (Fin 2) ℂ) :
    ∃ H R: MvPolynomial (Fin 2) ℂ, Q = P*H+R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ m ∈ R.support, m 1 < D := by
  have hL24: ∀ b ∈ Q.support, ∃ H R: MvPolynomial (Fin 2) ℂ,
      monomial b (Q.coeff b) = P*H+R ∧ R.totalDegree ≤ Q.totalDegree ∧
        ∀ m ∈ R.support, m 1 < D := by
    intro b hb
    have := le_totalDegree hb
    rw [w969858] at this
    exact w086156 P D hL18 hc (b 1) b _ _ rfl this
  choose! w810378 w358701 w921091 w528665 hRs using hL24
  refine ⟨∑ b ∈ Q.support, w810378 b, ∑ b ∈ Q.support, w358701 b, ?_, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_congr rfl w921091, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => w528665 b hb)
  · intro m hm
    obtain ⟨b, hb, w367314⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact hRs b hb m w367314
theorem w720383 (p: Polynomial ℂ) :
    (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]; omega
theorem w342935 (p: Polynomial ℂ) (m: Fin 2 →₀ ℕ)
    (hm: m ∈ (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) p).support): m 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial] at hi
  have := support_monomial_subset hi
  rw [Finset.mem_singleton] at this
  rw [this]; simp
theorem w866123 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (p: Polynomial ℂ) :
    aeval ![x, y] (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]; simp
theorem w828080 (P K: MvPolynomial (Fin 2) ℂ) (D: ℕ)
    (hc: P.coeff (Finsupp.single 1 D) ≠ 0) (hdvd: P ∣ K) (hK: ∀ m ∈ K.support, m 1 < D) :
    K = 0 := by
  by_contra hK0
  obtain ⟨H, rfl⟩ := hdvd
  have hP0: P ≠ 0 := fun h => hc (by simp [h])
  have hL113: H ≠ 0 := fun h => hK0 (by rw [h, mul_zero])
  have hL40: D ≤ degreeOf 1 (P*H) := by
    rw [degreeOf_mul_eq hP0 hL113]
    have := monomial_le_degreeOf 1 ((MvPolynomial.mem_support_iff).2 hc)
    simp at this
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hK0 (support_eq_empty.1 h))
  have hL78: 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hK m hm)
  have := (degreeOf_lt_iff hL78).2 hK
  omega
theorem w522371 {L: Type} [Field L] [Algebra ℂ L] {x y: L} (hy: w098652 x y)
    (Q: MvPolynomial (Fin 2) ℂ): w098652 x (aeval ![x, y] Q) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y at hy
  change IsIntegral (Polynomial ℂ) (aeval ![x, y] Q)
  have hx: IsIntegral (Polynomial ℂ) x := by
    have := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := Polynomial.X)
    rwa [show algebraMap (Polynomial ℂ) L Polynomial.X = x from Polynomial.aeval_X x] at this
  have w573381: ∀ i, IsIntegral (Polynomial ℂ) (![x, y] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  induction Q using MvPolynomial.induction_on with
  | C q =>
    have: aeval ![x, y] (C q) = algebraMap (Polynomial ℂ) L (Polynomial.C q) := by
      rw [aeval_C]; exact (Polynomial.aeval_C x q).symm
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (w573381 i)
theorem w451424 {L: Type} [Field L] [Algebra ℂ L] {x y: L} (P: MvPolynomial (Fin 2) ℂ)
    (D: ℕ) (hL18: P.totalDegree ≤ D) (hc: P.coeff (Finsupp.single 1 D) ≠ 0)
    (hP: aeval ![x, y] P = 0): w098652 x y := by
  obtain ⟨H, R, hQ, -, hR⟩ := w171063 P D hL18 hc (X 1^D)
  have hL149: y^D = aeval ![x, y] R := by
    have := congrArg (aeval ![x, y]) hQ
    simpa [hP] using this
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y
  refine ⟨Polynomial.X^D - ∑ b ∈ R.support,
    Polynomial.C (Polynomial.C (R.coeff b)*Polynomial.X^(b 0))*Polynomial.X^(b 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b hb
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (hR b hb))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hL149, Polynomial.eval₂_finsetSum, sub_eq_zero]
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change _ = Polynomial.aeval x (Polynomial.C (R.coeff b)*Polynomial.X^(b 0))*y^(b 1)
    simp [mul_assoc]
theorem w023266 {L: Type} [Field L] [Algebra ℂ L] {x u v w: L} (hu: w098652 x u)
    (w573381: w098652 x v) (hw: w098652 x w): w098652 x (u - v*w) := by
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hu' : IsIntegral (Polynomial ℂ) u := hu
  have hv' : IsIntegral (Polynomial ℂ) v := w573381
  have hw' : IsIntegral (Polynomial ℂ) w := hw
  exact hu'.sub (hv'.mul hw')
theorem w309723 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ}
    {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L] [Algebra ℂ L] {x y: L} (hP: v932501 n c f Φ L x y) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  set t: Polynomial ℂ := aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) with ht
  obtain ⟨hL2, hsep, -⟩ := hP.inf t ht
  have hL0: t ≠ 0 := hsep.ne_zero
  have hlt: t.degree < Φ.totalDegree := by
    rw [ht, homogeneousComponent_apply, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hms, hL80⟩ := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hL80
    have hm1: m 1 < Φ.totalDegree := by
      by_contra hcon
      have: m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.mem_support_iff, this] at hms
      exact hms h0
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 hm1)
  rw [Polynomial.degree_eq_natDegree hL0, hL2] at hlt
  exact lt_irrefl _ hlt
theorem w819336 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ} {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L]
    [Algebra ℂ L] {x y: L} (hP: v932501 n c f Φ L x y) (hL4: w948463 Φ x y) (hD: w763522 n Φ f x y) :
    v900284 n f x y ∧ w865072 n f x y := by
  have hc0: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := w309723 hP
  have hL18: Φ.totalDegree ≤ Φ.totalDegree := le_rfl
  have hL92: aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  have hL88: Φ.totalDegree ≤ n := hP.w403806.2
  have hy: w098652 x y := w451424 Φ _ hL18 hc0 hL92
  have hL5: f ≠ 0 := by
    intro h; apply hP.cover.1.1.ne_zero; rw [h, Polynomial.map_zero]
  refine ⟨?_, ?_⟩
  · intro e he m
    obtain ⟨P0, w991843, hP0⟩ := hD e he
    set hL44 := f.map (Int.castRingHom ℂ) with hfq
    have hfx: Polynomial.aeval x hL44 = Polynomial.aeval x f := by
      rw [hfq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    have hL164: hL44 ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hL5
    set g := hL44^(m+2*n^2) with hg
    have hg0: g ≠ 0 := pow_ne_zero _ hL164
    have hgd: g.natDegree = (m+2*n^2)*f.natDegree := by
      rw [hg, Polynomial.natDegree_pow, hfq,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
    set W: MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (Polynomial.X^(b 0) / g)*X 1^(b 1)
      with hW
    set P' : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (Polynomial.X^(b 0) % g)*X 1^(b 1)
      with hP'
    have hsplit: P0 = Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) g*W+P' := by
      conv_lhs => rw [P0.as_sum]
      rw [hW, hP', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hL114: (Polynomial.X^(b 0): Polynomial ℂ) =
          g*(Polynomial.X^(b 0) / g)+Polynomial.X^(b 0) % g :=
        (EuclideanDomain.div_add_mod _ _).symm
      have hX: (X 0: MvPolynomial (Fin 2) ℂ)^(b 0) =
          Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) g *
            Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (Polynomial.X^(b 0) / g) +
          Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (Polynomial.X^(b 0) % g) := by
        rw [← map_mul, ← map_add, ← hL114, map_pow, Polynomial.aeval_X]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hX]
      ring
    have hL90: w098652 x (aeval ![x, y] W) := w522371 hy W
    have hgx: aeval ![x, y] (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) g) =
        Polynomial.aeval x f^m*Polynomial.aeval x f^(2*n^2) := by
      rw [w866123, hg, map_pow, hfx, ← pow_add]
    have hfm: w098652 x (Polynomial.aeval x f^m) := by
      have := w522371 hy (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) (hL44^m))
      rwa [w866123, map_pow, hfx] at this
    refine ⟨e - Polynomial.aeval x f^m*aeval ![x, y] W, aeval ![x, y] W,
      w023266 he hfm hL90, hL90, by ring, P', ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
      refine (totalDegree_mul _ _).trans ?_
      refine (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (w720383 _))) (totalDegree_X_pow _ _).le).trans ?_
      have h1: (Polynomial.X^(b 0) % g).natDegree ≤ g.natDegree := by
        by_cases hr: Polynomial.X^(b 0) % g = 0
        · rw [hr, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ hg0).le
      have h2 := w991843 b hb
      rw [hgd] at h1
      generalize (m+2*n^2)*f.natDegree = K at h1 ⊢
      omega
    · have := congrArg (aeval ![x, y]) hsplit
      rw [hP0, map_add, map_mul, hgx] at this
      linear_combination -this
  · intro e he G Q B hG hQ hQe
    obtain ⟨P0, w991843, hP0⟩ := hD e he
    obtain ⟨H, R, hQR, w528665, hRs⟩ := w171063 Φ _ hL18 hc0 Q
    have hL73 := w866123 x y G
    have hK: R - Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) G*P0 = 0 := by
      apply w828080 Φ _ Φ.totalDegree hc0
      · apply hL4
        have := congrArg (aeval ![x, y]) hQR
        rw [map_add, map_mul, hL92, zero_mul, zero_add, hQe] at this
        rw [map_sub, map_mul, hL73, hP0, ← this, sub_self]
      · intro m hm
        rcases Finset.mem_union.1 (support_sub (Fin 2) _ _ hm) with h | h
        · exact hRs m h
        · obtain ⟨u, hu, v, w573381, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
          rw [Finsupp.add_apply, w342935 G u hu, zero_add]
          exact w991843 v w573381
    have hL181 := sub_eq_zero.1 hK
    have hL132: Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) G ≠ 0 := by
      intro h0
      apply hG
      have: Polynomial.aeval x G = 0 := by rw [← hL73, h0, map_zero]
      exact (transcendental_iff_injective.1 hP.field.2.1) (this.trans (map_zero _).symm)
    refine ⟨P0, ?_, hP0⟩
    by_cases hL79: P0 = 0
    · rw [hL79, totalDegree_zero]; exact Nat.zero_le _
    · have := totalDegree_mul_of_isDomain hL132 hL79
      rw [← hL181] at this
      omega
def w993501 (t: ℕ): Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.C Polynomial.X*Polynomial.X^t)
theorem w226786 (t: ℕ) (g: Polynomial (Polynomial ℂ)) (N j: ℕ) :
    ((w993501 t g).coeff N).coeff j =
      if j*t ≤ N then (g.coeff j).coeff (N - j*t) else 0 := by
  have h2: w993501 t g = ∑ k ∈ g.support, Polynomial.C (Polynomial.X^k) *
      (Polynomial.X^(k*t)*(g.coeff k).map Polynomial.C) := by
    rw [w993501, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, Polynomial.coe_mapRingHom]
    ring
  have h3: ∀ k, ((Polynomial.C (Polynomial.X^k)*(Polynomial.X^(k*t) *
      (g.coeff k).map Polynomial.C): Polynomial (Polynomial ℂ)).coeff N).coeff j =
      if k = j ∧ k*t ≤ N then (g.coeff k).coeff (N - k*t) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases h5: k = j
    · subst h5
      by_cases h4: k*t ≤ N
      · simp [h4, Polynomial.coeff_map]
      · simp [h4]
    · rw [if_neg (fun h: k = j ∧ k*t ≤ N => h5 h.1)]
      split_ifs with w911673 h7
      · rw [Polynomial.coeff_map, Polynomial.coeff_C, if_neg (by omega)]
      · simp
      · rfl
  rw [h2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ => h3 k]
  by_cases hj: j ∈ g.support
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk h.1) (fun h => absurd hj h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun h: k = j ∧ k*t ≤ N => hj (h.1 ▸ hk)]
    rw [Polynomial.notMem_support_iff.mp hj]; simp
theorem w303308 (t W: ℕ) (g: Polynomial (Polynomial ℂ))
    (h: ∀ j, (g.coeff j).natDegree+j*t ≤ W ∨ g.coeff j = 0) :
    (w993501 t g).natDegree ≤ W := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext j
  rw [w226786, Polynomial.coeff_zero]
  split_ifs with w268762
  · rcases h j with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, Polynomial.coeff_zero]
  · rfl
theorem w315362 (t: ℕ) (g: Polynomial (Polynomial ℂ)) (j: ℕ) (hj: g.coeff j ≠ 0) :
    (g.coeff j).natDegree+j*t ≤ (w993501 t g).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h0
  have := w226786 t g ((g.coeff j).natDegree+j*t) j
  rw [h0, Polynomial.coeff_zero, if_pos (by omega), Nat.add_sub_cancel] at this
  exact hj (Polynomial.leadingCoeff_eq_zero.mp this.symm)
theorem w532628 (t: ℕ) (g: Polynomial (Polynomial ℂ)) (hg: g ≠ 0) :
    w993501 t g ≠ 0 := by
  intro h0
  apply hg
  ext j k
  have := w226786 t g (k+j*t) j
  rw [h0, if_pos (by omega), Nat.add_sub_cancel] at this
  simpa using this.symm
theorem w764234 {m: ℕ} (N: Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℂ)))
    (W: ℕ) (h: ∀ i j, (N i j).natDegree ≤ W): N.det.natDegree ≤ m*W := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i: Fin m, W := Finset.sum_le_sum fun i _ => h _ _
    _ = m*W := by simp
theorem w809929 {L: Type} [Field L] [Algebra ℂ L] (x y z: L) {m: ℕ} (hm: 0 < m)
    (M: Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hM: ∀ j: Fin m, z*y^(j: ℕ) = ∑ i, Polynomial.aeval x (M j i)*y^(i: ℕ)) :
    M.charpoly.eval₂ (Polynomial.aeval x).toRingHom z = 0 := by
  set M' := M.map (Polynomial.aeval x).toRingHom with hM'
  set v: Fin m → L := fun i => y^(i: ℕ) with hv'
  have w573381: M'.mulVec v = z • v := by
    ext j
    show ∑ i, (Polynomial.aeval x) (M j i)*y^(i: ℕ) = z*y^(j: ℕ)
    exact (hM j).symm
  have hL29: ∀ k: ℕ, (M' ^ k).mulVec v = z^k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, w573381, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have key: ∀ p: Polynomial L,
      (Polynomial.aeval M' p).mulVec v = (Polynomial.aeval z p) • v := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, hL29, smul_smul, smul_eq_mul]
  have h0 := key M'.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 ⟨0, hm⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h1
  rw [hM', Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  simpa using h1.symm
def w869968 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (m N: ℕ) (z: L): Prop :=
  ∃ g: Fin m → Polynomial ℂ, (∀ i, (g i).natDegree ≤ N) ∧
    z = ∑ i, Polynomial.aeval x (g i)*y^(i: ℕ)
theorem w825912 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (m N: ℕ) :
    w869968 x y m N 0 :=
  ⟨0, fun i => by simp, by simp⟩
theorem w981737 {L: Type} [Field L] [Algebra ℂ L] {x y: L} {m N: ℕ} {z w: L}
    (hz: w869968 x y m N z) (hw: w869968 x y m N w) :
    w869968 x y m N (z+w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨g', hg', rfl⟩ := hw
  refine ⟨g+g', fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (hg i) (hg' i)), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]
theorem w999200 {L: Type} [Field L] [Algebra ℂ L] {x y: L} {m N: ℕ} {z: L} (q: ℂ)
    (hz: w869968 x y m N z): w869968 x y m N (algebraMap ℂ L q*z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨fun i => Polynomial.C q*g i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hg i), ?_⟩
  simp [Finset.mul_sum, mul_assoc]
theorem w472514 {L: Type} [Field L] [Algebra ℂ L] {x y: L} {m N: ℕ} {ι: Type}
    (s: Finset ι) (F: ι → L) (h: ∀ i ∈ s, w869968 x y m N (F i)) :
    w869968 x y m N (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => w981737) (w825912 x y m N) h
theorem w611445 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (m: ℕ)
    (S: Finset (Fin 2 →₀ ℕ)) (cf: (Fin 2 →₀ ℕ) → ℂ) (hS: ∀ s ∈ S, s 0+s 1 ≤ m ∧ s 1 < m)
    (hy: y^m = ∑ s ∈ S, algebraMap ℂ L (cf s)*(x^(s 0)*y^(s 1))) :
    ∀ b a N, a+b ≤ N → w869968 x y m N (x^a*y^b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a N hab
  by_cases hb: b < m
  · refine ⟨fun i => if (i: ℕ) = b then Polynomial.X^a else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [Polynomial.natDegree_X_pow]; omega
      · simp
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro i _ hi
        dsimp only
        rw [if_neg (fun h => hi (Fin.ext h))]
        simp
      · simp
  · replace hb: m ≤ b := Nat.le_of_not_lt hb
    have: x^a*y^b =
        ∑ s ∈ S, algebraMap ℂ L (cf s)*(x^(a+s 0)*y^(b - m+s 1)) := by
      have hb' : y^b = y^(b - m)*y^m := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [hb', hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_add, pow_add]
      ring
    rw [this]
    refine w472514 _ _ fun s hs => w999200 _ (ih _ ?_ _ _ ?_)
    · have := (hS s hs).2
      omega
    · have := (hS s hs).1
      omega
theorem w654235 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (m: ℕ)
    (S: Finset (Fin 2 →₀ ℕ)) (cf: (Fin 2 →₀ ℕ) → ℂ) (hS: ∀ s ∈ S, s 0+s 1 ≤ m ∧ s 1 < m)
    (hy: y^m = ∑ s ∈ S, algebraMap ℂ L (cf s)*(x^(s 0)*y^(s 1)))
    (Q: MvPolynomial (Fin 2) ℂ) (N: ℕ) (hQ: Q.totalDegree ≤ N) :
    w869968 x y m N (aeval ![x, y] Q) := by
  rw [w684711]
  exact w472514 _ _ fun s hs => w999200 _
    (w611445 x y m S cf hS hy _ _ _ ((w079414 Q s hs).trans hQ))
theorem w839048 (Φ: MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ): Polynomial ℂ).coeff
      Φ.totalDegree = Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  set e := Φ.totalDegree
  set H := homogeneousComponent e Φ
  have hL24: ∀ s ∈ H.support, (Polynomial.C (H.coeff s) *
      (Polynomial.X^(s 1): Polynomial ℂ)).coeff e =
      if s = Finsupp.single 1 e then Φ.coeff (Finsupp.single 1 e) else 0 := by
    intro s hs
    have hL2: s 0+s 1 = e := by
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      · exact absurd rfl h1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3: s = Finsupp.single 1 e
    · subst h3
      rw [if_pos rfl, if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      simp
    · rw [if_neg h3, if_neg]
      · simp
      · intro h4
        apply h3
        ext i
        fin_cases i <;> simp <;> omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have hL187: ∀ s ∈ H.support, ((algebraMap ℂ (Polynomial ℂ)) (H.coeff s) *
      ∏ i, (![1, Polynomial.X]: Fin 2 → Polynomial ℂ) i^s i).coeff e =
      (Polynomial.C (H.coeff s)*(Polynomial.X^(s 1): Polynomial ℂ)).coeff e := by
    intro s _
    congr 1
    simp [Fin.prod_univ_two]
  rw [Finset.sum_congr rfl hL187, Finset.sum_congr rfl hL24, Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · have: H.coeff (Finsupp.single 1 e) = 0 := MvPolynomial.notMem_support_iff.mp h5
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at this
    simp [this]
theorem w649439 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ}
    {Φ: MvPolynomial (Fin 2) ℂ} {L: Type} [Field L] [Algebra ℂ L] {x y: L}
    (hP: v932501 n c f Φ L x y) :
    0 < Φ.totalDegree ∧ Φ.totalDegree ≤ n ∧
      ∃ (S: Finset (Fin 2 →₀ ℕ)) (cf: (Fin 2 →₀ ℕ) → ℂ),
        (∀ t ∈ S, t 0+t 1 ≤ Φ.totalDegree ∧ t 1 < Φ.totalDegree) ∧
        y^Φ.totalDegree = ∑ t ∈ S, algebraMap ℂ L (cf t)*(x^(t 0)*y^(t 1)) := by
  have hde: 0 < Φ.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 := hP.w403806.1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0] at h1
    by_cases hc: Φ.coeff 0 = 0
    · rw [hc, MvPolynomial.C_0] at h1
      exact not_irreducible_zero h1
    · exact h1.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  refine ⟨hde, hP.w403806.2, ?_⟩
  have hL91: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    rw [← w839048]
    intro h0
    have h1 := (hP.inf _ rfl).1
    have h2: (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
        Polynomial ℂ) ≠ 0 := by
      intro h3
      rw [h3, Polynomial.natDegree_zero] at h1
      omega
    apply h2
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h1]
    exact h0
  set e := Φ.totalDegree with he
  set t0: Fin 2 →₀ ℕ := Finsupp.single 1 e with hL7
  have hmem: t0 ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hL91
  have hrel := hP.field.2.2.2.1
  rw [w684711, ← Finset.add_sum_erase _ _ hmem] at hrel
  have hL65: t0 0 = 0 := by simp [t0]
  have hL126: t0 1 = e := by simp [t0]
  rw [hL65, hL126, pow_zero, one_mul] at hrel
  have hl: algebraMap ℂ L (Φ.coeff t0) ≠ 0 := (map_ne_zero _).mpr hL91
  refine ⟨Φ.support.erase t0, fun u => -(Φ.coeff u) / Φ.coeff t0, ?_, ?_⟩
  · intro u hu
    have h1 := w079414 Φ u (Finset.mem_of_mem_erase hu)
    refine ⟨h1, lt_of_le_of_ne (by omega) fun h2 => Finset.ne_of_mem_erase hu ?_⟩
    ext i
    fin_cases i
    · simp [t0]
      omega
    · simp [t0, h2]
  · have h3 := eq_neg_of_add_eq_zero_left hrel
    have key: y^e = -(algebraMap ℂ L (Φ.coeff t0))⁻¹ * ∑ u ∈ Φ.support.erase t0,
        algebraMap ℂ L (Φ.coeff u)*(x^(u 0)*y^(u 1)) := by
      rw [neg_mul, ← mul_neg, ← h3, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_div₀, map_neg]
    ring
theorem w134196 {L: Type} [Field L] [Algebra ℂ L] (x y: L) (m: ℕ)
    (S: Finset (Fin 2 →₀ ℕ)) (cf: (Fin 2 →₀ ℕ) → ℂ) (hS: ∀ s ∈ S, s 0+s 1 ≤ m ∧ s 1 < m)
    (hy: y^m = ∑ s ∈ S, algebraMap ℂ L (cf s)*(x^(s 0)*y^(s 1)))
    (P: MvPolynomial (Fin 2) ℂ) :
    ∃ M: Matrix (Fin m) (Fin m) (Polynomial ℂ), (∀ i j, (M i j).natDegree ≤ P.totalDegree+m) ∧
      ∀ j: Fin m, aeval ![x, y] P*y^(j: ℕ) =
        ∑ i, Polynomial.aeval x (M j i)*y^(i: ℕ) := by
  have h: ∀ j: Fin m,
      w869968 x y m (P.totalDegree+m) (aeval ![x, y] P*y^(j: ℕ)) := by
    intro j
    have h1: aeval ![x, y] P*y^(j: ℕ) = aeval ![x, y] (P*MvPolynomial.X 1^(j: ℕ)) := by
      simp
    rw [h1]
    refine w654235 x y m S cf hS hy _ _ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add le_rfl ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    rw [MvPolynomial.totalDegree_X, mul_one]
    exact j.2.le
  choose g hg1 hg2 using h
  exact ⟨g, fun j i => hg1 j i, hg2⟩
theorem w527025 {m: ℕ} (M: Matrix (Fin m) (Fin m) (Polynomial ℂ)) (t: ℕ)
    (hM: ∀ i j, (M i j).natDegree ≤ t) (φ: Polynomial ℂ) :
    (w993501 t (M.charpoly.comp (Polynomial.C φ*Polynomial.X))).natDegree ≤
      m*(φ.natDegree+t) := by
  set ψ: Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C φ*Polynomial.X) with hψ
  have h1: w993501 t (M.charpoly.comp (Polynomial.C φ*Polynomial.X)) =
      ((w993501 t).comp ψ) M.charmatrix.det := rfl
  rw [h1, RingHom.map_det]
  apply w764234
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub]
  have hX: ((w993501 t).comp ψ Polynomial.X).natDegree ≤ φ.natDegree+t := by
    simp only [RingHom.comp_apply, ψ, w993501, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add Polynomial.natDegree_map_le (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hC: ((w993501 t).comp ψ (Polynomial.C (M i j))).natDegree ≤ φ.natDegree+t := by
    simp only [RingHom.comp_apply, ψ, w993501, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans ((hM i j).trans (Nat.le_add_left _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hC)
  by_cases hij: i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact hX
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
theorem w708120 (g: Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X 0: MvPolynomial (Fin 2) ℂ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
theorem w014680 {n: ℕ} {L: Type} [Field L] [Algebra ℂ L] (x y: L) (m: ℕ) (hm: 0 < m)
    (hmn: m ≤ n) (S: Finset (Fin 2 →₀ ℕ)) (cf: (Fin 2 →₀ ℕ) → ℂ)
    (hS: ∀ s ∈ S, s 0+s 1 ≤ m ∧ s 1 < m)
    (hy: y^m = ∑ s ∈ S, algebraMap ℂ L (cf s)*(x^(s 0)*y^(s 1))): w360380 n x y := by
  intro A hA
  obtain ⟨M, hM1, hM2⟩ := w134196 x y m S cf hS hy A
  set t := A.totalDegree+m with ht
  set w245618 := aeval ![x, y] A with w748681
  have hχ := w809929 x y w245618 hm M hM2
  have hL33: M.charpoly.Monic := Matrix.charpoly_monic M
  have hL2: M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hwt := w527025 M t hM1 1
  rw [Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.natDegree_one, zero_add] at hwt
  have hL14: ∀ k, (M.charpoly.coeff k).natDegree ≤ m*t := by
    intro k
    by_cases hk: M.charpoly.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := w315362 t M.charpoly k hk
      omega
  set j := M.charpoly.natTrailingDegree with hj
  have hj0: M.charpoly.coeff j ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hL33.ne_zero
  obtain ⟨h, hh⟩ : Polynomial.X^j ∣ M.charpoly := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hch: ∀ k, h.coeff k = M.charpoly.coeff (k+j) := by
    intro k
    rw [hh, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have hL8: Polynomial.eval₂ (Polynomial.aeval x).toRingHom w245618 h = 0 := by
    rw [hh, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hA)
  rw [← Polynomial.X_mul_divX_add h, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at hL8
  set h0 := h.coeff 0 with hL6
  have hL143: h0 ≠ 0 := by rw [hL6, hch, zero_add]; exact hj0
  have hlc: h0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hL143
  set ι: Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.aeval (MvPolynomial.X 0: MvPolynomial (Fin 2) ℂ)).toRingHom with hι
  have hcomp: (aeval ![x, y]: MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom.comp ι =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ι]
    · simp [ι]
  refine ⟨MvPolynomial.C (-h0.leadingCoeff⁻¹)*(h.divX).eval₂ ι A,
    Polynomial.C h0.leadingCoeff⁻¹*h0, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  · have h1: aeval ![x, y] ((h.divX).eval₂ ι A) =
        Polynomial.eval₂ (Polynomial.aeval x).toRingHom w245618 h.divX := by
      have := Polynomial.hom_eval₂ h.divX ι
        (aeval ![x, y]: MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom A
      rw [hcomp] at this
      exact this
    rw [map_mul, h1, MvPolynomial.aeval_C, map_mul, Polynomial.aeval_C]
    have h2: Polynomial.eval₂ (Polynomial.aeval x).toRingHom w245618 h.divX*w245618 =
        -Polynomial.aeval x h0 := by
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left hL8
    rw [mul_assoc, h2]
    simp only [map_neg, map_inv₀]
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi1: (h.divX).coeff i = M.charpoly.coeff (i+1+j) := by
      rw [Polynomial.coeff_divX, hch]
    have hL198: i+1+j ≤ m := by
      rw [← hL2]
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hi1]
      exact Polynomial.mem_support_iff.mp hi
    have hL219: (ι ((h.divX).coeff i)).totalDegree ≤ m*t :=
      (w708120 _).trans (hi1 ▸ hL14 _)
    have hL210: (A^i).totalDegree ≤ m*t := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    have hL199: m*t ≤ n*(A.totalDegree+n) := Nat.mul_le_mul hmn (by omega)
    nlinarith
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h3: h0.natDegree ≤ m*t := by
      rw [hL6, hch, zero_add]
      exact hL14 j
    exact h3.trans (Nat.mul_le_mul hmn (by omega))
theorem w820156 {n: ℕ} {f: Polynomial ℤ} {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (m: ℕ) (hm: 0 < m) (hmn: m ≤ n) (hx: Transcendental ℂ x)
    (hf: f.map (Int.castRingHom ℂ) ≠ 0) (S: Finset (Fin 2 →₀ ℕ)) (cf: (Fin 2 →₀ ℕ) → ℂ)
    (hS: ∀ s ∈ S, s 0+s 1 ≤ m ∧ s 1 < m)
    (hy: y^m = ∑ s ∈ S, algebraMap ℂ L (cf s)*(x^(s 0)*y^(s 1))) :
    w835462 n f x y := by
  intro e D he hN hD
  obtain ⟨P, hP1, hP2⟩ := hN
  have hn: 1 ≤ n := by omega
  have hL88: D ≤ w354734 n := le_trans (by nlinarith) hD
  refine ⟨⟨P, hP1.trans hL88, hP2⟩, ?_⟩
  obtain ⟨M, hM1, hM2⟩ := w134196 x y m S cf hS hy P
  set t := P.totalDegree+m with ht
  set φ: Polynomial ℂ := (f.map (Int.castRingHom ℂ))^(2*n^2) with hφ
  have hL70: φ ≠ 0 := pow_ne_zero _ hf
  have hL174: Polynomial.aeval x φ = Polynomial.aeval x f^(2*n^2) := by
    rw [hφ, map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hL33: M.charpoly.Monic := Matrix.charpoly_monic M
  have hL2: M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set g := M.charpoly.comp (Polynomial.C φ*Polynomial.X) with hg
  let _: Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hinj: Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  have _: Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hL40: Polynomial.aeval e g = 0 := by
    rw [hg, Polynomial.aeval_comp]
    have h1: Polynomial.aeval e (Polynomial.C φ*Polynomial.X) = aeval ![x, y] P := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP2]
      show Polynomial.aeval x φ*e = _
      rw [hL174]
    rw [h1, Polynomial.aeval_def]
    exact w809929 x y _ hm M hM2
  have hgm: g.coeff m = φ^m := by
    have h1: M.charpoly.coeff m = 1 := by
      have := hL33.coeff_natDegree
      rwa [hL2] at this
    rw [hg, Polynomial.comp_C_mul_X_coeff, h1, one_mul]
  have hg0: g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hgm
    exact pow_ne_zero _ hL70 hgm.symm
  have hL74: g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N w194011
      rw [hg, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgm]
      exact pow_ne_zero _ hL70
  have hL115: minpoly (Polynomial ℂ) e ∣ g := minpoly.isIntegrallyClosed_dvd he hL40
  have hL31: (minpoly (Polynomial ℂ) e).Monic := minpoly.monic he
  set μ := minpoly (Polynomial ℂ) e with hμ
  obtain ⟨q, hq⟩ := hL115
  have hL15: q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg0 hq
  have hL108: g.natDegree = μ.natDegree+q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hL31.ne_zero hL15]
  have hL160: q.leadingCoeff = φ^m := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hL31.leadingCoeff, one_mul] at this
    rw [← this, Polynomial.leadingCoeff, hL74, hgm]
  have hL68 := w527025 M t hM1 φ
  rw [← hg, hq, map_mul, Polynomial.natDegree_mul (w532628 t _ hL31.ne_zero)
    (w532628 t _ hL15)] at hL68
  have hL137 := w315362 t q q.natDegree (by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hL15)
  rw [← Polynomial.leadingCoeff, hL160, Polynomial.natDegree_pow] at hL137
  have hL148: m = μ.natDegree+q.natDegree := by rw [← hL74, hL108]
  have hL220: (w993501 t μ).natDegree ≤ μ.natDegree*t := by
    have e1: m*(φ.natDegree+t) = m*φ.natDegree+μ.natDegree*t+q.natDegree*t := by
      rw [hL148]; ring
    nlinarith
  have hL172: ∀ k, (μ.coeff k).natDegree ≤ m*t := by
    intro k
    by_cases hk: μ.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := w315362 t μ k hk
      have: μ.natDegree*t ≤ m*t := Nat.mul_le_mul_right _ (by omega)
      omega
  have hL205: μ.natDegree ≤ n := by omega
  set p := Polynomial.X^(n - μ.natDegree)*μ with hp
  have hpmon: p.Monic := (Polynomial.monic_X_pow _).mul hL31
  have hpdeg: p.natDegree = n := by
    rw [hp, (Polynomial.monic_X_pow _).natDegree_mul hL31, Polynomial.natDegree_X_pow]
    omega
  have hpe: Polynomial.aeval e p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  refine ⟨fun k => p.coeff k, fun k => ?_, ?_⟩
  · show (p.coeff k).natDegree ≤ w354734 n
    rw [hp, Polynomial.coeff_X_pow_mul']
    have hmt: m*t ≤ w354734 n := le_trans (Nat.mul_le_mul hmn (by omega)) hD
    split_ifs
    · exact (hL172 _).trans hmt
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · have hpn: p.coeff n = 1 := by rw [← hpdeg]; exact hpmon.coeff_natDegree
    rw [Polynomial.aeval_eq_sum_range, hpdeg, Finset.sum_range_succ, hpn, one_smul] at hpe
    have h2: ∀ k ∈ Finset.range n,
        p.coeff k • e^k = Polynomial.aeval x (p.coeff k)*e^k := fun k _ =>
      Algebra.smul_def _ _
    rw [Finset.sum_congr rfl h2] at hpe
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.aeval x (p.coeff k)*e^k) n, add_comm]
    exact hpe
end w123870
end Arithmetic.LevelSeven.Field
end
end

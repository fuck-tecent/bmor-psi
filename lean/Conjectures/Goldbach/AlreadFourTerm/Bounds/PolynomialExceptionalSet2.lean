import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlreadFourTerm.Bounds.PolynomialExceptionalSet1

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
theorem w274263 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y) (E: Derivation ℂ L L)
    (hE: E x = 1) (v: Valuation L Γ) (w573381: w222568 v) (π: L) (hπ: primrecSucc (v π) = 1) :
    (v (Polynomial.aeval x f) < 1 → primrecSucc (v (E π)) = 1 - primrecSucc (v (Polynomial.aeval x f))) ∧
    (v x ≤ 1 → v (Polynomial.aeval x f) = 1 → primrecSucc (v (E π)) = 0) ∧
    (1 < v x → primrecSucc (v x) = -1 ∧ primrecSucc (v (E π)) = 2) := by
  obtain ⟨hL, w254762, hxy, hΦ, -⟩ := hP.field
  have hp := w573381.1
  have hL9: π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  obtain ⟨hL7, hsep, -⟩ := hP.inf (w019835 Φ) rfl
  have hL139 := w795375 Φ hP.w403806.1 hL7
  obtain ⟨hL127, hfx⟩ := w394775 (L := L) f hP.cover.1.1
  set hL38 := f.map (Int.castRingHom ℂ) with hfq
  have hL141: hL38 ≠ 0 := hL127.ne_zero
  have hx0: x ≠ 0 := by
    rintro rfl
    exact w254762 isAlgebraic_zero
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hL47: v x ≤ 1 := by
      by_contra hgt
      have h1 := w316732 hp hL141 (lt_of_not_ge hgt)
      rw [hfx] at h1
      exact absurd hlt (not_lt.mpr h1)
    rw [← hfx] at hlt ⊢
    have hu := w397768 hp hL127 hL47 hlt
    have hL108: Polynomial.aeval x hL38 ≠ 0 := fun h => w254762 ⟨hL38, hL141, h⟩
    have he := (w007907 hp hL108).mp hlt
    obtain ⟨hz, hnz⟩ := w031458 hL w573381 hπ E hL108 he
    have hL149: E (Polynomial.aeval x hL38) = Polynomial.aeval x (Polynomial.derivative hL38) := by
      rw [Derivation.map_aeval, hE, smul_eq_mul, mul_one]
    have hL107: E (Polynomial.aeval x hL38) ≠ 0 := by
      rw [hL149]
      intro h
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have hL46: E π ≠ 0 := fun h => hL107 (hz h)
    have h1 := (hnz hL46).2
    rw [(w221825 hp hL107).mp (by rw [hL149]; exact hu)] at h1
    omega
  · intro hL47 hf1
    have hL100: v y ≤ 1 := by
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      exact w268558 hp Φ hL139 hΦ hx0 ⟨hgt, lt_of_le_of_lt hL47 hgt⟩
    obtain ⟨x0, hL2, hL71⟩ := w658548 hL v w573381 x y hL47 hL100
    have hL49: MvPolynomial.eval ![x0, hL2] Φ = 0 :=
      (hL71 Φ).mp (by rw [hΦ, map_zero]; exact zero_lt_one)
    have hL23: Polynomial.aeval x0 f ≠ 0 := by
      intro h0
      have h1 := (hL71 (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) hL38)).mpr (by
        rw [w457117, (w394775 (L := ℂ) f hP.cover.1.1).2 x0, h0])
      rw [w386216, hfx, hf1] at h1
      exact lt_irrefl _ h1
    have hpy: MvPolynomial.eval ![x0, hL2] (pderiv 1 Φ) ≠ 0 := by
      intro h0
      exact hL23 (hP.cover.2 x0 hL2 hL49 (Or.inl h0))
    have hL29: v (aeval ![x, y] (pderiv 1 Φ)) = 1 := by
      apply le_antisymm (w899585 hp _ hL47 hL100)
      by_contra hlt
      exact hpy ((hL71 (pderiv 1 Φ)).mp (lt_of_not_ge hlt))
    have hL184: Polynomial.aeval x (Polynomial.X - Polynomial.C x0) ≠ 0 := fun h =>
      w254762 ⟨_, Polynomial.X_sub_C_ne_zero x0, h⟩
    have hqa: v (Polynomial.aeval x (Polynomial.X - Polynomial.C x0)) < 1 := by
      have h1 := (hL71 (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ)
        (Polynomial.X - Polynomial.C x0))).mpr (by rw [w457117]; simp)
      rwa [w386216] at h1
    exact (w298659 hL w573381 hπ hxy hL47 hL100 _ hΦ hL29 E hE
      (Polynomial.separable_X_sub_C) hL184 hqa).2.2
  · intro hgt
    have hs0: x⁻¹ ≠ 0 := inv_ne_zero hx0
    have hL256: primrecSucc (v x) < 0 := by
      have h3 := (w168997 hp one_ne_zero hx0).mp (by rwa [map_one])
      rwa [map_one, w445004] at h3
    have hsle: v x⁻¹ < 1 := by
      rw [w007907 hp hs0, w855627 hp hx0]
      omega
    have hL37: v (y*x⁻¹) ≤ 1 := by
      by_cases hy0: y = 0
      · simp [hy0]
      have hyx: v y ≤ v x := by
        by_contra h
        replace h := lt_of_not_ge h
        exact w268558 hp Φ hL139 hΦ hx0 ⟨lt_trans hgt h, h⟩
      rw [w611841 hp (mul_ne_zero hy0 hs0), w197831 hp hy0 hs0,
        w855627 hp hx0]
      have := (w390963 hp hy0 hx0).mp hyx
      omega
    obtain ⟨H, hH⟩ := w506324 Φ hx0 hΦ
    set G: MvPolynomial (Fin 2) ℂ :=
      Polynomial.aeval (X 1: MvPolynomial (Fin 2) ℂ) (w019835 Φ)+X 0*H with w281082
    have hG: aeval ![x⁻¹, y*x⁻¹] G = 0 := by
      rw [w281082, map_add, w057303, map_mul, MvPolynomial.aeval_X]
      simpa using hH
    have hL232: pderiv 1 G = Polynomial.aeval (X 1: MvPolynomial (Fin 2) ℂ)
        (Polynomial.derivative (w019835 Φ))+X 0*pderiv 1 H := by
      rw [w281082, map_add, Derivation.map_aeval, Derivation.leibniz, pderiv_X, pderiv_X]
      simp
    have hL226: v (Polynomial.aeval (y*x⁻¹) (w019835 Φ)) < 1 := by
      have h1: Polynomial.aeval (y*x⁻¹) (w019835 Φ) =
          -(x⁻¹*aeval ![x⁻¹, y*x⁻¹] H) := by
        linear_combination hH
      rw [h1, Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (w899585 hp H hsle.le hL37)) hsle
    have hL134 := w397768 hp hsep hL37 hL226
    have hL29: v (aeval ![x⁻¹, y*x⁻¹] (pderiv 1 G)) = 1 := by
      rw [hL232, map_add, w057303, map_mul, MvPolynomial.aeval_X]
      have h1: v (![x⁻¹, y*x⁻¹] 0*aeval ![x⁻¹, y*x⁻¹] (pderiv 1 H)) <
          v (Polynomial.aeval (y*x⁻¹) (Polynomial.derivative (w019835 Φ))) := by
        rw [hL134, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (w899585 hp _ hsle.le hL37)) hsle
      rw [Valuation.map_add_eq_of_lt_left v h1, hL134]
    have hab: ℂ⟮x⁻¹, y*x⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hxy]
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hs: x⁻¹ ∈ ℂ⟮x⁻¹, y*x⁻¹⟯ := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
      have hw: y*x⁻¹ ∈ ℂ⟮x⁻¹, y*x⁻¹⟯ :=
        IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hz with rfl | rfl
      · simpa using inv_mem hs
      · have h1 := mul_mem hw (inv_mem hs)
        rwa [inv_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at h1
    set hL17: Derivation ℂ L L := (-(x^2)) • E with w829579
    have hL28: hL17 x⁻¹ = 1 := by
      show -(x^2)*E x⁻¹ = 1
      rw [Derivation.leibniz_inv, hE, smul_eq_mul, mul_one]
      field_simp
    obtain ⟨h1, h2, h3⟩ := w298659 hL w573381 hπ hab hsle.le hL37 G hG hL29 hL17 hL28
      Polynomial.separable_X (by simpa using hs0) (by simpa using hsle)
    simp only [Polynomial.aeval_X] at h1
    rw [w855627 hp hx0] at h1
    refine ⟨by omega, ?_⟩
    have hL46: E π ≠ 0 := by
      intro h
      apply h2
      show -(x^2)*E π = 0
      rw [h, mul_zero]
    have hx2: -(x^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
    have h4 := w197831 hp hx2 hL46
    rw [show -(x^2)*E π = hL17 π from rfl, h3, Valuation.map_neg, w510010 hp hx0] at h4
    omega
theorem w277020 (a b: Γ) (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (a*b) = primrecSucc a+primrecSucc b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [primrecSucc, ← WithZero.coe_mul]
  ring
theorem w582727 (a: Γ) (ha: a ≠ 0) (k: ℤ): primrecSucc (a^k) = k*primrecSucc a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [primrecSucc, ← WithZero.coe_zpow]
theorem w946797 (a b: Γ) (ha: a ≠ 0) (hb: b ≠ 0) (h: logLeNatAbs a = logLeNatAbs b) :
    a ≤ b ↔ primrecSucc b ≤ primrecSucc a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [primrecSucc, logLeNatAbs] at h ⊢
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [h]
theorem w624910: primrecSucc (1: Γ) = 0 := by
  simp [primrecSucc]
  rfl
theorem w209041 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a b: L} (ha: a ≠ 0) (hb: b ≠ 0): v a ≤ v b ↔ primrecSucc (v b) ≤ primrecSucc (v a) :=
  w946797 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb) (by rw [w573381.1, w573381.1])
theorem w504414 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a: L} (ha: a ≠ 0): v a < 1 ↔ 0 < primrecSucc (v a) := by
  have h := w209041 w573381 one_ne_zero ha
  rw [v.map_one, w624910] at h
  rw [← not_le, h, not_le]
theorem w851711 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {a: L} (ha: a ≠ 0): 1 < v a ↔ primrecSucc (v a) < 0 := by
  have h2 := w209041 w573381 ha one_ne_zero
  rw [v.map_one, w624910] at h2
  rw [← not_le, h2, not_le]
theorem w246981 {L: Type} [Field L] (v: Valuation L Γ) {a b: L}
    (ha: a ≠ 0) (hb: b ≠ 0): primrecSucc (v (a*b)) = primrecSucc (v a)+primrecSucc (v b) := by
  rw [v.map_mul]
  exact w277020 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb)
theorem w214749 {L: Type} [Field L] (v: Valuation L Γ) {a: L}
    (ha: a ≠ 0) (k: ℤ): primrecSucc (v (a^k)) = k*primrecSucc (v a) := by
  rw [map_zpow₀]
  exact w582727 _ ((v.ne_zero_iff).mpr ha) k
theorem w573882 {L: Type} [Field L] (v: Valuation L Γ) {a: L}
    (ha: a ≠ 0): primrecSucc (v a⁻¹) = -primrecSucc (v a) := by
  have h := w214749 v ha (-1)
  rw [zpow_neg_one] at h
  rw [h]; ring
theorem w060542 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) (g: L) (hg: g ≠ 0) :
    ∃ Z: Finset (Valuation L Γ), (∀ v ∈ Z, w222568 v) ∧ (∀ v, w222568 v → v ∉ Z → primrecSucc (v g) = 0) ∧
      ∑ v ∈ Z, primrecSucc (v g) = 0 := by
  by_cases ht: Transcendental ℂ g
  · have hti: Transcendental ℂ g⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    obtain ⟨-, T1, h1, s1⟩ := w584860 hL g ht 0
    obtain ⟨-, w074002, h2, s2⟩ := w584860 hL g⁻¹ hti 0
    simp only [map_zero, sub_zero] at h1 h2 s1 s2
    have hadj: ℂ⟮g⁻¹⟯ = ℂ⟮g⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ g)
      · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self ℂ g⁻¹)
    rw [hadj] at s2
    have hdis: Disjoint T1 w074002 := by
      rw [Finset.disjoint_left]
      intro v hv1 w291978
      have a1 := (h1 v).1 hv1
      have a2 := (h2 v).1 w291978
      have w747348 := (w504414 a1.1.1 hg).1 a1.2
      have hL214 := (w504414 a2.1.1 (inv_ne_zero hg)).1 a2.2
      rw [w573882 v hg] at hL214
      omega
    refine ⟨T1 ∪ w074002, ?_, ?_, ?_⟩
    · intro v w573381
      rcases Finset.mem_union.mp w573381 with h | h
      · exact ((h1 v).1 h).1
      · exact ((h2 v).1 h).1
    · intro v w573381 hn
      have n1: ¬ v g < 1 := fun h => hn (Finset.mem_union_left _ ((h1 v).2 ⟨w573381, h⟩))
      have w570428: ¬ v g⁻¹ < 1 := fun h => hn (Finset.mem_union_right _ ((h2 v).2 ⟨w573381, h⟩))
      rw [w504414 w573381.1 hg] at n1
      rw [w504414 w573381.1 (inv_ne_zero hg), w573882 v hg] at w570428
      omega
    · rw [Finset.sum_union hdis]
      have e1: ∑ v ∈ T1, primrecSucc (v g) = (finrank ℂ⟮g⟯ L: ℤ) := by
        rw [← s1]
        push_cast
        refine Finset.sum_congr rfl fun v w573381 => ?_
        have := (w504414 ((h1 v).1 w573381).1.1 hg).1 ((h1 v).1 w573381).2
        rw [Int.toNat_of_nonneg this.le]
      have e2: ∑ v ∈ w074002, primrecSucc (v g) = -(finrank ℂ⟮g⟯ L: ℤ) := by
        rw [← s2]
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v w573381 => ?_
        have := (w504414 ((h2 v).1 w573381).1.1 (inv_ne_zero hg)).1 ((h2 v).1 w573381).2
        rw [Int.toNat_of_nonneg this.le, w573882 v hg]
        ring
      rw [e1, e2]
      ring
  · obtain ⟨c, hc⟩ := hL.2 g (not_not.mp ht)
    refine ⟨∅, by simp, fun v w573381 _ => ?_, by simp⟩
    rw [← hc]
    exact w573381.1.2 c
theorem w557846 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) (g: L)
    (hg: g ≠ 0) (U: Finset (Valuation L Γ)) (hU: ∀ v ∈ U, w222568 v)
    (hout: ∀ v, w222568 v → v ∉ U → primrecSucc (v g) = 0): ∑ v ∈ U, primrecSucc (v g) = 0 := by
  obtain ⟨Z, hL206, w068361, w796781⟩ := w060542 hL g hg
  have e1: ∑ v ∈ U, primrecSucc (v g) = ∑ v ∈ U ∪ Z, primrecSucc (v g) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro v w573381 hn
    have hz: v ∈ Z := by
      rcases Finset.mem_union.mp w573381 with h | h
      · exact absurd h hn
      · exact h
    rw [hout v (hL206 v hz) hn]
  have e2: ∑ v ∈ Z, primrecSucc (v g) = ∑ v ∈ U ∪ Z, primrecSucc (v g) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro v w573381 hn
    have hu: v ∈ U := by
      rcases Finset.mem_union.mp w573381 with h | h
      · exact h
      · exact absurd h hn
    rw [w068361 v (hU v hu) hn]
  rw [e1, ← e2, w796781]
theorem w328073 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (n: ℤ) (hn: n ≠ 0): v (n: L) = 1 := by
  have e: algebraMap ℂ L (n: ℂ) = (n: L) := map_intCast _ n
  have h0: (n: L) ≠ 0 := by
    rw [← e]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr hn)
  have hL15: primrecSucc (v (n: L)) = 0 := by
    rw [← e]
    exact w573381.2 (n: ℂ)
  apply le_antisymm
  · rw [← v.map_one, w209041 w573381 h0 one_ne_zero, v.map_one, w624910, hL15]
  · rw [← v.map_one, w209041 w573381 one_ne_zero h0, v.map_one, w624910, hL15]
theorem w074157 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (n: ℤ): v (n: L) ≤ 1 := by
  by_cases hn: n = 0
  · simp [hn]
  · exact (w328073 w573381 n hn).le
theorem w348723 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (f: Polynomial ℤ) (x: L) (hx: v x ≤ 1): v (Polynomial.aeval x f) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [zsmul_eq_mul, v.map_mul, v.map_pow]
  exact mul_le_one' (w074157 w573381 _) (pow_le_one' hx i)
theorem w366724 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) (f: Polynomial ℤ) (hf: f ≠ 0) (x: L) (hx: 1 < v x) :
    primrecSucc (v (Polynomial.aeval x f)) = f.natDegree*primrecSucc (v x) := by
  have: CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hx0: x ≠ 0 := by
    rintro rfl
    simp at hx
  have hL250: primrecSucc (v x) < 0 := (w851711 w573381 hx0).1 hx
  set n := f.natDegree with hn
  have hlc: f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hL104: (f.coeff n: L)*x^n ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0)
  have hL16: ∀ i: ℕ, primrecSucc (v (x^i)) = i*primrecSucc (v x) := by
    intro i
    have := w214749 v hx0 (i: ℤ)
    rwa [zpow_natCast] at this
  have hL122: primrecSucc (v ((f.coeff n: L)*x^n)) = n*primrecSucc (v x) := by
    rw [w246981 v (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0),
      w328073 w573381 _ hlc, w624910, hL16]
    ring
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlt: v (∑ i ∈ Finset.range n, f.coeff i • x^i) < v (f.coeff n • x^n) := by
    rw [zsmul_eq_mul]
    apply v.map_sum_lt ((v.ne_zero_iff).mpr hL104)
    intro i hi
    rw [zsmul_eq_mul]
    have hi' := Finset.mem_range.mp hi
    by_cases hc: f.coeff i = 0
    · rw [hc]
      simp only [Int.cast_zero, zero_mul, v.map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hL104)
    · have h0: (f.coeff i: L)*x^i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0)
      rw [← not_le, w209041 w573381 hL104 h0, hL122,
        w246981 v (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0), w328073 w573381 _ hc,
        w624910, hL16]
      have: (i: ℤ) < n := by exact_mod_cast hi'
      rw [not_le]
      nlinarith
  rw [v.map_add_eq_of_lt_right hlt, zsmul_eq_mul, hL122]
theorem w450970 {K: Type} [Field K] (p0 p1 q0 hL6 r: K) (a b: ℕ) :
    (Polynomial.C r*((Polynomial.C p0+Polynomial.C p1*Polynomial.X)^a *
      (Polynomial.C q0+Polynomial.C hL6*Polynomial.X)^b)).natDegree ≤ a+b ∧
    (Polynomial.C r*((Polynomial.C p0+Polynomial.C p1*Polynomial.X)^a *
      (Polynomial.C q0+Polynomial.C hL6*Polynomial.X)^b)).coeff (a+b) =
      r*(p1^a*hL6^b) := by
  have hA: (Polynomial.C p0+Polynomial.C p1*Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hB: (Polynomial.C q0+Polynomial.C hL6*Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have w929975: (Polynomial.C p0+Polynomial.C p1*Polynomial.X).coeff 1 = p1 := by simp
  have hL163: (Polynomial.C q0+Polynomial.C hL6*Polynomial.X).coeff 1 = hL6 := by simp
  have hAa: ((Polynomial.C p0+Polynomial.C p1*Polynomial.X)^a).natDegree ≤ a := by
    simpa using Polynomial.natDegree_pow_le_of_le a hA
  have hL119: ((Polynomial.C q0+Polynomial.C hL6*Polynomial.X)^b).natDegree ≤ b := by
    simpa using Polynomial.natDegree_pow_le_of_le b hB
  have hL197: ((Polynomial.C p0+Polynomial.C p1*Polynomial.X)^a).coeff a = p1^a := by
    simpa [w929975] using Polynomial.coeff_pow_of_natDegree_le (m := a) hA
  have hL220: ((Polynomial.C q0+Polynomial.C hL6*Polynomial.X)^b).coeff b = hL6^b := by
    simpa [hL163] using Polynomial.coeff_pow_of_natDegree_le (m := b) hB
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (add_le_add hAa hL119)), ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hAa hL119, hL197, hL220]
theorem w984197 {K: Type} [Field K] (Φ: MvPolynomial (Fin 2) K) (D: ℕ)
    (hD: Φ.totalDegree ≤ D) (p0 p1 q0 hL6: K) :
    (MvPolynomial.aeval ![Polynomial.C p0+Polynomial.C p1*Polynomial.X,
      Polynomial.C q0+Polynomial.C hL6*Polynomial.X] Φ).natDegree ≤ D ∧
    (MvPolynomial.aeval ![Polynomial.C p0+Polynomial.C p1*Polynomial.X,
      Polynomial.C q0+Polynomial.C hL6*Polynomial.X] Φ).coeff D =
      MvPolynomial.eval ![p1, hL6] (homogeneousComponent D Φ) := by
  have hsum: ∀ d: Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0+d 1 := by
    intro d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hL65: MvPolynomial.aeval ![Polynomial.C p0+Polynomial.C p1*Polynomial.X,
      Polynomial.C q0+Polynomial.C hL6*Polynomial.X] Φ = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d) *
        ((Polynomial.C p0+Polynomial.C p1*Polynomial.X)^d 0 *
          (Polynomial.C q0+Polynomial.C hL6*Polynomial.X)^d 1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  rw [hL65]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    have := MvPolynomial.le_totalDegree hd
    rw [hsum] at this
    exact (w450970 p0 p1 q0 hL6 _ (d 0) (d 1)).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := MvPolynomial.le_totalDegree hd
    rw [hsum] at h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    split_ifs with h
    · rw [← h, (w450970 p0 p1 q0 hL6 _ (d 0) (d 1)).2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (w450970 p0 p1 q0 hL6 _ (d 0) (d 1)).1 (by omega)
theorem w966990 (H: MvPolynomial (Fin 2) ℂ) (r: ℂ) :
    Polynomial.eval r (MvPolynomial.aeval ![1, Polynomial.X] H) = MvPolynomial.eval ![1, r] H := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have e: (fun i => Polynomial.aeval r (![(1: Polynomial ℂ), Polynomial.X] i)) = ![1, r] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rfl
theorem w970216 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y) :
    ∃ w214124 w279962: ℂ, MvPolynomial.eval ![w214124, w279962] Φ = 0 ∧ natDegreeNeEval c 1 w214124 w279962 0 = 0 := by
  have hD: 1 ≤ Φ.totalDegree := by
    by_contra h0
    have hL158: Φ.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hL158
    have hirr := hP.w403806.1
    rw [hc] at hirr
    by_cases hz: Φ.coeff 0 = 0
    · rw [hz, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  set H := homogeneousComponent Φ.totalDegree Φ with hH
  obtain ⟨hL112, -, hcop⟩ := hP.inf (MvPolynomial.aeval ![1, Polynomial.X] H) rfl
  set t := MvPolynomial.aeval ![(1: Polynomial ℂ), Polynomial.X] H with ht
  have hL161: t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hL112
    omega
  have key: ∃ p0 p1 q0 hL6: ℂ,
      (MvPolynomial.aeval ![Polynomial.C p0+Polynomial.C p1*Polynomial.X,
        Polynomial.C q0+Polynomial.C hL6*Polynomial.X] Φ).coeff Φ.totalDegree ≠ 0 ∧
      ∀ s: ℂ, natDegreeNeEval c 1 (p0+p1*s) (q0+hL6*s) 0 = 0 := by
    by_cases h2: c 0 2 = 0
    · have h1: c 0 1 ≠ 0 := by
        intro h1
        have hl: natDegreeNeEval c 0 1 (Polynomial.X: Polynomial ℂ) 0 = 0 := by simp [natDegreeNeEval, h1, h2]
        have hu := hcop 0
        rw [hl, isCoprime_zero_right] at hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨-(c 0 0: ℂ) / (c 0 1: ℂ), 0, 0, 1, ?_, ?_⟩
      · rw [(w984197 Φ _ le_rfl _ _ _ _).2]
        have hL136 := homogeneousComponent_isHomogeneous Φ.totalDegree Φ
        have hL237: H.totalDegree ≤ Φ.totalDegree := by
          by_cases hL115: H = 0
          · rw [hL115, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · exact (hL136.totalDegree hL115).le
        have := (w984197 (K := ℂ) H _ hL237 1 0 0 1).2
        rw [MvPolynomial.homogeneousComponent_eq_self hL136] at this
        rw [← this]
        have e: MvPolynomial.aeval ![Polynomial.C (1: ℂ)+Polynomial.C 0*Polynomial.X,
            Polynomial.C 0+Polynomial.C 1*Polynomial.X] H = t := by
          rw [ht]
          congr 1
          ext i
          fin_cases i <;> simp
        rw [e]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hL161
        rwa [Polynomial.leadingCoeff, hL112] at hlc
      · intro s
        have: ((c 0 1: ℤ): ℂ) ≠ 0 := by exact_mod_cast h1
        simp only [natDegreeNeEval, h2]
        field_simp
        push_cast
        ring
    · refine ⟨0, 1, -(c 0 0: ℂ) / (c 0 2: ℂ), -(c 0 1: ℂ) / (c 0 2: ℂ), ?_, ?_⟩
      · rw [(w984197 Φ _ le_rfl _ _ _ _).2]
        obtain ⟨u, w, huw⟩ := hcop 0
        intro h0
        have := congrArg (Polynomial.eval (-(c 0 1: ℂ) / (c 0 2: ℂ))) huw
        have h2' : ((c 0 2: ℤ): ℂ) ≠ 0 := by exact_mod_cast h2
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ht, w966990,
          hH, h0] at this
        simp only [natDegreeNeEval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
          mul_one] at this
        field_simp at this
        ring_nf at this
        simp at this
      · intro s
        have: ((c 0 2: ℤ): ℂ) ≠ 0 := by exact_mod_cast h2
        simp only [natDegreeNeEval]
        field_simp
        ring
  obtain ⟨p0, p1, q0, hL6, w734129, hL32⟩ := key
  set g := MvPolynomial.aeval ![Polynomial.C p0+Polynomial.C p1*Polynomial.X,
    Polynomial.C q0+Polynomial.C hL6*Polynomial.X] Φ with hg
  have hgd: g.natDegree = Φ.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (w984197 Φ _ le_rfl _ _ _ _).1 w734129
  have hg0: g ≠ 0 := by
    rintro h
    rw [h, Polynomial.natDegree_zero] at hgd
    omega
  obtain ⟨t0, hL4⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hg0, hgd]
    exact_mod_cast (by omega: Φ.totalDegree ≠ 0))
  refine ⟨p0+p1*t0, q0+hL6*t0, ?_, hL32 t0⟩
  rw [Polynomial.IsRoot, hg, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at hL4
  have e: (fun i => Polynomial.aeval t0 (![Polynomial.C p0+Polynomial.C p1*Polynomial.X,
      Polynomial.C q0+Polynomial.C hL6*Polynomial.X] i)) = ![p0+p1*t0, q0+hL6*t0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at hL4
  exact hL4
theorem w431816 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y): 0 < f.natDegree := by
  obtain ⟨w214124, w279962, h1, h2⟩ := w970216 n c f Φ x y hP
  have hx := hP.cover.2 w214124 w279962 h1 (Or.inr ⟨0, h2⟩)
  have hL23: f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  by_contra h0
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega: f.natDegree = 0)
  rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx
  rw [hx, map_zero] at hc
  exact hL23 hc
theorem w523659 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y) (E: Derivation ℂ L L)
    (hE: E x = 1) (T: Finset (Valuation L Γ))
    (hT: ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1)
    (φ: L) (hφ: φ ≠ 0) (S: Finset (Valuation L Γ)) (m: Valuation L Γ → ℤ)
    (hS: ∀ v ∈ S, w222568 v) (hm: ∀ v, v ∉ S → m v = 0)
    (hreg: ∀ v, w222568 v → ∀ π: L, primrecSucc (v π) = 1 → v φ ≤ v (π^m v*E π)) :
    2*(Φ.totalDegree: ℤ) + ∑ v ∈ S, m v ≤ ∑ v ∈ T, (primrecSucc (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hxt: Transcendental ℂ x := hP.field.2.1
  have hx0: x ≠ 0 := hxt.ne_zero
  have hL23: f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  have hL199: f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (algebraMap ℤ ℂ))).2 hL23
  have hfx: Polynomial.aeval x f ≠ 0 := by
    intro h
    apply hxt
    refine ⟨f.map (algebraMap ℤ ℂ), hL199, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  have hL7 := w431816 n c f Φ x y hP
  have hL9: ∀ (v: Valuation L Γ) (π: L), primrecSucc (v π) = 1 → π ≠ 0 := by
    rintro v π h rfl
    simp [primrecSucc] at h
  obtain ⟨hL196, hL243, w995910, -⟩ := w060542 hL x hx0
  set P := hL196.filter (fun v => 1 < v x) with w799076
  have hP' : ∀ v, v ∈ P ↔ w222568 v ∧ 1 < v x := by
    intro v
    rw [w799076, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hL243 v h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hn
      have h3 := w995910 v h1 hn
      have h4 := (w851711 h1.1 hx0).1 h2
      omega
  have hL210: ∀ v ∈ P, primrecSucc (v x) = -1 := by
    intro v w573381
    obtain ⟨hv1, w291978⟩ := (hP' v).1 w573381
    obtain ⟨π, hπ⟩ := hv1.2
    exact ((w274263 n c f Φ x y hP E hE v hv1 π hπ).2.2 w291978).1
  have hPf: ∀ v ∈ P, primrecSucc (v (Polynomial.aeval x f)) = -(f.natDegree: ℤ) := by
    intro v w573381
    rw [w366724 ((hP' v).1 w573381).1.1 f hL23 x ((hP' v).1 w573381).2, hL210 v w573381]
    ring
  have hL123: ∀ v ∈ T, 0 < primrecSucc (v (Polynomial.aeval x f)) := fun v w573381 =>
    (w504414 ((hT v).1 w573381).1.1 hfx).1 ((hT v).1 w573381).2
  have hdis: Disjoint T P := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := hL123 v h1
    rw [hPf v h2] at this
    omega
  have hunit: ∀ v, w222568 v → v ∉ T → v ∉ P → v x ≤ 1 ∧ v (Polynomial.aeval x f) = 1 := by
    intro v w573381 h1 h2
    have hx1: v x ≤ 1 := not_lt.mp fun h => h2 ((hP' v).2 ⟨w573381, h⟩)
    refine ⟨hx1, le_antisymm (w348723 w573381.1 f x hx1) ?_⟩
    exact not_lt.mp fun h => h1 ((hT v).2 ⟨w573381, h⟩)
  have hL125: ∀ v ∈ T ∪ P, w222568 v := by
    intro v w573381
    rcases Finset.mem_union.mp w573381 with h | h
    · exact ((hT v).1 h).1
    · exact ((hP' v).1 h).1
  have hL142 := w557846 hL _ hfx (T ∪ P) hL125 (by
    intro v w573381 hn
    rw [Finset.mem_union, not_or] at hn
    rw [(hunit v w573381 hn.1 hn.2).2, w624910])
  have hL189: ∑ v ∈ P, primrecSucc (v (Polynomial.aeval x f)) = ∑ v ∈ P, -(f.natDegree: ℤ) :=
    Finset.sum_congr rfl fun v w573381 => by rw [hPf v w573381]
  rw [Finset.sum_union hdis, hL189] at hL142
  obtain ⟨T', hT', -, hsum'⟩ := w878733 n c f Φ x y hP
  have hL93: T' = T := Finset.ext fun v => by rw [hT', hT]
  subst hL93
  have hL245: ∑ v ∈ T', primrecSucc (v (Polynomial.aeval x f)) = (Φ.totalDegree: ℤ)*f.natDegree := by
    have := congrArg (fun k: ℕ => (k: ℤ)) hsum'
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v w573381 => ?_
    rw [Int.toNat_of_nonneg (hL123 v w573381).le]
  have hL247: (P.card: ℤ) = Φ.totalDegree := by
    have e: ∑ v ∈ P, -(f.natDegree: ℤ) = -(f.natDegree: ℤ)*P.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hL245, e] at hL142
    have hd: (0: ℤ) < f.natDegree := by exact_mod_cast hL7
    have: (f.natDegree: ℤ)*((Φ.totalDegree: ℤ) - P.card) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  obtain ⟨hL213, w667622, w970542, -⟩ := w060542 hL φ hφ
  set U := S ∪ (T' ∪ P) ∪ hL213 with w119769
  have hU: ∀ v ∈ U, w222568 v := by
    intro v w573381
    rcases Finset.mem_union.mp w573381 with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS v h
      · exact hL125 v h
    · exact w667622 v h
  have hL229 := w557846 hL φ hφ U hU (fun v w573381 hn => w970542 v w573381 fun h =>
    hn (Finset.mem_union_right _ h))
  let w: Valuation L Γ → ℤ := fun v =>
    (if v ∈ T' then 1 - primrecSucc (v (Polynomial.aeval x f)) else 0)+(if v ∈ P then 2 else 0)
  have hL42: ∀ v ∈ U, m v+w v ≤ primrecSucc (v φ) := by
    intro v w573381
    have hv1 := hU v w573381
    obtain ⟨π, hπ⟩ := hv1.2
    have hπ' := hL9 v π hπ
    have h := hreg v hv1 π hπ
    have hL28: E π ≠ 0 := by
      intro h0
      rw [h0, mul_zero, v.map_zero, le_zero_iff, v.zero_iff] at h
      exact hφ h
    have hL0: π^m v*E π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ') hL28
    rw [w209041 hv1.1 hφ hL0, w246981 v (zpow_ne_zero _ hπ') hL28,
      w214749 v hπ', hπ] at h
    obtain ⟨hL14, w367924, hL242⟩ := w274263 n c f Φ x y hP E hE v hv1 π hπ
    have hw: w v = primrecSucc (v (E π)) := by
      by_cases h1: v ∈ T'
      · have h2: v ∉ P := Finset.disjoint_left.mp hdis h1
        simp only [w, h1, h2, ite_true, ite_false, add_zero]
        rw [hL14 ((hT v).1 h1).2]
      · by_cases h2: v ∈ P
        · simp only [w, h1, h2, ite_true, ite_false, zero_add]
          rw [(hL242 ((hP' v).1 h2).2).2]
        · simp only [w, h1, h2, ite_false, add_zero]
          obtain ⟨hx1, hf1⟩ := hunit v hv1 h1 h2
          rw [w367924 hx1 hf1]
    rw [hw]
    linarith
  have hsub: ∀ {A: Finset (Valuation L Γ)}, A ⊆ U → ∀ g: Valuation L Γ → ℤ,
      ∑ v ∈ U, (if v ∈ A then g v else 0) = ∑ v ∈ A, g v := by
    intro A hA g
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
  have hSU: S ⊆ U := fun v h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hTU: T' ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hL225: P ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hL187: ∑ v ∈ U, m v = ∑ v ∈ S, m v := by
    symm
    apply Finset.sum_subset hSU
    intro v _ hn
    rw [hm v hn]
  have hL216: ∑ v ∈ U, w v = ∑ v ∈ T', (1 - primrecSucc (v (Polynomial.aeval x f))) +
      ∑ v ∈ P, (2: ℤ) := by
    simp only [w, Finset.sum_add_distrib]
    rw [hsub hTU, hsub hL225]
  have hL94: ∑ v ∈ U, (m v+w v) ≤ ∑ v ∈ U, primrecSucc (v φ) := Finset.sum_le_sum hL42
  rw [Finset.sum_add_distrib, hL187, hL216, hL229, Finset.sum_const, nsmul_eq_mul] at hL94
  have w456038: ∑ v ∈ T', (primrecSucc (v (Polynomial.aeval x f)) - 1) =
      -∑ v ∈ T', (1 - primrecSucc (v (Polynomial.aeval x f))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [w456038]
  linarith
def w596166 (n: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), -n)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w703140 (n: ℤ): primrecSucc (w596166 n) = n := by
  unfold primrecSucc w596166
  rw [dif_neg WithZero.coe_ne_zero]
  simp
theorem w146567 (m n: ℤ) :
    w596166 m*w596166 n = w596166 (m+n) := by
  unfold w596166
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex (((0: ℝ), -m)+((0: ℝ), -n)) = _
  simp only [Prod.mk_add_mk, add_zero]
  ring_nf
theorem w230377: w596166 0 = 1 := by
  unfold w596166
  simp
  rfl
theorem w434526 (m n: ℤ): w596166 m ≤ w596166 n ↔ n ≤ m := by
  unfold w596166
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp
theorem w413026 (m n: ℤ): w596166 m < w596166 n ↔ n < m := by
  rw [lt_iff_not_ge, w434526]
  omega
theorem w763430 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0): γ = w596166 (primrecSucc γ) := by
  unfold logLeNatAbs at hl
  unfold primrecSucc w596166
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  have hx: ∀ q: ℝ ×ₗ ℤ, (ofLex q).1 = 0 → q = toLex ((0: ℝ), (ofLex q).2) := by
    intro q hq
    rw [← hq]
    rfl
  exact congrArg Multiplicative.ofAdd (hx _ hl)
theorem w027392: primrecSucc (1: Γ) = 0 := by
  rw [← w230377, w703140]
theorem w371904: primrecSucc (0: Γ) = 0 := by
  unfold primrecSucc
  simp
theorem w393420 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {g: L} (hg: g ≠ 0): v g = w596166 (primrecSucc (v g)) :=
  w763430 _ ((Valuation.ne_zero_iff v).2 hg) (w573381.1 g)
theorem w386093 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {g h: L} (hg: g ≠ 0) (hh: h ≠ 0) :
    primrecSucc (v (g*h)) = primrecSucc (v g)+primrecSucc (v h) := by
  rw [map_mul, w393420 w573381 hg, w393420 w573381 hh, w146567, w703140,
    w703140, w703140]
theorem w256187 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {g: L} (hg: g ≠ 0) (n: ℕ): primrecSucc (v (g^n)) = n*primrecSucc (v g) := by
  induction n with
  | zero => simp [w027392]
  | succ k ih =>
    rw [pow_succ, w386093 w573381 (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring
theorem w001160 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {g: L} (hg: g ≠ 0): primrecSucc (v g⁻¹) = - primrecSucc (v g) := by
  have h := w386093 w573381 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one] at h
  have h1 := w027392
  omega
theorem w461924 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {g h: L} (hg: g ≠ 0) (hh: h ≠ 0): v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g) := by
  rw [w393420 w573381 hg, w393420 w573381 hh, w434526, w703140,
    w703140]
theorem w154508 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {g h: L} (hg: g ≠ 0) (hh: h ≠ 0): v g < v h ↔ primrecSucc (v h) < primrecSucc (v g) := by
  rw [w393420 w573381 hg, w393420 w573381 hh, w413026, w703140,
    w703140]
theorem w742593 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {g: L} (hg: g ≠ 0): v g ≤ 1 ↔ 0 ≤ primrecSucc (v g) := by
  rw [w393420 w573381 hg, ← w230377, w434526, w703140]
theorem w959010 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {g: L} (hg: g ≠ 0): v g < 1 ↔ 0 < primrecSucc (v g) := by
  rw [w393420 w573381 hg, ← w230377, w413026, w703140]
theorem w590377 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) {q: K} (hq: q ≠ 0): v (algebraMap K L q) = 1 := by
  rw [w393420 w573381 ((map_ne_zero _).2 hq), w573381.2 q, w230377]
theorem w798222 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) (q: K): v (algebraMap K L q) ≤ 1 := by
  by_cases hq: q = 0
  · simp [hq]
  · rw [w590377 w573381 hq]
theorem w609467 {K L: Type} [Field K] [Field L] [Algebra K L] {v: Valuation L Γ}
    (w573381: PlaceImpl K v) (c: ℤ): v (c: L) ≤ 1 := by
  have h := w798222 w573381 (c: K)
  rwa [map_intCast] at h
theorem w442942 {K L: Type} [Field K] [Field L] [Algebra K L]
    {v: Valuation L Γ} (w573381: PlaceImpl K v) {g: L} (hg: g ≠ 0) (h: primrecSucc (v g) = 0): v g = 1 := by
  rw [w393420 w573381 hg, h, w230377]
theorem w011801 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) (P: Polynomial ℂ) {r: L} (hr: v r ≤ 1) :
    v (Polynomial.aeval r P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w798222 w573381 _) (pow_le_one' hr i)
theorem w541779 (c: Fin 4 → Fin 3 → ℤ)
    (hon: ∀ v: Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y) :
    Matrix.det (fun i j: Fin 3 => c (Fin.castSucc i) j) ≠ 0 := by
  obtain ⟨hL217, x1, w223984, h1⟩ := hon ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨hL164, w838305, y2, h2⟩ := hon ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨w209388, w862646, w501625, h3⟩ := hon ![0, 0, 1, -1] (by simp [Fin.sum_univ_four])
  let B: Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  let P: Matrix (Fin 3) (Fin 3) ℤ := fun j k => ![![hL217, x1, w223984], ![hL164, w838305, y2], ![w209388, w862646, w501625]] k j
  have hL221: B*P = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
    ext i k
    have e1 := congrFun h1 (Fin.castSucc i)
    have e2 := congrFun h2 (Fin.castSucc i)
    have w694113 := congrFun h3 (Fin.castSucc i)
    simp only [natDegreeNeEval] at e1 e2 w694113
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [B, P] at e1 e2 w694113 ⊢ <;> linarith
  have hL133: B.det*P.det = 1 := by
    rw [← Matrix.det_mul, hL221, Matrix.det_fin_three]
    simp
  intro h
  change B.det = 0 at h
  rw [h, zero_mul] at hL133
  exact zero_ne_one hL133
theorem w185619 (c: Fin 4 → Fin 3 → ℤ)
    (hon: ∀ v: Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y)
    (K: Type) [Field K] [CharZero K] (x0 hL2: K): ∃ i, natDegreeNeEval c 1 x0 hL2 i ≠ 0 := by
  let B: Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB: B.det ≠ 0 := w541779 c hon
  by_contra hL51
  simp only [not_exists, ne_eq, not_not] at hL51
  let hL75: Matrix (Fin 3) (Fin 3) K := fun i j => (c (Fin.castSucc i) j: K)
  have hBK: (Int.castRingHom K).mapMatrix B = hL75 := by
    ext i j
    rfl
  have hK: hL75.det ≠ 0 := by
    rw [← hBK, ← RingHom.map_det]
    simpa using hB
  have w573381: Matrix.mulVec hL75 ![1, x0, hL2] = 0 := by
    ext i
    have := hL51 (Fin.castSucc i)
    simp only [natDegreeNeEval] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hL75]
    fin_cases i <;> simpa using this
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hK w573381) 0
  simp at h0
theorem w658804 (c: Fin 4 → Fin 3 → ℤ)
    (hon: ∀ v: Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y)
    {L: Type} [Field L] [Algebra ℂ L] (x y g: L) (hg: g ≠ 0) (a: Fin 4 → ℂ)
    (ha: ∀ i, natDegreeNeEval c 1 x y i = algebraMap ℂ L (a i)*g): ∃ q: ℂ, x = algebraMap ℂ L q := by
  have: CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let B: Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB: B.det ≠ 0 := w541779 c hon
  let A := B.adjugate
  have hAB: A*B = B.det • (1: Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul B
  let u: Fin 3 → L := ![1, x, y]
  have hl: ∀ k, natDegreeNeEval c 1 x y (Fin.castSucc k) = ∑ j, (B k j: L)*u j := by
    intro k
    simp [natDegreeNeEval, Fin.sum_univ_three, B, u]
  have hL240: ∀ r j, ∑ k, (A r k: L)*(B k j: L) = if r = j then (B.det: L) else 0 := by
    intro r j
    have e := congrFun (congrFun hAB r) j
    rw [Matrix.mul_apply] at e
    have e' := congrArg (fun z: ℤ => (z: L)) e
    simp only [Int.cast_sum, Int.cast_mul] at e'
    rw [e']
    simp [Matrix.one_apply]
  have key: ∀ r, ∑ k, (A r k: L)*natDegreeNeEval c 1 x y (Fin.castSucc k) = (B.det: L)*u r := by
    intro r
    simp_rw [hl, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hL240]
    simp
  let α: Fin 3 → ℂ := fun r => ∑ k, (A r k: ℂ)*a (Fin.castSucc k)
  have hα: ∀ r, algebraMap ℂ L (α r)*g = (B.det: L)*u r := by
    intro r
    rw [← key r]
    simp only [α, map_sum, map_mul, map_intCast, Finset.sum_mul, ha, mul_assoc]
  have h0 := hα 0
  have h1 := hα 1
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hd: (B.det: L) ≠ 0 := by exact_mod_cast hB
  have ha0: algebraMap ℂ L (α 0) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h0
    exact hd h0.symm
  refine ⟨α 1 / α 0, ?_⟩
  rw [map_div₀, eq_div_iff ha0]
  apply mul_right_cancel₀ hg
  linear_combination x*h0 - h1
theorem w449317 (Φ: MvPolynomial (Fin 2) ℂ) (hirr: Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0: Φ.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  rw [hC] at hirr
  by_cases hq: Φ.coeff 0 = 0
  · rw [hq, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.2 hq).map C)
theorem w247851 (m: Fin 2 →₀ ℕ): m.degree = m 0+m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
theorem w784063 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (Φ: MvPolynomial (Fin 2) ℂ) {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (hP: v932501 n c f Φ L x y): Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hpos := w449317 Φ hP.w403806.1
  have hL7 := (hP.inf _ rfl).1
  have hle: (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [homogeneousComponent_apply, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have hm1: m 1 < Φ.totalDegree := by
      rw [w247851] at hm
      by_contra hc
      have hm0: m 0 = 0 := by omega
      apply hm.1
      have: m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp <;> omega
      rw [this, h0]
    calc (algebraMap ℂ (Polynomial ℂ) (Φ.coeff m)*Polynomial.X^m 1).natDegree
        ≤ m 1 := by
          rw [Polynomial.algebraMap_apply]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _
      _ ≤ Φ.totalDegree - 1 := by omega
  omega
theorem w037217 (Φ: MvPolynomial (Fin 2) ℂ)
    (hlead: Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {L: Type} [Field L] [Algebra ℂ L]
    {v: Valuation L Γ} (w573381: PlaceImpl ℂ v) (x y: L) (hx: x ≠ 0) (hΦ: aeval ![x, y] Φ = 0)
    (h1: 1 < v y) (h2: v x < v y): False := by
  set de := Φ.totalDegree with hde
  set ms: Fin 2 →₀ ℕ := Finsupp.single 1 de with hms
  have hy: y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_of_ge zero_le h1
  have hL258: primrecSucc (v y) < 0 := by
    have := (w154508 w573381 one_ne_zero hy).1 (by rwa [map_one])
    rwa [map_one, w027392] at this
  have hL234: primrecSucc (v y) < primrecSucc (v x) := (w154508 w573381 hx hy).1 h2
  let t: (Fin 2 →₀ ℕ) → L := fun m => algebraMap ℂ L (Φ.coeff m)*(x^m 0*y^m 1)
  have hsum: aeval ![x, y] Φ = ∑ m ∈ Φ.support, t m := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [t, Fin.prod_univ_two]
  have hL117: ms ∈ Φ.support := MvPolynomial.mem_support_iff.2 hlead
  have hL15: ∀ m, Φ.coeff m ≠ 0 →
      t m ≠ 0 ∧ primrecSucc (v (t m)) = m 0*primrecSucc (v x)+m 1*primrecSucc (v y) := by
    intro m hm
    have hL0: algebraMap ℂ L (Φ.coeff m) ≠ 0 := (map_ne_zero _).2 hm
    have h0: primrecSucc (v (algebraMap ℂ L (Φ.coeff m))) = 0 := w573381.2 (Φ.coeff m)
    have hxy: x^m 0*y^m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine ⟨mul_ne_zero hL0 hxy, ?_⟩
    rw [w386093 w573381 hL0 hxy, w386093 w573381 (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      w256187 w573381 hx, w256187 w573381 hy, h0, zero_add]
  obtain ⟨hL83, hto⟩ := hL15 ms (MvPolynomial.mem_support_iff.1 hL117)
  have hlt: v (∑ m ∈ Φ.support.erase ms, t m) < v (t ms) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff v).2 hL83)
    intro m hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at hm
    obtain ⟨hmn, hmo⟩ := hL15 m hm.2
    rw [w154508 w573381 hmn hL83, hto, hmo]
    have hL192: m 0+m 1 ≤ de := by
      have := le_totalDegree (MvPolynomial.mem_support_iff.2 hm.2)
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    have hL251: ((m 0: ℕ): ℤ)+(m 1: ℕ) ≤ (de: ℤ) := by exact_mod_cast hL192
    have e1: ((ms 0: ℕ): ℤ) = 0 := by simp [ms]
    have e2: ((ms 1: ℕ): ℤ) = de := by simp [ms]
    rw [e1, e2]
    by_cases h0: m 0 = 0
    · have hL238: m 1 < de := by
        by_contra hc
        apply hm.1
        ext i
        fin_cases i <;> simp [ms] <;> omega
      have hL252: ((m 1: ℕ): ℤ) < de := by exact_mod_cast hL238
      rw [h0]
      push_cast
      nlinarith
    · have hL158: (1: ℤ) ≤ ((m 0: ℕ): ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_le_mul_of_nonneg_left hL234.le (by omega: (0: ℤ) ≤ ((m 0: ℕ): ℤ)),
        mul_nonneg (by omega: (0: ℤ) ≤ (de: ℤ)     - (m 0: ℕ) - (m 1: ℕ))
          (by omega: (0: ℤ) ≤ - primrecSucc (v y))]
  have hL25: v (aeval ![x, y] Φ) = v (t ms) := by
    rw [hsum, ← Finset.add_sum_erase _ _ hL117, Valuation.map_add_eq_of_lt_left _ hlt]
  rw [hΦ, map_zero] at hL25
  exact (Valuation.ne_zero_iff v).2 hL83 hL25.symm
theorem w002989 (Φ: MvPolynomial (Fin 2) ℂ) {L: Type} [Field L] [Algebra ℂ L]
    {v: Valuation L Γ} (w573381: PlaceImpl ℂ v) (x y: L) (hΦ: aeval ![x, y] Φ = 0) (hx: x ≠ 0)
    (hs: v x⁻¹ < 1) (hr: v (y / x) ≤ 1) :
    v (Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ): Polynomial ℂ)) < 1 := by
  set de := Φ.totalDegree with hde
  set r := y / x with w350856
  have hy: y = r*x := by rw [w350856]; field_simp
  set T: (Fin 2 →₀ ℕ) → L :=
    fun m => algebraMap ℂ L (Φ.coeff m)*r^(m 1)*x⁻¹^(de - (m 0+m 1)) with hT
  have hL7: ∀ m ∈ Φ.support, m 0+m 1 ≤ de := by
    intro m hm
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hsum: x^de * ∑ m ∈ Φ.support, T m = 0 := by
    rw [← hΦ]
    conv_rhs => rw [Φ.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hL7 m hm
    obtain ⟨k, hk⟩ : ∃ k, de = m 0+m 1+k := ⟨de - (m 0+m 1), by omega⟩
    rw [hk, show m 0+m 1+k - (m 0+m 1) = k by omega, hy, mul_pow, inv_pow]
    field_simp
    ring
  have hL165: ∑ m ∈ Φ.support, T m = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hx)
  have htop: Polynomial.aeval r
      (aeval ![1, Polynomial.X] (homogeneousComponent de Φ): Polynomial ℂ) =
      ∑ m ∈ Φ.support with m.degree = de, T m := by
    rw [homogeneousComponent_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hL63: m 0+m 1 = de := by
      have := (Finset.mem_filter.1 hm).2
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, hL63, Nat.sub_self, pow_zero, mul_one]
    simp
  have hL180: v (∑ m ∈ Φ.support with ¬ m.degree = de, T m) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro m hm
    obtain ⟨hm1, hL63⟩ := Finset.mem_filter.1 hm
    have hlt: m 0+m 1 < de := by
      have h := hL7 m hm1
      have: m.degree = m 0+m 1 := by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    simp only [hT, map_mul, map_pow]
    have h1: v (algebraMap ℂ L (Φ.coeff m))*v r^(m 1) ≤ 1 :=
      mul_le_one' (w798222 w573381 _) (pow_le_one' hr _)
    have h2: v x⁻¹^(de - (m 0+m 1)) < 1 := pow_lt_one' hs (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hsplit := Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m.degree = de) T
  rw [hL165, ← htop] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit, Valuation.map_neg]
  exact hL180
theorem w638537 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (Φ: MvPolynomial (Fin 2) ℂ) {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (hP: v932501 n c f Φ L x y) {v: Valuation L Γ} (w573381: PlaceImpl ℂ v) (hx: 1 < v x) :
    ∀ j, v (natDegreeNeEval c 1 x y j) = v x := by
  have hΦ := hP.field.2.2.2.1
  have hx0: x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxo: primrecSucc (v x) < 0 :=
    lt_of_not_ge fun h => (not_le.2 hx) ((w742593 w573381 hx0).2 h)
  have hs: v x⁻¹ < 1 := (w959010 w573381 (inv_ne_zero hx0)).2 (by
    rw [w001160 w573381 hx0]
    omega)
  have hyx: v y ≤ v x := by
    by_contra h
    push Not at h
    exact w037217 Φ (w784063 n c f Φ x y hP) w573381 x y hx0 hΦ (lt_trans hx h) h
  have hr: v (y / x) ≤ 1 := by
    by_cases hy0: y = 0
    · simp [hy0]
    rw [div_eq_mul_inv, w742593 w573381 (mul_ne_zero hy0 (inv_ne_zero hx0)),
      w386093 w573381 hy0 (inv_ne_zero hx0), w001160 w573381 hx0]
    have := (w461924 w573381 hy0 hx0).1 hyx
    omega
  intro j
  have htop := w002989 Φ w573381 x y hΦ hx0 hs hr
  obtain ⟨A, B, hAB⟩ := (hP.inf _ rfl).2.2 j
  have he := congrArg (Polynomial.aeval (y / x)) hAB
  simp only [map_add, map_mul, map_one] at he
  have hl: Polynomial.aeval (y / x) (natDegreeNeEval c (0: Polynomial ℂ) 1 Polynomial.X j) =
      (c j 1: L)+(c j 2: L)*(y / x) := by
    simp [natDegreeNeEval]
  rw [hl] at he
  set l := (c j 1: L)+(c j 2: L)*(y / x) with w004168
  have hA := w011801 w573381 A hr
  have hB := w011801 w573381 B hr
  have h1: v (Polynomial.aeval (y / x) A*Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ): Polynomial ℂ)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hA) htop
  have h2: v (Polynomial.aeval (y / x) B*l) = 1 := by
    have: Polynomial.aeval (y / x) B*l = 1 + -(Polynomial.aeval (y / x) A *
        Polynomial.aeval (y / x)
          (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ): Polynomial ℂ)) := by
      rw [← he]
      ring
    rw [this, Valuation.map_add_eq_of_lt_left, map_one]
    rw [Valuation.map_neg, map_one]
    exact h1
  have hL182: v l ≤ 1 := by
    rw [w004168]
    apply Valuation.map_add_le v (w609467 w573381 _)
    rw [map_mul]
    exact mul_le_one' (w609467 w573381 _) hr
  have hlv: v l = 1 := by
    refine le_antisymm hL182 ?_
    rw [map_mul] at h2
    calc (1: Γ) = v (Polynomial.aeval (y / x) B)*v l := h2.symm
      _ ≤ v l := mul_le_of_le_one_left' hB
  have hL32: natDegreeNeEval c 1 x y j = x*(l+(c j 0: L)*x⁻¹) := by
    simp only [natDegreeNeEval, w004168]
    field_simp
    ring
  rw [hL32, map_mul, Valuation.map_add_eq_of_lt_left, hlv, mul_one]
  rw [hlv, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (w609467 w573381 _)) hs
theorem w864379 {A: Type} [CommRing A] (φ: MvPolynomial (Fin 2) ℂ →+* A)
    (f: Polynomial ℤ) :
    φ (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) f) = Polynomial.aeval (φ (X 0)) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom (X 0) f).symm
theorem w816375 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (Φ: MvPolynomial (Fin 2) ℂ) {L: Type} [Field L] [Algebra ℂ L] (x y: L)
    (hP: v932501 n c f Φ L x y) (v: Valuation L Γ) (w573381: w222568 v) (hx: v x ≤ 1) :
    (∀ i, v (natDegreeNeEval c 1 x y i) ≤ 1) ∧ (∃ j, v (natDegreeNeEval c 1 x y j) = 1) ∧
      (∀ i, v (natDegreeNeEval c 1 x y i) < 1 → v (Polynomial.aeval x f) < 1) := by
  have hL12: PlaceImpl ℂ v := w573381.1
  have hx0: x ≠ 0 := fun h => hP.field.2.1 (h ▸ isAlgebraic_zero)
  have hy: v y ≤ 1 := by
    by_contra hy
    replace hy := not_le.1 hy
    exact w037217 Φ (w784063 n c f Φ x y hP) hL12 x y hx0 hP.field.2.2.2.1 hy
      (lt_of_le_of_lt hx hy)
  have hle: ∀ i, v (natDegreeNeEval c 1 x y i) ≤ 1 := by
    intro i
    unfold natDegreeNeEval
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [mul_one]; exact w609467 hL12 _
    · rw [map_mul]; exact mul_le_one' (w609467 hL12 _) hx
    · rw [map_mul]; exact mul_le_one' (w609467 hL12 _) hy
  obtain ⟨x0, hL2, hE⟩ := w658548 hP.field.1 v w573381 x y hx hy
  have hL32: ∀ i, v (natDegreeNeEval c 1 x y i) < 1 ↔ natDegreeNeEval c 1 x0 hL2 i = 0 := by
    intro i
    have h := hE (C (c i 0: ℂ)+C (c i 1: ℂ)*X 0+C (c i 2: ℂ)*X 1)
    simpa [natDegreeNeEval] using h
  have hL49: eval ![x0, hL2] Φ = 0 := by
    have h := (hE Φ).1
    rw [hP.field.2.2.2.1, map_zero] at h
    exact h zero_lt_one
  have hL207: aeval ![x, y] (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := w864379 (aeval ![x, y]: MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom f
    simpa using h
  have hfC: eval ![x0, hL2] (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x0 f := by
    have h := w864379 (eval ![x0, hL2]) f
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := w185619 c hP.gEqInl ℂ x0 hL2
    exact ⟨j, le_antisymm (hle j) (not_lt.1 fun h => hj ((hL32 j).1 h))⟩
  · intro i hi
    have h0: Polynomial.aeval x0 f = 0 := hP.cover.2 x0 hL2 hL49 (Or.inr ⟨i, (hL32 i).1 hi⟩)
    have h := (hE (Polynomial.aeval (X 0: MvPolynomial (Fin 2) ℂ) f)).2
    rw [hfC, hL207] at h
    exact h h0
theorem w010157 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y) (T: Finset (Valuation L Γ))
    (hT: ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) :
    (∀ v, w222568 v → ∀ i, 1 ≤ valuationIdentity v (natDegreeNeEval c 1 x y) i →
      v ∈ T ∧ valuationIdentity v (natDegreeNeEval c 1 x y) i = primrecSucc (v (natDegreeNeEval c 1 x y i))) ∧
    (¬ w985607 ℂ (natDegreeNeEval c 1 x y) (fun _ e => e = 0 ∨ 7 ≤ e) →
      ∃ v ∈ T, ∃ i, 1 ≤ primrecSucc (v (natDegreeNeEval c 1 x y i)) ∧ primrecSucc (v (natDegreeNeEval c 1 x y i)) ≤ 6) ∧
    ∃ i j, Transcendental ℂ (natDegreeNeEval c 1 x y i / natDegreeNeEval c 1 x y j) := by
  have hL61 := hP.field
  have hx0: x ≠ 0 := fun h => hL61.2.1 (h ▸ isAlgebraic_zero)
  have hL0: ∀ i, natDegreeNeEval c 1 x y i ≠ 0 := hL61.2.2.2.2.2.1
  have hnA: ∀ v: Valuation L Γ, ∃ j, maxCoordinateValuation v (natDegreeNeEval c 1 x y) = v (natDegreeNeEval c 1 x y j) := by
    intro v
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (natDegreeNeEval c 1 x y i))
    exact ⟨j, hj⟩
  have hL160: ∀ v: Valuation L Γ, PlaceImpl ℂ v → ∀ i, 1 < v x → valuationIdentity v (natDegreeNeEval c 1 x y) i = 0 := by
    intro v w573381 i hx
    have h := w638537 n c f Φ x y hP w573381 hx
    obtain ⟨j, hj⟩ := hnA v
    unfold valuationIdentity
    rw [hj, h i, h j, sub_self]
  have hL64: ∀ v: Valuation L Γ, (∀ i, v (natDegreeNeEval c 1 x y i) ≤ 1) →
      (∃ j, v (natDegreeNeEval c 1 x y j) = 1) → maxCoordinateValuation v (natDegreeNeEval c 1 x y) = 1 := by
    intro v hle ⟨j, hj⟩
    refine le_antisymm (Finset.sup_le fun i _ => hle i) ?_
    rw [← hj]
    exact Finset.le_sup (f := fun i => v (natDegreeNeEval c 1 x y i)) (Finset.mem_univ j)
  have hfo: ∀ v, w222568 v → v x ≤ 1 → ∀ i,
      valuationIdentity v (natDegreeNeEval c 1 x y) i = primrecSucc (v (natDegreeNeEval c 1 x y i)) ∧ 0 ≤ primrecSucc (v (natDegreeNeEval c 1 x y i)) ∧
        (1 ≤ primrecSucc (v (natDegreeNeEval c 1 x y i)) → v ∈ T) := by
    intro v w573381 hx i
    obtain ⟨hle, hj, hf⟩ := w816375 n c f Φ x y hP v w573381 hx
    refine ⟨?_, (w742593 w573381.1 (hL0 i)).1 (hle i), fun h1 =>
      (hT v).2 ⟨w573381, hf i ((w959010 w573381.1 (hL0 i)).2 (by omega))⟩⟩
    unfold valuationIdentity
    rw [hL64 v hle hj, w027392, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v w573381 i hi
    by_cases hx: v x ≤ 1
    · obtain ⟨h1, -, h3⟩ := hfo v w573381 hx i
      exact ⟨h3 (by omega), h1⟩
    · have := hL160 v w573381.1 i (not_le.1 hx)
      omega
  · intro hW
    simp only [w985607, not_forall, not_or, not_le] at hW
    obtain ⟨v, w573381, ht, i, w802658, w864199⟩ := hW
    have hnp: w222568 v := ⟨w573381, ht⟩
    by_cases hx: v x ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hfo v hnp hx i
      rw [h1] at w802658 w864199
      exact ⟨v, h3 (by omega), i, by omega, by omega⟩
    · have := hL160 v w573381 i (not_le.1 hx)
      omega
  · by_contra hno
    simp only [not_exists] at hno
    have ha: ∀ i, ∃ a: ℂ, natDegreeNeEval c 1 x y i = algebraMap ℂ L a*natDegreeNeEval c 1 x y 0 := by
      intro i
      have hL233: IsAlgebraic ℂ (natDegreeNeEval c 1 x y i / natDegreeNeEval c 1 x y 0) := by
        have h := hno i 0
        unfold Transcendental at h
        exact not_not.1 h
      obtain ⟨a, ha⟩ := hL61.1.2 _ hL233
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ (hL0 0)]⟩
    choose a ha using ha
    obtain ⟨q, hq⟩ := w658804 c hP.gEqInl x y _ (hL0 0) a ha
    exact hL61.2.1 (hq ▸ isAlgebraic_algebraMap q)
theorem w626275 {L: Type} [Field L] [Algebra ℂ L] (O: ValuationSubring L)
    (hO: ∀ c: ℂ, algebraMap ℂ L c ∈ O) (q: Polynomial ℂ) {x: L} (hx: x ∈ O) :
    Polynomial.aeval x q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hO c) (pow_mem hx n)
theorem w784490 {L: Type} [Field L] (O: ValuationSubring L) {x: L}
    (hx: x^2 ∈ O): x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0: x = 0
    · rw [h0]; exact zero_mem O
    · have: x = x^2*x⁻¹ := by field_simp
      rw [this]; exact mul_mem hx h
theorem w872040 {L: Type} [Field L] (O: ValuationSubring L) {x: L} (hx: x ∈ O)
    (hx' : x⁻¹ ∉ O): O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  rw [map_inv₀] at hx'
  refine lt_of_le_of_ne hx fun h => hx' ?_
  rw [h, inv_one]
theorem w846490 {L: Type} [Field L] (O: ValuationSubring L) {x: L} (hx0: x ≠ 0)
    (hx: x ∈ O) (hx' : x⁻¹ ∈ O): O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  have h1: (1: O.ValueGroup) = O.valuation x⁻¹*O.valuation x := by
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  refine le_antisymm hx ?_
  calc (1: O.ValueGroup) = O.valuation x⁻¹*O.valuation x := h1
    _ ≤ 1*O.valuation x := mul_le_mul_left hx' _
    _ = O.valuation x := one_mul _
theorem w191806 {L: Type} [Field L] [Algebra ℂ L] (p: Polynomial ℂ)
    (hL7: p.natDegree = 3) (x: L) :
    Polynomial.aeval x p = algebraMap ℂ L (p.coeff 0)+algebraMap ℂ L (p.coeff 1)*x +
      algebraMap ℂ L (p.coeff 2)*x^2+algebraMap ℂ L (p.coeff 3)*x^3 ∧
    Polynomial.aeval x (Polynomial.derivative p) = algebraMap ℂ L (p.coeff 1) +
      2*algebraMap ℂ L (p.coeff 2)*x+3*algebraMap ℂ L (p.coeff 3)*x^2 := by
  have hp: p = ∑ i ∈ Finset.range 4, Polynomial.C (p.coeff i)*Polynomial.X^i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hL7]
  constructor
  · conv_lhs => rw [hp]
    simp [Finset.sum_range_succ]
  · conv_lhs => rw [hp]
    have h2: (algebraMap ℂ L) 2 = 2 := map_ofNat _ 2
    simp [Finset.sum_range_succ]
    linear_combination (x^2*algebraMap ℂ L (p.coeff 3))*h2
theorem w407369 {L: Type} [Field L] [Algebra ℂ L] (p: Polynomial ℂ) (t z: L)
    (hp: Squarefree p) (hL7: p.natDegree = 3) (hz: z ≠ 0)
    (hL27: z^2 = Polynomial.aeval t p)
    (hK: (2*z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t)
    (O: ValuationSubring L) (hO: ∀ c: ℂ, algebraMap ℂ L c ∈ O) :
    ∃ c ∈ O, ∃ u ∈ O, z⁻¹ • KaehlerDifferential.D ℂ L t = c • KaehlerDifferential.D ℂ L u := by
  have hmem: ∀ x, x ∈ O ↔ O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff x).symm
  have: CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h2: (2: L) ∈ O := by have h := hO 2; rwa [map_ofNat] at h
  have hL231: (2: L) ≠ 0 := two_ne_zero
  set P' := Polynomial.aeval t (Polynomial.derivative p) with hP'
  by_cases ht: t ∈ O
  · have hL129: z ∈ O := w784490 O (hL27 ▸ w626275 O hO p ht)
    by_cases hzi: z⁻¹ ∈ O
    · exact ⟨z⁻¹, hzi, t, ht, rfl⟩
    have hL204 := w872040 O hL129 hzi
    obtain ⟨a, b, hab⟩ : IsCoprime p (Polynomial.derivative p) :=
      PerfectField.separable_iff_squarefree.mpr hp
    have hL40 := congrArg (Polynomial.aeval t) hab
    simp only [map_add, map_mul, map_one] at hL40
    rw [← hL27, ← hP'] at hL40
    have ha := (hmem _).1 (w626275 O hO a ht)
    have hb := (hmem _).1 (w626275 O hO b ht)
    have hL188 := (hmem _).1 (w626275 O hO (Polynomial.derivative p) ht)
    have hv1: O.valuation P' = 1 := by
      by_contra hL0
      have hlt: O.valuation P' < 1 := lt_of_le_of_ne hL188 hL0
      have h1: O.valuation (Polynomial.aeval t a*z^2) < 1 := by
        rw [map_mul, map_pow]
        calc _ ≤ 1*O.valuation z^2 := mul_le_mul_left ha _
          _ < 1 := by rw [one_mul]; exact pow_lt_one' hL204 two_ne_zero
      have h2: O.valuation (Polynomial.aeval t b*P') < 1 := by
        rw [map_mul]
        calc _ ≤ 1*O.valuation P' := mul_le_mul_left hb _
          _ < 1 := by rw [one_mul]; exact hlt
      have := O.valuation.map_add_lt h1 h2
      rw [hL40, map_one] at this
      exact lt_irrefl _ this
    have hL257: P' ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine ⟨2*P'⁻¹, mul_mem h2 ?_, z, hL129, ?_⟩
    · rw [hmem, map_inv₀, hv1, inv_one]
    · have e: (2*P'⁻¹) • KaehlerDifferential.D ℂ L z =
          (z⁻¹*P'⁻¹) • ((2*z) • KaehlerDifferential.D ℂ L z) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, hK, smul_smul]; congr 1; field_simp
  ·
    have hti: t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    have hL4: t ≠ 0 := by rintro rfl; exact ht (zero_mem O)
    have hvs: O.valuation t⁻¹ < 1 := w872040 O hti (by rwa [inv_inv])
    have hp0: p ≠ 0 := by rintro rfl; simp at hL7
    have hc3: p.coeff 3 ≠ 0 := by
      rw [← hL7]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨hL65, w100907⟩ := w191806 (L := L) p hL7 t
    set a0 := algebraMap ℂ L (p.coeff 0)
    set a1 := algebraMap ℂ L (p.coeff 1)
    set a2 := algebraMap ℂ L (p.coeff 2)
    set a3 := algebraMap ℂ L (p.coeff 3) with w773225
    set s := t⁻¹ with hs
    have hL70: O.valuation a3 = 1 := by
      refine w846490 O ?_ (hO _) ?_
      · rw [w773225]; exact (map_ne_zero _).mpr hc3
      · rw [w773225, ← map_inv₀]; exact hO _
    have hL148: ∀ w ∈ O, O.valuation (s*w) < 1 := by
      intro w hw
      rw [map_mul, mul_comm]
      calc _ ≤ 1*O.valuation s := mul_le_mul_left ((hmem _).1 hw) _
        _ < 1 := by rw [one_mul]; exact hvs
    have hi: ∀ i, algebraMap ℂ L (p.coeff i) ∈ O := fun i => hO _
    set A := a3+s*(a2+s*(a1+s*a0)) with hA
    set B := -a3+s*(s*(a1+s*(2*a0))) with hB
    have hL79: O.valuation A = 1 := by
      rw [hA, O.valuation.map_add_eq_of_lt_left, hL70]
      rw [hL70]; refine hL148 _ (add_mem (hi 2) (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (hi 0)))))
    have hL22: O.valuation B = 1 := by
      rw [hB, O.valuation.map_add_eq_of_lt_left, O.valuation.map_neg, hL70]
      rw [O.valuation.map_neg, hL70]; refine hL148 _ (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (mul_mem h2 (hi 0)))))
    have hL45: A ≠ 0 := by intro h; rw [h, map_zero] at hL79; exact zero_ne_one hL79
    have hB0: B ≠ 0 := by intro h; rw [h, map_zero] at hL22; exact zero_ne_one hL22
    have hL241: A⁻¹ ∈ O := by rw [hmem, map_inv₀, hL79, inv_one]
    have hBi: B⁻¹ ∈ O := by rw [hmem, map_inv₀, hL22, inv_one]
    have hL89: z^2 = t^3*A := by
      rw [hL27, hL65, hA, hs]; field_simp; ring
    have hQ: 2*z^2 - t*P' = t^3*B := by
      rw [hL27, hL65, hP', w100907, hB, hs]; field_simp; ring
    have hu: t*z⁻¹ ∈ O := by
      apply w784490
      have: (t*z⁻¹)^2 = s*A⁻¹ := by
        rw [hs, mul_pow, inv_pow, hL89]; field_simp
      rw [this]; exact mul_mem hti hL241
    refine ⟨2*A*B⁻¹, mul_mem (mul_mem h2 (add_mem (hi 3) (mul_mem hti
      (add_mem (hi 2) (mul_mem hti (add_mem (hi 1) (mul_mem hti (hi 0)))))))) hBi,
      t*z⁻¹, hu, ?_⟩
    have hDz: KaehlerDifferential.D ℂ L z = ((2*z)⁻¹*P') • KaehlerDifferential.D ℂ L t := by
      rw [← smul_smul, ← hK, smul_smul, inv_mul_cancel₀ (mul_ne_zero hL231 hz), one_smul]
    rw [Derivation.leibniz, Derivation.leibniz_inv, hDz, smul_smul, smul_smul, ← add_smul,
      smul_smul]
    congr 1
    have htP: t*P' = 2*(t^3*A) - t^3*B := by rw [← hQ, hL89]; ring
    have hw: z*z⁻¹ = 1 := mul_inv_cancel₀ hz
    have hL235: B*B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have key: 2*A*B⁻¹*(z⁻¹ - t*P' * z⁻¹^3 / 2) = z⁻¹ := by
      linear_combination (-A*B⁻¹*z⁻¹^3)*htP+(2*A*B⁻¹*z⁻¹^3 - z⁻¹^3)*hL89 +
        (t^3*A*z⁻¹^3)*hL235+(1 - 2*A*B⁻¹)*z⁻¹*(z*z⁻¹+1)*hw
    linear_combination -key
theorem w740034 {L: Type} [Field L] [Algebra ℂ L] {p: Polynomial ℂ} {t z: L}
    (hD: TranscendentalAevalCondition p t z): IsCurveFunctionField ℂ L := by
  refine ⟨⟨t, hD.1, FiniteDimensional.of_finrank_pos (by rw [hD.2.2.2]; norm_num)⟩, fun x hx => ?_⟩
  have: FiniteDimensional ℂ ℂ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen ℂ x)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hc, IntermediateField.AdjoinSimple.algebraMap_gen]
theorem w809499 {L: Type} [Field L] [Algebra ℂ L] (p: Polynomial ℂ) (t z: L)
    (hp: Squarefree p) (hL7: p.natDegree = 3) (hD: TranscendentalAevalCondition p t z) :
    z⁻¹ • KaehlerDifferential.D ℂ L t ∈ regularDifferentials ℂ L ∧ z⁻¹ • KaehlerDifferential.D ℂ L t ≠ 0 := by
  have hp0: p ≠ 0 := by rintro rfl; simp at hL7
  have hz: z ≠ 0 := by
    rintro rfl
    apply hD.1
    exact ⟨p, hp0, by rw [← hD.2.2.1]; ring⟩
  have hK: (2*z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t := by
    rw [← Derivation.map_aeval, ← hD.2.2.1, Derivation.leibniz_pow, mul_smul, two_smul,
      two_smul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [regularDifferentials, Submodule.mem_iInf]
    intro O
    rw [Submodule.mem_iInf]
    intro hO
    apply Submodule.subset_span
    obtain ⟨c, hc, u, hu, h⟩ := w407369 p t z hp hL7 hz hD.2.2.1 hK O hO
    exact ⟨c, hc, u, hu, h⟩
  · obtain ⟨E, hE⟩ := (w168510 (w740034 hD) t hD.1).1
    intro h0
    have := congrArg E.liftKaehlerDifferential h0
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hE, map_zero, smul_eq_mul,
      mul_one] at this
    exact hz (inv_eq_zero.mp this)
def w499056 (k: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), k)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w279700 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) :
    γ = w499056 (-primrecSucc γ) := by
  unfold logLeNatAbs at hl
  unfold primrecSucc w499056
  rw [dif_neg h0] at hl ⊢
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  rw [neg_neg, ← hl]
  simp
theorem w576124 (k l: ℤ): w499056 k ≤ w499056 l ↔ k ≤ l := by
  unfold w499056
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp
theorem w789202 (k l: ℤ) :
    w499056 k*w499056 l = w499056 (k+l) := by
  unfold w499056
  rw [← WithZero.coe_mul, ← ofAdd_add]
  show ((Multiplicative.ofAdd (toLex ((0: ℝ)+0, k+l)): Multiplicative (ℝ ×ₗ ℤ)): Γ) =
    _
  rw [zero_add]
theorem w150157: w499056 0 = 1 := rfl
theorem w655342 (k l: ℤ) (h: w499056 k = w499056 l): k = l :=
  le_antisymm ((w576124 k l).1 h.le) ((w576124 l k).1 h.ge)
theorem w520692 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y) (T: Finset (Valuation L Γ))
    (hT: ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) (hg: 2 ≤ functionFieldGenus ℂ L) :
    2*(Φ.totalDegree: ℤ) < ∑ v ∈ T, (primrecSucc (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hx := hP.field.2.1
  have hD0 := w168510 hL x hx
  obtain ⟨E, hE⟩ := hD0.1
  have hD := hD0.2 E hE
  have hg' : 2 ≤ finrank ℂ (regularDifferentials ℂ L) := hg
  obtain ⟨hL31, h1⟩ : ∃ hL31: regularDifferentials ℂ L, hL31 ≠ 0 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℂ) (0: regularDifferentials ℂ L) (fun w => ⟨0, by simp [h w]⟩)
    omega
  obtain ⟨hL43, h2⟩ : ∃ hL43: regularDifferentials ℂ L, ∀ c: ℂ, c • hL31 ≠ hL43 := by
    by_contra h
    push Not at h
    have := finrank_le_one hL31 h
    omega
  set w143137 := E.liftKaehlerDifferential (hL31: Ω[L⁄ℂ]) with hφ1
  set w864767 := E.liftKaehlerDifferential (hL43: Ω[L⁄ℂ]) with hφ2
  have e1: (hL31: Ω[L⁄ℂ]) = w143137 • KaehlerDifferential.D ℂ L x := hD.1 hL31
  have e2: (hL43: Ω[L⁄ℂ]) = w864767 • KaehlerDifferential.D ℂ L x := hD.1 hL43
  have hL74: w143137 ≠ 0 := by
    intro h
    apply h1
    ext1
    rw [e1, h, zero_smul]
    simp
  have hL72: w864767 ≠ 0 := by
    intro h
    apply h2 0
    ext1
    rw [e2, h, zero_smul]
    simp
  set ψ := w864767 / w143137 with hψ
  have hL48: ψ ≠ 0 := div_ne_zero hL72 hL74
  have hL143: w143137*ψ = w864767 := by
    rw [hψ]
    field_simp
  have hL190: ∀ c: ℂ, algebraMap ℂ L c ≠ ψ := by
    intro c hc
    apply h2 c
    ext1
    rw [Submodule.coe_smul, e1, e2, ← hL143, ← hc, mul_comm, mul_smul, algebraMap_smul]
  have ht: Transcendental ℂ ψ⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 ψ (by simpa using halg.inv)
    exact hL190 c hc
  have hA := w584860 hL ψ⁻¹ ht 0
  have := hA.1
  obtain ⟨T', hT', hsum⟩ := hA.2
  have hpos: 0 < finrank ℂ⟮ψ⁻¹⟯ L := Module.finrank_pos
  have hL0: ∑ v ∈ T', (primrecSucc (v (ψ⁻¹ - algebraMap ℂ L 0))).toNat ≠ 0 := by
    rw [hsum]
    omega
  obtain ⟨v0, w978547, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL0
  obtain ⟨hN, hlt⟩ := (hT' v0).1 w978547
  rw [map_zero, sub_zero] at hlt
  have hG := w523659 n c f Φ x y hP E hE T hT w143137 hL74 {v0}
    (fun v => if v = v0 then 1 else 0) (by simpa using hN) (fun v w573381 => by simp at w573381; simp [w573381]) ?_
  · simp only [Finset.sum_singleton, ite_true] at hG
    omega
  intro v w573381 π hπ
  by_cases hL159: v = v0
  · subst hL159
    simp only [ite_true, zpow_one, map_mul]
    have hL86: v w864767 ≤ v (E π) := hD.2 _ hL43.2 v w573381 π hπ
    have hL46: E π ≠ 0 := by
      intro h
      rw [h, map_zero] at hL86
      exact hL72 ((Valuation.zero_iff v).1 (le_antisymm hL86 zero_le))
    have hL203: π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      simp [primrecSucc] at hπ
    have r: ∀ g: L, g ≠ 0 → v g = w499056 (-primrecSucc (v g)) := fun g hg =>
      w279700 _ ((Valuation.ne_zero_iff v).2 hg) (hN.1.1 g)
    have m1: v w143137*v ψ = v w864767 := by rw [← map_mul, hL143]
    have hL156: v ψ⁻¹*v ψ = 1 := by rw [← map_mul, inv_mul_cancel₀ hL48, map_one]
    rw [r w143137 hL74, r ψ hL48, r w864767 hL72, w789202] at m1
    rw [r ψ⁻¹ (inv_ne_zero hL48), r ψ hL48, w789202, ← w150157] at hL156
    rw [r ψ⁻¹ (inv_ne_zero hL48), ← w150157, lt_iff_not_ge, w576124] at hlt
    rw [r w864767 hL72, r (E π) hL46, w576124] at hL86
    rw [r w143137 hL74, r π hL203, r (E π) hL46, hπ, w789202, w576124]
    have hL6 := w655342 _ _ m1
    have hL253 := w655342 _ _ hL156
    omega
  · simp only [hL159, ite_false, zpow_zero, one_mul]
    exact hD.2 _ hL31.2 v w573381 π hπ
theorem w688146 (a: Fin 7) (ha: a ≠ 0): 84 / v490912 a < 84 := by
  revert ha; revert a; decide
theorem w323412 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y) (T: Finset (Valuation L Γ))
    (hT: ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) (p: Polynomial ℂ) (t z: L)
    (hp: Squarefree p) (hL7: p.natDegree = 3) (hD: TranscendentalAevalCondition p t z)
    (hW: ¬ w985607 ℂ (natDegreeNeEval c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e) :
    w090178 c f Φ x y T := by
  obtain ⟨hL, hx, -⟩ := hP.field
  obtain ⟨⟨E, hE⟩, w861065⟩ := w168510 hL x hx
  obtain ⟨hL183, w378662⟩ := w861065 E hE
  obtain ⟨hω, w038838⟩ := w809499 p t z hp hL7 hD
  set ω := z⁻¹ • KaehlerDifferential.D ℂ L t with w151379
  have hφ: E.liftKaehlerDifferential ω ≠ 0 := by
    intro h0
    apply w038838
    rw [hL183 ω, h0, zero_smul]
  have hG := w523659 n c f Φ x y hP E hE T hT (E.liftKaehlerDifferential ω) hφ ∅
    (fun _ => 0) (fun v w573381 => by simp at w573381) (fun _ _ => rfl)
    (fun v w573381 π hπ => by simpa using w378662 ω hω v w573381 π hπ)
  simp only [Finset.sum_empty, add_zero] at hG
  obtain ⟨T', hT', w416322, -⟩ := w878733 n c f Φ x y hP
  have hL93: T' = T := by
    ext v; rw [hT', hT]
  subst hL93
  obtain ⟨v0, hL25, i, h1, hL11⟩ := (w010157 n c f Φ x y hP T' hT).2.1 hW
  let a0: Fin 7 := ⟨(primrecSucc (v0 (natDegreeNeEval c 1 x y i))).toNat, by omega⟩
  have ha0: a0 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [a0] at this; omega
  refine ⟨fun v => if v = v0 then (i, a0) else (0, 0), ?_, ?_⟩
  · intro v _
    by_cases w573381: v = v0
    · right; subst w573381; simp [a0]; omega
    · left; simp [w573381]
  · have hle: ∀ v ∈ T', 84 / v490912 (if v = v0 then (i, a0) else (0, 0)).2 ≤ 84 :=
      fun v _ => Nat.div_le_self 84 _
    have hlt: ∃ v ∈ T', 84 / v490912 (if v = v0 then (i, a0) else (0, 0)).2 < 84 := by
      refine ⟨v0, hL25, ?_⟩
      have e: (if v0 = v0 then (i, a0) else ((0: Fin 4), (0: Fin 7))) = (i, a0) := by simp
      rw [e]
      exact w688146 a0 ha0
    have hs := Finset.sum_lt_sum hle hlt
    have key: ∀ v ∈ T', ((84*(primrecSucc (v (Polynomial.aeval x f))).toNat: ℕ): ℤ) =
        84+84*(primrecSucc (v (Polynomial.aeval x f)) - 1) := by
      intro v w573381
      have h1 := w416322 v w573381
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz: ((∑ v ∈ T', 84*(primrecSucc (v (Polynomial.aeval x f))).toNat: ℕ): ℤ) =
        ((∑ v ∈ T', 84: ℕ): ℤ)+84 * ∑ v ∈ T', (primrecSucc (v (Polynomial.aeval x f)) - 1) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    have hs' : ((∑ v ∈ T', 84 / v490912 (if v = v0 then (i, a0) else (0, 0)).2: ℕ): ℤ) <
        ((∑ v ∈ T', 84: ℕ): ℤ) := by exact_mod_cast hs
    have goal: ((∑ v ∈ T', 84 / v490912 (if v = v0 then (i, a0) else (0, 0)).2 +
        168*Φ.totalDegree: ℕ): ℤ) <
        ((∑ v ∈ T', 84*(primrecSucc (v (Polynomial.aeval x f))).toNat: ℕ): ℤ) := by
      rw [hz]; push_cast at hs' ⊢; linarith
    exact_mod_cast goal
def w167532 (k: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), -k)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w983668 (k: ℤ): primrecSucc (w167532 k) = k := by
  simp [w167532, primrecSucc]
theorem w874113 (k: ℤ): w167532 k ≠ 0 := by
  simp [w167532]
theorem w570164 (a b: ℤ) :
    w167532 (a+b) = w167532 a*w167532 b := by
  simp only [w167532, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_rev, add_comm]
theorem w306896: w167532 0 = 1 := by
  simp [w167532]; rfl
theorem w417876 (a b: ℤ): w167532 a ≤ w167532 b ↔ b ≤ a := by
  simp only [w167532, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨by trivial, by omega⟩
theorem w944790 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0): γ = w167532 (primrecSucc γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl ⊢
  simp only [w167532, neg_neg]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_ofAdd]
  apply ofLex.injective
  ext
  · simpa using hl
  · simp
theorem w776298 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {g: L} (hg: g ≠ 0): v g = w167532 (primrecSucc (v g)) :=
  w944790 _ ((Valuation.ne_zero_iff v).mpr hg) (w573381.1 g)
theorem w012902 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {g h: L} (hg: g ≠ 0) (hh: h ≠ 0) :
    primrecSucc (v (g*h)) = primrecSucc (v g)+primrecSucc (v h) := by
  have h1 := w776298 w573381 hg
  have h2 := w776298 w573381 hh
  rw [map_mul]
  generalize primrecSucc (v g) = A at h1 ⊢
  generalize primrecSucc (v h) = B at h2 ⊢
  rw [h1, h2, ← w570164, w983668]
theorem w788511 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {g h: L} (hg: g ≠ 0) (hh: h ≠ 0): v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g) := by
  have h1 := w776298 w573381 hg
  have h2 := w776298 w573381 hh
  generalize primrecSucc (v g) = A at h1 ⊢
  generalize primrecSucc (v h) = B at h2 ⊢
  rw [h1, h2, w417876]
theorem w731552: primrecSucc (1: Γ) = 0 := by
  rw [← w306896, w983668]
theorem w580280 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {g: L} (hg: g ≠ 0): v g ≤ 1 ↔ 0 ≤ primrecSucc (v g) := by
  have := w788511 w573381 hg one_ne_zero
  rwa [map_one, w731552] at this
theorem w030117 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {g: L} (hg: g ≠ 0): v g = 1 ↔ primrecSucc (v g) = 0 := by
  constructor
  · intro h; rw [h, w731552]
  · intro h; rw [w776298 w573381 hg, h, w306896]
theorem w207698 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {q: ℂ} (hq: q ≠ 0): v (algebraMap ℂ L q) = 1 := by
  rw [w030117 w573381 (by
    intro h; apply hq; exact (algebraMap ℂ L).injective (by rw [h, map_zero]))]
  exact w573381.2 q
theorem w614448 {L: Type} [Field L] [Algebra ℂ L] {t: L} (ht: Transcendental ℂ t)
    {g: Polynomial ℂ} (hg: g ≠ 0): Polynomial.aeval t g ≠ 0 :=
  fun h => ht ⟨g, hg, h⟩
theorem w490402 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) (q: ℂ) (u: L): v (q • u) ≤ v u := by
  rw [Algebra.smul_def, map_mul]
  by_cases hq: q = 0
  · simp [hq]
  · rw [w207698 w573381 hq, one_mul]
theorem w417970 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {t: L} (hL5: v t ≤ 1) (g: Polynomial ℂ): v (Polynomial.aeval t g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  refine (w490402 w573381 _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hL5 i
theorem w978448 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {t: L} (hL5: 1 ≤ v t) (g: Polynomial ℂ) :
    v (Polynomial.aeval t g) ≤ v t^g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  refine (w490402 w573381 _ _).trans ?_
  rw [map_pow]
  exact pow_le_pow_right₀ hL5 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
theorem w115823 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {t: L} (hL5: 1 < v t) {g: Polynomial ℂ} (hg: g ≠ 0) :
    v (Polynomial.aeval t g) = v t^g.natDegree := by
  have hlead: v (Polynomial.aeval t (Polynomial.C g.leadingCoeff*Polynomial.X^g.natDegree))
      = v t^g.natDegree := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
      w207698 w573381 (Polynomial.leadingCoeff_ne_zero.mpr hg), one_mul]
  have hlt: v (Polynomial.aeval t g.eraseLead) < v t^g.natDegree := by
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (w978448 w573381 hL5.le _).trans_lt (pow_lt_pow_right₀ hL5 h)
    · rw [h, map_zero, map_zero]
      exact pow_pos (zero_lt_one.trans hL5) _
  conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
  rw [map_add, v.map_add_eq_of_lt_right (hlead ▸ hlt), hlead]
theorem w654824 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {t: L} (hL5: v t ≤ 1) {π g: Polynomial ℂ} (hπ: Irreducible π)
    (hL78: v (Polynomial.aeval t π) < 1) (hg: ¬ π ∣ g): v (Polynomial.aeval t g) = 1 := by
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hπ).mpr hg
  have h1 := congrArg (Polynomial.aeval t) huw
  simp only [map_add, map_mul, map_one] at h1
  refine le_antisymm (w417970 w573381 hL5 g) (not_lt.mp fun hlt => ?_)
  have hA: v (Polynomial.aeval t u*Polynomial.aeval t π) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t u)*v (Polynomial.aeval t π)
        ≤ 1*v (Polynomial.aeval t π) :=
          mul_le_mul_of_nonneg_right (w417970 w573381 hL5 u) zero_le'
      _ = v (Polynomial.aeval t π) := one_mul _
      _ < 1 := hL78
  have hB: v (Polynomial.aeval t w*Polynomial.aeval t g) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t w)*v (Polynomial.aeval t g)
        ≤ 1*v (Polynomial.aeval t g) :=
          mul_le_mul_of_nonneg_right (w417970 w573381 hL5 w) zero_le'
      _ = v (Polynomial.aeval t g) := one_mul _
      _ < 1 := hlt
  have := v.map_add (Polynomial.aeval t u*Polynomial.aeval t π)
    (Polynomial.aeval t w*Polynomial.aeval t g)
  rw [h1, map_one] at this
  exact absurd (this.trans_lt (max_lt hA hB)) (lt_irrefl 1)
theorem w649779 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {t: L} (hL1: Transcendental ℂ t) (hL5: v t ≤ 1) {π: Polynomial ℂ}
    (hπ: Irreducible π) (hL19: primrecSucc (v (Polynomial.aeval t π)) = 1) {g: Polynomial ℂ}
    (hg: g ≠ 0) (k: ℕ): π^k ∣ g ↔ (k: ℤ) ≤ primrecSucc (v (Polynomial.aeval t g)) := by
  have hL9: Polynomial.aeval t π ≠ 0 := w614448 hL1 hπ.ne_zero
  have hL78: v (Polynomial.aeval t π) < 1 := by
    refine lt_of_le_of_ne (w417970 w573381 hL5 π) fun h => ?_
    rw [w030117 w573381 hL9] at h
    omega
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.cast_zero, true_iff]
    exact (w580280 w573381 (w614448 hL1 hg)).mp (w417970 w573381 hL5 g)
  | succ k ih =>
    constructor
    · rintro ⟨q, rfl⟩
      have hq: π^k*q ≠ 0 := by
        intro h0; apply hg; rw [pow_succ, mul_assoc, mul_comm π, ← mul_assoc, h0, zero_mul]
      have e1: π^(k+1)*q = π*(π^k*q) := by ring
      rw [e1, map_mul, w012902 w573381 hL9 (w614448 hL1 hq), hL19]
      have := (ih hq).mp (dvd_mul_right _ _)
      push_cast; omega
    · intro hk
      have hL69: π ∣ g := by
        by_contra hn
        have := (w030117 w573381 (w614448 hL1 hg)).mp (w654824 w573381 hL5 hπ hL78 hn)
        omega
      obtain ⟨g1, rfl⟩ := hL69
      have hg1: g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      rw [map_mul, w012902 w573381 hL9 (w614448 hL1 hg1), hL19] at hk
      have := (ih hg1).mpr (by push_cast at hk ⊢; omega)
      rw [pow_succ, mul_comm (π^k) π]
      exact mul_dvd_mul_left π this
theorem w589275 (k: ℤ) (n: ℕ): w167532 k^n = w167532 (n*k) := by
  induction n with
  | zero => simp [w306896]
  | succ n ih => rw [pow_succ, ih, ← w570164]; push_cast; ring_nf
theorem w271512 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ}
    (w573381: PlaceImpl ℂ v) {t: L} (hL5: 1 < v t) (hL15: primrecSucc (v t) = -1) {g: Polynomial ℂ}
    (hg: g ≠ 0): primrecSucc (v (Polynomial.aeval t g)) = -(g.natDegree: ℤ) := by
  have hL4: t ≠ 0 := by
    rintro rfl
    rw [map_zero] at hL5
    exact not_lt.mpr zero_le' hL5
  rw [w115823 w573381 hL5 hg, w776298 w573381 hL4, hL15, w589275, w983668]
  ring
theorem w300792 {L: Type} [Field L] [Algebra ℂ L] {t x: L} (hx: Transcendental ℂ x)
    (ht: ℂ⟮t⟯ = ⊤): Transcendental ℂ t := by
  intro halg
  have h1 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hxm: x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  exact hx (IntermediateField.isAlgebraic_iff.mp (h1.isAlgebraic ⟨x, hxm⟩))
theorem w653974 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    {g: L} (hg: g ≠ 0): v g < 1 ↔ 1 ≤ primrecSucc (v g) := by
  have h := w788511 w573381 one_ne_zero hg
  rw [map_one, w731552] at h
  constructor
  · intro hlt
    have := mt h.mpr (not_le.mpr hlt)
    omega
  · intro h1
    exact not_le.mp fun hle => by have := h.mp hle; omega
theorem w679890 {L: Type} [Field L] [Algebra ℂ L] {t x: L} (ht: ℂ⟮t⟯ = ⊤)
    (E: Derivation ℂ L L) (hE: E x = 1): E t ≠ 0 := by
  intro h0
  have hx: x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  have hz: ∀ p: Polynomial ℂ, E (Polynomial.aeval t p) = 0 := by
    intro p; rw [Derivation.map_aeval, h0, smul_zero]
  have h1: E x = 0 := by rw [hrs, Derivation.leibniz_div, hz, hz]; simp
  rw [hE] at h1
  exact one_ne_zero h1
theorem w340211 {L: Type} [Field L] [Algebra ℂ L] {t: L} (hL1: Transcendental ℂ t)
    (ht: ℂ⟮t⟯ = ⊤) (ℓ: Fin 4 → L) (hℓ: ∀ i, ℓ i ≠ 0) :
    ∃ (U: Fin 4 → Polynomial ℂ) (h: L), h ≠ 0 ∧ (∀ i, ℓ i = h*Polynomial.aeval t (U i)) ∧
      ∀ π: Polynomial ℂ, Irreducible π → ∃ i, ¬ π ∣ U i := by
  classical
  have hmem: ∀ i, ∃ r s: Polynomial ℂ,
      ℓ i = Polynomial.aeval t r / Polynomial.aeval t s := by
    intro i
    have: ℓ i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff ℂ (ℓ i)).mp this
  choose P Q hPQ using hmem
  have hQ: ∀ i, Polynomial.aeval t (Q i) ≠ 0 := by
    intro i h0
    apply hℓ i
    rw [hPQ i, h0, div_zero]
  set D: Polynomial ℂ := ∏ j, Q j with hD
  have hL66: Polynomial.aeval t D ≠ 0 := by
    rw [hD, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
  set U' : Fin 4 → Polynomial ℂ := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hU'
  have hL124: ∀ i, ℓ i*Polynomial.aeval t D = Polynomial.aeval t (U' i) := by
    intro i
    rw [hD, hU', map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => Polynomial.aeval t (Q j)) (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  obtain ⟨U, hUg, w721042⟩ := Finset.extract_gcd U' Finset.univ_nonempty
  set g := Finset.univ.gcd U' with hg
  have hg0: g ≠ 0 := by
    intro h0
    have := (Finset.gcd_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    have h2 := hL124 0
    rw [this, map_zero] at h2
    exact mul_ne_zero (hℓ 0) hL66 h2
  have hgt: Polynomial.aeval t g ≠ 0 := w614448 hL1 hg0
  refine ⟨U, Polynomial.aeval t g / Polynomial.aeval t D, div_ne_zero hgt hL66, ?_, ?_⟩
  · intro i
    have h2 := hL124 i
    rw [hUg i (Finset.mem_univ i), map_mul] at h2
    field_simp
    rw [h2]
  · intro π hπ
    by_contra hL51
    push_neg at hL51
    have: π ∣ Finset.univ.gcd U := Finset.dvd_gcd fun i _ => hL51 i
    rw [w721042] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)
theorem w273766 {L: Type} [Field L] [Algebra ℂ L] {v: Valuation L Γ} (w573381: PlaceImpl ℂ v)
    (ℓ: Fin 4 → L) (hℓ: ∀ i, ℓ i ≠ 0) (μ: ℤ) (hμ: ∃ j, primrecSucc (v (ℓ j)) = μ)
    (hle: ∀ j, μ ≤ primrecSucc (v (ℓ j))) (i: Fin 4): valuationIdentity v ℓ i = primrecSucc (v (ℓ i)) - μ := by
  obtain ⟨j, hj⟩ := hμ
  have hsup: maxCoordinateValuation v ℓ = v (ℓ j) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [w788511 w573381 (hℓ k) (hℓ j), hj]
      exact hle k
    · exact Finset.le_sup (f := fun k => v (ℓ k)) (Finset.mem_univ j)
  show primrecSucc (v (ℓ i)) - primrecSucc (maxCoordinateValuation v ℓ) = primrecSucc (v (ℓ i)) - μ
  rw [hsup, hj]
theorem w150946 (o: Fin 4 → ℤ): ∃ a: ℕ, 1 ≤ a ∧ a ≤ 7 ∧ (a ≤ 6 → ∃ i, o i = a) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → (a: ℤ) ≤ o i := by
  by_cases h: ∃ i, 1 ≤ o i ∧ o i ≤ 6
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, hL59⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => 1 ≤ o i ∧ o i ≤ 6) o ⟨i, by simp [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hL59
    refine ⟨(o j).toNat, by omega, by omega, fun _ => ⟨j, by omega⟩, fun k hL18 w533919 => ?_⟩
    have := hL59 k ⟨hL18, w533919⟩
    omega
  · push_neg at h
    refine ⟨7, by omega, le_refl _, fun h7 => by omega, fun i hi1 w422271 => ?_⟩
    have := h i hi1
    omega
theorem w656842 (o: Fin 4 → ℤ): ∃ p: Fin 4 × Fin 7, (p.2 = 0 ∨ o p.1 = p.2) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → p.2 ≠ 0 ∧ (p.2: ℤ) ≤ o i := by
  obtain ⟨a, w350689, w629007, hex, hle⟩ := w150946 o
  by_cases hL11: a ≤ 6
  · obtain ⟨i, hi⟩ := hex hL11
    refine ⟨(i, ⟨a, by omega⟩), Or.inr (by simpa using hi), fun k hL18 w533919 => ⟨?_, ?_⟩⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    · simpa using hle k hL18 w533919
  · refine ⟨(0, 0), Or.inl rfl, fun k hL18 w533919 => ?_⟩
    have := hle k hL18 w533919
    omega
theorem w370191 (a b: Fin 7) (ha: a ≠ 0) (hab: a ≤ b) :
    10*(7 - ((b: ℕ): ℤ))+12 ≤ 84 - ((84 / v490912 a: ℕ): ℤ) := by
  revert a b; decide
theorem w074621 {π: Polynomial ℂ} (hπ: Irreducible π): π.natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hπ)
theorem w725741 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) {t: L}
    (hL1: Transcendental ℂ t) (ht: ℂ⟮t⟯ = ⊤) (a: ℂ) :
    ∃ v: Valuation L Γ, w222568 v ∧ v t ≤ 1 ∧ v (t - algebraMap ℂ L a) < 1 ∧
      primrecSucc (v (t - algebraMap ℂ L a)) = 1 := by
  obtain ⟨-, T, hT, hsum⟩ := w584860 hL t hL1 a
  have hfr: Module.finrank ℂ⟮t⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
  rw [hfr] at hsum
  have ha0: t - algebraMap ℂ L a ≠ 0 := fun h0 =>
    hL1 ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [h0]⟩
  obtain ⟨v, w573381⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨hL8, w922674⟩ := (hT v).mp w573381
  have hL246: 1 ≤ primrecSucc (v (t - algebraMap ℂ L a)) := (w653974 hL8.1 ha0).mp w922674
  have hle: (primrecSucc (v (t - algebraMap ℂ L a))).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (primrecSucc (v (t - algebraMap ℂ L a))).toNat)
      (fun _ _ => Nat.zero_le _) w573381
  have hL5: v t ≤ 1 := by
    have e: t = (t - algebraMap ℂ L a)+algebraMap ℂ L a := by ring
    rw [e]
    refine v.map_add_le w922674.le ?_
    by_cases ha: a = 0
    · simp [ha]
    · rw [w207698 hL8.1 ha]
  exact ⟨v, hL8, hL5, w922674, by omega⟩
theorem w601034 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) {t: L}
    (hL1: Transcendental ℂ t) (ht: ℂ⟮t⟯ = ⊤) {π: Polynomial ℂ} (hπ: Irreducible π) :
    ∃ v: Valuation L Γ, w222568 v ∧ v t ≤ 1 ∧ v (Polynomial.aeval t π) < 1 ∧
      primrecSucc (v (Polynomial.aeval t π)) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root π (Polynomial.degree_pos_of_irreducible hπ).ne'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hL194: IsUnit q := (hπ.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨u, hu, w324078⟩ := Polynomial.isUnit_iff.mp hL194
  obtain ⟨v, hL8, hL5, hlt, hL15⟩ := w725741 hL hL1 ht a
  have hu0: u ≠ 0 := hu.ne_zero
  have hL41: v (Polynomial.aeval t π) = v (t - algebraMap ℂ L a) := by
    rw [hq, ← w324078, map_mul, Polynomial.aeval_C, map_mul, w207698 hL8.1 hu0, mul_one]
    simp
  exact ⟨v, hL8, hL5, hL41 ▸ hlt, hL41 ▸ hL15⟩
theorem w600155 {L: Type} [Field L] [Algebra ℂ L] (hL: IsCurveFunctionField ℂ L) {t: L}
    (hL1: Transcendental ℂ t) (ht: ℂ⟮t⟯ = ⊤) :
    ∃ w: Valuation L Γ, w222568 w ∧ 1 < w t ∧ primrecSucc (w t) = -1 ∧
      ∀ v: Valuation L Γ, w222568 v → 1 < v t → v = w := by
  have hL168: Transcendental ℂ t⁻¹ := fun h => hL1 (IsAlgebraic.inv_iff.mp h)
  obtain ⟨-, T, hT, hsum⟩ := w584860 hL t⁻¹ hL168 0
  have ht' : ℂ⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hfr: Module.finrank ℂ⟮t⁻¹⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht'
  rw [hfr] at hsum
  simp only [map_zero, sub_zero] at hT hsum
  have hL4: t ≠ 0 := by
    rintro rfl
    exact hL1 (isAlgebraic_zero)
  have hti: t⁻¹ ≠ 0 := inv_ne_zero hL4
  have hL42: ∀ v ∈ T, 1 ≤ (primrecSucc (v t⁻¹)).toNat := by
    intro v w573381
    obtain ⟨hL8, w922674⟩ := (hT v).mp w573381
    have h1 := (w653974 hL8.1 hti).mp w922674
    omega
  obtain ⟨w, hw⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have huniq: ∀ v ∈ T, v = w := by
    intro v w573381
    by_contra hL0
    have hsub: ({v, w}: Finset (Valuation L Γ)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact w573381
      · exact hw
    have := Finset.sum_le_sum_of_subset (f := fun v => (primrecSucc (v t⁻¹)).toNat) hsub
    rw [Finset.sum_pair hL0, hsum] at this
    have := hL42 v w573381
    have := hL42 w hw
    omega
  have hL37: (primrecSucc (w t⁻¹)).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (primrecSucc (v t⁻¹)).toNat) (fun _ _ => Nat.zero_le _) hw
  obtain ⟨hL21, w827890⟩ := (hT w).mp hw
  have hL201: primrecSucc (w t⁻¹) = 1 := by
    have := (w653974 hL21.1 hti).mp w827890
    omega
  have hL140: ∀ v: Valuation L Γ, PlaceImpl ℂ v → primrecSucc (v t) = -primrecSucc (v t⁻¹) := by
    intro v w573381
    have := w012902 w573381 hL4 hti
    rw [mul_inv_cancel₀ hL4, map_one, w731552] at this
    omega
  have hwt: primrecSucc (w t) = -1 := by rw [hL140 w hL21.1, hL201]
  refine ⟨w, hL21, ?_, hwt, ?_⟩
  · have := (w580280 hL21.1 hL4).not.mpr (by omega)
    exact not_le.mp this
  · intro v hL8 hvt
    apply huniq v
    rw [hT v]
    refine ⟨hL8, ?_⟩
    rw [w653974 hL8.1 hti]
    have: ¬ 0 ≤ primrecSucc (v t) := fun h => absurd ((w580280 hL8.1 hL4).mpr h) (not_le.mpr hvt)
    have := hL140 v hL8.1
    omega
theorem w759514 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (Φ: MvPolynomial (Fin 2) ℂ)
    {L: Type} [Field L] [Algebra ℂ L] (x y: L) (hP: v932501 n c f Φ L x y) (T: Finset (Valuation L Γ))
    (hT: ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) (t: L) (ht: ℂ⟮t⟯ = ⊤)
    (hL81: w262820 ℂ) :
    w090178 c f Φ x y T := by
  classical
  have hL: IsCurveFunctionField ℂ L := hP.field.1
  have hL1: Transcendental ℂ t := w300792 hP.field.2.1 ht
  obtain ⟨w, hL21, hw1, w059949, hwu⟩ := w600155 hL hL1 ht
  obtain ⟨E, w169809⟩ := (w168510 hL x hP.field.2.1).1
  obtain ⟨hL195, w122429, w788689⟩ := hP.field.2.2.2.2
  obtain ⟨U, h, w767044, hU, hcop⟩ := w340211 hL1 ht (natDegreeNeEval c 1 x y) w122429
  have hL30: ∀ i, U i ≠ 0 := fun i h0 => w122429 i (by rw [hU i, h0, map_zero, mul_zero])
  have hL170: ∑ i, U i = 0 := by
    by_contra hL0
    apply w614448 hL1 hL0
    have h2: h*Polynomial.aeval t (∑ i, U i) = 0 := by
      rw [map_sum, Finset.mul_sum, ← hL195]
      exact Finset.sum_congr rfl fun i _ => (hU i).symm
    exact (mul_eq_zero.mp h2).resolve_left w767044
  have hL205: ∀ i j, i ≠ j → U i+U j ≠ 0 := by
    intro i j hij h0
    apply w788689 i j hij
    rw [hU i, hU j, ← mul_add, ← map_add, h0, map_zero, mul_zero]
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (U i).natDegree)
  set w396367 := Finset.univ.sup (fun i => (U i).natDegree) with w223204
  have hL96: ∀ i, (U i).natDegree ≤ w396367 := fun i =>
    Finset.le_sup (f := fun i => (U i).natDegree) (Finset.mem_univ i)
  have hL191: 0 < w396367 := by
    rcases Nat.eq_zero_or_pos w396367 with h0 | h0
    · exfalso
      obtain ⟨-, -, i, j, hij⟩ := w010157 n c f Φ x y hP T hT
      have hc: ∀ k, natDegreeNeEval c 1 x y k = h*algebraMap ℂ L ((U k).coeff 0) := by
        intro k
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (show (U k).natDegree = 0 by have := hL96 k; omega)
        rw [hU k, hc, Polynomial.aeval_C, Polynomial.coeff_C_zero]
      apply hij
      rw [hc i, hc j, mul_div_mul_left _ _ w767044, ← map_div₀]
      exact isAlgebraic_algebraMap _
    · exact h0
  have hfin := fun (π: Polynomial ℂ) (hπ: Irreducible π) => w601034 hL hL1 ht hπ
  choose! vp hL57 hL55 hL84 hL222 using hfin
  have hA := fun π: Polynomial ℂ =>
    w150946 (fun i => primrecSucc (vp π (Polynomial.aeval t (U i))))
  choose hL10 w536129 w085602 w733500 w372476 using hA
  obtain ⟨aI, w083867, w609750, w288432, w168794⟩ :=
    w150946 (fun i => (w396367: ℤ) - (U i).natDegree)
  set Fs := (UniqueFactorizationMonoid.normalizedFactors (∏ i, U i)).toFinset with hFs
  have hL166: ∏ i, U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hL30 i
  have hL33: ∀ π ∈ Fs, Irreducible π := fun π hπ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have hL88: ∀ π ∈ Fs, π.Monic := by
    intro π hπ
    have := UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ)
    rw [← this]; exact Polynomial.monic_normalize (hL33 π hπ).ne_zero
  set m := ∏ π ∈ Fs, π^(7 - hL10 π) with hm
  set r := 7 - aI with hr
  have hL7: ∀ i, (U i).natDegree = w396367 ∨
      ((U i).natDegree < w396367 ∧ (U i).natDegree+7 ≤ w396367+r) := by
    intro i
    rcases (hL96 i).eq_or_lt with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases hL11: w396367 - (U i).natDegree ≤ 6
      · have := w168794 i (by omega) (by omega)
        omega
      · omega
  have hm0: m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (hL33 π hπ).ne_zero
  have hL58: ∀ i π', Irreducible π' → π' ∣ U i → π' ^ 7 ∣ U i*m := by
    intro i π' hπ' hL69
    obtain ⟨π, hL82, w979145⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hL166 hπ' (hL69.trans (Finset.dvd_prod_of_mem U (Finset.mem_univ i)))
    have hL50: π ∈ Fs := Multiset.mem_toFinset.mpr hL82
    have hirr := hL33 π hL50
    refine (pow_dvd_pow_of_dvd w979145.dvd 7).trans ?_
    have hmul := w649779 (hL57 π hirr).1 hL1 (hL55 π hirr) hirr (hL222 π hirr) (hL30 i)
    have hL18: (1: ℤ) ≤ primrecSucc (vp π (Polynomial.aeval t (U i))) := by
      have := (hmul 1).mp (by rw [pow_one]; exact w979145.symm.dvd.trans hL69)
      exact_mod_cast this
    by_cases h7: (7: ℤ) ≤ primrecSucc (vp π (Polynomial.aeval t (U i)))
    · exact Dvd.dvd.mul_right ((hmul 7).mpr (by exact_mod_cast h7)) _
    · have hale := w372476 π i hL18 (by omega)
      obtain ⟨k, hk⟩ : ∃ k: ℕ, primrecSucc (vp π (Polynomial.aeval t (U i))) = k :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h1: π^k ∣ U i := (hmul k).mpr (by omega)
      have h2: π^(7 - hL10 π) ∣ m := Finset.dvd_prod_of_mem (fun π => π^(7 - hL10 π)) hL50
      calc π^7 ∣ π^(k+(7 - hL10 π)) := pow_dvd_pow _ (by omega)
        _ = π^k*π^(7 - hL10 π) := pow_add _ _ _
        _ ∣ U i*m := mul_dvd_mul h1 h2
  have hL200 := hL81 U m w396367 r hL170 hL30 hL205 hcop hL191 ⟨i0, w802658.symm⟩ hL7 hm0 hL58
  have hdm: m.natDegree = ∑ π ∈ Fs, (7 - hL10 π)*π.natDegree := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun π hπ => (hL88 π hπ).pow _)]
    exact Finset.sum_congr rfl fun π _ => Polynomial.natDegree_pow _ _
  have hL209 := w679890 ht E w169809
  have hL4: t ≠ 0 := fun h0 => hL1 (h0 ▸ isAlgebraic_zero)
  have hG := w523659 n c f Φ x y hP E w169809 T hT (E t) hL209 {w}
    (fun v => if v = w then -2 else 0)
    (by intro v w573381; rw [Finset.mem_singleton] at w573381; rw [w573381]; exact hL21)
    (by intro v w573381; rw [Finset.mem_singleton] at w573381; simp [w573381]) (by
      intro v w573381 π hπ
      by_cases hvw: v = w
      · rw [if_pos hvw]
        subst hvw
        have hinv: v t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
        have hC' := w881530 hL v w573381 π hπ E t⁻¹ hinv.le
        have hL202: primrecSucc (v t⁻¹) = 1 := by
          have := w012902 w573381.1 hL4 (inv_ne_zero hL4)
          rw [mul_inv_cancel₀ hL4, map_one, w731552] at this
          omega
        have hL9: π ≠ 0 := by
          rintro rfl
          rw [map_zero] at hπ
          simp [primrecSucc] at hπ
        have hL54: v π = v t⁻¹ := by
          rw [w776298 w573381.1 hL9, w776298 w573381.1 (inv_ne_zero hL4), hπ, hL202]
        have hL179: t^2*t⁻¹^2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hL4, one_pow]
        have key: E t = -(t^2)*E t⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(E t))*hL179
        have hz: (v t)⁻¹^(-2: ℤ) = v t^2 := by
          rw [inv_zpow', neg_neg]; exact zpow_ofNat _ 2
        rw [key, map_mul, Valuation.map_neg, map_pow, map_mul, map_zpow₀, hL54, map_inv₀ v t, hz]
        exact mul_le_mul_right hC' _
      · simp only [if_neg hvw, zpow_zero, one_mul]
        exact w881530 hL v w573381 π hπ E t (by
          by_contra h1; push_neg at h1; exact hvw (hwu v w573381 h1)))
  rw [Finset.sum_singleton, if_pos rfl] at hG
  obtain ⟨T', hT', w310852, -⟩ := w878733 n c f Φ x y hP
  have hL227: ∀ v ∈ T, 1 ≤ primrecSucc (v (Polynomial.aeval x f)) := fun v w573381 =>
    w310852 v ((hT' v).mpr ((hT v).mp w573381))
  have hH := (w010157 n c f Φ x y hP T hT).1
  have hL77 := fun v: Valuation L Γ => w656842 (fun i => primrecSucc (v (natDegreeNeEval c 1 x y i)))
  choose cl w375063 w147230 using hL77
  have hspec: ∀ π ∈ Fs, hL10 π ≤ 6 →
      vp π ∈ T ∧ (cl (vp π)).2 ≠ 0 ∧ ((cl (vp π)).2: ℕ) ≤ hL10 π := by
    intro π hπ hL11
    have hirr := hL33 π hπ
    have w573381 := (hL57 π hirr).1
    obtain ⟨i, hi⟩ := w733500 π hL11
    have hL39: ∀ j, primrecSucc (vp π (natDegreeNeEval c 1 x y j)) =
        primrecSucc (vp π h)+primrecSucc (vp π (Polynomial.aeval t (U j))) := by
      intro j; rw [hU j, w012902 w573381 w767044 (w614448 hL1 (hL30 j))]
    have hnn: ∀ j, 0 ≤ primrecSucc (vp π (Polynomial.aeval t (U j))) := fun j =>
      (w580280 w573381 (w614448 hL1 (hL30 j))).mp (w417970 w573381 (hL55 π hirr) _)
    obtain ⟨hL87, hj0⟩ := hcop π hirr
    have hz: primrecSucc (vp π (Polynomial.aeval t (U hL87))) = 0 :=
      (w030117 w573381 (w614448 hL1 (hL30 hL87))).mp
        (w654824 w573381 (hL55 π hirr) hirr (hL84 π hirr) hj0)
    have hL95 := w273766 w573381 (natDegreeNeEval c 1 x y) w122429 (primrecSucc (vp π h))
      ⟨hL87, by rw [hL39, hz, add_zero]⟩ (fun j => by rw [hL39]; linarith [hnn j]) i
    have hrel: valuationIdentity (vp π) (natDegreeNeEval c 1 x y) i = hL10 π := by rw [hL95, hL39, hi]; ring
    obtain ⟨hL102, hab⟩ := hH (vp π) (hL57 π hirr) i (by rw [hrel]; exact_mod_cast w536129 π)
    have habs: primrecSucc (vp π (natDegreeNeEval c 1 x y i)) = hL10 π := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := w147230 (vp π) i (by rw [habs]; exact_mod_cast w536129 π)
      (by rw [habs]; exact_mod_cast hL11)
    exact ⟨hL102, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hL215: aI ≤ 6 → w ∈ T ∧ (cl w).2 ≠ 0 ∧ ((cl w).2: ℕ) ≤ aI := by
    intro hL11
    obtain ⟨i, hi⟩ := w288432 hL11
    have hL39: ∀ j, primrecSucc (w (natDegreeNeEval c 1 x y j)) = primrecSucc (w h) - (U j).natDegree := by
      intro j
      rw [hU j, w012902 hL21.1 w767044 (w614448 hL1 (hL30 j)),
        w271512 hL21.1 hw1 w059949 (hL30 j)]
      ring
    have hL95 := w273766 hL21.1 (natDegreeNeEval c 1 x y) w122429 (primrecSucc (w h) - w396367)
      ⟨i0, by rw [hL39, w802658]⟩ (fun j => by rw [hL39]; have := hL96 j; omega) i
    have hrel: valuationIdentity w (natDegreeNeEval c 1 x y) i = aI := by rw [hL95, hL39]; omega
    obtain ⟨hL102, hab⟩ := hH w hL21 i (by rw [hrel]; exact_mod_cast w083867)
    have habs: primrecSucc (w (natDegreeNeEval c 1 x y i)) = aI := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := w147230 w i (by rw [habs]; exact_mod_cast w083867)
      (by rw [habs]; exact_mod_cast hL11)
    exact ⟨hL102, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hinj: ∀ π ∈ Fs, ∀ π' ∈ Fs, vp π = vp π' → π = π' := by
    intro π hπ π' hπ' heq
    by_contra hL0
    have hirr := hL33 π hπ
    have hL56 := hL33 π' hπ'
    have hL193: ¬ π' ∣ π := fun hd => hL0 (Polynomial.eq_of_monic_of_associated (hL88 π hπ)
      (hL88 π' hπ') (hL56.associated_of_dvd hirr hd).symm)
    have h1 := w654824 (hL57 π' hL56).1 (hL55 π' hL56) hL56 (hL84 π' hL56) hL193
    rw [← heq] at h1
    have h2 := hL84 π hirr
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hL224: ∀ π ∈ Fs, vp π ≠ w := by
    intro π hπ heq
    have := hL55 π (hL33 π hπ)
    rw [heq] at this
    exact absurd hw1 (not_lt.mpr this)
  have hL121: ∀ v, (0: ℤ) ≤ 84 - ((84 / v490912 (cl v).2: ℕ): ℤ) := fun v => by
    have := Nat.div_le_self 84 (v490912 (cl v).2); omega
  set hL14 := Fs.filter (fun π => hL10 π ≤ 6) with w203289
  have hL44: ∀ π ∈ hL14, π ∈ Fs ∧ hL10 π ≤ 6 := fun π hπ => Finset.mem_filter.mp hπ
  have hK1: ∑ π ∈ hL14, (π.natDegree: ℤ)*(10*(7 - (hL10 π: ℤ))+12) ≤
      ∑ v ∈ hL14.image vp, (84 - ((84 / v490912 (cl v).2: ℕ): ℤ)) := by
    rw [Finset.sum_image (fun π hπ π' hπ' => hinj π (hL44 π hπ).1 π' (hL44 π' hπ').1)]
    apply Finset.sum_le_sum
    intro π hπ
    obtain ⟨hL50, hL11⟩ := hL44 π hπ
    obtain ⟨-, hc0, hcle⟩ := hspec π hL50 hL11
    rw [w074621 (hL33 π hL50), Nat.cast_one, one_mul]
    have := w370191 (cl (vp π)).2 ⟨hL10 π, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
    simpa using this
  have hsub: hL14.image vp ⊆ T := by
    intro v w573381
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp w573381
    exact (hspec π (hL44 π hπ).1 (hL44 π hπ).2).1
  have hK: ∑ π ∈ hL14, (π.natDegree: ℤ)*(10*(7 - (hL10 π: ℤ))+12) +
      (if aI ≤ 6 then 10*(7 - (aI: ℤ))+12 else 0) ≤
      ∑ v ∈ T, (84 - ((84 / v490912 (cl v).2: ℕ): ℤ)) := by
    split_ifs with hL11
    · obtain ⟨hL230, hc0, hcle⟩ := hL215 hL11
      have hwn: w ∉ hL14.image vp := by
        intro hm'
        obtain ⟨π, hπ, he⟩ := Finset.mem_image.mp hm'
        exact hL224 π (hL44 π hπ).1 he
      have hw' := w370191 (cl w).2 ⟨aI, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
      calc _ ≤ ∑ v ∈ insert w (hL14.image vp), (84 - ((84 / v490912 (cl v).2: ℕ): ℤ)) := by
            rw [Finset.sum_insert hwn]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hL230 hsub)
            (fun v _ _ => hL121 v)
    · rw [add_zero]
      exact hK1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hL121 v))
  have hL114: m.natDegree = ∑ π ∈ hL14, (7 - hL10 π)*π.natDegree := by
    rw [hdm, w203289, Finset.sum_filter_of_ne]
    intro π _ hL0
    by_contra h
    exact hL0 (by rw [show 7 - hL10 π = 0 by have := w085602 π; omega, zero_mul])
  have hcast: ∀ π, ((7 - hL10 π: ℕ): ℤ) = 7 - hL10 π := fun π => by have := w085602 π; omega
  have hL32: ∑ π ∈ hL14, (π.natDegree: ℤ)*(10*(7 - (hL10 π: ℤ))+12) =
      10*(m.natDegree: ℤ)+12 * ∑ π ∈ hL14, (π.natDegree: ℤ) := by
    rw [hL114]
    simp only [Nat.cast_sum, Nat.cast_mul, hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hS: (m.natDegree: ℤ) ≤ 6 * ∑ π ∈ hL14, (π.natDegree: ℤ) := by
    rw [hL114, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro π _
    have h1 := w536129 π
    rw [Nat.cast_mul, hcast]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e1: ((∑ v ∈ T, 84*(primrecSucc (v (Polynomial.aeval x f))).toNat: ℕ): ℤ) =
      84 * ∑ v ∈ T, (primrecSucc (v (Polynomial.aeval x f)) - 1)+84 * ∑ v ∈ T, (1: ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v w573381
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith [hL227 v w573381])]
    push_cast
    ring
  have e2: ((∑ v ∈ T, 84 / v490912 (cl v).2: ℕ): ℤ) =
      84 * ∑ v ∈ T, (1: ℤ) - ∑ v ∈ T, (84 - ((84 / v490912 (cl v).2: ℕ): ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  refine ⟨cl, fun v _ => w375063 v, ?_⟩
  have hL208: ((∑ v ∈ T, 84 / v490912 (cl v).2+168*Φ.totalDegree: ℕ): ℤ) <
      ((∑ v ∈ T, 84*(primrecSucc (v (Polynomial.aeval x f))).toNat: ℕ): ℤ) := by
    rw [Nat.cast_add, e1, e2]
    rw [hL32] at hK
    have hL249: (14: ℤ) ≤ m.natDegree+r := by exact_mod_cast hL200
    split_ifs at hK with hL11
    · have hr' : (r: ℤ) = 7 - aI := by omega
      omega
    · have hr' : (r: ℤ) = 0 := by omega
      omega
  exact_mod_cast hL208
end w480564
theorem w480564: w625959 := by
  intro hL81 hL185 w764786 n c f Φ L _ _ x y hP
  obtain ⟨T, hT, w416322, hsum⟩ := w480564.w878733 n c f Φ x y hP
  have hL138: w480564.w090178 c f Φ x y T → w133511 c f Φ x y := by
    rintro ⟨cl, hL77, hlt⟩
    refine ⟨T, cl, fun v => (hT v).trans (by simp only [w480564.w222568, and_assoc]), hL77, ?_⟩
    have hL219: ∑ v ∈ T, 84*(primrecSucc (v (Polynomial.aeval x f))).toNat = 84*Φ.totalDegree*f.natDegree := by
      rw [mul_assoc, ← hsum, Finset.mul_sum]
    exact lt_of_lt_of_eq hlt hL219
  by_cases hg: 2 ≤ functionFieldGenus ℂ L
  · left
    apply hL138
    have h2 := w480564.w520692 n c f Φ x y hP T hT hg
    refine ⟨fun _ => (0, 0), fun v _ => Or.inl rfl, ?_⟩
    have hm: v490912 0 = 1 := rfl
    simp only [hm, Nat.div_one]
    have key: ∀ v ∈ T, ((84*(primrecSucc (v (Polynomial.aeval x f))).toNat: ℕ): ℤ) =
        84+84*(primrecSucc (v (Polynomial.aeval x f)) - 1) := by
      intro v w573381
      have h1 := w416322 v w573381
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz: ((∑ v ∈ T, 84+168*Φ.totalDegree: ℕ): ℤ) <
        ((∑ v ∈ T, 84*(primrecSucc (v (Polynomial.aeval x f))).toNat: ℕ): ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact_mod_cast hz
  · have hg1: functionFieldGenus ℂ L ≤ 1 := by omega
    by_cases hW: w985607 ℂ (natDegreeNeEval c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e
    · right
      obtain ⟨hs0, hL0, w286148⟩ := hP.field.2.2.2.2
      obtain ⟨-, -, hL1⟩ := w480564.w010157 n c f Φ x y hP T hT
      exact w764786 L (natDegreeNeEval c 1 x y) hP.field.1 hg1 hs0 hL0 w286148 hL1 hW
    · left
      apply hL138
      rcases hL185 ℂ L hP.field.1 hg1 (w480564.pointsInProof_6 hP.field.1) with ⟨t, ht⟩ | ⟨p, t, z, hp, hL7, hD⟩
      · exact w480564.w759514         n c f Φ x y hP T hT t ht (hL81 ℂ)
      · exact w480564.w323412         n c f Φ x y hP T hT p t z hp hL7 hD hW
end Arithmetic.LevelSeven.Field
end
end

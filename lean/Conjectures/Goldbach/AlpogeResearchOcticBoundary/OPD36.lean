import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD35

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.PadicAlgClMultiplicative -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers
open Classical
namespace CyclicRatioAtlas

theorem normIdentity_112 {p : ℕ} [Fact p.Prime] {α a b c : PadicAlgCl p} (hα : 1 < ‖α‖)
    (hs : a + b + c = α) (hp : a * b * c = 1) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    (‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖α‖) ∨ (‖α‖ ≤ ‖b‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖b‖) ∨
      (‖α‖ ≤ ‖c‖ ∧ ‖b‖ < ‖α‖ ∧ ‖c‖ = ‖a‖) := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by rw [← norm_mul, ← norm_mul, hp, norm_one]
  have hbc : ‖b + c‖ ≤ max ‖b‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
  have hsum : a + (b + c) = α := by rw [← hs]; ring
  have hA : ‖α‖ ≤ ‖a‖ := by
    rw [← hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le le_rfl (hbc.trans (max_le hb hc)))
  have hb0Impl := norm_nonneg b
  have hc0 := norm_nonneg c
  have ha0 := norm_nonneg a
  have hbig : ¬ (‖α‖ ≤ ‖b‖ ∧ ‖α‖ ≤ ‖c‖) := by
    rintro ⟨h1, h2⟩
    have h3 : ‖α‖ * ‖α‖ * ‖α‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
      mul_le_mul (mul_le_mul hA h1 (by positivity) ha0) h2 (by positivity) (by positivity)
    rw [hn] at h3
    nlinarith
  have heq : ∀ x : ℝ, ‖b + c‖ ≤ x → x < ‖a‖ → ‖a‖ = ‖α‖ := by
    intro x hx hxa
    have hlt : ‖b + c‖ < ‖a‖ := lt_of_le_of_lt hx hxa
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [hsum, max_eq_left hlt.le] at h1
    exact h1.symm
  by_cases h1 : ‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖
  · left
    exact ⟨h1.1, h1.2, heq _ hbc (max_lt (h1.1.trans_le hA) (h1.2.trans_le hA))⟩
  · right
    have hcaseImpl : ‖α‖ ≤ ‖b‖ ∨ ‖α‖ ≤ ‖c‖ := by
      by_contra h
      simp only [not_or, not_le] at h
      exact h1 h
    rcases hcaseImpl with hb1 | hc1
    · left
      have hclImpl : ‖c‖ < ‖α‖ := not_le.mp fun h => hbig ⟨hb1, h⟩
      refine ⟨hb1, hclImpl, ?_⟩
      by_contra hNeInProof
      have hlt' : ‖b‖ < ‖a‖ := lt_of_le_of_ne hb (Ne.symm hNeInProof)
      have h2 := heq _ hbc (max_lt hlt' (hclImpl.trans_le hA))
      linarith
    · right
      have hbl : ‖b‖ < ‖α‖ := not_le.mp fun h => hbig ⟨h, hc1⟩
      refine ⟨hc1, hbl, ?_⟩
      by_contra hNeInProof
      have hlt' : ‖c‖ < ‖a‖ := lt_of_le_of_ne hc hNeInProof
      have h2 := heq _ hbc (max_lt (hbl.trans_le hA) hlt')
      linarith

theorem famValuation_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p),
      EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : FamImpl α v etaleCoordinates_18 HdImpl) {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb : ‖b‖ = 1) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, subalgebraInProof (padicAlgCl_3 α i) a ∧ ∀ g, u g ≤ 1 ↔ (etaleCoordinates_17 etaleCoordinates_18 HdImpl i).u a g ≤ 1 := by
  have hq : ‖rep (Quotient.mk (setoidPadicAlgCl p) ⟨b, hb⟩) - b‖ < 1 :=
    Quotient.mk_out (s := setoidPadicAlgCl p) ⟨b, hb⟩
  have hIn : subalgebraInProof (0 : PadicAlgCl p) (b - rep (Quotient.mk (setoidPadicAlgCl p) ⟨b, hb⟩)) :=
    ⟨by rw [norm_sub_rev]; exact hq, Or.inl rfl⟩
  refine ⟨(j, some (Quotient.mk (setoidPadicAlgCl p) ⟨b, hb⟩)), _, hIn, ?_⟩
  refine (h.algebraMapPadicAlgCl_9 j _).only _ u t hIn hu ?_ ht hη
  convert hs using 2
  rw [map_sub (algebraMap (PadicAlgCl p) F)]
  ring

theorem famValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p),
      EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : FamImpl α v etaleCoordinates_18 HdImpl) {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb1 : ‖b‖ < 1) (hb2 : ‖α⁻¹ ^ 3‖ < ‖b‖) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, subalgebraInProof (padicAlgCl_3 α i) a ∧ ∀ g, u g ≤ 1 ↔ (etaleCoordinates_17 etaleCoordinates_18 HdImpl i).u a g ≤ 1 :=
  ⟨(j, none), b, ⟨hb1, Or.inr hb2⟩, (h.algebraMapPadicAlgCl_3 j).only b u t ⟨hb1, Or.inr hb2⟩ hu hs ht hη⟩

theorem famPlace {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p), EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : FamImpl α v etaleCoordinates_18 HdImpl) :
    ∀ u, PlaceImpl (PadicAlgCl p) u → (∃ g, primrecSucc (u g) ≠ 0) →
      ∃ i a, subalgebraInProof (padicAlgCl_3 α i) a ∧ ∀ g, u g ≤ 1 ↔ (etaleCoordinates_17 etaleCoordinates_18 HdImpl i).u a g ≤ 1 := by
  intro u hu hnt
  obtain ⟨g0Impl, hg0⟩ := hnt
  obtain ⟨hValueNeZero_55, hValuationIdentity_61⟩ := gDistinct_2 hg0
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.factorialBound
    rw [norm_zero] at this
    linarith
  have hAlgebraMapIdentity_152 : u (algebraMap (PadicAlgCl p) F α) = 1 := algebraMapEqOne_65 hu hα0
  by_cases hallImpl : ∀ i, u (v i) ≤ 1
  · have honeImpl : ∀ i, u (v i) = 1 := by
      intro i
      refine le_antisymm (hallImpl i) (not_lt.mp fun hlt => ?_)
      have hp := congrArg u (h.triImpl i).prod
      rw [map_mul, map_mul, map_one] at hp
      have h1 : u (v i) * u (v (i + 1)) * u (v (i + 2)) < 1 :=
        mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hlt (hallImpl _)) (hallImpl _)
      rw [hp] at h1
      exact lt_irrefl _ h1
    have hPadicAlgCl_8 : ∀ j : Fin 3, ∃ b : PadicAlgCl p,
        u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1 := by
      intro j
      have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl p) {v j / v (j + 1)}) F :=
        Module.finite_of_finrank_pos (by rw [(h.triImpl j).deg]; norm_num)
      exact algebraMapLtOne_28 hu hValueNeZero_55 hValuationIdentity_61 hfin (by rw [map_div₀, honeImpl, honeImpl, div_one])
    choose bs hbs using hPadicAlgCl_8
    have hres : ∀ i : Fin 3, ∃ x : PadicAlgCl p, u (v i - algebraMap (PadicAlgCl p) F x) < 1 := by
      intro i
      have hvImpl : v i ^ 3 = (v i / v (i + 1)) / (v (i + 2) / v (i + 2 + 1)) := by
        have hp := (h.triImpl i).prod
        have h1 : v i ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2 : v (i + 1) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2' : v (i + 2) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        rw [h3]
        field_simp
        linear_combination hp
      have toIntegerInProof : u (v i ^ 3 - algebraMap (PadicAlgCl p) F (bs i / bs (i + 2))) < 1 := by
        rw [hvImpl]
        refine algebraMapLtOne_49 hu (hbs i) (hbs (i + 2)) ?_
        rw [map_div₀, honeImpl, honeImpl, div_one]
      refine polynomialLtAlgebraMap_2 hu (honeImpl i).le 3
        (Polynomial.X ^ 3 - Polynomial.C (bs i / bs (i + 2))) (Polynomial.natDegree_X_pow_sub_C _)
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
      simpa using toIntegerInProof
    choose r hr using hres
    have hSumEqRange : ∀ j : Fin 3, r j + r (j + 1) + r (j + 2) = α := by
      intro j
      have e : algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α) =
          -((v j - algebraMap (PadicAlgCl p) F (r j)) +
            (v (j + 1) - algebraMap (PadicAlgCl p) F (r (j + 1))) +
            (v (j + 2) - algebraMap (PadicAlgCl p) F (r (j + 2)))) := by
        rw [map_sub, map_add, map_add, ← (h.triImpl j).sum]
        ring
      have hlt : u (algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α)) < 1 := by
        rw [e, Valuation.map_neg]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hr j) (hr _)) (hr _)
      exact sub_eq_zero.mp (cEqZero_24 hu hlt)
    have hAddIdentity_356 : ∀ j : Fin 3, r j * r (j + 1) * r (j + 2) = 1 := by
      intro j
      have h2 := algebraMapLtOne_22 hu
        (algebraMapLtOne_22 hu (hr j) (hr (j + 1)) (hallImpl _)) (hr (j + 2)) (hallImpl _)
      rw [(h.triImpl j).prod] at h2
      have hlt : u (algebraMap (PadicAlgCl p) F (1 - r j * r (j + 1) * r (j + 2))) < 1 := by
        rw [map_sub, map_one]
        exact h2
      exact (sub_eq_zero.mp (cEqZero_24 hu hlt)).symm
    have hr0 : ∀ j, r j ≠ 0 := fun j hj => by
      have := hAddIdentity_356 j
      rw [hj] at this
      simp at this
    have hsj : ∀ j : Fin 3, u (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (r j / r (j + 1))) < 1 :=
      fun j => algebraMapLtOne_49 hu (hr j) (hr (j + 1)) (honeImpl _)
    have hAlgebraMapIdentity_111 : ∀ j : Fin 3, u (v (j + 2) / algebraMap (PadicAlgCl p) F α -
        algebraMap (PadicAlgCl p) F (r (j + 2) / α)) < 1 :=
      fun j => algebraMapLtOne_49 hu (hr (j + 2))
        (by rw [sub_self, map_zero]; exact zero_lt_one) hAlgebraMapIdentity_152
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖r i‖)
    have hpos : ∀ j, 0 < ‖r j‖ := fun j => norm_pos_iff.mpr (hr0 j)
    have hA : 0 < ‖α‖ := lt_trans zero_lt_one h.factorialBound
    have hn : ‖r m‖ * ‖r (m + 1)‖ * ‖r (m + 2)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, hAddIdentity_356 m, norm_one]
    rcases normIdentity_112 h.factorialBound (hSumEqRange m) (hAddIdentity_356 m) (hm _) (hm _) with
      ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩
    · refine famValuation h hu (m + 2) _ _ ?_ ?_ ?_ (hsj _) (hAlgebraMapIdentity_111 _)
      · rw [norm_div, h3, div_lt_one (hpos _), ha]
        exact hc
      · rw [ha] at hn
        have hinv : ‖α‖⁻¹ = ‖r (m + 1)‖ * ‖r (m + 2)‖ :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hn)
        rw [norm_div, h3, norm_pow, norm_inv, ha, div_eq_mul_inv,
          show ‖α‖⁻¹ ^ 3 = ‖α‖⁻¹ ^ 2 * ‖α‖⁻¹ by ring]
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hA)
        rw [hinv]
        have h1 := hpos (m + 1)
        have h2 := hpos (m + 2)
        nlinarith [mul_pos (mul_pos (mul_pos h2 h2) h1) (sub_pos.mpr hb),
          congrArg (· * ‖r (m + 2)‖) hn]
      · rw [norm_div, h4, div_lt_one hA]
        exact hb
    · refine famValuation_2 h hu m _ _ ?_ ?_ (hsj _) (hAlgebraMapIdentity_111 _)
      · rw [norm_div, ha, div_self (hpos _).ne']
      · rw [norm_div, div_lt_one hA]
        exact hc
    · refine famValuation_2 h hu (m + 2) _ _ ?_ ?_ (hsj _) (hAlgebraMapIdentity_111 _)
      · rw [norm_div, h3, ha, div_self (hpos _).ne']
      · rw [norm_div, h4, div_lt_one hA]
        exact hc
  · rw [not_forall] at hallImpl
    obtain ⟨m, hm⟩ := hallImpl
    rw [not_le] at hm
    have hbig : ∃ j : Fin 3, 1 < u (v j) ∧ 1 < u (v (j + 1)) ∧ u (v (j + 2)) < 1 := by
      have hsmImpl := (h.triImpl m).sum
      have hpmImpl := congrArg u (h.triImpl m).prod
      rw [map_mul, map_mul, map_one] at hpmImpl
      by_cases h1 : 1 < u (v (m + 1))
      · refine ⟨m, hm, h1, not_le.mp fun hle => ?_⟩
        have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm h1.le) hle
        rw [hpmImpl] at h5
        exact lt_irrefl _ h5
      · by_cases h2 : 1 < u (v (m + 2))
        · refine ⟨m + 2, h2, by rw [h3]; exact hm, ?_⟩
          rw [h4]
          refine not_le.mp fun hle => ?_
          have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hle) h2.le
          rw [hpmImpl] at h5
          exact lt_irrefl _ h5
        · exfalso
          rw [not_lt] at h1 h2
          have e : v m = algebraMap (PadicAlgCl p) F α - v (m + 1) - v (m + 2) := by
            rw [← hsmImpl]; ring
          have hle : u (v m) ≤ 1 := by
            rw [e]
            exact (Valuation.map_sub _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le hAlgebraMapIdentity_152.le h1)) h2)
          exact absurd hm (not_lt.mpr hle)
    obtain ⟨j, hj1, hj2, hj3Impl⟩ := hbig
    refine famValuation_2 h hu j (-1) 0 (by simp) (by simp) ?_ ?_
    · have hv1 : v (j + 1) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hj2
        exact absurd hj2 (not_lt.mpr zero_le)
      have e : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (-1) =
          (algebraMap (PadicAlgCl p) F α - v (j + 2)) / v (j + 1) := by
        rw [← (h.triImpl j).sum]
        field_simp
        simp
      rw [e, map_div₀, div_lt_one₀ (lt_trans zero_lt_one hj2)]
      exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le hAlgebraMapIdentity_152.le hj3Impl.le)) hj2
    · rw [map_zero, sub_zero, map_div₀, hAlgebraMapIdentity_152, div_one]
      exact hj3Impl

end CyclicRatioAtlas

theorem padicAlgCl_6 : CardConditionCondition_36 := by
  intro hC hG hU depInProof_134 p _ F _ _ D l α x y hl hd hα
  classical
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  set v := CyclicRatioAtlas.massOnePoint x y with hvImpl
  have hT := CyclicRatioAtlas.algebraMapPadicAlgCl hd hα
  have hE := fun j => CyclicRatioAtlas.algebraMapNeZero_34 (hT j) hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have memComplSingletonIff_3 : α ^ 3 ≠ 27 := by
    intro h
    have h1 : ‖α ^ 3‖ = ‖(27 : PadicAlgCl p)‖ := by rw [h]
    have h2 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      simpa using this
    rw [norm_pow] at h1
    have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ hα (by norm_num)
    linarith
  have hRingOfIntegers : PairSpaceCondition D := depInProof_134 p F D α x y hd memComplSingletonIff_3
  have hToNNRealEqCoeToNNReal_4 : ∀ j : Fin 3, ∃ H : EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3),
      H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      SubElimCondition (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j => hC p F D l _ _ _ _ hl (hE j).1 (hE j).2.2
  choose etaleCoordinates_18 hAF setInProof_2 using hToNNRealEqCoeToNNReal_4
  have hquotInProof : ∀ (j : Fin 3) (q : CyclicRatioAtlas.QuotientCarrier_2 p),
      ∃ H : EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (CyclicRatioAtlas.rep (p := p) q)) 0,
      H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      SubElimCondition (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (CyclicRatioAtlas.rep (p := p) q)) (0 : PadicAlgCl p)
        (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j q => hC p F D l _ _ _ _ hl ((hE j).2.1 _ (CyclicRatioAtlas.repEqOne_2 q))
      (by rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact (hE j).2.2)
  choose HdImpl hDF polynomialInProof_117 using hquotInProof
  have hW : ∀ (i : Fin 3 × Option (CyclicRatioAtlas.QuotientCarrier_2 p)) (b : Bool), ∃ w : Valuation F Γ,
      (b = false → CyclicRatioAtlas.padicAlgCl_3 α i ≠ 0) → CyclicRatioAtlas.GermPadicAlgClCondition (CyclicRatioAtlas.etaleCoordinates_17 etaleCoordinates_18 HdImpl i) b w := by
    intro i b
    by_cases hb : b = false → CyclicRatioAtlas.padicAlgCl_3 α i ≠ 0
    · obtain ⟨w, hw⟩ := hG p F D l _ _ (CyclicRatioAtlas.etaleCoordinates_17 etaleCoordinates_18 HdImpl i) b hb
      exact ⟨w, fun _ => hw⟩
    · exact ⟨(hG p F D l _ _ (CyclicRatioAtlas.etaleCoordinates_17 etaleCoordinates_18 HdImpl i) true (by simp)).choose, fun h => absurd h hb⟩
  choose W hW using hW
  let matrixSingle : Fin 3 → Option (Option (CyclicRatioAtlas.QuotientCarrier_2 p)) → Valuation F Γ :=
    fun j d => W (CyclicRatioAtlas.quotientCarrier j d).1 (CyclicRatioAtlas.quotientCarrier j d).2
  have hAr : ∀ j : Fin 3, CyclicRatioAtlas.LiftCondition_17 α (v j) (v (j + 1)) (v (j + 2)) (v (j + 2) / v (j + 2 + 1))
      (etaleCoordinates_18 j) (etaleCoordinates_18 (j + 2)) (HdImpl j) (matrixSingle j) := by
    intro j
    have hPowEqPolynomial : CyclicRatioAtlas.ConstVarSaturationData D α (v (j + 2)) (v j) (v (j + 1)) := by
      have := hT (j + 2); rwa [h3, h4] at this
    exact
      { normLeN := hl, flow := hRingOfIntegers, factorialBound := hα, triImpl := hT j, padicAlgCl_19 := hPowEqPolynomial
        residueIdentityEqPow := by rw [h3]
        algebraMapPadicAlgCl_3 := hAF j, algebraMapPadicAlgCl_4 := setInProof_2 j
        algebraMapPadicAlgCl_6 := by have := hAF (j + 2); rwa [h4] at this
        algebraMapPadicAlgCl_2 := by have := setInProof_2 (j + 2); rwa [h4] at this
        algebraMapPadicAlgCl_9 := hDF j, hAlgebraMapEqPadicAlgCl := polynomialInProof_117 j
        matrixIdentity_579 := hW (j, none) true (by simp)
        padicAlgCl_15 := hW (j + 2, none) false (fun _ => hc0)
        padicAlgCl_16 := fun q => hW (j, some q) true (by simp) }
  let S : Fin 3 → DualNumberInProof p (PadicAlgCl p) F D := fun j =>
    { finsuppStrictBound := CyclicRatioAtlas.finsuppStrictBound (matrixSingle j)
      δ0 := (HdImpl j (CyclicRatioAtlas.ackMembership p)).δ 0
      Dir := Option (Option (CyclicRatioAtlas.QuotientCarrier_2 p))
      w := matrixSingle j
      δ := CyclicRatioAtlas.quotientCarrier_6 (etaleCoordinates_18 j) (etaleCoordinates_18 (j + 2)) (HdImpl j)
      small := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).1
      hPrimrecSuccEqZero := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).2.1
      size := CyclicRatioAtlas.quotientCarrierValuation_3 (hAr j)
      const := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).2.2.2.2
      scale := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).2.2.1
      value := by
        rintro (_ | _ | q)
        · exact (hAr j).matrixIdentity_579.2.2.2
        · exact (hAr j).padicAlgCl_15.2.2.2
        · exact ((hAr j).padicAlgCl_16 q).2.2.2
      fin := (CyclicRatioAtlas.algebraMapLtOne_4 (hAr j)).1
      sum := (CyclicRatioAtlas.algebraMapLtOne_4 (hAr j)).2.1
      regular := (CyclicRatioAtlas.algebraMapLtOne_4 (hAr j)).2.2
      subgroupEquivIdentity := (CyclicRatioAtlas.quotientCarrierValuation (hAr j)).2.2.2.1
      ap := by
        rintro (_ | _ | q)
        · exact (hAr j).matrixIdentity_579.2.1
        · exact (hAr j).padicAlgCl_15.2.1
        · exact ((hAr j).padicAlgCl_16 q).2.1
      compat := CyclicRatioAtlas.quotientCarrierValuation_2 (hAr j) hU }
  have finInfLeD : CyclicRatioAtlas.FamImpl α v etaleCoordinates_18 HdImpl :=
    { normLeN := hl, flow := hRingOfIntegers, factorialBound := hα, triImpl := hT, algebraMapPadicAlgCl_3 := hAF, algebraMapPadicAlgCl_4 := setInProof_2, algebraMapPadicAlgCl_9 := hDF, hAlgebraMapEqPadicAlgCl := polynomialInProof_117 }
  let A : GenIndexLocRedData l D :=
    { V := Fin 3
      finite := inferInstance
      root := 0
      S := S
      I := Fin 3 × Option (CyclicRatioAtlas.QuotientCarrier_2 p)
      z := CyclicRatioAtlas.finSumFinEquivInProof v
      c := CyclicRatioAtlas.padicAlgCl_3 α
      H := CyclicRatioAtlas.etaleCoordinates_17 etaleCoordinates_18 HdImpl
      polynomialInProof := fun e => CyclicRatioAtlas.quotientCarrier e.1 e.2
      inj := by
        rintro ⟨j, d⟩ ⟨j', d'⟩ h
        rcases d with _ | _ | q <;> rcases d' with _ | _ | q' <;>
          simp only [CyclicRatioAtlas.quotientCarrier, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
            Option.some.injEq, add_left_inj] at h
        · subst h; rfl
        · subst h; rfl
        · obtain ⟨rfl, rfl⟩ := h; rfl
      gEqInl := by
        rintro ⟨j, _ | q⟩ (_ | _) hb
        · exact ⟨⟨j + 1, some none⟩, by simp [CyclicRatioAtlas.quotientCarrier, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        · exact ⟨⟨j, none⟩, rfl⟩
        · exact absurd rfl (hb rfl)
        · exact ⟨⟨j, some (some q)⟩, rfl⟩
      germ := by
        rintro ⟨j, _ | _ | q⟩
        · exact ⟨(hAr j).matrixIdentity_579.1, rfl⟩
        · exact ⟨(hAr j).padicAlgCl_15.1, rfl⟩
        · exact ⟨((hAr j).padicAlgCl_16 q).1, rfl⟩
      dirInProof := by
        rintro ⟨j, _ | q⟩
        · exact (CyclicRatioAtlas.etaleCoordinatesAlgebraMap (l := l) (hT j) hα).1 _ (hAF j)
        · exact (CyclicRatioAtlas.etaleCoordinatesAlgebraMap (l := l) (hT j) hα).2 _ (CyclicRatioAtlas.repEqOne_2 q) _ (hDF j q)
      two := by
        intro j
        refine ⟨fun b => if b then none else some none, ?_⟩
        rintro (_ | _ | q) h
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · exact absurd rfl h
      conn := by
        have step : ∀ j : Fin 3, ∃ d d', (CyclicRatioAtlas.quotientCarrier (p := p) j d).1 = (CyclicRatioAtlas.quotientCarrier (p := p) (j + 1) d').1 :=
          fun j => ⟨none, some none, by simp [CyclicRatioAtlas.quotientCarrier, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        intro k
        fin_cases k
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (step 0)
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step 0)) (step 1)
      mvPolynomialLeFinrank := CyclicRatioAtlas.famSubalgebra finInfLeD
      all := CyclicRatioAtlas.famPlace finInfLeD }
  refine ⟨A, ?_⟩
  rintro ⟨j, _ | q⟩
  · exact ⟨_, _, (hE j).1, hAF j, setInProof_2 j⟩
  · exact ⟨_, _, (hE j).2.1 _ (CyclicRatioAtlas.repEqOne_2 q), hDF j q, polynomialInProof_117 j q⟩

end Arithmetic.PadicValuationGraphs
end
end

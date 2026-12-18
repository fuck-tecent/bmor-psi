import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD38

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.RingOfIntegersFunctionField -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers
open Classical
namespace ringOfIntegersInProof
open Polynomial IntermediateField Module

theorem oneBound_475 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (f : F) : u f ≤ 1 := by
  by_contra hf
  push Not at hf
  have hint : IsIntegral K⟮x⟯ f := IsIntegral.of_finite _ f
  have hm := minpoly.monic hint
  have h0 := minpoly.aeval K⟮x⟯ f
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at h0
  have hNeInProof : u (f ^ (minpoly K⟮x⟯ f).natDegree) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  have hlt := Valuation.map_sum_lt u (s := Finset.range (minpoly K⟮x⟯ f).natDegree)
    (f := fun i => (minpoly K⟮x⟯ f).coeff i • f ^ i) hNeInProof (by
      intro i hi
      rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow, map_pow]
      calc u ((minpoly K⟮x⟯ f).coeff i : F) * u f ^ i ≤ u f ^ i :=
            mul_le_of_le_one_left' (oneBound_461 hu hx _ ((minpoly K⟮x⟯ f).coeff i).2)
        _ < u f ^ (minpoly K⟮x⟯ f).natDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
          rw [hk, add_assoc, pow_add, mul_comm]
          exact bLtMul_2 (one_lt_pow' hf k.succ_ne_zero)
            (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))))
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem primrecSuccEqZero_11 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : ∀ a : K, u (x - algebraMap K F a) = 1)
    (hfin : Module.Finite K⟮x⟯ F) (g : F) : primrecSucc (u g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, primrecSucc]
  · have h1 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have hle := oneBound_475 hu           hx hfin g
    have hle' := oneBound_475 hu          hx hfin g⁻¹
    have heq : u g = 1 := by
      by_contra hNeInProof
      have := mul_lt_one_of_lt_of_le (lt_of_le_of_ne hle hNeInProof) hle'
      rw [h1] at this
      exact lt_irrefl _ this
    rw [heq]
    simp [primrecSucc]
    rfl

theorem aLtOne_4 {a b : Γ} (h : a * b < 1 * b) : a < 1 := lt_of_mul_lt_mul_right' h

theorem aStrictBound_5 {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b < 1) : a < 1 ∨ b < 1 := by
  by_contra hc
  push Not at hc
  rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem powIdentity_532 {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (α a : K) :
    ∃ b b' : K, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧ b' ^ 2 + (α * a + 1) * b' = a ^ 3 ∧
      b + b' = -(α * a + 1) ∧ b * b' = -a ^ 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((α * a + 1) ^ 2 + 4 * a ^ 3) (n := 2)
    (by norm_num)
  refine ⟨(s - (α * a + 1)) / 2, -(α * a + 1) - (s - (α * a + 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4 : K) * hs
  · linear_combination (1 / 4 : K) * hs
  · ring
  · linear_combination (-1 / 4 : K) * hs

theorem primrecSuccIff_49 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (l : PadicAlgCl p → PadicAlgCl p) (α : PadicAlgCl p) (x y : F)
    (_hl : MaxCondition_5 p l) (hD : NumberFieldSmoothCurveCondition_2 D α x y) (h1 : ‖α‖ ≤ 1) (_h2 : ‖α ^ 3 - 27‖ = 1) (_hF : PairSpaceCondition D)
    (_hE : ∀ i : Pt α, CharZeroMvPolynomialCondition_2 (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i) (mvPolynomialPadicAlgCl i))
    (H : ∀ i : Pt α, EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p)) (hH : ∀ i : Pt α, (H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y i))
    (_hP : ∀ i : Pt α, SubElimCondition (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i)) :
    ∀ u : Valuation F Γ, PlaceImpl (PadicAlgCl p) u → (∃ g, primrecSucc (u g) ≠ 0) →
      ∃ (i : Pt α) (a : PadicAlgCl p), subalgebraInProof (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 := by
  intro u hu hnt
  have hinf : ∀ t0 t : PadicAlgCl p, ‖t0‖ < 1 → ‖t‖ < 1 →
      u (x / y - algebraMap (PadicAlgCl p) F t0) < 1 →
      u (y⁻¹ - algebraMap (PadicAlgCl p) F t) < 1 →
      ∃ (i : Pt α) (a : PadicAlgCl p), subalgebraInProof (0 : PadicAlgCl p) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1 :=
    fun t0 t h0 ht hz hη => ⟨none, t0, ⟨h0, Or.inl rfl⟩,
      (hH none).only t0 u t ⟨h0, Or.inl rfl⟩ hu hz ht hη⟩
  have hα := algebraMapLeOne_28 hu α
  have heq := hD.eq
  by_cases hx : u x ≤ 1
  · obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) < 1 := by
      by_contra hNeInProof
      push Not at hNeInProof
      have hx' : ∀ a : PadicAlgCl p, u (x - algebraMap (PadicAlgCl p) F a) = 1 := fun a =>
        le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hx (algebraMapLeOne_28 hu a)))
          (hNeInProof a)
      have hfin : Module.Finite (PadicAlgCl p)⟮x⟯ F :=
        Module.finite_of_finrank_pos (by rw [(yNeTranscendental p F D α x y hD).2.2.2.1]; norm_num)
      obtain ⟨g, hg⟩ := hnt
      exact hg (primrecSuccEqZero_11 hu hx' hfin g)
    have hlinImpl : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ 1 :=
      (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hα hx) (by rw [map_one]))
    have hy : u y ≤ 1 := by
      by_contra hy
      push Not at hy
      have e : y ^ 2 = x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination heq
      have h2 : u (x ^ 3 - (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u y :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le)
          (by rw [map_mul]; exact mul_le_of_le_one_left' hlinImpl))
      rw [← e, map_pow, sq] at h2
      exact absurd h2 (not_le.2 (bLtMul_2 hy (ne_of_gt (lt_trans zero_lt_one hy))))
    obtain ⟨b1Impl, b2Impl, hb1, hb2, hsum, hValuationEqBy_29⟩ := powIdentity_532 α a
    have hS := congrArg (algebraMap (PadicAlgCl p) F) hsum
    simp only [map_add, map_neg, map_mul, map_one] at hS
    have hP := congrArg (algebraMap (PadicAlgCl p) F) hValuationEqBy_29
    simp only [map_mul, map_neg, map_pow] at hP
    have hprodImpl : (y - algebraMap (PadicAlgCl p) F b1Impl) * (y - algebraMap (PadicAlgCl p) F b2Impl) =
        (x - algebraMap (PadicAlgCl p) F a) * (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
          algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
      linear_combination heq - y * hS + hP
    have hrestImpl : u (x ^ 2 + x * algebraMap (PadicAlgCl p) F a +
        algebraMap (PadicAlgCl p) F a ^ 2 - algebraMap (PadicAlgCl p) F α * y) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]; exact pow_le_one' hx 2
          · rw [map_mul]; exact mul_le_one' hx (algebraMapLeOne_28 hu a)
        · rw [← map_pow]; exact algebraMapLeOne_28 hu _
      · rw [map_mul]; exact mul_le_one' hα hy
    have hlt : u ((y - algebraMap (PadicAlgCl p) F b1Impl) *
        (y - algebraMap (PadicAlgCl p) F b2Impl)) < 1 := by
      rw [hprodImpl, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hrestImpl) ha
    have hyb : ∀ b : PadicAlgCl p, u (y - algebraMap (PadicAlgCl p) F b) ≤ 1 := fun b =>
      (Valuation.map_sub _ _ _).trans (max_le hy (algebraMapLeOne_28 hu b))
    obtain ⟨b, hb, hDistEqBy_10⟩ : ∃ b : PadicAlgCl p, b ^ 2 + (α * a + 1) * b = a ^ 3 ∧
        u (y - algebraMap (PadicAlgCl p) F b) < 1 := by
      rw [map_mul] at hlt
      rcases aStrictBound_5 (hyb b1Impl) (hyb b2Impl) hlt with h | h
      · exact ⟨b1Impl, hb1, h⟩
      · exact ⟨b2Impl, hb2, h⟩
    by_cases hab : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1
    · let P : PadicAlgClCarrier α := ⟨(a, b), by linear_combination hb, hab.1, hab.2⟩
      let q : Quotient (fderivEqMul α) := Quotient.mk (fderivEqMul α) P
      have hq : ‖(rep q).1 - a‖ < 1 ∧ ‖(rep q).2 - b‖ < 1 := Quotient.mk_out (s := fderivEqMul α) P
      have ha' : ‖a - (rep q).1‖ < 1 := by rw [norm_sub_rev]; exact hq.1
      have hb' : ‖b - (rep q).2‖ < 1 := by rw [norm_sub_rev]; exact hq.2
      have ex : x - algebraMap (PadicAlgCl p) F (rep q).1 -
          algebraMap (PadicAlgCl p) F (a - (rep q).1) = x - algebraMap (PadicAlgCl p) F a := by
        rw [map_sub]; ring
      have eyImpl : y - algebraMap (PadicAlgCl p) F (rep q).2 -
          algebraMap (PadicAlgCl p) F (b - (rep q).2) = y - algebraMap (PadicAlgCl p) F b := by
        rw [map_sub]; ring
      by_cases hs : ‖2 * (rep q).2 + α * (rep q).1 + 1‖ = 1
      · refine ⟨some q, a - (rep q).1, ⟨ha', Or.inl rfl⟩,
          (hH (some q)).only _ u (b - (rep q).2) ⟨ha', Or.inl rfl⟩ hu ?_ hb' ?_⟩
        · simp only [adjoinEqA, hs, ↓reduceIte]
          rw [ex]; exact ha
        · simp only [castAddEqZero, hs, ↓reduceIte]
          rw [eyImpl]; exact hDistEqBy_10
      · refine ⟨some q, b - (rep q).2, ⟨hb', Or.inl rfl⟩,
          (hH (some q)).only _ u (a - (rep q).1) ⟨hb', Or.inl rfl⟩ hu ?_ ha' ?_⟩
        · simp only [adjoinEqA, hs, ↓reduceIte]
          rw [eyImpl]; exact hDistEqBy_10
        · simp only [castAddEqZero, hs, ↓reduceIte]
          rw [ex]; exact ha
    · have hn : ‖a‖ ^ 3 ≤ max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) := by
        rw [← norm_pow, ← hb]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_pow _ _).le ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
      have hB : max ‖a‖ 1 < ‖b‖ := by
        by_contra hc
        push Not at hc
        have hM : 0 ≤ max ‖a‖ 1 := le_max_of_le_right zero_le_one
        have hb2 : max (‖b‖ ^ 2) (max ‖a‖ 1 * ‖b‖) ≤ max ‖a‖ 1 ^ 2 :=
          max_le (pow_le_pow_left₀ (norm_nonneg _) hc 2)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hc hM)
        rcases le_or_gt ‖a‖ 1 with ha1Impl | ha1Impl
        · exact hab ⟨ha1Impl, hc.trans (max_le ha1Impl le_rfl)⟩
        · rw [max_eq_left ha1Impl.le] at hb2 hn
          nlinarith [hn.trans hb2, mul_pos (pow_pos (lt_trans one_pos ha1Impl) 2) (sub_pos.2 ha1Impl)]
      have hIfPosIdentity : 1 < ‖b‖ := lt_of_le_of_lt (le_max_right _ _) hB
      have hb0Impl : b ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hIfPosIdentity; exact absurd hIfPosIdentity (not_lt.2 zero_le_one)
      have hubImpl : u (algebraMap (PadicAlgCl p) F b) = 1 := algebraMapEqOne_29 hu hb0Impl
      have hib : algebraMap (PadicAlgCl p) F b ≠ 0 := (octic_map_nonzero _).2 hb0Impl
      have huy : u y = 1 := by
        rw [show y = (y - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F b by ring,
          u.map_add_eq_of_lt_right (by rw [hubImpl]; exact hDistEqBy_10), hubImpl]
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, map_zero] at huy; exact zero_ne_one huy
      refine hinf (a / b) b⁻¹ ?_ ?_ ?_ ?_
      · rw [norm_div, div_lt_one (lt_trans zero_lt_one hIfPosIdentity)]
        exact lt_of_le_of_lt (le_max_left _ _) hB
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hIfPosIdentity
      · have e : x / y - algebraMap (PadicAlgCl p) F (a / b) =
            ((x - algebraMap (PadicAlgCl p) F a) * algebraMap (PadicAlgCl p) F b -
              algebraMap (PadicAlgCl p) F a * (y - algebraMap (PadicAlgCl p) F b)) /
              (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, huy, hubImpl, one_mul, div_one]
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, hubImpl, mul_one]; exact ha
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (algebraMapLeOne_28 hu a)) hDistEqBy_10
      · have e : y⁻¹ - algebraMap (PadicAlgCl p) F b⁻¹ =
            (algebraMap (PadicAlgCl p) F b - y) / (y * algebraMap (PadicAlgCl p) F b) := by
          rw [map_inv₀]; field_simp
        rw [e, map_div₀, map_mul, huy, hubImpl, one_mul, div_one, Valuation.map_sub_swap]
        exact hDistEqBy_10
  · push Not at hx
    have hx0 : u x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hlinImpl : u (algebraMap (PadicAlgCl p) F α * x + 1) ≤ u x :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_mul]; exact mul_le_of_le_one_left' hα)
        (by rw [map_one]; exact hx.le))
    have hxy : u x < u y := by
      by_contra hc
      push Not at hc
      have e : x ^ 3 = y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y := by
        linear_combination (-1 : F) * heq
      have h2 : u (y ^ 2 + (algebraMap (PadicAlgCl p) F α * x + 1) * y) ≤ u x * u x :=
        (Valuation.map_add _ _ _).trans (max_le (by rw [map_pow, sq]; exact mul_le_mul' hc hc)
          (by rw [map_mul]; exact mul_le_mul' hlinImpl hc))
      rw [← e, map_pow, show u x ^ 3 = u x * (u x * u x) by rw [pow_succ', sq]] at h2
      exact absurd h2 (not_le.2 (bLtMul_2 hx (mul_ne_zero hx0 hx0)))
    have hy1 : 1 < u y := lt_trans hx hxy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hy1; simp at hy1
    refine hinf 0 0 (by simp) (by simp) ?_ ?_
    · rw [map_zero, sub_zero]
      apply aLtOne_4 (b := u y)
      rw [← map_mul, div_mul_cancel₀ x hy0, one_mul]; exact hxy
    · rw [map_zero, sub_zero]
      apply aLtOne_4 (b := u y)
      rw [← map_mul, inv_mul_cancel₀ hy0, map_one, one_mul]; exact hy1

theorem subSelfNormZero : CardConditionCondition_32 := by
  intro hC hG hU depInProof_134 p _ F _ _ D l α x y hl hD h1 h2
  have memComplSingletonIff_3 : α ^ 3 ≠ 27 := by
    intro h; rw [h, sub_self, norm_zero] at h2; exact zero_ne_one h2
  have hRingOfIntegers : PairSpaceCondition D := depInProof_134 p F D α x y hD memComplSingletonIff_3
  obtain ⟨hy0, hytImpl, hzt, hx2, hy3Impl, hz2⟩ := yNeTranscendental p F D α x y hD
  have hEt : ∀ i : Pt α, CharZeroMvPolynomialCondition_2 (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i) (mvPolynomialPadicAlgCl i) ∧ D (adjoinEqA x y i) ≠ 0 := by
    rintro (_ | q)
    · exact padicAlgClNeZero p F D α x y hD h1 hy0 hzt hx2 hz2
    · exact padicAlgClNeZero_3 p F D α x y hD h1 h2 q hytImpl hx2 hy3Impl
        (normIdentity_114 p α _ _ h1 h2 q.out.2.1 q.out.2.2.1 q.out.2.2.2)
  have hch : ∀ i : Pt α, ∃ H : EtaleCoordinates l D (adjoinEqA x y i) (0 : PadicAlgCl p),
      H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (castAddEqZero x y i) ∧ SubElimCondition (adjoinEqA x y i) (0 : PadicAlgCl p) (castAddEqZero x y i) :=
    fun i => hC p F D l (adjoinEqA x y i) 0 (castAddEqZero x y i) (mvPolynomialPadicAlgCl i) hl (hEt i).1 (hEt i).2
  choose H hRankLtAleph0IffIdentity hHp using hch
  have hgm : ∀ i : Pt α, ∃ w, (H i).Germ true w ∧ IsHomogeneousSubalgebraCondition p w ((H i).δ 0) ∧
      (∀ g, ∃ t : PadicAlgCl p, logLeNatAbs (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
      ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap (PadicAlgCl p) F t) < 1 :=
    fun i => hG p F D l (adjoinEqA x y i) 0 (H i) true (fun h => absurd h (by simp))
  choose w hMem_25 hwa hwv hwr using hgm
  have hE1 := fun i => (hEt i).1
  have hgeImpl := fun i => padicAlgClLeOne p F D l (adjoinEqA x y i) (castAddEqZero x y i) (mvPolynomialPadicAlgCl i) (hE1 i) (H i) (hRankLtAleph0IffIdentity i) (w i) (hMem_25 i)
  have hsize := algebraMapPadicAlgClEq p F D l α x y hl hD h1 h2 hRingOfIntegers hE1 H hRankLtAleph0IffIdentity hHp w hMem_25 hwa hwv hwr
  have hValuationIdentity_110 : ∀ i, valuationInProof_5 (w i) = valuationInProof_5 (w none) := fun i => valuationIdentity_195 _ _ (hsize i none)
  have hsum := primrecSuccEqZero_27 p F D l α x y hl hD h1 h2 hRingOfIntegers hE1 H hRankLtAleph0IffIdentity hHp w hMem_25 hwa hwv hwr
  have hreg := valuationLtOne_172 p F D l α x y hl hD h1 h2 hRingOfIntegers hE1 H hRankLtAleph0IffIdentity hHp w hMem_25 hwa hwv hwr
  have hKerFreeIdentity := kerFree p F D l α x y hl hD h1 h2 hRingOfIntegers hE1 H hRankLtAleph0IffIdentity hHp
  have valuationCondition_94 := subalgebraDistinct_9 p F D l α x y hl hD h1 h2 hRingOfIntegers hE1 H hRankLtAleph0IffIdentity hHp
  have hallImpl := primrecSuccIff_49 p F D l α x y hl hD h1 h2 hRingOfIntegers hE1 H hRankLtAleph0IffIdentity hHp
  have hValuationIdentity_23 : IsHomogeneousSubalgebraCondition p (valuationInProof_5 (w none)) ((H none).δ 0) := valuationInProof_83 (hwa none)
  have finsuppSingle_53 : valuationInProof_5 (w none) (p : F) < 1 := by
    apply valuationLtOne_106
    have hp := ((hgeImpl none).1 (p : PadicAlgCl p)).1
    rw [map_natCast] at hp
    rw [hp]
    have hlt : ‖(p : PadicAlgCl p)‖ < 1 := by
      have := PadicAlgCl.norm_extends p (p : ℚ_[p])
      rw [map_natCast] at this
      rw [this]; exact Padic.norm_p_lt_one
    have hpos : 0 < ‖(p : PadicAlgCl p)‖ := by
      rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact Real.log_neg hpos hlt
  have hcompat : ∀ i : Pt α, ∃ φ : F, ∀ g, valuationInProof_5 (w none) ((H i).δ 0 g - (H none).δ 0 g - φ * D g) ≤
      valuationInProof_5 (w none) (p : F) * valuationInProof_5 (w none) g := by
    intro i
    have hapiImpl : IsHomogeneousSubalgebraCondition p (valuationInProof_5 (w none)) ((H i).δ 0) := by
      rw [← hValuationIdentity_110 i]; exact valuationInProof_83 (hwa i)
    exact hU p F D (adjoinEqA x y none) (castAddEqZero x y none) (mvPolynomialPadicAlgCl none) (valuationInProof_5 (w none)) ((H none).δ 0) ((H i).δ 0)
      (hEt none).1 (hHp none) (hEt none).2 (primrecSuccEqZero_12 _)
      (fun t => by rw [valuationIdentity_243]; exact ((hgeImpl none).1 t).1) (hgeImpl none).2.1 (hgeImpl none).2.2
      hValuationIdentity_23 hapiImpl (fun t => by rw [(H none).coeffEqSupport, (H i).coeffEqSupport])
  let S0 : DualNumberInProof p (PadicAlgCl p) F D :=
    { finsuppStrictBound := valuationInProof_5 (w none)
      δ0 := (H none).δ 0
      Dir := Pt α
      w := w
      δ := fun i => (H i).δ 0
      small := finsuppSingle_53
      hPrimrecSuccEqZero := primrecSuccEqZero_12 _
      size := fun i g => by rw [valuationIdentity_243]; exact hsize i none g
      const := fun i c => ((hgeImpl i).1 c).2
      scale := fun g => by
        obtain ⟨t, ht, ht0Impl⟩ := hwv none g
        refine ⟨t, valuationIdentity_177 _ ?_ ?_⟩
        · rw [← ht0Impl]; simp
        · rw [ht, ((hgeImpl none).1 t).1]
      value := hwr
      fin := fun g => (hsum g).1
      sum := fun g => (hsum g).2
      regular := hreg
      subgroupEquivIdentity := hValuationIdentity_23
      ap := hwa
      compat := hcompat }
  refine ⟨{ V := Unit
            finite := inferInstance
            root := ()
            S := fun _ => S0
            I := Pt α
            z := adjoinEqA x y
            c := fun _ => 0
            H := H
            polynomialInProof := fun e => (e.2, true)
            inj := ?_
            gEqInl := ?_
            germ := fun e => ⟨hMem_25 e.2, rfl⟩
            dirInProof := hKerFreeIdentity
            two := fun _ => ⟨fun _ => none, fun _ h => absurd rfl h⟩
            conn := fun _ => Relation.ReflTransGen.refl
            mvPolynomialLeFinrank := valuationCondition_94
            all := hallImpl }, fun i => ⟨castAddEqZero x y i, mvPolynomialPadicAlgCl i, (hEt i).1, hRankLtAleph0IffIdentity i, hHp i⟩⟩
  · rintro ⟨⟨⟩, d⟩ ⟨⟨⟩, d'⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    rfl
  · intro i b hb
    cases b
    · exact absurd rfl (hb rfl)
    · exact ⟨⟨(), i⟩, rfl⟩

end ringOfIntegersInProof

theorem ringOfIntegersInProof : CardConditionCondition_32 := by
  exact ringOfIntegersInProof.subSelfNormZero

end Arithmetic.PadicValuationGraphs
end
end

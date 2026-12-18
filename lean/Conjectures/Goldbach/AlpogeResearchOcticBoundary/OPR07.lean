import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR06

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module TwoAdicOcticApproximation.K1SubPos -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

def EEImpl {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem powIdentity_847 {B : Type} [CommRing B] (x t z z1Impl z2Impl al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : z1Impl ^ 8 = -1)
    (h2 : z2Impl ^ 8 = -1) (ha : al ^ 4 = 2) :
    EEImpl al (x ^ 2 + (z1Impl * t) ^ 2 - al * (z * z2Impl)) (z * z2Impl) (x * (z1Impl * t)) =
      EEImpl al (z ^ 2 + z2Impl ^ 2 - al * (x * (z1Impl * t))) (x * (z1Impl * t)) (z * z2Impl) := by
  unfold EEImpl
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * z2Impl) ^ 4 - (x * (z1Impl * t)) ^ 4) * ha

theorem boxCondition_11 {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (z1Impl z2Impl al : F) (h1 : z1Impl ^ 8 = -1)
    (h2 : z2Impl ^ 8 = -1) (ha : al ^ 4 = 2) (q1Impl : a 0 ^ 2 + (z1Impl * a 1) ^ 2 - al * (a 2 * z2Impl) = 0)
    (q2Impl : a 2 ^ 2 + z2Impl ^ 2 - al * (a 0 * (z1Impl * a 1)) = 0) : BoxCondition_2 (algebraMapIff a) := by
  refine ⟨1, al, a 0, z1Impl * a 1, a 2, z2Impl, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [algebraMapIff]
  · simp [algebraMapIff, mul_pow, h1]
  · simp [algebraMapIff]
  · simp [algebraMapIff, h2, h3]
  · linear_combination q1Impl
  · linear_combination q2Impl

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
omit [IsAlgClosed K] in
theorem nonnegativeEqOne_2 {z : (subringInProof_32 K t)} (hz : z ^ 8 = -1) : pairedWronskianRatio z = 1 := by
  have := congrArg pairedWronskianRatio hz
  rw [primrecSuccNonneg_2, nonnegativeIdentity, nonnegativeEqOne] at this
  exact (pow_eq_one_iff_of_nonneg (isOfFinOrderLeSpan z) (by norm_num)).1 this

omit [IsAlgClosed K] in
theorem nonnegativeIdentity_20 (C : RealDepData K t) {al : (subringInProof_32 K t)} (ha : al ^ 4 = 2) : pairedWronskianRatio al ^ 4 = 1 / 2 ∧ 0 < pairedWronskianRatio al ∧ 1 / 2 < pairedWronskianRatio al ^ 2 := by
  have s4Impl : pairedWronskianRatio al ^ 4 = 1 / 2 := by rw [← primrecSuccNonneg_2, ha, C.n2Impl]
  have s0 : 0 < pairedWronskianRatio al := by
    rcases (isOfFinOrderLeSpan al).lt_or_eq with h | h
    · exact h
    · rw [← h] at s4Impl; norm_num at s4Impl
  have s1 := succGt al
  refine ⟨s4Impl, s0, ?_⟩
  by_contra h
  push Not at h
  nlinarith [sq_nonneg (pairedWronskianRatio al), mul_nonneg (sq_nonneg (pairedWronskianRatio al)) (sub_nonneg.2 h)]

omit [IsAlgClosed K] in
theorem mapSubMapOneEq (C : RealDepData K t) (hx : pairedWronskianRatio (C.x - (sumIffAeval K t)) < 1) (hz : pairedWronskianRatio (C.z - 1) < 1) (R : KillingFormToSubmoduleCondition K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

omit [IsAlgClosed K] in
theorem generalType_3 (C : RealDepData K t) {z1Impl z2Impl al IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 : (subringInProof_32 K t)} (c1 : addSubgroupLam z1Impl) (c2 : addSubgroupLam z2Impl) (caImpl : addSubgroupLam al)
    (h1 : z1Impl ^ 8 = -1) (h2 : z2Impl ^ 8 = -1) (ha : al ^ 4 = 2) (hx : pairedWronskianRatio (C.x - (sumIffAeval K t)) < 1) (hz : pairedWronskianRatio (C.z - 1) < 1)
    (e1 : IsNoetherianRingIsAlgebraicCondition = C.x ^ 2 + (z1Impl * (sumIffAeval K t)) ^ 2 - al * (C.z * z2Impl)) (e2 : valuationSubringInProof_4 = C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (z1Impl * (sumIffAeval K t))))
    (b1Impl : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition < pairedWronskianRatio (2 * al)) (b2Impl : pairedWronskianRatio valuationSubringInProof_4 < pairedWronskianRatio (2 * al)) : IsNoetherianRingIsAlgebraicCondition = 0 ∧ valuationSubringInProof_4 = 0 := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  have g1 : subgroupEquiv 2 IsNoetherianRingIsAlgebraicCondition := by rw [e1]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)
  have g2 : subgroupEquiv 2 valuationSubringInProof_4 := by rw [e2]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)
  have e := powIdentity_847 C.x (sumIffAeval K t) C.z z1Impl z2Impl al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨s4Impl, s0, hs2Impl⟩ := nonnegativeIdentity_20 C ha
  have coreInProof_15 : pairedWronskianRatio (2 * al) = pairedWronskianRatio al / 2 := by rw [(addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, C.n2Impl]; ring
  by_contra hNeInProof
  obtain ⟨π, twoInProof_3, hπ⟩ := primrecSuccNonneg_4 IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4
  have hp : 0 < pairedWronskianRatio π := by
    rw [hπ]
    by_cases q1Impl : IsNoetherianRingIsAlgebraicCondition = 0
    · exact (nonnegativePos fun q2Impl => hNeInProof ⟨q1Impl, q2Impl⟩).trans_le (le_max_right _ _)
    · exact (nonnegativePos q1Impl).trans_le (le_max_left _ _)
  have hAlgebraMapNeZero_2 : π ≠ 0 := nonnegativeNeZero hp
  have hm : pairedWronskianRatio π < pairedWronskianRatio al / 2 := by rw [hπ, ← coreInProof_15]; exact max_lt b1Impl b2Impl
  obtain ⟨q1Impl, valuationEqOne_5, -, hTwoMulIdentity⟩ := twoInProof_3.mulIdentity_10 ((le_max_left _ _).trans_eq hπ.symm : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition ≤ pairedWronskianRatio π)
  obtain ⟨q2Impl, toFunInvFun_2, -, hGt_30⟩ := twoInProof_3.mulIdentity_10 ((le_max_right _ _).trans_eq hπ.symm : pairedWronskianRatio valuationSubringInProof_4 ≤ pairedWronskianRatio π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * z2Impl) ^ 3 * q1Impl - (C.x * (z1Impl * (sumIffAeval K t))) ^ 3 * q2Impl) =
      -((2 ^ 3 * al * π) * ((C.x * (z1Impl * (sumIffAeval K t))) * (C.z * z2Impl) ^ 2 * q2Impl - (C.z * z2Impl) * (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q1Impl) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q2Impl ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * z2Impl) ^ 2 * q2Impl ^ 2 - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q1Impl ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * z2Impl) * q1Impl ^ 3 - (C.x * (z1Impl * (sumIffAeval K t))) * q2Impl ^ 3) +
        π ^ 4 * (q1Impl ^ 4 - q2Impl ^ 4)) := by
    rw [valuationEqOne_5, toFunInvFun_2] at e
    unfold EEImpl at e
    linear_combination e
  have hc4Impl : addSubgroupLam (2 ^ 2 * al ^ 3 * π) := (((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul (caImpl.pow 3)).mul twoInProof_3
  have ofNatCond : pairedWronskianRatio (2 ^ 2 * al ^ 3 * π) = pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := by
    rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul (caImpl.pow 3)).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]; ring
  have t1 : ∀ g, pairedWronskianRatio ((2 ^ 3 * al * π) * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 3).mul caImpl).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 3).primrecSuccNonneg_3, primrecSuccNonneg_2, C.n2Impl]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 hs2Impl)]
  have t2 : ∀ g, pairedWronskianRatio ((2 * al ^ 2 * π ^ 2) * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [((addSubgroupLam.contDiffAtEqFderiv_2 2).mul (caImpl.pow 2)).primrecSuccNonneg_3, (addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < pairedWronskianRatio al - 2 * pairedWronskianRatio π)]
  have t3Impl : ∀ g, pairedWronskianRatio ((2 ^ 2 * π ^ 2) * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
    have : pairedWronskianRatio π < pairedWronskianRatio al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 hs2Impl)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have univPiFinset : ∀ g, pairedWronskianRatio ((2 ^ 2 * al * π ^ 3) * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul caImpl).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < pairedWronskianRatio al - pairedWronskianRatio π)
      (by linarith : (0 : ℝ) < pairedWronskianRatio al + pairedWronskianRatio π))]
  have ltOfLeOfNeSubAddCancel : ∀ g, pairedWronskianRatio (π ^ 4 * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [primrecSuccNonneg_2]
    have hd : (0 : ℝ) < pairedWronskianRatio al / 2 - pairedWronskianRatio π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : pairedWronskianRatio ((C.z * z2Impl) ^ 3 * q1Impl - (C.x * (z1Impl * (sumIffAeval K t))) ^ 3 * q2Impl) < 1 := by
    refine hc4Impl.nonnegativeLtOne ?_
    rw [key, nonnegativeIdentity, ofNatCond]
    exact nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (t1 _) (t2 _)) (t3Impl _)) (univPiFinset _)) (ltOfLeOfNeSubAddCancel _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, q1Impl), (2, q2Impl)] ⟨hTwoMulIdentity 2 g1, hGt_30 2 g2⟩
  have isAlgebraicIff : ∀ v, R.ρ v q1Impl = 0 ∧ R.ρ v q2Impl = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, ez⟩ := mapSubMapOneEq C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, ez, one_mul] at e0
    have n1 : R.ρ v z1Impl ≠ 0 := R.nz c1 (nonnegativeEqOne_2 h1) v
    have n2Impl : R.ρ v z2Impl ≠ 0 := R.nz c2 (nonnegativeEqOne_2 h2) v
    have mvPolynomialInProof := submoduleCompletion.aevalIff (y := R.ρ v z2Impl ^ 3 * R.ρ v q1Impl) (x := R.ρ v z1Impl ^ 3 * R.ρ v q2Impl) (R.submoduleMembership_4 v) (submoduleCompletion.topInProof_8 6)
      ((submoduleCompletion.H.comapIdentity (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c1 v) 3)).mul (r2.1 v))
      ((submoduleCompletion.H.comapIdentity (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have k2Impl : R.ρ v q2Impl = 0 := (mul_eq_zero.1 mvPolynomialInProof).resolve_left (pow_ne_zero 3 n1)
    rw [k2Impl, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 n2Impl), k2Impl⟩
  have l1 : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition < pairedWronskianRatio π := by rw [valuationEqOne_5]; exact twoInProof_3.valuationStrictBound_2 hAlgebraMapNeZero_2 ((R.ker q1Impl).2 fun v => (isAlgebraicIff v).1)
  have l2Impl : pairedWronskianRatio valuationSubringInProof_4 < pairedWronskianRatio π := by rw [toFunInvFun_2]; exact twoInProof_3.valuationStrictBound_2 hAlgebraMapNeZero_2 ((R.ker q2Impl).2 fun v => (isAlgebraicIff v).2)
  have := max_lt l1 l2Impl
  rw [← hπ] at this
  exact lt_irrefl _ this

omit [IsAlgClosed K] in
theorem nonnegativeIdentity_10 (C : RealDepData K t) {z1Impl z2Impl : (subringInProof_32 K t)} (c1 : addSubgroupLam z1Impl) (c2 : addSubgroupLam z2Impl) (h1 : z1Impl ^ 8 = -1) (h2 : z2Impl ^ 8 = -1)
    (hx : pairedWronskianRatio (C.x - (sumIffAeval K t)) < 1) (hz : pairedWronskianRatio (C.z - 1) < 1) :
    pairedWronskianRatio (C.z * z2Impl) = 1 ∧ pairedWronskianRatio (C.x * (z1Impl * (sumIffAeval K t))) = 1 := by
  constructor
  · have := C.mvPolynomialIffMatrix (u := C.z * z2Impl) (g := 1) fun R v => by
      rw [map_mul, (mapSubMapOneEq C hx hz R v).2, one_mul]; exact R.nz c2 (nonnegativeEqOne_2 h2) v
    simpa [nonnegativeEqOne] using this
  · have := C.mvPolynomialIffMatrix (u := C.x * (z1Impl * (sumIffAeval K t))) (g := 1) fun R v => by
      rw [map_mul, map_mul, (mapSubMapOneEq C hx hz R v).1]
      exact mul_ne_zero (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)) (mul_ne_zero (R.nz c1 (nonnegativeEqOne_2 h1) v) (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)))
    simpa [nonnegativeEqOne] using this

omit [IsAlgClosed K] in
theorem qEqNonnegative {π Q e w : (subringInProof_32 K t)} (twoInProof_3 : addSubgroupLam π) (ce : addSubgroupLam e) (hw : pairedWronskianRatio w = 1) (hQ : pairedWronskianRatio Q ≤ pairedWronskianRatio π)
    (h : pairedWronskianRatio (Q - e * w) < pairedWronskianRatio π) : ∃ q f, Q = π * q ∧ e = π * f ∧ addSubgroupLam f ∧ pairedWronskianRatio (q - f * w) < 1 := by
  have he : pairedWronskianRatio e ≤ pairedWronskianRatio π := by
    have : pairedWronskianRatio (e * w) ≤ pairedWronskianRatio π := by
      have := nonnegativeLeR hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.primrecSuccNonneg_3, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := twoInProof_3.mulIdentity_10 he
  obtain ⟨q, rfl, -, -⟩ := twoInProof_3.mulIdentity_10 hQ
  refine ⟨q, f, rfl, rfl, cf ce, twoInProof_3.nonnegativeLtOne ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem powStrictBound_97 {s m : ℝ} (s0 : 0 < s) (hs2Impl : 1 / 2 < s ^ 2) (s4Impl : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (hsmImpl : 2 * s * m < 1) (_m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 hs2Impl)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have hMulLtN : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

omit [IsAlgClosed K] in
theorem htdefLeTrans (C : RealDepData K t) {z1Impl z2Impl al e1 e2 : (subringInProof_32 K t)} (c1 : addSubgroupLam z1Impl) (c2 : addSubgroupLam z2Impl) (caImpl : addSubgroupLam al) (k1InProof : addSubgroupLam e1)
    (k1InProof_2 : addSubgroupLam e2) (h1 : z1Impl ^ 8 = -1) (h2 : z2Impl ^ 8 = -1) (ha : al ^ 4 = 2) (hx : pairedWronskianRatio (C.x - (sumIffAeval K t)) < 1)
    (hz : pairedWronskianRatio (C.z - 1) < 1) (b1Impl : pairedWronskianRatio (al * e1) < pairedWronskianRatio (2 : (subringInProof_32 K t))) (b2Impl : pairedWronskianRatio (al * e2) < pairedWronskianRatio (2 : (subringInProof_32 K t)))
    (r1 : pairedWronskianRatio (C.x ^ 2 + (z1Impl * (sumIffAeval K t)) ^ 2 - al * (C.z * z2Impl) - e1 * (C.z * z2Impl)) < pairedWronskianRatio (2 * al))
    (r2 : pairedWronskianRatio (C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (z1Impl * (sumIffAeval K t))) - e2 * (C.x * (z1Impl * (sumIffAeval K t)))) < pairedWronskianRatio (2 * al)) :
    ∃ w1Impl w2Impl : (subringInProof_32 K t), addSubgroupLam w1Impl ∧ addSubgroupLam w2Impl ∧ w1Impl ^ 8 = -1 ∧ w2Impl ^ 8 = -1 ∧ C.x ^ 2 + (w1Impl * (sumIffAeval K t)) ^ 2 - al * (C.z * w2Impl) = 0 ∧
      C.z ^ 2 + w2Impl ^ 2 - al * (C.x * (w1Impl * (sumIffAeval K t))) = 0 := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  obtain ⟨s4Impl, s0, hs2Impl⟩ := nonnegativeIdentity_20 C ha
  have coreInProof_15 : pairedWronskianRatio (2 * al) = pairedWronskianRatio al / 2 := by rw [(addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, C.n2Impl]; ring
  have hMulIdentity_243 : addSubgroupLam (2 * al) := (addSubgroupLam.contDiffAtEqFderiv_2 2).mul caImpl
  have s1 : pairedWronskianRatio al < 1 := by nlinarith [succGt al]
  obtain ⟨nW, instIsUltrametricDistMatrix⟩ := nonnegativeIdentity_10 C c1 c2 h1 h2 hx hz
  set IsNoetherianRingIsAlgebraicCondition := C.x ^ 2 + (z1Impl * (sumIffAeval K t)) ^ 2 - al * (C.z * z2Impl) with k1InProof_4
  set valuationSubringInProof_4 := C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (z1Impl * (sumIffAeval K t))) with valuationSubringInProof_141
  have g1 : subgroupEquiv 2 IsNoetherianRingIsAlgebraicCondition := by rw [k1InProof_4]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)
  have g2 : subgroupEquiv 2 valuationSubringInProof_4 := by rw [valuationSubringInProof_141]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)
  have e := powIdentity_847 C.x (sumIffAeval K t) C.z z1Impl z2Impl al C.eq h1 h2 ha
  rw [← k1InProof_4, ← valuationSubringInProof_141] at e
  have hPowBoundIdentity_8 : pairedWronskianRatio e1 < 1 / (2 * pairedWronskianRatio al) := by
    rw [caImpl.primrecSuccNonneg_3, C.n2Impl] at b1Impl; rw [lt_div_iff₀ (by positivity)]; linarith
  have hAddBoundIdentity_5 : pairedWronskianRatio e2 < 1 / (2 * pairedWronskianRatio al) := by
    rw [caImpl.primrecSuccNonneg_3, C.n2Impl] at b2Impl; rw [lt_div_iff₀ (by positivity)]; linarith
  have hq1Impl : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition < 1 / (2 * pairedWronskianRatio al) := by
    have : pairedWronskianRatio (e1 * (C.z * z2Impl)) < 1 / (2 * pairedWronskianRatio al) := by rw [k1InProof.primrecSuccNonneg_3, nW, mul_one]; exact hPowBoundIdentity_8
    have hh := nonnegativeLtR (r1.trans_le (by rw [coreInProof_15]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have hq2Impl : pairedWronskianRatio valuationSubringInProof_4 < 1 / (2 * pairedWronskianRatio al) := by
    have : pairedWronskianRatio (e2 * (C.x * (z1Impl * (sumIffAeval K t)))) < 1 / (2 * pairedWronskianRatio al) := by rw [k1InProof_2.primrecSuccNonneg_3, instIsUltrametricDistMatrix, mul_one]; exact hAddBoundIdentity_5
    have hh := nonnegativeLtR (r2.trans_le (by rw [coreInProof_15]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition) (pairedWronskianRatio valuationSubringInProof_4)) (pairedWronskianRatio (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := generalType_3 C c1 c2 caImpl h1 h2 ha hx hz k1InProof_4 valuationSubringInProof_141 ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨z1Impl, z2Impl, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨q1Impl, f1, valuationEqOne_5, -, hLeMaxLeftTransEq, d1⟩ := qEqNonnegative hMulIdentity_243 k1InProof nW ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨q2Impl, f2, toFunInvFun_2, -, hLeMaxRightTransEq, d2⟩ := qEqNonnegative hMulIdentity_243 k1InProof_2 instIsUltrametricDistMatrix ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : (subringInProof_32 K t)) ^ 4 * (((C.z * z2Impl) ^ 2 * q1Impl * (C.z * z2Impl + q1Impl) - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q2Impl * (C.x * (z1Impl * (sumIffAeval K t)) + q2Impl)) +
        (2 * (q1Impl ^ 4 - q2Impl ^ 4) + 2 ^ 2 * ((C.z * z2Impl) * q1Impl ^ 3 - (C.x * (z1Impl * (sumIffAeval K t))) * q2Impl ^ 3) +
          2 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q2Impl ^ 2) -
          al ^ 2 * ((C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q1Impl ^ 2 - (C.z * z2Impl) ^ 2 * q2Impl ^ 2) -
          al ^ 2 * ((C.z * z2Impl) * (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q1Impl - (C.x * (z1Impl * (sumIffAeval K t))) * (C.z * z2Impl) ^ 2 * q2Impl))) = 0 := by
      rw [valuationEqOne_5, toFunInvFun_2] at e
      unfold EEImpl at e
      linear_combination e - (16 * (q1Impl ^ 4 - q2Impl ^ 4) + 32 * ((C.z * z2Impl) * q1Impl ^ 3 - (C.x * (z1Impl * (sumIffAeval K t))) * q2Impl ^ 3) +
        24 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q2Impl ^ 2) +
        8 * ((C.z * z2Impl) ^ 3 * q1Impl - (C.x * (z1Impl * (sumIffAeval K t))) ^ 3 * q2Impl)) * ha
    have keyImpl := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.valueNeZero_38)
    have smImpl : ∀ g : (subringInProof_32 K t), pairedWronskianRatio (2 * g) < 1 := fun g => (nonnegativeBound _ _).trans_lt (by rw [C.n2Impl]; norm_num)
    have uniformBounds_64 : ∀ g : (subringInProof_32 K t), pairedWronskianRatio (2 ^ 2 * g) < 1 := fun g => (nonnegativeBound _ _).trans_lt (by rw [primrecSuccNonneg_2, C.n2Impl]; norm_num)
    have hNonnegativeEqNonnegativeBound : ∀ g : (subringInProof_32 K t), pairedWronskianRatio (al ^ 2 * g) < 1 := fun g => (nonnegativeBound _ _).trans_lt (by
      rw [primrecSuccNonneg_2]; nlinarith [isOfFinOrderLeSpan al])
    have hw : pairedWronskianRatio ((C.z * z2Impl) ^ 2 * q1Impl * (C.z * z2Impl + q1Impl) - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q2Impl * (C.x * (z1Impl * (sumIffAeval K t)) + q2Impl)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left keyImpl, nonnegativeIdentity]
      exact nonnegativeLtR_2 (nonnegativeLtR_2 (nonnegativeLtR (nonnegativeLtR (smImpl _) (uniformBounds_64 _)) (smImpl _)) (hNonnegativeEqNonnegativeBound _)) (hNonnegativeEqNonnegativeBound _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have e1' := R.z d1 v
    have e2' := R.z d2 v
    obtain ⟨ex, ez⟩ := mapSubMapOneEq C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, ez, one_mul] at e0 e1' e2'
    rw [sub_eq_zero.1 e1', sub_eq_zero.1 e2'] at e0
    have n1 : R.ρ v z1Impl ≠ 0 := R.nz c1 (nonnegativeEqOne_2 h1) v
    have n2Impl : R.ρ v z2Impl ≠ 0 := R.nz c2 (nonnegativeEqOne_2 h2) v
    have mvPolynomialInProof := submoduleCompletion.aevalIff (y := R.ρ v z2Impl ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v z1Impl ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.submoduleMembership_4 v) (submoduleCompletion.topInProof_8 8)
      (submoduleCompletion.H.comapIdentity (mul_mem (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c1 v) 4) (mul_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxRightTransEq v)
        (add_mem (one_mem _) (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxRightTransEq v)))))
      (submoduleCompletion.H.comapIdentity (mul_mem (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c2 v) 4) (mul_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxLeftTransEq v)
        (add_mem (one_mem _) (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxLeftTransEq v))))) (by linear_combination e0) (by norm_num)
    have k2Impl := (mul_eq_zero.1 mvPolynomialInProof).resolve_left (pow_ne_zero 4 n1)
    have k1Impl : R.ρ v z2Impl ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v z1Impl ^ 4 * k2Impl
    have k1' := (mul_eq_zero.1 k1Impl).resolve_left (pow_ne_zero 4 n2Impl)
    have ch : ∀ f q w : (subringInProof_32 K t), addSubgroupLam f → pairedWronskianRatio (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        pairedWronskianRatio q < 1 ∨ pairedWronskianRatio (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have existsNumberFieldFinrank : pairedWronskianRatio f < 1 := R.hOneStrictBound f cf v k
        have := nonnegativeLtR d ((nonnegativeBound f w).trans_lt existsNumberFieldFinrank)
        rwa [sub_add_cancel] at this
      · right
        have existsNumberFieldFinrank : pairedWronskianRatio (1 + f) < 1 := R.hOneStrictBound (1 + f) (addSubgroupLam.ackMembership.add cf) v (by rw [map_add, map_one]; exact k)
        have := nonnegativeLtR d ((nonnegativeBound (1 + f) w).trans_lt existsNumberFieldFinrank)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have hPowEqNegPow : ∀ {z : (subringInProof_32 K t)}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨w2Impl, mvPolynomialSubmoduleMatrixGt, hw2Impl, sq2Impl, hLocBoundIdentity⟩ : ∃ w2Impl : (subringInProof_32 K t), addSubgroupLam w2Impl ∧ w2Impl ^ 8 = -1 ∧ w2Impl ^ 2 = z2Impl ^ 2 ∧
        pairedWronskianRatio (C.x ^ 2 + (z1Impl * (sumIffAeval K t)) ^ 2 - al * (C.z * w2Impl)) < pairedWronskianRatio (2 * al) := by
      rcases ch _ _ _ hLeMaxLeftTransEq d1 k1' with h | h
      · exact ⟨z2Impl, c2, h2, rfl, by rw [← k1InProof_4, valuationEqOne_5]; exact hMulIdentity_243.valuationStrictBound_2 (nonnegativeNeZero (by rw [coreInProof_15]; linarith)) h⟩
      · refine ⟨-z2Impl, c2.existsCharZeroIsAlgClosed, hPowEqNegPow h2, neg_sq z2Impl, ?_⟩
        rw [show C.x ^ 2 + (z1Impl * (sumIffAeval K t)) ^ 2 - al * (C.z * -z2Impl) = IsNoetherianRingIsAlgebraicCondition + 2 * al * (C.z * z2Impl) by rw [k1InProof_4]; ring, valuationEqOne_5,
          show 2 * al * q1Impl + 2 * al * (C.z * z2Impl) = 2 * al * (q1Impl + C.z * z2Impl) by ring]
        exact hMulIdentity_243.valuationStrictBound_2 (nonnegativeNeZero (by rw [coreInProof_15]; linarith)) h
    obtain ⟨w1Impl, submoduleSubmoduleGt, hw1, sq1Impl, hZModIdentity_8⟩ : ∃ w1Impl : (subringInProof_32 K t), addSubgroupLam w1Impl ∧ w1Impl ^ 8 = -1 ∧ w1Impl ^ 2 = z1Impl ^ 2 ∧
        pairedWronskianRatio (C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (w1Impl * (sumIffAeval K t)))) < pairedWronskianRatio (2 * al) := by
      rcases ch _ _ _ hLeMaxRightTransEq d2 k2Impl with h | h
      · exact ⟨z1Impl, c1, h1, rfl, by rw [← valuationSubringInProof_141, toFunInvFun_2]; exact hMulIdentity_243.valuationStrictBound_2 (nonnegativeNeZero (by rw [coreInProof_15]; linarith)) h⟩
      · refine ⟨-z1Impl, c1.existsCharZeroIsAlgClosed, hPowEqNegPow h1, neg_sq z1Impl, ?_⟩
        rw [show C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (-z1Impl * (sumIffAeval K t))) = valuationSubringInProof_4 + 2 * al * (C.x * (z1Impl * (sumIffAeval K t))) by rw [valuationSubringInProof_141]; ring, toFunInvFun_2,
          show 2 * al * q2Impl + 2 * al * (C.x * (z1Impl * (sumIffAeval K t))) = 2 * al * (q2Impl + C.x * (z1Impl * (sumIffAeval K t))) by ring]
        exact hMulIdentity_243.valuationStrictBound_2 (nonnegativeNeZero (by rw [coreInProof_15]; linarith)) h
    have s1' : (w1Impl * (sumIffAeval K t)) ^ 2 = (z1Impl * (sumIffAeval K t)) ^ 2 := by rw [mul_pow, mul_pow, sq1Impl]
    obtain ⟨a1, a2⟩ := generalType_3 C submoduleSubmoduleGt mvPolynomialSubmoduleMatrixGt caImpl hw1 hw2Impl ha hx hz rfl rfl (by rw [s1']; exact hLocBoundIdentity)
      (by rw [sq2Impl]; exact hZModIdentity_8)
    exact ⟨w1Impl, w2Impl, submoduleSubmoduleGt, mvPolynomialSubmoduleMatrixGt, hw1, hw2Impl, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, twoInProof_3, hπ⟩ := primrecSuccNonneg_4 IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4
    have hp : pairedWronskianRatio (2 * al) < pairedWronskianRatio π := hπ ▸ hM
    have hp0 : 0 < pairedWronskianRatio π := (isOfFinOrderLeSpan _).trans_lt hp
    have hAlgebraMapNeZero_2 : π ≠ 0 := nonnegativeNeZero hp0
    have hm1 : pairedWronskianRatio π < 1 / (2 * pairedWronskianRatio al) := by rw [hπ]; exact max_lt hq1Impl hq2Impl
    rw [coreInProof_15] at hp
    have hsmImpl : 2 * pairedWronskianRatio al * pairedWronskianRatio π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨q1Impl, f1, valuationEqOne_5, -, hLeMaxLeftTransEq, d1⟩ := qEqNonnegative twoInProof_3 k1InProof nW ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [coreInProof_15]; exact hp))
    obtain ⟨q2Impl, f2, toFunInvFun_2, -, hLeMaxRightTransEq, d2⟩ := qEqNonnegative twoInProof_3 k1InProof_2 instIsUltrametricDistMatrix ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [coreInProof_15]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q2Impl ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * z2Impl) ^ 3 * q1Impl - (C.x * (z1Impl * (sumIffAeval K t))) ^ 3 * q2Impl) +
          (2 ^ 3 * al * π) * ((C.x * (z1Impl * (sumIffAeval K t))) * (C.z * z2Impl) ^ 2 * q2Impl - (C.z * z2Impl) * (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q1Impl) +
          (2 ^ 2 * π ^ 2) * ((C.z * z2Impl) ^ 2 * q2Impl ^ 2 - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q1Impl ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * z2Impl) * q1Impl ^ 3 - (C.x * (z1Impl * (sumIffAeval K t))) * q2Impl ^ 3) + π ^ 4 * (q1Impl ^ 4 - q2Impl ^ 4)) := by
      rw [valuationEqOne_5, toFunInvFun_2] at e
      unfold EEImpl at e
      linear_combination e
    have hc6Impl : addSubgroupLam (2 * al ^ 2 * π ^ 2) := ((addSubgroupLam.contDiffAtEqFderiv_2 2).mul (caImpl.pow 2)).mul (twoInProof_3.pow 2)
    have dvdRflAlg : pairedWronskianRatio (2 * al ^ 2 * π ^ 2) = pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := by
      rw [((addSubgroupLam.contDiffAtEqFderiv_2 2).mul (caImpl.pow 2)).primrecSuccNonneg_3, (addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]; ring
    have u1 : ∀ g, pairedWronskianRatio ((2 ^ 2 * al ^ 3 * π) * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul (caImpl.pow 3)).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).1]
    have primrecGtUnpair : ∀ g, pairedWronskianRatio ((2 ^ 3 * al * π) * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 3).mul caImpl).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 3).primrecSuccNonneg_3, primrecSuccNonneg_2, C.n2Impl]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).2.1]
    have wittVector : ∀ g, pairedWronskianRatio ((2 ^ 2 * π ^ 2) * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).2.2.1]
    have u4 : ∀ g, pairedWronskianRatio ((2 ^ 2 * al * π ^ 3) * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul caImpl).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).2.2.2.1]
    have hNLeT_2 : ∀ g, pairedWronskianRatio (π ^ 4 * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [primrecSuccNonneg_2]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).2.2.2.2]
    have hw : pairedWronskianRatio (3 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * (sumIffAeval K t))) ^ 2 * q2Impl ^ 2)) < 1 := by
      refine hc6Impl.nonnegativeLtOne ?_
      rw [key, nonnegativeIdentity, dvdRflAlg]
      exact nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (u1 _) (primrecGtUnpair _)) (wittVector _)) (u4 _)) (hNLeT_2 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have e1' := R.z d1 v
    have e2' := R.z d2 v
    have hK1InProof_2 : R.ρ v (2 : (subringInProof_32 K t)) = 0 := R.z (by rw [C.n2Impl]; norm_num) v
    have addBound : R.ρ v (3 : (subringInProof_32 K t)) = 1 := by
      rw [show (3 : (subringInProof_32 K t)) = 1 + 2 by norm_num, map_add, map_one, hK1InProof_2, add_zero]
    obtain ⟨ex, ez⟩ := mapSubMapOneEq C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, ez, one_mul, addBound] at e0 e1' e2'
    rw [sub_eq_zero.1 e1', sub_eq_zero.1 e2'] at e0
    have e3Impl := (R.G v).xEqY_15 (x := R.ρ v z2Impl * (R.ρ v f1 * R.ρ v z2Impl))
      (y := R.T v * (R.ρ v z1Impl * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v z1Impl * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v z1Impl ≠ 0 := R.nz c1 (nonnegativeEqOne_2 h1) v
    have n2Impl : R.ρ v z2Impl ≠ 0 := R.nz c2 (nonnegativeEqOne_2 h2) v
    have mvPolynomialInProof := submoduleCompletion.aevalIff (y := R.ρ v z2Impl ^ 2 * R.ρ v f1) (x := R.ρ v z1Impl ^ 2 * R.ρ v f2) (R.submoduleMembership_4 v) (submoduleCompletion.topInProof_8 4)
      (submoduleCompletion.H.comapIdentity (mul_mem (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c1 v) 2) (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxRightTransEq v)))
      (submoduleCompletion.H.comapIdentity (mul_mem (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c2 v) 2) (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxLeftTransEq v))) (by linear_combination e3Impl)
      (by norm_num)
    have k2Impl := (mul_eq_zero.1 mvPolynomialInProof).resolve_left (pow_ne_zero 2 n1)
    have k1Impl : R.ρ v z2Impl ^ 2 * R.ρ v f1 = 0 := by linear_combination e3Impl + (R.T v) ^ 4 * R.ρ v z1Impl ^ 2 * k2Impl
    have k1' := (mul_eq_zero.1 k1Impl).resolve_left (pow_ne_zero 2 n2Impl)
    have l1 : pairedWronskianRatio q1Impl < 1 := by
      have := nonnegativeLtR d1 ((nonnegativeBound f1 (C.z * z2Impl)).trans_lt (R.hOneStrictBound f1 hLeMaxLeftTransEq v k1'))
      rwa [sub_add_cancel] at this
    have l2Impl : pairedWronskianRatio q2Impl < 1 := by
      have := nonnegativeLtR d2 ((nonnegativeBound f2 (C.x * (z1Impl * (sumIffAeval K t)))).trans_lt (R.hOneStrictBound f2 hLeMaxRightTransEq v k2Impl))
      rwa [sub_add_cancel] at this
    have m1 : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition < pairedWronskianRatio π := by rw [valuationEqOne_5]; exact twoInProof_3.valuationStrictBound_2 hAlgebraMapNeZero_2 l1
    have prodEqMul : pairedWronskianRatio valuationSubringInProof_4 < pairedWronskianRatio π := by rw [toFunInvFun_2]; exact twoInProof_3.valuationStrictBound_2 hAlgebraMapNeZero_2 l2Impl
    have := max_lt m1 prodEqMul
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.SubmoduleSubfield -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

namespace RevAtEqSelfOfLtCoeffReverseTheory
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
theorem supportEqSup (w : Valuation F Γ) (P : Polynomial K) (S : Finset ℕ) (hS : ∀ n ∉ S, P.coeff n = 0) :
    P.support.sup (fun n => w ((algebraMap K F) (P.coeff n))) = S.sup (fun n => w ((algebraMap K F) (P.coeff n))) := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn => Finset.le_sup (f := fun n => w ((algebraMap K F) (P.coeff n))) ?_
    by_contra h
    exact (Polynomial.mem_support_iff.1 hn) (hS n h)
  · refine Finset.sup_le fun n _ => ?_
    by_cases h : P.coeff n = 0
    · simp [h]
    · exact Finset.le_sup (f := fun n => w ((algebraMap K F) (P.coeff n))) (Polynomial.mem_support_iff.2 h)

theorem oneIdentity_150 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) : w t = 1 := by
  have := hw.2 Polynomial.X
  simpa using this

theorem valuationInclusion (t : F) : valuationInProof K t ⊆ valuationInProof K t⁻¹ := by
  intro w hw
  refine ⟨hw.1, fun P => ?_⟩
  have ht := oneIdentity_150 hw
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  let := invertibleOfNonzero (inv_ne_zero t0)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap K F) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [Polynomial.aeval_def, ← e, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one,
    ← Polynomial.aeval_def, hw.2 P.reverse]
  have hd : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hr : ∀ n ∉ Finset.range (P.natDegree + 1), P.reverse.coeff n = 0 := fun n hn => by
    simp at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [supportEqSup w _ _ hr, supportEqSup w _ _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hn']
    exact Finset.le_sup (f := fun n => w ((algebraMap K F) (P.coeff n))) (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    have : P.coeff n = P.reverse.coeff (P.natDegree - n) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn']
    rw [this]
    exact Finset.le_sup (f := fun n => w ((algebraMap K F) (P.reverse.coeff n))) (Finset.mem_range.2 (by omega))

theorem taylorIdentity (t : F) : valuationInProof K t⁻¹ = valuationInProof K t :=
  Set.Subset.antisymm (by simpa using valuationInclusion (K := K) t⁻¹) (valuationInclusion t)

theorem analyticAtEqEval_2 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) (g : F) (n : ℕ) : w (g / t ^ n) = w g := by
  rw [map_div₀, map_pow, oneIdentity_150 hw, one_pow, div_one]

theorem algebraicIndependentEqZero {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Le K t⁻¹ g' r ↔ Le K t g r := by
  unfold Le
  rw [taylorIdentity]
  constructor <;> intro H w hw c hc
  · have := H w hw c hc
    rwa [e, analyticAtEqEval_2 hw] at this
  · rw [e, analyticAtEqEval_2 hw]
    exact H w hw c hc

theorem iffExistsCongrAndCongrRight_2 {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : LtImpl K t⁻¹ g' r ↔ LtImpl K t g r :=
  exists_congr fun r' => and_congr_right fun _ => algebraicIndependentEqZero n e r'

theorem iffUnfoldValuation {t g : F} {r : ℝ} : Le K t (-g) r ↔ Le K t g r := by
  unfold Le
  simp only [Valuation.map_neg]

def mvPolynomialPolynomial_3 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem constantCoeffMembership : mvPolynomialPolynomial_3 0 = 2 := rfl
theorem singleInProof_4 : mvPolynomialPolynomial_3 1 = 3 := rfl
theorem valueEqZero_1288 : mvPolynomialPolynomial_3 2 = 0 := rfl
theorem oneIdentity_361 : mvPolynomialPolynomial_3 3 = 1 := rfl
theorem coeffReverseNe : ∀ i j : Fin 4, i ≠ j → mvPolynomialPolynomial_3 i ≠ mvPolynomialPolynomial_3 j := by decide

def submoduleSubfield_11 (a : Fin 4 → F) : Fin 4 → F := fun k => a (mvPolynomialPolynomial_3 k) / a 1

theorem powIdentity_931 (D : Derivation K F F) (b : Fin 4 → F) {s : F} (hs : s ≠ 0) (i j : Fin 4) :
    coordinateWronskian D (fun k => b k / s) i j = coordinateWronskian D b i j / s ^ 2 := by
  have hd : ∀ x, D (x / s) = (D x - x / s * D s) / s := fun x => by
    have e : D x = D (x / s * s) := by rw [div_mul_cancel₀ x hs]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e
    rw [eq_div_iff hs]
    linear_combination -e
  simp only [coordinateWronskian, hd]
  field_simp
  ring

section
variable [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem submoduleSubfieldIdentity_14 (hs : IndepCondition D a la) : submoduleSubfield_11 a 1 = (a 1)⁻¹ := by
  simp only [submoduleSubfield_11, singleInProof_4, hs.one, one_div]

theorem submoduleSubfieldEqPow_4 (i : Fin 4) : submoduleSubfield_11 a i = a (mvPolynomialPolynomial_3 i) / a 1 ^ 1 := by rw [pow_one]; rfl

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem submoduleSubfieldEqPow_2 (hs : IndepCondition D a la) (i j : Fin 4) :
    natDegreeEqEval D (submoduleSubfield_11 a) (-la) i j = -natDegreeEqEval D a la (mvPolynomialPolynomial_3 i) (mvPolynomialPolynomial_3 j) / a 1 ^ 2 := by
  simp only [natDegreeEqEval]
  rw [show submoduleSubfield_11 a = (fun k => a (mvPolynomialPolynomial_3 k) / a 1) from rfl, powIdentity_931 D _ (hs.bindEqAdd.ne 1)]
  show coordinateWronskian D a (mvPolynomialPolynomial_3 j) (mvPolynomialPolynomial_3 i) / a 1 ^ 2 / (algebraMap K F) (-la) = -(coordinateWronskian D a (mvPolynomialPolynomial_3 j) (mvPolynomialPolynomial_3 i) / (algebraMap K F) la) / a 1 ^ 2
  rw [map_neg, div_neg]
  ring

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem indepConditionSubmoduleSubfield (hs : IndepCondition D a la) : IndepCondition D (submoduleSubfield_11 a) (-la) := by
  have a1 := hs.bindEqAdd.ne 1
  have e8 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.bindEqAdd.eq
  have h8Impl : ∀ x : F, (x / a 1) ^ 8 = x ^ 8 * (a 1 ^ 8)⁻¹ := fun x => by rw [div_pow, div_eq_mul_inv]
  refine ⟨hs.flow, hs.aevalEqAlgebraMap, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, neg_ne_zero.2 hs.ne, ?_, ?_⟩
  · simp only [submoduleSubfield_11, constantCoeffMembership, singleInProof_4, valueEqZero_1288, oneIdentity_361, hs.one, h8Impl]
    linear_combination (-(a 1 ^ 8)⁻¹) * e8
  · intro i
    exact div_ne_zero (hs.bindEqAdd.ne _) a1
  · intro h
    simp only [submoduleSubfield_11, constantCoeffMembership, singleInProof_4, hs.one, h8Impl] at h
    have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h
    exact hs.bindEqAdd.off.1 (by linear_combination e8 + h')
  · intro h
    simp only [submoduleSubfield_11, constantCoeffMembership, valueEqZero_1288, h8Impl] at h
    exact hs.bindEqAdd.off.2.1 (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h).symm
  · intro h
    simp only [submoduleSubfield_11, constantCoeffMembership, oneIdentity_361, h8Impl, ← add_mul] at h
    have h' := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (pow_ne_zero 8 a1))
    apply hs.bindEqAdd.off.2.2
    rw [hs.one]
    linear_combination e8 + h'
  · intro i j hij
    rw [show submoduleSubfield_11 a = (fun k => a (mvPolynomialPolynomial_3 k) / a 1) from rfl, powIdentity_931 D _ a1]
    exact div_ne_zero (hs.bindEqAdd.atTopAlgebraMap _ _ (coeffReverseNe i j hij)) (pow_ne_zero 2 a1)
  · intro u hu i j hij
    have hm : ∀ k, u (submoduleSubfield_11 a k) = u (a (mvPolynomialPolynomial_3 k)) * (u (a 1))⁻¹ := fun k => by
      rw [show submoduleSubfield_11 a k = a (mvPolynomialPolynomial_3 k) / a 1 from rfl, map_div₀, div_eq_mul_inv]
    have H := hs.filterInProof_10 u hu (mvPolynomialPolynomial_3 i) (mvPolynomialPolynomial_3 j) (coeffReverseNe i j hij)
    unfold FourTermSeventhPowers.maxCoordinateValuation at H ⊢
    simp only [hm]
    refine le_antisymm (max_le (Finset.le_sup (f := fun k => u (a (mvPolynomialPolynomial_3 k)) * (u (a 1))⁻¹) (Finset.mem_univ i))
      (Finset.le_sup (f := fun k => u (a (mvPolynomialPolynomial_3 k)) * (u (a 1))⁻¹) (Finset.mem_univ j))) (Finset.sup_le fun k _ => ?_)
    have hk : u (a (mvPolynomialPolynomial_3 k)) ≤ max (u (a (mvPolynomialPolynomial_3 i))) (u (a (mvPolynomialPolynomial_3 j))) :=
      (Finset.le_sup (f := fun k => u (a k)) (Finset.mem_univ (mvPolynomialPolynomial_3 k))).trans_eq H.symm
    rcases le_max_iff.1 hk with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · exact le_max_of_le_right (mul_le_mul_left h _)
  · simp only [submoduleSubfield_11, oneIdentity_361]
    exact div_self a1
  · intro i j
    rw [submoduleSubfieldIdentity_14 hs]
    refine ⟨(algebraicIndependentEqZero 1 (submoduleSubfieldEqPow_4 i) 1).2 (hs.le (mvPolynomialPolynomial_3 i) (mvPolynomialPolynomial_3 j)).1, ?_⟩
    rw [algebraicIndependentEqZero 2 (submoduleSubfieldEqPow_2 hs i j) 1, iffUnfoldValuation]
    exact (hs.le _ _).2
  · rw [submoduleSubfieldIdentity_14 hs, iffExistsCongrAndCongrRight_2 2 (g := natDegreeEqEval D a la 0 2 - a 0 * a 2) ?_ 1]
    · exact hs.speed
    · rw [submoduleSubfieldEqPow_2 hs]
      simp only [submoduleSubfield_11, constantCoeffMembership, valueEqZero_1288, natDegreeEqEval, coordinateWronskian]
      ring

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem transcendentalInProof_15 (hs : IndepCondition D a la) : Transcendental K (a 1) := by
  intro h
  obtain ⟨c, hc⟩ := hs.aevalEqAlgebraMap.2 _ h
  apply hs.bindEqAdd.atTopAlgebraMap 1 3 (by decide)
  simp [coordinateWronskian, hs.one, ← hc]

theorem transcendentalInProof_35 (hSp : ForAllDataTranscendentalCondition) (coeffReverse : ForAllDataIndepConditionCondition) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : SubringOrderExponentTestData D) (hs : IndepCondition D a la) :
    IntermediateFieldValMaskMaskData D a la :=
  ⟨hs, hSp K F D a la h2 hs.aevalEqAlgebraMap (transcendentalInProof_15 hs), coeffReverse K F D a la h2 hwi hs⟩

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem submoduleSubfieldEqPow (hs : IndepCondition D a la) : siImpl (submoduleSubfield_11 a) = indepConditionFlow a / a 1 ^ 1 := by
  have a1 := hs.bindEqAdd.ne 1
  simp only [siImpl, indepConditionFlow, submoduleSubfield_11, valueEqZero_1288]
  field_simp

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem submoduleSubfieldEqPow_3 (hs : IndepCondition D a la) : indepConditionFlow (submoduleSubfield_11 a) = siImpl a / a 1 ^ 1 := by
  simp only [siImpl, indepConditionFlow, submoduleSubfield_11, constantCoeffMembership, singleInProof_4, hs.one]
  ring

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem submoduleSubfieldIff_5 (hs : IndepCondition D a la) : DisjointSubgroupEquivCondition K (submoduleSubfield_11 a) ↔ DisjointSubgroupEquivCondition K a := by
  unfold DisjointSubgroupEquivCondition
  rw [submoduleSubfieldIdentity_14 hs, algebraicIndependentEqZero 1 (submoduleSubfieldEqPow hs), algebraicIndependentEqZero 1 (submoduleSubfieldEqPow_3 hs)]
  exact and_comm

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem submoduleSubfieldIff_3 (hs : IndepCondition D a la) : NormedAddCommGroupInnerProduct K (submoduleSubfield_11 a) ↔ NormedAddCommGroupInnerProduct K a := by
  unfold NormedAddCommGroupInnerProduct
  rw [submoduleSubfieldIdentity_14 hs, iffExistsCongrAndCongrRight_2 1 (submoduleSubfieldEqPow hs), iffExistsCongrAndCongrRight_2 1 (submoduleSubfieldEqPow_3 hs)]
  exact and_comm

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem submoduleSubfieldIff_4 (hs : IndepCondition D a la) (v : K) : StepSubmoduleSystemCondition K (submoduleSubfield_11 a) v ↔ StepSubmoduleSystemCondition K a v := by
  have a1 := hs.bindEqAdd.ne 1
  have e1 : siImpl (submoduleSubfield_11 a) - (algebraMap K F) v * (1 + (a 1)⁻¹) = (indepConditionFlow a - (algebraMap K F) v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [siImpl, indepConditionFlow, submoduleSubfield_11, valueEqZero_1288]
    field_simp; ring
  have e2 : indepConditionFlow (submoduleSubfield_11 a) - (algebraMap K F) v * (1 + (a 1)⁻¹) = (siImpl a - (algebraMap K F) v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [siImpl, indepConditionFlow, submoduleSubfield_11, constantCoeffMembership, singleInProof_4, hs.one]
    field_simp; ring
  unfold StepSubmoduleSystemCondition
  rw [submoduleSubfieldIdentity_14 hs, iffExistsCongrAndCongrRight_2 1 e1, iffExistsCongrAndCongrRight_2 1 e2]
  exact and_comm

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem filterConditionIff (hs : IndepCondition D a la) : FilterCondition K (submoduleSubfield_11 a) ↔ FilterCondition K a := by
  unfold FilterCondition
  simp only [submoduleSubfieldIff_4 hs]

omit [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] in
theorem submoduleSubfieldFieldSimp (hs : IndepCondition D a la) {r : ℝ} (h : arithmeticAbelianHeights_3 K (submoduleSubfield_11 a 1) (submoduleSubfield_11 a 0) (submoduleSubfield_11 a 1) (submoduleSubfield_11 a 2) r) :
    arithmeticAbelianHeights_3 K (a 1) (a 2) 1 (a 0 * a 1) r := by
  have a1 := hs.bindEqAdd.ne 1
  obtain ⟨k, c, hk, hc, h⟩ := h
  refine ⟨k, c, hk, hc, ?_⟩
  rw [submoduleSubfieldIdentity_14 hs] at h
  refine (algebraicIndependentEqZero 2 ?_ r).1 h
  simp only [submoduleSubfield_11, constantCoeffMembership, valueEqZero_1288]
  field_simp

omit [IsUltrametricDist K] [CharZero K] in
theorem filterCondition_7 (h2 : ‖(2 : K)‖ = 1 / 2) (hR : IntermediateFieldValMaskMaskData D a la) : FilterCondition K a → ¬ DisjointSubgroupEquivCondition K a := by
  rintro ⟨v, hvImpl, -, ⟨r', hr', hle⟩, -⟩ ⟨hd, -⟩
  have := hR.comapIdentity_2
  obtain ⟨Φ, -⟩ := hR.fieldIdentity ∅ Set.finite_empty
  have hw := Φ.algebraicIndependentIdentity Φ.root
  have hl : mvPolynomialInProof_3 (1 / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨c, hc1, hc2Impl⟩ := unitMapOne h2 (max_lt (hr'.trans_eq hvImpl) hl)
  have e1 := hle _ hw c ((le_max_left _ _).trans hc1)
  have e2 := hd _ hw c ((le_max_right _ _).trans hc1)
  have h1 : (Φ.S Φ.root).finsuppStrictBound ((algebraMap K F) (1 : K)) = 1 := by simp
  have analyticAtEqDet : (Φ.S Φ.root).finsuppStrictBound ((algebraMap K F) c) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have := (hw.1 1 c).1 (by rw [h1]; exact h)
    rw [norm_one] at this
    linarith
  have sigmaInProof : (Φ.S Φ.root).finsuppStrictBound ((algebraMap K F) v) = 1 := by
    rw [← h1]
    exact le_antisymm ((hw.1 v 1).2 (by rw [hvImpl, norm_one])) ((hw.1 1 v).2 (by rw [hvImpl, norm_one]))
  have wl : 1 ≤ (Φ.S Φ.root).finsuppStrictBound (1 + a 1) := by
    have := Φ.signIdentity Φ.root (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have := Valuation.map_sub_le _ e2 e1
  rw [sub_sub_cancel, map_mul, sigmaInProof, one_mul] at this
  exact absurd (wl.trans this) (not_le.2 analyticAtEqDet)
end

theorem rangeEqIdeal [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {D : Derivation K F F} {a : Fin 4 → F} {la : K}
    (hSp : ForAllDataTranscendentalCondition) (coeffReverse : ForAllDataIndepConditionCondition) (hOne : One) (factorialInProof_9 : KeepKeepData) (hTypeIDistinct : SubIffFamCondition_2)
    (argumentInProof_16 : SubDegLowFlagData) (hgateInProof : CharZeroIntermediateFieldCondition_2) (hRootInProof_9 : LatticeIndexCardCarrierCoordinate) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : SubringOrderExponentTestData D)
    (hs : IndepCondition D a la) (hg : FilterCondition K a ∨ NormedAddCommGroupInnerProduct K a ∧ AtTopHQCondition K a) : BoxCondition_2 (algebraMapIff a) := by
  have hR := transcendentalInProof_35 hSp coeffReverse h2 hwi hs
  have isLtInProof_6 := transcendentalInProof_35 hSp coeffReverse h2 hwi (indepConditionSubmoduleSubfield hs)
  have hnd : ¬ DisjointSubgroupEquivCondition K a := by
    rcases hg with g | ⟨-, f⟩
    · exact filterCondition_7 h2 hR g
    · exact hTypeIDistinct K F D a la h2 hR f
  have hgd : FilterCondition K a ∨ NormedAddCommGroupInnerProduct K a := hg.imp id And.left
  have hF := hOne K F D a la h2 hR hgd hnd
  obtain ⟨hC, hQ⟩ := factorialInProof_9 K F D a la h2 hR hF
  have monicInProof_34 := hOne K F D (submoduleSubfield_11 a) (-la) h2 isLtInProof_6 (by rwa [filterConditionIff hs, submoduleSubfieldIff_3 hs]) (by rwa [submoduleSubfieldIff_5 hs])
  obtain ⟨-, isMaximalInProof_12⟩ := factorialInProof_9 K F D (submoduleSubfield_11 a) (-la) h2 isLtInProof_6 monicInProof_34
  have hN : CondSuccCondition K a (mvPolynomialInProof_3 (1 / 2)) := ⟨hQ, submoduleSubfieldFieldSimp hs isMaximalInProof_12⟩
  obtain ⟨r, hr, hLogBound⟩ := argumentInProof_16 K F D a la h2 hR hC hN
  exact hRootInProof_9 K F D a la h2 hR hC (hgateInProof K F D a la h2 hR hC r hr hLogBound)

theorem boxCondition_12 {R : Type} [Field R] {u v : Fin 4 → R} (τ : Equiv.Perm (Fin 4)) (μ : R) (hμ : μ ≠ 0)
    (h : ∀ k, u k = μ ^ 8 * v (τ k)) : BoxCondition_2 u → BoxCondition_2 v := by
  rintro ⟨σ, α, A, B, C, E, hα, h0, h1, h2, h3, e1, e2⟩
  have modelInProof_4 : μ ^ 8 ≠ 0 := pow_ne_zero 8 hμ
  refine ⟨σ.trans τ, α, A / μ, B / μ, C / μ, E / μ, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h0, h, Equiv.trans_apply, mul_div_cancel_left₀ _ modelInProof_4]
  · rw [div_pow, h1, h, Equiv.trans_apply, mul_div_cancel_left₀ _ modelInProof_4]
  · rw [div_pow, h2, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ modelInProof_4]
  · rw [div_pow, h3, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ modelInProof_4]
  · calc (A / μ) ^ 2 + (B / μ) ^ 2 = (A ^ 2 + B ^ 2) / μ ^ 2 := by ring
      _ = α * (C / μ) * (E / μ) := by rw [e1]; ring
  · calc (C / μ) ^ 2 + (E / μ) ^ 2 = (C ^ 2 + E ^ 2) / μ ^ 2 := by ring
      _ = α * (A / μ) * (B / μ) := by rw [e2]; ring

theorem pNeNatDegree_2 {D : Derivation K F F} {ζ : K} (hζ : ζ ^ 8 = -1) {a : Fin 4 → F} (hs : FourTermEighthPowers.SubMatrixRelEqCases D a) (i : Fin 3) :
    BoxCondition_2 (algebraMapIff fun j => FourTermEighthPowers.evalEqZero_3 ((algebraMap K F) ζ) i a j / FourTermEighthPowers.evalEqZero_3 ((algebraMap K F) ζ) i a 3) → BoxCondition_2 (algebraMapIff a) := by
  have hPowIdentity_39 : ((algebraMap K F) ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have z0 : (algebraMap K F) ζ ≠ 0 := by
    intro h
    rw [h] at hPowIdentity_39
    norm_num at hPowIdentity_39
  have a0 := hs.ne
  have a1 := hs.ne 1
  have a3 := hs.ne 3
  fin_cases i
  · refine boxCondition_12 1 (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [algebraMapIff, FourTermEighthPowers.evalEqZero_3, a3] <;> field_simp
  · refine boxCondition_12 (Equiv.swap 1 2) (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [algebraMapIff, FourTermEighthPowers.evalEqZero_3, a3, Equiv.swap_apply_of_ne_of_ne] <;> field_simp
  · refine boxCondition_12 (Equiv.swap 1 3) ((algebraMap K F) ζ / a 1) (div_ne_zero z0 a1) fun k => ?_
    fin_cases k <;> simp [algebraMapIff, FourTermEighthPowers.evalEqZero_3, a1, z0, div_pow, mul_pow, hPowIdentity_39, Equiv.swap_apply_of_ne_of_ne] <;>
      field_simp
end RevAtEqSelfOfLtCoeffReverseTheory

theorem factorialIsAlgClosed : OneCondition_3 := by
  intro hSp coeffReverse hSt hOne factorialInProof_9 hTypeIDistinct argumentInProof_16 hgateInProof hRootInProof_9 K F _ _ _ _ _ _ D a _ h2 hfl hcu hwi aevalElim_16
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 8)
  obtain ⟨i, la, h⟩ := hSt K F D a ζ h2 hζ hfl hcu hwi aevalElim_16
  dsimp only at h
  exact RevAtEqSelfOfLtCoeffReverseTheory.pNeNatDegree_2 hζ aevalElim_16 i (RevAtEqSelfOfLtCoeffReverseTheory.rangeEqIdeal hSp coeffReverse hOne factorialInProof_9 hTypeIDistinct argumentInProof_16 hgateInProof hRootInProof_9 h2 hwi h.1 h.2)

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.BinaryPolynomial -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem powIdentity_1001 (y N : Γ) : y * N ^ 9 = N * y * (N * N * N * N) ^ 2 := by
  rw [← sq, ← pow_succ, ← pow_succ, ← pow_mul, mul_comm N y, mul_assoc, ← pow_succ']

theorem mulEqPow_44 (N : Γ) : N * N * N * N = N * N ^ 3 := by
  rw [mul_comm N (N ^ 3), ← sq, ← pow_succ]

theorem aLeB_30 {a b c : Γ} (h : a * c ≤ b * c) (hc : c ≠ 0) : a ≤ b := by
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem matrixIdentity_935 (a c : Fin 4 → F) :
    deletedCoordinateMinor D a c 1 = Matrix.det !![a 0, D (a 0), c 0; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold deletedCoordinateMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrixIdentityMatrixEq_6 (x y : Fin 4 → F) :
    deletedCoordinateMinor D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 0 = -deletedCoordinateMinor D x y 1 := by
  rw [matrixIdentity_741, matrixIdentity_935]; simp [Matrix.det_fin_three]; ring
theorem arithmeticEq_20 (δ : F → F) (b : Fin 4 → F) : FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 1 b) 0 = -FourTermEighthPowers.scaledDifferentialMinor D δ b 1 := by
  show 4 * deletedCoordinateMinor D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 0 = -(4 * deletedCoordinateMinor D b (δ ∘ b) 1)
  rw [finCasesEq_15 δ b 1 0 3 2, matrixIdentityMatrixEq_6]; ring

theorem addEqZero_19 (δ : F → F) (a : Fin 4 → F) :
    a 0 * FourTermEighthPowers.scaledDifferentialMinor D δ a 0 - a 1 * FourTermEighthPowers.scaledDifferentialMinor D δ a 1 + a 2 * FourTermEighthPowers.scaledDifferentialMinor D δ a 2 - a 3 * FourTermEighthPowers.scaledDifferentialMinor D δ a 3 = 0 := by
  simp only [FourTermEighthPowers.scaledDifferentialMinor]
  rw [matrixIdentity_741, matrixIdentity_935, matrixIdentity_710, matrixIdentity_703]
  simp [Matrix.det_fin_three]; ring

theorem subIdentity_317 (a : Fin 4 → F) {i j : Fin 4} (hi : a i ≠ 0) (hj : a j ≠ 0) :
    la D a i j = D (a j) / a j - D (a i) / a i := by
  unfold la coordinateWronskian
  field_simp

theorem nIdentity_63 (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h : ∀ i, w (c i) = N) : maxCoordinateValuation w c = N := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ N
    exact Finset.sup_le fun i _ => (h i).le
  · calc N = w (c 0) := (h 0).symm
      _ ≤ maxCoordinateValuation w c := leSupMemUnivLe_2 w c 0
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem powIdentity_1047 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : FourTermEighthPowers.SubMatrixRelEqCases D a) (hO : FourTermEighthPowers.PostCarrier D w δ a ζ X)
    (hu' : ∀ i, w (a i) = maxCoordinateValuation w a) :
    FourTermEighthPowers.maxScaledMinorRatio D w δ a ≤ maxWronskianRatio D w a ∧ maxWronskianRatio D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X := by
  obtain ⟨hc, -⟩ := powLeX_2 w δ h2 hz s hO
  obtain ⟨hnR, hxi, residueEqZero_2⟩ := hO
  have hnc : ¬ ∃ q, FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1 := fun ⟨q, h⟩ => hc q h
  unfold FourTermEighthPowers.xi2 at hxi
  rw [dite_eq_right hnR, dite_eq_right hnc] at hxi
  unfold FourTermEighthPowers.padicIntIffValuation at residueEqZero_2
  rw [dite_eq_right hnR, dite_eq_right hnc] at residueEqZero_2
  have hX2 : max (maxWronskianRatio D w a) (FourTermEighthPowers.maxScaledMinorRatio D w δ a) ^ 2 = X :=
    xEqY_51 two_ne_zero (by rw [← pow_mul]; exact hxi)
  obtain ⟨N, hNe⟩ : ∃ N, maxCoordinateValuation w a = N := ⟨_, rfl⟩
  have hu : ∀ i, w (a i) = N := fun i => (hu' i).trans hNe
  have hN : N ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).2 (s.ne 0)
  have h0 := s.ne 0
  have h1 := s.ne 1
  have h2' := s.ne 2
  have h3 := s.ne 3
  have hwP : w (a 0 * a 1 * a 2 * a 3) = N * N * N * N := by simp only [map_mul, hu]
  have extInProof_11 : N * N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hN hN) hN) hN
  have hEquivPermIdentity : ∀ k, N * w (FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam k a)) ≤ w 2 * X := by
    intro k
    have hallImpl : ∀ i, w (FourTermEighthPowers.equivPermLam k a i) = N := by
      fin_cases k <;> intro i <;> fin_cases i <;> exact hu _
    have hA := nIdentity_63 w _ N hallImpl
    have h := (Finset.le_sup (f := fun k => FourTermEighthPowers.derivativeInProof_2 D w δ (FourTermEighthPowers.equivPermLam k a)) (Finset.mem_univ k)).trans residueEqZero_2
    unfold FourTermEighthPowers.derivativeInProof_2 at h
    rw [ite_eq_left (by rw [hA]; exact hallImpl 0), hA] at h
    exact h
  obtain ⟨E, hOneLeMul_5⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) = E := ⟨_, rfl⟩
  have hep : maxWronskianRatio D w a = E / N ^ 2 := by unfold maxWronskianRatio; rw [hOneLeMul_5, hNe]
  have hla : ∀ i j, w (la D a i j) ≤ maxWronskianRatio D w a := by
    intro i j
    have hpreimageSub : w (coordinateWronskian D a i j) ≤ E := by
      rw [← hOneLeMul_5]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
    unfold la
    rw [map_div₀, map_mul, hu, hu, ← pow_two, hep]
    exact (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))).2 (by rw [div_mul_cancel₀ E (pow_ne_zero 2 hN)]; exact hpreimageSub)
  have hj : ∀ k, w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) = FourTermEighthPowers.scaledMinorValuationRatio D w δ a k := by
    intro k
    unfold FourTermEighthPowers.scaledMinorValuationRatio
    rw [map_div₀, map_mul, hu, hwP, hNe, mulEqPow_44, mul_div_mul_left _ _ hN]
  have hjle : ∀ k, w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ FourTermEighthPowers.maxScaledMinorRatio D w δ a := fun k => by
    rw [hj]; exact Finset.le_sup (f := FourTermEighthPowers.scaledMinorValuationRatio D w δ a) (Finset.mem_univ k)
  have hS : ∀ (k : Fin 4) (T : F), (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam k a) * a k ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 →
      w ((a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X := by
    intro k T e
    rw [e, map_div₀, map_mul, map_pow, map_pow, hu, hwP]
    refine (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 extInProof_11))).2 ?_
    rw [powIdentity_1001]
    exact mul_le_mul' (hEquivPermIdentity k) le_rfl
  have e0 : (a 0 * FourTermEighthPowers.scaledDifferentialMinor D δ a 0 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 1 3 * la D a 2 3 =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 0 a) * a 0 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 0 a) = (FourTermEighthPowers.scaledDifferentialMinor D δ a 0 ^ 2 + a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3) /
      a 0 ^ 7 from rfl]
    unfold la
    field_simp
  have e1 : (a 1 * FourTermEighthPowers.scaledDifferentialMinor D δ a 1 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 0 2 * la D a 3 2 =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 1 a) * a 1 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 1 a) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 1 a) 0 ^ 2 +
      a 0 * a 3 * coordinateWronskian D a 0 2 * coordinateWronskian D a 3 2) / a 1 ^ 7 from rfl, arithmeticEq_20 D δ a]
    unfold la
    field_simp
  have e2 : (a 2 * FourTermEighthPowers.scaledDifferentialMinor D δ a 2 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 3 1 * la D a 0 1 =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 2 a) * a 2 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 2 a) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 2 a) 0 ^ 2 +
      a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1) / a 2 ^ 7 from rfl, arithmeticEq_19 D δ a]
    unfold la
    field_simp
  have e3Impl : (a 3 * FourTermEighthPowers.scaledDifferentialMinor D δ a 3 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 2 0 * la D a 1 0 =
      FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 3 a) * a 3 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show FourTermEighthPowers.equivPerm_6 D δ (FourTermEighthPowers.equivPermLam 3 a) = (FourTermEighthPowers.scaledDifferentialMinor D δ (FourTermEighthPowers.equivPermLam 3 a) 0 ^ 2 +
      a 2 * a 1 * coordinateWronskian D a 2 0 * coordinateWronskian D a 1 0) / a 3 ^ 7 from rfl, arithmeticEq_15 D δ a]
    unfold la
    field_simp
  have s0 := hS 0 _ e0
  have s1 := hS 1 _ e1
  have s2 := hS 2 _ e2
  have s3Impl := hS 3 _ e3Impl
  have hjs : ∀ k, w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (maxWronskianRatio D w a ^ 2) := by
    have g : ∀ (k : Fin 4) (T : F) (i j i' j' : Fin 4), T = la D a i j * la D a i' j' →
        w ((a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X →
        w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (maxWronskianRatio D w a ^ 2) := by
      intro k T i j i' j' hT hs
      rw [← map_pow]
      have e : (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 =
          ((a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) - T := by ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le_max hs ?_)
      rw [hT, map_mul, pow_two]
      exact mul_le_mul' (hla i j) (hla i' j')
    intro k
    fin_cases k
    · exact g 0 _ 1 3 2 3 rfl s0
    · exact g 1 _ 0 2 3 2 rfl s1
    · exact g 2 _ 3 1 0 1 rfl s2
    · exact g 3 _ 2 0 1 0 rfl s3Impl
  have hjm : FourTermEighthPowers.maxScaledMinorRatio D w δ a ≤ maxWronskianRatio D w a := by
    by_contra hlt
    push Not at hlt
    have hEvalAddMonoidHomIdentity : X = FourTermEighthPowers.maxScaledMinorRatio D w δ a ^ 2 := by rw [← hX2, max_eq_right hlt.le]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (FourTermEighthPowers.scaledMinorValuationRatio D w δ a)
    have hk' : w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) = FourTermEighthPowers.maxScaledMinorRatio D w δ a := by
      rw [hj]; exact hk.symm
    have hLeAntisymmIdentity := hjs k
    rw [hk', ← hEvalAddMonoidHomIdentity] at hLeAntisymmIdentity
    have hClosedBallMembership : X ≠ 0 := by
      rw [hEvalAddMonoidHomIdentity]; exact pow_ne_zero 2 (ne_of_gt (lt_of_le_of_lt zero_le hlt))
    have hlt1 : w 2 * X < X := by simpa using mulStrictBound_3 h2 hClosedBallMembership
    have hlt2 : maxWronskianRatio D w a ^ 2 < X := by rw [hEvalAddMonoidHomIdentity]; exact pow_lt_pow_left₀ hlt zero_le two_ne_zero
    exact absurd hLeAntisymmIdentity (not_le.2 (max_lt hlt1 hlt2))
  have hEqInProof_61 : maxWronskianRatio D w a ^ 2 = X := by rw [← hX2, max_eq_left hjm]
  refine ⟨hjm, hEqInProof_61, ?_⟩
  have hx : ∀ i j, la D a i j = D (a j) / a j - D (a i) / a i := fun i j => subIdentity_317 D a (s.ne i) (s.ne j)
  have hMulIdentity_446 : ∀ k, w (a k * FourTermEighthPowers.scaledDifferentialMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ maxWronskianRatio D w a := fun k => (hjle k).trans hjm
  have hee : maxWronskianRatio D w a * maxWronskianRatio D w a = X := by rw [← pow_two]; exact hEqInProof_61
  set P := a 0 * a 1 * a 2 * a 3 with hP
  set j0Impl := a 0 * FourTermEighthPowers.scaledDifferentialMinor D δ a 0 / P with hj0
  set j1Impl := a 1 * FourTermEighthPowers.scaledDifferentialMinor D δ a 1 / P with hj1
  set j2Impl := a 2 * FourTermEighthPowers.scaledDifferentialMinor D δ a 2 / P with hj2
  set hValuationSubringGtPowerSeries := a 3 * FourTermEighthPowers.scaledDifferentialMinor D δ a 3 / P with hj3Impl
  have hrel : j0Impl - j1Impl + j2Impl - hValuationSubringGtPowerSeries = 0 := by
    rw [hj0, hj1, hj2, hj3Impl]
    linear_combination (1 / P) * addEqZero_19 D δ a
  have hmainImpl : (la D a 0 1 + la D a 2 3) ^ 2 =
      (j0Impl ^ 2 + la D a 1 3 * la D a 2 3) + (j1Impl ^ 2 + la D a 0 2 * la D a 3 2) -
      (j2Impl ^ 2 + la D a 3 1 * la D a 0 1) - (hValuationSubringGtPowerSeries ^ 2 + la D a 2 0 * la D a 1 0) -
      2 * (j0Impl * j1Impl - j2Impl * hValuationSubringGtPowerSeries) + 2 * (la D a 0 1 * (la D a 0 1 - la D a 0 2 + la D a 0 3)) := by
    simp only [hx]
    linear_combination (-(j0Impl - j1Impl - j2Impl + hValuationSubringGtPowerSeries)) * hrel
  rw [hmainImpl]
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_add_le s0 s1) s2) s3Impl) ?_) ?_
  · rw [map_mul]
    refine mul_le_mul' le_rfl ((w.map_sub_le ?_ ?_).trans hee.le)
    · rw [map_mul]; exact mul_le_mul' (hMulIdentity_446 0) (hMulIdentity_446 1)
    · rw [map_mul]; exact mul_le_mul' (hMulIdentity_446 2) (hMulIdentity_446 3)
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, ← hee]
    exact mul_le_mul' (hla 0 1) (w.map_add_le (w.map_sub_le (hla 0 1) (hla 0 2)) (hla 0 3))

theorem binaryPolynomial_12 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO hu
  exact powIdentity_1047 w δ h2 hz s hO hu

end
end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicResidueFields.Term -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.ArithmeticBoundConditionCondition
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition Arithmetic.TwoAdicEighthPowers.SupportMonomialCondition_2 Arithmetic.TwoAdicEighthPowers.AlgEtaleCoordinatesCondition

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {algebraMapIff : (F → F) → Set F}
  {C : Complex 2 K F D base algebraMapIff} {submoduleInProof_94 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem submoduleLtOne_3 (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) (hF : FamImpl C submoduleInProof_94 t k θ) (hθ : θ < 0) (ht0Impl : t ≠ 0)
    {m : F} (hm : m = 1 ∨ m = t) {z : C.V} {d : (C.S z).Dir}
    (hI : (C.S z).w d m = max 1 ((C.S z).w d t)) (hz : ¬ ValuationCondition_21 C t z ∨ logLeNatAbs ((C.S z).finsuppStrictBound t) = 0) (d' : (C.S z).Dir) :
    (C.S z).finsuppStrictBound ((submoduleInProof_94 ((C.S z).δ d') - submoduleInProof_94 (C.S z).δ0) / m ^ k) < 1 := by
  by_cases h0 : submoduleInProof_94 ((C.S z).δ d') - submoduleInProof_94 (C.S z).δ0 = 0
  · rw [h0, zero_div, map_zero]; exact zero_lt_one
  have cl := hF.cl z d'
  rcases cl with c | c
  · exact absurd ((Valuation.zero_iff _).1 c) h0
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, ht0Impl]
  have n := (Valuation.ne_zero_iff (C.S z).finsuppStrictBound).2 (div_ne_zero h0 (pow_ne_zero k m0))
  refine zLtOne n ?_
  rcases hz with hz | hz
  · rw [(cNePolynomial C hN k ht0Impl h0 hm hz hI).1]; unfold existsMatrixTrace; linarith
  · have matrixInProof_26 : (C.S z).finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0Impl
    have lm : logLeNatAbs ((C.S z).finsuppStrictBound m) = 0 := by
      rcases hm with rfl | rfl
      · rw [map_one, valueEqZero_15]
      · exact hz
    rw [powEqMul_29 k ((Valuation.ne_zero_iff _).2 h0) ((Valuation.ne_zero_iff _).2 m0)]
    rw [hz, max_self, mul_zero, add_zero] at c
    rw [lm, mul_zero, sub_zero]; linarith

theorem subLtOne_32 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a - b) < 1 :=
  lt_of_le_of_lt (w.map_sub a b) (max_lt ha hb)
theorem addLtOne_5 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a + b) < 1 :=
  lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)

theorem submoduleLtOne_2 (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) (hF : FamImpl C submoduleInProof_94 t k θ) (hθ : θ < 0) (ht0Impl : t ≠ 0) (htbImpl : t ∈ base)
    {m : F} (hm : m = 1 ∨ m = t) (hEvalGtInl : ∀ δ, submoduleInProof_94 δ / m ^ k ∈ algebraMapIff δ) (hb : ∀ z, submoduleInProof_415 C submoduleInProof_94 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - (algebraMap K F) c) < 1 → (C.S e'.1).w e'.2 (g - (algebraMap K F) c) < 1)
    {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : MatrixTranslateIsSymmPhaseCases C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (hvImpl : (C.S e1.1).w e1.2 (submoduleInProof_94 ((C.S e1.1).δ e1.2) / m ^ k - (algebraMap K F) c) < 1) :
    (C.S e2.1).w e2.2 (submoduleInProof_94 ((C.S e2.1).δ e2.2) / m ^ k - (algebraMap K F) c) < 1 := by
  cases hs with
  | edge he =>
    have hPowEqDivDiv : (C.S e1.1).δ e1.2 = (C.S e2.1).δ e2.2 := (C.edge _ _ he).1
    rw [← hPowEqDivDiv]
    refine hlast _ _ he _ (hEvalGtInl _) c ?_ hvImpl
    rw [show submoduleInProof_94 ((C.S e1.1).δ e1.2) / m ^ k = (submoduleInProof_94 ((C.S e1.1).δ e1.2) / m ^ k - (algebraMap K F) c) + (algebraMap K F) c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hvImpl.le (logBound_5 _ (hN _) hc _))
  | @toFunInvFun z d d' hz =>
    dsimp only at hI hvImpl ⊢
    have small : ∀ d1 d2, (C.S z).w d2 ((submoduleInProof_94 ((C.S z).δ d1) - submoduleInProof_94 (C.S z).δ0) / m ^ k) < 1 := fun d1 d2 =>
      oneStrictBound_2 (S := C.S z) d2 (submoduleLtOne_3 hN hF hθ ht0Impl hm hI (Or.inl hz) d1)
    have hNatDegreeStrictBound : (C.S z).w d (submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c) < 1 := by
      rw [show submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c = (submoduleInProof_94 ((C.S z).δ d) / m ^ k - (algebraMap K F) c) -
        (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) / m ^ k by ring]
      exact subLtOne_32 hvImpl (small d d)
    have key : ∀ d2, (C.S z).w d2 (submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c) < 1 := by
      by_cases g0Impl : submoduleInProof_94 (C.S z).δ0 = 0
      · rw [g0Impl, zero_div, zero_sub, Valuation.map_neg] at hNatDegreeStrictBound
        intro d2; rw [g0Impl, zero_div, zero_sub, Valuation.map_neg]; exact valuationIff_14 _ hNatDegreeStrictBound d2
      have sh := cNePolynomial C hN k ht0Impl g0Impl hm hz hI
      have hp : existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k ≤ 0 := by
        have := hb z; unfold submoduleInProof_415 at this; rwa [ite_eq_right g0Impl] at this
      have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, ht0Impl]
      have quantitativeInProof_4 : ∀ (v : Valuation F Γ), v (submoduleInProof_94 (C.S z).δ0 / m ^ k) ≠ 0 := fun v =>
        (Valuation.ne_zero_iff _).2 (div_ne_zero g0Impl (pow_ne_zero _ m0))
      rcases hp.lt_or_eq with hp | hp
      · have q1Impl : (C.S z).finsuppStrictBound (submoduleInProof_94 (C.S z).δ0 / m ^ k) < 1 := zLtOne (quantitativeInProof_4 _) (by rw [sh.1]; exact hp)
        have cd : (C.S z).w d ((algebraMap K F) c) < 1 := by
          rw [show (algebraMap K F) c = submoduleInProof_94 (C.S z).δ0 / m ^ k - (submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c) by ring]
          exact subLtOne_32 (oneStrictBound_2 (S := C.S z) d q1Impl) hNatDegreeStrictBound
        exact fun d2 => subLtOne_32 (oneStrictBound_2 (S := C.S z) d2 q1Impl) (valuationIff_14 _ cd d2)
      · have hns : ¬ ((C.S z).finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ (C.S z).finsuppStrictBound (t - (algebraMap K F) c) < 1) := fun ⟨a, b⟩ =>
          hz (valuationInProof_8 _ (hN z) a b)
        have hflatImpl : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0 := fun h0 d => by
          rw [flat (C.S z) ht0Impl hns h0 d, normRightCongrRight]
        have subringInProof_8 : submoduleInProof_415 C submoduleInProof_94 t k θ z = 0 := by unfold submoduleInProof_415; rw [ite_eq_right g0Impl, hp]
        have zero := (submoduleIdentity_130 hF ht0Impl htbImpl hflatImpl (by rw [subringInProof_8]; exact hθ) (fun z' => by rw [subringInProof_8]; exact hb z')).1
        obtain ⟨c', hc'⟩ := (C.S z).regular (submoduleInProof_94 (C.S z).δ0 / m ^ k) fun d'' =>
          aLeOne (quantitativeInProof_4 _) (by rw [(C.S z).size, sh.1, hp]) (by rw [sh.2 d'', zero d''])
        have cd : (C.S z).w d ((algebraMap K F) c' - (algebraMap K F) c) < 1 := by
          rw [show (algebraMap K F) c' - (algebraMap K F) c = (submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c) - (submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c') by ring]
          exact subLtOne_32 hNatDegreeStrictBound (oneStrictBound_2 (S := C.S z) d hc')
        rw [← map_sub] at cd
        intro d2
        rw [show submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c = (submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c') + (algebraMap K F) (c' - c) by rw [map_sub]; ring]
        exact addLtOne_5 (oneStrictBound_2 (S := C.S z) d2 hc') (valuationIff_14 _ cd d2)
    rw [show submoduleInProof_94 ((C.S z).δ d') / m ^ k - (algebraMap K F) c = (submoduleInProof_94 (C.S z).δ0 / m ^ k - (algebraMap K F) c) +
      (submoduleInProof_94 ((C.S z).δ d') - submoduleInProof_94 (C.S z).δ0) / m ^ k by ring]
    exact addLtOne_5 (key d') (small d' d')

theorem elimGtSubmodule (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) (hc : ∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅)
    (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (C.S x).finsuppStrictBound.IsEquiv w) (x0 : {x // ValuationCondition_21 C t x})
    (hF : FamImpl C submoduleInProof_94 t k θ) (hθ : θ < 0) (ht0Impl : t ≠ 0) (htbImpl : t ∈ base)
    (coefficientNormInProof : ∀ δ, submoduleInProof_94 δ / 1 ^ k ∈ algebraMapIff δ) (tendstoFilter_6 : ∀ δ, submoduleInProof_94 δ / t ^ k ∈ algebraMapIff δ) (hb : ∀ z, submoduleInProof_415 C submoduleInProof_94 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - (algebraMap K F) c) < 1 → (C.S e'.1).w e'.2 (g - (algebraMap K F) c) < 1) :
    (elimInProof_16.fieldIdentity hc hcov x0).ValuationCondition k fun x => submoduleInProof_94 (C.S x.1).δ0 := by
  refine ⟨fun x d => submoduleLeMax hF hθ ht0Impl htbImpl hb x.2 d, fun e e' he m hm hI => ?_⟩
  have hm' : m = 1 ∨ m = t := by simpa using hm
  have hEvalGtInl : ∀ δ, submoduleInProof_94 δ / m ^ k ∈ algebraMapIff δ := by rcases hm' with rfl | rfl; exacts [coefficientNormInProof, tendstoFilter_6]
  have hTT : ∀ δ, t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ := fun δ => ⟨(hF.tm δ).2.1, (hF.tm δ).2.2⟩
  obtain ⟨x, d⟩ := e
  obtain ⟨x', d'⟩ := e'
  change (C.S x.1).w d m = max 1 ((C.S x.1).w d t) at hI
  change Relation.TransGen (MatrixTranslateIsSymmPhaseCases C t) ⟨x.1, d⟩ ⟨x'.1, d'⟩ at he
  change (C.S x'.1).w d' m = max 1 ((C.S x'.1).w d' t) ∧ ∃ c : K,
    (C.S x.1).w d (submoduleInProof_94 (C.S x.1).δ0 / m ^ k - (algebraMap K F) c) < 1 ∧ (C.S x'.1).w d' (submoduleInProof_94 (C.S x'.1).δ0 / m ^ k - (algebraMap K F) c) < 1
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, ht0Impl]
  have scaledMinorValuationRatio : (C.S x.1).w d m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
  have start : (C.S x.1).w d (submoduleInProof_94 (C.S x.1).δ0 / m ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 scaledMinorValuationRatio) _), hI]
    exact submoduleLeMax hF hθ ht0Impl htbImpl hb x.2 d
  obtain ⟨c, hcvImpl⟩ := (C.S x.1).value d _ start
  have hc1 : ‖c‖ ≤ 1 := by
    refine normLeOneInProof_21 _ (hN _) (d := d) ?_
    rw [show (algebraMap K F) c = submoduleInProof_94 (C.S x.1).δ0 / m ^ k - (submoduleInProof_94 (C.S x.1).δ0 / m ^ k - (algebraMap K F) c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le start hcvImpl.le)
  have analyticAtInProof : ∀ y : {x // ValuationCondition_21 C t x}, logLeNatAbs ((C.S y.1).finsuppStrictBound t) = 0 := fun y => by rw [oneIdentity_83 y.2, valueEqZero_15]
  refine ⟨?_, c, hcvImpl, ?_⟩
  · exact singleTail (fun a b h hh => maxIdentity_31 C hN ht0Impl hTT hm' h hh) he hI
  · have P : ∀ a b : Σ x, (C.S x).Dir, MatrixTranslateIsSymmPhaseCases C t a b →
        ((C.S a.1).w a.2 m = max 1 ((C.S a.1).w a.2 t) ∧ (C.S a.1).w a.2 (submoduleInProof_94 ((C.S a.1).δ a.2) / m ^ k - (algebraMap K F) c) < 1) →
        ((C.S b.1).w b.2 m = max 1 ((C.S b.1).w b.2 t) ∧ (C.S b.1).w b.2 (submoduleInProof_94 ((C.S b.1).δ b.2) / m ^ k - (algebraMap K F) c) < 1) :=
      fun a b h hh => ⟨maxIdentity_31 C hN ht0Impl hTT hm' h hh.1, submoduleLtOne_2 hN hF hθ ht0Impl htbImpl hm' hEvalGtInl hb hlast hc1 h hh.1 hh.2⟩
    have s0 : (C.S x.1).w d (submoduleInProof_94 ((C.S x.1).δ d) / m ^ k - (algebraMap K F) c) < 1 := by
      rw [show submoduleInProof_94 ((C.S x.1).δ d) / m ^ k - (algebraMap K F) c = (submoduleInProof_94 (C.S x.1).δ0 / m ^ k - (algebraMap K F) c) +
        (submoduleInProof_94 ((C.S x.1).δ d) - submoduleInProof_94 (C.S x.1).δ0) / m ^ k by ring]
      exact addLtOne_5 hcvImpl (oneStrictBound_2 (S := C.S x.1) d (submoduleLtOne_3 hN hF hθ ht0Impl hm' hI (Or.inr (analyticAtInProof x)) d))
    obtain ⟨hI', hv'⟩ := singleTail P he ⟨hI, s0⟩
    dsimp only at hI' hv'
    rw [show submoduleInProof_94 (C.S x'.1).δ0 / m ^ k - (algebraMap K F) c = (submoduleInProof_94 ((C.S x'.1).δ d') / m ^ k - (algebraMap K F) c) -
      (submoduleInProof_94 ((C.S x'.1).δ d') - submoduleInProof_94 (C.S x'.1).δ0) / m ^ k by ring]
    exact subLtOne_32 hv' (oneStrictBound_2 (S := C.S x'.1) d' (submoduleLtOne_3 hN hF hθ ht0Impl hm' hI' (Or.inr (analyticAtInProof x')) d'))

end Arithmetic.TwoAdicEighthPowers.ArithmeticBoundConditionCondition
end
end

/- Source module TwoAdicOcticApproximation.TwoNotation -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {B : Type} [CommRing B]
theorem powIdentity_850 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, ((t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4) *
    ((1 + m * a) ^ 4 - 1) + ((t + m * (a + d)) ^ 4 - t ^ 4) * t ^ 4 - ((1 + m * a) ^ 4 - 1) =
    m ^ 4 * (a * (1 + t) + d * (t + m * a)) ^ 4 + 2 * m ^ 2 * r :=
  ⟨-11*a^2 + m*(-26*a^3 + m*(-35*a^4 + m*(a*(a*(a*(a*(-26*a + 6*d) + 12*d^2) + 8*d^3) + 2*d^4) +
    m*(a^2*(a*(a*(a*(-11*a + 12*d) + 15*d^2) + 12*d^3) + 3*d^4) + m*(a^5*m*(a*(2*a*d + 3*d^2) + 2*d^3) +
    a^3*t*(a^2*(a*(2*a + 6*d) + 6*d^2) - 2*d^4) + a^3*(a*(a*(a*(-2*a + 8*d) + 12*d^2) + 6*d^3) +
    2*d^4)) + t*(a^3*(a*(a*(8*a + 24*d) + 18*d^2) + 2*d^3) + a^2*t*(a*(a^2*(3*a + 6*d) - 6*d^3) - 3*d^4))) +
    t*(a^2*(a*(a*(12*a + 30*d) + 30*d^2) + 12*d^3) + t*(a^2*(a^2*(12*a + 18*d) - 6*d^3) + a*t*(a*(a*(2*a^2 - 6*d^2) - 6*d^3) - 2*d^4)))) +
    t*(a*(a*(a*(6*a + 22*d) + 24*d^2) + 8*d^3) + t*(a^2*(a*(15*a + 30*d) + 15*d^2) + a*t*(a*(a*(6*a +
    2*d) - 6*d^2) - 2*d^3)))) + t^2*(a*(a*(12*a + 24*d) + 12*d^2) + t*(a^2*(12*a + 12*d) + t^2*(a*(a*(2*a +
    6*d) + 6*d^2) + 2*d^3)))) + t^3*(a*(8*a + 8*d) + t^3*(a*(3*a + 6*d) + 3*d^2)) +
    m ^ 3 * u * (a*t^7 - a + d*t^7), by linear_combination 2 * m * (a*t^7 - a + d*t^7) * h⟩
theorem powIdentity_215 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, (t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4 =
    m ^ 4 * d ^ 4 + 2 * m ^ 2 * r :=
  ⟨-3*a^2 + m*(-2*a^3 + a*m*(a*(2*a*d + 3*d^2) + 2*d^3) + t*(a*(a*(2*a + 6*d) + 6*d^2) + 2*d^3)) +
    t^2*(a*(3*a + 6*d) + 3*d^2) +
    m ^ 3 * u * (a*t^3 - a + d*t^3), by linear_combination 2 * m * (a*t^3 - a + d*t^3) * h⟩
theorem powIdentity_265 (m u a : B) (h : 2 = m ^ 4 * u) : ∃ r, (1 + m * a) ^ 8 - 1 = m ^ 8 * (a ^ 8 + u * a ^ 4 + u ^ 2 * m ^ 2 * r) :=
  ⟨7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a, by
    linear_combination (4 * m * a + m ^ 4 * a ^ 4 + (2 + m ^ 4 * u) * m ^ 2 *
      (7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a)) * h⟩
theorem powIdentity_377 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * y * r := ⟨4*x^7 + 14*x^6*y + 28*x^5*y^2 + 35*x^4*y^3 + 28*x^3*y^4 + 14*x^2*y^5 + 4*x*y^6, by ring⟩
theorem powIdentity_341 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * x ^ 4 * y ^ 4 + 4 * r := ⟨2*x^7*y + 7*x^6*y^2 + 14*x^5*y^3 + 17*x^4*y^4 + 14*x^3*y^5 + 7*x^2*y^6 + 2*x*y^7, by ring⟩
end

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
structure matrixInProof_2 (C : RealDepData K t) (μ φ a δ : (subringInProof_32 K t)) : Prop where
  twoInProof : addSubgroupLam μ
  twoInProof_2 : addSubgroupLam φ
  ga : subgroupEquiv 1 a
  subgroupEquiv_13 : subgroupEquiv 1 δ
  hz : C.z = 1 + μ * a
  hx : C.x = (sumIffAeval K t) + μ * (a + φ * δ)
  two : 2 = μ ^ 4 * φ ^ 8

variable {C : RealDepData K t} {μ φ a δ : subringInProof_32 K t}
theorem RealDepData.cardInProof_30 (C : RealDepData K t) {u d : (subringInProof_32 K t)} (h : 2 = μ ^ 4 * u) (hz : C.z = 1 + μ * a) (hx : C.x = (sumIffAeval K t) + μ * (a + d)) :
    ∃ r, d ^ 8 = u * (u * μ ^ 2 * r - (a * (1 + (sumIffAeval K t)) + d * ((sumIffAeval K t) + μ * a)) ^ 4) := by
  obtain ⟨r, hr⟩ := powIdentity_850 μ u a d (sumIffAeval K t) h
  obtain ⟨r', hr'⟩ := powIdentity_215 μ u a d (sumIffAeval K t) h
  rw [← hz, ← hx] at hr hr'
  have m0 : μ ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using h)
  refine ⟨-r - μ ^ 4 * d ^ 4 * r' - μ ^ 2 * r' ^ 2, mul_left_cancel₀ (pow_ne_zero 8 m0) ?_⟩
  generalize a * (1 + (sumIffAeval K t)) + d * ((sumIffAeval K t) + μ * a) = q at hr ⊢
  linear_combination C.eq - 2 * hr - (C.x ^ 4 + 1 - (sumIffAeval K t) ^ 4 - C.z ^ 4 + μ ^ 4 * d ^ 4 + 2 * μ ^ 2 * r') * hr' -
    (μ ^ 4 * q ^ 4 + (2 + μ ^ 4 * u) * μ ^ 2 * (r + μ ^ 4 * d ^ 4 * r' + μ ^ 2 * r' ^ 2)) * h
theorem RealDepData.dNotMemAdjoin [IsAlgClosed K] (C : RealDepData K t) (twoInProof : addSubgroupLam μ) (h : pairedWronskianRatio (2 : (subringInProof_32 K t)) ≤ pairedWronskianRatio (μ ^ 4)) (hz : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio μ)
    (hx : pairedWronskianRatio (C.x - (sumIffAeval K t)) ≤ pairedWronskianRatio μ) : ∃ φ a δ, matrixInProof_2 C μ φ a δ := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  obtain ⟨u, hu, isUnitComap, -⟩ := (twoInProof.pow 4).mulIdentity_10 h
  obtain ⟨φ, twoInProof_2, rfl⟩ := (isUnitComap (addSubgroupLam.contDiffAtEqFderiv_2 2)).pNeNatDegree (n := 8) (by norm_num)
  obtain ⟨a, ha, -, ga⟩ := twoInProof.mulIdentity_10 hz
  obtain ⟨d, hd, -, valuationLtOne⟩ := twoInProof.mulIdentity_10 (nonnegativeLeR hx hz)
  have e1 : C.z = 1 + μ * a := by linear_combination ha
  have e2 : C.x = (sumIffAeval K t) + μ * (a + d) := by linear_combination ha + hd
  obtain ⟨r, hr⟩ := C.cardInProof_30 hu e1 e2
  obtain ⟨δ, rfl, -, subgroupEquiv_13⟩ := twoInProof_2.mulIdentity_10 (g := d) (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (isOfFinOrderLeSpan _) (by
    rw [← primrecSuccNonneg_2, ← primrecSuccNonneg_2, hr]; exact nonnegativeBound _ _))
  exact ⟨φ, a, δ, twoInProof, twoInProof_2, ga 1 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.intermediateFieldGt)); decide)), subgroupEquiv_13 1 (valuationLtOne 1 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.intermediateFieldGt)); decide))), e1, e2, hu⟩
namespace matrixInProof_2
variable (N : matrixInProof_2 C μ φ a δ)
include N
theorem valueNeZero_2 : μ ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using N.two)
theorem toOverBaseChange : φ ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using N.two)
theorem distBound_4 : ∃ r, (δ ^ 2 - (a * (1 + (sumIffAeval K t)) + φ * δ * ((sumIffAeval K t) + μ * a))) ^ 4 = φ ^ 8 * μ ^ 2 * r := by
  obtain ⟨r, hr⟩ := C.cardInProof_30 N.two N.hz N.hx
  generalize a * (1 + (sumIffAeval K t)) + φ * δ * ((sumIffAeval K t) + μ * a) = q at hr ⊢
  rw [mul_pow] at hr
  have := mul_left_cancel₀ (pow_ne_zero 8 N.toOverBaseChange) hr
  exact ⟨r + μ ^ 2 * (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3), by
    linear_combination this + (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3) * N.two⟩
theorem up (n : ℕ) {f g : (subringInProof_32 K t)} (h : pairedWronskianRatio f < pairedWronskianRatio g) : pairedWronskianRatio (μ ^ n * f) < pairedWronskianRatio (μ ^ n * g) := by
  rw [(N.twoInProof.pow n).primrecSuccNonneg_3, (N.twoInProof.pow n).primrecSuccNonneg_3]
  exact mul_lt_mul_of_pos_left h (nonnegativePos (pow_ne_zero n N.valueNeZero_2))
theorem affineHeightGt (L : List (ℕ × (subringInProof_32 K t))) {π s y₀ y₁ : (subringInProof_32 K t)} (hL : L.Forall fun q => subgroupEquiv q.1 q.2) (twoInProof_3 : addSubgroupLam π)
    (h1 : pairedWronskianRatio (φ ^ 8 * μ ^ 2) < pairedWronskianRatio π) (g₀ : subgroupEquiv 3 y₀) (g₁ : subgroupEquiv 3 y₁)
    (h : pairedWronskianRatio ((a * (1 + (sumIffAeval K t)) + φ * δ * ((sumIffAeval K t) + μ * a)) ^ 4 * C.p - π * s - (sumIffAeval K t) ^ 7 * y₀ - y₁) < pairedWronskianRatio π) :
    ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧ ∃ y y', R.ValuationCondition 3 y ∧ R.ValuationCondition 3 y' ∧ ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v := by
  have twoInProof := N.twoInProof
  obtain ⟨r, hr⟩ := powIdentity_850 μ _ a (φ * δ) (sumIffAeval K t) N.two
  rw [← N.hz, ← N.hx] at hr
  have e : 2 * μ ^ 2 = μ ^ 4 * (φ ^ 8 * μ ^ 2) := by linear_combination μ ^ 2 * N.two
  refine C.subInProof L μ (μ ^ 4 * π) s (μ ^ 4 * y₀) (μ ^ 4 * y₁) hL (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) ((congrArg pairedWronskianRatio N.two).le.trans (nonnegativeBound _ _))
    (by rw [N.hz, add_sub_cancel_left]; exact nonnegativeBound _ _) (by rw [N.hx, add_sub_cancel_left]; exact nonnegativeBound _ _)
    ((congrArg pairedWronskianRatio e).trans_lt (N.up 4 h1)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) ?_
  exact (congrArg pairedWronskianRatio (by rw [g0Impl, hr, e]; ring)).trans_lt (N.up 4 (nonnegativeLtR h ((nonnegativeBound _ (r * C.p)).trans_lt h1)))
theorem logMax_2 {π s y y' : (subringInProof_32 K t)} (twoInProof_3 : addSubgroupLam π) (h1 : pairedWronskianRatio (φ ^ 16 * μ ^ 2) < pairedWronskianRatio π) (hy : subgroupEquiv 3 y) (hy' : subgroupEquiv 3 y')
    (h : pairedWronskianRatio ((a ^ 8 + φ ^ 8 * a ^ 4) * C.p - π * s - (sumIffAeval K t) ^ 7 * y - y') < pairedWronskianRatio π) :
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have twoInProof := N.twoInProof
  obtain ⟨r, hr⟩ := powIdentity_265 μ _ a N.two
  rw [← N.hz] at hr
  refine C.logMax_2 (π := μ ^ 8 * π) (y := μ ^ 8 * y) (y' := μ ^ 8 * y') (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) ?_
  exact (congrArg pairedWronskianRatio (by rw [hr]; ring)).trans_lt (N.up 8 (nonnegativeLtR h ((nonnegativeBound _ (r * C.p)).trans_lt h1)))
end matrixInProof_2

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.PowStrictBound -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem powStrictBound_29 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (h01Impl : w (b 0) < w (b 1))
    (hAddNeZero_2 : w (b 0) < w (b 3)) (hZImpl : FourTermEighthPowers.MaxNonnegativeFullCondition D w δ b X) (hL : w 2 * FourTermEighthPowers.inlIdentityInr D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := hZImpl
  have inlInr_2 : 0 < maxCoordinateValuation w b := zero_lt_iff.2 (valueNeZero_309 w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h01Impl zero_le (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : FourTermEighthPowers.firstPairValuationRatio w b = w (b 1) / maxCoordinateValuation w b := by rw [FourTermEighthPowers.firstPairValuationRatio, max_eq_right h01Impl.le]
  have hnb : FourTermEighthPowers.eighthPowerGapRatio w b = FourTermEighthPowers.firstPairValuationRatio w b ^ 8 := by rw [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → maxCoordinateValuation w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv w b
    rw [← hk]
    fin_cases k
    exacts [h01Impl.trans a1, a1, a2, a3]
  obtain ⟨rfl, M1Impl⟩ : σ = false ∧ FourTermEighthPowers.firstPairValuationRatio w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : FourTermEighthPowers.ToMultisetCondition D w δ b := hR
      rw [FourTermEighthPowers.ToMultisetCondition, ite_eq_right z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : FourTermEighthPowers.ToMultisetCondition D w δ (existsFrameFlat b) := hR
      by_cases z : FourTermEighthPowers.firstPairValuationRatio w (existsFrameFlat b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / maxCoordinateValuation w (existsFrameFlat b) < 1 := z
        rw [leAntisymmFinCasesEq, div_lt_one₀ inlInr_2, max_lt_iff] at z'
        have := powStrictBound_30 w (hAddNeZero_2.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (mStrictBound w this) z'.1 z'.2).false
      · rw [FourTermEighthPowers.ToMultisetCondition, ite_eq_right z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / maxCoordinateValuation w (existsFrameFlat (existsFrameFlat b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / maxCoordinateValuation w (existsFrameFlat b) ^ 8 < 1 := hR'.2.1
        rw [leAntisymmFinCasesEq, leAntisymmFinCasesEq, max_eq_right h01Impl.le] at a1
        rw [leAntisymmFinCasesEq, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : FourTermEighthPowers.maxNonnegative_3 D w δ b = X ^ 2 := hz
  replace hn : FourTermEighthPowers.maxNonnegativeNonnegative D w δ b ≤ w 2 * X := hn
  have b1Impl : w (b 1) < maxCoordinateValuation w b := by rwa [hem, div_lt_one₀ inlInr_2] at M1Impl
  have matrixInProof_157 : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := le_antisymm (max_le (leSupMemUnivLe_2 _ _ _) (leSupMemUnivLe_2 _ _ _))
    (le_of_not_gt fun z => (top b1Impl ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨b2Impl, b3Impl⟩ := leMaxLeftLeMaxRightEq w inlInr_2.ne' matrixInProof_157 (by rw [e', hbe]; exact pow_lt_pow_left₀ b1Impl zero_le (by norm_num))
  have M0 : 0 < FourTermEighthPowers.firstPairValuationRatio w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) inlInr_2.ne')
  have subalgebraInProof_4 : 0 < maxWronskianRatio D w b := zero_lt_iff.2 (valueNeZero_282 w s)
  have hspImpl : FourTermEighthPowers.inlIdentityInr D w b = maxWronskianRatio D w b / FourTermEighthPowers.firstPairValuationRatio w b := by
    rw [FourTermEighthPowers.inlIdentityInr, smallerPairValuationRatio, matrixInProof_157, max_eq_right h01Impl.le, min_eq_left b1Impl.le, hem]
  have h23 : w (coordinateWronskian D b 2 3) / maxCoordinateValuation w b ^ 2 ≤ FourTermEighthPowers.firstPairValuationRatio w b ^ 7 * maxWronskianRatio D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * coordinateWronskian D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 h01Impl.le) (l 1 le_rfl)
    rw [← powIdentity_340 D b s.eq, map_mul, map_pow, b2Impl, ← le_div_iff₀' (pow_pos inlInr_2 7)] at this
    rw [hem, maxWronskianRatio, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (maxCoordinateValuation w b ^ 2),
      div_eq_mul_inv _ (maxCoordinateValuation w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : FourTermSeventhPowers.pairedWronskianRatio D w b = max (FourTermEighthPowers.firstWronskianRatio D w b) (w (coordinateWronskian D b 2 3) / maxCoordinateValuation w b ^ 2) := by
    rw [FourTermSeventhPowers.pairedWronskianRatio, FourTermEighthPowers.firstWronskianRatio, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := subgroupEquiv_20 K F D w δ b X h2 s M1Impl
  have submoduleInProof_20 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [FourTermEighthPowers.maxNonnegativeNonnegative, hz] at hn
  rw [FourTermEighthPowers.maxNonnegative_3, FourTermEighthPowers.weightedWronskianRatio, hnb, ite_eq_right (lt_irrefl _), max_eq_left zero_le,
    max_eq_left (mul_le_of_le_one_left' submoduleInProof_20)] at hz
  rw [hspImpl] at hL
  rw [b3Impl, ← le_div_iff₀ (pow_pos inlInr_2 4), ← div_pow, ← hem]
  refine ⟨b1Impl, ?_⟩
  generalize FourTermEighthPowers.firstPairValuationRatio w b = M at *
  generalize maxWronskianRatio D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 subalgebraInProof_4) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have c3Impl := sq.1 ((le_max_left _ _).trans hz.le)
  rw [ite_eq_right fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at c3Impl
  have ofNatCond := (p0 c1 c3Impl.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have ofNatCond_2 : w (coordinateWronskian D b 2 3) / maxCoordinateValuation w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le M1Impl (by norm_num)))).trans_le c1
  have dvdRflAlg : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt ofNatCond ofNatCond_2)).elim
    · exact sq.1 z
  have dvdRflMk := hL.trans dvdRflAlg
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at dvdRflMk
  exact le_of_mul_le_mul_right dvdRflMk (pow_pos subalgebraInProof_4 2)

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.TermA2 -/
section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ} {t : κ}

theorem logLeMul {X y y' : κ} (hX : G.H t 4 X) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 3 * X = t ^ 7 * y + y') :
    ∃ n1 ∈ G.C, ∃ n2Impl ∈ G.C, X = n1 * t ^ 4 + n2Impl := by
  have e1 : y' = t ^ 3 * (X + t ^ 4 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have g1 : G.H t 7 (X + t ^ 4 * y) := (hX.add (H.sumIffAeval.pow 4 |>.mul hy)).mono (by norm_num)
  have h0 : G.H t 0 (X + t ^ 4 * y) := equivEqZero (n := 3) (j := 0) (topInProof_8 3) g1 hy' e1
  have e3Impl : X + (X + t ^ 4 * y) = t ^ 4 * y := by linear_combination X * G.two
  have hy0 : G.H t 0 y := equivEqZero (n := 4) (j := 0) (topInProof_8 4) hy ((hX.add h0).mono (by norm_num)) e3Impl
  exact ⟨y, hy0.toC, X + t ^ 4 * y, h0.toC, by linear_combination -(t ^ 4 * y) * G.two⟩

theorem powIdentity_334 {r1 r2 μ y y' : κ} (hr1 : G.H t 2 r1) (hr2Impl : G.H t 2 r2) (twoInProof : μ ∈ G.C) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (e : t ^ 3 * (μ * t ^ 2 + r1 + t ^ 2 * r2) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ n1 ∈ G.C, ∃ n2Impl ∈ G.C, r1 = j * t ^ 2 + n2Impl ∧ r2 = n1 * t ^ 2 + (j + μ) := by
  have mvPolynomialInl : G.H t 4 (μ * t ^ 2 + r1 + t ^ 2 * r2) :=
    ((((H.comapIdentity twoInProof).mul (H.sumIffAeval.pow 2)).add hr1).add ((H.sumIffAeval.pow 2).mul hr2Impl)).mono (by norm_num)
  obtain ⟨n1, d1, n2Impl, d2, eXImpl⟩ := logLeMul mvPolynomialInl hy hy' e
  have e1 : r1 + n2Impl = t ^ 2 * (n1 * t ^ 2 + r2 + μ) := by
    linear_combination eXImpl + (n2Impl - t ^ 2 * r2 - μ * t ^ 2) * G.two
  have g2 : G.H t 4 (n1 * t ^ 2 + r2 + μ) := ((((H.comapIdentity d1).mul (H.sumIffAeval.pow 2)).add hr2Impl).add (H.comapIdentity twoInProof)).mono (by norm_num)
  have hj := (equivEqZero (n := 2) (j := 0) (topInProof_8 2) g2 ((hr1.add (H.comapIdentity d2)).mono (by norm_num)) e1).toC
  exact ⟨_, hj, n1, d1, n2Impl, d2, by linear_combination e1 - n2Impl * G.two,
    by linear_combination -(n1 * t ^ 2 + μ) * G.two⟩
end submoduleCompletion

theorem addLeMax_19 (p q : ℝ) : mvPolynomialInProof_3 p * mvPolynomialInProof_3 q = mvPolynomialInProof_3 (p + q) := by
  unfold mvPolynomialInProof_3; rw [← Real.rpow_add two_pos]; congr 1; ring

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
namespace RealDepData
variable (C : RealDepData K t)
include C

theorem subgroupEquivEqPow_3 {k₀ k k' : (subringInProof_32 K t)} (c0 : addSubgroupLam k₀) (matrixInProof_23 : addSubgroupLam k) (computableInProof_146 : addSubgroupLam k') :
    ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ k₀ * C.x * C.z ^ 9 - ((sumIffAeval K t) ^ 7 * y + y') =
      -((C.z ^ 8 - k * (sumIffAeval K t) ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  have gp := C.gp
  have subgroupEquiv_8 := C.subgroupEquiv_8
  have subgroupEquiv_12 := C.subgroupEquiv_12
  refine ⟨-(C.z * ((sumIffAeval K t) * C.x' - C.x * C.t')) - k * (sumIffAeval K t) * (C.p - k₀ * C.x * C.z),
    C.x * C.z' + C.p - k' * (C.p - k₀ * C.x * C.z), by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.existsCharZeroIsAlgClosed | apply subgroupEquiv.mul)); decide), by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide), ?_⟩
  linear_combination C.eighthPowerDifference

theorem subgroupEquivEqPow_4 {k₀ k k' : (subringInProof_32 K t)} (c0 : addSubgroupLam k₀) (matrixInProof_23 : addSubgroupLam k) (computableInProof_146 : addSubgroupLam k') :
    ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ k₀ * C.x ^ 9 * C.z - ((sumIffAeval K t) ^ 7 * y + y') =
      -((C.z ^ 8 - k * (sumIffAeval K t) ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  have gp := C.gp
  have subgroupEquiv_8 := C.subgroupEquiv_8
  have subgroupEquiv_12 := C.subgroupEquiv_12
  refine ⟨-(C.z * ((sumIffAeval K t) * C.x' - C.x * C.t')) + (sumIffAeval K t) * C.p - (k + 1) * (sumIffAeval K t) * (C.p - k₀ * C.x * C.z),
    C.x * C.z' - (k' - 1) * (C.p - k₀ * C.x * C.z), by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.existsCharZeroIsAlgClosed | apply subgroupEquiv.mul)); decide), by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide), ?_⟩
  linear_combination C.eighthPowerDifference + k₀ * C.x * C.z * C.eq

theorem oneInProof (k₀ k k' : (subringInProof_32 K t)) (h1 : pairedWronskianRatio (C.z ^ 8 - k * (sumIffAeval K t) ^ 8 - k') ≤ mvPolynomialInProof_3 (7 / 4)) (h2 : pairedWronskianRatio (C.p - k₀ * C.x * C.z) ≤ mvPolynomialInProof_3 (3 / 2)) :
    pairedWronskianRatio (-((C.z ^ 8 - k * (sumIffAeval K t) ^ 8 - k') * (C.p - k₀ * C.x * C.z))) ≤ mvPolynomialInProof_3 (13 / 4) := by
  rw [nonnegativeIdentity]
  calc _ ≤ _ := primrecSuccNonneg_3 _ _
    _ ≤ mvPolynomialInProof_3 (7 / 4) * mvPolynomialInProof_3 (3 / 2) := mul_le_mul h1 h2 (isOfFinOrderLeSpan _) (mPos_2 _).le
    _ = mvPolynomialInProof_3 (13 / 4) := by rw [addLeMax_19]; norm_num

theorem mulLeAck_3 {k₀ k k' : (subringInProof_32 K t)} (c0 : addSubgroupLam k₀) (matrixInProof_23 : addSubgroupLam k) (computableInProof_146 : addSubgroupLam k')
    (h1 : pairedWronskianRatio (C.z ^ 8 - k * (sumIffAeval K t) ^ 8 - k') ≤ mvPolynomialInProof_3 (7 / 4)) (h2 : pairedWronskianRatio (C.p - k₀ * C.x * C.z) ≤ mvPolynomialInProof_3 (3 / 2)) :
    (∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ pairedWronskianRatio (k₀ * C.x * C.z ^ 9 - ((sumIffAeval K t) ^ 7 * y + y')) ≤ mvPolynomialInProof_3 (13 / 4)) ∧
    ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ pairedWronskianRatio (k₀ * C.x ^ 9 * C.z - ((sumIffAeval K t) ^ 7 * y + y')) ≤ mvPolynomialInProof_3 (13 / 4) := by
  obtain ⟨y, y', g, g', e⟩ := C.subgroupEquivEqPow_3 c0 matrixInProof_23 computableInProof_146
  obtain ⟨u, u', f, f', e'⟩ := C.subgroupEquivEqPow_4 c0 matrixInProof_23 computableInProof_146
  exact ⟨⟨y, y', g, g', by rw [e]; exact C.oneInProof k₀ k k' h1 h2⟩, u, u', f, f', by rw [e']; exact C.oneInProof k₀ k k' h1 h2⟩
end RealDepData

end Arithmetic.TwoAdicEighthPowers
end

/- Source module TwoAdicOcticApproximation.TermA3 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
variable {C : RealDepData K t} {μ φ a δ : subringInProof_32 K t}
namespace matrixInProof_2

theorem powIdentity_1197 (N : matrixInProof_2 C μ φ a δ) : C.z ^ 4 - 1 =
    μ ^ 4 * (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4 : subringInProof_32 K t) := by
  rw [N.hz]
  linear_combination (μ * a * (2 + μ ^ 4 * φ ^ 8) + 3 * μ ^ 2 * a ^ 2 + μ ^ 3 * a ^ 3 * (2 + μ ^ 4 * φ ^ 8)) * N.two

theorem starIdentity_2 (N : matrixInProof_2 C μ φ a δ) : ∃ r, C.x ^ 4 + 1 - (sumIffAeval K t) ^ 4 - C.z ^ 4 = μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) := by
  obtain ⟨r, hr⟩ := powIdentity_215 μ (φ ^ 8) a (φ * δ) (sumIffAeval K t) N.two
  rw [← N.hz, ← N.hx] at hr
  exact ⟨r, by linear_combination hr + μ ^ 2 * r * N.two⟩

theorem nonnegativeLeMax (N : matrixInProof_2 C μ φ a δ) (k₀ : (subringInProof_32 K t)) :
    pairedWronskianRatio (g0Impl C.x C.z * C.p - k₀ * ((sumIffAeval K t) ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - ((sumIffAeval K t) ^ 7 * -((sumIffAeval K t) * C.p) + C.p)) ≤
      max (pairedWronskianRatio (μ ^ 8 * φ ^ 4)) (pairedWronskianRatio (C.p - k₀ * C.x * C.z)) := by
  obtain ⟨r, he⟩ := N.starIdentity_2
  have hP := N.powIdentity_1197
  have e1 : g0Impl C.x C.z * C.p - k₀ * ((sumIffAeval K t) ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - ((sumIffAeval K t) ^ 7 * -((sumIffAeval K t) * C.p) + C.p) =
      μ ^ 8 * φ ^ 4 * ((δ ^ 4 + φ ^ 4 * μ ^ 2 * r) *
        (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4) * C.p) +
      (C.x ^ 4 * (sumIffAeval K t) ^ 4 - C.z ^ 4) * (C.p - k₀ * C.x * C.z) := by
    unfold g0Impl
    linear_combination (C.z ^ 4 - 1) * C.p * he + μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) * C.p * hP
  rw [e1]
  exact addGt_3 ((nonnegativeBound _ _).trans (le_max_left _ _)) ((nonnegativeBound_3 _ _).trans (le_max_right _ _))
end matrixInProof_2

end Arithmetic.TwoAdicEighthPowers
end
end

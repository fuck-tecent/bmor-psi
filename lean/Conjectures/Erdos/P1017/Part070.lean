import Conjectures.Erdos.P1017.Part064
import Conjectures.Erdos.P1017.Part068
import Conjectures.Erdos.P1017.Part069
import Mathlib.Analysis.Real.Sqrt

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedUpperE2UniversalPriceJoin
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem UniversalPhysicalPrimal.ae_universal_negative_price_row
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (R : S.ReverseRecovery)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hr : R.plateau = {p})
    (huPos : 0 < μ.real (S.universalPartnerCommonRegion r p))
    (hu : μ.real (S.universalPartnerCommonRegion r p) <
      1 - 2 * S.originalAtomMass r)
    (θ α : ℝ) (hθ : 0 ≤ θ)
    (hθeq : θ = 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m))
    (ha : ∀ᵐ h ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p h ≤ α)
    (hα : ∀ᵐ x ∂μ.restrict (S.universalNegativeRegion r p),
      α < S.originalAtomMass r - S.universalOwnMass x) :
    ∀ᵐ x ∂μ.restrict (S.universalNegativeRegion r p),
      S.universalHoleChargeRow r p x ≤
        UniversalSignedPrice.priceFunction μ
          (S.universalPartnerHoleRegion r p)
          (S.universalPartnerHoleMissingMass r p) (S.universalRootDeficit r)
          (S.originalAtomMass r) (S.originalAtomMass p)
          (2 * (c - m * d) + m) θ (S.universalOwnMass x)
          (S.universalGoodMissingMass r p d c x) (-S.rootChargeRow r x) +
        S.universalExtraHoleCopyError r p d c x := by
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalNegativeRegion r p
  let G := PhysicalRepresentative.adjacency W m
  have hprod : (μ.restrict H).prod (μ.restrict B) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hrow := ae_mono hprod
    (P.ae_hole_missing_row_le_signed_error S r p hpair hW hd hgap hN
      hA hAhalf hell hmargin)
  have hrowH : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict B),
      (∫ z in IndependentAtomCopy.missingSection G q.1,
        PhysicalRepresentative.charge W m q.2 z ∂μ) +
        m * μ.real (IndependentAtomCopy.missingSection G q.1 ∩
          IndependentAtomCopy.missingSection G q.2) ≤
          S.universalPartnerHoleMissingMass r p q.1 *
            PhysicalRepresentative.charge W m q.1 q.2 +
          S.originalAtomMass p * (-S.rootChargeRow r q.2) +
          S.universalLowGoodErrorRow r p d c q.1 := by
    filter_upwards [hrow,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)),
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (S.measurableSet_universalNegativeRegion r p))]
      with q hq hH hB
    have hbase := hq hH hB
    have hnonpos : m * μ.real (IndependentAtomCopy.missingSection G q.1 ∩
        IndependentAtomCopy.missingSection G q.2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hell.1]) measureReal_nonneg
    nlinarith only [hbase, hnonpos]
  have he : ∀ h, 0 ≤ S.universalLowGoodErrorRow r p d c h := fun h =>
    (S.universalLowGoodErrorRow_mem_Icc r p hpair hW hd hgap hN h).1
  have hbridge := P.ae_universalHoleCopyError_eq_extra S r p hpair R hW hd
    hgap hN hA hAhalf hell hmargin hr huPos
  have hErr := hbridge.mono (fun _ hx => hx.1)
  have hbound := P.ae_hole_negative_charge_row_le_price_of_rows S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin hu
    (S.universalLowGoodErrorRow r p d c) he hrowH θ α hθ hθeq ha hα hErr
  filter_upwards [hbound, hbridge] with x hx herror
  rw [herror.2] at hx
  exact hx
theorem upperE2_universal_scalar_price_false
    (A b u z q ell gamma R chi Ecap Irec N n TB Zd : ℝ)
    (hA : 1 / 3 < A) (hb : b ∈ Icc (0 : ℝ) (1 - 2 * A))
    (hz : 0 ≤ z) (hzu : z ≤ u) (heta : 0 ≤ 1 - A - b - u)
    (hell : ell ∈ Icc (4 / 5 : ℝ) (9 / 11))
    (hgamma : UpperE2UniversalScalar.gammaFloor ell ≤ gamma)
    (hgamma0 : 0 < gamma)
    (hgammaCeil : gamma ≤ (1 - ell) / 2)
    (hR : R = min (1 - 3 * A + b)
      ((1 - u - 2 * ell * A - 3 * gamma) / ell))
    (hzR : z ≤ R) (hq : 0 ≤ q)
    (hpack : q + z ^ 2 ≤ 3509 / 14884 - A ^ 2 - b ^ 2 -
      2 * b * (1 - A - b - u))
    (hIrec : Irec = UpperE2UniversalScalar.originalReciprocal A b u z q)
    (hN : 0 < N) (hNn : N < ell * n)
    (hchi : 0 ≤ chi ∧ chi < 1 / 2)
    (hE : 0 ≤ Ecap ∧ Ecap < 3 * gamma / 5)
    (hZd : 0 ≤ Zd) (hown : TB ≤ z * N)
    (hbudget : TB + Zd ≤ R * N)
    (hcopy : ell * ((A - b) * N - TB + gamma * n) ≤
      max (b * ell - gamma) 0 * Irec * N + chi * Zd + ell * Ecap * n) :
    False := by
  have hell0 : 0 < ell := by linarith only [hell.1]
  have hRcap : R ≤ 1 - 3 * A + b := by
    rw [hR]
    exact min_le_left _ _
  by_cases hprice : 0 ≤ b * ell - gamma
  · have hcopy' : ell * ((A - b) * N - TB + gamma * n) ≤
        ((b * ell - gamma) * Irec) * N + chi * Zd + ell * Ecap * n := by
      simpa only [max_eq_left hprice, mul_assoc] using hcopy
    have hnecessary := UniversalSignedPrice.positive_price_necessary A b gamma ell
      Ecap ((b * ell - gamma) * Irec) chi z R N n TB Zd
      (by linarith only [hell.1]) hgamma0 hE.2 hN hNn hchi.2.le hZd
      hown hbudget hcopy'
    have hnegative := UpperE2UniversalScalar.originalPrice_neg hA.le hb hz hzu
      heta hell hgamma hprice (by simpa only [hR] using hzR) hq hpack
    dsimp only [UpperE2UniversalScalar.originalPrice] at hnegative
    rw [← hIrec, ← hR] at hnegative
    linarith only [hnecessary, hnegative]
  · have hprice' : b * ell - gamma < 0 := lt_of_not_ge hprice
    have hbsmall : b < 1 / 8 := by
      have hmul : (4 / 5 : ℝ) * b ≤ ell * b :=
        mul_le_mul_of_nonneg_right hell.1 hb.1
      nlinarith only [hmul, hprice', hgammaCeil, hell.1]
    have hgap : 0 < A - b - R := by
      linarith only [hRcap, hA, hbsmall]
    have hcopy' : ell * ((A - b) * N - TB + gamma * n) ≤
        chi * Zd + ell * Ecap * n := by
      simpa only [max_eq_right hprice'.le, zero_mul, zero_add] using hcopy
    exact UniversalSignedPrice.nonpositive_price_impossible A b gamma ell Ecap
      chi R N n TB Zd hell0 (by linarith only [hE.2, hgamma0]) hgap
      hN hNn (by linarith only [hchi.2, hell.1]) hZd hbudget hcopy'
private theorem upperE2_hole_alpha_gap
    (A b z q ax : ℝ) (hA : 1 / 3 < A)
    (hz : z ≤ 1 - 3 * A + b) (hax : ax ≤ z) :
    min (1 - 2 * A - b) (Real.sqrt q) < A - ax := by
  have hα := min_le_left (1 - 2 * A - b) (Real.sqrt q)
  linarith only [hα, hA, hz, hax]
private theorem universal_sat_gamma_le_half_delta
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hell : -m < 1) :
    2 * (c - m * d) + m ≤ (1 + m) / 2 := by
  have hbudget := S.empty_sat_corner_shared_budget r p hpair hW hd hgap hN
  have hD : 0 ≤ ∫ h in S.universalPartnerHoleRegion r p,
      S.universalRootDeficit r h ∂μ :=
    integral_nonneg (fun h => (S.universalRootDeficit_mem_Icc r h).1)
  have hscore : 0 ≤ ∫ x in S.universalPartnerCommonRegion r p,
      -(S.rootChargeRow r x + S.rootChargeRow p x) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae
      (S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN),
      S.ae_partner_row_pos_on_universalCommon r p,
      ae_restrict_mem (S.measurableSet_universalPartnerCommonRegion r p)]
      with x hx hp hU
    have hnotr : S.ρ x ≠ r.val := fun h => hU (Or.inl (Or.inl h))
    have hnotp : S.ρ x ≠ p.val := fun h => hU (Or.inl (Or.inr h))
    exact neg_nonneg.mpr (hx hnotr ⟨hnotp, hp⟩)
  have hmass : 0 ≤ (1 + m) * μ.real (S.universalPartnerCommonRegion r p) :=
    mul_nonneg (by linarith only [hell]) measureReal_nonneg
  linarith only [hbudget, hD, hscore, hmass]
theorem UniversalPhysicalPrimal.ae_universal_price_endpoint
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) {d : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hb : S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (Rcap : ℝ)
    (hRcap : Rcap = min (1 - 3 * S.originalAtomMass r + S.originalAtomMass p)
      ((1 - μ.real (S.universalPartnerCommonRegion r p) +
        2 * m * S.originalAtomMass r - 3 * (2 * (c - m * d) + m)) / (-m)))
    (hu : μ.real (S.universalPartnerCommonRegion r p) <
      1 - 2 * S.originalAtomMass r)
    (hDH : (∫ h in S.universalPartnerHoleRegion r p,
      S.universalRootDeficit r h ∂μ) <
        (3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m)) *
          (S.originalAtomMass r - S.universalSharedHoleRadius r p Rcap))
    (hzero : max (1 - 2 * (3 * (2 * (c - m * d) + m) /
      S.originalAtomMass r - (1 + m))) 0 * Rcap <
        2 * (c - m * d) + m) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let ell := -m
    let gamma := 2 * (c - m * d) + m
    let z := S.universalSharedHoleRadius r p Rcap
    let qH := S.universalHoleSquareMoment r p
    let alpha := min (1 - 2 * A - b) (Real.sqrt qH)
    let theta := 3 * gamma / A - (1 + m)
    let DH := ∫ h in S.universalPartnerHoleRegion r p,
      S.universalRootDeficit r h ∂μ
    let chi := if theta < 1 / 2 then
      DH * (1 - 2 * theta) / ((A - z) * (1 - theta) - DH) else 0
    let Irec := μ.real (S.universalPartnerHoleRegion r p) / (A - z) +
      qH / ((A - z) * (A - z - alpha))
    ∀ᵐ x ∂μ.restrict (S.universalNegativeRegion r p),
      UniversalSignedPrice.priceFunction μ (S.universalPartnerHoleRegion r p)
        (S.universalPartnerHoleMissingMass r p) (S.universalRootDeficit r)
        A b gamma theta (S.universalOwnMass x)
        (S.universalGoodMissingMass r p d c x) (-S.rootChargeRow r x) ≤
          (-S.rootChargeRow r x) / ell *
            (max (b * ell - gamma) 0 * Irec +
              S.universalGoodMissingMass r p d c x * chi) := by
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let ell := -m
  let gamma := 2 * (c - m * d) + m
  let z := S.universalSharedHoleRadius r p Rcap
  let qH := S.universalHoleSquareMoment r p
  let alpha := min (1 - 2 * A - b) (Real.sqrt qH)
  let theta := 3 * gamma / A - (1 + m)
  let DH := ∫ h in S.universalPartnerHoleRegion r p,
    S.universalRootDeficit r h ∂μ
  let chi := if theta < 1 / 2 then
    DH * (1 - 2 * theta) / ((A - z) * (1 - theta) - DH) else 0
  let Irec := μ.real (S.universalPartnerHoleRegion r p) / (A - z) +
    qH / ((A - z) * (A - z - alpha))
  have htheta : 0 ≤ theta := by
    have hApos : 0 < A := by dsimp only [A] at *; linarith only [hA]
    have hmul : (3 * gamma / A) * A = 3 * gamma := by
      field_simp
    dsimp only [theta, gamma, A] at *
    have hdelta : 0 ≤ 1 + m := by linarith only [hell.2]
    nlinarith only [hmargin, hmul, hApos, hdelta,
      mul_nonneg (le_of_lt hApos) hdelta]
  have hcap := P.ae_negative_shared_hole_cap S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin hu
  rw [← hRcap] at hcap
  have hzcap : z ≤ Rcap := S.universalSharedHoleRadius_le_capacity r p Rcap
  have hzbad : z ≤ 1 - 3 * A + b := by
    dsimp only [A, b] at *
    rw [hRcap] at hzcap
    exact hzcap.trans (min_le_left _ _)
  have hk : 0 < A - z := by
    dsimp only [A, b] at *
    linarith only [hzbad, hA, hb]
  have halpha : alpha < A - z := by
    dsimp only [alpha, qH]
    exact upperE2_hole_alpha_gap A b z qH z hA hzbad le_rfl
  have ha := S.ae_hole_missing_mass_le_min_capacity_sqrt r p hpair hW hd
    hgap hell.2 hN
  have hDmax := P.ae_hole_deficit_le_one_sub_threshold S r p hpair hW hd
    hgap hN hA hAhalf hell hmargin
  have hv := S.ae_universalNegativeCharge_mem_Ioo r p hW hd hgap hN
  have hown := P.ae_negative_own_le_shared_radius S r p hpair hW hd
    hgap hN hA hAhalf hell hmargin Rcap hcap
  filter_upwards [hv, hown, hcap] with x hx hax hj
  have hax' : S.universalOwnMass x ≤ z := by simpa only [z] using hax
  have hv' : -S.rootChargeRow r x ∈ Icc (0 : ℝ) ell :=
    ⟨hx.1.le, hx.2.le⟩
  have hj0 := S.universalGoodMissingMass_nonneg r p d c x
  have hjR : S.universalGoodMissingMass r p d c x ≤ Rcap := by
    have hown0 := (S.universalOwnMass_mem_Icc x).1
    linarith only [hj, hown0]
  have he := S.universalSignedPrice_le_endpoint r p hpair hW hd hgap
    hell.2 theta z (S.universalOwnMass x) alpha
    (S.universalGoodMissingMass r p d c x) (-S.rootChargeRow r x)
    b gamma ell Rcap htheta hk hDH hax' halpha ha hDmax
    (by dsimp only [ell]; linarith only [hell.1]) hv' hj0 hjR hzero
  simpa only [A, b, ell, gamma, z, qH, alpha, theta, DH, chi, Irec]
    using he
theorem UniversalPhysicalPrimal.no_upper_e2_universal_positive_source
    (S : SelectedHighLowStructure W m) (R : S.ReverseRecovery) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c q : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {p}) (hsource : 0 < μ (S.reverseCompulsorySource {p}))
    (huniv : ∀ᵐ v ∂μ.prod μ, S.ρ v.1 = r.val →
      adjacencyKernel W v.1 v.2 = if S.ρ v.2 = r.val then 0 else 1)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val}) : False := by
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let ell := -m
  let gamma := 2 * (c - m * d) + m
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let B := S.universalNegativeRegion r p
  let Rcap := min (1 - 3 * A + b) ((1 - μ.real U - 2 * ell * A - 3 * gamma) / ell)
  let z := S.universalSharedHoleRadius r p Rcap
  let qH := S.universalHoleSquareMoment r p
  let alpha := min (1 - 2 * A - b) (Real.sqrt qH)
  let theta := 3 * gamma / A - (1 - ell)
  let DH := ∫ h in H, S.universalRootDeficit r h ∂μ
  let chi := if theta < 1 / 2 then
    DH * (1 - 2 * theta) / ((A - z) * (1 - theta) - DH) else 0
  let Irec := μ.real H / (A - z) + qH / ((A - z) * (A - z - alpha))
  let Ecap := (μ.real H - μ.real (S.reverseCompulsorySource {p})) *
    max (ell - theta) 0 * μ.real (S.universalGoodCommonRegion r p d c) / μ.real U
  have hmissing := UpperE2Parameter.missingMass_mem hq
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    constructor <;> linarith only [hmissing.1, hmissing.2]
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) :=
    ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  obtain ⟨hm, hellContact, hfloor⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hell : ell ∈ Ioo (1 / 2 : ℝ) 1 := hellContact
  have hellbox : ell ∈ Icc (4 / 5 : ℝ) (9 / 11) := by
    change -m ∈ Icc (4 / 5 : ℝ) (9 / 11)
    rw [hm]
    have h := UpperE2Parameter.multiplier_mem hq
    exact ⟨by simpa only [neg_neg] using h.1.le, by simpa only [neg_neg] using h.2⟩
  have hgammaFloor : UpperE2UniversalScalar.gammaFloor ell ≤ gamma := by
    have h := UpperE2Parameter.gapFloor_ge_correlated hq
    rw [← neg_eq_iff_eq_neg.mpr hm] at h
    dsimp only [UpperE2UniversalScalar.gammaFloor, gamma, ell]
    linarith only [h, hfloor]
  obtain ⟨hA, hb, hmargin, hcut, hu, hBpos, hNpos, hNbound⟩ :=
    P.universal_upperE2_quantitative_bounds R r p hpair hW hq hdq hvalue
      hderiv hgap hglobal hr hsource huniv hpeak hpositive
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hAhalf : A ≤ 1 / 2 := by dsimp only [A] at *; linarith only [hcut]
  have hcal := P.universal_upperE2_price_calibration S R r p hpair hW hq hdq
    hvalue hderiv hgap hglobal hr hsource huniv hpeak hpositive
  change DH < theta * (A - z) ∧ 0 ≤ chi ∧ chi < 1 / 2 ∧
    1 / 200 < gamma - max (1 - 2 * theta) 0 * Rcap ∧
      0 ≤ Ecap ∧ Ecap < 3 * gamma / 5 at hcal
  obtain ⟨hDH, hchi0, hchiHalf, hzero, hE0, hEhi⟩ := hcal
  have hRdef : Rcap = min (1 - 3 * A + b)
      ((1 - μ.real U + 2 * m * A - 3 * gamma) / (-m)) := by
    dsimp only [Rcap, ell]
    congr 1
    ring
  have hcap := P.ae_negative_shared_hole_cap S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin hu
  change ∀ᵐ x ∂μ.restrict B,
    S.universalOwnMass x + S.universalGoodMissingMass r p d c x ≤
      min (1 - 3 * A + b) ((1 - μ.real U + 2 * m * A - 3 * gamma) / -m) at hcap
  rw [← hRdef] at hcap
  have hR0 : 0 ≤ Rcap :=
    S.universalSharedHoleCapacity_nonneg r p d c Rcap hBpos hcap
  have hz0 : 0 ≤ z := S.universalSharedHoleRadius_nonneg r p Rcap hR0
  have hzu : z ≤ μ.real U := by
    dsimp only [z]
    exact P.universalSharedHoleRadius_le_common_mass S r p hpair hW hd hgap
      hN hA hAhalf hell hmargin Rcap
  have hq0 : 0 ≤ qH := S.universalHoleSquareMoment_nonneg r p
  have hmass := S.universalPartner_regions_mass r p hpair.1
  have hmass' : μ.real H = 1 - A - b - μ.real U := by
    dsimp only [H, A, b, U] at *
    linarith only [hmass]
  have heta : 0 ≤ 1 - A - b - μ.real U := by
    rw [← hmass']
    exact measureReal_nonneg
  have hIrec : Irec = UpperE2UniversalScalar.originalReciprocal A b (μ.real U) z qH := by
    dsimp only [Irec, UpperE2UniversalScalar.originalReciprocal, alpha, qH]
    rw [hmass']
  have hpack0 := P.hole_add_shared_radius_sq_le_original_missing S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin Rcap hR0
  have hpack : qH + z ^ 2 ≤ 3509 / 14884 - A ^ 2 - b ^ 2 -
      2 * b * (1 - A - b - μ.real U) := by
    rw [hdq, hmass'] at hpack0
    dsimp only [qH, z, A, b]
    nlinarith only [hpack0, hmissing.2]
  have hRle : z ≤ Rcap := S.universalSharedHoleRadius_le_capacity r p Rcap
  have hbbox : b ∈ Icc (0 : ℝ) (1 - 2 * A) :=
    ⟨measureReal_nonneg, hb⟩
  have hgamma0 : 0 < gamma := by
    have h := UpperE2Parameter.gapFloor_ge hq
    dsimp only [gamma]
    linarith only [h, hfloor]
  have hNn : S.universalNegativeChargeMass r p < ell * μ.real B := hNbound
  have htheta : 0 ≤ theta := by
    have hApos : 0 < A := by dsimp only [A] at *; linarith only [hA]
    have hmul : (3 * gamma / A) * A = 3 * gamma := by field_simp
    have hdelta : 0 ≤ 1 + m := by linarith only [hell.2]
    dsimp only [theta, gamma, A] at *
    nlinarith only [hmargin, hmul, hApos, hdelta,
      mul_nonneg (le_of_lt hApos) hdelta]
  have hzero' : max (1 - 2 * theta) 0 * Rcap < gamma := by
    linarith only [hzero]
  have hthetaeq : theta = 3 * gamma / A - (1 + m) := by
    dsimp only [theta, ell]
    ring
  rw [hthetaeq] at hDH hzero'
  have hendpoint := P.ae_universal_price_endpoint S r p hpair hW hd hgap
    hN hA hb hAhalf hell hmargin Rcap hRdef hu
    (by simpa only [DH, A, z, gamma] using hDH)
    (by simpa only [A, gamma] using hzero')
  have hUpos : 0 < μ.real U := by
    have hBreal : 0 < μ.real B :=
      ENNReal.toReal_pos hBpos.ne' (measure_ne_top μ B)
    have hBU : B ⊆ U := by
      intro x hx
      exact hx.1
    exact lt_of_lt_of_le hBreal
      (ENNReal.toReal_mono (measure_ne_top μ U) (measure_mono hBU))
  have ha := S.ae_hole_missing_mass_le_min_capacity_sqrt r p hpair hW hd
    hgap hell.2 hN
  have hown := P.ae_negative_own_le_shared_radius S r p hpair hW hd
    hgap hN hA hAhalf hell hmargin Rcap hcap
  have hzbad : z ≤ 1 - 3 * A + b := hRle.trans (min_le_left _ _)
  have halpha : alpha < A - z := by
    have hmin := min_le_left (1 - 2 * A - b) (Real.sqrt qH)
    dsimp only [alpha]
    linarith only [hmin, hA, hzbad]
  have hαae : ∀ᵐ x ∂μ.restrict B,
      alpha < A - S.universalOwnMass x := by
    filter_upwards [hown] with x hx
    linarith only [halpha, hx]
  have hrow := P.ae_universal_negative_price_row S r p hpair R hW hd
    hgap hN hA hAhalf hell hmargin hr hUpos hu theta alpha htheta
    (by exact hthetaeq)
    (by simpa only [alpha, A, b, qH, H] using ha)
    (by simpa only [A, B, z] using hαae)
  have hpartner := P.ae_partner_copy_lower_row S r p hpair hW hd hgap hN
    hA hAhalf hell hmargin
  have hErr := P.integrable_universalExtraHoleCopyError S r p hpair R hW hd hgap
    hN hA hAhalf hell hmargin hr hUpos
  have hErrBound := P.ae_universalExtraHoleCopyError_le S r p hpair R hW hd
    hgap hN hA hAhalf hell hmargin hr hUpos
  have hEmass := S.universal_extra_hole_mass_eq r p hpair hW hd hgap hell.2
  have hErrAE : ∀ᵐ x ∂μ.restrict B,
      S.universalExtraHoleCopyError r p d c x ≤ Ecap := by
    filter_upwards [hErrBound] with x hx
    have h := hx.2
    have htau : -m - (3 * gamma / A - (1 + m)) = ell - theta := by
      dsimp only [ell, theta]
      ring
    change S.universalExtraHoleCopyError r p d c x ≤
      μ.real (S.universalExtraHoleRegion r p) *
        (max (-m - (3 * gamma / A - (1 + m))) 0 *
          μ.real (S.universalGoodCommonRegion r p d c) / μ.real U) at h
    rw [htau, hEmass] at h
    convert h using 1; ring
  rw [hthetaeq] at hrow
  have hpoint : ∀ᵐ x ∂μ.restrict B,
      (A - b) * (-S.rootChargeRow r x) -
        S.universalOwnMass x * (-S.rootChargeRow r x) + gamma ≤
          (max (b * ell - gamma) 0 * Irec * (-S.rootChargeRow r x) +
            chi * ((-S.rootChargeRow r x) * S.universalGoodMissingMass r p d c x)) /
              ell + S.universalExtraHoleCopyError r p d c x := by
    filter_upwards [hpartner, hrow, hendpoint] with x hp hrw he
    calc
      _ ≤ S.universalHoleChargeRow r p x := by
        change (A - b - S.universalOwnMass x) * (-S.rootChargeRow r x) + gamma ≤
          S.universalHoleChargeRow r p x at hp
        nlinarith only [hp]
      _ ≤ UniversalSignedPrice.priceFunction μ H
          (S.universalPartnerHoleMissingMass r p) (S.universalRootDeficit r)
          A b gamma (3 * gamma / A - (1 + m)) (S.universalOwnMass x)
          (S.universalGoodMissingMass r p d c x) (-S.rootChargeRow r x) +
            S.universalExtraHoleCopyError r p d c x := by
              simpa only [H, A, b, gamma] using hrw
      _ ≤ (-S.rootChargeRow r x) / ell *
          (max (b * ell - gamma) 0 * Irec +
            S.universalGoodMissingMass r p d c x * chi) +
            S.universalExtraHoleCopyError r p d c x := by
              convert add_le_add_left he
                (S.universalExtraHoleCopyError r p d c x) using 1;
                simp only [A, b, ell, gamma, H, Irec, qH, alpha, chi, DH, z,
                  hthetaeq]
      _ = _ := by ring
  have hjInt : IntegrableOn (fun x => -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x) B μ := by
    convert (S.integrable_universalWeightedGoodMissing r p d c).integrableOn using 1
    ext x
    ring
  have hswap : (∫ x in B, -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x ∂μ) =
      S.universalWeightedGoodMissingMoment r p d c := by
    change (∫ x in B, -S.rootChargeRow r x *
      S.universalGoodMissingMass r p d c x ∂μ) =
      ∫ x in B, S.universalGoodMissingMass r p d c x * (-S.rootChargeRow r x) ∂μ
    congr 1
    funext x
    ring
  have hcopy0 := UniversalSignedPrice.integrated_signed_copy B
    (fun x => -S.rootChargeRow r x) S.universalOwnMass
    (S.universalGoodMissingMass r p d c)
    (S.universalExtraHoleCopyError r p d c)
    A b gamma ell (max (b * ell - gamma) 0 * Irec) chi
    (by linarith only [hell.1])
    ((S.integrable_universalNegativeCharge r).integrableOn)
    ((S.integrable_universalWeightedOwn r).integrableOn)
    hjInt hErr.1 hpoint
  rw [hswap] at hcopy0
  change ell * ((A - b) * S.universalNegativeChargeMass r p -
    S.universalWeightedOwnMoment r p + gamma * μ.real B) ≤
      max (b * ell - gamma) 0 * Irec * S.universalNegativeChargeMass r p +
        chi * S.universalWeightedGoodMissingMoment r p d c +
          ell * (∫ x in B, S.universalExtraHoleCopyError r p d c x ∂μ) at hcopy0
  have hErrInt : (∫ x in B, S.universalExtraHoleCopyError r p d c x ∂μ) ≤
      Ecap * μ.real B := by
    have hmono := integral_mono_ae hErr.1
      (integrable_const (μ := μ.restrict B) Ecap) hErrAE
    rw [setIntegral_const, smul_eq_mul] at hmono
    simpa only [mul_comm] using hmono
  have hcopy : ell * ((A - b) * S.universalNegativeChargeMass r p -
    S.universalWeightedOwnMoment r p + gamma * μ.real B) ≤
      max (b * ell - gamma) 0 * Irec * S.universalNegativeChargeMass r p +
        chi * S.universalWeightedGoodMissingMoment r p d c +
          ell * Ecap * μ.real B := by
    have hscale := mul_le_mul_of_nonneg_left hErrInt
      (le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hell.1))
    nlinarith only [hcopy0, hscale]
  have hownBudget := P.weighted_own_le_shared_radius S r p hpair hW hd
    hgap hN hA hAhalf hell hmargin Rcap hcap
  have htotalBudget := P.weighted_hole_inventory_le_actual S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin hu
  rw [← hRdef] at htotalBudget
  have hZd0 : 0 ≤ S.universalWeightedGoodMissingMoment r p d c := by
    apply integral_nonneg_of_ae
    filter_upwards [S.ae_universalNegativeCharge_mem_Ioo r p hW hd hgap hN]
      with x hx
    exact mul_nonneg (S.universalGoodMissingMass_nonneg r p d c x) hx.1.le
  have hgammaCeil : gamma ≤ (1 - ell) / 2 := by
    have h := universal_sat_gamma_le_half_delta S r p hpair hW hd hgap hN hell.2
    dsimp only [gamma, ell]
    linarith only [h]
  exact upperE2_universal_scalar_price_false A b (μ.real U) z qH ell gamma
    Rcap chi Ecap Irec (S.universalNegativeChargeMass r p) (μ.real B)
    (S.universalWeightedOwnMoment r p)
    (S.universalWeightedGoodMissingMoment r p d c)
    hA hbbox hz0 hzu heta hellbox hgammaFloor hgamma0 hgammaCeil
    rfl hRle hq0 hpack hIrec hNpos hNn ⟨hchi0, hchiHalf⟩
    ⟨hE0, hEhi⟩ hZd0 hownBudget htotalBudget hcopy
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalMiddleDeficitCases
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
private theorem middle_partner_universal_of_empty_holes (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hnull : μ (S.universalPartnerHoleRegion r p) = 0) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = p.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = p.val then 0 else 1 := by
  have hnotH : ∀ᵐ x ∂μ, x ∉ S.universalPartnerHoleRegion r p :=
    compl_mem_ae_iff.mpr hnull
  have hSAT := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hpair.symm.row_on_other
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hsets : ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood p ↔ S.ρ x ≠ p.val := by
    filter_upwards [hnotH, hSAT] with x hn hs
    constructor
    · exact fun h => h.1
    · intro hxp
      by_cases hxr : S.ρ x = r.val
      · exact ⟨hxp, by rw [hs hxr]; linarith only [hmneg]⟩
      · by_contra hnot
        exact hn (by
          intro hh
          rcases hh with (hh | hh) | hh
          · exact hxr hh
          · exact hxp hh
          · exact hnot hh)
  filter_upwards [S.ae_root_adjacency p hW hd hgap,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
    Measure.quasiMeasurePreserving_snd.ae hsets] with z hz ha hs hzp
  change adjacencyKernel W z.1 z.2 =
    (if PhysicalRepresentative.adjacency W m z.1 z.2 = true then 1 else 0) at ha
  by_cases hy : S.ρ z.2 = p.val
  · have hf : PhysicalRepresentative.adjacency W m z.1 z.2 = false :=
      Bool.eq_false_iff.mpr (fun he => (hs.mp ((hz hzp).mp he)) hy)
    simpa only [hf, Bool.false_eq_true, ite_false, hy, ite_true] using ha
  · have ht := (hz hzp).mpr (hs.mpr hy)
    simpa only [ht, ite_true, hy, ite_false] using ha
theorem universal_partner_hole_pos_e2 (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1) :
    0 < μ (S.universalPartnerHoleRegion r p) := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ Benchmark.e2_density_mem hq
  apply bot_lt_iff_ne_bot.mpr
  intro hnull
  exact hpair.not_both_universal_e2 hW hq hdq hgap hglobal huniv
    (S.middle_partner_universal_of_empty_holes r p hpair hW hd hgap hnull)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleLargeUniversalGuards
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c q : ℝ}
theorem middle_large_universal_initial_guards (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1) :
    ∃ _P : S.UniversalPhysicalPrimal r c,
      157 / 1000 < q ∧ S.originalAtomMass r ∈ Ioo (1 / 3 : ℝ) (369 / 1000) ∧
      0 < μ (S.universalPartnerHoleRegion r p) ∧
      m = -LowerE2Scalar.multiplier q ∧ -m ∈ Ioo (4 / 5 : ℝ) 1 ∧
      LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m ∧
      S.originalAtomMass r ≤ (1 - m - 4 * (c - m * d)) / (1 + m) ∧
      (1 - m - 4 * (c - m * d)) / (1 + m) <
        9 * q / (2 * LowerE2Scalar.denominator q) ∧
      9 * q / (2 * LowerE2Scalar.denominator q) ≤ 45 / 122 ∧
      S.originalAtomMass p ∈ Ioo (0 : ℝ) (1 / 3) ∧
      S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r ∧
      0 ≤ μ.real (S.universalPartnerCommonRegion r p) ∧
      μ.real (S.universalPartnerCommonRegion r p) ≤
        1 - S.originalAtomMass r - S.originalAtomMass p ∧
      2 * S.originalAtomMass r * (1 + m) < 3 * (2 * (c - m * d) + m) := by
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith only [hq.1], hq.2.le⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ Benchmark.e2_density_mem hq'
  have hcut : 157 / 1000 < q := by
    by_contra hn
    have hle := le_of_not_gt hn
    by_cases hsmall : q ≤ 7 / 50
    · exact S.no_universal_middle_small_parameter_saturated_peak r p hpair hW
        ⟨hq'.1, hsmall⟩ hdq hgap hglobal hpeak huniv
    · exact S.no_universal_middle_low_parameter_saturated_peak r p hpair hW
        ⟨(lt_of_not_ge hsmall).le, hle⟩ hdq hgap hglobal hpeak huniv
  have hthird : 1 / 3 < S.originalAtomMass r := by
    by_contra hn
    exact S.no_universal_e2_small_head_saturated_peak r p hpair hW hq' hdq hgap hglobal
      hpeak huniv (le_of_not_gt hn)
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq' hdq hgap hglobal
  have hell45 : 4 / 5 < -m := by
    rw [hm, neg_neg]
    unfold LowerE2Scalar.multiplier
    apply (lt_div_iff₀ (by linarith only [hq.1])).mpr
    linarith only [hq.2]
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  obtain ⟨P⟩ := S.exists_universal_physical_primal r hW hd hgap hN
  have hholes := S.universal_partner_hole_pos_e2 r p hpair hW hq' hdq hgap hglobal huniv
  have hAy := S.universal_atom_mass_le_saturated_deficit_ratio
    r p hpair hW hd hgap hell.2 hN hholes
  have hdelta : 0 < 1 + m := by linarith only [hell.2]
  have hdef : 1 - m - 4 * (c - m * d) <
      (1 + m) * (9 * q / (2 * LowerE2Scalar.denominator q)) := by
    have href := LowerE2Scalar.deficit_eq_gap_mul_ratio hq'.1.le
    rw [show LowerE2Scalar.multiplier q = -m by linarith only [hm]] at href
    nlinarith only [href, hgamma]
  have hyupper : (1 - m - 4 * (c - m * d)) / (1 + m) <
      9 * q / (2 * LowerE2Scalar.denominator q) :=
    (div_lt_iff₀ hdelta).mpr (by nlinarith only [hdef])
  have hratio : 9 * q / (2 * LowerE2Scalar.denominator q) ≤ 45 / 122 := by
    have hh := LowerE2Scalar.universal_ratio_monotoneOn_middle ⟨hq'.1.le, hq'.2⟩
      (by norm_num : (1 / 5 : ℝ) ∈ Icc (0 : ℝ) (1 / 5)) hq'.2
    norm_num [LowerE2Scalar.denominator] at hh
    simpa only [LowerE2Scalar.denominator] using hh
  have hAcap : S.originalAtomMass r < 369 / 1000 := by
    linarith only [hAy, hyupper, hratio]
  obtain ⟨v, _, hlower, hupper⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hholes.ne'
    ((S.ae_universalPartnerHole_degree_ge_twice_mass r p hpair hW hd hgap hell.2 hN).and
      (S.ae_universalPartnerHole_degree_le_one_sub_partner_mass r p hW hd hgap))
  have hb : S.originalAtomMass p ≤ 1 - 2 * S.originalAtomMass r := by
    change 2 * S.originalAtomMass r ≤ ∫ z, adjacencyKernel W v z ∂μ at hlower
    linarith only [hlower, hupper]
  have hbpos : 0 < S.originalAtomMass p :=
    ENNReal.toReal_pos (S.hfibers p.val p.property).2.1.ne' (measure_ne_top μ _)
  have hbthird : S.originalAtomMass p < 1 / 3 := by linarith only [hb, hthird]
  have hmass := S.universalPartner_regions_mass r p hpair.1
  have hu : 0 ≤ μ.real (S.universalPartnerCommonRegion r p) := measureReal_nonneg
  have heta : 0 ≤ μ.real (S.universalPartnerHoleRegion r p) := measureReal_nonneg
  have hucap : μ.real (S.universalPartnerCommonRegion r p) ≤
      1 - S.originalAtomMass r - S.originalAtomMass p := by linarith only [hmass, heta]
  have hyid : (1 + m) * ((1 - m - 4 * (c - m * d)) / (1 + m)) =
      (1 + m) - 2 * (2 * (c - m * d) + m) := by
    rw [mul_div_cancel₀ _ hdelta.ne']
    ring
  have hscaled := mul_nonneg hdelta.le (sub_nonneg.mpr hAy)
  have hmargin : 2 * S.originalAtomMass r * (1 + m) < 3 * (2 * (c - m * d) + m) := by
    have hycap : (1 - m - 4 * (c - m * d)) / (1 + m) < 369 / 1000 := by
      linarith only [hyupper, hratio]
    have hpos := mul_pos hdelta
      (show 0 < 3 - 7 * ((1 - m - 4 * (c - m * d)) / (1 + m)) by
        linarith only [hycap])
    nlinarith only [hyid, hscaled, hpos]
  exact ⟨P, hcut, ⟨hthird, hAcap⟩, hholes, hm, ⟨hell45, hell.2⟩, hgamma,
    hAy, hyupper, hratio, ⟨hbpos, hbthird⟩, hb, hu, hucap, hmargin⟩
theorem middle_large_universal_partner_recovery (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = r.val then 0 else 1)
    (hA : 1 / 3 < S.originalAtomMass r) :
    ∃ R : S.ReverseRecovery, R.plateau = {p} ∧
      0 < μ (S.reverseCompulsorySource {p}) ∧ S.originalAtomMass r < R.height ∧
      0 ≤ μ.real (S.universalPartnerHoleRegion r p) -
        μ.real (S.reverseCompulsorySource {p}) ∧
      μ.real (S.universalPartnerCommonRegion r p) +
          (μ.real (S.universalPartnerHoleRegion r p) -
            μ.real (S.reverseCompulsorySource {p})) < 1 - 2 * S.originalAtomMass r := by
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith only [hq.1], hq.2.le⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ Benchmark.e2_density_mem hq'
  have hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3) := by
    rw [hdq]
    exact Benchmark.benchmark_e2_q hq'
  have hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d := by
    rw [hdq]
    exact Benchmark.benchmark_hasDerivAt_e2_q hq'
  have hell := (hW.e2_gamma_floor hq' hdq hgap hglobal).2.1.2
  obtain ⟨_, _, _, _, R, j, k, hj, hsource, hkj, hk, _, _, _, hloc⟩ :=
    S.exists_middle_e2_one_center_entry hW hq hdq hvalue hderiv hgap hglobal
  obtain ⟨hDelta, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  have hkr : k = r := (hk S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst k
  have hjoined : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.rootNeighborhood j := by
    rcases hloc with ⟨_, hprivate⟩ | hjoined
    · have hpos : 0 < (μ.prod μ) ({x | S.ρ x = r.val} ×ˢ {x | S.ρ x = j.val}) := by
        rw [Measure.prod_prod]
        exact pos_iff_ne_zero.mpr (mul_ne_zero (S.hfibers r.val r.property).2.1.ne'
          (S.hfibers j.val j.property).2.1.ne')
      obtain ⟨z, hz, hu, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
        ((ae_restrict_of_ae huniv).and (ae_restrict_of_ae hprivate))
      have hne : S.ρ z.2 ≠ r.val := fun he => hkj (Subtype.ext (he.symm.trans hz.2))
      have hu' := hu hz.1
      have hp' := hp hz.1
      rw [ite_eq_right hne] at hu'
      rw [ite_eq_left (show S.ρ z.2 = r.val ∨ S.ρ z.2 = j.val from Or.inr hz.2)] at hp'
      exact False.elim (by linarith only [hu', hp'])
    · exact hjoined
  have hrj : S.IsSaturatedAtomPair r j := by
    rcases R.middle_e2_joined_peak_caseSplits hW hq hdq hvalue hderiv hgap hglobal
        j r hj hkj hpeak hjoined with ⟨hrj, _, _⟩ | ⟨_, _, _, hsmall⟩
    · exact hrj
    · exact False.elim ((not_lt_of_ge hA.le) hsmall)
  have hjp : j = p := by
    rcases hpair.unique hrj hW hd hgap hell with h | h
    · exact h.2.symm
    · exact False.elim (hpair.1 h.2.symm)
  subst j
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hheight := R.universal_atom_mass_lt_singleton_height r p hpair.1 hW hj hN
  have hmargin := R.universal_partner_source_mass_margin r p hpair hW hd hgap hell hj hN
  exact ⟨R, hj, hsource, hheight, hmargin.1, hmargin.2⟩
omit [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem UniversalPhysicalPrimal.middle_large_universal_negative_region_pos_of_ratio
    (S : SelectedHighLowStructure W m) (R : S.ReverseRecovery) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hr : R.plateau = {p})
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r) (hAhi : S.originalAtomMass r < 369 / 1000)
    (hell : -m ∈ Ioo (4 / 5 : ℝ) 1)
    (hratio : (1 - m - 4 * (c - m * d)) / (1 + m) < 369 / 1000)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    0 < μ (S.universalNegativeRegion r p) := by
  by_contra hn
  have hnull : μ (S.universalNegativeRegion r p) = 0 :=
    le_antisymm (le_of_not_gt hn) zero_le
  have hnot := measure_eq_zero_iff_ae_notMem.mp hnull
  let U := S.universalPartnerCommonRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let A := S.originalAtomMass r
  let gamma := 2 * (c - m * d) + m
  let ell := -m
  let delta := 1 + m
  have hdelta : 0 < delta := by dsimp only [delta]; linarith only [hell.2]
  have hell0 : 0 < ell := by dsimp only [ell]; linarith only [hell.1]
  have hbeta : ∀ᵐ x ∂μ, x ∈ U → 0 ≤ S.rootChargeRow r x := by
    filter_upwards [hnot] with x hx hxU
    exact le_of_not_gt (fun h => hx ⟨hxU, h⟩)
  have hAhi' : S.originalAtomMass r < 2 / 5 := by linarith only [hAhi]
  have hbad := R.universal_upperE2_bad_region_pos r p hpair hW hd hgap hr hN
    hA hAhi' hell hmargin
  have hu := R.universal_partner_source_mass_margin r p hpair hW hd hgap hell.2 hr hN
  have hu' : μ.real U < 1 - 2 * A := by
    have h := hu.2
    change μ.real U + _ < 1 - 2 * A at h
    linarith only [h, hu.1]
  have hell' : -m ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨by linarith only [hell.1], hell.2⟩
  have hAhalf : S.originalAtomMass r ≤ 1 / 2 := by linarith only [hAhi]
  have hrow := (ae_restrict_iff' (S.measurableSet_universalUpperE2BadRegion r p d c)).mp
    (P.ae_empty_sat_corner_bad_row S r p hpair hW hd hgap hN hA hAhalf hell' hmargin)
  have hsubset := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap hN
    hA hAhalf hell' hmargin
  have hGint : Integrable (fun q : Ω × Ω => adjacencyKernel W q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound (adjacencyKernel_measurable W) 1 (adjacencyKernel_bound W)
  obtain ⟨x, hx, hrx, hb, hs, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hbad.ne'
    (ae_restrict_of_ae (hrow.and (hbeta.and (hsubset.and hGint.prod_right_ae))))
  have hxU : x ∈ U := hs hx
  have hmissing : 0 ≤ 1 - ∫ z, adjacencyKernel W x z ∂μ := by
    have h := integral_mono_ae hg (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun z => (adjacency_moment_mem W (x, z)).2))
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_nonneg] using h
  have hproduct := mul_nonpos_of_nonneg_of_nonpos (hb hxU)
    (show 2 * A + μ.real U - 1 ≤ 0 by linarith only [hu'])
  have hraw := hrx hx
  have hcap : 3 * gamma ≤ delta * (1 - μ.real U) := by
    have hraw' : gamma + ell * (1 - ∫ z, adjacencyKernel W x z ∂μ) ≤
        S.rootChargeRow r x * (2 * A + μ.real U - 1) +
          1 - m - 4 * (c - m * d) - delta * μ.real U := by
      dsimp only [gamma, ell, A, U, delta]
      nlinarith only [hraw]
    have hm := mul_nonneg hell0.le hmissing
    dsimp only [gamma, delta, ell] at *
    linarith only [hraw', hproduct, hm]
  have hUbound : ∀ᵐ x ∂μ.restrict U, p.val x ≤ ell := by
    filter_upwards [ae_restrict_of_ae hbeta,
      ae_restrict_of_ae (S.ae_universalRootDeficit_eq_shifted_row p hW hd hgap),
      S.ae_partner_row_pos_on_universalCommon r p,
      ae_restrict_of_ae (S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN),
      ae_restrict_mem (S.measurableSet_universalPartnerCommonRegion r p)]
      with y hb hy hp hscore hyU
    have hyr : S.ρ y ≠ r.val := fun h => hyU (Or.inl (Or.inl h))
    have hs := hscore hyr (S.common_region_mem_rootNeighborhood r p hyU)
    rw [ite_eq_left hp] at hy
    change 1 - S.rootChargeRow p y = _ at hy
    dsimp only [ell]
    linarith only [hy, hs, hb hyU]
  have hint := integral_mono_ae
    ((Lp.memLp p.val).integrable (by norm_num)).integrableOn
    (integrable_const ell) hUbound
  rw [S.universal_partner_common_row_integral r p hpair hW,
    setIntegral_const, smul_eq_mul] at hint
  have hstationary := mul_le_mul_of_nonneg_left hint hdelta.le
  have hcapscaled := mul_le_mul_of_nonneg_left hcap hell0.le
  have hpaid : gamma * (1 + 2 * ell) ≤ (1 - ell ^ 2) * A := by
    dsimp only [delta, ell, gamma, A] at *
    nlinarith only [hstationary, hcapscaled]
  have hyid : delta * ((1 - m - 4 * (c - m * d)) / (1 + m)) = delta - 2 * gamma := by
    dsimp only [delta, gamma]
    rw [mul_div_cancel₀ _ hdelta.ne']
    ring
  have hgammaLower : delta * (631 / 2000) < gamma := by
    have hscale := mul_pos hdelta (sub_pos.mpr hratio)
    nlinarith only [hyid, hscale]
  have hbracket : 0 < (631 / 2000 : ℝ) * (1 + 2 * ell) - (1 + ell) * A := by
    have hscale := mul_pos (show 0 < 369 / 1000 - A by exact sub_pos.mpr hAhi)
      (show 0 < 1 + ell by linarith only [hell0])
    have hell45 : 4 / 5 < ell := hell.1
    nlinarith only [hscale, hell45]
  have hstrict := mul_pos hdelta hbracket
  have hgammaStrict := mul_pos (sub_pos.mpr hgammaLower)
    (show 0 < 1 + 2 * ell by linarith only [hell0])
  have hidentity : delta * (1 + ell) = 1 - ell ^ 2 := by dsimp only [delta, ell]; ring
  have hidentityScaled := congrArg (fun t => t * A) hidentity
  nlinarith only [hpaid, hstrict, hgammaStrict, hidentityScaled]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalDeficitTangents
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem atomic_schur_tangent
    (S : SelectedHighLowStructure W m) (r p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r p)
    (hzero : S.headPairing p j = 0)
    (ht : wholeRowDegree p.val < wholeRowDegree j.val)
    (hv0 : wholeRowDegree r.val + wholeRowDegree p.val < 4 * d) :
    (1 - m - 4 * (c - m * d)) *
        (wholeRowDegree j.val - wholeRowDegree p.val) /
        (4 * d - wholeRowDegree r.val - wholeRowDegree p.val) ≤
      (1 - m) - S.headPairing r j := by
  let a := S.normalizedHead r
  let b := S.normalizedHead p
  let z := S.normalizedHead j
  let o := Lp.const 2 μ (1 : ℝ)
  let g := adjacencyOperator W o
  let B := schurForm W m
  let f := S.saturatedDirection r p
  let w := b - z
  let t := wholeRowDegree j.val - wholeRowDegree p.val
  let v0 := 4 * d - wholeRowDegree r.val - wholeRowDegree p.val
  let v := f - (v0 / t) • w
  have htpos : 0 < t := sub_pos.mpr ht
  have hv0pos : 0 < v0 := by dsimp [v0]; linarith
  have hsym (x y : Lp ℝ 2 μ) : B x y = B y x := schurForm_symm x y
  have haa : B a a = 0 := S.schurForm_head_self r
  have hbb : B b b = 0 := S.schurForm_head_self p
  have hzz : B z z = 0 := S.schurForm_head_self j
  have hab : B a b = 1 - m := by
    change ⟪shiftedOperator W m a, b⟫ = 1 - m
    rw [S.operator_normalizedHead r, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers p.val p.property).2.1 r.val (1 - m) hpair.row_on_other
  have hbz : B b z = 0 := hzero
  have hzb : B z b = 0 := (hsym z b).trans hbz
  have hba : B b a = 1 - m := (hsym b a).trans hab
  have hbe : B b o = 2 * (c - m * d) := by
    rw [hsym b o]
    exact S.schurForm_constant_head p hW
  have hze : B z o = 2 * (c - m * d) := by
    rw [hsym z o]
    exact S.schurForm_constant_head j hW
  have hob : B o b = 2 * (c - m * d) := (hsym o b).trans hbe
  have hoz : B o z = 2 * (c - m * d) := (hsym o z).trans hze
  have hff : B f f = 2 * (1 - m - 4 * (c - m * d)) := by
    change ⟪shiftedOperator W m f, f⟫ = _
    convert hpair.shifted_energy hW using 1; ring
  have hww : B w w = 0 := by
    dsimp only [w]
    simp only [map_sub, LinearMap.sub_apply]
    rw [hbb, hbz, hzb, hzz]
    ring
  have hfw : B f w = (1 - m) - B a z := by
    change B (a + b - (2 : ℝ) • o) (b - z) = _
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hab, hbb, hbz, hob, hoz]
    ring
  have hwf : B w f = B f w := hsym w f
  have hfmean : (∫ x, f x ∂μ) = 0 := S.saturatedDirection_integral r p
  have hwmean : (∫ x, w x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪o, b - z⟫ = 0
    rw [inner_sub_right]
    have hbo : ⟪o, b⟫ = 1 := by
      rw [KernelOperator.inner_constant_one]
      exact KernelOperator.normalizedSetL2_integral _ _
        (S.hfibers p.val p.property).2.1
    have hzo : ⟪o, z⟫ = 1 := by
      rw [KernelOperator.inner_constant_one]
      exact KernelOperator.normalizedSetL2_integral _ _
        (S.hfibers j.val j.property).2.1
    rw [hbo, hzo]
    ring
  have hvmean : (∫ x, v x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    simp only [v, inner_sub_right, real_inner_smul_right,
      KernelOperator.inner_constant_one]
    rw [hfmean, hwmean]
    ring
  have hfbound : f ∈ KernelOperator.boundedL2Submodule μ :=
    S.saturatedDirection_bounded r p
  have hwbound : w ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      (KernelOperator.normalizedSetL2_bounded _ _)
      (KernelOperator.normalizedSetL2_bounded _ _)
  have hvbound : v ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem hfbound
      ((KernelOperator.boundedL2Submodule μ).smul_mem _ hwbound)
  have hdegp : ⟪g, b⟫ = wholeRowDegree p.val := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers p.val p.property).2.1 g _
      (wholeRowFiber_degree W m S.ρ p.val (S.hfibers p.val p.property).2.2.2)
  have hdegj : ⟪g, z⟫ = wholeRowDegree j.val := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers j.val j.property).2.1 g _
      (wholeRowFiber_degree W m S.ρ j.val (S.hfibers j.val j.property).2.2.2)
  have hwdegree : ⟪g, w⟫ = -t := by
    dsimp only [w, t]
    rw [inner_sub_right, hdegp, hdegj]
    ring
  have hfdegree : ⟪g, f⟫ = -v0 := by
    have heq : ⟪g, f⟫ = ∫ x, g x * f x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring)
    rw [heq]
    have hfirst := hpair.adjacency_first_variation hW
    change (∫ x, g x * f x ∂μ) =
      wholeRowDegree r.val + wholeRowDegree p.val - 4 * d at hfirst
    dsimp [v0]
    linarith
  have hvdegree : ⟪g, v⟫ = 0 := by
    rw [show v = f - (v0 / t) • w from rfl,
      inner_sub_right, real_inner_smul_right, hfdegree, hwdegree]
    have hcancel : (v0 / t) * t = v0 := by field_simp
    linarith
  have hQ : B v v ≤ 0 :=
    hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular
      v hvbound hvmean hvdegree
  have hQexp : B v v = 2 * (1 - m - 4 * (c - m * d)) -
      2 * (v0 / t) * ((1 - m) - B a z) := by
    dsimp only [v]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [hff, hww, hwf, hfw]
    ring
  have hbound : (1 - m - 4 * (c - m * d)) * t / v0 ≤
      (1 - m) - B a z := by
    rw [hQexp] at hQ
    have hmul : (1 - m - 4 * (c - m * d)) * t ≤
        ((1 - m) - B a z) * v0 := by
      have hstep : 1 - m - 4 * (c - m * d) ≤
          (v0 / t) * ((1 - m) - B a z) := by linarith
      calc
        _ ≤ ((v0 / t) * ((1 - m) - B a z)) * t :=
          mul_le_mul_of_nonneg_right hstep htpos.le
        _ = ((1 - m) - B a z) * v0 := by
          field_simp
    exact (div_le_iff₀ hv0pos).mpr hmul
  exact hbound
private theorem ae_universal_charge_row_eq_shifted_plus
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y =
      r.val y + m * (if 0 < r.val y then 1 else 0) := by
  let I : Set Ω := {x | S.ρ x = r.val}
  have hIpos : 0 < μ I := (S.hfibers r.val r.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict I,
      chargeKernel W x =ᵐ[μ]
        fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I →
      PhysicalRepresentative.charge W m p.1 p.2 = S.rootChargeRow r p.2 ∧
      PhysicalRepresentative.charge W m p.1 p.2 = chargeKernel W p.1 p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hr hp hi
    exact ⟨hr hi, hp⟩
  obtain ⟨x, hxI, hxrows, hxpair⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hIpos.ne' (hrows.and (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)))
  filter_upwards [hxrows, hxpair] with y hy hp
  exact (hp hxI).1.symm.trans ((hp hxI).2.trans hy)
theorem universal_root_deficit_average_eq_schur
    (S : SelectedHighLowStructure W m) (r p j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hj : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) :
    (μ.real {x | S.ρ x = j.val})⁻¹ *
        ∫ x in {x | S.ρ x = j.val}, S.universalRootDeficit r x ∂μ =
      (1 - m) - S.headPairing r j := by
  let J : Set Ω := {x | S.ρ x = j.val}
  have hJ : MeasurableSet J := (S.hfibers j.val j.property).1
  have hJpos : 0 < μ.real J := ENNReal.toReal_pos
    (S.hfibers j.val j.property).2.1.ne' (measure_ne_top μ J)
  have hJnotr : ∀ᵐ x ∂μ.restrict J, S.ρ x ≠ r.val := by
    filter_upwards [hj, ae_restrict_mem hJ] with x hx hJx hEq
    exact hx (Or.inl (Or.inl hEq))
  have hrowpos : ∀ᵐ x ∂μ.restrict J, 0 < r.val x := by
    filter_upwards [ae_restrict_of_ae (S.ae_universal_rootNeighborhood_iff r hW hd hgap hN),
      hJnotr] with x hx hne
    exact (hx.mpr hne).2
  have hcharge : ∀ᵐ x ∂μ.restrict J,
      S.rootChargeRow r x = r.val x + m := by
    filter_upwards [ae_restrict_of_ae
      (S.ae_universal_charge_row_eq_shifted_plus r hW hd hgap), hrowpos]
      with x hx hpos
    simpa only [ite_eq_left hpos, mul_one] using hx
  have hdeficit : ∀ᵐ x ∂μ.restrict J,
      S.universalRootDeficit r x = (1 - m) - r.val x :=
    hcharge.mono (fun _ hx => by simp [universalRootDeficit, hx]; ring)
  have hrint : Integrable (r.val : Ω → ℝ) (μ.restrict J) :=
    ((Lp.memLp r.val).integrable (by norm_num)).integrableOn
  have hint : (∫ x in J, S.universalRootDeficit r x ∂μ) =
      μ.real J * (1 - m) - ∫ x in J, r.val x ∂μ := by
    rw [integral_congr_ae hdeficit]
    rw [integral_sub (integrable_const _) hrint,
      setIntegral_const, smul_eq_mul]
  have hpairing : S.headPairing r j =
      (μ.real J)⁻¹ * ∫ x in J, r.val x ∂μ := by
    change ⟪shiftedOperator W m (S.normalizedHead r), S.normalizedHead j⟫ = _
    rw [S.operator_normalizedHead r, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner J hJ r.val
  change (μ.real J)⁻¹ * (∫ x in J, S.universalRootDeficit r x ∂μ) =
    (1 - m) - S.headPairing r j
  rw [hint, hpairing]
  field_simp [ne_of_gt hJpos]
theorem IsSaturatedAtomPair.universal_atomic_deficit_tangent
    {S : SelectedHighLowStructure W m} {r p : S.I}
    (hpair : S.IsSaturatedAtomPair r p) (j : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hj : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) :
    0 < wholeRowDegree j.val - wholeRowDegree p.val ∧
      0 < 4 * d - wholeRowDegree r.val - wholeRowDegree p.val ∧
      (1 - m - 4 * (c - m * d)) *
          (wholeRowDegree j.val - wholeRowDegree p.val) /
          (4 * d - wholeRowDegree r.val - wholeRowDegree p.val) ≤
        (μ.real {x | S.ρ x = j.val})⁻¹ *
          ∫ x in {x | S.ρ x = j.val}, S.universalRootDeficit r x ∂μ := by
  let J : Set Ω := {x | S.ρ x = j.val}
  let H := S.universalPartnerHoleRegion r p
  have hJ : MeasurableSet J := (S.hfibers j.val j.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hJpos : 0 < μ J := (S.hfibers j.val j.property).2.1
  have hzeroH : ∀ᵐ x ∂μ, x ∈ H → p.val x = 0 :=
    (ae_restrict_iff' hH).mp (S.ae_partner_row_zero_on_universalHole r p hW)
  have hjglobal : ∀ᵐ x ∂μ, x ∈ J → x ∈ H := (ae_restrict_iff' hJ).mp hj
  have hJzero : ∀ᵐ x ∂μ.restrict J, p.val x = 0 :=
    (ae_restrict_iff' hJ).mpr
      ((hzeroH.and hjglobal).mono (fun x hx hxJ => hx.1 (hx.2 hxJ)))
  have hzero : S.headPairing p j = 0 := by
    change ⟪shiftedOperator W m (S.normalizedHead p), S.normalizedHead j⟫ = 0
    rw [S.operator_normalizedHead p, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant J hJ hJpos p.val 0 hJzero
  have ht := S.universalPartnerHole_atom_degree_gt r p j hpair hW hd hgap hell hj
  have hv0 := hpair.degree_sum_lt_four_density_of_multiplier_lt_one hW hd hgap hell
  have hschur := atomic_schur_tangent S r p j hW hd hgap hpair hzero ht hv0
  have hphysical := S.universal_root_deficit_average_eq_schur r p j hW hd hgap hN hj
  refine ⟨sub_pos.mpr ht, ?_, ?_⟩
  · linarith
  · exact hschur.trans_eq hphysical.symm
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- UniversalDeficitRefinedFloor
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.UniversalDeficit
theorem refined_complete_part_lower
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (D a : Ω → ℝ) (hD : Integrable D ν) {δ C t₀ : ℝ} (hδ : 0 < δ)
    (hrows : ∀ᵐ x ∂ν, 0 ≤ D x ∧ a x ≤ C ∧
      δ * (ν.real univ - a x) ≤
        (ν.real univ - 2 * a x) * D x + ∫ y, D y ∂ν)
    (htangent : ∀ᵐ x ∂ν, 0 < a x → δ * t₀ ≤ D x) :
    min (ν.real univ / 2)
      (ν.real univ - C + (2 * C - ν.real univ) * min (1 / 2) t₀) ≤
        (∫ y, D y ∂ν) / δ := by
  apply (le_div_iff₀ hδ).mpr
  by_cases hhalf : ∀ᵐ x ∂ν, δ / 2 ≤ D x
  · have hi := integral_mono_ae (integrable_const (δ / 2)) hD hhalf
    simp only [integral_const, smul_eq_mul] at hi
    have hm := mul_le_mul_of_nonneg_right
      (min_le_left (ν.real univ / 2)
        (ν.real univ - C + (2 * C - ν.real univ) * min (1 / 2) t₀)) hδ.le
    nlinarith only [hi, hm]
  · have hex : ∃ x, (0 ≤ D x ∧ a x ≤ C ∧
        δ * (ν.real univ - a x) ≤
          (ν.real univ - 2 * a x) * D x + ∫ y, D y ∂ν) ∧
        (0 < a x → δ * t₀ ≤ D x) ∧ ¬ δ / 2 ≤ D x := by
      by_contra hn
      push Not at hn
      exact hhalf ((hrows.and htangent).mono fun x hx => hn x hx.1 hx.2)
    obtain ⟨x, hx, ht, hl⟩ := hex
    have hlt : D x < δ / 2 := lt_of_not_ge hl
    by_cases ha : a x ≤ ν.real univ / 2
    · have hp := mul_le_mul_of_nonneg_left hlt.le
        (by linarith : 0 ≤ ν.real univ - 2 * a x)
      have hm := mul_le_mul_of_nonneg_right
        (min_le_left (ν.real univ / 2)
          (ν.real univ - C + (2 * C - ν.real univ) * min (1 / 2) t₀)) hδ.le
      nlinarith only [hx.2.2, hp, hm]
    · have hapos : 0 < a x := by
        have hη : 0 ≤ ν.real univ := measureReal_nonneg
        linarith
      have htlow : δ * min (1 / 2) t₀ ≤ D x :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ.le).trans (ht hapos)
      have hp := mul_le_mul_of_nonneg_left htlow
        (by linarith : 0 ≤ 2 * a x - ν.real univ)
      have hmove := mul_nonneg (sub_nonneg.mpr hx.2.1)
        (show 0 ≤ 1 - 2 * min (1 / 2 : ℝ) t₀ by linarith [min_le_left (1 / 2 : ℝ) t₀])
      have hmoveδ := mul_nonneg hδ.le hmove
      have hm := mul_le_mul_of_nonneg_right
        (min_le_right (ν.real univ / 2)
          (ν.real univ - C + (2 * C - ν.real univ) * min (1 / 2) t₀)) hδ.le
      nlinarith only [hx.2.2, hp, hmoveδ, hm]
theorem refined_weighted_atomic_floor
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (D a : Ω → ℝ) (hD : Integrable D ν) (ha : Integrable a ν)
    (haD : Integrable (fun x => a x * D x) ν)
    {δ C p t₀ : ℝ} (hδ : 0 < δ)
    (hrows : ∀ᵐ x ∂ν, 0 ≤ D x ∧ a x ≤ C ∧
      δ * (ν.real univ - a x) ≤
        (ν.real univ - 2 * a x) * D x + ∫ y, D y ∂ν)
    (hanonneg : ∀ᵐ x ∂ν, 0 ≤ a x)
    (htangent : ∀ᵐ x ∂ν, 0 < a x → δ * t₀ ≤ D x)
    (hcap : (∫ y, D y ∂ν) ≤ δ * p) :
    let tf := if 0 < ν.real univ - 2 * C then
      max t₀ (max 0 ((ν.real univ - C - p) / (ν.real univ - 2 * C))) else t₀
    δ * tf * (∫ x, a x ∂ν) ≤ ∫ x, a x * D x ∂ν := by
  dsimp only
  let tf := if 0 < ν.real univ - 2 * C then
    max t₀ (max 0 ((ν.real univ - C - p) / (ν.real univ - 2 * C))) else t₀
  have hpoint : ∀ᵐ x ∂ν, δ * tf * a x ≤ a x * D x := by
    filter_upwards [hrows, hanonneg, htangent] with x hx hax ht
    by_cases hpos : 0 < a x
    · have hfloor : δ * tf ≤ D x := by
        dsimp only [tf]
        split_ifs with hden
        · have hlower := complete_part_lower_of_integrated_rows D a hD hδ hrows
          have hC : C < ν.real univ / 2 := by linarith
          have hp : ν.real univ / 2 ≤ p := by
            rw [min_eq_left (by linarith)] at hlower
            exact (mul_le_mul_iff_right₀ hδ).mp (hlower.trans hcap)
          have hf := uniform_atomic_floor hδ hp hC hx.2.1 hx.2.2 hcap
          rw [mul_max_of_nonneg _ _ hδ.le, mul_max_of_nonneg _ _ hδ.le]
          apply max_le (ht hpos)
          apply max_le (by simpa using hx.1)
          simpa only [mul_div_assoc] using hf
        · exact ht hpos
      simpa only [mul_comm (a x)] using mul_le_mul_of_nonneg_right hfloor hax
    · have hz : a x = 0 := le_antisymm (le_of_not_gt hpos) hax
      simp [hz]
  have hi := integral_mono_ae (ha.const_mul (δ * tf)) haD hpoint
  rw [integral_const_mul] at hi
  exact hi
theorem refined_joint_necessary {η u A δ p DH Q T L Qcap tf : ℝ}
    (hδ : 0 < δ) (hcoef : 0 ≤ η + u - A) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hcap : DH ≤ δ * p) (hQcap : Q ≤ Qcap) (hfloor : δ * tf * Q ≤ T)
    (hjoint : δ * (η ^ 2 - Q + L) + 2 * T ≤ η * (δ * p) + (η + u - A) * DH) :
    η ^ 2 - max (1 - 2 * tf) 0 * Qcap ≤ (2 * η + u - A) * p := by
  have hc := mul_le_mul_of_nonneg_left hcap hcoef
  have hpaid : δ * (η ^ 2 - (1 - 2 * tf) * Q + L - (2 * η + u - A) * p) ≤ 0 := by
    nlinarith only [hjoint, hc, hfloor]
  have hbase := nonpos_of_mul_nonpos_right hpaid hδ
  have hscale := mul_le_mul_of_nonneg_left hQcap (le_max_right (1 - 2 * tf) 0)
  have hmax := mul_le_mul_of_nonneg_right (le_max_left (1 - 2 * tf) 0) hQ
  nlinarith only [hbase, hL, hscale, hmax]
end Erdos1017.UniversalDeficit
end
end
-- SharpSelectorLowerCountCell
section
noncomputable section
open Set
open scoped BigOperators
namespace Erdos1017.Selector.Sharp
variable {n : ℕ}
theorem pair_test (D : Dual n) (hD : DualFeasible D) (i j : Fin n) (hij : i ≠ j) :
    D.alpha i + D.alpha j + D.beta i j ≤ 1 := by
  let X : Selection n := fun l => decide (l = i ∨ l = j)
  have hb (l : Fin n) : bit (X l) = (if l = i then 1 else 0) + (if l = j then 1 else 0) := by
    by_cases hi : l = i
    · subst l
      simp [X, bit, hij]
    by_cases hj : l = j
    · subst l
      simp [X, bit, Ne.symm hij]
    simp [X, bit, hi, hj]
  have ht := hD X
  unfold quadratic objective at ht
  simp only [hb, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, D.beta_diag] at ht
  rw [D.beta_symm j i] at ht
  linarith
theorem pair_moment_le (D : Dual n) (hD : DualFeasible D)
    (hα : ∀ i, D.alpha i ≤ 1) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    2 * (∑ i, p i) * (∑ i, D.alpha i * p i) + (∑ i, ∑ j, D.beta i j * (p i * p j)) ≤
      (∑ i, p i) ^ 2 + ∑ i, (p i) ^ 2 := by
  have hrow (i : Fin n) : (∑ j, p i * p j * (D.alpha i + D.alpha j + D.beta i j - 1)) ≤
      (p i) ^ 2 * (2 * D.alpha i - 1) := by
    calc
      (∑ j, p i * p j * (D.alpha i + D.alpha j + D.beta i j - 1)) ≤
          ∑ j, (if j = i then (p i) ^ 2 * (2 * D.alpha i - 1) else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hji : j = i
        · subst j
          simp only [↓reduceIte, D.beta_diag]
          exact le_of_eq (by ring)
        · simp only [hji, ↓reduceIte]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp i) (hp j))
            (by linarith [pair_test D hD i j (Ne.symm hji)])
      _ = (p i) ^ 2 * (2 * D.alpha i - 1) := by simp
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
  have hexp : (∑ i, ∑ j, p i * p j * (D.alpha i + D.alpha j + D.beta i j - 1)) =
      (∑ i, ∑ j, D.alpha i * p i * p j) + (∑ i, ∑ j, p i * (D.alpha j * p j)) +
        (∑ i, ∑ j, D.beta i j * (p i * p j)) - ∑ i, ∑ j, p i * p j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h1 : (∑ i, ∑ j, D.alpha i * p i * p j) = (∑ i, D.alpha i * p i) * ∑ j, p j :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have h2 : (∑ i, ∑ j, p i * (D.alpha j * p j)) = (∑ i, p i) * ∑ j, D.alpha j * p j :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have h3 : (∑ i, ∑ j, p i * p j) = (∑ i, p i) * ∑ j, p j :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have hdiag : (∑ i, (p i) ^ 2 * (2 * D.alpha i - 1)) ≤ ∑ i, (p i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (p i), hα i]
  rw [hexp, h1, h2, h3] at hsum
  nlinarith
theorem objective_le_lower_countCell_balanced (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hS : (∑ i, p i) ∈ Icc (10 / 7 : ℝ) 2)
    (hhalf : ∀ i, p i ≤ (∑ i, p i) / 2)
    (D : Dual n) (hD : DualFeasible D) (hα : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1) :
    objective p D ≤ (4 * (∑ i, p i) - (∑ i, p i) ^ 2) / 6 + 2 / 5 * ∑ i, (p i) ^ 2 := by
  let S : ℝ := ∑ i, p i
  let Q : ℝ := ∑ i, (p i) ^ 2
  let L : ℝ := ∑ i, D.alpha i * p i
  let B : ℝ := (∑ i, ∑ j, D.beta i j * (p i * p j)) / 2
  let r : ℝ := 2 / S
  have hS0 : 0 < S := by dsimp [S]; linarith [hS.1]
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg (p i))
  have hp' (i : Fin n) : r * p i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (by positivity) (hp i).1, ?_⟩
    have h := hhalf i
    change p i ≤ S / 2 at h
    calc r * p i ≤ r * (S / 2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by dsimp [r]; field_simp
  have hsum : ∑ i, r * p i = 2 := by
    rw [← Finset.mul_sum]
    change (2 / S) * S = 2
    exact div_mul_cancel₀ 2 hS0.ne'
  have hsq : (∑ i, (r * p i) ^ 2) = r ^ 2 * Q := by
    simp only [mul_pow, ← Finset.mul_sum]
    rfl
  have htwo := objective_le_sumTwo (fun i => r * p i) hp' hsum D hD
  rw [objective_scale, hsq] at htwo
  change r * L + r ^ 2 * B ≤ (2 + r ^ 2 * Q) / 3 at htwo
  have htwo' : 2 * S * L + 4 * B ≤ (2 * S ^ 2 + 4 * Q) / 3 := by
    have hmul := mul_le_mul_of_nonneg_left htwo (sq_nonneg S)
    have hl : S ^ 2 * (r * L + r ^ 2 * B) = 2 * S * L + 4 * B := by
      dsimp [r]; field_simp; ring
    have hr : S ^ 2 * ((2 + r ^ 2 * Q) / 3) = (2 * S ^ 2 + 4 * Q) / 3 := by
      dsimp [r]; field_simp; ring
    rw [hl, hr] at hmul
    exact hmul
  have hpair : 2 * S * L + 2 * B ≤ S ^ 2 + Q := by
    have h := pair_moment_le D hD (fun i => (hα i).2) p (fun i => (hp i).1)
    dsimp only [S, L, B, Q]
    linarith
  have hw1 : 0 ≤ 2 - S := by dsimp [S]; linarith [hS.2]
  have hw2 : 0 ≤ S - 1 := by dsimp [S]; linarith [hS.1]
  have hw3 : 0 ≤ 7 * S - 10 := by dsimp [S]; linarith [hS.1]
  have hcomb : 2 * S * (L + B) ≤ 2 * S * ((4 * S - S ^ 2) / 6 + 2 / 5 * Q) := by
    nlinarith [mul_le_mul_of_nonneg_left hpair hw1, mul_le_mul_of_nonneg_left htwo' hw2,
      mul_nonneg hw3 hQ]
  have hfinal := le_of_mul_le_mul_left hcomb (by positivity)
  change L + B ≤ (4 * S - S ^ 2) / 6 + 2 / 5 * Q
  exact hfinal
theorem objective_le_lower_countCell_heavy (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hS : (∑ i, p i) ∈ Icc (10 / 7 : ℝ) 2)
    (k : Fin n) (hk : (∑ i, p i) / 2 < p k)
    (D : Dual n) (hD : DualFeasible D) (hα : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1)
    (hβ : ∀ i j, D.beta i j ≤ 0) :
    objective p D ≤ (4 * (∑ i, p i) - (∑ i, p i) ^ 2) / 6 + 2 / 5 * ∑ i, (p i) ^ 2 := by
  let x := p k
  let t := Function.update p k 0
  have ht (j : Fin n) : t j = if j = k then 0 else p j := by
    by_cases hj : j = k
    · subst j; simp [t]
    · simp [t, hj]
  have ht0 (j : Fin n) : 0 ≤ t j := by rw [ht]; split_ifs <;> simp [(hp j).1]
  have hpt : p = Function.update t k x := by
    simp only [t, x, Function.update_idem, Function.update_eq_self]
  have hsplit (f : ℝ → ℝ) (hf : f 0 = 0) : (∑ j, f (p j)) = f x + ∑ j, f (t j) := by
    have hpoint (j : Fin n) : f (p j) = f (t j) + if j = k then f x else 0 := by
      rw [ht]
      by_cases hj : j = k
      · subst j; simp [x, hf]
      · simp [hj]
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  let R := ∑ j, t j
  let Qt := ∑ j, (t j) ^ 2
  let Lt := ∑ j, D.alpha j * t j
  let Bt := (∑ i, ∑ j, D.beta i j * (t i * t j)) / 2
  have hSR : (∑ i, p i) = x + R := hsplit id rfl
  have hQ : (∑ i, (p i) ^ 2) = x ^ 2 + Qt := hsplit (fun a => a ^ 2) (by norm_num)
  have hx1 : x ≤ 1 := (hp k).2
  have hR1 : R ≤ 1 := by
    have h := hS.2
    rw [hSR] at h hk
    linarith
  have hQt : 0 ≤ Qt := Finset.sum_nonneg (fun j _ => sq_nonneg (t j))
  have hBt : Bt ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact Finset.sum_nonpos (fun i _ => Finset.sum_nonpos
      (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hβ i j) (mul_nonneg (ht0 i) (ht0 j))))
  have hupdate := objective_update t D k x
  rw [← hpt] at hupdate
  have htk : t k = 0 := by simp [t]
  rw [htk, sub_zero] at hupdate
  have hrow : (∑ j, D.beta k j * t j) ≤ ∑ j, t j * (1 - D.alpha k - D.alpha j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = k
    · subst j; rw [htk]; simp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [pair_test D hD k j (Ne.symm hj)]) (ht0 j)
  have hrow' : (∑ j, t j * (1 - D.alpha k - D.alpha j)) = R * (1 - D.alpha k) - Lt := by
    have e (j : Fin n) : t j * (1 - D.alpha k - D.alpha j) =
        t j * (1 - D.alpha k) - D.alpha j * t j := by ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hroot : D.alpha k + R * (1 - D.alpha k) ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hα k).2) (sub_nonneg.mpr hR1)]
  have hx0 : 0 ≤ x := (hp k).1
  have hobjt : objective t D = Lt + Bt := rfl
  have hq0 : 0 ≤ 1 - x := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = max (1 - x) (Real.sqrt Qt) := ⟨_, rfl⟩
  have hqv : 1 - x ≤ v := hv ▸ le_max_left _ _
  have htv (j : Fin n) : t j ≤ v := by
    have hj : (t j) ^ 2 ≤ Qt :=
      Finset.single_le_sum (fun i _ => sq_nonneg (t i)) (Finset.mem_univ j)
    exact (le_abs_self _).trans ((Real.abs_le_sqrt hj).trans (hv ▸ le_max_right _ _))
  have hv2 : v ^ 2 ≤ (1 - x) ^ 2 + Qt := by
    rcases max_choice (1 - x) (Real.sqrt Qt) with h | h
    · rw [hv, h]; linarith
    · rw [hv, h, Real.sq_sqrt hQt]; nlinarith [sq_nonneg (1 - x)]
  have htail : (1 - x) * Lt + Bt ≤ (1 - x) * v := by
    rcases (hq0.trans hqv).eq_or_lt with hv0 | hv0
    · have hq : 1 - x = 0 := le_antisymm (hqv.trans hv0.symm.le) hq0
      rw [hq]
      linarith
    · have hy (j : Fin n) : 0 ≤ (1 / v) * t j ∧ (1 / v) * t j ≤ 1 := by
        refine ⟨mul_nonneg (by positivity) (ht0 j), ?_⟩
        calc (1 / v) * t j ≤ (1 / v) * v := mul_le_mul_of_nonneg_left (htv j) (by positivity)
          _ = 1 := by field_simp
      have h1 := objective_le_one (fun j => (1 / v) * t j) D hy hD
      rw [objective_scale] at h1
      change (1 / v) * Lt + (1 / v) ^ 2 * Bt ≤ 1 at h1
      have hscaled := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq0 hv0.le)
      have he : (1 - x) * v * ((1 / v) * Lt + (1 / v) ^ 2 * Bt) =
          (1 - x) * Lt + (1 - x) / v * Bt := by
        field_simp
      rw [he, mul_one] at hscaled
      have hqv' : (1 - x) / v ≤ 1 := (div_le_one hv0).mpr hqv
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqv') hBt]
  have hmain : objective p D ≤ x + (1 - x) * v := by
    rw [hupdate, hobjt]
    have hxrow := mul_le_mul_of_nonneg_left (hrow.trans_eq hrow') hx0
    have hxroot := mul_le_mul_of_nonneg_left hroot hx0
    nlinarith
  have hamgm : (1 - x) * v ≤ 5 / 8 * (1 - x) ^ 2 + 2 / 5 * v ^ 2 := by
    nlinarith [sq_nonneg (v - 5 / 4 * (1 - x))]
  have hx57 : 5 / 7 ≤ x := by
    have h := hS.1
    linarith
  have hg2 : 30 / 49 ≤ (4 * (x + R) - (x + R) ^ 2) / 6 := by
    have h1 : 10 / 7 ≤ x + R := hSR ▸ hS.1
    have h2 : x + R ≤ 2 := hSR ▸ hS.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0 : ℝ) ≤ 18 / 7 - (x + R) by linarith)]
  have hH : x + 41 / 40 * (1 - x) ^ 2 ≤ 30 / 49 + 2 / 5 * x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx57) (sub_nonneg.mpr hx1)]
  rw [hSR, hQ]
  nlinarith
theorem objective_le_lower_countCell (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hS : (∑ i, p i) ∈ Icc (10 / 7 : ℝ) 2)
    (D : Dual n) (hD : DualFeasible D) (hα : ∀ i, 0 ≤ D.alpha i ∧ D.alpha i ≤ 1)
    (hβ : ∀ i j, D.beta i j ≤ 0) :
    objective p D ≤ (4 * (∑ i, p i) - (∑ i, p i) ^ 2) / 6 + 2 / 5 * ∑ i, (p i) ^ 2 := by
  by_cases hhalf : ∀ i, p i ≤ (∑ i, p i) / 2
  · exact objective_le_lower_countCell_balanced p hp hS hhalf D hD hα
  · push Not at hhalf
    obtain ⟨k, hk⟩ := hhalf
    exact objective_le_lower_countCell_heavy p hp hS k hk D hD hα hβ
theorem value_le_lower_countCell (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hS : (∑ i, p i) ∈ Icc (10 / 7 : ℝ) 2) :
    value p ≤ (4 * (∑ i, p i) - (∑ i, p i) ^ 2) / 6 + 2 / 5 * ∑ i, (p i) ^ 2 := by
  obtain ⟨_, _, _, D, hD, hvalue, hα, hβ⟩ := value_attained p hp
  rw [← hvalue]
  exact objective_le_lower_countCell p hp hS D hD.1 hα hβ
end Erdos1017.Selector.Sharp
end
end
-- SharpMultipartiteLowerCountCell
section
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1017.MultipartiteDust
private theorem lower_target_moments {m : ℕ} (p : Fin m → ℝ) (s : ℝ) (n : ℕ) (hn : 0 < n) :
    (∑ i, DustPaddedCells.target p s n i) = (∑ i, p i) + s ∧
      (∑ i, (DustPaddedCells.target p s n i) ^ 2) = (∑ i, (p i) ^ 2) + s ^ 2 / n := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  constructor <;> rw [Fin.sum_univ_add] <;>
    simp only [DustPaddedCells.target_head, DustPaddedCells.target_cell,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul] <;> field_simp
theorem value_le_lower_countCell {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : 0 ≤ s)
    (hT : ((∑ i, p i) + s) ∈ Icc (10 / 7 : ℝ) 2) :
    value p s ≤ (4 * ((∑ i, p i) + s) - ((∑ i, p i) + s) ^ 2) / 6 +
      2 / 5 * ∑ i, (p i) ^ 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (s ^ 2 / ε))
  have hnreal : (0 : ℝ) < n := hs.trans_lt ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < n := by exact_mod_cast hnreal
  have hsn : s ≤ n := (le_max_left _ _).trans hn.le
  have hsmall : s ^ 2 / (n : ℝ) < ε := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hn)
    exact (div_lt_iff₀ hnreal).mpr (by linarith)
  have herr : 0 ≤ s ^ 2 / (n : ℝ) := by positivity
  have hq := DustPaddedCells.target_cube p hp s hs n hn0 hsn
  have hm := lower_target_moments p s n hn0
  have hb := Selector.Sharp.value_le_lower_countCell (DustPaddedCells.target p s n) hq
    (by rw [hm.1]; exact hT)
  rw [hm.1, hm.2] at hb
  have hcell := (DustPaddedCells.finite_cell_value_error p hp s hs n hn0 hsn).1
  linarith
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteCountableDual
private theorem lower_prefix_facts (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hsum : Summable p) (s : ℝ) :
    Tendsto (fun n => (∑ i : Fin n, p i.val) + s) atTop (nhds ((∑' i, p i) + s)) ∧
      ∀ n, (∑ i : Fin n, p i.val) + s ≤ (∑' i, p i) + s ∧
        (∑ i : Fin n, (p i.val) ^ 2) ≤ ∑' i, (p i) ^ 2 := by
  have hsq : Summable (fun i => (p i) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hsum
    intro i
    nlinarith [(hp i).1, (hp i).2]
  constructor
  · have hpLimit : Tendsto (fun n => ∑ i : Fin n, p i.val) atTop (nhds (∑' i, p i)) := by
      simpa only [Fin.sum_univ_eq_sum_range] using hsum.hasSum.tendsto_sum_nat
    exact hpLimit.add_const s
  · intro n
    constructor
    · have h := hsum.sum_le_tsum (Finset.range n) (fun i _ => (hp i).1)
      rw [Fin.sum_univ_eq_sum_range]
      linarith
    · rw [Fin.sum_univ_eq_sum_range (fun i => (p i) ^ 2) n]
      exact hsq.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg (p i))
theorem value_le_lower_countCell (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) (hT : ((∑' i, p i) + s) ∈ Icc (3 / 2 : ℝ) 2) :
    value p s ≤ (4 * ((∑' i, p i) + s) - ((∑' i, p i) + s) ^ 2) / 6 +
      2 / 5 * ∑' i, (p i) ^ 2 := by
  have hstrict : 10 / 7 < (∑' i, p i) + s := by linarith [hT.1]
  obtain ⟨D, hD, hvalue⟩ := exists_value_eq p (fun i => (hp i).1) hsum s
  rw [hvalue]
  have hf := lower_prefix_facts p hp hsum s
  have hlimit := (((hf.1.const_mul 4).sub (hf.1.pow 2)).div_const 6).add_const
    (2 / 5 * ∑' i, (p i) ^ 2)
  apply le_of_tendsto_of_tendsto
    (objective_restrict_tendsto p (fun i => (hp i).1) hsum s hD.1) hlimit
  filter_upwards [hf.1.eventually (lt_mem_nhds hstrict)] with n hn
  have hb := MultipartiteDust.value_le_lower_countCell (fun i : Fin n => p i.val)
    (fun i => hp i.val) s hs ⟨hn.le, (hf.2 n).1.trans hT.2⟩
  have ho := MultipartiteDust.objective_le_value (fun i : Fin n => p i.val) s (restrict n D)
    (restrict_mem_feasible hD n)
  linarith [(hf.2 n).2]
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteSharpLowerCountCell
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1017.MultipartiteModelValue
open MultipartiteComponentRealization CappedModel
local instance lowerCellLabelMeasurable : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem objective_le_lower_countCell (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Label) (hq : Measurable q) (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then 1 else 0)
    (hlo : 1 / 3 ≤ anchor (μ := μ) q) (hhi : anchor (μ := μ) q ≤ 2 / 5) :
    objective W ≤ (anchor (μ := μ) q) ^ 2 *
        ((4 * ((1 - anchor (μ := μ) q) / anchor (μ := μ) q) -
          ((1 - anchor (μ := μ) q) / anchor (μ := μ) q) ^ 2) / 6) +
      2 / 5 * (1 - 2 * density W - (anchor (μ := μ) q) ^ 2) := by
  let a := anchor (μ := μ) q
  let T := dust (μ := μ) q + ∑' i, heads (μ := μ) q i
  let Q := ∑' i, (heads (μ := μ) q i) ^ 2
  have hnorm : 1 + T = 1 / a := by
    simpa only [T, add_assoc] using normalized_mass q hq ha
  have hmult : a * (1 + T) = 1 := by rw [hnorm, mul_one_div, div_self ha.ne']
  have hdensity : density W = a ^ 2 * (T + (T ^ 2 - Q) / 2) :=
    density_eq_own_profile W q hq ha hmax hsupport
  have htail : a ^ 2 * Q = 1 - 2 * density W - a ^ 2 := by nlinarith
  have hT : T = (1 - a) / a := (eq_div_iff ha.ne').mpr (by nlinarith [hmult])
  change objective W ≤ a ^ 2 * ((4 * ((1 - a) / a) - ((1 - a) / a) ^ 2) / 6) +
    2 / 5 * (1 - 2 * density W - a ^ 2)
  rw [← hT, ← htail]
  have hTcell : T ∈ Icc (3 / 2 : ℝ) 2 := by
    rw [hT]
    constructor
    · exact (le_div_iff₀ ha).mpr (by dsimp [a]; linarith)
    · exact (div_le_iff₀ ha).mpr (by dsimp [a]; linarith)
  have hvalue := objective_le_own_value W hW q hq ha hmax hsupport
  have hb := MultipartiteCountableDual.value_le_lower_countCell (heads (μ := μ) q)
    (heads_cube q ha hmax) (heads_summable q hq) (dust (μ := μ) q) (dust_nonneg q ha.le)
    (by simpa only [T, add_comm] using hTcell)
  have he : (∑' i, heads (μ := μ) q i) + dust (μ := μ) q = T := by dsimp [T]; ring
  rw [he] at hb
  have hscaled := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  calc
    objective W ≤ a ^ 2 * MultipartiteCountableDual.value (heads (μ := μ) q)
        (dust (μ := μ) q) := hvalue
    _ ≤ a ^ 2 * ((4 * T - T ^ 2) / 6 + 2 / 5 * Q) := hscaled
    _ = _ := by ring
end Erdos1017.MultipartiteModelValue
namespace Erdos1017.MultipartiteClassMasses
open CappedModel MultipartiteComponentRealization
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
local instance lowerCellOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance lowerCellLabelMeasurable : MeasurableSpace Label := ⊤
local instance lowerCellDecidableEq : DecidableEq ι := Classical.decEq ι
theorem objective_le_lower_countCell (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (i : ι) (hmax : ∀ j, classMass μ q j ≤ classMass μ q i)
    (hlo : 1 / 3 ≤ classMass μ q i) (hhi : classMass μ q i ≤ 2 / 5) :
    objective W ≤ (classMass μ q i) ^ 2 *
        ((4 * ((1 - classMass μ q i) / classMass μ q i) -
          ((1 - classMass μ q i) / classMass μ q i) ^ 2) / 6) +
      2 / 5 * (1 - 2 * density W - (classMass μ q i) ^ 2) := by
  have hpos : 0 < classMass μ q i := by linarith
  obtain ⟨q', hq', hanchor, _, ha, hmax', hrel, _⟩ :=
    MultipartiteClassCoding.exists_anchored_coding q hq i hpos hmax
  have hs : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr () then 1 else 0 := by
    filter_upwards [hsupport] with p hp
    by_cases he : q p.1 ≠ q p.2 ∨ q p.1 = none
    · have he' := (hrel p.1 p.2).mpr he
      simpa only [he, he', ite_true] using hp
    · have he' : ¬(q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr ()) :=
        fun h => he ((hrel p.1 p.2).mp h)
      simpa only [he, he', ite_false] using hp
  have hA : anchor (μ := μ) q' = classMass μ q i := by
    simp only [anchor, mass, classMass]
    rw [hanchor]
  have hb := MultipartiteModelValue.objective_le_lower_countCell W hW q' hq' ha hmax' hs
    (hA ▸ hlo) (hA ▸ hhi)
  rwa [hA] at hb
end Erdos1017.MultipartiteClassMasses
end
end
-- SelectedMiddleLargeSharpMissingCap
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
private theorem large_middle_peak_sharp_tail_budget (S : SelectedHighLowStructure W m)
    {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hret : S.forwardClassMass q i = S.originalAtomMass i)
    (hA : S.originalAtomMass i ∈ Icc (1 / 3 : ℝ) (2 / 5)) :
    0 ≤ 1 - 2 * density hq.endpoint - (S.originalAtomMass i) ^ 2 ∧
      2 * (c - m * d) + m + (-m - 4 / 5) *
        (1 - 2 * density hq.endpoint - (S.originalAtomMass i) ^ 2) ≤
        (-1 + 6 * S.originalAtomMass i - (5 + 3 * (-m)) * (S.originalAtomMass i) ^ 2) / 3 := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  let A := S.originalAtomMass i
  have hApos : 0 < A := by dsimp only [A]; linarith only [hA.1]
  have hp := hq.classMass_properties
  have hbdd : BddAbove (insert (0 : ℝ) (range (S.forwardClassMass q))) := by
    refine ⟨1, ?_⟩
    rintro y (rfl | ⟨j, rfl⟩)
    · norm_num
    · exact (hp.1 j).2
  have hmax (j : S.I) : S.forwardClassMass q j ≤ S.forwardClassMass q i := by
    rw [← (hpeak q hq).2.1]
    exact le_csSup hbdd (Or.inr (mem_range_self j))
  obtain ⟨_, hσ, _, _, _, _⟩ :=
    hq.endpoint_sharp_selector_bounds hW hd hgap i (hpeak q hq).1 hmax
  rw [hret] at hσ
  have hcost := MultipartiteClassMasses.objective_le_lower_countCell
    hq.endpoint (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel
    S.measurable_collapsedPartLabel (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp) i hmax
    (by change 1 / 3 ≤ S.forwardClassMass q i; rw [hret]; exact hA.1)
    (by change S.forwardClassMass q i ≤ 2 / 5; rw [hret]; exact hA.2)
  change objective hq.endpoint ≤ (S.forwardClassMass q i) ^ 2 *
    ((4 * ((1 - S.forwardClassMass q i) / S.forwardClassMass q i) -
      ((1 - S.forwardClassMass q i) / S.forwardClassMass q i) ^ 2) / 6) +
      2 / 5 * (1 - 2 * density hq.endpoint - (S.forwardClassMass q i) ^ 2) at hcost
  rw [hret] at hcost
  have hid : 2 * (A ^ 2 * (4 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 6) -
      (-m) * A ^ 2 = (-1 + 6 * A - (5 + 3 * (-m)) * A ^ 2) / 3 := by
    field_simp
    ring
  have henergy := hq.energy_nonnegative hW hd hgap
  have hbudget := hq.endpoint_budget hW
  refine ⟨hσ, ?_⟩
  change 2 * (c - m * d) + m + (-m - 4 / 5) *
    (1 - 2 * density hq.endpoint - A ^ 2) ≤ _
  nlinarith only [hcost, hid, henergy, hbudget]
theorem large_middle_common_peak_sharp_gap_bound (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 3 : ℝ) (2 / 5)) (hell : 4 / 5 ≤ -m) :
    2 * (c - m * d) + m ≤
      (-1 + 6 * S.originalAtomMass i - (5 + 3 * (-m)) * (S.originalAtomMass i) ^ 2) / 3 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  obtain ⟨hσ, hbudget⟩ := S.large_middle_peak_sharp_tail_budget hq i hW hd hgap hpeak hret hA
  have htail := mul_nonneg (sub_nonneg.mpr hell) hσ
  linarith only [hbudget, htail]
theorem large_middle_high_atom_closed_missing_sq_bound (S : SelectedHighLowStructure W m)
    (i j : S.I) (hji : j ≠ i)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H)
    (hA : S.originalAtomMass i ∈ Icc (1 / 3 : ℝ) (2 / 5)) (hell : 4 / 5 ≤ -m) :
    2 * (c - m * d) + m + (-m - 4 / 5) *
      (S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) ^ 2 ≤
      (-1 + 6 * S.originalAtomMass i - (5 + 3 * (-m)) * (S.originalAtomMass i) ^ 2) / 3 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hredirect := hq.atomRedirect_of_stationary hW j j.property hhigh
  have hne : (j : Lp ℝ 2 μ) ≠ i := fun he => hji (Subtype.ext he)
  have hstill := S.atomRedirect_avoids j i hne q havoid
  have hret := hredirect.classMass_eq_original_of_avoids_nonlow i hnonlow hstill
  have hmassJ : S.forwardClassMass (S.atomRedirect j q) j =
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
    rw [S.forwardClassMass_eq_fiber]
    exact hq.atomRedirect_endpoint_mass hW j j.property hhigh
  have hp := hredirect.classMass_properties
  have hsq : Summable (fun k => (S.forwardClassMass (S.atomRedirect j q) k) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      nlinarith only [(hp.1 k).1, (hp.1 k).2])
  have htwo := (hsq.sum_le_tsum {i, j} (fun _ _ => sq_nonneg _)).trans_eq
    (hredirect.missing_density_eq_classMass_sq hW hd hgap).symm
  rw [Finset.sum_pair hji.symm, hret, hmassJ] at htwo
  change (S.originalAtomMass i) ^ 2 +
    (S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) ^ 2 ≤
      1 - 2 * density hredirect.endpoint at htwo
  obtain ⟨_, hbudget⟩ := S.large_middle_peak_sharp_tail_budget
    hredirect i hW hd hgap hpeak hret hA
  have htail := mul_le_mul_of_nonneg_left htwo (sub_nonneg.mpr hell)
  nlinarith only [hbudget, htail]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleLargeSharpDiffuseCap
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
private theorem diffuse_large_middle_sharp_budget (S : SelectedHighLowStructure W m)
    {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hret : S.forwardClassMass q i = S.originalAtomMass i)
    (hA : S.originalAtomMass i ∈ Icc (1 / 3 : ℝ) (2 / 5))
    (C : Set Ω) (hC : MeasurableSet C) (hCD : C ⊆ S.D)
    (b : ℝ) (hb : 0 < b) (hmass : (missingFlowEndpointLaw μ q).real C = b)
    (hbA : b ≤ S.originalAtomMass i) :
    2 * (c - m * d) + m +
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) +
      (-m - 4 / 5) * (1 - 2 * density hq.endpoint - (S.originalAtomMass i) ^ 2 + b ^ 2) ≤
      (-1 + 6 * S.originalAtomMass i - (5 + 3 * (-m)) * (S.originalAtomMass i) ^ 2) / 3 +
        ∫ p : Ω × Ω in C ×ˢ C, shiftedKernel W m p.1 p.2
          ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q) := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  let A := S.originalAtomMass i
  have hApos : 0 < A := by dsimp only [A]; linarith only [hA.1]
  have hCdust := hCD.trans S.diffuse_subset_collapsed_dust
  have hCpos : 0 < (missingFlowEndpointLaw μ q) C := by
    have hp : 0 < (missingFlowEndpointLaw μ q).real C := by rw [hmass]; exact hb
    exact ENNReal.toReal_pos_iff.mp hp |>.1
  obtain ⟨V, hV, hAdj, _, hDen, hObj⟩ := DustAtomization.exists_model
    hq.endpoint (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel
    S.measurable_collapsedPartLabel (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    C hC hCpos hCdust
  let labels := MultipartiteDustAtomization.atomizedLabels S.collapsedPartLabel C
  have hlabels := MultipartiteDustAtomization.measurable_atomizedLabels
    S.collapsedPartLabel S.measurable_collapsedPartLabel C hC
  have hmassOld (j : S.I) :
      MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels (.inl j) =
        S.forwardClassMass q j := by
    simp only [MultipartiteClassMasses.classMass, labels,
      MultipartiteDustAtomization.atomized_old_fiber S.collapsedPartLabel C hCdust,
      forwardClassMass]
  have hmassNew (u : Unit) :
      MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels (.inr u) = b := by
    cases u
    simpa only [MultipartiteClassMasses.classMass, labels,
      MultipartiteDustAtomization.atomized_new_fiber] using hmass
  have hp := hq.classMass_properties
  have hbdd : BddAbove (insert (0 : ℝ) (range (S.forwardClassMass q))) := by
    refine ⟨1, ?_⟩
    rintro y (rfl | ⟨j, rfl⟩)
    · norm_num
    · exact (hp.1 j).2
  have hmax (j : S.I) : S.forwardClassMass q j ≤ S.forwardClassMass q i := by
    rw [← (hpeak q hq).2.1]
    exact le_csSup hbdd (Or.inr (mem_range_self j))
  have hnewMax (j : S.I ⊕ Unit) :
      MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels j ≤
        MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels (.inl i) := by
    cases j with
    | inl j => simpa only [hmassOld] using hmax j
    | inr u => simpa only [hmassNew, hmassOld, hret] using hbA
  have hcost := MultipartiteClassMasses.objective_le_lower_countCell
    V hV labels hlabels (by
      filter_upwards [] with p
      have hp := hAdj p
      split_ifs at hp ⊢ <;> exact hp) (.inl i) hnewMax
    (by simpa only [hmassOld, hret] using hA.1)
    (by simpa only [hmassOld, hret] using hA.2)
  rw [hmassOld, hret] at hcost
  have hid : 2 * (A ^ 2 * (4 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 6) -
      (-m) * A ^ 2 = (-1 + 6 * A - (5 + 3 * (-m)) * A ^ 2) / 3 := by
    field_simp
    ring
  have hcharge := hq.endpoint_diffuse_internal_charge hW hd hgap C hC hCD
  rw [hmass] at hDen hcharge
  have hbudget := hq.endpoint_budget hW
  change 2 * (c - m * d) + m + _ +
    (-m - 4 / 5) * (1 - 2 * density hq.endpoint - A ^ 2 + b ^ 2) ≤ _
  nlinarith only [hcost, hid, hObj, hDen, hcharge, hbudget]
theorem large_middle_diffuse_high_excess_sharp_sq_bound (S : SelectedHighLowStructure W m)
    (i : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 3 : ℝ) (2 / 5)) (hell : 4 / 5 ≤ -m)
    (b : ℝ) (hb : 0 < b) (hbA : b ≤ S.originalAtomMass i)
    (hpositive : 0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x})) :
    2 * (c - m * d) + m + (-m - 4 / 5) * b ^ 2 ≤
      (-1 + 6 * S.originalAtomMass i - (5 + 3 * (-m)) * (S.originalAtomMass i) ^ 2) / 3 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  apply le_of_forall_pos_le_add
  intro ε hε
  have hscale : 0 < 8 * b := mul_pos (by norm_num) hb
  obtain ⟨C, J, θ, hC, hJ, hCp, hCD, hCH, hJL, hJI, hzero, hsmall, hθ, hu, hCb, hkeep⟩ :=
    hq.exists_selected_small_diffuse_rerouting hW hd hgap b (ε / (8 * b)) hb
      (div_pos hε hscale) hpositive
  let u := fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p
  have hstill : ∀ᵐ p ∂μ.prod μ, u p ≠ 0 → S.ρ p.1 ≠ i := hkeep i havoid
  have hret := hu.classMass_eq_original_of_avoids_nonlow i hnonlow hstill
  have hbudget := S.diffuse_large_middle_sharp_budget hu i hW hd hgap hpeak hret hA
    C hC hCD b hb hCb hbA
  have hp := hu.classMass_properties
  have hsq : Summable (fun j => (S.forwardClassMass u j) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith only [(hp.1 j).1, (hp.1 j).2])
  have hsingle := (hsq.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq
    (hu.missing_density_eq_classMass_sq hW hd hgap).symm
  rw [hret] at hsingle
  change (S.originalAtomMass i) ^ 2 ≤ 1 - 2 * density hu.endpoint at hsingle
  have htail := mul_nonneg (sub_nonneg.mpr hell) (sub_nonneg.mpr hsingle)
  have herror := hq.diffuse_endpoint_energy_le_flow_energy_add_error hW hd hgap
    C J hC hJ hCp hCD hCH hJL hJI hzero θ ⟨hθ.1.le, hθ.2.le⟩ b hCb
  rw [hu.endpoint_internal_kernel_integral (shiftedKernel W m) C hC] at hbudget
  have hsmall' : 8 * b * (μ.real C + ∫ x in C, MissingFlow.receipt μ q x ∂μ) < ε := by
    have h := mul_lt_mul_of_pos_left hsmall hscale
    exact h.trans_eq (mul_div_cancel₀ ε hscale.ne')
  nlinarith only [hbudget, htail, herror, hsmall']
theorem ae_large_middle_diffuse_high_outside_le (S : SelectedHighLowStructure W m)
    (i : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 3 : ℝ) (2 / 5)) (hell : 4 / 5 ≤ -m)
    {R : ℝ} (hR : 0 < R) (hRA : R ≤ S.originalAtomMass i)
    (hmargin : (-1 + 6 * S.originalAtomMass i -
        (5 + 3 * (-m)) * (S.originalAtomMass i) ^ 2) / 3 <
      2 * (c - m * d) + m + (-m - 4 / 5) * R ^ 2) :
    ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → S.outsideSectionMass x ≤ R := by
  have hnull : μ (S.D ∩ S.H ∩ {x | R < S.outsideSectionMass x}) = 0 := by
    by_contra hn
    have hbudget := S.large_middle_diffuse_high_excess_sharp_sq_bound i hW hd hgap hpeak
      hnonlow hA hell R hR hRA (pos_iff_ne_zero.mpr hn)
    exact (not_lt_of_ge hbudget) hmargin
  have hnot : ∀ᵐ x ∂μ, x ∉ S.D ∩ S.H ∩ {x | R < S.outsideSectionMass x} :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hnot] with x hx hxD hxH
  exact le_of_not_gt (fun h => hx ⟨⟨hxD, hxH⟩, h⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MiddleE2LargeUniversalParams
section
noncomputable section
namespace Erdos1017.MiddleE2LargeUniversal
def rq (q : ℝ) : ℝ := 1 + 7 * q + q * q
def ellq (q : ℝ) : ℝ := (2 - q) / (2 + q)
def deq (q : ℝ) : ℝ := 1 - ellq q
def gq (q : ℝ) : ℝ := q * (1 + 2 * q) / (2 * rq q)
def hq (q : ℝ) : ℝ := (q + 2) * (q + 2) * (1 + 4 * q + 13 * q * q) / (8 * rq q * rq q)
def yq (q : ℝ) : ℝ := 9 * q / (2 * rq q)
def kq (q : ℝ) : ℝ := 9 * q * q * (1 - q * q) / (4 * rq q * rq q)
def QWindow (q : ℝ) : Prop := 157 / 1000 ≤ q ∧ q ≤ 1 / 5
theorem rq_pos {q : ℝ} (hq : 0 ≤ q) : 0 < rq q := by
  unfold rq
  positivity
theorem ellq_anti {q₀ q : ℝ} (h₀ : 0 ≤ q₀) (hq : q₀ ≤ q) : ellq q ≤ ellq q₀ := by
  unfold ellq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem deq_mono {q₀ q : ℝ} (h₀ : 0 ≤ q₀) (hq : q₀ ≤ q) : deq q₀ ≤ deq q := by
  unfold deq
  linarith [ellq_anti h₀ hq]
theorem gq_mono {q₀ q : ℝ} (h₀ : 0 ≤ q₀) (hq : q₀ ≤ q) : gq q₀ ≤ gq q := by
  have hR₀ := rq_pos h₀
  have hR := rq_pos (h₀.trans hq)
  unfold gq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold rq at *
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hq), mul_nonneg (mul_nonneg h₀ h₀) (sub_nonneg.mpr hq),
    mul_nonneg (mul_nonneg h₀ (h₀.trans hq)) (sub_nonneg.mpr hq),
    mul_nonneg (h₀.trans hq) (sub_nonneg.mpr hq), sub_nonneg.mpr hq]
theorem yq_mono {q₀ q : ℝ} (h₀ : 0 ≤ q₀) (hq : q₀ ≤ q) (h1 : q ≤ 1) : yq q₀ ≤ yq q := by
  have hR₀ := rq_pos h₀
  have hR := rq_pos (h₀.trans hq)
  unfold yq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold rq at *
  have hqq : q₀ * q ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hqq)]
def f1q (q : ℝ) : ℝ := (q + 2) / rq q
def f2q (q : ℝ) : ℝ := q / rq q
def pq (q : ℝ) : ℝ := 1 + 4 * q + 13 * q * q
theorem hq_eq {q : ℝ} (h0 : 0 ≤ q) : hq q = f1q q * f1q q * pq q / 8 := by
  have hR := rq_pos h0
  unfold hq f1q pq
  field_simp
theorem kq_eq {q : ℝ} (h0 : 0 ≤ q) : kq q = 9 / 4 * f2q q * f2q q * (1 - q * q) := by
  have hR := rq_pos h0
  unfold kq f2q
  field_simp
theorem f1q_anti {q₀ q : ℝ} (h₀ : 0 ≤ q₀) (hq : q₀ ≤ q) : f1q q ≤ f1q q₀ := by
  have hR₀ := rq_pos h₀
  have hR := rq_pos (h₀.trans hq)
  unfold f1q
  rw [div_le_div_iff₀ hR hR₀]
  unfold rq
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg h₀ (h₀.trans hq)),
    mul_nonneg (sub_nonneg.mpr hq) h₀, mul_nonneg (sub_nonneg.mpr hq) (h₀.trans hq)]
theorem f2q_mono {q₀ q : ℝ} (h₀ : 0 ≤ q₀) (hq : q₀ ≤ q) (h1 : q ≤ 1) : f2q q₀ ≤ f2q q := by
  have h := yq_mono h₀ hq h1
  have hR₀ := rq_pos h₀
  have hR := rq_pos (h₀.trans hq)
  unfold yq at h
  unfold f2q
  have e₀ : 9 * q₀ / (2 * rq q₀) = 9 / 2 * (q₀ / rq q₀) := by field_simp
  have e : 9 * q / (2 * rq q) = 9 / 2 * (q / rq q) := by field_simp
  rw [e₀, e] at h
  linarith
theorem pq_mono {q₀ q : ℝ} (h₀ : 0 ≤ q₀) (hq : q₀ ≤ q) : pq q₀ ≤ pq q := by
  unfold pq
  nlinarith
theorem ellq_sub {q q₁ : ℝ} (h : 0 ≤ q) (h₁ : 0 ≤ q₁) :
    ellq q - ellq q₁ = 4 * (q₁ - q) / ((2 + q) * (2 + q₁)) := by
  unfold ellq
  field_simp
  ring
theorem gq_sub {q q₁ : ℝ} (h : 0 ≤ q) (h₁ : 0 ≤ q₁) :
    gq q₁ - gq q = (q₁ - q) * (1 + 2 * (q + q₁) + 13 * q * q₁) / (2 * rq q * rq q₁) := by
  have hR := rq_pos h
  have hR₁ := rq_pos h₁
  unfold gq
  field_simp
  unfold rq
  ring
def rpq (q A : ℝ) : ℝ := ellq q * (1 - A) - A + gq q
theorem rpq_anti_q {q q₁ A : ℝ} (hq : QWindow q) (hq₁ : QWindow q₁) (hle : q ≤ q₁)
    (hA : A ≤ 369 / 1000) : rpq q₁ A ≤ rpq q A := by
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨hr0, hr1⟩ := hq₁
  have hl := ellq_sub (q := q) (q₁ := q₁) (by linarith) (by linarith)
  have hg := gq_sub (q := q) (q₁ := q₁) (by linarith) (by linarith)
  have hR := rq_pos (q := q) (by linarith)
  have hR₁ := rq_pos (q := q₁) (by linarith)
  have hX : 1 / 2 ≤ 4 * (1 - A) / ((2 + q) * (2 + q₁)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hY : (1 + 2 * (q + q₁) + 13 * q * q₁) / (2 * rq q * rq q₁) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    unfold rq
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ q₁)]
  have hd : 0 ≤ q₁ - q := by linarith
  have e : rpq q A - rpq q₁ A =
      (q₁ - q) * (4 * (1 - A) / ((2 + q) * (2 + q₁))) -
        (q₁ - q) * ((1 + 2 * (q + q₁) + 13 * q * q₁) / (2 * rq q * rq q₁)) := by
    have e₁ : rpq q A - rpq q₁ A = (1 - A) * (ellq q - ellq q₁) - (gq q₁ - gq q) := by
      unfold rpq
      ring
    rw [e₁, hl, hg]
    ring
  nlinarith [mul_le_mul_of_nonneg_left hX hd, mul_le_mul_of_nonneg_left hY hd]
theorem rpq_anti_A {q A A₂ : ℝ} (hq : QWindow q) (hle : A ≤ A₂) : rpq q A₂ ≤ rpq q A := by
  have hl : 0 ≤ ellq q := by
    unfold ellq
    exact div_nonneg (by linarith [hq.2]) (by linarith [hq.1])
  unfold rpq
  nlinarith
def surq (A q : ℝ) : ℝ := (-1 + 6 * A - (8 - 3 * deq q) * A ^ 2) / 3 - gq q
theorem surq_mono_A {q A A₂ : ℝ} (hq : QWindow q) (h0 : 0 ≤ A) (hle : A ≤ A₂)
    (h2 : A₂ ≤ 369 / 1000) : surq A q ≤ surq A₂ q := by
  have hd : 0 ≤ deq q := by
    have := ellq_anti (q₀ := 0) (q := q) le_rfl (by linarith [hq.1])
    unfold deq
    unfold ellq at this ⊢
    norm_num at this
    linarith
  have hd1 : deq q ≤ 1 := by
    unfold deq ellq
    have : 0 ≤ (2 - q) / (2 + q) := div_nonneg (by linarith [hq.2]) (by linarith [hq.1])
    linarith
  unfold surq
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) hd, mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hd)
    (by linarith : (0 : ℝ) ≤ A + A₂)]
theorem surq_anti_q {q q₁ A : ℝ} (hq : QWindow q) (hq₁ : QWindow q₁) (hle : q ≤ q₁)
    (hA0 : 0 ≤ A) (hA : A ≤ 369 / 1000) : surq A q₁ ≤ surq A q := by
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨hr0, hr1⟩ := hq₁
  have hl := ellq_sub (q := q) (q₁ := q₁) (by linarith) (by linarith)
  have hg := gq_sub (q := q) (q₁ := q₁) (by linarith) (by linarith)
  have hR := rq_pos (q := q) (by linarith)
  have hR₁ := rq_pos (q := q₁) (by linarith)
  have hX : 4 * A ^ 2 / ((2 + q) * (2 + q₁)) ≤ 7 / 50 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hY : 7 / 50 ≤ (1 + 2 * (q + q₁) + 13 * q * q₁) / (2 * rq q * rq q₁) := by
    rw [le_div_iff₀ (by positivity)]
    unfold rq
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ q₁),
      mul_le_mul hq1 hr1 (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  have hd : 0 ≤ q₁ - q := by linarith
  have e : surq A q - surq A q₁ =
      (q₁ - q) * ((1 + 2 * (q + q₁) + 13 * q * q₁) / (2 * rq q * rq q₁)) -
        (q₁ - q) * (4 * A ^ 2 / ((2 + q) * (2 + q₁))) := by
    have e₁ : surq A q - surq A q₁ = (gq q₁ - gq q) - A ^ 2 * (ellq q - ellq q₁) := by
      unfold surq deq
      ring
    rw [e₁, hl, hg]
    ring
  nlinarith [mul_le_mul_of_nonneg_left hX hd, mul_le_mul_of_nonneg_left hY hd]
end Erdos1017.MiddleE2LargeUniversal
end
end
-- MiddleE2LargeUniversalContract
section
noncomputable section
namespace Erdos1017.MiddleE2LargeUniversal
structure Point where
  q : ℝ
  A : ℝ
  b : ℝ
  u : ℝ
namespace Point
variable (P : Point)
def ell : ℝ := ellq P.q
def de : ℝ := deq P.q
def g : ℝ := gq P.q
def h : ℝ := hq P.q
def y : ℝ := yq P.q
def K : ℝ := kq P.q
def eta : ℝ := 1 - P.A - P.b - P.u
def r0 : ℝ := 1 - 2 * P.A
def RP : ℝ := P.ell * (1 - P.A) - P.A + P.g
def RC : ℝ := min (1 - 3 * P.A + P.b) ((1 - P.u - 2 * P.ell * P.A - 3 * P.g) / P.ell)
def sc : ℝ := ((-1 + 6 * P.A - (8 - 3 * P.de) * P.A ^ 2) / 3 - P.g) / (1 / 5 - P.de)
def T : ℝ := Real.sqrt P.sc
def C : ℝ := min (min (P.r0 - P.b) (P.A - P.b - P.K)) (P.T - P.b)
def Q : ℝ := min (min (P.C * P.eta) (P.eta ^ 2)) (P.h - P.A ^ 2 - P.b ^ 2 - 2 * P.b * P.eta)
def p : ℝ := P.y - P.u
def v : ℝ := 1 - 2 * P.h - P.u
def gap : ℝ := max (max (P.A - P.u) (1 - 2 * P.A - P.u + P.K)) (1 - P.A - P.u - P.T)
def t0 : ℝ := max 0 P.gap / (3 * P.v)
def lpf : ℝ := min (P.eta / 2) (P.gap + (P.eta - 2 * P.gap) * min (1 / 2) P.t0)
def den : ℝ := 2 * P.gap - P.eta
def dgap : ℝ := max (max (P.A - P.y) (1 - 2 * P.A - P.y + P.K)) (1 - P.A - P.T - P.y)
def tf : ℝ := if 0 < P.den then max P.t0 (max 0 (P.dgap / P.den)) else P.t0
def joint : ℝ :=
  (1 - P.A - P.b - P.y) ^ 2 - (P.y - P.A) * P.p - max 0 (1 - 2 * P.tf) * P.Q
def pole : ℝ :=
  max (max (3 * P.A + P.b - 1 - P.RC) (P.b + P.K - P.RC))
    (max (P.A + P.b - P.T - P.RC) (6 * P.A - 2))
def theta : ℝ := 3 * P.g / P.A - P.de
def moment : ℝ := P.theta * (P.A - P.RC) - P.de * P.p
def zeroprice : ℝ := P.g - max 0 (1 - 2 * P.theta) * P.RC
def E : ℝ :=
  max 0 (P.A - 3 * P.g) / ((2 * P.ell - 1) * P.A + 3 * P.g) * (P.r0 - P.u) *
    max 0 (2 * P.ell - P.RP / P.u)
def G : ℝ :=
  max 0 (P.b * P.ell - P.g) * P.eta / P.pole + P.ell * (P.RC - P.A + P.b) - P.g + P.E
def InBox : Prop :=
  157 / 1000 ≤ P.q ∧ P.q ≤ 1 / 5 ∧ 1 / 3 ≤ P.A ∧ P.A ≤ 369 / 1000 ∧
    0 ≤ P.b ∧ P.b ≤ 1 / 3 ∧ 0 ≤ P.u ∧ P.u ≤ 1 / 3
def Necessary : Prop :=
  P.A ≤ P.y ∧ 3 * P.A - 1 ≤ P.b ∧ P.b ≤ P.r0 ∧ P.b ≤ P.A - P.K ∧
    P.RP ≤ 2 * P.ell * P.u ∧ P.u ≤ P.r0 ∧ P.u ≤ 1 - 2 * P.ell * P.A - 3 * P.g ∧
    0 ≤ P.eta ∧ 0 ≤ P.RC ∧ 0 ≤ P.sc ∧ 0 ≤ P.C ∧ 0 ≤ P.Q ∧
    min (P.eta / 2) (P.eta - P.C) ≤ P.p ∧ 0 < P.v ∧ P.lpf ≤ P.p ∧ P.joint ≤ 0
def PriceTests : Prop :=
  0 < P.pole ∧ 0 < P.u ∧ 0 < P.RP ∧ 0 < P.moment ∧ 0 < P.zeroprice ∧
    0 < P.g - P.E ∧ P.G < 0
end Point
end Erdos1017.MiddleE2LargeUniversal
end
end

import Conjectures.Erdos.P1017.Part054

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedE2TwoCenter
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
private theorem universal_peak_mem_plateau (R : S.ReverseRecovery) (k : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c) (hm : m = -LowerE2Scalar.multiplier q)
    (hgamma : LowerE2Scalar.gapFloor q ≤ 2 * (c - m * d) + m)
    (hcard : R.plateau.card = 2)
    (hreserve : 2 * (c - m * d) + m + (-m) * (∑' i, (S.originalAtomMass i) ^ 2) ≤
      2 * (S.originalAtomMass k) ^ 2)
    (huniv : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val →
      (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ S.ρ p.2 ≠ k.val)) :
    k ∈ R.plateau := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact LowerE2Scalar.contact_density_mem hq
  have hell : 0 < -m := by
    rw [hm]
    linarith [(LowerE2Scalar.contact_multiplier_mem hq).1]
  have hsquare : (S.originalAtomMass k) ^ 2 ≤ ∑' i, (S.originalAtomMass i) ^ 2 := by
    have hh := Summable.sum_le_tsum (s := {k})
      (fun i _ => sq_nonneg (S.originalAtomMass i)) S.originalAtomMass_sq_summable
    simpa using hh
  have hforward : 2 * (c - m * d) + m ≤
      (2 - LowerE2Scalar.multiplier q) * (S.originalAtomMass k) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hsquare hell.le
    have hplain : 2 * (c - m * d) + m ≤ (2 + m) * (S.originalAtomMass k) ^ 2 := by
      nlinarith only [hh, hreserve]
    have heq : 2 + m = 2 - LowerE2Scalar.multiplier q := by rw [hm]; ring
    rwa [heq] at hplain
  have hb := R.isFullReverseFlow.plateau_budget hW hd hgap R.plateau R.height
    (R.classMass_le hW) (fun i hi => (R.classMass_eq_iff hW i).mpr hi)
  rw [hcard] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hreverse : 2 * (c - m * d) + m ≤
      2 * (1 - LowerE2Scalar.multiplier q) * R.height ^ 2 := by
    have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
    have hplain : 2 * (c - m * d) + m ≤ 2 * (1 + m) * R.height ^ 2 := by
      nlinarith [hb.1, hb.2]
    have heq : 1 + m = 1 - LowerE2Scalar.multiplier q := by rw [hm]; ring
    rwa [heq] at hplain
  have hlarge := LowerE2Scalar.two_center_outside_lt_peak hq
    (measureReal_nonneg : 0 ≤ S.originalAtomMass k) R.height_pos.le hgamma hreverse hforward
  have hN := S.universal_atom_neutral k hW hd hgap (by
    filter_upwards [huniv, PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with p hp he hx
    change adjacencyKernel W p.1 p.2 = _ at he
    rw [he]
    by_cases hh : S.ρ p.2 = k.val <;> simp [hp hx, hh])
  have hnotHigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∉ S.H :=
    hN.mono (fun _ hx hH => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hH hx)
  obtain ⟨r, u, hru, hp⟩ := Finset.card_eq_two.mp hcard
  rcases R.original_atom_twoCenter_location k r u hru hW hp hlarge with
    hr | hu | hprivateFirst | hprivateSecond | hshared
  · obtain ⟨x, hx, hrx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' hr
    have hkr : k = r := Subtype.ext (hx.symm.trans hrx)
    rw [hkr, hp]
    simp
  · obtain ⟨x, hx, hux⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' hu
    have hku : k = u := Subtype.ext (hx.symm.trans hux)
    rw [hku, hp]
    simp
  · obtain ⟨x, _, hx, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' (hprivateFirst.and hnotHigh)
    exact (hn hx.1.1.1).elim
  · obtain ⟨x, _, hx, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' (hprivateSecond.and hnotHigh)
    exact (hn hx.1.1.1).elim
  · obtain ⟨x, _, hx, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' (hshared.and hnotHigh)
    exact (hn hx.1.1.1).elim
private theorem upper_peak_mem_plateau (R : S.ReverseRecovery) (k : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c) (hm : m = -LowerE2Scalar.multiplier q)
    (hgamma : LowerE2Scalar.gapFloor q ≤ 2 * (c - m * d) + m)
    (hcard : R.plateau.card = 2) (hA : 1 / 3 < S.originalAtomMass k) :
    k ∈ R.plateau := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact LowerE2Scalar.contact_density_mem hq
  have hintercept : (1 + m) / 4 < 2 * (c - m * d) + m := by
    have hh := LowerE2Scalar.two_center_gapFloor_gt_quarter hq
    rw [hm]
    rw [hm] at hgamma
    linarith
  have ht := (R.two_center_parameters hW hd hgap hcard hintercept).2.2.1
  have hell : (1 / 2 : ℝ) < -m := by
    rw [hm]
    linarith [(LowerE2Scalar.contact_multiplier_mem hq).1]
  have hlarge : 1 - 2 * R.height < S.originalAtomMass k := by linarith
  obtain ⟨r, u, hru, hp⟩ := Finset.card_eq_two.mp hcard
  rcases R.original_atom_twoCenter_location k r u hru hW hp hlarge with
    hr | hu | hprivateFirst | hprivateSecond | hshared
  · obtain ⟨x, hx, hrx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' hr
    have hkr : k = r := Subtype.ext (hx.symm.trans hrx)
    rw [hkr, hp]
    simp
  · obtain ⟨x, hx, hux⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' hu
    have hku : k = u := Subtype.ext (hx.symm.trans hux)
    rw [hku, hp]
    simp
  · have hh := R.private_atom_mass_lt_third k r u hru hW hd hgap hp hintercept hprivateFirst
    change 1 / 3 < μ.real {x | S.ρ x = k.val} at hA
    linarith
  · have hp' : R.plateau = {u, r} := by simpa only [Finset.pair_comm] using hp
    have hh := R.private_atom_mass_lt_third k u r hru.symm hW hd hgap hp'
      hintercept hprivateSecond
    change 1 / 3 < μ.real {x | S.ρ x = k.val} at hA
    linarith
  · have hb := R.twoCenter_shared_mass_lt r u hru hW hd hgap hp hintercept hell
    have hsub := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hshared
    have hh : S.originalAtomMass k ≤ μ.real (S.twoCenterShared r u) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
    linarith [hb.1, hb.2]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem no_e2_two_center (R : S.ReverseRecovery)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 2) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨hm, _, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hhead (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) (hk : k ∈ R.plateau) :
      False := R.no_e2_common_peak_head k hW ⟨hq.1, hq'.2⟩ hdq hvalue hderiv hgap
        hglobal hcard hk hpeak
  by_cases hlow : q ≤ 1 / 5
  · obtain ⟨_, k, _, hpeak, _, hreserve, huniv⟩ :=
      R.exists_original_universal_e2_two_center_peak hW ⟨hq'.1, hlow⟩ hdq hgap hglobal hcard
    exact hhead k hpeak (universal_peak_mem_plateau R k hW hq' hdq hgap hm hgamma.le
      hcard hreserve huniv)
  · have hqupper : q ∈ Icc (1 / 5 : ℝ) (213 / 1000) := ⟨le_of_not_ge hlow, hq.2⟩
    obtain ⟨_, k, hA, _, hpeak, _, _, _⟩ :=
      S.exists_original_upper_e2_peak_gt_third hW hqupper hdq hvalue hderiv hgap hglobal
    exact hhead k hpeak (upper_peak_mem_plateau R k hW hq' hdq hgap hm hgamma.le hcard hA)
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- UpperE2TwoUniversalScalar
section
noncomputable section
open Set
namespace Erdos1017.TwoUniversalE2Scalar
private def referenceRemainder (q : ℝ) : ℝ := 9 * q / (2 * LowerE2Scalar.denominator q)
private def referenceDifference (q : ℝ) : ℝ :=
  3 * q * (q + 2) / (2 * LowerE2Scalar.denominator q)
private def squareExpression (ell h s v T : ℝ) : ℝ :=
  (1 - ell) * (s - 2 * h) - 2 * ell * v ^ 2 + (2 * s - 1) * T -
    (1 - s) ^ 2 / 12 + (12 / 25) * ((1 + ell) * v - T - (1 - s) / 12) ^ 2
private def circleWeight (ell : ℝ) : ℝ := 2 * ell - 9 * (1 + ell) ^ 2 / 20
private def truncatedExpression (ell h s v T : ℝ) : ℝ :=
  (1 - ell) * (s - 2 * h) - 2 * ell * v ^ 2 + (2 * s - 1) * T -
    (1 - s) ^ 2 / 12 + (12 / 25) * max ((1 + ell) * v - T - (1 - s) / 12) 0 ^ 2
private theorem reference_circle {q : ℝ} (hq : 0 ≤ q) :
    (1 - referenceRemainder q) ^ 2 + referenceDifference q ^ 2 =
      2 * LowerE2Scalar.missingMass q := by
  have hR := (LowerE2Scalar.denominator_pos hq).ne'
  unfold referenceRemainder referenceDifference LowerE2Scalar.missingMass
  field_simp [hR]
  simp only [LowerE2Scalar.denominator]
  ring
private theorem reference_difference {q : ℝ} (hq : 0 ≤ q) :
    (1 + LowerE2Scalar.multiplier q) * referenceDifference q =
      4 * referenceRemainder q / 3 := by
  have hR := (LowerE2Scalar.denominator_pos hq).ne'
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold referenceRemainder referenceDifference LowerE2Scalar.multiplier
  field_simp [hR, hq2]
  ring
private theorem reference_width {q : ℝ} (hq : 0 ≤ q) :
    2 * LowerE2Scalar.gapFloor q =
      (1 - LowerE2Scalar.multiplier q) * (1 - referenceRemainder q) := by
  have hR := (LowerE2Scalar.denominator_pos hq).ne'
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold referenceRemainder LowerE2Scalar.gapFloor LowerE2Scalar.multiplier
  field_simp [hR, hq2]
  simp only [LowerE2Scalar.denominator]
  ring
private theorem reference_zero {q : ℝ} (hq : 0 ≤ q) :
    squareExpression (LowerE2Scalar.multiplier q) (LowerE2Scalar.missingMass q)
      (1 - referenceRemainder q) (referenceDifference q) 0 = 0 := by
  have hR := (LowerE2Scalar.denominator_pos hq).ne'
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold squareExpression referenceRemainder referenceDifference
    LowerE2Scalar.multiplier LowerE2Scalar.missingMass
  field_simp [hR, hq2]
  simp only [LowerE2Scalar.denominator]
  ring
private theorem squareExpression_sos (ell r v₀ h s v T : ℝ) (hm : 0 < 1 + ell)
    (hv₀ : (1 + ell) * v₀ = 4 * r / 3)
    (hh : (1 - r) ^ 2 + v₀ ^ 2 = 2 * h) :
    squareExpression ell h s v T - circleWeight ell * (2 * h - s ^ 2 - v ^ 2) =
      squareExpression ell h (1 - r) v₀ 0 +
        (4 * r / 15 + 2 * circleWeight ell * (1 - r)) * (s - (1 - r)) +
        (2 - 16 * r / 5) * T + ((1 - ell) * (s - (1 - r)) - T) +
        (3 / 100) * ((1 + ell) * (v₀ - v) - (4 / 3) * (s - (1 - r))) ^ 2 +
        (circleWeight ell - 2 / 15) * (s - (1 - r)) ^ 2 + (12 / 25) * T ^ 2 +
        (24 / 25) * (1 + ell) * T * (v₀ - v) + (48 / 25) * (s - (1 - r)) * T := by
  have hv : v₀ = 4 * r / (3 * (1 + ell)) := by
    apply (eq_div_iff (by positivity : 3 * (1 + ell) ≠ 0)).mpr
    nlinarith only [hv₀]
  have he : h = ((1 - r) ^ 2 + v₀ ^ 2) / 2 := by linarith only [hh]
  rw [he, hv]
  unfold squareExpression circleWeight
  field_simp [hm.ne']
  ring
private theorem circleWeight_lower {ell : ℝ} (hell : ell ∈ Icc (4 / 5 : ℝ) 1) :
    71 / 500 ≤ circleWeight ell := by
  have hp : 0 ≤ (ell - 4 / 5) * (2 - 9 * (ell + 14 / 5) / 20) :=
    mul_nonneg (sub_nonneg.mpr hell.1) (by linarith only [hell.2])
  unfold circleWeight
  nlinarith only [hp]
private theorem squareExpression_strict_lower (ell r v₀ h s v T : ℝ)
    (hell : ell ∈ Icc (4 / 5 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) (1 / 2))
    (hv₀ : (1 + ell) * v₀ = 4 * r / 3)
    (hh : (1 - r) ^ 2 + v₀ ^ 2 = 2 * h)
    (hbase : squareExpression ell h (1 - r) v₀ 0 = 0)
    (hs : 1 - r < s) (hvv : v ≤ v₀) (hT : 0 ≤ T)
    (hupper : T ≤ (1 - ell) * (s - (1 - r))) :
    0 < squareExpression ell h s v T - circleWeight ell * (2 * h - s ^ 2 - v ^ 2) := by
  have hm : 0 < 1 + ell := by linarith only [hell.1]
  have hweight := circleWeight_lower hell
  have hweight0 : 0 ≤ circleWeight ell := by linarith only [hweight]
  have hweight' : 0 ≤ circleWeight ell - 2 / 15 := by linarith only [hweight]
  have hr' : 0 ≤ 1 - r := by linarith only [hr.2]
  have hs' : 0 ≤ s - (1 - r) := (sub_pos.mpr hs).le
  have hv' : 0 ≤ v₀ - v := sub_nonneg.mpr hvv
  have hfirst : 0 < (4 * r / 15 + 2 * circleWeight ell * (1 - r)) * (s - (1 - r)) := by
    apply mul_pos _ (sub_pos.mpr hs)
    have hprod : 0 ≤ 2 * circleWeight ell * (1 - r) := by positivity
    linarith only [hr.1, hprod]
  have hsecond : 0 ≤ (2 - 16 * r / 5) * T :=
    mul_nonneg (by linarith only [hr.2]) hT
  have hgap : 0 ≤ (1 - ell) * (s - (1 - r)) - T := sub_nonneg.mpr hupper
  have hsq : 0 ≤ (3 / 100 : ℝ) *
      ((1 + ell) * (v₀ - v) - (4 / 3) * (s - (1 - r))) ^ 2 := by positivity
  have hsq' : 0 ≤ (circleWeight ell - 2 / 15) * (s - (1 - r)) ^ 2 := by positivity
  have hT₂ : 0 ≤ (12 / 25 : ℝ) * T ^ 2 := by positivity
  have hcross : 0 ≤ (24 / 25 : ℝ) * (1 + ell) * T * (v₀ - v) := by positivity
  have hcross' : 0 ≤ (48 / 25 : ℝ) * (s - (1 - r)) * T := by positivity
  rw [squareExpression_sos ell r v₀ h s v T hm hv₀ hh, hbase]
  linarith only [hfirst, hsecond, hgap, hsq, hsq', hT₂, hcross, hcross']
private theorem truncatedExpression_pos (ell r v₀ h s v T : ℝ)
    (hell : ell ∈ Icc (4 / 5 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) (1 / 2))
    (hv₀ : (1 + ell) * v₀ = 4 * r / 3)
    (hh : (1 - r) ^ 2 + v₀ ^ 2 = 2 * h)
    (hbase : squareExpression ell h (1 - r) v₀ 0 = 0)
    (hs : 1 - r < s) (hs1 : s < 1) (hv : 0 ≤ v)
    (hcircle : s ^ 2 + v ^ 2 ≤ 2 * h) (hT : 0 ≤ T)
    (hupper : T ≤ (1 - ell) * (s - (1 - r))) :
    0 < truncatedExpression ell h s v T := by
  have hm : 0 < 1 + ell := by linarith only [hell.1]
  have hweight := circleWeight_lower hell
  have hweight0 : 0 ≤ circleWeight ell := by linarith only [hweight]
  have hcircle' : 0 ≤ 2 * h - s ^ 2 - v ^ 2 := by linarith only [hcircle]
  have hslack : 0 ≤ circleWeight ell * (2 * h - s ^ 2 - v ^ 2) := by positivity
  have hvpos : 0 < v₀ := (mul_pos_iff_of_pos_left hm).mp (by linarith only [hv₀, hr.1])
  by_cases hactive : 0 ≤ (1 + ell) * v - T - (1 - s) / 12
  · have hvv : v ≤ v₀ := by
      have hsquare : (1 - r) ^ 2 ≤ s ^ 2 := by
        simpa only [pow_two] using
          mul_self_le_mul_self (by linarith only [hr.2] : 0 ≤ 1 - r) hs.le
      nlinarith only [hh, hcircle, hsquare, hv, hvpos]
    have hpos := squareExpression_strict_lower ell r v₀ h s v T hell hr hv₀ hh
      hbase hs hvv hT hupper
    have he : truncatedExpression ell h s v T = squareExpression ell h s v T := by
      unfold truncatedExpression squareExpression
      rw [max_eq_left hactive]
    rw [he]
    linarith only [hpos, hslack]
  · let v₁ := (T + (1 - s) / 12) / (1 + ell)
    have hv₁ : (1 + ell) * v₁ = T + (1 - s) / 12 := by
      dsimp only [v₁]
      exact mul_div_cancel₀ _ hm.ne'
    have hvv₁ : v ≤ v₁ := by
      apply (le_div_iff₀ hm).mpr
      nlinarith only [le_of_not_ge hactive]
    have hsmallT : T ≤ s - (1 - r) := by
      have hp := mul_le_mul_of_nonneg_right
        (show 1 - ell ≤ 1 by linarith only [hell.1]) (sub_pos.mpr hs).le
      linarith only [hupper, hp]
    have hv₁v : v₁ ≤ v₀ := by
      apply (div_le_iff₀ hm).mpr
      nlinarith only [hv₀, hsmallT, hs1, hr.1]
    have hpos := squareExpression_strict_lower ell r v₀ h s v₁ T hell hr hv₀ hh
      hbase hs hv₁v hT hupper
    have hzero : (1 + ell) * v₁ - T - (1 - s) / 12 = 0 := by
      linarith only [hv₁]
    have he : truncatedExpression ell h s v T -
        circleWeight ell * (2 * h - s ^ 2 - v ^ 2) =
      squareExpression ell h s v₁ T - circleWeight ell * (2 * h - s ^ 2 - v₁ ^ 2) +
        (9 / 20) * (1 + ell) ^ 2 * (v₁ ^ 2 - v ^ 2) := by
      unfold truncatedExpression squareExpression
      rw [max_eq_right (le_of_not_ge hactive), hzero]
      unfold circleWeight
      ring
    have hremaining : 0 ≤ (9 / 20 : ℝ) * (1 + ell) ^ 2 * (v₁ ^ 2 - v ^ 2) := by
      have hsq : v ^ 2 ≤ v₁ ^ 2 := by
        simpa only [pow_two] using mul_self_le_mul_self hv hvv₁
      have hd : 0 ≤ v₁ ^ 2 - v ^ 2 := sub_nonneg.mpr hsq
      positivity
    linarith only [he, hpos, hslack, hremaining]
theorem supportPolynomial_pos_of_twoHeadValue_lt_upper {q c s v T : ℝ}
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hc : Benchmark.twoHeadValue ((q + 2) / 3) < c)
    (hs : width q c ≤ s) (hs1 : s < 1) (hv : 0 ≤ v)
    (hcircle : s ^ 2 + v ^ 2 ≤ 2 * LowerE2Scalar.missingMass q)
    (hT : T = (1 - LowerE2Scalar.multiplier q) * (s - width q c)) :
    0 < supportPolynomial q s v T := by
  have hq0 : 0 ≤ q := by linarith only [hq.1]
  have hR := LowerE2Scalar.denominator_pos hq0
  have hq2 : 0 < 2 + q := by linarith only [hq.1]
  have hell : LowerE2Scalar.multiplier q ∈ Icc (4 / 5 : ℝ) 1 := by
    unfold LowerE2Scalar.multiplier
    constructor
    · apply (le_div_iff₀ hq2).mpr
      linarith only [hq.2]
    · apply (div_le_one hq2).mpr
      linarith only [hq.1]
  have hdelta : 0 < 1 - LowerE2Scalar.multiplier q := by
    unfold LowerE2Scalar.multiplier
    have he : (2 - q) / (2 + q) < 1 := (div_lt_one hq2).mpr (by linarith only [hq.1])
    linarith only [he]
  have hr : referenceRemainder q ∈ Ioc (0 : ℝ) (1 / 2) := by
    unfold referenceRemainder
    constructor
    · exact div_pos (by linarith only [hq.1]) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < 2 * LowerE2Scalar.denominator q)).mpr
      unfold LowerE2Scalar.denominator
      nlinarith only [sq_nonneg (q - 1)]
  have hw : 1 - referenceRemainder q < width q c := by
    unfold width
    apply (lt_div_iff₀ hdelta).mpr
    have hreference := reference_width hq0
    have hvalue := LowerE2Scalar.gapFloor_eq_twoHeadValue hq0
    nlinarith only [hc, hreference, hvalue]
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg hdelta.le (sub_nonneg.mpr hs)
  have hupper : T ≤ (1 - LowerE2Scalar.multiplier q) *
      (s - (1 - referenceRemainder q)) := by
    rw [hT]
    exact mul_le_mul_of_nonneg_left (by linarith only [hw]) hdelta.le
  change 0 < truncatedExpression (LowerE2Scalar.multiplier q)
    (LowerE2Scalar.missingMass q) s v T
  exact truncatedExpression_pos _ _ _ _ _ _ _ hell hr (reference_difference hq0)
    (reference_circle hq0) (reference_zero hq0) (hw.trans_le hs) hs1 hv hcircle hT0 hupper
end Erdos1017.TwoUniversalE2Scalar
end
end
-- SelectedE2SaturatedEmptySource
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.EmptySatE2
private theorem baseCredit_pos {δ A D : ℝ} (hδ : δ ∈ Icc (18 / 109 : ℝ) (1 / 5))
    (hA : 7 / 20 ≤ A) (hAD : A ≤ D) (hD : D ≤ 19 / 50) :
    0 < baseCredit δ A D := by
  have hv : 1 / 20 ≤ baseDifference A D := by unfold baseDifference; linarith
  have hm : 9 / 5 ≤ 2 - δ := by linarith only [hδ.2]
  have hp := mul_le_mul_of_nonneg_right hm (show 0 ≤ baseDifference A D by linarith)
  unfold baseCredit
  nlinarith only [hp, hv, hD]
private theorem deleted_price_eq (δ h A D L s : ℝ) :
    let b := 1 - A - D - L
    let U := A + b
    let v := A - b
    let T := -δ * L
    δ * (U - 2 * h) - 2 * (1 - δ) * v ^ 2 + (2 * U - 1) * T -
      (1 - U) ^ 2 / 12 + (12 / 25) *
        (baseCredit δ A D + 23 * L / 12) ^ 2 + 4 * δ * b * s =
      supportScore δ h A D L + 4 * δ * b * (s - L) := by
  dsimp only
  unfold supportScore baseScore baseCredit baseDifference
  ring
private theorem exceptional_price_eq (δ h A D e Z : ℝ) :
    let U := 1 - D + e
    let v := baseDifference A D - e
    let T := δ * e
    δ * (U - 2 * h) - 2 * (1 - δ) * v ^ 2 + (2 * U - 1) * T -
      (1 - U) ^ 2 / 12 + (12 / 25) *
        (baseCredit δ A D - 23 * e / 12 + 2 * Z) ^ 2 - 4 * A * Z =
      rawExceptionalScore δ h A D e Z := by
  dsimp only
  unfold rawExceptionalScore baseCredit baseDifference
  ring
private theorem exceptional_square_pos {δ A D e Z : ℝ}
    (hδ : δ ∈ Icc (18 / 109 : ℝ) (1 / 5)) (hA : 7 / 20 ≤ A)
    (_hAD : A ≤ D) (hD : D ≤ 19 / 50) (he : 0 ≤ e) (heE : e ≤ D - A)
    (hZ : 0 ≤ Z) : 0 < baseCredit δ A D - 23 * e / 12 + 2 * Z := by
  have hv : 1 / 20 ≤ baseDifference A D - e := by unfold baseDifference; linarith
  have hm : 9 / 5 ≤ 2 - δ := by linarith only [hδ.2]
  have he3 : e ≤ 3 / 100 := by linarith
  have hde : δ * e ≤ (1 / 5) * (3 / 100) :=
    (mul_le_mul_of_nonneg_right hδ.2 he).trans
      (mul_le_mul_of_nonneg_left he3 (by norm_num))
  have hp := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ baseDifference A D - e by linarith)
  have hid : baseCredit δ A D - 23 * e / 12 =
      (2 - δ) * (baseDifference A D - e) - δ * e - (D - e) / 12 := by
    unfold baseCredit
    ring
  rw [hid]
  nlinarith only [hp, hv, hde, hD, he, hZ]
end Erdos1017.EmptySatE2
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
private theorem no_neutral_saturated_peak_e2 (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hm : m = -LowerE2Scalar.multiplier q) (hell : -m < 1)
    (hgap : benchmark d < c)
    (hgamma : LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (horder : S.originalAtomMass p ≤ S.originalAtomMass r)
    (hcA : c ≤ (S.originalAtomMass r) ^ 2) : False := by
  have hqfull : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨hq.1, by linarith only [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hqfull
  have hc : Benchmark.twoHeadValue ((q + 2) / 3) < c := hvalue ▸ hgap
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let s := μ.real (S.universalPartnerHoleRegion r p)
  let u := μ.real (S.universalPartnerCommonRegion r p)
  let δ := 1 + m
  let γ := 2 * (c - m * d) + m
  let D := (1 - m - 4 * (c - m * d)) / δ
  let L := s + u - D
  let E := D - A
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hell]
  have hδq : δ = EmptySatE2.delta q := by simp only [δ, hm, EmptySatE2.delta]; ring
  have hratio : δ * D = 1 - m - 4 * (c - m * d) := by
    dsimp only [D]
    exact mul_div_cancel₀ _ hδ.ne'
  have hDγ : δ * (1 - D) = 2 * γ := by dsimp only [δ, γ] at *; nlinarith only [hratio]
  have hmass : A + b + s + u = 1 := S.universalPartner_regions_mass r p hpair.1
  have hL : L = 1 - A - b - D := by dsimp only [L]; linarith only [hmass]
  have hb : b = 1 - A - D - L := by linarith only [hL]
  have hA0 : 0 ≤ A := measureReal_nonneg
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hs0 : 0 ≤ s := measureReal_nonneg
  have hu0 : 0 ≤ u := measureReal_nonneg
  have hmissing : 1 - 2 * d = LowerE2Scalar.missingMass q := by rw [hdq]; ring
  have hbudget := S.empty_sat_deleted_partner_support r p hpair hW hd hgap hN
  change δ * (A + b - 2 * (1 - 2 * d)) + 2 * m * (A - b) ^ 2 +
    (2 * (A + b) - 1) * (δ * (A + b) - 2 * γ) - (1 - (A + b)) ^ 2 / 12 +
      (12 / 25) * max ((1 - m) * (A - b) - (δ * (A + b) - 2 * γ) -
        (1 - (A + b)) / 12) 0 ^ 2 + 4 * δ * b * s ≤ 0 at hbudget
  have hT : δ * (A + b) - 2 * γ = -δ * L := by
    rw [hL]
    nlinarith only [hDγ]
  by_cases hL0 : L ≤ 0
  · have hsquare := S.two_originalAtomMass_sq_le_missing_density r p hpair.1
    rw [hW.density_eq] at hsquare
    have hcircle : (A + b) ^ 2 + (A - b) ^ 2 ≤ 2 * LowerE2Scalar.missingMass q := by
      change A ^ 2 + b ^ 2 ≤ 1 - 2 * d at hsquare
      nlinarith only [hsquare, hmissing]
    have hsum : A + b < 1 := by
      have hh : LowerE2Scalar.missingMass q < 1 / 2 := by linarith only [hd.1, hmissing]
      nlinarith only [hcircle, sq_nonneg (A - b), hA0, hb0, hh]
    have hcorr : δ * (A + b) - 2 * γ =
        (1 - LowerE2Scalar.multiplier q) * (A + b - TwoUniversalE2Scalar.width q c) := by
      dsimp only [δ, γ]
      rw [hm]
      unfold TwoUniversalE2Scalar.width
      rw [← hmissing]
      have hδ' : 1 - LowerE2Scalar.multiplier q ≠ 0 := by
        simpa only [δ, hm, sub_eq_add_neg] using hδ.ne'
      field_simp [hδ']
      ring
    have hw : TwoUniversalE2Scalar.width q c ≤ A + b := by
      have hδ' : 0 < 1 - LowerE2Scalar.multiplier q := by
        simpa only [δ, hm, sub_eq_add_neg] using hδ
      have ht0 : 0 ≤ δ * (A + b) - 2 * γ := by rw [hT]; nlinarith only [hδ, hL0]
      rw [hcorr] at ht0
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hδ').mp ht0)
    have hpos : 0 < TwoUniversalE2Scalar.supportPolynomial q (A + b) (A - b)
        (δ * (A + b) - 2 * γ) := by
      by_cases hq5 : q ≤ 1 / 5
      · exact TwoUniversalE2Scalar.supportPolynomial_pos_of_twoHeadValue_lt
          ⟨hq.1, hq5⟩ hc hw hsum (sub_nonneg.mpr horder) hcircle hcorr
      · exact TwoUniversalE2Scalar.supportPolynomial_pos_of_twoHeadValue_lt_upper
          ⟨by linarith only [hq5], hq.2⟩ hc hw hsum
          (sub_nonneg.mpr horder) hcircle hcorr
    have hdebit : 0 ≤ 4 * δ * b * s := by positivity
    unfold TwoUniversalE2Scalar.supportPolynomial at hpos
    rw [hm, hmissing] at hbudget
    have heq : 1 - -LowerE2Scalar.multiplier q = 1 + LowerE2Scalar.multiplier q := by ring
    rw [heq] at hbudget
    have hδ' : δ = 1 - LowerE2Scalar.multiplier q := by
      dsimp only [δ]; rw [hm]; ring
    rw [hδ'] at hbudget hdebit hpos
    nlinarith only [hpos, hbudget, hdebit]
  have hLpos : 0 < L := lt_of_not_ge hL0
  have hcap := S.universalPartnerHole_deficit_cap r p hpair hW hd hgap hN
  have hint : 0 ≤ ∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ :=
    integral_nonneg (fun x => (S.universalRootDeficit_mem_Icc r x).1)
  have hLs : L ≤ s := by
    change (∫ x in S.universalPartnerHoleRegion r p, S.universalRootDeficit r x ∂μ) ≤
      1 - m - 4 * (c - m * d) - δ * u at hcap
    have hdu : u ≤ D := by nlinarith only [hcap, hint, hratio, hδ]
    dsimp only [L]
    linarith only [hdu]
  have hholes : 0 < μ (S.universalPartnerHoleRegion r p) :=
    ENNReal.toReal_pos_iff.mp (show 0 < s by linarith only [hLpos, hLs]) |>.1
  have hAD : A ≤ D := S.universal_atom_mass_le_saturated_deficit_ratio
    r p hpair hW hd hgap hell hN hholes
  have hR := LowerE2Scalar.denominator_pos hq.1.le
  have href : δ * (1 - 9 * q / (2 * LowerE2Scalar.denominator q)) =
      2 * LowerE2Scalar.gapFloor q := by
    rw [show δ = 1 - LowerE2Scalar.multiplier q by dsimp only [δ]; rw [hm]; ring]
    unfold LowerE2Scalar.multiplier LowerE2Scalar.gapFloor
    field_simp [hR.ne', show 2 + q ≠ 0 by linarith only [hq.1]]
    unfold LowerE2Scalar.denominator
    ring
  have hDref : D < 9 * q / (2 * LowerE2Scalar.denominator q) := by
    have hg : LowerE2Scalar.gapFloor q < γ := hgamma
    nlinarith only [hDγ, href, hg, hδ]
  by_cases hqsmall : q ≤ 9 / 50
  · have href0 : 0 ≤ 9 * q / (2 * LowerE2Scalar.denominator q) :=
      div_nonneg (by linarith only [hq.1]) (by positivity)
    have hsq := EmptySatE2.contact_value_gt_reference_sq ⟨hq.1.le, hqsmall⟩
    have hAr : A < 9 * q / (2 * LowerE2Scalar.denominator q) := hAD.trans_lt hDref
    nlinarith only [hA0, href0, hAr, hsq, hcA, hc]
  have hqbox : q ∈ Icc (9 / 50 : ℝ) (213 / 1000) := ⟨by linarith only [hqsmall], hq.2⟩
  obtain ⟨hA, hD, hδbox⟩ := EmptySatE2.contact_enclosure hqbox hA0 hc hcA hDref
  have hA' : 7 / 20 ≤ A := hA.le
  have hD' : D ≤ 19 / 50 := hD.le
  have hδbox' : δ ∈ Icc (18 / 109 : ℝ) (1 / 5) := hδq ▸ hδbox
  have hbase := EmptySatE2.baseCredit_pos hδbox' hA' hAD hD'
  have harg : (1 - m) * (A - b) - (δ * (A + b) - 2 * γ) - (1 - (A + b)) / 12 =
      EmptySatE2.baseCredit δ A D + 23 * L / 12 := by
    rw [hT, hb]
    dsimp only [δ]
    unfold EmptySatE2.baseCredit EmptySatE2.baseDifference
    ring
  rw [harg, max_eq_left (by linarith only [hbase, hLpos]), hT] at hbudget
  have hnorm := EmptySatE2.deleted_price_eq δ (1 - 2 * d) A D L s
  rw [← hb] at hnorm
  have hmδ : m = δ - 1 := by dsimp only [δ]; ring
  have hprice : EmptySatE2.supportScore δ (1 - 2 * d) A D L +
      4 * δ * b * (s - L) ≤ 0 := by
    rw [hmδ] at hbudget
    nlinarith only [hbudget, hnorm]
  have hE0 : 0 ≤ E := sub_nonneg.mpr hAD
  by_cases hLE : L ≤ E
  · have hpos := EmptySatE2.supportScore_pos_of_le_excess
      hqbox hA' hAD hD' hLpos.le hLE
    rw [← hδq, ← hmissing] at hpos
    have hdebit : 0 ≤ 4 * δ * b * (s - L) := by positivity
    linarith only [hprice, hpos, hdebit]
  have hEL : E < L := lt_of_not_ge hLE
  by_cases hsmall : ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x < L
  · obtain ⟨_, hstrong, hsquare⟩ :=
      S.empty_sat_small_parts_integrated_bounds r p hpair hW hd hgap hell hN hholes
        hLpos hEL hsmall
    change E * L + L ^ 2 ≤ E * s at hstrong
    change L ^ 2 ≤ E * D at hsquare
    have hpos := EmptySatE2.integratedScore_pos hqbox hA' hAD hD' hEL hsquare
    rw [← hδq, ← hmissing] at hpos
    have hmul := mul_le_mul_of_nonneg_left hprice hE0
    have hstrong' := mul_le_mul_of_nonneg_left hstrong
      (show 0 ≤ 4 * δ * b by positivity)
    unfold EmptySatE2.integratedScore at hpos
    rw [← hb] at hpos
    dsimp only [E] at hmul hstrong'
    nlinarith only [hmul, hstrong', hpos]
  obtain ⟨i, di, hir, hip, hwhole, haL, haE, hdi, _, hdef, hkzero, hZcap⟩ :=
    S.empty_sat_exceptional_atom r p hpair hW hd hgap hell hN hholes hEL hsmall
  have hprivate := S.empty_sat_exceptional_private_row
    r p i hpair hir hW hd hgap hell hN hwhole hkzero
  have hex := S.empty_sat_exceptional_support
    r p i hpair hir hip hW hd hgap hell hN hwhole di hdef hprivate
  let a := S.originalAtomMass i
  let e := a - L
  let Z := a * di
  have ha0 : 0 ≤ a := measureReal_nonneg
  have he0 : 0 ≤ e := sub_nonneg.mpr haL
  have heE : e ≤ D - A := by change a ≤ L + E at haE; dsimp only [e, E]; linarith
  have hZ0 : 0 ≤ Z := mul_nonneg ha0 hdi
  have hargpos := EmptySatE2.exceptional_square_pos hδbox' hA' hAD hD' he0 heE hZ0
  have hUex : A + a + b = 1 - D + e := by dsimp only [e]; linarith only [hb]
  have hvex : A - a - b = EmptySatE2.baseDifference A D - e := by
    dsimp only [e]
    unfold EmptySatE2.baseDifference
    linarith only [hb]
  have hTex : δ * (A + a + b) - 2 * γ = δ * e := by
    rw [hUex]
    nlinarith only [hDγ]
  change δ * (A + a + b - 2 * (1 - 2 * d)) + 2 * m * (A - a - b) ^ 2 +
    (2 * (A + a + b) - 1) * (δ * (A + a + b) - 2 * γ) -
      (1 - (A + a + b)) ^ 2 / 12 + (12 / 25) *
        max ((1 - m) * (A - a - b) - (δ * (A + a + b) - 2 * γ) -
          (1 - (A + a + b)) / 12 + 2 * Z) 0 ^ 2 - 4 * A * Z ≤ 0 at hex
  rw [hTex, hUex, hvex, hmδ] at hex
  have hargex : (1 - (δ - 1)) * (EmptySatE2.baseDifference A D - e) - δ * e -
      (1 - (1 - D + e)) / 12 + 2 * Z =
        EmptySatE2.baseCredit δ A D - 23 * e / 12 + 2 * Z := by
    unfold EmptySatE2.baseCredit
    ring
  rw [hargex, max_eq_left hargpos.le] at hex
  have hnormex := EmptySatE2.exceptional_price_eq δ (1 - 2 * d) A D e Z
  dsimp only at hnormex
  have hnonpos : EmptySatE2.rawExceptionalScore δ (1 - 2 * d) A D e Z ≤ 0 := by
    nlinarith only [hex, hnormex]
  have hZcap' : Z ≤ EmptySatE2.delta q * (D - A + e) / 2 := by
    rw [← hδq]
    exact hZcap
  have hpos := EmptySatE2.rawExceptionalScore_pos hqbox hA' hAD hD' he0 heE hZcap'
  rw [← hδq, ← hmissing] at hpos
  exact (not_lt_of_ge hnonpos) hpos
theorem ReverseRecovery.no_e2_saturated_empty_source
    {S : SelectedHighLowStructure W m} (R : S.ReverseRecovery)
    (r p : S.I) (hr : R.plateau = {r}) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) : False := by
  have hqfull : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨hq.1, by linarith only [hq.2]⟩
  have hd := hdq ▸ LowerE2Scalar.contact_density_mem hqfull
  obtain ⟨hm, hell, hgamma⟩ :=
    hW.e2_general_contact_parameters hqfull hdq hvalue hderiv hgap hglobal
  have hpeak := R.empty_source_is_original_peak r hr hW hd hgap hnull
  exact no_neutral_saturated_peak_e2 S r p hpair hW hq hdq hvalue hm hell.2 hgap hgamma
    (R.empty_source_head_neutral r hr hW hd hgap hnull)
    (hpeak.2 p (Ne.symm hpair.1)).le
    (R.empty_source_objective_le_sq r hr hW hd hgap hnull)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalExposure
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem ae_all_pairs_of_pair_AC {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (ρ : Measure (Fin n → Ω))
    (hpairs : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (P : Ω × Ω → Prop) (hP : ∀ᵐ p ∂μ.prod μ, P p) :
    ∀ᵐ v ∂ρ, ∀ i j, i ≠ j → P (v i, v j) := by
  simp only [ae_all_iff]
  intro i j hij
  exact ae_of_ae_map ((measurable_pi_apply i).prodMk
    (measurable_pi_apply j)).aemeasurable ((hpairs i j hij).ae_le hP)
private theorem ae_all_coordinates_of_pair_AC {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    (ρ : Measure (Fin n → Ω))
    (hpairs : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (P : Ω → Prop) (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ v ∂ρ, ∀ i, P (v i) := by
  simp only [ae_all_iff]
  intro i
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
    ((PhysicalCliqueRepresentative.coordinate_absolutelyContinuous_of_pairs μ hn ρ hpairs i).ae_le hP)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_permuted_rooted_triangle_star_pos (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m))
    (ρ : Measure (Fin 3 → Ω)) [IsFiniteMeasure ρ]
    (hpairs : ∀ i j : Fin 3, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique
      (Function.uncurry (PhysicalRepresentative.adjacency W m)) v)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1) :
    ∀ᵐ v ∂ρ, ∀ e : Equiv.Perm (Fin 3),
      S.ρ (v (e 0)) = r.val → 0 < S.rootChargeRow r (v (e 1)) := by
  let G := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hs := hW.strict_gap_structure hd hgap
  have htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro n _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
      hW.deterministic n] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  have hins := PhysicalTriangleExposure.ae_insertion_le_majorant_permutations G
    (PhysicalRepresentative.measurable_adjacency W m)
    (PhysicalRepresentative.adjacency_symm W m) Y (PhysicalRepresentative.measurable_charge W m)
    (PhysicalRepresentative.charge_symm W m) 3 (by norm_num)
    (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
    (fun p => (PhysicalRepresentative.charge_mem_Icc W m p.1 p.2).2)
    (fun p => PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2)
    htest (-m) ρ hpairs hclique htight
  have hroot := S.neutral_atom_physical_adjacency r hW hd hgap hN
  have hvertex : ∀ᵐ x ∂μ,
      ((∫ z, Y (z, x) + (-m) * (if G (z, x) then 1 else 0) ∂μ) = 2 * (c - m * d)) ∧
      (S.ρ x = r.val → ∀ᵐ z ∂μ, G (z, x) = false ↔ z ∈ I) ∧
      (S.ρ x ≠ r.val → ∀ᵐ z ∂μ, z ∈ I → G (z, x) = true) ∧
      (S.ρ x ≠ r.val → μ.real {z | G (z, x) = false} ≤ 1 - 2 * μ.real I) := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot
    filter_upwards [S.ae_physical_shifted_column_stationary hW hd hgap,
      Measure.ae_ae_of_ae_prod hroot, Measure.ae_ae_of_ae_prod hswap,
      S.ae_unsaturated_universal_missing_capacity r hW hd hgap hN hstar]
      with x hf hr hc hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hf using 1
      congr 1
      funext z
      cases hg : PhysicalRepresentative.adjacency W m z x <;> simp [G, Y, hg]
      ring
    · intro hx
      filter_upwards [hr] with z hz
      have he := hz hx
      change (PhysicalRepresentative.adjacency W m x z = true ↔ S.ρ z ≠ r.val) at he
      change PhysicalRepresentative.adjacency W m z x = false ↔ S.ρ z = r.val
      rw [PhysicalRepresentative.adjacency_symm W m z x]
      constructor
      · intro hg
        by_contra hne
        have ht := he.mpr hne
        rw [hg] at ht
        contradiction
      · intro hzroot
        cases hg : PhysicalRepresentative.adjacency W m x z with
        | false => rfl
        | true => exact False.elim ((he.mp hg) hzroot)
    · intro hx
      filter_upwards [hc] with z hz hzI
      exact (hz hzI).mpr hx
    · intro hx
      have he : {z | G (z, x) = false} =
          {z | PhysicalRepresentative.adjacency W m x z = false} := by
        ext z
        change PhysicalRepresentative.adjacency W m z x = false ↔
          PhysicalRepresentative.adjacency W m x z = false
        rw [PhysicalRepresentative.adjacency_symm W m z x]
      rw [he]
      exact hm hx
  have hcoords := ae_all_coordinates_of_pair_AC (by norm_num : 2 ≤ 3) ρ hpairs _ hvertex
  have hrootPairs := ae_all_pairs_of_pair_AC ρ hpairs _ hroot
  have hchargePairs := ae_all_pairs_of_pair_AC ρ hpairs _ (S.ae_root_charge r hW hd hgap)
  filter_upwards [hins, hcoords, hrootPairs, hchargePairs, hclique, htight]
    with v hi hc hr hY hv ht e hv0
  have he01 : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  have he02 : e 0 ≠ e 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have hv1 : S.ρ (v (e 1)) ≠ r.val := (hr (e 0) (e 1) he01 hv0).mp (hv _ _ he01)
  have hv2 : S.ρ (v (e 2)) ≠ r.val := (hr (e 0) (e 2) he02 hv0).mp (hv _ _ he02)
  have hold : Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) = 1 := by
    have ht' := (PhysicalTriangleExposure.charge_comp_equiv Y v e).trans ht
    have he : (fun i => v (e i)) = ![v (e 0), v (e 1), v (e 2)] := by
      funext i
      fin_cases i <;> rfl
    rw [he, PhysicalTriangleExposure.charge_three Y (PhysicalRepresentative.charge_symm W m)] at ht'
    exact ht'
  have hp := PhysicalTriangleExposure.first_star_pos_of_insertion_and_capacity G
    (PhysicalRepresentative.measurable_adjacency W m) Y (PhysicalRepresentative.measurable_charge W m)
    3 (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
    (fun p => (PhysicalRepresentative.charge_mem_Icc W m p.1 p.2).2)
    (-m) (2 * (c - m * d)) ⟨hell.1.le, hell.2.le⟩ (fun i => v (e i)) I hI hA.le
    (by simpa only [sub_neg_eq_add] using hmargin) hold ((hc (e 0)).2.1 hv0)
    ((hc (e 1)).2.2.1 hv1) ((hc (e 2)).2.2.1 hv2) (fun i => (hc (e i)).1)
    ((hc (e 1)).2.2.2 hv1) ((hc (e 2)).2.2.2 hv2) (hi e)
  rw [show Y (v (e 0), v (e 1)) = S.rootChargeRow r (v (e 1)) from hY _ _ he01 hv0] at hp
  exact hp
theorem ae_rooted_triangle_star_pos (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m))
    (ρ : Measure (Fin 3 → Ω)) [IsFiniteMeasure ρ]
    (hpairs : ∀ i j : Fin 3, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique
      (Function.uncurry (PhysicalRepresentative.adjacency W m)) v)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1) :
    ∀ᵐ v ∂ρ, S.ρ (v 0) = r.val → 0 < S.rootChargeRow r (v 1) := by
  filter_upwards [S.ae_permuted_rooted_triangle_star_pos r hW hd hgap hN hstar hA hell
    hmargin ρ hpairs hclique htight] with v hv
  simpa only [Equiv.refl_apply] using hv (Equiv.refl (Fin 3))
theorem ae_all_rooted_triangle_stars_pos (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m))
    (ρ : Measure (Fin 3 → Ω)) [IsFiniteMeasure ρ]
    (hpairs : ∀ i j : Fin 3, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique
      (Function.uncurry (PhysicalRepresentative.adjacency W m)) v)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1) :
    ∀ᵐ v ∂ρ, ∀ i j : Fin 3, i ≠ j → S.ρ (v i) = r.val →
      0 < S.rootChargeRow r (v j) := by
  have hperm : ∀ i j : Fin 3, i ≠ j → ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by decide
  filter_upwards [S.ae_permuted_rooted_triangle_star_pos r hW hd hgap hN hstar hA hell
    hmargin ρ hpairs hclique htight] with v hv i j hij hi
  obtain ⟨e, he0, he1⟩ := hperm i j hij
  simpa only [he0, he1] using hv e (by simpa only [he0] using hi)
namespace UniversalPhysicalPrimal
variable {S : SelectedHighLowStructure W m} {r : S.I} {d c : ℝ}
theorem ae_triangle_star_pos (P : S.UniversalPhysicalPrimal r c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m)) :
    ∀ᵐ v ∂P.laws 3, ∀ i j : Fin 3, i ≠ j → S.ρ (v i) = r.val →
      0 < S.rootChargeRow r (v j) := by
  have : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  have hdemand : PhysicalPrimal.graphDemand μ
      {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true} ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict
  have hpairs : ∀ i j : Fin 3, i ≠ j →
      (P.laws 3).map (fun v => (v i, v j)) ≪ μ.prod μ := by
    intro i j hij
    exact (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
      P.feasible.2.2.2 3 ⟨(i, j), hij⟩).trans hdemand
  exact S.ae_all_rooted_triangle_stars_pos r hW hd hgap hN hstar hA hell hmargin
    (P.laws 3) hpairs (P.feasible.2.2.1 3) (P.tight_physical 3)
end UniversalPhysicalPrimal
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_universal_physical_triangle_exposure
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m)) :
    ∃ P : S.UniversalPhysicalPrimal r c,
      ∀ᵐ v ∂P.laws 3, ∀ i j : Fin 3, i ≠ j → S.ρ (v i) = r.val →
        0 < S.rootChargeRow r (v j) := by
  obtain ⟨P⟩ := S.exists_universal_physical_primal r hW hd hgap hN
  exact ⟨P, P.ae_triangle_star_pos hW hd hgap hN hstar hA hell hmargin⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalPositiveStars
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem orderRootLeaves_eq_zero_of_no_incidence
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (ρ : Measure (Fin n → Ω))
    (I B : Set Ω) (hB : MeasurableSet B)
    (hno : ∀ᵐ v ∂ρ, ∀ i j, i ≠ j → v i ∈ I → v j ∈ B → False) :
    PhysicalPrimal.orderRootLeaves n ρ I B = 0 := by
  rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro ij _
  rw [Measure.map_apply (measurable_pi_apply _) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hno] with v hv hm
  exact hv ij.val.1 ij.val.2 ij.property hm.2 hm.1
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {r : S.I} {c : ℝ}
namespace UniversalPhysicalPrimal
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_original_pairs (P : S.UniversalPhysicalPrimal r c)
    (F : Ω × Ω → Prop) (hF : ∀ᵐ p ∂μ.prod μ, F p) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ i j, i ≠ j → F (v i, v j) := by
  apply PhysicalPrimal.ae_all_pairs_of_balance P.laws _ P.feasible.2.2.2 F _ n
  exact Measure.absolutelyContinuous_restrict.ae_le hF
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_original_vertices (P : S.UniversalPhysicalPrimal r c)
    (F : Ω → Prop) (hF : ∀ᵐ x ∂μ, F x) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ i, F (v i) := by
  simp only [ae_all_iff]
  intro i
  have hc := PhysicalPrimal.coordinate_marginal_absolutelyContinuous_of_balance
    P.laws _ P.feasible.1 P.feasible.2.1 P.feasible.2.2.2 n i
  have hd := (PhysicalPrimal.graphDemand_fst_le μ
    {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true}).absolutelyContinuous
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hc.trans hd).ae_le hF)
theorem orderRootLeaves_two_eq_zero (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1) (B : Set Ω) (hB : MeasurableSet B) :
    PhysicalPrimal.orderRootLeaves 2 (P.laws 2) {x | S.ρ x = r.val} B = 0 := by
  have hslack := P.ae_original_vertices _
    (S.ae_unsaturated_universal_rootChargeRow r hW hd hgap hstar) 2
  have hrow := P.ae_original_pairs _ (S.ae_root_charge r hW hd hgap) 2
  apply orderRootLeaves_eq_zero_of_no_incidence (P.laws 2) _ B hB
  filter_upwards [hslack, hrow, P.unique_root 2, P.tight_physical 2]
    with v hs hr hu ht i j hij hi _
  have hcharge : PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v =
      PhysicalRepresentative.charge W m (v 0) (v 1) := by
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
      Fin.sum_univ_succ, PhysicalRepresentative.charge_symm W m (v 1) (v 0)]
  have hpair : ∀ i j : Fin 2, i ≠ j → PhysicalRepresentative.charge W m (v i) (v j) = 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hcharge.symm.trans ht
    · exact (PhysicalRepresentative.charge_symm W m (v 1) (v 0)).trans (hcharge.symm.trans ht)
    · exact False.elim (hij rfl)
  have hne : S.ρ (v j) ≠ r.val := fun hj => hij (hu i j hi hj)
  have hlt := hs j hne
  have he := hr i j hij hi
  linarith [hpair i j hij]
theorem ae_positive_exterior_rootChargeRow (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val → 0 < S.rootChargeRow r x := by
  let I := {x | S.ρ x = r.val}
  let B := Iᶜ ∩ {x | S.rootChargeRow r x ≤ 0}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hB : MeasurableSet B := hI.compl.inter
    (measurableSet_le (S.measurable_rootChargeRow r) measurable_const)
  have hsmall : ∀ n, n < 4 → PhysicalPrimal.orderRootLeaves n (P.laws n) I B = 0 := by
    intro n hn
    interval_cases n
    · simp [P.feasible.1, PhysicalPrimal.orderRootLeaves]
    · simp [P.feasible.2.1, PhysicalPrimal.orderRootLeaves]
    · exact P.orderRootLeaves_two_eq_zero hW hd hgap hstar B hB
    · apply orderRootLeaves_eq_zero_of_no_incidence (P.laws 3) I B hB
      filter_upwards [P.ae_triangle_star_pos hW hd hgap hN hstar hA hell hmargin]
        with v hv i j hij hi hj
      exact (not_lt_of_ge hj.2) (hv i j hij hi)
  have hE : MeasurableSet {p : Ω × Ω | PhysicalRepresentative.adjacency W m p.1 p.2 = true} :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hzero := PhysicalPrimal.null_event_of_small_root_incidence P.laws μ _ hE
    P.feasible.2.2.2 I hI (S.neutral_atom_physical_blocks r hW hd hgap hN).1
    P.unique_root B hB inter_subset_left hsmall hA
  have hnot : ∀ᵐ x ∂μ, x ∉ B := measure_eq_zero_iff_ae_notMem.mp hzero
  filter_upwards [hnot] with x hx houtside
  by_contra hbad
  exact hx ⟨houtside, le_of_not_gt hbad⟩
end UniversalPhysicalPrimal
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalRootless
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem measurableSet_no_root {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (I : Set Ω) (hI : MeasurableSet I) :
    MeasurableSet {v : Fin n → Ω | ∀ i, v i ∉ I} := by
  have h := MeasurableSet.iInter (fun i : Fin n => (hI.preimage (measurable_pi_apply i)).compl)
  convert h using 1
  ext v
  simp
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {r : S.I} {c : ℝ}
namespace UniversalPhysicalPrimal
theorem noRootLaw_eq_zero (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m))
    (n : ℕ) : PhysicalRootReplacement.noRootLaw (P.laws n) {x | S.ρ x = r.val} = 0 := by
  classical
  by_cases hn : 2 ≤ n
  · have : IsFiniteMeasure (P.laws n) := P.finite n
    let I := {x | S.ρ x = r.val}
    have hI : MeasurableSet I := (S.hfibers r.val r.property).1
    let ρ := PhysicalRootReplacement.noRootLaw (P.laws n) I
    have : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
    let ν : Measure Ω := PhysicalRootReplacement.rootLaw μ I (S.hfibers r.val r.property).2.1.ne'
    have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have hν : ν ≪ μ := PhysicalCliqueRepresentative.cellLaw_absolutelyContinuous μ I
    have hνI : ∀ᵐ z ∂ν, z ∈ I := by
      change ∀ᵐ z ∂(μ I)⁻¹ • μ.restrict I, z ∈ I
      exact Measure.ae_smul_measure (ae_restrict_mem hI) _
    have hρ : ρ ≪ P.laws n := Measure.absolutelyContinuous_restrict
    have hdemand : PhysicalPrimal.graphDemand μ
        {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true} ≪ μ.prod μ :=
      Measure.absolutelyContinuous_restrict
    have hpairs : ∀ i j : Fin n, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ := by
      intro i j hij
      exact (hρ.map ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).trans
        ((PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
          P.feasible.2.2.2 n ⟨(i, j), hij⟩).trans hdemand)
    let G := Function.uncurry (PhysicalRepresentative.adjacency W m)
    let Y := Function.uncurry (PhysicalRepresentative.charge W m)
    have hs := hW.strict_gap_structure hd hgap
    have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
        PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
      intro k _
      filter_upwards [PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
        hW.deterministic k] with v hv hc
      change PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v ≤ 1
      rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
      exact hv hc
    have hfresh := PhysicalCliqueRepresentative.freshLaw_pairs_absolutelyContinuous μ hn
      ρ hpairs ν hν
    have hlicense := PhysicalCliqueRepresentative.ae_charge_le_of_pair_marginals μ
      (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.measurable_charge W m)
      3 (by norm_num) (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
      htest (PhysicalCliqueRepresentative.freshLaw ν ρ) hfresh
    have hlicenseProd := ae_of_ae_map PhysicalCliqueRepresentative.measurable_cons.aemeasurable hlicense
    have hrow : ∀ᵐ p ∂μ.prod μ,
        (S.ρ p.1 = r.val → (G p = true ↔ S.ρ p.2 ≠ r.val)) ∧
        (S.ρ p.1 = r.val → Y p = S.rootChargeRow r p.2) :=
      (S.neutral_atom_physical_adjacency r hW hd hgap hN).and (S.ae_root_charge r hW hd hgap)
    have hfacts : ∀ᵐ w ∂PhysicalCliqueRepresentative.freshLaw ν ρ,
        ∀ i j : Fin (n + 1), i ≠ j →
          (S.ρ (w i) = r.val → (G (w i, w j) = true ↔ S.ρ (w j) ≠ r.val)) ∧
          (S.ρ (w i) = r.val → Y (w i, w j) = S.rootChargeRow r (w j)) := by
      simp only [ae_all_iff]
      intro i j hij
      exact ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
        ((hfresh i j hij).ae_le hrow)
    have hfactsProd := ae_of_ae_map PhysicalCliqueRepresentative.measurable_cons.aemeasurable hfacts
    have hnone : ∀ᵐ v ∂ρ, ∀ i, v i ∉ I :=
      ae_restrict_mem (measurableSet_no_root I hI)
    have hpositive := hρ.ae_le (P.ae_original_vertices _
      (P.ae_positive_exterior_rootChargeRow hW hd hgap hN hstar hA hell hmargin) n)
    have hfalse : ∀ᵐ p ∂ν.prod ρ, False := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hνI,
        Measure.quasiMeasurePreserving_snd.ae hnone,
        Measure.quasiMeasurePreserving_snd.ae hpositive,
        Measure.quasiMeasurePreserving_snd.ae (hρ.ae_le (P.feasible.2.2.1 n)),
        Measure.quasiMeasurePreserving_snd.ae (hρ.ae_le (P.tight_physical n)),
        hlicenseProd, hfactsProd] with p hp hnoro hpstar hc ht hlic hfact
      have hnew (i : Fin n) : G (p.1, p.2 i) = true := by
        have h := hfact 0 i.succ (Fin.succ_ne_zero i).symm
        change (S.ρ p.1 = r.val → (G (p.1, p.2 i) = true ↔ S.ρ (p.2 i) ≠ r.val)) ∧ _ at h
        exact (h.1 hp).mpr (hnoro i)
      have hnewstar (i : Fin n) : 0 < Y (p.1, p.2 i) := by
        have h := hfact 0 i.succ (Fin.succ_ne_zero i).symm
        change _ ∧ (S.ρ p.1 = r.val → Y (p.1, p.2 i) = S.rootChargeRow r (p.2 i)) at h
        rw [h.2 hp]
        exact hpstar i (hnoro i)
      have hcl : PhysicalCliqueRepresentative.Clique G (Fin.cons p.1 p.2) := by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j => exact hnew j
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            change PhysicalRepresentative.adjacency W m (p.2 i) p.1 = true
            rw [PhysicalRepresentative.adjacency_symm W m (p.2 i) p.1]
            exact hnew i
          | succ j => exact hc i j (fun h => hij (congrArg Fin.succ h))
      have hsum : 0 < ∑ i : Fin n, Y (p.1, p.2 i) := by
        let i : Fin n := ⟨0, by omega⟩
        exact (hnewstar i).trans_le (Finset.single_le_sum
          (fun j _ => (hnewstar j).le) (Finset.mem_univ i))
      have hcap := hlic hcl
      have he := PhysicalTriangleExposure.charge_cons Y
        (PhysicalRepresentative.charge_symm W m) p.2 p.1
      have hgt : 1 < PhysicalPrimal.charge Y (Fin.cons p.1 p.2) := by
        rw [he, ht]
        linarith
      exact (not_lt_of_ge hcap) hgt
    have hz : (ν.prod ρ) univ = 0 := by simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
    have hmass : (ν.prod ρ) univ = ρ univ := by
      rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    have hρzero : ρ = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans hz)
    exact hρzero
  · have hn' : n ≤ 1 := by omega
    interval_cases n <;> simp [P.feasible.1, P.feasible.2.1, PhysicalRootReplacement.noRootLaw]
theorem ae_has_root (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m))
    (n : ℕ) : ∀ᵐ v ∂P.laws n, ∃ i, S.ρ (v i) = r.val := by
  have hz := congrArg (fun ν : Measure (Fin n → Ω) => ν univ)
    (P.noRootLaw_eq_zero hW hd hgap hN hstar hA hell hmargin n)
  simp only [PhysicalRootReplacement.noRootLaw, Measure.restrict_apply_univ,
    Measure.coe_zero, Pi.zero_apply] at hz
  have hn := measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [hn] with v hv
  simpa only [mem_ofPred_eq, not_forall, not_not] using hv
theorem law_two_eq_zero (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m)) :
    P.laws 2 = 0 := by
  let I := {x | S.ρ x = r.val}
  have hle := PhysicalPrimal.mass_le_orderFirstOccupation_of_has_root 2 (P.laws 2) I
    (S.hfibers r.val r.property).1 (P.ae_has_root hW hd hgap hN hstar hA hell hmargin 2)
  have hz := P.orderRootLeaves_two_eq_zero hW hd hgap hstar univ MeasurableSet.univ
  rw [PhysicalPrimal.orderRootLeaves_mass 2 (P.laws 2) I (S.hfibers r.val r.property).1] at hz
  norm_num only [Nat.reduceSub, Nat.cast_one, one_mul] at hz
  rw [hz] at hle
  exact Measure.measure_univ_eq_zero.mp (le_antisymm hle zero_le)
theorem objective_le_half_root_quota (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m)) :
    c ≤ μ.real {x | S.ρ x = r.val} * (1 - μ.real {x | S.ρ x = r.val}) / 2 := by
  have : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  have hsmall : ∀ n, n < 3 → P.laws n = 0 := by
    intro n hn
    interval_cases n
    · exact P.feasible.1
    · exact P.feasible.2.1
    · exact P.law_two_eq_zero hW hd hgap hN hstar hA hell hmargin
  have hE : MeasurableSet {p : Ω × Ω | PhysicalRepresentative.adjacency W m p.1 p.2 = true} :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have h := PhysicalPrimal.cost_le_universal_root_quota P.laws μ _ hE P.feasible.2.2.2
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
    (S.neutral_atom_physical_blocks r hW hd hgap hN).1 hsmall
    (P.ae_has_root hW hd hgap hN hstar hA hell hmargin)
  rwa [P.cost] at h
end UniversalPhysicalPrimal
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem unsaturated_universal_objective_le_half_root_quota
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m)) :
    c ≤ μ.real {x | S.ρ x = r.val} * (1 - μ.real {x | S.ρ x = r.val}) / 2 := by
  obtain ⟨P⟩ := S.exists_universal_physical_primal r hW hd hgap hN
  exact P.objective_le_half_root_quota hW hd hgap hN hstar hA hell hmargin
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedEmptySourceExit
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
theorem empty_source_unsaturated_objective_le_half_root_quota
    (r : S.I) (hr : R.plateau = {r}) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m)) :
    c ≤ μ.real {x | S.ρ x = r.val} * (1 - μ.real {x | S.ρ x = r.val}) / 2 :=
  S.unsaturated_universal_objective_le_half_root_quota r hW hd hgap
    (R.empty_source_head_neutral r hr hW hd hgap hnull) hstar hA hell hmargin
theorem entire_source_ne_zero_of_unsaturated_benchmark_ge_eighth
    (r : S.I) (hr : R.plateau = {r}) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : (1 + m) * (1 - μ.real {x | S.ρ x = r.val}) < 3 * (2 * (c - m * d) + m))
    (hbenchmark : (1 / 8 : ℝ) ≤ benchmark d) :
    μ (S.reverseCompulsorySource R.plateau) ≠ 0 := by
  intro hnull
  have hsq := R.empty_source_objective_le_sq r hr hW hd hgap hnull
  have hA0 : 0 ≤ μ.real {x | S.ρ x = r.val} := measureReal_nonneg
  have hA : 1 / 3 < μ.real {x | S.ρ x = r.val} := by
    by_contra hbad
    have hp := mul_nonpos_of_nonneg_of_nonpos hA0 (sub_nonpos.mpr (le_of_not_gt hbad))
    nlinarith
  have hbound := R.empty_source_unsaturated_objective_le_half_root_quota r hr hW hd hgap
    hnull hstar hA hell hmargin
  nlinarith [sq_nonneg (μ.real {x | S.ρ x = r.val} - 1 / 2)]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedUpperE2UnsaturatedPositiveBody
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_upper_e2_unsaturated_universal_positive_body
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (huniv : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val then 0 else 1)
    (hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val})
    (hnosat : ∀ u : S.I, u ≠ r → ¬S.IsSaturatedAtomPair r u) : False := by
  let A := μ.real {x | S.ρ x = r.val}
  let γ := 2 * (c - m * d) + m
  have hmass := UpperE2Parameter.missingMass_mem hq
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    constructor <;> linarith [hmass.1, hmass.2]
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨hm, hell, hfloor⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hA : 1 / 3 < A := by
    obtain ⟨hΔ, i, hi, _, hpi, _, _, _⟩ :=
      S.exists_original_upper_e2_peak_gt_third hW hq hdq hvalue hderiv hgap hglobal
    have hir : i = r := (hpi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
    subst i
    exact hi
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
      chargeKernel W p.1 p.2 < 1 := by
    filter_upwards [S.ae_saturated_pair_has_saturated_atom_block hW hd hgap hell.2]
      with p hp hr _
    have hne : chargeKernel W p.1 p.2 ≠ 1 := by
      intro he
      obtain ⟨a, u, hau, ha, _⟩ := hp he
      have har : a = r := Subtype.ext (ha.symm.trans hr)
      subst a
      exact hnosat u hau.1.symm hau
    exact lt_of_le_of_ne
      ((charge_moment_le_adjacency W p).trans (adjacency_moment_mem W p).2) hne
  have hcharge := PhysicalRepresentative.charge_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  have henergy : PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val} =
      ∫ z : Ω × Ω,
        (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
          {x | S.ρ x = r.val} z.1 z.2) ^ 2 ∂μ.prod μ := by
    rw [PhysicalPrimal.bodyPositiveEnergy,
      ← integral_indicator ((S.hfibers r.val r.property).1.compl.prod
        (S.hfibers r.val r.property).1.compl)]
    apply integral_congr_ae
    filter_upwards [hcharge] with z hz
    by_cases h : z.1 ∉ {x | S.ρ x = r.val} ∧ z.2 ∉ {x | S.ρ x = r.val}
    · simp [IndependentAtomCopy.positiveBody, Function.uncurry, h, hz]
    · by_cases h1 : S.ρ z.1 = r.val <;> by_cases h2 : S.ρ z.2 = r.val <;>
        simp_all [IndependentAtomCopy.positiveBody]
  have htrace := S.universal_positive_body_trace r hW hd hgap hN
    (henergy ▸ hpositive)
  have hAlt : A < 2 / 5 := by
    have hγpos : 0 < γ := (LowerE2Scalar.contact_gapFloor_pos hq'.1).trans hfloor
    have hmissing : 1 - 2 * d = LowerE2Scalar.missingMass q := by rw [hdq]; ring
    have hγnonneg : 0 ≤ 2 * A * γ := mul_nonneg (by linarith [hA]) (by linarith)
    have hγsq : 0 ≤ γ ^ 2 := sq_nonneg γ
    change 3 * A ^ 2 + 2 * A * γ + γ ^ 2 ≤ 2 * (1 - 2 * d) at htrace
    rw [hmissing] at htrace
    by_contra hn
    have hAge : 2 / 5 ≤ A := le_of_not_gt hn
    have hAsq : (2 / 5 : ℝ) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hAge 2
    nlinarith [hmass.2]
  have hmargin : (1 + m) * (1 - A) < 3 * γ := by
    have hδ : 0 < 1 + m := by linarith [hell.2]
    have hδbound : 1 + m < 1 / 5 := by
      rw [hm]
      linarith [UpperE2Parameter.multiplier_mem hq |>.1]
    have hmasscomp : 1 - A < 2 / 3 := by linarith [hA]
    have hprod : (1 + m) * (1 - A) < (1 / 5 : ℝ) * (2 / 3) := by
      have h1 := mul_lt_mul_of_pos_left hmasscomp hδ
      have h2 := mul_lt_mul_of_pos_right hδbound (show (0 : ℝ) < 2 / 3 by norm_num)
      linarith
    have hγ : 7 / 122 < γ := (UpperE2Parameter.gapFloor_ge hq).trans_lt hfloor
    linarith
  have hquota := S.unsaturated_universal_objective_le_half_root_quota r hW hd hgap
    hN hstar hA hell hmargin
  have hB : 123 / 1000 < benchmark d := by
    rw [hvalue]
    exact UpperE2Parameter.twoHeadValue_gt hq
  have hcost : A * (1 - A) / 2 < 3 / 25 := by
    have hp := mul_pos (sub_pos.mpr hAlt) (show 0 < 3 / 5 - A by linarith)
    nlinarith
  change c ≤ A * (1 - A) / 2 at hquota
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedE2EmptySource
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.LowerE2Scalar
private theorem twoHeadValue_gt_eighth {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (1 / 5)) :
    1 / 8 < Benchmark.twoHeadValue ((q + 2) / 3) := by
  have hR := denominator_pos hq.1
  have hq2 : q ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hq.1 hq.2 2
  have hfactor : 0 ≤ 7 * q ^ 3 - (133 / 5) * q ^ 2 + (242 / 25) * q + 1242 / 125 := by
    have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq.1 3
    nlinarith only [hq.1, hq2, hq3]
  have hprod := mul_nonneg (show 0 ≤ 1 / 5 - q by linarith only [hq.2]) hfactor
  have hid : 4 + 20 * q + 87 * q ^ 2 + 56 * q ^ 3 - 5 * q ^ 4 -
      2 * denominator q ^ 2 = 8 / 625 + (1 / 5 - q) *
        (7 * q ^ 3 - (133 / 5) * q ^ 2 + (242 / 25) * q + 1242 / 125) := by
    unfold denominator
    ring
  rw [Erdos1017.EmptySatE2.contact_value_eq hq.1]
  apply (lt_div_iff₀ (show 0 < 16 * denominator q ^ 2 by positivity)).mpr
  nlinarith only [hid, hprod]
end Erdos1017.LowerE2Scalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c q : ℝ} {S : SelectedHighLowStructure W m}
theorem no_e2_unsaturated_empty_source (R : S.ReverseRecovery)
    (r : S.I) (hr : R.plateau = {r})
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0)
    (hnosat : ∀ p : S.I, p ≠ r → ¬S.IsSaturatedAtomPair r p) : False := by
  have hqfull : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨hq.1, by linarith only [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hqfull
  by_cases hq5 : q ≤ 1 / 5
  · obtain ⟨_, hell, _⟩ :=
      hW.e2_general_contact_parameters hqfull hdq hvalue hderiv hgap hglobal
    have hB : 1 / 8 < benchmark d := by
      rw [hvalue]
      exact LowerE2Scalar.twoHeadValue_gt_eighth ⟨hq.1.le, hq5⟩
    have hsq := R.empty_source_objective_le_sq r hr hW hd hgap hnull
    let A := μ.real {x | S.ρ x = r.val}
    have hA0 : 0 ≤ A := measureReal_nonneg
    have hA : 1 / 3 < A := by
      change c ≤ A ^ 2 at hsq
      by_contra hn
      have hp := mul_nonpos_of_nonneg_of_nonpos hA0
        (sub_nonpos.mpr (le_of_not_gt hn))
      nlinarith only [hB, hgap, hsq, hp]
    have hδ : 0 < 1 + m := by linarith only [hell.2]
    have hintercept := hW.e2_intercept_guard ⟨hq.1, hq5⟩ hdq hgap hglobal
    have hmargin : (1 + m) * (1 - A) < 3 * (2 * (c - m * d) + m) := by
      have hp := mul_pos hδ (show 0 < A - 1 / 3 by linarith only [hA])
      nlinarith only [hp, hintercept, hδ]
    have hstar : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 ≠ r.val →
        chargeKernel W p.1 p.2 < 1 := by
      filter_upwards [S.ae_saturated_pair_has_saturated_atom_block hW hd hgap hell.2]
        with p hp hr _
      have hne : chargeKernel W p.1 p.2 ≠ 1 := by
        intro he
        obtain ⟨a, u, hau, ha, _⟩ := hp he
        have har : a = r := Subtype.ext (ha.symm.trans hr)
        subst a
        exact hnosat u hau.1.symm hau
      exact lt_of_le_of_ne
        ((charge_moment_le_adjacency W p).trans (adjacency_moment_mem W p).2) hne
    exact R.entire_source_ne_zero_of_unsaturated_benchmark_ge_eighth r hr hW hd hgap
      hstar hell hmargin hB.le hnull
  have hnonnegative := bodyPositiveEnergy_nonnegative W {x | S.ρ x = r.val}
  by_cases hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0
  · exact S.not_e2_zero_body_of_no_saturated_partner
      r hW hqfull hdq hvalue hderiv hgap hglobal hzero hnosat
  exact S.no_upper_e2_unsaturated_universal_positive_body r hW
    ⟨by linarith only [hq5], hq.2⟩ hdq hvalue hderiv hgap hglobal
    (R.empty_source_is_original_peak r hr hW hd hgap hnull).1
    (R.empty_source_head_adjacency r hr hW hd hgap hnull)
    (lt_of_le_of_ne hnonnegative (Ne.symm hzero)) hnosat
theorem no_e2_one_center_empty_source (R : S.ReverseRecovery)
    (r : S.I) (hr : R.plateau = {r})
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) : False := by
  by_cases hsat : ∃ p : S.I, S.IsSaturatedAtomPair r p
  · obtain ⟨p, hp⟩ := hsat
    exact R.no_e2_saturated_empty_source r p hr hp hW hq hdq hvalue hderiv hgap hglobal hnull
  exact R.no_e2_unsaturated_empty_source r hr hW hq hdq hvalue hderiv hgap hglobal hnull
    (fun p _ hp => hsat ⟨p, hp⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedMiddleE2Entry
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem middle_peak_ne_head
    (hW : FullStationaryClass d c W m) (r : S.I) (hr : R.plateau = {r})
    (hsource : 0 < μ (S.reverseCompulsorySource {r}))
    (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) : k ≠ r := by
  intro heq
  subst k
  have hmass := R.common_peak_head_mass r (by rw [hr]; simp) hW hpeak
  have hheight := R.singleton_height_eq_mass_add_source r hr
  rw [← hmass] at hheight
  have hs : 0 < μ.real (S.reverseCompulsorySource {r}) :=
    ENNReal.toReal_pos hsource.ne' (measure_ne_top μ _)
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem middle_whole_row_le (r : S.I) (hm : m ≤ 1) :
    ∀ᵐ x ∂μ, r.val x ≤ 1 - m := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → r.val p.2 ≤ 1 - m := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property] with p hp hIr
    exact (hp hIr) ▸ shiftedKernel_le_one_sub hm p
  obtain ⟨x, hx, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair))
  exact hsection.mono (fun _ hy => hy hx)
private theorem middle_stationary_row_le_neighborhood
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) :
    2 * (c - m * d) ≤ (1 - m) * μ.real (S.rootNeighborhood r) := by
  let N := S.rootNeighborhood r
  have hN := S.measurableSet_rootNeighborhood r
  have hf : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hoff : (r.val : Ω → ℝ) =ᵐ[μ.restrict Nᶜ] fun _ => 0 := by
    filter_upwards [ae_restrict_mem hN.compl, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
      ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
    exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
  have hoffint : (∫ x in Nᶜ, (r.val : Ω → ℝ) x ∂μ) = 0 := integral_eq_zero_of_ae hoff
  have hNint : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) = 2 * (c - m * d) := by
    have hpart := integral_add_compl hN hf
    rw [hoffint, add_zero, S.row_integral_of_stationary r hW] at hpart
    exact hpart
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  have hbound : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) ≤
      (∫ x in N, (1 - m : ℝ) ∂μ) :=
    integral_mono_ae hf.integrableOn (integrable_const (1 - m)).integrableOn
      (ae_restrict_of_ae (middle_whole_row_le (S := S) r hm))
  rw [hNint, setIntegral_const, smul_eq_mul] at hbound
  simpa only [N, mul_comm] using hbound
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem one_center_core_mass
    (r : S.I) (hr : R.plateau = {r}) :
    μ.real (({x | S.ρ x = r.val} ∪ S.reverseCompulsorySource {r}) ∪
      S.rootNeighborhood r) = R.height + μ.real (S.rootNeighborhood r) := by
  let I : Set Ω := {x | S.ρ x = r.val}
  let C : Set Ω := S.reverseCompulsorySource {r}
  let N := S.rootNeighborhood r
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hC : MeasurableSet C := R.singleton_measurableSet_source r hr
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hIC : Disjoint I C := S.disjoint_singleton_fiber_source r
  have hIN : Disjoint I N := S.rootNeighborhood_disjoint r
  have hCN : Disjoint C N := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt hy.2) (S.mem_singleton_compulsorySource_missing r hx).2
  have hUC : Disjoint (I ∪ C) N := disjoint_union_left.mpr ⟨hIN, hCN⟩
  rw [measureReal_union hUC hN, measureReal_union hIC hC,
    R.singleton_height_eq_mass_add_source r hr]
private theorem middle_source_fiber_private_row (k p : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {p})
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ S.reverseCompulsorySource {p}) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1 := by
  have hsrc := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hsource
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsrc,
    singleton_zero_II (S := S) k,
    hswap.ae (singleton_zero_IC (S := S) p hW hd hgap),
    adjacencyKernel_symm W, hW.moment_mem, hW.complementary, S.hcoverage, S.hrelation,
    hswap.ae (R.ae_reverse_pair_to_singleton_source p hW hp),
    actualZeroRelation_symm W m S.ρ] with z hC hself hhead hsym hm hc hcover hrel hraw hZsym hk
  have hxC := hC hk
  by_cases hy : S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val
  · rw [ite_eq_left hy]
    rcases hy with hy | hy
    · exact hself hk hy
    · exact hsym.trans (hhead hy hxC)
  · rw [ite_eq_right hy]
    have hpos : 0 < shiftedKernel W m z.1 z.2 := by
      apply lt_of_le_of_ne hm.1
      intro he
      rcases hcover he.symm with ⟨q, _, hxq, hyq⟩ | hZ
      · exact hy (Or.inl (hyq.trans (hxq.symm.trans hk)))
      · rcases hrel hZ with h | h
        · have hR : (z.2, z.1) ∈ S.reverseAssignmentRelation := ⟨hZsym.mp hZ, h.2.2⟩
          exact hy (Or.inr (hraw hxC hR))
        · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hxC.1 h.2.1
    have hz := (mul_eq_zero.mp hc).resolve_right (ne_of_gt hpos)
    change 1 - adjacencyKernel W z.1 z.2 = 0 at hz
    linarith only [hz]
theorem middle_e2_one_center_peak_location
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (p k : S.I) (hp : R.plateau = {p}) (hkp : k ≠ p)
    (hpeak : S.IsCommonForwardPeak d c k) :
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.reverseCompulsorySource {p}) ∨
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood p) := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, _, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  by_cases hC : S.fiberCompulsoryPredicate k {p}
  · left
    exact (S.ae_compulsorySource_iff_fiberPredicate k {p} hW).mono
      (fun _ hx => hx.mpr hC)
  have hnotC : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∉ S.reverseCompulsorySource {p} :=
    (S.ae_compulsorySource_iff_fiberPredicate k {p} hW).mono
      (fun _ hx h => hC (hx.mp h))
  rcases S.ae_fiber_missing_or_not k p hW with hmissing | hjoined
  · exfalso
    let O : Set Ω := (({y | S.ρ y = p.val} ∪ S.reverseCompulsorySource {p}) ∪
      S.rootNeighborhood p)ᶜ
    have hK : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ O := by
      filter_upwards [hmissing, hnotC, ae_restrict_mem (S.hfibers k.val k.property).1]
        with x hm hc hk
      have hxr : S.ρ x ≠ p.val := fun heq => hkp (Subtype.ext (hk.symm.trans heq))
      have hnotN : x ∉ S.rootNeighborhood p := fun hN => not_le_of_gt hN.2 hm.2
      exact fun h => h.elim (fun h => h.elim (fun h => hxr h) hc) hnotN
    have hle : S.originalAtomMass k ≤ μ.real O :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono_ae ((ae_restrict_iff' (S.hfibers k.val k.property).1).mp hK))
    have hO : μ.real O = 1 - (R.height + μ.real (S.rootNeighborhood p)) := by
      rw [measureReal_compl ((S.hfibers p.val p.property).1.union
        (R.singleton_measurableSet_source p hp) |>.union (S.measurableSet_rootNeighborhood p)),
        probReal_univ, R.one_center_core_mass p hp]
    have hrow := middle_stationary_row_le_neighborhood (S := S) hW hd hgap p
    obtain ⟨_, _, _, hct⟩ := R.endpoint_credit hW hd hgap
    obtain ⟨hΔ, i, _, _, hi, _, hreserve, _⟩ :=
      S.exists_original_atomic_square_reserve hW hd hgap
    have heq : i = k := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
    subst i
    have hsquare : (S.originalAtomMass k) ^ 2 ≤ ∑' i, (S.originalAtomMass i) ^ 2 := by
      have hh := Summable.sum_le_tsum (s := {k})
        (fun i _ => sq_nonneg (S.originalAtomMass i)) S.originalAtomMass_sq_summable
      simpa using hh
    have hl := MiddleE2Parameter.multiplier_mem hq
    have hell : 0 ≤ -m := by rw [hm, neg_neg]; linarith [hl.1]
    have hforward : 2 * (c - m * d) + m ≤
        (2 - LowerE2Scalar.multiplier q) * (S.originalAtomMass k) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hsquare hell
      have heq : 2 - LowerE2Scalar.multiplier q = 2 + m := by linarith
      rw [heq]
      nlinarith only [hh, hreserve]
    have hrow' : (1 + LowerE2Scalar.multiplier q) *
        (S.originalAtomMass k + R.height) ≤ 1 - (2 * (c - m * d) + m) := by
      have heq : 1 + LowerE2Scalar.multiplier q = 1 - m := by linarith
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left (show S.originalAtomMass k + R.height ≤
        1 - μ.real (S.rootNeighborhood p) by linarith)
        (show 0 ≤ 1 - m by linarith)
      linarith
    exact MiddleE2Parameter.not_extra_hole hq rfl hgamma (hvalue ▸ hgap)
      (S.originalAtomMass_summable.1 k) R.height_pos.le hct.le hforward hrow'
  · right
    filter_upwards [hjoined, ae_restrict_mem (S.hfibers k.val k.property).1] with x hx hk
    have hxr : S.ρ x ≠ p.val := fun heq => hkp (Subtype.ext (hk.symm.trans heq))
    exact ⟨hxr, lt_of_not_ge (fun h => hx ⟨hxr, h⟩)⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c q : ℝ}
theorem exists_middle_e2_one_center_entry (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    m = -LowerE2Scalar.multiplier q ∧ 9 / 11 < LowerE2Scalar.multiplier q ∧
      LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m ∧ 1 / 3 < d ∧
      ∃ (R : S.ReverseRecovery) (p k : S.I), R.plateau = {p} ∧
        0 < μ (S.reverseCompulsorySource {p}) ∧ k ≠ p ∧
        S.IsCommonForwardPeak d c k ∧ 0 < S.originalAtomMass k ∧
        (∀ j : S.I, j ≠ k → S.originalAtomMass j < S.originalAtomMass k) ∧
        (2 * (c - m * d) + m + (-m) * (∑' j, (S.originalAtomMass j) ^ 2) ≤
          2 * (S.originalAtomMass k) ^ 2) ∧
        (((∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.reverseCompulsorySource {p}) ∧
            ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
              adjacencyKernel W z.1 z.2 =
                if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1) ∨
          ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood p) := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, _, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hl := MiddleE2Parameter.multiplier_mem hq
  have hthird : 1 / 3 < d := by
    rw [hdq]
    linarith [MiddleE2Parameter.missingMass_lt_third hq]
  refine ⟨hm, hl.1, hgamma, hthird, ?_⟩
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  have hle := R.card_le_two_of_neg_multiplier_ge_two_thirds hW hd hgap
    (by rw [hm, neg_neg]; linarith [hl.1])
  have hpos := Finset.card_pos.mpr R.plateau_nonempty
  have hcard : R.plateau.card = 1 := by
    by_contra hne
    exact R.no_e2_two_center hW ⟨hq.1.le, by linarith [hq.2]⟩ hdq hvalue hderiv hgap hglobal
      (by omega)
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hsource : 0 < μ (S.reverseCompulsorySource {p}) := by
    apply pos_iff_ne_zero.mpr
    intro hnull
    exact R.no_e2_one_center_empty_source p hp hW ⟨hq'.1, by linarith [hq.2]⟩ hdq hvalue
      hderiv hgap hglobal (by rw [hp]; exact hnull)
  obtain ⟨_, k, hA, _, hpeak, hlargest, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hkp := R.middle_peak_ne_head hW p hp hsource k hpeak
  refine ⟨R, p, k, hp, hsource, hkp, hpeak, hA, hlargest, hreserve, ?_⟩
  rcases R.middle_e2_one_center_peak_location hW hq hdq hvalue hderiv hgap hglobal
      p k hp hkp hpeak with hsrc | hjoin
  · exact Or.inl ⟨hsrc, R.middle_source_fiber_private_row k p hW hd hgap hp hsrc⟩
  · exact Or.inr hjoin
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleE2Joined
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
private theorem middle_joined_unsaturated_mass
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (k r : S.I) (hkr : k ≠ r)
    (hjoined : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood r)
    (hnot : ¬S.IsSaturatedAtomPair k r) :
    2 * μ.real {x | S.ρ x = k.val} ≤ μ.real (S.rootNeighborhood r) := by
  let I : Set Ω := {x | S.ρ x = k.val}
  let P : Set Ω := {x | S.ρ x = r.val}
  let N := S.rootNeighborhood r
  let Z := N \ I
  have hI : MeasurableSet I := (S.hfibers k.val k.property).1
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hZ : MeasurableSet Z := hN.diff hI
  have hblock : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = if true = true then 1 else 0 := by
    have hjoined' := (ae_restrict_iff' hI).mp hjoined
    filter_upwards [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_original_root_adjacency r hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae hjoined', adjacencyKernel_symm W]
      with p hr hj hs hk _
    have h := hr (show S.ρ p.2 = r.val from ‹S.ρ p.2 = r.val›)
    change adjacencyKernel W p.2 p.1 = if p.1 ∈ N then 1 else 0 at h
    rw [ite_eq_left (hj hk)] at h
    exact hs.trans h
  have hmem : ∀ᵐ x ∂μ.restrict P, x ∈ S.rootNeighborhood k := by
    have h := S.ae_rootNeighborhood_on_constant_block k r hW hd hgap true hblock
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (S.hfibers r.val r.property).1]
      with x hx hρ
    exact (hx hρ).mpr rfl
  have hslack := S.ae_rootChargeRow_lt_one_of_not_saturated k r hkr hW hd hgap hnot
  have hcover : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ S.rootNeighborhood k →
      p.2 ∉ Z → adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [S.ae_original_root_adjacency r hW hd hgap] with p hp hP hNk hnotZ
    by_cases hAdj : adjacencyKernel W p.1 p.2 = 0
    · exact hAdj
    have hNr : p.2 ∈ N := by
      have he := hp hP
      by_cases hz : p.2 ∈ N
      · exact hz
      · change adjacencyKernel W p.1 p.2 = if p.2 ∈ N then 1 else 0 at he
        rw [ite_eq_right hz] at he
        exact False.elim (hAdj he)
    have hI' : p.2 ∈ I := by
      by_contra h
      exact hnotZ ⟨hNr, h⟩
    exact False.elim (hNk.1 hI')
  have hcap := S.root_mass_le_cover_of_unsaturated_head k hW hd hgap
    P Z (S.hfibers r.val r.property).1 (S.hfibers r.val r.property).2.1 hZ
    hmem hslack hcover
  have hsub := (ae_restrict_iff' hI).mp hjoined
  have hinter : μ.real (N ∩ I) = μ.real I := by
    apply measureReal_congr
    filter_upwards [hsub] with x hx
    exact ⟨And.right, fun hi => ⟨hx hi, hi⟩⟩
  have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := N) hI
  rw [hinter] at hsplit
  change μ.real Z + μ.real I = μ.real N at hsplit
  linarith
theorem middle_e2_joined_peak_caseSplits
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (p k : S.I) (hp : R.plateau = {p}) (hkp : k ≠ p)
    (hpeak : S.IsCommonForwardPeak d c k)
    (hjoin : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood p) :
    (S.IsSaturatedAtomPair k p ∧
      (∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
        adjacencyKernel W z.1 z.2 = if S.ρ z.2 = k.val then 0 else 1) ∧
      S.originalAtomMass k < R.height) ∨
    (¬S.IsSaturatedAtomPair k p ∧
      2 * S.originalAtomMass k ≤ μ.real (S.rootNeighborhood p) ∧
      2 * S.originalAtomMass k + R.height ≤ 1 ∧ S.originalAtomMass k < 1 / 3) := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨_, hell, _⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  by_cases hpair : S.IsSaturatedAtomPair k p
  · left
    obtain ⟨hΔ, j, _, hside, hj, _, _, _⟩ :=
      S.exists_original_atomic_square_reserve hW hd hgap
    have heq : j = k := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
    subst j
    have hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.N := by
      rcases hside with hH | hN
      · have hz := hpair.high_head_null hW hd hgap hell.2
        have hraw := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hH
        have heq : μ ({x | S.ρ x = k.val} ∩ S.H) = μ {x | S.ρ x = k.val} := by
          apply measure_congr
          filter_upwards [hraw] with x hx
          exact ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
        rw [heq] at hz
        exact False.elim ((S.hfibers k.val k.property).2.1.ne' hz)
      · exact hN
    have huniv := S.neutral_atom_adjacency k hW hd hgap hN
    have hneutral := S.universal_atom_neutral k hW hd hgap huniv
    have hmarg := R.reverse_marginals_zero_on_neutral k hneutral
    have he := MissingFlow.endpoint_real_set_eq_original R.flow R.isFullReverseFlow.integrable
      R.isFullReverseFlow.nonnegative R.isFullReverseFlow.supply_le_one
      {x | S.ρ x = k.val} (S.hfibers k.val k.property).1
      (hmarg.mono (fun _ h hx => (h hx).1))
      (hmarg.mono (fun _ h hx => (h hx).2))
    have hmass : S.reverseClassMass R.flow k = S.originalAtomMass k := by
      rw [reverseClassMass, S.collapsedPartLabel_fiber k, he]
      rfl
    have hne : S.reverseClassMass R.flow k ≠ R.height := by
      intro h
      have hk := (R.classMass_eq_iff hW k).mp h
      rw [hp] at hk
      exact hkp (Finset.mem_singleton.mp hk)
    have hlt : S.originalAtomMass k < R.height := by
      rw [← hmass]
      exact lt_of_le_of_ne (R.classMass_le hW k) hne
    exact ⟨hpair, huniv, hlt⟩
  · right
    have hmass := middle_joined_unsaturated_mass (S := S) hW hd hgap k p hkp hjoin hpair
    change 2 * S.originalAtomMass k ≤ μ.real (S.rootNeighborhood p) at hmass
    have hpartition : R.height + μ.real (S.rootNeighborhood p) ≤ 1 := by
      rw [← R.one_center_core_mass p hp]
      exact measureReal_le_one
    obtain ⟨_, _, _, hct⟩ := R.endpoint_credit hW hd hgap
    have hB := MiddleE2Parameter.twoHeadValue_gt_eighth hq
    rw [← hvalue] at hB
    have ht : 1 / 3 < R.height := by
      by_contra h
      have h2 := pow_le_pow_left₀ R.height_pos.le (le_of_not_gt h) 2
      linarith
    exact ⟨hpair, hmass, by linarith, by linarith⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedMiddleUnsaturatedPeak
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
theorem middle_unsaturated_peak_gt_three_tenths (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) :
    3 / 10 < S.originalAtomMass k := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hellI, hγfloor⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  obtain ⟨hΔ, i, hA, hside, hpeaki, _, _, _, henv⟩ :=
    S.exists_original_forward_selector_envelope hW hd hgap hellI.2
  have hik : i = k := (hpeaki S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst hik
  let A := S.originalAtomMass i
  have hAqu : 1 / 4 < A := by
    by_contra hn
    have hAquarter : A ∈ Icc (0 : ℝ) (1 / 4) := ⟨hA.le, le_of_not_gt hn⟩
    have henvbound := ForwardPeak.selectorEnvelope_le_quarter
      (ell := -m) (A := A) ⟨by linarith [hellI.1], hellI.2.le⟩ hAquarter
    have hgapquarter := LowerE2Scalar.quarter_gap_pos (q := q) (by linarith [hq.1])
    rw [hneg] at henv henvbound
    change 2 * (c - m * d) + m ≤
      ForwardPeak.selectorEnvelope (LowerE2Scalar.multiplier q) A at henv
    linarith
  by_contra hn
  have hA310 : A ∈ Icc (1 / 4 : ℝ) (3 / 10) := ⟨hAqu.le, le_of_not_gt hn⟩
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨v, hv, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hv.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  have hmax (j : S.I) : S.forwardClassMass v j ≤ S.forwardClassMass v i := by
    by_cases hji : j = i
    · rw [hji]
    · have hsep := (hpeaki v hv).2.2 j hji
      linarith
  obtain ⟨_, hσraw, _, _, hmiddle, _⟩ :=
    hv.endpoint_sharp_selector_bounds hW hd hgap i (hpeaki v hv).1 hmax
  let σ := 1 - 2 * density hv.endpoint - A ^ 2
  rw [hret] at hσraw hmiddle
  have hσ : 0 ≤ σ := hσraw
  have hT : (1 - A) / A ∈ Icc (2 : ℝ) 3 := by
    constructor
    · apply (le_div_iff₀ hA).mpr
      nlinarith [hA310.2]
    · apply (div_le_iff₀ hA).mpr
      nlinarith [hA310.1]
  have hC : objective hv.endpoint ≤
      A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12 + σ / 3 := hmiddle hT
  let E := KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
    (MissingFlow.direction μ v)
  have hE : 0 ≤ E := hv.energy_nonnegative hW hd hgap
  have hbudget : 2 * (c - m * d) + m + E =
      2 * objective hv.endpoint - (-m) * (A ^ 2 + σ) := by
    have hb := hv.endpoint_budget hW
    dsimp only [σ, E]
    linear_combination hb
  have hell23 : 2 / 3 ≤ -m := by
    rw [hneg]
    unfold LowerE2Scalar.multiplier
    rw [le_div_iff₀ (by linarith [hq.1])]
    linarith [hq.2]
  have hD := MiddleUnsaturatedScalar.selectorValue_of_sharp_budget hA hell23 hσ hE hC hbudget
  have hcert := MiddleUnsaturatedScalar.selectorValue_lt_gapFloor hq hA310
  rw [hneg] at hD
  linarith
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_middle_unsaturated_entry (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0) :
    m = -LowerE2Scalar.multiplier q ∧ 187 / 1000 < q ∧ 3 * c ≤ d ∧
      LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m ∧
      ∃ (R : S.ReverseRecovery) (p k : S.I), R.plateau = {p} ∧
        0 < μ (S.reverseCompulsorySource {p}) ∧ k ≠ p ∧
        S.IsCommonForwardPeak d c k ∧ 3 / 10 < S.originalAtomMass k ∧
        (∀ j : S.I, j ≠ k → S.originalAtomMass j < S.originalAtomMass k) ∧
        (2 * (c - m * d) + m + (-m) * (∑' j, (S.originalAtomMass j) ^ 2) ≤
          2 * (S.originalAtomMass k) ^ 2) ∧
        (((∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.reverseCompulsorySource {p}) ∧
            ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
              adjacencyKernel W z.1 z.2 =
                if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1) ∨
          ((∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood p) ∧
            ¬S.IsSaturatedAtomPair k p ∧
            2 * S.originalAtomMass k ≤ μ.real (S.rootNeighborhood p) ∧
            2 * S.originalAtomMass k + R.height ≤ 1 ∧ S.originalAtomMass k < 1 / 3 ∧
            R.height = S.originalAtomMass p + μ.real (S.reverseCompulsorySource {p}) ∧
            c + (-m) * ((∫ z in (S.reverseCompulsorySource {p}) ×ˢ
                (S.reverseCompulsorySource {p}), adjacencyKernel W z.1 z.2 ∂μ.prod μ) / 2) +
              (∫ z in (S.reverseCompulsorySource {p}) ×ˢ (S.reverseCompulsorySource {p}),
                shiftedKernel W m z.1 z.2 ∂μ.prod μ) / 2 ≤ R.height ^ 2)) := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hqgt := hW.middle_unsaturated_q_gt hq hdq hvalue hgap hnull
  have hcount := hW.three_objective_le_density_of_saturation_null hd.2 hgap hnull
  obtain ⟨hm, _, hγ, _, R, p, k, hp, hsource, hkp, hpeak, _, hlargest, hreserve, hloc⟩ :=
    S.exists_middle_e2_one_center_entry hW hq hdq hvalue hderiv hgap hglobal
  obtain ⟨_, hellI, _⟩ := hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hA := S.middle_unsaturated_peak_gt_three_tenths hW ⟨hqgt.le, hq.2.le⟩ hdq hvalue hderiv
    hgap hglobal k hpeak
  refine ⟨hm, hqgt, hcount, hγ, R, p, k, hp, hsource, hkp, hpeak, hA, hlargest, hreserve, ?_⟩
  rcases hloc with hsrc | hjoin
  · exact Or.inl hsrc
  · right
    have hnot := S.not_saturated_atom_pair_of_saturation_null hW hd hgap hellI.2 hnull k p
    rcases R.middle_e2_joined_peak_caseSplits hW hq hdq hvalue hderiv hgap hglobal
        p k hp hkp hpeak hjoin with hsat | hunsat
    · exact absurd hsat.1 hnot
    · have hheight := R.singleton_height_eq_mass_add_source p hp
      have hbudget := R.singleton_source_credit hW hd hgap p hp
      rw [← hheight] at hbudget
      exact ⟨hjoin, hnot, hunsat.2.1, hunsat.2.2.1, hunsat.2.2.2, hheight, hbudget⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleUnsaturatedJoined
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_adjacency_row (x : Ω) :
    Integrable (adjacencyKernel W x) μ := by
  have hmeas : StronglyMeasurable (adjacencyKernel W x) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact Eventually.of_forall (fun z => by
    change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
    exact (adjacency_moment_mem W (x, z)).2)
theorem ae_missing_row_eq_on_fiber (S : SelectedHighLowStructure W m) (j : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      (∫ y, 1 - adjacencyKernel W x y ∂μ) =
        S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
  let I : Set Ω := {x | S.ρ x = j.val}
  let N := S.rootNeighborhood j
  have hI : MeasurableSet I := (S.hfibers j.val j.property).1
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood j
  have hsec := Measure.ae_ae_of_ae_prod (S.ae_original_root_adjacency j hW hd hgap)
  have hpart : μ.real I + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) +
      μ.real N = 1 := by
    have hmiss : KernelOperator.wholeFiberMissingSet S.ρ j.val = Iᶜ \ N := by
      ext x
      change (S.ρ x ≠ j.val ∧ j.val x ≤ 0) ↔ (S.ρ x ≠ j.val ∧ ¬(S.ρ x ≠ j.val ∧ 0 < j.val x))
      constructor
      · intro hx
        exact ⟨hx.1, fun h => not_lt_of_ge hx.2 h.2⟩
      · intro hx
        exact ⟨hx.1, le_of_not_gt (fun h => hx.2 ⟨hx.1, h⟩)⟩
    have hNI : N ⊆ Iᶜ := fun x hx => hx.1
    rw [hmiss, measureReal_sdiff hNI hN, measureReal_compl hI, probReal_univ]
    ring
  filter_upwards [ae_restrict_of_ae hsec, ae_restrict_mem hI] with x hx hxI
  have hrow : (fun y => 1 - adjacencyKernel W x y) =ᵐ[μ]
      fun y => 1 - N.indicator (fun _ => (1 : ℝ)) y := by
    filter_upwards [hx] with y hy
    rw [hy hxI]
    by_cases hyN : y ∈ N <;> simp [N, hyN]
  rw [integral_congr_ae hrow, integral_sub (integrable_const 1)
    ((integrable_const 1).indicator hN), integral_const, integral_indicator hN,
    setIntegral_const]
  simp only [probReal_univ, smul_eq_mul, mul_one]
  change 1 - μ.real N = μ.real I + _
  linarith only [hpart]
private theorem source_edge_lower {s b t T GSS : ℝ} (ht : t = b + s)
    (hmissing : s ^ 2 - GSS ≤ s * (T - b)) : s * (t - T) ≤ GSS := by
  subst ht
  nlinarith only [hmissing]
private theorem joined_budget_false {c ell GSS MSS t b s T : ℝ}
    (hbudget : c + ell * (GSS / 2) + MSS / 2 ≤ t ^ 2) (hMSS : 0 ≤ MSS) (hell : 0 < ell)
    (ht : t = b + s) (hbT : b ≤ T) (hTt : T < t) (hGSS : s * (t - T) ≤ GSS)
    (hcost : t ^ 2 - ell / 2 * (t - T) ^ 2 < 1 / 8) (hc : 1 / 8 < c) : False := by
  have hst : t - T ≤ s := by linarith only [ht, hbT]
  have htT : 0 ≤ t - T := by linarith only [hTt]
  have hprod : (t - T) ^ 2 ≤ s * (t - T) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hst htT
  have h1 := mul_le_mul_of_nonneg_left hprod hell.le
  have h2 := mul_le_mul_of_nonneg_left hGSS hell.le
  nlinarith only [hbudget, hMSS, h1, h2, hcost, hc]
private theorem height_gt_third {c ell GSS MSS t : ℝ}
    (hbudget : c + ell * (GSS / 2) + MSS / 2 ≤ t ^ 2) (hMSS : 0 ≤ MSS)
    (hGSS : 0 ≤ ell * GSS) (ht : 0 ≤ t) (hc : 1 / 8 < c) : 1 / 3 < t := by
  by_contra hn
  have hle : t ≤ 1 / 3 := le_of_not_gt hn
  have hsq : t ^ 2 ≤ 1 / 9 := by nlinarith only [hle, ht]
  nlinarith only [hbudget, hMSS, hGSS, hsq, hc]
private theorem ae_source_row_le (S : SelectedHighLowStructure W m) (R : S.ReverseRecovery)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (p : S.I) (hp : R.plateau = {p}) :
    ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}),
      (∫ y in S.reverseCompulsorySource {p}, 1 - adjacencyKernel W x y ∂μ) +
          S.originalAtomMass p ≤ ∫ y, 1 - adjacencyKernel W x y ∂μ := by
  let C := S.reverseCompulsorySource {p}
  let P : Set Ω := {x | S.ρ x = p.val}
  have hC : MeasurableSet C := R.singleton_measurableSet_source p hp
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hCP : Disjoint C P := (S.disjoint_singleton_fiber_source p).symm
  have hcol : ∀ᵐ z ∂μ.prod μ, S.ρ z.2 = p.val → z.1 ∉ S.rootNeighborhood p →
      adjacencyKernel W z.1 z.2 = 0 := by
    filter_upwards [adjacencyKernel_symm W,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (S.ae_original_root_adjacency p hW hd hgap)] with z hsym hz hzp hx
    simpa [hx] using hsym.trans (hz hzp)
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hcol), ae_restrict_mem hC]
    with x hx hxC
  have hxN : x ∉ S.rootNeighborhood p := by
    intro hN
    exact not_lt_of_ge (S.mem_singleton_compulsorySource_missing p hxC).2 hN.2
  have hf : Integrable (fun y => 1 - adjacencyKernel W x y) μ :=
    (integrable_const 1).sub (integrable_adjacency_row x)
  have hf0 : 0 ≤ᵐ[μ] fun y => 1 - adjacencyKernel W x y :=
    Eventually.of_forall (fun y => sub_nonneg.mpr (adjacency_moment_mem W (x, y)).2)
  have hProw : (∫ y in P, 1 - adjacencyKernel W x y ∂μ) = S.originalAtomMass p := by
    have heq : ∀ᵐ y ∂μ.restrict P, 1 - adjacencyKernel W x y = 1 := by
      filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem hP] with y hy hyP
      rw [hy hyP hxN]
      ring
    rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hle := setIntegral_le_integral (s := C ∪ P) hf hf0
  rw [setIntegral_union hCP hP hf.integrableOn hf.integrableOn, hProw] at hle
  exact hle
theorem ae_source_sharp_row_of_caps (S : SelectedHighLowStructure W m)
    (R : S.ReverseRecovery) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (p k : S.I) (hp : R.plateau = {p})
    (hjoin : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood p)
    {γ ell D : ℝ}
    (hatom : ∀ j : S.I, j ≠ k → (∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H) →
      γ + (ell - 2 / 3) * (S.originalAtomMass j +
        μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) ^ 2 ≤ D)
    (hdiffuse : ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}), S.ρ x ∉ S.I →
      γ + (ell - 2 / 3) * (∫ y, 1 - adjacencyKernel W x y ∂μ) ^ 2 ≤ D) :
    ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}),
      γ + (ell - 2 / 3) * (∫ y, 1 - adjacencyKernel W x y ∂μ) ^ 2 ≤ D := by
  let : Countable S.I := S.hI.to_subtype
  have hC : MeasurableSet (S.reverseCompulsorySource {p}) :=
    R.singleton_measurableSet_source p hp
  have hfib (j : S.I) : ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}), S.ρ x = j.val →
      γ + (ell - 2 / 3) * (∫ y, 1 - adjacencyKernel W x y ∂μ) ^ 2 ≤ D := by
    have hjI : MeasurableSet {x | S.ρ x = j.val} := (S.hfibers j.val j.property).1
    rcases S.hfiberClass j.val j.property with hH | hL | hN
    · by_cases hjk : j = k
      · subst hjk
        have hjoin' := (ae_restrict_iff' hjI).mp hjoin
        filter_upwards [ae_restrict_of_ae hjoin', ae_restrict_mem hC] with x hx hxC hxj
        exact absurd (hx hxj).2
          (not_lt_of_ge (S.mem_singleton_compulsorySource_missing p hxC).2)
      · have hrowj := (ae_restrict_iff' hjI).mp (S.ae_missing_row_eq_on_fiber j hW hd hgap)
        filter_upwards [ae_restrict_of_ae hrowj] with x hx hxj
        rw [hx hxj]
        exact hatom j hjk hH
    · have hL' := (ae_restrict_iff' hjI).mp hL
      filter_upwards [ae_restrict_of_ae hL', ae_restrict_mem hC] with x hx hxC hxj
      exact absurd (hx hxj) (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hxC.1)
    · have hN' := (ae_restrict_iff' hjI).mp hN
      filter_upwards [ae_restrict_of_ae hN', ae_restrict_mem hC] with x hx hxC hxj
      exact absurd (hx hxj) (Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hxC.1)
  filter_upwards [ae_all_iff.mpr hfib, hdiffuse] with x hx hdust
  by_cases hxI : S.ρ x ∈ S.I
  · exact hx ⟨S.ρ x, hxI⟩ rfl
  · exact hdust hxI
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem not_middle_unsaturated_joined (S : SelectedHighLowStructure W m)
    (R : S.ReverseRecovery) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0)
    (p k : S.I) (hp : R.plateau = {p}) (hkp : k ≠ p)
    (hsource : 0 < μ (S.reverseCompulsorySource {p}))
    (hpeak : S.IsCommonForwardPeak d c k)
    (hjoin : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood p)
    (hrow : ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}),
      2 * (c - m * d) + m + (-m - 2 / 3) * (∫ y, 1 - adjacencyKernel W x y ∂μ) ^ 2 ≤
        (-1 + 8 * S.originalAtomMass k - (7 + 6 * (-m)) * S.originalAtomMass k ^ 2) / 6) :
    False := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hellI, hγ⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hqgt := hW.middle_unsaturated_q_gt hq hdq hvalue hgap hnull
  have hA310 := S.middle_unsaturated_peak_gt_three_tenths hW ⟨hqgt.le, hq.2.le⟩ hdq hvalue
    hderiv hgap hglobal k hpeak
  have hnot := S.not_saturated_atom_pair_of_saturation_null hW hd hgap hellI.2 hnull k p
  obtain ⟨_, _, hmass, hthird⟩ :
      ¬S.IsSaturatedAtomPair k p ∧ 2 * S.originalAtomMass k ≤ μ.real (S.rootNeighborhood p) ∧
        2 * S.originalAtomMass k + R.height ≤ 1 ∧ S.originalAtomMass k < 1 / 3 := by
    rcases R.middle_e2_joined_peak_caseSplits hW hq hdq hvalue hderiv hgap hglobal
        p k hp hkp hpeak hjoin with hsat | hunsat
    · exact absurd hsat.1 hnot
    · exact hunsat
  have hheight := R.singleton_height_eq_mass_add_source p hp
  have hbudget := R.singleton_source_credit hW hd hgap p hp
  rw [← hheight] at hbudget
  have hc8 : 1 / 8 < c := by
    have h := MiddleE2Parameter.twoHeadValue_gt_eighth hq
    rw [← hvalue] at h
    linarith only [h, hgap]
  have hrows := S.ae_source_row_le R hW hd hgap p hp
  have hC : MeasurableSet (S.reverseCompulsorySource {p}) := R.singleton_measurableSet_source p hp
  have hG : Integrable (fun z : Ω × Ω => adjacencyKernel W z.1 z.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  set C := S.reverseCompulsorySource {p} with hCdef
  set A := S.originalAtomMass k with hAdef
  set γ := 2 * (c - m * d) + m with hγdef
  set ell := -m with hell_def
  set t := R.height with htdef
  set b := S.originalAtomMass p with hbdef
  set s := μ.real C with hsdef
  set GSS := ∫ z in C ×ˢ C, adjacencyKernel W z.1 z.2 ∂μ.prod μ with hGSSdef
  set MSS := ∫ z in C ×ˢ C, shiftedKernel W m z.1 z.2 ∂μ.prod μ with hMSSdef
  set r : Ω → ℝ := fun x => ∫ y, 1 - adjacencyKernel W x y ∂μ with hrdef
  have hneg : ell = LowerE2Scalar.multiplier q := by rw [hell_def, hm]; ring
  have hMSS : 0 ≤ MSS :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hW.moment_mem.mono (fun _ hz => hz.1)))
  have hGSS0 : 0 ≤ GSS :=
    integral_nonneg_of_ae (ae_restrict_of_ae
      (Eventually.of_forall (fun z => (adjacency_moment_mem W z).1)))
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hs0 : 0 ≤ s := measureReal_nonneg
  have hell0 : 0 < ell := by linarith only [hellI.1]
  have hellthird : 2 / 3 < ell := by
    rw [hneg]
    unfold LowerE2Scalar.multiplier
    rw [lt_div_iff₀ (by linarith only [hq.1])]
    linarith only [hq.2]
  have ht0 : 0 ≤ t := by rw [hheight]; exact add_nonneg hb0 hs0
  have htthird := height_gt_third hbudget hMSS (mul_nonneg hell0.le hGSS0) ht0 hc8
  obtain ⟨x0, _, hx0row, hx0cap⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show μ C ≠ 0 from hsource.ne') (hrows.and hrow)
  have hr0 (x : Ω) : 0 ≤ r x := integral_nonneg (fun y =>
    sub_nonneg.mpr (adjacency_moment_mem W (x, y)).2)
  set D := (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 with hDdef
  have hD0 : 0 ≤ (D - γ) / (ell - 2 / 3) := by
    apply div_nonneg _ (by linarith only [hellthird])
    nlinarith only [hx0cap, mul_nonneg (show 0 ≤ ell - 2 / 3 by linarith only [hellthird])
      (sq_nonneg (r x0))]
  set T := Real.sqrt ((D - γ) / (ell - 2 / 3)) with hTdef
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hTsq : T ^ 2 = (D - γ) / (ell - 2 / 3) := Real.sq_sqrt hD0
  have hrT (x : Ω) (hx : γ + (ell - 2 / 3) * r x ^ 2 ≤ D) : r x ≤ T := by
    apply (le_abs_self (r x)).trans
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ (by linarith only [hellthird])]
    linarith only [hx]
  have hcapT : (LowerE2Scalar.multiplier q - 2 / 3) * T ^ 2 ≤
      (-1 + 8 * A - (7 + 6 * LowerE2Scalar.multiplier q) * A ^ 2) / 6 - γ := by
    rw [← hneg, hTsq, mul_div_cancel₀ _ (by linarith only [hellthird])]
  obtain ⟨hTthird, _, hcost⟩ := MiddleUnsaturatedJoinedScalar.joined_cost_lt
    ⟨hqgt.le, hq.2.le⟩ ⟨hA310.le, hthird.le⟩ hγ hT0 hcapT
  have hbT : b ≤ T := by
    have hin : 0 ≤ ∫ y in C, 1 - adjacencyKernel W x0 y ∂μ :=
      setIntegral_nonneg hC (fun y _ => sub_nonneg.mpr (adjacency_moment_mem W (x0, y)).2)
    linarith only [hx0row, hrT x0 hx0cap, hin]
  have hmissing : (∫ z in C ×ˢ C, 1 - adjacencyKernel W z.1 z.2 ∂μ.prod μ) ≤ s * (T - b) := by
    have hint : IntegrableOn (fun z : Ω × Ω => 1 - adjacencyKernel W z.1 z.2) (C ×ˢ C)
        (μ.prod μ) := ((integrable_const 1).sub hG).integrableOn
    have hint' : Integrable (fun z : Ω × Ω => 1 - adjacencyKernel W z.1 z.2)
        ((μ.restrict C).prod (μ.restrict C)) := by
      rw [Measure.prod_restrict]
      exact hint
    rw [setIntegral_prod _ hint]
    have hinner : ∀ᵐ x ∂μ.restrict C, (∫ y in C, 1 - adjacencyKernel W x y ∂μ) ≤ T - b := by
      filter_upwards [hrows, hrow] with x hx hcap
      linarith only [hx, hrT x hcap]
    have hmono := setIntegral_mono_ae_restrict hint'.integral_prod_left
      (integrable_const (T - b)).integrableOn hinner
    rw [setIntegral_const, smul_eq_mul] at hmono
    exact hmono
  have hsplit : (∫ z in C ×ˢ C, 1 - adjacencyKernel W z.1 z.2 ∂μ.prod μ) = s ^ 2 - GSS := by
    rw [integral_sub (integrable_const 1).integrableOn hG.integrableOn, setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, sq]
  rw [hsplit] at hmissing
  have hGSS := source_edge_lower hheight hmissing
  have hfinal := hcost t htthird.le (by linarith only [hmass])
  rw [← hneg] at hfinal
  exact joined_budget_false hbudget hMSS hell0 hheight hbT
    (by linarith only [hTthird, htthird]) hGSS hfinal hc8
theorem exists_middle_unsaturated_source_peak (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0)
    (hcap : ∀ (R : S.ReverseRecovery) (p k : S.I), R.plateau = {p} →
      S.IsCommonForwardPeak d c k →
        ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}),
          2 * (c - m * d) + m + (-m - 2 / 3) * (∫ y, 1 - adjacencyKernel W x y ∂μ) ^ 2 ≤
            (-1 + 8 * S.originalAtomMass k - (7 + 6 * (-m)) * S.originalAtomMass k ^ 2) / 6) :
    m = -LowerE2Scalar.multiplier q ∧ 187 / 1000 < q ∧ 3 * c ≤ d ∧
      ∃ (R : S.ReverseRecovery) (p k : S.I), R.plateau = {p} ∧
        0 < μ (S.reverseCompulsorySource {p}) ∧ k ≠ p ∧
        S.IsCommonForwardPeak d c k ∧ 3 / 10 < S.originalAtomMass k ∧
        (∀ j : S.I, j ≠ k → S.originalAtomMass j < S.originalAtomMass k) ∧
        (2 * (c - m * d) + m + (-m) * (∑' j, (S.originalAtomMass j) ^ 2) ≤
          2 * (S.originalAtomMass k) ^ 2) ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.reverseCompulsorySource {p}) ∧
        ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
          adjacencyKernel W z.1 z.2 = if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1 := by
  obtain ⟨hm, hqgt, hcount, _, R, p, k, hp, hsource, hkp, hpeak, hA, hlargest, hreserve,
    hloc⟩ := S.exists_middle_unsaturated_entry hW hq hdq hvalue hderiv hgap hglobal hnull
  refine ⟨hm, hqgt, hcount, R, p, k, hp, hsource, hkp, hpeak, hA, hlargest, hreserve, ?_⟩
  rcases hloc with hsrc | hjoined
  · exact hsrc
  · exact (S.not_middle_unsaturated_joined R hW hq hdq hvalue hderiv hgap hglobal hnull
      p k hp hkp hsource hpeak hjoined.1 (hcap R p k hp hpeak)).elim
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end

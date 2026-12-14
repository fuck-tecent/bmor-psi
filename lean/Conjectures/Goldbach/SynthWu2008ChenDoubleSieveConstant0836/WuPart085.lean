import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart084

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: Wu04HighCoupledSupport

namespace Wu04HighCoupledSupport

open Wu2008DoubleSieve Set MeasureTheory

open SecondFunctionalJointTail SecondFunctionalGeometricMass

open scoped BigOperators

noncomputable section

theorem legal20_lower {a2 a b phi : ℝ} {t : Fin 5 → ℝ}
    (ht : t ∈ HighNonunitLegal.D20 a2 a b phi) : a2 + 5*a ≤ phi := by
  have h2 := ht.1.2.2.2.1 (show (1 : Fin 5) ≤ 2 by decide)
  have h3 := ht.1.2.2.2.1 (show (1 : Fin 5) ≤ 3 by decide)
  have h4 := ht.1.2.2.2.1 (show (1 : Fin 5) ≤ 4 by decide)
  have hl := ht.2
  change (∑ i, t i) + t 3 ≤ phi at hl
  rw [sum_five] at hl
  linarith [ht.1.1, ht.1.2.2.1]

theorem legal21_lower {a b phi : ℝ} {t : Fin 6 → ℝ}
    (ht : t ∈ HighNonunitLegal.D21 a b phi) : 7*a ≤ phi := by
  have hs : 6*a ≤ ∑ i, t i := by
    calc
      6*a = ∑ _i : Fin 6, a := by simp
      _ ≤ ∑ i, t i := Finset.sum_le_sum fun i _ =>
        ht.1.1.trans (ht.1.2.1 (Fin.zero_le i))
  have hj := ht.1.1.trans (ht.1.2.1 (Fin.zero_le (4 : Fin 6)))
  have hl := ht.2
  change (∑ i, t i) + t 4 ≤ phi at hl
  linarith

theorem K20_zero_below {a2 a b phi : ℝ} (hphi : phi < a2 + 5*a) :
    HighNonunitLegal.K20 a2 a b phi = 0 := by
  have he : HighNonunitLegal.D20 a2 a b phi = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact (not_le_of_gt hphi) (legal20_lower ht)
  simp [HighNonunitLegal.K20, he]

theorem K21_zero_below {a b phi : ℝ} (hphi : phi < 7*a) :
    HighNonunitLegal.K21 a b phi = 0 := by
  have he : HighNonunitLegal.D21 a b phi = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact (not_le_of_gt hphi) (legal21_lower ht)
  simp [HighNonunitLegal.K21, he]

theorem J21_zero_below {a b phi : ℝ} (hphi : phi < 6*a) :
    HighUnit.J21 a b phi = 0 := by
  have he (t : Fin 5 → ℝ) : HighUnit.section21 a b phi t = 0 := by
    apply ite_eq_right
    intro ht
    exact (not_le_of_gt hphi) (unit21_support ht).1
  simp only [HighUnit.J21, he, integral_zero]

theorem selected_log_cap {n : ℕ} (j : Fin n) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    selectedOrderedMass j a b ≤ Real.log (b/a)^n / ((n.factorial : ℝ)*a) := by
  have h : selectedOrderedMass j a b ≤ (1/a)*pureOrderedMass n a b := by
    unfold selectedOrderedMass geometricMass pureOrderedMass
    rw [← integral_const_mul]
    apply setIntegral_mono_on (SelectedFibres.selected_integrable j ha)
      ((SelectedFibres.pure_integrable n ha).const_mul (1/a))
      (SelectedFibres.orderedDomain_measurable n a b)
    intro t ht
    have hd : 0 ≤ continuousDensity t := Finset.prod_nonneg fun i _ =>
      div_nonneg zero_le_one (ha.trans_le (ht.1 i).1).le
    have hi := one_div_le_one_div_of_le ha (ht.1 j).1
    unfold geometricWeight
    simpa only [div_eq_mul_inv, one_div, mul_comm, one_mul, mul_one] using
      mul_le_mul_of_nonneg_right hi hd
  rw [OrderedPure.pureOrderedMass_eq_log n ha hab] at h
  convert h using 1
  ring

noncomputable def U20 (p : SecondFunctionalParameters) : ℝ :=
  HighUnitSource.unitLogCap20 (1/p.kappa2) (1/p.kappa3) (1/p.s)

noncomputable def U21 (p : SecondFunctionalParameters) : ℝ :=
  HighUnitSource.unitLogCap21 (1/p.kappa3) (1/p.s)

noncomputable def L (p : SecondFunctionalParameters) : ℝ :=
  Real.log ((1/p.s)/(1/p.kappa3))

noncomputable def highKernel (p : SecondFunctionalParameters) (phi : ℝ) : ℝ :=
  HighUnit.J20 (1/p.kappa2) (1/p.kappa3) (1/p.s) phi +
  HighUnit.J21 (1/p.kappa3) (1/p.s) phi +
  HighNonunitLegal.K20 (1/p.kappa2) (1/p.kappa3) (1/p.s) phi +
  HighNonunitLegal.K21 (1/p.kappa3) (1/p.s) phi

theorem nonunit_log_caps (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (phi : ℝ) :
    HighNonunitLegal.K20 (1/p.kappa2) (1/p.kappa3) (1/p.s) phi ≤ U20 p * L p ∧
    HighNonunitLegal.K21 (1/p.kappa3) (1/p.s) phi ≤ U21 p * L p := by
  obtain ⟨ha, haa, hab, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have ha0 : 0 < 1/p.kappa3 := by linarith
  have hlow : 0 ≤ Real.log ((1/p.kappa3)/(1/p.kappa2)) :=
    Real.log_nonneg ((one_le_div (by linarith : 0 < 1/p.kappa2)).2 haa)
  have h20 := selected_log_cap (2 : Fin 4) ha0 hab
  have h21 := selected_log_cap (4 : Fin 6) ha0 hab
  have hm20 := SecondFunctionalFourSevenths.high20_mass_bound p hp hs phi
  have hm21 := SecondFunctionalFourSevenths.high21_mass_bound p hp hs phi
  rw [OriginalBlocks.highMass20_blocks p hp hs] at hm20
  rw [OriginalBlocks.highMass21_blocks p] at hm21
  constructor
  · calc
      _ ≤ Real.log ((1/p.kappa3)/(1/p.kappa2)) *
        (Real.log ((1/p.s)/(1/p.kappa3))^4 / ((4 : ℕ).factorial * (1/p.kappa3))) :=
          hm20.trans (mul_le_mul_of_nonneg_left h20 hlow)
      _ = _ := by norm_num [U20, L, HighUnitSource.unitLogCap20]; ring
  · calc
      _ ≤ Real.log ((1/p.s)/(1/p.kappa3))^6 / ((6 : ℕ).factorial * (1/p.kappa3)) :=
        hm21.trans h21
      _ = _ := by norm_num [U21, L, HighUnitSource.unitLogCap21]; ring

def Separated (p : SecondFunctionalParameters) : Prop :=
  1/p.kappa3 + 4*(1/p.s) ≤ 1/p.kappa2 + 5*(1/p.kappa3) ∧
  6*(1/p.s) ≤ 7*(1/p.kappa3)

theorem high_coupled_cap (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (hsep : Separated p) (phi : ℝ) :
    highKernel p phi ≤ max (U20 p) (U20 p * L p + max (U21 p) (U21 p * L p)) := by
  obtain ⟨ha, haa, hab, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have hu20 : HighUnit.J20 (1/p.kappa2) (1/p.kappa3) (1/p.s) phi ≤ U20 p :=
    HighUnit.J20_log_cap ha haa hab hb phi
  have hu21 : HighUnit.J21 (1/p.kappa3) (1/p.s) phi ≤ U21 p :=
    HighUnit.J21_log_cap (ha.trans haa) hab hb phi
  obtain ⟨hn20,hn21⟩ := nonunit_log_caps p hp hs phi
  by_cases hfirst : phi < 1/p.kappa2 + 5*(1/p.kappa3)
  · have h20 := K20_zero_below (b := 1/p.s) hfirst
    have h21 := K21_zero_below (b := 1/p.s)
      (show phi < 7*(1/p.kappa3) by linarith)
    have hj21 := J21_zero_below (b := 1/p.s)
      (show phi < 6*(1/p.kappa3) by linarith)
    unfold highKernel
    rw [h20, h21, hj21, add_zero, add_zero, add_zero]
    exact hu20.trans (le_max_left _ _)
  · have hj20 := J20_zero_of_ge ha hb (hsep.1.trans (le_of_not_gt hfirst))
    by_cases hsecond : phi < 7*(1/p.kappa3)
    · have h21 := K21_zero_below (b := 1/p.s) hsecond
      have hh := add_le_add hn20 hu21
      have hm := le_max_left (U21 p) (U21 p * L p)
      have ho := le_max_right (U20 p) (U20 p * L p + max (U21 p) (U21 p * L p))
      unfold highKernel
      rw [hj20, h21]
      linarith only [hh, hm, ho]
    · have hj21 := J21_zero_of_ge (ha.trans haa) hb
        (hsep.2.trans (le_of_not_gt hsecond))
      have hh := add_le_add hn20 hn21
      have hm := le_max_right (U21 p) (U21 p * L p)
      have ho := le_max_right (U20 p) (U20 p * L p + max (U21 p) (U21 p * L p))
      unfold highKernel
      rw [hj20, hj21]
      linarith only [hh, hm, ho]

end

end Wu04HighCoupledSupport

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairTheta

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem fifthPair_cell_theta_lower {N : ℕ} {δ a b c d : ℝ}
    (hN : 4 ≤ N)
    (hbd : b + d < truncatedSixthLowerC δ) :
    (4 * logarithmicIntegral N * wuSingularSeries N /
      ((truncatedSixthLowerC δ - a - c) * log N)) *
      (∑ p ∈ truncatedSixthClosurePairs N a b c d, 1 / ((p.1 : ℝ) * p.2)) ≤
    ∑ p ∈ truncatedSixthClosurePairs N a b c d, truncatedSixthLowerClassicalTheta N δ p := by
  have hN1 : 1 < N := by omega
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hli : 0 ≤ logarithmicIntegral N :=
    (show (0 : ℝ) ≤ N / (2 * log N) by positivity).trans (box_trueLi_lower hN)
  have hC := wuSingularSeries_pos N (by omega)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  have hp' := mem_primeWindow.mp hp1
  have hq' := mem_primeWindow.mp hp2
  have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast hp'.1.pos
  have hq0 : (0 : ℝ) < p.2 := by exact_mod_cast hq'.1.pos
  have he0 : 0 < p.1 * p.2 := mul_pos hp'.1.pos hq'.1.pos
  have heR : (0 : ℝ) < (p.1 * p.2 : ℕ) := by exact_mod_cast he0
  have hlo : (N : ℝ) ^ (a + c) ≤ (p.1 * p.2 : ℕ) := by
    rw [Nat.cast_mul, rpow_add hN0]
    exact mul_le_mul hp'.2.2.1 hq'.2.2.1 (rpow_nonneg hN0.le _) hp0.le
  have hup : (p.1 * p.2 : ℕ) < (N : ℝ) ^ truncatedSixthLowerC δ := by
    have hprod : (p.1 * p.2 : ℕ) ≤ (N : ℝ) ^ (b + d) := by
      rw [Nat.cast_mul, rpow_add hN0]
      exact mul_le_mul hp'.2.2.2.le hq'.2.2.2.le hq0.le (rpow_nonneg hN0.le _)
    apply hprod.trans_lt (rpow_lt_rpow_of_exponent_lt hNR ?_)
    exact hbd
  have hlpos : 0 < log ((N : ℝ) ^ truncatedSixthLowerC δ / (p.1 * p.2 : ℕ)) :=
    log_pos ((one_lt_div heR).mpr hup)
  have hlup : log ((N : ℝ) ^ truncatedSixthLowerC δ / (p.1 * p.2 : ℕ)) ≤
      (truncatedSixthLowerC δ - a - c) * log N := by
    have hlogprod := log_le_log (rpow_pos_of_pos hN0 _) hlo
    rw [log_rpow hN0] at hlogprod
    rw [log_div (rpow_pos_of_pos hN0 _).ne' heR.ne', log_rpow hN0]
    nlinarith
  have htpos : (0 : ℝ) < Nat.totient (p.1 * p.2) := by exact_mod_cast Nat.totient_pos.mpr he0
  have htot : (Nat.totient (p.1 * p.2) : ℝ) ≤ (p.1 * p.2 : ℕ) := by
    exact_mod_cast Nat.totient_le (p.1 * p.2)
  calc
    _ = 4 * logarithmicIntegral N * wuSingularSeries N /
      ((p.1 * p.2 : ℕ) * ((truncatedSixthLowerC δ - a - c) * log N)) := by
        push_cast
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ ≤ _ := by
      unfold truncatedSixthLowerClassicalTheta
      gcongr

theorem fifthPair_cell_theta_sharp {δ a b c d ε : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha0 : 0 < a) (hc0 : 0 < c)
    (hbd : b + d < truncatedSixthLowerC δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (truncatedSixthMassRectangleCoefficient δ a b c d - ε) * truncatedSixthMassScale N ≤
        ∑ p ∈ truncatedSixthClosurePairs N a b c d, truncatedSixthLowerClassicalTheta N δ p := by
  have hL1 := log_nonneg ((one_le_div ha0).mpr hab)
  have hL2 := log_nonneg ((one_le_div hc0).mpr hcd)
  have hD : 0 < truncatedSixthLowerC δ - a - c := by
    linarith
  let K := truncatedSixthMassRectangleCoefficient δ a b c d
  have hK : 0 ≤ K := by dsimp [K, truncatedSixthMassRectangleCoefficient]; positivity
  let τ := ε / (4 * (K + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτeq : τ * (4 * (K + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hKτ : K * τ < ε / 2 := by nlinarith
  have hrat : K - ε / 2 < K / (1 + τ) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1 + τ)).mpr
    nlinarith
  obtain ⟨T, hT4, hli⟩ := omega3X_trueLi_sharp_lower hτ
  have hmass := (truncatedSixthMass_rectangle_tendsto ha0 hab hc0 hcd).const_mul
    (4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)))
  have hlimit : 4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) *
      (log (b / a) * log (d / c)) = K / (1 + τ) := by
    dsimp [K, truncatedSixthMassRectangleCoefficient]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hlimit] at hmass
  filter_upwards [hmass.eventually (lt_mem_nhds (show K - ε < K / (1 + τ) by linarith)),
    eventually_ge_atTop T] with N hm hN
  have hN4 := hT4.trans hN
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N (by omega)
  let P := ∑ p ∈ truncatedSixthClosurePairs N a b c d, 1 / ((p.1 : ℝ) * p.2)
  have hP : 0 ≤ P := sum_nonneg (fun _ _ => by positivity)
  have hscale : 0 ≤ truncatedSixthMassScale N := by unfold truncatedSixthMassScale; positivity
  change K - ε < 4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) * P at hm
  calc
    _ ≤ (4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) * P) * truncatedSixthMassScale N :=
      mul_le_mul_of_nonneg_right hm.le hscale
    _ = (4 * wuSingularSeries N / ((1 + τ) * (truncatedSixthLowerC δ - a - c) * log N) * P) *
        ((N : ℝ) / log N) := by
      dsimp [truncatedSixthMassScale]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (4 * wuSingularSeries N / ((1 + τ) * (truncatedSixthLowerC δ - a - c) * log N) * P) *
        ((1 + τ) * logarithmicIntegral N) :=
      mul_le_mul_of_nonneg_left (hli N hN) (by positivity)
    _ = (4 * logarithmicIntegral N * wuSingularSeries N /
        ((truncatedSixthLowerC δ - a - c) * log N)) * P := by field_simp
    _ ≤ _ := fifthPair_cell_theta_lower hN4 hbd

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairCell

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def fifthPairInner (n : ℕ) : Finset (ℕ × ℕ) :=
  (truncatedSixthClosureCells n).filter (fun j =>
    truncatedSixthLowerAlpha ≤ truncatedSixthClosureLo n j.1 ∧
    truncatedSixthClosureHi n j.1 ≤ truncatedSixthClosureLo n j.2 ∧
    truncatedSixthClosureHi n j.2 ≤ truncatedSixthLowerBeta)

theorem fifthPair_inner_geometry {n : ℕ} {j : ℕ × ℕ} (hj : j ∈ fifthPairInner n) :
    truncatedSixthLowerAlpha ≤ truncatedSixthClosureLo n j.1 ∧
    truncatedSixthClosureHi n j.1 ≤ truncatedSixthClosureLo n j.2 ∧
    truncatedSixthClosureHi n j.2 ≤ truncatedSixthLowerBeta := (mem_filter.mp hj).2

theorem fifthPair_inner_level {δ : ℝ} {n : ℕ} {j : ℕ × ℕ}
    (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000) (hj : j ∈ fifthPairInner n) :
    truncatedSixthClosureHi n j.1 + truncatedSixthClosureHi n j.2 <
      truncatedSixthLowerC δ := by
  have hg := fifthPair_inner_geometry hj
  have h1 := (truncatedSixthClosure_lo_lt_hi n j.1).le
  have h2 := (truncatedSixthClosure_lo_lt_hi n j.2).le
  have hb := fifthPair_triangle_bounds hδ hδhi (hg.1.trans h1)
    (hg.2.1.trans h2) hg.2.2
  linarith [hb.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]

theorem fifthPair_theta_nonneg {N : ℕ} {δ : ℝ} {p : ℕ × ℕ}
    (hN : 4 ≤ N) (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000)
    (hp : p ∈ fifthPairLabels N) :
    0 ≤ truncatedSixthLowerClassicalTheta N δ p := by
  have hs := fifthPair_prime_s_bounds (by omega) hδ hδhi hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log ((N : ℝ) ^ truncatedSixthLowerAlpha) := by
    rw [log_rpow hN0]
    exact mul_pos truncatedSixthLower_parameters.1
      (log_pos (by exact_mod_cast (show 1 < N by omega)))
  have hl : 0 ≤ log ((N : ℝ) ^ truncatedSixthLowerC δ / (p.1 * p.2 : ℕ)) := by
    have h := (le_div_iff₀ hlog).mp hs.1
    linarith
  have hC := wuSingularSeries_pos N (by omega)
  have hli : 0 ≤ logarithmicIntegral N :=
    (show (0 : ℝ) ≤ N / (2 * log N) by positivity).trans (box_trueLi_lower hN)
  unfold truncatedSixthLowerClassicalTheta
  positivity

theorem fifthPair_cell_weight_le {N n : ℕ} {δ : ℝ} {j p : ℕ × ℕ}
    (hN : 1 < N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000)
    (hj : j ∈ fifthPairInner n)
    (hp : p ∈ truncatedSixthClosurePairs N
      (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
      (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)) :
    truncatedSixthClosureWeight false δ n j ≤ wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p) := by
  have hg := fifthPair_inner_geometry hj
  have hsub := fifthPair_cell_subset hN hg.1 hg.2.1 hg.2.2 hp
  have hs := fifthPair_prime_s_bounds hN hδ.le hδhi hsub
  have hx := truncatedSixthLower_coordinate_window hN (mem_product.mp hp).1
  have hy := truncatedSixthLower_coordinate_window hN (mem_product.mp hp).2
  have hslow := truncatedSixthClosure_s_order (δ := δ) (show
      (log (p.1 : ℝ) / log N, log (p.2 : ℝ) / log N) ≤ truncatedSixthClosureUpper n j from
      ⟨hx.2.le, hy.2.le⟩)
  have hshi := truncatedSixthClosure_s_order (δ := δ) (show truncatedSixthClosureLower n j ≤
      (log (p.1 : ℝ) / log N, log (p.2 : ℝ) / log N) from ⟨hx.1, hy.1⟩)
  rw [← fifthPair_prime_s_eq hN hsub] at hslow hshi
  have h := truncatedSixthClosure_inf_le
    (fun t => (truncatedSixthClosure_coefficient_bounds hδ (by linarith) false t).1) ⟨hslow, hshi⟩
  change truncatedSixthClosureWeight false δ n j ≤
    truncatedSixthClosureCoefficient false δ (truncatedSixthLowerPrimeS N δ p) at h
  simpa only [truncatedSixthClosureCoefficient, Bool.false_eq_true, ite_false,
    truncatedSixthMass_clip_eq hs] using h

theorem fifthPair_cell_count {δ η ε : ℝ} {n : ℕ} {j : ℕ × ℕ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε)
    (hj : j ∈ fifthPairInner n) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (max 0 (truncatedSixthClosureWeight false δ n j - 15 * η) *
        truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N ≤
      truncatedSixthClosureCount N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2) := by
  let L := truncatedSixthClosureWeight false δ n j - 15 * η
  by_cases hL : L ≤ 0
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN _
    rw [max_eq_left hL, zero_mul, zero_sub]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
      (truncatedSixthClosure_scale_nonneg hN)).trans (truncatedSixthClosure_count_nonneg _ _ _ _ _)
  · have hL0 : 0 < L := lt_of_not_ge hL
    have hg := fifthPair_inner_geometry hj
    obtain ⟨T, hT, hclass⟩ :=
      fifthPair_normalized_masked_relative hδ hδhi hη hηhi (half_pos hε)
    filter_upwards [eventually_ge_atTop T,
      fifthPair_cell_theta_sharp
        (truncatedSixthClosure_lo_lt_hi n j.1).le (truncatedSixthClosure_lo_lt_hi n j.2).le
        (truncatedSixthLower_parameters.1.trans_le hg.1)
        (truncatedSixthLower_parameters.1.trans_le
          (hg.1.trans ((truncatedSixthClosure_lo_lt_hi _ _).le.trans hg.2.1)))
        (fifthPair_inner_level hδ.le hδhi hj)
        (show 0 < ε / (2 * L) by positivity)] with N hN hmass he
    have hN4 := hT.trans hN
    let S := truncatedSixthClosurePairs N
      (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
      (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)
    have hS : S ⊆ fifthPairLabels N :=
      fifthPair_cell_subset (by omega) hg.1 hg.2.1 hg.2.2
    have hmain : L * (∑ p ∈ S, truncatedSixthLowerClassicalTheta N δ p) ≤
        truncatedSixthLowerNormalizedMain N δ η S := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (fifthPair_cell_weight_le (by omega) hδ hδhi hj hp) _)
        (fifthPair_theta_nonneg hN4 hδ.le hδhi (hS hp))
    have hact := hclass N hN he S hS
    have hm := mul_le_mul_of_nonneg_left hmass hL0.le
    have heq : L * ((truncatedSixthClosureRcoef δ n j - ε / (2 * L)) * truncatedSixthMassScale N) =
        (L * truncatedSixthClosureRcoef δ n j - ε / 2) * truncatedSixthMassScale N := by field_simp
    change L * ((truncatedSixthClosureRcoef δ n j - ε / (2 * L)) * truncatedSixthMassScale N) ≤ _ at hm
    rw [heq] at hm
    have hact' : truncatedSixthLowerNormalizedMain N δ η S -
        ε / 2 * truncatedSixthMassScale N ≤ truncatedSixthClosureCount N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2) := by
      simpa only [truncatedSixthMassScale, truncatedSixthClosureCount, S, mul_div_assoc, mul_assoc] using hact
    rw [max_eq_right hL0.le]
    change (L * truncatedSixthClosureRcoef δ n j - ε) * truncatedSixthMassScale N ≤ _
    linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairFamily

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def fifthPairCellSum (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ fifthPairInner n, truncatedSixthClosureWeight false δ n j * truncatedSixthClosureRcoef δ n j

noncomputable def fifthPairPerturbedSum (δ η : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ fifthPairInner n,
    max 0 (truncatedSixthClosureWeight false δ n j - 15 * η) * truncatedSixthClosureRcoef δ n j

noncomputable def fifthPairTotalR (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ fifthPairInner n, truncatedSixthClosureRcoef δ n j

theorem fifthPair_rcoef_nonneg {δ : ℝ} {n : ℕ} {j : ℕ × ℕ}
    (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000) (hj : j ∈ fifthPairInner n) :
    0 ≤ truncatedSixthClosureRcoef δ n j := by
  have hg := fifthPair_inner_geometry hj
  have hα := truncatedSixthLower_parameters.1
  have ha := hα.trans_le hg.1
  have hab := (truncatedSixthClosure_lo_lt_hi n j.1).le
  have hcd := (truncatedSixthClosure_lo_lt_hi n j.2).le
  have hc := ha.trans_le (hab.trans hg.2.1)
  have hden : 0 < truncatedSixthLowerC δ - truncatedSixthClosureLo n j.1 -
      truncatedSixthClosureLo n j.2 := by linarith [fifthPair_inner_level hδ hδhi hj]
  have hlog1 := log_nonneg ((one_le_div ha).mpr hab)
  have hlog2 := log_nonneg ((one_le_div hc).mpr hcd)
  unfold truncatedSixthClosureRcoef truncatedSixthMassRectangleCoefficient
  positivity

theorem fifthPair_perturbation {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000)
    (η : ℝ) (n : ℕ) :
    fifthPairCellSum δ n - 15 * η * fifthPairTotalR δ n ≤ fifthPairPerturbedSum δ η n := by
  unfold fifthPairCellSum fifthPairTotalR fifthPairPerturbedSum
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have h := mul_le_mul_of_nonneg_right
    (le_max_right 0 (truncatedSixthClosureWeight false δ n j - 15 * η))
    (fifthPair_rcoef_nonneg hδ hδhi hj)
  simpa only [sub_mul] using h

theorem fifthPair_family_counts_le {N n : ℕ} (hN : 1 < N) :
    (∑ j ∈ fifthPairInner n, truncatedSixthClosureCount N
      (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
      (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)) ≤
    (fifthPairCount N : ℝ) := by
  let P := fun j : ℕ × ℕ => truncatedSixthClosurePairs N
    (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
    (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)
  have hsub : (fifthPairInner n).biUnion P ⊆ fifthPairLabels N := by
    intro p hp
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hp
    have hg := fifthPair_inner_geometry hj
    exact fifthPair_cell_subset hN hg.1 hg.2.1 hg.2.2 hp
  have hdisj : Set.PairwiseDisjoint (fifthPairInner n : Set (ℕ × ℕ)) P := by
    intro j _ k _ hjk
    exact truncatedSixthClosure_grid_pairs_disjoint hN hjk
  rw [fifthPair_count_eq]
  calc
    _ = ∑ p ∈ (fifthPairInner n).biUnion P,
        (sieveCount N (p.1 * p.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) :=
      (sum_biUnion hdisj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by
      exact_mod_cast (show (0 : ℤ) ≤ sieveCount N _ N _ from Int.natCast_nonneg _))

theorem fifthPair_family_count {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε)
    (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (fifthPairPerturbedSum δ η n - ε) * truncatedSixthMassScale N ≤ (fifthPairCount N : ℝ) := by
  let C : ℝ := (fifthPairInner n).card
  let e := ε / (C + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hclass := (eventually_all_finset (fifthPairInner n)).mpr
    (fun j hj => fifthPair_cell_count hδ hδhi hη hηhi he hj)
  filter_upwards [hclass, eventually_ge_atTop (4 : ℕ)] with N hclass hN hEven
  have h1 := sum_le_sum (fun j hj => hclass j hj hEven)
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at h1
  have hmain := h1.trans (fifthPair_family_counts_le (by omega))
  have hbudget : C * e ≤ ε := by
    dsimp [e]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < C + 1)]
    nlinarith
  have hpaid := mul_le_mul_of_nonneg_right hbudget (truncatedSixthClosure_scale_nonneg hN)
  change (_ - C * e) * truncatedSixthMassScale N ≤ _ at hmain
  unfold fifthPairPerturbedSum
  nlinarith

theorem fifthPair_unperturbed_family_count {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hε : 0 < ε) (n : ℕ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthPairCellSum δ n - ε) * truncatedSixthMassScale N ≤ (fifthPairCount N : ℝ) := by
  have hR : 0 ≤ fifthPairTotalR δ n :=
    sum_nonneg (fun _ hj => fifthPair_rcoef_nonneg hδ.le hδhi hj)
  let η := min 1 (ε / (30 * (fifthPairTotalR δ n + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηhi : η ≤ 1 := min_le_left _ _
  have hηcost : 15 * η * fifthPairTotalR δ n ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 30 * (fifthPairTotalR δ n + 1))).mp
      (min_le_right 1 (ε / (30 * (fifthPairTotalR δ n + 1))))
    change η * (30 * (fifthPairTotalR δ n + 1)) ≤ ε at h
    nlinarith
  have hmain := fifthPair_family_count hδ hδhi hη hηhi (half_pos hε) n
  obtain ⟨T, hT⟩ := eventually_atTop.mp hmain
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he
  have hN4 := (le_max_left 4 T).trans hN
  apply le_trans (mul_le_mul_of_nonneg_right
    (show fifthPairCellSum δ n - ε ≤ fifthPairPerturbedSum δ η n - ε / 2 by
      linarith [fifthPair_perturbation hδ.le hδhi η n]) (truncatedSixthClosure_scale_nonneg hN4))
  exact hT N ((le_max_right 4 T).trans hN) he

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairDCT

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def fifthPairRegion : Set (ℝ × ℝ) :=
  {v | truncatedSixthLowerAlpha ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ truncatedSixthLowerBeta}

noncomputable def fifthPairKernelBound : ℝ :=
  10 / (truncatedSixthLowerAlpha * truncatedSixthLowerAlpha * (2 * truncatedSixthLowerAlpha))

theorem fifthPair_region_bounds {δ : ℝ} {v : ℝ × ℝ}
    (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000) (hv : v ∈ fifthPairRegion) :
    0 < v.1 ∧ 0 < v.2 ∧ 2 * truncatedSixthLowerAlpha ≤ truncatedSixthLowerC δ - v.1 - v.2 ∧
      2 ≤ truncatedSixthLowerS δ v.1 v.2 ∧ truncatedSixthLowerS δ v.1 v.2 ≤ 5 := by
  have h := fifthPair_triangle_bounds hδ hδhi hv.1 hv.2.1 hv.2.2
  refine ⟨h.1, h.2.1, ?_, h.2.2.1, h.2.2.2.1⟩
  exact (le_div_iff₀ truncatedSixthLower_parameters.1).mp h.2.2.1

theorem fifthPair_region_frontier : volume (frontier fifthPairRegion) = 0 := by
  apply Convex.addHaar_frontier
  intro v hv w hw A B hA hB hsum
  change truncatedSixthLowerAlpha ≤ A * v.1 + B * w.1 ∧
    A * v.1 + B * w.1 ≤ A * v.2 + B * w.2 ∧
    A * v.2 + B * w.2 ≤ truncatedSixthLowerBeta
  refine ⟨?_, add_le_add (mul_le_mul_of_nonneg_left hv.2.1 hA)
    (mul_le_mul_of_nonneg_left hw.2.1 hB), ?_⟩
  · have h := add_le_add (mul_le_mul_of_nonneg_left hv.1 hA) (mul_le_mul_of_nonneg_left hw.1 hB)
    simpa only [← add_mul, hsum, one_mul] using h
  · have h := add_le_add (mul_le_mul_of_nonneg_left hv.2.2 hA) (mul_le_mul_of_nonneg_left hw.2.2 hB)
    simpa only [← add_mul, hsum, one_mul] using h

noncomputable def fifthPairDensity (δ : ℝ) (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  truncatedSixthClosureWeight false δ n j /
    (max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).1 *
      max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).2 *
      max (2 * truncatedSixthLowerAlpha)
        (truncatedSixthLowerC δ - (truncatedSixthClosureLower n j).1 -
          (truncatedSixthClosureLower n j).2))

noncomputable def fifthPairStep (δ : ℝ) (n : ℕ) (v : ℝ × ℝ) : ℝ :=
  ∑ j ∈ fifthPairInner n,
    (truncatedSixthClosureCell n j).indicator (fun _ => fifthPairDensity δ n j) v

noncomputable def fifthPairKernel (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ fifthPairRegion then
    truncatedSixthClosureCoefficient false δ (truncatedSixthLowerS δ v.1 v.2) /
      (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) else 0

theorem fifthPair_density_bounds {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (n : ℕ) (j : ℕ × ℕ) :
    0 ≤ fifthPairDensity δ n j ∧
      fifthPairDensity δ n j ≤ fifthPairKernelBound := by
  have hα := truncatedSixthLower_parameters.1
  have hβ := hα
  have hw := truncatedSixthClosure_weight_bounds hδ (by linarith) false n j
  have hx : 0 < max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).1 :=
    hα.trans_le (le_max_left _ _)
  have hy : 0 < max truncatedSixthLowerAlpha (truncatedSixthClosureUpper n j).2 :=
    hβ.trans_le (le_max_left _ _)
  have hz : 0 < max (2 * truncatedSixthLowerAlpha)
      (truncatedSixthLowerC δ - (truncatedSixthClosureLower n j).1 -
        (truncatedSixthClosureLower n j).2) :=
    (mul_pos (by norm_num) hα).trans_le (le_max_left _ _)
  refine ⟨div_nonneg hw.1 (mul_nonneg (mul_nonneg hx.le hy.le) hz.le), ?_⟩
  apply div_le_div₀ (by norm_num : (0 : ℝ) ≤ 10) hw.2 (by positivity)
  exact mul_le_mul (mul_le_mul (le_max_left _ _) (le_max_left _ _) hβ.le hx.le)
    (le_max_left _ _) (by positivity) (mul_nonneg hx.le hy.le)

theorem fifthPair_step_at_cell {δ : ℝ} {n : ℕ}
    {j : ℕ × ℕ} {v : ℝ × ℝ} (hj : j ∈ fifthPairInner n)
    (hv : v ∈ truncatedSixthClosureCell n j) :
    fifthPairStep δ n v = fifthPairDensity δ n j := by
  unfold fifthPairStep
  rw [sum_eq_single j]
  · exact Set.indicator_of_mem hv _
  · intro k _ hkj
    exact Set.indicator_of_notMem (fun hk => hkj (truncatedSixthClosure_cell_unique hk hv)) _
  · exact fun hn => False.elim (hn hj)

theorem fifthPair_step_zero {δ : ℝ} {n : ℕ} {v : ℝ × ℝ}
    (h : ∀ j ∈ fifthPairInner n, v ∉ truncatedSixthClosureCell n j) :
    fifthPairStep δ n v = 0 := by
  exact sum_eq_zero (fun j hj => Set.indicator_of_notMem (h j hj) _)

theorem fifthPair_step_outside {δ : ℝ} {v : ℝ × ℝ}
    (hv : v ∉ fifthPairRegion) (n : ℕ) :
    fifthPairStep δ n v = 0 := by
  apply fifthPair_step_zero
  intro j hj hvj
  have hg := fifthPair_inner_geometry hj
  exact hv ⟨hg.1.trans hvj.1.1,
    hvj.1.2.le.trans (hg.2.1.trans hvj.2.1), hvj.2.2.le.trans hg.2.2⟩

theorem fifthPair_step_measurable (δ : ℝ) (n : ℕ) :
    Measurable (fifthPairStep δ n) := by
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.indicator (truncatedSixthClosure_cell_measurable n j)

theorem fifthPair_step_bound {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (n : ℕ) (v : ℝ × ℝ) :
    ‖fifthPairStep δ n v‖ ≤
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => fifthPairKernelBound) v := by
  have hK : 0 ≤ fifthPairKernelBound := by
    have hα := truncatedSixthLower_parameters.1
    have hβ := hα
    unfold fifthPairKernelBound
    positivity
  by_cases hex : ∃ j ∈ fifthPairInner n, v ∈ truncatedSixthClosureCell n j
  · obtain ⟨j, hj, hv⟩ := hex
    have hunit := truncatedSixthClosure_cell_mem (Finset.mem_filter.mp hj).1 hv
    have hunit' : v ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨hunit.1.1, hunit.1.2.le⟩, ⟨hunit.2.1, hunit.2.2.le⟩⟩
    rw [fifthPair_step_at_cell hj hv, Set.indicator_of_mem
      hunit']
    have hb := fifthPair_density_bounds hδ hδhi n j
    simpa [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  · rw [fifthPair_step_zero (by simpa only [not_exists, not_and] using hex), norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hK) _

theorem fifthPair_density_tendsto {δ : ℝ} {v : ℝ × ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000)
    (hv : v ∈ fifthPairRegion)
    (hc : ContinuousAt (truncatedSixthClosureCoefficient false δ) (truncatedSixthLowerS δ v.1 v.2)) :
    Tendsto (fun n => fifthPairDensity δ n
      (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2))
      atTop (𝓝 (fifthPairKernel δ v)) := by
  let j := fun n => (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2)
  have hr := hv
  have hb := fifthPair_region_bounds hδ.le hδhi hr
  have hx := truncatedSixthClosure_corner_tendsto hb.1.le
  have hy := truncatedSixthClosure_corner_tendsto hb.2.1.le
  have hscont : Continuous (fun v : ℝ × ℝ => truncatedSixthLowerS δ v.1 v.2) := by
    unfold truncatedSixthLowerS
    fun_prop
  have hlo : Tendsto (fun n => truncatedSixthClosureLower n (j n)) atTop (𝓝 v) :=
    hx.1.prodMk_nhds hy.1
  have hup : Tendsto (fun n => truncatedSixthClosureUpper n (j n)) atTop (𝓝 v) :=
    hx.2.prodMk_nhds hy.2
  have hw := truncatedSixthClosure_inf_tendsto
    (fun t => (truncatedSixthClosure_coefficient_bounds hδ (by linarith) false t).1) hc
    (fun n => truncatedSixthClosure_s_order (truncatedSixthClosure_corners_order n (j n)))
    (hscont.continuousAt.tendsto.comp hup) (hscont.continuousAt.tendsto.comp hlo)
  have hd := (((tendsto_const_nhds (x := truncatedSixthLowerAlpha)).max hx.2).mul
    ((tendsto_const_nhds (x := truncatedSixthLowerAlpha)).max hy.2)).mul
    ((tendsto_const_nhds (x := 2 * truncatedSixthLowerAlpha)).max
      (((tendsto_const_nhds (x := truncatedSixthLowerC δ)).sub hx.1).sub hy.1))
  have hde : max truncatedSixthLowerAlpha v.1 * max truncatedSixthLowerAlpha v.2 *
      max (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC δ - v.1 - v.2) =
      v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) := by
    rw [max_eq_right hr.1, max_eq_right (hr.1.trans hr.2.1), max_eq_right hb.2.2.1]
  have hden : v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) ≠ 0 := by
    have hα := truncatedSixthLower_parameters.1
    have hz : 0 < truncatedSixthLowerC δ - v.1 - v.2 := by linarith [hb.2.2.1]
    exact (mul_pos (mul_pos hb.1 hb.2.1) hz).ne'
  have hlim := hw.div hd (by rw [hde]; exact hden)
  change Tendsto (fun n => fifthPairDensity δ n (j n)) atTop
    (𝓝 (truncatedSixthClosureCoefficient false δ (truncatedSixthLowerS δ v.1 v.2) /
      (max truncatedSixthLowerAlpha v.1 * max truncatedSixthLowerAlpha v.2 *
        max (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC δ - v.1 - v.2)))) at hlim
  rw [hde] at hlim
  simpa only [fifthPairKernel, ite_eq_left hv] using hlim

theorem fifthPair_step_tendsto {δ : ℝ} {v : ℝ × ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000)
    (hfront : v ∉ frontier (fifthPairRegion))
    (hc : ContinuousAt (truncatedSixthClosureCoefficient false δ) (truncatedSixthLowerS δ v.1 v.2)) :
    Tendsto (fun n => fifthPairStep δ n v)
      atTop (𝓝 (fifthPairKernel δ v)) := by
  by_cases hv : v ∈ fifthPairRegion
  · have hr := hv
    have hb := fifthPair_region_bounds hδ.le hδhi hr
    have hp := truncatedSixthLower_parameters
    have hx1 : v.1 < 1 := by linarith [hr.2.1, hr.2.2, hp.2.2.1, hp.2.2.2.1]
    have hy1 : v.2 < 1 := by linarith [hr.2.2, hp.2.2.1, hp.2.2.2.1]
    have hin : v ∈ interior (fifthPairRegion) := by
      by_contra h
      exact hfront ⟨subset_closure hv, h⟩
    let j := fun n => (truncatedSixthClosureIndex n v.1, truncatedSixthClosureIndex n v.2)
    have hx := truncatedSixthClosure_corner_tendsto hb.1.le
    have hy := truncatedSixthClosure_corner_tendsto hb.2.1.le
    have hlo : Tendsto (fun n => truncatedSixthClosureLower n (j n)) atTop (𝓝 v) :=
      hx.1.prodMk_nhds hy.1
    have hup : Tendsto (fun n => truncatedSixthClosureUpper n (j n)) atTop (𝓝 v) :=
      hx.2.prodMk_nhds hy.2
    have hmix : Tendsto (fun n => (truncatedSixthClosureHi n (j n).1,
        truncatedSixthClosureLo n (j n).2)) atTop (𝓝 v) := hx.2.prodMk_nhds hy.1
    apply (fifthPair_density_tendsto hδ hδhi hv hc).congr'
    filter_upwards [hlo.eventually (mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset),
      hup.eventually (mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset),
      hmix.eventually (mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset)] with n hnlo hnup hnmix
    apply (fifthPair_step_at_cell ?_ ?_).symm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_range.mpr (truncatedSixthClosure_index_lt n hb.1.le hx1),
          mem_range.mpr (truncatedSixthClosure_index_lt n hb.2.1.le hy1)⟩, hnlo.1, hnmix.2.1, hnup.2.2⟩
    · exact ⟨truncatedSixthClosure_index_bounds n hb.1.le, truncatedSixthClosure_index_bounds n hb.2.1.le⟩
  · simp only [fifthPair_step_outside hv, fifthPairKernel, ite_eq_right hv]
    exact tendsto_const_nhds

theorem fifthPair_integral_tendsto {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) :
    Tendsto (fun n => ∫ v : ℝ × ℝ, fifthPairStep δ n v) atTop
      (𝓝 (∫ v : ℝ × ℝ, fifthPairKernel δ v)) := by
  have hcoeff : ∀ᵐ v : ℝ × ℝ, ContinuousAt (truncatedSixthClosureCoefficient false δ)
      (truncatedSixthLowerS δ v.1 v.2) :=
    Eventually.of_forall (fun _ => truncatedSixthMass_clipped_classical_continuous.continuousAt)
  apply tendsto_integral_of_dominated_convergence
    ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun _ => fifthPairKernelBound))
  · exact fun n => (fifthPair_step_measurable δ n).aestronglyMeasurable
  · exact (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  · exact fun n => Eventually.of_forall (fifthPair_step_bound hδ hδhi n)
  · filter_upwards [hcoeff, compl_mem_ae_iff.mpr (fifthPair_region_frontier)]
      with v hc hf
    exact fifthPair_step_tendsto hδ hδhi hf hc

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairIntegral

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def fifthPairRegular (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  wuLowerCoefficient (truncatedSixthMassClip (truncatedSixthLowerS δ v.1 v.2)) /
    (max truncatedSixthLowerAlpha v.1 * max truncatedSixthLowerAlpha v.2 *
      max (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC δ - v.1 - v.2))

theorem fifthPair_region_compact : IsCompact fifthPairRegion := by
  apply (isCompact_Icc (a := (truncatedSixthLowerAlpha, truncatedSixthLowerAlpha))
    (b := (truncatedSixthLowerBeta, truncatedSixthLowerBeta))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  · intro v hv
    exact ⟨⟨hv.1, hv.1.trans hv.2.1⟩, ⟨hv.2.1.trans hv.2.2, hv.2.2⟩⟩

theorem fifthPair_regular_continuous :
    Continuous (fun p : ℝ × (ℝ × ℝ) => fifthPairRegular p.1 p.2) := by
  have hs : Continuous (fun p : ℝ × (ℝ × ℝ) => truncatedSixthLowerS p.1 p.2.1 p.2.2) := by
    unfold truncatedSixthLowerS truncatedSixthLowerC
    fun_prop
  apply (truncatedSixthMass_clipped_classical_continuous.comp hs).div
    (by unfold truncatedSixthLowerC; fun_prop)
  intro p
  have hα := truncatedSixthLower_parameters.1
  have hx := hα.trans_le (le_max_left truncatedSixthLowerAlpha p.2.1)
  have hy := hα.trans_le (le_max_left truncatedSixthLowerAlpha p.2.2)
  have hz := (mul_pos (by norm_num : (0 : ℝ) < 2) hα).trans_le
    (le_max_left (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC p.1 - p.2.1 - p.2.2))
  exact (mul_pos (mul_pos hx hy) hz).ne'

theorem fifthPair_kernel_regular {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000) :
    fifthPairKernel δ = fifthPairRegion.indicator (fifthPairRegular δ) := by
  funext v
  by_cases hv : v ∈ fifthPairRegion
  · have hb := fifthPair_region_bounds hδ hδhi hv
    simp only [fifthPairKernel, ite_eq_left hv, Set.indicator_of_mem hv, fifthPairRegular,
      truncatedSixthClosureCoefficient, Bool.false_eq_true, ite_false,
      max_eq_right hv.1, max_eq_right (hv.1.trans hv.2.1), max_eq_right hb.2.2.1]
  · simp only [fifthPairKernel, ite_eq_right hv, Set.indicator_of_notMem hv]

theorem fifthPair_kernel_integrable {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000) :
    Integrable (fifthPairKernel δ) := by
  rw [fifthPair_kernel_regular hδ hδhi]
  have hc : Continuous (fifthPairRegular δ) :=
    fifthPair_regular_continuous.comp (f := fun v : ℝ × ℝ => (δ, v))
      (continuous_const.prodMk continuous_id)
  exact (hc.continuousOn.integrableOn_compact fifthPair_region_compact).integrable_indicator
    fifthPair_region_compact.isClosed.measurableSet

theorem fifthPair_kernel_original {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000)
    {v : ℝ × ℝ} (hv : v ∈ fifthPairRegion) :
    fifthPairKernel δ v = wuLowerCoefficient (truncatedSixthLowerS δ v.1 v.2) /
      (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) := by
  have hb := fifthPair_region_bounds hδ hδhi hv
  simp only [fifthPairKernel, ite_eq_left hv, truncatedSixthClosureCoefficient,
    Bool.false_eq_true, ite_false, truncatedSixthMass_clip_eq hb.2.2.2]

theorem fifthPair_literal_integral {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000) :
    fifthPairFdelta δ = 4 * ∫ v : ℝ × ℝ, fifthPairKernel δ v := by
  have hp := truncatedSixthLower_parameters
  have houter : Function.support (fun y => ∫ x, fifthPairKernel δ (x,y)) ⊆
      Set.Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta := by
    intro y hy
    by_contra h
    apply hy
    change (∫ x, fifthPairKernel δ (x,y)) = 0
    have hz : (fun x => fifthPairKernel δ (x,y)) = 0 := by
      funext x
      have hn : (x,y) ∉ fifthPairRegion := fun hv => h ⟨hv.1.trans hv.2.1, hv.2.2⟩
      simp [fifthPairKernel, hn]
    rw [hz]
    simp
  rw [show (∫ v : ℝ × ℝ, fifthPairKernel δ v) = ∫ y, ∫ x, fifthPairKernel δ (x,y) from
      integral_prod_symm _ (fifthPair_kernel_integrable hδ hδhi),
    truncatedSixthMass_integral_eq_interval hp.2.1.le houter]
  unfold fifthPairFdelta
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hp.2.1.le] at hy
  have hinner : Function.support (fun x => fifthPairKernel δ (x,y)) ⊆
      Set.Icc truncatedSixthLowerAlpha y := by
    intro x hx
    by_cases hv : (x,y) ∈ fifthPairRegion
    · exact ⟨hv.1, hv.2.1⟩
    · exact False.elim (hx (by simp [fifthPairKernel, hv]))
  dsimp only
  rw [truncatedSixthMass_integral_eq_interval hy.1 hinner]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hy.1] at hx
  exact (fifthPair_kernel_original hδ hδhi (v := (x,y)) ⟨hx.1, hx.2, hy.2⟩).symm

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairLower

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

theorem fifthPair_density_mass_le {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) {n : ℕ} {j : ℕ × ℕ}
    (hj : j ∈ fifthPairInner n) :
    4 * (volume.real (truncatedSixthClosureCell n j) *
      fifthPairDensity δ n j) ≤
      truncatedSixthClosureWeight false δ n j * truncatedSixthClosureRcoef δ n j := by
  have hg := fifthPair_inner_geometry hj
  have hα := truncatedSixthLower_parameters.1
  have ha := hα.trans_le hg.1
  have hab := (truncatedSixthClosure_lo_lt_hi n j.1).le
  have hcd := (truncatedSixthClosure_lo_lt_hi n j.2).le
  have hac := hg.1.trans (hab.trans hg.2.1)
  have hc := hα.trans_le hac
  have hb := ha.trans_le hab
  have hd := hc.trans_le hcd
  have hden : 2 * truncatedSixthLowerAlpha ≤ truncatedSixthLowerC δ -
      truncatedSixthClosureLo n j.1 - truncatedSixthClosureLo n j.2 := by
    have hl := fifthPair_region_bounds hδ.le hδhi
      (v := (truncatedSixthClosureLo n j.1, truncatedSixthClosureLo n j.2))
      ⟨hg.1, hab.trans hg.2.1, hcd.trans hg.2.2⟩
    exact hl.2.2.1
  have hden0 : 0 < truncatedSixthLowerC δ -
      truncatedSixthClosureLo n j.1 - truncatedSixthClosureLo n j.2 := by linarith
  have hw := (truncatedSixthClosure_weight_bounds hδ (by linarith) false n j).1
  have hlogs := mul_le_mul (truncatedSixthClosure_log_lower ha hab)
    (truncatedSixthClosure_log_lower hc hcd)
    (div_nonneg (sub_nonneg.mpr hcd) hd.le)
    (log_nonneg ((one_le_div ha).mpr hab))
  have hbound := mul_le_mul_of_nonneg_left hlogs
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hw) hden0.le)
  rw [truncatedSixthClosure_cell_volume]
  unfold fifthPairDensity truncatedSixthClosureRcoef truncatedSixthMassRectangleCoefficient
  simp only [truncatedSixthClosureLower, truncatedSixthClosureUpper,
    max_eq_right (hg.1.trans hab), max_eq_right (hac.trans hcd), max_eq_right hden]
  convert hbound using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem fifthPair_step_integral (δ : ℝ) (n : ℕ) :
    (∫ v : ℝ × ℝ, fifthPairStep δ n v) =
      ∑ j ∈ fifthPairInner n,
        volume.real (truncatedSixthClosureCell n j) * fifthPairDensity δ n j := by
  unfold fifthPairStep
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (truncatedSixthClosure_cell_measurable n j), smul_eq_mul]
  · intro j _
    apply IntegrableOn.integrable_indicator _ (truncatedSixthClosure_cell_measurable n j)
    exact integrableOn_const ((measure_mono (show truncatedSixthClosureCell n j ⊆
      Set.Icc (truncatedSixthClosureLower n j) (truncatedSixthClosureUpper n j) from
        fun _ hv => ⟨⟨hv.1.1, hv.2.1⟩, ⟨hv.1.2.le, hv.2.2.le⟩⟩)).trans_lt
      isCompact_Icc.measure_lt_top |>.ne)

theorem fifthPair_sum_sufficient {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hε : 0 < ε) :
    ∃ n : ℕ, fifthPairFdelta δ - ε < fifthPairCellSum δ n := by
  have hlim := (fifthPair_integral_tendsto hδ hδhi).const_mul 4
  rw [← fifthPair_literal_integral hδ.le hδhi] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨n, hn.trans_le ?_⟩
  rw [fifthPair_step_integral, mul_sum]
  exact sum_le_sum (fun j hj => fifthPair_density_mass_le hδ hδhi hj)

theorem fifthPair_actual_Fdelta_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthPairFdelta δ - ε) * truncatedSixthMassScale N ≤ (fifthPairCount N : ℝ) := by
  obtain ⟨n, hn⟩ := fifthPair_sum_sufficient hδ hδhi (half_pos hε)
  obtain ⟨T, hT, h⟩ := fifthPair_unperturbed_family_count hδ hδhi (half_pos hε) n
  refine ⟨T, hT, ?_⟩
  intro N hN he
  exact (mul_le_mul_of_nonneg_right (by linarith :
    fifthPairFdelta δ - ε ≤ fifthPairCellSum δ n - ε / 2)
    (truncatedSixthClosure_scale_nonneg (hT.trans hN))).trans (h N hN he)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairEndpoint

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def fifthPairExtension (δ : ℝ) : ℝ :=
  4 * ∫ v in fifthPairRegion, fifthPairRegular δ v

theorem fifthPair_extension_continuous : Continuous fifthPairExtension :=
  (continuous_parametric_integral_of_continuous fifthPair_regular_continuous
    fifthPair_region_compact).const_mul 4

theorem fifthPair_extension_eq {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000) :
    fifthPairExtension δ = fifthPairFdelta δ := by
  rw [fifthPair_literal_integral hδ hδhi, fifthPair_kernel_regular hδ hδhi,
    integral_indicator fifthPair_region_compact.isClosed.measurableSet]
  rfl

theorem fifthPair_Fdelta_right_limit :
    Tendsto fifthPairFdelta (𝓝[>] (0 : ℝ)) (𝓝 fifthPairFlin) := by
  have hlim : Tendsto fifthPairExtension (𝓝[>] (0 : ℝ)) (𝓝 (fifthPairExtension 0)) :=
    fifthPair_extension_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [fifthPair_extension_eq (le_refl 0) (by norm_num)] at hlim
  change Tendsto fifthPairExtension (𝓝[>] (0 : ℝ)) (𝓝 fifthPairFlin) at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / 1000 from
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)))] with δ hδ hhi
  exact fifthPair_extension_eq hδ.le hhi.le

theorem fifthPair_Fdelta_close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧ |fifthPairFdelta δ - fifthPairFlin| < ε := by
  obtain ⟨r, hr, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp fifthPair_Fdelta_right_limit ε hε
  let δ := min (r / 2) (1 / 1000)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  have hd : dist δ 0 < r := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using hδr
  exact hclose hδ hd

theorem fifthPair_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthPairFlin - ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) ≤ (fifthPairCount N : ℝ) := by
  obtain ⟨δ, hδ, hδhi, hclose⟩ := fifthPair_Fdelta_close (half_pos hε)
  obtain ⟨T, hT, h⟩ := fifthPair_actual_Fdelta_lower hδ hδhi (half_pos hε)
  refine ⟨T, hT, ?_⟩
  intro N hN he
  have hcoeff : fifthPairFlin - ε ≤ fifthPairFdelta δ - ε / 2 := by
    have hh := (abs_lt.mp hclose).1
    linarith
  have hm := (mul_le_mul_of_nonneg_right hcoeff
    (truncatedSixthClosure_scale_nonneg (hT.trans hN))).trans (h N hN he)
  simpa only [truncatedSixthMassScale, mul_div_assoc, mul_assoc] using hm

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairPositiveAssembly

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem first_second_fifth_sixth_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨T126, hT1264, hT126⟩ := BaseLowerCounts.first_second_sixth_actual_lower
    (show 0 < ε/2 by positivity)
  obtain ⟨T5, _hT54, hT5⟩ := fifthPair_actual_lower (show 0 < ε/2 by positivity)
  refine ⟨max T126 T5, hT1264.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have h126 := hT126 N ((le_max_left _ _).trans hN) he
  have h5 := hT5 N ((le_max_right _ _).trans hN) he
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) +
        truncatedSixthLowerF6lin + 47/481250-ε/2)*wuSingularSeries N*N/log N^(2 : ℕ) +
        (fifthPairFlin-ε/2)*wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := by linarith [add_le_add h126 h5]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperNormalization

namespace Wu2008DoubleSieve.SingleUpperNormalization

open Finset Real Filter SingleUpperCounts SingleUpperSplice SingleUpperLowPacking

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem theta_single_exact {N : ℕ} {δ : ℝ} (hN : 2 ≤ N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p.Coprime N) :
    boxTheta N ((N : ℝ)^(1/2-δ)) (fun _ : Fin 1 => P) =
      (4*logarithmicIntegral N*wuSingularSeries N/log N) *
        ∑ p ∈ P, 1 / (((p : ℝ)-2)*((1/2-δ)-log (p : ℝ)/log N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
  unfold boxTheta
  have he : (∑ d ∈ boxConvolutionSupport (fun _ : Fin 1 => P),
      (convolutionCoeff (fun _ : Fin 1 => P) d : ℝ)*wuSingularSeries (d*N) /
        ((Nat.totient d : ℝ)*log ((N : ℝ)^(1/2-δ)/(d : ℝ)))) =
      ∑ p ∈ P, wuSingularSeries (p*N) /
        ((Nat.totient p : ℝ)*log ((N : ℝ)^(1/2-δ)/(p : ℝ))) := by
    simpa only [mul_div_assoc, boxConvolutionSupport] using single_weighted_sum P
      (fun p => wuSingularSeries (p*N) /
        ((Nat.totient p : ℝ)*log ((N : ℝ)^(1/2-δ)/(p : ℝ))))
  rw [he, mul_sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpp, hp2, hpc⟩ := hP p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hp1 : (p : ℝ)-1 ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < (p : ℤ)-1 by omega))
  have hpn : ¬p ∣ N := by
    intro hd
    have hh := Nat.dvd_gcd (dvd_refl p) hd
    rw [hpc] at hh
    exact hpp.ne_one (Nat.dvd_one.mp hh)
  rw [wuSingularSeries_mul_prime_of_not_dvd (by omega) hpp hp2 hpn,
    Nat.totient_prime hpp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one,
    log_div (rpow_pos_of_pos hN0 _).ne' hp0.ne', log_rpow hN0]
  have heq : (1/2-δ)*log (N : ℝ)-log (p : ℝ) =
      ((1/2-δ)-log (p : ℝ)/log N)*log N := by field_simp
  rw [heq]
  field_simp

theorem local_product_upper {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      localSieveProduct N ((N : ℝ)^truncatedSixthLowerAlpha) ≤
        (1+τ)*(2*exp (-eulerMascheroniConstant)*wuSingularSeries N /
          (truncatedSixthLowerAlpha*log N)) := by
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^truncatedSixthLowerAlpha) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (ht.eventually (eventually_localSieveProduct_relative (1/truncatedSixthLowerAlpha) τ
      (by positivity) hτ))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : (N : ℝ) ≤ ((N : ℝ)^truncatedSixthLowerAlpha)^(1/truncatedSixthLowerAlpha) := by
    rw [← rpow_mul hN0.le, mul_one_div_cancel ha.ne', rpow_one]
  have h := hT N ((le_max_right _ _).trans hN) N (by omega) he hpow
  rw [log_rpow hN0] at h
  have hC := wuSingularSeries_pos N (by omega)
  have hl := log_pos (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)
  apply (div_le_iff₀ (by positivity : 0 < 2*exp (-eulerMascheroniConstant)*wuSingularSeries N /
      (truncatedSixthLowerAlpha*log N))).mp
  linarith [(abs_le.mp h).2]

theorem local_normalization_identity {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hp : 0 < p) (hs : 0 < ((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha) :
    2*exp (-eulerMascheroniConstant)*wuSingularSeries N /
        (truncatedSixthLowerAlpha*log N) =
      2*(((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)*wuSingularSeries N /
        (exp eulerMascheroniConstant*log ((N : ℝ)^(1/2-δ)/(p : ℝ))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
  have hc : (1/2-δ)-log (p : ℝ)/log N ≠ 0 := ((div_pos_iff_of_pos_right ha).mp hs).ne'
  rw [exp_neg, log_div (rpow_pos_of_pos hN0 _).ne' hp0.ne', log_rpow hN0]
  have heq : (1/2-δ)*log (N : ℝ)-log (p : ℝ) =
      ((1/2-δ)-log (p : ℝ)/log N)*log N := by field_simp
  rw [heq]
  generalize (1/2-δ)-log (p : ℝ)/log N = c at hc ⊢
  field_simp

theorem high_density_normalized {δ τ : ℝ} (hδ : 0 ≤ δ)
    (hδhi : δ ≤ 1/100) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ r : ℝ, r ≤ 1/3 →
      highDensityMass N δ (exp eulerMascheroniConstant*τ/2) r ≤
        (4*logarithmicIntegral N*wuSingularSeries N/log N) *
          ∑ p ∈ highPrimes N δ r,
            (wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ) /
              ((Nat.totient p : ℝ)*((1/2-δ)-log (p : ℝ)/log N)) := by
  obtain ⟨T, hT4, hT⟩ := local_product_upper hτ
  refine ⟨T, hT4, ?_⟩
  intro N hN he r hr
  have hN4 := hT4.trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 < log (N : ℝ) := log_pos hNr
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  unfold highDensityMass
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hpw := (mem_filter.mp hp).1
  have hp0 := (mem_primeWindow.mp hpw).1.pos
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hs := high_prime_s_bounds (by omega) hδ hδhi hr hpw (mem_filter.mp hp).2
  have hs0 : 0 < ((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha := by linarith
  have hc : 0 < (1/2-δ)-log (p : ℝ)/log N := (div_pos_iff_of_pos_right ha).mp hs0
  have hleq : log ((N : ℝ)^(1/2-δ)/(p : ℝ)) =
      ((1/2-δ)-log (p : ℝ)/log N)*log N := by
    rw [log_div (rpow_pos_of_pos hN0 _).ne' hpr.ne', log_rpow hN0]
    field_simp
  have hlp : 0 < log ((N : ℝ)^(1/2-δ)/(p : ℝ)) := by rw [hleq]; positivity
  have hloc := hT N hN he
  rw [local_normalization_identity (by omega) hp0 hs0] at hloc
  have hF : 0 ≤ jr1965F (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha) +
      exp eulerMascheroniConstant*τ/2 := by
    have := jr1965F_pos hs0
    positivity
  have hb := (mul_le_mul_of_nonneg_left hloc hF).trans
    (canonical_upper_extended_normalization_budget (by linarith : 1 ≤
      ((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha) hs.2 hC hlp hτ.le hτ1)
  have hh := mul_le_mul_of_nonneg_left hb (div_nonneg hli (Nat.cast_nonneg (Nat.totient p)))
  change _ ≤ (logarithmicIntegral N / (Nat.totient p : ℝ))*
    ((wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ)*
      (4*wuSingularSeries N/log ((N : ℝ)^(1/2-δ)/(p : ℝ)))) at hh
  rw [hleq] at hh
  convert hh using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Wu2008DoubleSieve.SingleUpperNormalization

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperClassicalLimit

namespace Wu2008DoubleSieve.SingleUpperClassicalLimit

open Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def Gdelta (δ r : ℝ) : ℝ :=
  4 * ∫ t in truncatedSixthLowerAlpha..r,
    wuUpperCoefficient (((1/2-δ)-t)/truncatedSixthLowerAlpha) / (t*((1/2-δ)-t))

noncomputable def Glin (r : ℝ) : ℝ := Gdelta 0 r

noncomputable def regularKernel (δ t : ℝ) : ℝ :=
  wuUpperCoefficient (max 1 (((1/2-δ)-t)/truncatedSixthLowerAlpha)) /
    (max (truncatedSixthLowerAlpha/2) t * max (1/10 : ℝ) ((1/2-δ)-t))

noncomputable def extension (δ r : ℝ) : ℝ :=
  4 * ∫ t in truncatedSixthLowerAlpha..r, regularKernel δ t

theorem regular_continuous : Continuous (Function.uncurry regularKernel) := by
  have hA : Continuous (fun x : ℝ × ℝ =>
      wuUpperCoefficient (max 1 (((1/2-x.1)-x.2)/truncatedSixthLowerAlpha))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ha : ContinuousAt wuUpperCoefficient
        (max 1 (((1/2-x.1)-x.2)/truncatedSixthLowerAlpha)) :=
      continuousOn_wuUpperCoefficient.continuousAt (isOpen_Ioi.mem_nhds
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)))
    exact ha.comp (f := fun x : ℝ × ℝ => max 1 (((1/2-x.1)-x.2)/truncatedSixthLowerAlpha))
      (by fun_prop)
  have hd (x : ℝ × ℝ) :
      max (truncatedSixthLowerAlpha/2) x.2 * max (1/10 : ℝ) ((1/2-x.1)-x.2) ≠ 0 := by
    apply (mul_pos (lt_of_lt_of_le (by norm_num [truncatedSixthLowerAlpha] :
        0 < truncatedSixthLowerAlpha/2) (le_max_left _ _))
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/10) (le_max_left _ _))).ne'
  exact hA.div (by fun_prop) hd

theorem regular_eq {δ t : ℝ} (hδ : δ ≤ 1/100)
    (ht : t ∈ Icc truncatedSixthLowerAlpha (1/3 : ℝ)) :
    regularKernel δ t =
      wuUpperCoefficient (((1/2-δ)-t)/truncatedSixthLowerAlpha) / (t*((1/2-δ)-t)) := by
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hs : 1 ≤ ((1/2-δ)-t)/truncatedSixthLowerAlpha := by
    apply (le_div_iff₀ ha).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith [ht.2]
  have ht0 : truncatedSixthLowerAlpha/2 ≤ t := by linarith [ht.1]
  have hc : (1/10 : ℝ) ≤ (1/2-δ)-t := by linarith [ht.2]
  simp only [regularKernel, max_eq_right hs, max_eq_right ht0, max_eq_right hc]

theorem extension_eq {δ r : ℝ} (hδ : δ ≤ 1/100)
    (hr : truncatedSixthLowerAlpha ≤ r) (hrhi : r ≤ 1/3) :
    extension δ r = Gdelta δ r := by
  unfold extension Gdelta
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc truncatedSixthLowerAlpha r := by
    simpa only [uIcc_of_le hr] using ht
  exact regular_eq hδ ⟨ht'.1, ht'.2.trans hrhi⟩

theorem extension_continuous (r : ℝ) : Continuous (fun δ => extension δ r) := by
  exact (gamma5Gain_moving_integral regular_continuous continuous_const continuous_const).const_mul 4

theorem Gdelta_right_limit {r : ℝ}
    (hr : truncatedSixthLowerAlpha ≤ r) (hrhi : r ≤ 1/3) :
    Tendsto (fun δ => Gdelta δ r) (𝓝[>] (0 : ℝ)) (𝓝 (Glin r)) := by
  have ht := (extension_continuous r).continuousAt.tendsto (x := (0 : ℝ))
  rw [extension_eq (by norm_num) hr hrhi] at ht
  change Tendsto (fun δ => extension δ r) (𝓝 0) (𝓝 (Glin r)) at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/100 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/100)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with δ hδ
  exact extension_eq hδ.le hr hrhi

theorem Gdelta_close {r ε : ℝ} (hr : truncatedSixthLowerAlpha ≤ r)
    (hrhi : r ≤ 1/3) (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1/100 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ0 → |Gdelta δ r-Glin r| < ε := by
  obtain ⟨a, ha, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp (Gdelta_right_limit hr hrhi) ε hε
  refine ⟨min a (1/100), lt_min ha (by norm_num), min_le_right _ _, ?_⟩
  intro δ hδ hδ0
  have hd : dist δ 0 < a := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using hδ0.trans_le (min_le_left _ _)
  exact hb hδ hd

theorem choose_common_delta {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      Gdelta δ (1/3)+Gdelta δ truncatedSixthLowerSigma <
        Glin (1/3)+Glin truncatedSixthLowerSigma+ε := by
  have ha : truncatedSixthLowerAlpha ≤ (1/3 : ℝ) := by norm_num [truncatedSixthLowerAlpha]
  have hs : truncatedSixthLowerAlpha ≤ truncatedSixthLowerSigma := by
    norm_num [truncatedSixthLowerAlpha, truncatedSixthLowerSigma]
  have hs3 : truncatedSixthLowerSigma ≤ (1/3 : ℝ) := by
    norm_num [truncatedSixthLowerAlpha, truncatedSixthLowerSigma]
  obtain ⟨a, ha0, ha1, hA⟩ := Gdelta_close ha le_rfl (half_pos hε)
  obtain ⟨b, hb0, _, hB⟩ := Gdelta_close hs hs3 (half_pos hε)
  let δ := min a b/2
  have hδ : 0 < δ := half_pos (lt_min ha0 hb0)
  have hδa : δ < a := lt_of_lt_of_le (half_lt_self (lt_min ha0 hb0)) (min_le_left _ _)
  have hδb : δ < b := lt_of_lt_of_le (half_lt_self (lt_min ha0 hb0)) (min_le_right _ _)
  refine ⟨δ, hδ, hδa.le.trans ha1, ?_⟩
  have h1 := (abs_lt.mp (hA δ hδ hδa)).2
  have h2 := (abs_lt.mp (hB δ hδ hδb)).2
  linarith

end Wu2008DoubleSieve.SingleUpperClassicalLimit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperQuadrature

namespace Wu2008DoubleSieve.SingleUpperQuadrature

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology

theorem coefficient_regular : ∃ M L : ℝ, 0 < M ∧ 0 < L ∧
    (∀ s ∈ Icc (2 : ℝ) 10, |wuUpperCoefficient s| ≤ M) ∧
    (∀ x ∈ Icc (2 : ℝ) 10, ∀ y ∈ Icc (2 : ℝ) 10,
      |wuUpperCoefficient x-wuUpperCoefficient y| ≤ L*|x-y|) := by
  have hc : ContinuousOn wuUpperCoefficient (Icc (2 : ℝ) 10) :=
    continuousOn_wuUpperCoefficient.mono (fun _ h =>
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) h.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hlower : ContinuousOn wuLowerCoefficient (Icc (1 : ℝ) 9) :=
    continuousOn_wuLowerCoefficient.mono (fun _ h =>
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h.1)
  have hd : ContinuousOn (fun t => wuLowerCoefficient t / t) (Icc (1 : ℝ) 9) :=
    hlower.div continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1]))
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨|M|+1, |L|+1, by positivity, by positivity, ?_, ?_⟩
  · intro s hs
    have hh : |wuUpperCoefficient s| ≤ M := by simpa only [Real.norm_eq_abs] using hM s hs
    exact hh.trans (by linarith [le_abs_self M])
  · have hordered (x y : ℝ) (hx : x ∈ Icc (2 : ℝ) 10)
        (hy : y ∈ Icc (2 : ℝ) 10) (hxy : x ≤ y) :
        |wuUpperCoefficient y-wuUpperCoefficient x| ≤ (|L|+1)*|y-x| := by
      rw [wuUpperCoefficient_sub_eq_integral hx.1 hxy, ← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x-1) (b := y-1) (C := |L|+1) (f := fun t => wuLowerCoefficient t/t)
        (fun t ht => (hL t (by
          rw [uIoc_of_le (by linarith : x-1 ≤ y-1)] at ht
          exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hy.2]⟩)).trans
          (by linarith [le_abs_self L]))
      simpa only [sub_sub_sub_cancel_right] using h
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · simpa only [abs_sub_comm] using hordered x y hx hy hxy
    · exact hordered y x hy hx hyx

noncomputable def weight (δ t : ℝ) : ℝ :=
  wuUpperCoefficient (((1/2-δ)-t)/truncatedSixthLowerAlpha)/((1/2-δ)-t)

theorem argument_mem {δ t : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc (1/15 : ℝ) (1/3)) :
    ((1/2-δ)-t)/truncatedSixthLowerAlpha ∈ Icc (2 : ℝ) 10 := by
  constructor
  · apply (le_div_iff₀ (by norm_num [truncatedSixthLowerAlpha])).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith [ht.2]
  · apply (div_le_iff₀ (by norm_num [truncatedSixthLowerAlpha])).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith [ht.1]

theorem weight_regular : ∃ M K : ℝ, 0 < M ∧ 0 < K ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1/100 →
    ContinuousOn (weight δ) (Icc (1/15 : ℝ) (1/3)) ∧
    (∀ t ∈ Icc (1/15 : ℝ) (1/3), |weight δ t| ≤ M) ∧
    (∀ x ∈ Icc (1/15 : ℝ) (1/3), ∀ y ∈ Icc (1/15 : ℝ) (1/3),
      |weight δ x-weight δ y| ≤ K*|x-y|) := by
  obtain ⟨M,L,hM,hL,hMb,hLb⟩ := coefficient_regular
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  refine ⟨10*M, 10*L/truncatedSixthLowerAlpha+100*M, by positivity,
    by positivity, ?_⟩
  intro δ hδ hδhi
  have hd (t : ℝ) (ht : t ∈ Icc (1/15 : ℝ) (1/3)) :
      (1/10 : ℝ) ≤ (1/2-δ)-t := by linarith [ht.2]
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hc : ContinuousOn (weight δ) (Icc (1/15 : ℝ) (1/3)) := by
    have hden : ContinuousOn (fun t : ℝ => (1 / 2 - δ) - t) (Icc (1/15 : ℝ) (1/3)) :=
      continuousOn_const.sub continuousOn_id
    unfold weight
    apply ContinuousOn.div _ hden
      (fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num) (hd t ht)))
    exact continuousOn_wuUpperCoefficient.comp (hden.div_const _)
      (fun t ht => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (argument_mem hδ hδhi ht).1)
  refine ⟨hc, ?_, ?_⟩
  · intro t ht
    unfold weight
    rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) (hd t ht))]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hd t ht))).mpr
    have hb := hMb _ (argument_mem hδ hδhi ht)
    have hm := mul_le_mul_of_nonneg_left (hd t ht) (show 0 ≤ 10*M by positivity)
    nlinarith
  · intro x hx y hy
    let dx := (1/2-δ)-x
    let dy := (1/2-δ)-y
    have hx0 : 0 < dx := lt_of_lt_of_le (by norm_num) (hd x hx)
    have hy0 : 0 < dy := lt_of_lt_of_le (by norm_num) (hd y hy)
    have hdprod : (1/100 : ℝ) ≤ dx*dy := by
      have hh := mul_le_mul (hd x hx) (hd y hy) (by norm_num) hx0.le
      norm_num at hh
      exact hh
    have hdiff := hLb _ (argument_mem hδ hδhi hx) _ (argument_mem hδ hδhi hy)
    have he : dx/truncatedSixthLowerAlpha-dy/truncatedSixthLowerAlpha =
        -(x-y)/truncatedSixthLowerAlpha := by dsimp [dx,dy]; ring
    rw [show ((1/2-δ)-x)/truncatedSixthLowerAlpha-
        ((1/2-δ)-y)/truncatedSixthLowerAlpha = -(x-y)/truncatedSixthLowerAlpha from he,
      abs_div, abs_neg, abs_of_pos ha] at hdiff
    have heq : weight δ x-weight δ y =
        (wuUpperCoefficient (dx/truncatedSixthLowerAlpha)-wuUpperCoefficient (dy/truncatedSixthLowerAlpha))/dx +
        wuUpperCoefficient (dy/truncatedSixthLowerAlpha)*(dy-dx)/(dx*dy) := by
      change wuUpperCoefficient (dx/truncatedSixthLowerAlpha)/dx -
        wuUpperCoefficient (dy/truncatedSixthLowerAlpha)/dy = _
      field_simp [hx0.ne',hy0.ne']
      ring
    rw [heq]
    apply (abs_add_le _ _).trans
    have hfirst : |(wuUpperCoefficient (dx/truncatedSixthLowerAlpha)-
        wuUpperCoefficient (dy/truncatedSixthLowerAlpha))/dx| ≤
        (10*L/truncatedSixthLowerAlpha)*|x-y| := by
      rw [abs_div, abs_of_pos hx0]
      apply (div_le_iff₀ hx0).mpr
      have hm := mul_le_mul_of_nonneg_left (hd x hx)
        (show 0 ≤ (10*L/truncatedSixthLowerAlpha)*|x-y| by positivity)
      have hh : L*(|x-y|/truncatedSixthLowerAlpha) ≤
          (10*L/truncatedSixthLowerAlpha)*|x-y| * dx := by
        calc
          _ = ((10*L/truncatedSixthLowerAlpha)*|x-y|) * (1/10) := by ring
          _ ≤ _ := hm
      exact hdiff.trans hh
    have hsecond : |wuUpperCoefficient (dy/truncatedSixthLowerAlpha)*(dy-dx)/(dx*dy)| ≤
        100*M*|x-y| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hx0 hy0)]
      have hey : dy-dx = x-y := by dsimp [dx,dy]; ring
      rw [hey]
      apply (div_le_iff₀ (mul_pos hx0 hy0)).mpr
      have hb := mul_le_mul_of_nonneg_right (hMb _ (argument_mem hδ hδhi hy)) (abs_nonneg (x-y))
      have hm := mul_le_mul_of_nonneg_left hdprod (show 0 ≤ 100*M*|x-y| by positivity)
      nlinarith
    linarith

theorem rescaled_integral (f : ℝ → ℝ) (a b : ℝ) :
    (∫ t in (3/2*a)..(3/2*b), f ((2/3)*t)/t) =
      ∫ t in a..b, f t/t := by
  have he (t : ℝ) : f ((2/3)*t)/t = (2/3)*(f ((2/3)*t)/((2/3)*t)) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t => f t/t) (by norm_num : (2/3 : ℝ) ≠ 0)]
  norm_num only [show (2/3 : ℝ)*(3/2*a) = a by ring,
    show (2/3 : ℝ)*(3/2*b) = b by ring, smul_eq_mul]
  ring

theorem weighted_prime_quadrature {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ δ a b : ℝ, 0 ≤ δ → δ ≤ 1/100 → 1/15 ≤ a → a ≤ b → b ≤ 1/3 →
      |(∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b),
        weight δ (log p/log N)/(p : ℝ)) - ∫ t in a..b, weight δ t/t| < ε := by
  obtain ⟨M,K,hM,hK,hreg⟩ := weight_regular
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(2/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ht.eventually (primeOrdered_weighted_uniform M K ε hM.le hK.le hε))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN δ a b hδ hδhi ha hab hb
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  have hmap (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (1/2)) :
      (2/3)*t ∈ Icc (1/15 : ℝ) (1/3) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc := (hreg δ hδ hδhi).1.comp (by fun_prop :
    ContinuousOn (fun t : ℝ => (2/3)*t) (Icc (1/10 : ℝ) (1/2))) hmap
  have hbound := fun t ht => (hreg δ hδ hδhi).2.1 _ (hmap t ht)
  have hlip : ∀ x ∈ Icc (1/10 : ℝ) (1/2), ∀ y ∈ Icc (1/10 : ℝ) (1/2),
      |weight δ ((2/3)*x)-weight δ ((2/3)*y)| ≤ K*|x-y| := by
    intro x hx y hy
    have h := (hreg δ hδ hδhi).2.2 _ (hmap x hx) _ (hmap y hy)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2/3)] at h
    have hn := mul_nonneg hK.le (abs_nonneg (x-y))
    nlinarith
  have h := hT N ((le_max_right _ _).trans hN) (fun t => weight δ ((2/3)*t))
    (3/2*a) (3/2*b) hc hbound hlip (by linarith) (by linarith) (by linarith)
  rw [rescaled_integral] at h
  have he (t : ℝ) : ((N : ℝ)^(2/3 : ℝ))^(3/2*t) = (N : ℝ)^t := by
    rw [← rpow_mul hN0.le, show (2/3 : ℝ)*(3/2*t) = t by ring]
  have htlog (p : ℕ) : (2/3)*(log (p : ℝ)/log ((N : ℝ)^(2/3 : ℝ))) = log p/log N := by
    rw [log_rpow hN0]
    field_simp
  simpa only [primeOrderedClosedSum, he, htlog] using h

end Wu2008DoubleSieve.SingleUpperQuadrature

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperPrimePayment

namespace Wu2008DoubleSieve.SingleUpperPrimePayment

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperQuadrature

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem trueLi_upper {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      logarithmicIntegral N ≤ (1+τ)*(N : ℝ)/log N := by
  obtain ⟨C,hC,hrem⟩ := MathlibNt.SieveTheory.LiuWeight.eventually_abs_liuLogarithmicIntegralRemainder_le 0
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hrem)
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨S,hS⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (C/τ)))
  refine ⟨max 4 (max T S), le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hh := hT N ((le_max_left T S).trans ((le_max_right _ _).trans hN))
    (by exact_mod_cast (show 2 ≤ N by omega))
  have hb : C ≤ τ*log (N : ℝ) := by
    have h := (div_le_iff₀ hτ).mp
      (hS N ((le_max_right T S).trans ((le_max_right _ _).trans hN)))
    simpa only [mul_comm] using h
  have hp := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (N : ℝ)/log (N : ℝ)^2 by positivity)
  have he : τ*log (N : ℝ)*((N : ℝ)/log (N : ℝ)^2) = τ*N/log N := by field_simp
  rw [he] at hp
  have hrem' : |logarithmicIntegral N-(N : ℝ)/log N| ≤ C*N/log (N : ℝ)^2 := hh
  have hh' := (abs_le.mp hrem').2
  rw [← mul_div_assoc] at hp
  calc
    _ ≤ (N : ℝ)/log N + C*N/log (N : ℝ)^2 := by linarith
    _ ≤ (N : ℝ)/log N + τ*N/log N := add_le_add le_rfl hp
    _ = _ := by ring

theorem reciprocal_mass_bound : ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
    ∀ a b : ℝ, 1/15 ≤ a → a ≤ b → b ≤ 1/3 →
      (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ)) ≤ 5 := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(2/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ht.eventually (primeOrdered_reciprocal_uniform 1 (by norm_num)))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN a b ha hab hb
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := hT N ((le_max_right _ _).trans hN) (3/2*a) (3/2*b)
    (by linarith) (by linarith) (by linarith)
  have he (t : ℝ) : ((N : ℝ)^(2/3 : ℝ))^(3/2*t) = (N : ℝ)^t := by
    rw [← rpow_mul hN0.le, show (2/3 : ℝ)*(3/2*t) = t by ring]
  simp only [he] at h
  have hi := (primeOrdered_exponent_density_bounds (A := 3/2*a) (B := 3/2*b)
    (by linarith) (by linarith) (by linarith)).2
  linarith [(abs_lt.mp h).2]

theorem reciprocal_sub_two {p τ : ℝ} (hτ : 0 < τ) (hp : 2+2/τ ≤ p) :
    2 < p ∧ 1/(p-2) ≤ (1+τ)/p := by
  have hp2 : 2 < p := lt_of_lt_of_le (by have := div_pos (by norm_num : (0 : ℝ) < 2) hτ; linarith) hp
  refine ⟨hp2, ?_⟩
  apply (div_le_div_iff₀ (by linarith : 0 < p-2) (by linarith : 0 < p)).mpr
  have hh := (div_le_iff₀ hτ).mp (show 2/τ ≤ p-2 by linarith)
  nlinarith

theorem denominator_payment {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ p : ℕ,
      p.Prime → (N : ℝ)^(1/15 : ℝ) ≤ p →
      2 < p ∧ 1/((p : ℝ)-2) ≤ (1+τ)/p ∧
        1/(Nat.totient p : ℝ) ≤ (1+τ)/p := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(1/15 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2+2/τ)))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN p hpp hp
  have hb := reciprocal_sub_two hτ ((hT N ((le_max_right _ _).trans hN)).trans hp)
  have hp2 : 2 < p := by exact_mod_cast hb.1
  refine ⟨hp2,hb.2, ?_⟩
  rw [Nat.totient_prime hpp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  exact (one_div_le_one_div_of_le (by linarith : 0 < (p : ℝ)-2) (by linarith)).trans hb.2

theorem weight_nonneg {δ t : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc (1/15 : ℝ) (1/3)) : 0 ≤ weight δ t := by
  have hs := argument_mem hδ hδhi ht
  have hs0 : 0 < ((1/2-δ)-t)/truncatedSixthLowerAlpha := by linarith [hs.1]
  have hA : 0 ≤ wuUpperCoefficient (((1/2-δ)-t)/truncatedSixthLowerAlpha) := by
    unfold wuUpperCoefficient
    have := MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F_pos hs0
    positivity
  exact div_nonneg hA (by linarith [ht.2])

end Wu2008DoubleSieve.SingleUpperPrimePayment

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperLowQuadrature

namespace Wu2008DoubleSieve.SingleUpperLowQuadrature

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperCounts SingleUpperSplice SingleUpperLowPacking

open SingleUpperNormalization SingleUpperQuadrature SingleUpperPrimePayment

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem closed_coordinate {N p : ℕ} {a b : ℝ} (hN : 2 ≤ N)
    (hp : p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b)) :
    log p / log N ∈ Icc a b := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h := (mem_primesIcc (rpow_nonneg hN0.le _)).mp hp
  have hl := log_le_log (rpow_pos_of_pos hN0 _) h.2.1
  have hu := log_le_log (by exact_mod_cast h.1.pos : (0 : ℝ) < p) h.2.2
  rw [log_rpow hN0] at hl hu
  exact ⟨(le_div_iff₀ (log_pos hNr)).2 hl, (div_le_iff₀ (log_pos hNr)).2 hu⟩

theorem window_subset_closed {N : ℕ} {a b : ℝ} :
    primeWindow N ((N : ℝ)^a) ((N : ℝ)^b) ⊆
      primesIcc ((N : ℝ)^a) ((N : ℝ)^b) := by
  intro p hp
  have h := mem_primeWindow.mp hp
  exact (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) _)).mpr
    ⟨h.1,h.2.2.1,h.2.2.2.le⟩

theorem coefficient_nonneg {δ t : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc (1/15 : ℝ) (1/3)) :
    0 ≤ wuUpperCoefficient (((1/2-δ)-t)/truncatedSixthLowerAlpha) := by
  have hs := argument_mem hδ hδhi ht
  have hs0 : 0 < ((1/2-δ)-t)/truncatedSixthLowerAlpha := by linarith [hs.1]
  unfold wuUpperCoefficient
  have := MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F_pos hs0
  positivity

theorem sample_bound : ∃ L : ℝ, 0 < L ∧
    ∀ δ a t h η : ℝ, 0 ≤ δ → δ ≤ 1/100 →
      a ∈ Icc (1/15 : ℝ) (1/3) → t ∈ Icc (1/15 : ℝ) (1/3) →
      a ≤ t → t-a ≤ h → 0 ≤ η →
    0 ≤ (wuUpperCoefficient (((1/2-δ)-a)/truncatedSixthLowerAlpha)+η) /
      ((1/2-δ)-t) ∧
    (wuUpperCoefficient (((1/2-δ)-a)/truncatedSixthLowerAlpha)+η) /
      ((1/2-δ)-t) ≤ weight δ t + 10*(L*h/truncatedSixthLowerAlpha+η) := by
  obtain ⟨M,L,_hM,hL,_hMb,hLb⟩ := coefficient_regular
  refine ⟨L,hL,?_⟩
  intro δ a t h η hδ hδhi ha ht hat hth hη
  have hα : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hd : (1/10 : ℝ) ≤ (1/2-δ)-t := by linarith [ht.2]
  have hd0 : 0 < (1/2-δ)-t := by linarith
  have hh : 0 ≤ h := (sub_nonneg.mpr hat).trans hth
  have hb := hLb _ (argument_mem hδ hδhi ha) _ (argument_mem hδ hδhi ht)
  have he : ((1/2-δ)-a)/truncatedSixthLowerAlpha -
      ((1/2-δ)-t)/truncatedSixthLowerAlpha = (t-a)/truncatedSixthLowerAlpha := by ring
  rw [he, abs_div, abs_of_pos hα, abs_of_nonneg (sub_nonneg.mpr hat)] at hb
  have hm := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hth hα.le) hL.le
  have hdiff : wuUpperCoefficient (((1/2-δ)-a)/truncatedSixthLowerAlpha) -
      wuUpperCoefficient (((1/2-δ)-t)/truncatedSixthLowerAlpha) ≤
      L*h/truncatedSixthLowerAlpha := by
    calc
      _ ≤ |wuUpperCoefficient (((1/2-δ)-a)/truncatedSixthLowerAlpha) -
          wuUpperCoefficient (((1/2-δ)-t)/truncatedSixthLowerAlpha)| := le_abs_self _
      _ ≤ L*((t-a)/truncatedSixthLowerAlpha) := hb
      _ ≤ _ := by simpa only [mul_div_assoc] using hm
  refine ⟨div_nonneg (add_nonneg (coefficient_nonneg hδ hδhi ha) hη) hd0.le, ?_⟩
  unfold weight
  apply (div_le_iff₀ hd0).mpr
  rw [add_mul, div_mul_cancel₀ _ hd0.ne']
  have hpay := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 10*(L*h/truncatedSixthLowerAlpha+η) by positivity)
  nlinarith

theorem packing_exact {N : ℕ} {δ η Δ a : ℝ} {n : ℕ}
    (hN : 2 ≤ N) (hΔ : 1 < Δ)
    (hp : ∀ j ∈ range n, ∀ p ∈ primeWindow N
      ((N : ℝ)^gamma5GainPoint N Δ a j)
      ((N : ℝ)^gamma5GainPoint N Δ a (j+1)), 2 < p) :
    packingMass N δ η Δ a n =
      (4*logarithmicIntegral N*wuSingularSeries N/log N) *
      ∑ j ∈ range n, ∑ p ∈ primeWindow N
        ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1)),
        (wuUpperCoefficient (((1/2-δ)-gamma5GainPoint N Δ a j)/truncatedSixthLowerAlpha)+η) /
          (((p : ℝ)-2)*((1/2-δ)-log p/log N)) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  unfold packingMass
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hw : convolutionWuWindows N Δ (fun _ : Fin 1 => gamma5GainEnd N Δ a j) =
      (fun _ : Fin 1 => primeWindow N ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1))) := by
    funext k
    change primeWindow N (gamma5GainEnd N Δ a j / Δ) (gamma5GainEnd N Δ a j) = _
    rw [gamma5Gain_end_lower hNr hΔ]
    rfl
  rw [hw, theta_single_exact hN _ (fun p h =>
    ⟨(mem_primeWindow.mp h).1,hp j hj p h,(mem_primeWindow.mp h).2.1⟩)]
  rw [mul_left_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  ring

theorem grid_geometry {N p n j : ℕ} {Δ a : ℝ} (hN : 2 ≤ N) (hΔ : 1 < Δ)
    (ha : 1/15 ≤ a) (hn : gamma5GainPoint N Δ a n ≤ 1/3) (hj : j ∈ range n)
    (hp : p ∈ primeWindow N ((N : ℝ)^gamma5GainPoint N Δ a j)
      ((N : ℝ)^gamma5GainPoint N Δ a (j+1))) :
    gamma5GainPoint N Δ a j ∈ Icc (1/15 : ℝ) (1/3) ∧
    log p/log N ∈ Icc (1/15 : ℝ) (1/3) ∧
    gamma5GainPoint N Δ a j ≤ log p/log N ∧
    log p/log N - gamma5GainPoint N Δ a j ≤ gamma5GainStep N Δ ∧
    (N : ℝ)^(1/15 : ℝ) ≤ p := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hm := (gamma5Gain_point_strictMono hNr hΔ a).monotone
  have hjn : j+1 ≤ n := by have := mem_range.mp hj; omega
  have hja : a ≤ gamma5GainPoint N Δ a j := by
    simpa only [gamma5GainPoint, Nat.cast_zero, zero_mul, add_zero] using hm (Nat.zero_le j)
  have hjb : gamma5GainPoint N Δ a (j+1) ≤ 1/3 := (hm hjn).trans hn
  have ht := closed_coordinate hN (window_subset_closed hp)
  have hstep : gamma5GainPoint N Δ a (j+1) =
      gamma5GainPoint N Δ a j + gamma5GainStep N Δ := by
    unfold gamma5GainPoint
    push_cast
    ring
  refine ⟨⟨ha.trans hja,(hm (by omega)).trans hjb⟩,
    ⟨(ha.trans hja).trans ht.1,ht.2.trans hjb⟩,ht.1,?_,?_⟩
  · rw [hstep] at ht
    linarith [ht.2]
  · exact (rpow_le_rpow_of_exponent_le hNr.le (ha.trans hja)).trans
      (mem_primeWindow.mp hp).2.2.1

theorem packing_prime_upper : ∃ L : ℝ, 0 < L ∧
    ∀ τ : ℝ, 0 < τ → ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
    ∀ δ η Δ a : ℝ, ∀ n : ℕ, 0 ≤ δ → δ ≤ 1/100 → 0 ≤ η → 1 < Δ →
      1/15 ≤ a → gamma5GainPoint N Δ a n ≤ 1/3 →
    packingMass N δ η Δ a n ≤
      (4*logarithmicIntegral N*wuSingularSeries N/log N)*(1+τ) *
      ((∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
        weight δ (log p/log N)/(p : ℝ)) +
        50*(L*gamma5GainStep N Δ/truncatedSixthLowerAlpha+η)) := by
  obtain ⟨L,hL,hSample⟩ := sample_bound
  refine ⟨L,hL,?_⟩
  intro τ hτ
  obtain ⟨TD,hTD4,hD⟩ := denominator_payment hτ
  obtain ⟨TR,_hTR4,hR⟩ := reciprocal_mass_bound
  refine ⟨max TD TR,hTD4.trans (le_max_left _ _),?_⟩
  intro N hN δ η Δ a n hδ hδhi hη hΔ ha hn
  have hND : TD ≤ N := (le_max_left _ _).trans hN
  have hNR : TR ≤ N := (le_max_right _ _).trans hN
  have hN4 := hTD4.trans hND
  have hN2 : 2 ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN2
  have hstep := gamma5Gain_step_pos hNr hΔ
  have hα : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  let E := 10*(L*gamma5GainStep N Δ/truncatedSixthLowerAlpha+η)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast hN2)
  have hnorm : 0 ≤ 4*logarithmicIntegral N*wuSingularSeries N/log N :=
    div_nonneg (by positivity) (log_pos hNr).le
  have hgeom (j : ℕ) (hj : j ∈ range n) (p : ℕ)
      (hp : p ∈ primeWindow N ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1))) := grid_geometry hN2 hΔ ha hn hj hp
  have hden (j : ℕ) (hj : j ∈ range n) (p : ℕ)
      (hp : p ∈ primeWindow N ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1))) :=
    hD N hND p (mem_primeWindow.mp hp).1 (hgeom j hj p hp).2.2.2.2
  rw [packing_exact hN2 hΔ (fun j hj p hp => (hden j hj p hp).1)]
  have hsum : (∑ j ∈ range n, ∑ p ∈ primeWindow N
      ((N : ℝ)^gamma5GainPoint N Δ a j)
      ((N : ℝ)^gamma5GainPoint N Δ a (j+1)),
      (wuUpperCoefficient (((1/2-δ)-gamma5GainPoint N Δ a j)/truncatedSixthLowerAlpha)+η) /
        (((p : ℝ)-2)*((1/2-δ)-log p/log N))) ≤
      (1+τ)*(∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
        (weight δ (log p/log N)+E)/(p : ℝ)) := by
    rw [grid_sum hN2 hΔ, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨haj,ht,hat,hth,_hpmin⟩ := hgeom j hj p hp
    have hs := hSample δ _ _ _ η hδ hδhi haj ht hat hth hη
    have hd := (hden j hj p hp).2.1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
    calc
      _ = ((wuUpperCoefficient (((1/2-δ)-gamma5GainPoint N Δ a j)/truncatedSixthLowerAlpha)+η) /
          ((1/2-δ)-log p/log N)) * (1/((p : ℝ)-2)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ ((wuUpperCoefficient (((1/2-δ)-gamma5GainPoint N Δ a j)/truncatedSixthLowerAlpha)+η) /
          ((1/2-δ)-log p/log N)) * ((1+τ)/(p : ℝ)) := mul_le_mul_of_nonneg_left hd hs.1
      _ ≤ (weight δ (log p/log N)+E)*((1+τ)/(p : ℝ)) :=
        mul_le_mul_of_nonneg_right hs.2 (by positivity)
      _ = _ := by ring
  have hab : a ≤ gamma5GainPoint N Δ a n := by
    unfold gamma5GainPoint
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hstep.le)
  have hclosed : (∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
      (weight δ (log p/log N)+E)/(p : ℝ)) ≤
      ∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
        (weight δ (log p/log N)+E)/(p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg window_subset_closed
    intro p hp _
    have ht := closed_coordinate hN2 hp
    exact div_nonneg (add_nonneg (weight_nonneg hδ hδhi
      ⟨ha.trans ht.1,ht.2.trans hn⟩) hE) (Nat.cast_nonneg p)
  have hmass := hR N hNR a _ ha hab hn
  have hpay : (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
      (weight δ (log p/log N)+E)/(p : ℝ)) ≤
      (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
        weight δ (log p/log N)/(p : ℝ)) +
        50*(L*gamma5GainStep N Δ/truncatedSixthLowerAlpha+η) := by
    simp_rw [add_div]
    rw [sum_add_distrib]
    have heq : (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n), E/(p : ℝ)) =
        E*(∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n), 1/(p : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hmass hE
    dsimp [E] at hh
    linarith
  calc
    _ ≤ (4*logarithmicIntegral N*wuSingularSeries N/log N)*
        ((1+τ)*(∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
          (weight δ (log p/log N)+E)/(p : ℝ))) := mul_le_mul_of_nonneg_left hsum hnorm
    _ ≤ (4*logarithmicIntegral N*wuSingularSeries N/log N)*
        ((1+τ)*((∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
          weight δ (log p/log N)/(p : ℝ)) +
          50*(L*gamma5GainStep N Δ/truncatedSixthLowerAlpha+η))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hclosed.trans hpay) (by positivity)) hnorm
    _ = _ := by ring

end Wu2008DoubleSieve.SingleUpperLowQuadrature

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHighQuadrature

namespace Wu2008DoubleSieve.SingleUpperHighQuadrature

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperCounts SingleUpperSplice SingleUpperNormalization

open SingleUpperQuadrature SingleUpperPrimePayment

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def highCount (N : ℕ) (δ r : ℝ) : ℝ :=
  ∑ p ∈ highPrimes N δ r,
    (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)

theorem actual_high_density {δ ρ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ r : ℝ, r ≤ 1/3 → highCount N δ r ≤
        highDensityMass N δ ρ r + ε * truncatedSixthMassScale N := by
  obtain ⟨T,hT4,hT⟩ := actual_low_high_upper hδ hδhi hρ hε
  refine ⟨T,hT4, ?_⟩
  intro N hN he r hr
  have h := hT N hN he r hr
  rw [count_split] at h
  change lowCount N δ r + highCount N δ r ≤ _ at h
  linarith

theorem high_subset_closed {N : ℕ} {δ r : ℝ} :
    highPrimes N δ r ⊆ primesIcc ((N : ℝ)^((1/2-δ)/2)) ((N : ℝ)^r) := by
  intro p hp
  obtain ⟨hpw,hlo⟩ := mem_filter.mp hp
  have hw := mem_primeWindow.mp hpw
  exact (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) _)).mpr
    ⟨hw.1,hlo,hw.2.2.2.le⟩

theorem closed_coordinate {N p : ℕ} {a b : ℝ} (hN : 2 ≤ N)
    (hp : p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b)) :
    log (p : ℝ)/log N ∈ Icc a b := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨hpp,hlo,hhi⟩ := (mem_primesIcc (rpow_nonneg hN0.le _)).mp hp
  have hl := log_le_log (rpow_pos_of_pos hN0 _) hlo
  have hu := log_le_log (by exact_mod_cast hpp.pos : (0 : ℝ) < p) hhi
  rw [log_rpow hN0] at hl hu
  exact ⟨(le_div_iff₀ (log_pos hN1)).mpr hl,
    (div_le_iff₀ (log_pos hN1)).mpr hu⟩

theorem high_integral_nonneg {δ r : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100)
    (hrlo : (1/2-δ)/2 ≤ r) (hrhi : r ≤ 1/3) :
    0 ≤ ∫ t in ((1/2-δ)/2)..r, weight δ t/t := by
  apply intervalIntegral.integral_nonneg hrlo
  intro t ht
  have ht' : t ∈ Icc (1/15 : ℝ) (1/3) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact div_nonneg (weight_nonneg hδ hδhi ht') (by linarith [ht'.1])

theorem high_integral_uniform_bound : ∃ B : ℝ, 0 < B ∧
    ∀ δ r : ℝ, 0 ≤ δ → δ ≤ 1/100 → (1/2-δ)/2 ≤ r → r ≤ 1/3 →
      (∫ t in ((1/2-δ)/2)..r, weight δ t/t) ≤ B := by
  obtain ⟨M,K,hM,_hK,hreg⟩ := weight_regular
  refine ⟨15*M, by positivity, ?_⟩
  intro δ r hδ hδhi hrlo hrhi
  have hb : ∀ t ∈ uIoc ((1/2-δ)/2) r, ‖weight δ t/t‖ ≤ 15*M := by
    intro t ht
    rw [uIoc_of_le hrlo] at ht
    have ht' : t ∈ Icc (1/15 : ℝ) (1/3) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht0 : 0 < t := by linarith [ht'.1]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
    apply (div_le_iff₀ ht0).mpr
    have h := (hreg δ hδ hδhi).2.1 t ht'
    have hm := mul_le_mul_of_nonneg_left ht'.1 (show 0 ≤ 15*M by positivity)
    nlinarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrlo)] at h
  have hw : r-(1/2-δ)/2 ≤ 1 := by linarith
  have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ 15*M by positivity)
  exact (le_abs_self _).trans (h.trans (by nlinarith))

theorem high_weight_sum_upper {δ τ : ℝ} (hδ : 0 ≤ δ)
    (hδhi : δ ≤ 1/100) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ r : ℝ, (1/2-δ)/2 ≤ r → r ≤ 1/3 →
      (∑ p ∈ highPrimes N δ r,
        (wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ) /
          ((Nat.totient p : ℝ)*((1/2-δ)-log (p : ℝ)/log N))) ≤
        (1+τ)*((∑ p ∈ primesIcc ((N : ℝ)^((1/2-δ)/2)) ((N : ℝ)^r),
          weight δ (log p/log N)/(p : ℝ)) + 300*τ) := by
  obtain ⟨TD,hTD4,hD⟩ := denominator_payment hτ
  obtain ⟨TM,_hTM4,hM⟩ := reciprocal_mass_bound
  refine ⟨max TD TM, hTD4.trans (le_max_left _ _), ?_⟩
  intro N hN r hrlo hrhi
  have hND : TD ≤ N := (le_max_left _ _).trans hN
  have hNM : TM ≤ N := (le_max_right _ _).trans hN
  have hN4 := hTD4.trans hND
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 2 ≤ N by omega)
  have hb : (1/15 : ℝ) ≤ (1/2-δ)/2 := by linarith
  let P := primesIcc ((N : ℝ)^((1/2-δ)/2)) ((N : ℝ)^r)
  have hcoord (p : ℕ) (hp : p ∈ P) : log (p : ℝ)/log N ∈ Icc (1/15 : ℝ) (1/3) := by
    have h := closed_coordinate (by omega : 2 ≤ N) hp
    exact ⟨hb.trans h.1,h.2.trans hrhi⟩
  have hterm (p : ℕ) (hp : p ∈ highPrimes N δ r) :
      (wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ) /
        ((Nat.totient p : ℝ)*((1/2-δ)-log (p : ℝ)/log N)) ≤
      (1+τ)*(weight δ (log p/log N)/(p : ℝ)+60*τ/(p : ℝ)) := by
    have hpP := high_subset_closed hp
    have hpp := (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) _)).mp hpP
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.1.pos
    have ht := hcoord p hpP
    have hc : (1/10 : ℝ) ≤ (1/2-δ)-log (p : ℝ)/log N := by linarith [ht.2]
    have hc0 : 0 < (1/2-δ)-log (p : ℝ)/log N := by linarith
    have hw := weight_nonneg hδ hδhi ht
    have hden := (hD N hND p hpp.1
      ((rpow_le_rpow_of_exponent_le hN1.le hb).trans hpp.2.1)).2.2
    have herr : 6*τ/((1/2-δ)-log (p : ℝ)/log N) ≤ 60*τ := by
      apply (div_le_iff₀ hc0).mpr
      have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 60*τ by positivity)
      nlinarith
    have heq :
        (wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ) /
          ((Nat.totient p : ℝ)*((1/2-δ)-log (p : ℝ)/log N)) =
        (weight δ (log p/log N)+6*τ/((1/2-δ)-log (p : ℝ)/log N)) *
          (1/(Nat.totient p : ℝ)) := by
      unfold weight
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq]
    calc
      _ ≤ (weight δ (log p/log N)+6*τ/((1/2-δ)-log (p : ℝ)/log N))*((1+τ)/p) :=
        mul_le_mul_of_nonneg_left hden (add_nonneg hw (by positivity))
      _ ≤ (weight δ (log p/log N)+60*τ)*((1+τ)/p) :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ highPrimes N δ r,
        (1+τ)*(weight δ (log p/log N)/(p : ℝ)+60*τ/(p : ℝ)) := sum_le_sum hterm
    _ ≤ ∑ p ∈ P, (1+τ)*(weight δ (log p/log N)/(p : ℝ)+60*τ/(p : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg high_subset_closed
      intro p hp _
      have hw := weight_nonneg hδ hδhi (hcoord p hp)
      positivity
    _ = (1+τ)*((∑ p ∈ P, weight δ (log p/log N)/(p : ℝ)) +
        60*τ*(∑ p ∈ P, 1/(p : ℝ))) := by
      rw [← mul_sum, sum_add_distrib, mul_sum]
      congr 2
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by
      have hh := hM N hNM ((1/2-δ)/2) r hb hrlo hrhi
      have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 60*τ by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1+τ)
      dsimp [P] at *
      linarith

theorem actual_high_with_tau {δ τ : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ r : ℝ, (1/2-δ)/2 ≤ r → r ≤ 1/3 → highCount N δ r ≤
        (4*(1+τ)^2*((∫ t in ((1/2-δ)/2)..r, weight δ t/t)+301*τ)+τ) *
          truncatedSixthMassScale N := by
  obtain ⟨TA,hTA4,hA⟩ := actual_high_density hδ hδhi
    (show 0 < exp eulerMascheroniConstant*τ/2 by positivity) hτ
  obtain ⟨TD,_hTD4,hD⟩ := high_density_normalized hδ.le hδhi hτ hτ1
  obtain ⟨TS,_hTS4,hS⟩ := high_weight_sum_upper hδ.le hδhi hτ
  obtain ⟨TQ,_hTQ4,hQ⟩ := weighted_prime_quadrature hτ
  obtain ⟨TL,_hTL4,hL⟩ := trueLi_upper hτ
  refine ⟨max TA (max TD (max TS (max TQ TL))),
    hTA4.trans (le_max_left _ _), ?_⟩
  intro N hN he r hrlo hrhi
  have hNA : TA ≤ N := (le_max_left _ _).trans hN
  have hND : TD ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNS : TS ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNQ : TQ ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNL : TL ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN4 := hTA4.trans hNA
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  have hcoef : 0 ≤ 4*logarithmicIntegral N*wuSingularSeries N/log N := by positivity
  let I := ∫ t in ((1/2-δ)/2)..r, weight δ t/t
  have hI : 0 ≤ I := high_integral_nonneg hδ.le hδhi hrlo hrhi
  have hquad := (abs_lt.mp (hQ N hNQ δ ((1/2-δ)/2) r hδ.le hδhi
    (by linarith) hrlo hrhi)).2
  have hsum := (hS N hNS r hrlo hrhi).trans
    (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ primesIcc ((N : ℝ)^((1/2-δ)/2)) ((N : ℝ)^r),
        weight δ (log p/log N)/(p : ℝ)) + 300*τ ≤ I+301*τ by dsimp [I]; linarith)
      (show 0 ≤ 1+τ by positivity))
  have hcoeff : 4*logarithmicIntegral N*wuSingularSeries N/log N ≤
      4*(1+τ)*truncatedSixthMassScale N := by
    calc
      _ ≤ 4*((1+τ)*(N : ℝ)/log N)*wuSingularSeries N/log N := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL N hNL) (by norm_num)) hC)
          hlog.le
      _ = _ := by unfold truncatedSixthMassScale; ring
  have hdensity := (hD N hND he r hrhi).trans (mul_le_mul_of_nonneg_left hsum hcoef)
  have hpaid := hdensity.trans (mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ (1+τ)*(I+301*τ) by positivity))
  have hactual := (hA N hNA he r hrhi).trans (add_le_add hpaid le_rfl)
  convert hactual using 1; ring

theorem polynomial_budget {B ε : ℝ} (_hB : 0 < B) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ I : ℝ, I ≤ B →
      4*(1+τ)^2*(I+301*τ)+τ ≤ 4*I+ε := by
  let f : ℝ → ℝ := fun t => 4*((1+t)^2-1)*B+1204*(1+t)^2*t+t
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  obtain ⟨η,hη,hclose⟩ := Metric.continuousAt_iff.mp hc ε hε
  let τ := min (η/2) 1
  have hτ : 0 < τ := lt_min (half_pos hη) (by norm_num)
  have hτη : τ < η := (min_le_left _ _).trans_lt (by linarith)
  have hf : f τ < ε := by
    have hh := hclose (show dist τ 0 < η by simpa only [Real.dist_eq, sub_zero, abs_of_pos hτ] using hτη)
    have hf0 : f 0 = 0 := by dsimp [f]; ring
    rw [Real.dist_eq, hf0, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  refine ⟨τ,hτ,min_le_right _ _, ?_⟩
  intro I hI
  have hn : 0 ≤ 4*((1+τ)^2-1) := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hI hn
  dsimp [f] at hf
  nlinarith

theorem actual_high_classical_upper {δ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ r : ℝ, (1/2-δ)/2 ≤ r → r ≤ 1/3 → highCount N δ r ≤
        (4*(∫ t in ((1/2-δ)/2)..r, weight δ t/t)+ε)*truncatedSixthMassScale N := by
  obtain ⟨B,hB,hbound⟩ := high_integral_uniform_bound
  obtain ⟨τ,hτ,hτ1,hbudget⟩ := polynomial_budget hB hε
  obtain ⟨T,hT4,hT⟩ := actual_high_with_tau hδ hδhi hτ hτ1
  refine ⟨T,hT4, ?_⟩
  intro N hN he r hrlo hrhi
  have hN4 := hT4.trans hN
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hscale : 0 ≤ truncatedSixthMassScale N := by unfold truncatedSixthMassScale; positivity
  exact (hT N hN he r hrlo hrhi).trans (mul_le_mul_of_nonneg_right
    (hbudget _ (hbound δ r hδ.le hδhi hrlo hrhi)) hscale)

end Wu2008DoubleSieve.SingleUpperHighQuadrature

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthClassicalQuadrature

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology

theorem classical_low_weighted_uniform (M K ε : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (f : ℝ → ℝ) (a b : ℝ),
      ContinuousOn f (Icc (1 / 15 : ℝ) (1 / 3)) →
      (∀ t ∈ Icc (1 / 15 : ℝ) (1 / 3), |f t| ≤ M) →
      (∀ x ∈ Icc (1 / 15 : ℝ) (1 / 3), ∀ y ∈ Icc (1 / 15 : ℝ) (1 / 3),
        |f x - f y| ≤ K * |x - y|) →
      1 / 15 ≤ a → a ≤ b → b ≤ 1 / 3 →
      |primeOrderedClosedSum N a b f - ∫ t in a..b, f t / t| < ε := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (ht.eventually (primeOrdered_weighted_uniform M K ε hM hK hε))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN f a b hc hbnd hlip ha hab hb
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  have hmap (t : ℝ) (ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
      (2 / 3) * t ∈ Icc (1 / 15 : ℝ) (1 / 3) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc' := hc.comp (by fun_prop :
    ContinuousOn (fun t : ℝ => (2 / 3) * t) (Icc (1 / 10 : ℝ) (1 / 2))) hmap
  have hlip' : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2),
      |f ((2 / 3) * x) - f ((2 / 3) * y)| ≤ K * |x - y| := by
    intro x hx y hy
    have h := hlip _ (hmap x hx) _ (hmap y hy)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h
    nlinarith [mul_nonneg hK (abs_nonneg (x - y))]
  have h := hT N ((le_max_right _ _).trans hN) (fun t => f ((2 / 3) * t))
    (3 / 2 * a) (3 / 2 * b) hc' (fun t ht => hbnd _ (hmap t ht)) hlip'
    (by linarith) (by linarith) (by linarith)
  rw [SingleUpperQuadrature.rescaled_integral] at h
  have he (t : ℝ) : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 * t) = (N : ℝ) ^ t := by
    rw [← rpow_mul hN0.le, show (2 / 3 : ℝ) * (3 / 2 * t) = t by ring]
  have htlog (p : ℕ) :
      (2 / 3) * (log (p : ℝ) / log ((N : ℝ) ^ (2 / 3 : ℝ))) = log p / log N := by
    rw [log_rpow hN0]
    field_simp
  simpa only [primeOrderedClosedSum, he, htlog] using h

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHSource

namespace Wu2008DoubleSieve.SingleUpperHSource

open Finset Set Real Filter SingleUpperCounts SingleUpperSplice SingleUpperLowPacking

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def effective (δ s : ℝ) : ℝ :=
  wuUpperCoefficient s - wuImprovementLimit true δ s

noncomputable def argument (δ t : ℝ) : ℝ :=
  ((1/2-δ)-t)/truncatedSixthLowerAlpha

theorem source {δ s η : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hs : 1 ≤ s) (hs10 : s ≤ 10) (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox 1 δ N i Δ V →
      wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
        (effective δ s + η) * boxTheta N ((N : ℝ)^(1/2-δ))
          (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT⟩ := wuImprovementLimit_sub_mem true 0 hδ hδhi hs hs10 hη
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN he i Δ V hbox
  have h := hT N ((le_max_right _ _).trans hN)
    ((le_max_left _ _).trans hN) he i Δ V hbox
  change wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
    (wuUpperCoefficient s - (wuImprovementLimit true δ s - η)) * _ at h
  convert h using 1
  dsimp [effective]
  ring

theorem effective_nonneg {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hs : 1 ≤ s) (hs10 : s ≤ 10) : 0 ≤ effective δ s :=
  sub_nonneg.mpr (wuImprovementLimit_bounds hδ hδhi hs hs10).2.1

theorem argument_bounds {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : truncatedSixthLowerAlpha/2 ≤ t) (htHi : t ≤ (1/2-δ)/2) :
    1 ≤ argument δ t ∧ argument δ t ≤ 10 := by
  have hα : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  constructor
  · apply (le_div_iff₀ hα).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  · apply (div_le_iff₀ hα).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith

theorem fixed_sample_cell {δ η q : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hη : 0 < η) (hq : truncatedSixthLowerAlpha/2 ≤ q) (hqHi : q ≤ (1/2-δ)/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ : ℝ, 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ a b : ℝ, q ≤ a → a ≤ b → b ≤ (1/2-δ)/2 →
        (N : ℝ)^b/Δ = (N : ℝ)^a →
      (∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^b),
        (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)) ≤
      (effective δ (argument δ q)+η) * boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ (fun _ : Fin 1 => (N : ℝ)^b)) := by
  have hs := argument_bounds hδ hδhi hq hqHi
  obtain ⟨T,hT4,hT⟩ := source hδ (by linarith) hs.1 hs.2 hη
  refine ⟨T,hT4,?_⟩
  intro N hN he Δ hΔlo hΔhi a b hqa hab hb hcell
  have hN4 := hT4.trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hv : ∀ _j : Fin 1, (N : ℝ)^(δ^(1+1)) ≤ (N : ℝ)^b := by
    intro _j
    apply rpow_le_rpow_of_exponent_le hN1
    have hd : δ^2 ≤ (1/100 : ℝ)^2 := pow_le_pow_left₀ hδ.le hδhi 2
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hpref : boxSquaredPrefixes ((N : ℝ)^(1/2-δ)) (fun _ : Fin 1 => (N : ℝ)^b) := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp
    rw [pow_two, ← rpow_add hN0]
    exact rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hbox := hT N hN he 1 Δ (fun _ : Fin 1 => (N : ℝ)^b)
    ⟨le_rfl,hΔlo,hΔhi,(fun _ _ _ => le_rfl),hv,hpref⟩
  have hw : convolutionWuWindows N Δ (fun _ : Fin 1 => (N : ℝ)^b) =
      (fun _ : Fin 1 => primeWindow N ((N : ℝ)^a) ((N : ℝ)^b)) := by
    funext j
    simp only [convolutionWuWindows,hcell]
  apply le_trans _ hbox
  rw [hw,phi_single]
  apply sum_le_sum
  intro p hp
  have hpa := (mem_primeWindow.mp hp).2.2.1
  have hpq := (rpow_le_rpow_of_exponent_le hN1 hqa).trans hpa
  exact (count_le_source N p _).trans (by
    exact_mod_cast sourceSieveCount_antitone N p (p*N)
      (cell_cutoff_le (by omega) (mem_primeWindow.mp hp).1.pos (by linarith) hpq))

theorem finite_samples {δ η : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hη : 0 < η) (Q : Finset ℝ)
    (hQ : ∀ q ∈ Q, truncatedSixthLowerAlpha/2 ≤ q ∧ q ≤ (1/2-δ)/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ q ∈ Q, ∀ Δ : ℝ, 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ a b : ℝ, q ≤ a → a ≤ b → b ≤ (1/2-δ)/2 →
        (N : ℝ)^b/Δ = (N : ℝ)^a →
      (∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^b),
        (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)) ≤
      (effective δ (argument δ q)+η) * boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ (fun _ : Fin 1 => (N : ℝ)^b)) := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨4,le_rfl,by simp⟩
  | @insert q Q hq ih =>
    obtain ⟨T,hT4,hT⟩ := fixed_sample_cell hδ hδhi hη
      (hQ q (mem_insert_self _ _)).1 (hQ q (mem_insert_self _ _)).2
    obtain ⟨S,hS4,hS⟩ := ih (fun x hx => hQ x (mem_insert_of_mem hx))
    refine ⟨max T S,hT4.trans (le_max_left _ _),?_⟩
    intro N hN he x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hT N ((le_max_left _ _).trans hN) he
    · exact hS N ((le_max_right _ _).trans hN) he x hx

end Wu2008DoubleSieve.SingleUpperHSource

end

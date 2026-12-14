import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart082

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalJointTailMass

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set MeasureTheory Filter

open scoped BigOperators Topology

noncomputable def geometricWeight {n : ℕ} (j : Fin n) (t : Fin n → ℝ) : ℝ :=
  continuousDensity t / t j

noncomputable def geometricMass {n : ℕ} (j : Fin n) (D : Set (Fin n → ℝ)) : ℝ :=
  ∫ t in D, geometricWeight j t

theorem geometricWeight_nonneg {n : ℕ} (j : Fin n) {t : Fin n → ℝ}
    (ht : t ∈ continuousCube n) : 0 ≤ geometricWeight j t :=
  div_nonneg (continuousDensity_nonneg ht) (by linarith [(ht j (mem_univ j)).1])

theorem geometricWeight_integrable {n : ℕ} (j : Fin n)
    {D : Set (Fin n → ℝ)} (hsub : D ⊆ continuousCube n) :
    IntegrableOn (geometricWeight j) D := by
  have hi : IntegrableOn (fun t : Fin n → ℝ => (1 / t j) * continuousDensity t)
      (continuousCube n) := by
    apply continuousDensity_mul_integrable (K := 10) (by fun_prop)
    intro t ht
    have hj : 0 < t j := by linarith [(ht j (mem_univ j)).1]
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hj)]
    apply (div_le_iff₀ hj).2
    linarith [(ht j (mem_univ j)).1]
  have he : (fun t : Fin n → ℝ => (1 / t j) * continuousDensity t) = geometricWeight j := by
    funext t
    simp [geometricWeight, div_eq_mul_inv, mul_comm]
  rw [he] at hi
  exact hi.mono_set hsub

theorem geometricMass_nonneg {n : ℕ} (j : Fin n) {D : Set (Fin n → ℝ)}
    (hD : MeasurableSet D) (hsub : D ⊆ continuousCube n) : 0 ≤ geometricMass j D := by
  exact setIntegral_nonneg hD (fun t ht => geometricWeight_nonneg j (hsub ht))

def massDomain20 (a2 a3 b : ℝ) : Set (Fin 5 → ℝ) :=
  {t | a2 ≤ t 0 ∧ t 0 ≤ a3 ∧ a3 ≤ t 1 ∧ Monotone t ∧ t 4 ≤ b}

def massDomain21 (a3 b : ℝ) : Set (Fin 6 → ℝ) :=
  {t | a3 ≤ t 0 ∧ Monotone t ∧ t 5 ≤ b}

theorem massDomain20_measurable (a2 a3 b : ℝ) : MeasurableSet (massDomain20 a2 a3 b) := by
  unfold massDomain20
  rw [← (D20_eq_of_tail (a2 := a2) (a3 := a3) (b := b) le_rfl)]
  exact HighNonunitLegal.D20_measurable a2 a3 b (a3 + 5*b)

theorem massDomain21_measurable (a3 b : ℝ) : MeasurableSet (massDomain21 a3 b) := by
  unfold massDomain21
  rw [← (D21_eq_of_tail (a3 := a3) (b := b) le_rfl)]
  exact HighNonunitLegal.D21_measurable a3 b (7*b)

theorem massDomain20_subset_cube {a2 a3 b : ℝ} (ha : 1/10 ≤ a2) (hb : b ≤ 1/2) :
    massDomain20 a2 a3 b ⊆ continuousCube 5 := by
  unfold massDomain20
  rw [← (D20_eq_of_tail (a2 := a2) (a3 := a3) (b := b) le_rfl)]
  exact HighNonunitLegal.D20_subset_cube ha hb

theorem massDomain21_subset_cube {a3 b : ℝ} (ha : 1/10 ≤ a3) (hb : b ≤ 1/2) :
    massDomain21 a3 b ⊆ continuousCube 6 := by
  unfold massDomain21
  rw [← (D21_eq_of_tail (a3 := a3) (b := b) le_rfl)]
  exact HighNonunitLegal.D21_subset_cube ha hb

def massDomainFour (b c e f : ℝ) : Fin 4 → Set (Fin 4 → ℝ) :=
  ![FourPrimeContinuous.D16 c e, FourPrimeContinuous.D17 c e f,
    FourPrimeContinuous.D18 c e f, FourPrimeContinuous.D19 b c e f]

theorem massDomainFour_measurable (b c e f : ℝ) (j : Fin 4) :
    MeasurableSet (massDomainFour b c e f j) := by
  have hall : ∀ j : Fin 4, MeasurableSet (massDomainFour b c e f j) := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨FourPrimeContinuous.D16_measurable c e,
      FourPrimeContinuous.D17_measurable c e f,
      FourPrimeContinuous.D18_measurable c e f,
      FourPrimeContinuous.D19_measurable b c e f⟩
  exact hall j

theorem massDomainFour_subset_cube {b c e f : ℝ}
    (hp : FourPrimeContinuous.CompactParameters b c e f) (j : Fin 4) :
    massDomainFour b c e f j ⊆ continuousCube 4 := by
  have hall : ∀ j : Fin 4, massDomainFour b c e f j ⊆ continuousCube 4 := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨FourPrimeContinuous.D16_subset_cube hp,
      FourPrimeContinuous.D17_subset_cube hp, FourPrimeContinuous.D18_subset_cube hp,
      FourPrimeContinuous.D19_subset_cube hp⟩
  exact hall j

noncomputable def lowerMass (p : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  geometricMass 1 (LowerTripleContinuous.D (1/p.S) (1/p.kappa1) (1/p.kappa2)
    (1/p.kappa3) (1/p.s) j)

noncomputable def highMass20 (p : SecondFunctionalParameters) : ℝ :=
  geometricMass 3 (massDomain20 (1/p.kappa2) (1/p.kappa3) (1/p.s))

noncomputable def highMass21 (p : SecondFunctionalParameters) : ℝ :=
  geometricMass 4 (massDomain21 (1/p.kappa3) (1/p.s))

noncomputable def fourMass (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  geometricMass 2 (massDomainFour (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) j)

noncomputable def M (p : SecondFunctionalParameters) : ℝ :=
  (∑ j : Fin 6, lowerMass p j) +
    ((highMass20 p + highMass21 p) + ∑ j : Fin 4, fourMass p j)

theorem M_nonneg (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : 0 ≤ M p := by
  obtain ⟨ha, haa, _, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have hl (j : Fin 6) : 0 ≤ lowerMass p j := geometricMass_nonneg 1
    (LowerTripleContinuous.D_measurable _ _ _ _ _ j)
    (LowerTripleContinuous.D_subset_cube (LowerTripleContinuous.mother_compact_parameters p hp hs) j)
  have hf (j : Fin 4) : 0 ≤ fourMass p j := geometricMass_nonneg 2
    (massDomainFour_measurable _ _ _ _ j)
    (massDomainFour_subset_cube (FourPrimeNonunit.legalK_mother_compact p hp hs) j)
  exact add_nonneg (Finset.sum_nonneg (fun j _ => hl j))
    (add_nonneg (add_nonneg (geometricMass_nonneg 3 (massDomain20_measurable _ _ _)
      (massDomain20_subset_cube ha hb))
      (geometricMass_nonneg 4 (massDomain21_measurable _ _)
        (massDomain21_subset_cube (ha.trans haa) hb)))
      (Finset.sum_nonneg (fun j _ => hf j)))

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassReductionRectangle

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass

open Set MeasureTheory

open scoped BigOperators

open SecondFunctionalJointTail

noncomputable def coordinateWeight {n : ℕ} (j i : Fin n) (x : ℝ) : ℝ :=
  (1 / x) * (if i = j then 1 / x else 1)

theorem weight_product {n : ℕ} (j : Fin n) (t : Fin n → ℝ) :
    geometricWeight j t = ∏ i, coordinateWeight j i (t i) := by
  unfold coordinateWeight
  rw [Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' ]
  simp only [Finset.mem_univ, ite_true]
  simp only [geometricWeight, continuousDensity, div_eq_mul_inv, one_mul]

theorem coordinate_integrable {n : ℕ} (j i : Fin n) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (coordinateWeight j i) (Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  change ContinuousOn (fun x => coordinateWeight j i x) (Icc a b)
  have hc : ContinuousOn (fun x : ℝ => 1 / x) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (ha.trans_le hx.1))
  by_cases h : i = j
  · simpa [coordinateWeight, h] using! hc.mul hc
  · simpa [coordinateWeight, h] using hc

theorem reciprocal_square_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (1 / x) * (1 / x)) = 1 / a - 1 / b := by
  have hc : ContinuousOn (fun x : ℝ => (1 / x) * (1 / x)) (Icc a b) := by
    have hi : ContinuousOn (fun x : ℝ => 1 / x) (Icc a b) :=
      continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (ha.trans_le hx.1))
    exact hi.mul hi
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => -(1 / y))
      ((1 / x) * (1 / x)) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hn : x ≠ 0 := ne_of_gt (ha.trans_le hx.1)
    convert! (hasDerivAt_inv hn).neg using 1
    · funext y
      simp only [Pi.neg_apply, one_div]
    · simp [one_div, pow_two]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc hab)
  simpa only [neg_sub_neg] using he

theorem coordinate_integral {n : ℕ} (j i : Fin n) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Icc a b, coordinateWeight j i x) =
      if i = j then 1 / a - 1 / b else Real.log (b / a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  by_cases h : i = j
  · simpa [coordinateWeight, h] using reciprocal_square_integral ha hab
  · simpa [coordinateWeight, h] using integral_one_div_of_pos ha (ha.trans_le hab)

theorem rectangle_integrable {n : ℕ} (j : Fin n) (A B : Fin n → ℝ)
    (hA : ∀ i, 0 < A i) :
    IntegrableOn (geometricWeight j) (continuousRectangle A B) := by
  change Integrable _ ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)
  rw [continuousRectangle, Measure.restrict_pi_pi]
  rw [show geometricWeight j = (fun t => ∏ i, coordinateWeight j i (t i)) from
    funext (weight_product j)]
  exact Integrable.fintype_prod (fun i => coordinate_integrable j i (hA i))

theorem rectangle_mass {n : ℕ} (j : Fin n) (A B : Fin n → ℝ)
    (hA : ∀ i, 0 < A i) (hAB : ∀ i, A i ≤ B i) :
    geometricMass j (continuousRectangle A B) =
      ∏ i, if i = j then 1 / A i - 1 / B i else Real.log (B i / A i) := by
  have _hi := rectangle_integrable j A B hA
  change (∫ t, geometricWeight j t
    ∂((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)) = _
  rw [continuousRectangle, Measure.restrict_pi_pi]
  simp_rw [weight_product]
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_congr rfl (fun i _ => coordinate_integral j i (hA i) (hAB i))

end Wu2008DoubleSieve.SecondFunctionalGeometricMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassReductionActual

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass

open Set MeasureTheory

open scoped BigOperators

open SecondFunctionalJointTail

theorem triple_rectangle_mass {a b c d e f : ℝ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f) :
    geometricMass 1 (continuousRectangle ![a,c,e] ![b,d,f]) =
      Real.log (b/a) * (1/c - 1/d) * Real.log (f/e) := by
  have hA : ∀ i : Fin 3, 0 < (![a,c,e] : Fin 3 → ℝ) i := by
    simpa only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Matrix.cons_val_zero, Matrix.cons_val_succ] using And.intro ha (And.intro hc he)
  have hAB : ∀ i : Fin 3, (![a,c,e] : Fin 3 → ℝ) i ≤ (![b,d,f] : Fin 3 → ℝ) i := by
    simpa only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Matrix.cons_val_zero, Matrix.cons_val_succ] using And.intro hab (And.intro hcd hef)
  rw [rectangle_mass 1 _ _ hA hAB]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change (if (0 : Fin 3) = 1 then 1/a - 1/b else Real.log (b/a)) *
    ((if (1 : Fin 3) = 1 then 1/c - 1/d else Real.log (d/c)) *
    (if (2 : Fin 3) = 1 then 1/e - 1/f else Real.log (f/e))) = _
  rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]
  ring

theorem lower_domain_three (a b c e f : ℝ) :
    LowerTripleContinuous.D a b c e f 3 = continuousRectangle ![a,b,c] ![b,c,f] := by
  ext t
  rw [(LowerTripleContinuous.D_six_literal a b c e f).2.2.2.1]
  simp only [mem_ofPred_eq, continuousRectangle, mem_pi, mem_univ, forall_const,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,_,_⟩
    exact ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩
  · rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h1.trans h2,h3.trans h4⟩

theorem lower_domain_five (a b c e f : ℝ) :
    LowerTripleContinuous.D a b c e f 5 = continuousRectangle ![b,c,e] ![c,e,f] := by
  ext t
  rw [(LowerTripleContinuous.D_six_literal a b c e f).2.2.2.2.2]
  simp only [mem_ofPred_eq, continuousRectangle, mem_pi, mem_univ, forall_const,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,_,_⟩
    exact ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩
  · rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h1.trans h2,h3.trans h4⟩

theorem lower_three_exact {a b c e f : ℝ}
    (hp : LowerTripleContinuous.CompactParameters a b c e f) :
    geometricMass 1 (LowerTripleContinuous.D a b c e f 3) =
      Real.log (b/a) * (1/b - 1/c) * Real.log (f/c) := by
  rcases hp with ⟨ha,hab,hbc,hce,hef,_hf⟩
  have ha0 : 0 < a := by linarith
  rw [lower_domain_three]
  exact triple_rectangle_mass ha0 (ha0.trans_le hab) (ha0.trans_le (hab.trans hbc))
    hab hbc (hce.trans hef)

theorem lower_five_exact {a b c e f : ℝ}
    (hp : LowerTripleContinuous.CompactParameters a b c e f) :
    geometricMass 1 (LowerTripleContinuous.D a b c e f 5) =
      Real.log (c/b) * (1/c - 1/e) * Real.log (f/e) := by
  rcases hp with ⟨ha,hab,hbc,hce,hef,_hf⟩
  have hb0 : 0 < b := by linarith
  rw [lower_domain_five]
  exact triple_rectangle_mass hb0 (hb0.trans_le hbc) (hb0.trans_le (hbc.trans hce))
    hbc hce hef

noncomputable def lowerThreeLog (p : SecondFunctionalParameters) : ℝ :=
  Real.log ((1/p.kappa1)/(1/p.S)) * (1/(1/p.kappa1) - 1/(1/p.kappa2)) *
    Real.log ((1/p.s)/(1/p.kappa2))

noncomputable def lowerFiveLog (p : SecondFunctionalParameters) : ℝ :=
  Real.log ((1/p.kappa2)/(1/p.kappa1)) * (1/(1/p.kappa2) - 1/(1/p.kappa3)) *
    Real.log ((1/p.s)/(1/p.kappa3))

theorem lowerMass_three (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : lowerMass p 3 = lowerThreeLog p :=
  lower_three_exact (LowerTripleContinuous.mother_compact_parameters p hp hs)

theorem lowerMass_five (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : lowerMass p 5 = lowerFiveLog p :=
  lower_five_exact (LowerTripleContinuous.mother_compact_parameters p hp hs)

theorem M_two_rows_exact (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    SecondFunctionalJointTail.M p = (lowerMass p 0 + lowerMass p 1 + lowerMass p 2 + lowerThreeLog p +
      lowerMass p 4 + lowerFiveLog p) +
      ((highMass20 p + highMass21 p) + ∑ j : Fin 4, fourMass p j) := by
  unfold SecondFunctionalJointTail.M
  congr 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change lowerMass p 0 + (lowerMass p 1 + (lowerMass p 2 + (lowerMass p 3 +
    (lowerMass p 4 + lowerMass p 5)))) = _
  rw [lowerMass_three p hp hs, lowerMass_five p hp hs]
  ring

end Wu2008DoubleSieve.SecondFunctionalGeometricMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassReductionLogFibres

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass

open Set MeasureTheory

theorem log_power_integral (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, Real.log (x/a)^n / x) =
      Real.log (b/a)^(n+1) / (n+1 : ℕ) := by
  have hlog : ContinuousOn (fun x : ℝ => Real.log (x/a)) (Icc a b) :=
    (continuousOn_id.div_const a).log
      (fun x hx => ne_of_gt (div_pos (ha.trans_le hx.1) ha))
  have hc : ContinuousOn (fun x : ℝ => Real.log (x/a)^n / x) (Icc a b) :=
    (hlog.pow n).div continuousOn_id (fun x hx => ne_of_gt (ha.trans_le hx.1))
  have hd : ∀ x ∈ uIcc a b, HasDerivAt
      (fun y : ℝ => Real.log (y/a)^(n+1) / (n+1 : ℕ))
      (Real.log (x/a)^n / x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (ha.trans_le hx.1)
    have hl : HasDerivAt (fun y : ℝ => Real.log (y/a)) (1/x) x := by
      convert! (Real.hasDerivAt_log (div_ne_zero hx0 ha.ne')).comp x
        ((hasDerivAt_id x).div_const a) using 1
      field_simp
    convert! (hl.pow (n+1)).div_const ((n+1 : ℕ) : ℝ) using 1
    simp only [Nat.add_sub_cancel]
    have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc hab)
  simpa only [div_self ha.ne', Real.log_one, zero_pow (Nat.succ_ne_zero n),
    zero_div, sub_zero] using h

theorem factorial_fibre_step (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, Real.log (x/a)^n / ((n.factorial : ℝ) * x)) =
      Real.log (b/a)^(n+1) / ((n+1).factorial : ℝ) := by
  calc
    _ = (1 / (n.factorial : ℝ)) * (∫ x in a..b, Real.log (x/a)^n / x) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _hx
      ring
    _ = _ := by
      rw [log_power_integral n ha hab, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

theorem log_kernel_integrable (j k : ℕ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ =>
      Real.log (x/a)^j * Real.log (b/x)^k / x^2) (Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  have hleft : ContinuousOn (fun x : ℝ => Real.log (x/a)) (Icc a b) :=
    (continuousOn_id.div_const a).log
      (fun x hx => ne_of_gt (div_pos (ha.trans_le hx.1) ha))
  have hx0 : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => ne_of_gt (ha.trans_le hx.1)
  have hright : ContinuousOn (fun x : ℝ => Real.log (b/x)) (Icc a b) :=
    (continuousOn_const.div continuousOn_id hx0).log
      (fun x hx => ne_of_gt (div_pos ((ha.trans_le hx.1).trans_le hx.2)
        (ha.trans_le hx.1)))
  exact ((hleft.pow j).mul (hright.pow k)).div (continuousOn_id.pow 2)
    (fun x hx => pow_ne_zero 2 (ne_of_gt (ha.trans_le hx.1)))

end Wu2008DoubleSieve.SecondFunctionalGeometricMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassOrderedBase

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass

open Set MeasureTheory

def orderedDomain (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, t i ∈ Icc a b) ∧ Monotone t}

noncomputable def pureOrderedMass (n : ℕ) (a b : ℝ) : ℝ :=
  ∫ t in orderedDomain n a b, continuousDensity t

noncomputable def selectedOrderedMass {n : ℕ} (j : Fin n) (a b : ℝ) : ℝ :=
  SecondFunctionalJointTail.geometricMass j (orderedDomain n a b)

theorem mem_orderedDomain {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) :
    t ∈ orderedDomain n a b ↔ (∀ i, a ≤ t i ∧ t i ≤ b) ∧ Monotone t := Iff.rfl

end Wu2008DoubleSieve.SecondFunctionalGeometricMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassOriginalBlocksCore

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.OriginalBlocks

open Set MeasureTheory

open scoped BigOperators

open SecondFunctionalJointTail

noncomputable def join (m n : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (m+n) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => ℝ) finSumFinEquiv)

theorem join_preserving (m n : ℕ) : MeasurePreserving (join m n) :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (m+n) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ℝ))

theorem join_apply (m n : ℕ) (z : (Fin m → ℝ) × (Fin n → ℝ)) :
    join m n z = Fin.append z.1 z.2 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [join, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm]

theorem integral_blocks {m n : ℕ} (D : Set (Fin (m+n) → ℝ))
    (A : Set (Fin m → ℝ)) (B : Set (Fin n → ℝ))
    (w : (Fin (m+n) → ℝ) → ℝ) (u : (Fin m → ℝ) → ℝ)
    (v : (Fin n → ℝ) → ℝ)
    (hD : join m n ⁻¹' D = A ×ˢ B)
    (hw : ∀ z, w (join m n z) = u z.1 * v z.2)
    (hu : IntegrableOn u A) (hv : IntegrableOn v B) :
    (∫ t in D, w t) = (∫ x in A, u x) * (∫ y in B, v y) := by
  rw [← (join_preserving m n).setIntegral_preimage_emb
    (join m n).measurableEmbedding, hD]
  simp_rw [hw]
  rw [MeasureTheory.Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [integral_prod _ (hu.mul_prod hv)]
  simp_rw [integral_const_mul, integral_mul_const]

theorem ordered_selected_integrable {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (geometricWeight j) (orderedDomain n a b) := by
  apply (rectangle_integrable j (fun _ => a) (fun _ => b) (fun _ => ha)).mono_set
  intro t ht i _hi
  exact ht.1 i

theorem ordered_pure_integrable (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn continuousDensity (orderedDomain n a b) := by
  have hi : IntegrableOn (@continuousDensity n) (continuousRectangle (fun _ => a) (fun _ => b)) := by
    change Integrable _ ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)
    rw [continuousRectangle, Measure.restrict_pi_pi]
    apply Integrable.fintype_prod
    intro i
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.div continuousOn_id
      (fun x hx => ne_of_gt (ha.trans_le hx.1))
  apply hi.mono_set
  intro t ht i _hi
  exact ht.1 i

theorem density_join {m n : ℕ} (z : (Fin m → ℝ) × (Fin n → ℝ)) :
    continuousDensity (join m n z) = continuousDensity z.1 * continuousDensity z.2 := by
  rw [join_apply]
  simp only [continuousDensity, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem weight_join_left {m n : ℕ} (j : Fin m) (z : (Fin m → ℝ) × (Fin n → ℝ)) :
    geometricWeight (j.castAdd n) (join m n z) =
      geometricWeight j z.1 * continuousDensity z.2 := by
  unfold geometricWeight
  rw [density_join, join_apply, Fin.append_left]
  ring

theorem weight_join_right {m n : ℕ} (j : Fin n) (z : (Fin m → ℝ) × (Fin n → ℝ)) :
    geometricWeight (j.natAdd m) (join m n z) =
      continuousDensity z.1 * geometricWeight j z.2 := by
  unfold geometricWeight
  rw [density_join, join_apply, Fin.append_right]
  ring

theorem mass_blocks_left {m n : ℕ} (j : Fin m) {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (D : Set (Fin (m+n) → ℝ))
    (hD : join m n ⁻¹' D = orderedDomain m a b ×ˢ orderedDomain n c d) :
    geometricMass (j.castAdd n) D = selectedOrderedMass j a b * pureOrderedMass n c d :=
  integral_blocks D _ _ _ _ _ hD (weight_join_left j)
    (ordered_selected_integrable j ha) (ordered_pure_integrable n hc)

theorem mass_blocks_right {m n : ℕ} (j : Fin n) {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (D : Set (Fin (m+n) → ℝ))
    (hD : join m n ⁻¹' D = orderedDomain m a b ×ˢ orderedDomain n c d) :
    geometricMass (j.natAdd m) D = pureOrderedMass m a b * selectedOrderedMass j c d :=
  integral_blocks D _ _ _ _ _ hD (weight_join_right j)
    (ordered_pure_integrable m ha) (ordered_selected_integrable j hc)

theorem pure_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    pureOrderedMass 1 a b = Real.log (b/a) := by
  unfold pureOrderedMass
  have h := ((volume_preserving_funUnique (Fin 1) ℝ).symm
    (MeasurableEquiv.funUnique (Fin 1) ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
    (@continuousDensity 1) (orderedDomain 1 a b)
  erw [← h]
  have hD : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' orderedDomain 1 a b = Icc a b := by
    ext x
    simp [orderedDomain, Fin.monotone_iff_le_succ, Fin.forall_fin_one]
  rw [hD]
  change (∫ x in Icc a b, ∏ _i : Fin 1, 1 / x) = _
  simp only [Fin.prod_univ_one]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact integral_one_div_of_pos ha (ha.trans_le hab)

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.OriginalBlocks

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassOriginalBlocksDomains

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.OriginalBlocks

open Set MeasureTheory

open SecondFunctionalJointTail

theorem ordered_endpoints {n : ℕ} (a b : ℝ) (t : Fin (n+1) → ℝ) :
    t ∈ orderedDomain (n+1) a b ↔ a ≤ t 0 ∧ Monotone t ∧ t (Fin.last n) ≤ b := by
  constructor
  · rintro ⟨hb, hm⟩
    exact ⟨(hb 0).1, hm, (hb (Fin.last n)).2⟩
  · rintro ⟨ha, hm, hb⟩
    exact ⟨fun i => ⟨ha.trans (hm (Fin.zero_le i)), (hm (Fin.le_last i)).trans hb⟩, hm⟩

theorem lower_zero_domain (a b c e f : ℝ) :
    join 2 1 ⁻¹' LowerTripleContinuous.D a b c e f 0 =
      orderedDomain 2 b c ×ˢ orderedDomain 1 c f := by
  ext z
  rw [(LowerTripleContinuous.D_six_literal a b c e f).1]
  simp only [mem_preimage, mem_ofPred_eq, join_apply, mem_prod, ordered_endpoints,
    Fin.monotone_iff_le_succ, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, true_and]
  dsimp [Fin.append, Fin.addCases]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨⟨h0,h6,h3⟩,h4,h5⟩
  · rintro ⟨⟨h0,h1,h2⟩,h3,h4⟩
    exact ⟨h0,h1.trans h2,h0.trans h1,h2,h3,h4,h1,h2.trans h3⟩

theorem lower_one_domain (a b c e f : ℝ) :
    join 1 2 ⁻¹' LowerTripleContinuous.D a b c e f 1 =
      orderedDomain 1 b c ×ˢ orderedDomain 2 c e := by
  ext z
  rw [(LowerTripleContinuous.D_six_literal a b c e f).2.1]
  simp only [mem_preimage, mem_ofPred_eq, join_apply, mem_prod, ordered_endpoints,
    Fin.monotone_iff_le_succ, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, true_and]
  dsimp [Fin.append, Fin.addCases]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨⟨h0,h1⟩,h2,h7,h5⟩
  · rintro ⟨⟨h0,h1⟩,h2,h3,h4⟩
    exact ⟨h0,h1,h2,h3.trans h4,h2.trans h3,h4,h1.trans h2,h3⟩

theorem lower_two_domain (a b c e f : ℝ) (hbe : b ≤ e) :
    join 2 1 ⁻¹' LowerTripleContinuous.D a b c e f 2 =
      orderedDomain 2 a b ×ˢ orderedDomain 1 e f := by
  ext z
  rw [(LowerTripleContinuous.D_six_literal a b c e f).2.2.1]
  simp only [mem_preimage, mem_ofPred_eq, join_apply, mem_prod, ordered_endpoints,
    Fin.monotone_iff_le_succ, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, true_and]
  dsimp [Fin.append, Fin.addCases]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨⟨h0,h6,h3⟩,h4,h5⟩
  · rintro ⟨⟨h0,h1,h2⟩,h3,h4⟩
    exact ⟨h0,h1.trans h2,h0.trans h1,h2,h3,h4,h1,h2.trans (hbe.trans h3)⟩

theorem lower_four_domain (a b c e f : ℝ) (hbc : b ≤ c) :
    join 1 2 ⁻¹' LowerTripleContinuous.D a b c e f 4 =
      orderedDomain 1 a b ×ˢ orderedDomain 2 c f := by
  ext z
  rw [(LowerTripleContinuous.D_six_literal a b c e f).2.2.2.2.1]
  simp only [mem_preimage, mem_ofPred_eq, join_apply, mem_prod, ordered_endpoints,
    Fin.monotone_iff_le_succ, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, true_and]
  dsimp [Fin.append, Fin.addCases]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨⟨h0,h1⟩,h2,h7,h5⟩
  · rintro ⟨⟨h0,h1⟩,h2,h3,h4⟩
    exact ⟨h0,h1,h2,h3.trans h4,h2.trans h3,h4,h1.trans (hbc.trans h2),h3⟩

theorem high_twenty_domain (c e f : ℝ) :
    join 1 4 ⁻¹' massDomain20 c e f = orderedDomain 1 c e ×ˢ orderedDomain 4 e f := by
  ext z
  simp only [mem_preimage, massDomain20, mem_ofPred_eq, join_apply, mem_prod,
    ordered_endpoints, Fin.monotone_iff_le_succ, Fin.forall_fin_succ,
    Fin.forall_fin_zero, and_true, true_and]
  dsimp [Fin.append, Fin.addCases]
  constructor
  · rintro ⟨h0,h1,h2,⟨h3,h4,h5,h6⟩,h7⟩
    exact ⟨⟨h0,h1⟩,h2,⟨h4,h5,h6⟩,h7⟩
  · rintro ⟨⟨h0,h1⟩,h2,⟨h3,h4,h5⟩,h6⟩
    exact ⟨h0,h1,h2,⟨h1.trans h2,h3,h4,h5⟩,h6⟩

theorem high_twenty_one_domain (e f : ℝ) : massDomain21 e f = orderedDomain 6 e f := by
  ext t
  exact (ordered_endpoints e f t).symm

theorem four_sixteen_domain (c e : ℝ) : FourPrimeContinuous.D16 c e = orderedDomain 4 c e := by
  ext t
  simp only [FourPrimeContinuous.D16, mem_ofPred_eq, ordered_endpoints,
    Fin.monotone_iff_le_succ, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  dsimp
  simp only [and_assoc]

theorem four_seventeen_domain (c e f : ℝ) :
    join 3 1 ⁻¹' FourPrimeContinuous.D17 c e f =
      orderedDomain 3 c e ×ˢ orderedDomain 1 e f := by
  ext z
  simp only [mem_preimage, FourPrimeContinuous.D17, mem_ofPred_eq, join_apply,
    mem_prod, ordered_endpoints, Fin.monotone_iff_le_succ, Fin.forall_fin_succ,
    Fin.forall_fin_zero, and_true, true_and]
  dsimp [Fin.append, Fin.addCases]
  simp only [and_assoc]
  rfl

theorem four_eighteen_domain (c e f : ℝ) :
    join 2 2 ⁻¹' FourPrimeContinuous.D18 c e f =
      orderedDomain 2 c e ×ˢ orderedDomain 2 e f := by
  ext z
  simp only [mem_preimage, FourPrimeContinuous.D18, mem_ofPred_eq, join_apply,
    mem_prod, ordered_endpoints, Fin.monotone_iff_le_succ, Fin.forall_fin_succ,
    Fin.forall_fin_zero, and_true]
  dsimp [Fin.append, Fin.addCases]
  simp only [and_assoc]

theorem four_nineteen_domain (b c e f : ℝ) (hce : c ≤ e) :
    join 1 3 ⁻¹' FourPrimeContinuous.D19 b c e f =
      orderedDomain 1 b c ×ˢ orderedDomain 3 e f := by
  ext z
  simp only [mem_preimage, FourPrimeContinuous.D19, mem_ofPred_eq, join_apply,
    mem_prod, ordered_endpoints, Fin.monotone_iff_le_succ, Fin.forall_fin_succ,
    Fin.forall_fin_zero, and_true, true_and, hce]
  dsimp [Fin.append, Fin.addCases]
  simp only [and_assoc]

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.OriginalBlocks

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassSelectedFibresBasic

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

open Set MeasureTheory

open scoped BigOperators

open SecondFunctionalJointTail

theorem orderedDomain_closed (n : ℕ) (a b : ℝ) : IsClosed (orderedDomain n a b) := by
  have he : orderedDomain n a b =
      (⋂ i : Fin n, {x | x i ∈ Icc a b}) ∩
      (⋂ i : Fin n, ⋂ k : Fin n, ⋂ (_ : i ≤ k), {x | x i ≤ x k}) := by
    ext x
    simp only [orderedDomain, mem_ofPred_eq, mem_inter_iff, mem_iInter, Monotone]
  rw [he]
  exact (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter
    (isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply k))

theorem orderedDomain_measurable (n : ℕ) (a b : ℝ) :
    MeasurableSet (orderedDomain n a b) := (orderedDomain_closed n a b).measurableSet

theorem orderedDomain_subset_rectangle (n : ℕ) (a b : ℝ) :
    orderedDomain n a b ⊆ continuousRectangle (fun _ => a) (fun _ => b) := by
  intro x hx i _
  exact hx.1 i

theorem selected_integrable {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (geometricWeight j) (orderedDomain n a b) :=
  (rectangle_integrable j (fun _ => a) (fun _ => b) (fun _ => ha)).mono_set
    (orderedDomain_subset_rectangle n a b)

theorem pure_integrable (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn continuousDensity (orderedDomain n a b) := by
  have hi : IntegrableOn continuousDensity
      (continuousRectangle (fun _ : Fin n => a) (fun _ => b)) := by
    change Integrable _ ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)
    rw [continuousRectangle, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun _ =>
      (continuousOn_const.div continuousOn_id
        (fun x (hx : x ∈ Icc a b) => ne_of_gt (ha.trans_le hx.1))).integrableOn_Icc)
  exact hi.mono_set (orderedDomain_subset_rectangle n a b)

theorem pure_zero (a b : ℝ) : pureOrderedMass 0 a b = 1 := by
  have hd : orderedDomain 0 a b = univ := by
    ext x
    simp [orderedDomain, Monotone]
  simp [pureOrderedMass, hd, continuousDensity, Fin.prod_univ_zero, Measure.real, volume_pi]

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassOrderedPure

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.OrderedPure

open Set MeasureTheory

open scoped BigOperators

theorem orderedDomain_measurable (n : ℕ) (a b : ℝ) :
    MeasurableSet (orderedDomain n a b) := by
  have he : orderedDomain n a b =
      (⋂ i, {t : Fin n → ℝ | t i ∈ Icc a b}) ∩
      (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {t : Fin n → ℝ | t i ≤ t j}) := by
    ext t
    simp only [orderedDomain, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rfl
  rw [he]
  exact (MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))

theorem pure_rectangle_integrable (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (continuousDensity (n := n)) (Set.pi Set.univ (fun _ => Icc a b)) := by
  change Integrable _ ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _)
  rw [Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ =>
    (continuousOn_const.div continuousOn_id
      (fun x (hx : x ∈ Icc a b) => ne_of_gt (ha.trans_le hx.1))).integrableOn_Icc)

theorem pureOrderedMass_integrable (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (continuousDensity (n := n)) (orderedDomain n a b) := by
  apply (pure_rectangle_integrable n (b := b) ha).mono_set
  intro t ht i _
  exact ht.1 i

theorem pureOrderedMass_zero (a b : ℝ) : pureOrderedMass 0 a b = 1 := by
  have he : orderedDomain 0 a b = Set.univ := by
    ext t
    simp only [mem_orderedDomain, mem_univ, iff_true]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  simp [pureOrderedMass, he, continuousDensity, Fin.prod_univ_zero, measureReal_def,
    show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.pi_empty_univ]

theorem mem_orderedDomain_snoc {n : ℕ} (a b x : ℝ) (t : Fin n → ℝ) :
    Fin.snoc t x ∈ orderedDomain (n+1) a b ↔
      x ∈ Icc a b ∧ t ∈ orderedDomain n a x := by
  constructor
  · rintro ⟨hb, hm⟩
    refine ⟨by simpa using hb (Fin.last n), ?_, ?_⟩
    · intro i
      exact ⟨by simpa using (hb i.castSucc).1,
        by simpa using hm (Fin.le_last i.castSucc)⟩
    · intro i j hij
      simpa using hm (Fin.castSucc_le_castSucc_iff.mpr hij)
  · rintro ⟨hx, ht, hm⟩
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using And.intro (ht j).1 ((ht j).2.trans hx.2)
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun jj => ?_) j
      · intro _
        refine Fin.lastCases ?_ (fun ii => ?_) i
        · simp only [Fin.snoc_last, le_refl]
        · simpa using (ht ii).2
      · refine Fin.lastCases ?_ (fun ii => ?_) i
        · intro h
          have : (Fin.last n : Fin (n+1)) ≤ jj.castSucc := h
          have hj := jj.isLt
          simp only [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc] at this
          omega
        · intro h
          simpa using hm (Fin.castSucc_le_castSucc_iff.mp h)

theorem continuousDensity_snoc {n : ℕ} (t : Fin n → ℝ) (x : ℝ) :
    continuousDensity (Fin.snoc t x) = continuousDensity t * (1/x) := by
  simp [continuousDensity, Fin.prod_univ_castSucc, mul_comm]

theorem integral_last_coordinate {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : Integrable f) :
    (∫ t, f t) = ∫ x : ℝ, ∫ t : Fin n → ℝ, f (Fin.snoc t x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  have he (p : ℝ × (Fin n → ℝ)) : e p = Fin.snoc p.2 p.1 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_last']
  have hp : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.snoc p.2 p.1)) := by
    simpa only [Function.comp_def, he] using
      (hp.integrable_comp_emb e.measurableEmbedding).mpr hf
  calc
    _ = ∫ p : ℝ × (Fin n → ℝ), f (Fin.snoc p.2 p.1) := by
      simpa only [he] using (hp.integral_comp' f).symm
    _ = _ := integral_prod _ hi

private theorem wu1032_indicator_snoc {n : ℕ} (a b x : ℝ) (t : Fin n → ℝ) :
    (orderedDomain (n+1) a b).indicator continuousDensity (Fin.snoc t x) =
      (Icc a b).indicator
        (fun y => (orderedDomain n a y).indicator continuousDensity t * (1/y)) x := by
  classical
  by_cases hx : x ∈ Icc a b
  · by_cases ht : t ∈ orderedDomain n a x
    · simp [hx, ht, mem_orderedDomain_snoc, continuousDensity_snoc]
    · simp [hx, ht, mem_orderedDomain_snoc]
  · simp [hx, mem_orderedDomain_snoc]

theorem pureOrderedMass_succ (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    pureOrderedMass (n+1) a b = ∫ x in Icc a b, pureOrderedMass n a x * (1/x) := by
  rw [pureOrderedMass, ← integral_indicator (orderedDomain_measurable (n+1) a b)]
  rw [integral_last_coordinate _
    ((pureOrderedMass_integrable (n+1) (b := b) ha).integrable_indicator
      (orderedDomain_measurable (n+1) a b))]
  simp_rw [wu1032_indicator_snoc]
  calc
    _ = ∫ x : ℝ, (Icc a b).indicator (fun y => pureOrderedMass n a y * (1/y)) x := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ Icc a b
      · simp only [indicator_of_mem hx]
        rw [integral_mul_const, integral_indicator (orderedDomain_measurable n a x)]
        rfl
      · simp only [indicator_of_notMem hx, integral_zero]
    _ = _ := integral_indicator measurableSet_Icc

theorem pureOrderedMass_eq_log (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    pureOrderedMass n a b = Real.log (b/a)^n / (n.factorial : ℝ) := by
  induction n generalizing b with
  | zero => simp [pureOrderedMass_zero]
  | succ n ih =>
    rw [pureOrderedMass_succ n ha]
    calc
      _ = ∫ x in Icc a b, Real.log (x/a)^n / ((n.factorial : ℝ) * x) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        dsimp only
        rw [ih hx.1]
        ring
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
        exact factorial_fibre_step n ha hab

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.OrderedPure

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassSelectedFibresCoordinates

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

open Set MeasureTheory

open scoped BigOperators

open SecondFunctionalJointTail

def coordinates (m k : ℕ) :
    (ℝ × (Fin m → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (m + (k + 1)) → ℝ) where
  toFun p := Fin.append p.2.1 (Fin.cons p.1 p.2.2)
  invFun x := (x (Fin.natAdd m 0), (fun i => x (Fin.castAdd (k+1) i)),
    fun i => x (Fin.natAdd m i.succ))
  left_inv p := by
    rcases p with ⟨t,l,r⟩
    simp
  right_inv x := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · cases i using Fin.cases <;> simp
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using! (measurable_pi_apply i).comp measurable_snd.fst
    · cases i using Fin.cases with
      | zero => simpa using (measurable_fst : Measurable (fun p :
          ℝ × (Fin m → ℝ) × (Fin k → ℝ) => p.1))
      | succ i => simpa using! (measurable_pi_apply i).comp measurable_snd.snd
  measurable_invFun := by
    exact (measurable_pi_apply _).prodMk
      ((measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))

theorem coordinates_apply (m k : ℕ) (p : ℝ × (Fin m → ℝ) × (Fin k → ℝ)) :
    coordinates m k p = Fin.append p.2.1 (Fin.cons p.1 p.2.2) := rfl

theorem coordinates_preserving (m k : ℕ) : MeasurePreserving (coordinates m k) := by
  refine ⟨(coordinates m k).measurable, ?_⟩
  change Measure.map (coordinates m k) volume = Measure.pi (fun _ => volume)
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [(coordinates m k).map_apply]
  have he : coordinates m k ⁻¹' univ.pi s =
      s (Fin.natAdd m 0) ×ˢ
      ((univ.pi fun i => s (Fin.castAdd (k+1) i)) ×ˢ
      (univ.pi fun i => s (Fin.natAdd m i.succ))) := by
    ext p
    simp only [mem_preimage, mem_pi, mem_univ, forall_const, coordinates_apply,
      Fin.forall_fin_add, Fin.forall_fin_succ, Fin.append_left, Fin.append_right,
      Fin.cons_zero, Fin.cons_succ, mem_prod]
    tauto
  simp only [he, Measure.volume_eq_prod, volume_pi, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_add, Fin.prod_univ_succ]
  ac_rfl

theorem coordinates_density (m k : ℕ) (p : ℝ × (Fin m → ℝ) × (Fin k → ℝ)) :
    geometricWeight (Fin.natAdd m (0 : Fin (k+1))) (coordinates m k p) =
      continuousDensity p.2.1 * continuousDensity p.2.2 / p.1^2 := by
  simp only [geometricWeight, coordinates_apply, continuousDensity,
    Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  ring

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassSelectedFibresDomain

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

open Set MeasureTheory

open scoped BigOperators

open SecondFunctionalJointTail

private theorem wu1035_monotone_append_iff {m n : ℕ} (l : Fin m → ℝ) (r : Fin n → ℝ) :
    Monotone (Fin.append l r) ↔ Monotone l ∧ Monotone r ∧ ∀ i j, l i ≤ r j := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      simpa using h (show Fin.castAdd n i ≤ Fin.castAdd n j from hij)
    · intro i j hij
      simpa using h (show Fin.natAdd m i ≤ Fin.natAdd m j by simpa using hij)
    · intro i j
      have hij : Fin.castAdd n i ≤ Fin.natAdd m j := by
        simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
      simpa using h hij
  · rintro ⟨hl,hr,hcross⟩ i j hij
    revert j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hij
        simpa using hl hij
      · intro _
        simpa using hcross i j
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hij
        have := j.isLt
        simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij
        omega
      · intro hij
        have hij' : i ≤ j := by simpa using hij
        simpa using hr hij'

private theorem wu1035_monotone_cons_iff {k : ℕ} (t : ℝ) (r : Fin k → ℝ) :
    Monotone (Fin.cons t r) ↔ Monotone r ∧ ∀ i, t ≤ r i := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simpa using h (show i.succ ≤ j.succ by simpa using hij)
    · simpa using h (Fin.zero_le i.succ)
  · rintro ⟨hr,ht⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j => simpa using ht j
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j => simpa using hr (Fin.succ_le_succ_iff.mp hij)

theorem coordinates_domain (m k : ℕ) (a b : ℝ)
    (p : ℝ × (Fin m → ℝ) × (Fin k → ℝ)) :
    coordinates m k p ∈ orderedDomain (m + (k+1)) a b ↔
      p.1 ∈ Icc a b ∧ p.2.1 ∈ orderedDomain m a p.1 ∧
      p.2.2 ∈ orderedDomain k p.1 b := by
  rcases p with ⟨t,l,r⟩
  simp only [coordinates_apply, orderedDomain, mem_ofPred_eq, Fin.forall_fin_add,
    Fin.forall_fin_succ, Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ,
    wu1035_monotone_append_iff, wu1035_monotone_cons_iff]
  constructor
  · rintro ⟨⟨hlb,htb,hrb⟩,hl,⟨hr,htr⟩,hlr⟩
    refine ⟨htb, ⟨fun i => ⟨(hlb i).1, ?_⟩,hl⟩, ⟨fun i => ⟨htr i,(hrb i).2⟩,hr⟩⟩
    exact (hlr i).1
  · rintro ⟨htb,⟨hlb,hl⟩,⟨hrb,hr⟩⟩
    refine ⟨⟨fun i => ⟨(hlb i).1,(hlb i).2.trans htb.2⟩, htb,
      fun i => ⟨htb.1.trans (hrb i).1,(hrb i).2⟩⟩,
      hl, ⟨hr,fun i => (hrb i).1⟩, ?_⟩
    intro i
    exact ⟨(hlb i).2,fun j => (hlb i).2.trans (hrb j).1⟩

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassSelectedFibresFubini

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

open Set MeasureTheory

open scoped BigOperators

open SecondFunctionalJointTail

noncomputable def fibreKernel (m k : ℕ) (a b : ℝ)
    (p : ℝ × (Fin m → ℝ) × (Fin k → ℝ)) : ℝ :=
  (Icc a b).indicator (fun t =>
    (orderedDomain m a t).indicator continuousDensity p.2.1 *
    (orderedDomain k t b).indicator continuousDensity p.2.2 / t^2) p.1

theorem coordinates_indicator (m k : ℕ) (a b : ℝ)
    (p : ℝ × (Fin m → ℝ) × (Fin k → ℝ)) :
    (orderedDomain (m+(k+1)) a b).indicator
      (geometricWeight (Fin.natAdd m (0 : Fin (k+1)))) (coordinates m k p) =
    fibreKernel m k a b p := by
  classical
  unfold fibreKernel
  rw [indicator_apply, coordinates_domain]
  by_cases ht : p.1 ∈ Icc a b
  · by_cases hl : p.2.1 ∈ orderedDomain m a p.1
    · by_cases hr : p.2.2 ∈ orderedDomain k p.1 b
      · simp only [ht, hl, hr, and_self, ite_true, indicator_of_mem, coordinates_density]
      · simp [ht, hl, hr]
    · simp [ht, hl]
  · simp [ht]

theorem fibreKernel_integrable (m k : ℕ) {a b : ℝ} (ha : 0 < a) :
    Integrable (fibreKernel m k a b) := by
  have hi := (selected_integrable (Fin.natAdd m (0 : Fin (k+1))) ha).integrable_indicator
    (orderedDomain_measurable _ a b)
  have hc := ((coordinates_preserving m k).integrable_comp_emb
    (coordinates m k).measurableEmbedding).mpr hi
  simpa only [Function.comp_def, coordinates_indicator] using hc

theorem fibreKernel_inner (m k : ℕ) (a b t : ℝ) :
    (∫ q : (Fin m → ℝ) × (Fin k → ℝ), fibreKernel m k a b (t,q)) =
      (Icc a b).indicator (fun t => pureOrderedMass m a t * pureOrderedMass k t b / t^2) t := by
  classical
  by_cases ht : t ∈ Icc a b
  · simp only [fibreKernel, ht, indicator_of_mem]
    rw [integral_div]
    change (∫ q, (orderedDomain m a t).indicator continuousDensity q.1 *
        (orderedDomain k t b).indicator continuousDensity q.2
        ∂((volume : Measure (Fin m → ℝ)).prod volume)) / t^2 = _
    rw [integral_prod_mul, integral_indicator (orderedDomain_measurable m a t),
      integral_indicator (orderedDomain_measurable k t b)]
    rfl
  · simp [fibreKernel, ht]

theorem selectedOrderedMass_fibre_add (m k : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    selectedOrderedMass (Fin.natAdd m (0 : Fin (k+1))) a b =
      ∫ t in a..b, pureOrderedMass m a t * pureOrderedMass k t b / t^2 := by
  change (∫ x in orderedDomain (m+(k+1)) a b,
    geometricWeight (Fin.natAdd m (0 : Fin (k+1))) x) = _
  rw [← integral_indicator (orderedDomain_measurable _ a b),
    ← (coordinates_preserving m k).integral_comp']
  simp only [coordinates_indicator]
  rw [show (volume : Measure (ℝ × (Fin m → ℝ) × (Fin k → ℝ))) =
      (volume : Measure ℝ).prod volume from rfl]
  rw [integral_prod _ (fibreKernel_integrable m k ha)]
  simp_rw [fibreKernel_inner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassSelectedFibres

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

open Set MeasureTheory

open scoped BigOperators

theorem selectedOrderedMass_fibre {n : ℕ} (j : Fin n) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    selectedOrderedMass j a b =
      ∫ t in a..b, pureOrderedMass j.val a t *
        pureOrderedMass (n-1-j.val) t b / t^2 := by
  rcases j with ⟨m,hm⟩
  obtain ⟨k,hk⟩ : ∃ k, n = m+(k+1) := ⟨n-1-m, by omega⟩
  subst n
  have hj : (⟨m,hm⟩ : Fin (m+(k+1))) = Fin.natAdd m (0 : Fin (k+1)) := by
    apply Fin.ext
    simp
  have hd : m+(k+1)-1-m = k := by omega
  simpa only [Fin.val_mk, hd, hj] using selectedOrderedMass_fibre_add m k ha hab

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.SelectedFibres

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassOriginalBlocks

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.OriginalBlocks

open Set MeasureTheory

open scoped BigOperators

open SecondFunctionalJointTail

theorem lowerMass_zero_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    lowerMass p 0 = selectedOrderedMass (1 : Fin 2) (1/p.kappa1) (1/p.kappa2) *
      Real.log ((1/p.s)/(1/p.kappa2)) := by
  obtain ⟨ha,hab,hbc,hce,hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have hb : 0 < 1/p.kappa1 := by linarith
  have hc : 0 < 1/p.kappa2 := hb.trans_le hbc
  simpa only [pure_one hc (hce.trans hef)] using!
    mass_blocks_left (1 : Fin 2) hb hc _
      (lower_zero_domain (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s))

theorem lowerMass_one_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    lowerMass p 1 = Real.log ((1/p.kappa2)/(1/p.kappa1)) *
      selectedOrderedMass (0 : Fin 2) (1/p.kappa2) (1/p.kappa3) := by
  obtain ⟨ha,hab,hbc,_hce,_hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have hb : 0 < 1/p.kappa1 := by linarith
  have hc : 0 < 1/p.kappa2 := hb.trans_le hbc
  simpa only [pure_one hb hbc] using!
    mass_blocks_right (0 : Fin 2) hb hc _
      (lower_one_domain (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s))

theorem lowerMass_two_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    lowerMass p 2 = selectedOrderedMass (1 : Fin 2) (1/p.S) (1/p.kappa1) *
      Real.log ((1/p.s)/(1/p.kappa3)) := by
  obtain ⟨ha,hab,hbc,hce,hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have ha0 : 0 < 1/p.S := by linarith
  have he : 0 < 1/p.kappa3 := ha0.trans_le (hab.trans (hbc.trans hce))
  simpa only [pure_one he hef] using!
    mass_blocks_left (1 : Fin 2) ha0 he _
      (lower_two_domain (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s)
        (hbc.trans hce))

theorem lowerMass_three_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : lowerMass p 3 = lowerThreeLog p := lowerMass_three p hp hs

theorem lowerMass_four_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    lowerMass p 4 = Real.log ((1/p.kappa1)/(1/p.S)) *
      selectedOrderedMass (0 : Fin 2) (1/p.kappa2) (1/p.s) := by
  obtain ⟨ha,hab,hbc,_hce,_hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have ha0 : 0 < 1/p.S := by linarith
  have hc : 0 < 1/p.kappa2 := ha0.trans_le (hab.trans hbc)
  simpa only [pure_one ha0 hab] using!
    mass_blocks_right (0 : Fin 2) ha0 hc _
      (lower_four_domain (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) hbc)

theorem lowerMass_five_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : lowerMass p 5 = lowerFiveLog p := lowerMass_five p hp hs

theorem highMass20_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    highMass20 p = Real.log ((1/p.kappa3)/(1/p.kappa2)) *
      selectedOrderedMass (2 : Fin 4) (1/p.kappa3) (1/p.s) := by
  obtain ⟨ha,hab,hbc,hce,_hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have hc : 0 < 1/p.kappa2 := by linarith
  have he : 0 < 1/p.kappa3 := hc.trans_le hce
  simpa only [pure_one hc hce] using!
    mass_blocks_right (2 : Fin 4) hc he _
      (high_twenty_domain (1/p.kappa2) (1/p.kappa3) (1/p.s))

theorem highMass21_blocks (p : SecondFunctionalParameters) :
    highMass21 p = selectedOrderedMass (4 : Fin 6) (1/p.kappa3) (1/p.s) := by
  unfold highMass21 selectedOrderedMass
  rw [high_twenty_one_domain]

theorem fourMass_zero_blocks (p : SecondFunctionalParameters) :
    fourMass p 0 = selectedOrderedMass (2 : Fin 4) (1/p.kappa2) (1/p.kappa3) := by
  change geometricMass 2 (FourPrimeContinuous.D16 _ _) = _
  rw [four_sixteen_domain]
  rfl

theorem fourMass_one_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    fourMass p 1 = selectedOrderedMass (2 : Fin 3) (1/p.kappa2) (1/p.kappa3) *
      Real.log ((1/p.s)/(1/p.kappa3)) := by
  obtain ⟨ha,hab,hbc,hce,hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have hc : 0 < 1/p.kappa2 := by linarith
  have he : 0 < 1/p.kappa3 := hc.trans_le hce
  simpa only [pure_one he hef] using!
    mass_blocks_left (2 : Fin 3) hc he _
      (four_seventeen_domain (1/p.kappa2) (1/p.kappa3) (1/p.s))

theorem fourMass_two_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    fourMass p 2 = pureOrderedMass 2 (1/p.kappa2) (1/p.kappa3) *
      selectedOrderedMass (0 : Fin 2) (1/p.kappa3) (1/p.s) := by
  obtain ⟨ha,hab,hbc,hce,_hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have hc : 0 < 1/p.kappa2 := by linarith
  have he : 0 < 1/p.kappa3 := hc.trans_le hce
  exact mass_blocks_right (0 : Fin 2) hc he _
    (four_eighteen_domain (1/p.kappa2) (1/p.kappa3) (1/p.s))

theorem fourMass_three_blocks (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    fourMass p 3 = Real.log ((1/p.kappa2)/(1/p.kappa1)) *
      selectedOrderedMass (1 : Fin 3) (1/p.kappa3) (1/p.s) := by
  obtain ⟨ha,hab,hbc,hce,_hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have hb : 0 < 1/p.kappa1 := by linarith
  have he : 0 < 1/p.kappa3 := hb.trans_le (hbc.trans hce)
  simpa only [pure_one hb hbc] using!
    mass_blocks_right (1 : Fin 3) hb he _
      (four_nineteen_domain (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) hce)

theorem M_blocks_exact (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) :
    let a := 1/p.S
    let b := 1/p.kappa1
    let c := 1/p.kappa2
    let e := 1/p.kappa3
    let f := 1/p.s
    SecondFunctionalJointTail.M p =
      (selectedOrderedMass (1 : Fin 2) b c * Real.log (f/c) +
        Real.log (c/b) * selectedOrderedMass (0 : Fin 2) c e +
        selectedOrderedMass (1 : Fin 2) a b * Real.log (f/e) +
        lowerThreeLog p +
        Real.log (b/a) * selectedOrderedMass (0 : Fin 2) c f + lowerFiveLog p) +
      ((Real.log (e/c) * selectedOrderedMass (2 : Fin 4) e f +
        selectedOrderedMass (4 : Fin 6) e f) +
       (selectedOrderedMass (2 : Fin 4) c e +
        selectedOrderedMass (2 : Fin 3) c e * Real.log (f/e) +
        pureOrderedMass 2 c e * selectedOrderedMass (0 : Fin 2) e f +
        Real.log (c/b) * selectedOrderedMass (1 : Fin 3) e f)) := by
  dsimp only
  rw [M_two_rows_exact p hp hs, lowerMass_zero_blocks p hp hs,
    lowerMass_one_blocks p hp hs, lowerMass_two_blocks p hp hs,
    lowerMass_four_blocks p hp hs, highMass20_blocks p hp hs, highMass21_blocks p]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  erw [fourMass_zero_blocks p, fourMass_one_blocks p hp hs,
    fourMass_two_blocks p hp hs, fourMass_three_blocks p hp hs]
  ring

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.OriginalBlocks

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassFullReduction

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.FullReduction

open Set MeasureTheory

noncomputable def logMoment (r q : ℕ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.log (t/a)^r * Real.log (b/t)^q / t^2

theorem selectedOrderedMass_eq_log {n : ℕ} (j : Fin n) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    selectedOrderedMass j a b =
      logMoment j.val (n-1-j.val) a b /
        ((j.val.factorial : ℝ) * ((n-1-j.val).factorial : ℝ)) := by
  rw [SelectedFibres.selectedOrderedMass_fibre j ha hab]
  calc
    _ = ∫ t in a..b,
        (Real.log (t/a)^j.val * Real.log (b/t)^(n-1-j.val) / t^2) /
          ((j.val.factorial : ℝ) * ((n-1-j.val).factorial : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      dsimp only
      rw [OrderedPure.pureOrderedMass_eq_log j.val ha ht.1,
        OrderedPure.pureOrderedMass_eq_log (n-1-j.val) (ha.trans_le ht.1) ht.2]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [intervalIntegral.integral_div]; rfl

noncomputable def oneDimensionalMass (p : SecondFunctionalParameters) : ℝ :=
  let a := 1/p.S
  let b := 1/p.kappa1
  let c := 1/p.kappa2
  let e := 1/p.kappa3
  let f := 1/p.s
  (Real.log (f/c) * logMoment 1 0 b c +
    Real.log (c/b) * logMoment 0 1 c e +
    Real.log (f/e) * logMoment 1 0 a b + lowerThreeLog p +
    Real.log (b/a) * logMoment 0 1 c f + lowerFiveLog p) +
  ((Real.log (e/c) / 2 * logMoment 2 1 e f + logMoment 4 1 e f / 24) +
    (logMoment 2 1 c e / 2 + Real.log (f/e) / 2 * logMoment 2 0 c e +
      Real.log (e/c)^2 / 2 * logMoment 0 1 e f +
      Real.log (c/b) * logMoment 1 1 e f))

theorem M_one_dimensional (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : SecondFunctionalJointTail.M p = oneDimensionalMass p := by
  obtain ⟨ha,hab,hbc,hce,hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have ha0 : 0 < 1/p.S := by linarith
  have hb0 := ha0.trans_le hab
  have hc0 := hb0.trans_le hbc
  have he0 := hc0.trans_le hce
  rw [OriginalBlocks.M_blocks_exact p hp hs]
  rw [selectedOrderedMass_eq_log (1 : Fin 2) hb0 hbc,
    selectedOrderedMass_eq_log (0 : Fin 2) hc0 hce,
    selectedOrderedMass_eq_log (1 : Fin 2) ha0 hab,
    selectedOrderedMass_eq_log (0 : Fin 2) hc0 (hce.trans hef),
    selectedOrderedMass_eq_log (2 : Fin 4) he0 hef,
    selectedOrderedMass_eq_log (4 : Fin 6) he0 hef,
    selectedOrderedMass_eq_log (2 : Fin 4) hc0 hce,
    selectedOrderedMass_eq_log (2 : Fin 3) hc0 hce,
    selectedOrderedMass_eq_log (0 : Fin 2) he0 hef,
    selectedOrderedMass_eq_log (1 : Fin 3) he0 hef,
    OrderedPure.pureOrderedMass_eq_log 2 hc0 hce]
  norm_num [oneDimensionalMass]
  ring

theorem logMoment_integrable (r q : ℕ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => Real.log (t/a)^r * Real.log (b/t)^q / t^2) (Icc a b) :=
  log_kernel_integrable r q ha

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.FullReduction

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalJointTailTransport

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set MeasureTheory Filter

open scoped BigOperators Topology

theorem weighted_tail_error {n : ℕ} (hn : n ≤ 6) (j : Fin n)
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D) (hsub : D ⊆ continuousCube n)
    (m : ℕ) (hm : 3 ≤ m) {phi : ℝ} (hphi : ((m : ℝ) + 6) / 2 ≤ phi) :
    |(∫ t in D, HighNonunitLegal.G j phi t * continuousDensity t) -
      buchstabTailLimit * geometricMass j D| ≤
      (4 / (m.factorial : ℝ)) * geometricMass j D := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  have hlegal : D ⊆ HighNonunitLegal.legal j phi :=
    hsub.trans (cube_legal j (by linarith))
  have hw := geometricWeight_integrable j hsub
  have hk := HighNonunitLegal.weighted_integrable_on j phi hsub
  have hpw (t : Fin n → ℝ) (ht : t ∈ D) :
      |HighNonunitLegal.G j phi t * continuousDensity t -
        buchstabTailLimit * geometricWeight j t| ≤
      (4 / (m.factorial : ℝ)) * geometricWeight j t := by
    have he : HighNonunitLegal.G j phi t * continuousDensity t -
        buchstabTailLimit * geometricWeight j t =
        (LiLiuPrereqBuchstab.buchstab ((phi - ∑ i, t i) / t j) - buchstabTailLimit) *
          geometricWeight j t := by
      rw [HighNonunitLegal.G_of_legal (hlegal ht)]
      unfold geometricWeight
      ring
    rw [he, abs_mul, abs_of_nonneg (geometricWeight_nonneg j (hsub ht))]
    exact mul_le_mul_of_nonneg_right
      (buchstab_tail_limit_error m hm _
        (argument_ge_six hn j (by positivity) (by linarith) (hsub ht)))
      (geometricWeight_nonneg j (hsub ht))
  calc
    _ = |∫ t in D, (HighNonunitLegal.G j phi t * continuousDensity t -
        buchstabTailLimit * geometricWeight j t)| := by
      rw [integral_sub hk (hw.const_mul _), integral_const_mul]
      rfl
    _ ≤ ∫ t in D, (4 / (m.factorial : ℝ)) * geometricWeight j t := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hw.const_mul _)
      filter_upwards [ae_restrict_mem hD] with t ht
      simpa only [Real.norm_eq_abs] using hpw t ht
    _ = _ := integral_const_mul _ _

theorem K20_fixed_domain (a2 a3 b phi : ℝ) :
    HighNonunitLegal.K20 a2 a3 b phi =
      ∫ t in massDomain20 a2 a3 b, HighNonunitLegal.G 3 phi t * continuousDensity t :=
  integral_inter_legal 3 phi (massDomain20 a2 a3 b)

theorem K21_fixed_domain (a3 b phi : ℝ) :
    HighNonunitLegal.K21 a3 b phi =
      ∫ t in massDomain21 a3 b, HighNonunitLegal.G 4 phi t * continuousDensity t :=
  integral_inter_legal 4 phi (massDomain21 a3 b)

theorem four_fixed_domain (b c e f phi : ℝ) (j : Fin 4) :
    FourPrimeNonunit.legalK b c e f phi j =
      ∫ t in massDomainFour b c e f j,
        HighNonunitLegal.G 2 phi t * continuousDensity t := by
  have hall : ∀ j : Fin 4, FourPrimeNonunit.legalK b c e f phi j =
      ∫ t in massDomainFour b c e f j,
        HighNonunitLegal.G 2 phi t * continuousDensity t := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact hall j

theorem lower_tail_error (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (j : Fin 6) (m : ℕ) (hm : 3 ≤ m)
    {phi : ℝ} (hphi : ((m : ℝ) + 6) / 2 ≤ phi) :
    |LowerTripleContinuous.K (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3)
      (1/p.s) j phi - buchstabTailLimit * lowerMass p j| ≤
      (4 / (m.factorial : ℝ)) * lowerMass p j :=
  weighted_tail_error (by omega) 1 (LowerTripleContinuous.D_measurable _ _ _ _ _ j)
    (LowerTripleContinuous.D_subset_cube (LowerTripleContinuous.mother_compact_parameters p hp hs) j)
    m hm hphi

theorem high20_tail_error (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (m : ℕ) (hm : 3 ≤ m)
    {phi : ℝ} (hphi : ((m : ℝ) + 6) / 2 ≤ phi) :
    |HighNonunitLegal.K20 (1/p.kappa2) (1/p.kappa3) (1/p.s) phi -
      buchstabTailLimit * highMass20 p| ≤ (4 / (m.factorial : ℝ)) * highMass20 p := by
  obtain ⟨ha, _, _, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  rw [K20_fixed_domain]
  exact weighted_tail_error (by omega) 3 (massDomain20_measurable _ _ _)
    (massDomain20_subset_cube ha hb) m hm hphi

theorem high21_tail_error (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (m : ℕ) (hm : 3 ≤ m)
    {phi : ℝ} (hphi : ((m : ℝ) + 6) / 2 ≤ phi) :
    |HighNonunitLegal.K21 (1/p.kappa3) (1/p.s) phi -
      buchstabTailLimit * highMass21 p| ≤ (4 / (m.factorial : ℝ)) * highMass21 p := by
  obtain ⟨ha, haa, _, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  rw [K21_fixed_domain]
  exact weighted_tail_error (by omega) 4 (massDomain21_measurable _ _)
    (massDomain21_subset_cube (ha.trans haa) hb) m hm hphi

theorem four_tail_error (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (j : Fin 4) (m : ℕ) (hm : 3 ≤ m)
    {phi : ℝ} (hphi : ((m : ℝ) + 6) / 2 ≤ phi) :
    |FourPrimeNonunit.legalK (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) phi j -
      buchstabTailLimit * fourMass p j| ≤ (4 / (m.factorial : ℝ)) * fourMass p j := by
  rw [four_fixed_domain]
  exact weighted_tail_error (by omega) 2 (massDomainFour_measurable _ _ _ _ j)
    (massDomainFour_subset_cube (FourPrimeNonunit.legalK_mother_compact p hp hs) j) m hm hphi

theorem kernel_tail_error (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (m : ℕ) (hm : 3 ≤ m)
    {phi : ℝ} (hphi : ((m : ℝ) + 6) / 2 ≤ phi) :
    |SecondFunctionalCoupled.kernel p phi - buchstabTailLimit * M p| ≤
      4 * M p / (m.factorial : ℝ) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [mother_kernel_tail p hp hs (by linarith)]
  have hl := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 6))) =>
    lower_tail_error p hp hs j m hm hphi)
  have hf := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
    four_tail_error p hp hs j m hm hphi)
  have hlabs := (Finset.abs_sum_le_sum_abs
    (fun j : Fin 6 => LowerTripleContinuous.K (1/p.S) (1/p.kappa1) (1/p.kappa2)
      (1/p.kappa3) (1/p.s) j phi - buchstabTailLimit * lowerMass p j) Finset.univ).trans hl
  have hfabs := (Finset.abs_sum_le_sum_abs
    (fun j : Fin 4 => FourPrimeNonunit.legalK (1/p.kappa1) (1/p.kappa2)
      (1/p.kappa3) (1/p.s) phi j - buchstabTailLimit * fourMass p j) Finset.univ).trans hf
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hlabs hfabs
  have h20 := high20_tail_error p hp hs m hm hphi
  have h21 := high21_tail_error p hp hs m hm hphi
  rw [abs_le] at hlabs hfabs h20 h21 ⊢
  unfold M
  simp only [div_eq_mul_inv] at hlabs hfabs h20 h21 ⊢
  constructor <;> nlinarith only [hlabs.1, hlabs.2, hfabs.1, hfabs.2, h20.1, h20.2, h21.1, h21.2]

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalJointTailTransportLimit

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set MeasureTheory Filter SecondFunctionalCoupled

open scoped BigOperators Topology

theorem kernel_tendsto (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : Tendsto (kernel p) atTop (𝓝 (buchstabTailLimit * M p)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hM := M_nonneg p hp hs
  have hpos : 0 < M p + 1 := by linarith
  obtain ⟨m, hm, hsmall⟩ := exists_factorial_tail_threshold (div_pos hε hpos)
  refine ⟨((m : ℝ) + 6) / 2, ?_⟩
  intro phi hphi
  rw [Real.dist_eq]
  apply (kernel_tail_error p hp hs m hm hphi).trans_lt
  have hsmall' := (lt_div_iff₀ hpos).1 hsmall
  have hbudget : 0 ≤ 4 / (m.factorial : ℝ) := by positivity
  simp only [div_eq_mul_inv] at hsmall' hbudget ⊢
  nlinarith only [hsmall', hbudget]

theorem limit_le_jointSup (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : buchstabTailLimit * M p ≤ jointSup p := by
  apply le_of_tendsto (kernel_tendsto p hp hs)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with phi hphi
  exact kernel_le_jointSup p hp hs hphi

theorem jointSup_le_compact_tail (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (m : ℕ) (hm : 3 ≤ m) {P : ℝ}
    (hcut : ((m : ℝ) + 6) / 2 ≤ P) :
    jointSup p ≤ max (compactSup p P)
      (buchstabTailLimit * M p + 4 * M p / (m.factorial : ℝ)) := by
  apply csSup_le (values_nonempty p)
  rintro _ ⟨phi, hphi, rfl⟩
  by_cases hhead : phi ≤ P
  · exact (kernel_le_compactSup p hp hs ⟨hphi, hhead⟩).trans (le_max_left _ _)
  · have htail := (abs_le.mp (kernel_tail_error p hp hs m hm
      (hcut.trans (le_of_not_ge hhead)))).2
    exact (show kernel p phi ≤ buchstabTailLimit * M p +
      4 * M p / (m.factorial : ℝ) by linarith only [htail]).trans (le_max_right _ _)

theorem compact_tail_sandwich (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (m : ℕ) (hm : 3 ≤ m) {P : ℝ}
    (hP : max 2 (((m : ℝ) + 6) / 2) ≤ P) :
    max (compactSup p P) (buchstabTailLimit * M p) ≤ jointSup p ∧
      jointSup p ≤ max (compactSup p P)
        (buchstabTailLimit * M p + 4 * M p / (m.factorial : ℝ)) := by
  obtain ⟨h2, hcut⟩ := max_le_iff.mp hP
  exact ⟨max_le (compactSup_le_jointSup p hp hs h2) (limit_le_jointSup p hp hs),
    jointSup_le_compact_tail p hp hs m hm hcut⟩

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalEulerTail

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Filter Real LiLiuPrereqBuchstab SecondFunctionalCoupled

open scoped Topology

theorem buchstabTailLimit_eq_exp_neg_euler :
    buchstabTailLimit = exp (-eulerMascheroniConstant) :=
  tendsto_nhds_unique tendsto_mul_buchstabLaplace_zero buchstabLaplace_scaled_tendsto

theorem compact_euler_tail_sandwich (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (m : ℕ) (hm : 3 ≤ m) {P : ℝ}
    (hP : max 2 (((m : ℝ) + 6) / 2) ≤ P) :
    max (compactSup p P) (exp (-eulerMascheroniConstant) * M p) ≤ jointSup p ∧
      jointSup p ≤ max (compactSup p P)
        (exp (-eulerMascheroniConstant) * M p + 4 * M p / (m.factorial : ℝ)) := by
  simpa only [buchstabTailLimit_eq_exp_neg_euler] using compact_tail_sandwich p hp hs m hm hP

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassElementaryPrimitives

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.Elementary

open Set MeasureTheory

noncomputable def momentPolynomial : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => x ^ (n + 1) + (n + 1 : ℝ) * momentPolynomial n x

theorem momentPolynomial_zero (n : ℕ) :
    momentPolynomial n 0 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [momentPolynomial]
  | succ n ih => simp [momentPolynomial, ih, Nat.factorial_succ, Nat.cast_mul]

theorem hasDerivAt_momentPolynomial (n : ℕ) (x : ℝ) :
    HasDerivAt (momentPolynomial n) (momentPolynomial n x - x ^ n) x := by
  induction n with
  | zero => simpa [momentPolynomial] using (hasDerivAt_const x (1 : ℝ))
  | succ n ih =>
    convert! ((hasDerivAt_id x).pow (n + 1)).add (ih.const_mul (n + 1 : ℝ)) using 1
    simp only [momentPolynomial, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_one, id_eq]
    ring

noncomputable def momentPrimitive (n : ℕ) (a t : ℝ) : ℝ :=
  -momentPolynomial n (Real.log (t / a)) / t

theorem hasDerivAt_momentPrimitive (n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (momentPrimitive n a) (Real.log (t/a)^n / t^2) t := by
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t/a)) (1/t) t := by
    convert! ((hasDerivAt_id t).div_const a).log (ne_of_gt (div_pos ht ha)) using 1
    simp only [id_eq]
    field_simp
  have hP := (hasDerivAt_momentPolynomial n (Real.log (t/a))).comp t hlog
  convert! hP.neg.div (hasDerivAt_id t) ht.ne' using 1
  simp only [id_eq, Function.comp_apply, Pi.neg_apply]
  field_simp
  ring

theorem logPower_intervalIntegrable (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => Real.log (t/a)^n / t^2) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  simpa only [pow_zero, mul_one] using FullReduction.logMoment_integrable n 0 (b := b) ha

noncomputable def elementaryMomentZero (n : ℕ) (a b : ℝ) : ℝ :=
  (n.factorial : ℝ) / a - momentPolynomial n (Real.log (b/a)) / b

theorem logMoment_zero_eq (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    FullReduction.logMoment n 0 a b = elementaryMomentZero n a b := by
  have hf : (∫ t in a..b, Real.log (t/a)^n / t^2) =
      momentPrimitive n a b - momentPrimitive n a a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact hasDerivAt_momentPrimitive n ha (ha.trans_le ht.1)
    · exact logPower_intervalIntegrable n ha hab
  simp only [FullReduction.logMoment, pow_zero, mul_one]
  rw [hf]
  simp only [momentPrimitive, div_self ha.ne', Real.log_one, momentPolynomial_zero,
    elementaryMomentZero]
  ring

theorem logMoment_one_split (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    FullReduction.logMoment n 1 a b =
      Real.log (b/a) * FullReduction.logMoment n 0 a b -
        FullReduction.logMoment (n+1) 0 a b := by
  have hb := ha.trans_le hab
  have hsplit (t : ℝ) (ht : t ∈ uIcc a b) :
      Real.log (b/t) = Real.log (b/a) - Real.log (t/a) := by
    rw [uIcc_of_le hab] at ht
    have ht0 := ha.trans_le ht.1
    rw [Real.log_div hb.ne' ht0.ne', Real.log_div hb.ne' ha.ne',
      Real.log_div ht0.ne' ha.ne']
    ring
  unfold FullReduction.logMoment
  simp only [pow_zero, pow_one, mul_one]
  calc
    _ = ∫ t in a..b,
        (Real.log (b/a) * (Real.log (t/a)^n / t^2) - Real.log (t/a)^(n+1) / t^2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hsplit t ht, pow_succ]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub
        ((logPower_intervalIntegrable n ha hab).const_mul _) (logPower_intervalIntegrable (n+1) ha hab),
        intervalIntegral.integral_const_mul]

noncomputable def elementaryMomentOne (n : ℕ) (a b : ℝ) : ℝ :=
  Real.log (b/a) * elementaryMomentZero n a b - elementaryMomentZero (n+1) a b

theorem logMoment_one_eq (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    FullReduction.logMoment n 1 a b = elementaryMomentOne n a b := by
  rw [logMoment_one_split n ha hab, logMoment_zero_eq n ha hab,
    logMoment_zero_eq (n+1) ha hab]
  rfl

theorem elementaryMomentZero_self (n : ℕ) {a : ℝ} (ha : 0 < a) :
    elementaryMomentZero n a a = 0 := by
  simp [elementaryMomentZero, ha.ne', momentPolynomial_zero]

theorem elementaryMomentOne_self (n : ℕ) {a : ℝ} (ha : 0 < a) :
    elementaryMomentOne n a a = 0 := by
  simp [elementaryMomentOne, elementaryMomentZero_self n ha,
    elementaryMomentZero_self (n+1) ha]

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.Elementary

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPositiveStep

namespace Wu2008DoubleSieve.SecondFunctionalPositive

open Set MeasureTheory

open scoped BigOperators Interval

theorem restrict_integrable {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 1 3)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [uIcc_of_le hab, uIcc_of_le (show (1:ℝ) ≤ 3 by norm_num)]
  exact Icc_subset_Icc ha hb

theorem step_lower_with_tail (n : ℕ) (g : ℕ → ℝ) (hg0 : g 0 = 1)
    (hg : StrictMonoOn g (Iic n)) (hb : ∀ k ≤ n, g k ∈ Icc 1 3)
    (H d : ℝ → ℝ) (hH : AntitoneOn H (Icc 1 3))
    (hd0 : ∀ x ∈ Icc 1 3, 0 ≤ d x)
    (hd : IntervalIntegrable d volume 1 3)
    (hHd : IntervalIntegrable (fun x => H x * d x) volume 1 3) :
    (∑ k ∈ Finset.range n, (∫ x in g k..g (k+1), d x) * H (g (k+1))) +
      (∫ x in g n..3, H x * d x) ≤ ∫ x in (1:ℝ)..3, H x * d x := by
  have hseg (k : ℕ) (hk : k < n) : g k ≤ g (k+1) :=
    (hg (by exact Nat.le_of_lt hk) (by exact hk) (Nat.lt_succ_self k)).le
  have hprod (k : ℕ) (hk : k < n) :
      IntervalIntegrable (fun x => H x * d x) volume (g k) (g (k+1)) :=
    restrict_integrable hHd (hb k (Nat.le_of_lt hk)).1 (hseg k hk) (hb (k+1) hk).2
  have hs : (∑ k ∈ Finset.range n, (∫ x in g k..g (k+1), d x) * H (g (k+1))) ≤
      ∑ k ∈ Finset.range n, ∫ x in g k..g (k+1), H x * d x := by
    apply Finset.sum_le_sum
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have hdi := restrict_integrable hd (hb k (Nat.le_of_lt hkn)).1
      (hseg k hkn) (hb (k+1) hkn).2
    rw [mul_comm, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (hseg k hkn) (hdi.const_mul _) (hprod k hkn)
    intro x hx
    have hx13 : x ∈ Icc (1:ℝ) 3 :=
      ⟨(hb k (Nat.le_of_lt hkn)).1.trans hx.1, hx.2.trans (hb (k+1) hkn).2⟩
    exact mul_le_mul_of_nonneg_right (hH hx13 (hb (k+1) hkn) hx.2) (hd0 x hx13)
  rw [intervalIntegral.sum_integral_adjacent_intervals hprod, hg0] at hs
  have hn := hb n le_rfl
  have he := intervalIntegral.integral_add_adjacent_intervals
    (restrict_integrable hHd (by norm_num) hn.1 hn.2)
    (restrict_integrable hHd hn.1 hn.2 (by norm_num))
  linarith only [hs, he]

theorem tail_nonnegative (H d : ℝ → ℝ) {a : ℝ} (ha : a ∈ Icc 1 3)
    (hH : ∀ x ∈ Icc 1 3, 0 ≤ H x) (hd : ∀ x ∈ Icc 1 3, 0 ≤ d x) :
    0 ≤ ∫ x in a..3, H x * d x := by
  apply intervalIntegral.integral_nonneg ha.2
  intro x hx
  have hx13 : x ∈ Icc (1:ℝ) 3 := ⟨ha.1.trans hx.1, hx.2⟩
  exact mul_nonneg (hH x hx13) (hd x hx13)

end Wu2008DoubleSieve.SecondFunctionalPositive

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPositiveCoefficients

namespace Wu2008DoubleSieve.SecondFunctionalPositive

open Set MeasureTheory MotherPair SecondFunctionalParameters FourthRowPhiOmega2

open SecondFunctionalCoupledFeedback

open scoped BigOperators Interval

noncomputable def grid (k : ℕ) : ℝ := if k = 0 then 1 else (21 + (k:ℝ))/10

theorem grid_zero : grid 0 = 1 := by simp [grid]

theorem grid_strict : StrictMonoOn grid (Iic 4) := by
  intro i _ j _ hij
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 0 := by omega
    simp only [grid, ↓reduceIte, ite_eq_right hj]
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  · have hj : j ≠ 0 := by omega
    simp only [grid, ite_eq_right hi, ite_eq_right hj]
    have hijR : (i:ℝ) < j := by exact_mod_cast hij
    linarith

theorem grid_bounds (k : ℕ) (hk : k ≤ 4) : grid k ∈ Icc (1:ℝ) 3 := by
  by_cases h : k = 0
  · subst k; norm_num [grid]
  · have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h4 : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    simp only [grid, ite_eq_right h, mem_Icc]
    constructor <;> linarith

noncomputable def sample (j : Fin 4) : ℝ := grid (j.val+1)

noncomputable def actualVector (δ : ℝ) (j : Fin 4) : ℝ :=
  wuImprovementLimit true δ (sample j)

noncomputable def rowEntry (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  (∫ v in grid j.val..grid (j.val+1), density p v)/5

noncomputable def tail (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  ∫ v in grid 4..3, wuImprovementLimit true δ v * density p v

noncomputable def source (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  wuUpperCoefficient p.s +
    (4 * wuImprovementLimit true δ p.S + wuImprovementLimit true δ p.kappa1 +
      J δ p.s p.S + J δ p.kappa2 p.S + J δ p.kappa3 p.S - cost p δ)/5

theorem density_integrable (p : SecondFunctionalParameters) (hp : AnalyticParameters p) :
    IntervalIntegrable (density p) volume 1 3 := by
  exact (((feedback_log_integrable hp .gammaFive).add
    (feedback_log_integrable hp .gammaSix)).add
    (feedback_log_integrable hp .gammaSeven)).add
    (feedback_log_integrable hp .gammaEight) |>.intervalIntegrable

theorem actual_density_integrable (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    IntervalIntegrable (fun v => wuImprovementLimit true δ v * density p v) volume 1 3 := by
  have h := (((feedback_log_actual_integrable hp .gammaFive hδ hδhi).add
    (feedback_log_actual_integrable hp .gammaSix hδ hδhi)).add
    (feedback_log_actual_integrable hp .gammaSeven hδ hδhi)).add
    (feedback_log_actual_integrable hp .gammaEight hδ hδhi)
  simpa only [density, mul_add] using h

theorem rowEntry_nonnegative (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    (j : Fin 4) : 0 ≤ rowEntry p j := by
  apply div_nonneg _ (by norm_num)
  apply intervalIntegral.integral_nonneg
    (grid_strict (by exact Nat.le_of_lt j.isLt) (by exact j.isLt) (Nat.lt_succ_self _)).le
  exact fun v _ => density_nonnegative p hp v

theorem actual_tail_nonnegative (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) : 0 ≤ tail p δ := by
  apply tail_nonnegative _ _ (grid_bounds 4 le_rfl)
  · intro v hv
    exact (wuImprovementLimit_bounds hδ hδhi hv.1 (by linarith [hv.2])).1
  · exact fun v _ => density_nonnegative p hp v

theorem step_sum_identity (p : SecondFunctionalParameters) (δ : ℝ) :
    (∑ k ∈ Finset.range 4, (∫ v in grid k..grid (k+1), density p v) *
      wuImprovementLimit true δ (grid (k+1))) =
      5 * ∑ j : Fin 4, rowEntry p j * actualVector δ j := by
  simp only [Fin.sum_univ_four, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    rowEntry, actualVector, sample]
  norm_num
  ring

theorem row_with_tail (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    (∑ j : Fin 4, rowEntry p j * actualVector δ j) + source p δ + tail p δ/5 ≤
      wuImprovementLimit true δ p.s := by
  have hdhi : δ < 1/2 := by linarith
  have hs := step_lower_with_tail 4 grid grid_zero grid_strict grid_bounds
    (wuImprovementLimit true δ) (density p)
    (wuImprovementLimit_upper_antitone_initial hδ hdhi)
    (fun v _ => density_nonnegative p hp v)
    (density_integrable p hp) (actual_density_integrable p hp hδ hdhi)
  rw [step_sum_identity] at hs
  have ha := actual_limit p hp hδ hδhi
  dsimp [source, tail, gain] at *
  linarith only [hs, ha]

theorem row (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    (∑ j : Fin 4, rowEntry p j * actualVector δ j) + source p δ ≤
      wuImprovementLimit true δ p.s := by
  have ht := actual_tail_nonnegative p hp hδ (show δ < 1/2 by linarith)
  have hr := row_with_tail p hp hδ hδhi
  linarith only [ht, hr]

end Wu2008DoubleSieve.SecondFunctionalPositive

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPositiveMatrix

namespace Wu2008DoubleSieve.SecondFunctionalPositive

open Set MeasureTheory MotherPair SecondFunctionalParameters FourthRowPhiOmega2

open SecondFunctionalCoupledFeedback

open scoped BigOperators Interval

noncomputable def parameters : Fin 4 → SecondFunctionalParameters := ![row1, row2, row3, row4]

theorem parameters_analytic (i : Fin 4) : AnalyticParameters (parameters i) := by
  revert i
  simp only [Fin.forall_fin_succ]
  exact ⟨SecondFunctionalCoupled.row1_analytic, SecondFunctionalCoupled.row2_analytic,
    SecondFunctionalCoupled.row3_analytic, SecondFunctionalCoupled.row4_analytic, fun i => Fin.elim0 i⟩

theorem parameters_sample (i : Fin 4) : (parameters i).s = sample i := by
  revert i
  simp only [Fin.forall_fin_succ]
  norm_num [parameters, sample, grid, row1, row2, row3, row4]

noncomputable def matrix : Matrix (Fin 4) (Fin 4) ℝ := fun i j => rowEntry (parameters i) j

noncomputable def literalSource (δ : ℝ) : Fin 4 → ℝ := fun i => source (parameters i) δ

noncomputable def literalTail (δ : ℝ) : Fin 4 → ℝ := fun i => tail (parameters i) δ/5

theorem matrix_nonnegative : ∀ i j, 0 ≤ matrix i j :=
  fun i j => rowEntry_nonnegative (parameters i) (parameters_analytic i) j

theorem literalTail_nonnegative {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    0 ≤ literalTail δ := by
  intro i
  exact div_nonneg (actual_tail_nonnegative (parameters i) (parameters_analytic i)
    hδ (by linarith)) (by norm_num)

theorem matrix_rows_with_tail {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    matrix.mulVec (actualVector δ) + literalSource δ + literalTail δ ≤ actualVector δ := by
  intro i
  have h := row_with_tail (parameters i) (parameters_analytic i) hδ hδhi
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, matrix, literalSource, literalTail,
    actualVector, parameters_sample, sample] using h

end Wu2008DoubleSieve.SecondFunctionalPositive

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalCompactTailMother

namespace Wu2008DoubleSieve.SecondFunctionalCompactTail

open Real MotherPair FourthRowPhiOmega2 SecondFunctionalJointTail

open scoped Classical

noncomputable def kernelUpper (p : SecondFunctionalParameters) (m : ℕ) (P : ℝ) : ℝ :=
  max (compactSup p P) (exp (-eulerMascheroniConstant) * M p + 4 * M p / (m.factorial : ℝ))

noncomputable def cost (p : SecondFunctionalParameters) (δ : ℝ) (m : ℕ) (P : ℝ) : ℝ :=
  4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 +
    SecondFunctionalCoupledFeedback.classical p + (2/(1-2*δ)) *
      (omega3XIntegralEnvelope p.kappa3 p.kappa1 + kernelUpper p m P)

theorem original_cost_le (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    (m : ℕ) (hm : 3 ≤ m) {P : ℝ} (hP : max 2 (((m : ℝ) + 6) / 2) ≤ P)
    {δ : ℝ} (hδhi : δ ≤ 1/10) :
    SecondFunctionalCoupledFeedback.cost p δ ≤ cost p δ m P := by
  have h := (compact_euler_tail_sandwich p hp.mother hp.two_lt_s.le m hm hP).2
  have hc : 0 ≤ 2/(1-2*δ) := div_nonneg (by norm_num) (by linarith)
  have hpay := mul_le_mul_of_nonneg_left h hc
  unfold SecondFunctionalCoupledFeedback.cost cost kernelUpper
  nlinarith only [hpay]

end Wu2008DoubleSieve.SecondFunctionalCompactTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourSeventhsLower

namespace Wu2008DoubleSieve.SecondFunctionalFourSevenths

open Set Real MeasureTheory LiLiuPrereqBuchstab SecondFunctionalJointTail

open SecondFunctionalParameters SecondFunctionalPositive

open scoped BigOperators

def EndpointGate (b c e f : ℝ) : Prop :=
  (15/4)*c + f ≤ 2 ∧ c + (15/4)*e ≤ 2 ∧ (15/4)*b + f ≤ 2 ∧
    b + (11/4)*c + f ≤ 2 ∧ b + (15/4)*f ≤ 2 ∧ c + (11/4)*e + f ≤ 2

theorem original_endpoint_gate (i : Fin 4) :
    EndpointGate (1/(parameters i).kappa1) (1/(parameters i).kappa2)
      (1/(parameters i).kappa3) (1/(parameters i).s) := by
  revert i
  simp only [parameters, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [EndpointGate, row1, row2, row3, row4]

theorem lower_domain_gate {a b c e f : ℝ} (hg : EndpointGate b c e f) (j : Fin 6)
    {t : Fin 3 → ℝ} (ht : t ∈ LowerTripleContinuous.D a b c e f j) :
    t 0 + (11/4) * t 1 + t 2 ≤ 2 := by
  have hall : ∀ j : Fin 6, t ∈ LowerTripleContinuous.D a b c e f j →
      t 0 + (11/4) * t 1 + t 2 ≤ 2 := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      LowerTripleContinuous.D, LowerTripleGrouped.bands,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    rcases hg with ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩
    repeat' constructor
    all_goals rintro ⟨_, ht0, _, ht1, _, ht2, _, _⟩
    all_goals linarith
  exact hall j ht

theorem original_compact (i : Fin 4) :
    LowerTripleContinuous.CompactParameters (1/(parameters i).S)
      (1/(parameters i).kappa1) (1/(parameters i).kappa2)
      (1/(parameters i).kappa3) (1/(parameters i).s) := by
  revert i
  simp only [parameters, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [LowerTripleContinuous.CompactParameters, row1, row2, row3, row4]

theorem original_lower_argument (i : Fin 4) (j : Fin 6) {phi : ℝ} (hphi : 2 ≤ phi)
    {t : Fin 3 → ℝ} (ht : t ∈ LowerTripleContinuous.D (1/(parameters i).S)
      (1/(parameters i).kappa1) (1/(parameters i).kappa2)
      (1/(parameters i).kappa3) (1/(parameters i).s) j) :
    (7/4 : ℝ) ≤ (phi - (t 0 + t 1 + t 2)) / t 1 := by
  have hg := lower_domain_gate (original_endpoint_gate i) j ht
  have hc := LowerTripleContinuous.D_subset_cube (original_compact i) j ht
  have hp : 0 < t 1 := by linarith [(hc 1 (mem_univ 1)).1]
  apply (le_div_iff₀ hp).2
  linarith

theorem original_lower_mass_bound (i : Fin 4) (j : Fin 6) {phi : ℝ} (hphi : 2 ≤ phi) :
    LowerTripleContinuous.K (1/(parameters i).S) (1/(parameters i).kappa1)
      (1/(parameters i).kappa2) (1/(parameters i).kappa3) (1/(parameters i).s) j phi ≤
      (4/7) * lowerMass (parameters i) j := by
  have hsub := LowerTripleContinuous.D_subset_cube (original_compact i) j
  have hw := geometricWeight_integrable 1 hsub
  have hk := LowerTripleContinuous.K_integrable (original_compact i) j phi
  change (∫ t in _, LowerTripleContinuous.G phi t * continuousDensity t) ≤
    (4/7) * ∫ t in _, geometricWeight 1 t
  rw [← integral_const_mul]
  apply setIntegral_mono_on hk (hw.const_mul _) (LowerTripleContinuous.D_measurable _ _ _ _ _ j)
  intro t ht
  have hc := hsub ht
  rw [LowerTripleContinuous.G_cube_literal hphi hc]
  have hb := buchstab_le_four_sevenths (original_lower_argument i j hphi ht)
  have hd := continuousDensity_nonneg hc
  have hp : 0 < t 1 := by linarith [(hc 1 (mem_univ 1)).1]
  calc
    _ ≤ ((4/7) / t 1) * continuousDensity t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le) hd
    _ = _ := by unfold geometricWeight; ring

theorem original_lower_sum_bound (i : Fin 4) {phi : ℝ} (hphi : 2 ≤ phi) :
    (∑ j : Fin 6, LowerTripleContinuous.K (1/(parameters i).S)
      (1/(parameters i).kappa1) (1/(parameters i).kappa2)
      (1/(parameters i).kappa3) (1/(parameters i).s) j phi) ≤
      (4/7) * ∑ j : Fin 6, lowerMass (parameters i) j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => original_lower_mass_bound i j hphi)

end Wu2008DoubleSieve.SecondFunctionalFourSevenths

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourSeventhsKernel

namespace Wu2008DoubleSieve.SecondFunctionalFourSevenths

open Set Real MeasureTheory LiLiuPrereqBuchstab SecondFunctionalJointTail

open SecondFunctionalParameters SecondFunctionalPositive

open scoped BigOperators

theorem weighted_le_geometric {n : ℕ} (j : Fin n) (phi : ℝ) {t : Fin n → ℝ}
    (ht : t ∈ continuousCube n) :
    HighNonunitLegal.G j phi t * continuousDensity t ≤ geometricWeight j t := by
  by_cases hl : t ∈ HighNonunitLegal.legal j phi
  · rw [HighNonunitLegal.G_of_legal hl]
    have hb := buchstab_le_one (HighNonunitLegal.argument_ge_one ht hl)
    have hp : 0 < t j := by linarith [(ht j (mem_univ j)).1]
    calc
      _ ≤ (1 / t j) * continuousDensity t := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hb hp.le) (continuousDensity_nonneg ht)
      _ = _ := by unfold geometricWeight; ring
  · rw [HighNonunitLegal.G_of_illegal hl, zero_mul]
    exact geometricWeight_nonneg j ht

theorem integral_le_geometric {n : ℕ} (j : Fin n) (phi : ℝ)
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D) (hsub : D ⊆ continuousCube n) :
    (∫ t in D, HighNonunitLegal.G j phi t * continuousDensity t) ≤ geometricMass j D := by
  exact setIntegral_mono_on (HighNonunitLegal.weighted_integrable_on j phi hsub)
    (geometricWeight_integrable j hsub) hD (fun _ ht => weighted_le_geometric j phi (hsub ht))

theorem high20_mass_bound (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (phi : ℝ) :
    HighNonunitLegal.K20 (1/p.kappa2) (1/p.kappa3) (1/p.s) phi ≤ highMass20 p := by
  obtain ⟨ha, _, _, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  rw [K20_fixed_domain]
  exact integral_le_geometric 3 phi (massDomain20_measurable _ _ _)
    (massDomain20_subset_cube ha hb)

theorem high21_mass_bound (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (phi : ℝ) :
    HighNonunitLegal.K21 (1/p.kappa3) (1/p.s) phi ≤ highMass21 p := by
  obtain ⟨ha, haa, _, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  rw [K21_fixed_domain]
  exact integral_le_geometric 4 phi (massDomain21_measurable _ _)
    (massDomain21_subset_cube (ha.trans haa) hb)

theorem four_mass_bound (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (phi : ℝ) (j : Fin 4) :
    FourPrimeNonunit.legalK (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) phi j ≤
      fourMass p j := by
  rw [four_fixed_domain]
  exact integral_le_geometric 2 phi (massDomainFour_measurable _ _ _ _ j)
    (massDomainFour_subset_cube (FourPrimeNonunit.legalK_mother_compact p hp hs) j)

noncomputable def analyticCap (p : SecondFunctionalParameters) : ℝ :=
  (4/7) * (∑ j : Fin 6, lowerMass p j) + highMass20 p + highMass21 p +
    (∑ j : Fin 4, fourMass p j) +
    HighUnitSource.unitLogCap20 (1/p.kappa2) (1/p.kappa3) (1/p.s) +
    HighUnitSource.unitLogCap21 (1/p.kappa3) (1/p.s)

theorem original_mother (i : Fin 4) : (parameters i).MotherAdmissible := by
  revert i
  simp only [parameters, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨row1_motherAdmissible, row2_motherAdmissible, row3_motherAdmissible,
    row4_motherAdmissible⟩

theorem original_s_ge_two (i : Fin 4) : 2 ≤ (parameters i).s := by
  revert i
  simp only [parameters, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [row1, row2, row3, row4]

theorem original_kernel_bound (i : Fin 4) {phi : ℝ} (hphi : 2 ≤ phi) :
    SecondFunctionalCoupled.kernel (parameters i) phi ≤ analyticCap (parameters i) := by
  have hp := original_mother i
  have hs := original_s_ge_two i
  have hl := original_lower_sum_bound i hphi
  have h20 := high20_mass_bound (parameters i) hp hs phi
  have h21 := high21_mass_bound (parameters i) hp hs phi
  have hf := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
    four_mass_bound (parameters i) hp hs phi j)
  obtain ⟨ha, haa, hab, hb⟩ := HighUnitSource.parameter_log_cap_bounds hp hs
  have hu20 := HighUnit.J20_log_cap ha haa hab hb phi
  have hu21 := HighUnit.J21_log_cap (ha.trans haa) hab hb phi
  unfold SecondFunctionalCoupled.kernel analyticCap HighUnitSource.unitLogCap20
    HighUnitSource.unitLogCap21
  linarith only [hl, h20, h21, hf, hu20, hu21]

theorem original_jointSup_bound (i : Fin 4) :
    SecondFunctionalCoupled.jointSup (parameters i) ≤ analyticCap (parameters i) := by
  apply csSup_le (SecondFunctionalCoupled.values_nonempty (parameters i))
  rintro _ ⟨phi, hphi, rfl⟩
  exact original_kernel_bound i hphi

end Wu2008DoubleSieve.SecondFunctionalFourSevenths

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ActualMatrixContractionIntegral

namespace Wu2008DoubleSieve.ActualMatrixContraction

open Set Real MeasureTheory MotherPair SecondFunctionalPositive SecondFunctionalCoupledFeedback

open scoped Classical Interval BigOperators

theorem row_sum_integral (p : SecondFunctionalParameters) (hp : AnalyticParameters p) :
    (∑ j : Fin 4, rowEntry p j) = (∫ v in (1:ℝ)..(25/10:ℝ), density p v)/5 := by
  have hi := density_integrable p hp
  have hseg : ∀ k < 4, IntervalIntegrable (density p) volume (grid k) (grid (k+1)) := by
    intro k hk
    exact hi.mono_set (by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)]
      exact uIcc_subset_Icc (grid_bounds k (by omega)) (grid_bounds (k+1) hk))
  have h := intervalIntegral.sum_integral_adjacent_intervals hseg
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [rowEntry, ← Finset.sum_div]
  rw [h]
  norm_num [grid]

theorem matrix_row_sum_integral (i : Fin 4) :
    (∑ j : Fin 4, matrix i j) = (∫ v in (1:ℝ)..(25/10:ℝ), density (parameters i) v)/5 :=
  row_sum_integral (parameters i) (parameters_analytic i)

noncomputable def pairMask (p : SecondFunctionalParameters) (j : Term) (t u : ℝ) : ℝ :=
  if (t,u) ∈ gainRegion p j then 1/(t*u*(1-t-u)) else 0

theorem pairMask_nonnegative {p : SecondFunctionalParameters} (hp : AnalyticParameters p)
    (j : Term) (t u : ℝ) : 0 ≤ pairMask p j t u := by
  unfold pairMask
  split_ifs with hr
  · exact one_div_nonneg.mpr (pair_denominator_bound hp j hr.1).1.le
  · exact le_rfl

theorem unweighted_inner_substitution {p : SecondFunctionalParameters} (hp : AnalyticParameters p)
    (j : Term) (t : ℝ) :
    (∫ u : ℝ, pairMask p j t u) = ∫ v : ℝ, feedbackMasked p j v t := by
  by_cases ht : t ∈ Icc (1/p.S) (upperP p j)
  · have hJ := (feedback_jac_bounds hp j ht).1
    have he (v : ℝ) : feedbackMasked p j v t =
        feedbackJac p j t * pairMask p j t (feedbackU p j v t) := by
      unfold feedbackMasked pairMask feedbackDensity
      split_ifs <;> ring
    simp_rw [he]
    rw [integral_const_mul]
    change _ = feedbackJac p j t * ∫ v : ℝ,
      (fun w => pairMask p j t ((1-t)-w)) (feedbackJac p j t*v)
    rw [Measure.integral_comp_mul_left (fun w => pairMask p j t ((1-t)-w)), smul_eq_mul,
      abs_of_pos (inv_pos.mpr hJ),
      integral_sub_left_eq_self (fun u => pairMask p j t u) volume (1-t)]
    rw [← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
  · have hg (u : ℝ) : pairMask p j t u = 0 := by
      apply ite_eq_right
      exact fun hr => ht ((pairRegion_iff hp j t u).mp hr.1).1
    have hm (v : ℝ) : feedbackMasked p j v t = 0 := by
      apply ite_eq_right
      exact fun hr => ht ((pairRegion_iff hp j t _).mp hr.1).1
    simp only [hg, hm, integral_zero]

theorem log_mass_original_domain {p : SecondFunctionalParameters} (hp : AnalyticParameters p)
    (j : Term) :
    (∫ v in (1:ℝ)..3, feedbackLogKernel p j v) = ∫ t : ℝ, ∫ u : ℝ, pairMask p j t u := by
  simp_rw [← feedback_kernel_log hp j]
  rw [← truncatedSixthMass_integral_eq_interval (by norm_num : (1:ℝ) ≤ 3)
    (feedback_kernel_support hp j)]
  change (∫ v : ℝ, ∫ t : ℝ, feedbackMasked p j v t) = _
  rw [integral_integral_swap (feedback_masked_integrable hp j)]
  simp_rw [← unweighted_inner_substitution hp j]

theorem integral_width_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hs : Function.support f ⊆ Icc a b) (h0 : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) :
    (∫ x : ℝ, f x) ≤ (b-a)*C := by
  rw [truncatedSixthMass_integral_eq_interval hab hs]
  have h := integral_mono_of_nonneg (μ := volume.restrict (Ioc a b))
    (Filter.Eventually.of_forall h0)
    (intervalIntegrable_const (a := a) (b := b) (c := C)).1
    (Filter.Eventually.of_forall hC)
  simpa only [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const,
    smul_eq_mul] using h

theorem log_mass_rectangle_bound {p : SecondFunctionalParameters} (hp : AnalyticParameters p)
    (j : Term) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t u, PairRegion p j t u → 1/(t*u*(1-t-u)) ≤ C) :
    (∫ v in (1:ℝ)..3, feedbackLogKernel p j v) ≤
      (upperP p j - 1/p.S) * (upperQ p j - lowerQ p j) * C := by
  rw [log_mass_original_domain hp j]
  have he := gain_endpoint_order hp j
  have hinner (t : ℝ) : (∫ u : ℝ, pairMask p j t u) ≤
      (upperQ p j - lowerQ p j)*C := by
    apply integral_width_bound he.2.2.2.2.1
    · intro u hu
      have hr : (t,u) ∈ gainRegion p j := by
        by_contra hn
        exact hu (ite_eq_right hn)
      have h := ((pairRegion_iff hp j t u).mp hr.1).2
      exact ⟨(le_max_left _ _).trans h.1, h.2⟩
    · exact pairMask_nonnegative hp j t
    · intro u
      unfold pairMask
      split_ifs with hr
      · exact hbound t u hr.1
      · exact hC
  have hs : Function.support (fun t => ∫ u : ℝ, pairMask p j t u) ⊆
      Icc (1/p.S) (upperP p j) := by
    intro t ht
    by_contra hn
    have hz (u : ℝ) : pairMask p j t u = 0 := by
      apply ite_eq_right
      exact fun hr => hn ((pairRegion_iff hp j t u).mp hr.1).1
    exact ht (by simp only [hz, integral_zero])
  exact (integral_width_bound he.2.1 hs
    (fun t => integral_nonneg (pairMask_nonnegative hp j t)) hinner).trans_eq (by ring)

end Wu2008DoubleSieve.ActualMatrixContraction

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ActualMatrixContraction

namespace Wu2008DoubleSieve.ActualMatrixContraction

open Set Real MeasureTheory MotherPair SecondFunctionalPositive SecondFunctionalCoupledFeedback

open SecondFunctionalParameters

open scoped Classical Interval BigOperators

theorem actual_endpoint_bounds (i : Fin 4) (j : Term) :
    (11/50:ℝ) ≤ 1/(parameters i).S ∧
    upperP (parameters i) j ≤ 7/20 ∧ upperQ (parameters i) j ≤ 5/12 := by
  cases j <;> revert i <;> simp only [Fin.forall_fin_succ] <;>
    dsimp [parameters, upperP, upperQ] <;>
    norm_num [row1, row2, row3, row4]

theorem actual_pair_kernel_bound (i : Fin 4) (j : Term) (t u : ℝ)
    (hr : PairRegion (parameters i) j t u) : 1/(t*u*(1-t-u)) ≤ 100 := by
  have hp := parameters_analytic i
  have he := actual_endpoint_bounds i j
  have h := (pairRegion_iff hp j t u).mp hr
  have ht : (11/50:ℝ) ≤ t := he.1.trans h.1.1
  have hu : (11/50:ℝ) ≤ u := ht.trans ((le_max_right _ _).trans h.2.1)
  have htU : t ≤ 7/20 := h.1.2.trans he.2.1
  have huU : u ≤ 5/12 := h.2.2.trans he.2.2
  have hres : (7/30:ℝ) ≤ 1-t-u := by linarith
  have htu : (11/50:ℝ)*(11/50) ≤ t*u :=
    mul_le_mul ht hu (by norm_num) (by linarith)
  have hd := mul_le_mul htu hres (by norm_num : (0:ℝ) ≤ 7/30) (by nlinarith : 0 ≤ t*u)
  apply (div_le_iff₀ (pair_denominator_bound hp j hr).1).mpr
  nlinarith only [hd]

noncomputable def rectangleArea (p : SecondFunctionalParameters) (j : Term) : ℝ :=
  (upperP p j - 1/p.S) * (upperQ p j - lowerQ p j)

theorem actual_rectangle_budget (i : Fin 4) :
    (rectangleArea (parameters i) .gammaFive + rectangleArea (parameters i) .gammaSix +
      rectangleArea (parameters i) .gammaSeven + rectangleArea (parameters i) .gammaEight)*100 ≤ 4 := by
  revert i
  simp only [Fin.forall_fin_succ]
  dsimp [rectangleArea, parameters, upperP, lowerQ, upperQ]
  norm_num [row1, row2, row3, row4]

theorem actual_density_mass_bound (i : Fin 4) :
    (∫ v in (1:ℝ)..3, density (parameters i) v) ≤ 4 := by
  have hp := parameters_analytic i
  have h5 := log_mass_rectangle_bound hp .gammaFive (by norm_num : (0:ℝ) ≤ 100)
    (actual_pair_kernel_bound i .gammaFive)
  have h6 := log_mass_rectangle_bound hp .gammaSix (by norm_num : (0:ℝ) ≤ 100)
    (actual_pair_kernel_bound i .gammaSix)
  have h7 := log_mass_rectangle_bound hp .gammaSeven (by norm_num : (0:ℝ) ≤ 100)
    (actual_pair_kernel_bound i .gammaSeven)
  have h8 := log_mass_rectangle_bound hp .gammaEight (by norm_num : (0:ℝ) ≤ 100)
    (actual_pair_kernel_bound i .gammaEight)
  have hi (j : Term) := (feedback_log_integrable hp j).intervalIntegrable (a := 1) (b := 3)
  unfold density
  rw [intervalIntegral.integral_add (((hi .gammaFive).add (hi .gammaSix)).add (hi .gammaSeven))
      (hi .gammaEight),
    intervalIntegral.integral_add ((hi .gammaFive).add (hi .gammaSix)) (hi .gammaSeven),
    intervalIntegral.integral_add (hi .gammaFive) (hi .gammaSix)]
  have hb := actual_rectangle_budget i
  unfold rectangleArea at hb
  linarith only [h5, h6, h7, h8, hb]

theorem actual_matrix_row_sum (i : Fin 4) : (∑ j : Fin 4, matrix i j) ≤ 4/5 := by
  rw [matrix_row_sum_integral]
  have hclip := intervalIntegral.integral_mono_interval (f := density (parameters i))
    (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 25/10)
    (by norm_num : (25/10:ℝ) ≤ 3)
    (Filter.Eventually.of_forall (fun v => density_nonnegative _ (parameters_analytic i) v))
    (density_integrable _ (parameters_analytic i))
  have hmass := actual_density_mass_bound i
  linarith only [hclip, hmass]

end Wu2008DoubleSieve.ActualMatrixContraction

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ActualMatrixInverse

namespace Wu2008DoubleSieve.ActualMatrixInverse

open SecondFunctionalPositive ActualMatrixContraction

open scoped Classical BigOperators Matrix.Norms.Operator NNReal

theorem actual_operator_norm_le : ‖matrix‖ ≤ (4/5:ℝ) := by
  have h : ‖matrix‖₊ ≤ (⟨4/5, by norm_num⟩ : ℝ≥0) := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    change ((∑ j, ‖matrix i j‖₊ : ℝ≥0) : ℝ) ≤ (4/5:ℝ)
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (matrix_nonnegative _ _)] using actual_matrix_row_sum i
  exact h

theorem actual_operator_norm_lt_one : ‖matrix‖ < 1 :=
  actual_operator_norm_le.trans_lt (by norm_num)

theorem actual_powers_summable : Summable (fun n : ℕ => matrix ^ n) :=
  summable_geometric_of_norm_lt_one actual_operator_norm_lt_one

noncomputable def Q : Matrix (Fin 4) (Fin 4) ℝ := ∑' n : ℕ, matrix ^ n

theorem Q_mul_one_sub : Q * (1-matrix) = 1 :=
  geom_series_mul_neg matrix actual_operator_norm_lt_one

theorem Q_nonnegative (i j : Fin 4) : 0 ≤ Q i j := by
  have hs : HasSum (fun n : ℕ => (matrix ^ n : Fin 4 → Fin 4 → ℝ)) Q :=
    actual_powers_summable.hasSum
  exact HasSum.nonneg (fun n => Matrix.pow_apply_nonneg matrix_nonnegative n i j)
    (Pi.hasSum.mp (Pi.hasSum.mp hs i) j)

end Wu2008DoubleSieve.ActualMatrixInverse

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ActualMatrixInverseConsumer

namespace Wu2008DoubleSieve.ActualMatrixInverse

open SecondFunctionalPositive

open scoped BigOperators

theorem Q_mulVec_mono {x y : Fin 4 → ℝ} (h : x ≤ y) : Q.mulVec x ≤ Q.mulVec y := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (Q_nonnegative i j))

theorem solve_actual_rows {x b : Fin 4 → ℝ} (h : matrix.mulVec x + b ≤ x) :
    Q.mulVec b ≤ x := by
  have hb : b ≤ (1-matrix).mulVec x := by
    intro i
    have hi := h i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    change matrix.mulVec x i + b i ≤ x i at hi
    linarith only [hi]
  have hq := Q_mulVec_mono hb
  simpa only [Matrix.mulVec_mulVec, Q_mul_one_sub, Matrix.one_mulVec] using hq

theorem actual_lower_with_tail {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    Q.mulVec (literalSource δ + literalTail δ) ≤ actualVector δ := by
  apply solve_actual_rows
  simpa only [add_assoc] using SecondFunctionalPositive.matrix_rows_with_tail hδ hδhi

theorem actual_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    Q.mulVec (literalSource δ) ≤ actualVector δ :=
  (Q_mulVec_mono (le_add_of_nonneg_right (literalTail_nonnegative hδ hδhi))).trans
    (actual_lower_with_tail hδ hδhi)

end Wu2008DoubleSieve.ActualMatrixInverse

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GeoMassElementaryFeedback

namespace Wu2008DoubleSieve.SecondFunctionalGeometricMass.Elementary

open Real MotherPair FourthRowPhiOmega2 SecondFunctionalJointTail

open SecondFunctionalPositive

noncomputable def elementaryMass (p : SecondFunctionalParameters) : ℝ :=
  let a := 1/p.S
  let b := 1/p.kappa1
  let c := 1/p.kappa2
  let e := 1/p.kappa3
  let f := 1/p.s
  (Real.log (f/c) * elementaryMomentZero 1 b c +
    Real.log (c/b) * elementaryMomentOne 0 c e +
    Real.log (f/e) * elementaryMomentZero 1 a b + lowerThreeLog p +
    Real.log (b/a) * elementaryMomentOne 0 c f + lowerFiveLog p) +
  ((Real.log (e/c) / 2 * elementaryMomentOne 2 e f + elementaryMomentOne 4 e f / 24) +
    (elementaryMomentOne 2 c e / 2 + Real.log (f/e) / 2 * elementaryMomentZero 2 c e +
      Real.log (e/c)^2 / 2 * elementaryMomentOne 0 e f +
      Real.log (c/b) * elementaryMomentOne 1 e f))

theorem oneDimensionalMass_eq_elementary (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    FullReduction.oneDimensionalMass p = elementaryMass p := by
  obtain ⟨ha,hab,hbc,hce,hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have ha0 : 0 < 1/p.S := by linarith
  have hb0 := ha0.trans_le hab
  have hc0 := hb0.trans_le hbc
  have he0 := hc0.trans_le hce
  unfold FullReduction.oneDimensionalMass elementaryMass
  dsimp only
  rw [logMoment_zero_eq 1 hb0 hbc, logMoment_one_eq 0 hc0 hce,
    logMoment_zero_eq 1 ha0 hab, logMoment_one_eq 0 hc0 (hce.trans hef),
    logMoment_one_eq 2 he0 hef, logMoment_one_eq 4 he0 hef,
    logMoment_one_eq 2 hc0 hce, logMoment_zero_eq 2 hc0 hce,
    logMoment_one_eq 0 he0 hef, logMoment_one_eq 1 he0 hef]

theorem M_elementary (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) : SecondFunctionalJointTail.M p = elementaryMass p := by
  rw [FullReduction.M_one_dimensional p hp hs, oneDimensionalMass_eq_elementary p hp hs]

end Wu2008DoubleSieve.SecondFunctionalGeometricMass.Elementary

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourSeventhsElementaryCap

namespace Wu2008DoubleSieve.SecondFunctionalFourSevenths

open SecondFunctionalGeometricMass SecondFunctionalGeometricMass.Elementary

open SecondFunctionalJointTail

open scoped BigOperators

noncomputable def elementaryLowerMass (p : SecondFunctionalParameters) : ℝ :=
  let a := 1/p.S
  let b := 1/p.kappa1
  let c := 1/p.kappa2
  let e := 1/p.kappa3
  let f := 1/p.s
  Real.log (f/c) * elementaryMomentZero 1 b c +
    Real.log (c/b) * elementaryMomentOne 0 c e +
    Real.log (f/e) * elementaryMomentZero 1 a b + lowerThreeLog p +
    Real.log (b/a) * elementaryMomentOne 0 c f + lowerFiveLog p

theorem lowerMass_sum_eq_elementary (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    (∑ j : Fin 6, lowerMass p j) = elementaryLowerMass p := by
  obtain ⟨ha,hab,hbc,hce,hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have ha0 : 0 < 1/p.S := by linarith
  have hb0 := ha0.trans_le hab
  have hc0 := hb0.trans_le hbc
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  erw [OriginalBlocks.lowerMass_zero_blocks p hp hs,
    OriginalBlocks.lowerMass_one_blocks p hp hs, OriginalBlocks.lowerMass_two_blocks p hp hs,
    OriginalBlocks.lowerMass_three_blocks p hp hs, OriginalBlocks.lowerMass_four_blocks p hp hs,
    OriginalBlocks.lowerMass_five_blocks p hp hs]
  rw [FullReduction.selectedOrderedMass_eq_log (1 : Fin 2) hb0 hbc,
    FullReduction.selectedOrderedMass_eq_log (0 : Fin 2) hc0 hce,
    FullReduction.selectedOrderedMass_eq_log (1 : Fin 2) ha0 hab,
    FullReduction.selectedOrderedMass_eq_log (0 : Fin 2) hc0 (hce.trans hef)]
  norm_num only [Fin.val_one, Fin.val_zero, Nat.factorial]
  rw [logMoment_zero_eq 1 hb0 hbc, logMoment_one_eq 0 hc0 hce,
    logMoment_zero_eq 1 ha0 hab, logMoment_one_eq 0 hc0 (hce.trans hef)]
  norm_num [elementaryLowerMass]
  ring

noncomputable def elementaryCap (p : SecondFunctionalParameters) : ℝ :=
  elementaryMass p - (3/7) * elementaryLowerMass p +
    HighUnitSource.unitLogCap20 (1/p.kappa2) (1/p.kappa3) (1/p.s) +
    HighUnitSource.unitLogCap21 (1/p.kappa3) (1/p.s)

theorem analyticCap_eq_elementary (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) : analyticCap p = elementaryCap p := by
  unfold elementaryCap
  rw [← M_elementary p hp hs, ← lowerMass_sum_eq_elementary p hp hs]
  unfold analyticCap SecondFunctionalJointTail.M
  ring

end Wu2008DoubleSieve.SecondFunctionalFourSevenths

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourSeventhsConsumer

namespace Wu2008DoubleSieve.SecondFunctionalFourSevenths

open Real MotherPair FourthRowPhiOmega2 SecondFunctionalPositive

noncomputable def analyticCost (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 +
    SecondFunctionalCoupledFeedback.classical p + (2/(1-2*δ)) *
      (omega3XIntegralEnvelope p.kappa3 p.kappa1 + analyticCap p)

theorem original_cost_le (i : Fin 4) {δ : ℝ} (hδhi : δ ≤ 1/10) :
    SecondFunctionalCoupledFeedback.cost (parameters i) δ ≤ analyticCost (parameters i) δ := by
  have hpay := mul_le_mul_of_nonneg_left (original_jointSup_bound i)
    (show 0 ≤ 2/(1-2*δ) by apply div_nonneg (by norm_num); linarith)
  unfold SecondFunctionalCoupledFeedback.cost analyticCost
  linarith only [hpay]

theorem original_actual_limit (i : Fin 4) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    wuUpperCoefficient (parameters i).s +
      (SecondFunctionalCoupledFeedback.gain (parameters i) δ - analyticCost (parameters i) δ)/5 ≤
      wuImprovementLimit true δ (parameters i).s := by
  have h := SecondFunctionalCoupledFeedback.actual_limit (parameters i) (parameters_analytic i) hδ hδhi
  have hc := original_cost_le i hδhi
  linarith only [h, hc]

end Wu2008DoubleSieve.SecondFunctionalFourSevenths

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourSeventhsElementaryFeedback

namespace Wu2008DoubleSieve.SecondFunctionalFourSevenths

open MotherPair FourthRowPhiOmega2 SecondFunctionalPositive ActualMatrixInverse

noncomputable def elementaryAnalyticCost (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 +
    SecondFunctionalCoupledFeedback.classical p + (2/(1-2*δ)) *
      (omega3XIntegralEnvelope p.kappa3 p.kappa1 + elementaryCap p)

end Wu2008DoubleSieve.SecondFunctionalFourSevenths

end

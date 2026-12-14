import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Base

section


namespace Robin1984

noncomputable section

theorem actualExponentState_lyapunov_pos_iff_strictRobinInequality
    {n : Nat} (hnCut : 5040 < n) :
    0 < Robin1984.lyapunov (actualExponentState n) <->
      Robin1984.Core.NativeRobinInequality n := by
  have hnPos : 0 < n := Nat.zero_lt_of_lt hnCut
  have hnNe : Not (n = 0) := Nat.ne_of_gt hnPos
  have hAbundancyPos : 0 < abundancy n := abundancy_pos hnPos
  have hBoundPos : 0 < robinBoundRatio n :=
    robinBoundRatio_pos_of_cutoff hnCut
  rw [strictRobinInequality_iff_abundancy_lt_bound hnPos]
  unfold Robin1984.lyapunov
  rw [actualExponentState_logN_eq_log hnNe,
    actualExponentState_logSigmaOverN_eq_log_abundancy hnNe]
  constructor
  case mp =>
    intro hMargin
    have hLog :
        Real.log (abundancy n) < Real.log (robinBoundRatio n) := by
      rw [log_robinBoundRatio_eq_of_cutoff hnCut]
      linarith
    calc
      abundancy n = Real.exp (Real.log (abundancy n)) :=
        (Real.exp_log hAbundancyPos).symm
      _ < Real.exp (Real.log (robinBoundRatio n)) :=
        Real.exp_lt_exp.mpr hLog
      _ = robinBoundRatio n := Real.exp_log hBoundPos
  case mpr =>
    intro hRobin
    have hLog :
        Real.log (abundancy n) < Real.log (robinBoundRatio n) :=
      Real.log_lt_log hAbundancyPos hRobin
    rw [log_robinBoundRatio_eq_of_cutoff hnCut] at hLog
    linarith


end

end Robin1984
end

section


namespace Robin1984

noncomputable section


/-- Constructive tangent-support transfer: if `q` has at least the fixed
Robin-tangent CA objective of `n`, then Robin at `q` implies Robin at `n`. -/
theorem strictRobinInequality_of_tangentCAObjective_ge
    {n q : Nat}
    (hnCut : 5040 < n)
    (hqCut : 5040 < q)
    (hObj :
      caLogObjective (robinFrontierCutoff n) n <=
        caLogObjective (robinFrontierCutoff n) q)
    (hqRobin : Robin1984.Core.NativeRobinInequality q) :
    Robin1984.Core.NativeRobinInequality n := by
  have hnPos : 0 < n := Nat.zero_lt_of_lt hnCut
  have hqPos : 0 < q := Nat.zero_lt_of_lt hqCut
  have hnNe : Not (n = 0) := Nat.ne_of_gt hnPos
  have hqNe : Not (q = 0) := Nat.ne_of_gt hqPos
  have hnLogOne : 1 < Real.log (n : Real) := by
    have hnRealPos : (0 : Real) < (n : Real) := by
      exact_mod_cast hnPos
    rw [Real.lt_log_iff_exp_lt hnRealPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hqLogOne : 1 < Real.log (q : Real) := by
    have hqRealPos : (0 : Real) < (q : Real) := by
      exact_mod_cast hqPos
    rw [Real.lt_log_iff_exp_lt hqRealPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < q))
  have hObjLog := hObj
  rw [caLogObjective_eq_log_abundancy_sub
        (eps := robinFrontierCutoff n) hnPos,
      caLogObjective_eq_log_abundancy_sub
        (eps := robinFrontierCutoff n) hqPos] at hObjLog
  unfold robinFrontierCutoff at hObjLog
  have hTangent :=
    log_log_sub_le_frontier_tangent_global hnLogOne hqLogOne
  have hqMargin : 0 < Robin1984.lyapunov (actualExponentState q) :=
    (actualExponentState_lyapunov_pos_iff_strictRobinInequality hqCut).2
      hqRobin
  have hnMargin : 0 < Robin1984.lyapunov (actualExponentState n) := by
    unfold Robin1984.lyapunov at hqMargin
    unfold Robin1984.lyapunov
    rw [actualExponentState_logN_eq_log hqNe,
      actualExponentState_logSigmaOverN_eq_log_abundancy hqNe] at hqMargin
    rw [actualExponentState_logN_eq_log hnNe,
      actualExponentState_logSigmaOverN_eq_log_abundancy hnNe]
    linarith
  exact
    (actualExponentState_lyapunov_pos_iff_strictRobinInequality hnCut).1
      hnMargin

/-- A Robin-good colossally abundant maximizer at `n`'s own tangent cutoff
constructively covers `n`. -/
theorem strictRobinInequality_of_tangent_colossallyAbundant
    {n q : Nat}
    (hnCut : 5040 < n)
    (hqCut : 5040 < q)
    (hCA : IsColossallyAbundantWith q (robinFrontierCutoff n))
    (hqRobin : Robin1984.Core.NativeRobinInequality q) :
    Robin1984.Core.NativeRobinInequality n := by
  apply strictRobinInequality_of_tangentCAObjective_ge hnCut hqCut
  case hObj =>
    exact hCA.logObjective_max (by omega : 1 < n)
  case hqRobin =>
    exact hqRobin

/-- If `5040` and `55440` are CA maximizers at a shared transition parameter,
then every maximizer at a smaller positive parameter lies above `5040`. -/
theorem tangentCAMaximizer_above_5040_of_shared_5040_55440
    {n q : Nat} {eps0 : Real}
    (hnCut : 5040 < n)
    (hEps : robinFrontierCutoff n < eps0)
    (h5040 : IsColossallyAbundantWith 5040 eps0)
    (h55440 : IsColossallyAbundantWith 55440 eps0)
    (hqCA : IsColossallyAbundantWith q (robinFrontierCutoff n)) :
    5040 < q := by
  by_contra hNot
  have hqLe : q <= 5040 := Nat.le_of_not_gt hNot
  have hqPos : 0 < q := Nat.zero_lt_of_lt hqCA.one_lt
  have hLambdaPos : 0 < robinFrontierCutoff n :=
    robinFrontierCutoff_pos_of_cutoff hnCut
  have hEq :
      caLogObjective eps0 5040 = caLogObjective eps0 55440 :=
    le_antisymm
      (h55440.logObjective_max (by norm_num : 1 < 5040))
      (h5040.logObjective_max (by norm_num : 1 < 55440))
  have hSmall :
      caLogObjective eps0 q <= caLogObjective eps0 5040 :=
    h5040.logObjective_max hqCA.one_lt
  have hMax :
      caLogObjective (robinFrontierCutoff n) 55440 <=
        caLogObjective (robinFrontierCutoff n) q :=
    hqCA.logObjective_max (by norm_num : 1 < 55440)
  rw [caLogObjective_eq_log_abundancy_sub (by norm_num : 0 < 5040),
      caLogObjective_eq_log_abundancy_sub (by norm_num : 0 < 55440)] at hEq
  rw [caLogObjective_eq_log_abundancy_sub hqPos,
      caLogObjective_eq_log_abundancy_sub (by norm_num : 0 < 5040)] at hSmall
  rw [caLogObjective_eq_log_abundancy_sub (by norm_num : 0 < 55440),
      caLogObjective_eq_log_abundancy_sub hqPos] at hMax
  have hqCastLe : (q : Real) <= (5040 : Real) := by
    exact_mod_cast hqLe
  have hLogqLe : Real.log (q : Real) <= Real.log (5040 : Real) :=
    Real.log_le_log (by exact_mod_cast hqPos) hqCastLe
  have hLogStep : Real.log (5040 : Real) < Real.log (55440 : Real) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hPenaltyNonneg :
      0 <= (eps0 - robinFrontierCutoff n) *
        (Real.log (5040 : Real) - Real.log (q : Real)) :=
    mul_nonneg (sub_nonneg.mpr hEps.le) (sub_nonneg.mpr hLogqLe)
  have hStepPositive :
      0 < (eps0 - robinFrontierCutoff n) *
        (Real.log (55440 : Real) - Real.log (5040 : Real)) :=
    mul_pos (sub_pos.mpr hEps) (sub_pos.mpr hLogStep)
  have hSmallTransport :
      (Real.log (abundancy q) -
          robinFrontierCutoff n * Real.log (q : Real)) -
        (Real.log (abundancy 5040) -
          robinFrontierCutoff n * Real.log (5040 : Real)) =
      ((Real.log (abundancy q) - eps0 * Real.log (q : Real)) -
        (Real.log (abundancy 5040) - eps0 * Real.log (5040 : Real))) -
      (eps0 - robinFrontierCutoff n) *
        (Real.log (5040 : Real) - Real.log (q : Real)) := by
    ring
  have hSmallAtLambda :
      Real.log (abundancy q) -
          robinFrontierCutoff n * Real.log (q : Real) <=
        Real.log (abundancy 5040) -
          robinFrontierCutoff n * Real.log (5040 : Real) := by
    apply sub_nonpos.mp
    rw [hSmallTransport]
    apply sub_nonpos.mpr
    exact (sub_nonpos.mpr hSmall).trans hPenaltyNonneg
  have hStepTransport :
      (Real.log (abundancy 55440) -
          robinFrontierCutoff n * Real.log (55440 : Real)) -
        (Real.log (abundancy 5040) -
          robinFrontierCutoff n * Real.log (5040 : Real)) =
      ((Real.log (abundancy 55440) - eps0 * Real.log (55440 : Real)) -
        (Real.log (abundancy 5040) - eps0 * Real.log (5040 : Real))) +
      (eps0 - robinFrontierCutoff n) *
        (Real.log (55440 : Real) - Real.log (5040 : Real)) := by
    ring
  have hStepAtLambda :
      Real.log (abundancy 5040) -
          robinFrontierCutoff n * Real.log (5040 : Real) <
        Real.log (abundancy 55440) -
          robinFrontierCutoff n * Real.log (55440 : Real) := by
    apply sub_pos.mp
    rw [hStepTransport]
    have hBaseZero :
        (Real.log (abundancy 55440) -
            eps0 * Real.log (55440 : Real)) -
          (Real.log (abundancy 5040) -
            eps0 * Real.log (5040 : Real)) = 0 :=
      sub_eq_zero.mpr hEq.symm
    exact add_pos_of_nonneg_of_pos hBaseZero.ge hStepPositive
  exact (not_lt_of_ge (hMax.trans hSmallAtLambda)) hStepAtLambda

end

end Robin1984
end

section



namespace Robin1984


/-- Continuous first-layer gain `log(1 + 1/t)`. -/
noncomputable def firstLayerContinuousGain (t : ℝ) : ℝ :=
  Real.log (1 + t⁻¹)


/-- First-layer threshold as a continuous function of the prime scale. -/
noncomputable def firstLayerThreshold (t : ℝ) : ℝ :=
  firstLayerContinuousGain t / Real.log t


lemma hasDerivAt_firstLayerContinuousGain
    {t : ℝ}
    (ht : t ≠ 0)
    (harg : 1 + 1 / t ≠ 0) :
    HasDerivAt firstLayerContinuousGain (-(1 / (t^2)) / (1 + 1 / t)) t := by
  unfold firstLayerContinuousGain
  have hdiv : HasDerivAt (fun u : ℝ => 1 / u) ((0 * t - 1 * 1) / t ^ 2) t := by
    exact (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht
  have hslope : (0 * t - 1 * 1) / t ^ 2 = -(1 / t^2) := by
    field_simp [ht]
    ring
  have hinner : HasDerivAt (fun u : ℝ => 1 + 1 / u) (-(1 / t^2)) t := by
    exact (hdiv.const_add (1 : Real)).congr_deriv hslope
  simpa [one_div] using hinner.log harg


lemma firstLayerThreshold_derivativeNumerator_neg
    {t : ℝ}
    (ht : 1 < t) :
    (-(1 / (t^2)) / (1 + 1 / t)) * Real.log t -
        firstLayerContinuousGain t * (1 / t) < 0 := by
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  have hlogpos : 0 < Real.log t := Real.log_pos ht
  have hgainpos : 0 < firstLayerContinuousGain t := by
    unfold firstLayerContinuousGain
    apply Real.log_pos
    have hinvpos : 0 < t⁻¹ := inv_pos.mpr htpos
    linarith
  have hdenpos : 0 < 1 + 1 / t := by
    have hinvpos : 0 < 1 / t := by positivity
    linarith
  have hleftneg : (-(1 / (t^2)) / (1 + 1 / t)) * Real.log t < 0 := by
    have hslopeNeg : (-(1 / (t^2)) / (1 + 1 / t)) < 0 := by
      have ht2pos : 0 < t^2 := sq_pos_of_ne_zero htne
      have hinv2pos : 0 < 1 / (t^2) := by positivity
      have hnumneg : -(1 / (t^2)) < 0 := by linarith
      exact div_neg_of_neg_of_pos hnumneg hdenpos
    exact mul_neg_of_neg_of_pos hslopeNeg hlogpos
  have hrightpos : 0 < firstLayerContinuousGain t * (1 / t) := by
    have hinvpos : 0 < 1 / t := by positivity
    exact mul_pos hgainpos hinvpos
  nlinarith

lemma hasDerivAt_firstLayerThreshold
    {t : ℝ}
    (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => firstLayerThreshold u)
      (((-(1 / (t^2)) / (1 + 1 / t)) * Real.log t -
          firstLayerContinuousGain t * (1 / t)) / (Real.log t)^2) t := by
  unfold firstLayerThreshold
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  have harg : 1 + 1 / t ≠ 0 := by
    have hinvpos : 0 < 1 / t := by positivity
    positivity
  have hg := hasDerivAt_firstLayerContinuousGain (t := t) htne harg
  have hlogd : HasDerivAt (fun u : ℝ => Real.log u) (1 / t) t := by
    simpa [one_div] using Real.hasDerivAt_log htne
  have hlogne : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  exact hg.div hlogd hlogne

lemma firstLayerThreshold_derivative_neg
    {t : ℝ}
    (ht : 1 < t) :
    ((-(1 / (t^2)) / (1 + 1 / t)) * Real.log t -
        firstLayerContinuousGain t * (1 / t)) / (Real.log t)^2 < 0 := by
  have hnum := firstLayerThreshold_derivativeNumerator_neg ht
  have hdenpos : 0 < (Real.log t)^2 := sq_pos_of_ne_zero (ne_of_gt (Real.log_pos ht))
  exact div_neg_of_neg_of_pos hnum hdenpos

lemma strictAntiOn_firstLayerThreshold :
    StrictAntiOn firstLayerThreshold (Set.Ioi (1 : ℝ)) := by
  exact strictAntiOn_of_deriv_neg (convex_Ioi (1 : ℝ))
    (by
      intro x hx
      exact (hasDerivAt_firstLayerThreshold (t := x) hx).continuousAt.continuousWithinAt)
    (by
      intro x hx
      rw [interior_Ioi] at hx
      have hder := hasDerivAt_firstLayerThreshold (t := x) hx
      rw [hder.deriv]
      exact firstLayerThreshold_derivative_neg hx)

lemma firstLayerThreshold_antitone_on_gt_one
    {a b : ℝ}
    (ha : 1 < a)
    (hab : a ≤ b) :
    firstLayerThreshold b ≤ firstLayerThreshold a := by
  by_cases heq : a = b
  · subst b
    exact le_rfl
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hb : b ∈ Set.Ioi (1 : ℝ) := by
      exact lt_trans ha hlt
    have ha' : a ∈ Set.Ioi (1 : ℝ) := ha
    exact (strictAntiOn_firstLayerThreshold ha' hb hlt).le

lemma firstLayerThreshold_nat_antitone
    {p q : ℕ}
    (hp : 1 < p)
    (hpq : p ≤ q) :
    firstLayerThreshold (q : ℝ) ≤ firstLayerThreshold (p : ℝ) := by
  have hpReal : 1 < (p : ℝ) := by exact_mod_cast hp
  have hpqReal : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  exact firstLayerThreshold_antitone_on_gt_one hpReal hpqReal


lemma firstLayerEvent_threshold_antitone
    {e f : Event}
    (hej : e.j = 1)
    (hfj : f.j = 1)
    (hpf : e.p ≤ f.p) :
    f.threshold ≤ e.threshold := by
  rw [Event.threshold_eq_firstLayer_of_j_eq_one hej,
    Event.threshold_eq_firstLayer_of_j_eq_one hfj]
  exact firstLayerThreshold_nat_antitone e.hp.one_lt hpf


end Robin1984
end

section


namespace Robin1984

noncomputable section

private theorem startup_mul_div_cancel_left_pos
    (x y : Real) (hx : 0 < x) :
    x * y / x = y := by
  field_simp [ne_of_gt hx]

private theorem startup_div_div_cancel_left_pos
    (x y : Real) (hx : 0 < x) (hy : 0 < y) :
    (x / y) / x = 1 / y := by
  field_simp [ne_of_gt hx, ne_of_gt hy]

/-- The shared CA transition parameter of `5040` and `55440`. -/
def ca5040To55440Cutoff : Real :=
  Robin1984.firstLayerThreshold (11 : Real)

/-- Every prime divisor of `5040` is one of its four prime bases. -/
theorem prime_dvd_5040_cases
    {p : Nat} (hp : Nat.Prime p) (hd : Dvd.dvd p 5040) :
    Or (p = 2) (Or (p = 3) (Or (p = 5) (p = 7))) := by
  have hfac : 5040 = (((2 ^ 4) * (3 ^ 2)) * 5) * 7 := by
    norm_num
  rw [hfac] at hd
  exact Or.elim (hp.dvd_mul.mp hd)
    (fun h235 =>
      Or.elim (hp.dvd_mul.mp h235)
        (fun h23 =>
          Or.elim (hp.dvd_mul.mp h23)
            (fun h2 => Or.inl
              ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
                (hp.dvd_of_dvd_pow h2)))
            (fun h3 => Or.inr (Or.inl
              ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
                (hp.dvd_of_dvd_pow h3)))))
        (fun h5 => Or.inr (Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)))))
    (fun h7 => Or.inr (Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7))))

/-- A rational power certificate puts an event threshold above `1 / N`. -/
theorem one_div_nat_lt_event_threshold_of_prime_lt_gainRatio_pow
    {e : Robin1984.Event} {N : Nat} (hN : 0 < N)
    (hPow :
      (e.p : Real) <
        (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) ^ N) :
    1 / (N : Real) < e.threshold := by
  have hNReal : (0 : Real) < (N : Real) := by
    exact_mod_cast hN
  have hRatioPos :
      0 < Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j := by
    apply Robin1984.eventGainRatio_pos
    rw [zpow_neg_one]
    exact inv_pos.mpr e.prime_pos
    rw [zpow_neg_one]
    have hpOne : (1 : Real) < (e.p : Real) := by
      exact_mod_cast e.hp.one_lt
    have hInv :=
      (div_lt_div_iff_of_pos_left (a := (1 : Real))
        (by norm_num : (0 : Real) < 1) e.prime_pos
        (by norm_num : (0 : Real) < 1)).2 hpOne
    simpa [one_div] using hInv
    exact e.hj
  have hLogPow :
      Real.log (e.p : Real) <
        (N : Real) *
          Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) := by
    have hLog := Real.log_lt_log e.prime_pos hPow
    simpa [Real.log_pow] using hLog
  have hDiv :
      Real.log (e.p : Real) / (N : Real) <
        Real.log
          (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) := by
    have hScaled :=
      (div_lt_div_iff_of_pos_right hNReal).2 hLogPow
    calc
      Real.log (e.p : Real) / (N : Real) <
          ((N : Real) *
              Real.log
                (Robin1984.eventGainRatio
                  ((e.p : Real) ^ (-1 : Int)) e.j)) / (N : Real) := hScaled
      _ = Real.log
          (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) := by
        exact startup_mul_div_cancel_left_pos _ _ hNReal
  have hFinal :=
    (div_lt_div_iff_of_pos_right e.log_prime_pos).2 hDiv
  have hBound :
      1 / (N : Real) <
        Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) /
          Real.log (e.p : Real) := by
    calc
      1 / (N : Real) =
          (Real.log (e.p : Real) / (N : Real)) /
            Real.log (e.p : Real) := by
        exact
          (startup_div_div_cancel_left_pos _ _ e.log_prime_pos hNReal).symm
      _ < Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) /
          Real.log (e.p : Real) := hFinal
  rw [Robin1984.Event.threshold, Robin1984.event_gain_eq_log_eventGainRatio]
  simpa [zpow_neg_one] using hBound

/-- A rational power certificate puts an event threshold below `1 / N`. -/
theorem event_threshold_lt_one_div_nat_of_gainRatio_pow_lt_prime
    {e : Robin1984.Event} {N : Nat} (hN : 0 < N)
    (hPow :
      (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) ^ N <
        (e.p : Real)) :
    e.threshold < 1 / (N : Real) := by
  have hNReal : (0 : Real) < (N : Real) := by
    exact_mod_cast hN
  have hRatioPos :
      0 < Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j := by
    apply Robin1984.eventGainRatio_pos
    rw [zpow_neg_one]
    exact inv_pos.mpr e.prime_pos
    rw [zpow_neg_one]
    have hpOne : (1 : Real) < (e.p : Real) := by
      exact_mod_cast e.hp.one_lt
    have hInv :=
      (div_lt_div_iff_of_pos_left (a := (1 : Real))
        (by norm_num : (0 : Real) < 1) e.prime_pos
        (by norm_num : (0 : Real) < 1)).2 hpOne
    simpa [one_div] using hInv
    exact e.hj
  have hLogPow :
      (N : Real) *
          Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) <
        Real.log (e.p : Real) := by
    have hLog := Real.log_lt_log (pow_pos hRatioPos N) hPow
    simpa [Real.log_pow] using hLog
  have hDiv :
      Real.log
          (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) <
        Real.log (e.p : Real) / (N : Real) := by
    have hScaled :=
      (div_lt_div_iff_of_pos_right hNReal).2 hLogPow
    calc
      Real.log
          (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) =
          ((N : Real) *
              Real.log
                (Robin1984.eventGainRatio
                  ((e.p : Real) ^ (-1 : Int)) e.j)) / (N : Real) := by
        exact (startup_mul_div_cancel_left_pos _ _ hNReal).symm
      _ < Real.log (e.p : Real) / (N : Real) := hScaled
  have hFinal :=
    (div_lt_div_iff_of_pos_right e.log_prime_pos).2 hDiv
  have hBound :
      Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) /
          Real.log (e.p : Real) <
        1 / (N : Real) := by
    calc
      Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) /
          Real.log (e.p : Real) <
          (Real.log (e.p : Real) / (N : Real)) /
            Real.log (e.p : Real) := hFinal
      _ = 1 / (N : Real) := by
        exact startup_div_div_cancel_left_pos _ _ e.log_prime_pos hNReal
  rw [Robin1984.Event.threshold, Robin1984.event_gain_eq_log_eventGainRatio]
  simpa [zpow_neg_one] using hBound

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem one_pos_nat : 0 < (1 : Nat) := by norm_num

/-- The event whose admission changes `5040` into `55440`. -/
def ca5040To55440Event : Robin1984.Event :=
  Robin1984.layerEventOfPrime 11 1 prime_11 one_pos_nat

theorem ca5040To55440Event_threshold_eq_cutoff :
    ca5040To55440Event.threshold = ca5040To55440Cutoff := by
  rw [Robin1984.Event.threshold_eq_firstLayer_of_j_eq_one
    (e := ca5040To55440Event) (by rfl)]
  rfl

/-- Exact rational enclosure used to separate all non-tie startup events. -/
theorem ca5040To55440Cutoff_lower :
    (1 : Real) / 34 < ca5040To55440Cutoff := by
  rw [<- ca5040To55440Event_threshold_eq_cutoff]
  apply one_div_nat_lt_event_threshold_of_prime_lt_gainRatio_pow
    (e := ca5040To55440Event) (N := 34) (by norm_num)
  norm_num [ca5040To55440Event, Robin1984.layerEventOfPrime,
    Robin1984.eventGainRatio]

theorem ca5040To55440Cutoff_upper :
    ca5040To55440Cutoff < (1 : Real) / 22 := by
  rw [<- ca5040To55440Event_threshold_eq_cutoff]
  apply event_threshold_lt_one_div_nat_of_gainRatio_pow_lt_prime
    (e := ca5040To55440Event) (N := 22) (by norm_num)
  norm_num [ca5040To55440Event, Robin1984.layerEventOfPrime,
    Robin1984.eventGainRatio]

theorem factorization_5040_at_11 :
    Nat.factorization 5040 11 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  norm_num

theorem ca5040To55440Event_is_first_missing :
    ca5040To55440Event.j =
      Nat.factorization 5040 ca5040To55440Event.p + 1 := by
  simp [ca5040To55440Event, Robin1984.layerEventOfPrime,
    factorization_5040_at_11]

/-- The two startup integers have exactly the same tangent objective. -/
theorem caLogObjective_55440_eq_5040_at_cutoff :
    caLogObjective ca5040To55440Cutoff 55440 =
      caLogObjective ca5040To55440Cutoff 5040 := by
  have hWeightZero :
      Robin1984.eventReducedWeight ca5040To55440Cutoff
          ca5040To55440Event = 0 :=
    Robin1984.eventReducedWeight_eq_zero_of_threshold_eq
      ca5040To55440Event_threshold_eq_cutoff
  have hVariation :=
    eventReducedWeight_add_first_eq_logVariation
      (n := 5040) (eps := ca5040To55440Cutoff)
      (first := ca5040To55440Event)
      (by norm_num) ca5040To55440Event_is_first_missing
  rw [hVariation] at hWeightZero
  norm_num [ca5040To55440Event, Robin1984.layerEventOfPrime] at hWeightZero
  linarith

/-- One startup CA certificate suffices: the exact tie promotes it to `55440`. -/
theorem colossallyAbundantWith_55440_of_5040
    (h5040 : IsColossallyAbundantWith 5040 ca5040To55440Cutoff) :
    IsColossallyAbundantWith 55440 ca5040To55440Cutoff := by
  have hLogEq := caLogObjective_55440_eq_5040_at_cutoff
  unfold caLogObjective at hLogEq
  have h55440Pos : 0 < caObjective ca5040To55440Cutoff 55440 :=
    caObjective_pos (by norm_num)
  have h5040Pos : 0 < caObjective ca5040To55440Cutoff 5040 :=
    caObjective_pos (by norm_num)
  have hObjEq :
      caObjective ca5040To55440Cutoff 55440 =
        caObjective ca5040To55440Cutoff 5040 :=
    le_antisymm
      ((Real.log_le_log_iff h55440Pos h5040Pos).mp (le_of_eq hLogEq))
      ((Real.log_le_log_iff h5040Pos h55440Pos).mp (le_of_eq hLogEq.symm))
  exact And.intro h5040.eps_pos
    (And.intro (by norm_num)
      (by
        intro k hk
        rw [hObjEq]
        exact h5040.objective_max hk))

/-- A complete sign classification makes `base` maximize reduced packet
weight among every finite competitor packet. -/
theorem eventPacketReducedWeight_le_of_complete_signs
    {lambda : Real} {base events : Finset Robin1984.Event}
    (hBase : forall e : Robin1984.Event,
      Membership.mem base e -> 0 <= Robin1984.eventReducedWeight lambda e)
    (hOutside : forall e : Robin1984.Event,
      Membership.mem events e -> Not (Membership.mem base e) ->
        Robin1984.eventReducedWeight lambda e <= 0) :
    Robin1984.eventPacketReducedWeight lambda events <=
      Robin1984.eventPacketReducedWeight lambda base := by
  classical
  let common : Finset Robin1984.Event :=
    events.filter (fun e => Membership.mem base e)
  have hCommonEvent : common <= events := by
    exact Finset.filter_subset _ _
  have hCommonBase : common <= base := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hEventSplit :=
    Finset.sum_sdiff hCommonEvent
      (f := fun e => Robin1984.eventReducedWeight lambda e)
  have hBaseSplit :=
    Finset.sum_sdiff hCommonBase
      (f := fun e => Robin1984.eventReducedWeight lambda e)
  have hEventRemainder :
      Finset.sum (events \ common)
          (fun e => Robin1984.eventReducedWeight lambda e) <= 0 := by
    calc
      Finset.sum (events \ common)
          (fun e => Robin1984.eventReducedWeight lambda e) <=
          Finset.sum (events \ common) (fun _ => 0) := by
        apply Finset.sum_le_sum
        intro e he
        have heParts := Finset.mem_sdiff.mp he
        have hNotBase : Not (Membership.mem base e) := by
          intro heBase
          exact heParts.2
            (Finset.mem_filter.mpr (And.intro heParts.1 heBase))
        exact hOutside e heParts.1 hNotBase
      _ = 0 := by simp
  have hBaseRemainder :
      0 <= Finset.sum (base \ common)
        (fun e => Robin1984.eventReducedWeight lambda e) := by
    apply Finset.sum_nonneg
    intro e he
    exact hBase e (Finset.mem_sdiff.mp he).1
  unfold Robin1984.eventPacketReducedWeight
  linarith

theorem factorization_5040_at_2 : Nat.factorization 5040 2 = 4 := by
  have hMul := congrArg (fun f => f 2)
    (Nat.factorization_mul (a := 16) (b := 315)
      (by norm_num) (by norm_num))
  have hLeft : Nat.factorization 16 2 = 4 := by
    simpa using Nat.factorization_pow_self (p := 2) (n := 4) Nat.prime_two
  have hRight : Nat.factorization 315 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  calc
    Nat.factorization 5040 2 =
        Nat.factorization 16 2 + Nat.factorization 315 2 := by
      simpa using hMul
    _ = 4 := by rw [hLeft, hRight]

theorem factorization_5040_at_3 : Nat.factorization 5040 3 = 2 := by
  have hp : Nat.Prime 3 := by norm_num
  have hMul := congrArg (fun f => f 3)
    (Nat.factorization_mul (a := 9) (b := 560)
      (by norm_num) (by norm_num))
  have hLeft : Nat.factorization 9 3 = 2 := by
    simpa using Nat.factorization_pow_self (p := 3) (n := 2) hp
  have hRight : Nat.factorization 560 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  calc
    Nat.factorization 5040 3 =
        Nat.factorization 9 3 + Nat.factorization 560 3 := by
      simpa using hMul
    _ = 2 := by rw [hLeft, hRight]

theorem factorization_5040_at_5 : Nat.factorization 5040 5 = 1 := by
  have hp : Nat.Prime 5 := by norm_num
  have hMul := congrArg (fun f => f 5)
    (Nat.factorization_mul (a := 5) (b := 1008)
      (by norm_num) (by norm_num))
  have hLeft : Nat.factorization 5 5 = 1 := hp.factorization_self
  have hRight : Nat.factorization 1008 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  calc
    Nat.factorization 5040 5 =
        Nat.factorization 5 5 + Nat.factorization 1008 5 := by
      simpa using hMul
    _ = 1 := by rw [hLeft, hRight]

theorem factorization_5040_at_7 : Nat.factorization 5040 7 = 1 := by
  have hp : Nat.Prime 7 := by norm_num
  have hMul := congrArg (fun f => f 7)
    (Nat.factorization_mul (a := 7) (b := 720)
      (by norm_num) (by norm_num))
  have hLeft : Nat.factorization 7 7 = 1 := hp.factorization_self
  have hRight : Nat.factorization 720 7 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  calc
    Nat.factorization 5040 7 =
        Nat.factorization 7 7 + Nat.factorization 720 7 := by
      simpa using hMul
    _ = 1 := by rw [hLeft, hRight]

theorem cutoff_lt_event_threshold_of_pow22_certificate
    (e : Robin1984.Event)
    (hPow :
      (e.p : Real) <
        (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) ^ 22) :
    ca5040To55440Cutoff < e.threshold :=
  lt_trans ca5040To55440Cutoff_upper
    (one_div_nat_lt_event_threshold_of_prime_lt_gainRatio_pow
      (e := e) (N := 22) (by norm_num) hPow)

theorem event_threshold_lt_cutoff_of_pow34_certificate
    (e : Robin1984.Event)
    (hPow :
      (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) ^ 34 <
        (e.p : Real)) :
    e.threshold < ca5040To55440Cutoff :=
  lt_trans
    (event_threshold_lt_one_div_nat_of_gainRatio_pow_lt_prime
      (e := e) (N := 34) (by norm_num) hPow)
    ca5040To55440Cutoff_lower

def ca5040Top2 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 2 4 Nat.prime_two (by norm_num)

def ca5040Top3 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 3 2 (by norm_num) (by norm_num)

def ca5040Top5 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 5 1 (by norm_num) one_pos_nat

def ca5040Top7 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 7 1 (by norm_num) one_pos_nat

def ca5040FirstMissing2 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 2 5 Nat.prime_two (by norm_num)

def ca5040FirstMissing3 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 3 3 (by norm_num) (by norm_num)

def ca5040FirstMissing5 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 5 2 (by norm_num) (by norm_num)

def ca5040FirstMissing7 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 7 2 (by norm_num) (by norm_num)

theorem cutoff_lt_ca5040Top2_threshold :
    ca5040To55440Cutoff < ca5040Top2.threshold := by
  apply cutoff_lt_event_threshold_of_pow22_certificate
  change (2 : Real) <
    (Robin1984.eventGainRatio ((2 : Real) ^ (-1 : Int)) 4) ^ 22
  have hRatio :
      Robin1984.eventGainRatio ((2 : Real) ^ (-1 : Int)) 4 =
        (31 : Real) / 30 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num

theorem cutoff_lt_ca5040Top3_threshold :
    ca5040To55440Cutoff < ca5040Top3.threshold := by
  apply cutoff_lt_event_threshold_of_pow22_certificate
  change (3 : Real) <
    (Robin1984.eventGainRatio ((3 : Real) ^ (-1 : Int)) 2) ^ 22
  have hRatio :
      Robin1984.eventGainRatio ((3 : Real) ^ (-1 : Int)) 2 =
        (13 : Real) / 12 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num

theorem cutoff_lt_ca5040Top5_threshold :
    ca5040To55440Cutoff < ca5040Top5.threshold := by
  apply cutoff_lt_event_threshold_of_pow22_certificate
  change (5 : Real) <
    (Robin1984.eventGainRatio ((5 : Real) ^ (-1 : Int)) 1) ^ 22
  have hRatio :
      Robin1984.eventGainRatio ((5 : Real) ^ (-1 : Int)) 1 =
        (6 : Real) / 5 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num

theorem cutoff_lt_ca5040Top7_threshold :
    ca5040To55440Cutoff < ca5040Top7.threshold := by
  apply cutoff_lt_event_threshold_of_pow22_certificate
  change (7 : Real) <
    (Robin1984.eventGainRatio ((7 : Real) ^ (-1 : Int)) 1) ^ 22
  have hRatio :
      Robin1984.eventGainRatio ((7 : Real) ^ (-1 : Int)) 1 =
        (8 : Real) / 7 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num

theorem ca5040FirstMissing2_threshold_lt_cutoff :
    ca5040FirstMissing2.threshold < ca5040To55440Cutoff := by
  apply event_threshold_lt_cutoff_of_pow34_certificate
  change (Robin1984.eventGainRatio ((2 : Real) ^ (-1 : Int)) 5) ^ 34 <
    (2 : Real)
  have hRatio :
      Robin1984.eventGainRatio ((2 : Real) ^ (-1 : Int)) 5 =
        (63 : Real) / 62 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num

theorem ca5040FirstMissing3_threshold_lt_cutoff :
    ca5040FirstMissing3.threshold < ca5040To55440Cutoff := by
  apply event_threshold_lt_cutoff_of_pow34_certificate
  change (Robin1984.eventGainRatio ((3 : Real) ^ (-1 : Int)) 3) ^ 34 <
    (3 : Real)
  have hRatio :
      Robin1984.eventGainRatio ((3 : Real) ^ (-1 : Int)) 3 =
        (40 : Real) / 39 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num

theorem ca5040FirstMissing5_threshold_lt_cutoff :
    ca5040FirstMissing5.threshold < ca5040To55440Cutoff := by
  apply event_threshold_lt_cutoff_of_pow34_certificate
  change (Robin1984.eventGainRatio ((5 : Real) ^ (-1 : Int)) 2) ^ 34 <
    (5 : Real)
  have hRatio :
      Robin1984.eventGainRatio ((5 : Real) ^ (-1 : Int)) 2 =
        (31 : Real) / 30 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num

theorem ca5040FirstMissing7_threshold_lt_cutoff :
    ca5040FirstMissing7.threshold < ca5040To55440Cutoff := by
  apply event_threshold_lt_cutoff_of_pow34_certificate
  change (Robin1984.eventGainRatio ((7 : Real) ^ (-1 : Int)) 2) ^ 34 <
    (7 : Real)
  have hRatio :
      Robin1984.eventGainRatio ((7 : Real) ^ (-1 : Int)) 2 =
        (57 : Real) / 56 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num

end

end Robin1984
end

section


namespace Robin1984

noncomputable section

structure CA5040EventsPackage where
  events : Finset Robin1984.Event
  eq_actual : events = actualExponentEvents 5040

def ca5040EventsPackage : CA5040EventsPackage :=
  Classical.choice ⟨{ events := actualExponentEvents 5040, eq_actual := rfl }⟩

/-- Events in the concrete startup packet. -/
def ca5040Events : Finset Robin1984.Event := ca5040EventsPackage.events

theorem ca5040Events_eq_actualExponentEvents :
    ca5040Events = actualExponentEvents 5040 := by
  exact ca5040EventsPackage.eq_actual

theorem mem_ca5040Events_iff (e : Robin1984.Event) :
    Membership.mem ca5040Events e <->
      e.j <= Nat.factorization 5040 e.p := by
  rw [ca5040Events_eq_actualExponentEvents]
  exact mem_actualExponentEvents_iff (n := 5040) (e := e)
    (by norm_num : Not (5040 = 0))

theorem eventReducedWeight_nonneg_of_actual_5040_top
    (e top : Robin1984.Event)
    (he : Membership.mem ca5040Events e)
    (hSame : e.p = top.p)
    (hFactor : Nat.factorization 5040 e.p = top.j)
    (hTop : ca5040To55440Cutoff < top.threshold) :
    0 <= Robin1984.eventReducedWeight ca5040To55440Cutoff e := by
  have hLayer : e.j <= top.j := by
    rw [<- hFactor]
    exact
      (mem_ca5040Events_iff e).mp he
  have hThreshold : top.threshold <= e.threshold :=
    Robin1984.event_threshold_antitone_same_prime hSame hLayer
  exact
    (Robin1984.eventReducedWeight_nonneg_iff_threshold
      ca5040To55440Cutoff e).mpr
        (le_trans hTop.le hThreshold)

theorem eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
    (e first : Robin1984.Event)
    (heNot : Not (Membership.mem ca5040Events e))
    (hSame : first.p = e.p)
    (hFactor : first.j = Nat.factorization 5040 e.p + 1)
    (hFirst : first.threshold < ca5040To55440Cutoff) :
    Robin1984.eventReducedWeight ca5040To55440Cutoff e <= 0 := by
  have hNotLayer : Not (e.j <= Nat.factorization 5040 e.p) := by
    intro hLayer
    exact heNot
      ((mem_ca5040Events_iff e).mpr hLayer)
  have hLayer : first.j <= e.j := by
    rw [hFactor]
    omega
  have hThreshold : e.threshold <= first.threshold :=
    Robin1984.event_threshold_antitone_same_prime hSame hLayer
  exact
    (Robin1984.eventReducedWeight_nonpos_iff_threshold
      ca5040To55440Cutoff e).mpr
        (le_trans hThreshold hFirst.le)

theorem eleven_le_prime_of_not_two_three_five_seven
    {p : Nat} (hp : Nat.Prime p)
    (h2 : Not (p = 2)) (h3 : Not (p = 3))
    (h5 : Not (p = 5)) (h7 : Not (p = 7)) :
    11 <= p := by
  by_contra hNot
  have hpLt : p < 11 := Nat.lt_of_not_ge hNot
  have hpTwo : 2 <= p := hp.two_le
  interval_cases p
  all_goals norm_num at hp
  all_goals omega

/-- The actual `5040` packet has the globally correct signs: every included
event is nonnegative and every excluded event, at every prime and layer, is
nonpositive. -/
theorem actualExponentEvents_5040_complete_signs :
    And
      (forall e : Robin1984.Event,
        Membership.mem ca5040Events e ->
          0 <= Robin1984.eventReducedWeight ca5040To55440Cutoff e)
      (forall e : Robin1984.Event,
        Not (Membership.mem ca5040Events e) ->
          Robin1984.eventReducedWeight ca5040To55440Cutoff e <= 0) := by
  constructor
  case left =>
    intro e he
    have hLayer :=
      (mem_ca5040Events_iff e).mp he
    have hFactorPos : Not (Nat.factorization 5040 e.p = 0) := by
      intro hZero
      rw [hZero] at hLayer
      have hj := e.hj
      omega
    have hDvd : Dvd.dvd e.p 5040 :=
      Nat.dvd_of_factorization_pos hFactorPos
    have hCases := prime_dvd_5040_cases e.hp hDvd
    exact Or.elim hCases
      (fun hpEq =>
        eventReducedWeight_nonneg_of_actual_5040_top e ca5040Top2 he
          (by simpa [ca5040Top2, Robin1984.layerEventOfPrime] using hpEq)
          (by
            rw [hpEq]
            simpa [ca5040Top2, Robin1984.layerEventOfPrime] using
              factorization_5040_at_2)
          cutoff_lt_ca5040Top2_threshold)
      (fun hRest3 => Or.elim hRest3
        (fun hpEq =>
          eventReducedWeight_nonneg_of_actual_5040_top e ca5040Top3 he
            (by simpa [ca5040Top3, Robin1984.layerEventOfPrime] using hpEq)
            (by
              rw [hpEq]
              simpa [ca5040Top3, Robin1984.layerEventOfPrime] using
                factorization_5040_at_3)
            cutoff_lt_ca5040Top3_threshold)
        (fun hRest5 => Or.elim hRest5
          (fun hpEq =>
            eventReducedWeight_nonneg_of_actual_5040_top e ca5040Top5 he
              (by simpa [ca5040Top5, Robin1984.layerEventOfPrime] using hpEq)
              (by
                rw [hpEq]
                simpa [ca5040Top5, Robin1984.layerEventOfPrime] using
                  factorization_5040_at_5)
              cutoff_lt_ca5040Top5_threshold)
          (fun hpEq =>
            eventReducedWeight_nonneg_of_actual_5040_top e ca5040Top7 he
              (by simpa [ca5040Top7, Robin1984.layerEventOfPrime] using hpEq)
              (by
                rw [hpEq]
                simpa [ca5040Top7, Robin1984.layerEventOfPrime] using
                  factorization_5040_at_7)
              cutoff_lt_ca5040Top7_threshold)))
  case right =>
    intro e heNot
    by_cases hCases :
        Or (e.p = 2) (Or (e.p = 3) (Or (e.p = 5) (e.p = 7)))
    case pos =>
      exact Or.elim hCases
        (fun hpEq =>
          eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
            e ca5040FirstMissing2 heNot
            (by simpa [ca5040FirstMissing2, Robin1984.layerEventOfPrime] using
              hpEq.symm)
            (by
              rw [hpEq, factorization_5040_at_2]
              norm_num [ca5040FirstMissing2, Robin1984.layerEventOfPrime])
            ca5040FirstMissing2_threshold_lt_cutoff)
        (fun hRest3 => Or.elim hRest3
          (fun hpEq =>
            eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
              e ca5040FirstMissing3 heNot
              (by simpa [ca5040FirstMissing3, Robin1984.layerEventOfPrime] using
                hpEq.symm)
              (by
                rw [hpEq, factorization_5040_at_3]
                norm_num [ca5040FirstMissing3, Robin1984.layerEventOfPrime])
              ca5040FirstMissing3_threshold_lt_cutoff)
          (fun hRest5 => Or.elim hRest5
            (fun hpEq =>
              eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
                e ca5040FirstMissing5 heNot
                (by simpa [ca5040FirstMissing5, Robin1984.layerEventOfPrime] using
                  hpEq.symm)
                (by
                  rw [hpEq, factorization_5040_at_5]
                  norm_num [ca5040FirstMissing5, Robin1984.layerEventOfPrime])
                ca5040FirstMissing5_threshold_lt_cutoff)
            (fun hpEq =>
              eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
                e ca5040FirstMissing7 heNot
                (by simpa [ca5040FirstMissing7, Robin1984.layerEventOfPrime] using
                  hpEq.symm)
                (by
                  rw [hpEq, factorization_5040_at_7]
                  norm_num [ca5040FirstMissing7, Robin1984.layerEventOfPrime])
                ca5040FirstMissing7_threshold_lt_cutoff)))
    case neg =>
      have h2 : Not (e.p = 2) := fun hpEq => hCases (Or.inl hpEq)
      have h3 : Not (e.p = 3) :=
        fun hpEq => hCases (Or.inr (Or.inl hpEq))
      have h5 : Not (e.p = 5) :=
        fun hpEq => hCases (Or.inr (Or.inr (Or.inl hpEq)))
      have h7 : Not (e.p = 7) :=
        fun hpEq => hCases (Or.inr (Or.inr (Or.inr hpEq)))
      have hpGe : 11 <= e.p :=
        eleven_le_prime_of_not_two_three_five_seven e.hp h2 h3 h5 h7
      let first : Robin1984.Event :=
        Robin1984.layerEventOfPrime e.p 1 e.hp one_pos_nat
      have hSamePrime : first.p = e.p := by rfl
      have hLayer : first.j <= e.j := by
        exact Nat.succ_le_of_lt e.hj
      have hSamePrimeThreshold : e.threshold <= first.threshold :=
        Robin1984.event_threshold_antitone_same_prime hSamePrime hLayer
      have hFirstThreshold : first.threshold <= ca5040To55440Event.threshold :=
        Robin1984.firstLayerEvent_threshold_antitone
          (e := ca5040To55440Event) (f := first)
          (by rfl) (by rfl) hpGe
      have hFirstCutoff : first.threshold <= ca5040To55440Cutoff := by
        rw [<- ca5040To55440Event_threshold_eq_cutoff]
        exact hFirstThreshold
      exact
        (Robin1984.eventReducedWeight_nonpos_iff_threshold
          ca5040To55440Cutoff e).mpr
            (le_trans hSamePrimeThreshold hFirstCutoff)

/-- The explicit startup packet proves that `5040` is a textbook CA maximizer
at the exact `5040 -> 55440` tangent parameter. -/
theorem colossallyAbundantWith_5040_at_cutoff :
    IsColossallyAbundantWith 5040 ca5040To55440Cutoff := by
  have hSigns := actualExponentEvents_5040_complete_signs
  have hEpsPos : 0 < ca5040To55440Cutoff :=
    lt_trans (by norm_num : (0 : Real) < 1 / 34)
      ca5040To55440Cutoff_lower
  exact And.intro hEpsPos
    (And.intro (by norm_num)
      (by
        intro k hk
        have hkPos : 0 < k := Nat.zero_lt_of_lt hk
        have hPacket :
            Robin1984.eventPacketReducedWeight ca5040To55440Cutoff
                (actualExponentEvents k) <=
              Robin1984.eventPacketReducedWeight ca5040To55440Cutoff
                ca5040Events :=
          eventPacketReducedWeight_le_of_complete_signs
            (lambda := ca5040To55440Cutoff)
            (base := ca5040Events)
            (events := actualExponentEvents k)
            (fun e he => hSigns.1 e he)
            (fun e _he heNot => hSigns.2 e heNot)
        have hLog :
            caLogObjective ca5040To55440Cutoff k <=
              caLogObjective ca5040To55440Cutoff 5040 := by
          rw [caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight
              (eps := ca5040To55440Cutoff) (n := k)
              (Nat.ne_of_gt hkPos),
            caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight
              (eps := ca5040To55440Cutoff) (n := 5040)
              (by norm_num : Not (5040 = 0))]
          simpa only [ca5040Events_eq_actualExponentEvents] using hPacket
        unfold caLogObjective at hLog
        exact
          (Real.log_le_log_iff
            (caObjective_pos hkPos)
            (caObjective_pos (by norm_num : 0 < 5040))).mp hLog))

theorem colossallyAbundantWith_55440_at_cutoff :
    IsColossallyAbundantWith 55440 ca5040To55440Cutoff :=
  colossallyAbundantWith_55440_of_5040
    colossallyAbundantWith_5040_at_cutoff

theorem tangentCAMaximizer_above_5040_at_startup_cutoff
    {n q : Nat}
    (hnCut : 5040 < n)
    (hEps : robinFrontierCutoff n < ca5040To55440Cutoff)
    (hqCA : IsColossallyAbundantWith q (robinFrontierCutoff n)) :
    5040 < q :=
  tangentCAMaximizer_above_5040_of_shared_5040_55440
    hnCut hEps colossallyAbundantWith_5040_at_cutoff
      colossallyAbundantWith_55440_at_cutoff hqCA

end

end Robin1984
end

section



namespace Robin1984

open Set

noncomputable section

/-- For a nonnegative slope, `log (log y) - eps * y` is concave on `y > 1`.
This is the exact transformed gap between the logarithmic Robin bound and a
fixed CA tangent, up to an additive constant. -/
theorem concaveOn_log_log_sub_mul
    {eps : Real} (hEps : 0 <= eps) :
    ConcaveOn Real (Set.Ioi (1 : Real)) (fun y : Real =>
      Real.log (Real.log y) - eps * y) := by
  have hImage :
      Real.log '' Set.Ioi (1 : Real) = Set.Ioi (0 : Real) := by
    ext z
    constructor
    case mp =>
      intro hz
      choose y hy hyEq using hz
      rw [<- hyEq]
      exact Real.log_pos hy
    case mpr =>
      intro hz
      apply Exists.intro (Real.exp z)
      have hExpMem : Membership.mem (Set.Ioi (1 : Real)) (Real.exp z) := by
        change 1 < Real.exp z
        simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show 0 < z from hz)
      exact And.intro hExpMem (Real.log_exp z)
  have hInner :
      ConcaveOn Real (Set.Ioi (1 : Real)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset
      (Set.Ioi_subset_Ioi (by norm_num : (0 : Real) <= 1))
      (convex_Ioi 1)
  have hOuter :
      ConcaveOn Real (Real.log '' Set.Ioi (1 : Real)) Real.log := by
    rw [hImage]
    exact strictConcaveOn_log_Ioi.concaveOn
  have hOuterMono :
      MonotoneOn Real.log (Real.log '' Set.Ioi (1 : Real)) := by
    rw [hImage]
    exact Real.strictMonoOn_log.monotoneOn
  have hComposed :
      ConcaveOn Real (Set.Ioi (1 : Real)) (fun y : Real =>
        Real.log (Real.log y)) := by
    have hRaw := hOuter.comp hInner hOuterMono
    change ConcaveOn Real (Set.Ioi (1 : Real))
      (fun y : Real => Real.log (Real.log y)) at hRaw
    exact hRaw
  have hLinear :
      ConvexOn Real (Set.Ioi (1 : Real)) (fun y : Real => eps * y) := by
    simpa only [id_eq, smul_eq_mul] using
      (convexOn_id (convex_Ioi (1 : Real))).smul hEps
  exact hComposed.sub hLinear

/-- The transformed CA-tangent gap is bounded below by the smaller endpoint
value on every closed subinterval of `y > 1`. -/
theorem min_logLogCATangentEndpoint_le
    {eps a b y : Real} (hEps : 0 <= eps)
    (ha : 1 < a) (hab : a <= b)
    (hy : Membership.mem (Set.Icc a b) y) :
    min (Real.log (Real.log a) - eps * a)
          (Real.log (Real.log b) - eps * b) <=
      Real.log (Real.log y) - eps * y := by
  have hConcave := concaveOn_log_log_sub_mul hEps
  exact hConcave.min_le_of_mem_Icc ha (ha.trans_le hab) hy

/-- Exact logarithmic gap between Robin's bound and the common `5040` CA
tangent, written in the variable `y = log n`. -/
def ca5040RobinLogTangentGapAtLog (y : Real) : Real :=
  Real.eulerMascheroniConstant + Real.log (Real.log y) -
    Real.log (abundancy 5040) -
      ca5040To55440Cutoff * (y - Real.log (5040 : Real))

/-- The certified CA maximizer places every positive integer below the common
`5040` logarithmic tangent. -/
theorem log_abundancy_sub_commonStartupCutoff_log_le_5040
    {n : Nat} (hn : 1 < n) :
    Real.log (abundancy n) -
          ca5040To55440Cutoff * Real.log (n : Real) <=
      Real.log (abundancy 5040) -
        ca5040To55440Cutoff * Real.log (5040 : Real) := by
  have hMax :=
    colossallyAbundantWith_5040_at_cutoff.logObjective_max hn
  rw [caLogObjective_eq_log_abundancy_sub
      (eps := ca5040To55440Cutoff) (n := n) (by omega),
    caLogObjective_eq_log_abundancy_sub
      (eps := ca5040To55440Cutoff) (n := 5040) (by norm_num)] at hMax
  exact hMax

/-- Positivity of the two transformed endpoint gaps proves Robin throughout
the intervening integer interval.  The only arithmetic input is the already
proved common `5040` CA maximizer. -/
theorem strictRobinInequality_of_commonStartupTangentEndpoints
    {L U n : Nat}
    (hLCut : 5040 < L) (hLU : L <= U)
    (hLn : L <= n) (hnU : n <= U)
    (hLeft :
      0 < ca5040RobinLogTangentGapAtLog (Real.log (L : Real)))
    (hRight :
      0 < ca5040RobinLogTangentGapAtLog (Real.log (U : Real))) :
    Robin1984.Core.NativeRobinInequality n := by
  let eps : Real := ca5040To55440Cutoff
  let a : Real := Real.log (L : Real)
  let b : Real := Real.log (U : Real)
  let y : Real := Real.log (n : Real)
  let c : Real :=
    Real.eulerMascheroniConstant - Real.log (abundancy 5040) +
      eps * Real.log (5040 : Real)
  have hNcut : 5040 < n := lt_of_lt_of_le hLCut hLn
  have hNOne : 1 < n := by omega
  have hEps : 0 <= eps :=
    (colossallyAbundantWith_5040_at_cutoff.eps_pos).le
  have hLPos : (0 : Real) < (L : Real) := by positivity
  have hNPos : (0 : Real) < (n : Real) := by positivity
  have ha : 1 < a := by
    dsimp only [a]
    rw [Real.lt_log_iff_exp_lt hLPos]
    exact Real.exp_one_lt_three.trans
      (by exact_mod_cast (lt_trans (by norm_num : 3 < 5040) hLCut))
  have hab : a <= b := by
    dsimp only [a, b]
    exact Real.log_le_log hLPos (by exact_mod_cast hLU)
  have hy : Membership.mem (Set.Icc a b) y := by
    apply And.intro
    case left =>
      dsimp only [a, y]
      exact Real.log_le_log hLPos (by exact_mod_cast hLn)
    case right =>
      dsimp only [b, y]
      exact Real.log_le_log hNPos (by exact_mod_cast hnU)
  have hEndpoint := min_logLogCATangentEndpoint_le hEps ha hab hy
  have hLeftExpanded :
      0 < c + (Real.log (Real.log a) - eps * a) := by
    dsimp only [c, a, eps]
    unfold ca5040RobinLogTangentGapAtLog at hLeft
    linarith
  have hRightExpanded :
      0 < c + (Real.log (Real.log b) - eps * b) := by
    dsimp only [c, b, eps]
    unfold ca5040RobinLogTangentGapAtLog at hRight
    linarith
  have hMinPositive :
      0 < c + min
        (Real.log (Real.log a) - eps * a)
        (Real.log (Real.log b) - eps * b) := by
    rcases le_total
        (Real.log (Real.log a) - eps * a)
        (Real.log (Real.log b) - eps * b) with hAB | hBA
    case inl =>
      rw [min_eq_left hAB]
      exact hLeftExpanded
    case inr =>
      rw [min_eq_right hBA]
      exact hRightExpanded
  have hGapPositive :
      0 < c + (Real.log (Real.log y) - eps * y) := by
    linarith
  have hCATangent :=
    log_abundancy_sub_commonStartupCutoff_log_le_5040 hNOne
  have hLogRobin :
      Real.log (abundancy n) <
        Real.eulerMascheroniConstant +
          Real.log (Real.log (Real.log (n : Real))) := by
    dsimp only [c, y, eps] at hGapPositive
    linarith
  have hRobinLog := log_robinBoundRatio_eq_of_cutoff hNcut
  have hLogComparison :
      Real.log (abundancy n) < Real.log (robinBoundRatio n) := by
    rw [hRobinLog]
    exact hLogRobin
  have hAbPos : 0 < abundancy n := abundancy_pos (by omega)
  have hBoundPos : 0 < robinBoundRatio n :=
    robinBoundRatio_pos_of_cutoff hNcut
  have hRatio : abundancy n < robinBoundRatio n := by
    have hExp := Real.exp_lt_exp.mpr hLogComparison
    rw [Real.exp_log hAbPos, Real.exp_log hBoundPos] at hExp
    exact hExp
  exact
    (strictRobinInequality_iff_abundancy_lt_bound (by omega)).mpr hRatio

end

end Robin1984
end

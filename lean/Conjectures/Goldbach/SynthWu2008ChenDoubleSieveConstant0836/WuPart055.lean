import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart053

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayAsymptotic

noncomputable section

open Set Filter MeasureTheory

open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def jr1965DelaySum (u : ℝ) : ℝ := jr1965F u + jr1965f u

theorem continuousOn_jr1965DelaySum :
    ContinuousOn jr1965DelaySum (Ici 1) :=
  (continuousOn_jr1965F.add continuousOn_jr1965f).mono
    (fun u hu => by
      change 0 < u
      have hu' : 1 ≤ u := hu
      linarith)

theorem jr1965DelaySum_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965DelaySum u = jr1965DelayConstant / u := by
  simp only [jr1965DelaySum, jr1965F_initial hu, jr1965f_initial hu, add_zero, jr1965DelayConstant]

theorem jr1965DelaySum_integral_recurrence (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    b * jr1965DelaySum b - a * jr1965DelaySum a =
      ∫ t in a..b, jr1965DelaySum (t - 1) := by
  have hshift : MapsTo (fun t : ℝ => t - 1) (uIcc a b) (Ioi 0) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    change 0 < t - 1
    linarith only [ha, ht.1]
  have hiF : IntervalIntegrable (fun t => jr1965F (t - 1)) volume a b :=
    (continuousOn_jr1965F.comp
      (continuousOn_id.sub continuousOn_const) hshift).intervalIntegrable
  have hif : IntervalIntegrable (fun t => jr1965f (t - 1)) volume a b :=
    (continuousOn_jr1965f.comp
      (continuousOn_id.sub continuousOn_const) hshift).intervalIntegrable
  simp only [jr1965DelaySum, intervalIntegral.integral_add hiF hif]
  linarith [jr1965F_integral_recurrence ha hab, jr1965f_integral_recurrence ha hab]

theorem norm_jr1965DelaySum_le {u : ℝ} (hu : 1 ≤ u) :
    ‖jr1965DelaySum u‖ ≤ 2 * jr1965DelayConstant := by
  unfold jr1965DelaySum
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
    (jr1965F_pos (by linarith : 0 < u)).le (jr1965f_nonneg (by linarith : 0 < u)))]
  linarith [jr1965F_le_delayConstant hu, jr1965f_le_delayConstant hu]

theorem jr1965DelaySum_adjoint_pairing_two :
    upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint 2 = 2 := by
  have hpos : ∀ t ∈ uIcc (1 : ℝ) 2, 0 < t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    linarith only [ht.1]
  have hpcont : ContinuousOn suzukiStandardUpperAdjoint (Ioi 0) :=
    fun _ hs => (suzukiStandardUpperAdjoint_hasDerivAt_dde hs).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun t => suzukiStandardUpperAdjoint (t + 1) / t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · apply hpcont.comp (continuousOn_id.add continuousOn_const)
      intro t ht
      exact add_pos (hpos t ht) zero_lt_one
    · exact continuousOn_id
    · intro t ht
      exact (hpos t ht).ne'
  have heval := integral_upperAdjoint_shift_div_eq_sub
    (p := suzukiStandardUpperAdjoint)
    (fun t ht => suzukiStandardUpperAdjoint_hasDerivAt_dde (hpos t ht)) hint
  have hi :
      (∫ t in (1 : ℝ)..2, suzukiStandardUpperAdjoint (t + 1) * jr1965DelaySum t) =
        jr1965DelayConstant * (suzukiStandardUpperAdjoint 1 -
          suzukiStandardUpperAdjoint 2) := by
    rw [← heval, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    dsimp only
    rw [jr1965DelaySum_initial ht.2]
    ring
  unfold upperSourcePairingFor
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hi, jr1965DelaySum_initial le_rfl]
  calc
    _ = jr1965DelayConstant * suzukiStandardUpperAdjoint 1 := by ring
    _ = 2 := by
      rw [suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional,
        jr1965DelayConstant, mul_assoc, ← Real.exp_add]
      simp

theorem jr1965DelaySum_adjoint_pairing_eq_two {u : ℝ} (hu : 2 ≤ u) :
    upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint u = 2 := by
  rw [upperSourcePairing_eq_of_integralDDE continuousOn_jr1965DelaySum
    jr1965DelaySum_integral_recurrence
    (fun s hs => suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith))
    (x := 2) le_rfl hu]
  exact jr1965DelaySum_adjoint_pairing_two

theorem tendsto_jr1965DelaySum_adjoint_window :
    Tendsto (fun s : ℝ => ∫ t in (s - 1)..s,
      suzukiStandardUpperAdjoint (t + 1) * jr1965DelaySum t) atTop (𝓝 0) := by
  have hp := suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  rw [Metric.tendsto_atTop] at hp ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hp 1 zero_lt_one
  let A := jr1965DelayConstant
  have hA : 0 < A := by dsimp [A, jr1965DelayConstant]; positivity
  refine ⟨max N (max 2 ((4 * A + 1) / ε)), ?_⟩
  intro s hs
  have hsN : N ≤ s := (le_max_left _ _).trans hs
  have hs2 : 2 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hse : (4 * A + 1) / ε ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hspos : 0 < s := by linarith
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * A / s) ?_)
  · rw [show |s - (s - 1)| = 1 by
      rw [show s - (s - 1) = 1 by ring]
      norm_num, mul_one]
    apply (div_lt_iff₀ hspos).2
    have h := (div_le_iff₀ hε).1 hse
    nlinarith
  · intro t ht
    rw [uIoc_of_le (by linarith : s - 1 ≤ s)] at ht
    have htS : s ≤ t + 1 := by linarith [ht.1]
    have htpos : 0 < t + 1 := hspos.trans_le htS
    have hpb := hN (t + 1) (hsN.trans htS)
    have hqnorm : ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ ≤ 2 := by
      rw [Real.dist_eq, abs_sub_lt_iff] at hpb
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hpb.1, hpb.2]
    have hPnorm := norm_jr1965DelaySum_le (u := t) (by linarith [ht.1])
    rw [show suzukiStandardUpperAdjoint (t + 1) =
        ((t + 1) * suzukiStandardUpperAdjoint (t + 1)) / (t + 1) by field_simp]
    rw [norm_mul, norm_div, Real.norm_eq_abs (t + 1), abs_of_pos htpos]
    calc
      _ ≤ 2 / (t + 1) * (2 * A) := by gcongr
      _ ≤ 2 / s * (2 * A) := by gcongr
      _ = 4 * A / s := by ring

theorem jr1965CommonLimit_eq_one : jr1965CommonLimit = 1 := by
  have hP : Tendsto jr1965DelaySum atTop (𝓝 (2 * jr1965CommonLimit)) := by
    unfold jr1965DelaySum
    simpa only [two_mul] using
      tendsto_jr1965F_commonLimit.add tendsto_jr1965f_commonLimit
  have hp := suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  have hpair : Tendsto
      (upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint)
      atTop (𝓝 (2 * jr1965CommonLimit)) := by
    unfold upperSourcePairingFor
    simpa only [one_mul, add_zero] using
      (hp.mul hP).add tendsto_jr1965DelaySum_adjoint_window
  have hconst : Tendsto
      (upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint)
      atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    exact (jr1965DelaySum_adjoint_pairing_eq_two hu).symm
  have := tendsto_nhds_unique hpair hconst
  linarith

theorem jr1965f_le_one {u : ℝ} (hu : 1 ≤ u) : jr1965f u ≤ 1 := by
  simpa only [jr1965CommonLimit_eq_one] using jr1965f_le_commonLimit hu

theorem one_le_jr1965F {u : ℝ} (hu : 1 ≤ u) : 1 ≤ jr1965F u := by
  simpa only [jr1965CommonLimit_eq_one] using commonLimit_le_jr1965F hu

theorem abs_jr1965F_sub_one_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  simpa only [jr1965CommonLimit_eq_one] using abs_jr1965F_sub_commonLimit_le_exp hu

theorem abs_jr1965f_sub_one_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  simpa only [jr1965CommonLimit_eq_one] using abs_jr1965f_sub_commonLimit_le_exp hu

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965Section13HatSource

noncomputable section

open Set Filter

open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open SwitchingPrinciple.SuzukiLemma144KappaOne

private theorem wu439_delayConstant_pos : 0 < jr1965DelayConstant := by
  unfold jr1965DelayConstant
  positivity

def jr1965HatPlus (s : ℝ) : ℝ :=
  if s ≤ 3 then 1 / s ^ 2
  else (jr1965F s - jr1965f (s - 1)) / (jr1965DelayConstant * s)

def jr1965HatMinus (s : ℝ) : ℝ :=
  if s ≤ 2 then 2 / s ^ 2
  else (jr1965F (s - 1) - jr1965f s) / (jr1965DelayConstant * s)

def jr1965Section13HatLayers : Section13HatLayers where
  betaHat := 2
  Tplus := jr1965HatPlus
  Tminus := jr1965HatMinus

theorem jr1965HatPlus_eq {s : ℝ} (hs : 1 < s) :
    jr1965HatPlus s =
      (jr1965F s - jr1965f (s - 1)) / (jr1965DelayConstant * s) := by
  unfold jr1965HatPlus
  split_ifs with h
  · rw [jr1965F_eq_of_le_three h, jr1965f_initial (by linarith)]
    change 1 / s ^ 2 =
      (jr1965DelayConstant / s - 0) / (jr1965DelayConstant * s)
    field_simp [ne_of_gt wu439_delayConstant_pos, ne_of_gt (show 0 < s by linarith)]
    ring
  · rfl

theorem jr1965HatMinus_eq {s : ℝ} (hs : 2 ≤ s) :
    jr1965HatMinus s =
      (jr1965F (s - 1) - jr1965f s) / (jr1965DelayConstant * s) := by
  unfold jr1965HatMinus
  split_ifs with h
  · have he : s = 2 := le_antisymm h hs
    subst s
    rw [jr1965f_initial (by norm_num), jr1965F_eq_of_le_three (by norm_num)]
    change 2 / (2 : ℝ) ^ 2 =
      (jr1965DelayConstant / (2 - 1) - 0) / (jr1965DelayConstant * 2)
    field_simp [ne_of_gt wu439_delayConstant_pos]
    ring
  · rfl

theorem jr1965HatPlus_pos {s : ℝ} (hs : 0 < s) : 0 < jr1965HatPlus s := by
  unfold jr1965HatPlus
  split_ifs with h
  · positivity
  · exact div_pos (sub_pos.mpr (jr1965f_sub_one_lt_jr1965F (by linarith)))
      (mul_pos wu439_delayConstant_pos hs)

theorem jr1965HatMinus_pos {s : ℝ} (hs : 0 < s) : 0 < jr1965HatMinus s := by
  unfold jr1965HatMinus
  split_ifs with h
  · positivity
  · apply div_pos _ (mul_pos wu439_delayConstant_pos hs)
    exact sub_pos.mpr ((jr1965f_lt_jr1965F hs).trans_le
      (antitoneOn_jr1965F (by change 0 < s - 1; linarith) hs (by linarith)))

private theorem wu439_continuousOn_hat_piecewise {b c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici b)) (he : c / b ^ 2 = g b) :
    ContinuousOn (fun s : ℝ => if s ≤ b then c / s ^ 2 else g s) (Ioi 0) := by
  apply ContinuousOn.if
  · intro x hx
    have hxb : x = b := by
      have : x ∈ frontier (Iic b) := hx.2
      simpa only [frontier_Iic, mem_singleton_iff] using this
    simpa [hxb] using he
  · exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt hx))).mono inter_subset_left
  · apply hg.mono
    intro x hx
    have : x ∈ closure (Ioi b) := by
      convert hx.2 using 2
      ext a
      simp
    simpa only [closure_Ioi, mem_Ici] using this

theorem continuousOn_jr1965HatPlus : ContinuousOn jr1965HatPlus (Ioi 0) := by
  apply wu439_continuousOn_hat_piecewise
  · apply ContinuousOn.div
    · apply (continuousOn_jr1965F.mono (fun x hx => by
        change 0 < x; change 3 ≤ x at hx; linarith)).sub
      exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
        (fun x hx => by change 0 < x - 1; change 3 ≤ x at hx; linarith)
    · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      exact mul_ne_zero (ne_of_gt wu439_delayConstant_pos) (by
        change 3 ≤ x at hx; linarith)
  · simpa [jr1965HatPlus] using (jr1965HatPlus_eq (s := 3) (by norm_num))

theorem continuousOn_jr1965HatMinus : ContinuousOn jr1965HatMinus (Ioi 0) := by
  apply wu439_continuousOn_hat_piecewise
  · apply ContinuousOn.div
    · apply ContinuousOn.sub
      · exact continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
          (fun x hx => by change 0 < x - 1; change 2 ≤ x at hx; linarith)
      · exact continuousOn_jr1965f.mono (fun x hx => by
          change 0 < x; change 2 ≤ x at hx; linarith)
    · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      exact mul_ne_zero (ne_of_gt wu439_delayConstant_pos) (by
        change 2 ≤ x at hx; linarith)
  · simpa [jr1965HatMinus] using (jr1965HatMinus_eq (s := 2) (by norm_num))

theorem hasDerivAt_jr1965F_hat {s : ℝ} (hs : 0 < s) :
    HasDerivAt jr1965F (-jr1965DelayConstant * jr1965HatPlus s) s := by
  by_cases h : 2 < s
  · rw [jr1965HatPlus_eq (by linarith)]
    apply (hasDerivAt_jr1965F h).congr_deriv
    field_simp [ne_of_gt wu439_delayConstant_pos, ne_of_gt hs]
    ring
  · have hd := (hasDerivAt_const s jr1965DelayConstant).div
      (hasDerivAt_id s) (ne_of_gt hs)
    have he : jr1965F =ᶠ[𝓝 s] (fun x : ℝ => jr1965DelayConstant / x) := by
      filter_upwards [eventually_lt_nhds (show s < 3 by linarith)] with x hx
      exact jr1965F_eq_of_le_three hx.le
    apply (hd.congr_of_eventuallyEq he).congr_deriv
    simp only [jr1965HatPlus, ite_eq_left (show s ≤ 3 by linarith), id_eq]
    ring

theorem hasDerivAt_jr1965f_hat {s : ℝ} (hs : 2 < s) :
    HasDerivAt jr1965f (jr1965DelayConstant * jr1965HatMinus s) s := by
  rw [jr1965HatMinus_eq hs.le]
  apply (hasDerivAt_jr1965f hs).congr_deriv
  field_simp [ne_of_gt wu439_delayConstant_pos, ne_of_gt (show 0 < s by linarith)]

theorem hasDerivAt_weighted_jr1965HatPlus {s : ℝ} (hs : 3 < s) :
    HasDerivAt (fun x => x ^ 2 * jr1965HatPlus x)
      (-s * jr1965HatMinus (s - 1)) s := by
  have hdF := hasDerivAt_mul_jr1965F (show 2 < s by linarith)
  have hdf := (hasDerivAt_jr1965f_hat (show 2 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hd := (hdF.sub ((hasDerivAt_id s).mul hdf)).div_const jr1965DelayConstant
  have he : (fun x => x ^ 2 * jr1965HatPlus x) =ᶠ[𝓝 s]
      (fun x => (x * jr1965F x - x * jr1965f (x - 1)) / jr1965DelayConstant) := by
    filter_upwards [eventually_gt_nhds (show 1 < s by linarith)] with x hx
    rw [jr1965HatPlus_eq hx]
    field_simp [ne_of_gt wu439_delayConstant_pos, ne_of_gt (show 0 < x by linarith)]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  field_simp [ne_of_gt wu439_delayConstant_pos]
  ring

theorem hasDerivAt_weighted_jr1965HatMinus {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x ^ 2 * jr1965HatMinus x)
      (-s * jr1965HatPlus (s - 1)) s := by
  have hdF := (hasDerivAt_jr1965F_hat (show 0 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hdf := hasDerivAt_mul_jr1965f hs
  have hd := (((hasDerivAt_id s).mul hdF).sub hdf).div_const jr1965DelayConstant
  have he : (fun x => x ^ 2 * jr1965HatMinus x) =ᶠ[𝓝 s]
      (fun x => (x * jr1965F (x - 1) - x * jr1965f x) / jr1965DelayConstant) := by
    filter_upwards [eventually_gt_nhds hs] with x hx
    rw [jr1965HatMinus_eq hx.le]
    field_simp [ne_of_gt wu439_delayConstant_pos, ne_of_gt (show 0 < x by linarith)]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  field_simp [ne_of_gt wu439_delayConstant_pos]
  ring

private theorem wu439_abs_delay_sub_shift_le {g h : ℝ → ℝ}
    (hg : ∀ u, 1 ≤ u →
      |g u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u))
    (hh : ∀ u, 1 ≤ u →
      |h u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u))
    {s : ℝ} (hs : 2 ≤ s) :
    |g s - h (s - 1)| ≤
      jr1965DelayConstant * (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  calc
    |g s - h (s - 1)| = |(g s - 1) - (h (s - 1) - 1)| := by congr 1; ring
    _ ≤ |g s - 1| + |h (s - 1) - 1| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (g s - 1) 0 (h (s - 1) - 1))
    _ ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-s) +
        jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) := by
      exact add_le_add (hg s (by linarith)) (hh (s - 1) (by linarith))
    _ = _ := by
      rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
      ring

private theorem wu439_div_delay_exp_bound {n s : ℝ} (hs : 2 ≤ s)
    (hn : |n| ≤ jr1965DelayConstant *
      (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s)) :
    |n / (jr1965DelayConstant * s)| ≤
      (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  have hC : 0 ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by positivity
  rw [abs_div, abs_of_pos (mul_pos wu439_delayConstant_pos (by linarith))]
  apply (div_le_iff₀ (mul_pos wu439_delayConstant_pos (by linarith))).2
  calc
    |n| ≤ jr1965DelayConstant * ((Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s)) :=
      hn.trans_eq (by ring)
    _ ≤ (jr1965DelayConstant * ((Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s))) *
        s := le_mul_of_one_le_right (mul_nonneg wu439_delayConstant_pos.le hC) (by linarith)
    _ = _ := by ring

theorem abs_jr1965HatPlus_le_exp {s : ℝ} (hs : 2 ≤ s) :
    |jr1965HatPlus s| ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  rw [jr1965HatPlus_eq (by linarith)]
  exact wu439_div_delay_exp_bound hs (wu439_abs_delay_sub_shift_le
    (fun _ hu => abs_jr1965F_sub_one_le_exp hu)
    (fun _ hu => abs_jr1965f_sub_one_le_exp hu) hs)

theorem abs_jr1965HatMinus_le_exp {s : ℝ} (hs : 2 ≤ s) :
    |jr1965HatMinus s| ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  rw [jr1965HatMinus_eq hs]
  apply wu439_div_delay_exp_bound hs
  rw [abs_sub_comm]
  exact wu439_abs_delay_sub_shift_le
    (fun _ hu => abs_jr1965f_sub_one_le_exp hu)
    (fun _ hu => abs_jr1965F_sub_one_le_exp hu) hs

theorem jr1965Section13HatLayers_exponentialDecay :
    Section13HatExponentialDecay jr1965Section13HatLayers := by
  intro sign
  refine ⟨Real.exp 2 * (1 + Real.exp 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  cases sign
  · exact abs_jr1965HatPlus_le_exp hs
  · exact abs_jr1965HatMinus_le_exp hs

theorem tendsto_weighted_jr1965Section13HatLayers (sign : ErrorSign) :
    Tendsto (weightedHat jr1965Section13HatLayers sign) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := jr1965Section13HatLayers_exponentialDecay sign
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hC] with s hs
  rw [Real.norm_eq_abs, weightedHat, abs_mul, abs_of_nonneg (sq_nonneg s)]
  calc
    s ^ 2 * |jr1965Section13HatLayers.T sign s| ≤
        s ^ 2 * (C * Real.exp (-s)) := mul_le_mul_of_nonneg_left hs (sq_nonneg s)
    _ = C * (s ^ 2 * Real.exp (-s)) := by ring

theorem jr1965Section13HatSourceContract :
    Section13HatSourceContract jr1965Section13HatLayers where
  betaHat_eq := rfl
  beta_gt_one := by norm_num
  continuous := by
    intro sign
    cases sign
    · exact continuousOn_jr1965HatPlus
    · exact continuousOn_jr1965HatMinus
  positive := by
    intro sign s hs
    cases sign
    · exact jr1965HatPlus_pos hs
    · exact jr1965HatMinus_pos hs
  initial_plus := by
    intro s hs hs3
    change s ^ 2 * jr1965HatPlus s = 2 - 1
    rw [jr1965HatPlus, ite_eq_left (show s ≤ 3 by linarith)]
    field_simp
    norm_num
  initial_minus := by
    intro s hs hs2
    change s ^ 2 * jr1965HatMinus s = 2
    rw [jr1965HatMinus, ite_eq_left hs2]
    field_simp
  dde := by
    intro sign s hs
    cases sign
    · exact hasDerivAt_weighted_jr1965HatPlus (by norm_num [ErrorSign.epsilon] at hs ⊢; exact hs)
    · exact hasDerivAt_weighted_jr1965HatMinus (by simpa [ErrorSign.epsilon] using hs)
  weighted_tendsto_zero := tendsto_weighted_jr1965Section13HatLayers
  t5 := jr1965Section13HatLayers_exponentialDecay

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.CanonicalUpperDensity

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open AnalyticNumberTheory.Sieve

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.LinearSieve

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem ordinarySievePrimeProduct_primeFactors (M : ℕ) (z : ℝ) :
    (ordinarySievePrimeProduct M z).primeFactors = primeWindow M 0 z :=
  Nat.primeFactors_prod (fun _p hp => (mem_primeWindow.mp hp).1)

theorem ordinarySievePrimeProduct_prime_gt_two {M p : ℕ} (he : Even M)
    (z : ℝ) (hp : p.Prime) (hd : p ∣ ordinarySievePrimeProduct M z) : 2 < p := by
  have hc := (ordinarySievePrimeProduct_coprime M z).of_dvd_left hd
  have hn : ¬p ∣ M := hp.coprime_iff_not_dvd.mp hc
  have hne : p ≠ 2 := by
    intro h
    subst p
    exact hn (even_iff_two_dvd.mp he)
  have := hp.two_le
  omega

private theorem wu449_even_selected_modulus (N d : ℕ) (he : Even N) : Even (d * N) := by
  obtain ⟨k, hk⟩ := he
  exact ⟨d * k, by rw [hk, mul_add]⟩

noncomputable def ordinaryGoldbachBoundingSieve (N d : ℕ) (he : Even N)
    (z : ℝ) : BoundingSieve where
  support := (goldbachDivisible N d).image (fun p => N - p)
  prodPrimes := ordinarySievePrimeProduct (d * N) z
  prodPrimes_squarefree := ordinarySievePrimeProduct_squarefree _ _
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral N /
    (Nat.totient d : ℝ)
  nu := goldbachNu
  nu_mult := goldbachNu_isMultiplicative
  nu_pos_of_prime := fun _ hp _ => goldbachNu_pos_of_prime hp
  nu_lt_one_of_prime := fun _ hp hd => goldbachNu_lt_one_of_prime hp
    (ordinarySievePrimeProduct_prime_gt_two (wu449_even_selected_modulus N d he) z hp hd)

theorem ordinaryGoldbach_mainSum_eq (N d D : ℕ) (he : Even N) (z : ℝ) :
    (ordinaryGoldbachBoundingSieve N d he z).mainSum
      (upperRosserWeight (ordinaryGoldbachBoundingSieve N d he z).prodPrimes D) =
        ordinaryRosserMainSum true N d D z := by
  unfold BoundingSieve.mainSum ordinaryRosserMainSum
  change (∑ q ∈ (ordinarySievePrimeProduct (d * N) z).divisors,
      upperRosserWeight _ D q * goldbachNu q) = _
  apply sum_congr rfl
  intro q hq
  rw [goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree _ _).squarefree_of_dvd
      (Nat.mem_divisors.mp hq).1)]
  simp only [ordinaryRosserWeight, ite_true, div_eq_mul_inv, one_mul]
  rfl

theorem ordinaryGoldbach_sieveProduct_eq (N d : ℕ) (he : Even N) (z : ℝ) :
    sieveProductPrimeFactors (ordinaryGoldbachBoundingSieve N d he z) =
      ∏ p ∈ primeWindow (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) := by
  change (∏ p ∈ (ordinarySievePrimeProduct (d * N) z).primeFactors,
    (1 - goldbachNu p)) = _
  rw [ordinarySievePrimeProduct_primeFactors]
  apply prod_congr rfl
  intro p hp
  rw [goldbachNu_apply_prime (mem_primeWindow.mp hp).1]

theorem localSievePrimes_eq_primeWindow (M : ℕ) (z : ℝ) :
    localSievePrimes M z = primeWindow M 0 z := by
  ext p
  rw [mem_localSievePrimes, mem_primeWindow]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  tauto

theorem ordinaryGoldbach_sieveProduct_eq_local (N d : ℕ) (he : Even N) (z : ℝ) :
    sieveProductPrimeFactors (ordinaryGoldbachBoundingSieve N d he z) =
      localSieveProduct (d * N) z := by
  rw [ordinaryGoldbach_sieveProduct_eq, localSieveProduct,
    localSievePrimes_eq_primeWindow]

theorem ordinaryGoldbach_uniform_dimension_one :
    ∃ K : ℝ, 1 < K ∧ ∀ N d : ℕ, ∀ he : Even N, ∀ z : ℝ,
      HasDimensionOneLocalProductBound (ordinaryGoldbachBoundingSieve N d he z) K := by
  obtain ⟨K, hK, hinterval⟩ := MertensTheorem.exists_goldbach_inverse_interval_bound
  refine ⟨K, hK, ?_⟩
  intro N d he z z1 z2 hz1 hz12
  let S : Finset ℕ := ((ordinarySievePrimeProduct (d * N) z).primeFactors).filter
    (fun p : ℕ => z1 ≤ (p : ℝ) ∧ (p : ℝ) < z2)
  have hprime : ∀ p ∈ S, p.Prime ∧ 2 < p := by
    intro p hp
    have hp' := (mem_filter.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors hp'
    exact ⟨hpp, ordinarySievePrimeProduct_prime_gt_two (wu449_even_selected_modulus N d he)
      z hpp (Nat.dvd_of_mem_primeFactors hp')⟩
  have hbound := hinterval S hprime z1 z2 hz1 hz12 (fun _p hp => (mem_filter.mp hp).2)
  change (∏ p ∈ S, (1 - goldbachNu p)⁻¹) ≤ _
  convert hbound using 1
  apply prod_congr rfl
  intro p hp
  rw [goldbachNu_apply_prime (hprime p hp).1]

theorem ordinaryRosser_upper_density_uniform {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, ∀ _he : Even N, ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = Real.log level / Real.log z → 3 / 2 ≤ s → s ≤ 4 →
      ordinaryRosserMainSum true N d (⌊level⌋₊ + 1) z ≤
        (jurkatRichertUpperLinearSieveFactor s + ρ) *
          ∏ p ∈ primeWindow (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) := by
  have hfund : DimensionOneUpperRosserDensityFundamentalLemma :=
    dimensionOneUpperRosserDensityFundamentalLemma_of_suzuki_allDepth
      jr1965Section13HatLayers jr1965Section13HatSourceContract
      (show SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) by
        constructor <;> norm_num)
  obtain ⟨K, hK, hdim⟩ := ordinaryGoldbach_uniform_dimension_one
  obtain ⟨z0, hbound⟩ := hfund K ρ hK hρ
  refine ⟨z0, ?_⟩
  intro N d he z level s hz0 hz hlevel hs hslo hshi
  have hcut : ∀ p ∈ (ordinaryGoldbachBoundingSieve N d he z).prodPrimes.primeFactors,
      (p : ℝ) ≤ z := by
    change ∀ p ∈ (ordinarySievePrimeProduct (d * N) z).primeFactors, (p : ℝ) ≤ z
    rw [ordinarySievePrimeProduct_primeFactors]
    exact fun _p hp => (mem_primeWindow.mp hp).2.2.2.le
  have h := hbound (ordinaryGoldbachBoundingSieve N d he z) z level s hz0 hz hlevel
    (hdim N d he z) hcut hs hslo hshi
  rw [ordinaryGoldbach_mainSum_eq, ordinaryGoldbach_sieveProduct_eq] at h
  exact h

theorem ordinaryRosser_upper_density_canonical {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, ∀ _he : Even N, ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = Real.log level / Real.log z → 3 / 2 ≤ s → s ≤ 3 →
      ordinaryRosserMainSum true N d (⌊level⌋₊ + 1) z ≤
        (jr1965F s + ρ) *
          ∏ p ∈ primeWindow (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) := by
  obtain ⟨z0, hbound⟩ := ordinaryRosser_upper_density_uniform hρ
  refine ⟨z0, ?_⟩
  intro N d he z level s hz0 hz hlevel hs hslo hshi
  have h := hbound N d he z level s hz0 hz hlevel hs hslo (by linarith)
  simpa only [jr1965F_eq_of_le_three hshi, jurkatRichertUpperLinearSieveFactor,
    ite_eq_left hshi] using h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.CanonicalLowerDensity

namespace Wu2008DoubleSieve

open Finset Set Filter Topology

open scoped Classical BigOperators Interval

open AnalyticNumberTheory.Sieve

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.LinearSieve

open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem suzukiContinuousLowerFactor_eq_jr1965f_firstInterval
    {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    suzukiContinuousLowerFactor s = jr1965f s := by
  have hrec := jr1965f_integral_recurrence (v := 2) le_rfl hs2
  have hint :
      (∫ t in (2 : ℝ)..s, jr1965F (t - 1)) =
        (2 * Real.exp Real.eulerMascheroniConstant) *
          ∫ t in (2 : ℝ)..s, (t - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hs2] at ht
    change jr1965F (t - 1) =
      2 * Real.exp Real.eulerMascheroniConstant * (t - 1)⁻¹
    rw [jr1965F_eq_of_le_three (by linarith [ht.2])]
    exact div_eq_mul_inv _ _
  rw [jr1965f_initial le_rfl, mul_zero, zero_add, hint] at hrec
  change 1 - suzukiProposition118SourceTMinus s = _
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    jr1965Section13HatSourceContract hs2 hs4]
  unfold suzukiLowerSieveFactorFirstInterval
  rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract]
  have hsne : s ≠ 0 := by linarith
  have hf : jr1965f s = (2 * Real.exp Real.eulerMascheroniConstant *
      ∫ t in (2 : ℝ)..s, (t - 1)⁻¹) / s :=
    (eq_div_iff hsne).2 (by simpa only [mul_comm] using hrec)
  rw [hf]
  ring

theorem jr1965f_eq_log_firstInterval {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    jr1965f s = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s := by
  rw [← suzukiContinuousLowerFactor_eq_jr1965f_firstInterval hs2 hs4]
  change 1 - suzukiProposition118SourceTMinus s = _
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    jr1965Section13HatSourceContract hs2 hs4,
    suzukiLowerSieveFactorFirstInterval_eq_log hs2 hs4,
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]

theorem jr1965f_normalized_firstInterval {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * jr1965f s / (2 * Real.exp Real.eulerMascheroniConstant) = Real.log (s - 1) := by
  rw [jr1965f_eq_log_firstInterval hs2 hs4]
  have hsne : s ≠ 0 := by linarith
  have he : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem lower_errorEnvelope_even_le_sixteen
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {n : ℕ} (hn : Even n) {D d s : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D) (hlog : 4 ^ d ≤ Real.log D)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    errorEnvelope H n D d s ≤ 16 := by
  have hs0 : 0 ≤ s := by linarith
  have hsd : s ^ d ≤ (4 : ℝ) ^ d :=
    Real.rpow_le_rpow hs0 hs4 hd
  have hlogpos : 0 < Real.log D := Real.log_pos hD
  have hratio : s ^ d / Real.log D ≤ 1 :=
    (div_le_one hlogpos).2 (hsd.trans hlog)
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := by positivity
  have hperturb : (1 + s ^ d / Real.log D) ^ s ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow hbase0 (by linarith) hs0
      _ ≤ (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs4
      _ = 16 := by norm_num
  have hanti : AntitoneOn (weightedHat H .minus) (Icc (2 : ℝ) s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (2 : ℝ) s)
    · exact (continuousOn_id.pow 2).mul (hH.continuous .minus) |>.mono (by
        intro x hx
        change 0 < x
        linarith [hx.1])
    · intro x hx
      have hx' : x ∈ Ioo (2 : ℝ) s := by simpa only [interior_Icc] using hx
      exact (hH.dde .minus x (by
        simp [ErrorSign.epsilon]
        linarith [hx'.1])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ioo (2 : ℝ) s := by simpa only [interior_Icc] using hx
      rw [(hH.dde .minus x (by
        simp [ErrorSign.epsilon]
        linarith [hx'.1])).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx'.1])
        (hH.positive .plus (x - 1) (by linarith [hx'.1])).le
  have hweighted := hanti ⟨le_rfl, hs2⟩ ⟨hs2, le_rfl⟩ hs2
  rw [hH.initial_minus 2 (by norm_num) le_rfl] at hweighted
  have hT : 0 ≤ H.Tminus s := (hH.positive .minus s (by linarith)).le
  have hsT : s * H.Tminus s ≤ 1 := by
    have hw : s ^ 2 * H.Tminus s ≤ 2 := by
      simpa [weightedHat, Section13HatLayers.T] using hweighted
    have hmul := mul_le_mul_of_nonneg_right hs2 (mul_nonneg hs0 hT)
    nlinarith
  rw [errorEnvelope_even hn]
  calc
    _ = (1 + s ^ d / Real.log D) ^ s * (s * H.Tminus s) := by ring
    _ ≤ 16 * 1 :=
      mul_le_mul hperturb hsT (mul_nonneg hs0 hT) (by norm_num)
    _ = 16 := by norm_num

theorem eventually_lower_even_depth_error_small
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {C K d δ ρ : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hδ : 0 < δ)
    (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ n : ℕ, Even n → ∀ s : ℝ,
      2 ≤ s → s ≤ 4 →
      C * Real.exp (Real.sqrt K) * errorEnvelope H n D d s *
        (Real.log D) ^ (-δ) < ρ := by
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp Real.tendsto_log_atTop
  let A : ℝ := C * Real.exp (Real.sqrt K) * 16
  have hsmall : ∀ᶠ D : ℝ in atTop, A * (Real.log D) ^ (-δ) < ρ := by
    have hmul : Tendsto (fun D : ℝ => A * (Real.log D) ^ (-δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul A
    exact (tendsto_order.1 hmul).2 ρ hρ
  have hlargeLog : ∀ᶠ D : ℝ in atTop, (4 : ℝ) ^ d ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((4 : ℝ) ^ d))
  filter_upwards [hsmall, hlargeLog, eventually_gt_atTop (1 : ℝ)] with
    D hsmallD hlogD hD
  intro n hn s hs2 hs4
  have hE := lower_errorEnvelope_even_le_sixteen H hH hn hd hD hlogD hs2 hs4
  have hdecay0 : 0 ≤ (Real.log D) ^ (-δ) :=
    Real.rpow_nonneg (Real.log_pos hD).le _
  calc
    _ ≤ A * (Real.log D) ^ (-δ) := by
      apply mul_le_mul_of_nonneg_right _ hdecay0
      exact mul_le_mul_of_nonneg_left hE (mul_nonneg hC (Real.exp_pos _).le)
    _ < ρ := hsmallD

theorem canonical_lower_density_fundamentalLemma
    {K ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ (S : BoundingSieve) (z level s : ℝ),
      z0 ≤ z → 2 ≤ z → 0 < level →
      HasDimensionOneLocalProductBound S K →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
      s = Real.log level / Real.log z → 2 ≤ s → s ≤ 4 →
      (jr1965f s - ρ) * sieveProductPrimeFactors S ≤
        S.mainSum (lowerRosserWeight S.prodPrimes (⌊level⌋₊ + 1)) := by
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C1min, _, hall⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_C145, _Clow, C, _, _, hC, hnat⟩ := hall C1min le_rfl
  let K' : ℝ := max 2 K
  have hK' : 2 ≤ K' := le_max_left _ _
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨Dσ, _, hDσ⟩ :=
    exists_sourceSigma_fixed_lower_threshold (16 : ℝ) 4 (by norm_num)
  obtain ⟨DE, hDE⟩ := eventually_atTop.1
    (eventually_lower_even_depth_error_small jr1965Section13HatLayers
      jr1965Section13HatSourceContract.toSection13HatContract
      (C := C) (K := K') (d := 16) (δ := 1 / 2) hC0
      (by norm_num) (by norm_num) hρ)
  refine ⟨max 2 (max Dσ DE), ?_⟩
  intro S z level s hz0 hz2 hlevel hlocal hcut hs hs2 hs4
  let D : ℕ := ⌊level⌋₊ + 1
  let Z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let n : ℕ := 2 * ((suzukiSupportedBelow S Z).card + 1)
  have hgeom := real_level_to_natCeil_geometry hz2 hlevel hs (by linarith)
  have hD2 : 2 ≤ D := hgeom.1
  have hroot : z < (D : ℝ) ^ (1 / s) := hgeom.2.2.1
  have hZ2 : 2 ≤ Z := hgeom.2.2.2
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hloglevel : Real.log z ≤ Real.log level := by
    have hratio : 1 ≤ Real.log level / Real.log z := by rw [← hs]; linarith
    simpa only [one_mul] using (le_div_iff₀ hlogz).mp hratio
  have hzlevel : z ≤ level := (Real.log_le_log_iff (by linarith) hlevel).mp hloglevel
  have hzD : z < (D : ℝ) := hzlevel.trans_lt hgeom.2.1
  have hzσ : Dσ ≤ z :=
    (le_max_left Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz0)
  have hzE : DE ≤ z :=
    (le_max_right Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz0)
  have hsσ : s ≤ sourceSigma (D : ℝ) 16 :=
    hs4.trans (hDσ _ (hzσ.trans hzD.le))
  have hlocal' : HasDimensionOneLocalProductBound S K' :=
    HasDimensionOneLocalProductBound.mono hlocal (le_max_right _ _)
  have hcutZ : ∀ p ∈ S.prodPrimes.primeFactors, p < Z := by
    intro p hp
    exact Nat.lt_ceil.mpr ((hcut p hp).trans_lt hroot)
  have hcutD : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact_mod_cast (hcut p hp).trans_lt hzD
  have hmain := hnat S K' hK' hlocal' D hD2 s hs2 hsσ hZ2
  change suzukiVProduct S (Z : ℝ) *
      (suzukiContinuousLowerFactor s -
        C * Real.exp (Real.sqrt K') * errorEnvelope jr1965Section13HatLayers n
          (D : ℝ) 16 s * (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ))) ≤
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S Z) at hmain
  have herr := hDE (D : ℝ) (hzE.trans hzD.le) n (even_two_mul _) s hs2 hs4
  have hV : 0 ≤ suzukiVProduct S (Z : ℝ) := (suzukiVProduct_pos S _).le
  have hbound : suzukiVProduct S (Z : ℝ) * (jr1965f s - ρ) ≤
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S Z) := by
    rw [suzukiContinuousLowerFactor_eq_jr1965f_firstInterval hs2 hs4] at hmain
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left herr.le _) hV).trans hmain
  have hbridge := suzukiDensityProduct_lowerRosserWeight_exact_bridge S D Z hcutZ hcutD
  rw [hbridge.2.1, ← hbridge.1] at hbound
  simpa only [mul_comm] using hbound

theorem ordinaryGoldbach_lower_mainSum_eq (N d D : ℕ) (he : Even N) (z : ℝ) :
    (ordinaryGoldbachBoundingSieve N d he z).mainSum
      (lowerRosserWeight (ordinaryGoldbachBoundingSieve N d he z).prodPrimes D) =
        ordinaryRosserMainSum false N d D z := by
  unfold BoundingSieve.mainSum ordinaryRosserMainSum
  change (∑ q ∈ (ordinarySievePrimeProduct (d * N) z).divisors,
      lowerRosserWeight _ D q * goldbachNu q) = _
  apply sum_congr rfl
  intro q hq
  rw [goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree _ _).squarefree_of_dvd
      (Nat.mem_divisors.mp hq).1)]
  simp only [ordinaryRosserWeight, Bool.false_eq_true, ite_false, div_eq_mul_inv, one_mul]
  rfl

theorem ordinaryRosser_lower_density_canonical {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, ∀ _he : Even N, ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = Real.log level / Real.log z → 2 ≤ s → s ≤ 4 →
      (jr1965f s - ρ) *
          ∏ p ∈ primeWindow (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) ≤
        ordinaryRosserMainSum false N d (⌊level⌋₊ + 1) z := by
  obtain ⟨K, _, hdim⟩ := ordinaryGoldbach_uniform_dimension_one
  obtain ⟨z0, hbound⟩ := canonical_lower_density_fundamentalLemma (K := K) hρ
  refine ⟨z0, ?_⟩
  intro N d he z level s hz0 hz hlevel hs hs2 hs4
  have hcut : ∀ p ∈ (ordinaryGoldbachBoundingSieve N d he z).prodPrimes.primeFactors,
      (p : ℝ) ≤ z := by
    change ∀ p ∈ (ordinarySievePrimeProduct (d * N) z).primeFactors, (p : ℝ) ≤ z
    rw [ordinarySievePrimeProduct_primeFactors]
    exact fun _p hp => (mem_primeWindow.mp hp).2.2.2.le
  have h := hbound (ordinaryGoldbachBoundingSieve N d he z) z level s hz0 hz hlevel
    (hdim N d he z) hcut hs hs2 hs4
  rw [ordinaryGoldbach_lower_mainSum_eq, ordinaryGoldbach_sieveProduct_eq] at h
  exact h

theorem ordinaryRosser_lower_density_canonical_local {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, ∀ _he : Even N, ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = Real.log level / Real.log z → 2 ≤ s → s ≤ 4 →
      (jr1965f s - ρ) * localSieveProduct (d * N) z ≤
        ordinaryRosserMainSum false N d (⌊level⌋₊ + 1) z := by
  obtain ⟨z0, hbound⟩ := ordinaryRosser_lower_density_canonical hρ
  refine ⟨z0, ?_⟩
  intro N d he z level s hz0 hz hlevel hs hs2 hs4
  simpa only [localSieveProduct, localSievePrimes_eq_primeWindow] using
    hbound N d he z level s hz0 hz hlevel hs hs2 hs4

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PhiUpper

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def wuBoxPhi {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (s : ℝ) : ℝ :=
  convolutionSieveCount N W (fun d => wuLocalCutoff N δ d s)

theorem wuBoxPhi_eq_tuple_sum {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (s : ℝ) :
    wuBoxPhi N δ W s =
      ∑ t ∈ Fintype.piFinset W,
        (sourceSieveCount N (∏ j, t j) ((∏ j, t j) * N)
          (wuLocalCutoff N δ (∏ j, t j) s) : ℝ) :=
  boxConvolution_sum_fibres W _

theorem wuBoxPhi_nonneg {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (s : ℝ) : 0 ≤ wuBoxPhi N δ W s := by
  unfold wuBoxPhi convolutionSieveCount sourceSieveCount
  apply sum_nonneg
  intro d _
  positivity

theorem canonical_upper_normalization_budget {s C l η : ℝ}
    (hs : 0 < s) (hs3 : s ≤ 3) (hC : 0 ≤ C) (hl : 0 < l) (hη : 0 ≤ η) :
    (jr1965F s + 2 * exp eulerMascheroniConstant * η / 3) *
        ((1 + η) * (2 * s * C / (exp eulerMascheroniConstant * l))) ≤
      (1 + η) ^ 2 * (4 * C / l) := by
  rw [jr1965F_eq_of_le_three hs3]
  have hE := exp_pos eulerMascheroniConstant
  have heq :
      (2 * exp eulerMascheroniConstant / s +
          2 * exp eulerMascheroniConstant * η / 3) *
        ((1 + η) * (2 * s * C / (exp eulerMascheroniConstant * l))) =
      (1 + s * η / 3) * (1 + η) * (4 * C / l) := by
    field_simp
    ring
  rw [heq, pow_two, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · nlinarith [mul_le_mul_of_nonneg_right hs3 hη]
  · positivity

theorem wu_variable_upper_main_relative (k : ℕ) (hk : 1 ≤ k) {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, Antitone V →
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ s : ℝ, 3 / 2 ≤ s → s ≤ 3 →
          convolutionRosserMain N (convolutionWuWindows N Δ V) true
              (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) ≤
            (1 + η) ^ 2 *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let ρ : ℝ := 2 * exp eulerMascheroniConstant * η / 3
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨Z, hdensity⟩ := ordinaryRosser_upper_density_canonical hρ
  obtain ⟨N1, hcut⟩ := wuLocalCutoff_eventually_large k hδ hδhi (max Z 2)
  obtain ⟨N2, hlocal⟩ := wu04_310_local_normalization k hk hδ hδhi hη
  refine ⟨max 2 (max N1 N2), ?_⟩
  intro N hN he i hik Δ hlo hhi V horder hV hprefix s hs hs3
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNlocal : N2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hs10 : s ≤ 10 := by linarith
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast hN2)
  have hpoint : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ordinaryRosserMainSum true N d (wuVariableRosserLevel N δ d)
          (wuLocalCutoff N δ d s) ≤
        (1 + η) ^ 2 *
          (4 * wuSingularSeries (d * N) / log ((N : ℝ) ^ (1 / 2 - δ) / d)) := by
    intro d hd
    have hgeom := wuVariableRosserLevel_geometry hN2 hδ hδhi hV hprefix hd hs1
    have hdne := (mem_boxConvolutionSupport.mp hd).ne'
    have hz := hcut N hN1 i Δ V hV hprefix d hd s hs1 hs10
    have hden := hdensity N d he (wuLocalCutoff N δ d s)
      ((N : ℝ) ^ (1 / 2 - δ) / d) s ((le_max_left _ _).trans hz)
      ((le_max_right _ _).trans hz) (by linarith [hgeom.2.1])
      hgeom.2.2.2.2.1.symm hs hs3
    have heuler :
        (∏ p ∈ primeWindow (d * N) 0 (wuLocalCutoff N δ d s),
          (1 - 1 / ((p : ℝ) - 1))) =
          localSieveProduct (d * N) (wuLocalCutoff N δ d s) := by
      rw [localSieveProduct, localSievePrimes_eq_primeWindow]
    rw [heuler] at hden
    have hnorm := hlocal N hNlocal he i hik Δ hlo hhi V horder hV
      ((boxSquaredPrefixes_iff _ _).mp hprefix) d hdne s hs1 hs10
    have hmainpos := wuLocal_main_pos hN2 hδ hδhi hV
      ((boxSquaredPrefixes_iff _ _).mp hprefix) hdne hs0
    have hprod :
        localSieveProduct (d * N) (wuLocalCutoff N δ d s) ≤
          (1 + η) * (2 * s * wuSingularSeries (d * N) /
            (exp eulerMascheroniConstant * log ((N : ℝ) ^ (1 / 2 - δ) / d))) := by
      apply (div_le_iff₀ hmainpos).mp
      linarith [(le_abs_self (_ : ℝ)).trans hnorm]
    have hF : 0 ≤ jr1965F s + ρ := by
      rw [jr1965F_eq_of_le_three hs3]
      positivity
    exact hden.trans ((mul_le_mul_of_nonneg_left hprod hF).trans
      (canonical_upper_normalization_budget hs0 hs3
        (wuSingularSeries_pos _ (Nat.mul_pos hgeom.1 (by omega))).le
        (log_pos hgeom.2.1) hη.le))
  unfold convolutionRosserMain boxTheta
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  have h := mul_le_mul_of_nonneg_left (hpoint d hd)
    (mul_nonneg (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d))
      (div_nonneg hli (Nat.cast_nonneg (Nat.totient d))))
  convert h using 1 <;> ring

theorem wu_boxPhi_upper (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, Antitone V →
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ s : ℝ, 3 / 2 ≤ s → s ≤ 3 →
          wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
            (1 + ε) * boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
              (convolutionWuWindows N Δ V) := by
  let η : ℝ := min 1 (ε / 4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 4 := min_le_right _ _
  obtain ⟨N1, hmain⟩ := wu_variable_upper_main_relative k hk hδ hδhi hη
  obtain ⟨N2, hrem⟩ := wu_variable_level_remainder_relative k hδ hδhi hη
  refine ⟨max 2 (max N1 N2), ?_⟩
  intro N hN he i hik Δ hlo hhi V horder hV hprefix s hs hs3
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNrem : N2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hM := hmain N hN1 he i hik Δ hlo hhi V horder hV hprefix s hs hs3
  have hR := hrem N hNrem i hik Δ hlo hhi V hV hprefix true
    (fun d => wuLocalCutoff N δ d s)
  have hT : 0 ≤ boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
      (convolutionWuWindows N Δ V) := by
    have := (abs_nonneg _).trans hR
    exact nonneg_of_mul_nonneg_right this hη
  have hfinite :
      wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
        convolutionRosserMain N (convolutionWuWindows N Δ V) true
          (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) +
        convolutionRosserRemainder N (convolutionWuWindows N Δ V) true
          (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) := by
    unfold wuBoxPhi convolutionSieveCount convolutionRosserMain convolutionRosserRemainder
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hg := wuVariableRosserLevel_geometry hN2 hδ hδhi hV hprefix hd
      (by linarith : 1 ≤ s)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (ordinaryRosser_upper_finite hg.2.2.1 hg.2.2.2.1) (Nat.cast_nonneg _)
  have hbudget : (1 + η) ^ 2 + η ≤ 1 + ε := by
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
  calc
    _ ≤ ((1 + η) ^ 2 + η) *
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
      have hr := (le_abs_self _).trans hR
      nlinarith [hfinite, hM]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget hT

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PhiMonotone

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem sourceSieveCount_antitone (N d M : ℕ) :
    Antitone (sourceSieveCount N d M) := by
  intro z w hzw
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp, hprime, hd, hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, hprime, hd,
    fun q hq hc hz => hs q hq hc (hz.trans_le hzw)⟩

theorem sourceSieveCarrierLE_subset_strict (N d M : ℕ) (z : ℝ) :
    sourceSieveCarrierLE N d M z ⊆ sourceSieveCarrier N d M z := by
  intro p hp
  obtain ⟨hp, hprime, hd, hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, hprime, hd, fun q hq hc hz => hs q hq hc hz.le⟩

noncomputable def wuBoxPhiLE {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    (sourceSieveCountLE N d (d * N) (wuLocalCutoff N δ d s) : ℝ)

theorem wuBoxPhiLE_le_strict {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (s : ℝ) :
    wuBoxPhiLE N δ W s ≤ wuBoxPhi N δ W s := by
  unfold wuBoxPhiLE wuBoxPhi convolutionSieveCount
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold sourceSieveCountLE sourceSieveCount
  exact_mod_cast card_le_card
    (sourceSieveCarrierLE_subset_strict N d (d * N) (wuLocalCutoff N δ d s))

theorem wuBoxPhi_mono_parameter {i N : ℕ} {δ s t : ℝ}
    (W : Fin i → Finset ℕ)
    (hQ : ∀ d ∈ boxConvolutionSupport W, 1 ≤ (N : ℝ) ^ (1 / 2 - δ) / d)
    (hs : 0 < s) (hst : s ≤ t) :
    wuBoxPhi N δ W s ≤ wuBoxPhi N δ W t := by
  unfold wuBoxPhi convolutionSieveCount
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hcut : wuLocalCutoff N δ d t ≤ wuLocalCutoff N δ d s :=
    rpow_le_rpow_of_exponent_le (hQ d hd) (one_div_le_one_div_of_le hs hst)
  exact_mod_cast sourceSieveCount_antitone N d (d * N) hcut

theorem wu_boxPhi_upper_source (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, Antitone V →
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ s : ℝ, 1 ≤ s → s ≤ 3 →
          wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
              (1 + ε) * boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
                (convolutionWuWindows N Δ V) ∧
            wuBoxPhiLE N δ (convolutionWuWindows N Δ V) s ≤
              (1 + ε) * boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
                (convolutionWuWindows N Δ V) := by
  obtain ⟨N0, hupper⟩ := wu_boxPhi_upper k hk hδ hδhi hε
  refine ⟨max 2 N0, ?_⟩
  intro N hN he i hik Δ hlo hhi V horder hV hprefix s hs hs3
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hbase := hupper N ((le_max_right _ _).trans hN) he i hik Δ hlo hhi
    V horder hV hprefix (max (3 / 2) s) (le_max_left _ _)
    (max_le (by norm_num) hs3)
  have hmono := wuBoxPhi_mono_parameter (convolutionWuWindows N Δ V)
    (fun d hd => (wuVariableRosserLevel_geometry hN2 hδ hδhi hV hprefix hd hs).2.1.le)
    (by linarith : 0 < s) (le_max_right (3 / 2) s)
  have h := hmono.trans hbase
  exact ⟨h, (wuBoxPhiLE_le_strict N δ _ s).trans h⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PhiEndpoint

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem sourceSieveCount_eq_closed_add_loss (N d : ℕ) (z : ℝ) :
    sourceSieveCount N d (d * N) z =
      sourceSieveCountLE N d (d * N) z +
        ((sieveEndpointLoss N d (d * N) z).card : ℤ) := by
  unfold sourceSieveCount sourceSieveCountLE
  rw [sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right d N),
    sourceSieveCarrierLE_of_dvd_modulus N (dvd_mul_right d N)]
  exact sieveCount_eq_closed_add_loss N d (d * N) z

theorem sieveEndpointLoss_card_le_divisor {N d M : ℕ} {z : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd0 : 0 < d) (hz : 0 < z) :
    ((sieveEndpointLoss N d M z).card : ℝ) ≤ (N : ℝ) / ((d : ℝ) * z) := by
  have hcard : (sieveEndpointLoss N d M z).card ≤ (fixedPrimeEndpoint (N / d) z).card := by
    apply card_le_card_of_injOn (fun p => (N - p) / d)
    · intro p hp
      obtain ⟨hpN, hprime, hd, _, q, hq, _, hqz, hqn⟩ := mem_sieveEndpointLoss.mp hp
      have hn := complement_pos_of_even hN he hpN hprime
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hd0,
          Nat.div_le_div_right (Nat.sub_le N p)⟩, q, hq, hqz, hqn⟩
    · intro p hp q hq hpq
      have hp' := mem_sieveEndpointLoss.mp hp
      have hq' := mem_sieveEndpointLoss.mp hq
      have hpdiv := Nat.mul_div_cancel' hp'.2.2.1
      have hqdiv := Nat.mul_div_cancel' hq'.2.2.1
      have heq := congrArg (fun n : ℕ => d * n) hpq
      dsimp at heq
      rw [hpdiv, hqdiv] at heq
      omega
  calc
    _ ≤ ((fixedPrimeEndpoint (N / d) z).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ((N / d : ℕ) : ℝ) / z := fixedPrimeEndpoint_card_le (N / d) hz
    _ ≤ ((N : ℝ) / d) / z :=
      div_le_div_of_nonneg_right Nat.cast_div_le hz.le
    _ = _ := by ring

theorem wuBoxPhi_sub_closed_eq {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (s : ℝ) :
    wuBoxPhi N δ W s - wuBoxPhiLE N δ W s =
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ((sieveEndpointLoss N d (d * N) (wuLocalCutoff N δ d s)).card : ℝ) := by
  unfold wuBoxPhi convolutionSieveCount wuBoxPhiLE boxConvolutionSupport
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  have h := sourceSieveCount_eq_closed_add_loss N d (wuLocalCutoff N δ d s)
  have h' : (sourceSieveCount N d (d * N) (wuLocalCutoff N δ d s) : ℝ) =
      (sourceSieveCountLE N d (d * N) (wuLocalCutoff N δ d s) : ℝ) +
        ((sieveEndpointLoss N d (d * N) (wuLocalCutoff N δ d s)).card : ℝ) := by
    exact_mod_cast h
  rw [h']
  ring

theorem wuBoxPhi_endpoint_le_mass {i N : ℕ} {δ s Z : ℝ}
    (W : Fin i → Finset ℕ) (hN : 4 ≤ N) (he : Even N) (hZ : 0 < Z)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hz : ∀ d ∈ boxConvolutionSupport W, Z ≤ wuLocalCutoff N δ d s) :
    wuBoxPhi N δ W s - wuBoxPhiLE N δ W s ≤
      (N : ℝ) / Z * boxConvolutionReciprocalMass W := by
  rw [wuBoxPhi_sub_closed_eq, boxConvolutionReciprocalMass, mul_sum]
  apply sum_le_sum
  intro d hmem
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd d hmem
  calc
    _ ≤ (convolutionCoeff W d : ℝ) *
        ((N : ℝ) / ((d : ℝ) * wuLocalCutoff N δ d s)) :=
      mul_le_mul_of_nonneg_left
        (sieveEndpointLoss_card_le_divisor hN he (hd d hmem) (hZ.trans_le (hz d hmem)))
        (Nat.cast_nonneg _)
    _ ≤ (convolutionCoeff W d : ℝ) * ((N : ℝ) / ((d : ℝ) * Z)) := by
      gcongr
      exact hz d hmem
    _ = _ := by ring

theorem wu_boxPhi_endpoint_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ,
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
          0 ≤ wuBoxPhi N δ (convolutionWuWindows N Δ V) s -
              wuBoxPhiLE N δ (convolutionWuWindows N Δ V) s ∧
            wuBoxPhi N δ (convolutionWuWindows N Δ V) s -
                wuBoxPhiLE N δ (convolutionWuWindows N Δ V) s ≤
              ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
                (convolutionWuWindows N Δ V) := by
  let α := wuLocalExponent k δ / 10
  have hα : 0 < α := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨c, hc, N1, hTheta⟩ := wu_boxTheta_lower k hδ hδhi
  obtain ⟨N2, hmass⟩ := wu_boxConvolution_mass_bounds k (pow_pos hδ (k + 1))
  have hbudget := box_eventually_log_power_budget (5 * k + 2)
    (show 0 < (6 : ℝ) ^ k / (ε * c) by positivity) hα
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2,
    eventually_ge_atTop (4 : ℕ), hbudget] with N hN1 hN2 hN hpay
  intro he i hik Δ hlo hhi V hV hprefix s hs hs10
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos hNreal
  have hupper : ∀ j, V j ≤ N := boxSquaredPrefixes_upper
    (fun j => (one_le_rpow hNreal.le (pow_pos hδ _).le).trans (hV j)) hprefix
    (by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNreal.le
        (show 1 / 2 - δ ≤ 1 by linarith))
  have hmasshi := (hmass N hN2 i hik Δ hlo hhi V hV hupper).2
  have hsupport := fun d hd => wuLocal_support_bounds (by omega : 1 ≤ N) hδ hδhi hV
    ((boxSquaredPrefixes_iff _ _).mp hprefix) (d := d) (Δ := Δ) hd
  have hcut := fun d hd => wuLocalCutoff_lower (by omega : 1 ≤ N) hδ hδhi hs hs10
    (hsupport d hd).2.2
  have hb := wuBoxPhi_endpoint_le_mass (convolutionWuWindows N Δ V) hN he
    (show 0 < (N : ℝ) ^ α by positivity) (fun d hd => (hsupport d hd).1) hcut
  refine ⟨sub_nonneg.mpr (wuBoxPhiLE_le_strict N δ _ s), ?_⟩
  calc
    _ ≤ (N : ℝ) / (N : ℝ) ^ α *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := hb
    _ ≤ (N : ℝ) / (N : ℝ) ^ α * 6 ^ k :=
      mul_le_mul_of_nonneg_left hmasshi (by positivity)
    _ = 6 ^ k * (N : ℝ) / (N : ℝ) ^ α := by ring
    _ ≤ 6 ^ k * (N : ℝ) / ((6 ^ k / (ε * c)) * log (N : ℝ) ^ (5 * k + 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpay
    _ = ε * (c * (N : ℝ) / log N ^ (5 * k + 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hTheta N hN1 i hik Δ hlo hhi V hV hprefix) hε.le

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PhiLower

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem canonical_lower_normalization_budget {s C l η V : ℝ}
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hC : 0 < C) (hl : 0 < l)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hV : |V / (2 * s * C / (exp eulerMascheroniConstant * l)) - 1| ≤ η) :
    (log (s - 1) - 4 * η) * (4 * C / l) ≤
      (jr1965f s - exp eulerMascheroniConstant * η / 2) * V := by
  let M := 2 * s * C / (exp eulerMascheroniConstant * l)
  let B := 4 * C / l
  let a := log (s - 1)
  let r := s * η / 4
  have hs0 : 0 < s := by linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  change |V / M - 1| ≤ η at hV
  have hlo : (1 - η) * M ≤ V := by
    apply (le_div_iff₀ hM).mp
    linarith [(abs_le.mp hV).1]
  have hhi : V ≤ (1 + η) * M := by
    apply (div_le_iff₀ hM).mp
    linarith [(abs_le.mp hV).2]
  have ha2 : a ≤ 2 := by
    have h := log_le_sub_one_of_pos (show 0 < s - 1 by linarith)
    dsimp [a]
    linarith
  have hr : r ≤ η := by dsimp [r]; nlinarith
  have hprod : (1 + η) * r ≤ 2 * η := by
    have := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1 + η)
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hbudget : a - 4 * η ≤ a * (1 - η) - r * (1 + η) := by
    nlinarith [mul_le_mul_of_nonneg_right ha2 hη]
  have hfM : jr1965f s * M = a * B := by
    rw [jr1965f_eq_log_firstInterval hs2 hs4]
    dsimp [M, a, B]
    field_simp
    ring
  have hrM : (exp eulerMascheroniConstant * η / 2) * M = r * B := by
    dsimp [M, r, B]
    field_simp
  have hfl := mul_le_mul_of_nonneg_left hlo (jr1965f_nonneg hs0)
  have hrh := mul_le_mul_of_nonneg_left hhi
    (show 0 ≤ exp eulerMascheroniConstant * η / 2 by positivity)
  have hfirst : (a * (1 - η) - r * (1 + η)) * B ≤
      (jr1965f s - exp eulerMascheroniConstant * η / 2) * V := by
    calc
      _ = jr1965f s * ((1 - η) * M) -
          (exp eulerMascheroniConstant * η / 2) * ((1 + η) * M) := by
        calc
          _ = (1 - η) * (a * B) - (1 + η) * (r * B) := by ring
          _ = _ := by rw [← hfM, ← hrM]; ring
      _ ≤ _ := by nlinarith
  exact (mul_le_mul_of_nonneg_right hbudget hB.le).trans hfirst

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.CanonicalUpperExtension

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem jr1965F_eq_innerIntegral {s : ℝ} (hs3 : 3 ≤ s) (hs5 : s ≤ 5) :
    jr1965F s = 2 * exp eulerMascheroniConstant / s *
      (1 + jurkatRichertInnerIntegral s) := by
  have hrec := jr1965F_integral_recurrence (v := 3) (by norm_num) hs3
  have hint :
      (∫ t in (3 : ℝ)..s, jr1965f (t - 1)) =
        (2 * exp eulerMascheroniConstant) * jurkatRichertInnerIntegral s := by
    calc
      _ = ∫ t in (3 : ℝ)..s,
          (2 * exp eulerMascheroniConstant) *
            (log ((t - 1) - 1) / (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs3] at ht
        change jr1965f (t - 1) =
          (2 * exp eulerMascheroniConstant) * (log ((t - 1) - 1) / (t - 1))
        rw [jr1965f_eq_log_firstInterval (by linarith [ht.1]) (by linarith [ht.2])]
        ring
      _ = (2 * exp eulerMascheroniConstant) *
          ∫ t in (3 : ℝ)..s, log ((t - 1) - 1) / (t - 1) :=
        intervalIntegral.integral_const_mul _ _
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_right
          (fun t : ℝ => log (t - 1) / t) 1]
        norm_num [jurkatRichertInnerIntegral]
  rw [jr1965F_eq_of_le_three (u := 3) (by norm_num), hint] at hrec
  have hsne : s ≠ 0 := by linarith
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hsne).2
  field_simp at hrec ⊢
  nlinarith

theorem jr1965F_eq_upperLinearSieveFactor {s : ℝ} (hs5 : s ≤ 5) :
    jr1965F s = jurkatRichertUpperLinearSieveFactor s := by
  by_cases hs3 : s ≤ 3
  · simp only [jr1965F_eq_of_le_three hs3, jurkatRichertUpperLinearSieveFactor,
      ite_eq_left hs3]
  · simpa only [jurkatRichertUpperLinearSieveFactor, ite_eq_right hs3] using
      jr1965F_eq_innerIntegral (lt_of_not_ge hs3).le hs5

theorem ordinaryRosser_upper_density_canonical_extended {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, ∀ _he : Even N, ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = log level / log z → 3 / 2 ≤ s → s ≤ 4 →
      ordinaryRosserMainSum true N d (⌊level⌋₊ + 1) z ≤
        (jr1965F s + ρ) *
          ∏ p ∈ primeWindow (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) := by
  obtain ⟨z0, hbound⟩ := ordinaryRosser_upper_density_uniform hρ
  refine ⟨z0, ?_⟩
  intro N d he z level s hz0 hz hlevel hs hslo hshi
  simpa only [jr1965F_eq_upperLinearSieveFactor (show s ≤ 5 by linarith)] using
    hbound N d he z level s hz0 hz hlevel hs hslo hshi

theorem ordinaryRosser_upper_density_canonical_extended_local {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, ∀ _he : Even N, ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = log level / log z → 3 / 2 ≤ s → s ≤ 4 →
      ordinaryRosserMainSum true N d (⌊level⌋₊ + 1) z ≤
        (jr1965F s + ρ) * localSieveProduct (d * N) z := by
  obtain ⟨z0, hbound⟩ := ordinaryRosser_upper_density_canonical_extended hρ
  refine ⟨z0, ?_⟩
  intro N d he z level s hz0 hz hlevel hs hslo hshi
  simpa only [localSieveProduct, localSievePrimes_eq_primeWindow] using
    hbound N d he z level s hz0 hz hlevel hs hslo hshi

theorem jr1965F_normalized_initial {s : ℝ} (hs : 0 < s) (hs3 : s ≤ 3) :
    s * jr1965F s / (2 * exp eulerMascheroniConstant) = 1 := by
  rw [jr1965F_eq_of_le_three hs3]
  have hsne : s ≠ 0 := hs.ne'
  field_simp

theorem canonical_upper_extended_normalization_budget {s C l η : ℝ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hC : 0 ≤ C) (hl : 0 < l)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (jr1965F s + exp eulerMascheroniConstant * η / 2) *
        ((1 + η) * (2 * s * C / (exp eulerMascheroniConstant * l))) ≤
      (s * jr1965F s / (2 * exp eulerMascheroniConstant) + 6 * η) *
        (4 * C / l) := by
  let A := s * jr1965F s / (2 * exp eulerMascheroniConstant)
  let r := s * η / 4
  have hs0 : 0 ≤ s := by linarith
  have hE := exp_pos eulerMascheroniConstant
  have hA : A ≤ 4 := by
    dsimp [A]
    apply (div_le_iff₀ (by positivity : 0 < 2 * exp eulerMascheroniConstant)).2
    have hF := mul_le_mul_of_nonneg_left (jr1965F_le_delayConstant hs1) hs0
    unfold jr1965DelayConstant at hF
    nlinarith
  have hr : r ≤ η := by dsimp [r]; nlinarith
  have hr2 : r * (1 + η) ≤ 2 * η := by
    have h := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 1 + η)
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hbudget : (A + r) * (1 + η) ≤ A + 6 * η := by
    nlinarith [mul_le_mul_of_nonneg_right hA hη]
  have heq :
      (jr1965F s + exp eulerMascheroniConstant * η / 2) *
          ((1 + η) * (2 * s * C / (exp eulerMascheroniConstant * l))) =
        ((A + r) * (1 + η)) * (4 * C / l) := by
    dsimp [A, r]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hbudget (by positivity)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.CanonicalBoundedFactors

namespace Wu2008DoubleSieve

open Set MeasureTheory

open scoped Interval

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

private theorem wu458_upper_source_initial {s : ℝ} (hs : 1 < s) (hs3 : s ≤ 3) :
    suzukiContinuousUpperFactor s = jr1965F s := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract hs hs3
  rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract] at h
  rw [jr1965F_eq_of_le_three hs3]
  apply (eq_div_iff (by linarith : s ≠ 0)).2
  unfold suzukiContinuousUpperFactor
  nlinarith

private theorem wu458_shifted_jr_upper_integrable {s : ℝ} (hs : 3 ≤ s) :
    IntervalIntegrable (fun t => jr1965F (t - 1)) volume 3 s := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_jr1965F.comp
    (continuousOn_id.sub continuousOn_const)
  intro t ht
  rw [uIcc_of_le hs] at ht
  change 0 < t - 1
  linarith [ht.1]

private theorem wu458_shifted_jr_lower_integrable {s : ℝ} (hs : 3 ≤ s) :
    IntervalIntegrable (fun t => jr1965f (t - 1)) volume 3 s := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_jr1965f.comp
    (continuousOn_id.sub continuousOn_const)
  intro t ht
  rw [uIcc_of_le hs] at ht
  change 0 < t - 1
  linarith [ht.1]

private theorem wu458_bounded_source_factors_steps (n : ℕ) (hn : n ≤ 7) :
    (∀ s : ℝ, 1 < s → s ≤ (n : ℝ) + 3 →
      suzukiContinuousUpperFactor s = jr1965F s) ∧
    (∀ s : ℝ, 2 ≤ s → s ≤ (n : ℝ) + 3 →
      suzukiContinuousLowerFactor s = jr1965f s) := by
  induction n with
  | zero =>
    constructor
    · intro s hs hsb
      exact wu458_upper_source_initial hs (by simpa using hsb)
    · intro s hs hsb
      exact suzukiContinuousLowerFactor_eq_jr1965f_firstInterval hs (by
        norm_num at hsb
        linarith)
  | succ n ih =>
    have hprev := ih (by omega)
    constructor
    · intro s hs hsb
      by_cases hs3 : s ≤ 3
      · exact wu458_upper_source_initial hs hs3
      have h3s : 3 ≤ s := (lt_of_not_ge hs3).le
      have hsource := suzukiProposition118SourceTPlus_weighted_sub
        jr1965Section13HatSourceContract (x := 3) (by norm_num) h3s
      have hint :
          (∫ t in (3 : ℝ)..s, suzukiProposition118SourceTMinus (t - 1)) =
            (s - 3) - ∫ t in (3 : ℝ)..s, jr1965f (t - 1) := by
        calc
          _ = ∫ t in (3 : ℝ)..s, (1 - jr1965f (t - 1)) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le h3s] at ht
            have h := hprev.2 (t - 1) (by linarith [ht.1]) (by
              push_cast at hsb
              linarith [ht.2])
            unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail at h
            linarith
          _ = _ := by
            rw [intervalIntegral.integral_sub
              (continuousOn_const.intervalIntegrable)
              (wu458_shifted_jr_lower_integrable h3s)]
            simp
      rw [hint] at hsource
      have hbase := wu458_upper_source_initial (s := 3) (by norm_num) le_rfl
      have hrec := jr1965F_integral_recurrence (v := 3) (by norm_num) h3s
      unfold suzukiContinuousUpperFactor at hbase ⊢
      nlinarith
    · intro s hs hsb
      by_cases hs3 : s ≤ 3
      · exact suzukiContinuousLowerFactor_eq_jr1965f_firstInterval hs (by linarith)
      have h3s : 3 ≤ s := (lt_of_not_ge hs3).le
      have hsource := suzukiProposition118SourceTMinus_weighted_sub
        jr1965Section13HatSourceContract (x := 3) (by norm_num) h3s
      have hint :
          (∫ t in (3 : ℝ)..s, suzukiProposition118SourceTPlus (t - 1)) =
            (∫ t in (3 : ℝ)..s, jr1965F (t - 1)) - (s - 3) := by
        calc
          _ = ∫ t in (3 : ℝ)..s, (jr1965F (t - 1) - 1) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le h3s] at ht
            have h := hprev.1 (t - 1) (by linarith [ht.1]) (by
              push_cast at hsb
              linarith [ht.2])
            unfold suzukiContinuousUpperFactor at h
            linarith
          _ = _ := by
            rw [intervalIntegral.integral_sub (wu458_shifted_jr_upper_integrable h3s)
              (continuousOn_const.intervalIntegrable)]
            simp
      rw [hint] at hsource
      have hbase := suzukiContinuousLowerFactor_eq_jr1965f_firstInterval
        (s := 3) (by norm_num) (by norm_num)
      have hrec := jr1965f_integral_recurrence (v := 3) (by norm_num) h3s
      unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail at hbase ⊢
      nlinarith

theorem suzukiContinuousUpperFactor_eq_jr1965F_bounded
    {s : ℝ} (hs : 1 < s) (hs10 : s ≤ 10) :
    suzukiContinuousUpperFactor s = jr1965F s :=
  (wu458_bounded_source_factors_steps 7 le_rfl).1 s hs (by norm_num; exact hs10)

theorem suzukiContinuousLowerFactor_eq_jr1965f_bounded
    {s : ℝ} (hs : 2 ≤ s) (hs10 : s ≤ 10) :
    suzukiContinuousLowerFactor s = jr1965f s :=
  (wu458_bounded_source_factors_steps 7 le_rfl).2 s hs (by norm_num; exact hs10)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.CanonicalBoundedDensity

namespace Wu2008DoubleSieve

open Finset Set Filter Topology

open scoped Classical BigOperators

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.LinearSieve

open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

private theorem wu459_bounded_perturbation {D d s : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D) (hlog : 10 ^ d ≤ Real.log D)
    (hs : 0 ≤ s) (hs10 : s ≤ 10) :
    (1 + s ^ d / Real.log D) ^ s ≤ 1024 := by
  have hlogpos : 0 < Real.log D := Real.log_pos hD
  have hratio : s ^ d / Real.log D ≤ 1 :=
    (div_le_one (Real.log_pos hD)).2
      ((Real.rpow_le_rpow hs hs10 hd).trans hlog)
  calc
    _ ≤ (2 : ℝ) ^ s :=
      Real.rpow_le_rpow (by positivity) (by linarith) hs
    _ ≤ (2 : ℝ) ^ (10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs10
    _ = 1024 := by norm_num

private theorem wu459_bounded_minus_hat
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 2 ≤ s) : s * H.Tminus s ≤ 1 := by
  have hanti : AntitoneOn (weightedHat H .minus) (Icc (2 : ℝ) s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (2 : ℝ) s)
    · exact (continuousOn_id.pow 2).mul (hH.continuous .minus) |>.mono (by
        intro x hx
        change 0 < x
        linarith [hx.1])
    · intro x hx
      have hx' : x ∈ Ioo (2 : ℝ) s := by simpa only [interior_Icc] using hx
      exact (hH.dde .minus x (by
        simp [ErrorSign.epsilon]
        linarith [hx'.1])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ioo (2 : ℝ) s := by simpa only [interior_Icc] using hx
      rw [(hH.dde .minus x (by
        simp [ErrorSign.epsilon]
        linarith [hx'.1])).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx'.1])
        (hH.positive .plus (x - 1) (by linarith [hx'.1])).le
  have hweighted := hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  rw [hH.initial_minus 2 (by norm_num) le_rfl] at hweighted
  have hT := (hH.positive .minus s (by linarith)).le
  have hw : s ^ 2 * H.Tminus s ≤ 2 := by
    simpa [weightedHat, Section13HatLayers.T] using hweighted
  have hmul := mul_le_mul_of_nonneg_right hs
    (mul_nonneg (by linarith : 0 ≤ s) hT)
  nlinarith

private theorem wu459_bounded_plus_hat
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 3 / 2 ≤ s) : s * H.Tplus s ≤ 1 := by
  have hweighted : weightedHat H .plus s ≤ 1 := by
    by_cases hs3 : s ≤ 3
    · rw [hH.initial_plus s (by linarith) (by norm_num; linarith)]
      norm_num
    · have h3s : 3 < s := lt_of_not_ge hs3
      have hanti : AntitoneOn (weightedHat H .plus) (Icc (3 : ℝ) s) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (3 : ℝ) s)
        · exact (continuousOn_id.pow 2).mul (hH.continuous .plus) |>.mono (by
            intro x hx
            change 0 < x
            linarith [hx.1])
        · intro x hx
          have hx' : x ∈ Ioo (3 : ℝ) s := by simpa only [interior_Icc] using hx
          exact (hH.dde .plus x (by
            simp [ErrorSign.epsilon]
            linarith [hx'.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Ioo (3 : ℝ) s := by simpa only [interior_Icc] using hx
          rw [(hH.dde .plus x (by
            simp [ErrorSign.epsilon]
            linarith [hx'.1])).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx'.1])
            (hH.positive .minus (x - 1) (by linarith [hx'.1])).le
      have hle := hanti ⟨le_rfl, h3s.le⟩ ⟨h3s.le, le_rfl⟩ h3s.le
      rw [hH.initial_plus 3 (by norm_num) (by norm_num)] at hle
      norm_num at hle ⊢
      exact hle
  have hT := (hH.positive .plus s (by linarith)).le
  have hw : s ^ 2 * H.Tplus s ≤ 1 := by
    simpa [weightedHat, Section13HatLayers.T] using hweighted
  nlinarith

theorem errorEnvelope_le_bounded
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {n : ℕ} {D d s : ℝ} (hd : 0 ≤ d) (hD : 1 < D)
    (hlog : 10 ^ d ≤ Real.log D) (hs10 : s ≤ 10)
    (hdom : (Even n ∧ 2 ≤ s) ∨ (Odd n ∧ 3 / 2 ≤ s)) :
    errorEnvelope H n D d s ≤ 1024 := by
  rcases hdom with ⟨hn, hs⟩ | ⟨hn, hs⟩
  · rw [errorEnvelope_even hn]
    have hp := wu459_bounded_perturbation hd hD hlog (by linarith : 0 ≤ s) hs10
    have ht := wu459_bounded_minus_hat H hH hs
    have ht0 : 0 ≤ s * H.Tminus s :=
      mul_nonneg (by linarith) (hH.positive .minus s (by linarith)).le
    calc
      _ = (1 + s ^ d / Real.log D) ^ s * (s * H.Tminus s) := by ring
      _ ≤ 1024 * 1 := mul_le_mul hp ht ht0 (by norm_num)
      _ = 1024 := by norm_num
  · rw [errorEnvelope_odd hn]
    have hp := wu459_bounded_perturbation hd hD hlog (by linarith : 0 ≤ s) hs10
    have ht := wu459_bounded_plus_hat H hH hs
    have ht0 : 0 ≤ s * H.Tplus s :=
      mul_nonneg (by linarith) (hH.positive .plus s (by linarith)).le
    calc
      _ = (1 + s ^ d / Real.log D) ^ s * (s * H.Tplus s) := by ring
      _ ≤ 1024 * 1 := mul_le_mul hp ht ht0 (by norm_num)
      _ = 1024 := by norm_num

theorem eventually_bounded_depth_error_small
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {C K d δ ρ : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hδ : 0 < δ)
    (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ n : ℕ, ∀ s : ℝ, s ≤ 10 →
      ((Even n ∧ 2 ≤ s) ∨ (Odd n ∧ 3 / 2 ≤ s)) →
      C * Real.exp (Real.sqrt K) * errorEnvelope H n D d s *
        (Real.log D) ^ (-δ) < ρ := by
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp Real.tendsto_log_atTop
  let A : ℝ := C * Real.exp (Real.sqrt K) * 1024
  have hsmall : ∀ᶠ D : ℝ in atTop, A * (Real.log D) ^ (-δ) < ρ := by
    have hmul : Tendsto (fun D : ℝ => A * (Real.log D) ^ (-δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul A
    exact (tendsto_order.1 hmul).2 ρ hρ
  have hlargeLog : ∀ᶠ D : ℝ in atTop, (10 : ℝ) ^ d ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((10 : ℝ) ^ d))
  filter_upwards [hsmall, hlargeLog, eventually_gt_atTop (1 : ℝ)] with
    D hsmallD hlogD hD
  intro n s hs10 hdom
  have hE := errorEnvelope_le_bounded H hH hd hD hlogD hs10 hdom
  calc
    _ ≤ A * (Real.log D) ^ (-δ) := by
      apply mul_le_mul_of_nonneg_right _
        (Real.rpow_nonneg (Real.log_pos hD).le _)
      exact mul_le_mul_of_nonneg_left hE (mul_nonneg hC (Real.exp_pos _).le)
    _ < ρ := hsmallD

private theorem wu459_bounded_upper_natCeil
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (S : BoundingSieve) {C K d δ : ℝ}
    (hall : ∀ n : ℕ, 1 ≤ n → Lemma144MovingDomainNatCeilAt S H C K d δ n 2)
    (D : ℕ) (s : ℝ) (hD : 2 ≤ D) (hs : 3 / 2 ≤ s)
    (hsSigma : s ≤ sourceSigma (D : ℝ) d)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hcut : ∀ p ∈ S.prodPrimes.primeFactors, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    S.mainSum (upperRosserWeight S.prodPrimes D) ≤
      sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-δ)) := by
  let Z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let n : ℕ := 2 * S.prodPrimes.primeFactors.card + 1
  have hn : Odd n := ⟨S.prodPrimes.primeFactors.card, rfl⟩
  have hsdom : s ∈ KappaOneModel.parityDomain 2 n := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hn]
    linarith
  have hSuzuki := hall n (by dsimp [n]; omega) D (by omega) hD s hsdom hsSigma hz2
  have hfinite := finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    H hH S.prodPrimes.primeFactors.card (by linarith : 1 < s)
  have hVeq : suzukiVProduct S (Z : ℝ) = sieveProductPrimeFactors S := by
    unfold suzukiVProduct sieveProductPrimeFactors
    congr 1
    ext p
    simp only [mem_filter]
    exact ⟨fun hp => hp.1, fun hp => ⟨hp, by simpa [Z] using hcut p hp⟩⟩
  have hZD : Z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := (div_le_one (by linarith)).2 (by linarith)
    simpa [Z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D :=
    fun p hp => (hcut p hp).trans_le hZD
  have hexact := upperRosserSuzukiExactBridge S D Z (by omega) hlevel hcut
  have hV : 0 ≤ sieveProductPrimeFactors S := by
    rw [← hVeq]
    exact (suzukiVProduct_pos S _).le
  change suzukiActualT S n D Z ≤ suzukiVProduct S (Z : ℝ) *
    (finiteSourceLayer 1 2 n s + C * Real.exp (Real.sqrt K) *
      errorEnvelope H n (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-δ)) at hSuzuki
  rw [hVeq] at hSuzuki
  have hmul := mul_le_mul_of_nonneg_left hfinite hV
  dsimp only [n] at hSuzuki
  nlinarith

theorem canonical_lower_density_fundamentalLemma_bounded
    {K ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ (S : BoundingSieve) (z level s : ℝ),
      z0 ≤ z → 2 ≤ z → 0 < level →
      HasDimensionOneLocalProductBound S K →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
      s = Real.log level / Real.log z → 2 ≤ s → s ≤ 10 →
      (jr1965f s - ρ) * sieveProductPrimeFactors S ≤
        S.mainSum (lowerRosserWeight S.prodPrimes (⌊level⌋₊ + 1)) := by
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C1min, _, hall⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_C145, _Clow, C, _, _, hC, hnat⟩ := hall C1min le_rfl
  let K' : ℝ := max 2 K
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨Dσ, _, hDσ⟩ :=
    exists_sourceSigma_fixed_lower_threshold (16 : ℝ) 10 (by norm_num)
  obtain ⟨DE, hDE⟩ := eventually_atTop.1
    (eventually_bounded_depth_error_small jr1965Section13HatLayers
      jr1965Section13HatSourceContract.toSection13HatContract
      (C := C) (K := K') (d := 16) (δ := 1 / 2) hC0
      (by norm_num) (by norm_num) hρ)
  refine ⟨max 2 (max Dσ DE), ?_⟩
  intro S z level s hz0 hz2 hlevel hlocal hcut hs hs2 hs10
  let D : ℕ := ⌊level⌋₊ + 1
  let Z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let n : ℕ := 2 * ((suzukiSupportedBelow S Z).card + 1)
  have hgeom := real_level_to_natCeil_geometry hz2 hlevel hs (by linarith)
  have hD2 : 2 ≤ D := hgeom.1
  have hroot : z < (D : ℝ) ^ (1 / s) := hgeom.2.2.1
  have hZ2 : 2 ≤ Z := hgeom.2.2.2
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hloglevel : Real.log z ≤ Real.log level := by
    have hratio : 1 ≤ Real.log level / Real.log z := by rw [← hs]; linarith
    simpa only [one_mul] using (le_div_iff₀ hlogz).mp hratio
  have hzlevel : z ≤ level := (Real.log_le_log_iff (by linarith) hlevel).mp hloglevel
  have hzD : z < (D : ℝ) := hzlevel.trans_lt hgeom.2.1
  have hzσ : Dσ ≤ z :=
    (le_max_left Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz0)
  have hzE : DE ≤ z :=
    (le_max_right Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz0)
  have hsσ : s ≤ sourceSigma (D : ℝ) 16 :=
    hs10.trans (hDσ _ (hzσ.trans hzD.le))
  have hlocal' : HasDimensionOneLocalProductBound S K' :=
    HasDimensionOneLocalProductBound.mono hlocal (le_max_right _ _)
  have hcutZ : ∀ p ∈ S.prodPrimes.primeFactors, p < Z :=
    fun p hp => Nat.lt_ceil.mpr ((hcut p hp).trans_lt hroot)
  have hcutD : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact_mod_cast (hcut p hp).trans_lt hzD
  have hmain := hnat S K' (le_max_left _ _) hlocal' D hD2 s hs2 hsσ hZ2
  change suzukiVProduct S (Z : ℝ) *
      (suzukiContinuousLowerFactor s -
        C * Real.exp (Real.sqrt K') * errorEnvelope jr1965Section13HatLayers n
          (D : ℝ) 16 s * (Real.log (D : ℝ)) ^ (-(1 / 2 : ℝ))) ≤
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S Z) at hmain
  have herr := hDE (D : ℝ) (hzE.trans hzD.le) n s hs10
    (Or.inl ⟨even_two_mul _, hs2⟩)
  have hbound : suzukiVProduct S (Z : ℝ) * (jr1965f s - ρ) ≤
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S Z) := by
    rw [suzukiContinuousLowerFactor_eq_jr1965f_bounded hs2 hs10] at hmain
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left herr.le _)
      (suzukiVProduct_pos S _).le).trans hmain
  have hbridge := suzukiDensityProduct_lowerRosserWeight_exact_bridge S D Z hcutZ hcutD
  rw [hbridge.2.1, ← hbridge.1] at hbound
  simpa only [mul_comm] using hbound

theorem canonical_upper_density_fundamentalLemma_bounded
    {K ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ (S : BoundingSieve) (z level s : ℝ),
      z0 ≤ z → 2 ≤ z → 0 < level →
      HasDimensionOneLocalProductBound S K →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
      s = Real.log level / Real.log z → 3 / 2 ≤ s → s ≤ 10 →
      S.mainSum (upperRosserWeight S.prodPrimes (⌊level⌋₊ + 1)) ≤
        (jr1965F s + ρ) * sieveProductPrimeFactors S := by
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C1min, _, hall⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_C145, _Clow, C, _, _, hC, hdepth⟩ := hall C1min le_rfl
  let K' : ℝ := max 2 K
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨Dσ, _, hDσ⟩ :=
    exists_sourceSigma_fixed_lower_threshold (16 : ℝ) 10 (by norm_num)
  obtain ⟨DE, hDE⟩ := eventually_atTop.1
    (eventually_bounded_depth_error_small jr1965Section13HatLayers
      jr1965Section13HatSourceContract.toSection13HatContract
      (C := C) (K := K') (d := 16) (δ := 1 / 2) hC0
      (by norm_num) (by norm_num) hρ)
  refine ⟨max 2 (max Dσ DE), ?_⟩
  intro S z level s hz0 hz2 hlevel hlocal hcut hs hslo hs10
  let D : ℕ := ⌊level⌋₊ + 1
  have hgeom := real_level_to_natCeil_geometry hz2 hlevel hs hslo
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hloglevel : Real.log z ≤ Real.log level := by
    have hratio : 1 ≤ Real.log level / Real.log z := by rw [← hs]; linarith
    simpa only [one_mul] using (le_div_iff₀ hlogz).mp hratio
  have hzlevel : z ≤ level := (Real.log_le_log_iff (by linarith) hlevel).mp hloglevel
  have hzD : z < (D : ℝ) := hzlevel.trans_lt hgeom.2.1
  have hzσ : Dσ ≤ z :=
    (le_max_left Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz0)
  have hzE : DE ≤ z :=
    (le_max_right Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz0)
  have hsσ : s ≤ sourceSigma (D : ℝ) 16 :=
    hs10.trans (hDσ _ (hzσ.trans hzD.le))
  have hlocal' : HasDimensionOneLocalProductBound S K' :=
    HasDimensionOneLocalProductBound.mono hlocal (le_max_right _ _)
  have hcutZ : ∀ p ∈ S.prodPrimes.primeFactors, p < ⌈(D : ℝ) ^ (1 / s)⌉₊ :=
    fun p hp => Nat.lt_ceil.mpr ((hcut p hp).trans_lt hgeom.2.2.1)
  have hmain := wu459_bounded_upper_natCeil jr1965Section13HatLayers
    jr1965Section13HatSourceContract S (hdepth S K' (le_max_left _ _) hlocal')
    D s hgeom.1 hslo hsσ hgeom.2.2.2 hcutZ
  have herr := hDE (D : ℝ) (hzE.trans hzD.le)
    (2 * S.prodPrimes.primeFactors.card + 1) s hs10
    (Or.inr ⟨⟨S.prodPrimes.primeFactors.card, rfl⟩, hslo⟩)
  rw [suzukiContinuousUpperFactor_eq_jr1965F_bounded (by linarith) hs10] at hmain
  have hV : 0 ≤ sieveProductPrimeFactors S := by
    unfold sieveProductPrimeFactors
    apply prod_nonneg
    intro p hp
    exact sub_nonneg.mpr
      (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)).le
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left herr.le (jr1965F s)) hV
  exact hmain.trans (by simpa only [mul_comm, add_comm] using hmul)

theorem ordinaryRosser_lower_density_canonical_bounded_local
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, ∀ _he : Even N, ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = Real.log level / Real.log z → 2 ≤ s → s ≤ 10 →
      (jr1965f s - ρ) * localSieveProduct (d * N) z ≤
        ordinaryRosserMainSum false N d (⌊level⌋₊ + 1) z := by
  obtain ⟨K, _, hdim⟩ := ordinaryGoldbach_uniform_dimension_one
  obtain ⟨z0, hbound⟩ := canonical_lower_density_fundamentalLemma_bounded (K := K) hρ
  refine ⟨z0, ?_⟩
  intro N d he z level s hz0 hz hlevel hs hs2 hs10
  have hcut : ∀ p ∈ (ordinaryGoldbachBoundingSieve N d he z).prodPrimes.primeFactors,
      (p : ℝ) ≤ z := by
    change ∀ p ∈ (ordinarySievePrimeProduct (d * N) z).primeFactors, (p : ℝ) ≤ z
    rw [ordinarySievePrimeProduct_primeFactors]
    exact fun _p hp => (mem_primeWindow.mp hp).2.2.2.le
  have h := hbound (ordinaryGoldbachBoundingSieve N d he z) z level s hz0 hz hlevel
    (hdim N d he z) hcut hs hs2 hs10
  rw [ordinaryGoldbach_lower_mainSum_eq, ordinaryGoldbach_sieveProduct_eq_local] at h
  exact h

theorem ordinaryRosser_upper_density_canonical_bounded_local
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z0 : ℝ, ∀ N d : ℕ, ∀ _he : Even N, ∀ z level s : ℝ,
      z0 ≤ z → 2 ≤ z → 0 < level →
      s = Real.log level / Real.log z → 3 / 2 ≤ s → s ≤ 10 →
      ordinaryRosserMainSum true N d (⌊level⌋₊ + 1) z ≤
        (jr1965F s + ρ) * localSieveProduct (d * N) z := by
  obtain ⟨K, _, hdim⟩ := ordinaryGoldbach_uniform_dimension_one
  obtain ⟨z0, hbound⟩ := canonical_upper_density_fundamentalLemma_bounded (K := K) hρ
  refine ⟨z0, ?_⟩
  intro N d he z level s hz0 hz hlevel hs hslo hs10
  have hcut : ∀ p ∈ (ordinaryGoldbachBoundingSieve N d he z).prodPrimes.primeFactors,
      (p : ℝ) ≤ z := by
    change ∀ p ∈ (ordinarySievePrimeProduct (d * N) z).primeFactors, (p : ℝ) ≤ z
    rw [ordinarySievePrimeProduct_primeFactors]
    exact fun _p hp => (mem_primeWindow.mp hp).2.2.2.le
  have h := hbound (ordinaryGoldbachBoundingSieve N d he z) z level s hz0 hz hlevel
    (hdim N d he z) hcut hs hslo hs10
  rw [ordinaryGoldbach_mainSum_eq, ordinaryGoldbach_sieveProduct_eq_local] at h
  exact h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PhiBounded

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem canonical_upper_bounded_normalization_budget {s C l η : ℝ}
    (hs1 : 1 ≤ s) (hs10 : s ≤ 10) (hC : 0 ≤ C) (hl : 0 < l)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (jr1965F s + exp eulerMascheroniConstant * η / 2) *
        ((1 + η) * (2 * s * C / (exp eulerMascheroniConstant * l))) ≤
      (s * jr1965F s / (2 * exp eulerMascheroniConstant) + 15 * η) *
        (4 * C / l) := by
  let A := s * jr1965F s / (2 * exp eulerMascheroniConstant)
  let r := s * η / 4
  have hs0 : 0 ≤ s := by linarith
  have hE := exp_pos eulerMascheroniConstant
  have hA : A ≤ 10 := by
    dsimp [A]
    apply (div_le_iff₀ (by positivity : 0 < 2 * exp eulerMascheroniConstant)).2
    have hF := mul_le_mul_of_nonneg_left (jr1965F_le_delayConstant hs1) hs0
    unfold jr1965DelayConstant at hF
    nlinarith
  have hr : r ≤ 5 * η / 2 := by dsimp [r]; nlinarith
  have hr2 : r * (1 + η) ≤ 5 * η := by
    have h := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 1 + η)
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hbudget : (A + r) * (1 + η) ≤ A + 15 * η := by
    nlinarith [mul_le_mul_of_nonneg_right hA hη]
  have heq :
      (jr1965F s + exp eulerMascheroniConstant * η / 2) *
          ((1 + η) * (2 * s * C / (exp eulerMascheroniConstant * l))) =
        ((A + r) * (1 + η)) * (4 * C / l) := by
    dsimp [A, r]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hbudget (by positivity)

theorem canonical_lower_bounded_normalization_budget {s C l η V : ℝ}
    (hs2 : 2 ≤ s) (hs10 : s ≤ 10) (hC : 0 < C) (hl : 0 < l)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hV : |V / (2 * s * C / (exp eulerMascheroniConstant * l)) - 1| ≤ η) :
    (s * jr1965f s / (2 * exp eulerMascheroniConstant) - 15 * η) *
        (4 * C / l) ≤
      (jr1965f s - exp eulerMascheroniConstant * η / 2) * V := by
  let M := 2 * s * C / (exp eulerMascheroniConstant * l)
  let B := 4 * C / l
  let a := s * jr1965f s / (2 * exp eulerMascheroniConstant)
  let r := s * η / 4
  have hs0 : 0 < s := by linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hE := exp_pos eulerMascheroniConstant
  change |V / M - 1| ≤ η at hV
  have hlo : (1 - η) * M ≤ V := by
    apply (le_div_iff₀ hM).mp
    linarith [(abs_le.mp hV).1]
  have hhi : V ≤ (1 + η) * M := by
    apply (div_le_iff₀ hM).mp
    linarith [(abs_le.mp hV).2]
  have ha : a ≤ 10 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity : 0 < 2 * exp eulerMascheroniConstant)).2
    have hf := mul_le_mul_of_nonneg_left
      (jr1965f_le_delayConstant (by linarith : 1 ≤ s)) hs0.le
    unfold jr1965DelayConstant at hf
    nlinarith
  have hr : r ≤ 5 * η / 2 := by dsimp [r]; nlinarith
  have hprod : (1 + η) * r ≤ 5 * η := by
    have := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1 + η)
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hbudget : a - 15 * η ≤ a * (1 - η) - r * (1 + η) := by
    nlinarith [mul_le_mul_of_nonneg_right ha hη]
  have hfM : jr1965f s * M = a * B := by
    dsimp [M, a, B]
    field_simp
    ring
  have hrM : (exp eulerMascheroniConstant * η / 2) * M = r * B := by
    dsimp [M, r, B]
    field_simp
  have hfl := mul_le_mul_of_nonneg_left hlo (jr1965f_nonneg hs0)
  have hrh := mul_le_mul_of_nonneg_left hhi
    (show 0 ≤ exp eulerMascheroniConstant * η / 2 by positivity)
  have hfirst : (a * (1 - η) - r * (1 + η)) * B ≤
      (jr1965f s - exp eulerMascheroniConstant * η / 2) * V := by
    calc
      _ = jr1965f s * ((1 - η) * M) -
          (exp eulerMascheroniConstant * η / 2) * ((1 + η) * M) := by
        calc
          _ = (1 - η) * (a * B) - (1 + η) * (r * B) := by ring
          _ = _ := by rw [← hfM, ← hrM]; ring
      _ ≤ _ := by nlinarith
  exact (mul_le_mul_of_nonneg_right hbudget hB.le).trans hfirst

theorem wu_variable_upper_main_relative_bounded (k : ℕ) (hk : 1 ≤ k) {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, Antitone V →
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ s : ℝ, 3 / 2 ≤ s → s ≤ 10 →
          convolutionRosserMain N (convolutionWuWindows N Δ V) true
              (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) ≤
            (s * jr1965F s / (2 * exp eulerMascheroniConstant) + 15 * η) *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let ρ := exp eulerMascheroniConstant * η / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨Z, hdensity⟩ := ordinaryRosser_upper_density_canonical_bounded_local hρ
  obtain ⟨N1, hcut⟩ := wuLocalCutoff_eventually_large k hδ hδhi (max Z 2)
  obtain ⟨N2, hlocal⟩ := wu04_310_local_normalization k hk hδ hδhi hη
  refine ⟨max 2 (max N1 N2), ?_⟩
  intro N hN he i hik Δ hlo hhi V horder hV hprefix s hs hs10
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNlocal : N2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast hN2)
  have hpoint : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ordinaryRosserMainSum true N d (wuVariableRosserLevel N δ d)
          (wuLocalCutoff N δ d s) ≤
        (s * jr1965F s / (2 * exp eulerMascheroniConstant) + 15 * η) *
          (4 * wuSingularSeries (d * N) / log ((N : ℝ) ^ (1 / 2 - δ) / d)) := by
    intro d hd
    have hg := wuVariableRosserLevel_geometry hN2 hδ hδhi hV hprefix hd hs1
    have hdne := (mem_boxConvolutionSupport.mp hd).ne'
    have hz := hcut N hN1 i Δ V hV hprefix d hd s hs1 hs10
    have hden := hdensity N d he (wuLocalCutoff N δ d s)
      ((N : ℝ) ^ (1 / 2 - δ) / d) s ((le_max_left _ _).trans hz)
      ((le_max_right _ _).trans hz) (by linarith [hg.2.1])
      hg.2.2.2.2.1.symm hs hs10
    have hnorm := hlocal N hNlocal he i hik Δ hlo hhi V horder hV
      ((boxSquaredPrefixes_iff _ _).mp hprefix) d hdne s hs1 hs10
    have hmainpos := wuLocal_main_pos hN2 hδ hδhi hV
      ((boxSquaredPrefixes_iff _ _).mp hprefix) hdne hs0
    have hprod :
        localSieveProduct (d * N) (wuLocalCutoff N δ d s) ≤
          (1 + η) * (2 * s * wuSingularSeries (d * N) /
            (exp eulerMascheroniConstant * log ((N : ℝ) ^ (1 / 2 - δ) / d))) := by
      apply (div_le_iff₀ hmainpos).mp
      linarith [(le_abs_self (_ : ℝ)).trans hnorm]
    have hF : 0 ≤ jr1965F s + ρ := add_nonneg (jr1965F_pos hs0).le hρ.le
    exact hden.trans ((mul_le_mul_of_nonneg_left hprod hF).trans
      (canonical_upper_bounded_normalization_budget hs1 hs10
        (wuSingularSeries_pos _ (Nat.mul_pos hg.1 (by omega))).le
        (log_pos hg.2.1) hη.le hη1))
  unfold convolutionRosserMain boxTheta
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  have h := mul_le_mul_of_nonneg_left (hpoint d hd)
    (mul_nonneg (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d))
      (div_nonneg hli (Nat.cast_nonneg (Nat.totient d))))
  convert h using 1 <;> ring

theorem wu_variable_lower_main_relative_bounded (k : ℕ) (hk : 1 ≤ k) {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, Antitone V →
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ s : ℝ, 2 ≤ s → s ≤ 10 →
          (s * jr1965f s / (2 * exp eulerMascheroniConstant) - 15 * η) *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
            convolutionRosserMain N (convolutionWuWindows N Δ V) false
              (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) := by
  let ρ := exp eulerMascheroniConstant * η / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨Z, hdensity⟩ := ordinaryRosser_lower_density_canonical_bounded_local hρ
  obtain ⟨N1, hcut⟩ := wuLocalCutoff_eventually_large k hδ hδhi (max Z 2)
  obtain ⟨N2, hlocal⟩ := wu04_310_local_normalization k hk hδ hδhi hη
  refine ⟨max 2 (max N1 N2), ?_⟩
  intro N hN he i hik Δ hlo hhi V horder hV hprefix s hs hs10
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNlocal : N2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hs1 : 1 ≤ s := by linarith
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast hN2)
  have hpoint : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (s * jr1965f s / (2 * exp eulerMascheroniConstant) - 15 * η) *
          (4 * wuSingularSeries (d * N) / log ((N : ℝ) ^ (1 / 2 - δ) / d)) ≤
        ordinaryRosserMainSum false N d (wuVariableRosserLevel N δ d)
          (wuLocalCutoff N δ d s) := by
    intro d hd
    have hg := wuVariableRosserLevel_geometry hN2 hδ hδhi hV hprefix hd hs1
    have hz := hcut N hN1 i Δ V hV hprefix d hd s hs1 hs10
    have hden := hdensity N d he (wuLocalCutoff N δ d s)
      ((N : ℝ) ^ (1 / 2 - δ) / d) s ((le_max_left _ _).trans hz)
      ((le_max_right _ _).trans hz) (by linarith [hg.2.1])
      hg.2.2.2.2.1.symm hs hs10
    have hnorm := hlocal N hNlocal he i hik Δ hlo hhi V horder hV
      ((boxSquaredPrefixes_iff _ _).mp hprefix) d
      (mem_boxConvolutionSupport.mp hd).ne' s hs1 hs10
    exact (canonical_lower_bounded_normalization_budget hs hs10
      (wuSingularSeries_pos _ (Nat.mul_pos hg.1 (by omega)))
      (log_pos hg.2.1) hη.le hη1 hnorm).trans hden
  unfold boxTheta convolutionRosserMain
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  have h := mul_le_mul_of_nonneg_left (hpoint d hd)
    (mul_nonneg (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d))
      (div_nonneg hli (Nat.cast_nonneg (Nat.totient d))))
  convert h using 1 <;> ring

theorem wu_boxPhi_upper_source_bounded (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, Antitone V →
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
          wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
              (s * jr1965F s / (2 * exp eulerMascheroniConstant) + ε) *
                boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ∧
          wuBoxPhiLE N δ (convolutionWuWindows N Δ V) s ≤
              (s * jr1965F s / (2 * exp eulerMascheroniConstant) + ε) *
                boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let η : ℝ := min 1 (ε / 16)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : 16 * η ≤ ε := by
    have := min_le_right 1 (ε / 16)
    dsimp [η]
    linarith
  obtain ⟨N1, hmain⟩ := wu_variable_upper_main_relative_bounded k hk hδ hδhi hη hη1
  obtain ⟨N2, hrem⟩ := wu_variable_level_remainder_relative k hδ hδhi hη
  obtain ⟨N3, hbase⟩ := wu_boxPhi_upper_source k hk hδ hδhi hε
  refine ⟨max 2 (max N1 (max N2 N3)), ?_⟩
  intro N hN he i hik Δ hlo hhi V horder hV hprefix s hs hs10
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNr : N2 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNb : N3 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  suffices hstrict :
      wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
        (s * jr1965F s / (2 * exp eulerMascheroniConstant) + ε) *
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) from
    ⟨hstrict, (wuBoxPhiLE_le_strict N δ _ s).trans hstrict⟩
  by_cases hslo : 3 / 2 ≤ s
  · have hM := hmain N hN1 he i hik Δ hlo hhi V horder hV hprefix s hslo hs10
    have hR := hrem N hNr i hik Δ hlo hhi V hV hprefix true
      (fun d => wuLocalCutoff N δ d s)
    have hT : 0 ≤ boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
        (convolutionWuWindows N Δ V) :=
      nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hR) hη
    have hfinite :
        wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
          convolutionRosserMain N (convolutionWuWindows N Δ V) true
            (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) +
          convolutionRosserRemainder N (convolutionWuWindows N Δ V) true
            (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) := by
      unfold wuBoxPhi convolutionSieveCount convolutionRosserMain convolutionRosserRemainder
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro d hd
      have hg := wuVariableRosserLevel_geometry hN2 hδ hδhi hV hprefix hd hs
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (ordinaryRosser_upper_finite hg.2.2.1 hg.2.2.2.1) (Nat.cast_nonneg _)
    have hr := (le_abs_self _).trans hR
    have hpay := mul_le_mul_of_nonneg_right hηε hT
    nlinarith
  · have hs3 : s ≤ 3 := by linarith
    rw [jr1965F_normalized_initial (by linarith) hs3]
    exact (hbase N hNb he i hik Δ hlo hhi V horder hV hprefix s hs hs3).1

theorem wu_boxPhi_lower_source_bounded (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, Antitone V →
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
          (s * jr1965f s / (2 * exp eulerMascheroniConstant) - ε) *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
            wuBoxPhiLE N δ (convolutionWuWindows N Δ V) s ∧
          (s * jr1965f s / (2 * exp eulerMascheroniConstant) - ε) *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
            wuBoxPhi N δ (convolutionWuWindows N Δ V) s := by
  let η : ℝ := min 1 (ε / 17)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 17 := min_le_right _ _
  obtain ⟨N1, hmain⟩ := wu_variable_lower_main_relative_bounded k hk hδ hδhi hη hη1
  obtain ⟨N2, hrem⟩ := wu_variable_level_remainder_relative k hδ hδhi hη
  obtain ⟨N3, hend⟩ := wu_boxPhi_endpoint_relative k hδ hδhi hη
  refine ⟨max 2 (max N1 (max N2 N3)), ?_⟩
  intro N hN he i hik Δ hlo hhi V horder hV hprefix s hs hs10
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNr : N2 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNe : N3 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hR := hrem N hNr i hik Δ hlo hhi V hV hprefix false
    (fun d => wuLocalCutoff N δ d s)
  have hT : 0 ≤ boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
      (convolutionWuWindows N Δ V) :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hR) hη
  suffices hclosed :
      (s * jr1965f s / (2 * exp eulerMascheroniConstant) - ε) *
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
        wuBoxPhiLE N δ (convolutionWuWindows N Δ V) s from
    ⟨hclosed, hclosed.trans (wuBoxPhiLE_le_strict N δ _ s)⟩
  by_cases hs2 : s ≤ 2
  · rw [jr1965f_initial hs2, mul_zero, zero_div, zero_sub]
    have hnonneg : 0 ≤ wuBoxPhiLE N δ (convolutionWuWindows N Δ V) s := by
      unfold wuBoxPhiLE sourceSieveCountLE
      exact sum_nonneg (fun _ _ => by positivity)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hT).trans hnonneg
  have hs2' : 2 ≤ s := (lt_of_not_ge hs2).le
  have hM := hmain N hN1 he i hik Δ hlo hhi V horder hV hprefix s hs2' hs10
  have hE := (hend N hNe he i hik Δ hlo hhi V hV hprefix s hs hs10).2
  have hfinite :
      convolutionRosserMain N (convolutionWuWindows N Δ V) false
          (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) +
        convolutionRosserRemainder N (convolutionWuWindows N Δ V) false
          (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) ≤
        wuBoxPhi N δ (convolutionWuWindows N Δ V) s := by
    unfold wuBoxPhi convolutionSieveCount convolutionRosserMain convolutionRosserRemainder
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hg := wuVariableRosserLevel_geometry hN2 hδ hδhi hV hprefix hd hs
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (ordinaryRosser_lower_finite hg.2.2.2.1) (Nat.cast_nonneg _)
  have hneg := neg_abs_le (convolutionRosserRemainder N (convolutionWuWindows N Δ V)
    false (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s))
  have hpay : (17 * η) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
      ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) :=
    mul_le_mul_of_nonneg_right (by linarith) hT
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SourceSieveFactor

namespace Wu2008DoubleSieve

open Real Filter

open scoped Topology

theorem omega3_source_sieve_geometry {N : ℕ} {δ : ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    let Q := (N : ℝ) ^ (1 / 2 - δ)
    let Z := sqrt Q
    1 < Q ∧ 1 < Z ∧ Z ≤ Q ∧ Z ≤ N ∧
      1 < ⌊Q⌋₊ + 1 ∧ Z ≤ (⌊Q⌋₊ + 1 : ℕ) ∧
      ⌊Q⌋₊ + 1 ≤ N + 1 ∧ log Q / log Z = 2 := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hα : 0 < 1 / 2 - δ := by linarith
  have hQ : 1 < (N : ℝ) ^ (1 / 2 - δ) := one_lt_rpow hNr hα
  have hQN : (N : ℝ) ^ (1 / 2 - δ) ≤ N := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hNr.le (show 1 / 2 - δ ≤ 1 by linarith)
  have hZ : 1 < sqrt ((N : ℝ) ^ (1 / 2 - δ)) := by
    simpa only [sqrt_one] using sqrt_lt_sqrt zero_le_one hQ
  have hZQ : sqrt ((N : ℝ) ^ (1 / 2 - δ)) ≤ (N : ℝ) ^ (1 / 2 - δ) := by
    simpa only [sqrt_eq_rpow, rpow_one] using
      rpow_le_rpow_of_exponent_le hQ.le (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hD : (N : ℝ) ^ (1 / 2 - δ) < (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1 : ℕ) := by
    exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 2 - δ))
  have hfloor : ⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ ≤ N :=
    Nat.floor_le_of_le hQN
  refine ⟨hQ, hZ, hZQ, hZQ.trans hQN, ?_, hZQ.trans hD.le, by omega, ?_⟩
  · exact_mod_cast (hQ.trans hD)
  · have hlog : 0 < log ((N : ℝ) ^ (1 / 2 - δ)) := log_pos hQ
    have hzlog : log (sqrt ((N : ℝ) ^ (1 / 2 - δ))) =
        (1 / 2 : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ)) := by
      rw [sqrt_eq_rpow, log_rpow (by positivity)]
    rw [hzlog]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hlog.ne')).mpr
    ring

theorem omega3_source_sqrt_log {N : ℕ} {δ : ℝ} (hN : 0 < N) :
    log (sqrt ((N : ℝ) ^ (1 / 2 - δ))) = (1 / 4 - δ / 2) * log N := by
  rw [sqrt_eq_rpow, log_rpow (by positivity), log_rpow (by positivity)]
  ring

theorem omega3_source_le_sqrt_power {N : ℕ} {δ : ℝ}
    (hN : 0 < N) (hδhi : δ < 1 / 2) :
    (N : ℝ) = (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ^ (2 / (1 / 2 - δ)) := by
  have hα : 1 / 2 - δ ≠ 0 := by linarith
  rw [sqrt_eq_rpow, ← rpow_mul (by positivity), ← rpow_mul (by positivity)]
  rw [show (1 / 2 - δ) * ((1 / 2 : ℝ) * (2 / (1 / 2 - δ))) = 1 by
    calc
      _ = (1 / 2 - δ) / (1 / 2 - δ) := by ring
      _ = 1 := div_self hα]
  rw [rpow_one]

theorem omega3_source_density_factor {N : ℕ} {δ ρ C : ℝ}
    (hN : 2 ≤ N) (hδhi : δ < 1 / 2) :
    ((exp eulerMascheroniConstant + ρ) *
      ((1 + ρ) * (2 * exp (-eulerMascheroniConstant) * C /
        log (sqrt ((N : ℝ) ^ (1 / 2 - δ)))))) =
      ((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) * (8 / (1 - 2 * δ))) *
        C / log N := by
  have hlog : log (N : ℝ) ≠ 0 := ne_of_gt (log_pos (by exact_mod_cast (show 1 < N by omega)))
  have hden : 1 - 2 * δ ≠ 0 := by linarith
  rw [omega3_source_sqrt_log (by omega), exp_neg]
  rw [show (1 / 4 : ℝ) - δ / 2 = (1 - 2 * δ) / 4 by ring]
  field_simp [hden]
  ring

end Wu2008DoubleSieve

end

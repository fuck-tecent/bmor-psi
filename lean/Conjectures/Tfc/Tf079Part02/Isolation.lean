import Conjectures.Tfc.Tf079Part02.Pohozaev

noncomputable section

open MeasureTheory Filter Topology Set Metric
open TfcTf000 Spectral079.Chart

namespace Tf079Part02

section Isolation

variable {a : Parameters}

theorem J_Top_symm (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {J : E →L[ℝ] ℝ} (hJ : Averages a.N J) (f g : E) :
    J (f * Top g) = J (g * Top f) := by
  rw [hJ (f * Top g), hJ (g * Top f)]
  have hTop_eq (u : E) {x : Space a.N} (hx : x ∈ ball (0 : Space a.N) 1) :
      Top u (coord x) = V a u x := by
    rw [hTop u (coord x)]
    apply V_round ha u
    rw [ray_norm he]
    exact min_eq_left (mem_ball_zero_iff.mp hx).le
  have h1 : (∫ x, (f * Top g) (coord x) ∂Spectral079.coreMeasure a.N 1) =
      ∫ x in ball (0 : Space a.N) 1,
        (∫ y in ball (0 : Space a.N) 1, rieszKernel a.N a.alpha (x - y) * g (coord y) ∂volume) *
          f (coord x) ∂volume := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    change f (coord x) * Top g (coord x) = _
    rw [hTop_eq g hx, mul_comm]
    rfl
  have h2 : (∫ y, (g * Top f) (coord y) ∂Spectral079.coreMeasure a.N 1) =
      ∫ y in ball (0 : Space a.N) 1,
        (∫ x in ball (0 : Space a.N) 1, rieszKernel a.N a.alpha (y - x) * f (coord x) ∂volume) *
          g (coord y) ∂volume := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    change g (coord y) * Top f (coord y) = _
    rw [hTop_eq f hy, mul_comm]
    rfl
  rw [h1, h2]
  exact bilinear_riesz_symm ha zero_lt_one
    (f.continuous.comp coord_cont).aestronglyMeasurable
    (g.continuous.comp coord_cont).aestronglyMeasurable
    (le_max_of_le_left (norm_nonneg f))
    (fun x _ => (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm (coord x)).trans (le_max_left _ _))
    (fun y _ => (Real.norm_eq_abs _ ▸ g.norm_coe_le_norm (coord y)).trans (le_max_right _ _))

theorem wave_interaction_J (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {J : E →L[ℝ] ℝ} (hJ : Averages a.N J) (z : Z) :
    interaction a (wave a.N z) =
      Real.exp (((a.N : ℝ) + a.alpha) * z.1) * J (expo a.p z.2 * Top (expo a.p z.2)) := by
  have hsb := sb_pos ha hp
  rw [wave_interaction_unit ha hp z, exp_rpow, hJ]
  congr 1
  unfold Spectral079.coreMeasure
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  dsimp only
  have hV : V a ((1 / sb a) • expo a.p z.2) y = Top ((1 / sb a) • expo a.p z.2) (coord y) := by
    rw [hTop _ (coord y)]
    apply V_round ha _
    rw [ray_norm he]
    exact (min_eq_left (mem_ball_zero_iff.mp hy).le).symm
  rw [hV, map_smul]
  change sb a ^ 2 * (((1 / sb a) * Top (expo a.p z.2) (coord y)) * ((1 / sb a) * expo a.p z.2 (coord y))) =
    expo a.p z.2 (coord y) * Top (expo a.p z.2) (coord y)
  have hsb0 : sb a ≠ 0 := hsb.ne'
  field_simp

theorem expo_add_mul (r₁ r₂ : ℝ) (w : E) :
    expo (r₁ + r₂) w = expo r₁ w * expo r₂ w := by
  ext s
  change expo (r₁ + r₂) w s = expo r₁ w s * expo r₂ w s
  rw [expo_apply, expo_apply, expo_apply, add_mul, Real.exp_add]

theorem hasDerivAt_energy_wave (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {J : E →L[ℝ] ℝ} (hJ : Averages a.N J)
    {γ : ℝ → Z} {t : ℝ}
    (h1 : ∀ᶠ s in 𝓝 t, (γ s).1 = s)
    (h2 : DifferentiableAt ℝ (fun s => (γ s).2) t)
    (hsys : system a Top (γ t) = ((γ t).1, 0)) :
    HasDerivAt (fun s => energy a (wave a.N (γ s))) (pohozaev a (wave a.N (γ t))) t := by
  have ht1 : (γ t).1 = t := h1.self_of_nhds
  let w : E := (γ t).2
  let L : ℝ →L[ℝ] E := fderiv ℝ (fun s => (γ s).2) t
  let v : E := L 1
  have h2f : HasFDerivAt (fun s => (γ s).2) L t := h2.hasFDerivAt
  have hp0 : a.p ≠ 0 := by linarith
  have hq0 : a.q ≠ 0 := by linarith [ha.q_gt_p]
  let Φ : ℝ → ℝ := fun s =>
    Real.exp ((a.N : ℝ) * s) * J (expo 2 (γ s).2) / 2 +
    Real.exp ((a.N : ℝ) * s) * J (expo a.q (γ s).2) / a.q -
    Real.exp (((a.N : ℝ) + a.alpha) * s) * J (expo a.p (γ s).2 * Top (expo a.p (γ s).2)) / (2 * a.p)
  have hev : (fun s => energy a (wave a.N (γ s))) =ᶠ[𝓝 t] Φ := by
    filter_upwards [h1] with s hs
    rw [energy_eq_localEnergy, localEnergy, wave_mass hJ, wave_obs hJ (γ s) ha.q_pos,
      wave_interaction_J ha hp he hTop hJ (γ s)]
    unfold obs
    rw [hs]
  have hd_exp (c : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
    have h := (Real.hasDerivAt_exp (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)
    exact h.congr_deriv (by ring)
  have hd_expo (r : ℝ) : HasFDerivAt (fun s => expo r (γ s).2)
      ((ContinuousLinearMap.mul ℝ E (r • expo r w)).comp L) t :=
    (expo_deriv r w).comp (f := fun s => (γ s).2) t h2f
  have hd_Jexpo (r : ℝ) : HasDerivAt (fun s => J (expo r (γ s).2)) (r * J (expo r w * v)) t := by
    have h := (J.hasFDerivAt.comp t (hd_expo r)).hasDerivAt
    refine h.congr_deriv ?_
    change J ((r • expo r w) * v) = r * J (expo r w * v)
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
  have hd_term1 : HasDerivAt (fun s => Real.exp ((a.N : ℝ) * s) * J (expo 2 (γ s).2) / 2)
      ((a.N : ℝ) * (Real.exp ((a.N : ℝ) * t) * J (expo 2 w) / 2) +
        Real.exp ((a.N : ℝ) * t) * J (expo 2 w * v)) t := by
    have h := ((hd_exp (a.N : ℝ)).mul (hd_Jexpo 2)).div_const 2
    exact h.congr_deriv (by dsimp only [w]; ring)
  have hd_term2 : HasDerivAt (fun s => Real.exp ((a.N : ℝ) * s) * J (expo a.q (γ s).2) / a.q)
      ((a.N : ℝ) * (Real.exp ((a.N : ℝ) * t) * J (expo a.q w) / a.q) +
        Real.exp ((a.N : ℝ) * t) * J (expo a.q w * v)) t := by
    have h := ((hd_exp (a.N : ℝ)).mul (hd_Jexpo a.q)).div_const a.q
    refine h.congr_deriv ?_
    dsimp only [w]
    field_simp
  have hd_Jint : HasDerivAt (fun s => J (expo a.p (γ s).2 * Top (expo a.p (γ s).2)))
      (2 * a.p * J (Top (expo a.p w) * (expo a.p w * v))) t := by
    have hT := Top.hasFDerivAt.comp t (hd_expo a.p)
    have hmul := (hd_expo a.p).mul hT
    have h := (J.hasFDerivAt.comp t hmul).hasDerivAt
    refine h.congr_deriv ?_
    change J (expo a.p w * Top ((a.p • expo a.p w) * v) +
      Top (expo a.p w) * ((a.p • expo a.p w) * v)) =
      2 * a.p * J (Top (expo a.p w) * (expo a.p w * v))
    rw [map_add, J_Top_symm ha he hTop hJ (expo a.p w) ((a.p • expo a.p w) * v),
      mul_comm ((a.p • expo a.p w) * v) (Top (expo a.p w)),
      smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    ring
  have hd_term3 : HasDerivAt
      (fun s => Real.exp (((a.N : ℝ) + a.alpha) * s) * J (expo a.p (γ s).2 * Top (expo a.p (γ s).2)) / (2 * a.p))
      (((a.N : ℝ) + a.alpha) *
          (Real.exp (((a.N : ℝ) + a.alpha) * t) * J (expo a.p w * Top (expo a.p w))) / (2 * a.p) +
        Real.exp ((a.N : ℝ) * t) * Real.exp (a.alpha * t) * J (Top (expo a.p w) * (expo a.p w * v))) t := by
    have h := ((hd_exp ((a.N : ℝ) + a.alpha)).mul hd_Jint).div_const (2 * a.p)
    refine h.congr_deriv ?_
    have hexp_split : Real.exp (((a.N : ℝ) + a.alpha) * t) =
        Real.exp ((a.N : ℝ) * t) * Real.exp (a.alpha * t) := by
      rw [add_mul, Real.exp_add]
    have h2p : 2 * a.p ≠ 0 := mul_ne_zero two_ne_zero hp0
    dsimp only [w]
    rw [hexp_split]
    field_simp
  have hd_Φ := (hd_term1.add hd_term2).sub hd_term3
  have hv_zero : J (expo 2 w * v) + J (expo a.q w * v) -
      Real.exp (a.alpha * t) * J (Top (expo a.p w) * (expo a.p w * v)) = 0 := by
    have h0 : scalar a w = Real.exp (a.alpha * t) • Top (expo a.p w) := by
      have hsub := sub_eq_zero.mp (congrArg Prod.snd hsys)
      change scalar a w = Real.exp (a.alpha * (γ t).1) • Top (expo a.p w) at hsub
      rwa [ht1] at hsub
    have hsum : expo 2 w + expo a.q w = scalar a w * expo a.p w := by
      unfold scalar
      rw [add_mul, ← expo_add_mul, ← expo_add_mul, sub_add_cancel, sub_add_cancel]
    have hcomb : expo 2 w * v + expo a.q w * v -
        Real.exp (a.alpha * t) • (Top (expo a.p w) * (expo a.p w * v)) = 0 := by
      rw [← add_mul, hsum, h0, smul_mul_assoc, smul_mul_assoc, mul_assoc, sub_self]
    have hJ0 : J (expo 2 w * v + expo a.q w * v -
        Real.exp (a.alpha * t) • (Top (expo a.p w) * (expo a.p w * v))) = 0 := by
      rw [hcomb, map_zero]
    rw [map_sub, map_add, map_smul, smul_eq_mul] at hJ0
    exact hJ0
  have hd_val : ((a.N : ℝ) * (Real.exp ((a.N : ℝ) * t) * J (expo 2 w) / 2) +
        Real.exp ((a.N : ℝ) * t) * J (expo 2 w * v)) +
      ((a.N : ℝ) * (Real.exp ((a.N : ℝ) * t) * J (expo a.q w) / a.q) +
        Real.exp ((a.N : ℝ) * t) * J (expo a.q w * v)) -
      (((a.N : ℝ) + a.alpha) *
          (Real.exp (((a.N : ℝ) + a.alpha) * t) * J (expo a.p w * Top (expo a.p w))) / (2 * a.p) +
        Real.exp ((a.N : ℝ) * t) * Real.exp (a.alpha * t) * J (Top (expo a.p w) * (expo a.p w * v))) =
      pohozaev a (wave a.N (γ t)) := by
    rw [pohozaev_eq_localEnergy, localEnergy, wave_mass hJ, wave_obs hJ (γ t) ha.q_pos,
      wave_interaction_J ha hp he hTop hJ (γ t)]
    unfold obs
    rw [ht1]
    change _ = (a.N : ℝ) * (Real.exp ((a.N : ℝ) * t) * J (expo 2 w) / 2 +
        Real.exp ((a.N : ℝ) * t) * J (expo a.q w) / a.q) -
      ((a.N : ℝ) + a.alpha) * (Real.exp (((a.N : ℝ) + a.alpha) * t) * J (expo a.p w * Top (expo a.p w))) / (2 * a.p)
    have hrem : Real.exp ((a.N : ℝ) * t) * (J (expo 2 w * v) + J (expo a.q w * v) -
        Real.exp (a.alpha * t) * J (Top (expo a.p w) * (expo a.p w * v))) = 0 := by
      rw [hv_zero, mul_zero]
    linarith only [hrem]
  exact (hd_Φ.congr_deriv hd_val).congr_of_eventuallyEq hev

theorem const_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {u v t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo u v)
    (hd : ∀ t ∈ Ioo u v, HasDerivAt f 0 t) :
    ∀ t ∈ Ioo u v, f t = f t₀ := by
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Icc t t₀ ⊆ Ioo u v := fun s hs => ⟨ht.1.trans_le hs.1, hs.2.trans_lt ht₀.2⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
      (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (hsub (Ioo_subset_Icc_self hs)))
    have h0 : f t₀ - f t = 0 := by
      have h1 := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hsl.symm
      linarith
    linarith
  · rfl
  · have hsub : Icc t₀ t ⊆ Ioo u v := fun s hs => ⟨ht₀.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hgt
      (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (hsub (Ioo_subset_Icc_self hs)))
    have h0 : f t - f t₀ = 0 := by
      have h1 := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hsl.symm
      linarith
    linarith

theorem contact_isolated (ha : a.IsAdmissible) (hα2 : a.alpha < 2)
    (hp : 2 < a.p) (hq : a.q ≤ 2 * a.p - 2)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z₀ : Z} (hz₀ : z₀ ∈ lifted a)
    (hcore : Core a (wave a.N z₀) (Real.exp z₀.1))
    (hsys₀ : system a Top z₀ = (z₀.1, 0))
    (hreg₀ : Regular a Top z₀) :
    let R := Real.exp z₀.1
    let Λ := R ^ a.alpha * sb a / bval a
    let h := profileOfLog a z₀.2
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℝ) (z : ContBall a.N),
      |c - Λ| < δ → dist z h < δ → isContact a c z → c = Λ ∧ z = h := by
  intro R Λ h
  have hR : 0 < R := Real.exp_pos _
  have hsb := sb_pos ha hp
  have hb := bval_pos ha hp
  have hL := Lb_pos ha hp
  have hturn := turn_pos ha hp
  have hturn1 := turn_lt_one ha hp
  have hp0 : 0 < a.p := by linarith
  have hα0 : 0 < a.alpha := ha.alpha_pos
  obtain ⟨J, hJ⟩ := exists_J a.N
  have hbij : Function.Bijective (fderiv ℝ (system a Top) z₀) :=
    system_regular (compact_T ha he hTop) hreg₀
  obtain ⟨G, hG_an, hG0, hGl, hGr⟩ := inverse_local (system_analytic z₀) hbij
  rw [hsys₀] at hG_an hG0 hGr
  let γ : ℝ → Z := fun t => G (t, 0)
  have ht_an : AnalyticAt ℝ (fun t : ℝ => (t, (0 : E))) z₀.1 :=
    analyticAt_id.prod analyticAt_const
  have hγ_an : AnalyticAt ℝ γ z₀.1 := hG_an.comp (f := fun t : ℝ => (t, (0 : E))) ht_an
  have hγ0 : γ z₀.1 = z₀ := hG0
  let ev1 : E →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f => f ⟨1, zero_le_one, le_rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => by rw [one_mul]; exact f.norm_coe_le_norm _)
  let β : ℝ → ℝ := fun t => ev1 (γ t).2 - Real.log (Lb a)
  have hγ2_an : AnalyticAt ℝ (fun t => (γ t).2) z₀.1 :=
    ((ContinuousLinearMap.snd ℝ ℝ E).analyticAt _).comp hγ_an
  have hβ_an : AnalyticAt ℝ β z₀.1 :=
    ((ev1.analyticAt _).comp hγ2_an).sub analyticAt_const
  rcases hβ_an.eventually_eq_zero_or_eventually_ne_zero with hflat | hiso
  · -- Flat contact case: contradiction with finiteness of centered ground states
    exfalso
    obtain ⟨δc, Cc, hδc, hCc, hcoer⟩ := l2_coercive_nearby ha hp he hTop hcore
    have hsys_ev : ∀ᶠ t in 𝓝 z₀.1, system a Top (γ t) = (t, 0) :=
      ht_an.continuousAt.tendsto.eventually hGr
    have han_ev : ∀ᶠ t in 𝓝 z₀.1, AnalyticAt ℝ γ t := hγ_an.eventually_analyticAt
    have hnear_ev : ∀ᶠ t in 𝓝 z₀.1, dist (γ t) z₀ < δc := by
      have hcont : Tendsto γ (𝓝 z₀.1) (𝓝 z₀) := by
        simpa only [hγ0] using hγ_an.continuousAt.tendsto
      exact hcont.eventually (Metric.ball_mem_nhds z₀ hδc)
    have hall_ev := hflat.and (hsys_ev.and (han_ev.and hnear_ev))
    obtain ⟨η, hη, hη_prop⟩ := Metric.eventually_nhds_iff.mp hall_ev
    have hIoo_dist : ∀ t ∈ Ioo (z₀.1 - η) (z₀.1 + η), dist t z₀.1 < η := fun t ht => by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hfst : ∀ t ∈ Ioo (z₀.1 - η) (z₀.1 + η), (γ t).1 = t := fun t ht => by
      have hsys_t := (hη_prop (hIoo_dist t ht)).2.1
      exact congrArg Prod.fst hsys_t
    have hpoh_Ioo : ∀ t ∈ Ioo (z₀.1 - η) (z₀.1 + η), pohozaev a (wave a.N (γ t)) = 0 := by
      intro t ht
      obtain ⟨hβt, hsys_t, -, hnear_t⟩ := hη_prop (hIoo_dist t ht)
      have hfst_t := hfst t ht
      have hsys_t' : system a Top (γ t) = ((γ t).1, 0) := by rwa [hfst_t]
      have hw1_t : (γ t).2 ⟨1, zero_le_one, le_rfl⟩ = Real.log (Lb a) := sub_eq_zero.mp hβt
      exact pohozaev_eq_zero_of_contact ha hp he hTop hsys_t' hw1_t hCc (hcoer (γ t) hnear_t)
    have hE_deriv : ∀ t ∈ Ioo (z₀.1 - η) (z₀.1 + η),
        HasDerivAt (fun s => energy a (wave a.N (γ s))) 0 t := by
      intro t ht
      obtain ⟨-, hsys_t, han_t, -⟩ := hη_prop (hIoo_dist t ht)
      have h1_ev : ∀ᶠ s in 𝓝 t, (γ s).1 = s :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun s hs => hfst s hs)
      have h2_an : AnalyticAt ℝ (fun s => (γ s).2) t :=
        ((ContinuousLinearMap.snd ℝ ℝ E).analyticAt _).comp han_t
      have hsys_t' : system a Top (γ t) = ((γ t).1, 0) := by rwa [hfst t ht]
      have hd := hasDerivAt_energy_wave ha hp he hTop hJ h1_ev h2_an.differentiableAt hsys_t'
      rwa [hpoh_Ioo t ht] at hd
    have hE_const : ∀ t ∈ Ioo (z₀.1 - η) (z₀.1 + η),
        energy a (wave a.N (γ t)) = energy a (wave a.N z₀) := by
      intro t ht
      have hz0_in : z₀.1 ∈ Ioo (z₀.1 - η) (z₀.1 + η) := ⟨by linarith, by linarith⟩
      rw [← hγ0]
      exact const_of_hasDerivAt_zero_Ioo hz0_in hE_deriv t ht
    have hground_Ioo : ∀ t ∈ Ioo (z₀.1 - η) (z₀.1 + η),
        Spectral079.Compact.Ground a (wave a.N (γ t)) := by
      intro t ht
      obtain ⟨-, hsys_t, -, -⟩ := hη_prop (hIoo_dist t ht)
      have hsys_t' : system a Top (γ t) = ((γ t).1, 0) := by rwa [hfst t ht]
      have hadm : AdmissibleFunction a (wave a.N (γ t)) :=
        ⟨(wave_env (γ t)).mem _, (wave_env (γ t)).mem _⟩
      have hne : NonzeroAE (wave a.N (γ t)) := by
        intro hzero
        have : NeZero a.N := ⟨by have := ha.1; omega⟩
        have hpos : (volume (ball (0 : Space a.N) (Real.exp (γ t).1))) ≠ 0 :=
          (measure_ball_pos volume 0 (Real.exp_pos _)).ne'
        obtain ⟨x, hx, hx0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
          (ae_restrict_of_ae hzero)
        have hlt : 0 < wave a.N (γ t) x := (wave_occ (γ t) x).mpr (mem_ball_zero_iff.mp hx)
        exact hlt.ne' hx0
      have hsol : IsSolution a (wave a.N (γ t)) :=
        ⟨hadm, Eventually.of_forall (wave_nonneg (γ t)), hne, (wave_law ha he hTop (γ t)).mpr hsys_t'⟩
      have hcomp : IsPohozaevCompetitor a (wave a.N (γ t)) := ⟨hadm, hne, hpoh_Ioo t ht⟩
      have hgs : IsGroundState a (wave a.N (γ t)) :=
        ⟨ha, hsol, hcomp, fun w hw => by rw [hE_const t ht]; exact hz₀.minimizes w hw⟩
      exact ⟨hgs, centered hgs⟩
    obtain ⟨F, -, hFcov⟩ := (tf079Part01_extract ha hα2 hp hq).1
    have hex : ∀ t : Ioo (z₀.1 - η) (z₀.1 + η),
        ∃ w : F, wave a.N (γ t.1) =ᵐ[volume] w.1 := fun t => by
      obtain ⟨w, hw, heq⟩ := hFcov (wave a.N (γ t.1)) (hground_Ioo t.1 t.2)
      exact ⟨⟨w, hw⟩, heq⟩
    choose φ hφ using hex
    have : Infinite (Ioo (z₀.1 - η) (z₀.1 + η)) :=
      (Set.Ioo_infinite (by linarith : z₀.1 - η < z₀.1 + η)).to_subtype
    obtain ⟨t₁, t₂, hne_t, heq_φ⟩ := Finite.exists_ne_map_eq_of_infinite φ
    have hae_eq : wave a.N (γ t₁.1) =ᵐ[volume] wave a.N (γ t₂.1) :=
      (hφ t₁).trans (heq_φ ▸ (hφ t₂).symm)
    have hocc_eq : ∀ᵐ x : Space a.N ∂volume,
        ‖x‖ < Real.exp (γ t₁.1).1 ↔ ‖x‖ < Real.exp (γ t₂.1).1 := by
      filter_upwards [hae_eq] with x hx
      rw [← wave_occ (γ t₁.1) x, ← wave_occ (γ t₂.1) x, hx]
    have hR_eq := radius_unique ha.1 (Real.exp_pos _) (Real.exp_pos _) hocc_eq
    have ht_eq : t₁.1 = t₂.1 := by
      rw [hfst t₁.1 t₁.2, hfst t₂.1 t₂.2] at hR_eq
      exact Real.exp_injective hR_eq
    exact hne_t (Subtype.ext ht_eq)
  · -- Isolated zero case: pull back contact solutions to γ
    obtain ⟨ε, hε, hε_ne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
    obtain ⟨ρ, hρ, hρ_inv⟩ := Metric.eventually_nhds_iff.mp hGl
    let tmap : ℝ → ℝ := fun c => Real.log (c * bval a / sb a) / a.alpha
    have htmap_Λ : tmap Λ = z₀.1 := by
      dsimp only [tmap, Λ, R]
      have h1 : Real.exp z₀.1 ^ a.alpha * sb a / bval a * bval a / sb a = Real.exp (a.alpha * z₀.1) := by
        rw [exp_rpow]
        have hsb0 : sb a ≠ 0 := hsb.ne'
        have hb0 : bval a ≠ 0 := hb.ne'
        field_simp
      rw [h1, Real.log_exp, mul_div_cancel_left₀ _ hα0.ne']
    have htmap_cont : ContinuousAt tmap Λ := by
      have hΛpos : 0 < Λ * bval a / sb a := by
        have hΛ : 0 < Λ := by dsimp [Λ]; positivity
        positivity
      have h1 : ContinuousAt (fun c : ℝ => c * bval a / sb a) Λ :=
        (continuousAt_id.mul continuousAt_const).div_const (sb a)
      exact (h1.log hΛpos.ne').div_const a.alpha
    let ψ : ℝ → ℝ := fun y => Real.log (sb a * max y (turn a / 2)) / a.p
    have hψ_pos : ∀ y : ℝ, 0 < sb a * max y (turn a / 2) := fun y =>
      mul_pos hsb (lt_of_lt_of_le (half_pos hturn) (le_max_right _ _))
    have hψ_cont : Continuous ψ :=
      ((continuous_const.mul (continuous_id.max continuous_const)).log
        (fun y => (hψ_pos y).ne')).div_const a.p
    let ψC : C(ℝ, ℝ) := ⟨ψ, hψ_cont⟩
    let raySub : C(Segment, UnitBall a.N) :=
      ⟨fun r => ⟨ray e r, ray_closed he r⟩, (ray_cont e).subtype_mk (ray_closed he)⟩
    let res : ContBall a.N → E := fun z => z.comp raySub
    have hres_cont : Continuous res := by
      rw [Metric.continuous_iff]
      intro z₀' ε' hε'
      refine ⟨ε', hε', fun z hz => ?_⟩
      rw [dist_eq_norm] at hz ⊢
      refine lt_of_le_of_lt ?_ hz
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun r =>
        (z - z₀').norm_coe_le_norm (raySub r)
    let wmap : ContBall a.N → E := fun z => ψC.comp (res z)
    have hwmap_cont : Continuous wmap :=
      (ContinuousMap.continuous_postcomp ψC).comp hres_cont
    have hwmap_h : wmap h = z₀.2 := by
      ext r
      change Real.log (sb a * max (h ⟨ray e r, ray_closed he r⟩) (turn a / 2)) / a.p = z₀.2 r
      have hhr : h ⟨ray e r, ray_closed he r⟩ = Real.exp (a.p * z₀.2 r) / sb a := by
        dsimp only [h]
        rw [profileOfLog_apply, coord_ray he]
      have hge1 : 1 ≤ h ⟨ray e r, ray_closed he r⟩ := by
        rw [hhr, one_le_div hsb, ← exp_rpow]
        exact Real.rpow_le_rpow hL.le (wave_floor hp hz₀ r) hp0.le
      have hmax : max (h ⟨ray e r, ray_closed he r⟩) (turn a / 2) = h ⟨ray e r, ray_closed he r⟩ :=
        max_eq_left (by linarith)
      rw [hmax, hhr, mul_div_cancel₀ _ hsb.ne', Real.log_exp, mul_div_cancel_left₀ _ hp0.ne']
    obtain ⟨δ₁, hδ₁, ht_close⟩ := Metric.continuousAt_iff.mp htmap_cont (min ε ρ) (lt_min hε hρ)
    obtain ⟨δ₂, hδ₂, hw_close⟩ := Metric.continuousAt_iff.mp hwmap_cont.continuousAt ρ hρ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c z hc_dist hz_dist hcon => ?_⟩
    have hc1 : dist c Λ < δ₁ := (Real.dist_eq c Λ).symm ▸ hc_dist.trans_le (min_le_left _ _)
    have hz2 : dist z h < δ₂ := hz_dist.trans_le (min_le_right _ _)
    have ht_lt : dist (tmap c) z₀.1 < min ε ρ := htmap_Λ ▸ ht_close hc1
    have hw_lt : dist (wmap z) z₀.2 < ρ := hwmap_h ▸ hw_close hz2
    let ζ : Z := (tmap c, wmap z)
    have hζ_dist : dist ζ z₀ < ρ := by
      rw [Prod.dist_eq]
      exact max_lt (ht_lt.trans_le (min_le_right _ _)) hw_lt
    -- Reconstruct z from wmap z
    have hz_eq_prof : z = profileOfLog a (wmap z) := by
      ext x
      have hrad : z x = z ⟨ray e (coord x.val), ray_closed he (coord x.val)⟩ := by
        apply hcon.1
        rw [ray_norm he]
        have hx : ‖x.val‖ ≤ 1 := by simpa [dist_zero_right] using mem_closedBall.mp x.property
        exact (min_eq_left hx).symm
      rw [profileOfLog_apply, hrad]
      let xr : UnitBall a.N := ⟨ray e (coord x.val), ray_closed he (coord x.val)⟩
      have hgt : turn a / 2 < z xr := by linarith [(hcon.2.2.1 xr).1]
      have hw_val : wmap z (coord x.val) = Real.log (sb a * z xr) / a.p := by
        change Real.log (sb a * max (z xr) (turn a / 2)) / a.p = _
        rw [max_eq_left hgt.le]
      rw [hw_val, mul_div_cancel₀ _ hp0.ne',
        Real.exp_log (mul_pos hsb ((half_pos hturn).trans hgt)),
        mul_div_cancel_left₀ _ hsb.ne']
    -- Check system a Top ζ = (ζ.1, 0)
    have hsys_ζ : system a Top ζ = (ζ.1, 0) := by
      refine Prod.ext rfl ?_
      ext r
      change scalar a (wmap z) r - Real.exp (a.alpha * tmap c) * Top (expo a.p (wmap z)) r = 0
      rw [sub_eq_zero]
      let xr : UnitBall a.N := ⟨ray e r, ray_closed he r⟩
      have hcxr : coord xr.val = r := coord_ray he r
      have heq_x := (hcon.2.2.1 xr).2
      have hzx : z xr = (Real.exp (wmap z r)) ^ a.p / sb a := by
        calc z xr = profileOfLog a (wmap z) xr := congrArg (fun u : ContBall a.N => u xr) hz_eq_prof
          _ = Real.exp (a.p * wmap z (coord xr.val)) / sb a := profileOfLog_apply a (wmap z) xr
          _ = (Real.exp (wmap z r)) ^ a.p / sb a := by rw [hcxr, exp_rpow]
      have hF : Ffun a (z xr) = scalar a (wmap z) r / bval a := by
        rw [hzx, Ffun_of_pow ha hp (Real.exp_pos _)]
        congr 1
        change (Real.exp (wmap z r)) ^ (2 - a.p) + (Real.exp (wmap z r)) ^ (a.q - a.p) =
          expo (2 - a.p) (wmap z) r + expo (a.q - a.p) (wmap z) r
        rw [expo_apply, expo_apply, exp_rpow, exp_rpow]
      have hop : opfun a z xr = (1 / sb a) * Top (expo a.p (wmap z)) r := by
        have h1 := opfun_eq_T ha he hTop ((1 / sb a) • expo a.p (wmap z)) z
          (fun y => congrArg (fun u : ContBall a.N => u y) hz_eq_prof) xr
        rw [h1, hcxr, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      have hexp_t : Real.exp (a.alpha * tmap c) = c * bval a / sb a := by
        dsimp only [tmap]
        rw [mul_div_cancel₀ _ hα0.ne', Real.exp_log (div_pos (mul_pos hcon.2.1 hb) hsb)]
      rw [hF, hop] at heq_x
      rw [hexp_t]
      have hb0 : bval a ≠ 0 := hb.ne'
      have hsb0 : sb a ≠ 0 := hsb.ne'
      have hmul := congrArg (fun u => bval a * u) heq_x
      rw [mul_div_cancel₀ _ hb0] at hmul
      rw [hmul]
      field_simp
    -- Check boundary value wmap z 1 = log (Lb a)
    have hw1_ζ : wmap z ⟨1, zero_le_one, le_rfl⟩ = Real.log (Lb a) := by
      let x1 : UnitBall a.N := ⟨ray e ⟨1, zero_le_one, le_rfl⟩, ray_closed he _⟩
      have hx1_norm : ‖x1.val‖ = 1 := ray_norm he ⟨1, zero_le_one, le_rfl⟩
      have hz1 : z x1 = 1 := hcon.2.2.2 x1 hx1_norm
      change Real.log (sb a * max (z x1) (turn a / 2)) / a.p = Real.log (Lb a)
      rw [hz1, max_eq_left (by linarith : turn a / 2 ≤ 1), mul_one]
      unfold sb
      rw [Real.log_rpow hL, mul_div_cancel_left₀ _ hp0.ne']
    -- Pull back via local inverse G
    have hγ_ζ : γ (tmap c) = ζ := by
      dsimp only [γ]
      have h1 : G (system a Top ζ) = ζ := hρ_inv hζ_dist
      rwa [hsys_ζ] at h1
    have hβ_zero : β (tmap c) = 0 := by
      dsimp only [β, ev1]
      change (γ (tmap c)).2 ⟨1, zero_le_one, le_rfl⟩ - Real.log (Lb a) = 0
      rw [hγ_ζ]
      exact sub_eq_zero.mpr hw1_ζ
    have ht_eq : tmap c = z₀.1 := by
      by_contra hne
      exact hε_ne (ht_lt.trans_le (min_le_left _ _)) hne hβ_zero
    have hc_eq : c = Λ := by
      have h1 : Real.exp (a.alpha * tmap c) = Real.exp (a.alpha * z₀.1) := by rw [ht_eq]
      have hL1 : Real.exp (a.alpha * tmap c) = c * bval a / sb a := by
        dsimp only [tmap]
        rw [mul_div_cancel₀ _ hα0.ne', Real.exp_log (div_pos (mul_pos hcon.2.1 hb) hsb)]
      have hR1 : Real.exp (a.alpha * z₀.1) = Λ * bval a / sb a := by
        dsimp only [Λ, R]
        rw [← exp_rpow]
        have hsb0 : sb a ≠ 0 := hsb.ne'
        have hb0 : bval a ≠ 0 := hb.ne'
        field_simp
      rw [hL1, hR1] at h1
      have h2 := congrArg (fun u => u * sb a / bval a) h1
      have hsb0 : sb a ≠ 0 := hsb.ne'
      have hb0 : bval a ≠ 0 := hb.ne'
      have h2' : c * bval a / sb a * sb a / bval a = c := by field_simp
      have h2'' : Λ * bval a / sb a * sb a / bval a = Λ := by field_simp
      rwa [h2', h2''] at h2
    have hz_eq : z = h := by
      have hζ0 : ζ = z₀ := by rw [← hγ_ζ, ht_eq, hγ0]
      have hw_eq : wmap z = z₀.2 := congrArg Prod.snd hζ0
      rw [hz_eq_prof, hw_eq]
    exact ⟨hc_eq, hz_eq⟩

end Isolation

end Tf079Part02

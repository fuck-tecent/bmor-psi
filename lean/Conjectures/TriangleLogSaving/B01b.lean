import Mathlib

open MeasureTheory Complex Set
open scoped Real

private noncomputable def cp (s : ℂ) (x : ℝ) := Complex.exp (s * Real.log x)

private lemma cpEq {x : ℝ} (hx : 0 < x) (z : ℂ) : cp z x = (x:ℂ)^z := by
  rw [cp, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le, mul_comm]


private lemma shiftLog (s : ℂ) :
    (∫ x in Ioi (2:ℝ), Complex.exp (-s * (Real.log x:ℂ)) / (Real.log x:ℂ)) =
      ∫ u in Ioi (1:ℝ), Complex.exp (-(s - 1) * (Real.log 2:ℂ) * (u:ℂ)) / (u:ℂ) := by
  let L := Real.log 2
  let a := fun u : ℝ => Real.exp (L*u)
  have lp : 0 < L := Real.log_pos (by norm_num)
  have h1 : a 1 = 2 := by unfold a L; rw [mul_one, Real.exp_log (by norm_num)]
  have hm : StrictMono a := fun x y h => Real.exp_strictMono (mul_lt_mul_of_pos_left h lp)
  have hi : a '' Ioi 1 = Ioi 2 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (show 2 < a y from h1 ▸ hm (show 1 < y from hy))
    · intro hx
      have xp : 0 < x := lt_trans (by norm_num : (0:ℝ) < 2) hx
      refine ⟨Real.log x / L, Set.mem_Ioi.mpr ((lt_div_iff₀ lp).mpr ?_), ?_⟩
      · rw [one_mul]
        exact Real.log_lt_log (by norm_num) hx
      · unfold a
        rw [mul_div_cancel₀ _ lp.ne', Real.exp_log xp]
  have hd (u : ℝ) : HasDerivAt a (a u * L) u := by
    simpa [a] using ((hasDerivAt_id' u).const_mul L).exp
  rw [← hi, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun u _ => (hd u).hasDerivWithinAt) (hm.monotone.monotoneOn _)]
  apply integral_congr_ae
  filter_upwards with u
  have he : -(s-1)*(Real.log 2:ℂ)*u = ((L*u:ℝ):ℂ) + -s*((L*u:ℝ):ℂ) := by
    rw [ofReal_mul]
    unfold L
    ring
  have hh := Complex.ofReal_ne_zero.mpr lp.ne'
  rw [Complex.real_smul, he, Complex.exp_add, ← ofReal_exp, show Real.log (a u) = L*u
    by unfold a; rw [Real.log_exp], ofReal_mul, ofReal_mul]
  change (a u:ℂ) * L * _ = (a u:ℂ) * _ / _
  rw [mul_div_assoc', mul_comm (a u:ℂ), mul_assoc, mul_div_mul_left _ _ hh]

private noncomputable def oscTerm (γ t : ℝ) := 2 * t^(-1/2:ℝ) * Real.cos (γ * Real.log t)

private lemma oscTermInt (γ a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let s := (1 / 2 : ℂ) + I * (γ:ℂ)
    IntervalIntegrable (oscTerm γ) volume a b ∧
    (∫ t in a..b, oscTerm γ t) = 2 * ((cp s b - cp s a) / s).re := by
  intro s
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := ha.trans_le ht.1
  have hct : ContinuousOn (cp (s-1)) (Icc a b) := by
    have hl : ContinuousOn Real.log (Icc a b) := continuousOn_id.log (fun t ht => (hpos t ht).ne')
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hl)).cexp
  have he (t : ℝ) (ht : t ∈ Icc a b) : oscTerm γ t = 2 * (cp (s-1) t).re := by
    unfold oscTerm cp
    rw [Complex.exp_re, Real.rpow_def_of_pos (hpos t ht)]
    have hr : ((s-1)*Real.log t).re = Real.log t * (-1/2) := by
      unfold s
      norm_num [Complex.mul_re]
      ring
    have hi : ((s-1)*Real.log t).im = γ * Real.log t := by
      unfold s
      norm_num [Complex.mul_im]
    rw [hr, hi, mul_assoc]
  have hc : ContinuousOn (oscTerm γ) (Icc a b) :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hct)).congr he
  refine ⟨hc.intervalIntegrable_of_Icc hab, ?_⟩
  have hi : IntegrableOn (cp (s-1)) (Ioc a b) :=
    (hct.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hx : (∫ t in a..b, cp (s-1) t) = (cp s b - cp s a) / s := by
    have hn : -1 < (s-1).re := by unfold s; norm_num
    have ht := integral_cpow (a := a) (b := b) (r := s-1) (Or.inl hn)
    rw [sub_add_cancel] at ht
    rw [cpEq (ha.trans_le hab), cpEq ha, ← ht]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun t ht => cpEq (hpos t ht) _
  rw [← hx, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hre : (∫ t in Ioc a b, (cp (s-1) t).re) = (∫ t in Ioc a b, cp (s-1) t).re :=
    integral_re hi
  rw [← hre, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => he t (Ioc_subset_Icc_self ht))

theorem Conjectures.TriangleLogSaving.B01b : (∀ (x0 : ℝ) (M : ℕ) (γ : Fin M → ℝ),
  2 ≤ x0 →
  let f : ℝ → ℝ := fun t =>
    if t < x0 then 1
    else 1 - 2 * Real.rpow t (-1 / 2 : ℝ) *
      ∑ k : Fin M, Real.cos (γ k * Real.log t)
  let psi : ℝ → ℝ := fun x => ∫ t in (2 : ℝ)..x, f t
  (∀ x : ℝ, 2 ≤ x → x ≤ x0 → psi x = x - 2) ∧
  (∀ x : ℝ, x0 ≤ x →
    psi x = x - 2 -
      ∑ k : Fin M, 2 *
        ((Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ k : ℂ)) * (Real.log x : ℂ)) -
          Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ k : ℂ)) * (Real.log x0 : ℂ))) /
         ((1 / 2 : ℂ) + Complex.I * (γ k : ℂ))).re) ∧
  (∀ s : ℂ, 1 < s.re →
    (∫ x in Set.Ioi (2 : ℝ), Complex.exp (-s * (Real.log x : ℂ)) / (Real.log x : ℂ)) =
      ∫ u in Set.Ioi (1 : ℝ), Complex.exp (-(s - 1) * (Real.log 2 : ℂ) * (u : ℂ)) / (u : ℂ))) := by
  intro a M γ ha f ψ
  have hp : 0 < a := by linarith
  have low (x : ℝ) (hx : 2 ≤ x) (hu : x ≤ a) :
      IntervalIntegrable f volume 2 x ∧ ψ x = x - 2 := by
    have he : f =ᵐ[volume.restrict (uIoc 2 x)] fun _ => (1:ℝ) := by
      rw [uIoc_of_le hx]
      have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with t ht ht'
      exact ite_eq_left (lt_of_le_of_ne (ht.2.trans hu) ht')
    refine ⟨intervalIntegrable_const.congr_ae he.symm, ?_⟩
    unfold ψ
    rw [intervalIntegral.integral_of_le hx, integral_congr_ae
      (show f =ᵐ[volume.restrict (Ioc 2 x)] fun _ => (1:ℝ) by rwa [uIoc_of_le hx] at he),
      setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hx),
      smul_eq_mul, mul_one]
  refine ⟨fun x hx hx' => (low x hx hx').2, ?_, fun s _ => shiftLog s⟩
  intro x hx
  let F := fun t => ∑ j, oscTerm (γ j) t
  have hi (j : Fin M) : IntervalIntegrable (oscTerm (γ j)) volume a x :=
    (oscTermInt _ _ _ hp hx).1
  have hs : IntervalIntegrable F volume a x := by
    have hF : F = ∑ j, oscTerm (γ j) := by funext t; rw [Finset.sum_apply]
    rw [hF]
    exact IntervalIntegrable.sum Finset.univ (fun j _ => hi j)
  have hz : EqOn f (fun t => 1 - F t) (uIcc a x) := by
    rw [uIcc_of_le hx]
    intro t ht
    unfold f F oscTerm
    rw [ite_eq_right (not_lt.mpr ht.1), Finset.mul_sum]
    rfl
  have hsub : IntervalIntegrable (fun t => 1 - F t) volume a x :=
    intervalIntegrable_const.sub hs
  have h0 := (low a ha le_rfl)
  unfold ψ at *
  rw [← intervalIntegral.integral_add_adjacent_intervals h0.1
    (IntervalIntegrable.congr (hz.mono uIoc_subset_uIcc).symm hsub), h0.2,
    intervalIntegral.integral_congr hz, intervalIntegral.integral_sub intervalIntegrable_const hs,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  unfold F
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j), ← add_sub_assoc,
    show a - 2 + (x-a) = x - 2 by ring]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (oscTermInt (γ j) a x hp hx).2)

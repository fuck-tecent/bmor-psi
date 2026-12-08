import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Ramification

open scoped BigOperators Topology
open MeasureTheory Filter Set Finset Polynomial DualSmale GoldbachFirsthit

namespace GoldbachGrunsky
noncomputable section

/-! ### Effective large-degree estimates for the middle band -/

/-- On the middle band the marked height has an absolute lower bound. -/
private theorem middle_mark {r X : ℝ} (hr : 0 < r) (hr2 : r^2 ≤ 19/20)
    (hX : comparisonJReal (ratPosLowerT r) (ratPosW r) ≤ X) : 1/64 < X := by
  let s := ratPosS r
  let w := ratPosW r
  let t := ratPosLowerT r
  have hs : 5/8 ≤ s := by dsimp [s,ratPosS,ratPosA]; linarith
  have hr1 : r < 39/40 := by nlinarith
  have ht : 0 ≤ t := by change 0 ≤ s-1/2; linarith
  have hgap : 1/64 < w-t := by
    change 1/64 < s/r-1/2-(s-1/2)
    rw [show s/r-1/2-(s-1/2) = (s*(1-r))/r by field_simp; ring, lt_div_iff₀ hr]
    nlinarith [mul_nonneg (show 0 ≤ s-5/8 by linarith) (show 0 ≤ 1-r by linarith)]
  have hw : 0 < w+1/3 := by linarith
  have hJ : w-t ≤ comparisonJReal t w := by
    unfold comparisonJReal
    have hh : t*(t+1/3) ≤ t*(w+1/3) := mul_le_mul_of_nonneg_left (by linarith) ht
    linarith [(div_le_iff₀ hw).mpr hh]
  exact (hgap.trans_le hJ).trans_le hX

/-- A critical point in a middle layer under the negation of the frozen 11/20
conclusion forces the corresponding Schwarz–Pick disk coordinate to the boundary. -/
theorem effective_critical_collar {n : ℕ} (ζ : Fin n → ℂ) (j : Fin n)
    (hbad : ‖criticalQuotient n (fun l => ζ j/ζ l)‖ ≤ 11/20)
    {v z : ℂ} {r X x : ℝ} (hv : 0 < ‖v‖) (hr : 0 < r)
    (hlo : 1/20 ≤ r^2) (hhi : r^2 ≤ 19/20)
    (hlevel : r^2*‖v‖ < ‖(criticalPolynomial ζ).eval (ζ j)‖)
    (hX : comparisonJReal (ratPosLowerT r) (ratPosW r) ≤ X)
    (hx : 0 ≤ x)
    (hkernel : 2*x / ((n+1:ℕ)*(ratPosS r)^2) ≤ ‖v‖^2/‖ζ j‖^2)
    (hz : ‖z‖ < 1) (hsp : |X-x|/(X+x) ≤ ‖z‖) :
    1-‖z‖^2 ≤ 15488/((n+1:ℕ):ℝ) := by
  let d : ℝ := (n+1:ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hX' := middle_mark hr hhi hX
  have hnum := (mul_le_mul_of_nonneg_right hlo hv.le).trans_lt hlevel
  rw [criticalPolynomial_eval_quotient,norm_mul,norm_div,Complex.norm_natCast] at hnum
  change 1/20*‖v‖ < ‖ζ j‖/d*_ at hnum
  have hrad : d*‖v‖ < 11*‖ζ j‖ := by
    have H := hnum.trans_le (mul_le_mul_of_nonneg_left hbad (div_nonneg (norm_nonneg _) hd.le))
    have hh := (mul_lt_mul_iff_of_pos_right hd).mpr H
    field_simp [hd.ne'] at hh
    linarith
  have hj : 0 < ‖ζ j‖ := by nlinarith [mul_pos hd hv]
  have hratio : ‖v‖/‖ζ j‖ ≤ 11/d := by
    apply (div_le_div_iff₀ hj hd).mpr
    linarith
  have hs : 0 < ratPosS r := by unfold ratPosS ratPosA; linarith
  have hs1 : ratPosS r ≤ 1 := by unfold ratPosS ratPosA; nlinarith [sq_nonneg r]
  have hss : (ratPosS r)^2 ≤ 1 := by nlinarith
  change 2*x/(d*(ratPosS r)^2) ≤ _ at hkernel
  rw [← div_pow] at hkernel
  have HK := hkernel.trans ((sq_le_sq₀ (div_nonneg hv.le hj.le) (by positivity)).mpr hratio)
  have HT := (div_le_iff₀ (by positivity : 0 < d*(ratPosS r)^2)).mp HK
  have Hx : 2*x*d ≤ 121 := by
    have he : (11/d)^2 * (d*(ratPosS r)^2) = 121*(ratPosS r)^2/d := by field_simp; ring
    rw [he] at HT
    linarith [(le_div_iff₀ hd).mp HT]
  have hsP := (div_le_iff₀ (show 0 < X+x by linarith)).mp hsp
  have H := (le_abs_self (X-x)).trans hsP
  have hlin : (1-‖z‖)*X ≤ 2*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.le) hx]
  have hsmall := mul_le_mul_of_nonneg_left (le_of_lt hX') (sub_nonneg.mpr hz.le)
  have hgap : (1-‖z‖)*d ≤ 7744 := by
    have HH := mul_le_mul_of_nonneg_right (hsmall.trans hlin) hd.le
    linarith
  change _ ≤ 15488/d
  apply (le_div_iff₀ hd).mpr
  nlinarith [mul_nonneg (sq_nonneg (1-‖z‖)) hd.le]

private theorem factor_norm_symm (a z : ℂ) : ‖diskFactor a z‖ = ‖diskFactor z a‖ := by
  have hd : ‖1-star a*z‖ = ‖1-star z*a‖ := by
    calc
      _ = ‖star (1-star a*z)‖ := (norm_star _).symm
      _ = _ := by simp [mul_comm]
  simp only [diskFactor,norm_div,hd,norm_sub_rev z a]

/-- The distortion of the boundary deficit of one critical factor. -/
private theorem factor_deficit {z a : ℂ} (hz : ‖z‖<1) (ha : ‖a‖<1) :
    1-‖diskFactor a z‖^2 ≤ (1-‖a‖^2)*((1+‖z‖)/(1-‖z‖)) := by
  have hp : 0 < 1-‖z‖ := sub_pos.mpr hz
  have hh := norm_sub_norm_le (1:ℂ) (star a*z)
  rw [norm_one,norm_mul,norm_star] at hh
  have hden : 1-‖z‖ ≤ ‖1-star a*z‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (norm_nonneg z)]
  have hd := hp.trans_le hden
  have hid : ‖1-star a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) :=
    (diskFactor_sq_identity a z).trans (mul_comm _ _)
  rw [diskFactor,norm_div,div_pow,one_sub_div (sq_pos_of_pos hd).ne',hid,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith [norm_nonneg a])
  calc
    _ ≤ (1-‖z‖^2)/(1-‖z‖)^2 := div_le_div_of_nonneg_left (by nlinarith [norm_nonneg z])
      (sq_pos_of_pos hp) ((sq_le_sq₀ hp.le hd.le).mpr hden)
    _ = _ := by field_simp; ring

/-- Moving the center anywhere in the indicated disk preserves the zero-free
margin needed by the sixth-power curvature comparison. -/
theorem effective_recenter {z a : ℂ} {d : ℝ} (hd : (10:ℝ)^75 ≤ d)
    (hz : ‖z‖ < 1) (ha : ‖a‖ ≤ 189999/190001) (hcol : 1-‖z‖^2 ≤ 15488/d) :
    1-‖(z-a)/(1-star a*z)‖^2 < 1/(10:ℝ)^65 := by
  change 1-‖diskFactor a z‖^2 < _
  rw [factor_norm_symm a z]
  have H := factor_deficit (show ‖a‖<1 by linarith) hz
  have hA : (1+‖a‖)/(1-‖a‖) ≤ 190000 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hd0 : 0 < d := by linarith
  refine (H.trans (mul_le_mul hcol hA (div_nonneg (by positivity) (by linarith)) (by positivity))).trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ hd0]
  norm_num at hd ⊢
  linarith

/-- The rational recentering disk contains the entire hyperbolic ball of radius twelve. -/
theorem effective_radius_twelve {a : ℂ} (ha : ‖a‖ < 1)
    (hdist : Real.log ((1+‖a‖)/(1-‖a‖)) ≤ 12) : ‖a‖ ≤ 189999/190001 := by
  have ha0 : 0 < 1-‖a‖ := sub_pos.mpr ha
  have he : Real.exp 12 < 190000 := by
    have he1 : Real.exp 1 < 11/4 := Real.exp_one_lt_d9.trans (by norm_num)
    have he12 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide : (12:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at he12
    norm_num at he12
    linarith
  have H := ((Real.log_le_iff_le_exp (div_pos (by positivity) ha0)).mp hdist).trans_lt he
  linarith [(div_lt_iff₀ ha0).mp H]

private theorem scaled_critical_gradient {m : ℕ} (a : Fin m → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    {δ : ℝ} (hδ : 0<δ) (hcol : ∀ i, 1-‖a i‖^2 ≤ δ/100000) {z : ℂ} (hz : ‖z‖<1)
    (hinner : δ ≤ 1-‖z‖^2) :
    let C := fun w : ℂ => ∏ i, (w-a i)/(1-star (a i)*w)
    ((1-‖z‖^2)*‖logDeriv C z‖)^2 ≤ (1+4/100000)*(2*(-Real.log ‖C z‖))^2 := by
  intro C
  let f := fun i => diskFactor (a i)
  have hn : 0 ≤ 1-‖z‖^2 := by nlinarith
  have Hratio : (1+‖z‖)/(1-‖z‖) ≤ 4/δ := by
    have he : (1+‖z‖)/(1-‖z‖) = (1+‖z‖)^2/(1-‖z‖^2) := by field_simp [show 1-‖z‖^2 ≠ 0 by linarith, (sub_pos.mpr hz).ne']; ring
    rw [he]; exact div_le_div₀ (by norm_num) (by nlinarith [norm_nonneg z]) hδ hinner
  have hbound (i) : 99997/100000 ≤ ‖f i z‖ := by
    have H := (factor_deficit hz (ha i)).trans (mul_le_mul (hcol i) Hratio
      (div_nonneg (by positivity) (sub_nonneg.mpr hz.le)) (by positivity))
    change 1-‖f i z‖^2 ≤ _ at H
    rw [show δ/100000*(4/δ) = 4/100000 by field_simp] at H
    nlinarith [norm_nonneg (f i z)]
  have hd (i) := diskFactor_metric (ha i) hz
  have h0 (i) : f i z ≠ 0 := norm_pos_iff.mp (by linarith [hbound i])
  have h1 (i) : (1-‖z‖^2)*‖logDeriv (f i) z‖ ≤ (2*(60001/60000))*(-Real.log ‖f i z‖) := by
    have ht := norm_pos_iff.mpr (h0 i)
    have hlog := Real.log_le_sub_one_of_pos ht
    have hpos : 0 ≤ -Real.log ‖f i z‖ := neg_nonneg.mpr (Real.log_nonpos ht.le (hd i).2.1.le)
    rw [logDeriv_apply,norm_div,← mul_div_assoc, (show (1-‖z‖^2)*‖deriv (f i) z‖ = _ from (hd i).2.2),
      div_le_iff₀ ht]
    have H := mul_le_mul_of_nonneg_right (show 1-‖f i z‖ ≤ -Real.log ‖f i z‖ by linarith)
      (show 0 ≤ 1+‖f i z‖ by positivity)
    have K := mul_le_mul_of_nonneg_left (show 1+‖f i z‖ ≤ 2*(60001/60000)*‖f i z‖ by linarith [hbound i]) hpos
    nlinarith
  have HD : logDeriv C z = ∑ i, logDeriv (f i) z :=
    logDeriv_fun_prod (f := f) (fun i _ => h0 i) (fun i _ => (hd i).1)
  have HL : -Real.log ‖C z‖ = ∑ i, -Real.log ‖f i z‖ := by
    change -Real.log ‖∏ i, f i z‖ = _
    rw [norm_prod,Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (h0 i)),sum_neg_distrib]
  have Hu : 0 ≤ -Real.log ‖C z‖ := HL ▸ sum_nonneg fun i _ =>
    neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hd i).2.1.le)
  have H : (1-‖z‖^2)*‖logDeriv C z‖ ≤ (2*(60001/60000))*(-Real.log ‖C z‖) := by
    rw [HD,HL,mul_sum]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn).trans
      (by rw [mul_sum]; exact sum_le_sum fun i _ => h1 i)
  have H2 := (sq_le_sq₀ (mul_nonneg hn (norm_nonneg _)) (mul_nonneg (by norm_num) Hu)).mpr H
  nlinarith [sq_nonneg (-Real.log ‖C z‖)]

/-- For a critical product with all zeros in the outer collar, summing the
logarithmic derivatives of its factors gives the gradient bound on the inner disk. -/
theorem effective_critical_gradient {m : ℕ} (a : Fin m → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (hcol : ∀ i, 1-‖a i‖^2 ≤ 1/(10:ℝ)^65) {z : ℂ} (hz : ‖z‖<1)
    (hinner : 1/(10:ℝ)^60 ≤ 1-‖z‖^2) :
    let C := fun w : ℂ => ∏ i, (w-a i)/(1-star (a i)*w)
    ((1-‖z‖^2)*‖logDeriv C z‖)^2 ≤ (1+4/100000)*(2*(-Real.log ‖C z‖))^2 := by
  exact scaled_critical_gradient a ha (δ:=1/(10:ℝ)^60) (by norm_num)
    (fun i => (hcol i).trans (by norm_num)) hz hinner

/-- Growth of the logarithmic potential in the recentering disk. Each summand is
estimated directly by the distortion of one disk factor. -/
theorem effective_critical_growth {m : ℕ} (a : Fin m → ℂ) (ha : ∀ i, ‖a i‖ < 1)
    (hcol : ∀ i, 1-‖a i‖^2 ≤ 1/(10:ℝ)^65) {z : ℂ} (hz : ‖z‖ < 1)
    (hE : (1+‖z‖)/(1-‖z‖) ≤ 190000) :
    let C := fun w : ℂ => ∏ i, (w-a i)/(1-star (a i)*w)
    (-Real.log ‖C z‖) ≤ ((1+‖z‖)/(1-‖z‖))/(9999/10000)*(-Real.log ‖C 0‖) := by
  intro C
  let E := (1+‖z‖)/(1-‖z‖)
  have he : 0 ≤ E := div_nonneg (by positivity) (sub_nonneg.mpr hz.le)
  let t := fun i => ‖diskFactor (a i) z‖
  have hD (i) : 1-(t i)^2 ≤ (1-‖a i‖^2)*E := factor_deficit hz (ha i)
  have ht (i) : 9999/10000 ≤ t i^2 := by
    have H := (hD i).trans (mul_le_mul (hcol i) hE he (by positivity))
    linarith
  have ht0 (i) : 0 < t i := by
    have H := ht i
    nlinarith [show 0 ≤ t i from norm_nonneg _]
  have ha0 (i) : 0 < ‖a i‖ := by
    have H := hcol i
    nlinarith [norm_nonneg (a i)]
  have hs (i) : -Real.log (t i) ≤ (E/(9999/10000))*(-Real.log ‖a i‖) := by
    have H := Real.one_sub_inv_le_log_of_pos (sq_pos_of_pos (ht0 i))
    rw [Real.log_pow] at H
    have H' := mul_le_mul_of_nonneg_right H (sq_nonneg (t i))
    rw [sub_mul,inv_mul_cancel₀ (sq_pos_of_pos (ht0 i)).ne',one_mul] at H'
    have HL := Real.log_le_sub_one_of_pos (sq_pos_of_pos (ha0 i))
    rw [Real.log_pow] at HL
    norm_num at H' HL
    have HX := mul_le_mul_of_nonneg_right (show 1-‖a i‖^2 ≤ 2*(-Real.log ‖a i‖) by linarith) he
    have HP := neg_nonneg.mpr (Real.log_nonpos (ht0 i).le (diskFactor_metric (ha i) hz).2.1.le)
    have HH := mul_le_mul_of_nonneg_left (ht i) HP
    nlinarith only [hD i,H',HH,HX]
  have hzero : ‖C 0‖ = ∏ i, ‖a i‖ := by simp [C,norm_prod]
  change -Real.log ‖∏ i, diskFactor (a i) z‖ ≤ (E/(9999/10000)) * (-Real.log ‖C 0‖)
  rw [norm_prod,Real.log_prod (fun i _ => (ht0 i).ne'),hzero,Real.log_prod (fun i _ => (ha0 i).ne'),
    ← sum_neg_distrib,← sum_neg_distrib,mul_sum]
  exact sum_le_sum fun i _ => hs i

/-- The arithmetic part of the sixth-power curvature comparison. If the local
density ratio y is at most one, the reaction term controls 1-y^(-6). -/
theorem sixth_power_reaction {Y y : ℝ} (hY : 0 ≤ Y) (hy : 0 < y) (hy1 : y ≤ 1) :
    6/y^6*(y^2*Y^(19/20:ℝ) - (1/20 + 19/20*Y) + 1/25000)
      ≤ (149/500)*(1-1/y^6)+6/25000 := by
  have hAM := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : 0 ≤ (19/20:ℝ)) (by norm_num : 0 ≤ (1/20:ℝ)) hY
    (show 0 ≤ y^(40:ℕ) by positivity) (by norm_num)
  have Hpow : (y^(40:ℕ))^(1/20:ℝ) = y^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  rw [Hpow] at hAM
  have h46 : y^40 ≤ y^6 := pow_le_pow_of_le_one hy.le hy1 (by decide)
  have h6 : y^6 ≤ 1 := pow_le_one₀ hy.le hy1
  have H : y^2*Y^(19/20:ℝ) - (1/20+19/20*Y) ≤ -(1/20)*(1-y^6) := by linarith
  field_simp
  nlinarith

open scoped Laplacian in
/-- At an interior local minimum the ordinary planar Laplacian is nonnegative.
This uses the second derivative tests on the real and imaginary lines. -/
private theorem laplacian_at_minimum {F : ℂ → ℝ} {s : Set ℂ} {z : ℂ}
    (hs : IsOpen s) (hz : z ∈ s) (hF : ContDiffOn ℝ 2 F s) (hm : IsLocalMin F z) :
    0 ≤ (Δ F) z := by
  let g := fun w : ℂ => F (z+w)
  let U := (fun w : ℂ => z+w) ⁻¹' s
  have hu : IsOpen U := hs.preimage (continuous_const.add continuous_id)
  have hu0 : (0:ℂ) ∈ U := by simpa [U] using hz
  have hg : ContDiffOn ℝ 2 g U := hF.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun _ h => h)
  have hm0 : IsLocalMin g 0 := by
    have H : IsLocalMin F (z+0) := by simpa using hm
    exact H.comp_continuous (continuous_const.add continuous_id).continuousAt
  have hx (v : ℂ) : 0 ≤ iteratedFDeriv ℝ 2 F z ![v,v] := by
    let L : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight v
    let f := g ∘ L
    have hmL : IsLocalMin g (L 0) := by simpa using hm0
    have hmin : IsLocalMin f 0 := hmL.comp_continuous L.continuous.continuousAt
    have H0 : L 0 ∈ U := by simpa using hu0
    have hc : ContinuousAt f 0 := (hg.continuousOn.continuousAt (hu.mem_nhds H0)).comp L.continuous.continuousAt
    have hp : 0 ≤ deriv (deriv f) 0 := by
      by_contra! h
      have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc
      have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
        filter_upwards [hmin,hmax] with x h₁ h₂
        exact le_antisymm h₂ h₁
      simp [he.deriv.deriv_eq] at h
    have he := L.iteratedFDerivWithin_comp_right hg hu.uniqueDiffOn
      ((hu.preimage L.continuous).uniqueDiffOn) H0 (i:=2) le_rfl
    rw [iteratedFDerivWithin_of_isOpen 2 (hu.preimage L.continuous) H0,
      iteratedFDerivWithin_of_isOpen 2 hu H0] at he
    have hline : iteratedDeriv 2 f 0 = iteratedFDeriv ℝ 2 F z ![v,v] := by
      rw [iteratedDeriv_eq_iteratedFDeriv,show f = g ∘ L from rfl,he]
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
      dsimp only [g]
      rw [iteratedFDeriv_comp_add_left,add_zero]
      congr 1
      funext i
      fin_cases i <;> simp [L]
    rw [← hline,iteratedDeriv_succ,iteratedDeriv_one]
    exact hp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  exact add_nonneg (hx 1) (hx Complex.I)

open scoped Laplacian in
/-- The finite-disk barrier step for the effective curvature bound. The radius
may be arbitrarily close to one. -/
theorem effective_disk_barrier {V G : ℂ → ℝ} {R : ℝ} (hr : 0 < R)
    (hV : ContDiffOn ℝ 2 V (Metric.ball 0 R)) (hG : ContDiffOn ℝ 2 G (Metric.ball 0 R))
    (hcont : ContinuousOn (V+G) (Metric.closedBall 0 R))
    (hG0 : ∀ z ∈ Metric.ball (0:ℂ) R, 0 ≤ G z)
    (hbd : ∀ z : ℂ, ‖z‖ = R → 0 ≤ V z + G z)
    (hv : ∀ z ∈ Metric.ball (0:ℂ) R, V z < 0 →
      (1-‖z‖^2)^2/4 * (Δ V) z ≤ (149/500)*V z + 6/25000)
    (hg : ∀ z ∈ Metric.ball (0:ℂ) R,
      (1-‖z‖^2)^2/4 * (Δ G) z ≤ (149/500)*(G z - 1/1000)) :
    ∀ z ∈ Metric.closedBall (0:ℂ) R, 0 ≤ V z + G z := by
  obtain ⟨x,hx,H⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMinOn
    (f:=V+G) ⟨0,Metric.mem_closedBall_self hr.le⟩ hcont
  suffices h : 0 ≤ (V+G) x from fun z hz => h.trans (H hz)
  by_contra! h
  change V x + G x < 0 at h
  have hx' : ‖x‖ < R := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) fun e => (hbd x e).not_gt h
  have hxb := mem_ball_zero_iff.mpr hx'
  have nh := Metric.isOpen_ball.mem_nhds hxb
  have hm := H.isLocalMin (Filter.mem_of_superset nh Metric.ball_subset_closedBall)
  have hp := laplacian_at_minimum Metric.isOpen_ball hxb (hV.add hG) hm
  change 0 ≤ (Δ (V+G)) x at hp
  rw [(hV.contDiffAt nh).laplacian_add (hG.contDiffAt nh)] at hp
  have hL := mul_nonneg (by positivity : 0 ≤ (1-‖x‖^2)^2/4) hp
  change 0 ≤ (1-‖x‖^2)^2/4*((Δ V) x + (Δ G) x) at hL
  have ha := hv x hxb (by linarith [hG0 x hxb])
  have hb := hg x hxb
  linarith [mul_add ((1-‖x‖^2)^2/4) ((Δ V) x) ((Δ G) x)]


/-! ### Sixth-power curvature comparison and the radial length bound -/

open scoped Laplacian
open InnerProductSpace

private def planeGradSq (F : ℂ → ℝ) (z : ℂ) :=
  (fderiv ℝ F z 1)^2 + (fderiv ℝ F z Complex.I)^2

private theorem lap_comp_scalar {F : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 F z)
    {φ p : ℝ → ℝ} {q : ℝ} (hp : ∀ᶠ s in 𝓝 (F z), HasDerivAt φ (p s) s)
    (hq : HasDerivAt p q (F z)) :
    (Δ (φ ∘ F)) z = p (F z)*(Δ F) z + q*planeGradSq F z := by
  have hd := hf.differentiableAt (by norm_num)
  have hev : fderiv ℝ (φ ∘ F) =ᶠ[𝓝 z] fun w => p (F w) • fderiv ℝ F w := by
    filter_upwards [hf.eventually (by simp),hf.continuousAt.tendsto.eventually hp] with w hw hφ
    exact (hφ.comp_hasFDerivAt w (hw.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) z := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hh := (hq.comp_hasFDerivAt z hd.hasFDerivAt).fun_smul hdf.hasFDerivAt
  simp only [Function.comp_apply] at hh
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rw [hev.fderiv_eq,hh.fderiv]
  simp [planeGradSq]
  ring

private theorem lap_square {F : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 F z) :
    (Δ (fun w => F w ^ 2)) z = 2*F z*(Δ F) z + 2*planeGradSq F z := by
  have H := lap_comp_scalar hf (φ:=fun t => t^2) (p:=fun t => 2*t)
    (Filter.Eventually.of_forall fun s => by simpa using hasDerivAt_pow 2 s)
    (by simpa using (hasDerivAt_id (F z)).const_mul (2:ℝ))
  exact H

private theorem hol_norm_data {B : ℂ → ℂ} {z : ℂ} (hb : AnalyticAt ℂ B z) :
    let N := fun w => ‖B w‖^2
    ContDiffAt ℝ 2 N z ∧ (Δ N) z = 4*‖deriv B z‖^2 ∧
      planeGradSq N z = 4*‖B z‖^2*‖deriv B z‖^2 := by
  intro N
  let R := fun w => (B w).re
  let S := fun w => (B w).im
  have hr := hb.harmonicAt_re
  have hi := hb.harmonicAt_im
  have hR : ContDiffAt ℝ 2 R z := hr.1
  have hS : ContDiffAt ℝ 2 S z := hi.1
  have he : N = (fun w => R w^2) + (fun w => S w^2) := by
    funext w
    change ‖B w‖^2 = (B w).re^2+(B w).im^2
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have hB := hb.differentiableAt.hasDerivAt.complexToReal_fderiv
  have hRe := Complex.reCLM.hasFDerivAt.comp z hB
  have hIm := Complex.imCLM.hasFDerivAt.comp z hB
  have hRe' : fderiv ℝ R z = _ := hRe.fderiv
  have hIm' : fderiv ℝ S z = _ := hIm.fderiv
  have hN := ((hRe.pow 2).add (hIm.pow 2)).fderiv
  have hR0 : (Δ R) z = 0 := hr.2.self_of_nhds
  have hS0 : (Δ S) z = 0 := hi.2.self_of_nhds
  rw [he]
  refine ⟨(hR.pow 2).add (hS.pow 2),?_,?_⟩
  · rw [(hR.pow 2).laplacian_add (hS.pow 2),lap_square hR,lap_square hS,hR0,hS0]
    simp [planeGradSq,hRe',hIm',smul_eq_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  · unfold planeGradSq
    rw [show fderiv ℝ ((fun w => R w ^ 2) + (fun w => S w ^ 2)) z = _ from hN]
    simp [smul_eq_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring

private theorem lap_log_gap {B : ℂ → ℂ} {z : ℂ}
    (hb : AnalyticAt ℂ B z) (hval : ‖B z‖ < 1) :
    let L := fun w => Real.log (1-‖B w‖^2)
    ContDiffAt ℝ 2 L z ∧ (Δ L) z = -4*‖deriv B z‖^2/(1-‖B z‖^2)^2 := by
  intro L
  let N := fun w => ‖B w‖^2
  have ⟨hN,hΔ,hG⟩ := hol_norm_data hb
  have hpos : 0 < 1-‖B z‖^2 := by nlinarith [norm_nonneg (B z)]
  refine ⟨(contDiffAt_const.sub hN).log hpos.ne',?_⟩
  have h := lap_comp_scalar (F:=N) hN (φ:=fun s => Real.log (1-s)) (p:=fun s => -(1-s)⁻¹)
    (q:=-((1-‖B z‖^2)^2)⁻¹) (by
      filter_upwards [Iio_mem_nhds (show N z < 1 by dsimp [N]; linarith)] with r hr
      have h1 := ((hasDerivAt_id' r).const_sub 1).log (sub_pos.mpr hr).ne'
      convert h1 using 1; ring)
    (by
      have h1 := (((hasDerivAt_id' (N z)).const_sub 1).fun_inv hpos.ne').fun_neg
      convert h1 using 1; dsimp [N]; ring)
  change (Δ ((fun s => Real.log (1-s)) ∘ N)) z = _
  rw [h,hΔ,hG]
  dsimp only [N]
  field_simp [hpos.ne']
  ring

/-- Hyperbolic derivative of a holomorphic disk map. -/
def diskBeta (B : ℂ → ℂ) (z : ℂ) := (1-‖z‖^2)*‖deriv B z‖/(1-‖B z‖^2)

/-- The exact curvature equation on the regular locus of a holomorphic disk map. -/
theorem effective_beta_curvature {B : ℂ → ℂ} {z : ℂ} (hb : AnalyticAt ℂ B z)
    (hz : ‖z‖ < 1) (hv : ‖B z‖ < 1) (hd : deriv B z ≠ 0) :
    ContDiffAt ℝ 2 (Real.log ∘ diskBeta B) z ∧
    (1-‖z‖^2)^2/4 * (Δ (Real.log ∘ diskBeta B)) z = (diskBeta B z)^2 - 1 := by
  let S := fun w : ℂ => Real.log (1-‖w‖^2)
  let D := fun w : ℂ => Real.log ‖deriv B w‖
  let V := fun w : ℂ => Real.log (1-‖B w‖^2)
  have hS := lap_log_gap (B:=fun w : ℂ => w) analyticAt_id hz
  have hV := lap_log_gap hb hv
  have hD := hb.deriv.harmonicAt_log_norm hd
  have hB' : ContinuousAt (deriv B) z := hb.deriv.continuousAt
  have he : Real.log ∘ diskBeta B =ᶠ[𝓝 z] S+D-V := by
    filter_upwards [continuousAt_id.norm.tendsto.eventually (Iio_mem_nhds hz),
      hb.continuousAt.norm.tendsto.eventually (Iio_mem_nhds hv),hB'.eventually_ne hd] with w hw hbw hdw
    have hw' : ‖w‖ < 1 := hw
    have hv' : ‖B w‖ < 1 := hbw
    have h1 : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
    have h2 : 0 < 1-‖B w‖^2 := by nlinarith [norm_nonneg (B w)]
    simp only [Function.comp_apply,diskBeta,Pi.sub_apply,Pi.add_apply,S,D,V]
    rw [Real.log_div (mul_ne_zero h1.ne' (norm_ne_zero_iff.mpr hdw)) h2.ne',
      Real.log_mul h1.ne' (norm_ne_zero_iff.mpr hdw)]
  have hd0 : (Δ D) z = 0 := hD.2.self_of_nhds
  have hsc : ContDiffAt ℝ 2 S z := hS.1
  have hvc : ContDiffAt ℝ 2 V z := hV.1
  have hdc : ContDiffAt ℝ 2 D z := hD.1
  refine ⟨((hsc.add hdc).sub hvc).congr_of_eventuallyEq he,?_⟩
  have hSD : ContDiffAt ℝ 2 (S+D) z := hsc.add hdc
  have hsl : (Δ S) z = _ := hS.2
  have hvl : (Δ V) z = _ := hV.2
  rw [(laplacian_congr_nhds he).self_of_nhds,hSD.laplacian_sub hvc,hsc.laplacian_add hdc,
    hd0,hsl,hvl]
  simp only [deriv_id'',norm_one,one_pow,diskBeta,add_zero]
  field_simp [show 1-‖z‖^2 ≠ 0 by nlinarith [norm_nonneg z],
    show 1-‖B z‖^2 ≠ 0 by nlinarith [norm_nonneg (B z)]]
  ring

private theorem log_potential_data {C : ℂ → ℂ} {z : ℂ} (hc : AnalyticAt ℂ C z)
    (h0 : C z ≠ 0) :
    let U := fun w => -Real.log ‖C w‖
    ContDiffAt ℝ 2 U z ∧ (Δ U) z = 0 ∧ planeGradSq U z = ‖logDeriv C z‖^2 := by
  intro U
  have hh := (hc.harmonicAt_log_norm h0).neg
  refine ⟨hh.1,hh.2.self_of_nhds,?_⟩
  let N := fun w => ‖C w‖^2
  have ⟨hN,_,hG⟩ := hol_norm_data hc
  have hpos := norm_pos_iff.mpr h0
  have he : U = (fun w => -(1/2:ℝ)*Real.log (N w)) := by
    funext w
    simp only [U,N,Real.log_pow]
    ring
  have hD := ((hN.differentiableAt (by norm_num)).hasFDerivAt.log (sq_pos_of_pos hpos).ne').const_mul (-(1/2:ℝ))
  rw [he]
  unfold planeGradSq at hG ⊢
  rw [hD.fderiv,logDeriv_apply,norm_div,div_pow]
  dsimp only [N] at *
  simp only [smul_apply,smul_eq_mul]
  field_simp [hpos.ne']
  nlinarith only [hG]

private def logSinhRatio (k u : ℝ) := Real.log (k*u) - Real.log (Real.sinh (k*u))

private theorem logSinhRatio_lap {U : ℂ → ℝ} {z : ℂ} {k : ℝ} (hk : 0 < k)
    (hU : ContDiffAt ℝ 2 U z) (h0 : (Δ U) z = 0) (hu : 0 < U z) :
    let t := k*U z
    ContDiffAt ℝ 2 (logSinhRatio k ∘ U) z ∧
    (Δ (logSinhRatio k ∘ U)) z =
      (((t/Real.sinh t)^2-1)/(U z)^2)*planeGradSq U z := by
  intro t
  have ht : 0 < t := mul_pos hk hu
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hkU := (contDiffAt_const (c:=k)).mul hU
  refine ⟨(hkU.log ht.ne').sub ((Real.contDiff_sinh.contDiffAt.comp z hkU).log hsh.ne'),?_⟩
  let p := fun s : ℝ => s⁻¹ - k*Real.cosh (k*s)/Real.sinh (k*s)
  have hlin (s : ℝ) : HasDerivAt (fun r => k*r) k s := by simpa using (hasDerivAt_id s).const_mul k
  apply (lap_comp_scalar hU (φ:=logSinhRatio k) (p:=p)
    (q:=((t/Real.sinh t)^2-1)/(U z)^2) _ _).trans
  · rw [h0,mul_zero,zero_add]
  · filter_upwards [Ioi_mem_nhds hu] with s hs
    have hs0 : 0 < s := hs
    have ht0 := mul_pos hk hs0
    have H := ((hlin s).log ht0.ne').sub
      (((Real.hasDerivAt_sinh (k*s)).comp s (hlin s)).log (Real.sinh_pos_iff.mpr ht0).ne')
    convert H using 1
    · rfl
    · dsimp [p]; field_simp
  · have hch : HasDerivAt (fun s => Real.cosh (k*s)) (Real.sinh t*k) (U z) :=
      (Real.hasDerivAt_cosh _).comp _ (hlin _)
    have hsi : HasDerivAt (fun s => Real.sinh (k*s)) (Real.cosh t*k) (U z) :=
      (Real.hasDerivAt_sinh _).comp _ (hlin _)
    have H := ((hasDerivAt_id' (U z)).fun_inv hu.ne').sub
      ((hch.const_mul k).div hsi (show Real.sinh (k*U z) ≠ 0 from hsh.ne'))
    convert H using 1
    change ((t/Real.sinh t)^2-1)/(U z)^2 =
        -1/(U z)^2 - (k*(Real.sinh t*k)*Real.sinh t-k*Real.cosh t*(Real.cosh t*k))/(Real.sinh t)^2
    field_simp [hsh.ne',hu.ne']
    have Hc := Real.cosh_sq_sub_sinh_sq t
    dsimp only [t] at *
    linear_combination -(k^2*(U z)^2) * Hc

/-- The analytic estimate before the sixth-power change of variables. -/
private theorem log_curvature_comparison {B C : ℂ → ℂ} {z : ℂ} {k : ℝ} (hk : 0<k)
    (hb : AnalyticAt ℂ B z) (hc : AnalyticAt ℂ C z) (hz : ‖z‖<1) (hv : ‖B z‖<1)
    (hd : deriv B z ≠ 0) (hc0 : C z ≠ 0) (hc1 : ‖C z‖<1)
    (hgrad : ((1-‖z‖^2)*‖logDeriv C z‖)^2 ≤ (1+4/100000)*(2*(-Real.log ‖C z‖))^2) :
    let U := fun w => -Real.log ‖C w‖
    let W := (Real.log ∘ diskBeta B) - (19/20:ℝ) • (logSinhRatio k ∘ U)
    let Y := ((k*U z)/Real.sinh (k*U z))^2
    ContDiffAt ℝ 2 W z ∧
      (1-‖z‖^2)^2/4*(Δ W) z ≤ (diskBeta B z)^2 - (1/20+19/20*Y) + 1/25000 := by
  intro U W Y
  obtain ⟨hU,hΔU,hG⟩ := log_potential_data hc hc0
  have hu : 0<U z := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hc0) hc1)
  obtain ⟨hβ,Hβ⟩ := effective_beta_curvature hb hz hv hd
  obtain ⟨hs,Hs⟩ := logSinhRatio_lap hk hU hΔU hu
  have hP : ContDiffAt ℝ 2 ((19/20:ℝ) • (logSinhRatio k ∘ U)) z := hs.const_smul (19/20:ℝ)
  refine ⟨hβ.sub hP,?_⟩
  have ht := mul_pos hk hu
  have hy0 : 0 ≤ Y := sq_nonneg _
  have hy : Y ≤ 1 := by
    apply pow_le_one₀ (div_nonneg ht.le (Real.sinh_pos_iff.mpr ht).le)
    exact (div_le_one (Real.sinh_pos_iff.mpr ht)).mpr (Real.self_le_sinh_iff.mpr ht.le)
  change (1-‖z‖^2)^2/4*(Δ ((Real.log ∘ diskBeta B) - _)) z ≤ _
  rw [hβ.laplacian_sub hP,laplacian_smul _ hs,smul_eq_mul,mul_sub,Hβ]
  change (Δ (logSinhRatio k ∘ U)) z = (Y-1)/(U z)^2*planeGradSq U z at Hs
  rw [Hs]
  change planeGradSq U z = ‖logDeriv C z‖^2 at hG
  rw [hG]
  change ((1-‖z‖^2)*‖logDeriv C z‖)^2 ≤ (1+4/100000)*(2*U z)^2 at hgrad
  have H := mul_le_mul_of_nonneg_left hgrad (sub_nonneg.mpr hy)
  field_simp [hu.ne']
  nlinarith only [H,mul_nonneg hy0 (sq_nonneg (U z)),sq_nonneg (U z)]

private def radialCorrection (A : ℝ) (w : ℂ) :=
  1/1000 + A*(1-‖w‖^2)^(-(6/25):ℝ)

private theorem radialCorrection_bound {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : ‖z‖<1) :
    ContDiffAt ℝ 2 (radialCorrection A) z ∧
    (1-‖z‖^2)^2/4 * (Δ (radialCorrection A)) z ≤ (149/500)*(radialCorrection A z-1/1000) := by
  let N := fun w : ℂ => ‖w‖^2
  obtain ⟨hN,hΔ,hG⟩ := hol_norm_data (B:=fun w : ℂ => w) (z:=z) analyticAt_id
  let p : ℝ := 6/25
  let b := 1-‖z‖^2
  have hb : 0 < b := by dsimp [b]; nlinarith [norm_nonneg z]
  let φ := fun s : ℝ => 1/1000 + A*(1-s)^(-p)
  let D := fun s : ℝ => A*p*(1-s)^(-p-1)
  have hN' : ContDiffAt ℝ 2 N z := hN
  refine ⟨contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_const.sub hN').rpow_const_of_ne hb.ne')),?_⟩
  have hpow (s a : ℝ) (hs : s<1) :
      HasDerivAt (fun r : ℝ => (1-r)^a) (-(a*(1-s)^(a-1))) s := by
    have H := ((hasDerivAt_id' s).const_sub 1).rpow_const (p:=a) (.inl (sub_pos.mpr hs).ne')
    simpa using H
  have H := lap_comp_scalar (F:=N) hN' (φ:=φ) (p:=D) (q:=A*p*(p+1)*b^(-p-2))
    (by
      filter_upwards [Iio_mem_nhds (show N z < 1 by change ‖z‖^2 < 1; linarith)] with s hs
      convert ((hpow s (-p) hs).const_mul A).const_add (1/1000:ℝ) using 1
      dsimp [D]; ring)
    (by
      have hr : N z < 1 := sub_pos.mp hb
      convert (hpow (N z) (-p-1) hr).const_mul (A*p) using 1
      change A*p*(p+1)*b^(-p-2) = A*p*(-((-p-1)*b^(-p-1-1)))
      rw [show -p-1-1 = -p-2 by ring]; ring)
  change (1-‖z‖^2)^2/4*(Δ (φ ∘ N)) z ≤ _
  rw [H,hΔ,hG]
  simp only [deriv_id'',one_pow,norm_one,mul_one]
  have hi : b^(-p-1) = b^(-p)/b := by rw [Real.rpow_sub hb,Real.rpow_one]
  have hii : b^(-p-2) = b^(-p)/b^2 := by rw [Real.rpow_sub hb,Real.rpow_two]
  change b^2/4*(A*p*b^(-p-1)*4 + A*p*(p+1)*b^(-p-2)*(4*‖z‖^2)) ≤
    (149/500)*(1/1000+A*b^(-p)-1/1000)
  rw [hi,hii]
  have he : b^2/4*(A*p*(b^(-p)/b)*4 + A*p*(p+1)*(b^(-p)/b^2)*(4*‖z‖^2))
      = A*b^(-p)*p*(1+p*‖z‖^2) := by field_simp [hb.ne']; dsimp [b]; ring
  rw [he]
  have Hc : p*(1+p*‖z‖^2) ≤ 149/500 := by dsimp [p]; nlinarith [norm_nonneg z]
  convert mul_le_mul_of_nonneg_left Hc (mul_nonneg hA (Real.rpow_nonneg hb.le (-p))) using 1 <;> ring

private def comparisonW (B C : ℂ → ℂ) (k : ℝ) (z : ℂ) :=
  Real.log (diskBeta B z) - 19/20*logSinhRatio k (-Real.log ‖C z‖)

private def comparisonV (B C : ℂ → ℂ) (k : ℝ) (z : ℂ) :=
  1-Real.exp (-6*comparisonW B C k z)

private theorem comparisonV_bound {B C : ℂ → ℂ} {z : ℂ} {k : ℝ} (hk : 0<k)
    (hb : AnalyticAt ℂ B z) (hc : AnalyticAt ℂ C z) (hz : ‖z‖<1) (hv : ‖B z‖<1)
    (hd : deriv B z ≠ 0) (hc0 : C z ≠ 0) (hc1 : ‖C z‖<1)
    (hgrad : ((1-‖z‖^2)*‖logDeriv C z‖)^2 ≤ (1+4/100000)*(2*(-Real.log ‖C z‖))^2) :
    ContDiffAt ℝ 2 (comparisonV B C k) z ∧ (comparisonV B C k z < 0 →
      (1-‖z‖^2)^2/4*(Δ (comparisonV B C k)) z ≤ 149/500*comparisonV B C k z+6/25000) := by
  let W := comparisonW B C k
  let t := k*(-Real.log ‖C z‖)
  let f := t/Real.sinh t
  let y := Real.exp (W z)
  have ht : 0<t := mul_pos hk (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hc0) hc1))
  have hf : 0<f := div_pos ht (Real.sinh_pos_iff.mpr ht)
  have hy : 0<y := Real.exp_pos _
  have hβ : 0<diskBeta B z := div_pos (mul_pos (by nlinarith [norm_nonneg z]) (norm_pos_iff.mpr hd))
    (by nlinarith [norm_nonneg (B z)])
  have hL := log_curvature_comparison hk hb hc hz hv hd hc0 hc1 hgrad
  change ContDiffAt ℝ 2 W z ∧ (1-‖z‖^2)^2/4*(Δ W) z ≤ (diskBeta B z)^2-(1/20+19/20*f^2)+1/25000 at hL
  have hcw := hL.1
  refine ⟨contDiffAt_const.sub ((contDiffAt_const.mul hcw).exp),?_⟩
  intro hneg
  have hlin (s : ℝ) : HasDerivAt (fun a : ℝ => -6*a) (-6) s := by simpa using (hasDerivAt_id s).const_mul (-6:ℝ)
  have hP := lap_comp_scalar hcw (φ:=fun s => 1-Real.exp (-6*s)) (p:=fun s => 6*Real.exp (-6*s))
    (q:=-36*Real.exp (-6*W z)) (Filter.Eventually.of_forall fun s => by
      convert ((hlin s).exp.const_sub 1) using 1; ring)
    (by convert ((hlin (W z)).exp.const_mul 6) using 1; ring)
  have he : Real.exp (-6*W z)=1/y^6 := by
    simpa [y,neg_mul,Real.exp_neg,one_div] using congrArg Inv.inv (Real.exp_nat_mul (W z) 6)
  have hv' : comparisonV B C k z=1-1/y^6 := by unfold comparisonV; rw [←he]
  have hy1 : y ≤ 1 := by
    rw [hv'] at hneg
    by_contra! hn
    have hh := one_le_pow₀ hn.le (n:=6)
    linarith [(div_le_one (pow_pos hy 6)).mpr hh]
  have hsplit : diskBeta B z = y*f^(19/20:ℝ) := by
    have hw : W z = Real.log (diskBeta B z) - Real.log f*(19/20) := by
      dsimp [W,comparisonW,f,t,logSinhRatio]
      rw [Real.log_div ht.ne' (Real.sinh_pos_iff.mpr ht).ne']; ring
    rw [show y=Real.exp (W z) from rfl,hw,Real.exp_sub,Real.exp_log hβ,←Real.rpow_def_of_pos hf]
    exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hf _).ne').symm
  have hsq : (diskBeta B z)^2=y^2*(f^2)^(19/20:ℝ) := by
    rw [hsplit,mul_pow,← Real.rpow_natCast f 2,← Real.rpow_natCast (f^_) 2,
      ← Real.rpow_mul hf.le,← Real.rpow_mul hf.le]; norm_num
  change (1-‖z‖^2)^2/4*(Δ ((fun s => 1-Real.exp (-6*s)) ∘ W)) z ≤ _
  rw [hP,he,hv']
  have hp : 0 ≤ planeGradSq W z := by unfold planeGradSq; positivity
  have ht0 : 0 ≤ (1-‖z‖^2)^2/4 := by positivity
  have H := mul_le_mul_of_nonneg_left hL.2 (show 0 ≤ 6/y^6 by positivity)
  rw [hsq] at H
  refine le_trans ?_ (sixth_power_reaction (Y:=f^2) (sq_nonneg _) hy hy1)
  have Hg := mul_nonneg (mul_nonneg ht0 (show 0≤36/y^6 by positivity)) hp
  convert (sub_le_self _ Hg).trans H using 1; ring

private theorem baseline_cost {u : ℝ} (hu : 0<u) :
    ((17/16*u)/Real.sinh (17/16*u))^(19/20:ℝ)*Real.cosh u ≤ 64 := by
  let t := (17/16:ℝ)*u
  let α : ℝ := 19/20
  have ht : 0<t := by dsimp [t]; positivity
  have hs := Real.sinh_pos_iff.mpr ht
  change (t/Real.sinh t)^α*Real.cosh u ≤ 64
  by_cases hu1 : u ≤ 1
  · have hf := Real.rpow_le_one (div_nonneg ht.le hs.le)
      ((div_le_one hs).mpr (Real.self_le_sinh_iff.mpr ht.le)) (show 0 ≤ α by norm_num [α])
    have he := Real.exp_le_exp.mpr hu1
    have he' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
    have H := mul_le_mul_of_nonneg_right hf (Real.cosh_pos u).le
    rw [one_mul] at H
    apply H.trans
    rw [Real.cosh_eq]
    linarith [Real.exp_one_lt_three]
  have hu' : 1 ≤ u := le_of_not_ge hu1
  have ht' : 1 ≤ t := by dsimp [t]; linarith
  have exp5 (v : ℝ) (hv : 1 ≤ v) : Real.exp (-v) ≤ Real.exp v/5 := by
    rw [Real.exp_neg]
    have H := (Real.exp_le_exp.mpr hv)
    have H' := Real.exp_one_gt_d9
    rw [inv_le_comm₀ (Real.exp_pos v) (by positivity : 0<Real.exp v/5)]
    field_simp
    nlinarith [sq_nonneg (Real.exp v-5/2)]
  have hsh : (2/5)*Real.exp t ≤ Real.sinh t := by rw [Real.sinh_eq]; linarith [exp5 t ht']
  have hch : Real.cosh u ≤ (3/5)*Real.exp u := by rw [Real.cosh_eq]; linarith [exp5 u hu']
  have hfrac : t/Real.sinh t ≤ ((5/2)*t)*Real.exp (-t) := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ hs (Real.exp_pos t)]
    nlinarith only [mul_le_mul_of_nonneg_left hsh ht.le]
  have hpower := Real.rpow_le_rpow (div_nonneg ht.le hs.le) hfrac (show 0≤α by norm_num [α])
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,← Real.exp_mul] at hpower
  have H := mul_le_mul hpower hch (Real.cosh_pos _).le (by positivity)
  have Hs := Real.rpow_le_self_of_one_le (show 1 ≤ (5/2)*t by linarith) (show α ≤ 1 by norm_num [α])
  have HE := mul_le_mul_of_nonneg_right Hs (le_of_lt (Real.exp_pos (-t*α)))
  have HM := mul_le_mul_of_nonneg_right HE (show 0 ≤ 3/5*Real.exp u by positivity)
  apply (H.trans HM).trans
  have he : u-t*α = -(3/320)*u := by dsimp [t,α]; ring
  rw [show 5/2*t*Real.exp (-t*α)*(3/5*Real.exp u) = (3/2*t)*Real.exp (u-t*α) by
    rw [sub_eq_add_neg,Real.exp_add,neg_mul]; ring, he,neg_mul, Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  have Hx := Real.add_one_le_exp ((3/320)*u-1)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos 1)] at Hx
  dsimp [t]
  nlinarith only [Hx, hu.le, mul_nonneg hu.le (sub_nonneg.mpr Real.exp_one_gt_d9.le)]

private theorem comparisonV_value {B C : ℂ → ℂ} {k : ℝ} {z : ℂ} (hk : 0<k)
    (hβ : 0<diskBeta B z) (h0 : C z ≠ 0) (hc : ‖C z‖<1) :
    let u := -Real.log ‖C z‖
    let f := k*u/Real.sinh (k*u)
    comparisonV B C k z = 1-(f^(19/20:ℝ)/diskBeta B z)^6 := by
  intro u f
  have ht : 0<k*u := mul_pos hk (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr h0) hc))
  have hs := Real.sinh_pos_iff.mpr ht
  have hf := div_pos ht hs
  have he : -comparisonW B C k z = Real.log f*(19/20)-Real.log (diskBeta B z) := by
    dsimp only [comparisonW,logSinhRatio,u,f]
    rw [Real.log_div ht.ne' hs.ne']; ring
  rw [comparisonV,show -6*comparisonW B C k z = (6:ℕ)*(-comparisonW B C k z) by push_cast; ring,
    Real.exp_nat_mul,he,Real.exp_sub,Real.exp_log hβ,← Real.rpow_def_of_pos hf]

/-- Finite-disk lower bound for the hyperbolic derivative throughout the inner disk.
The boundary hypothesis is the usual Blaschke lower bound beta ≥ sech U. -/
theorem effective_damped_density {B C : ℂ → ℂ} {R : ℝ} (hr : 0<R)
    (hR0 : 0<1-R^2) {w : ℂ} (hw : w ∈ Metric.closedBall (0:ℂ) R)
    (hmargin : (1-R^2)/(1-‖w‖^2) ≤ 1/(10:ℝ)^60)
    (hlocal : ∀ z ∈ Metric.closedBall (0:ℂ) R, AnalyticAt ℂ B z ∧ AnalyticAt ℂ C z ∧
      ‖B z‖<1 ∧ deriv B z ≠ 0 ∧ C z ≠ 0 ∧ ‖C z‖<1)
    (hgrad : ∀ z ∈ Metric.ball (0:ℂ) R, ((1-‖z‖^2)*‖logDeriv C z‖)^2 ≤
      (1+4/100000)*(2*(-Real.log ‖C z‖))^2)
    (hbase : ∀ z : ℂ, ‖z‖=R → 1/Real.cosh (-Real.log ‖C z‖) ≤ diskBeta B z) :
    let t := (17/16)*(-Real.log ‖C w‖)
    (t/Real.sinh t)^(19/20:ℝ) / (1+3/10000) ≤ diskBeta B w := by
  let k : ℝ := 17/16
  let p : ℝ := 6/25
  let A : ℝ := 64^6*(1-R^2)^p
  let G := radialCorrection A
  let V := comparisonV B C k
  have hk : 0<k := by norm_num [k]
  have hR1 : R<1 := by nlinarith
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (Real.rpow_nonneg hR0.le _)
  have hnorm (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) R) : ‖z‖<1 :=
    (mem_closedBall_zero_iff.mp hz).trans_lt hR1
  have hβ (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) R) : 0<diskBeta B z := by
    have H := hlocal z hz
    have H1 := hnorm z hz
    exact div_pos (mul_pos (by nlinarith [norm_nonneg z]) (norm_pos_iff.mpr H.2.2.2.1))
      (by nlinarith [H.2.2.1,norm_nonneg (B z)])
  have hVint (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) R) : ContDiffAt ℝ 2 V z ∧ (V z<0 → (1-‖z‖^2)^2/4 * (Δ V) z ≤ 149/500*V z+6/25000) := by
    have hc := Metric.ball_subset_closedBall hz
    obtain ⟨hb,hC,hbv,hd,h0,h1⟩ := hlocal z hc
    exact comparisonV_bound hk hb hC (hnorm z hc) hbv hd h0 h1 (hgrad z hz)
  have hvcont (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) R) : ContinuousAt V z := by
    obtain ⟨hb,hC,hbv,hd,h0,h1⟩ := hlocal z hz
    have H := (effective_beta_curvature hb (hnorm z hz) hbv hd).1
    obtain ⟨hU,hΔ,_⟩ := log_potential_data hC h0
    have hF := (logSinhRatio_lap hk hU hΔ (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr h0) h1))).1
    have hw : ContinuousAt (comparisonW B C k) z := H.continuousAt.sub (continuousAt_const.mul hF.continuousAt)
    exact continuousAt_const.sub (Real.continuous_exp.continuousAt.comp ((continuousAt_const (y:=(-6:ℝ))).mul hw))
  have hbd (z : ℂ) (hz : ‖z‖=R) : 0 ≤ V z+G z := by
    have hc := mem_closedBall_zero_iff.mpr hz.le
    obtain ⟨_,_,_,_,h0,h1⟩ := hlocal z hc
    let u := -Real.log ‖C z‖
    have hu : 0<u := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr h0) h1)
    have ht := mul_pos hk hu
    have hf := Real.rpow_pos_of_pos (div_pos ht (Real.sinh_pos_iff.mpr ht)) (19/20:ℝ)
    have H := baseline_cost hu
    have Hb := (div_le_iff₀ (Real.cosh_pos u)).mp (hbase z hz)
    have Hratio : ((k*u/Real.sinh (k*u))^(19/20:ℝ))/diskBeta B z ≤ 64 := by
      apply (div_le_iff₀ (hβ z hc)).mpr
      apply (mul_le_mul_iff_of_pos_right (Real.cosh_pos u)).mp
      change (k*u/Real.sinh (k*u))^(19/20:ℝ)*Real.cosh u ≤ _ at H
      linarith
    have HG : G z=1/1000+64^6 := by
      dsimp only [G,radialCorrection,A,p]; rw [hz,Real.rpow_neg hR0.le]
      field_simp [(Real.rpow_pos_of_pos hR0 (6/25:ℝ)).ne']
    have HH := pow_le_pow_left₀ (div_nonneg hf.le (hβ z hc).le) Hratio 6
    rw [HG,show V z = _ from comparisonV_value hk (hβ z hc) h0 h1]
    dsimp only [u] at HH
    linarith
  have HB := effective_disk_barrier (V:=V) (G:=G) hr
    (fun z hz => (hVint z hz).1.contDiffWithinAt)
    (fun z hz => (radialCorrection_bound hA (hnorm z (Metric.ball_subset_closedBall hz))).1.contDiffWithinAt)
    (fun z hz => ((hvcont z hz).add (radialCorrection_bound hA (hnorm z hz)).1.continuousAt).continuousWithinAt)
    (fun z hz => add_nonneg (by norm_num) (mul_nonneg hA (Real.rpow_nonneg (by nlinarith [hnorm z (Metric.ball_subset_closedBall hz),norm_nonneg z]) _)))
    hbd (fun z hz => (hVint z hz).2)
    (fun z hz => (radialCorrection_bound hA (hnorm z (Metric.ball_subset_closedBall hz))).2)
    w hw
  obtain ⟨_,_,_,_,h0,h1⟩ := hlocal w hw
  have hgap : 0 < 1-‖w‖^2 := by nlinarith [hnorm w hw, norm_nonneg w]
  have hsmall : ((1-R^2)/(1-‖w‖^2))^p ≤ 1/(10:ℝ)^14 := by
    calc
      _ ≤ (1/(10:ℝ)^60)^p := Real.rpow_le_rpow (div_nonneg hR0.le hgap.le) hmargin (by norm_num [p])
      _ ≤ (1/(10:ℝ)^60)^(7/30:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num [p])
      _ = _ := by
        rw [show 1/(10:ℝ)^60 = (10:ℝ)^(-(60:ℝ)) by norm_num [Real.rpow_neg],← Real.rpow_mul (by norm_num)]
        norm_num [Real.rpow_neg]
  have HG : G w=1/1000+64^6*((1-R^2)/(1-‖w‖^2))^p := by
    dsimp only [G,radialCorrection,A,p]
    rw [Real.div_rpow hR0.le hgap.le,Real.rpow_neg hgap.le]; ring
  rw [HG,show V w = _ from comparisonV_value hk (hβ w hw) h0 h1] at HB
  let t := k*(-Real.log ‖C w‖)
  let f := (t/Real.sinh t)^(19/20:ℝ)
  have ha := mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ) ≤ 64^6)
  change 0 ≤ 1-(f/diskBeta B w)^6+(1/1000+_) at HB
  have Hr : f/diskBeta B w ≤ 1+3/10000 := by
    by_contra! hn
    have H := pow_lt_pow_left₀ hn (by norm_num) (by decide : (6:ℕ) ≠ 0)
    norm_num at H ha
    linarith
  apply (div_le_iff₀ (by norm_num : 0 < (1:ℝ)+3/10000)).mpr
  linarith [(div_le_iff₀ (hβ w hw)).mp Hr]

private theorem rising_from_zero {F g : ℝ → ℝ} (hg : ∀ x, HasDerivAt F (g x) x)
    (hF : F 0=0) (hp : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0≤x) : 0≤F x := by
  have H : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y _ => (hg y).continuousAt.continuousWithinAt)
      (fun y _ => (hg y).differentiableAt.differentiableWithinAt)
    intro y hy; rw [(hg y).deriv]; exact hp y (interior_subset hy)
  simpa [hF] using H (le_rfl : (0:ℝ)≤0) hx hx

private theorem sinh_shape {x : ℝ} (hx : 0≤x) :
    0 ≤ x*Real.sinh x + x^2 - 4*Real.cosh x + 4 := by
  let f1 := fun v : ℝ => v*Real.cosh v-3*Real.sinh v+2*v
  let f2 := fun v : ℝ => v*Real.sinh v-2*Real.cosh v+2
  let f3 := fun v : ℝ => v*Real.cosh v-Real.sinh v
  have H3 : ∀ x, 0≤x → 0≤f3 x := rising_from_zero (g:=fun v => v*Real.sinh v) (by
    intro v
    convert (((hasDerivAt_id' v).mul (Real.hasDerivAt_cosh v)).sub (Real.hasDerivAt_sinh v)) using 1; ring)
    (by simp [f3]) (fun v h => mul_nonneg h (Real.sinh_nonneg_iff.mpr h))
  have H2 : ∀ x, 0≤x → 0≤f2 x := rising_from_zero (g:=f3) (by
    intro v
    convert ((((hasDerivAt_id' v).mul (Real.hasDerivAt_sinh v)).sub ((Real.hasDerivAt_cosh v).const_mul 2)).add_const 2) using 1
    dsimp [f3]; ring) (by norm_num [f2]) H3
  have H1 : ∀ x, 0≤x → 0≤f1 x := rising_from_zero (g:=f2) (by
    intro v
    convert ((((hasDerivAt_id' v).mul (Real.hasDerivAt_cosh v)).sub ((Real.hasDerivAt_sinh v).const_mul 3)).add
      ((hasDerivAt_id' v).const_mul 2)) using 1
    dsimp [f2]; ring) (by norm_num [f1]) H2
  apply rising_from_zero (F:=fun v => v*Real.sinh v+v^2-4*Real.cosh v+4) (g:=f1) _ (by norm_num) H1 x hx
  intro v
  convert (((((hasDerivAt_id' v).mul (Real.hasDerivAt_sinh v)).add (hasDerivAt_pow 2 v)).sub
    ((Real.hasDerivAt_cosh v).const_mul 4)).add_const 4) using 1
  dsimp [f1]; ring

/-- The square-root rescaling in the sixth-power bound follows by integrating
the sign of the fourth derivative of x*sinh x+x²-4*cosh x+4. -/
private theorem sinh_ratio_scale {s x : ℝ} (hs : 0<s) (hs1 : s≤1) (hx : 0<x) :
    (s*x)/Real.sinh (s*x) ≤ (x/Real.sinh x)^(s^2) := by
  let g := fun v : ℝ => (Real.cosh v / Real.sinh v - v⁻¹)/v
  have hD (v : ℝ) (hv : 0<v) : ∃ q ≤ (0:ℝ), HasDerivAt g q v := by
    have hsh := Real.sinh_pos_iff.mpr hv
    have D := ((((Real.hasDerivAt_cosh v).div (Real.hasDerivAt_sinh v) hsh.ne').sub
      ((hasDerivAt_id' v).fun_inv hv.ne')).div (hasDerivAt_id' v) hv.ne')
    refine ⟨_,?_,D⟩
    have H := sinh_shape (show 0≤2*v by linarith)
    rw [Real.sinh_two_mul,Real.cosh_two_mul] at H
    have HC := Real.cosh_sq_sub_sinh_sq v
    dsimp
    field_simp [hv.ne',hsh.ne']
    nlinarith [mul_nonneg hv.le (show 0 ≤ v^2+v*Real.sinh v*Real.cosh v-2*(Real.sinh v)^2 by linarith)]
  have hanti : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ))
      (fun v hv => (hD v hv).choose_spec.2.continuousAt.continuousWithinAt)
      (fun v hv => (hD v (interior_subset hv)).choose_spec.2.differentiableAt.differentiableWithinAt)
    intro v hv
    obtain ⟨q,hq,H⟩ := hD v (interior_subset hv)
    rw [H.deriv]; exact hq
  let L := fun v : ℝ => Real.log (Real.sinh v/v)
  have hL (v : ℝ) (hv : 0<v) : HasDerivAt L (v*g v) v := by
    have hs' := Real.sinh_pos_iff.mpr hv
    convert (((Real.hasDerivAt_sinh v).div (hasDerivAt_id' v) hv.ne').log (div_ne_zero hs'.ne' hv.ne')) using 1
    dsimp [g]; field_simp
  let F := fun v => L (s*v)-s^2*L v
  have hF (v : ℝ) (hv : 0<v) : HasDerivAt F (s^2*v*(g (s*v)-g v)) v := by
    convert (((hL (s*v) (mul_pos hs hv)).comp v ((hasDerivAt_id' v).const_mul s)).sub
      ((hL v hv).const_mul (s^2))) using 1
    · rfl
    · ring
  have hmono : MonotoneOn F (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ)) (fun v hv => (hF v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hF v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    intro v hv
    have hpos : 0<v := interior_subset hv
    rw [(hF v hpos).deriv]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hanti (mul_pos hs hpos) hpos (mul_le_of_le_one_left hpos.le hs1)))
  have hLim : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have H := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
    have hh : Tendsto (fun y : ℝ => Real.sinh y/y) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_eq_inv_mul] using H
    simpa [L,Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hh
  have hscale : Tendsto (fun v : ℝ => s*v) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.eventually_of_mem self_mem_nhdsWithin (fun v hv => mul_pos hs hv)⟩
    simpa [Pi.mul_def] using ((continuous_const.mul continuous_id : Continuous (fun v : ℝ => s*v)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hFL : Tendsto F (𝓝[>] 0) (𝓝 0) := by simpa [F] using (hLim.comp hscale).sub (hLim.const_mul (s^2))
  have hpos : 0 ≤ F x := by
    apply le_of_tendsto hFL
    filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ y in 𝓝 0, y < x from Iio_mem_nhds hx).filter_mono nhdsWithin_le_nhds] with y hy hyx
    exact hmono hy hx hyx.le
  have ha := mul_pos hs hx
  have hsh := Real.sinh_pos_iff.mpr hx
  have hsha := Real.sinh_pos_iff.mpr ha
  rw [← Real.log_le_log_iff (div_pos ha hsha) (Real.rpow_pos_of_pos (div_pos hx hsh) _),Real.log_rpow (div_pos hx hsh)]
  dsimp [F,L] at hpos
  rw [Real.log_div hsh.ne' hx.ne',Real.log_div hsha.ne' ha.ne'] at hpos
  rw [Real.log_div hx.ne' hsh.ne',Real.log_div ha.ne' hsha.ne']
  linarith

/-- Sixth-power Blaschke comparison at any point in the inner disk, with all constants
of the effective first-hit estimate. The critical roots are counted with multiplicity. -/
theorem effective_blaschke_sixth {n m : ℕ} (a : Fin n → ℂ) (lam : ℂ) (hlam : ‖lam‖=1)
    (ha : ∀ i, ‖a i‖<1) (u : Fin m → ℂ) (hu : ∀ j, ‖u j‖<1)
    (hb0 : (Finset.univ : Finset (Fin n)).Nonempty) (hc0 : (Finset.univ : Finset (Fin m)).Nonempty)
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) (hcollar : ∀ j, 1-‖u j‖^2 ≤ δ/100000)
    (w : ℂ) (hw : ‖w‖<1) (hwδ : δ/(1-‖w‖^2) ≤ 1/(10:ℝ)^60) (q : ℂ → ℂ)
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : ∀ w ∈ Metric.ball (0:ℂ) 1, q w ≠ 0) :
    let B := fun w => lam*∏ i, (w-a i)/(1-star (a i)*w)
    let C := fun w : ℂ => ∏ j, (w-u j)/(1-star (u j)*w)
    (∀ z ∈ Metric.ball (0:ℂ) 1, deriv B z=C z*q z) →
    let v := (17/16)*Real.sqrt (19/20)*(-Real.log ‖C w‖)
    (v/Real.sinh v)/(1+3/10000) ≤ diskBeta B w := by
  intro B C hfac v
  let R := Real.sqrt (1-δ)
  have hr : 0<R := Real.sqrt_pos.mpr (by linarith)
  have he : 1-R^2=δ := by dsimp [R]; rw [Real.sq_sqrt (by linarith)]; ring
  have hr1 : R<1 := by nlinarith
  have hargs {w : ℂ} (hw : w ∈ Metric.closedBall (0:ℂ) R) :
      ‖w‖<1 ∧ w ∈ Metric.ball (0:ℂ) 1 ∧ ∀ j, w ≠ u j := by
    have hle := mem_closedBall_zero_iff.mp hw
    have hl := hle.trans_lt hr1
    refine ⟨hl,mem_ball_zero_iff.mpr hl,fun j hj => ?_⟩
    have hu' := hcollar j
    rw [← hj] at hu'
    nlinarith [(sq_le_sq₀ (norm_nonneg _) hr.le).mpr hle]
  have hprod {l : ℕ} (s : Fin l → ℂ) (hs : ∀ i, ‖s i‖<1) (w : ℂ) (hw : ‖w‖≤1) :
      AnalyticAt ℂ (fun v => ∏ i, (v-s i)/(1-star (s i)*v)) w := by
    obtain ⟨r,hr,H⟩ := DualSmale.Proofs.exists_radius_gt_one_blaschke univ s (fun i _ => hs i)
    have hd := DualSmale.Proofs.blaschke_differentiableOn_ball univ 1 s H
    simpa using hd.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hw.trans_lt hr)))
  have hlocal (w : ℂ) (hw : w ∈ Metric.closedBall (0:ℂ) R) :
      AnalyticAt ℂ B w ∧ AnalyticAt ℂ C w ∧ ‖B w‖<1 ∧ deriv B w ≠ 0 ∧ C w ≠ 0 ∧ ‖C w‖<1 := by
    obtain ⟨hl,hm,hn⟩ := hargs hw
    have hne : C w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (diskFactor_data (hu j) hl (hn j)).2.1)
    have hlt {l : ℕ} (s : Fin l → ℂ) (hs : ∀ i, ‖s i‖<1) (he : (univ : Finset (Fin l)).Nonempty) :
        ‖∏ i, diskFactor (s i) w‖ < 1 := by
      rw [norm_prod]
      by_cases hzero : ∃ i, diskFactor (s i) w=0
      · obtain ⟨i,hi⟩ := hzero; rw [prod_eq_zero (f:=fun i => ‖diskFactor (s i) w‖) (mem_univ i) (norm_eq_zero.mpr hi)]; norm_num
      push Not at hzero
      simpa using prod_lt_prod_of_nonempty₀ (g:=fun _ => (1:ℝ))
        (fun i _ => norm_pos_iff.mpr (hzero i)) (fun i _ => (diskFactor_metric (hs i) hl).2.1) he
    exact ⟨analyticAt_const.mul (hprod a ha w hl.le),hprod u hu w hl.le,
      by simpa [B,norm_mul,hlam,diskFactor] using hlt a ha hb0,
      (hfac w hm) ▸ mul_ne_zero hne (hq0 w hm),hne,hlt u hu hc0⟩
  have hwgap : 0<1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have hδle : δ ≤ 1-‖w‖^2 := by
    have hh := (div_le_iff₀ hwgap).mp hwδ
    nlinarith
  have hwr : w ∈ Metric.closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg w])
  have H := effective_damped_density hr (he ▸ hδ) hwr (he ▸ hwδ) hlocal
    (fun z hz => scaled_critical_gradient u hu hδ hcollar (hargs (Metric.ball_subset_closedBall hz)).1
      (by have H := (sq_le_sq₀ (norm_nonneg z) hr.le).mpr (mem_ball_zero_iff.mp hz).le; linarith))
    (by
      intro z hz
      have hw : z ∈ Metric.closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr hz.le
      have hl := hlocal z hw
      have hh := DualSmale.Proofs.lemma_2_3_blaschke_hyperbolic_deriv univ hb0 lam hlam a (fun i _ => ha i)
        univ 1 (by simp) u (fun i _ => hu i) q hq hq0 (fun w hw => by simpa only [one_mul] using hfac w hw)
        z (hargs hw).2.1
      change 2*‖1*C z‖/(1+‖1*C z‖^2) ≤ diskBeta B z at hh
      rw [one_mul] at hh
      have hp := norm_pos_iff.mpr hl.2.2.2.2.1
      rw [Real.cosh_neg,Real.cosh_eq,Real.exp_neg,Real.exp_log hp]
      convert hh using 1
      field_simp [hp.ne']; ring)
  have hinit := hlocal w hwr
  have H0 := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hinit.2.2.2.2.1) hinit.2.2.2.2.2)
  let s := Real.sqrt (19/20:ℝ)
  have hs : 0<s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s^2=19/20 := Real.sq_sqrt (by norm_num)
  have HH := sinh_ratio_scale (s:=s) hs (by nlinarith)
    (show 0 < (17/16)*(-Real.log ‖C w‖) by linarith)
  rw [hs2,show s*(17/16*(-Real.log ‖C w‖))=v by dsimp [v,s]; ring] at HH
  exact (div_le_div_of_nonneg_right HH (by norm_num)).trans H

private theorem sinh_ratio_antitone : AntitoneOn (fun v : ℝ => v/Real.sinh v) (Set.Ioi 0) := by
  have haux : ∀ x : ℝ, 0≤x → 0≤x*Real.cosh x-Real.sinh x :=
    rising_from_zero (g:=fun v => v*Real.sinh v) (by
      intro v; convert (((hasDerivAt_id' v).mul (Real.hasDerivAt_cosh v)).sub (Real.hasDerivAt_sinh v)) using 1
      ring) (by simp) (fun v h => mul_nonneg h (Real.sinh_nonneg_iff.mpr h))
  have hD (v : ℝ) (hv : 0 < v) := (hasDerivAt_id' v).div (Real.hasDerivAt_sinh v) (Real.sinh_pos_iff.mpr hv).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ)) (fun v hv => (hD v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hD v (interior_subset hv)).differentiableAt.differentiableWithinAt)
  intro v hv
  have hpos : 0<v := interior_subset hv
  rw [(hD v hpos).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [haux v hpos.le]) (sq_nonneg _)

set_option maxRecDepth 4000 in
/-- Uniform lower speed through the portion of the first-hit lift needed for the
large-degree integral. A single barrier disk covers all centers with stretch at most 1024. -/
theorem effective_blaschke_tube {n m : ℕ} (a : Fin n → ℂ) (lam : ℂ) (hlam : ‖lam‖=1)
    (ha : ∀ i, ‖a i‖<1) (u : Fin m → ℂ) (hu : ∀ j, ‖u j‖<1)
    (hb0 : (Finset.univ : Finset (Fin n)).Nonempty) (hc0 : (Finset.univ : Finset (Fin m)).Nonempty)
    {d : ℝ} (hd : (10:ℝ)^75 ≤ d) (hcollar : ∀ j, 1-‖u j‖^2 ≤ 15488/d)
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : ∀ w ∈ Metric.ball (0:ℂ) 1, q w ≠ 0) :
    let B := fun w => lam*∏ i, (w-a i)/(1-star (a i)*w)
    let C := fun w : ℂ => ∏ j, (w-u j)/(1-star (u j)*w)
    (∀ z ∈ Metric.ball (0:ℂ) 1, deriv B z=C z*q z) →
    ∀ z : ℂ, ‖z‖<1 → (1+‖z‖)/(1-‖z‖) ≤ 1024 →
    let v := (259/250)*(-Real.log ‖C 0‖)*((1+‖z‖)/(1-‖z‖))
    (v/Real.sinh v)/(1+3/10000) ≤ diskBeta B z := by
  intro B C hfac z hz hE v
  have hd0 : 0<d := by linarith
  let δ : ℝ := 1/(10:ℝ)^65
  have Hc (j) : 1-‖u j‖^2 ≤ δ/100000 := by
    apply (hcollar j).trans
    apply (div_le_iff₀ hd0).mpr; dsimp [δ]; linarith
  have hpos := sub_pos.mpr hz
  have hE' := (div_le_iff₀ hpos).mp hE
  have hw : 1/1024 ≤ 1-‖z‖^2 := by nlinarith [mul_nonneg (norm_nonneg z) hpos.le]
  have hδ : 0<δ := by norm_num [δ]
  have hδ1 : δ<1 := by norm_num [δ]
  have hmargin : δ/(1-‖z‖^2) ≤ 1/(10:ℝ)^60 := (div_le_iff₀ (by linarith : 0<1-‖z‖^2)).mpr (by dsimp [δ]; linarith)
  have hh := effective_blaschke_sixth (δ:=δ) a lam hlam ha u hu hb0 hc0
    hδ hδ1 Hc z hz hmargin q hq hq0 hfac
  have hbound (j) : 0 < ‖diskFactor (u j) z‖ := by
    have H := (factor_deficit hz (hu j)).trans (mul_le_mul (Hc j) hE
      (div_nonneg (by positivity) hpos.le) (by norm_num [δ]))
    dsimp [δ] at H
    nlinarith [norm_nonneg (diskFactor (u j) z)]
  have h0 : C z ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => norm_pos_iff.mp (hbound j))
  have h1 : ‖C z‖ < 1 := by
    change ‖∏ j, diskFactor (u j) z‖ < 1
    rw [norm_prod]
    simpa using prod_lt_prod_of_nonempty₀ (g:=fun _ => (1:ℝ)) (fun j _ => hbound j)
      (fun j _ => (diskFactor_metric (hu j) hz).2.1) hc0
  have H := effective_critical_growth u hu (fun j => (Hc j).trans (by norm_num [δ])) hz (by linarith)
  change -Real.log ‖C z‖ ≤ _*(-Real.log ‖C 0‖) at H
  have hlog := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr h0) h1)
  let k := (17/16:ℝ)*Real.sqrt (19/20)
  have hk : 0<k := by dsimp [k]; positivity
  have hc : k ≤ (259/250)*(9999/10000) := by dsimp [k]; nlinarith [Real.sq_sqrt (by norm_num : 0≤(19/20:ℝ))]
  have Hl : k*(-Real.log ‖C z‖) ≤ v := by
    have hprod := mul_le_mul_of_nonneg_right hc hlog.le
    have Hg := mul_le_mul_of_nonneg_left H (by norm_num : 0 ≤ (259/250:ℝ)*(9999/10000))
    dsimp only [v]
    linarith
  have HH := sinh_ratio_antitone (mul_pos hk hlog) ((mul_pos hk hlog).trans_le Hl) Hl
  exact (div_le_div_of_nonneg_right HH (by norm_num)).trans hh

private def diskStretch (r : ℝ) := (1+r)/(1-r)
private def diskDist (r : ℝ) := Real.log (diskStretch r)
private def radialTail (v : ℝ) := diskDist (Real.exp (-v))

private theorem stretch_deriv {r : ℝ} (hr : r<1) :
    HasDerivAt diskStretch (2/(1-r)^2) r := by
  convert (((hasDerivAt_id' r).const_add 1).div ((hasDerivAt_id' r).const_sub 1) (sub_pos.mpr hr).ne') using 1
  · rfl
  · ring

private theorem dist_deriv {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    HasDerivAt diskDist (2/(1-r^2)) r := by
  have H := (stretch_deriv hr1).log (show diskStretch r ≠ 0 from (div_pos (by linarith) (sub_pos.mpr hr1)).ne')
  change HasDerivAt (fun y => Real.log (diskStretch y)) _ _
  rw [show 2/(1-r^2) = 2/(1-r)^2/diskStretch r by
    dsimp [diskStretch]; field_simp [show 1-r^2 ≠ 0 by nlinarith,(sub_pos.mpr hr1).ne', show 1+r≠0 by linarith]; ring]
  exact H

private theorem tail_deriv {v : ℝ} (hv : 0<v) : HasDerivAt radialTail (-(Real.sinh v)⁻¹) v := by
  have h := (hasDerivAt_id' v).neg.exp
  have H := (dist_deriv (Real.exp_pos (-v)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv))).comp v h
  change HasDerivAt (diskDist ∘ fun x : ℝ => Real.exp (-x)) _ _
  convert H using 1
  change -(Real.sinh v)⁻¹ = (2/(1-Real.exp (-v)^2))*(Real.exp (-v)*(-1))
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp

private theorem radial_cost_deriv {r A : ℝ} (hA : 0<A) (hr : 0≤r) (hr1 : r<1) :
    let v := A*diskStretch r
    HasDerivAt (fun x => radialTail (A*diskStretch x)) (-(2/(1-r^2))*(v/Real.sinh v)) r := by
  intro v
  have hv : 0<v := mul_pos hA (div_pos (by linarith) (sub_pos.mpr hr1))
  have H := (tail_deriv hv).comp r ((stretch_deriv hr1).const_mul A)
  change HasDerivAt (radialTail ∘ fun y => A*diskStretch y) _ _
  convert H using 1
  rw [show 1-r^2=(1-r)*(1+r) by ring]
  dsimp only [v, diskStretch]
  field_simp [show 1-r^2 ≠ 0 by nlinarith,(sub_pos.mpr hr1).ne',show 1+r≠0 by linarith]

private theorem ray_norm_deriv {γ : ℝ → ℂ} {v : ℂ} {s : ℝ} (h : HasDerivAt γ v s) (h0 : γ s ≠ 0) :
    ∃ b : ℝ, HasDerivAt (fun t => ‖γ t‖) b s ∧ b ≤ ‖v‖ := by
  have hp := norm_pos_iff.mpr h0
  have H := h.norm_sq.sqrt (sq_pos_of_pos hp).ne'
  refine ⟨inner ℝ (γ s) v/‖γ s‖,?_,(div_le_iff₀ hp).mpr ?_⟩
  · convert H using 1
    · funext t; simp
    · rw [Real.sqrt_sq (norm_nonneg _)]; ring
  · exact (real_inner_le_norm _ _).trans_eq (mul_comm _ _)

set_option maxHeartbeats 1200000 in
/-- Integrated tube estimate along an inverse radial segment ending at stretch 1024. -/
private theorem effective_ray_segment {B : ℂ → ℂ} {γ : ℝ → ℂ} {σ A T : ℝ}
    (hs : 0<σ) (hs1 : σ<1) (hA : 0<A) (ht : 0<T) (ht1 : T≤1)
    (hγ : ContinuousOn γ (Icc 0 T)) (hg0 : γ 0=0) (hB0 : B 0=0)
    (hγb : ∀ s ∈ Icc (0:ℝ) T, ‖γ s‖<1)
    (hb : ∀ z : ℂ, ‖z‖<1 → DifferentiableAt ℂ B z)
    (hval : ∀ s ∈ Ioo (0:ℝ) T, B (γ s)=(s:ℂ)*(σ:ℂ))
    (hspeed : ∀ s ∈ Ioo (0:ℝ) T,
      let v := A*diskStretch ‖γ s‖
      (v/Real.sinh v)/(1+3/10000) ≤ diskBeta B (γ s))
    (hend : diskStretch ‖γ T‖=1024) :
    radialTail A ≤ (1+3/10000)*diskDist σ + radialTail (1024*A) := by
  let L : ℝ := 1+3/10000
  let F := fun s : ℝ => radialTail (A*diskStretch ‖γ s‖)+L*diskDist (s*σ)
  have hL : 0<L := by norm_num [L]
  have hsx {s : ℝ} (h : s∈Icc 0 T) : 0 ≤ s*σ ∧ s*σ<1 :=
    ⟨mul_nonneg h.1 hs.le, (mul_le_of_le_one_left hs.le (h.2.trans ht1)).trans_lt hs1⟩
  have hfc : ContinuousOn F (Icc 0 T) := by
    intro s h
    have hr := hγb s h
    have h₁ := (radial_cost_deriv hA (norm_nonneg (γ s)) hr).continuousAt.comp_continuousWithinAt
      (f:=fun t : ℝ => ‖γ t‖) (hγ s h).norm
    have h₂ := (dist_deriv (hsx h).1 (hsx h).2).continuousAt.comp_continuousWithinAt
      (f:=fun t : ℝ => t*σ) (continuousWithinAt_id.mul continuousWithinAt_const : ContinuousWithinAt (fun t : ℝ => t*σ) (Icc 0 T) s)
    exact h₁.add (h₂.const_mul L)
  have hdiff (s : ℝ) (hi : s∈Ioo 0 T) : ∃ k : ℝ, HasDerivAt F k s ∧ 0≤k := by
    have h := Ioo_subset_Icc_self hi
    have hr := hγb s h
    have hbv : ‖B (γ s)‖=s*σ := by
      rw [hval s hi,norm_mul]; simp [Complex.norm_real,Real.norm_of_nonneg hi.1.le,Real.norm_of_nonneg hs.le]
    have h0 : γ s ≠ 0 := by intro H; rw [H,hB0,norm_zero] at hbv; linarith [mul_pos hi.1 hs]
    let v := A*diskStretch ‖γ s‖
    let f := v/Real.sinh v
    have hv : 0<v := mul_pos hA (div_pos (by linarith [norm_nonneg (γ s)]) (sub_pos.mpr hr))
    have hf : 0<f := div_pos hv (Real.sinh_pos_iff.mpr hv)
    have hr0 : 0<1-‖γ s‖^2 := by nlinarith [norm_nonneg (γ s),sq_lt_sq' (by linarith [norm_nonneg (γ s)] : -(1:ℝ)<‖γ s‖) hr]
    have hσ0 : 0<1-(s*σ)^2 := by nlinarith [sq_lt_sq' (by linarith [(hsx h).1] : -(1:ℝ)<s*σ) (hsx h).2]
    have H := hspeed s hi
    change f/L ≤ (1-‖γ s‖^2)*‖deriv B (γ s)‖/(1-‖B (γ s)‖^2) at H
    rw [hbv] at H
    have Hm := (div_le_div_iff₀ hL hσ0).mp H
    have hn := norm_nonneg (deriv B (γ s))
    have hd : 0<‖deriv B (γ s)‖ := by
      by_contra! he
      rw [le_antisymm he hn,mul_zero,zero_mul] at Hm
      linarith [mul_pos hf hσ0]
    have hγd := lift_hasDeriv ((hγ s h).continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hi) Ioo_subset_Icc_self))
      (hb _ hr) (norm_pos_iff.mp hd) (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hi) fun t ht' => hval t ht')
    obtain ⟨b,hb',hbb⟩ := ray_norm_deriv hγd h0
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le] at hbb
    have hbnd := (le_div_iff₀ hd).mp hbb
    have h₁ := (radial_cost_deriv hA (norm_nonneg (γ s)) hr).comp s hb'
    have h₂ := (dist_deriv (hsx h).1 (hsx h).2).comp s ((hasDerivAt_id' s).mul_const σ)
    have H' := h₁.add (h₂.const_mul L)
    refine ⟨_,H',?_⟩
    change 0 ≤ -(2/(1-‖γ s‖^2))*f*b+L*(2/(1-(s*σ)^2)*(1*σ))
    have h1 := mul_le_mul_of_nonneg_left hbnd (mul_nonneg hf.le hσ0.le)
    have h2 := mul_le_mul_of_nonneg_right Hm hs.le
    let R := 1-‖γ s‖^2
    let S := 1-(s*σ)^2
    let N := ‖deriv B (γ s)‖
    have HH : f*S*(b*N) ≤ R*N*L*σ := h1.trans h2
    have hp : 0<R*S*N := mul_pos (mul_pos hr0 hσ0) hd
    apply (mul_le_mul_iff_of_pos_right hp).mp
    rw [zero_mul]
    change 0 ≤ (-(2/R)*f*b+L*(2/S*(1*σ)))*(R*S*N)
    have he : (-(2/R)*f*b+L*(2/S*(1*σ)))*(R*S*N)=2*(R*N*L*σ-f*S*(b*N)) := by
      field_simp [show R≠0 from hr0.ne',show S≠0 from hσ0.ne']; ring
    rw [he]; linarith only [HH]
  have hm : MonotoneOn F (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hfc
    · intro s hs'; rw [interior_Icc] at hs'; obtain ⟨_,H,_⟩ := hdiff s hs'
      exact H.differentiableAt.differentiableWithinAt
    · intro s hs'; rw [interior_Icc] at hs'; obtain ⟨_,H,H'⟩ := hdiff s hs'
      simpa [H.deriv] using H'
  have H := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  change radialTail (A*diskStretch ‖γ 0‖)+L*diskDist (0*σ) ≤ radialTail (A*diskStretch ‖γ T‖)+L*diskDist (T*σ) at H
  simp only [hg0,norm_zero,zero_mul,hend,show diskStretch 0=1 by norm_num [diskStretch],mul_one,
    show diskDist 0=0 by norm_num [diskDist,diskStretch],mul_zero,add_zero] at H
  have hTσ := mul_le_of_le_one_left hs.le ht1
  have hdist : diskDist (T*σ) ≤ diskDist σ := by
    apply Real.log_le_log (div_pos (by linarith [(hsx (right_mem_Icc.mpr ht.le)).1]) (sub_pos.mpr (hsx (right_mem_Icc.mpr ht.le)).2))
    apply (div_le_div_iff₀ (sub_pos.mpr (hsx (right_mem_Icc.mpr ht.le)).2) (sub_pos.mpr hs1)).mpr
    nlinarith only [hTσ]
  rw [mul_comm A 1024] at H
  change radialTail A ≤ L*diskDist σ + _
  linarith [mul_le_mul_of_nonneg_left hdist hL.le]

private theorem first_radius {r : ℝ → ℝ} {R : ℝ} (hc : ContinuousOn r (Icc 0 1))
    (h0 : r 0<R) (h1 : R≤r 1) :
    ∃ T ∈ Ioc (0:ℝ) 1, r T=R ∧ ∀ s ∈ Ioo 0 T, r s≤R := by
  let S := (Icc (0:ℝ) 1) ∩ r ⁻¹' ({R}:Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc (show R∈Icc (r 0) (r 1) from ⟨h0.le,h1⟩)
  obtain ⟨T,hT,hmin⟩ := hS.exists_isMinOn (f:=id) ⟨t,ht,he⟩ continuousOn_id
  have hTR : r T=R := hT.2
  have ht0 : 0<T := lt_of_le_of_ne hT.1.1 (fun e => h0.ne (e ▸ hTR))
  refine ⟨T,⟨ht0,hT.1.2⟩,hTR,?_⟩
  intro s hs
  by_contra! h
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (hs.2.le.trans hT.1.2)
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hs.1.le (hc.mono hsub)
    (show R∈Icc (r 0) (r s) from ⟨h0.le,h.le⟩)
  exact (not_lt_of_ge (hmin (show w∈S from ⟨hsub hw,he⟩))) (hw.2.trans_lt hs.2)

private theorem log_disk_lower {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    2*((1-x)/(1+x)) ≤ -Real.log x := by
  let F := fun s : ℝ => -Real.log s-2*((1-s)/(1+s))
  have hd (s : ℝ) (hs : 0<s) := (Real.hasDerivAt_log hs.ne').neg.sub
    ((((hasDerivAt_id' s).const_sub 1).div ((hasDerivAt_id' s).const_add 1) (by linarith : 1+s ≠ 0)).const_mul 2)
  have H : AntitoneOn F (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ)) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hp : 0<s := interior_subset hs
    rw [(hd s hp).deriv]
    field_simp
    nlinarith [sq_nonneg (s-1)]
  have H' := H hx (show 0<(1:ℝ) by norm_num) hx1
  simp [F] at H'
  linarith

private theorem exp_pow_lower (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h n

private theorem tail_small {A : ℝ} (h : 1/30≤A) : radialTail (1024*A) ≤ 1/(10:ℝ)^8 := by
  have he := (exp_pow_lower 30).trans (Real.exp_le_exp.mpr (show (30:ℝ) ≤ 1024*A by linarith))
  let y := Real.exp (-(1024*A))
  have hy : 0<y := Real.exp_pos _
  have hys : y ≤ 1/(2:ℝ)^30 := by
    dsimp only [y]; rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hp : 0<1-y := by linarith
  have H := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0<1+y) hp)
  apply H.trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith

/-- The inverse radial-length error allows a factor 0.996 in the parameter q. -/
private theorem effective_scalar_gain {σ A : ℝ} (hs : 0<σ) (hs1 : σ<1)
    (hA : 1/30≤A) (hsq : (1-Real.sqrt σ)/(1+Real.sqrt σ) ≤ 7/25)
    (hq0 : 1/30 ≤ (1-Real.sqrt σ)/(1+Real.sqrt σ))
    (hseg : radialTail A ≤ (1+3/10000)*diskDist σ + radialTail (1024*A)) :
    4*(996/1000)*((1-Real.sqrt σ)/(1+Real.sqrt σ)) ≤ A := by
  let x := Real.sqrt σ
  let q := (1-x)/(1+x)
  have hx : 0<x := Real.sqrt_pos.mpr hs
  have hx2 : x^2=σ := Real.sq_sqrt hs.le
  have hx1 : x<1 := by nlinarith
  have hxp : 0<1+x := by linarith
  have hqid : q*(1+x)=1-x := (div_mul_cancel₀ _ hxp.ne')
  change 1/30≤q at hq0
  change q ≤ 7/25 at hsq
  have hxmin : 9/16≤x := by linarith [mul_le_mul_of_nonneg_right hsq hxp.le]
  have hsmin : 31/100≤σ := by nlinarith [sq_le_sq₀ (show 0≤(9/16:ℝ) by norm_num) hx.le |>.mpr hxmin]
  have hgap : 1-σ=q*(1+x)^2 := by nlinarith [congrArg (fun t : ℝ => t*(1+x)) hqid]
  have hqpos : 0≤q := by linarith
  have hg0 : q≤1-σ := by rw [hgap]; nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (1+x)^2 by nlinarith) hqpos]
  have hg4 : 1-σ≤4*q := by rw [hgap]; nlinarith [mul_le_mul_of_nonneg_left (show (1+x)^2 ≤ 4 by nlinarith [mul_nonneg (sub_nonneg.mpr hx1.le) hxp.le]) hqpos]
  have hD : diskDist σ ≤ 6 := by
    apply (Real.log_le_iff_le_exp (div_pos (by linarith) (sub_pos.mpr hs1))).mpr
    apply le_trans _ (exp_pow_lower 6)
    apply (div_le_iff₀ (sub_pos.mpr hs1)).mpr
    linarith
  let y := Real.exp (-A)
  have hy : 0<y := Real.exp_pos _
  have hy1 : y<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have logy : Real.log y= -A := Real.log_exp _
  have hσlog : 4*q ≤ -Real.log σ := by
    rw [← hx2,Real.log_pow]
    have H : 2*q ≤ -Real.log x := log_disk_lower hx hx1.le
    norm_num; linarith
  have hDy : diskDist y ≤ diskDist σ + 181/100000 := by
    change diskDist y ≤ _ at hseg
    linarith [tail_small hA]
  change 4*(996/1000)*q≤A
  by_cases hys : y≤σ
  · linarith [Real.log_le_log hy hys]
  have hh : 0<1-181/100000 := by norm_num
  have hδ : Real.exp (181/100000) ≤ 100182/100000 := by
    have h := Real.add_one_le_exp (-(181/100000:ℝ))
    rw [Real.exp_neg] at h
    have H : (1-181/100000)*Real.exp (181/100000) ≤ 1 := by
      calc _ ≤ (Real.exp (181/100000))⁻¹*Real.exp (181/100000) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
           _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    linarith
  have Hs : diskStretch y ≤ diskStretch σ*(100182/100000) := by
    have H := Real.exp_le_exp.mpr hDy
    unfold diskDist diskStretch at H
    rw [Real.exp_add,Real.exp_log (div_pos (by linarith : 0<1+y) (sub_pos.mpr hy1)),Real.exp_log
      (div_pos (by linarith : 0<1+σ) (sub_pos.mpr hs1))] at H
    exact H.trans (mul_le_mul_of_nonneg_left hδ (div_nonneg (by linarith) (sub_nonneg.mpr hs1.le)))
  have Hrel : y-σ ≤ (91/100000)*(1-σ^2) := by
    change (1+y)/(1-y) ≤ (1+σ)/(1-σ)*(100182/100000) at Hs
    rw [div_mul_eq_mul_div] at Hs
    have H := (div_le_div_iff₀ (sub_pos.mpr hy1) (sub_pos.mpr hs1)).mp Hs
    nlinarith [mul_nonneg (show 0≤y-σ by linarith) (show 0≤1+σ by linarith)]
  have Hdiff : y-σ ≤ (16/1000)*q*σ := by
    have Hcoef : (91/100000)*(1+σ)*4 ≤ (16/1000)*σ := by linarith
    nlinarith only [Hrel,mul_le_mul_of_nonneg_left hg4 (show 0≤(91/100000)*(1+σ) by positivity),
      mul_le_mul_of_nonneg_right Hcoef hqpos]
  have Hlog := Real.log_le_sub_one_of_pos (div_pos hy hs)
  rw [Real.log_div hy.ne' hs.ne'] at Hlog
  have Hshift : Real.log y-Real.log σ ≤ (16/1000)*q := Hlog.trans (by
    rw [sub_le_iff_le_add,div_le_iff₀ hs]; linarith)
  linarith

/-- Unconditional first-hit improvement for the near-boundary critical points on the
middle band. Its conclusion involves exactly the critical copies of the factorization. -/
theorem effective_first_hit_gain {n m : ℕ} (a : Fin n → ℂ) (lam : ℂ) (hlam : ‖lam‖=1)
    (ha : ∀ i, ‖a i‖<1) (u : Fin m → ℂ) (hu : ∀ j, ‖u j‖<1)
    {d : ℝ} (hd : (10:ℝ)^75 ≤ d) (hcollar : ∀ j, 1-‖u j‖^2 ≤ 15488/d)
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : ∀ w ∈ Metric.ball (0:ℂ) 1, q w ≠ 0)
    (hn : (univ : Finset (Fin n)).Nonempty)
    {σ : ℝ} (hs : 0<σ) (hs1 : σ<1) (hlo : 1/30 ≤ (1-Real.sqrt σ)/(1+Real.sqrt σ))
    (hhi : (1-Real.sqrt σ)/(1+Real.sqrt σ) ≤ 7/25)
    (hbase : (∏ j, ‖u j‖) ≤ Real.sqrt σ)
    (γ : ℝ → ℂ) (hcγ : ContinuousOn γ (Ico 0 1))
    (hγb : ∀ t ∈ Ico (0:ℝ) 1, γ t ∈ Metric.ball (0:ℂ) 1) (hγ0 : γ 0=0)
    (c : ℂ) (hc : c ∈ Metric.ball (0:ℂ) 1) (hlim : Tendsto γ (𝓝[<] 1) (𝓝 c)) (hend : ∃ j, u j=c) :
    let B := fun w => lam*∏ i, (w-a i)/(1-star (a i)*w)
    (∀ t ∈ Ico (0:ℝ) 1, B (γ t)=(t:ℂ)*(σ:ℂ)) →
    (∀ w ∈ Metric.ball (0:ℂ) 1, deriv B w = (∏ j, (w-u j)/(1-star (u j)*w))*q w) →
    4*(996/1000)*((1-Real.sqrt σ)/(1+Real.sqrt σ)) ≤ (259/250)*(-Real.log (∏ j, ‖u j‖)) := by
  classical
  intro B hval hfac
  let g := Function.update γ 1 c
  have hgc : ContinuousOn g (Icc 0 1) := by
    rw [show g = Function.update γ 1 c from rfl,continuousOn_update_iff,Icc_sdiff_right]
    exact ⟨hcγ,fun _ => hlim.mono_left (nhdsWithin_mono _ fun _ h => h.2)⟩
  have hg1 : g 1=c := Function.update_self ..
  have hg0 : g 0=0 := by simpa [g] using hγ0
  have hgb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖g t‖<1 := by
    rcases eq_or_lt_of_le ht.2 with he | h
    · rw [he,hg1]; exact mem_ball_zero_iff.mp hc
    · simpa [g,Function.update_of_ne h.ne] using mem_ball_zero_iff.mp (hγb t ⟨ht.1,h⟩)
  have hv (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : B (g t)=(t:ℂ)*(σ:ℂ) := by
    simpa [g,Function.update_of_ne ht.2.ne] using hval t ⟨ht.1.le,ht.2⟩
  have hmb {z : ℂ} (hz : ‖z‖<1) : z ∈ Metric.ball (0:ℂ) 1 := mem_ball_zero_iff.mpr hz
  have hprod {l : ℕ} (s : Fin l → ℂ) (hs : ∀ i, ‖s i‖<1) (w : ℂ) (hw : ‖w‖≤1) :
      AnalyticAt ℂ (fun v => ∏ i, (v-s i)/(1-star (s i)*v)) w := by
    obtain ⟨R,hR,H⟩ := DualSmale.Proofs.exists_radius_gt_one_blaschke univ s (fun i _ => hs i)
    have hd := DualSmale.Proofs.blaschke_differentiableOn_ball univ 1 s H
    simpa using hd.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hw.trans_lt hR)))
  have hB' (w : ℂ) (hw : ‖w‖≤1) : AnalyticAt ℂ B w := by
    change AnalyticAt ℂ (fun w => lam*∏ i, (w-a i)/(1-star (a i)*w)) w
    exact analyticAt_const.mul (hprod a ha w hw)

  obtain ⟨j,hj⟩ := hend
  have hm : (univ : Finset (Fin m)).Nonempty := ⟨j,mem_univ j⟩
  have hd0 : 0<d := by linarith
  have hsmall : 15488/d ≤ 1/10000 := (div_le_iff₀ hd0).mpr (by linarith)
  have hboundary (i) : 1023/1025 ≤ ‖u i‖ := by
    have h := (hcollar i).trans hsmall
    by_contra! h'
    have H := (sq_lt_sq₀ (norm_nonneg (u i)) (by norm_num : 0≤(1023/1025:ℝ))).mpr h'
    linarith
  have hp : 0 < ∏ i, ‖u i‖ := Finset.prod_pos (fun i _ => lt_of_lt_of_le (by norm_num) (hboundary i))
  let A := (259/250)*(-Real.log (∏ i, ‖u i‖))
  have hroot := Real.sqrt_nonneg σ
  have hroot' : Real.sqrt σ < 1 := by nlinarith [Real.sq_sqrt hs.le]
  have Hq := (le_div_iff₀ (show 0<1+Real.sqrt σ by positivity)).mp hlo
  have hA : 1/30 ≤ A := by
    dsimp [A]
    linarith [Real.log_le_sub_one_of_pos hp]
  obtain ⟨T,hT,he,hbefore⟩ := first_radius (r:=fun t => ‖g t‖) (R:=1023/1025) hgc.norm
    (by rw [hg0,norm_zero]; norm_num) (by rw [hg1,← hj]; exact hboundary j)
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) hT.2
  have hB0 := hval 0 (show (0:ℝ)∈Set.Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)
  rw [hγ0] at hB0
  simp only [Complex.ofReal_zero,zero_mul] at hB0
  have hseg := effective_ray_segment hs hs1 (by linarith : 0<A) hT.1 hT.2 (hgc.mono hsub) hg0 hB0
    (fun s h => hgb s (hsub h)) (fun z hz => (hB' z hz.le).differentiableAt)
    (fun s h => hv s ⟨h.1,h.2.trans_le hT.2⟩) (fun s h => by
      have hz := hgb s (hsub (Ioo_subset_Icc_self h))
      have H := effective_blaschke_tube a lam hlam ha u hu hn hm hd hcollar q hq hq0 hfac (g s) hz
        ((div_le_iff₀ (sub_pos.mpr hz)).mpr (by linarith [hbefore s h]))
      simpa [A,B,diskStretch,norm_prod] using H) (by rw [diskStretch,he]; norm_num)
  exact effective_scalar_gain hs hs1 hA hhi hlo hseg

end
end GoldbachGrunsky

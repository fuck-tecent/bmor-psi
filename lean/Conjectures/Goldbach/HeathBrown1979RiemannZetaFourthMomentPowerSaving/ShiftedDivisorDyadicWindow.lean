import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.SingleGaussOffDiag
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorMainTermCore
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace HeathBrown1979

open Real MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

noncomputable section

/-- In the offset coordinates `t = u+s`, the intersection with the time rectangle
is a single interval. Only the mass of the Gaussian remains after bounding its primitive. -/
theorem dyadicWindow_center_transfer {A B a b G K : ℝ} (hAB : A ≤ B) (hab : a ≤ b)
    (hG : 0 < G) (hK : 0 ≤ K) {E : ℝ → ℂ} (hc : ContinuousOn E (Icc a b))
    (hp : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → ‖∫ t in c..d, E t‖ ≤ K) :
    ‖∫ u in A..B, ∫ t in a..b, (Real.exp (-((t-u)/G)^2):ℂ)*E t‖ ≤
      Real.sqrt Real.pi*G*K := by
  classical
  let g (s : ℝ) := Real.exp (-(s/G)^2)
  let f := (Ioc a b).indicator E
  have hg (s : ℝ) : 0 < g s := Real.exp_pos _
  have hrepr : g = fun s : ℝ => Real.exp (-(1/G^2)*s^2) := by
    funext s; dsimp [g]; congr 1; ring
  have hgi : Integrable g := hrepr ▸ integrable_exp_neg_mul_sq (by positivity)
  have hmass : (∫ s, g s) = Real.sqrt Real.pi*G := by
    rw [hrepr,integral_gaussian,show Real.pi/(1/G^2)=Real.pi*G^2 by simp [div_eq_mul_inv],
      Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq hG.le]
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hf (x : ℝ) : ‖f x‖ ≤ max D 0 := by
    by_cases hx : x ∈ Ioc a b
    · simpa only [f,indicator_of_mem hx] using (hD x (Ioc_subset_Icc_self hx)).trans (le_max_left D 0)
    · simpa only [f,indicator_of_notMem hx,norm_zero] using le_max_right D 0
  have hfm : Measurable f := by
    convert (hc.mono Ioc_subset_Icc_self).measurable_piecewise
      (continuousOn_const (c := (0:ℂ))) measurableSet_Ioc using 1
    ext t; by_cases ht : t ∈ Ioc a b <;> simp [f,ht]
  let F (u s : ℝ) := (g s:ℂ)*f (s+u)
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc A B)).prod volume) := by
    refine ((hgi.mul_const (max D 0)).comp_snd _).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp
        ((by dsimp [g]; fun_prop : Continuous g).measurable.comp measurable_snd)).mul
          (hfm.comp (measurable_snd.add measurable_fst))).aestronglyMeasurable
    · change ‖(g p.2:ℂ)*f (p.2+p.1)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hg _)]
      exact mul_le_mul_of_nonneg_left (hf _) (hg _).le
  have he (u : ℝ) : (∫ s, F u s) = ∫ t in a..b, (g (t-u):ℂ)*E t := by
    let L (t : ℝ) := (g (t-u):ℂ)*f t
    have h : F u = fun s => L (s+u) := by funext s; simp [F,L]
    rw [h,integral_add_right_eq_self,intervalIntegral.integral_of_le hab]
    calc (∫ t, L t) = ∫ t, (Ioc a b).indicator (fun z => (g (z-u):ℂ)*E z) t := by
          apply integral_congr_ae; filter_upwards with t
          by_cases ht : t ∈ Ioc a b <;> simp [L,f,ht]
      _ = _ := integral_indicator measurableSet_Ioc
  have hinner (s : ℝ) : ‖∫ u in Ioc A B, f (u+s)‖ ≤ K := by
    rw [← intervalIntegral.integral_of_le hAB,intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le (by linarith : A+s ≤ B+s)]
    simp only [f,setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc]
    by_cases hm : max (A+s) a ≤ min (B+s) b
    · rw [← intervalIntegral.integral_of_le hm]
      exact hp _ _ (le_max_right ..) hm (min_le_right ..)
    · simp [Ioc_eq_empty_of_le (le_of_not_ge hm),hK]
  change ‖∫ u in A..B, ∫ t in a..b, (g (t-u):ℂ)*E t‖ ≤ _
  simp_rw [← he]
  rw [intervalIntegral.integral_of_le hAB,integral_integral_swap hi]
  refine (norm_integral_le_of_norm_le (hgi.mul_const K) (Eventually.of_forall fun s => ?_)).trans_eq ?_
  · simp only [F,integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hg s)]
    simpa only [add_comm s] using mul_le_mul_of_nonneg_left (hinner s) (hg s).le
  · rw [integral_mul_const,hmass]

/-- The reciprocal logarithmic slope extends analytically across ratio one. -/
def dyadicLogMean (r : ℝ) := (dslope Real.log 1 r)⁻¹

theorem dyadicLogMean_smooth {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ (⊤ : ℕ∞) dyadicLogMean r := by
  have hn : dslope Real.log 1 r ≠ 0 := by
    rcases eq_or_ne r 1 with rfl | h
    · simp [Real.deriv_log]
    · rw [dslope_of_ne _ h,slope_def_field]
      simp [Real.log_one,sub_ne_zero.mpr h,Real.log_ne_zero_of_pos_of_ne_one hr h]
  exact (((analyticAt_log hr).dslope 1).inv hn).contDiffAt

theorem dyadicLogMean_mul_log {r : ℝ} (hr : 1 < r) :
    dyadicLogMean r * Real.log r = r-1 := by
  rw [dyadicLogMean, dslope_of_ne _ hr.ne',slope_def_field,Real.log_one,sub_zero]
  field_simp [(Real.log_pos hr).ne']

/-- On the full support of a surviving test, the integration-by-parts multiplier
is at most `6 M / h`; there is no Gaussian width in this amplitude. -/
theorem dyadicWindow_inv_log_le {M h x : ℝ} (hM : 0 < M) (hh : 0 < h) (hhM : h ≤ M/4)
    (hx : x ∈ Icc (M/2) (4*M)) : 1/Real.log ((x+h)/x) ≤ 6*M/h := by
  have hx0 : 0 < x := by linarith only [hM,hx.1]
  have hx' := add_pos hx0 hh
  have hlog : h/(x+h) ≤ Real.log ((x+h)/x) := by
    calc h/(x+h) = 1-((x+h)/x)⁻¹ := by field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos (div_pos hx' hx0)
  calc _ ≤ 1/(h/(x+h)) := one_div_le_one_div_of_le (div_pos hh hx') hlog
    _ = (x+h)/h := by simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hM,hx.2,hhM]) hh.le

theorem dyadicWindow_partial_bound {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℕ) : ∃ C : ℝ, ∀ p ∈ Icc (0:ℝ) (1/4), ∀ y ∈ Icc (1/2:ℝ) 4,
      ‖iteratedDeriv k (fun v => f (p,v)) y‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1/4)).prod
    (isCompact_Icc (a := (1/2:ℝ)) (b := 4))).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨C,fun p hp y hy => ?_⟩
  let l := ContinuousLinearMap.inr ℝ ℝ ℝ
  let F (z : ℝ × ℝ) := f ((p,0)+z)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hf.comp (contDiff_const.add contDiff_id)
  have hfun : (fun v => f (p,v)) = F ∘ l := by ext v; simp [F,l]
  rw [hfun,← norm_iteratedFDeriv_eq_norm_iteratedDeriv,l.iteratedFDeriv_comp_right hF _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hnorm : ‖iteratedFDeriv ℝ k F (l y)‖ ≤ C := by
    dsimp [F]; rw [iteratedFDeriv_comp_add_left]
    simpa [l] using hC (p,y) ⟨hp,hy⟩
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hnorm
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    pow_le_one₀ (norm_nonneg l) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ) (n := k)

theorem dyadicWindow_rescale_deriv {F : ℝ → ℝ} (hs : ContDiff ℝ 4 F)
    {C c M : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hM : 0 < M)
    (hz : ∀ y ∉ Icc (1/2:ℝ) 4, F y = 0)
    (hj : ∀ y ∈ Icc (1/2:ℝ) 4, ∀ k : ℕ, k ≤ 4 → ‖iteratedDeriv k F y‖ ≤ C)
    {k : ℕ} (hk : k ≤ 4) (x : ℝ) :
    ‖iteratedDeriv k (fun v => ((c*F (M⁻¹*v):ℝ):ℂ)) x‖ ≤ (c*C)*M^(-(k:ℝ)) := by
  have hle : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk
  have hloc : ‖iteratedDeriv k F (M⁻¹*x)‖ ≤ C := by
    by_cases h : M⁻¹*x ∈ Icc (1/2:ℝ) 4
    · exact hj _ h k hk
    · have he : F =ᶠ[𝓝 (M⁻¹*x)] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with y hy
        exact hz y hy
      rw [he.iteratedDeriv_eq k]
      simpa [iteratedDeriv_const] using hC
  have hs' : ContDiff ℝ 4 (fun v => c*F (M⁻¹*v)) :=
    contDiff_const.mul (hs.comp (contDiff_const.mul contDiff_id))
  change ‖iteratedDeriv k (Complex.ofRealLI ∘ fun v => c*F (M⁻¹*v)) x‖ ≤ _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    hs'.contDiffAt hle,norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (hs.of_le hle),norm_mul,norm_mul,norm_pow,Real.norm_eq_abs c,
    abs_of_nonneg hc,Real.norm_eq_abs M⁻¹,abs_of_pos (inv_pos.mpr hM),Real.rpow_neg hM.le,
    Real.rpow_natCast,← inv_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hloc (by positivity)) hc).trans_eq (by ring)

def dyadicWindowPhase (h : ℕ) (t x : ℝ) : ℂ :=
  (((x+(h:ℝ))/x : ℝ):ℂ)^((t:ℂ)*Complex.I)

def dyadicWindowFunctional (h : ℕ) (M : ℝ) (f : ℝ → ℂ) : ℂ :=
  (∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊,
    ((m.divisors.card*(m+h).divisors.card : ℕ):ℂ)*f m) -
  ∫ x in (M/2)..(4*M), f x *
    ((estermannC2 h : ℂ)*(Real.log x)^2+(estermannC1 h : ℂ)*Real.log x+(estermannC0 h : ℂ))

private def dwPoly (h : ℕ) (x : ℝ) : ℂ :=
  (estermannC2 h : ℂ)*(Real.log x)^2+(estermannC1 h : ℂ)*Real.log x+(estermannC0 h : ℂ)

private def dwCount (h m : ℕ) : ℂ := ((m.divisors.card*(m+h).divisors.card : ℕ):ℂ)

private lemma dwPoly_cont (h : ℕ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (dwPoly h) (Icc a b) := by
  have hl := Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono (show Icc a b ⊆ {0}ᶜ from fun _ hx => (ha.trans_le hx.1).ne'))
  exact ((continuousOn_const.mul (hl.pow _)).add (continuousOn_const.mul hl)).add continuousOn_const

private lemma dwBounds {M : ℝ} (hM : 4 ≤ M) :
    Icc (M/2) (4*M) ⊆ Ici 1 := fun x hx => by change 1 ≤ x; linarith only [hx.1,hM]

private lemma dwFunctional_parts {a b M : ℝ} (hM : 4 ≤ M) (hab : a ≤ b) (h : ℕ)
    (f : ℝ → ℝ → ℂ) (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Ici 1)) :
    (∫ t in a..b, dyadicWindowFunctional h M (f t)) =
      dyadicWindowFunctional h M (fun x => ∫ t in a..b, f t x) := by
  let S := Finset.Icc 1 ⌊4*M⌋₊
  let D (m : ℕ) (t : ℝ) := dwCount h m * f t m
  let P (t x : ℝ) := f t x * dwPoly h x
  have hMc : M/2 ≤ 4*M := by linarith only [hM]
  have hD (m : ℕ) (hm : m ∈ S) : IntervalIntegrable (D m) volume a b := by
    have hm' : (m:ℝ) ∈ Ici 1 := by change 1 ≤ (m:ℝ); exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((continuousOn_const.mul (hc.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ ht => ⟨ht,hm'⟩)).integrableOn_Icc)
  have hP : ContinuousOn (Function.uncurry P) (Icc a b ×ˢ Icc (M/2) (4*M)) :=
    (hc.mono (prod_mono Subset.rfl (dwBounds hM))).mul
      ((dwPoly_cont h (by linarith only [hM] : 0<M/2)).comp continuous_snd.continuousOn
        (fun _ (hp : _ ∈ Icc a b ×ˢ Icc (M/2) (4*M)) => hp.2))
  have hDS : IntervalIntegrable (fun t => ∑ m ∈ S, D m t) volume a b := by
    rw [show (fun t => ∑ m ∈ S, D m t) = ∑ m ∈ S, D m from funext fun _ => (Finset.sum_apply ..).symm]
    exact IntervalIntegrable.sum _ hD
  change (∫ t in a..b, (∑ m ∈ S, D m t) - ∫ x in (M/2)..(4*M), P t x) = _
  rw [intervalIntegral.integral_sub hDS ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (continuousOn_intervalIntegral_left hMc hP).integrableOn_Icc),intervalIntegral.integral_finsetSum hD,
    ← intervalIntegral_swap_of_continuousOn hab hMc hP]
  simp only [D,P,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
  rfl

theorem dyadicWindowFunctional_cont {a b M : ℝ} (hM : 4 ≤ M) (h : ℕ)
    {f : ℝ → ℝ → ℂ} (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Ici 1)) :
    ContinuousOn (fun t => dyadicWindowFunctional h M (f t)) (Icc a b) := by
  apply ContinuousOn.sub
  · refine continuousOn_finsetSum _ (fun m hm => continuousOn_const.mul ?_)
    have hm' : (m:ℝ) ∈ Ici 1 := by change 1 ≤ (m:ℝ); exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht,hm'⟩
  · apply continuousOn_intervalIntegral_left (by linarith only [hM])
    exact (hc.mono (prod_mono Subset.rfl (dwBounds hM))).mul
      ((dwPoly_cont h (by linarith only [hM] : 0<M/2)).comp continuous_snd.continuousOn
        (fun _ (hp : _ ∈ Icc a b ×ˢ Icc (M/2) (4*M)) => hp.2))

private lemma dwFunctional_congr {M : ℝ} (hM : 4 ≤ M) (h : ℕ) {f g : ℝ → ℂ}
    (he : EqOn f g (Ici 1)) : dyadicWindowFunctional h M f = dyadicWindowFunctional h M g := by
  have hab : M/2 ≤ 4*M := by linarith only [hM]
  unfold dyadicWindowFunctional
  congr 1
  · exact Finset.sum_congr rfl fun m hm => congrArg (_ * ·) (he (show (1:ℝ) ≤ m by
      exact_mod_cast (Finset.mem_Icc.mp hm).1))
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact congrArg (· * _) (he (dwBounds hM hx))

private lemma dwFunctional_linear {M : ℝ} (hM : 4 ≤ M) (h : ℕ) (f g k : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (M/2) (4*M))) (hg : ContinuousOn g (Icc (M/2) (4*M)))
    (hk : ContinuousOn k (Icc (M/2) (4*M))) :
    dyadicWindowFunctional h M (fun x => (f x-g x-k x)/Complex.I) =
      (dyadicWindowFunctional h M f - dyadicWindowFunctional h M g - dyadicWindowFunctional h M k)/Complex.I := by
  have hab : M/2 ≤ 4*M := by linarith
  have hi {l : ℝ → ℂ} (hl : ContinuousOn l (Icc (M/2) (4*M))) :
      IntervalIntegrable (fun x => l x*dwPoly h x) volume (M/2) (4*M) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hl.mul (dwPoly_cont h (by linarith only [hM]))).integrableOn_Icc)
  let S := Finset.Icc 1 ⌊4*M⌋₊
  change ((∑ m ∈ S, dwCount h m*((f m-g m-k m)/Complex.I)) -
    ∫ x in (M/2)..(4*M), ((f x-g x-k x)/Complex.I)*dwPoly h x) = _
  have hs (m : ℕ) : dwCount h m*((f m-g m-k m)/Complex.I) =
      (dwCount h m*f m-dwCount h m*g m-dwCount h m*k m)/Complex.I := by ring
  have hp (x : ℝ) : ((f x-g x-k x)/Complex.I)*dwPoly h x =
      (f x*dwPoly h x-g x*dwPoly h x-k x*dwPoly h x)/Complex.I := by ring
  simp only [hs,hp,← Finset.sum_div,Finset.sum_sub_distrib,intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((hi hf).sub (hi hg)) (hi hk),intervalIntegral.integral_sub (hi hf) (hi hg)]
  dsimp [dyadicWindowFunctional,S,dwCount,dwPoly]
  ring

theorem dyadicWindowPhase_cont (h : ℕ) (a b : ℝ) :
    ContinuousOn (Function.uncurry (dyadicWindowPhase h)) (Icc a b ×ˢ Ici 1) := by
  let F (p : ℝ × ℝ) := Complex.exp ((Real.log ((p.2+h)/p.2):ℂ)*((p.1:ℂ)*Complex.I))
  have hc : ContinuousOn F (Icc a b ×ˢ Ici 1) := by
    intro ⟨t,x⟩ hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx.2
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuous_exp.continuousAt.comp
    apply ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
      ((Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).mul continuousAt_const)
    fun_prop (disch := (dsimp; positivity))
  refine hc.congr (fun ⟨t,x⟩ hx => ?_)
  have hx0 : 0 < x := zero_lt_one.trans_le hx.2
  have hr : 0 < (x+(h:ℝ))/x := by positivity
  simp only [Function.uncurry,dyadicWindowPhase,F,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.ofReal_log hr.le]

def dyadicWindowAct (h : ℕ) (M : ℝ) (W : ℝ → ℝ → ℂ) (t : ℝ) :=
  dyadicWindowFunctional h M (fun x => W t x*dyadicWindowPhase h t x)

/-- Integrate by parts before applying the discrepancy functional. The endpoint
and differentiated test use the *same* divisor sum minus Estermann integral. -/
theorem dyadicWindowFunctional_ibp {a b M : ℝ} {h : ℕ} (hM : 4 ≤ M) (hh : 1 ≤ h) (hab : a ≤ b)
    {W Q D : ℝ → ℝ → ℂ}
    (hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Ici 1))
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ Ici 1))
    (hD : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ Ici 1))
    (he : ∀ t ∈ Icc a b, ∀ x ∈ Ici (1:ℝ), W t x = (Real.log ((x+(h:ℝ))/x):ℂ)*Q t x)
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ Ici (1:ℝ), HasDerivAt (fun v : ℝ => Q v x) (D t x) t) :
    (∫ t in a..b, dyadicWindowAct h M W t) = (dyadicWindowAct h M Q b - dyadicWindowAct h M Q a -
      ∫ t in a..b, dyadicWindowAct h M D t)/Complex.I := by
  let p := dyadicWindowPhase h
  let F (q : ℝ → ℝ → ℂ) (t x : ℝ) := q t x*p t x
  have hc {q : ℝ → ℝ → ℂ} (hq : ContinuousOn (Function.uncurry q) (Icc a b ×ˢ Ici 1)) :
      ContinuousOn (Function.uncurry (F q)) (Icc a b ×ˢ Ici 1) := hq.mul (dyadicWindowPhase_cont h a b)
  have hc' : ContinuousOn (Function.uncurry (F D)) (Icc a b ×ˢ Icc (M/2) (4*M)) :=
    (hc (q := D) hD).mono (prod_mono Subset.rfl (dwBounds hM))
  have hv (t) (ht : t ∈ Icc a b) : ContinuousOn (F Q t) (Icc (M/2) (4*M)) :=
    (hc (q := Q) hQ).comp (f := fun x : ℝ => (t,x))
      (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht,dwBounds hM hx⟩
  have hpt (x : ℝ) (hx : x ∈ Ici 1) :
      (∫ t in a..b, F W t x) = (F Q b x - F Q a x - (∫ t in a..b, F D t x))/Complex.I := by
    let freq := Real.log ((x+(h:ℝ))/x)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hh0 : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0<h)
    have hr : 1 < (x+(h:ℝ))/x := (lt_div_iff₀ hx0).mpr (by linarith)
    have hω : 0 < freq := Real.log_pos hr
    let e (t : ℝ) := Complex.exp (((freq*t:ℝ):ℂ)*Complex.I)
    have hp (t : ℝ) : p t x = e t := by
      dsimp [p,dyadicWindowPhase,e,freq]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne'),
        ← Complex.ofReal_log (zero_lt_one.trans hr).le]
      push_cast; congr 1; ring
    have hid := ibp_osc_one (F := fun t => Q t x) (F' := fun t => D t x) hab hω.ne'
      (fun t ht => hd t (by simpa only [uIcc_of_le hab] using ht) x hx)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hD.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht,hx⟩).integrableOn_Icc))
    change (∫ t in a..b, Q t x*e t) =
      (Q b x*e b-Q a x*e a)/((freq:ℂ)*Complex.I)-(1/((freq:ℂ)*Complex.I))*(∫ t in a..b, D t x*e t) at hid
    dsimp only [F]; simp_rw [hp]
    rw [intervalIntegral.integral_congr (g := fun t => (freq:ℂ)*(Q t x*e t)) (fun t ht => by
      rw [he t (by simpa only [uIcc_of_le hab] using ht) x hx]; exact mul_assoc ..),
      intervalIntegral.integral_const_mul,hid]
    field_simp [Complex.ofReal_ne_zero.mpr hω.ne',Complex.I_ne_zero]
  change (∫ t in a..b, dyadicWindowFunctional h M (F W t)) =
    (dyadicWindowFunctional h M (F Q b) - dyadicWindowFunctional h M (F Q a) -
      ∫ t in a..b, dyadicWindowFunctional h M (F D t))/Complex.I
  rw [dwFunctional_parts hM hab h _ (hc hW),dwFunctional_parts hM hab h _ (hc hD),
    dwFunctional_congr hM h (fun _ hx => hpt _ hx),dwFunctional_linear hM h _ _ _ (hv b ⟨hab,le_rfl⟩) (hv a ⟨le_rfl,hab⟩)
      (continuousOn_intervalIntegral_right hab hc')]

theorem dyadicWindowAct_const_mul (h : ℕ) (M t : ℝ) (D : ℝ → ℝ → ℂ) (k : ℝ → ℂ) :
    dyadicWindowAct h M (fun t x => k t*D t x) t = k t*dyadicWindowAct h M D t := by
  unfold dyadicWindowAct dyadicWindowFunctional
  rw [mul_sub,Finset.mul_sum,← intervalIntegral.integral_const_mul]
  congr 1
  · apply Finset.sum_congr rfl; intros; ring
  · apply intervalIntegral.integral_congr; intro x _; dsimp only []; ring

theorem dyadicWindow_center_cont {a b A B G : ℝ} (hab : a ≤ b) {F : ℝ → ℂ} (hc : ContinuousOn F (Icc a b)) :
    ContinuousOn (fun u => ∫ t in a..b, (Real.exp (-((t-u)/G)^2):ℂ)*F t) (Icc A B) := by
  apply continuousOn_intervalIntegral_left hab
  exact ((Complex.continuous_ofReal.comp (by fun_prop : Continuous
    (fun p : ℝ × ℝ => Real.exp (-((p.2-p.1)/G)^2)))).continuousOn.mul
      (hc.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ Icc A B ×ˢ Icc a b) => hp.2)))

theorem dyadicWindow_normalized_block {T M K : ℝ} {h : ℕ} (hT : 0 < T) (hM : 4 ≤ M) (hh : 1 ≤ h)
    {W Q D : ℝ → ℝ → ℂ}
    (hW : ContinuousOn (Function.uncurry W) (Icc (T/8) (3*T) ×ˢ Ici 1))
    (hQ : ContinuousOn (Function.uncurry Q) (Icc (T/8) (3*T) ×ˢ Ici 1))
    (hD : ContinuousOn (Function.uncurry D) (Icc (T/8) (3*T) ×ˢ Ici 1))
    (he : ∀ t ∈ Icc (T/8) (3*T), ∀ x ∈ Ici 1, W t x = (Real.log ((x+h)/x):ℂ)*Q t x)
    (hd : ∀ t ∈ Icc (T/8) (3*T), ∀ x ∈ Ici 1, HasDerivAt (fun v => Q v x) (D t x) t)
    (hK : 0 ≤ K) (hQK : ∀ t ∈ Icc (T/8) (3*T), ‖dyadicWindowAct h M Q t‖ ≤ K)
    (hDK : ∀ t ∈ Icc (T/8) (3*T), ‖dyadicWindowAct h M D t‖ ≤ (16/T)*K) :
    let G := T^(7/8:ℝ)
    let E := fun u => ∫ t in (T/8)..(3*T), (Real.exp (-((t-u)/G)^2):ℂ)*dyadicWindowAct h M W t
    ContinuousOn E (Icc (T/2) T) ∧
      ‖((1/(Real.sqrt Real.pi*G):ℝ):ℂ) * ∫ u in (T/2)..T, E u‖ ≤ 50*K := by
  intro G E
  have hg : 0 < G := Real.rpow_pos_of_pos hT _
  have hs : 0 < Real.sqrt Real.pi*G := by positivity
  have hab : T/8 ≤ 3*T := by linarith
  have hc : ContinuousOn (dyadicWindowAct h M W) (Icc (T/8) (3*T)) :=
    dyadicWindowFunctional_cont hM h (hW.mul (dyadicWindowPhase_cont h (T/8) (3*T)))
  refine ⟨dyadicWindow_center_cont hab hc,?_⟩
  have hprim (a b : ℝ) (ha : T/8 ≤ a) (hab' : a ≤ b) (hb : b ≤ 3*T) :
      ‖∫ t in a..b, dyadicWindowAct h M W t‖ ≤ 50*K := by
    have hsub := Icc_subset_Icc ha hb
    have hsub' := prod_mono hsub (Subset.rfl : Ici (1:ℝ) ⊆ Ici 1)
    have hi := dyadicWindowFunctional_ibp hM hh hab' (hW.mono hsub') (hQ.mono hsub') (hD.mono hsub')
      (fun t ht => he t (hsub ht)) (fun t ht => hd t (hsub ht))
    change (∫ t in a..b, dyadicWindowAct h M W t) = (dyadicWindowAct h M Q b - dyadicWindowAct h M Q a -
      ∫ t in a..b, dyadicWindowAct h M D t)/Complex.I at hi
    rw [hi,norm_div,Complex.norm_I,div_one]
    have hk := intervalIntegral.norm_integral_le_of_norm_le_const (f := dyadicWindowAct h M D)
      (C := (16/T)*K) (fun t (ht : t ∈ uIoc a b) => hDK t (hsub (by
        rw [uIoc_of_le hab'] at ht; exact Ioc_subset_Icc_self ht)))
    rw [abs_of_nonneg (sub_nonneg.mpr hab')] at hk
    have hk' := hk.trans (mul_le_mul_of_nonneg_left (by linarith only [ha,hb,hT] : b-a ≤ 3*T) (by positivity))
    have hx : (16/T*K)*(3*T)=48*K := by field_simp; ring
    rw [hx] at hk'
    exact (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add
      (hQK b ⟨ha.trans hab',hb⟩) (hQK a ⟨ha,hab'.trans hb⟩))) hk').trans_eq (by ring))
  have ht := dyadicWindow_center_transfer (A := T/2) (B := T) (by linarith) hab hg (by positivity) hc hprim
  change ‖((1/(Real.sqrt Real.pi*G):ℝ):ℂ) * _‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by field_simp)

end

end HeathBrown1979

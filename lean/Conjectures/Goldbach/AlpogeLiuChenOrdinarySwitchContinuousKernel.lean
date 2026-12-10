import Mathlib

open Real Set MeasureTheory

namespace SwitchKernel

private noncomputable def J (a b : ℝ) :=
  if 2*a < b then log ((b-a)/a)/b else 0

private theorem monoJ {a : ℝ} (ha : 0 < a) : MonotoneOn (J a) (Icc (2*a) (3*a)) := by
  let f (b : ℝ) := log ((b-a)/a)/b
  have hd (b : ℝ) (hb : b ∈ Icc (2*a) (3*a)) :
      HasDerivAt f ((b/(b-a)-log ((b-a)/a))/b^2) b := by
    have hba : 0 < b-a := by linarith [hb.1]
    have hb0 : 0 < b := by linarith
    have d := (((hasDerivAt_id b).sub_const a).div_const a).log (div_pos hba ha).ne'
    convert d.div (hasDerivAt_id b) hb0.ne' using 1
    · rfl
    · simp only [id_eq]
      field_simp [ha.ne',hba.ne',hb0.ne']
  have hf : MonotoneOn f (Icc (2*a) (3*a)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun b hb ↦ (hd b hb).continuousAt.continuousWithinAt
    · exact fun b hb ↦ (hd b (interior_subset hb)).differentiableAt.differentiableWithinAt
    intro b hb
    have h := interior_subset hb
    rw [(hd b h).deriv]
    apply div_nonneg _ (sq_nonneg _)
    have hdif : 0 < b-a := by linarith [h.1]
    have hr : (b-a)/a ≤ 2 := (div_le_iff₀ ha).2 (by linarith [h.2])
    have hlog := Real.log_le_sub_one_of_pos (div_pos hdif ha)
    have hr' : 1 ≤ b/(b-a) := (le_div_iff₀ hdif).2 (by linarith)
    linarith
  have heq (b) (hb : b ∈ Icc (2*a) (3*a)) : J a b = f b := by
    obtain h | h := (hb.1).eq_or_lt
    · subst b
      simp [J,f,show 2*a-a=a by ring,ha.ne']
    · simp [J,f,h]
  exact fun x hx y hy hxy ↦ by rw [heq x hx, heq y hy]; exact hf hx hy hxy

private noncomputable def F (c T : ℝ) (W : ℝ → ℝ) (x v : ℝ) : ℝ :=
  (Icc T (v/c/T)).indicator (fun z ↦ W v * (z*log z*(log (v/c)-log z))⁻¹) x

private theorem fiber {T w : ℝ} (hT : 1 < T) (hw : 0 < w) :
    (∫ x in Icc T (w/T), (x*log x*(log w-log x))⁻¹) = 2*J (log T) (log w) := by
  have hT0 : 0 < T := by linarith
  have ha := Real.log_pos hT
  have hU : 0 < w/T := div_pos hw hT0
  have hu := Real.log_div hw.ne' hT0.ne'
  have equiv : T < w/T ↔ 2*log T < log w := by
    rw [← Real.log_lt_log_iff hT0 hU, hu]
    constructor <;> intro h <;> linarith
  by_cases h : T ≤ w/T
  · have hb : 0 < log w := by
      have := Real.log_le_log hT0 h
      linarith
    have hlog (x) (hx : x ∈ Icc T (w/T)) : 0 < log x ∧ 0 < log w-log x := by
      have hx0 : 0 < x := hT0.trans_le hx.1
      have hu' := Real.log_le_log hx0 hx.2
      exact ⟨Real.log_pos (hT.trans_le hx.1),by linarith⟩
    have d (x) (hx : x ∈ Icc T (w/T)) :
        HasDerivAt (fun z ↦ (log (log z) - log (log w-log z))/log w)
          ((x*log x*(log w-log x))⁻¹) x := by
      have hl := hlog x hx
      have hx0 := hT0.trans_le hx.1
      have dx := Real.hasDerivAt_log hx0.ne'
      have d1 := dx.log hl.1.ne'
      have d2 := (dx.const_sub (log w)).log hl.2.ne'
      convert (d1.sub d2).div_const (log w) using 1
      field_simp [hl.1.ne',hl.2.ne',hx0.ne',hb.ne']
      ring
    have cont : ContinuousOn (fun x ↦ (x*log x*(log w-log x))⁻¹) (Icc T (w/T)) := by
      intro x hx
      have hl := hlog x hx
      have hx0 := hT0.trans_le hx.1
      exact (((continuousAt_id.mul (Real.continuousAt_log hx0.ne')).mul
        (continuousAt_const.sub (Real.continuousAt_log hx0.ne'))).inv₀
          (mul_ne_zero (mul_ne_zero hx0.ne' hl.1.ne') hl.2.ne')).continuousWithinAt
    rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le h]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ d x (by rwa [uIcc_of_le h] at hx))
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le h]))]
    rcases h.eq_or_lt with he | hl
    · rw [← he]
      simp [J,show ¬ 2*log T < log w from fun h ↦ (equiv.mpr h).ne he]
    · rw [J,ite_eq_left (equiv.mp hl),hu,sub_sub_cancel,Real.log_div (by linarith [equiv.mp hl] : log w-log T ≠ 0) ha.ne']
      ring
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h), setIntegral_empty,J,ite_eq_right (fun hh ↦ h (equiv.mpr hh).le),mul_zero]


private theorem intF {c T B : ℝ} {W : ℝ → ℝ} (hc : 0 < c) (hT : 1 < T)
    (hW : Continuous W) (hs : ∀ v, v ∉ Icc 0 B → W v = 0) :
    Integrable (Function.uncurry (F c T W)) (volume.prod volume) := by
  let D : Set (ℝ × ℝ) := {z | T ≤ z.1 ∧ z.1 ≤ z.2/c/T ∧ z.2 ∈ Icc 0 B}
  let g (z : ℝ × ℝ) := W z.2 * (z.1 * log z.1 * (log (z.2/c) - log z.1))⁻¹
  have hT0 : 0 < T := by linarith
  have hclosed : IsClosed D :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst ((continuous_snd.div_const c).div_const T)).inter
        (isClosed_Icc.preimage continuous_snd))
  have compact : IsCompact D := by
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
      (s := Icc T (B/c/T) ×ˢ Icc (0 : ℝ) B)
    intro z hz
    exact ⟨⟨hz.1,hz.2.1.trans (by gcongr; exact hz.2.2.2)⟩,hz.2.2⟩
  have cont : ContinuousOn g D := by
    intro z hz
    have hx := hT.trans_le hz.1
    have hx0 : 0 < z.1 := by linarith
    have hxt := (le_div_iff₀ hT0).mp hz.2.1
    have hw : z.1 < z.2/c := lt_of_lt_of_le (lt_mul_of_one_lt_right hx0 hT) hxt
    have hw0 : 0 < z.2/c := hx0.trans hw
    have hn := (Real.log_lt_log hx0 hw)
    have hden := mul_ne_zero (mul_ne_zero hx0.ne' (Real.log_pos hx).ne') (sub_pos.mpr hn).ne'
    apply ContinuousAt.continuousWithinAt
    dsimp only [g]
    fun_prop (disch := first | assumption | positivity)
  have eqn : Function.uncurry (F c T W) = D.indicator g := by
    funext z
    by_cases hw : z.2 ∈ Icc 0 B
    · by_cases hx : z.1 ∈ Icc T (z.2/c/T)
      · have hz : z ∈ D := ⟨hx.1,hx.2,hw⟩
        simp [Function.uncurry,F,hx,hz,g]
      · have hz : z ∉ D := fun h ↦ hx ⟨h.1,h.2.1⟩
        simp [Function.uncurry,F,hx,hz]
    · have hz : z ∉ D := fun h ↦ hw h.2.2
      simp [Function.uncurry,F,hs _ hw,hz]
  rw [eqn,integrable_indicator_iff hclosed.measurableSet]
  exact cont.integrableOn_compact compact

private theorem leftSlice {c T x : ℝ} (W : ℝ → ℝ) (hc : 0 < c) (hT : 1 < T) (hx : T ≤ x) :
    (∫ y in Ici T, W (c*x*y)/(log x*log y)) = c⁻¹ * ∫ v, F c T W x v := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := hT0.trans_le hx
  have hcx := mul_pos hc hx0
  let g (v : ℝ) := W v * (x * log x * (log (v/c)-log x))⁻¹
  have eqF : F c T W x = (Ici (c*x*T)).indicator g := by
    funext v
    have heq : x ∈ Icc T (v/c/T) ↔ c*x*T ≤ v := by
      rw [mem_Icc,and_iff_right hx, le_div_iff₀ hT0,le_div_iff₀ hc]
      ring_nf
    by_cases h : c*x*T ≤ v
    · simp [F,g,heq.mpr h, show v ∈ Ici (c*x*T) from h]
    · unfold F
      rw [indicator_of_notMem (mt heq.mp h),indicator_of_notMem (show v ∉ Ici (c*x*T) from h)]
  rw [eqF,integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
      ← restrict_Ioi_eq_restrict_Ici]
  have changeVar := integral_comp_mul_left_Ioi g T hcx
  rw [smul_eq_mul] at changeVar
  calc
    _ = ∫ y in Ioi T, x * g (c*x*y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hy0 : 0 < y := hT0.trans hy
      have e : c*x*y/c = x*y := by field_simp
      simp only [g,e,Real.log_mul hx0.ne' hy0.ne',add_sub_cancel_left]
      field_simp
    _ = _ := by rw [integral_const_mul,changeVar]; field_simp

private theorem rightSlice {c T v : ℝ} (W : ℝ → ℝ) (hc : 0 < c) (hT : 1 < T) :
    (∫ x, F c T W x v) =
      (Ioi (0 : ℝ)).indicator (fun z ↦ 2*(W z*J (log T) (log (z/c)))) v := by
  change (∫ x, (Icc T (v/c/T)).indicator _ x) = _
  rw [integral_indicator measurableSet_Icc,integral_const_mul]
  by_cases hv : 0 < v
  · rw [fiber hT (div_pos hv hc),indicator_of_mem (show v ∈ Ioi 0 from hv)]
    ring
  · have hU : v/c/T ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv) hc.le) (by linarith)
    rw [Icc_eq_empty_of_lt (by linarith : v/c/T < T),setIntegral_empty,mul_zero,
        indicator_of_notMem (show v ∉ Ioi 0 from hv)]

private theorem identity {c T B : ℝ} {W : ℝ → ℝ} (hc : 0 < c) (hT : 1 < T)
    (hW : Continuous W) (hs : ∀ v, v ∉ Icc 0 B → W v = 0) :
    (1/2 : ℝ)*(∫ x in Ici T, ∫ y in Ici T, W (c*x*y)/(log x*log y)) =
      c⁻¹*(∫ v in Ioi 0, W v*J (log T) (log (v/c))) := by
  have extF : (Ici T).indicator (fun x ↦ ∫ v, F c T W x v) = fun x ↦ ∫ v, F c T W x v := by
    funext x
    by_cases hx : x ∈ Ici T
    · exact indicator_of_mem hx _
    · have heq (v : ℝ) : x ∉ Icc T (v/c/T) := fun h ↦ hx h.1
      simp [indicator_of_notMem hx,F,heq]
  have e := setIntegral_congr_fun (μ := volume) measurableSet_Ici (fun x (hx : x ∈ Ici T) ↦ leftSlice W hc hT hx)
  rw [e,integral_const_mul,← integral_indicator measurableSet_Ici,extF,
      integral_integral_swap (intF hc hT hW hs)]
  simp_rw [rightSlice W hc hT]
  rw [integral_indicator measurableSet_Ioi,integral_const_mul]
  ring

end SwitchKernel

open SwitchKernel

theorem Conjectures.Goldbach.AlpogeLiuChenOrdinarySwitchContinuousKernel :
by
  classical
  exact
    let J := fun (a b : ℝ) => if 2*a < b then Real.log ((b-a)/a)/b else 0
    ∀ (N q T B : ℝ) (W : ℝ → ℝ),
      0 < N → 0 < q → 1 < T → 0 < B → Continuous W →
      (∀ v, 0 ≤ W v) → (∀ v, v ∉ Set.Icc (0 : ℝ) B → W v=0) →
      ((1/2 : ℝ) *
        (∫ x in Set.Ici T, ∫ y in Set.Ici T,
          W (q*x*y/N)/(Real.log x*Real.log y))) =
        (N/q)*(∫ v in Set.Ioi (0 : ℝ),
          W v*J (Real.log T) (Real.log (N*v/q))) ∧
      MonotoneOn (J (Real.log T)) (Set.Icc (2*Real.log T) (3*Real.log T)) := by
  dsimp only
  intro N q T B W hN hq hT _ hW _ hs
  refine ⟨?_,monoJ (Real.log_pos hT)⟩
  have heq := identity (div_pos hq hN) hT hW hs
  have e (x y : ℝ) : q/N*x*y = q*x*y/N := by ring
  have f (v : ℝ) : v/(q/N) = N*v/q := by field_simp
  simpa only [e,f,inv_div,J] using heq

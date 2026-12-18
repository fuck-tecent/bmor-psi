import Conjectures.Cuts.Refute20a9f61063251284452456cd.PhaseNeg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval
open Complex (I)

namespace Shift20

private theorem phase_analytic {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {z : ℂ}
    (hi : |z.im| < 1/4) : AnalyticAt ℂ (SM23.th G) z := by
  let S : Set ℂ := {w | |w.im| < 1/4}
  have hS : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hD : DifferentiableOn ℂ (SM23.th G) S := fun w hw =>
    (Shift18.theta_hasDeriv G hG w (show |w.im| < 1/4 from hw).le).differentiableAt.differentiableWithinAt
  exact hD.analyticOnNhd hS z hi

private theorem oscillatory_line (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) :
    ∃ C : ℝ, 0 < C ∧ ∀ f K u v : ℝ, 2 ≤ K →
    -(627/100:ℝ)*K ≤ u → u ≤ v → v ≤ -(613/100:ℝ)*K →
    (∀ t ∈ Icc u v, 1 ≤ Real.log (-t / (2*Real.pi)) - f) →
    ‖∫ t in u..v, Complex.exp (I * (2 * SM23.th G (t:ℂ) - (f:ℂ)*(t:ℂ)))‖ ≤ C := by
  obtain ⟨C₀, hC₀, hθ⟩ := theta_deriv_neg hG
  refine ⟨3 + C₀, by positivity, ?_⟩
  intro f K u v hK hu huv hv hlower
  let W : ℝ → ℂ := fun t => Complex.exp (I * (2 * SM23.th G (t:ℂ) - (f:ℂ)*(t:ℂ)))
  let l : ℝ → ℝ := fun t => Real.log (-t / (2*Real.pi)) - f
  let d : ℝ → ℂ := fun t => 2 * deriv (SM23.th G) (t:ℂ) - (f:ℂ)
  let V : ℝ → ℂ := fun t => W t / (I * (l t:ℂ))
  have hneg (t : ℝ) (ht : t ∈ Icc u v) : t ≤ -6*K := by linarith [ht.2]
  have hl (t : ℝ) (ht : t ∈ Icc u v) : 1 ≤ l t := hlower t ht
  have hW (t : ℝ) : ‖W t‖ = 1 := by
    unfold W
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.sub_im, Complex.mul_im, SM23.th_ofReal_im G hG]
  have hW' (t : ℝ) : HasDerivAt W (I * d t * W t) t := by
    have ht : HasDerivAt (fun s : ℝ => SM23.th G (s:ℂ)) (deriv (SM23.th G) (t:ℂ)) t := by
      apply HasDerivAt.comp_ofReal
      rw [(Shift18.theta_hasDeriv G hG (t:ℂ) (by simp)).deriv]
      exact Shift18.theta_hasDeriv G hG (t:ℂ) (by simp)
    have hid : HasDerivAt (fun s : ℝ => (s:ℂ)) (1:ℂ) t := Complex.ofRealCLM.hasDerivAt
    have H := (((ht.const_mul 2).sub (hid.const_mul (f:ℂ))).const_mul I).cexp
    simpa [W, d, mul_comm] using H
  have hl' (t : ℝ) (ht : t ∈ Icc u v) : HasDerivAt l t⁻¹ t := by
    have ht0 : t ≠ 0 := by have := hneg t ht; nlinarith
    have H := (((hasDerivAt_id t).neg.div_const (2*Real.pi)).log
      (div_ne_zero (neg_ne_zero.mpr ht0) (by positivity))).sub_const f
    have He : (-1:ℝ) / (2*Real.pi) / (-t / (2*Real.pi)) = t⁻¹ := by
      field_simp [ht0, Real.pi_ne_zero]
    simpa [l, He] using H
  let err : ℝ → ℂ := fun t =>
    W t * ((d t - (l t:ℂ)) / (l t:ℂ)) -
      W t * ((t⁻¹:ℝ):ℂ) / (I * (l t:ℂ)^2)
  have hV' (t : ℝ) (ht : t ∈ Icc u v) : HasDerivAt V (W t + err t) t := by
    have hln : (l t:ℂ) ≠ 0 := by exact_mod_cast (show l t ≠ 0 by linarith [hl t ht])
    have H := (hW' t).div (((hl' t ht).ofReal_comp).const_mul I)
      (mul_ne_zero Complex.I_ne_zero hln)
    convert H using 1
    dsimp [err]
    field_simp [Complex.I_ne_zero, hln]
    ring
  have hcontW : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW' t).continuousAt
  have hcontd : Continuous d := by
    unfold d
    apply Continuous.sub _ continuous_const
    apply continuous_const.mul
    exact continuous_iff_continuousAt.mpr fun t =>
      (phase_analytic hG (z := (t:ℂ)) (by simp)).deriv.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt : ContinuousAt (fun s : ℝ => (s:ℂ)) t)
  have hcontl : ContinuousOn l (Icc u v) :=
    fun t ht => (hl' t ht).continuousAt.continuousWithinAt
  have hcerr : ContinuousOn err (Icc u v) := by
    have hlx : ContinuousOn (fun t : ℝ => (l t:ℂ)) (Icc u v) :=
      Complex.continuous_ofReal.comp_continuousOn hcontl
    have hix : ContinuousOn (fun t : ℝ => ((t⁻¹:ℝ):ℂ)) (Icc u v) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.inv₀ fun t ht => by
          change t ≠ 0
          exact ne_of_lt (by linarith [hneg t ht]))
    unfold err
    exact (hcontW.continuousOn.mul
      ((hcontd.continuousOn.sub hlx).div hlx fun t ht => by
        exact_mod_cast (show l t ≠ 0 by linarith [hl t ht]))).sub
        ((hcontW.continuousOn.mul hix).div (continuousOn_const.mul (hlx.pow 2)) fun t ht =>
          mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (by
            exact_mod_cast (show l t ≠ 0 by linarith [hl t ht]))))
  have hintW := hcontW.intervalIntegrable (μ := volume) u v
  have hinterr := (show ContinuousOn err (uIcc u v) by rwa [uIcc_of_le huv]).intervalIntegrable (μ := volume)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hV' t (by simpa [uIcc_of_le huv] using ht)) (hintW.add hinterr)
  rw [intervalIntegral.integral_add hintW hinterr] at hFTC
  have hV (t : ℝ) (ht : t ∈ Icc u v) : ‖V t‖ ≤ 1 := by
    unfold V
    rw [norm_div, hW, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (hl t ht))]
    exact (div_le_iff₀ (by linarith [hl t ht])).2 (by simpa using hl t ht)
  have hbound (t : ℝ) (ht : t ∈ Icc u v) : ‖err t‖ ≤ (2*C₀+1)/(6*K) := by
    have hht := hneg t ht
    have htpos : 0 < -t := by nlinarith
    have hδ := hθ (t:ℂ) (by simp; nlinarith) (by simp)
    change ‖deriv (SM23.th G) (t:ℂ) - (Complex.ofReal (Real.log (-t/(2*Real.pi))/2))‖ ≤ C₀/(-t) at hδ
    have heq : d t - (l t:ℂ) =
        2*(deriv (SM23.th G) (t:ℂ) - (Complex.ofReal (Real.log (-t/(2*Real.pi))/2))) := by
      simp [d, l]
      ring
    have hlt : 0 < l t := by linarith [hl t ht]
    have hlt2 : 1 ≤ (l t)^2 := by nlinarith [hl t ht]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, hW, one_mul, norm_div, Complex.norm_I, heq, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_ofNat (R := ℂ) (n := 2),
      Complex.norm_natCast, abs_of_nonneg hlt.le, abs_inv, abs_of_neg (neg_pos.mp htpos)]
    have h1 : 2 * ‖deriv (SM23.th G) (t:ℂ) - (Complex.ofReal (Real.log (-t/(2*Real.pi))/2))‖ / l t ≤ 2*C₀/(-t) :=
      (div_le_self (by positivity) (hl t ht)).trans (by rw [mul_div_assoc]; gcongr)
    have h2 : (-t)⁻¹ / (l t)^2 ≤ 1/(-t) := by
      rw [one_div]
      exact div_le_self (by positivity) hlt2
    calc
      _ ≤ 2*C₀/(-t)+1/(-t) := add_le_add h1 (by simpa [abs_of_neg (neg_pos.mp htpos)] using h2)
      _ = (2*C₀+1)/(-t) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hErr := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (C := (2*C₀+1)/(6*K)) (f := err)
    (fun t ht => hbound t (by rw [uIoc_of_le huv] at ht; exact ⟨ht.1.le,ht.2⟩))
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hErr
  have hlength : v-u ≤ K := by linarith
  have hErr' : ‖∫ t in u..v, err t‖ ≤ C₀+1 := by
    refine hErr.trans ?_
    calc
      _ ≤ (2*C₀+1)/(6*K)*K := mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = (2*C₀+1)/6 := by field_simp [show K ≠ 0 by linarith]
      _ ≤ _ := by linarith
  change ‖∫ t in u..v, W t‖ ≤ _
  rw [show (∫ t in u..v, W t) = (V v - V u) - (∫ t in u..v, err t) by
    exact (eq_sub_iff_add_eq).mpr hFTC]
  exact (norm_sub_le _ _).trans
    ((add_le_add (norm_sub_le _ _) hErr').trans (by
      have h₁ := hV u (mem_Icc.mpr ⟨le_rfl,huv⟩)
      have h₂ := hV v (mem_Icc.mpr ⟨huv,le_rfl⟩)
      linarith))

private noncomputable def invroot (n : ℕ) : ℝ := 1 / Real.sqrt n

private theorem expand_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (G : ℂ → ℂ) (t : ℝ) :
    Complex.exp (2*I*SM23.th G (t:ℂ)) *
      ((a:ℂ)^(-1/2-I*(t:ℂ)) * (b:ℂ)^(-1/2-I*(t:ℂ))) =
    ((invroot a * invroot b:ℝ):ℂ) *
      Complex.exp (I * (2*SM23.th G (t:ℂ) -
        ((Real.log a + Real.log b:ℝ):ℂ)*(t:ℂ))) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hroot (n : ℕ) (hn : (0:ℝ) < n) :
      (invroot n:ℂ) = Complex.exp (-(Real.log n:ℂ)/2) := by
    unfold invroot
    have hcast : -(Real.log n:ℂ)/2 = Complex.ofReal (-(Real.log n)/2) := by
      push_cast
      rfl
    rw [hcast, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn, one_div, ← Real.exp_neg]
    congr 1
    ring
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hb0,
    ← Complex.natCast_log, ← Complex.natCast_log, Complex.ofReal_mul,
    hroot a ha', hroot b hb', ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem harmonic_invroot (D : ℕ) :
    (∑ a ∈ Finset.Icc 1 D, invroot a)^2 ≤ (D:ℝ)*(1+Real.log D) := by
  have hsum : (∑ a ∈ Finset.Icc 1 D, (invroot a)^2) = (harmonic D:ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp [invroot, Real.sq_sqrt (Nat.cast_nonneg a), div_eq_mul_inv]
  have H := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 D) (f := invroot)
  rw [hsum, Nat.card_Icc, Nat.add_sub_cancel] at H
  exact H.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D) (by positivity))

theorem osc_short (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (α : ℝ) (ha : 0 < α) (_ha' : α < 1/10) :
    ∀ᶠ K : ℕ in atTop, ∀ u v : ℝ, -(627/100:ℝ)*K ≤ u → u ≤ v →
      v ≤ -(613/100:ℝ)*K →
      ‖∫ t in Set.Icc u v,
        Complex.exp (2*I*SM23.th G (t:ℂ)) *
          Shift18.F ⌊(K:ℝ)^(1/2-α)⌋₊ t ^2‖ ≤ (K:ℝ) := by
  obtain ⟨C,hC,hline⟩ := oscillatory_line G hG
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hpow := (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp hnat
  filter_upwards [hnat.eventually_ge_atTop (2:ℝ), hlog.eventually_ge_atTop (1/α),
    hpow.eventually_ge_atTop (C*(1+1/α))] with K hK hLK hPK
  change 1/α ≤ Real.log (K:ℝ) at hLK
  change C*(1+1/α) ≤ (K:ℝ)^(1/2:ℝ) at hPK
  intro u v hu huv hv
  let D := ⌊(K:ℝ)^(1/2-α)⌋₊
  let W : ℕ → ℕ → ℝ → ℂ := fun a b t =>
    Complex.exp (I*(2*SM23.th G (t:ℂ)-((Real.log a+Real.log b:ℝ):ℂ)*(t:ℂ)))
  have hcont (a b : ℕ) : Continuous (W a b) := by
    have hp : Continuous (fun t : ℝ => SM23.th G (t:ℂ)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (phase_analytic hG (z := (t:ℂ)) (by simp)).continuousAt.comp
        (Complex.continuous_ofReal.continuousAt : ContinuousAt (fun s : ℝ => (s:ℂ)) t)
    exact ((continuous_const.mul ((continuous_const.mul hp).sub
      (continuous_const.mul Complex.continuous_ofReal)))).cexp
  have hbound (a b : ℕ) (hA : a ∈ Finset.Icc 1 D) (hB : b ∈ Finset.Icc 1 D) :
      ‖∫ t in u..v, W a b t‖ ≤ C := by
    have hk : (0:ℝ) < K := by linarith
    have hd : (D:ℝ) ≤ (K:ℝ)^(1/2-α) :=
      Nat.floor_le (Real.rpow_nonneg hk.le _)
    have ha0 : (0:ℝ) < a := by exact_mod_cast (Finset.mem_Icc.mp hA).1
    have hb0 : (0:ℝ) < b := by exact_mod_cast (Finset.mem_Icc.mp hB).1
    have haD : (a:ℝ) ≤ D := by exact_mod_cast (Finset.mem_Icc.mp hA).2
    have hbD : (b:ℝ) ≤ D := by exact_mod_cast (Finset.mem_Icc.mp hB).2
    have haL := Real.log_le_log ha0 (haD.trans hd)
    have hbL := Real.log_le_log hb0 (hbD.trans hd)
    rw [Real.log_rpow hk] at haL hbL
    apply hline (Real.log a+Real.log b) K u v hK hu huv hv
    intro t ht
    have ht' : 6*(K:ℝ) ≤ -t := by linarith [ht.2]
    have hl : (K:ℝ)/2 ≤ -t/(2*Real.pi) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).2
      nlinarith [Real.pi_lt_four, mul_nonneg hk.le (sub_nonneg.mpr Real.pi_lt_four.le)]
    have htL := Real.log_le_log (by positivity : 0 < (K:ℝ)/2) hl
    rw [Real.log_div hk.ne' (by norm_num)] at htL
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hmain : 1 ≤ α * Real.log (K:ℝ) := by
      have hh := (div_le_iff₀ ha).1 hLK
      nlinarith
    nlinarith
  have hweight (a b : ℕ) : 0 ≤ invroot a * invroot b := by unfold invroot; positivity
  have hprod (t : ℝ) :
      Complex.exp (2*I*SM23.th G (t:ℂ))*Shift18.F D t^2 =
        ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D,
          ((invroot a * invroot b:ℝ):ℂ) * W a b t := by
    unfold Shift18.F
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    exact expand_pair (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 G t
  change ‖∫ t in Set.Icc u v, Complex.exp (2*I*SM23.th G (t:ℂ))*Shift18.F D t^2‖ ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  simp_rw [hprod]
  have hpint (a b : ℕ) : IntervalIntegrable
      (fun t : ℝ => ((invroot a * invroot b:ℝ):ℂ) * W a b t) volume u v :=
    (continuous_const.mul (hcont a b)).intervalIntegrable (μ := volume) u v
  have hsumcont (a : ℕ) : Continuous (fun t : ℝ =>
      ∑ b ∈ Finset.Icc 1 D, ((invroot a * invroot b:ℝ):ℂ) * W a b t) :=
    continuous_finsetSum _ fun b _ => continuous_const.mul (hcont a b)
  rw [intervalIntegral.integral_finsetSum
    (s := Finset.Icc 1 D)
    (f := fun a t => ∑ b ∈ Finset.Icc 1 D, ((invroot a * invroot b:ℝ):ℂ) * W a b t)
    (fun a _ => (hsumcont a).intervalIntegrable (μ := volume) u v)]
  have hinner (a : ℕ) :
      (∫ t in u..v, ∑ b ∈ Finset.Icc 1 D, ((invroot a * invroot b:ℝ):ℂ)*W a b t) =
          ∑ b ∈ Finset.Icc 1 D, ((invroot a * invroot b:ℝ):ℂ)*(∫ t in u..v, W a b t) := by
    rw [intervalIntegral.integral_finsetSum
      (s := Finset.Icc 1 D) (f := fun b t => ((invroot a * invroot b:ℝ):ℂ) * W a b t)
      (fun b _ => hpint a b)]
    simp only [intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D, (invroot a * invroot b)*C := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight a b)]
      exact mul_le_mul_of_nonneg_left (hbound a b ha hb) (hweight a b)
    _ = C*(∑ a ∈ Finset.Icc 1 D, invroot a)^2 := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ C*((D:ℝ)*(1+Real.log D)) :=
      mul_le_mul_of_nonneg_left (harmonic_invroot D) hC.le
    _ ≤ K := by
      by_cases hD0 : D = 0
      · simp [hD0]
      have hk : (0:ℝ) < K := by linarith
      have hK1 : (1:ℝ) ≤ K := by linarith
      have hD : (D:ℝ) ≤ (K:ℝ)^(1/2-α) := Nat.floor_le (Real.rpow_nonneg hk.le _)
      have hDK : (D:ℝ) ≤ K := hD.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hK1 (show 1/2-α ≤ 1 by linarith))
      have hDpos : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
      have hD1 : (1:ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD0
      have hLL := Real.log_le_log hDpos hDK
      have hL0 := Real.log_nonneg hD1
      have hP1 : (1:ℝ) ≤ (K:ℝ)^α := Real.one_le_rpow hK1 ha.le
      have hL := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk α)
      rw [Real.log_rpow hk] at hL
      have hbig : 1+Real.log K ≤ (1+1/α)*(K:ℝ)^α := by
        have h' : Real.log (K:ℝ) ≤ (K:ℝ)^α / α := by
          apply (le_div_iff₀ ha).2
          nlinarith
        rw [add_mul, one_mul, one_div_mul_eq_div]
        linarith
      calc
        _ ≤ C*((K:ℝ)^(1/2-α)*((1+1/α)*(K:ℝ)^α)) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact mul_le_mul hD (by linarith) (by linarith) (by positivity)
        _ = (C*(1+1/α))*((K:ℝ)^(1/2-α)*(K:ℝ)^α) := by ring
        _ = (C*(1+1/α))*(K:ℝ)^(1/2:ℝ) := by
          rw [← Real.rpow_add hk, show (1/2:ℝ)-α+α = 1/2 by ring]
        _ ≤ (K:ℝ)^(1/2:ℝ)*(K:ℝ)^(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right hPK (Real.rpow_nonneg hk.le _)
        _ = K := by rw [← Real.rpow_add hk, show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num, Real.rpow_one]

end Shift20

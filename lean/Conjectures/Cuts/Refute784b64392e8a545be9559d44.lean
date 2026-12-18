import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.PoissonZeroAsymptotic
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.GammaLaplace

namespace TriangleD04eMoments
noncomputable section
open Filter Set Topology

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    (1/x)^n + (n:ℝ)*(x-y)*(1/x)^(n+1) ≤ (1/y)^n := by
  have hd : (x-y)/x ≤ (x-y)/y := by
    rw [div_le_div_iff₀ hx hy]
    nlinarith only [sq_nonneg (x-y)]
  have h2 : -2 ≤ (x-y)/y := by
    rw [le_div_iff₀ hy]
    linarith
  have hi := (add_le_add_right (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)) 1).trans
    (one_add_mul_le_pow h2 n)
  rw [show 1 + (x-y)/y = x/y by field_simp; ring] at hi
  have h := mul_le_mul_of_nonneg_right hi (show 0 ≤ (1/x)^n by positivity)
  rw [← mul_pow, show x/y*(1/x) = 1/y by field_simp] at h
  refine le_trans (le_of_eq ?_) h
  rw [pow_succ]
  ring

private theorem secant {a b x c L : ℝ} (hx : x ∈ Ioo a b) (hc : 0 < c)
    (F : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (B : ℝ → ℝ)
    (hf : ∀ y ∈ Ioo a b, Tendsto (fun t => f t y) atTop (𝓝 (F y)))
    (hd : HasDerivAt F (-c*L) x)
    (ht : ∀ y ∈ Ioo a b, ∀ᶠ t in atTop, f t x + c*(x-y)*B t ≤ f t y) :
    Tendsto B atTop (𝓝 L) := by
  have hlim (y : ℝ) (hy : y ∈ Ioo a b) (hne : y ≠ x) :
      Tendsto (fun t => (f t y - f t x)/(y-x)) atTop (𝓝 (slope F x y)) := by
    rw [slope_def_field]
    exact ((hf y hy).sub (hf x hx)).div_const _
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hs := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually
      (eventually_lt_nhds (show -c * L < -c * l by nlinarith))
    obtain ⟨y,hy,hy',hs'⟩ := (show ∀ᶠ y in 𝓝[>] x,
        x < y ∧ y < b ∧ slope F x y < -c*l from
      eventually_mem_nhdsWithin.and (((eventually_lt_nhds hx.2).filter_mono
        nhdsWithin_le_nhds).and hs)).exists
    have hym : y ∈ Ioo a b := ⟨hx.1.trans hy,hy'⟩
    filter_upwards [ht y hym,(hlim y hym hy.ne').eventually (eventually_lt_nhds hs')] with t h g
    have h' := (div_lt_iff₀ (sub_pos.mpr hy)).mp g
    by_contra! hle
    nlinarith only [h,h',mul_le_mul_of_nonneg_left hle (show 0 ≤ c*(y-x) from
      mul_nonneg hc.le (sub_nonneg.mpr hy.le))]
  · intro l hl
    have hs := (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).eventually
      (eventually_gt_nhds (show -c * l < -c * L by nlinarith))
    obtain ⟨y,hy,hy',hs'⟩ := (show ∀ᶠ y in 𝓝[<] x,
        y < x ∧ a < y ∧ -c*l < slope F x y from
      eventually_mem_nhdsWithin.and (((eventually_gt_nhds hx.1).filter_mono
        nhdsWithin_le_nhds).and hs)).exists
    have hym : y ∈ Ioo a b := ⟨hy',hy.trans hx.2⟩
    filter_upwards [ht y hym,(hlim y hym hy.ne).eventually (eventually_gt_nhds hs')] with t h g
    have h' := (lt_div_iff_of_neg (sub_neg.mpr hy)).mp g
    by_contra! hle
    nlinarith only [h,h',mul_le_mul_of_nonneg_left hle (show 0 ≤ c*(x-y) from
      mul_nonneg hc.le (sub_nonneg.mpr hy.le))]

private def coeff : ℕ → ℝ
  | 0 => 1/2
  | n+1 => coeff n * ((n:ℝ) + 1/2) / (n+1)

private theorem coeff_pos (n : ℕ) : 0 < coeff n := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih => rw [coeff]; positivity

private def value (n : ℕ) (x : ℝ) := coeff n * x^(-(n:ℝ)-1/2)

private theorem deriv_value (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (value n) (-((n:ℝ)+1)*value (n+1) x) x := by
  have h := (Real.hasDerivAt_rpow_const (p := -(n:ℝ)-1/2) (Or.inl hx.ne')).const_mul (coeff n)
  unfold value
  convert h using 1
  rw [coeff, Nat.cast_succ, show -((n:ℝ)+1)-1/2 = -(n:ℝ)-1/2-1 by ring]
  field_simp
  ring

private def window := Ioo (1/4:ℝ) (9/4)
private def term (g : ℕ → ℝ) (n : ℕ) (t x : ℝ) (j : ℕ) :=
  (1/(x+(g j-t)^2))^(n+1)
private def moments (g : ℕ → ℝ) (n : ℕ) (t x : ℝ) :=
  (∑' j, term g n t x j) / Real.log t

variable (g : ℕ → ℝ)
  (hs : ∀ x ∈ window, ∀ t : ℝ, Summable (fun j => 1/(x+(g j-t)^2)))
  (ht : ∀ x ∈ window, Tendsto (fun t : ℝ => (∑' j, 1/(x+(g j-t)^2)) / Real.log t)
    atTop (𝓝 ((1/2)/Real.sqrt x)))

include hs in
private theorem sums (n : ℕ) {x : ℝ} (hx : x ∈ window) (t : ℝ) :
    Summable (term g n t x) := by
  have hx0 : 0 < x := lt_trans (by norm_num : (0:ℝ)<1/4) hx.1
  apply Summable.of_nonneg_of_le _ _ ((hs x hx t).mul_left ((1/x)^n))
  · intro j; unfold term; positivity
  · intro j
    unfold term
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le hx0 (le_add_of_nonneg_right (sq_nonneg _))) _)
      (by positivity)

include hs ht in
private theorem moments_lim (n : ℕ) :
    ∀ x ∈ window, Tendsto (fun t => moments g n t x) atTop (𝓝 (value n x)) := by
  induction n with
  | zero =>
    intro x hx
    have hx0 : 0 < x := lt_trans (by norm_num : (0:ℝ)<1/4) hx.1
    simpa only [moments, term, Nat.zero_add, pow_one, value, coeff, Nat.cast_zero,
      neg_zero, zero_sub, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv] using ht x hx
  | succ n ih =>
    intro x hx
    have hx0 : 0 < x := lt_trans (by norm_num : (0:ℝ)<1/4) hx.1
    refine secant hx (show 0 < (n:ℝ)+1 by positivity) (value n)
      (moments g n) (fun t => moments g (n+1) t x) ih (deriv_value n hx0) ?_
    intro y hy
    have hy0 : 0 < y := lt_trans (by norm_num : (0:ℝ)<1/4) hy.1
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t h
    have hm := sums g hs n hx t
    have hm' := sums g hs (n+1) hx t
    have hm'' := sums g hs n hy t
    let c := ((n:ℝ)+1)*(x-y)
    have H : (∑' j, term g n t x j) + c * (∑' j, term g (n+1) t x j) ≤
        ∑' j, term g n t y j := by
      rw [← hm'.tsum_mul_left c, ← hm.tsum_add (hm'.mul_left c)]
      apply (hm.add (hm'.mul_left c)).tsum_le_tsum _ hm''
      intro j
      have w := tangent (by positivity : 0 < x + (g j-t)^2)
        (by positivity : 0 < y + (g j-t)^2) (n+1)
      rw [show x+(g j-t)^2-(y+(g j-t)^2) = x-y by ring, Nat.cast_succ] at w
      exact w
    unfold moments
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right H (Real.log_pos h).le

include hs ht in
theorem small_windows (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∃ j, |g j - t| < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ^2)
  have hn' : 1 < (n:ℝ) * δ^2 := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hn
  have h1 : (1:ℝ) ∈ window := by norm_num [window]
  have hr : value n 1 < (1 + δ^2)*value (n+1) 1 := by
    simp only [value, Real.one_rpow, mul_one]
    rw [coeff, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have h := coeff_pos n
    nlinarith only [h,mul_lt_mul_of_pos_left hn' h,mul_nonneg h.le (sq_nonneg δ)]
  have hlt := (moments_lim g hs ht n 1 h1).eventually_lt
    ((moments_lim g hs ht (n+1) 1 h1).const_mul (1 + δ^2)) hr
  filter_upwards [hlt,eventually_gt_atTop (1:ℝ)] with t h h'
  by_contra! bad
  have hle : (1 + δ^2)*(∑' j, term g (n+1) t 1 j) ≤ ∑' j, term g n t 1 j := by
    have ha := sums g hs (n+1) h1 t
    rw [← ha.tsum_mul_left]
    apply (ha.mul_left _).tsum_le_tsum _ (sums g hs n h1 t)
    intro j
    have hd := pow_le_pow_left₀ hδ.le (bad j) 2
    rw [sq_abs] at hd
    unfold term
    rw [pow_succ _ (n+1), mul_left_comm, ← mul_div_assoc, mul_one]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  apply not_le_of_gt h
  unfold moments
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle (Real.log_pos h').le

end
end TriangleD04eMoments

namespace TriangleD04eWindows

open scoped ArithmeticFunction

/-- The absolutely convergent von Mangoldt series bounds the zeta logarithmic
derivative uniformly along a vertical line to the right of one. -/
theorem logDeriv_bound {σ : ℝ} (hσ : 1 < σ) :
    ∃ C ≥ 0, ∀ {s : ℂ}, s.re = σ → ‖deriv riemannZeta s / riemannZeta s‖ ≤ C := by
  let f (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ)
  refine ⟨∑' n, ‖LSeries.term f (σ:ℂ) n‖, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro s hs
  have hs1 : 1 < s.re := hs ▸ hσ
  have hú : LSeriesSummable f s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  have hr : ‖deriv riemannZeta s / riemannZeta s‖ = ‖LSeries f s‖ := by
    rw [show LSeries f s = -deriv riemannZeta s / riemannZeta s from
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1,neg_div,norm_neg]
  rw [hr]
  refine (norm_tsum_le_tsum_norm hú.norm).trans_eq ?_
  exact tsum_congr (fun n => by rw [LSeries.norm_term_eq,LSeries.norm_term_eq,hs,Complex.ofReal_re])

end TriangleD04eWindows

namespace TriangleD04eWindows
open Filter
open scoped Topology

theorem div_log_tendsto_half (f : ℝ → ℝ) {K : ℝ}
    (hlarge : ∀ t : ℝ, 2 ≤ t → |f t-(1/2)*Real.log t| ≤ K) :
    Tendsto (fun t : ℝ => f t / Real.log t) atTop (𝓝 (1/2:ℝ)) := by
  have hlimit : Tendsto (fun t : ℝ => f t / Real.log t - (1/2:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x:=K)).div_atTop Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    have hp : 0 < Real.log t := Real.log_pos (by linarith)
    have he : f t / Real.log t - (1/2:ℝ) = (f t-(1/2)*Real.log t)/Real.log t := by
      field_simp
    rw [he,Real.norm_eq_abs,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hlarge t ht) hp.le
  have h := hlimit.add_const (1/2:ℝ)
  simpa only [sub_add_cancel,zero_add] using h

end TriangleD04eWindows

namespace TriangleD04eWindows

open Complex Filter
open scoped Topology
open LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.AnalyticTools.EntireFunctions

noncomputable def ordinate (Z : ZetaZeroEnumeration) (n : ℕ) : ℝ := (Z.zero n).im

theorem enum_exists : Nonempty ZetaZeroEnumeration :=
  let ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  ⟨Z⟩

theorem ordinate_zero (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) (n : ℕ) :
    riemannZeta ((1/2:ℂ)+Complex.I*(ordinate Z n:ℂ)) = 0 := by
  have hn := (mem_criticalStripZeros.mp (Z.mem_strip n)).1
  have hre :=
    riemannHypothesisProp_iff_criticalStripZeros.mp
      (riemannHypothesisProp_iff_mathlib.mpr rh) _ (Z.mem_strip n)
  have he : (1/2:ℂ)+Complex.I*(ordinate Z n:ℂ) = Z.zero n := by
    apply Complex.ext <;> simp [ordinate,hre]
  rw [he]
  exact hn

private noncomputable def point (δ t : ℝ) : ℂ := ((1/2+δ:ℝ):ℂ)+(t:ℂ)*Complex.I

private theorem zero_real (rh : RiemannHypothesisProp) (Z : ZetaZeroEnumeration) (n : ℕ) :
    (Z.zero n).re = 1/2 :=
  riemannHypothesisProp_iff_criticalStripZeros.mp rh _ (Z.mem_strip n)

private theorem norm_sub_point (rh : RiemannHypothesisProp) (Z : ZetaZeroEnumeration)
    (δ t : ℝ) (n : ℕ) :
    ‖Z.zero n - point δ t‖^2 = δ^2+(ordinate Z n-t)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [point,ordinate,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,sub_zero,mul_one,add_zero,zero_add,zero_real rh]
  ring

theorem summable_kernel (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (1/4:ℝ) (9/4)) (t : ℝ) :
    Summable (fun n => 1/(lam+(ordinate Z n-t)^2)) := by
  let δ := Real.sqrt lam
  have hlam0 : 0 < lam := by linarith [hlam.1]
  have hδ : 0 < δ := Real.sqrt_pos.mpr hlam0
  have hsq : δ^2=lam := Real.sq_sqrt hlam0.le
  have rh' := riemannHypothesisProp_iff_mathlib.mpr rh
  let s := point δ t
  have hs : s.re=1/2+δ := by simp [s,point]
  have hs' (n : ℕ) : s ≠ Z.zero n := by
    intro he
    have h := congrArg Complex.re he
    rw [hs,zero_real rh'] at h
    linarith
  have hf := (Complex.hasSum_re (Z.summable_centered s).hasSum).summable
  have hd : Summable fun n => δ * (1/(lam+(ordinate Z n-t)^2)) := by
    apply hf.of_nonneg_of_le (fun _ => by positivity)
    intro n
    have hu : 0 ≤ (1/(Z.zero n) : ℂ).re := by
      rw [one_div,Complex.inv_re,zero_real rh']
      exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
    have he : (1/(s-Z.zero n) : ℂ).re = δ*(1/(lam+(ordinate Z n-t)^2)) := by
      rw [one_div,Complex.inv_re,Complex.sub_re,hs,zero_real rh',
        Complex.normSq_eq_norm_sq,norm_sub_rev,norm_sub_point rh',hsq]
      ring
    rw [centeredPole_eq (Z.zero_ne_zero n) (hs' n),Complex.add_re,he]
    exact le_add_of_nonneg_right hu
  exact (hd.mul_left δ⁻¹).congr (fun n => by rw [← mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul])

private theorem poisson_eq (rh : RiemannHypothesisProp) (Z : ZetaZeroEnumeration) {lam : ℝ}
    (hlam : 0 ≤ lam) (t : ℝ) :
    Z.poissonMass (point (Real.sqrt lam) t) =
      Real.sqrt lam * ∑' n, 1/(lam+(ordinate Z n-t)^2) := by
  unfold ZetaZeroEnumeration.poissonMass
  have h : (point (Real.sqrt lam) t).re-1/2 = Real.sqrt lam := by simp [point]
  rw [h]
  congr 1
  apply tsum_congr
  intro n
  rw [norm_sub_point rh,Real.sq_sqrt hlam,one_div]

set_option maxHeartbeats 500000 in
theorem tendsto_kernel (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (1/4:ℝ) (9/4)) :
    Tendsto (fun t : ℝ => (∑' n, 1/(lam+(ordinate Z n-t)^2)) / Real.log t)
      atTop (𝓝 ((1/2)/Real.sqrt lam)) := by
  let δ := Real.sqrt lam
  have hlam0 : 0 < lam := by linarith [hlam.1]
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hlam0
  have hsq : δ^2=lam := Real.sq_sqrt hlam0.le
  have hδ1 : 1/2 < δ := by nlinarith [hlam.1]
  have hδ2 : δ ≤ 3/2 := by nlinarith [hlam.2]
  have rh' := riemannHypothesisProp_iff_mathlib.mpr rh
  obtain ⟨C,hC,H⟩ := poissonMass_sub_re_logDeriv_estimate rh'
  obtain ⟨B,_,HB⟩ := logDeriv_bound (show 1 < (1/2:ℝ)+δ by linarith)
  let f (t : ℝ) := Z.poissonMass (point δ t)
  let K := C+B+|(1/2:ℝ)*Real.log (2*Real.pi)|
  have hlarge (t : ℝ) (ht : 2 ≤ t) : |f t-(1/2)*Real.log t| ≤ K := by
    let s := point δ t
    have hs : s.re=1/2+δ := by simp [s,point]
    have hi : s.im=t := by simp [s,point]
    have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs]; linarith)
    have h := H Z (s:=s) (by rw [hs]; linarith) (by rw [hs]; linarith)
      (by rw [hi,abs_of_nonneg (by linarith)]; exact ht) hne
    have hp : 0 < t := by linarith
    rw [hi,abs_of_pos hp,Real.log_div hp.ne' (by positivity : (2*Real.pi:ℝ) ≠ 0)] at h
    have hb := (Complex.abs_re_le_norm _).trans (HB hs)
    let d := (deriv riemannZeta s / riemannZeta s).re
    have he : f t-(1/2)*Real.log t =
        ((f t-d-(1/2)*(Real.log t-Real.log (2*Real.pi)))+d) -
          (1/2)*Real.log (2*Real.pi) := by ring
    let q := f t-d-(1/2)*(Real.log t-Real.log (2*Real.pi))
    change |q| ≤ C/t at h
    have hCt : C/t ≤ C := div_le_self hC.le (by linarith)
    calc
      _ = |q+d-(1/2)*Real.log (2*Real.pi)| := congrArg abs he
      _ ≤ |q+d|+|(1/2)*Real.log (2*Real.pi)| := abs_sub _ _
      _ ≤ (|q|+|d|)+|(1/2)*Real.log (2*Real.pi)| := add_le_add (abs_add_le q d) le_rfl
      _ ≤ K := add_le_add (add_le_add (h.trans hCt) hb) le_rfl
  have hf := div_log_tendsto_half f hlarge
  have heq (t : ℝ) :
      f t / Real.log t / δ = (∑' n, 1/(lam+(ordinate Z n-t)^2)) / Real.log t := by
    change Z.poissonMass (point (Real.sqrt lam) t) / Real.log t / δ = _
    rw [poisson_eq rh' Z hlam0.le,div_right_comm]
    change (δ * (∑' n, 1/(lam+(ordinate Z n-t)^2))) / δ / Real.log t = _
    rw [mul_div_cancel_left₀ _ hδ0.ne']
  exact (hf.div_const δ).congr' (Eventually.of_forall heq)

end TriangleD04eWindows

namespace TriangleD04eWindows

open Filter

theorem short (rh : RiemannHypothesis) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∃ a : ℝ, |a-t| < δ ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0 := by
  obtain ⟨Z⟩ := enum_exists
  filter_upwards [TriangleD04eMoments.small_windows (ordinate Z)
    (fun _ h => summable_kernel rh Z h) (fun _ h => tendsto_kernel rh Z h) δ hδ]
    with t ht
  obtain ⟨n,hn⟩ := ht
  exact ⟨ordinate Z n,hn,ordinate_zero rh Z n⟩

end TriangleD04eWindows

namespace TriangleD04eLap
noncomputable section

def z (X : ℕ) : ℂ := 1/(X:ℂ)+Complex.I

def factor (X T : ℕ) (a : ℝ) : ℂ :=
  Complex.exp (-((a/(X:ℝ)^4:ℝ):ℂ)) * Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ)) *
    z T ^ (-(1:ℂ)-Complex.I*(a:ℂ))

def coeff (X : ℕ) (a b : ℝ) : ℂ :=
  Complex.exp (-(((a+b)/(X:ℝ)^4:ℝ):ℂ)) *
    (Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ)) *
      Complex.Gamma ((1/2:ℂ)+Complex.I*(b:ℂ)) /
      Complex.Gamma ((2:ℂ)+Complex.I*((a+b:ℝ):ℂ)))

def wave (X : ℕ) (a b u : ℝ) : ℂ :=
  coeff X a b * Complex.exp (Complex.I * (((a+b)*Real.log u:ℝ):ℂ))

def weight (X : ℕ) (u : ℝ) : ℂ := (u:ℂ) * Complex.exp (-z X * u)

def turn (j : ℕ) (a : ℝ) := Complex.exp (Complex.I * ((a*(2*Real.pi*j):ℝ):ℂ))

def energy (X : ℕ) (p : ℝ → ℂ) := ∫ u in (X:ℝ)..((X:ℝ)^2+1), ‖p u‖^2/u

def Target : Prop :=
RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ) (n : ℕ) (γ : Fin n → ℝ),
      3 ≤ X →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ (X : ℝ) ^ 5 ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (X : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      let P : ℝ → ℂ := fun u =>
        ∑ j : Fin n, ∑ k : Fin n,
          let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ j : ℂ)
          let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ k : ℂ)
          (Real.exp (-(γ j + γ k) / U) : ℂ) * G ρ ρ' *
            Complex.exp (Complex.I * ((γ j + γ k : ℝ) : ℂ) * (Real.log u : ℂ))
      (∫ u in (X : ℝ)..((X : ℝ) ^ 2 + 1), ‖P u‖ ^ 2 / u) ≤ C * (Real.log (X : ℝ)) ^ 5

end
end TriangleD04eLap

namespace TriangleD04eLap
open Real
open scoped ComplexConjugate

/- These three norm identities follow Y01.1 at
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8f5953016/lean/Conjectures/TriangleLogSaving/Y011.lean
using Gamma reflection and recurrence. -/

private lemma gammaHalf (x : ℝ) :
    ‖Complex.Gamma (1/2 + Complex.I * (x:ℂ))‖ ^ 2 = π / cosh (π*x) := by
  let z : ℂ := 1/2 + Complex.I * (x:ℂ)
  have hc : conj z = 1-z := by simp [z,map_ofNat]; ring
  have hs : Complex.sin (π * z) = (cosh (π*x) : ℂ) := by
    rw [show (π:ℂ)*z = π/2 + ((π*x:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      Complex.cos_mul_I, Complex.ofReal_cosh]
    ring
  apply Complex.ofReal_injective
  change ((‖Complex.Gamma z‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_mul_Gamma_one_sub, hs, Complex.ofReal_div]

private lemma gammaOne (x : ℝ) (hx : 0 < x) :
    ‖Complex.Gamma (Complex.I * (x:ℂ) + 1)‖ ^ 2 = x * π / sinh (π*x) := by
  let z : ℂ := Complex.I * (x:ℂ)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx.ne')
  have hc : conj (z+1) = 1-z := by simp [z]; ring
  have hs : Complex.sin (π * z) = (sinh (π*x) : ℂ)*Complex.I := by
    rw [show (π:ℂ)*z = ((π*x:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  apply Complex.ofReal_injective
  change ((‖Complex.Gamma (z+1)‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_add_one _ hz, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, hs,
    Complex.ofReal_div, Complex.ofReal_mul]
  have h0 : (sinh (π*x) : ℂ) ≠ 0 := by
    exact_mod_cast (sinh_pos_iff.mpr (by positivity : 0 < π*x)).ne'
  unfold z
  have hi := Complex.I_ne_zero
  field_simp

private lemma gammaTwo (x : ℝ) (hx : 0 < x) :
    ‖Complex.Gamma (Complex.I * (x:ℂ) + 1 + 1)‖ ^ 2 =
    (1+x^2) * (x * π / sinh (π*x)) := by
  have hz : Complex.I * (x:ℂ) + 1 ≠ 0 := by
    intro h
    have ht := congrArg Complex.re h
    simp at ht
  rw [Complex.Gamma_add_one _ hz, norm_mul, mul_pow, gammaOne _ hx,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private theorem cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (show -x ≤ x by linarith)]

private theorem z_fields (X : ℕ) : (z X).re = 1/(X:ℝ) ∧ (z X).im=1 := by
  rw [z,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div]
  simp

private theorem exp_neg_one_lower : (1:ℝ)/3 ≤ exp (-1) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9])

private theorem damp_lower {X a : ℝ} (hx : 0 < X) (ha : a ≤ X^4) :
    (1:ℝ)/3 ≤ exp (-a/X^4) := by
  refine exp_neg_one_lower.trans (exp_le_exp.mpr ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem gammaHalf_scaled_lower {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ ‖Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ))‖ * exp (π*a/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,gammaHalf,one_pow,pow_two,← exp_add,
    show π*a/2+π*a/2=π*a by ring,div_mul_eq_mul_div]
  apply (le_div_iff₀ (cosh_pos _)).mpr
  rw [one_mul]
  exact (cosh_le_exp_of_nonneg (by positivity)).trans
    (le_mul_of_one_le_left (exp_pos _).le (by linarith [pi_gt_three]))

theorem factor_lower {X T : ℕ} {a : ℝ} (hx : 3 ≤ X) (ht : 100 ≤ T) (hxt : T ≤ X^2)
    (ha : 5*(T:ℝ)/8 ≤ a) (ha' : a ≤ 3*(T:ℝ)/4) :
    1/100 ≤ ‖factor X T a‖ := by
  have hf : (100:ℝ) ≤ T := by exact_mod_cast ht
  have hx3 : (3:ℝ) ≤ X := by exact_mod_cast hx
  have hxpos : 0 < (X:ℝ) := by linarith
  have htX : (T:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast hxt
  have h24 : (X:ℝ)^2 ≤ (X:ℝ)^4 := pow_le_pow_right₀ (by linarith) (by decide)
  have ha4 : a ≤ (X:ℝ)^4 := by linarith
  have hx1 : 1 ≤ (T:ℝ) := by linarith
  have hx0 : 0 < (T:ℝ) := by linarith
  have ha0 : 0 ≤ a := by linarith
  have haX : a ≤ (T:ℝ) := by linarith
  obtain ⟨hr,hi⟩ := z_fields T
  have hn1 : 1 ≤ ‖z T‖ := by simpa [hi] using Complex.abs_im_le_norm (z T)
  have hn0 : 0 < ‖z T‖ := by linarith
  have hz0 : z T ≠ 0 := norm_pos_iff.mp hn0
  have hn2 : ‖z T‖ ≤ 2 := calc
    _ ≤ |(z T).re|+|(z T).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = 1/(T:ℝ)+1 := by rw [hr,hi,abs_of_pos (by positivity),abs_one]
    _ ≤ 2 := by linarith [(div_le_one hx0).mpr hx1]
  have hθ0 : 0 ≤ (z T).arg := Complex.arg_nonneg_iff.mpr (by rw [hi]; norm_num)
  have hθ1 : (z T).arg ≤ π/2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl (by rw [hr]; positivity))
  have hcos : cos (z T).arg ≤ 1/(T:ℝ) := by
    rw [Complex.cos_arg hz0,hr]
    exact div_le_self (by positivity) hn1
  have hθ := mul_le_sin (show 0 ≤ π/2-(z T).arg by linarith)
    (show π/2-(z T).arg ≤ π/2 by linarith)
  rw [sin_pi_div_two_sub] at hθ
  have hgap : π/2-(z T).arg ≤ 2/(T:ℝ) := by
    have h := hθ.trans hcos
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ π/2 by positivity)
    have heq : π/2*(2/π*(π/2-(z T).arg))=π/2-(z T).arg := by field_simp [pi_ne_zero]
    rw [heq] at h'
    refine h'.trans ?_
    have hp : π/2 ≤ (2:ℝ) := by linarith [pi_lt_four]
    simpa only [div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr hx0.le)
  have he : -2 ≤ a*((z T).arg-π/2) := by
    have hm := mul_le_mul_of_nonneg_left hgap ha0
    have hax : a*(2/(T:ℝ)) ≤ 2 := by
      exact (mul_le_mul_of_nonneg_right haX (by positivity)).trans (by field_simp; norm_num)
    linarith only [hm,hax]
  have he' : (1:ℝ)/9 ≤ exp (a*((z T).arg-π/2)) := by
    have h := mul_le_mul exp_neg_one_lower exp_neg_one_lower (by norm_num) (exp_pos _).le
    rw [← exp_add,show (-1:ℝ)+(-1) = -2 by norm_num] at h
    norm_num at h ⊢
    exact h.trans (exp_le_exp.mpr he)
  have hnorm :
      ‖z T ^ (-(1:ℂ)-Complex.I*(a:ℂ))‖ = exp (a*(z T).arg)/‖z T‖ := by
    rw [Complex.cpow_def_of_ne_zero hz0,Complex.norm_exp]
    have hh : (Complex.log (z T)*(-(1:ℂ)-Complex.I*(a:ℂ))).re =
        a*(z T).arg-log ‖z T‖ := by
      simp [Complex.mul_re,Complex.mul_im,Complex.log_re,Complex.log_im]
      ring
    rw [hh,exp_sub,exp_log hn0]
  rw [factor,norm_mul,norm_mul,hnorm,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,← neg_div]
  have heq : exp (a*(z T).arg)=exp (π*a/2)*exp (a*((z T).arg-π/2)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [heq,← mul_div_assoc]
  apply (le_div_iff₀ hn0).mpr
  have hh :
      (1:ℝ)/3 * 1 * (1/9) ≤
        exp (-a/(X:ℝ)^4) *
        (‖Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ))‖ * exp (π*a/2)) *
        exp (a*((z T).arg-π/2)) :=
    mul_le_mul
      (mul_le_mul (damp_lower hxpos ha4) (gammaHalf_scaled_lower ha0) (by norm_num) (exp_pos _).le)
      he' (by positivity) (by positivity)
  have hnormle := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ (1:ℝ)/100 by norm_num)
  nlinarith only [hh,hnormle]

private theorem quotient_upper {X a b : ℝ} (hX : 0 < X)
    (htX : X ≤ a+b) :
    ‖Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ)) * Complex.Gamma ((1/2:ℂ)+Complex.I*(b:ℂ)) /
      Complex.Gamma ((2:ℂ)+Complex.I*((a+b:ℝ):ℂ))‖ ≤ 100/(X*sqrt X) := by
  let t := a+b
  have ht : 0 < t := hX.trans_le htX
  have hπ : 0 < π := pi_pos
  have hca : 0 < cosh (π*a) := cosh_pos _
  have hcb : 0 < cosh (π*b) := cosh_pos _
  have hs : 0 < sinh (π*t) := sinh_pos_iff.mpr (by positivity)
  have hexp (s : ℝ) : exp s ≤ 2*cosh s := by
    rw [cosh_eq]
    linarith [exp_pos (-s)]
  have hsin : sinh (π*t) ≤ 4*(cosh (π*a)*cosh (π*b)) := calc
    _ ≤ exp (π*t) := by rw [sinh_eq]; linarith [exp_pos (π*t),exp_pos (-(π*t))]
    _ = exp (π*a)*exp (π*b) := by rw [← exp_add]; congr 1; dsimp [t]; ring
    _ ≤ (2*cosh (π*a))*(2*cosh (π*b)) :=
      mul_le_mul (hexp _) (hexp _) (exp_pos _).le (by positivity)
    _ = _ := by ring
  have hden : X^3 ≤ t*(1+t^2) := by
    have h := pow_le_pow_left₀ hX.le htX 3
    nlinarith only [h,ht]
  have hsq : (100/(X*sqrt X))^2 = 10000/X^3 := by
    rw [div_pow,mul_pow,sq_sqrt hX.le]
    norm_num
    ring
  have hz : (2:ℂ)+Complex.I*((a+b:ℝ):ℂ)=Complex.I*(t:ℂ)+1+1 := by
    change (2:ℂ)+Complex.I*(t:ℂ)=_
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_div,div_pow,norm_mul,mul_pow,hz,gammaHalf,gammaHalf,gammaTwo _ ht,hsq]
  have hcalc : π/cosh (π*a)*(π/cosh (π*b)) / ((1+t^2)*(t*π/sinh (π*t))) =
      (π*sinh (π*t))/((t*(1+t^2))*(cosh (π*a)*cosh (π*b))) := by
    field_simp [hca.ne',hcb.ne',hs.ne',ht.ne',hπ.ne']
  rw [hcalc]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  have h1 := mul_le_mul_of_nonneg_left hsin (show 0≤π*X^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hden (show 0≤cosh (π*a)*cosh (π*b) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show 4*π ≤ (10000:ℝ) by linarith [pi_lt_four])
    (show 0≤X^3*(cosh (π*a)*cosh (π*b)) by positivity)
  nlinarith only [h1,h2,h3]

theorem coeff_upper {X T : ℕ} {a b : ℝ} (hx : 3 ≤ X) (ht : 100 ≤ T)
    (h1 : 5*(T:ℝ)/8 ≤ a) (_h2 : a ≤ 3*(T:ℝ)/4)
    (h3 : 5*(T:ℝ)/8 ≤ b) (_h4 : b ≤ 3*(T:ℝ)/4) :
    ‖coeff X a b‖ ≤ 100/((T:ℝ)*Real.sqrt T) := by
  have ht' : (100:ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : 0 < (T:ℝ) := by linarith
  have hx0 : 0 < (X:ℝ) := by positivity
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hsum : (T:ℝ) ≤ a+b := by linarith
  have he : exp (-((a+b)/(X:ℝ)^4)) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (neg_nonpos.mpr (by positivity))
  unfold coeff
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  calc
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact quotient_upper ht0 hsum

theorem turn_near {K j : ℕ} {a : ℝ} (hj : j < K)
    (h : ∃ z : ℕ, |a-(z:ℝ)| < 1/(10^6*(K:ℝ))) :
    ‖turn j a-1‖ ≤ 1/100 := by
  obtain ⟨n,hn⟩ := h
  have hK : 0 < (K:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hjK : (j:ℝ) ≤ K := by exact_mod_cast hj.le
  have he : turn j a=Complex.exp (Complex.I*(((a-(n:ℝ))*(2*π*j):ℝ):ℂ)) := by
    unfold turn
    rw [show Complex.I*((a*(2*π*j):ℝ):ℂ) =
        Complex.I*(((a-(n:ℝ))*(2*π*j):ℝ):ℂ)+((n*j:ℕ):ℂ)*(2*π*Complex.I) by
      push_cast
      ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [he]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π*(j:ℝ))]
  have h₁ := mul_le_mul_of_nonneg_right hn.le (show 0 ≤ 2*π*(j:ℝ) by positivity)
  have h₂ : 2*π*(j:ℝ) ≤ 8*K := by
    have hp : 2*π ≤ 8 := by linarith [pi_lt_four]
    exact mul_le_mul hp hjK (by positivity) (by norm_num)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  field_simp
  norm_num

end TriangleD04eLap

namespace TriangleD04eLap
open Set MeasureTheory AnalyticNumberTheory.AnalyticTools
noncomputable section

def s (v : ℝ) : ℂ := 2 + Complex.I * (v:ℂ)
def K (X : ℕ) (v : ℝ) : ℝ → ℂ := gammaLaplaceKernel (s v) (z X)
def den (X : ℕ) (v x : ℝ) := s v - z X * (x:ℂ)
def prim (X : ℕ) (v x : ℝ) := Complex.exp (-z X * x) * (x:ℂ)^(s v) / den X v x
def rem (X : ℕ) (v x : ℝ) := z X * (Complex.exp (-z X * x) * (x:ℂ)^(s v)) /
  (den X v x)^2

theorem s_re (v : ℝ) : (s v).re = 2 := by simp [s]
theorem z_re (X : ℕ) : (z X).re = 1/(X:ℝ) := by
  rw [z,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div]
  simp
theorem z_im (X : ℕ) : (z X).im = 1 := by
  rw [z,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div]
  simp

private theorem aux_deriv {X : ℕ} {v x : ℝ} (hx : 0 < x) (hd : den X v x ≠ 0) :
    HasDerivAt (prim X v) (K X v x + rem X v x) x := by
  have hsn : s v ≠ 0 := by
    intro h
    have h0 := s_re v
    rw [h, Complex.zero_re] at h0
    norm_num at h0
  have hcast : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have a := (hcast.const_mul (-z X)).cexp
  have b := hasDerivAt_ofReal_cpow_const hx.ne' hsn
  have d := (hcast.const_mul (z X)).const_sub (s v)
  convert (a.mul b).div d hd using 1
  all_goals try rfl
  simp only [K, gammaLaplaceKernel,rem,den,Pi.mul_apply]
  have hxc := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_sub _ _ hxc,Complex.cpow_one]
  unfold den at hd
  field_simp
  ring

private theorem cpCont {a b : ℝ} (ha : 0 ≤ a) {w : ℂ} (hw : 0 < w.re) :
    ContinuousOn (fun t : ℝ => (t:ℂ)^w) (Icc a b) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact (Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (by rw [Complex.ofReal_re]; exact ha.trans hx.1)) hw).comp
      Complex.continuous_ofReal.continuousAt

theorem K_int (X : ℕ) (v : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (K X v) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact ContinuousOn.mul (show ContinuousOn (fun t : ℝ => Complex.exp (-z X * t)) _ by fun_prop)
    (cpCont ha (w:=s v - 1) (by simp [s_re]))

private theorem p_norm {X : ℕ} {v x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-z X * x) * (x:ℂ)^(s v)‖ =
      Real.exp (-(1/(X:ℝ)) * x) * x^2 := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_nonneg hx
    (by rw [s_re]; norm_num),s_re]
  simp [Complex.mul_re,z_re]

private theorem aux_prim {X : ℕ} {v x : ℝ} (hX : 100 ≤ X) (hx : 0 ≤ x)
    (hd : x/4 ≤ ‖den X v x‖) (hne : den X v x ≠ 0) : ‖prim X v x‖ ≤ 4*X := by
  have hxp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have he : Real.exp (-(1/(X:ℝ))*x) * x ≤ (X:ℝ) := by
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp (1/(X:ℝ)*x)
    have h0 := mul_le_mul_of_nonneg_right h hxp.le
    have he : (1/(X:ℝ)*x+1)*X = x+X := by field_simp
    rw [he] at h0
    linarith
  rw [prim,norm_div,p_norm hx,div_le_iff₀ (norm_pos_iff.mpr hne)]
  nlinarith only [mul_le_mul_of_nonneg_right he hx, mul_le_mul_of_nonneg_left hd hxp.le]

private theorem aux_rem {X : ℕ} {v x : ℝ} (hX : 100 ≤ X) (hx : 0 ≤ x)
    (hd : x/4 ≤ ‖den X v x‖) (hne : den X v x ≠ 0) :
    ‖rem X v x‖ ≤ 32*Real.exp (-(1/(X:ℝ))*x) := by
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hz : ‖z X‖ ≤ 2 := by
    refine (norm_add_le (1/(X:ℂ)) Complex.I).trans ?_
    rw [norm_div, norm_one, Complex.norm_natCast, Complex.norm_I]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h1]
  rw [rem,norm_div,norm_pow,norm_mul,p_norm hx,div_le_iff₀ (by positivity)]
  have he := (Real.exp_pos (-(1/(X:ℝ))*x)).le
  nlinarith only [mul_le_mul_of_nonneg_right hz (mul_nonneg he (sq_nonneg x)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) he]

private theorem exp_int_bound {X : ℕ} {a b : ℝ} (hX : 100 ≤ X) (ha : 0 ≤ a) :
    (∫ u in a..b, Real.exp (-(1/(X:ℝ))*u)) ≤ (X:ℝ) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have d (x : ℝ) :
      HasDerivAt (fun t : ℝ => -(X:ℝ) * Real.exp (-(1/(X:ℝ))*t))
        (Real.exp (-(1/(X:ℝ))*x)) x := by
    convert (((hasDerivAt_id' x).const_mul (-(1/(X:ℝ)))).exp.const_mul (-(X:ℝ))) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : Real.exp (-(1/(X:ℝ))*a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) ha)
  nlinarith only [mul_nonneg hx.le (Real.exp_pos (-(1/(X:ℝ))*b)).le,
    mul_le_mul_of_nonneg_left h1 hx.le]

theorem outside {X : ℕ} {v a b : ℝ}
    (hX : 100 ≤ X) (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : ∀ u ∈ Icc a b, 0 < |v-u| ∧ u/4 ≤ |v-u|) :
    ‖∫ u in a..b, K X v u‖ ≤ 40*X := by
  have hd (u : ℝ) (hu : u ∈ Icc a b) : u/4 ≤ ‖den X v u‖ ∧ den X v u ≠ 0 := by
    have h : |v-u| ≤ ‖den X v u‖ := by
      simpa [den,s,Complex.mul_im,z_im] using Complex.abs_im_le_norm (den X v u)
    exact ⟨(hs u hu).2.trans h,norm_pos_iff.mp ((hs u hu).1.trans_le h)⟩
  have hw : ContinuousOn (fun u : ℝ => Complex.exp (-z X * u) * (u:ℂ)^(s v)) (Icc a b) :=
    ContinuousOn.mul (by fun_prop) (cpCont ha (by rw [s_re]; norm_num))
  have hden : ContinuousOn (den X v) (Icc a b) := by unfold den; fun_prop
  have hc : ContinuousOn (prim X v) (Icc a b) :=
    hw.div hden (fun u hu => (hd u hu).2)
  have hr : IntervalIntegrable (rem X v) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    have hc0 : ContinuousOn (fun _ : ℝ => z X) (Icc a b) := continuousOn_const
    exact (hc0.mul hw).div (hden.pow 2)
      (fun u hu => pow_ne_zero 2 (hd u hu).2)
  have hk := K_int X v ha hab
  have hfund : (∫ u in a..b, K X v u + rem X v u) = prim X v b - prim X v a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun u hu => aux_deriv (ha.trans_lt hu.1) (hd u (Ioo_subset_Icc_self hu)).2) (hk.add hr)
  rw [intervalIntegral.integral_add hk hr] at hfund
  have hrem : ‖∫ u in a..b, rem X v u‖ ≤ 32*X := by
    have h' : ‖∫ u in a..b, rem X v u‖ ≤ ∫ u in a..b, 32 * Real.exp (-(1/(X:ℝ))*u) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab _ (Continuous.intervalIntegrable
        (by fun_prop) _ _)
      apply Filter.Eventually.of_forall
      intro u hu
      have he := hd u (Ioc_subset_Icc_self hu)
      exact aux_rem hX (ha.trans hu.1.le) he.1 he.2
    rw [intervalIntegral.integral_const_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (exp_int_bound hX ha) (by norm_num))
  have h1 := hd a (left_mem_Icc.mpr hab)
  have h2 := hd b (right_mem_Icc.mpr hab)
  rw [eq_sub_of_add_eq hfund]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hrem).trans
  linarith only [aux_prim hX ha h1.1 h1.2,aux_prim hX (ha.trans hab) h2.1 h2.2]

end
end TriangleD04eLap

namespace TriangleD04eLap
open Filter Set MeasureTheory AnalyticNumberTheory.AnalyticTools

theorem window_pos {X : ℕ} {v : ℝ} (hX : 100 ≤ X)
    (hl : 5*(X:ℝ)/4 ≤ v) (hh : v ≤ 3*(X:ℝ)/2) :
    ‖z X ^ (-(s v)) * Complex.Gamma (s v) - ∫ x in (X:ℝ)..2*X, K X v x‖ ≤ 80*X := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hu := outside (v:=v) (a:=0) (b:=(X:ℝ)) hX le_rfl hx.le (by
    intro u hu
    obtain ⟨_,he⟩ := hu
    rw [abs_of_nonneg (by linarith : 0 ≤ v-u)]
    constructor <;> linarith)
  have hs : 0 < (s v).re := by rw [s_re]; norm_num
  have hz : 0 < (z X).re := by rw [z_re]; positivity
  have hlim := intervalIntegral_tendsto_integral_Ioi (0:ℝ)
    (integrable_gammaLaplaceKernel hs hz) tendsto_id
  rw [← integral_gammaLaplaceKernel_rightHalfPlane hs hz]
  refine le_of_tendsto ((hlim.sub_const (∫ x in (X:ℝ)..2*X, K X v x)).norm) ?_
  filter_upwards [eventually_ge_atTop (2*(X:ℝ))] with t ht
  have ht' := outside (v:=v) hX (by positivity : 0 ≤ 2*(X:ℝ)) ht (by
    intro u hu
    have h := hu.1
    rw [abs_of_nonpos (by linarith : v-u ≤ 0)]
    constructor <;> linarith)
  change ‖(∫ x in (0:ℝ)..t, K X v x) - ∫ x in (X:ℝ)..2*X, K X v x‖ ≤ _
  have hg : (X:ℝ) ≤ 2*X := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (K_int X v le_rfl (hx.le.trans hg))
        (K_int X v (by positivity) ht),
    ← intervalIntegral.integral_add_adjacent_intervals (K_int X v le_rfl hx.le)
        (K_int X v hx.le hg), add_right_comm, add_sub_cancel_right]
  apply (norm_add_le _ _).trans
  linarith only [hu,ht']

end TriangleD04eLap

namespace TriangleD04eLap
open Set MeasureTheory AnalyticNumberTheory.AnalyticTools
open scoped ComplexConjugate

private theorem kernel_formula (X : ℕ) (v : ℝ) {x : ℝ} (hx : 0 < x) :
    K X v x = weight X x * Complex.exp (Complex.I * ((v*Real.log x:ℝ):ℂ)) := by
  have hxc := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [K,gammaLaplaceKernel,s,show (2:ℂ)+Complex.I*v-1 = 1 + Complex.I*v by ring,
    Complex.cpow_add _ _ hxc,Complex.cpow_one,Complex.cpow_def_of_ne_zero hxc,
    Complex.ofReal_mul,Complex.ofReal_log hx.le,weight]
  rw [show Complex.log (x:ℂ)*(Complex.I*v)=Complex.I*(v*Complex.log (x:ℂ)) by ring]
  ring

noncomputable def stretch (j : ℕ) : ℝ := Real.exp (2*Real.pi*j)

noncomputable def chart (X T j : ℕ) (a b : ℝ) : ℂ :=
  ∫ x in (T:ℝ)..2*T, weight T x * wave X a b (x*stretch j)

theorem stretch_pos (j : ℕ) : 0 < stretch j := Real.exp_pos _

private theorem chart_eq (X T j : ℕ) (a b : ℝ) (hT : 100 ≤ T) :
    chart X T j a b =
      turn j a * turn j b * coeff X a b * (∫ x in (T:ℝ)..2*T, K T (a+b) x) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hab : (T:ℝ) ≤ 2*T := by linarith
  rw [chart, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hx' := ht.trans_le hx.1
  dsimp only
  rw [kernel_formula _ _ hx',wave,Real.log_mul hx'.ne' (stretch_pos _).ne',stretch,Real.log_exp]
  have he : Complex.exp (Complex.I * (((a+b)*(Real.log x + 2*Real.pi*j):ℝ):ℂ)) =
      turn j a * turn j b * Complex.exp (Complex.I * (((a+b)*Real.log x:ℝ):ℂ)) := by
    unfold turn
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

private theorem turn_norm (j : ℕ) (a : ℝ) : ‖turn j a‖ = 1 := by
  rw [turn,Complex.norm_exp]
  simp

private theorem exact_term (X T : ℕ) (a b : ℝ) :
    factor X T a * factor X T b =
      coeff X a b * (z T ^ (-(s (a+b))) * Complex.Gamma (s (a+b))) := by
  have hz : z T ≠ 0 := by
    intro h
    have hp := z_im T
    rw [h,Complex.zero_im] at hp
    norm_num at hp
  have hg : Complex.Gamma (s (a+b)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [s_re]; norm_num)
  have he : Complex.exp (-(((a+b)/(X:ℝ)^4:ℝ):ℂ)) =
      Complex.exp (-((a/(X:ℝ)^4:ℝ):ℂ)) * Complex.exp (-((b/(X:ℝ)^4:ℝ):ℂ)) := by
    rw [← Complex.exp_add,add_div,Complex.ofReal_add,neg_add]
  have hs : -s (a+b) = (-(1:ℂ)-Complex.I*(a:ℂ)) + (-(1:ℂ)-Complex.I*(b:ℂ)) := by
    unfold s
    push_cast
    ring
  unfold factor coeff
  rw [he,hs,Complex.cpow_add _ _ hz]
  unfold s at *
  field_simp

theorem chart_error {X T : ℕ} {a b : ℝ} (j : ℕ) (ht : 10^40 ≤ T)
    (h1 : 5*(T:ℝ)/8 ≤ a) (h2 : a ≤ 3*(T:ℝ)/4)
    (h3 : 5*(T:ℝ)/8 ≤ b) (h4 : b ≤ 3*(T:ℝ)/4)
    (hc : ‖coeff X a b‖ ≤ 100/((T:ℝ)*Real.sqrt T)) :
    ‖(turn j a * factor X T a) * (turn j b * factor X T b) - chart X T j a b‖ ≤
      1/10^8 := by
  have hT : 100 ≤ T := by omega
  have ht' : (10:ℝ)^40 ≤ T := by exact_mod_cast ht
  have ht0 : 0 < (T:ℝ) := by linarith
  have hv : 5*(T:ℝ)/4 ≤ a+b := by linarith
  have hpos := window_pos hT hv (by linarith)
  rw [mul_mul_mul_comm,exact_term,chart_eq X T j a b hT,← mul_assoc,← mul_sub,
    norm_mul,norm_mul,norm_mul,turn_norm,turn_norm,one_mul,one_mul]
  refine (mul_le_mul hc hpos (norm_nonneg _) (by positivity)).trans ?_
  have hs : (10:ℝ)^20 ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by positivity) ht0.le]
    norm_num at ht' ⊢
    exact ht'
  field_simp
  linarith

end TriangleD04eLap

namespace TriangleD04eLap
open Finset

private theorem real_parts (A : Finset ℝ) (f : ℝ → ℝ) (B : ℝ)
    (h : ∀ S ⊆ A, |∑ i ∈ S, f i| ≤ B) : ∑ i ∈ A, |f i| ≤ 2*B := by
  have hp := (abs_le.mp (h (A.filter fun i => 0 ≤ f i) (filter_subset _ _))).2
  have hn := (abs_le.mp (h (A.filter fun i => ¬ 0 ≤ f i) (filter_subset _ _))).1
  have habs (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
    split
    · exact abs_of_nonneg (by assumption)
    · exact abs_of_neg (by linarith)
  simp_rw [habs]
  rw [Finset.sum_ite,Finset.sum_neg_distrib]
  linarith

private theorem large_subsum (A : Finset ℝ) (f : ℝ → ℂ) :
    ∃ S ⊆ A, (∑ i ∈ A, ‖f i‖)/5 ≤ ‖∑ i ∈ S, f i‖ := by
  by_contra! h
  let B := (∑ i ∈ A, ‖f i‖)/5
  have hr := real_parts A (fun i => (f i).re) B (fun S hS => by
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (h S hS).le)
  have hi := real_parts A (fun i => (f i).im) B (fun S hS => by
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (h S hS).le)
  have hh := sum_le_sum (s:=A) (fun i _ => Complex.norm_le_abs_re_add_abs_im (f i))
  rw [sum_add_distrib] at hh
  have hp := h ∅ (empty_subset _)
  rw [sum_empty,norm_zero] at hp
  unfold B at *
  linarith

theorem select_phases {X T K : ℕ} (A : Finset ℝ) (hx : 3 ≤ X) (ht : 100 ≤ T)
    (hxt : T ≤ X^2)
    (ha : ∀ a ∈ A, 5*(T:ℝ)/8 ≤ a ∧ a ≤ 3*(T:ℝ)/4 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0 ∧ ∃ z : ℕ, |a-(z:ℝ)| < 1/(10^6*(K:ℝ))) :
    ∃ S ⊆ A, ∀ j < K, (A.card:ℝ)/600 ≤ ‖∑ a ∈ S, turn j a * factor X T a‖ := by
  obtain ⟨S,hS,hm⟩ := large_subsum A (factor X T)
  refine ⟨S,hS,fun j hj => ?_⟩
  have herr : ‖(∑ a ∈ S, turn j a * factor X T a) - ∑ a ∈ S, factor X T a‖ ≤
      (1/100)*(∑ a ∈ A, ‖factor X T a‖) := by
    rw [← sum_sub_distrib,Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => norm_nonneg _)).trans ?_
    refine sum_le_sum fun i hi => ?_
    rw [← sub_one_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (turn_near hj (ha i hi).2.2.2) (norm_nonneg _)
  have hlow : (∑ _ ∈ A, (1:ℝ)/100) ≤ (∑ a ∈ A, ‖factor X T a‖) :=
    sum_le_sum fun a ha' => factor_lower hx ht hxt (ha a ha').1 (ha a ha').2.1
  rw [sum_const,nsmul_eq_mul] at hlow
  have hnorm := norm_sub_norm_le (∑ a ∈ S, factor X T a)
    (∑ a ∈ S, turn j a * factor X T a)
  rw [norm_sub_rev] at hnorm
  linarith only [herr,hlow,hm,hnorm]

end TriangleD04eLap

namespace TriangleD04eLap
open Finset

theorem block_test {X T j : ℕ} (A B S U : Finset ℝ)
    (hx : 3 ≤ X) (ht : 10^40 ≤ T)
    (ha : (T:ℝ)/1000 ≤ A.card) (hb : (T:ℝ)/1000 ≤ B.card)
    (hs : S ⊆ A) (hu : U ⊆ B)
    (hS : ∀ a ∈ A, 5*(T:ℝ)/8 ≤ a ∧ a ≤ 3*(T:ℝ)/4)
    (hU : ∀ a ∈ B, 5*(T:ℝ)/8 ≤ a ∧ a ≤ 3*(T:ℝ)/4)
    (hl : (A.card:ℝ)/600 ≤ ‖∑ a ∈ S, turn j a * factor X T a‖)
    (hr : (B.card:ℝ)/600 ≤ ‖∑ b ∈ U, turn j b * factor X T b‖) :
    (T:ℝ)^2/10^12 ≤ ‖∑ a ∈ S, ∑ b ∈ U, chart X T j a b‖ := by
  let F := fun a => turn j a * factor X T a
  have herr : ‖((∑ a ∈ S, F a) * (∑ b ∈ U, F b)) -
      (∑ a ∈ S, ∑ b ∈ U, chart X T j a b)‖ ≤ (A.card:ℝ)*B.card/10^8 := by
    rw [sum_mul,←sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    apply le_trans (b := ∑ _ ∈ S, ∑ _ ∈ U, (1:ℝ)/10^8)
    · refine sum_le_sum fun a ha => ?_
      rw [mul_sum,←sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      obtain ⟨ha₁,ha₂⟩ := hS a (hs ha)
      obtain ⟨hb₁,hb₂⟩ := hU b (hu hb)
      exact chart_error j ht ha₁ ha₂ hb₁ hb₂
        (coeff_upper hx (by omega) ha₁ ha₂ hb₁ hb₂)
    · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      have hmul : (S.card:ℝ)*U.card ≤ (A.card:ℝ)*B.card :=
        mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_le.mpr (card_le_card hu))
          (by positivity) (by positivity)
      linarith only [hmul]
  have hmain := mul_le_mul hl hr (by positivity) (norm_nonneg _)
  have htri := (norm_sub_norm_le _ _).trans herr
  rw [norm_mul] at htri
  have hsize := mul_le_mul ha hb (by positivity) (by positivity)
  unfold F at htri
  linarith only [hmain,htri,hsize,sq_nonneg (T:ℝ)]

end TriangleD04eLap

namespace TriangleD04eLap
open MeasureTheory Set

private theorem weight_le {X : ℕ} {u : ℝ} (hu : 0 ≤ u) : ‖weight X u‖ ≤ u := by
  rw [weight, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, Complex.norm_exp]
  refine mul_le_of_le_one_right hu (Real.exp_le_one_iff.mpr ?_)
  simp only [z, Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.I_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero, one_div, Complex.inv_re,
    Complex.natCast_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (div_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))) hu

private theorem assess {t : ℝ} {u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : u ≤ 2*t)
    (J : ℝ) (w p : ℂ) (hw : ‖w‖ ≤ u) :
    2 * J * ‖w*p‖ ≤ J^2/t + 8*t^4 * (‖p‖^2/u) := by
  have he : ‖w*p‖^2 ≤ 8*t^3 * (‖p‖^2/u) := by
    rw [norm_mul,mul_pow,← mul_div_assoc,le_div_iff₀ hu]
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le h 3) (sq_nonneg ‖p‖)
    have hd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2)
        (sq_nonneg ‖p‖)) hu.le
    nlinarith only [hc,hd]
  have hg := mul_le_mul_of_nonneg_left he (sq_nonneg t)
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add, mul_div_cancel₀ _ ht.ne']
  nlinarith only [hg,sq_nonneg (J-t*‖w*p‖)]

theorem assess_integral {T : ℕ} (hT : 0 < (T:ℝ)) {p : ℝ → ℂ}
    (hp : ContinuousOn p (Icc (T:ℝ) (2*(T:ℝ)))) :
    ‖∫ u in (T:ℝ)..2*T, weight T u * p u‖^2 ≤
      8*(T:ℝ)^4 * (∫ u in (T:ℝ)..2*T, ‖p u‖^2/u) := by
  have hab : (T:ℝ) ≤ 2*T := by linarith
  let I := Icc (T:ℝ) (2*(T:ℝ))
  let w := fun u : ℝ => weight T u * p u
  let e := fun u : ℝ => ‖p u‖^2/u
  have hw : IntegrableOn w I :=
    ((show Continuous (weight T) by unfold weight; fun_prop).continuousOn.mul hp).integrableOn_Icc
  have he : IntegrableOn e I :=
    ((hp.norm.pow 2).div continuousOn_id (fun _ hu => (hT.trans_le hu.1).ne')).integrableOn_Icc
  let J := ‖∫ u in I, w u‖
  have hvol : volume.real I = T := by
    rw [Real.volume_real_Icc,show 2*(T:ℝ)-T=T by ring,max_eq_left hT.le]
  have hk : IntegrableOn (fun _ : ℝ => J^2 / T) I := integrable_const _
  have hh : (∫ u in I, 2 * J * ‖w u‖) ≤
      ∫ u in I, J^2 / T + 8*(T:ℝ)^4 * e u := by
    refine setIntegral_mono_on (hw.norm.const_mul _) (hk.add (he.const_mul _))
      measurableSet_Icc fun u hu => ?_
    exact assess hT (hT.trans_le hu.1) hu.2 J _ _ (weight_le (hT.le.trans hu.1))
  rw [integral_const_mul, integral_add hk (he.const_mul (8*(T:ℝ)^4)),
    integral_const_mul,setIntegral_const,hvol,smul_eq_mul,mul_div_cancel₀ _ hT.ne'] at hh
  have hj : J ≤ ∫ u in I, ‖w u‖ := norm_integral_le_integral_norm _
  have hh' := (mul_le_mul_of_nonneg_left hj (by unfold J; positivity : 0 ≤ 2*J)).trans hh
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  change J^2 ≤ 8*(T:ℝ)^4*(∫ u in I, e u)
  linarith only [hh']

end TriangleD04eLap

namespace TriangleD04eLap
open MeasureTheory Set

private theorem wave_chart (X T j : ℕ) (a b : ℝ) (hT : 0 < (T:ℝ)) :
    ContinuousOn (fun u => wave X a b (u*stretch j)) (Icc (T:ℝ) (2*T)) := by
  have hs := stretch_pos j
  have hl : ContinuousOn (fun u : ℝ => Real.log (u*stretch j)) (Icc (T:ℝ) (2*T)) :=
    (continuousOn_id.mul continuousOn_const).log
      (fun _ hu => (mul_pos (hT.trans_le hu.1) hs).ne')
  exact continuousOn_const.mul ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul hl))).cexp)

theorem rectangle_cont (X : ℕ) (A B : Finset ℝ) :
    ContinuousOn (fun u => ∑ a ∈ A, ∑ b ∈ B, wave X a b u) (Ioi 0) := by
  refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
  have hl : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun x hu => (show (0:ℝ) < x from hu).ne'
  exact continuousOn_const.mul ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul hl))).cexp)

private theorem chart_sum (X T j : ℕ) (A B : Finset ℝ) (hT : 0 < (T:ℝ)) :
    (∑ a ∈ A, ∑ b ∈ B, chart X T j a b) =
    ∫ u in (T:ℝ)..2*T, weight T u * (∑ a ∈ A, ∑ b ∈ B, wave X a b (u*stretch j)) := by
  have hab : (T:ℝ) ≤ 2*T := by linarith
  let H (a b : ℝ) (u : ℝ) := weight T u * wave X a b (u*stretch j)
  have hf (a b : ℝ) : IntervalIntegrable (H a b) volume (T:ℝ) (2*T) :=
    ((show Continuous (weight T) by unfold weight; fun_prop).continuousOn.mul
      (wave_chart X T j a b hT)).intervalIntegrable_of_Icc hab
  have hi (a : ℝ) :
      IntervalIntegrable (fun u => ∑ b ∈ B, H a b u) volume (T:ℝ) (2*T) := by
    convert IntervalIntegrable.sum B (fun b _ => hf a b) using 1
    ext u
    rw [Finset.sum_apply]
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s:=A) (f:=fun a u => ∑ b ∈ B, H a b u) (fun a _ => hi a)]
  exact Finset.sum_congr rfl (fun a _ => (intervalIntegral.integral_finsetSum
    (s:=B) (f:=H a) (fun b _ => hf a b)).symm)

private theorem scale_integral (j : ℕ) (p : ℝ → ℂ) (t : ℝ) :
    (∫ u in t..2*t, ‖p (u*stretch j)‖^2/u) =
      ∫ u in t*stretch j..2*t*stretch j, ‖p u‖^2/u := by
  rw [← intervalIntegral.smul_integral_comp_mul_right (fun u => ‖p u‖^2/u) (stretch j),
    smul_eq_mul,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_

  rw [← div_div, mul_div_cancel₀ _ (stretch_pos j).ne']

theorem chart_lower {X T j : ℕ} (A B : Finset ℝ) (hT : 0 < (T:ℝ))
    (h : (T:ℝ)^2/10^12 ≤ ‖∑ a ∈ A, ∑ b ∈ B, chart X T j a b‖) :
    (1:ℝ)/10^40 ≤ ∫ u in (T:ℝ)*stretch j..2*T*stretch j,
      ‖∑ a ∈ A, ∑ b ∈ B, wave X a b u‖^2/u := by
  let p (u : ℝ) := ∑ a ∈ A, ∑ b ∈ B, wave X a b u
  have hc : ContinuousOn (fun u => p (u*stretch j)) (Icc (T:ℝ) (2*T)) :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      wave_chart X T j a b hT
  rw [chart_sum X T j A B hT] at h
  have hl := (pow_le_pow_left₀ (by positivity) h 2).trans (assess_integral hT hc)
  rw [scale_integral j p (T:ℝ)] at hl
  change (1:ℝ)/10^40 ≤ ∫ u in (T:ℝ)*stretch j..2*T*stretch j, ‖p u‖^2/u
  apply (mul_le_mul_iff_right₀ (show 0 < 8*(T:ℝ)^4 by positivity)).mp
  refine le_trans ?_ hl
  nlinarith only [show 0 ≤ (T:ℝ)^4 by positivity]

end TriangleD04eLap

namespace TriangleD04eLap
open MeasureTheory Set

theorem stretch_one (j : ℕ) : 1 ≤ stretch j := by
  exact Real.one_le_exp_iff.mpr (by positivity)

private theorem stretch_step (j : ℕ) : 2*stretch j ≤ stretch (j+1) := by
  rw [stretch, stretch, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [Real.add_one_le_exp (2*Real.pi), Real.pi_gt_three]

theorem large_energy {X T K : ℕ} (p : ℝ → ℂ) (hp : ContinuousOn p (Ioi 0))
    (hx : 3 ≤ X) (htx : X ≤ T)
    (hfit : 2*(T:ℝ)*Real.exp (2*Real.pi*K) ≤ (X:ℝ)^2)
    (hall : ∀ j < K, (1:ℝ)/10^40 ≤
      ∫ u in (T:ℝ)*stretch j..2*T*stretch j, ‖p u‖^2/u) :
    (K:ℝ)/10^40 ≤ energy X p := by
  let f (u : ℝ) := ‖p u‖^2/u
  let b (j : ℕ) := (T:ℝ)*stretch j
  have hx0 : 0 < (X:ℝ) := by positivity
  have ht : 0 < (T:ℝ) := hx0.trans_le (Nat.cast_le.mpr htx)
  have hb (j : ℕ) : (T:ℝ) ≤ b j := le_mul_of_one_le_right ht.le (stretch_one _)
  have hb' (j : ℕ) : 2*(T:ℝ)*stretch j ≤ b (j+1) := by
    simpa only [b, mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left (stretch_step j) ht.le
  have hbj (j : ℕ) : b j ≤ 2*(T:ℝ)*stretch j := by
    exact mul_le_mul_of_nonneg_right (by linarith : (T:ℝ) ≤ 2*T) (stretch_pos j).le
  have hi {a c : ℝ} (ha : 0 < a) (hc : a ≤ c) : IntervalIntegrable f volume a c := by
    have hpa := hp.mono (show Icc a c ⊆ Ioi 0 from fun _ h => ha.trans_le h.1)
    exact ((hpa.norm.pow 2).div continuousOn_id
      (fun _ hu => (ha.trans_le hu.1).ne')).intervalIntegrable_of_Icc hc
  have hn {a c : ℝ} (ha : 0 < a) : 0 ≤ᵐ[volume.restrict (Ioc a c)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact div_nonneg (sq_nonneg _) (ha.trans hu.1).le
  have hm (j : ℕ) := (hbj j).trans (hb' j)
  have hi' (j : ℕ) (_ : j < K) := hi (ht.trans_le (hb j)) (hm j)
  have hK : b K ≤ (X:ℝ)^2 + 1 := by
    change 2*(T:ℝ)*stretch K ≤ (X:ℝ)^2 at hfit
    linarith only [hbj K,hfit]
  have hfull : (X:ℝ) ≤ b 0 := (Nat.cast_le.mpr htx).trans (hb 0)
  have hbk : b 0 ≤ b K := monotone_nat_of_le_succ hm (Nat.zero_le K)
  apply le_trans (b := ∑ _ ∈ Finset.range K, (1:ℝ)/10^40)
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div,le_refl]
  refine (Finset.sum_le_sum (s:=Finset.range K) (g:=fun j => ∫ u in b j..b (j+1), f u)
    (fun j hj => (hall j (Finset.mem_range.mp hj)).trans (intervalIntegral.integral_mono_interval
      le_rfl (hbj j) (hb' j) (hn (ht.trans_le (hb j))) (hi' j (Finset.mem_range.mp hj))))).trans ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals hi']
  exact intervalIntegral.integral_mono_interval hfull hbk hK (hn hx0)
    (hi hx0 (hfull.trans (hbk.trans hK)))

end TriangleD04eLap

namespace TriangleD04eLap

open Finset

private theorem zero_pack {K : ℕ} (hK : 0 < K)
    (gap : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in Filter.atTop,
      ∃ a : ℝ, |a - t| < δ ∧ riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0) :
    ∃ U : ℝ, ∀ T : ℕ, 10^40 ≤ T → U ≤ (T:ℝ)/2 →
      ∃ A : Bool → Finset ℝ, (∀ b, (T:ℝ)/1000 ≤ ((A b).card:ℝ)) ∧
      (∀ b, ∀ a ∈ A b, 5*(T:ℝ)/8 ≤ a ∧ a ≤ 3*(T:ℝ)/4 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0 ∧ ∃ z : ℕ, |a-(z:ℝ)| < 1/(10^6*(K:ℝ))) ∧
      (∀ b, ∀ a ∈ A b, ∀ c, ∀ z ∈ A c, |a-z| ≤ 1 → b=c ∧ a=z) := by
  classical
  let δ : ℝ := 1/(10^6*(K:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by
    unfold δ
    have h1 : (1:ℝ) ≤ K := by exact_mod_cast hK
    exact (div_le_iff₀ (by positivity : 0 < 10^6*(K:ℝ))).mpr (by linarith)
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.1 (gap δ hδ)
  refine ⟨U,?_⟩
  intro T hT ht
  let n := T / 100
  let center (b : Bool) (i : Fin n) : ℕ :=
    (5*T)/8 + 2 + 8*i.val + (if b then 4 else 0)
  have bounds (b : Bool) (i : Fin n) :
      5*(T:ℝ)/8+1 ≤ (center b i:ℝ) ∧ (center b i:ℝ)+1 ≤ 3*(T:ℝ)/4 := by
    have hi : i.val < T / 100 := i.isLt
    have h1 : 5*(T:ℝ)+8 ≤ 8*(center b i:ℝ) := by
      exact_mod_cast (show 5*T+8 ≤ 8*center b i by unfold center; split <;> omega)
    have h2 : 4*(center b i:ℝ)+4 ≤ 3*(T:ℝ) := by
      exact_mod_cast (show 4*center b i+4 ≤ 3*T by unfold center; split <;> omega)
    constructor <;> linarith
  have huse (b : Bool) (i : Fin n) : U ≤ (center b i:ℝ) := by
    linarith [(bounds b i).1, show 0 ≤ (T:ℝ) by positivity]
  choose v hv using fun b i => hU (center b i) (huse b i)
  have close (b : Bool) (i : Fin n) (c : Bool) (j : Fin n)
      (hh : |v b i - v c j| ≤ 1) : b = c ∧ i = j := by
    have hb := abs_lt.mp ((hv b i).1.trans_le hδ')
    have hc := abs_lt.mp ((hv c j).1.trans_le hδ')
    obtain ⟨hl,hu⟩ := abs_le.mp hh
    have hp : center b i < center c j+3 := by
      exact_mod_cast (show (center b i:ℝ) < (center c j:ℝ)+3 by linarith)
    have hq : center c j < center b i+3 := by
      exact_mod_cast (show (center c j:ℝ) < (center b i:ℝ)+3 by linarith)
    cases b <;> cases c <;> simp [center,Fin.ext_iff] at hp hq ⊢ <;> omega
  refine ⟨fun b => univ.image (v b),?_,?_,?_⟩
  · intro b
    have inj : Function.Injective (v b) := by
      intro i j h
      exact (close b i b j (by simp [h])).2
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have h1 : (T:ℝ) ≤ 1000*(n:ℝ) := by
      exact_mod_cast (show T ≤ 1000*n by unfold n; omega)
    linarith
  · intro b a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    have hab := abs_lt.mp ((hv b i).1.trans_le hδ')
    obtain ⟨h₁,h₂⟩ := bounds b i
    exact ⟨by linarith, by linarith, (hv b i).2, center b i, (hv b i).1⟩
  · intro b a ha c z hz h
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨rfl,rfl⟩ := close b i c j h
    exact ⟨rfl,rfl⟩

theorem scales (C : ℝ) (hC : 0 < C)
    (gap : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in Filter.atTop,
      ∃ a : ℝ, |a - t| < δ ∧ riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0) :
    ∃ (X d r K : ℕ) (T : Fin d → ℕ) (A : Fin d → Bool → Finset ℝ),
      3 ≤ X ∧ 0 < K ∧
      (∀ s : ℝ, (X:ℝ)/2-1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3)) ∧
      (∀ i, 10^40 ≤ T i ∧ X ≤ T i ∧ 2*(T i:ℝ)*Real.exp (2*Real.pi*K) ≤ (X:ℝ)^2) ∧
      (∀ i b, (T i:ℝ)/1000 ≤ ((A i b).card:ℝ)) ∧
      (∀ i b, ∀ a ∈ A i b, 5*(T i:ℝ)/8 ≤ a ∧ a ≤ 3*(T i:ℝ)/4 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0 ∧ ∃ z : ℕ, |a-(z:ℝ)| < 1/(10^6*(K:ℝ))) ∧
      (∀ i b, ∀ a ∈ A i b, ∀ j c, ∀ z ∈ A j c, |a-z| ≤ 1 → i=j ∧ b=c ∧ a=z) ∧
      C * (Real.log X)^5 < (r:ℝ)^4 * (d:ℝ) * (K:ℝ) / 10^40 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (10^48*C)
  have hK0 : 0 < K := by exact_mod_cast (show (0:ℝ) < K by linarith)
  obtain ⟨U,hU⟩ := zero_pack hK0 gap
  obtain ⟨d,hd⟩ := exists_nat_gt
    (max (10^40:ℝ) (max (2*U) (Real.exp (2*Real.pi*K))))
  obtain ⟨hd1,hd2⟩ := max_lt_iff.mp hd
  obtain ⟨hUd,he⟩ := max_lt_iff.mp hd2
  have hd0 : (0:ℝ) < d := by linarith
  have hdd : (d:ℝ) < (2:ℝ)^d := by exact_mod_cast Nat.lt_two_pow_self
  let X : ℕ := 2^(2*d)
  have hX : (X:ℝ) = (2:ℝ)^(2*d) := by simp [X]
  have hbig : (d:ℝ) < X := hdd.trans_le (by
    rw [hX]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  have hX₀ : 10^40 ≤ X := by exact_mod_cast (hd1.trans hbig).le
  let T (i : Fin d) := X * 2^i.val
  have hTlo (i : Fin d) : X ≤ T i := Nat.le_mul_of_pos_right _ (by positivity)
  have hTlo' (i : Fin d) : (X:ℝ) ≤ T i := by exact_mod_cast hTlo i
  have hT (i : Fin d) : T i = 2^(2*d+i.val) := (pow_add 2 (2*d) i.val).symm
  have hT' (i : Fin d) : (T i:ℝ) = (2:ℝ)^(2*d+i.val) := by exact_mod_cast hT i
  have hTU (i : Fin d) : U ≤ (T i:ℝ)/2 := by linarith [hTlo' i]
  choose A hA using fun i : Fin d => hU (T i) (hX₀.trans (hTlo i)) (hTU i)
  have hlog : (d:ℝ) ≤ Real.log (X:ℝ) ∧ Real.log (X:ℝ) ≤ 2*d := by
    rw [hX,Real.log_pow]
    push_cast
    constructor
    · nlinarith [Real.log_two_gt_d9]
    · nlinarith [Real.log_two_lt_d9]
  have pair {i j : Fin d} (h : i < j) : 2*(T i:ℝ) ≤ (T j:ℝ) := by
    rw [hT',hT',←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have apart {i j : Fin d} {x y : ℝ} (h : i < j)
      (hx : x ≤ 3*(T i:ℝ)/4) (hy : 5*(T j:ℝ)/8 ≤ y) : 1 < y - x := by
    linarith [pair h,hTlo' i]
  refine ⟨X,d,d,K,T,A,by omega,hK0,?_,?_,fun i => (hA i).1,fun i => (hA i).2.1,?_,?_⟩
  · intro s hs
    have hb : Real.log (X:ℝ) ≤ Real.log (2*(|s|+3)) :=
      Real.log_le_log (by linarith) (by linarith [le_abs_self s])
    rw [Real.log_mul (by norm_num) (by positivity)] at hb
    linarith [hlog.1,Real.log_two_lt_d9]
  · intro i
    refine ⟨hX₀.trans (hTlo i),hTlo i,?_⟩
    calc
      _ ≤ 2*(T i:ℝ) * (2:ℝ)^d :=
        mul_le_mul_of_nonneg_left (he.trans hdd).le (by positivity)
      _ ≤ (X:ℝ)^2 := by
        rw [hT',hX,← pow_succ',← pow_add,← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  · intro i b a ha j c z hz hon
    obtain ⟨ha₁,ha₂,_⟩ := (hA i).2.1 b a ha
    obtain ⟨hz₁,hz₂,_⟩ := (hA j).2.1 c z hz
    rcases lt_trichotomy i j with hij | rfl | hji
    · linarith [apart hij ha₂ hz₁,(abs_le.mp hon).1]
    · exact ⟨rfl,(hA i).2.2 b a ha c z hz hon⟩
    · linarith [apart hji hz₂ ha₁,(abs_le.mp hon).2]
  · have hpow := pow_le_pow_left₀ (show 0 ≤ Real.log (X:ℝ) by linarith [hlog.1]) hlog.2 5
    refine (mul_le_mul_of_nonneg_left hpow hC.le).trans_lt ?_
    nlinarith only [mul_lt_mul_of_pos_right hK (pow_pos hd0 5),
      mul_pos hC (pow_pos hd0 5)]

end TriangleD04eLap

namespace TriangleD04eLap
open Finset

theorem build_lower (C : ℝ) (hC : 0 < C)
    (gap : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in Filter.atTop,
      ∃ a : ℝ, |a - t| < δ ∧ riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0) :
    ∃ (X d r : ℕ) (B : Fin d → Bool → Finset ℝ), 3 ≤ X ∧
      (∀ i b, ∀ a ∈ B i b, (X:ℝ)/2 ≤ a ∧ a ≤ (X:ℝ)^5 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0) ∧
      (∀ i b, ∀ a ∈ B i b, ∀ j c, ∀ z ∈ B j c, |a-z| ≤ 1 → i=j ∧ b=c ∧ a=z) ∧
      (∀ s : ℝ, (X:ℝ)/2-1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3)) ∧
      C * (Real.log X)^5 < (r:ℝ)^4 *
        (∑ i, energy X (fun u => ∑ a ∈ B i false, ∑ b ∈ B i true, wave X a b u)) := by
  obtain ⟨X,d,r,k,T,A,hx,_,hd,ht,hsize,ha,hsep,hbig⟩ := scales C hC gap
  have hT (i : Fin d) : 100 ≤ T i := by have hi := (ht i).1; omega
  have ht' (i : Fin d) : T i ≤ X^2 := by
    have heq := (ht i).2.2
    have hl : 2*(T i:ℝ) ≤ 2*(T i:ℝ)*Real.exp (2*Real.pi*k) :=
      le_mul_of_one_le_right (by positivity) (stretch_one k)
    exact_mod_cast (show (T i:ℝ) ≤ (X:ℝ)^2 by linarith [show 0 ≤ (T i:ℝ) by positivity])
  choose B hB hb using fun i b => select_phases (A i b) hx (hT i) (ht' i) (ha i b)
  refine ⟨X,d,r,B,hx,?_,?_,hd,?_⟩
  · intro i b a ha'
    obtain ⟨hl,hu,hz,_⟩ := ha i b a (hB i b ha')
    have hxt : (X:ℝ) ≤ (T i:ℝ) := by exact_mod_cast (ht i).2.1
    have h0 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have htx : (T i:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast ht' i
    have ht5 : (X:ℝ)^2 ≤ (X:ℝ)^5 := pow_le_pow_right₀ h0 (by decide)
    exact ⟨by linarith,by linarith,hz⟩
  · intro i b a ha j c z hz
    exact hsep i b a (hB i b ha) j c z (hB j c hz)
  · refine hbig.trans_le ?_
    rw [show (r:ℝ)^4*d*k/10^40=(r:ℝ)^4*((d:ℝ)*((k:ℝ)/10^40)) by ring,
      show (d:ℝ)*((k:ℝ)/10^40)=∑ _ : Fin d, (k:ℝ)/10^40 by simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun i _ => large_energy _ (rectangle_cont _ _ _) hx
      (ht i).2.1 (ht i).2.2 ?_
    intro j hj
    have ht0 : 0 < (T i:ℝ) := by have hi := hT i; positivity
    refine chart_lower _ _ ht0 ?_
    refine block_test _ _ _ _ hx (ht i).1 (hsize i false) (hsize i true)
       (hB i false) (hB i true) ?_ ?_ (hb i false j hj) (hb i true j hj)
    · exact fun a h => ⟨(ha i false a h).1,(ha i false a h).2.1⟩
    · exact fun a h => ⟨(ha i true a h).1,(ha i true a h).2.1⟩

end TriangleD04eLap

namespace TriangleD04eLap.Matrix
open MeasureTheory Finset
noncomputable section

abbrev Fn := ℝ → ℂ
def nice (X : ℕ) (p : Fn) := ContinuousOn p (Set.Icc (X:ℝ) ((X:ℝ)^2+1))

theorem nice.add {X : ℕ} {p q : Fn} (hp : nice X p) (hq : nice X q) :
    nice X (p + q) := ContinuousOn.add hp hq

theorem nice.sum {X : ℕ} {ι : Type} {s : Finset ι} {f : ι → Fn}
    (h : ∀ i ∈ s, nice X (f i)) : nice X (∑ i ∈ s, f i) := by
  unfold nice
  rw [show (∑ i ∈ s, f i) = fun u => ∑ i ∈ s, f i u from funext fun _ =>
    Finset.sum_apply _ _ _]
  exact continuousOn_finsetSum s h

private theorem int_sq {X : ℕ} (hx : 0 < (X:ℝ)) {p : Fn} (hp : nice X p) :
    IntervalIntegrable (fun u => ‖p u‖^2/u) volume (X:ℝ) ((X:ℝ)^2+1) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by nlinarith [sq_nonneg ((X:ℝ)-1)])
  unfold nice at hp
  exact (hp.norm.pow 2).div continuousOn_id fun u hu => (hx.trans_le hu.1).ne'

theorem energy_nonneg {X : ℕ} (hx : 0 < (X:ℝ)) (p : Fn) : 0 ≤ energy X p := by
  refine intervalIntegral.integral_nonneg (by nlinarith [sq_nonneg ((X:ℝ)-1)]) ?_
  exact fun u hu => div_nonneg (sq_nonneg _) (hx.trans_le hu.1).le

private theorem parallelogram {X : ℕ} (hx : 0 < (X:ℝ)) {p q : Fn}
    (hp : nice X p) (hq : nice X q) :
    energy X p + energy X (p + q) =
    2 * energy X (p + (1/2:ℝ) • q) + (1/2) * energy X q := by
  have hs : nice X ((1/2:ℝ) • q) := ContinuousOn.const_smul hq _
  unfold energy
  rw [← intervalIntegral.integral_add (int_sq hx hp) (int_sq hx (hp.add hq)),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((int_sq hx (hp.add hs)).const_mul 2)
      ((int_sq hx hq).const_mul (1/2))]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [Pi.add_apply, Pi.smul_apply]
  have h := parallelogram_law_with_norm ℂ (p u + (1/2:ℝ) • q u) ((1/2:ℝ) • q u)
  rw [add_sub_cancel_right, add_assoc, ← add_smul, show (1/2:ℝ)+1/2=1 by norm_num,
    one_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
  linear_combination h / u

theorem energy_scale (X r : ℕ) (p : Fn) :
    energy X (fun u => (r:ℂ)^2 * p u) = (r:ℝ)^4 * energy X p := by
  unfold energy
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  ring

private theorem subset_budget {ι V : Type} [AddCommGroup V] [Module ℝ V]
    (E : V → ℝ) (P : V → Prop) (h0 : P 0) (hE : ∀ v, 0 ≤ E v)
    (hP : ∀ v w, P v → P w → P (v+w))
    (hS : ∀ v, P v → P ((1/2:ℝ) • v))
    (hQ : ∀ v w, P v → P w → E v + E (v+w) =
        2 * E (v + (1/2:ℝ) • w) + (1/2) * E w)
    (s : Finset ι) (f : ι → V) (hf : ∀ i, P (f i)) (g : V) (hg : P g)
    (B : ℝ) (hb : ∀ t ⊆ s, E (g + ∑ i ∈ t, f i) ≤ B) :
    ∑ i ∈ s, E (f i) ≤ 4 * B := by
  classical
  induction s using Finset.induction_on generalizing g B with
  | empty =>
    have h := hb ∅ Subset.rfl
    rw [sum_empty,add_zero] at h
    rw [sum_empty]
    linarith [hE g]
  | @insert i s hi ih =>
    have hs (t : Finset ι) (ht : t ⊆ s) : P (∑ j ∈ t, f j) := by
      clear ht
      induction t using Finset.induction_on with
      | empty => rw [sum_empty]; exact h0
      | @insert a t ha ih' =>
        rw [sum_insert ha]
        exact hP _ _ (hf a) ih'
    have h := ih (g + (1/2:ℝ) • f i) (hP _ _ hg (hS _ (hf i))) (B - E (f i)/4) (by
      intro t ht
      have h1 := hb t (subset_trans ht (subset_insert _ _))
      have h2 := hb (insert i t) (insert_subset_insert i ht)
      rw [sum_insert (fun h => hi (ht h)), add_comm (f i), ← add_assoc] at h2
      rw [add_right_comm g]
      linarith only [h1,h2,hQ _ _ (hP _ _ hg (hs t ht)) (hf i)])
    rw [sum_insert hi]
    linarith only [h]

theorem diagonal {d X : ℕ} (hx : 0 < (X:ℝ)) (f : Fin d → Fin d → Fn)
    (hf : ∀ i j, nice X (f i j)) (B : ℝ)
    (hh : ∀ s t : Finset (Fin d), energy X (∑ i ∈ s, ∑ j ∈ t, f i j) ≤ B) :
    ∑ i, energy X (f i i) ≤ 16 * B := by
  have h0 : nice X 0 := continuousOn_const
  have row (t : Finset (Fin d)) : ∑ i, energy X (∑ j ∈ t, f i j) ≤ 4*B := by
    refine subset_budget (energy X) (nice X) h0 (energy_nonneg hx)
      (fun _ _ p q => p.add q) (fun _ p => ContinuousOn.const_smul p _)
      (fun _ _ p q => parallelogram hx p q) univ (fun i => ∑ j ∈ t, f i j)
      (fun i => nice.sum fun j _ => hf i j) 0 h0 B ?_
    intro s _
    rw [zero_add]
    exact hh s t
  let E : (Fin d → Fn) → ℝ := fun a => ∑ i, energy X (a i)
  let P : (Fin d → Fn) → Prop := fun a => ∀ i, nice X (a i)
  have hz : P 0 := fun _ => h0
  have hT : ∀ v w, P v → P w →
      E v + E (v + w) = 2 * E (v + (1/2:ℝ) • w) + (1/2) * E w := by
    intro v w hv hw
    unfold E
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => parallelogram hx (hv i) (hw i)
  have hall := subset_budget E P hz
    (fun v => sum_nonneg fun i _ => energy_nonneg hx (v i))
    (fun _ _ hv hw i => (hv i).add (hw i)) (fun _ hp i => ContinuousOn.const_smul (hp i) (1/2:ℝ))
    hT univ (fun j i => f i j) (fun j i => hf i j) 0 hz (4*B) (by
      intro t _
      rw [zero_add]
      simpa only [E, Finset.sum_apply] using row t)
  rw [show 16*B=4*(4*B) by ring]
  apply le_trans _ hall
  apply sum_le_sum
  intro j _
  exact single_le_sum (f := fun i => energy X (f i j))
    (fun i _ => energy_nonneg hx _) (mem_univ j)

end
end TriangleD04eLap.Matrix

namespace TriangleD04eLap.Matrix
noncomputable section
open MeasureTheory Finset

def matrix (X : ℕ) (s t : Finset ℝ) : Fn :=
  fun u => ∑ a ∈ s, ∑ b ∈ t, wave X a b u

theorem nice_matrix {X : ℕ} (hx : 0 < (X:ℝ)) (s t : Finset ℝ) :
    nice X (matrix X s t) := by
  have hl : ContinuousOn Real.log (Set.Icc (X:ℝ) ((X:ℝ)^2+1)) :=
    Real.continuousOn_log.mono fun u hu => (hx.trans_le hu.1).ne'
  exact continuousOn_finsetSum s fun a _ => continuousOn_finsetSum t fun b _ =>
    continuousOn_const.mul ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hl))).cexp)

theorem matrix_symm (X : ℕ) (s t : Finset ℝ) : matrix X s t = matrix X t s := by
  funext u
  unfold matrix
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  unfold wave coeff
  rw [add_comm a b]
  ac_rfl

theorem matrix_union (X : ℕ) {s t : Finset ℝ} (hd : Disjoint s t) :
    matrix X (s ∪ t) (s ∪ t) = fun u =>
      matrix X s s u + matrix X t t u + 2 * matrix X s t u := by
  funext u
  have h := congrFun (matrix_symm X s t) u
  simp only [matrix, sum_union hd, sum_add_distrib] at h ⊢
  rw [← h]
  ring

theorem energy_cross {X : ℕ} (hx : 0 < (X:ℝ)) {s t : Finset ℝ} (hd : Disjoint s t) :
    energy X (matrix X s t) ≤ energy X (matrix X (s ∪ t) (s ∪ t)) +
      energy X (matrix X s s) + energy X (matrix X t t) := by
  have hab : (X:ℝ) ≤ (X:ℝ)^2+1 := by nlinarith [sq_nonneg ((X:ℝ)-1)]
  let F := fun (p : Fn) (u : ℝ) => ‖p u‖^2 / u
  have hi (a b : Finset ℝ) :
      IntervalIntegrable (F (matrix X a b)) volume (X:ℝ) ((X:ℝ)^2+1) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    have h := nice_matrix hx a b
    unfold nice at h
    exact (h.norm.pow 2).div continuousOn_id fun u hu => (hx.trans_le hu.1).ne'
  unfold energy
  rw [← intervalIntegral.integral_add (hi (s ∪ t) (s ∪ t)) (hi s s),
      ← intervalIntegral.integral_add ((hi (s ∪ t) (s ∪ t)).add (hi s s)) (hi t t)]
  refine intervalIntegral.integral_mono_on hab (hi s t)
    (((hi (s ∪ t) (s ∪ t)).add (hi s s)).add (hi t t)) ?_
  intro u hu
  change ‖matrix X s t u‖^2/u ≤ ‖matrix X (s ∪ t) (s ∪ t) u‖^2/u +
    ‖matrix X s s u‖^2/u + ‖matrix X t t u‖^2/u
  rw [← add_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (hx.trans_le hu.1).le
  let p := matrix X (s ∪ t) (s ∪ t) u
  let q := matrix X s s u
  let r := matrix X t t u
  have hr : 2 * matrix X s t u = p - (q + r) := by
    unfold p q r
    rw [matrix_union X hd]
    ring
  have hi' : 2 * ‖matrix X s t u‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ := by
    rw [← Complex.norm_ofNat 2, ← norm_mul, hr, add_assoc]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  change ‖matrix X s t u‖^2 ≤ ‖p‖^2 + ‖q‖^2 + ‖r‖^2
  nlinarith only [pow_le_pow_left₀ (by positivity) hi' 2,
    sq_nonneg (‖p‖ - ‖q‖),sq_nonneg (‖q‖ - ‖r‖),sq_nonneg (‖r‖ - ‖p‖),
    sq_nonneg ‖matrix X s t u‖]

end
end TriangleD04eLap.Matrix

namespace TriangleD04eLap
open Finset
noncomputable section
namespace Matrix

private def raw (X : ℕ) (a b u : ℝ) : ℂ :=
  let ρ : ℂ := (1/2:ℂ) + Complex.I * (a:ℂ)
  let ρ' : ℂ := (1/2:ℂ) + Complex.I * (b:ℂ)
  (Real.exp (-(a+b)/(X:ℝ)^4) : ℂ) *
    (Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ+ρ'+1)) *
    Complex.exp (Complex.I * ((a+b:ℝ):ℂ) * (Real.log u:ℂ))

private theorem to_wave (X : ℕ) (a b u : ℝ) : raw X a b u = wave X a b u := by
  unfold raw wave coeff
  dsimp only
  rw [Complex.ofReal_exp, neg_div, Complex.ofReal_neg,
    show (1/2:ℂ)+Complex.I*(a:ℂ)+(1/2+Complex.I*(b:ℂ))+1 =
      2+Complex.I*((a+b:ℝ):ℂ) by push_cast; ring, Complex.ofReal_mul, mul_assoc Complex.I]

private def admissible (X : ℕ) (S : Finset ℝ) : Prop :=
  (∀ a ∈ S, (X:ℝ)/2 ≤ a ∧ a ≤ (X:ℝ)^5 ∧
    riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0) ∧
  (∀ a ∈ S, ∀ b ∈ S, |a-b| ≤ 1 → a=b)

private theorem square_bound (rh : RiemannHypothesis) (h : Target) :
    ∃ C : ℝ, 0 < C ∧ ∀ X r : ℕ, 3 ≤ X →
      (∀ s : ℝ, (X:ℝ)/2-1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3)) →
      ∀ S : Finset ℝ, admissible X S →
      (r:ℝ)^4 * energy X (matrix X S S) ≤ C * (Real.log X)^5 := by
  obtain ⟨C,hc,H⟩ := h rh
  refine ⟨C,hc,?_⟩
  intro X r hx hd S hS
  have hx0 : 0 < (X:ℝ) := by positivity
  let m := Fintype.card (↥S × Fin r)
  let e : Fin m ≃ ↥S × Fin r := (Fintype.equivFin _).symm
  let γ (x : Fin m) : ℝ := (e x).1.val
  have hv (i : Fin m) := hS.1 (γ i) (e i).1.prop
  have hγ : ∀ i, 0 < γ i ∧ γ i ≤ (X:ℝ)^5 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0 :=
    fun i => ⟨lt_of_lt_of_le (by positivity) (hv i).1, (hv i).2⟩
  have hcount (s : ℝ) :
      ((univ.filter (fun j : Fin m => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10 * Real.log (|s|+3) := by
    by_cases h0 : (X:ℝ)/2-1 ≤ s
    · apply le_trans _ (hd s h0)
      apply Nat.cast_le.mpr
      rw [← Fintype.card_fin r,← Finset.card_univ]
      apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
      intro x hxx y hy he
      obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hxx).2
      obtain ⟨hy₁,hy₂⟩ := (mem_filter.mp hy).2
      refine e.injective (Prod.ext (Subtype.ext ?_) he)
      exact hS.2 (γ x) (e x).1.prop (γ y) (e y).1.prop
        (abs_le.mpr ⟨by linarith,by linarith⟩)
    · have he : (univ.filter (fun j : Fin m => s ≤ γ j ∧ γ j < s+1)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        linarith [(mem_filter.mp hi).2.2,(hv i).1]
      rw [he,card_empty,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg s]))
  have hsum (f : ℝ → ℂ) : (∑ i, f (γ i)) = (r:ℂ) * ∑ a ∈ S, f a := by
    have he : (∑ x : Fin m, f (γ x)) = ∑ y : ↥S × Fin r, f y.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [he,Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    rw [sum_subtype S (p:=fun i => i ∈ S) (fun i => Iff.rfl)]
  have h' : energy X (fun u => ∑ i, ∑ j, raw X (γ i) (γ j) u) ≤ C * (Real.log X)^5 :=
    H X m γ hx hγ hcount
  have heq : (fun u => ∑ i, ∑ j, raw X (γ i) (γ j) u) =
      fun u => (r:ℂ)^2 * matrix X S S u := by
    funext u
    let f := fun a b => wave X a b u
    simp only [to_wave,matrix]
    change (∑ i, ∑ j, f (γ i) (γ j)) = (r:ℂ)^2 * ∑ a ∈ S, ∑ b ∈ S, f a b
    simp_rw [hsum (f _)]
    rw [←mul_sum,hsum (fun a => ∑ b ∈ S, f a b),← mul_assoc,← sq]
  rwa [heq,energy_scale] at h'

private def group {d : ℕ} (A : Fin d → Bool → Finset ℝ) (b : Bool)
    (s : Finset (Fin d)) := s.biUnion (fun i => A i b)

theorem groups {X d : ℕ} (A : Fin d → Bool → Finset ℝ)
    (hv : ∀ i b, ∀ a ∈ A i b, (X:ℝ)/2 ≤ a ∧ a ≤ (X:ℝ)^5 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0)
    (hs : ∀ i b, ∀ a ∈ A i b, ∀ j c, ∀ z ∈ A j c, |a-z| ≤ 1 → i=j ∧ b=c ∧ a=z)
    (s t : Finset (Fin d)) :
    let S := group A false s
    let T := group A true t
    admissible X S ∧ admissible X T ∧ admissible X (S ∪ T) ∧ Disjoint S T ∧
    (∑ i ∈ s, ∑ j ∈ t, matrix X (A i false) (A j true)) = matrix X S T := by
  have hsep (b : Bool) (s : Finset (Fin d)) :
      (↑s : Set (Fin d)).PairwiseDisjoint (fun i => A i b) := by
    intro i _ j _ h
    exact disjoint_left.mpr fun a ha ha' =>
      h (hs i b a ha j b a ha' (by simp)).1
  have mem (a : ℝ) (ha : a ∈ group A false s ∪ group A true t) :
      ∃ i b, a ∈ A i b := by
    rcases mem_union.mp ha with h|h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact ⟨i,false,hi⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact ⟨i,true,hi⟩
  have had (R : Finset ℝ) (hr : R ⊆ group A false s ∪ group A true t) :
      admissible X R := by
    constructor
    · intro a ha
      obtain ⟨i,b,hi⟩ := mem a (hr ha)
      exact hv i b a hi
    intro a ha z hz h
    obtain ⟨i,b,hi⟩ := mem a (hr ha)
    obtain ⟨j,c,hj⟩ := mem z (hr hz)
    exact (hs i b a hi j c z hj h).2.2
  refine ⟨had _ subset_union_left,had _ subset_union_right,had _ Subset.rfl,?_,?_⟩
  · apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact Bool.false_ne_true (hs i false a hi j true a hj (by simp)).2.1
  · funext u
    let F := fun i j => matrix X (A i false) (A j true)
    rw [Finset.sum_apply (M := fun _ : ℝ => ℂ) u s (fun i => ∑ j ∈ t, F i j)]
    simp only [Finset.sum_apply, F, matrix,group,sum_biUnion (hsep false s),sum_biUnion (hsep true t)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]

end Matrix

open Matrix

theorem bands (rh : RiemannHypothesis) (h : Target) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d r : ℕ) (A : Fin d → Bool → Finset ℝ), 3 ≤ X →
      (∀ i b, ∀ a ∈ A i b, (X:ℝ)/2 ≤ a ∧ a ≤ (X:ℝ)^5 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(a:ℂ))=0) →
      (∀ i b, ∀ a ∈ A i b, ∀ j c, ∀ z ∈ A j c, |a-z| ≤ 1 → i=j ∧ b=c ∧ a=z) →
      (∀ s : ℝ, (X:ℝ)/2-1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3)) →
      (r:ℝ)^4 * (∑ i : Fin d, energy X (fun u =>
        ∑ a ∈ A i false, ∑ b ∈ A i true, wave X a b u)) ≤ C * (Real.log X)^5 := by
  obtain ⟨C,hC,H⟩ := square_bound rh h
  refine ⟨48*C,by positivity,?_⟩
  intro X d r A hx hv hs hd
  have hx0 : 0 < (X:ℝ) := by positivity
  let f := fun i j => matrix X (A i false) (A j true)
  let g : Fin d → Fin d → Fn := fun i j u => (r:ℂ)^2 * f i j u
  have hg (i j : Fin d) : nice X (g i j) :=
    continuousOn_const.mul (show nice X (f i j) from nice_matrix hx0 _ _)
  have hb (s t : Finset (Fin d)) :
      energy X (∑ i ∈ s, ∑ j ∈ t, g i j) ≤ 3*C*(Real.log X)^5 := by
    obtain ⟨hS,hT,hST,hdis,heq⟩ := groups A hv hs s t
    have heq' : (∑ i ∈ s, ∑ j ∈ t, g i j) =
        fun u => (r:ℂ)^2 * (∑ i ∈ s, ∑ j ∈ t, f i j) u := by
      funext u
      simp only [Finset.sum_apply,g,Finset.mul_sum]
    rw [heq',energy_scale]
    unfold f
    rw [heq]
    refine le_trans (mul_le_mul_of_nonneg_left (energy_cross hx0 hdis) (by positivity :
      0 ≤ (r:ℝ)^4)) ?_
    rw [mul_add,mul_add]
    have top := H X r hx hd
    linarith only [top _ hST,top _ hS,top _ hT]
  have hdiag := diagonal hx0 g hg _ hb
  simp only [g,energy_scale, ← Finset.mul_sum] at hdiag
  rw [show 48*C*(Real.log X)^5 = 16*(3*C*(Real.log X)^5) by ring]
  exact hdiag

end
end TriangleD04eLap

theorem Conjectures.Cuts.Refute784b64392e8a545be9559d44 : ¬ (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ) (n : ℕ) (γ : Fin n → ℝ),
      3 ≤ X →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ (X : ℝ) ^ 5 ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (X : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      let P : ℝ → ℂ := fun u =>
        ∑ j : Fin n, ∑ k : Fin n,
          let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ j : ℂ)
          let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ k : ℂ)
          (Real.exp (-(γ j + γ k) / U) : ℂ) * G ρ ρ' *
            Complex.exp (Complex.I * ((γ j + γ k : ℝ) : ℂ) * (Real.log u : ℂ))
      (∫ u in (X : ℝ)..((X : ℝ) ^ 2 + 1), ‖P u‖ ^ 2 / u) ≤ C * (Real.log (X : ℝ)) ^ 5) := by
  intro h
  obtain ⟨C,hC,hb⟩ := TriangleD04eLap.bands riemannHypothesis h
  obtain ⟨X,d,r,A,hx,ha,hsep,hd,hbig⟩ :=
    TriangleD04eLap.build_lower C hC (TriangleD04eWindows.short riemannHypothesis)
  exact hbig.not_ge (hb X d r A hx ha hsep hd)

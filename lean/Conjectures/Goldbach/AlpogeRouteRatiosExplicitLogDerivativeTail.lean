import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.AlpogeRouteRatiosExplicitLogDerivativeTail.MellinEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosExplicitLogDerivativeTail.PolyTail

/- The logarithmic derivative bound is adapted from accepted a606aaa77,
   GouRatiosPointwiseContinuation, kronos-00. Apache-2.0. -/
namespace GouLogDerivBound
open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression
open scoped Topology Interval
/- Adapted from the accepted WindowOneEighteenth log-derivative strip estimate. -/
/-- constant for the logarithmic derivative at distance `η` from the critical line -/
noncomputable def ldC (η : ℝ) : ℝ := (1440 + (1440 * Real.log 48 + 1 / η) / Real.log (47/46)) * 11 + 8

theorem ldC_pos {η : ℝ} (hη : 0 < η) : 0 < ldC η := by
  have h1 : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
  unfold ldC; positivity

theorem logDeriv_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) {s : ℂ} (hs₀ : 1/2 + η ≤ s.re) (hs₁ : s.re ≤ 2) (hs : 1/4 ≤ ‖s - 1‖) :
    ‖logDeriv χ.LFunction s‖ ≤ ldC η * Real.log ((q:ℝ) * (2 + |s.im|)) := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hl2 : Real.log 2 ≤ Real.log ((q:ℝ) * (2 + |s.im|)) := by
    apply Real.log_le_log (by norm_num)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_mul_of_one_le_left (by positivity) hq)
  have hl : (1/2:ℝ) ≤ Real.log ((q:ℝ) * (2 + |s.im|)) := by linarith [Real.log_two_gt_d9]
  have hA : 0 ≤ 1440 + (1440 * Real.log 48 + 1 / η) / Real.log (47/46) := by
    have h1 : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
    positivity
  have hdist (ρ : ℂ) (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) (hL : χ.LFunction ρ = 0) : η ≤ ‖s - ρ‖ := by
    have h := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hGRH ρ h₀ h₁ hL] at h
    exact (by linarith : η ≤ s.re - 1/2).trans ((le_abs_self _).trans h)
  by_cases hχ : χ = 1
  · subst χ
    have hc : (1 : DirichletCharacter ℂ q).conductor = q := hprim
    have hq1 : q = 1 := by simpa only [DirichletCharacter.conductor_one] using hc.symm
    subst q
    simp only [DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, one_mul] at *
    have hne : s ≠ 1 := by intro h; norm_num [h] at hs
    have h := zeta_logDeriv_of_zero_separation s (by linarith) hs₁ hne hη hdist
    have hi : ‖s-1‖⁻¹ ≤ 4 := by
      have := inv_anti₀ (by norm_num : (0:ℝ) < 1/4) hs
      norm_num at this ⊢
      exact this
    unfold ldC
    linarith only [h, hi, hl]
  · have h := nonprincipal_strip_logDeriv_of_separation χ hχ s (by linarith) hs₁ hη hdist
    apply h.trans
    unfold ldC
    nlinarith only [mul_nonneg hA (by linarith : 0 ≤ Real.log ((q:ℝ) * (2 + |s.im|))), hl]


end GouLogDerivBound

open Complex Set MeasureTheory
open scoped Topology Classical

namespace BExplicitLogTail
noncomputable section

def GRH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

def point (η y : ℝ) : ℂ := ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I

private theorem point_re (η y : ℝ) : (point η y).re = 1/2+η := by
  simp [point,Complex.mul_re]

private theorem point_im (η y : ℝ) : (point η y).im = y := by
  simp [point,Complex.mul_im]

private theorem point_continuous (η : ℝ) : Continuous (point η) := by
  unfold point
  fun_prop

def sinc (x : ℝ) : ℝ :=
  if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))

def damp (x : ℝ) : ℂ := ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)

def W (s t : ℂ) : ℂ := Complex.Gamma s * Complex.Gamma t /
  Complex.Gamma (s+t) * mellin damp (s+t)

private theorem selector_cast : damp = fun x : ℝ => (GouExactSelector.select x:ℂ) := by
  funext x
  have h : sinc x = Real.sinc (Real.pi*(x-1)) := by
    by_cases hx : x = 1
    · simp [sinc,hx]
    · rw [sinc,ite_eq_right hx,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp only [damp,GouExactSelector.select,h]

private theorem gamma_on_line (η : ℝ) (hη : 0 < η) : Continuous (fun y => Complex.Gamma (point η y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hG : DifferentiableAt ℂ Complex.Gamma (point η y) := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    have hr := congrArg Complex.re hn
    simp only [point_re,Complex.neg_re,Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact hG.continuousAt.comp (point_continuous η).continuousAt

private theorem W_measurable (η : ℝ) (hη : 0 < η) :
    Measurable (fun p : ℝ × ℝ => W (point η p.1) (point η p.2)) := by
  have hb (p : ℝ × ℝ) : 0 < (point η p.1+point η p.2).re := by
    simp only [Complex.add_re,point_re]
    linarith
  have hEq : (fun p : ℝ × ℝ => W (point η p.1) (point η p.2)) =
      fun p => Complex.Gamma (point η p.1)*Complex.Gamma (point η p.2)*
        DoubleMellinMix.mixing (point η p.1 + point η p.2) := by
    funext p
    rw [W, selector_cast, DoubleMellinMix.selector_split _ (hb p)]
    field_simp [Complex.Gamma_ne_zero_of_re_pos (hb p)]
  rw [hEq]
  exact (((gamma_on_line η hη).measurable.comp measurable_fst).mul
    ((gamma_on_line η hη).measurable.comp measurable_snd)).mul
    (DoubleMellinMix.measurable_mixing.comp (((point_continuous η).comp continuous_fst).add
      ((point_continuous η).comp continuous_snd)).measurable)

private def k : ℝ := 5/4

private theorem k_pos : 0 < k := by norm_num [k]

private def amp (η : ℝ) := Real.pi * Real.exp 20 * (20:ℝ)^(-1-2*η)

private theorem amp_pos (η : ℝ) : 0 < amp η := by unfold amp; positivity

private theorem square_root_bound (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1+2*Real.pi*x) ≤ 1+4*x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) hx, sq_nonneg x]

private theorem exp_bound (u v : ℝ) :
    Real.exp (-(Real.pi/2)*(|u|+|v|)+Real.arctan (Real.pi/10)*|u+v|) ≤
      Real.exp (-k*|u|)*Real.exp (-k*|v|) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ha : 0 ≤ Real.arctan (Real.pi/10) := Real.arctan_nonneg.mpr (by positivity)
  have hθ := Real.arctan_le_self (show 0 ≤ Real.pi/10 by positivity)
  have hd : k ≤ Real.pi/2-Real.arctan (Real.pi/10) := by
    unfold k
    linarith [Real.pi_gt_d2]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr (abs_add_le u v)),
    mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (abs_nonneg u) (abs_nonneg v))]

private theorem W_bound (η u v : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1/16) :
    ‖W (point η u) (point η v)‖ ≤
      amp η * (1+4*|u|) * (1+4*|v|) *
        (Real.exp (-k*|u|)*Real.exp (-k*|v|)) := by
  have h := DoubleMellinJoin.decay (point η u) (point η v)
    (by rw [point_re]; linarith) (by rw [point_re]; linarith)
    (by rw [point_re]; linarith) (by rw [point_re]; linarith)
  have hre : -((point η u+point η v).re) = -1-2*η := by
    simp only [Complex.add_re,point_re]; ring
  have him : (point η u+point η v).im = u+v := by simp only [Complex.add_im,point_im]
  rw [hre,him,point_im,point_im] at h
  unfold W
  rw [selector_cast]
  calc
    _ ≤ amp η * Real.sqrt (1+2*Real.pi*|u|) * Real.sqrt (1+2*Real.pi*|v|) *
      Real.exp (-(Real.pi/2)*(|u|+|v|)+Real.arctan (Real.pi/10)*|u+v|) := h
    _ ≤ _ := mul_le_mul
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (square_root_bound |u| (abs_nonneg u)) (amp_pos η).le)
        (square_root_bound |v| (abs_nonneg v)) (Real.sqrt_nonneg _) (by positivity [amp_pos η]))
      (exp_bound u v) (Real.exp_pos _).le (by positivity [amp_pos η])

private def prim (q : ℕ) [NeZero q] :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

private theorem prim_card (q : ℕ) [NeZero q] : (prim q).card ≤ q := by
  have h : (prim q).card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
  exact h.trans (Nat.totient_le q)

private def S (q : ℕ) [NeZero q] (s t : ℂ) :=
  ∑ χ ∈ prim q,
    χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
      (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)

private def L (q : ℕ) : ℝ := Real.log (2*(q:ℝ))

private theorem L_pos {q : ℕ} (hq : 3 ≤ q) : 0 < L q := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  unfold L
  exact Real.log_pos (by linarith)

private theorem log_upper (q : ℕ) (hq : 3 ≤ q) (x : ℝ) (hx : 0 ≤ x) :
    Real.log ((q:ℝ)*(2+x)) ≤ L q+x/2 := by
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  rw [show (q:ℝ)*(2+x)=(2*(q:ℝ))*(1+x/2) by ring,
    Real.log_mul (by positivity) (by positivity)]
  unfold L
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x/2 by positivity)]

private theorem logderiv_line (hg : GRH) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1/16) (y : ℝ) :
    ‖deriv χ.LFunction (point η y) / χ.LFunction (point η y)‖ ≤
      GouLogDerivBound.ldC η * (L q + |y|/2) := by
  have hs := Complex.abs_re_le_norm (point η y-1)
  rw [Complex.sub_re, point_re, Complex.one_re, abs_of_nonpos (by linarith : 1/2+η-1 ≤ 0)] at hs
  have hh := GouLogDerivBound.logDeriv_strip χ hp (hg q χ) hη
    (s:=point η y) (by rw [point_re]) (by rw [point_re]; linarith) (by linarith)
  rw [point_im] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (log_upper q hq |y| (abs_nonneg y))
    (GouLogDerivBound.ldC_pos hη).le)

private theorem S_bound (hg : GRH) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16) (u v : ℝ) :
    ‖S q (point η u) (point η v)‖ ≤
      (q:ℝ)*(GouLogDerivBound.ldC η)^2*(L q+|u|/2)*(L q+|v|/2) := by
  let C := GouLogDerivBound.ldC η
  let F := C^2*(L q+|u|/2)*(L q+|v|/2)
  have hC : 0 < C := GouLogDerivBound.ldC_pos hη
  have hL := L_pos hq
  have hF : 0 ≤ F := by dsimp [F]; positivity
  unfold S
  calc
    _ ≤ ∑ χ ∈ prim q, F := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro χ hχ
      have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
      rw [norm_mul,norm_mul]
      calc
        _ ≤ (C*(L q+|u|/2))*(C*(L q+|v|/2)) :=
          mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
            (logderiv_line hg q hq χ hp hη hη₁ u))
            (logderiv_line hg q hq χ⁻¹ hp.inv hη hη₁ v) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [F]; ring
    _ ≤ (q:ℝ)*F := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast prim_card q) hF
    _ = _ := by dsimp only [F,C]; ring

private theorem log_ratio_cont (hg : GRH) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16) :
    Continuous (fun y : ℝ => deriv χ.LFunction (point η y) / χ.LFunction (point η y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let s := point η y
  have hs : s.re=1/2+η := point_re η y
  have hne : s ≠ 1 := by
    intro he
    rw [he,Complex.one_re] at hs
    linarith
  have hL : χ.LFunction s ≠ 0 := by
    intro hz
    have h := hg q χ s (by linarith) (by linarith) hz
    linarith
  have ha : AnalyticAt ℂ χ.LFunction s := by
    have hdiff : DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) := fun w hw =>
      (DirichletCharacter.differentiableAt_LFunction χ w (.inl hw)).differentiableWithinAt
    exact (hdiff.analyticOnNhd isOpen_compl_singleton) s hne
  exact (ha.deriv.div ha hL).continuousAt.comp (f:=point η) (point_continuous η).continuousAt

private theorem S_measurable (hg : GRH) (q : ℕ) [NeZero q] {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1/16) :
    Measurable (fun p : ℝ × ℝ => S q (point η p.1) (point η p.2)) := by
  apply Continuous.measurable
  unfold S
  refine continuous_finsetSum _ ?_
  intro χ _
  exact (((log_ratio_cont hg q χ hη hη₁).comp continuous_fst).const_mul _).mul
    ((log_ratio_cont hg q χ⁻¹ hη hη₁).comp continuous_snd)

private def scale (η : ℝ) (q : ℕ) :=
  amp η * (GouLogDerivBound.ldC η)^2 * (q:ℝ)

private def f (η : ℝ) (q : ℕ) [NeZero q] (p : ℝ × ℝ) :=
  W (point η p.1) (point η p.2) * S q (point η p.1) (point η p.2)

private theorem dominates (hg : GRH) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16) (p : ℝ × ℝ) :
    ‖f η q p‖ ≤ scale η q * BLogTail.product k (L q) p := by
  have hL := L_pos hq
  have hqR : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [f,norm_mul]
  refine (mul_le_mul (W_bound η p.1 p.2 hη hη₁) (S_bound hg q hq hη hη₁ p.1 p.2)
    (norm_nonneg _) (by positivity [amp_pos η])).trans_eq ?_
  unfold scale BLogTail.product BLogTail.profile BLogTail.poly
  ring

private theorem boxed (hg : GRH) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16)
    (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    Integrable (f η q) ∧
      (∫ p : ℝ × ℝ in BLogTail.outside (5*L q), ‖f η q p‖) ≤
        8*Real.pi*Real.exp 20*(20:ℝ)^(-1-2*η)*(GouLogDerivBound.ldC η)^2*(q:ℝ)*
          Real.exp (-k*(5*L q))*BLogTail.tailA k (L q) 0*BLogTail.tailA k (L q) (5*L q) := by
  have hL := L_pos hq
  have hqR : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hp := BLogTail.product_integrable k_pos hL.le
  have hscale : 0 ≤ scale η q := by unfold scale; positivity [amp_pos η]
  have hdom := hp.const_mul (scale η q)
  have hm := (W_measurable η hη).mul (S_measurable hg q hη hη₁)
  have hf : Integrable (f η q) := hdom.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (dominates hg q hq hη hη₁))
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∫ p in BLogTail.outside (5*L q), scale η q * BLogTail.product k (L q) p :=
      integral_mono hf.norm.integrableOn hdom.integrableOn (dominates hg q hq hη hη₁)
    _ = scale η q * (∫ p in BLogTail.outside (5*L q), BLogTail.product k (L q) p) :=
      integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (BLogTail.outside_bound k_pos hL.le (show 0 ≤ 5*L q by positivity)) hscale).trans_eq (by
        unfold scale amp
        ring)

end
end BExplicitLogTail

theorem Conjectures.Goldbach.AlpogeRouteRatiosExplicitLogDerivativeTail : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * mellin w (s+t)
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let C := fun η : ℝ => (1440+(1440*Real.log 48+1/η)/Real.log (47/46))*11+8
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    let P := fun (L x : ℝ) => L+(4*L+1/2)*x+2*x^2
    let k : ℝ := 5/4
    let A := fun (L x : ℝ) => P L x/k + (4*L+1/2+4*x)/k^2 + 4/k^3
    GRH → ∀ (η : ℝ), 0 < η → η ≤ 1/16 → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let T := 5*L
      let f := fun p : ℝ × ℝ => W (point η p.1) (point η p.2) *
        S q (point η p.1) (point η p.2)
      MeasureTheory.Integrable f ∧
      (∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|}, ‖f p‖) ≤
        8 * Real.pi * Real.exp 20 * (20 : ℝ)^(-1-2*η) * (C η)^2 *
          (q : ℝ) * Real.exp (-k*T) * A L 0 * A L T) := by
  classical
  dsimp only
  intro hg η hη hη₁ q i hq
  exact BExplicitLogTail.boxed hg hη hη₁ q hq

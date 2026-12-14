import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMajorScale
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPrimeRows

section
namespace KawadaQuinticMajor
open MeasureTheory Set Finset Filter
open KawadaQuinticIntegral KawadaQuinticInversion KawadaQuinticTail
noncomputable section

/-- The twenty prime variables contribute u₁² U₂². -/
def completionModel (P b : ℝ) : ℂ :=
  (dyadicIntegral P b)^2 * ∏ j : Fin 18, dyadicIntegral (shortScale P j) b

/-- The leading function is the distinguished variable in (7.1) or (9.21). -/
def sieveIntegral (P n L : ℝ) (u : ℝ → ℂ) :=
  ∫ b in -(L/P^5)..(L/P^5), phase (-n) b * u b * completionModel P b

theorem completion_identity (P n b : ℝ) :
    integrand P n b = phase (-n) b * dyadicIntegral P b * completionModel P b := by
  unfold integrand completionModel
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ (f := fun i : Fin 19 => dyadicIntegral (scales P i.succ) b)]
  obtain ⟨h0,h1⟩ := first_scales P
  simp only [h0,show Fin.succ (0 : Fin 19)=(1:Fin 20) by decide,h1,shortScale]
  ring

private theorem completion_cont {P : ℝ} (hP : 1 < P) : Continuous (completionModel P) := by
  have hc (i : Fin 18) : Continuous (dyadicIntegral (shortScale P i)) := dyadic_cont (scales_gt hP _)
  have h := dyadic_cont hP
  unfold completionModel
  fun_prop

private theorem completion_norm {P : ℝ} (hP : 1 < P) (b : ℝ) :
    ‖completionModel P b‖ ≤ ‖dyadicIntegral P b‖^2*shortMass P := by
  simp only [completionModel,norm_mul,norm_pow,norm_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => dyadic_trivial (scales_gt hP i.succ.succ) b)) (sq_nonneg _)

/-- In (7.27) the L² bound for the two large prime intervals pays for replacing
the distinguished smooth variable by its logarithmic model on every central arc. -/
theorem sieve_integral_error {P L n E : ℝ} (hP : 1 < P) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (u : ℝ → ℂ) (c : ℂ) (hcont : Continuous u)
    (hclose : ∀ b : ℝ, |b| ≤ L/P^5 → ‖u b-c*dyadicIntegral P b‖ ≤ E) :
    ‖sieveIntegral P n L u - c*truncated P n L‖ ≤ E*shortMass P*(2/(P^3*(Real.log P)^2)) := by
  let H := L/P^5
  let v := fun b : ℝ => phase (-n) b
  let w := completionModel P
  have hH : 0 ≤ H := div_nonneg hL (pow_nonneg (zero_lt_one.trans hP).le 5)
  have hv : Continuous v := continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have hw : Continuous w := completion_cont hP
  have hc := dyadic_cont hP
  have hF : Continuous (fun b => v b*u b*w b) := (hv.mul hcont).mul hw
  have hG : Continuous (fun b => c*(v b*dyadicIntegral P b*w b)) := continuous_const.mul ((hv.mul hc).mul hw)
  have hmass : 0 ≤ shortMass P := prod_nonneg fun i _ => by
    have hr : 1 < shortScale P i := scales_gt hP i.succ.succ
    exact div_nonneg (zero_lt_one.trans hr).le (Real.log_pos hr).le
  have hz := dyadic_energy hP
  have hdom : Integrable (fun b => E*shortMass P*‖dyadicIntegral P b‖^2) :=
    hz.1.const_mul _
  rw [sieveIntegral,truncated]
  simp_rw [completion_identity]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub (hF.intervalIntegrable ..) (hG.intervalIntegrable ..)]
  rw [intervalIntegral.integral_of_le (neg_le_self hH)]
  apply (norm_integral_le_integral_norm _).trans
  change (∫ b in Ioc (-H) H, ‖v b*u b*w b-c*(v b*dyadicIntegral P b*w b)‖) ≤ _
  calc _ ≤ ∫ b in Ioc (-H) H, E*shortMass P*‖dyadicIntegral P b‖^2 := by
         apply setIntegral_mono_on ((hF.sub hG).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
           hdom.integrableOn measurableSet_Ioc
         intro b hb
         have he : v b*u b*w b-c*(v b*dyadicIntegral P b*w b) = v b*(u b-c*dyadicIntegral P b)*w b := by ring
         change ‖v b*u b*w b-c*(v b*dyadicIntegral P b*w b)‖ ≤ _
         rw [he,norm_mul,norm_mul,show ‖v b‖=1 from Circle.norm_coe _,one_mul]
         exact (mul_le_mul (hclose b (abs_le.mpr ⟨hb.1.le,hb.2⟩)) (completion_norm hP b)
           (norm_nonneg _) hE).trans_eq (by ring)
       _ ≤ ∫ b, E*shortMass P*‖dyadicIntegral P b‖^2 :=
         setIntegral_le_integral hdom (ae_of_all _ fun b => mul_nonneg (mul_nonneg hE hmass) (sq_nonneg _))
       _ ≤ _ := by
         rw [integral_const_mul]
         exact mul_le_mul_of_nonneg_left hz.2 (mul_nonneg hE hmass)

/-- At accuracy P/(log P)² in the distinguished interval, the relative error
in the integral has one further logarithmic saving, as in (7.28). -/
theorem semiprime_integral_error {P L n C : ℝ} (hP : 1 < P) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (u : ℝ → ℂ) (c : ℂ) (hcont : Continuous u)
    (hclose : ∀ b : ℝ, |b| ≤ L/P^5 →
      ‖u b-c*dyadicIntegral P b‖ ≤ C*P/(Real.log P)^2) :
    ‖sieveIntegral P n L u-c*truncated P n L‖ ≤ 2*C*mainScale P/Real.log P := by
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  apply (sieve_integral_error hP hL (by positivity) u c hcont hclose).trans_eq
  unfold mainScale
  field_simp

theorem ordinary_model_integral (P n L : ℝ) :
    sieveIntegral P n L (dyadicIntegral P) = truncated P n L := by
  unfold sieveIntegral truncated
  simp_rw [completion_identity]

theorem truncated_upper {P L : ℝ} (hP : 1 < P) (hL : 0 ≤ L) (n : ℝ) :
    ‖truncated P n L‖ ≤ 2*mainScale P := by
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  have h := sieve_integral_error (n := n) hP hL (div_nonneg hp.le hl.le)
    (dyadicIntegral P) 0 (dyadic_cont hP) (fun b _ => by simpa using dyadic_trivial hP b)
  rw [zero_mul,sub_zero,ordinary_model_integral] at h
  apply h.trans_eq
  unfold mainScale
  field_simp

theorem full_upper {P : ℝ} (hP : 1 < P) (n : ℝ) :
    physicalIntegral P n (scales P) ≤ 3*mainScale P := by
  have hx := tail_bound hP (by norm_num : (0:ℝ) < 1) n
  have hu := truncated_upper hP (by norm_num : (0:ℝ) ≤ 1) n
  have he := (Complex.re_le_norm _).trans hx
  rw [Complex.sub_re,Complex.ofReal_re] at he
  change _ ≤ 3*(shortMass P/(P^2*(Real.log P)^3))
  dsimp only [mainScale] at hu
  simp only [one_pow,mul_one] at he
  linarith only [he,(Complex.re_le_norm _).trans hu]

/-- Both comparisons in (7.29), with the prime product G₂ from the sieve. -/
theorem paper_singular_integral_order :
    ∀ᶠ P : ℝ in atTop,
      ‖G₂ P 0‖^2/(4^18*160^21*(P^2*(Real.log P)^3)) ≤
        physicalIntegral P ((2*P)^5) (scales P) ∧
      physicalIntegral P ((2*P)^5) (scales P) ≤
        3*4^18*‖G₂ P 0‖^2/(P^2*(Real.log P)^3) := by
  filter_upwards [G₂_scale,eventually_ge_atTop (32:ℝ)] with P h hP
  have hp1 : 1 < P := by linarith
  have hp := zero_lt_one.trans hp1
  have hl := Real.log_pos hp1
  constructor
  · apply le_trans _ (full_lower hP)
    unfold mainScale
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h' := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ (P^2*(Real.log P)^3)*160^21 by positivity)
    linarith only [h']
  · apply (full_upper hp1 _).trans
    unfold mainScale
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [h.2]) (by positivity)

/-- The smooth semiprime profile in (7.9), before replacing Ξ(t) by the
constant supplied by (7.10). -/
def weightedModel (P : ℝ) (w : ℝ → ℂ) (b : ℝ) :=
  ∫ x in P..2*P, w x*(phase b (x^5)/(Real.log x:ℂ))

private theorem kernel_cont_on {P : ℝ} (hP : 1 < P) (b : ℝ) :
    ContinuousOn (fun x : ℝ => phase b (x^5)/(Real.log x:ℂ)) (uIcc P (2*P)) := by
  intro x hx
  rw [Set.uIcc_of_le (by linarith)] at hx
  have hx1 := hP.trans_le hx.1
  apply ContinuousAt.continuousWithinAt
  exact (by unfold phase; fun_prop : ContinuousAt (fun t : ℝ => phase b (t^5)) x).div
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (zero_lt_one.trans hx1).ne'))
    (by exact_mod_cast (Real.log_pos hx1).ne')

theorem weighted_model_error {P A : ℝ} (hP : 1 < P) (hA : 0 ≤ A)
    (w : ℝ → ℂ) (c : ℂ) (hw : IntervalIntegrable w volume P (2*P))
    (hW : ∀ x ∈ Icc P (2*P), ‖w x-c‖ ≤ A) (b : ℝ) :
    ‖weightedModel P w b-c*dyadicIntegral P b‖ ≤ A*P/Real.log P := by
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  have hle : P ≤ 2*P := by linarith
  have hg := kernel_cont_on hP b
  have hgc : IntervalIntegrable (fun x : ℝ => c*(phase b (x^5)/(Real.log x:ℂ))) volume P (2*P) :=
    (continuousOn_const.mul hg).intervalIntegrable
  rw [weightedModel,dyadicIntegral,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (hw.mul_continuousOn hg) hgc]
  calc _ ≤ (A/Real.log P)*|2*P-P| := by
         apply intervalIntegral.norm_integral_le_of_norm_le_const
         intro x hx
         rw [uIoc_of_le hle] at hx
         have hx1 := hP.trans hx.1
         have hlx := Real.log_pos hx1
         rw [←sub_mul,norm_mul,norm_div,show ‖phase b (x^5)‖=1 from Circle.norm_coe _,
           Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlx]
         apply (mul_le_mul (hW _ ⟨hx.1.le,hx.2⟩) (one_div_le_one_div_of_le hl (Real.log_le_log hp hx.1.le))
           (by positivity) hA).trans_eq
         ring
       _ = _ := by rw [abs_of_nonneg (by linarith)]; ring

theorem weighted_model_cont {P : ℝ} (hP : 1 < P) (w : ℝ → ℂ)
    (hw : IntervalIntegrable w volume P (2*P)) : Continuous (weightedModel P w) := by
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  have hle : P ≤ 2*P := by linarith
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun x => ‖w x‖*(Real.log P)⁻¹)
  · intro c
    exact (intervalIntegrable_iff.mp (hw.mul_continuousOn (kernel_cont_on hP c))).aestronglyMeasurable
  · intro c
    apply Filter.Eventually.of_forall
    intro x hx
    rw [uIoc_of_le hle] at hx
    have hlog := Real.log_pos (hP.trans hx.1)
    rw [norm_mul,norm_div,show ‖phase c (x^5)‖=1 from Circle.norm_coe _,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hlog,one_div]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hl (Real.log_le_log hp hx.1.le)) (norm_nonneg _)
  · exact hw.norm.mul_const _
  · apply Filter.Eventually.of_forall
    intro x _
    unfold phase
    fun_prop

/-- A uniform error C/log P in the arithmetic profile propagates to the
relative 1/log P error on the archimedean scale in (7.28). -/
theorem weighted_sieve_integral {P L n C : ℝ} (hP : 1 < P) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (w : ℝ → ℂ) (c : ℂ) (hw : IntervalIntegrable w volume P (2*P))
    (hW : ∀ x ∈ Icc P (2*P), ‖w x-c‖ ≤ C/Real.log P) :
    ‖sieveIntegral P n L (weightedModel P w)-c*truncated P n L‖ ≤ 2*C*mainScale P/Real.log P := by
  have hl := Real.log_pos hP
  apply semiprime_integral_error hP hL hC _ _ (weighted_model_cont hP w hw)
  intro b _
  apply (weighted_model_error hP (div_nonneg hC hl.le) w c hw hW b).trans_eq
  ring

/-- The leading kernel for the distinguished unrestricted integer variable in (9.7). -/
def linearModel (P b : ℝ) :=
  ∫ x in P..2*P, phase b (x^5)

private theorem linear_cont (P : ℝ) : Continuous (linearModel P) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 1) (μ := volume)
  · exact .of_forall fun c => (by fun_prop : Continuous (fun x : ℝ =>
      (Real.fourierChar (x^5*c) : ℂ))).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun _ _ => by exact le_of_eq (Circle.norm_coe _)
  · exact intervalIntegrable_const
  · exact .of_forall fun _ _ => by unfold phase; fun_prop

/-- Uniform comparison of the two oscillatory integrals in (9.10). -/
theorem linear_model_error {P : ℝ} (hP : 1 < P) (b : ℝ) :
    ‖linearModel P b-(Real.log P:ℂ)*dyadicIntegral P b‖ ≤ P/Real.log P := by
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  have hle : P ≤ 2*P := by linarith
  let f (x : ℝ) := phase b (x^5)
  have hf : Continuous f := by dsimp [f,phase]; fun_prop
  have hg : ContinuousOn (fun x : ℝ => (Real.log P:ℂ)*(f x/(Real.log x:ℂ))) (uIcc P (2*P)) := by
    intro y hy
    rw [Set.uIcc_of_le hle] at hy
    have hy1 := hP.trans_le hy.1
    apply ContinuousAt.continuousWithinAt
    have hh := Real.continuousAt_log (zero_lt_one.trans hy1).ne'
    exact continuousAt_const.mul (hf.continuousAt.div (Complex.continuous_ofReal.continuousAt.comp hh)
      (by exact_mod_cast (Real.log_pos hy1).ne'))
  rw [linearModel,dyadicIntegral,← intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (hf.intervalIntegrable _ _) hg.intervalIntegrable]
  calc _ ≤ (Real.log P)⁻¹*|2*P-P| := by
         apply intervalIntegral.norm_integral_le_of_norm_le_const
         intro x hx
         rw [uIoc_of_le hle] at hx
         have hlow := Real.log_le_log hp hx.1.le
         have hlog := Real.log_pos (hP.trans hx.1)
         have hup := Real.log_le_log (hp.trans hx.1) hx.2
         rw [Real.log_mul (by norm_num) hp.ne'] at hup
         have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
         have he : phase b (x^5)-(Real.log P:ℂ)*(phase b (x^5)/(Real.log x:ℂ)) =
             phase b (x^5)*(((Real.log x-Real.log P)/Real.log x : ℝ):ℂ) := by
           push_cast
           field_simp [show (Real.log x:ℂ) ≠ 0 by exact_mod_cast hlog.ne'] <;> ring
         rw [he,norm_mul,show ‖phase b (x^5)‖=1 from Circle.norm_coe _,one_mul,
           Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlow) hlog.le)]
         rw [←one_div]
         exact div_le_div₀ (by norm_num) (by linarith) hl hlow
       _ = _ := by rw [abs_of_nonneg (by linarith)]; ring

theorem linear_sieve_integral_error {P L n : ℝ} (hP : 1 < P) (hL : 0 ≤ L) :
    ‖sieveIntegral P n L (linearModel P)-(Real.log P:ℂ)*truncated P n L‖ ≤ 2*mainScale P := by
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  apply (sieve_integral_error hP hL (div_nonneg hp.le hl.le) _ _ (linear_cont P)
    (fun b _ => linear_model_error hP b)).trans_eq
  unfold mainScale
  field_simp

end
end KawadaQuinticMajor
end

section
namespace KawadaQuinticRows
open Finset MeasureTheory Filter Set
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

/-- Integrates a common central kernel over all disjoint fixed-width rational
arcs. The bound records two powers of the denominator cutoff and the arc width. -/
theorem integrate_arcs {L H E : ℝ} (hL : 1 ≤ L) (hH : 0 < H) (hsep : 2*L^2 < H)
    (hE : 0 ≤ E) (F J : ℝ → ℂ) (ω : ℕ → ℕ → ℂ) (hF : Continuous F) (hJ : Continuous J)
    (herr : ∀ q ∈ majorArcDenoms L, ∀ a ∈ coprimeResidues q, ∀ β : ℝ, |β| ≤ 1/H →
      ‖F ((a:ℝ)/q+β)-ω q a*J β‖ ≤ E) :
    ‖majorArcIntegralFixed F L H -
      (∑ q ∈ majorArcDenoms L, ∑ a ∈ coprimeResidues q, ω q a)*(∫ β in -(1/H)..1/H, J β)‖ ≤
      2*E*L^2/H := by
  have hL0 := zero_lt_one.trans_le hL
  have hlo : -(1/H) ≤ 1/H := neg_le_self (by positivity)
  have harc (q a : ℕ) (hq : q ∈ majorArcDenoms L) (ha : a ∈ coprimeResidues q) :
      ‖(∫ α in majorArcFixed q (a:ℤ) H, F α) - ω q a*(∫ β in -(1/H)..1/H, J β)‖ ≤ E*(2/H) := by
    rw [setIntegral_majorArcFixed_eq _ (Finset.mem_Icc.mp hq).1 _ hH,←intervalIntegral.integral_const_mul]
    simp only [Int.cast_natCast]
    have hcF : Continuous (fun β : ℝ => F ((a:ℝ)/q+β)) := hF.comp (continuous_const.add continuous_id)
    have hcJ : Continuous (fun β : ℝ => ω q a*J β) := continuous_const.mul hJ
    rw [← intervalIntegral.integral_sub (hcF.intervalIntegrable _ _) (hcJ.intervalIntegrable _ _)]
    have he (β : ℝ) (hb : β ∈ Set.uIoc (-(1/H)) (1/H)) :
        ‖F ((a:ℝ)/q+β)-ω q a*J β‖ ≤ E := by
      rw [Set.uIoc_of_le hlo] at hb
      exact herr q hq a ha β (abs_le.mpr ⟨hb.1.le,hb.2⟩)
    have hw : |1/H - -(1/H)| = 2/H := by rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; ring
    simpa only [hw] using intervalIntegral.norm_integral_le_of_norm_le_const he
  have hden : ((majorArcDenoms L).card:ℝ) ≤ L := by
    rw [majorArcDenoms, Nat.card_Icc, show ⌊L⌋₊+1-1=⌊L⌋₊ by omega]
    exact Nat.floor_le hL0.le
  have hnum (q : ℕ) (hq : q ∈ majorArcDenoms L) : ((coprimeResidues q).card:ℝ) ≤ L := by
    have hh : (coprimeResidues q).card ≤ q := by
      simpa [coprimeResidues] using card_filter_le (s := range q) (p := fun r => r.Coprime q)
    exact (Nat.cast_le.mpr hh).trans ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hL0.le))
  have hint : IntegrableOn F (majorArcsFixed L H) := hF.integrableOn_Icc.mono_set (majorArcsFixed_subset_Icc hL hsep)
  rw [majorArcIntegralFixed_eq_sum hsep hint]
  simp only [sum_mul,←sum_sub_distrib]
  have hn : 0 ≤ E*(2/H) := mul_nonneg hE (by positivity)
  calc
    _ ≤ ∑ q ∈ majorArcDenoms L, ‖∑ a ∈ coprimeResidues q,
        ((∫ α in majorArcFixed q (a:ℤ) H, F α)-ω q a * ∫ β in -(1/H)..1/H,J β)‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ majorArcDenoms L, L*(E*(2/H)) := by
      refine sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ coprimeResidues q, E*(2/H) := sum_le_sum fun a ha => harc q a hq ha
        _ = ((coprimeResidues q).card:ℝ)*(E*(2/H)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hnum _ hq) hn
    _ = ((majorArcDenoms L).card:ℝ)*(L*(E*(2/H))) := by simp
    _ ≤ L*(L*(E*(2/H))) := mul_le_mul_of_nonneg_right hden (mul_nonneg hL0.le hn)
    _ = _ := by ring

/-- Multiplicative error bound with scale-dependent factors. -/
theorem product_errors {ι : Type*} (s : Finset ι) (x y : ι → ℂ) (B : ι → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ B i) (hy : ∀ i, ‖y i‖ ≤ B i)
    (hxy : ∀ i, ‖x i-y i‖ ≤ δ * B i) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ (s.card:ℝ) * δ * ∏ i ∈ s, B i := by
  classical
  have hB i := (norm_nonneg (x i)).trans (hx i)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add_one]
    have hprod : ‖∏ j ∈ s, y j‖ ≤ ∏ j ∈ s, B j := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hy j)
    calc
      _ = ‖x i*((∏ j ∈ s, x j)-(∏ j ∈ s, y j))+(x i-y i)*(∏ j ∈ s, y j)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ B i*((s.card:ℝ)*δ*∏ j ∈ s, B j)+(δ*B i)*(∏ j ∈ s, B j) := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (hx i) ih (norm_nonneg _) (hB i))
          (mul_le_mul (hxy i) hprod (norm_nonneg _) (mul_nonneg hδ (hB i)))
      _ = _ := by ring

end
end KawadaQuinticRows
end

section
namespace KawadaQuinticRows
open Finset Filter MeasureTheory Set KawadaQuinticIntegral KawadaQuinticInversion
open KawadaQuinticMajor KawadaQuinticMoments KawadaWooley
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.ExponentialSums
noncomputable section

def primeRanges (P : ℝ) (i : Fin 20) := primeDyadic (scales P i)

def circleProduct (P : ℝ) (T : Finset ℕ) (n : ℕ) (α : ℝ) :=
  fifth T α * box (primeRanges P) α * AnalyticNumberTheory.AdditiveNumberTheory.e (-α*(n:ℝ))

def seriesCut (L : ℝ) (n : ℕ) := ∑ q ∈ majorArcDenoms L, KawadaGauss.singularTerm 5 21 q n

private theorem completion_prod (P b : ℝ) :
    (∏ i : Fin 20, dyadicIntegral (scales P i) b)=completionModel P b := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ (f := fun i : Fin 19 => dyadicIntegral (scales P i.succ) b)]
  obtain ⟨h0,h1⟩ := first_scales P
  simp only [h0,show Fin.succ (0:Fin 19)=(1:Fin 20) by decide,h1,completionModel,KawadaQuinticTail.shortScale]
  ring

private theorem phase_e (b x : ℝ) : KawadaQuinticInversion.phase b x = AnalyticNumberTheory.AdditiveNumberTheory.e (x*b) := by
  simp only [KawadaQuinticInversion.phase,Real.fourierChar_apply,AnalyticNumberTheory.AdditiveNumberTheory.e]
  push_cast
  congr 1

private theorem gauss_e (x : ℝ) : KawadaGauss.phase x=AnalyticNumberTheory.AdditiveNumberTheory.e x := by
  unfold KawadaGauss.phase AnalyticNumberTheory.AdditiveNumberTheory.e
  congr 1
  ring

private theorem phase_models (P : ℝ) (U : ℝ → ℂ) (q a n : ℕ) (b : ℝ) :
    let V := Fin.cons (U b) (fun i : Fin 20 => dyadicIntegral (scales P i) b)
    (∏ i, gauss q a*V i)*AnalyticNumberTheory.AdditiveNumberTheory.e (-((a:ℝ)/q+b)*(n:ℝ)) =
      KawadaGauss.normalizedFrequency 5 21 q n a *
        (KawadaQuinticInversion.phase (-n) b * U b * completionModel P b) := by
  dsimp only
  rw [prod_mul_distrib]
  simp only [prod_const,card_univ,Fintype.card_fin]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,completion_prod,phase_e,KawadaGauss.normalizedFrequency,gauss_e,gauss]
  rw [show -((a:ℝ)/q+b)*(n:ℝ) = -(a:ℝ)*n/q + b * -(n:ℝ) by ring,AnalyticNumberTheory.AdditiveNumberTheory.e_add]
  ring

private theorem prime_card {R : ℝ} (hR : 0 ≤ R) : ((primeDyadic R).card:ℝ) ≤ 2*R := by
  have h := Finset.card_filter_le (s := Finset.Ioc ⌊R⌋₊ ⌊2*R⌋₊) Nat.Prime
  calc _ ≤ (⌊2*R⌋₊:ℝ) := by exact_mod_cast h.trans (by rw [Nat.card_Ioc]; omega)
       _ ≤ _ := Nat.floor_le (by positivity)

private theorem fifth_card (T : Finset ℕ) (α : ℝ) : ‖fifth T α‖ ≤ (T.card:ℝ) := by
  simpa [fifth] using norm_genExpSum_le (fun _ : ℕ => (1:ℂ)) (fun p : ℕ => (p:ℤ)^5) T α

set_option maxHeartbeats 600000 in
/-- The finite disjoint-major-arc integral in (7.24) for a variable distinguished
prime or semiprime sum and the actual twenty diminishing prime intervals. -/
theorem integrate_product {P L δ : ℝ} (hP : 1 < P) (hL : 1 ≤ L) (hsep : 2*L^2 < P^5/L)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (T : Finset ℕ) (U : ℝ → ℂ) (n : ℕ)
    (hT : (T.card:ℝ) ≤ 2*P) (hU : Continuous U)
    (hmain : ∀ q ∈ majorArcDenoms L, ∀ a ∈ coprimeResidues q, ∀ b : ℝ, |b| ≤ L/P^5 →
      ‖fifth T ((a:ℝ)/q+b)-gauss q a*U b‖ ≤ δ*P)
    (hprime : ∀ i : Fin 20, ∀ q ∈ majorArcDenoms L, ∀ a ∈ coprimeResidues q, ∀ b : ℝ, |b| ≤ L/P^5 →
      ‖fifth (primeRanges P i) ((a:ℝ)/q+b)-gauss q a*dyadicIntegral (scales P i) b‖ ≤ δ*scales P i) :
    ‖majorArcIntegralFixed (circleProduct P T n) L (P^5/L) -
      seriesCut L n*sieveIntegral P n L U‖ ≤
      (42*3^21)*δ*L^3/P^5*(P*∏ i : Fin 20, scales P i) := by
  let H := P^5/L
  let R : Fin 21 → ℝ := Fin.cons P (scales P)
  let E := 21*δ*(∏ i, 3*R i)
  let F := circleProduct P T n
  let J := fun b : ℝ => KawadaQuinticInversion.phase (-(n:ℝ)) b * U b * completionModel P b
  let ω := KawadaGauss.normalizedFrequency 5 21
  have hp := zero_lt_one.trans hP
  have hl := zero_lt_one.trans_le hL
  have hH : 0 < H := div_pos (pow_pos hp _) hl
  have hwidth : 1/H=L/P^5 := by dsimp [H]; field_simp
  have hr (i : Fin 21) : 0 ≤ R i := Fin.cases hp.le (fun j => (zero_lt_one.trans (scales_gt hP j)).le) i
  have hE : 0 ≤ E := mul_nonneg (by positivity) (prod_nonneg fun i _ => mul_nonneg (by norm_num) (hr i))
  have hc (A : Finset ℕ) : Continuous (fifth A) := continuous_genExpSum _ _ _
  have hF : Continuous F := by
    have hB : Continuous (box (primeRanges P)) := continuous_finsetProd _ fun i _ => hc _
    exact ((hc T).mul hB).mul (AnalyticNumberTheory.AdditiveNumberTheory.continuous_e.comp (by fun_prop))
  have hJ : Continuous J := by
    have hQ (i : Fin 20) := dyadic_cont (scales_gt hP i)
    have hcom : Continuous (completionModel P) := by
      simp_rw [show completionModel P = fun b => ∏ i, dyadicIntegral (scales P i) b from funext (fun b => (completion_prod P b).symm)]
      exact continuous_finsetProd _ (fun i _ => hQ i)
    dsimp only [J]
    simp_rw [phase_e]
    exact ((AnalyticNumberTheory.AdditiveNumberTheory.continuous_e.comp (by fun_prop)).mul hU).mul hcom
  have he q (hq : q ∈ majorArcDenoms L) a (ha : a ∈ coprimeResidues q) b (hb : |b| ≤ 1/H) :
      ‖F ((a:ℝ)/q+b)-ω q n a*J b‖ ≤ E := by
    let X : Fin 21 → ℂ := Fin.cons (fifth T ((a:ℝ)/q+b)) (fun i => fifth (primeRanges P i) ((a:ℝ)/q+b))
    let V : Fin 21 → ℂ := Fin.cons (U b) (fun i => dyadicIntegral (scales P i) b)
    let Y (i : Fin 21) := gauss q a*V i
    have hx (i : Fin 21) : ‖X i‖ ≤ 2*R i := by
      exact Fin.cases (motive := fun i => ‖X i‖ ≤ 2*R i) ((fifth_card _ _).trans hT) (fun j => (fifth_card _ _).trans
        (prime_card (zero_lt_one.trans (scales_gt hP j)).le)) i
    have hxy (i : Fin 21) : ‖X i-Y i‖ ≤ δ*R i :=
      Fin.cases (hmain q hq a ha b (hwidth ▸ hb)) (fun j => hprime j q hq a ha b (hwidth ▸ hb)) i
    have hy (i : Fin 21) : ‖Y i‖ ≤ 3*R i := by
      have ht := norm_sub_le (X i) (X i-Y i)
      rw [sub_sub_cancel] at ht
      have h₁ := mul_le_mul_of_nonneg_right hδ₁ (hr i)
      linarith only [ht,hx i,hxy i,h₁]
    have hh := product_errors Finset.univ X Y (fun i => 3*R i) hδ
      (fun i => (hx i).trans (by linarith only [hr i])) hy
      (fun i => (hxy i).trans (mul_le_mul_of_nonneg_left (by linarith only [hr i]) hδ))
    have hX : F ((a:ℝ)/q+b) = (∏ i, X i)* AnalyticNumberTheory.AdditiveNumberTheory.e (-((a:ℝ)/q+b)*(n:ℝ)) := by
      rw [Fin.prod_univ_succ]; rfl
    rw [hX,show ω q n a*J b=(∏ i, Y i)* AnalyticNumberTheory.AdditiveNumberTheory.e (-((a:ℝ)/q+b)*(n:ℝ)) from (phase_models P U q a n b).symm,
      ←sub_mul,norm_mul,AnalyticNumberTheory.AdditiveNumberTheory.norm_e,mul_one]
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using hh
  have hi := integrate_arcs hL hH hsep hE F J (fun q a => ω q n a) hF hJ he
  have hcut : seriesCut L n = ∑ q ∈ majorArcDenoms L, ∑ a ∈ coprimeResidues q, ω q n a := rfl
  rw [hcut,sieveIntegral,←hwidth]
  apply hi.trans_eq
  simp only [E,H,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Fin.prod_univ_succ]
  simp only [R,Fin.cons_zero,Fin.cons_succ]
  field_simp
  ring

end
end KawadaQuinticRows
end

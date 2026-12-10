import Conjectures.Goldbach.AlpogeRoutePrincipalAbelEffectiveError
import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalGridVariation
import Mathlib

open MeasureTheory Set
namespace SqrtPole

noncomputable def F (u : ℝ) := Real.pi/8*u^2*SelectorDraft.w u

theorem smooth : ContDiff ℝ 1 F := by
  have hw : ContDiff ℝ 1 SelectorDraft.w :=
    contDiff_one_iff_deriv.mpr ⟨SelectorDraft.w_hasDeriv,SelectorDraft.w_deriv_cont⟩
  unfold F
  fun_prop

theorem positive (u : ℝ) : 0 ≤ F u := by unfold F SelectorDraft.w; positivity

private theorem poly {u : ℝ} (hu : 0 ≤ u) : 16*u^3+80*u^4 ≤ Real.exp (19*u) := by
  have h3 := Real.pow_div_factorial_le_exp (19*u) (show 0 ≤ 19*u by positivity) 3
  have h4 := Real.pow_div_factorial_le_exp (19*u) (show 0 ≤ 19*u by positivity) 4
  norm_num [Nat.factorial] at h3 h4
  nlinarith only [h3,h4,pow_nonneg hu 3,pow_nonneg hu 4]

private theorem factor (u : ℝ) :
    Real.exp (20*(1-u))*Real.exp (19*u) = Real.exp 20*Real.exp (-u) := by
  rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

theorem envelope {u : ℝ} (hu : 0 < u) : F u ≤ Real.exp 20*Real.exp (-u) := by
  have hw := (le_abs_self _).trans (SelectorDraft.w_abs_bound u hu)
  have hc : Real.pi/8 ≤ 1 := by linarith [Real.pi_lt_four]
  unfold F
  calc
    _ ≤ (1*u^2)*(4*u^2*Real.exp (20*(1-u))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg u)) hw
      · unfold SelectorDraft.w; positivity
      · positivity
    _ ≤ Real.exp (20*(1-u))*Real.exp (19*u) := by
      rw [show (1*u^2)*(4*u^2*Real.exp (20*(1-u))) = Real.exp (20*(1-u))*(4*u^4) by ring]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      nlinarith only [poly hu.le,pow_nonneg hu.le 3,pow_nonneg hu.le 4]
    _ = _ := factor _

theorem derivative_envelope {u : ℝ} (hu : 0 < u) :
    |deriv F u| ≤ Real.exp 20*Real.exp (-u) := by
  have hd := (((hasDerivAt_pow 2 u).const_mul (Real.pi/8)).mul (SelectorDraft.w_hasDeriv u).hasDerivAt).deriv
  change deriv F u = _ at hd
  rw [hd]
  have hA := SelectorDraft.w_abs_bound u hu
  have hB := SelectorDraft.w_deriv_bound u hu
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (Real.pi/8)*(2*u)*(4*u^2*Real.exp (20*(1-u))) +
        (Real.pi/8*u^2)*(Real.exp (20*(1-u))*(80*u^2+2*Real.pi*u)) := by
      simp only [abs_mul]
      norm_num
      simp only [abs_of_nonneg (Real.pi_pos.le),abs_of_nonneg hu.le,abs_of_nonneg (sq_nonneg u),
        abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
      gcongr
    _ ≤ Real.exp (20*(1-u))*(16*u^3+80*u^4) := by
      have h1 : Real.pi/8 ≤ 1 := by linarith [Real.pi_lt_four]
      have h2 : 2*Real.pi*u ≤ 8*u := by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hu.le]
      calc
        _ ≤ 1*(2*u)*(4*u^2*Real.exp (20*(1-u))) +
            (1*u^2)*(Real.exp (20*(1-u))*(80*u^2+8*u)) := by gcongr
        _ = _ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (poly hu.le) (Real.exp_nonneg _)).trans_eq (factor _)

private theorem mass {g : ℝ → ℝ} (hc : Continuous g) (hp : ∀ u > 0, 0 ≤ g u)
    (h : ∀ u > 0, g u ≤ Real.exp 20*Real.exp (-u)) :
    IntegrableOn g (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), g u) ≤ Real.exp 20 := by
  have hi := (integrableOn_exp_neg_Ioi 0).const_mul (Real.exp 20)
  have hg : IntegrableOn g (Ioi 0) := by
    apply hi.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (hp _ hu)]
    exact h _ hu
  refine ⟨hg,(setIntegral_mono_on hg hi measurableSet_Ioi h).trans_eq ?_⟩
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

theorem main_mass : IntegrableOn F (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), F u) ≤ Real.exp 20 :=
  mass smooth.continuous (fun u _ => positive u) (fun _ hu => envelope hu)

theorem variation : IntegrableOn (deriv F) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), |deriv F u|) ≤ Real.exp 20 := by
  have hc := (contDiff_one_iff_deriv.mp smooth).2
  have h := mass hc.abs (fun u _ => abs_nonneg _) (fun _ hu => derivative_envelope hu)
  exact ⟨h.1.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall
    fun u => (Real.norm_eq_abs _).le),h.2⟩

theorem grid {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => F (((k:ℝ)+1)*δ)) ∧
    |(∑' k : ℕ, F (((k:ℝ)+1)*δ))-(∫ u in Ioi (0:ℝ), F u)/δ| ≤ Real.exp 20 := by
  have h := Conjectures.Goldbach.AlpogeRouteRatiosPrincipalGridVariation F δ hδ smooth main_mass.1 variation.1
  exact ⟨h.1,h.2.trans variation.2⟩
end SqrtPole

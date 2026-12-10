import Conjectures.Goldbach.AlpogeRoutePrincipalAbelEffectiveError
import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalGridVariation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- SelectorDraft.w, w_deriv_bound and w_deriv_cont from the verified AlpogeRoutePrincipalAbelEffectiveError module. -/
open Set Filter MeasureTheory
namespace SqrtResidue
noncomputable section

def F (u : ℝ) := (Real.pi/8*u^2)*SelectorDraft.w u
def env (u : ℝ) := Real.exp 20 * Real.exp (-u)
def I := ∫ u in Ioi (0:ℝ), F u
def grid (δ : ℝ) := ∑' k : ℕ, F (((k:ℝ)+1)*δ)

theorem F_nonneg (u : ℝ) : 0 ≤ F u := by unfold F SelectorDraft.w; positivity

private theorem smooth : ContDiff ℝ 1 F := by
  have hw : ContDiff ℝ 1 SelectorDraft.w := contDiff_one_iff_deriv.mpr
    ⟨SelectorDraft.w_hasDeriv,SelectorDraft.w_deriv_cont⟩
  exact (show ContDiff ℝ 1 (fun u : ℝ => Real.pi/8*u^2) by fun_prop).mul hw

private theorem w_le (u : ℝ) : SelectorDraft.w u ≤ Real.exp (20*(1-u)) := by
  have he : SelectorDraft.sinc u = Real.sinc (Real.pi*(u-1)) := by
    by_cases h : u = 1
    · simp [SelectorDraft.sinc,h]
    · simp [SelectorDraft.sinc,Real.sinc,h,Real.pi_ne_zero,sub_ne_zero.mpr h]
  have h' := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (Real.pi*(u-1))) 2
  rw [sq_abs,one_pow] at h'
  unfold SelectorDraft.w
  grw [he,h']
  simp

private theorem envelope_id (u : ℝ) : Real.exp (19*u)*Real.exp (20*(1-u)) = env u := by
  rw [env,← Real.exp_add,← Real.exp_add]; congr 1; ring

theorem F_env (u : ℝ) (hu : 0 ≤ u) : F u ≤ env u := by
  have hh := Real.pow_div_factorial_le_exp (19*u) (show 0 ≤ 19*u by positivity) 2
  norm_num [Nat.factorial] at hh
  have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
  calc
    _ ≤ (Real.pi/8*u^2)*Real.exp (20*(1-u)) :=
      mul_le_mul_of_nonneg_left (w_le _) (by positivity)
    _ ≤ Real.exp (19*u)*Real.exp (20*(1-u)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hpi) (sq_nonneg u),sq_nonneg u]
    _ = _ := envelope_id _

private theorem deriv_env (u : ℝ) (hu : 0 < u) : |deriv F u| ≤ env u := by
  let w := SelectorDraft.w
  let E := Real.exp (20*(1-u))
  have hp : 0 ≤ Real.pi/8 := by positivity
  have hpu : Real.pi/8 ≤ 1 := by linarith [Real.pi_lt_four]
  have he : 0 ≤ E := Real.exp_nonneg _
  have hw : 0 ≤ w u := by dsimp [w,SelectorDraft.w]; positivity
  have h1 : HasDerivAt (fun x : ℝ => Real.pi/8*x^2) (Real.pi/8*(2*u)) u := by
    convert (hasDerivAt_pow 2 u).const_mul (Real.pi/8) using 1 <;> simp
  have h2 := h1.mul (SelectorDraft.w_hasDeriv u).hasDerivAt
  change |deriv (fun x : ℝ => (Real.pi/8*x^2)*w x) u| ≤ _
  change |deriv ((fun x : ℝ => Real.pi/8*x^2)*SelectorDraft.w) u| ≤ _
  rw [h2.deriv]
  have hpoly : 2*u + 80*u^4+8*u^3 ≤ Real.exp (19*u) := by
    have h1' := Real.add_one_le_exp (19*u)
    have h3 := Real.pow_div_factorial_le_exp (19*u) (show 0 ≤ 19*u by positivity) 3
    have h4 := Real.pow_div_factorial_le_exp (19*u) (show 0 ≤ 19*u by positivity) 4
    norm_num [Nat.factorial] at h3 h4
    nlinarith only [h1',h3,h4,hu,pow_nonneg hu.le 3,pow_nonneg hu.le 4]
  have hd : |deriv w u| ≤ E*(80*u^2+8*u) :=
    (SelectorDraft.w_deriv_bound u hu).trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) hu.le]) he)
  calc
    _ ≤ |Real.pi/8*(2*u)*w u|+|Real.pi/8*u^2*deriv w u| := abs_add_le _ _
    _ ≤ (2*u)*E + u^2*(E*(80*u^2+8*u)) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi/8*(2*u)*w u),abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ Real.pi/8*u^2)]
      apply add_le_add
      · exact mul_le_mul (by nlinarith only [mul_nonneg (sub_nonneg.mpr hpu) hu.le]) (w_le u) hw (by positivity)
      · exact mul_le_mul (by nlinarith only [mul_nonneg (sub_nonneg.mpr hpu) (sq_nonneg u)]) hd (abs_nonneg _) (sq_nonneg _)
    _ = (2*u+80*u^4+8*u^3)*E := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hpoly he).trans_eq (envelope_id _)

private theorem env_i : IntegrableOn env (Ioi 0) := (integrableOn_exp_neg_Ioi 0).const_mul _
private theorem env_int : (∫ u in Ioi (0:ℝ), env u) = Real.exp 20 := by
  change (∫ u in Ioi (0:ℝ), Real.exp 20 * Real.exp (-u)) = _
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

private theorem dom {f : ℝ → ℝ} (hc : Continuous f) (hb : ∀ u > 0, |f u| ≤ env u) :
    IntegrableOn f (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), |f u|) ≤ Real.exp 20 := by
  have h : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), |f u| ≤ env u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hb u hu
  have hi := env_i.mono' hc.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using h)
  exact ⟨hi,(integral_mono_ae hi.abs env_i h).trans_eq env_int⟩

private theorem Fi : IntegrableOn F (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), |F u|) ≤ Real.exp 20 := dom smooth.continuous (fun u hu => (abs_of_nonneg (F_nonneg _)).trans_le (F_env u hu.le))
private theorem Di : IntegrableOn (deriv F) (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), |deriv F u|) ≤ Real.exp 20 := dom smooth.continuous_deriv_one deriv_env

theorem I_nonneg : 0 ≤ I := integral_nonneg fun u => F_nonneg u
theorem I_le : I ≤ Real.exp 20 := by simpa only [I,abs_of_nonneg (F_nonneg _)] using Fi.2

theorem grid_est {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => F (((k:ℝ)+1)*δ)) ∧ |grid δ-I/δ| ≤ Real.exp 20 := by
  obtain ⟨hs,he⟩ := Conjectures.Goldbach.AlpogeRouteRatiosPrincipalGridVariation F δ hδ smooth Fi.1 Di.1
  exact ⟨hs,he.trans Di.2⟩

theorem grid_nonneg (δ : ℝ) : 0 ≤ grid δ := tsum_nonneg fun _ => F_nonneg _


theorem F_fast (u : ℝ) (hu : 0 ≤ u) : F u ≤ 2*Real.exp 20*Real.exp (-19*u) := by
  have hh := Real.pow_div_factorial_le_exp u hu 2
  norm_num [Nat.factorial] at hh
  calc
    _ ≤ (Real.pi/8*u^2)*Real.exp (20*(1-u)) :=
      mul_le_mul_of_nonneg_left (w_le _) (by positivity)
    _ ≤ (2*Real.exp u)*Real.exp (20*(1-u)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      nlinarith only [hh,mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (sq_nonneg u),sq_nonneg u]
    _ = _ := by
      rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring

theorem grid_fast {δ : ℝ} (hδ : 0 < δ) : grid δ ≤ 2*Real.exp 20/(19*δ) := by
  let q := Real.exp (-(19*δ))
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hid (k : ℕ) : 2*Real.exp 20*Real.exp (-19*(((k:ℝ)+1)*δ)) = (q*(2*Real.exp 20))*q^k := by
    dsimp [q]
    rw [← Real.exp_nat_mul,show -19*(((k:ℝ)+1)*δ)=-(19*δ)+(k:ℝ)*(-(19*δ)) by ring, Real.exp_add]; ring
  have hs := (hasSum_geometric_of_lt_one hq hq').mul_left (q*(2*Real.exp 20))
  calc
    _ ≤ ∑' k : ℕ, (q*(2*Real.exp 20))*q^k := (grid_est hδ).1.tsum_le_tsum
      (fun k => (F_fast _ (by positivity)).trans_eq (hid k)) hs.summable
    _ = _ := hs.tsum_eq
    _ ≤ _ := by
      have hprod : q*Real.exp (19*δ)=1 := by rw [show q=Real.exp (-(19*δ)) from rfl,← Real.exp_add]; simp
      have hqδ : q*(19*δ) ≤ 1-q := by nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (19*δ)) hq,hprod]
      rw [← div_eq_mul_inv,div_le_div_iff₀ (sub_pos.mpr hq') (show 0<19*δ by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hqδ (show 0 ≤ 2*Real.exp 20 by positivity)]

end
end SqrtResidue

open SqrtResidue

theorem Conjectures.Goldbach.AlpogeRouteRatiosPrincipalResidueSelectorEnvelope : (by
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let F := fun u : ℝ => (Real.pi/8)*u^2*Real.exp (20*(1-u))*(sinc u)^2
    ContDiff ℝ 1 F ∧
      MeasureTheory.IntegrableOn F (Set.Ioi 0) ∧
      MeasureTheory.IntegrableOn (deriv F) (Set.Ioi 0) ∧
      (∫ u in Set.Ioi (0 : ℝ), |deriv F u|) ≤ Real.exp 20 ∧
      (∀ u : ℝ, 0 ≤ u → 0 ≤ F u ∧ F u ≤ 2*Real.exp 20*Real.exp (-19*u)) ∧
      ∀ δ : ℝ, 0 < δ →
        Summable (fun k : ℕ => F (((k : ℝ)+1)*δ)) ∧
        (∑' k : ℕ, F (((k : ℝ)+1)*δ)) ≤ 2*Real.exp 20/(19*δ)) := by
  let W := fun u : ℝ => Real.pi/8*u^2*Real.exp (20*(1-u))*
      (if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1)))^2
  change ContDiff ℝ 1 W ∧ IntegrableOn W (Ioi 0) ∧ IntegrableOn (deriv W) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), |deriv W u|) ≤ Real.exp 20 ∧
      (∀ u : ℝ, 0 ≤ u → 0 ≤ W u ∧ W u ≤ 2*Real.exp 20*Real.exp (-19*u)) ∧
      ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ => W (((k:ℝ)+1)*δ)) ∧
        (∑' k : ℕ, W (((k:ℝ)+1)*δ)) ≤ 2*Real.exp 20/(19*δ)
  have he : W = F := by
    funext u
    unfold W F SelectorDraft.w SelectorDraft.sinc
    ring
  rw [he]
  exact ⟨smooth,Fi.1,Di.1,Di.2,fun u hu => ⟨F_nonneg u,F_fast u hu⟩,
    fun δ h => ⟨(grid_est h).1,grid_fast h⟩⟩

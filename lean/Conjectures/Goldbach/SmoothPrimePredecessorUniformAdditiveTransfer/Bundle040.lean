import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle039

section
namespace SmoothPred.M1Oscillation

open MeasureTheory Set intervalIntegral

noncomputable section

def osc (u : ℝ) : ℂ := Complex.exp (Complex.I*(u : ℂ))

theorem osc_norm (u : ℝ) : ‖osc u‖ = 1 := Complex.norm_exp_I_mul_ofReal u

theorem osc_continuous : Continuous osc :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

theorem osc_hasDeriv {φ : ℝ → ℝ} {g z : ℝ} (h : HasDerivAt φ g z) :
    HasDerivAt (fun x => osc (φ x)) (osc (φ z)*(Complex.I*(g : ℂ))) z :=
  ((h.ofReal_comp).const_mul Complex.I).cexp

private theorem integral_abs_deriv_bound {a b R : ℝ} (hab : a ≤ b)
    (r r' : ℝ → ℝ) (hr : ∀ x ∈ Icc a b, HasDerivAt r (r' x) x)
    (hR : ∀ x ∈ Icc a b, |r x| ≤ R) (hcont : ContinuousOn r' (Icc a b))
    (hsign : (∀ x ∈ Icc a b, 0 ≤ r' x) ∨ (∀ x ∈ Icc a b, r' x ≤ 0)) :
    (∫ x in a..b, |r' x|) ≤ 2*R := by
  have hft : (∫ x in a..b, r' x) = r b-r a := by
    apply integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab])
    exact (show ContinuousOn r' (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  have hA := hR a ⟨le_rfl,hab⟩
  have hB := hR b ⟨hab,le_rfl⟩
  rcases hsign with hs | hs
  · have he : (∫ x in a..b, |r' x|) = ∫ x in a..b, r' x := by
      apply integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      exact abs_of_nonneg (hs x hx)
    rw [he,hft]
    linarith [le_abs_self (r b),neg_abs_le (r a)]
  · have he : (∫ x in a..b, |r' x|) = ∫ x in a..b, -r' x := by
      apply integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      exact abs_of_nonpos (hs x hx)
    rw [he,intervalIntegral.integral_neg,hft]
    linarith [le_abs_self (r a),neg_abs_le (r b)]




theorem nonstationary_interval {a b M R V : ℝ} (hab : a ≤ b)
    (f f' : ℝ → ℂ) (φ g r r' : ℝ → ℝ)
    (hM : 0≤M) (hR : 0≤R)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (g x) x)
    (hr : ∀ x ∈ Icc a b, HasDerivAt r (r' x) x)
    (hfg : ContinuousOn f' (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hrg : ContinuousOn r' (Icc a b))
    (hF : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) (hrec : ∀ x ∈ Icc a b, |r x| ≤ R)
    (hunit : ∀ x ∈ Icc a b, r x*g x = 1)
    (hsign : (∀ x ∈ Icc a b, 0 ≤ r' x) ∨ (∀ x ∈ Icc a b, r' x ≤ 0))
    (hV : (∫ x in a..b, ‖f' x‖) ≤ V) :
    ‖∫ x in a..b, f x*osc (φ x)‖ ≤ R*(4*M+V) := by
  let u (x : ℝ) := f x*(r x : ℂ)
  let u' (x : ℝ) := f' x*(r x : ℂ)+f x*(r' x : ℂ)
  let v (x : ℝ) := osc (φ x)
  let v' (x : ℝ) := v x*(Complex.I*(g x : ℂ))
  have hfcont : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hrcont : ContinuousOn r (Icc a b) := fun x hx => (hr x hx).continuousAt.continuousWithinAt
  have hφcont : ContinuousOn φ (Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hu : ContinuousOn u (Icc a b) :=
    hfcont.mul (Complex.continuous_ofReal.comp_continuousOn hrcont)
  have hv : ContinuousOn v (Icc a b) := osc_continuous.comp_continuousOn hφcont
  have hu' : ContinuousOn u' (Icc a b) := (hfg.mul
    (Complex.continuous_ofReal.comp_continuousOn hrcont)).add
      (hfcont.mul (Complex.continuous_ofReal.comp_continuousOn hrg))
  have hv' : ContinuousOn v' (Icc a b) := hv.mul
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg))
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=u) (u':=u') (v:=v) (v':=v') (a:=a) (b:=b)
    (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    (fun x hx => by
      have hxx : x ∈ Icc a b := by
        rw [min_eq_left hab,max_eq_right hab] at hx
        exact Ioo_subset_Icc_self hx
      exact (hf x hxx).mul (hr x hxx).ofReal_comp)
    (fun x hx => by
      have hxx : x ∈ Icc a b := by
        rw [min_eq_left hab,max_eq_right hab] at hx
        exact Ioo_subset_Icc_self hx
      exact osc_hasDeriv (hφ x hxx))
    ((show ContinuousOn u' (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable)
    ((show ContinuousOn v' (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable)
  have hI : (∫ x in a..b, u x*v' x) =
      Complex.I*(∫ x in a..b, f x*v x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    have hrc : (r x : ℂ)*(g x : ℂ) = 1 := by
      exact_mod_cast hunit x hx
    calc
      _ = Complex.I*(f x*v x)*((r x : ℂ)*(g x : ℂ)) := by unfold u v'; ring
      _ = _ := by rw [hrc,mul_one]
  rw [hI] at hIBP
  have hboundary (x : ℝ) (hx : x ∈ Icc a b) : ‖u x*v x‖ ≤ M*R := by
    unfold u v
    rw [norm_mul,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hF x hx) (hrec x hx) (abs_nonneg _) hM
  have hIB : ‖u b*v b-u a*v a‖ ≤ 2*M*R := by
    exact (norm_sub_le _ _).trans ((add_le_add
      (hboundary b ⟨hab,le_rfl⟩) (hboundary a ⟨le_rfl,hab⟩)).trans_eq (by ring))
  let H (x : ℝ) := R*‖f' x‖+M*|r' x|
  have hH : ContinuousOn H (Icc a b) :=
    (continuousOn_const.mul hfg.norm).add (continuousOn_const.mul hrg.abs)
  have hi : ‖∫ x in a..b, u' x*v x‖ ≤ ∫ x in a..b, H x := by
    apply norm_integral_le_of_norm_le hab _ ((show ContinuousOn H (uIcc a b)
      by rwa [uIcc_of_le hab]).intervalIntegrable)
    exact Filter.Eventually.of_forall fun x hx => by
      have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
      change ‖u' x*osc (φ x)‖ ≤ _
      rw [norm_mul,osc_norm,mul_one]
      unfold u' H
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add
        (by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (hrec x hx') (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hF x hx') (abs_nonneg _))
  have hIH : (∫ x in a..b, H x) ≤ R*V+M*(2*R) := by
    unfold H
    have hF1 : IntervalIntegrable (fun x => R*‖f' x‖) volume a b :=
      (show ContinuousOn (fun x => R*‖f' x‖) (uIcc a b) by
        rw [uIcc_of_le hab]; exact continuousOn_const.mul hfg.norm).intervalIntegrable
    have hF2 : IntervalIntegrable (fun x => M*|r' x|) volume a b :=
      (show ContinuousOn (fun x => M*|r' x|) (uIcc a b) by
        rw [uIcc_of_le hab]; exact continuousOn_const.mul hrg.abs).intervalIntegrable
    rw [intervalIntegral.integral_add hF1 hF2,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hV hR)
      (mul_le_mul_of_nonneg_left (integral_abs_deriv_bound hab r r' hr hrec hrg hsign) hM)
  change ‖∫ x in a..b, f x*v x‖ ≤ _
  rw [← one_mul ‖∫ x in a..b, f x*v x‖, ← Complex.norm_I,← norm_mul,hIBP]
  exact (norm_sub_le _ _).trans ((add_le_add hIB (hi.trans hIH)).trans_eq (by ring))

private theorem derivative_continuousOn {a b : ℝ} {f : ℝ → ℝ} {f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) : ContinuousOn f (Icc a b) :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

private theorem subinterval_width {a b c d Λ : ℝ} {g g' : ℝ → ℝ}
    (hca : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hgc : ContinuousOn g' (Icc a b)) (hΛ : ∀ x ∈ Icc a b, Λ ≤ g' x) :
    Λ*(d-c) ≤ g d-g c := by
  have hs : Icc c d ⊆ Icc a b := Icc_subset_Icc hca hdb
  have hgi : IntervalIntegrable g' volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    exact hgc.mono hs
  have hint := intervalIntegral.integral_mono_on hcd intervalIntegrable_const hgi
    (fun x hx => hΛ x (hs hx))
  have hft : (∫ x in c..d, g' x) = g d-g c :=
    integral_eq_sub_of_hasDerivAt (by
      rw [uIcc_of_le hcd]
      exact fun x hx => hg x (hs hx)) hgi
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,hft] at hint
  exact hint

private theorem threshold_point {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ)
    (hc : ContinuousOn g (Icc a b)) (hm : MonotoneOn g (Icc a b)) (e : ℝ) :
    ∃ c ∈ Icc a b, (c = a ∨ ∀ x ∈ Icc a c, g x ≤ e) ∧
      (c = b ∨ ∀ x ∈ Icc c b, e ≤ g x) := by
  by_cases ha : e ≤ g a
  · refine ⟨a,⟨le_rfl,hab⟩,Or.inl rfl,Or.inr ?_⟩
    intro x hx
    exact ha.trans (hm ⟨le_rfl,hab⟩ hx hx.1)
  · by_cases hb : g b ≤ e
    · refine ⟨b,⟨hab,le_rfl⟩,Or.inr ?_,Or.inl rfl⟩
      intro x hx
      exact (hm hx ⟨hab,le_rfl⟩ hx.2).trans hb
    · obtain ⟨c,hc',he⟩ := intermediate_value_Icc hab hc
        (show e ∈ Icc (g a) (g b) from ⟨(lt_of_not_ge ha).le,(lt_of_not_ge hb).le⟩)
      refine ⟨c,hc',Or.inr ?_,Or.inr ?_⟩
      · intro x hx
        exact (hm ⟨hx.1,hx.2.trans hc'.2⟩ hc' hx.2).trans_eq he
      · intro x hx
        exact he.symm.le.trans (hm hc' ⟨hc'.1.trans hx.1,hx.2⟩ hx.1)

private theorem outside_interval {a b c d lam M V : ℝ} (hab : a ≤ b)
    (hca:a ≤ c) (hcd:c≤d) (hdb:d≤b) (hlam : 0<lam)
    (hM : 0≤M) (_hV0 : 0≤V) (f f' : ℝ → ℂ) (φ g g' : ℝ → ℝ)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (g x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hfg : ContinuousOn f' (Icc a b)) (hgg : ContinuousOn g' (Icc a b))
    (hF : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hV : (∫ x in a..b, ‖f' x‖) ≤ V) (hG : ∀x ∈ Icc a b, 0≤g' x)
    (hlamG : ∀ x ∈ Icc c d, lam ≤ |g x|) :
    ‖∫ x in c..d, f x*osc (φ x)‖ ≤ lam⁻¹*(4*M+V) := by
  let r (x : ℝ) := (g x)⁻¹
  let r' (x : ℝ) := - g' x/(g x)^2
  have hs : Icc c d ⊆ Icc a b := Icc_subset_Icc hca hdb
  have hG0 (x : ℝ) (hx : x ∈ Icc c d) : g x ≠ 0 := abs_pos.mp (hlam.trans_le (hlamG x hx))
  have hgC := (derivative_continuousOn hg).mono hs
  have hR'C : ContinuousOn r' (Icc c d) := (hgg.mono hs).neg.div (hgC.pow 2)
    (fun x hx => pow_ne_zero _ (hG0 x hx))
  have hV' : (∫ x in c..d, ‖f' x‖) ≤ V := by
    apply le_trans _ hV
    apply intervalIntegral.integral_mono_interval hca hcd hdb
    · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact hfg.norm
  exact nonstationary_interval hcd f f' φ g r r' hM (inv_nonneg.mpr hlam.le)
    (fun x hx => hf x (hs hx)) (fun x hx => hφ x (hs hx))
    (fun x hx => (hg x (hs hx)).inv (hG0 x hx)) (hfg.mono hs) hgC hR'C
    (fun x hx => hF x (hs hx))
    (fun x hx => by unfold r; rw [abs_inv]; exact inv_anti₀ hlam (hlamG x hx))
    (fun x hx => inv_mul_cancel₀ (hG0 x hx))
    (Or.inr fun x hx => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hG x (hs hx)))
      (sq_nonneg _)) hV'




theorem second_derivative_pos {a b M V Λ lam : ℝ} (hab : a ≤ b)
    (hM : 0≤M) (hV0 : 0≤V) (hΛ : 0<Λ) (hlam : 0<lam)
    (f f' : ℝ → ℂ) (φ g g' : ℝ → ℝ)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (g x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hfg : ContinuousOn f' (Icc a b)) (hgg : ContinuousOn g' (Icc a b))
    (hF : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hV : (∫ x in a..b, ‖f' x‖) ≤ V) (hG : ∀ x ∈ Icc a b, Λ ≤ g' x) :
    ‖∫ x in a..b, f x*osc (φ x)‖ ≤
      2*lam⁻¹*(4*M+V)+M*(2*lam/Λ) := by
  have hgM : MonotoneOn g (Icc a b) := by
    intro x hx y hy hxy
    have hW := subinterval_width hx.1 hxy hy.2 hg hgg hG
    linarith [mul_nonneg hΛ.le (sub_nonneg.mpr hxy)]
  have hG₀ : ∀ x ∈ Icc a b, 0 ≤ g' x := fun x hx => hΛ.le.trans (hG x hx)
  obtain ⟨c,hc,hcL,hcR⟩ := threshold_point hab g (derivative_continuousOn hg) hgM (-lam)
  obtain ⟨d,hd,hdL,hdR⟩ := threshold_point hab g (derivative_continuousOn hg) hgM lam
  have hcd : c ≤ d := by
    by_contra! hbad
    have hca : c ≠ a := fun he => (not_lt_of_ge hd.1) (he ▸ hbad)
    have hdb : d ≠ b := fun he => (not_lt_of_ge hc.2) (he ▸ hbad)
    have h₁ := (hcL.resolve_left hca) d ⟨hd.1,hbad.le⟩
    have h₂ := (hdR.resolve_left hdb) d ⟨le_rfl,hd.2⟩
    linarith
  let F (x : ℝ) := f x*osc (φ x)
  have hFcont : ContinuousOn F (Icc a b) :=
    (show ContinuousOn f (Icc a b) from
      fun x hx => (hf x hx).continuousAt.continuousWithinAt).mul
      (osc_continuous.comp_continuousOn (derivative_continuousOn hφ))
  have hFi (e e' : ℝ) (he : a ≤ e) (hee : e ≤ e') (he' : e' ≤ b) :
      IntervalIntegrable F volume e e' := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hee]
    exact hFcont.mono (Icc_subset_Icc he he')
  have hLeft : ‖∫ x in a..c, F x‖ ≤ lam⁻¹*(4*M+V) := by
    rcases hcL with he | he
    · rw [he,intervalIntegral.integral_same,norm_zero]
      positivity
    · exact outside_interval hab le_rfl hc.1 hc.2 hlam hM hV0 f f' φ g g'
        hf hφ hg hfg hgg hF hV hG₀ (fun x hx => by
          have hh := he x hx
          rw [abs_of_nonpos (hh.trans (neg_nonpos.mpr hlam.le))]
          linarith)
  have hRight : ‖∫ x in d..b, F x‖ ≤ lam⁻¹*(4*M+V) := by
    rcases hdR with he | he
    · rw [he,intervalIntegral.integral_same,norm_zero]
      positivity
    · exact outside_interval hab hd.1 hd.2 le_rfl hlam hM hV0 f f' φ g g'
        hf hφ hg hfg hgg hF hV hG₀ (fun x hx => by
          have hh := he x hx
          rwa [abs_of_nonneg (hlam.le.trans hh)])
  have hMid : ‖∫ x in c..d, F x‖ ≤ M*(2*lam/Λ) := by
    by_cases hcde : c=d
    · rw [hcde,intervalIntegral.integral_same,norm_zero]
      positivity
    · have hcB : c ≠ b := fun eq => hcde (le_antisymm hcd (eq ▸ hd.2))
      have hdA : d ≠ a := fun eq => hcde (le_antisymm hcd (eq ▸ hc.1))
      have hgC := (hcR.resolve_left hcB) c ⟨le_rfl,hc.2⟩
      have hgD := (hdL.resolve_left hdA) d ⟨hd.1,le_rfl⟩
      have hW := subinterval_width hc.1 hcd hd.2 hg hgg hG
      have hlen : d-c ≤ 2*lam/Λ := (le_div_iff₀ hΛ).mpr (by linarith)
      have ht : ‖∫ x in c..d, F x‖ ≤ M*|d-c| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        have hxx : x ∈ Icc c d := by
          exact uIoc_subset_uIcc hx |> (fun h => (uIcc_of_le hcd) ▸ h)
        unfold F
        rw [norm_mul,osc_norm,mul_one]
        exact hF x ⟨hc.1.trans hxx.1,hxx.2.trans hd.2⟩
      exact ht.trans (by rw [abs_of_nonneg (sub_nonneg.mpr hcd)];
                         exact mul_le_mul_of_nonneg_left hlen hM)
  change ‖∫ x in a..b, F x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFi a d le_rfl hd.1 hd.2)
      (hFi d b hd.1 hd.2 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hFi a c le_rfl hc.1 hc.2)
        (hFi c d hc.1 hcd hd.2)]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hLeft hMid)) hRight).trans_eq (by ring))

theorem osc_neg (x : ℝ) : osc (-x) = star (osc x) := by
  unfold osc
  change Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) =
    (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ)))
  rw [← Complex.exp_conj]
  simp [map_mul,Complex.conj_I]



theorem second_derivative_test {a b M V Lam : ℝ} (hab : a ≤ b)
    (hM : 0≤M) (hV0 : 0≤V) (hLam : 0<Lam)
    (f f' : ℝ → ℂ) (φ g g' : ℝ → ℝ)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (g x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hfg : ContinuousOn f' (Icc a b)) (hgg : ContinuousOn g' (Icc a b))
    (hF : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hV : (∫ x in a..b, ‖f' x‖) ≤ V)
    (hG : (∀ x ∈ Icc a b, Lam ≤ g' x) ∨ (∀ x ∈ Icc a b, g' x ≤ -Lam)) :
    ‖∫ x in a..b, f x*osc (φ x)‖ ≤ (10*M+2*V)/Real.sqrt Lam := by
  let T := Real.sqrt Lam
  have hT : 0<T := Real.sqrt_pos.mpr hLam
  have he : 2*T⁻¹*(4*M+V)+M*(2*T/Lam) = (10*M+2*V)/T := by
    have hs : T*T = Lam := Real.mul_self_sqrt hLam.le
    have hd : 2*T/Lam = 2/T := (div_eq_div_iff hLam.ne' hT.ne').mpr
      (by calc
        2*T*T = 2*(T*T) := by ring
        _ = _ := by rw [hs])
    rw [hd]
    ring
  change _ ≤ (10*M+2*V)/T
  rw [← he]
  rcases hG with hG | hG
  · exact second_derivative_pos hab hM hV0 hLam hT f f' φ g g' hf hφ hg hfg hgg hF hV hG
  · let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    have hL (z : ℂ) : L z = star z := rfl
    have hf' (x : ℝ) (hx : x ∈ Icc a b) :
        HasDerivAt (fun x => L (f x)) (L (f' x)) x := by
      simpa only [zero_apply,zero_add] using
        (hasDerivAt_const x L).clm_apply (hf x hx)
    have h :=
      second_derivative_pos hab hM hV0 hLam hT
        (fun x => L (f x)) (fun x => L (f' x))
        (fun x => -φ x) (fun x => -g x) (fun x => -g' x)
        hf' (fun x hx => (hφ x hx).neg) (fun x hx => (hg x hx).neg)
        (L.continuous.comp_continuousOn hfg) hgg.neg
        (fun x hx => by simpa only [hL,norm_star] using hF x hx)
        (by simpa only [hL,norm_star] using hV)
        (fun x hx => by linarith [hG x hx])
    have hi : IntervalIntegrable (fun x => f x*osc (φ x)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact (show ContinuousOn f (Icc a b) from
        fun x hx => (hf x hx).continuousAt.continuousWithinAt).mul
          (osc_continuous.comp_continuousOn (derivative_continuousOn hφ))
    have hs : (∫ x in a..b, L (f x)*osc (-φ x)) =
        L (∫ x in a..b, f x*osc (φ x)) := by
      rw [← L.intervalIntegral_comp_comm hi]
      apply integral_congr
      intro x _
      simp only [hL,osc_neg,star_mul,mul_comm]
    rw [hs,hL,norm_star] at h
    exact h




end
end SmoothPred.M1Oscillation

end


section
namespace SmoothPred.M1Operator

open MeasureTheory Set SmoothPred.M1Fibre SmoothPred.M1BadTubes SmoothPred.M1MeasureFibre
  SmoothPred.M2DetBridge SmoothPred.M1Oscillation
open scoped ENNReal

noncomputable section

abbrev X := Vec×ℝ

noncomputable def toInput (x : X) (j : Vec) : X := (j,x.2-det x.1 j)

noncomputable def toOutput (jz : X) (h : Vec) : X := (h,jz.2+det h jz.1)

theorem toInput_measurable : Measurable (fun p : X×Vec => toInput p.1 p.2) := by
  unfold toInput det
  fun_prop

theorem toOutput_measurable : Measurable (fun p : X×Vec => toOutput p.1 p.2) := by
  unfold toOutput det
  fun_prop

def actualWeight (w : X → X → ℂ) (p : Vec) (τ : ℝ) (x y : X) : ℂ :=
  w x y * osc ((2*Real.pi)*τ*dot p x.1*dot p y.1*(x.2⁻¹-y.2⁻¹))

theorem actualWeight_measurable (w : X→X→ℂ) (p : Vec) (τ : ℝ)
    (hw : Measurable (Function.uncurry w)) : Measurable (Function.uncurry (actualWeight w p τ)) := by
  have ho := osc_continuous.measurable
  unfold actualWeight Function.uncurry
  exact hw.mul (ho.comp (by unfold dot; fun_prop))

theorem actualWeight_norm (w : X→X→ℂ) (p : Vec) (τ : ℝ) (x y : X) :
    ‖actualWeight w p τ x y‖ = ‖w x y‖ := by unfold actualWeight; rw [norm_mul,osc_norm,mul_one]

def forward (A : X→X→ℂ) (F : X→ℂ) (x : X) : ℂ :=
  ∫ j : Vec, A x (toInput x j)*F (toInput x j)

def adjoint (A : X→X→ℂ) (G : X→ℂ) (y : X) : ℂ :=
  ∫ h : Vec, star (A (toOutput y h) y)*G (toOutput y h)

def ttWeight (A : X→X→ℂ) (x : X) (k j : Vec) : ℂ :=
  A x (toInput x j)*star (A (toOutput (toInput x j) k) (toInput x j))

private theorem bounded_finite_support {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α→ℂ} {S : Set α} (hS : MeasurableSet S)
    (hμ : μ S ≠ ∞) (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖≤B)
    (hzero : ∀ x ∉ S, F x=0) : Integrable F μ := by
  let G : α→ℝ := S.indicator (fun _ => B)
  have hG : Integrable G μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hμ)
  apply hG.mono' hF.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    by_cases h : x∈S
    · simpa [G,h] using hB x
    · simp [G,h,hzero x h])




theorem ttstar_row (A : X→X→ℂ) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (R M N : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, A x y ≠ 0 → x.1 ∈ box R ∧ y.1 ∈ box R)
    (x : X) :
    forward A (adjoint A G) x =
      ∫ k : Vec, ∫ j : Vec, ttWeight A x k j * G (toOutput (toInput x j) k) := by
  let f (j k : Vec) := ttWeight A x k j * G (toOutput (toInput x j) k)
  have hI : Integrable (Function.uncurry f) ((volume : Measure Vec).prod volume) := by
    let S : Set (Vec×Vec) := box R ×ˢ box R
    have hSm : MeasurableSet S := (box_measurable R).prod (box_measurable R)
    have hSfin : ((volume : Measure Vec).prod volume) S ≠ ∞ := by
      unfold S
      rw [Measure.prod_prod,box_volume R hR]
      finiteness
    have hIn : Measurable (fun j : Vec => toInput x j) := by
      exact toInput_measurable.comp (measurable_const.prodMk measurable_id)
    have hOut : Measurable (fun z : Vec×Vec => toOutput (toInput x z.1) z.2) :=
      toOutput_measurable.comp ((hIn.comp measurable_fst).prodMk measurable_snd)
    have hP : Measurable (fun z : Vec×Vec => (x,toInput x z.1)) :=
      measurable_const.prodMk (hIn.comp measurable_fst)
    have hQ : Measurable (fun z : Vec×Vec => (toOutput (toInput x z.1) z.2,toInput x z.1)) :=
      hOut.prodMk (hIn.comp measurable_fst)
    have hmeas : Measurable (Function.uncurry f) :=
      ((hA.comp hP).mul ((Complex.continuous_conj.measurable).comp (hA.comp hQ))).mul (hG.comp hOut)
    apply bounded_finite_support hSm hSfin hmeas (M*M*N)
    · intro z
      change ‖ttWeight A x z.2 z.1 * G (toOutput (toInput x z.1) z.2)‖ ≤ _
      rw [norm_mul,ttWeight,norm_mul,norm_star]
      exact mul_le_mul (mul_le_mul (hbA _ _) (hbA _ _) (norm_nonneg _) hM) (hbG _) (norm_nonneg _)
        (mul_nonneg hM hM)
    · intro z hz
      change ttWeight A x z.2 z.1 * G (toOutput (toInput x z.1) z.2) = 0
      by_cases hj : A x (toInput x z.1) = 0
      · simp [ttWeight,hj]
      · have hJ : z.1 ∈ box R := (hs _ _ hj).2
        have hk : A (toOutput (toInput x z.1) z.2) (toInput x z.1) = 0 := by
          by_contra hn
          exact hz ⟨hJ,(hs _ _ hn).1⟩
        simp [ttWeight,hk]
  calc
    _ = ∫ j : Vec, ∫ k : Vec, f j k := by
      unfold forward adjoint
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun j => by
        change A x (toInput x j)*(∫ k : Vec, star (A (toOutput (toInput x j) k)
          (toInput x j))*G (toOutput (toInput x j) k)) = _
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k => by unfold f ttWeight; ring
    _ = _ := integral_integral_swap hI




theorem ttstar_row_fibre_of_nonzero (A : X→X→ℂ) (G : X→ℂ)
    (x : X) (k : Vec) (hΔ : det x.1 k ≠ 0)
    (hF : Measurable (fun w : Vec =>
      A x (fibre x.1 k x.2 w.2 w.1,w.1)*star (A (k,w.2) (fibre x.1 k x.2 w.2 w.1,w.1))*G (k,w.2)))
    (hI : Integrable (fun w : Vec =>
      A x (fibre x.1 k x.2 w.2 w.1,w.1)*star (A (k,w.2) (fibre x.1 k x.2 w.2 w.1,w.1))*G (k,w.2)) volume) :
    (∫ j : Vec, ttWeight A x k j*G (toOutput (toInput x j) k)) =
      (|det x.1 k|)⁻¹ •
        ∫ y' : ℝ, (∫ z : ℝ,
          A x (fibre x.1 k x.2 y' z,z)*star (A (k,y') (fibre x.1 k x.2 y' z,z)))*G (k,y') := by
  let F (j : Vec) (z y' : ℝ) := A x (j,z)*star (A (k,y') (j,z))*G (k,y')
  have he := determinant_fibre_change_iterated x.1 k x.2 hΔ F hF hI
  change (∫ j : Vec, F j (outputPair x.1 k x.2 j).1 (outputPair x.1 k x.2 j).2) = _
  rw [he]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y' => by
    change (∫ z : ℝ, (A x (fibre x.1 k x.2 y' z,z)*star (A (k,y') (fibre x.1 k x.2 y' z,z))) * G (k,y')) = _
    exact integral_mul_const (G (k,y')) _



end
end SmoothPred.M1Operator

end


section
namespace SmoothPred.M1Symmetry

open MeasureTheory SmoothPred.M1Fibre SmoothPred.M1Operator Set SmoothPred.M1BadTubes SmoothPred.M2DetBridge

noncomputable section

def rearrange (A B C : Type*) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] :
    (A×B)×C ≃ᵐ (A×C)×B :=
  MeasurableEquiv.prodAssoc.trans <|
    ((MeasurableEquiv.refl A).prodCongr (MeasurableEquiv.prodComm : B×C ≃ᵐ C×B)).trans
      (MeasurableEquiv.prodAssoc.symm)

theorem rearrange_mp {A B C : Type*} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)] [SFinite (volume : Measure C)] :
    MeasurePreserving (rearrange A B C) := by
  unfold rearrange
  exact (volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
    volume_preserving_prodAssoc)



def translateOver {A : Type*} [MeasurableSpace A] (e : A ≃ᵐ A) {f : A → ℝ}
    (hf : Measurable f) : A×ℝ ≃ᵐ A×ℝ where
  toFun p := (e p.1,p.2+f p.1)
  invFun p := (e.symm p.1,p.2-f (e.symm p.1))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (e.measurable.comp measurable_fst).prodMk
    (measurable_snd.add (hf.comp measurable_fst))
  measurable_invFun := (e.symm.measurable.comp measurable_fst).prodMk
    (measurable_snd.sub (hf.comp (e.symm.measurable.comp measurable_fst)))

theorem translateOver_mp {A : Type*} [MeasureSpace A] [SFinite (volume : Measure A)]
    (e : A ≃ᵐ A) (he : MeasurePreserving e) {f : A → ℝ} (hf : Measurable f) :
    MeasurePreserving (translateOver e hf) := by
  apply he.skew_product (g := fun x y => y+f x)
    (measurable_snd.add (hf.comp measurable_fst))
  exact Filter.Eventually.of_forall (fun x => map_add_right_eq_self volume (f x))

def dualBase (p : Vec×Vec) : ℝ := -det p.1 p.2

theorem dualBase_measurable : Measurable dualBase := by unfold dualBase det; fun_prop


def dualFlip : X×Vec ≃ᵐ X×Vec :=
  (rearrange Vec ℝ Vec).trans <|
    (translateOver MeasurableEquiv.prodComm dualBase_measurable).trans (rearrange Vec ℝ Vec).symm

theorem dualFlip_apply (p : X×Vec) : dualFlip p = (toInput p.1 p.2,p.1.1) := by
  change ((p.2,p.1.2 + -det p.1.1 p.2),p.1.1) = _
  simp [toInput,sub_eq_add_neg]

theorem dualFlip_mp : MeasurePreserving dualFlip := by
  exact (rearrange_mp.symm (rearrange Vec ℝ Vec)).comp
    ((translateOver_mp _ Measure.measurePreserving_swap dualBase_measurable).comp rearrange_mp)

theorem dual_inverse_input (x : X) (j : Vec) : toOutput (toInput x j) x.1 = x := by
  rcases x with ⟨h,y⟩
  simp [toOutput,toInput]

theorem dual_inverse_output (y : X) (h : Vec) : toInput (toOutput y h) y.1 = y := by
  rcases y with ⟨j,z⟩
  simp [toOutput,toInput]

def rowBaseEquiv : Vec×Vec×Vec ≃ᵐ Vec×Vec×Vec :=
  MeasurableEquiv.prodAssoc.symm.trans <|
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Vec)).trans MeasurableEquiv.prodAssoc

theorem rowBaseEquiv_mp : MeasurePreserving rowBaseEquiv := by
  exact volume_preserving_prodAssoc.comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
    (volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc))

def rowBaseShift (p : Vec×Vec×Vec) : ℝ := det p.2.1 p.2.2 - det p.1 p.2.2

theorem rowBaseShift_measurable : Measurable rowBaseShift := by unfold rowBaseShift det; fun_prop


def rowFlip : X×(Vec×Vec) ≃ᵐ X×(Vec×Vec) :=
  (rearrange Vec ℝ (Vec×Vec)).trans <|
    (translateOver rowBaseEquiv rowBaseShift_measurable).trans (rearrange Vec ℝ (Vec×Vec)).symm

theorem rowFlip_apply (p : X×(Vec×Vec)) :
    rowFlip p = (toOutput (toInput p.1 p.2.2) p.2.1,(p.1.1,p.2.2)) := by
  change ((p.2.1,p.1.2+(det p.2.1 p.2.2-det p.1.1 p.2.2)),(p.1.1,p.2.2)) = _
  simp only [toOutput,toInput]
  congr 2 <;> ring

theorem rowFlip_mp : MeasurePreserving rowFlip := by
  exact (rearrange_mp.symm (rearrange Vec ℝ (Vec×Vec))).comp
    ((translateOver_mp _ rowBaseEquiv_mp rowBaseShift_measurable).comp rearrange_mp)



end
end SmoothPred.M1Symmetry

end


section
namespace SmoothPred.M1Energy

open MeasureTheory SmoothPred.M1Fibre SmoothPred.M1Operator SmoothPred.M1Symmetry
  Set SmoothPred.M1BadTubes SmoothPred.M2DetBridge
open scoped ENNReal

noncomputable section

def rect (R a b : ℝ) : Set X := box R ×ˢ Icc a b

theorem rect_measurable (R a b : ℝ) : MeasurableSet (rect R a b) :=
  (box_measurable R).prod measurableSet_Icc

theorem rect_finite (R a b : ℝ) (hR : 0≤R) : (volume : Measure X) (rect R a b) ≠ ∞ := by
  unfold rect
  rw [Measure.volume_eq_prod,Measure.prod_prod,box_volume R hR,Real.volume_Icc]
  finiteness

theorem box_finite (R : ℝ) (hR : 0≤R) : (volume : Measure Vec) (box R) ≠ ∞ := by
  rw [box_volume R hR]
  finiteness

theorem bounded_supported_integrable {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α→E} {S : Set α}
    (hS : MeasurableSet S) (hμ : μ S ≠ ∞) (hf : StronglyMeasurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖≤B) (hzero : ∀ x ∉ S, f x=0) : Integrable f μ := by
  let g : α→ℝ := S.indicator (fun _ => B)
  have hg : Integrable g μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hμ)
  apply hg.mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    by_cases h : x∈S
    · simpa [g,h] using hB x
    · simp [g,h,hzero x h])

theorem bounded_integral_norm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f : α→E} {S : Set α}
    (hS : MeasurableSet S) (hμ : μ S ≠ ∞) (hf : StronglyMeasurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖≤B) (hzero : ∀ x ∉ S, f x=0) :
    ‖∫ x, f x ∂μ‖ ≤ μ.real S * B := by
  let g : α→ℝ := S.indicator (fun _ => B)
  have hg : Integrable g μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hμ)
  calc
    _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, g x ∂μ :=
      integral_mono (bounded_supported_integrable hS hμ hf B hB hzero).norm hg (fun x => by
        by_cases h : x∈S
        · simpa [g,h] using hB x
        · simp [g,h,hzero x h])
    _ = _ := by dsimp [g]; rw [integral_indicator hS,setIntegral_const,smul_eq_mul]

theorem forward_measurable (A : X→X→ℂ) (F : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hF : Measurable F) :
    Measurable (forward A F) :=
  (((hA.comp (measurable_fst.prodMk toInput_measurable)).mul
    (hF.comp toInput_measurable)).stronglyMeasurable.integral_prod_right').measurable

theorem adjoint_measurable (A : X→X→ℂ) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G) :
    Measurable (adjoint A G) :=
  (((Complex.continuous_conj.measurable.comp
      (hA.comp (toOutput_measurable.prodMk measurable_fst))).mul
    (hG.comp toOutput_measurable)).stronglyMeasurable.integral_prod_right').measurable

theorem adjoint_bounded (A : X→X→ℂ) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (R M N : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, A x y ≠ 0 → x.1 ∈ box R)
    (y : X) :
    ‖adjoint A G y‖ ≤ (volume : Measure Vec).real (box R) * (M*N) := by
  have h : Measurable (fun j : Vec => toOutput y j) :=
    toOutput_measurable.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun j => star (A (toOutput y j) y)*G (toOutput y j)) :=
    (Complex.continuous_conj.measurable.comp
      (hA.comp (h.prodMk measurable_const))).mul (hG.comp h)
  apply bounded_integral_norm (box_measurable R) (box_finite R hR) hm.stronglyMeasurable
  · intro j
    rw [norm_mul,norm_star]
    exact mul_le_mul (hbA _ _) (hbG _) (norm_nonneg _) hM
  · intro j hj
    have hz : A (toOutput y j) y = 0 := by
      by_contra hn
      exact hj (hs _ _ hn)
    simp [hz]

theorem forward_bounded (A : X→X→ℂ) (F : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hF : Measurable F)
    (R M N : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbF : ∀ x, ‖F x‖≤N)
    (hs : ∀ x y, A x y ≠ 0 → y.1 ∈ box R) (x : X) :
    ‖forward A F x‖ ≤ (volume : Measure Vec).real (box R) * (M*N) := by
  have h : Measurable (fun j : Vec => toInput x j) :=
    toInput_measurable.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun j => A x (toInput x j)*F (toInput x j)) :=
    (hA.comp (measurable_const.prodMk h)).mul (hF.comp h)
  apply bounded_integral_norm (box_measurable R) (box_finite R hR) hm.stronglyMeasurable
  · intro j
    rw [norm_mul]
    exact mul_le_mul (hbA _ _) (hbF _) (norm_nonneg _) hM
  · intro j hj
    have hz : A x (toInput x j) = 0 := by
      by_contra hn
      exact hj (hs _ _ hn)
    simp [hz]

theorem forward_support (A : X→X→ℂ) (F : X→ℂ) (S : Set X)
    (hs : ∀ x y, A x y ≠ 0 → x ∈ S) : ∀ x ∉ S, forward A F x = 0 := by
  intro x hx
  unfold forward
  have hh (j : Vec) : A x (toInput x j) = 0 := by by_contra h; exact hx (hs _ _ h)
  simp_rw [hh,zero_mul,integral_zero]

theorem adjoint_support (A : X→X→ℂ) (G : X→ℂ) (S : Set X)
    (hs : ∀ x y, A x y ≠ 0 → y ∈ S) : ∀ y ∉ S, adjoint A G y = 0 := by
  intro y hy
  unfold adjoint
  have hh (j : Vec) : A (toOutput y j) y = 0 := by by_contra h; exact hy (hs _ _ h)
  simp_rw [hh,star_zero,zero_mul,integral_zero]

theorem actual_duality (A : X→X→ℂ) (F G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hF : Measurable F) (hG : Measurable G)
    (R a b M N_F N_G : ℝ) (hR : 0≤R) (hM : 0≤M) (_hNF : 0≤N_F)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbF : ∀ x, ‖F x‖≤N_F) (hbG : ∀ x, ‖G x‖≤N_G)
    (hs : ∀ x y, A x y ≠ 0 → x ∈ rect R a b ∧ y ∈ rect R a b) :
    (∫ x, star (G x)*forward A F x) = ∫ y, star (adjoint A G y)*F y := by
  let f (x : X) (j : Vec) := star (G x)*A x (toInput x j)*F (toInput x j)
  let g (y : X) (h : Vec) := A (toOutput y h) y * star (G (toOutput y h))*F y
  have hfg : Function.uncurry f = Function.uncurry g ∘ dualFlip := by
    funext z
    simp only [Function.uncurry,Function.comp_apply,dualFlip_apply]
    unfold f g
    rw [dual_inverse_input, mul_comm (star (G z.1))]
  have hMeas : Measurable (Function.uncurry f) :=
    ((Complex.continuous_conj.measurable.comp (hG.comp measurable_fst)).mul
      (hA.comp (measurable_fst.prodMk toInput_measurable))).mul (hF.comp toInput_measurable)
  have hI : Integrable (Function.uncurry f) ((volume : Measure X).prod volume) := by
    have hFin : ((volume : Measure X).prod volume) (rect R a b ×ˢ box R) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (rect_finite R a b hR) (box_finite R hR)
    apply bounded_supported_integrable ((rect_measurable R a b).prod (box_measurable R)) hFin hMeas.stronglyMeasurable
      (N_G*M*N_F)
    · intro z
      change ‖star (G z.1)*A z.1 (toInput z.1 z.2)*F (toInput z.1 z.2)‖ ≤ _
      have hNG : 0≤N_G := le_trans (norm_nonneg _) (hbG z.1)
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul (mul_le_mul (hbG _) (hbA _ _) (norm_nonneg _) hNG)
        (hbF _) (norm_nonneg _) (mul_nonneg hNG hM)
    · intro z hz
      change star (G z.1)*A z.1 (toInput z.1 z.2)*F (toInput z.1 z.2) = 0
      have hh : A z.1 (toInput z.1 z.2) = 0 := by
        by_contra hn
        exact hz ⟨(hs _ _ hn).1, (hs _ _ hn).2.1⟩
      simp [hh]
  have hgI : Integrable (Function.uncurry g) ((volume : Measure X).prod volume) := by
    apply (dualFlip_mp.integrable_comp_emb dualFlip.measurableEmbedding).mp
    rw [← hfg]
    exact hI
  calc
    _ = ∫ x, ∫ j, f x j := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change star (G x)*(∫ j, A x (toInput x j)*F (toInput x j)) = _
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun j => by unfold f; ring))
    _ = ∫ z : X×Vec, Function.uncurry f z ∂(volume : Measure X).prod volume := integral_integral hI
    _ = ∫ z : X×Vec, Function.uncurry g z ∂(volume : Measure X).prod volume := by
      rw [hfg]
      exact dualFlip_mp.integral_comp dualFlip.measurableEmbedding _
    _ = ∫ y, ∫ h, g y h := integral_prod _ hgI
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change (∫ h, _ * F y) = star (∫ h, star (A (toOutput y h) y)*G (toOutput y h)) * F y
        rw [integral_mul_const]
        have hconj : (∫ h : Vec, (starRingEnd ℂ) (star (A (toOutput y h) y)*G (toOutput y h))) =
            star (∫ h : Vec, star (A (toOutput y h) y)*G (toOutput y h)) := integral_conj
        rw [← hconj]
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun h => by
          change (_ : ℂ) = star (star (A (toOutput y h) y)*G (toOutput y h))
          rw [star_mul,star_star,mul_comm]))

def energy (G : X→ℂ) : ℝ := ∫ x, ‖G x‖^2

theorem actual_ttstar_energy (A : X→X→ℂ) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (R a b M N : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, A x y ≠ 0 → x ∈ rect R a b ∧ y ∈ rect R a b) :
    (∫ x, star (G x)*forward A (adjoint A G) x) = (energy (adjoint A G) : ℂ) := by
  let F := adjoint A G
  let NF := (volume : Measure Vec).real (box R) * (M*N)
  have hNF : 0≤NF := by
    have : 0≤N := le_trans (norm_nonneg _) (hbG (0,0))
    exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hM this)
  rw [actual_duality A F G hA (adjoint_measurable A G hA hG) hG
    R a b M NF N hR hM hNF hbA
    (adjoint_bounded A G hA hG R M N hR hM hbA hbG (fun x y hn => (hs _ _ hn).1.1)) hbG hs]
  unfold energy
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change star (adjoint A G x) * (adjoint A G x) = ((‖adjoint A G x‖^2 : ℝ) : ℂ)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    rfl)



end
end SmoothPred.M1Energy

end


section
namespace SmoothPred.M1Form

open MeasureTheory Set SmoothPred.M1Energy

noncomputable section



theorem symmetric_form_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ)
    (p : α→ℂ) (w g h : α→ℝ)
    (hp : StronglyMeasurable p)
    (hw : ∀ x, 0≤w x)
    (hmajor : ∀ x, ‖p x‖≤w x*(g x*h x))
    (hs : (fun x => w x*g x^2) ∘ e = fun x => w x*h x^2)
    (hI : Integrable (fun x => w x*g x^2) μ) :
    ‖∫ x, p x ∂μ‖ ≤ ∫ x, w x*g x^2 ∂μ := by
  let f (x : α) := w x*g x^2
  let k (x : α) := w x*h x^2
  have hfk : f ∘ e = k := hs
  have hk : Integrable k μ := by
    rw [← hfk]
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hI
  have hEq : (∫ x, k x ∂μ) = ∫ x, f x ∂μ := by
    rw [← hfk]
    exact he.integral_comp e.measurableEmbedding _
  let v (x : α) := (f x+k x)/2
  have hv : Integrable v μ := (hI.add hk).div_const _
  have hd (x : α) : ‖p x‖≤v x := by
    refine (hmajor x).trans ?_
    have hq := mul_nonneg (hw x) (sq_nonneg (g x-h x))
    dsimp only [v,f,k]
    nlinarith
  have hi : Integrable p μ := hv.mono' hp.aestronglyMeasurable (Filter.Eventually.of_forall hd)
  calc
    _ ≤ ∫ x, ‖p x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, v x ∂μ := integral_mono hi.norm hv hd
    _ = _ := by
      change (∫ x, (f x+k x)/2 ∂μ) = _
      rw [integral_div,integral_add hI hk,hEq]
      ring


theorem budget_by_rows {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (w : X→Y→ℝ) (g : X→ℝ) (B : ℝ)
    (hi : Integrable (fun z : X×Y => w z.1 z.2*(g z.1)^2) (μ.prod ν))
    (hg : Integrable (fun x => (g x)^2) μ)
    (hr : ∀ x, (∫ y, w x y ∂ν)≤B) :
    (∫ z : X×Y, w z.1 z.2*(g z.1)^2 ∂μ.prod ν) ≤ B*∫ x, (g x)^2 ∂μ := by
  rw [integral_prod _ hi,← integral_const_mul]
  apply integral_mono hi.integral_prod_left (hg.const_mul B)
  intro x
  change (∫ y, w x y*(g x)^2 ∂ν) ≤ _
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)



end
end SmoothPred.M1Form

end


section
namespace SmoothPred.M1BadForm

open MeasureTheory Set SmoothPred.M1Energy SmoothPred.M1Form SmoothPred.M1Symmetry
  SmoothPred.M1Operator SmoothPred.M1Fibre SmoothPred.M1BadTubes SmoothPred.M2DetBridge
open scoped ENNReal

noncomputable section

abbrev Row := X×(Vec×Vec)

def next (r : Row) : X := toOutput (toInput r.1 r.2.2) r.2.1

def input (r : Row) : X := toInput r.1 r.2.2

theorem input_measurable : Measurable input :=
  toInput_measurable.comp (measurable_fst.prodMk (measurable_snd.snd))

theorem next_measurable : Measurable next :=
  toOutput_measurable.comp (input_measurable.prodMk (measurable_snd.fst))

theorem rowFlip_start (r : Row) : (rowFlip r).1 = next r := by rw [rowFlip_apply]; rfl

theorem rowFlip_input (r : Row) : input (rowFlip r) = input r := by
  have hm : (rowFlip r).2.2 = r.2.2 := by rw [rowFlip_apply]
  rw [input,hm,rowFlip_start]
  exact dual_inverse_output (input r) r.2.1

theorem rowFlip_next (r : Row) : next (rowFlip r) = r.1 := by
  have hm : (rowFlip r).2.1 = r.1.1 := by rw [rowFlip_apply]
  change toOutput (input (rowFlip r)) (rowFlip r).2.1 = _
  rw [hm,rowFlip_input]
  exact dual_inverse_input r.1 r.2.2

def rowWeight (A : X→X→ℂ) (r : Row) : ℂ :=
  A r.1 (input r)*star (A (next r) (input r))

theorem rowWeight_measurable (A : X→X→ℂ)
    (hA : Measurable (Function.uncurry A)) : Measurable (rowWeight A) :=
  (hA.comp (measurable_fst.prodMk input_measurable)).mul
    (Complex.continuous_conj.measurable.comp (hA.comp (next_measurable.prodMk input_measurable)))

theorem rowWeight_norm_symm (A : X→X→ℂ) (r : Row) :
    ‖rowWeight A (rowFlip r)‖ = ‖rowWeight A r‖ := by
  simp only [rowWeight,rowFlip_start,rowFlip_input,rowFlip_next,norm_mul,norm_star,mul_comm]

def badSet (R ε : ℝ) (p : Vec) : Set Row :=
  {r | r.2 ∈ rowBad R ε r.1.1 p r.1.2}

theorem badSet_measurable (R ε : ℝ) (p : Vec) : MeasurableSet (badSet R ε p) := by
  change MeasurableSet (((fun r : Row => r.2.1) ⁻¹' box R) ∩
    (((fun r : Row => r.2.2) ⁻¹' box R) ∩
      ({r : Row | |det r.1.1 r.2.1|<ε} ∪ ({r : Row | |dot p r.1.1-dot p r.2.1|<ε} ∪
        {r : Row | |biasAngle r.1.1 r.2.1 p r.1.2 r.2.2|<ε^2}))))
  apply ((box_measurable R).preimage measurable_snd.fst).inter
  apply ((box_measurable R).preimage measurable_snd.snd).inter
  apply MeasurableSet.union
  · apply measurableSet_lt _ measurable_const
    unfold det
    fun_prop
  · apply MeasurableSet.union
    · apply measurableSet_lt _ measurable_const
      unfold dot
      fun_prop
    · apply measurableSet_lt _ measurable_const
      unfold biasAngle dot det
      fun_prop

theorem start_of_row_notzero (A : X→X→ℂ) {S : Set X}
    (hs : ∀ x y, A x y ≠ 0 → x ∈ S) (r : Row) (hn : rowWeight A r ≠ 0) :
    r.1 ∈ S ∧ next r ∈ S := by
  have hnn := mul_ne_zero_iff.mp hn
  refine ⟨hs r.1 (input r) hnn.1, hs (next r) (input r) ?_⟩
  exact fun hz => hnn.2 (by simp [hz])

theorem badSet_flip (R ε : ℝ) (p : Vec) (r : Row)
    (h : r.1.1∈box R) (k : r.2.1∈box R) :
    rowFlip r ∈ badSet R ε p ↔ r ∈ badSet R ε p := by
  rw [rowFlip_apply]
  have hy : (toOutput (toInput r.1 r.2.2) r.2.1).2 =
    r.1.2 + det r.2.1 r.2.2 - det r.1.1 r.2.2 := by unfold toOutput toInput; ring
  have hh : (toOutput (toInput r.1 r.2.2) r.2.1).1 = r.2.1 := rfl
  change (r.1.1,r.2.2) ∈ rowBad R ε (toOutput (toInput r.1 r.2.2) r.2.1).1 p
    (toOutput (toInput r.1 r.2.2) r.2.1).2 ↔ (r.2.1,r.2.2) ∈ rowBad R ε r.1.1 p r.1.2
  rw [hy,hh]
  exact (row_bad_symmetric _ _ _ _ _ _ _ h k).symm

def badMass (A : X→X→ℂ) (R ε : ℝ) (p : Vec) : Row→ℝ :=
  (badSet R ε p).indicator (fun r => ‖rowWeight A r‖)

def badIntegrand (A : X→X→ℂ) (G : X→ℂ) (R ε : ℝ) (p : Vec) : Row→ℂ :=
  (badSet R ε p).indicator (fun r => star (G r.1)*rowWeight A r*G (next r))

theorem badMass_symmetric (A : X→X→ℂ) (R ε : ℝ) (p : Vec)
    (hs : ∀ x y, A x y ≠ 0 → x.1∈box R) (r : Row) :
    badMass A R ε p (rowFlip r) = badMass A R ε p r := by
  by_cases h0 : rowWeight A r = 0
  · have h00 : rowWeight A (rowFlip r) = 0 :=
      norm_eq_zero.mp ((rowWeight_norm_symm A r).trans (by rw [h0,norm_zero]))
    unfold badMass
    by_cases hx : r∈badSet R ε p <;> by_cases hy : rowFlip r∈badSet R ε p <;> simp [hx,hy,h0,h00]
  · have h : r.1.1∈box R ∧ r.2.1∈box R :=
      start_of_row_notzero A (S:= {x : X | x.1∈box R}) hs r h0
    have hb := badSet_flip R ε p r h.1 h.2
    by_cases hbad : r∈badSet R ε p
    · rw [badMass,indicator_of_mem (hb.mpr hbad),indicator_of_mem hbad,rowWeight_norm_symm]
    · rw [badMass,indicator_of_notMem (mt hb.mp hbad),indicator_of_notMem hbad]

theorem norm_in_box (h : Vec) (R : ℝ) : h∈box R → ‖h‖≤R := by
  intro hx
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (abs_le.mpr hx.1) (abs_le.mpr hx.2)

def badBudget (R P η ε M : ℝ) : ℝ :=
  ((volume : Measure Vec).real (box R)) * (
    (2*R)*(2*ε/(η/(2*P))) +
    (2*R)*(2*ε/(η/(2*R))) +
    (2*R)*(2*ε^2/(η*(ε/(2*P))))) * M^2

theorem badBudget_simplify (R P η ε M : ℝ) (hR : 0<R) (_hP : 0<P)
    (hη : 0<η) (hε : 0<ε) :
    badBudget R P η ε M =
      (volume : Measure Vec).real (box R) * (8*R*(2*P+R)/η)*M^2*ε := by
  unfold badBudget
  field_simp
  <;> ring

theorem bad_row_bound (A : X→X→ℂ) (R P η ε M : ℝ) (p : Vec)
    (hA : Measurable (Function.uncurry A))
    (hR : 0<R) (hP : 0<P) (hη : 0<η) (hε : 0<ε) (hM : 0≤M)
    (hp : ‖p‖ ≤ P) (hbA : ∀ x y, ‖A x y‖≤M)
    (hs : ∀ x y, A x y ≠ 0 → x.1∈box R ∧ η≤|dot p x.1|)
    (x : X) :
    (∫ u : Vec×Vec, badMass A R ε p (x,u)) ≤ badBudget R P η ε M := by
  let S := rowBad R ε x.1 p x.2
  have hS : MeasurableSet S := (badSet_measurable R ε p).preimage (measurable_const.prodMk measurable_id)
  have hSfin : (volume : Measure (Vec×Vec)) S ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ volume (box R ×ˢ box R) := measure_mono (show S ⊆ box R ×ˢ box R from fun u hu => ⟨hu.1,hu.2.1⟩)
      _ < ∞ := by
        rw [Measure.volume_eq_prod,Measure.prod_prod]
        exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (box_finite R hR.le) (box_finite R hR.le))
  have hW : Measurable (fun u : Vec×Vec => badMass A R ε p (x,u)) :=
    ((rowWeight_measurable A hA).norm.indicator (badSet_measurable R ε p)).comp
      (measurable_const.prodMk measurable_id)
  have hB (u : Vec×Vec) : ‖badMass A R ε p (x,u)‖ ≤ M^2 := by
    by_cases hu : (x,u)∈badSet R ε p
    · rw [badMass,indicator_of_mem hu,Real.norm_of_nonneg (norm_nonneg _),rowWeight,norm_mul,norm_star,pow_two]
      exact mul_le_mul (hbA _ _) (hbA _ _) (norm_nonneg _) hM
    · rw [badMass,indicator_of_notMem hu,norm_zero]
      positivity
  have hz (u : Vec×Vec) (hu : u∉S) : badMass A R ε p (x,u)=0 :=
    indicator_of_notMem (show (x,u)∉badSet R ε p from hu) _
  by_cases hx : x.1∈box R ∧ η≤|dot p x.1|
  · have hμ := row_bad_measure R P η ε x.1 p x.2 hR hP hη hε (norm_in_box _ _ hx.1) hp hx.2
    have hh := ENNReal.toReal_mono (by rw [box_volume R hR.le]; finiteness) hμ
    rw [ENNReal.toReal_add (by rw [box_volume R hR.le]; finiteness) (by rw [box_volume R hR.le]; finiteness),
      ENNReal.toReal_add (by rw [box_volume R hR.le]; finiteness) (by rw [box_volume R hR.le]; finiteness),
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hh
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (bounded_integral_norm hS hSfin hW.stronglyMeasurable _ hB hz).trans ?_
    unfold badBudget
    rw [mul_add,mul_add]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  · have hzz (u : Vec×Vec) : rowWeight A (x,u) = 0 := by
      by_contra hn
      exact hx (start_of_row_notzero A (S:={x : X | x.1∈box R ∧ η≤|dot p x.1|}) hs (x,u) hn).1
    have hbb (u : Vec×Vec) : badMass A R ε p (x,u) = 0 := by
      by_cases hu : (x,u)∈badSet R ε p
      · rw [badMass,indicator_of_mem hu,hzz,norm_zero]
      · exact indicator_of_notMem hu _
    simp_rw [hbb,integral_zero]
    unfold badBudget
    positivity

def formDomain (R a b : ℝ) : Set Row := rect R a b ×ˢ (box R ×ˢ box R)

theorem formDomain_measurable (R a b : ℝ) : MeasurableSet (formDomain R a b) :=
  (rect_measurable R a b).prod ((box_measurable R).prod (box_measurable R))

theorem formDomain_finite (R a b : ℝ) (hR : 0≤R) :
    (volume : Measure Row) (formDomain R a b) ≠ ∞ := by
  unfold formDomain
  rw [show volume (rect R a b ×ˢ (box R ×ˢ box R)) =
    (volume : Measure X) (rect R a b) *
      ((volume : Measure Vec) (box R) * (volume : Measure Vec) (box R)) from
        (Measure.prod_prod _ _).trans (congrArg _ (Measure.prod_prod _ _))]
  exact ENNReal.mul_ne_top (rect_finite R a b hR) (ENNReal.mul_ne_top (box_finite R hR) (box_finite R hR))

theorem rowWeight_ne_zero_domain (A : X→X→ℂ) (R a b : ℝ)
    (hs : ∀ x y, A x y ≠ 0 → x∈rect R a b ∧ y∈rect R a b)
    (r : Row) (hn : rowWeight A r ≠ 0) :
    r∈formDomain R a b := by
  obtain ⟨hx,hk⟩ := start_of_row_notzero A (fun x y hn => (hs x y hn).1) r hn
  exact ⟨hx,hk.1,(hs r.1 (input r) (mul_ne_zero_iff.mp hn).1).2.1⟩

theorem formEnergy_integrable (G : X→ℂ) (R a b N : ℝ) (hR : 0≤R)
    (hG : Measurable G) (hbG : ∀ x, ‖G x‖≤N) (hsG : ∀ x ∉ rect R a b, G x=0) :
    Integrable (fun x => ‖G x‖^2) volume := by
  refine bounded_supported_integrable (rect_measurable R a b) (rect_finite R a b hR)
    (hG.norm.pow_const 2).stronglyMeasurable (N^2) ?_ ?_
  · intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbG x) _
  · intro x hx
    rw [hsG x hx,norm_zero,zero_pow (by decide : (2 : ℕ)≠0)]



theorem bad_form_bound (A : X→X→ℂ) (G : X→ℂ)
    (R a b P η ε M N : ℝ) (p : Vec)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (hR : 0<R) (hP : 0<P) (hη : 0<η) (hε : 0<ε) (hM : 0≤M)
    (hp : ‖p‖ ≤ P) (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, A x y ≠ 0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|)
    (hsG : ∀ x ∉ rect R a b, G x=0) :
    ‖∫ r : Row, badIntegrand A G R ε p r‖ ≤ badBudget R P η ε M * energy G := by
  let m := badMass A R ε p
  let f := badIntegrand A G R ε p
  let g : Row→ℝ := fun r => ‖G r.1‖
  let h : Row→ℝ := fun r => ‖G (next r)‖
  have hm : Measurable m :=
    ((rowWeight_measurable A hA).norm.indicator (badSet_measurable R ε p))
  have hg : Measurable g := (hG.comp measurable_fst).norm
  have hf : Measurable f := (((Complex.continuous_conj.measurable.comp (hG.comp measurable_fst)).mul
    (rowWeight_measurable A hA)).mul (hG.comp next_measurable)).indicator (badSet_measurable R ε p)
  have hm0 (r : Row) : 0 ≤ m r := by
    unfold m badMass
    by_cases hr : r∈badSet R ε p <;> simp [hr]
  have hmB (r : Row) : m r≤M^2 := by
    unfold m badMass
    by_cases hr : r∈badSet R ε p
    · rw [indicator_of_mem hr,rowWeight,norm_mul,norm_star,pow_two]
      exact mul_le_mul (hbA _ _) (hbA _ _) (norm_nonneg _) hM
    · rw [indicator_of_notMem hr]
      positivity
  have hs' (x y : X) (hn : A x y≠0) : x∈rect R a b ∧ y∈rect R a b :=
    ⟨(hs x y hn).1,(hs x y hn).2.1⟩
  have hmajor (r : Row) : ‖f r‖ ≤ m r*(g r*h r) := by
    unfold f m badIntegrand badMass
    by_cases hr : r∈badSet R ε p
    · rw [indicator_of_mem hr,indicator_of_mem hr,norm_mul,norm_mul,norm_star]
      unfold g h
      exact le_of_eq (by ring)
    · rw [indicator_of_notMem hr,indicator_of_notMem hr,norm_zero,zero_mul]
  have hsym : (fun r => m r*g r^2) ∘ rowFlip = fun r => m r*h r^2 := by
    funext r
    change m (rowFlip r)*‖G (rowFlip r).1‖^2 = m r*‖G (next r)‖^2
    rw [rowFlip_start]
    rw [show m (rowFlip r)=m r from badMass_symmetric A R ε p (fun x y hn => (hs x y hn).1.1) r]
  have hi : Integrable (fun r => m r*g r^2) volume :=
    bounded_supported_integrable (formDomain_measurable R a b) (formDomain_finite R a b hR.le)
      (hm.mul (hg.pow_const 2)).stronglyMeasurable (M^2*N^2) (fun r => by
        rw [Real.norm_of_nonneg (mul_nonneg (hm0 r) (sq_nonneg _))]
        exact mul_le_mul (hmB r) (pow_le_pow_left₀ (norm_nonneg _) (hbG _) _) (sq_nonneg _) (sq_nonneg _))
      (fun r hr => by
        have h0 : rowWeight A r = 0 := by
          by_contra hn
          exact hr (rowWeight_ne_zero_domain A R a b hs' r hn)
        have h0m : m r=0 := by
          unfold m badMass
          by_cases hh : r∈badSet R ε p <;> simp [hh,h0]
        rw [h0m,zero_mul])
  exact (symmetric_form_bound rowFlip rowFlip_mp f m g h hf.stronglyMeasurable hm0 hmajor hsym hi).trans
    (budget_by_rows (fun x u => m (x,u)) (fun x => ‖G x‖) _ hi
      (formEnergy_integrable G R a b N hR.le hG hbG hsG)
      (bad_row_bound A R P η ε M p hA hR hP hη hε hM hp hbA
        (fun x y hn => ⟨(hs x y hn).1.1,(hs x y hn).2.2⟩)))





end
end SmoothPred.M1BadForm

end


section
namespace SmoothPred.M1GoodForm

open MeasureTheory Set SmoothPred.M1Energy SmoothPred.M1Form SmoothPred.M1Symmetry
  SmoothPred.M1Operator SmoothPred.M1Fibre SmoothPred.M1BadTubes SmoothPred.M2DetBridge
  SmoothPred.M1BadForm SmoothPred.M1MeasureFibre
open scoped ENNReal

noncomputable section


set_option maxHeartbeats 2000000 in
def good (ε : ℝ) (p : Vec) (x x' : X) : Prop :=
  ε≤ |det x.1 x'.1| ∧ ε≤ |dot p x.1-dot p x'.1| ∧
  ε^2≤ |dot p x'.1*x.2-dot p x.1*x'.2|

set_option maxHeartbeats 2000000 in
def goodSet (ε : ℝ) (p : Vec) : Set (X×X) := {r | good ε p r.1 r.2}

set_option maxHeartbeats 2000000 in
theorem goodSet_measurable (ε : ℝ) (p : Vec) : MeasurableSet (goodSet ε p) := by
  change MeasurableSet ({r : X×X | ε≤ |det r.1.1 r.2.1|} ∩
    ({r : X×X | ε≤ |dot p r.1.1-dot p r.2.1|} ∩
      {r : X×X | ε^2≤ |dot p r.2.1*r.1.2-dot p r.1.1*r.2.2|}))
  apply MeasurableSet.inter
  · unfold det; apply measurableSet_le measurable_const; fun_prop
  · apply MeasurableSet.inter
    · unfold dot; apply measurableSet_le measurable_const; fun_prop
    · unfold dot; apply measurableSet_le measurable_const; fun_prop

set_option maxHeartbeats 2000000 in
theorem good_iff_not_bad_on_box (R ε : ℝ) (p : Vec) (r : Row)
    (h : r.2.1∈box R) (j : r.2.2∈box R) :
    good ε p r.1 (next r) ↔ r∉badSet R ε p := by
  have h1 : (next r).1 = r.2.1 := rfl
  have h2 : (next r).2 = r.1.2+det r.2.1 r.2.2-det r.1.1 r.2.2 := by
    unfold next toOutput toInput; ring
  change good ε p r.1 (next r) ↔ ¬ (r.2.1∈box R ∧ r.2.2∈box R ∧
    (|det r.1.1 r.2.1|<ε ∨ |dot p r.1.1-dot p r.2.1|<ε ∨
      |biasAngle r.1.1 r.2.1 p r.1.2 r.2.2|<ε^2))
  rw [good,h1,h2,biasAngle]
  simp only [h,j,true_and,not_or,not_lt]

set_option maxHeartbeats 2000000 in
def chartPt (x x' : X) (z : ℝ) : X := (fibre x.1 x'.1 x.2 x'.2 z,z)

set_option maxHeartbeats 2000000 in
theorem chartPt_measurable : Measurable (fun r : (X×X)×ℝ => chartPt r.1.1 r.1.2 r.2) := by
  unfold chartPt fibre det lin
  fun_prop

set_option maxHeartbeats 2000000 in
def goodDensity (A : X→X→ℂ) (ε : ℝ) (p : Vec) (x x' : X) : ℂ :=
  (goodSet ε p).indicator (fun r =>
    (|det r.1.1 r.2.1|⁻¹ : ℝ) • ∫ z : ℝ,
      A r.1 (chartPt r.1 r.2 z)*star (A r.2 (chartPt r.1 r.2 z))) (x,x')

set_option maxHeartbeats 2000000 in
theorem goodDensity_measurable (A : X→X→ℂ) (ε : ℝ) (p : Vec)
    (hA : Measurable (Function.uncurry A)) :
    Measurable (Function.uncurry (goodDensity A ε p)) := by
  let f (r : (X×X)×ℝ) := A r.1.1 (chartPt r.1.1 r.1.2 r.2) *
    star (A r.1.2 (chartPt r.1.1 r.1.2 r.2))
  have hf : Measurable f :=
    (hA.comp (measurable_fst.fst.prodMk chartPt_measurable)).mul
      (Complex.continuous_conj.measurable.comp (hA.comp (measurable_fst.snd.prodMk chartPt_measurable)))
  have hd : Measurable (fun r : X×X => |det r.1.1 r.2.1|⁻¹) := by unfold det; fun_prop
  exact (hd.smul hf.stronglyMeasurable.integral_prod_right'.measurable).indicator
    (goodSet_measurable ε p)

set_option maxHeartbeats 2000000 in
theorem goodDensity_support (A : X→X→ℂ) (ε : ℝ) (p : Vec) (S : Set X)
    (hs : ∀ x y, A x y≠0 → x∈S) (x x' : X) (hn : goodDensity A ε p x x' ≠ 0) :
    x∈S ∧ x'∈S := by
  refine ⟨?_,?_⟩ <;> by_contra hx
  · have he (z : ℝ) : A x (chartPt x x' z)=0 := by by_contra h; exact hx (hs _ _ h)
    exact hn (by unfold goodDensity; by_cases hg : (x,x')∈goodSet ε p <;> simp [hg,he])
  · have he (z : ℝ) : A x' (chartPt x x' z)=0 := by by_contra h; exact hx (hs _ _ h)
    exact hn (by unfold goodDensity; by_cases hg : (x,x')∈goodSet ε p <;> simp [hg,he])

set_option maxHeartbeats 2000000 in
def goodCut (ε : ℝ) (p : Vec) : Set Row := {r | good ε p r.1 (next r)}

set_option maxHeartbeats 2000000 in
theorem goodCut_measurable (ε : ℝ) (p : Vec) : MeasurableSet (goodCut ε p) :=
  (goodSet_measurable ε p).preimage (show Measurable (fun r : Row => (r.1,next r)) from measurable_fst.prodMk next_measurable)

set_option maxHeartbeats 2000000 in
def cutWeight (A : X→X→ℂ) (ε : ℝ) (p : Vec) (G : X→ℂ) (r : Row) : ℂ :=
  (goodCut ε p).indicator (fun r => rowWeight A r*G (next r)) r

set_option maxHeartbeats 2000000 in
theorem cutWeight_measurable (A : X→X→ℂ) (ε : ℝ) (p : Vec) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G) :
    Measurable (cutWeight A ε p G) :=
  ((rowWeight_measurable A hA).mul (hG.comp next_measurable)).indicator (goodCut_measurable ε p)

set_option maxHeartbeats 2000000 in
theorem next_with_outputPair (x : X) (k j : Vec) :
    next (x,(k,j)) = (k,(outputPair x.1 k x.2 j).2) := rfl




set_option maxHeartbeats 2000000 in
theorem coarea_good (A : X→X→ℂ) (ε : ℝ) (p : Vec) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (a b M N : ℝ) (hε : 0<ε) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, A x y≠0 → x.2∈Icc a b ∧ y.2∈Icc a b)
    (x : X) (k : Vec) :
    (∫ j : Vec, cutWeight A ε p G (x,(k,j))) =
      ∫ y' : ℝ, goodDensity A ε p x (k,y')*G (k,y') := by
  classical
  by_cases hdet : ε≤ |det x.1 k|
  · have hΔ : det x.1 k≠0 := abs_pos.mp (hε.trans_le hdet)
    let F (j : Vec) (z y' : ℝ) :=
      if good ε p x (k,y') then A x (j,z)*star (A (k,y') (j,z))*G (k,y') else 0
    let φ (r : Vec) := F (fibre x.1 k x.2 r.2 r.1) r.1 r.2
    have hxk : Measurable (fun r : Vec => (k,r.2)) := measurable_const.prodMk measurable_snd
    have hxk' : Measurable (fun r : Vec => (x,(k,r.2))) := measurable_const.prodMk hxk
    have hchart : Measurable (fun r : Vec => (fibre x.1 k x.2 r.2 r.1,r.1)) := by
      unfold fibre det lin
      fun_prop
    have hFm : Measurable φ := by
      let S : Set Vec := (fun r : Vec => (x,(k,r.2))) ⁻¹' goodSet ε p
      have hS : MeasurableSet S := (goodSet_measurable ε p).preimage hxk'
      let f (r : Vec) : ℂ := A x (fibre x.1 k x.2 r.2 r.1,r.1)*
        star (A (k,r.2) (fibre x.1 k x.2 r.2 r.1,r.1))*G (k,r.2)
      have hf : Measurable f := (((hA.comp (measurable_const.prodMk hchart)).mul
        (Complex.continuous_conj.measurable.comp (hA.comp (hxk.prodMk hchart)))).mul (hG.comp hxk))
      have he : φ = S.indicator f := by funext r; rfl
      rw [he]
      exact hf.indicator hS
    have hI : Integrable φ volume := by
      let S : Set Vec := Icc a b ×ˢ Icc a b
      have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
      have hSfin : (volume : Measure Vec) S ≠ ∞ := by
        unfold S
        rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
        finiteness
      apply bounded_supported_integrable hS hSfin hFm.stronglyMeasurable (M*M*N)
      · intro r
        change ‖F (fibre x.1 k x.2 r.2 r.1) r.1 r.2‖ ≤ _
        have hN : 0≤N := (norm_nonneg _).trans (hbG x)
        unfold F
        split_ifs
        · rw [norm_mul,norm_mul,norm_star]
          exact mul_le_mul (mul_le_mul (hbA _ _) (hbA _ _) (norm_nonneg _) hM)
            (hbG _) (norm_nonneg _) (mul_nonneg hM hM)
        · rw [norm_zero]; positivity
      · intro r hr
        change F (fibre x.1 k x.2 r.2 r.1) r.1 r.2=0
        unfold F
        split_ifs
        · have hh : A (k,r.2) (fibre x.1 k x.2 r.2 r.1,r.1)=0 := by
            by_contra hn
            exact hr ⟨(hs _ _ hn).2,(hs _ _ hn).1⟩
          simp [hh]
        · rfl
    calc
      _ = ∫ j : Vec, F j (outputPair x.1 k x.2 j).1 (outputPair x.1 k x.2 j).2 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun j => by
          have hnext := next_with_outputPair x k j
          change (goodCut ε p).indicator (fun r => rowWeight A r*G (next r)) (x,(k,j)) = _
          unfold F Set.indicator
          change (if good ε p x (next (x,(k,j))) then _ else _) = _
          simp only [rowWeight,hnext]
          rfl)
      _ = (|det x.1 k|⁻¹ : ℝ) •
          ∫ y' : ℝ, ∫ z : ℝ, F (fibre x.1 k x.2 y' z) z y' :=
        determinant_fibre_change_iterated x.1 k x.2 hΔ F hFm hI
      _ = _ := by
        rw [← integral_smul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y' => by
          by_cases hy' : good ε p x (k,y')
          · have hmem : (x,(k,y'))∈goodSet ε p := hy'
            have hh (z : ℝ) : F (fibre x.1 k x.2 y' z) z y' =
                A x (chartPt x (k,y') z)*star (A (k,y') (chartPt x (k,y') z))*G (k,y') :=
              if_pos hy'
            change (|det x.1 k|⁻¹ : ℝ) • (∫ z, F (fibre x.1 k x.2 y' z) z y') = _
            simp_rw [hh]
            rw [integral_mul_const,goodDensity,indicator_of_mem hmem,smul_mul_assoc]
          · have hnmem : (x,(k,y'))∉goodSet ε p := hy'
            have hh (z : ℝ) : F (fibre x.1 k x.2 y' z) z y'=0 := if_neg hy'
            change (|det x.1 k|⁻¹ : ℝ) • (∫ z, F (fibre x.1 k x.2 y' z) z y') = _
            simp_rw [hh,integral_zero,smul_zero,goodDensity,indicator_of_notMem hnmem,zero_mul])
  · have h1 (j : Vec) : cutWeight A ε p G (x,(k,j))=0 :=
      indicator_of_notMem (fun h : good ε p x (next (x,(k,j))) => hdet h.1) _
    have h2 (y' : ℝ) : goodDensity A ε p x (k,y')=0 :=
      indicator_of_notMem (fun h : good ε p x (k,y') => hdet h.1) _
    simp_rw [h1,h2,zero_mul,integral_zero]




end
end SmoothPred.M1GoodForm

end


section
namespace SmoothPred.M1FormClosure

open MeasureTheory Set SmoothPred.M1Energy SmoothPred.M1Form SmoothPred.M1Symmetry
  SmoothPred.M1Operator SmoothPred.M1Fibre SmoothPred.M1BadTubes SmoothPred.M2DetBridge
  SmoothPred.M1BadForm SmoothPred.M1GoodForm
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2000000 in
def fullIntegrand (A : X→X→ℂ) (G : X→ℂ) (r : Row) : ℂ :=
  star (G r.1)*rowWeight A r*G (next r)

set_option maxHeartbeats 2000000 in
def goodIntegrand (A : X→X→ℂ) (G : X→ℂ) (ε : ℝ) (p : Vec) : Row→ℂ :=
  (goodCut ε p).indicator (fullIntegrand A G)

set_option maxHeartbeats 2000000 in
def densityIntegrand (K : X→X→ℂ) (G : X→ℂ) (z : X×X) : ℂ :=
  star (G z.1)*K z.1 z.2*G z.2

set_option maxHeartbeats 2000000 in
theorem fullIntegrand_measurable (A : X→X→ℂ) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G) :
    Measurable (fullIntegrand A G) :=
  ((Complex.continuous_conj.measurable.comp (hG.comp measurable_fst)).mul
    (rowWeight_measurable A hA)).mul (hG.comp next_measurable)

set_option maxHeartbeats 2000000 in
theorem densityIntegrand_measurable (K : X→X→ℂ) (G : X→ℂ)
    (hK : Measurable (Function.uncurry K)) (hG : Measurable G) :
    Measurable (densityIntegrand K G) :=
  ((Complex.continuous_conj.measurable.comp (hG.comp measurable_fst)).mul hK).mul
    (hG.comp measurable_snd)

set_option maxHeartbeats 2000000 in
theorem fullIntegrand_integrable (A : X→X→ℂ) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (R a b M N : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, A x y≠0 → x∈rect R a b ∧ y∈rect R a b) :
    Integrable (fullIntegrand A G) volume := by
  have hN : 0≤N := (norm_nonneg _).trans (hbG (0,0))
  apply bounded_supported_integrable (formDomain_measurable R a b) (formDomain_finite R a b hR)
    (fullIntegrand_measurable A G hA hG).stronglyMeasurable (N*(M*M)*N)
  · intro r
    rw [fullIntegrand,norm_mul,norm_mul,norm_star,rowWeight,norm_mul,norm_star]
    exact mul_le_mul
      (mul_le_mul (hbG _) (mul_le_mul (hbA _ _) (hbA _ _) (norm_nonneg _) hM) (by positivity) hN)
      (hbG _) (norm_nonneg _) (by positivity)
  · intro r hr
    have hz : rowWeight A r=0 := by
      by_contra h
      exact hr (rowWeight_ne_zero_domain A R a b hs r h)
    simp [fullIntegrand,hz]

set_option maxHeartbeats 2000000 in
theorem densityIntegrand_integrable (K : X→X→ℂ) (G : X→ℂ)
    (hK : Measurable (Function.uncurry K)) (hG : Measurable G)
    (R a b L N : ℝ) (hR : 0≤R) (hL : 0≤L)
    (hbK : ∀ x y, ‖K x y‖≤L) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, K x y≠0 → x∈rect R a b ∧ y∈rect R a b) :
    Integrable (densityIntegrand K G) volume := by
  have hFin : (volume : Measure (X×X)) (rect R a b ×ˢ rect R a b) ≠ ∞ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (rect_finite R a b hR) (rect_finite R a b hR)
  have hN : 0≤N := (norm_nonneg _).trans (hbG (0,0))
  apply bounded_supported_integrable ((rect_measurable R a b).prod (rect_measurable R a b)) hFin
    (densityIntegrand_measurable K G hK hG).stronglyMeasurable (N*L*N)
  · intro r
    rw [densityIntegrand,norm_mul,norm_mul,norm_star]
    exact mul_le_mul (mul_le_mul (hbG _) (hbK _ _) (norm_nonneg _) hN)
      (hbG _) (norm_nonneg _) (by positivity)
  · intro r hr
    have hz : K r.1 r.2=0 := by by_contra h; exact hr (hs _ _ h)
    simp [densityIntegrand,hz]

set_option maxHeartbeats 2000000 in
theorem actual_ttstar_form (A : X→X→ℂ) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (R a b M N : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, A x y ≠ 0 → x∈rect R a b ∧ y∈rect R a b) :
    (energy (adjoint A G) : ℂ) = ∫ r : Row, fullIntegrand A G r := by
  have hi := fullIntegrand_integrable A G hA hG R a b M N hR hM hbA hbG hs
  rw [← actual_ttstar_energy A G hA hG R a b M N hR hM hbA hbG hs]
  change (∫ x : X, star (G x)*forward A (adjoint A G) x) =
    ∫ r : Row, fullIntegrand A G r ∂(volume : Measure X).prod (volume : Measure (Vec×Vec))
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  change star (G x)*forward A (adjoint A G) x = ∫ u : Vec×Vec, fullIntegrand A G (x,u) ∂(volume : Measure Vec).prod volume
  rw [ttstar_row A G hA hG R M N hR hM hbA hbG (fun x y hn => ⟨(hs x y hn).1.1,(hs x y hn).2.1⟩),
    integral_prod _ hx]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun k => by
    change star (G x)*(∫ j : Vec, ttWeight A x k j*G (toOutput (toInput x j) k)) =
      ∫ j : Vec, fullIntegrand A G (x,(k,j))
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun j => by unfold fullIntegrand rowWeight ttWeight next input; ring))

set_option maxHeartbeats 2000000 in
theorem cut_sum (A : X→X→ℂ) (G : X→ℂ)
    (R a b ε : ℝ) (p : Vec)
    (hs : ∀ x y, A x y≠0 → x∈rect R a b ∧ y∈rect R a b) (r : Row) :
    fullIntegrand A G r = badIntegrand A G R ε p r + goodIntegrand A G ε p r := by
  classical
  by_cases h0 : rowWeight A r=0
  · unfold badIntegrand goodIntegrand fullIntegrand
    by_cases hbad : r∈badSet R ε p <;> by_cases hgood : r∈goodCut ε p <;> simp [hbad,hgood,h0]
  · have hdom := rowWeight_ne_zero_domain A R a b hs r h0
    have hh : r∈goodCut ε p ↔ r∉badSet R ε p :=
      good_iff_not_bad_on_box R ε p r hdom.2.1 hdom.2.2
    by_cases hb : r∈badSet R ε p
    · simp [badIntegrand,goodIntegrand,fullIntegrand,hb,mt hh.mp (not_not_intro hb)]
    · simp [badIntegrand,goodIntegrand,fullIntegrand,hb,hh.mpr hb]

set_option maxHeartbeats 2000000 in
theorem good_form_eq_density (A : X→X→ℂ) (G : X→ℂ)
    (R a b ε M N L : ℝ) (p : Vec)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (hR : 0≤R) (hM : 0≤M) (hε : 0<ε) (hL : 0≤L)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hK : ∀ x y, ‖goodDensity A ε p x y‖≤L)
    (hs : ∀ x y, A x y≠0 → x∈rect R a b ∧ y∈rect R a b) :
    (∫ r : Row, goodIntegrand A G ε p r) =
      ∫ s : X×X, densityIntegrand (goodDensity A ε p) G s := by
  have hi : Integrable (goodIntegrand A G ε p) volume := (fullIntegrand_integrable A G hA hG R a b M N hR hM hbA hbG hs).indicator
    (goodCut_measurable ε p)
  have hdi := densityIntegrand_integrable (goodDensity A ε p) G (goodDensity_measurable A ε p hA) hG
    R a b L N hR hL hK hbG (goodDensity_support A ε p (rect R a b) (fun x y hn => (hs x y hn).1))
  change (∫ r : Row, goodIntegrand A G ε p r ∂(volume : Measure X).prod (volume : Measure (Vec×Vec))) =
    (∫ s : X×X, densityIntegrand (goodDensity A ε p) G s ∂(volume : Measure X).prod volume)
  rw [integral_prod _ hi, integral_prod _ hdi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae,hdi.prod_right_ae] with x hx hy
  change (∫ u : Vec×Vec, goodIntegrand A G ε p (x,u) ∂(volume : Measure Vec).prod volume) =
    ∫ x' : X, densityIntegrand (goodDensity A ε p) G (x,x') ∂(volume : Measure Vec).prod volume
  rw [integral_prod _ hx,integral_prod _ hy]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun k => by
    change (∫ j : Vec, goodIntegrand A G ε p (x,(k,j))) =
      ∫ y' : ℝ, densityIntegrand (goodDensity A ε p) G (x,(k,y'))
    have h1 (j : Vec) : goodIntegrand A G ε p (x,(k,j)) =
        star (G x)*cutWeight A ε p G (x,(k,j)) := by
      by_cases h : (x,(k,j))∈goodCut ε p
      · rw [goodIntegrand,cutWeight,indicator_of_mem h,indicator_of_mem h,fullIntegrand]
        ring
      · rw [goodIntegrand,cutWeight,indicator_of_notMem h,indicator_of_notMem h,mul_zero]
    have h2 (y' : ℝ) : densityIntegrand (goodDensity A ε p) G (x,(k,y')) =
        star (G x)*(goodDensity A ε p x (k,y')*G (k,y')) := by unfold densityIntegrand; ring
    simp_rw [h1,h2,integral_const_mul]
    rw [coarea_good A ε p G hA hG a b M N hε hM hbA hbG
      (fun x y hn => ⟨(hs x y hn).1.2,(hs x y hn).2.2⟩)])

set_option maxHeartbeats 2000000 in
theorem density_form_bound (K : X→X→ℂ) (G : X→ℂ)
    (hK : Measurable (Function.uncurry K)) (hG : Measurable G)
    (R a b L N : ℝ) (hR : 0≤R) (hL : 0≤L)
    (hbK : ∀ x y, ‖K x y‖≤L) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, K x y≠0 → x∈rect R a b ∧ y∈rect R a b)
    (hsG : ∀ x ∉ rect R a b, G x=0) :
    ‖∫ s : X×X, densityIntegrand K G s‖ ≤ (volume : Measure X).real (rect R a b)*L*energy G := by
  let S := rect R a b
  let w : X×X→ℝ := (S×ˢ S).indicator (fun _ => L)
  let g (s : X×X) := ‖G s.1‖
  let h (s : X×X) := ‖G s.2‖
  have hSm := rect_measurable R a b
  have hSf := rect_finite R a b hR
  have hW : Measurable w := measurable_const.indicator (hSm.prod hSm)
  have hW0 (s : X×X) : 0≤w s := by unfold w; by_cases hh : s∈S×ˢ S <;> simp [hh,hL]
  have hWb (s : X×X) : w s≤L := by unfold w; by_cases hh : s∈S×ˢ S <;> simp [hh,hL]
  have hiw : Integrable (fun s : X×X => w s*g s^2) volume := by
    have hFin : (volume : Measure (X×X)) (S×ˢ S)≠∞ := by
      rw [Measure.volume_eq_prod,Measure.prod_prod]
      exact ENNReal.mul_ne_top hSf hSf
    apply bounded_supported_integrable (hSm.prod hSm) hFin
      (hW.mul ((hG.comp measurable_fst).norm.pow_const 2)).stronglyMeasurable (L*N^2)
    · intro s
      change ‖w s*g s^2‖ ≤ L*N^2
      rw [Real.norm_of_nonneg (mul_nonneg (hW0 _) (sq_nonneg _))]
      exact mul_le_mul (hWb _) (pow_le_pow_left₀ (norm_nonneg _) (hbG _) _) (sq_nonneg _) hL
    · intro s hss
      change w s*g s^2=0
      dsimp only [w]
      rw [indicator_of_notMem hss,zero_mul]
  have hmajor (s : X×X) : ‖densityIntegrand K G s‖ ≤ w s*(g s*h s) := by
    rw [densityIntegrand,norm_mul,norm_mul,norm_star]
    by_cases hh : s∈S×ˢ S
    · dsimp only [w]
      rw [indicator_of_mem hh]
      change ‖G s.1‖*‖K s.1 s.2‖*‖G s.2‖ ≤ L*(‖G s.1‖*‖G s.2‖)
      rw [show ‖G s.1‖*‖K s.1 s.2‖*‖G s.2‖ = ‖K s.1 s.2‖*(‖G s.1‖*‖G s.2‖) by ring]
      exact mul_le_mul_of_nonneg_right (hbK _ _) (by positivity)
    · have hz : K s.1 s.2=0 := by by_contra hn; exact hh (hs _ _ hn)
      rw [hz,norm_zero,mul_zero,zero_mul]
      exact mul_nonneg (hW0 _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsym : (fun s => w s*g s^2) ∘ (MeasurableEquiv.prodComm : X×X ≃ᵐ X×X) =
      fun s => w s*h s^2 := by
    funext s
    change w s.swap*‖G s.2‖^2 = w s*‖G s.2‖^2
    have hh : s.swap∈S×ˢ S ↔ s∈S×ˢ S := by simp [and_comm]
    by_cases hin : s∈S×ˢ S
    · dsimp only [w]
      rw [indicator_of_mem (hh.mpr hin),indicator_of_mem hin]
    · dsimp only [w]
      rw [indicator_of_notMem (mt hh.mp hin),indicator_of_notMem hin]
  refine (symmetric_form_bound MeasurableEquiv.prodComm Measure.measurePreserving_swap _ w g h
    (densityIntegrand_measurable K G hK hG).stronglyMeasurable hW0 hmajor hsym hiw).trans ?_
  refine budget_by_rows (fun x y => w (x,y)) (fun x => ‖G x‖) _ hiw
    (formEnergy_integrable G R a b N hR hG hbG hsG) ?_
  intro x
  by_cases h : x∈S
  · have hrow (y : X) : w (x,y) = S.indicator (fun _ => L) y := by
      unfold w
      by_cases hy : y∈S
      · rw [indicator_of_mem (show (x,y)∈S×ˢ S from ⟨h,hy⟩),indicator_of_mem hy]
      · rw [indicator_of_notMem (show (x,y)∉S×ˢ S from fun h => hy h.2),indicator_of_notMem hy]
    simp_rw [hrow]
    rw [integral_indicator hSm,setIntegral_const,smul_eq_mul]
  · have hh (y : X) : w (x,y)=0 := indicator_of_notMem (show (x,y)∉S×ˢ S from fun hh => h hh.1) _
    simp_rw [hh,integral_zero]
    exact mul_nonneg ENNReal.toReal_nonneg hL

set_option maxHeartbeats 2000000 in
theorem actual_adjoint_energy_from_density (A : X→X→ℂ) (G : X→ℂ)
    (R a b P η ε M N L : ℝ) (p : Vec)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (hR : 0<R) (hP : 0<P) (hη : 0<η) (hε : 0<ε) (hM : 0≤M) (hL : 0≤L)
    (hp : ‖p‖≤P) (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hK : ∀ x y, ‖goodDensity A ε p x y‖≤L)
    (hs : ∀ x y, A x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|)
    (hsG : ∀ x ∉ rect R a b, G x=0) :
    energy (adjoint A G) ≤
      (badBudget R P η ε M + (volume : Measure X).real (rect R a b)*L)*energy G := by
  have hs' (x y : X) (hn : A x y≠0) : x∈rect R a b ∧ y∈rect R a b :=
    ⟨(hs x y hn).1,(hs x y hn).2.1⟩
  have hi := fullIntegrand_integrable A G hA hG R a b M N hR.le hM hbA hbG hs'
  have hb : Integrable (badIntegrand A G R ε p) volume := hi.indicator (badSet_measurable R ε p)
  have hg : Integrable (goodIntegrand A G ε p) volume := hi.indicator (goodCut_measurable ε p)
  have hsplit : (∫ r : Row, fullIntegrand A G r) =
      (∫ r : Row, badIntegrand A G R ε p r)+(∫ r : Row, goodIntegrand A G ε p r) := by
    rw [← integral_add hb hg]
    exact integral_congr_ae (Filter.Eventually.of_forall (cut_sum A G R a b ε p hs'))
  have hEg : 0≤energy (adjoint A G) := integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ = ‖(energy (adjoint A G) : ℂ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg hEg]
    _ = ‖(∫ r : Row, badIntegrand A G R ε p r) +
          (∫ z : X×X, densityIntegrand (goodDensity A ε p) G z)‖ := by
      rw [actual_ttstar_form A G hA hG R a b M N hR.le hM hbA hbG hs',hsplit,
        good_form_eq_density A G R a b ε M N L p hA hG hR.le hM hε hL hbA hbG hK hs']
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (bad_form_bound A G R a b P η ε M N p hA hG hR hP hη hε hM hp hbA hbG hs hsG)
        (density_form_bound _ G (goodDensity_measurable A ε p hA) hG R a b L N hR.le hL hK hbG
          (goodDensity_support A ε p (rect R a b) (fun x y hn => (hs x y hn).1)) hsG)





end
end SmoothPred.M1FormClosure

end


section
namespace SmoothPred.M1ForwardNorm

open MeasureTheory Set SmoothPred.M1Energy SmoothPred.M1Operator SmoothPred.M1Fibre SmoothPred.M1BadForm SmoothPred.M1BadTubes
open scoped ENNReal

noncomputable section

theorem energy_nonneg (F : X→ℂ) : 0≤energy F :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem pairing_self (F : X→ℂ) :
    (∫ x : X, star (F x)*F x) = (energy F : ℂ) := by
  rw [energy,← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change star (F x)*F x = ((‖F x‖^2 : ℝ):ℂ)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    rfl)

theorem pairing_cauchy (F G : X→ℂ)
    (hF : Measurable F) (hG : Measurable G)
    (hFi : Integrable (fun x => ‖F x‖^2) volume) (hGi : Integrable (fun x => ‖G x‖^2) volume) :
    ‖∫ x : X, star (F x)*G x‖ ≤ Real.sqrt (energy F)*Real.sqrt (energy G) := by
  have hF2 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr hFi
  have hG2 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mpr hGi
  have hFc : MemLp F (ENNReal.ofReal (2:ℝ)) volume := by simpa using hF2
  have hGc : MemLp G (ENNReal.ofReal (2:ℝ)) volume := by simpa using hG2
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hFc hGc
  have hp (x : ℂ) : ‖x‖ ^ (2:ℝ) = ‖x‖^2 := by
    exact Real.rpow_natCast _ 2
  simp only [hp] at hh
  calc
    _ ≤ ∫ x : X, ‖star (F x)*G x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : X, ‖F x‖ * ‖G x‖ := by simp_rw [norm_mul,norm_star]
    _ ≤ _ := by
      unfold energy
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
      exact hh



theorem forward_energy_from_adjoint (A : X→X→ℂ) (F : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hF : Measurable F)
    (R a b M N B : ℝ) (hR : 0≤R) (hM : 0≤M) (hB : 0≤B)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbF : ∀ x, ‖F x‖≤N)
    (hs : ∀ x y, A x y≠0 → x∈rect R a b ∧ y∈rect R a b)
    (hsF : ∀ x ∉ rect R a b, F x=0)
    (hAdj : ∀ (G : X→ℂ) (N_G : ℝ), Measurable G → (∀ x, ‖G x‖≤N_G) →
      (∀ x ∉ rect R a b, G x=0) → energy (adjoint A G) ≤ B*energy G) :
    energy (forward A F) ≤ B*energy F := by
  let G := forward A F
  let N_G := (volume : Measure Vec).real (box R)*(M*N)
  let N_A := (volume : Measure Vec).real (box R)*(M*N_G)
  have hN : 0≤N := (norm_nonneg _).trans (hbF (0,0))
  have hG := forward_measurable A F hA hF
  have hbG : ∀ x, ‖G x‖≤N_G :=
    forward_bounded A F hA hF R M N hR hM hbA hbF (fun x y hn => (hs x y hn).2.1)
  have hsG := forward_support A F (rect R a b) (fun x y hn => (hs x y hn).1)
  have hAG := adjoint_measurable A G hA hG
  have hbAG : ∀ x, ‖adjoint A G x‖≤N_A :=
    adjoint_bounded A G hA hG R M N_G hR hM hbA hbG (fun x y hn => (hs x y hn).1.1)
  have hsAG := adjoint_support A G (rect R a b) (fun x y hn => (hs x y hn).2)
  have hFi := formEnergy_integrable F R a b N hR hF hbF hsF
  have hAGi := formEnergy_integrable (adjoint A G) R a b N_A hR hAG hbAG hsAG
  have hForm := hAdj G N_G hG hbG hsG
  have hD := actual_duality A F G hA hF hG R a b M N N_G hR hM hN hbA hbF hbG hs
  change (∫ x : X, star (G x)*G x) = ∫ y : X, star (adjoint A G y)*F y at hD
  rw [pairing_self] at hD
  have hC : energy G ≤ Real.sqrt (energy (adjoint A G))*Real.sqrt (energy F) := by
    have hh := pairing_cauchy (adjoint A G) F hAG hF hAGi hFi
    rw [← hD,Complex.norm_real,Real.norm_of_nonneg (energy_nonneg G)] at hh
    exact hh
  have hC₂ : (energy G)^2 ≤ (energy (adjoint A G)) * energy F := by
    have ht := pow_le_pow_left₀ (energy_nonneg G) hC 2
    rw [mul_pow,Real.sq_sqrt (energy_nonneg (adjoint A G)),Real.sq_sqrt (energy_nonneg F)] at ht
    exact ht
  have hC₃ := hC₂.trans (mul_le_mul_of_nonneg_right hForm (energy_nonneg F))
  change energy G≤_
  by_cases h0 : energy G=0
  · rw [h0]
    exact mul_nonneg hB (energy_nonneg F)
  · exact le_of_mul_le_mul_left (show energy G*energy G ≤ energy G*(B*energy F) by nlinarith only [hC₃])
      (lt_of_le_of_ne (energy_nonneg G) (Ne.symm h0))


end
end SmoothPred.M1ForwardNorm

end


section
namespace SmoothPred.M1FibreOscillation

open MeasureTheory Set intervalIntegral SmoothPred.M1Fibre SmoothPred.M1Oscillation
  SmoothPred.M2DetBridge

noncomputable section

def angularPhase (h k p : Vec) (y y' τ z : ℝ) : ℝ :=
  (2*Real.pi)*phase h k p y y' τ z

private theorem angular_normal (h k p : Vec) (y y' τ z : ℝ) (hz : z ≠ 0) :
    angularPhase h k p y y' τ z =
      normalPhase ((2*Real.pi)*phaseLinear h k p y y' τ)
        ((2*Real.pi)*phaseConstant h k p y y' τ)
        ((2*Real.pi)*phaseInverse h k p y y' τ) z := by
  unfold angularPhase normalPhase
  rw [phase_normal_form h k p y y' τ z hz]
  ring



theorem good_fibre_integral_bound (h k p : Vec) (y y' τ a b ε B Z M V : ℝ)
    (ha : 0<a) (hab : a≤b) (hZ : b≤Z) (hτ : τ≠0)
    (hΔ : det h k≠0) (hB : |det h k|≤ B)
    (hε : 0<ε) (h₁ : ε^2 ≤ |dot p k*y-dot p h*y'|) (h₂ : ε ≤ |dot p h-dot p k|)
    (f f' : ℝ → ℂ) (hM : 0≤M) (hV0 : 0≤V)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hfc : ContinuousOn f' (Icc a b)) (hF : ∀ z ∈ Icc a b, ‖f z‖≤M)
    (hV : (∫ z in a..b, ‖f' z‖)≤V) :
    ‖∫ z in a..b, f z*osc (angularPhase h k p y y' τ z)‖ / |det h k| ≤
      (10*M+2*V)/Real.sqrt ((2*Real.pi)*(2*|τ| * ε^3/(B*Z^3))) / |det h k| := by
  let A := (2*Real.pi)*phaseLinear h k p y y' τ
  let C := (2*Real.pi)*phaseInverse h k p y y' τ
  let E := (2*Real.pi)*phaseConstant h k p y y' τ
  let Lam := (2*Real.pi)*(2*|τ| * ε^3/(B*Z^3))
  have hZ0 : 0<Z := ha.trans_le (hab.trans hZ)
  have hB0 : 0<B := (abs_pos.mpr hΔ).trans_le hB
  have hT0 : 0 < |τ| := abs_pos.mpr hτ
  have hLam : 0<Lam := by unfold Lam; positivity
  have hlower (z : ℝ) (hz : z ∈ Icc a b) : Lam ≤ |normalSecond C z| := by
    have hz0 : 0<z := ha.trans_le hz.1
    have hh := phase_second_lower h k p y y' τ z ε B Z hz0 (hz.2.trans hZ) hΔ hB hε.le h₁ h₂
    rw [phase_second_on_positive h k p y y' τ z hz0] at hh
    have he : normalSecond C z = (2*Real.pi)*normalSecond (phaseInverse h k p y y' τ) z := by
      unfold C normalSecond
      ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hsgn : (∀ z ∈ Icc a b, Lam ≤ normalSecond C z) ∨
      (∀ z ∈ Icc a b, normalSecond C z ≤ -Lam) := by
    by_cases hC : 0≤C
    · left
      intro z hz
      have hs : 0≤normalSecond C z := by
        unfold normalSecond
        exact div_nonneg (mul_nonneg (by norm_num) hC) (pow_nonneg (ha.trans_le hz.1).le _)
      simpa only [abs_of_nonneg hs] using hlower z hz
    · right
      intro z hz
      have hs : normalSecond C z ≤ 0 := by
        unfold normalSecond
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (le_of_not_ge hC)) (pow_nonneg (ha.trans_le hz.1).le _)
      have hh := hlower z hz
      rw [abs_of_nonpos hs] at hh
      linarith
  have hCon : ContinuousOn (normalSecond C) (Icc a b) := by
    unfold normalSecond
    have hp : ContinuousOn (fun z : ℝ => z^3) (Icc a b) := (continuous_id.pow 3).continuousOn
    exact continuousOn_const.div hp (fun z hz => pow_ne_zero 3 (ha.trans_le hz.1).ne')
  have hbound := second_derivative_test hab hM hV0 hLam f f'
    (normalPhase A E C) (normalDeriv A C) (normalSecond C)
    hf
    (fun z hz => normalPhase_hasDeriv A E C z (ha.trans_le hz.1).ne')
    (fun z hz => normalDeriv_hasDeriv A C z (ha.trans_le hz.1).ne')
    hfc hCon hF hV hsgn
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have hEq : (∫ z in a..b, f z*osc (angularPhase h k p y y' τ z)) =
      ∫ z in a..b, f z*osc (normalPhase A E C z) := by
    apply integral_congr
    rw [uIcc_of_le hab]
    intro z hz
    simp only [angular_normal h k p y y' τ z (ha.trans_le hz.1).ne',A,E,C]
  rw [hEq]
  exact hbound

theorem good_fibre_scaled_bound (h k p : Vec) (y y' τ a b ε B Z M V : ℝ)
    (ha : 0<a) (hab : a≤b) (hZ : b≤Z) (hτ : τ≠0)
    (hΔ : 0<ε) (hΔ' : ε≤ |det h k|) (hB : |det h k|≤ B) (hε : ε≤1)
    (h₁ : ε^2 ≤ |dot p k*y-dot p h*y'|) (h₂ : ε ≤ |dot p h-dot p k|)
    (f f' : ℝ → ℂ) (hM : 0≤M) (hV0 : 0≤V)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hfc : ContinuousOn f' (Icc a b)) (hF : ∀ z ∈ Icc a b, ‖f z‖≤M)
    (hV : (∫ z in a..b, ‖f' z‖)≤V/ε) :
    ‖∫ z in a..b, f z*osc (angularPhase h k p y y' τ z)‖ / |det h k| ≤
      (10*M+2*V)/(ε^2 * Real.sqrt ((2*Real.pi)*(2*|τ| * ε^3/(B*Z^3)))) := by
  let Lam := (2*Real.pi)*(2*|τ| * ε^3/(B*Z^3))
  have hτp : 0 < |τ| := abs_pos.mpr hτ
  have hZp : 0<Z := ha.trans_le (hab.trans hZ)
  have hDp : 0 < |det h k| := hΔ.trans_le hΔ'
  have hBp : 0<B := hDp.trans_le hB
  have hLam : 0<Lam := by unfold Lam; positivity
  have hS : 0 < Real.sqrt Lam := Real.sqrt_pos.mpr hLam
  have hzero := abs_pos.mp hDp
  have he := good_fibre_integral_bound h k p y y' τ a b ε B Z M (V/ε)
    ha hab hZ hτ hzero hB hΔ h₁ h₂ f f' hM (div_nonneg hV0 hΔ.le) hf hfc hF hV
  have hM' : M ≤ M/ε :=
    (le_div_iff₀ hΔ).mpr (by simpa using mul_le_mul_of_nonneg_left hε hM)
  calc
    _ ≤ (10*M+2*(V/ε))/Real.sqrt Lam/|det h k| := he
    _ ≤ (10*M+2*(V/ε))/Real.sqrt Lam/ε :=
      div_le_div_of_nonneg_left (show 0≤(10*M+2*(V/ε))/Real.sqrt Lam by positivity) hΔ hΔ'
    _ ≤ (10*(M/ε)+2*(V/ε))/Real.sqrt Lam/ε := by
      have h10 : (10 : ℝ)*M ≤ 10*(M/ε) := mul_le_mul_of_nonneg_left hM' (by norm_num)
      have hh : 10*M+2*(V/ε) ≤ 10*(M/ε)+2*(V/ε) := add_le_add h10 le_rfl
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hS.le) hΔ.le
    _ = _ := by
      change (10*(M/ε)+2*(V/ε))/Real.sqrt Lam/ε = (10*M+2*V)/(ε^2*Real.sqrt Lam)
      field_simp [hΔ.ne',hS.ne']



end
end SmoothPred.M1FibreOscillation

end


section
namespace SmoothPred.M1Amplitude

open MeasureTheory Set intervalIntegral SmoothPred.M1Fibre SmoothPred.M2DetBridge

noncomputable section

abbrev Chart := Vec × ℝ

def chart (h k : Vec) (y y' z : ℝ) : Chart := (fibre h k y y' z,z)

def velocity (h k : Vec) : Chart :=
  (((h.1-k.1)/det h k,(h.2-k.2)/det h k),1)

theorem chart_hasDeriv (h k : Vec) (y y' z : ℝ) :
    HasDerivAt (chart h k y y') (velocity h k) z := by
  let C₁ := ((fibre h k y y' 0).1)
  let C₂ := ((fibre h k y y' 0).2)
  have h₁ : HasDerivAt (fun x : ℝ => (velocity h k).1.1*x+C₁) (velocity h k).1.1 z := by
    simpa only [mul_one,id_eq] using (((hasDerivAt_id z).const_mul ((velocity h k).1.1)).add_const C₁)
  have h₂ : HasDerivAt (fun x : ℝ => (velocity h k).1.2*x+C₂) (velocity h k).1.2 z := by
    simpa only [mul_one,id_eq] using (((hasDerivAt_id z).const_mul ((velocity h k).1.2)).add_const C₂)
  refine ((h₁.prodMk h₂).prodMk (hasDerivAt_id z)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall (fun x => by
    apply Prod.ext
    · apply Prod.ext <;> simp only [chart,velocity,C₁,C₂,fibre,lin,div_eq_mul_inv,sub_zero] <;> ring
    · rfl)

theorem velocity_norm (h k : Vec) (R ε : ℝ) (hR : 0≤R)
    (hh : ‖h‖≤R) (hk : ‖k‖≤R) (hε : 0<ε) (he : ε≤1) (hΔ : ε≤ |det h k|) :
    ‖velocity h k‖ ≤ (1+2*R)/ε := by
  rw [Prod.norm_def] at hh hk
  have hcoord (u v : ℝ) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      |(u-v)/det h k| ≤ (1+2*R)/ε := by
    rw [abs_div]
    have hn : |u-v|≤ 2*R := by
      apply (abs_sub_le u 0 v).trans
      rw [sub_zero,zero_sub,abs_neg,← Real.norm_eq_abs,← Real.norm_eq_abs]
      linarith
    calc
      _ ≤ |u-v|/ε := div_le_div_of_nonneg_left (abs_nonneg _) hε hΔ
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le
  unfold velocity
  rw [Prod.norm_def,Prod.norm_def]
  apply max_le
  · apply max_le
    · simpa only [Real.norm_eq_abs] using hcoord h.1 k.1 (le_max_left .. |>.trans hh)
        (le_max_left .. |>.trans hk)
    · simpa only [Real.norm_eq_abs] using hcoord h.2 k.2 (le_max_right .. |>.trans hh)
        (le_max_right .. |>.trans hk)
  · simp only [norm_one]
    exact (le_div_iff₀ hε).mpr (by linarith)

def amp (h k : Vec) (y y' : ℝ) (w v : Chart → ℂ) (z : ℝ) : ℂ :=
  w (chart h k y y' z)*star (v (chart h k y y' z))

def ampDeriv (h k : Vec) (y y' : ℝ) (w v : Chart → ℂ)
    (W V : ℝ → Chart →L[ℝ] ℂ) (z : ℝ) : ℂ :=
  (W z (velocity h k))*star (v (chart h k y y' z)) +
    w (chart h k y y' z)*star (V z (velocity h k))




theorem chart_amplitude_variation (h k : Vec) (y y' a b R ε M C Z : ℝ)
    (hab : a≤b) (hZ : b-a≤Z) (hR : 0≤R) (hM : 0≤M) (hC : 0≤C)
    (hh : ‖h‖≤R) (hk : ‖k‖≤R) (hε : 0<ε) (he : ε≤1) (hΔ : ε≤ |det h k|)
    (w v : Chart → ℂ) (W V : ℝ → Chart →L[ℝ] ℂ)
    (hw : ∀ z ∈ Icc a b, HasFDerivAt w (W z) (chart h k y y' z))
    (hv : ∀ z ∈ Icc a b, HasFDerivAt v (V z) (chart h k y y' z))
    (hW : ContinuousOn W (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hww : ∀ z ∈ Icc a b, ‖w (chart h k y y' z)‖≤M ∧ ‖v (chart h k y y' z)‖≤M)
    (hWV : ∀ z ∈ Icc a b, ‖W z‖≤C ∧ ‖V z‖≤C) :
    (∀ z ∈ Icc a b, HasDerivAt (amp h k y y' w v) (ampDeriv h k y y' w v W V z) z) ∧
    ContinuousOn (ampDeriv h k y y' w v W V) (Icc a b) ∧
    (∀ z ∈ Icc a b, ‖amp h k y y' w v z‖≤M^2) ∧
    (∫ z in a..b, ‖ampDeriv h k y y' w v W V z‖) ≤ 2*M*C*(1+2*R)*Z/ε := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL (x : ℂ) : L x = star x := rfl
  have hwc (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivAt (fun z => w (chart h k y y' z)) (W z (velocity h k)) z :=
    (hw z hz).comp_hasDerivAt z (chart_hasDeriv h k y y' z)
  have hvc (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivAt (fun z => L (v (chart h k y y' z))) (L (V z (velocity h k))) z := by
    have ht := (hv z hz).comp_hasDerivAt z (chart_hasDeriv h k y y' z)
    simpa only [zero_apply,zero_add,Function.comp_apply] using (hasDerivAt_const z L).clm_apply ht
  have hd (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivAt (amp h k y y' w v) (ampDeriv h k y y' w v W V z) z := by
    exact (hwc z hz).mul (hvc z hz)
  have hwcont : ContinuousOn (fun z => w (chart h k y y' z)) (Icc a b) :=
    fun z hz => (hwc z hz).continuousAt.continuousWithinAt
  have hvcont : ContinuousOn (fun z => L (v (chart h k y y' z))) (Icc a b) :=
    fun z hz => (hvc z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (ampDeriv h k y y' w v W V) (Icc a b) :=
    ((hW.clm_apply continuousOn_const).mul hvcont).add
      (hwcont.mul (L.continuous.comp_continuousOn (hV.clm_apply continuousOn_const)))
  refine ⟨hd,hcont,?_,?_⟩
  · intro z hz
    unfold amp
    rw [norm_mul,norm_star,pow_two]
    exact mul_le_mul (hww z hz).1 (hww z hz).2 (norm_nonneg _) hM
  · have hvel := velocity_norm h k R ε hR hh hk hε he hΔ
    let A := C*((1+2*R)/ε)
    have hnorm (z : ℝ) (hz : z ∈ Icc a b) :
        ‖ampDeriv h k y y' w v W V z‖ ≤ 2*M*A := by
      have hW' : ‖W z (velocity h k)‖ ≤ A :=
        ((W z).le_opNorm _).trans (mul_le_mul (hWV z hz).1 hvel (norm_nonneg _) hC)
      have hV' : ‖V z (velocity h k)‖ ≤ A :=
        ((V z).le_opNorm _).trans (mul_le_mul (hWV z hz).2 hvel (norm_nonneg _) hC)
      unfold ampDeriv
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,norm_star,norm_star]
      exact (add_le_add (mul_le_mul hW' (hww z hz).2 (norm_nonneg _) (by positivity))
        (mul_le_mul (hww z hz).1 hV' (norm_nonneg _) hM)).trans_eq (by ring)
    have hi : IntervalIntegrable (fun z => ‖ampDeriv h k y y' w v W V z‖) volume a b :=
      (show ContinuousOn _ (uIcc a b) by rw [uIcc_of_le hab]; exact hcont.norm).intervalIntegrable
    calc
      _ ≤ ∫ _ in a..b, 2*M*A :=
        intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hnorm
      _ = (2*M*A)*(b-a) := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
      _ ≤ (2*M*A)*Z := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = _ := by unfold A; ring




theorem weighted_good_fibre_size (h k p : Vec) (y y' τ a b R ε M C B Z : ℝ)
    (ha : 0<a) (hab : a≤b) (hZ : b≤Z) (hτ : τ≠0)
    (hR : 0≤R) (hM : 0≤M) (hC : 0≤C)
    (hh : ‖h‖≤R) (hk : ‖k‖≤R) (hε : 0<ε) (he : ε≤1)
    (hΔ : ε≤ |det h k|) (hB : |det h k|≤ B)
    (h₁ : ε^2 ≤ |dot p k*y-dot p h*y'|) (h₂ : ε ≤ |dot p h-dot p k|)
    (w v : Chart → ℂ) (W V : ℝ → Chart →L[ℝ] ℂ)
    (hw : ∀ z ∈ Icc a b, HasFDerivAt w (W z) (chart h k y y' z))
    (hv : ∀ z ∈ Icc a b, HasFDerivAt v (V z) (chart h k y y' z))
    (hW : ContinuousOn W (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hww : ∀ z ∈ Icc a b, ‖w (chart h k y y' z)‖≤M ∧ ‖v (chart h k y y' z)‖≤M)
    (hWV : ∀ z ∈ Icc a b, ‖W z‖≤C ∧ ‖V z‖≤C) :
    ‖∫ z in a..b, amp h k y y' w v z *
        M1Oscillation.osc (M1FibreOscillation.angularPhase h k p y y' τ z)‖ / |det h k| ≤
      (10*M^2+2*(2*M*C*(1+2*R)*Z)) /
        (ε^2 * Real.sqrt ((2*Real.pi)*(2*|τ| * ε^3/(B*Z^3)))) := by
  have hZ' : b-a ≤ Z := by linarith
  obtain ⟨hd,hcont,hF,hTV⟩ := chart_amplitude_variation h k y y' a b R ε M C Z
    hab hZ' hR hM hC hh hk hε he hΔ w v W V hw hv hW hV hww hWV
  have hZ0 : 0≤Z := (ha.trans_le (hab.trans hZ)).le
  exact M1FibreOscillation.good_fibre_scaled_bound h k p y y' τ a b ε B Z (M^2)
    (2*M*C*(1+2*R)*Z) ha hab hZ hτ hε hΔ hB he h₁ h₂ _ _ (sq_nonneg _)
    (by positivity) hd hcont hF hTV



end
end SmoothPred.M1Amplitude

end

import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Weights

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

/- The logarithm construction follows GrhGoldbachExceptionDensity by
   subfish-zhou (Apache-2.0). Recenter before the derivative estimate. -/
open Metric Complex

theorem double_disk (f : ℂ → ℂ) {M : ℝ} (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball 0 (3 / 4)))
    (hn : ∀ z ∈ ball (0 : ℂ) (3 / 4), f z ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖f z‖ ≤ ‖f 0‖ * Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖logDeriv f z‖ ≤ 45 * M := by
  have h0 : (0 : ℂ) ∈ ball 0 (3 / 4) := mem_ball_self (by norm_num)
  have hh : DifferentiableOn ℂ (logDeriv f) (ball 0 (3 / 4)) :=
    (hf.deriv isOpen_ball).div hf hn
  obtain ⟨g, hg₀, hg⟩ := hh.isExactOn_ball.with_val_at (0 : ℂ) 0
  have hgd : DifferentiableOn ℂ g (ball 0 (3 / 4)) :=
    fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  have heg : DifferentiableOn ℂ (fun x => Complex.exp (g x)) (ball 0 (3 / 4)) :=
    fun x hx => (hg x hx).cexp.differentiableAt.differentiableWithinAt
  have hrel := (logDeriv_eqOn_iff hf heg isOpen_ball (convex_ball _ _).isPreconnected
    (fun x _ => Complex.exp_ne_zero (g x)) hn).mp
  obtain ⟨k, hk, hfac⟩ := hrel (by
    intro x hx
    rw [logDeriv_apply (fun x => Complex.exp (g x)), (hg x hx).cexp.deriv]
    field_simp)
  have hk₀ : f 0 = k := by simpa [hg₀] using hfac h0
  have hre (w : ℂ) (hw : w ∈ ball 0 (3 / 4)) : (g w).re ≤ M := by
    apply Real.exp_le_exp.mp
    have heq : f w = f 0 * Complex.exp (g w) := by simpa [hk₀] using hfac hw
    have h := hbound w hw
    rw [heq, norm_mul, Complex.norm_exp] at h
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn 0 h0))).mp h
  have hzb : z ∈ ball (0 : ℂ) (3/4) := mem_ball_zero_iff.mpr (by linarith)
  have hgc : ‖g z‖ ≤ 4*M := by
    apply (borelCaratheodory_zero hM hgd (fun w hw => hre w hw) (by norm_num) hzb hg₀).trans
    apply (div_le_iff₀ (by linarith : 0 < 3/4-‖z‖)).mpr
    linarith only [mul_le_mul_of_nonneg_left hz hM.le]
  let k (w : ℂ) := g (z+w)-g z
  have hsub (w : ℂ) (hw : w ∈ ball (0:ℂ) (1/4)) : z+w ∈ ball (0:ℂ) (3/4) := by
    rw [mem_ball_zero_iff] at hw ⊢
    linarith [norm_add_le z w]
  have hkd (w : ℂ) (hw : w ∈ ball (0:ℂ) (1/4)) : HasDerivAt k (logDeriv f (z+w)) w := by
    simpa [k,Function.comp_def] using ((hg _ (hsub w hw)).comp w
      ((hasDerivAt_id' w).const_add z)).sub_const (g z)
  have hd : DifferentiableOn ℂ k (ball (0:ℂ) (1/4)) :=
    fun w hw => (hkd w hw).differentiableAt.differentiableWithinAt
  have hkr (w : ℂ) (hw : w ∈ ball (0:ℂ) (1/4)) : (k w).re ≤ 5*M := by
    simp only [k,sub_re]
    linarith [hre _ (hsub w hw),neg_le_abs (g z).re,abs_re_le_norm (g z)]
  have hC : ∀ w ∈ sphere (0:ℂ) (1/40), ‖k w‖ ≤ 45*M*(1/40) := by
    intro w hw
    have hw' : ‖w‖ = 1/40 := by simpa [mem_sphere] using hw
    have hi : w ∈ ball (0:ℂ) (1/4) := mem_ball_zero_iff.mpr (by linarith)
    apply (borelCaratheodory_zero (by positivity : 0 < 5*M) hd (fun w hw => hkr w hw)
      (by norm_num) hi (by simp [k])).trans
    rw [hw',div_le_iff₀ (by norm_num : (0:ℝ) < 1/4-1/40)]
    linarith
  have he := (hkd 0 (mem_ball_self (by norm_num))).deriv
  rw [add_zero] at he
  rw [← he]
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/40)
    (hd.diffContOnCl_ball (closedBall_subset_ball (by norm_num))) hC).trans
  linarith
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Complex Metric GoldbachDensityProgression
open Conjectures.Goldbach.GmDirichletZeroCountAux

def logHeight (d : ℕ) (t : ℝ) := Real.log (4096*d*(2+|t|))

lemma height_ge (d : ℕ) [NeZero d] (t : ℝ) : 2 ≤ logHeight d t := by
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [logHeight,Real.le_log_iff_exp_le (by positivity),show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (abs_nonneg t)]

lemma right_nz {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ}
    (hs : 1/2 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) : χ.LFunction s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h₁|h₁
  · intro hz
    linarith [Multiplicity.zeros_checked d χ s (by linarith) h₁ hz]
  exact χ.LFunction_ne_zero_of_one_le_re h h₁

lemma disk_right {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (s : ℂ) (hs : s.re = 3/4) :
    ‖logDeriv χ.LFunction s‖ ≤ 47*logHeight d s.im := by
  let c := (5/4:ℂ) + (s.im:ℂ)*I
  let f := if χ = 1 then riemannZeta₁ else χ.LFunction
  let U := 2+|s.im|
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hu : 2 ≤ U := le_add_of_nonneg_right (abs_nonneg _)
  have hu' : 0 < U := by linarith
  have hc : c.re = 5/4 := by norm_num [c]
  have hci : c.im = s.im := by norm_num [c]
  have hz : ‖s-c‖ ≤ 1/2 := by
    rw [show s-c = (-1/2:ℂ) by apply Complex.ext <;> norm_num [hc,hci,hs]]
    norm_num
  have hr (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/4)) : 1/2 < (c+w).re := by
    rw [add_re,hc]
    linarith [mem_ball_zero_iff.mp hw,abs_re_le_norm w,neg_le_abs w.re]
  have h0 := height_ge d s.im
  have hn (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/4)) : f (c+w) ≠ 0 := by
    unfold f
    split
    · by_cases he : c+w = 1
      · simp [he,riemannZeta₁_one]
      intro ht
      have h := right_nz (1 : DirichletCharacter ℂ 1) (hr w hw) (Or.inr he)
      rw [DirichletCharacter.LFunction_modOne_eq,riemannZeta_eq_inv_sub_mul he,ht,mul_zero] at h
      exact h rfl
    next he => exact right_nz χ (hr w hw) (Or.inl he)
  have hdiff : Differentiable ℂ f := by
    unfold f
    split
    · exact differentiable_riemannZeta₁
    next h => exact χ.differentiable_LFunction h
  have hbound (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/4)) :
      ‖f (c+w)‖ ≤ ‖f (c+0)‖*Real.exp (logHeight d s.im) := by
    rw [add_zero,logHeight,Real.exp_log (by positivity)]
    have hc' : ‖c‖ ≤ 5/4 + |s.im| := by
      simpa [hc,hci,abs_of_pos (by norm_num : (0:ℝ) < 5/4)] using Complex.norm_le_abs_re_add_abs_im c
    have hw' : 1+‖c+w‖ ≤ 2*U := by
      unfold U
      linarith [norm_add_le c w,mem_ball_zero_iff.mp hw,abs_nonneg s.im]
    have hr' : 1/16 ≤ (c+w).re := by linarith [hr w hw]
    change _ ≤ _*(4096*d*U)
    unfold f
    split
    · have hc1 : c ≠ 1 := by intro e; rw [e,one_re] at hc; norm_num at hc
      have hrz : riemannZeta₁ c = (c-1) * riemannZeta c := by
        rw [riemannZeta_eq_inv_sub_mul hc1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hc1),one_mul]
      have hz0 : 1/4 ≤ ‖riemannZeta c‖ := by
        have he := DirichletBasics.LFunction_norm_lower_five_fourths_3426
          (1 : DirichletCharacter ℂ 1) s.im
        rw [DirichletCharacter.LFunction_modOne_eq] at he
        exact le_trans (by norm_num) he
      have hsub : U/9 ≤ ‖c-1‖ := by
        have h1 := abs_re_le_norm (c-1)
        have h2 := abs_im_le_norm (c-1)
        norm_num [hc,hci] at h1 h2
        unfold U
        linarith
      rw [hrz,norm_mul]
      apply (zeta_regular_norm_le_sixteenth _ hr').trans
      calc
        _ ≤ 17*(2*U)^2 := by gcongr
        _ ≤ (U/9*(1/4))*(4096*1*U) := by nlinarith [sq_nonneg U]
        _ ≤ _ := by gcongr
    next he =>
      have hl : 1/4 ≤ ‖χ.LFunction c‖ :=
        le_trans (by norm_num) (DirichletBasics.LFunction_norm_lower_five_fourths_3426 χ s.im)
      apply (nonprincipal_LFunction_norm_le_on_strip χ he _ (by linarith [hr w hw])).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right hl (by positivity))
      linarith only [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg d),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hu'.le,Nat.cast_nonneg (α:=ℝ) d]
  have h := double_disk (fun w => f (c+w)) (by linarith : 0 < logHeight d s.im)
    (by fun_prop) hn hbound hz
  simp only [logDeriv_apply,deriv_comp_const_add,add_sub_cancel] at h
  change ‖logDeriv f s‖ ≤ _ at h
  unfold f at h
  split at h
  · rename_i he
    rw [he,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at hprim
    have hde : d = 1 := by omega
    subst d
    have hne : s ≠ 1 := by intro e; rw [e,one_re] at hs; norm_num at hs
    have hnz := right_nz χ (by linarith : 1/2 < s.re) (Or.inr hne)
    rw [DirichletCharacter.LFunction_modOne_eq] at hnz ⊢
    rw [zeta_logDeriv_subtract_pole hne hnz]
    apply (norm_sub_le ..).trans
    rw [norm_inv]
    have ht : 1/4 ≤ ‖s-1‖ := by
      have hh := abs_re_le_norm (s-1)
      norm_num [hs] at hh
      exact hh
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/4) ht,
      one_div ‖s-1‖]
  linarith
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

/- Localized at a point of the open strip so the same calculation
   includes conductor one. Adapted from GmDirichletZeroCount,
   DirichletCountIdentity, Apache-2.0. -/
open Complex Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity
open GBLinnikWeilRightDecomp
variable {d : ℕ} [NeZero d]

lemma strip_factor (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 0 < s.re) :
    χ.completedLFunction s = χ.LFunction s * χ.gammaFactor s := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  rw [χ.LFunction_eq_completed_div_gammaFactor s (.inl hn),div_mul_cancel₀ _ (gamma_nonzero χ hs)]

lemma split_deriv (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s.re < 1) (hL : χ.LFunction s ≠ 0) :
    logDeriv χ.completedLFunction s = logDeriv χ.LFunction s + logDeriv χ.gammaFactor s := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have he : χ.completedLFunction =ᶠ[nhds s] fun z => χ.LFunction z * χ.gammaFactor z := by
    filter_upwards [ho.mem_nhds hs] with z hz
    exact strip_factor χ hz
  have hn : s ≠ 1 := by intro h; simp [h] at hs1
  rw [(logDeriv_congr_nhds he).eq_of_nhds]
  exact logDeriv_fun_mul s hL (gamma_nonzero χ hs)
    (χ.differentiableAt_LFunction s (.inl hn)) (gamma_differentiable χ hs)

lemma reflect_completed {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℂ} (hsr : s.re = 1/4)
    (hs : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) ≠ 0) :
    logDeriv (DirichletCharacter.completedLFunction χ) s =
      -(Real.log q : ℂ) - logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - s) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hfn : DirichletCharacter.completedLFunction χ = fun z : ℂ =>
      DirichletCharacter.rootNumber χ * (q : ℂ) ^ (1 / 2 - z) *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - z) := by
    ext z
    have hfe := hχ.completedLFunction_one_sub (1 - z)
    rw [sub_sub_cancel] at hfe
    rw [hfe, show (1 - z - 1 / 2 : ℂ) = 1 / 2 - z by ring]
    ring
  rw [hfn]
  have hpow_ne : (q : ℂ) ^ (1 / 2 - s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hpow_hd : HasDerivAt (fun z : ℂ => DirichletCharacter.rootNumber χ * (q : ℂ) ^ (1 / 2 - z))
      (DirichletCharacter.rootNumber χ * (-Complex.log (q : ℂ) * (q : ℂ) ^ (1 / 2 - s))) s := by
    have hd1 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) - z) (-1) s :=
      ((hasDerivAt_const s (1 / 2 : ℂ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hd := (hd1.const_cpow (Or.inl hq0)).const_mul (DirichletCharacter.rootNumber χ)
    exact hd.congr_deriv (by ring)
  have hc_ne : DirichletCharacter.rootNumber χ * (q : ℂ) ^ (1 / 2 - s) ≠ 0 :=
    mul_ne_zero (DirichletCharacter.rootNumber_ne_zero hχ) hpow_ne
  have hc2_hd : HasDerivAt (fun z : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - z))
      (deriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - s) * (-1)) s := by
    have hd1 := (DirichletCharacter.differentiableAt_completedLFunction χ⁻¹ (1-s)
      (Or.inl (by intro h; have := congrArg Complex.re h; norm_num [hsr] at this))
      (Or.inl (by intro h; have := congrArg Complex.re h; norm_num [hsr] at this))).hasDerivAt
    have hd2 : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) s :=
      ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact hd1.comp s hd2
  have h1 := logDeriv_fun_mul (f := fun z : ℂ => DirichletCharacter.rootNumber χ * (q : ℂ) ^ (1 / 2 - z))
    (g := fun z : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - z))
    s hc_ne hs hpow_hd.differentiableAt hc2_hd.differentiableAt
  have hlogq : Complex.log (q : ℂ) = (Real.log q : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg q)]
  have hterm1 : logDeriv (fun z : ℂ => DirichletCharacter.rootNumber χ * (q : ℂ) ^ (1 / 2 - z)) s =
      -(Real.log q : ℂ) := by
    rw [logDeriv_apply, hpow_hd.deriv, hlogq,
      mul_div_mul_left _ _ (DirichletCharacter.rootNumber_ne_zero hχ),
      mul_div_cancel_right₀ _ hpow_ne]
  have hterm2 : logDeriv (fun z : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - z)) s =
      -logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - s) := by
    rw [logDeriv_apply, hc2_hd.deriv, logDeriv_apply]
    ring
  rw [h1, hterm1, hterm2]
  ring

theorem reflect_line (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1/4) :
    logDeriv χ.LFunction s =
      -(Real.log d : ℂ) - logDeriv (DirichletCharacter.LFunction χ⁻¹) (1-s) -
        logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (1-s) - logDeriv χ.gammaFactor s := by
  have hr : (1-s).re = 3/4 := by simp [hs]; norm_num
  have hn : χ.LFunction s ≠ 0 := by
    intro hz
    linarith [Multiplicity.zeros_checked d χ s (by linarith) (by linarith) hz]
  have hn' : DirichletCharacter.LFunction χ⁻¹ (1-s) ≠ 0 := by
    apply right_nz _ (by linarith) (Or.inr ?_)
    intro h
    rw [h,one_re] at hr
    norm_num at hr
  have h := reflect_completed hp hs (by
    rw [strip_factor _ (by linarith : 0 < (1-s).re)]
    exact mul_ne_zero hn' (gamma_nonzero _ (by linarith)))
  rw [split_deriv χ (by linarith) (by linarith) hn,
    split_deriv _ (by linarith) (by linarith) hn'] at h
  linear_combination h
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Complex Filter Real
open Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.RSBounds.BacklundZeta23

lemma psi_term {z : ℂ} (hz : 0 < z.re) (h : ‖z‖ ≤ 2) (n : ℕ) :
    ‖1/((n:ℂ)+1)-1/(z+n+1)‖ ≤ 4/((n:ℝ)+1)-4/((n:ℝ)+1+1) := by
  have ha : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa using Complex.norm_real (n+1:ℝ) |>.trans (Real.norm_of_nonneg (by positivity))
  have hb : (n:ℝ)+1 ≤ ‖z+n+1‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [add_re,natCast_re,one_re]
    linarith
  have hn : (n:ℂ)+1 ≠ 0 := norm_pos_iff.mp (by rw [ha]; positivity)
  have hm : z+n+1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hb)
  rw [show 1/((n:ℂ)+1)-1/(z+n+1) = z/(((n:ℂ)+1)*(z+n+1)) by field_simp; ring,
    norm_div,norm_mul,ha]
  apply le_trans (b:=2/(((n:ℝ)+1)*((n:ℝ)+1)))
  · gcongr
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma psi_low {z : ℂ} (hz : 1/8 ≤ z.re) (h : ‖z‖ ≤ 2) : ‖Complex.digamma z‖ ≤ 13 := by
  have hp : 0 < z.re := by linarith
  have hs := DigammaSeries.hasSum_digamma_series hp
  have hu : ‖Complex.digamma z + (Real.eulerMascheroniConstant:ℂ) + 1/z‖ ≤ 4 := by
    apply le_of_tendsto hs.tendsto_sum_nat.norm
    filter_upwards with n
    apply (norm_sum_le_of_le _ (fun i _ => psi_term hp h i)).trans
    change (∑ i ∈ range n, (4/((i:ℝ)+1)-4/((i:ℝ)+1+1))) ≤ 4
    have ht := sum_range_sub' (fun i => 4/((i:ℝ)+1)) n
    simp only [Nat.cast_succ,Nat.cast_zero,zero_add,div_one] at ht
    rw [ht]
    exact sub_le_self _ (by positivity)
  have hc : ‖(Real.eulerMascheroniConstant:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,
      Real.eulerMascheroniConstant_lt_two_thirds]
  have hi : ‖1/z‖ ≤ 8 := by
    rw [norm_div,norm_one,div_le_iff₀ (hp.trans_le (Complex.re_le_norm z))]
    linarith [Complex.re_le_norm z]
  have he := norm_sub_le (Complex.digamma z + (Real.eulerMascheroniConstant:ℂ) + 1/z) (1/z)
  have hf := norm_sub_le (Complex.digamma z + (Real.eulerMascheroniConstant:ℂ)) (Real.eulerMascheroniConstant:ℂ)
  rw [add_sub_cancel_right] at he hf
  linarith only [he,hf,hu,hc,hi]

theorem psi_bound {z : ℂ} (hz : 1/8 ≤ z.re) (hu : z.re ≤ 1) :
    ‖Complex.digamma z‖ ≤ Real.log (2+|z.im|) + 20 := by
  have hl := Real.log_nonneg (by linarith [abs_nonneg z.im] : 1 ≤ 2+|z.im|)
  rcases le_total ‖z‖ 2 with h|h
  · linarith [psi_low hz h]
  have hw := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (by linarith : 0 < z.re)] at hw
  have ht : 1 ≤ |z.im| := by linarith
  have hs := StirlingVert.digamma_stirling (by linarith : 0 < z.re) (by linarith)
  have he : 3/z.im^2 ≤ 3 := by
    have h2 := pow_le_pow_left₀ (by norm_num) ht 2
    rw [sq_abs] at h2
    rw [div_le_iff₀ (by linarith : 0 < z.im^2)]
    linarith
  have hlog : ‖Complex.log z‖ ≤ Real.log (2+|z.im|)+4 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.log_re,abs_of_nonneg (Real.log_nonneg (by linarith)),Complex.log_im]
    exact add_le_add (Real.log_le_log (by linarith) (by linarith)) ((abs_arg_le_pi z).trans pi_lt_four.le)
  have hc : ‖(1/2:ℂ)/z‖ ≤ 1 := by
    rw [norm_div,div_le_iff₀ (by linarith)]
    norm_num
    linarith
  have heq : Complex.digamma z = (Complex.digamma z - Complex.log z + (1/2:ℂ)/z)
      - (1/2:ℂ)/z + Complex.log z := by ring
  rw [heq]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) le_rfl).trans
  linarith only [hs,he,hlog,hc]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Complex Real
open Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity

lemma height_big (d : ℕ) [NeZero d] (t : ℝ) :
    8+Real.log (2+|t|) ≤ logHeight d t := by
  have hp : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h8 : 8 ≤ Real.log 4096 := by
    rw [Real.le_log_iff_exp_le (by norm_num),show (8:ℝ) = (8:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8).trans (by norm_num)
  rw [logHeight,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_nonneg hp]

lemma gamma_factor_cost {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 1/4 ≤ s.re) (hs' : s.re ≤ 3/4) :
    ‖logDeriv χ.gammaFactor s‖ ≤ 3/2*logHeight d s.im := by
  let z := if χ.Even then s/2 else (s+1)/2
  have hz : 1/8 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = s.im/2 := by
    unfold z
    split <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im] <;> constructor <;> linarith
  have h := psi_bound hz.1 hz.2.1
  rw [hz.2.2,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hm := Real.log_le_log (by positivity : 0 < 2+|s.im|/2)
    (show 2+|s.im|/2 ≤ 2+|s.im| by linarith [abs_nonneg s.im])
  have hπ : Real.log π ≤ 3 := by linarith [Real.log_le_sub_one_of_pos pi_pos,pi_lt_four]
  rw [logDeriv_gammaFactor_of_re_pos χ (by linarith)]
  apply (norm_add_le ..).trans
  change ‖-(1/2:ℂ) * (Real.log π:ℂ)‖ + ‖(1/2:ℂ) * Complex.digamma z‖ ≤ _
  rw [norm_mul,norm_mul,norm_neg,norm_div,norm_one,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith [pi_gt_three] : 1 ≤ π))]
  linarith only [h,hm,hπ,height_big d s.im,
    Real.log_nonneg (by linarith [abs_nonneg s.im] : 1 ≤ 2+|s.im|)]

theorem left_line_bound {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1/4) :
    ‖logDeriv χ.LFunction s‖ ≤ 51 * logHeight d s.im := by
  have hr : (1-s).re = 3/4 := by rw [sub_re,one_re,hs]; norm_num
  have hh : logHeight d (1-s).im = logHeight d s.im := by simp [logHeight]
  have ha := disk_right χ⁻¹ hp.inv (1-s) hr
  have hb := gamma_factor_cost χ⁻¹ (by linarith : 1/4 ≤ (1-s).re) hr.le
  have hc := gamma_factor_cost χ hs.ge (by linarith)
  rw [hh] at ha hb
  have hd : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hl : Real.log (d:ℝ) ≤ logHeight d s.im := by
    apply Real.log_le_log (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (abs_nonneg s.im)]
  rw [reflect_line χ hp hs]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_sub_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl).trans
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hd)]
  linarith only [hl,ha,hb,hc]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

lemma gamma_unit {x : ℝ} (hp : 0 < x) (hx : x ≤ 1) : Gamma x ≤ 1/x := by
  have h := convexOn_Gamma.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 1-x by linarith) hp.le (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1-x)*1+x*2 = x+1 by ring,Real.Gamma_add_one hp.ne',Gamma_one,Gamma_two] at h
  rw [le_div_iff₀ hp]
  linarith

lemma gamma_multiplier :
    Gamma (1/4)/Gamma (1/2)*√(2*π) ≤ 23/4 := by
  rw [Gamma_one_half_eq,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (√2),
    ← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  have h := gamma_unit (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  have h' : √2 ≤ 23/16 := by rw [sqrt_le_iff]; norm_num
  exact (mul_le_mul h h' (sqrt_nonneg _) (by norm_num)).trans (by norm_num)

lemma gamma_near {s : ℂ} (hs : s.re = 1/4) (hn : 0 < |s.im|) (ht : |s.im| ≤ 50) :
    ‖Complex.Gamma s‖ ≤ 16*|s.im| ^ (-(1/4):ℝ) * Real.exp (-π*|s.im|/2) := by
  apply (gamma_quarter_decay hs).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply gamma_multiplier.trans
  rw [rpow_neg hn.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hn _)]
  have hm : |s.im| ^ (1/4:ℝ) ≤ 11/4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
    linarith
  linarith

lemma gamma_distance {t : ℝ} (ht : 50 ≤ t) :
    ‖Complex.Gamma ((5/4:ℂ) + t*Complex.I)‖ ≤
      2 * t^(3/4:ℝ) * ‖Complex.Gamma ((1/2:ℂ) + t*Complex.I)‖ := by
  have hp : 0 < t := by linarith
  have hg (x : ℝ) (hx : 0 < x) :
      0 < ‖Complex.Gamma ((x:ℂ) + t*Complex.I)‖ := by
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero
    intro n he
    have hh := congrArg Complex.re he
    simp at hh
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ha := hg (1/2) (by norm_num)
  have hb := hg (5/4) (by norm_num)
  push_cast at ha hb
  have hi := Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.RSBounds.BacklundGammaModulus.abs_log_norm_Gamma_sub_le
    (by norm_num : (1:ℝ)/2 ≤ 5/4) (by norm_num) ht
  have hj := Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.RSBounds.BacklundGammaModulus.abs_log_norm_Gamma_sub_le
    (by norm_num : (1:ℝ)/2 ≤ 1/2) (by norm_num) ht
  push_cast at hi hj
  apply (Real.log_le_log_iff hb (by positivity)).mp
  rw [log_mul (by positivity) ha.ne',log_mul (by norm_num) (by positivity),log_rpow hp]
  have h : 9/(4*t^2) ≤ 1/10 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith only [(abs_le.mp hi).2,(abs_le.mp hj).1,h,Real.log_two_gt_d9]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real
open scoped ComplexConjugate

lemma gamma_far {s : ℂ} (hs : s.re = 1/4) (ht : 50 ≤ s.im) :
    ‖Complex.Gamma s‖ ≤ 16*|s.im| ^ (-(1/4):ℝ) * Real.exp (-π*|s.im|/2) := by
  let t := s.im
  have hp : 0 < t := by unfold t; linarith
  have hne : s ≠ 0 := by intro h; rw [h,Complex.zero_re] at hs; norm_num at hs
  let w := (1/2:ℂ) + (t:ℂ)*Complex.I
  have h₂ : s+1 = (5/4:ℂ) + (t:ℂ)*Complex.I := by
    apply Complex.ext <;> norm_num [hs,t]
  have h₃ : w.re = 1/2 := by norm_num [w]
  have hh := gamma_half_decay h₃
  rw [show w.im = t by simp [w]] at hh
  have hπ : √(2*π) ≤ 3 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by linarith [pi_lt_four]⟩
  have hq : t ^ (3/4:ℝ) = t * t ^ (-(1/4):ℝ) := by
    rw [mul_comm t,← Real.rpow_add_one hp.ne',show -(1/4:ℝ)+1 = 3/4 by ring]
  have h₄ : t ≤ ‖s‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ ‖s‖ * ‖Complex.Gamma s‖ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)
    _ = ‖Complex.Gamma ((5/4:ℂ) + (t:ℂ)*Complex.I)‖ := by rw [← h₂,Complex.Gamma_add_one _ hne,norm_mul]
    _ ≤ 2*t^(3/4:ℝ)*‖Complex.Gamma w‖ := gamma_distance ht
    _ ≤ 2*t^(3/4:ℝ)*(3*Real.exp (-π*|t|/2)) :=
      mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hπ (exp_pos _).le)) (by positivity)
    _ ≤ _ := by
      change _ ≤ t*(16*|t| ^ (-(1/4):ℝ)*Real.exp (-π*|t|/2))
      rw [hq,abs_of_pos hp]
      linarith only [show 0 ≤ t*t^(-(1/4):ℝ)*Real.exp (-π*t/2) by positivity]

theorem gamma_quarter_sharp {s : ℂ} (hs : s.re = 1/4) (hn : s.im ≠ 0) :
    ‖Complex.Gamma s‖ ≤ 16*|s.im| ^ (-(1/4):ℝ) * Real.exp (-π*|s.im|/2) := by
  rcases le_total |s.im| 50 with h|h
  · exact gamma_near hs (abs_pos.mpr hn) h
  rcases le_total 0 s.im with h'|h'
  · exact gamma_far hs (by rwa [abs_of_nonneg h'] at h)
  have hh := gamma_far (s:=conj s) (by simpa using hs) (by
    rw [abs_of_nonpos h'] at h
    simpa using h)
  simpa [Complex.Gamma_conj] using hh
end
end PrimePairSieve.Shell

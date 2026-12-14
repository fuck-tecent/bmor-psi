import Mathlib

open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace FixedShift

variable {A B L x y u z c a b : ℝ} {d m j : ℕ}


def lo (L : ℝ) := 1/2 + 1/L
def hi (L : ℝ) := 1 + 1/L
def line (σ x : ℝ) := (σ : ℂ) + Complex.I*x
def recip (t : ℂ) := (Complex.Gamma ((1-t)/2))⁻¹
def det (L u : ℝ) (t : ℂ) :=
  let z := line (2/L) u;
  -4 * Complex.exp ((-1-z)*Real.log (2*Real.pi)) * Complex.Gamma (1+z-t) *
    Complex.Gamma t * Complex.sin ((Real.pi : ℂ)*z/2)
def quotient (L : ℝ) (a b c : ℝ → ℂ → ℂ) (u : ℝ) (t : ℂ) :=
  (a u t * recip t + b u t * deriv recip t + c u t) / det L u t

lemma recip_diff : Differentiable ℂ recip :=
  Complex.differentiable_one_div_Gamma.comp
    (show Differentiable ℂ (fun t : ℂ => (1-t)/2) by fun_prop)
lemma recip_zero : recip 1 = 0 := by simp [recip,Complex.Gamma_zero]

lemma recip_deriv : deriv recip 1 = -1/2 := by
  let y : ℂ → ℂ := fun t => (1-t)/2
  have e : recip = fun t => y t * (Complex.Gamma (y t + 1))⁻¹ :=
    funext fun t => Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one _
  have hy : HasDerivAt y (-1/2) 1 := by
    simpa only [id_eq] using ((hasDerivAt_id (1:ℂ)).const_sub 1).div_const 2
  have h : Differentiable ℂ (fun t => (Complex.Gamma (y t + 1))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp
      (show Differentiable ℂ (fun t => y t + 1) by unfold y; fun_prop)
  rw [e]
  simpa [y,Complex.Gamma_one] using (hy.fun_mul (h 1).hasDerivAt).deriv

@[simp] lemma line_re (σ x : ℝ) : (line σ x).re = σ := by simp [line]
@[simp] lemma line_im (σ x : ℝ) : (line σ x).im = x := by simp [line]

lemma sin_nonzero (hL : 3 ≤ L) (u : ℝ) :
    Complex.sin ((Real.pi : ℂ)*line (2/L) u/2) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
  have he := congrArg Complex.re hk
  simp at he
  have h0 : 0 < L := by linarith
  have p := Real.pi_pos
  have eq : 1/L = (k:ℝ) := by
    apply mul_left_cancel₀ p.ne'
    linear_combination he
  have ka : 0 < (k:ℝ) := eq ▸ (by positivity : (0:ℝ) < 1/L)
  have kb : (k:ℝ) < 1 := by rw [← eq];exact (div_lt_one h0).mpr (by linarith)
  have k1 : 0 < k := by exact_mod_cast ka
  have k2 : k < 1 := by exact_mod_cast kb
  omega

lemma nonpole {s : ℂ} (h : 0 < s.re) (m : ℕ) : s ≠ -m := by
  rintro rfl
  simp at h
  exact not_lt.mpr (Nat.cast_nonneg m) h

lemma strip_pos (hL : 3 ≤ L) (u : ℝ) {t : ℂ} (hl : lo L ≤ t.re) (hh : t.re ≤ hi L) :
    0 < t.re ∧ 0 < (1+line (2/L) u-t).re := by
  have hp : 0 < L := by linarith
  have h := one_div_pos.mpr hp
  unfold lo at hl
  unfold hi at hh
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re,line_re]
  rw [show (2:ℝ)/L = 2*(1/L) by ring]
  constructor <;> linarith

lemma det_nonzero (hL : 3 ≤ L) (u : ℝ) (t : ℂ) (hl : lo L ≤ t.re) (hh : t.re ≤ hi L) :
    det L u t ≠ 0 := by
  obtain ⟨ht,hp⟩ := strip_pos hL u hl hh
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    (Complex.Gamma_ne_zero (nonpole hp))) (Complex.Gamma_ne_zero (nonpole ht)))
    (sin_nonzero hL u)

lemma analytic (hL : 3 ≤ L) (a b c : ℝ → ℂ → ℂ) (u : ℝ) (t : ℂ)
    (hl : lo L ≤ t.re) (hh : t.re ≤ hi L)
    (ha : DifferentiableAt ℂ (a u) t ∧ DifferentiableAt ℂ (b u) t ∧ DifferentiableAt ℂ (c u) t) :
    DifferentiableAt ℂ (quotient L a b c u) t := by
  obtain ⟨ht,hp⟩ := strip_pos hL u hl hh
  have hg : DifferentiableAt ℂ (fun t => Complex.Gamma (1+line (2/L) u-t)) t :=
    (Complex.differentiableAt_Gamma _ (nonpole hp)).comp t
      (show DifferentiableAt ℂ (fun t => 1+line (2/L) u-t) t by fun_prop)
  have hv := Complex.differentiableAt_Gamma _ (nonpole ht)
  have hd : DifferentiableAt ℂ (det L u) t :=
    (((differentiableAt_const _).mul hg).mul hv).mul (differentiableAt_const _)
  exact (((ha.1.mul (recip_diff t)).add
    (ha.2.1.mul (recip_diff.deriv t))).add ha.2.2).div hd (det_nonzero hL u t hl hh)

end FixedShift
end

open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace FixedShift

variable {A B L x y u z c a b : ℝ} {d m j : ℕ}


variable {f : ℂ → ℂ} {H : ℝ}

def hol (a b : ℝ) (f : ℂ → ℂ) :=
  ∀ t : ℂ, a ≤ t.re → t.re ≤ b → DifferentiableAt ℂ f t
def decays (a b H : ℝ) (f : ℂ → ℂ) :=
  ∀ t : ℂ, a ≤ t.re → t.re ≤ b → ‖f t‖ ≤ H/(1+t.im^2)
def across (a b : ℝ) (f : ℂ → ℂ) (y : ℝ) := ∫ x in a..b, f (line x y)
def along (a : ℝ) (f : ℂ → ℂ) (y : ℝ) := ∫ x in -y..y, f (line a x)

lemma boundary (hab : a ≤ b) (hf : hol a b f) (y : ℝ) :
    across a b f (-y) - across a b f y + Complex.I * along b f y -
      Complex.I * along a f y = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (line a (-y)) (line b y) (by
      intro t ht
      have ht' := ht.1
      simp only [line_re,Set.uIcc_of_le hab,Set.mem_preimage,Set.mem_Icc] at ht'
      exact (hf t ht'.1 ht'.2).differentiableWithinAt)
  simp only [line_re,line_im,smul_eq_mul] at h
  simpa only [across,along,line,mul_comm Complex.I] using h

lemma vertical (hf : hol a b f) (hg : decays a b H f) (hl : a ≤ u) (hr : u ≤ b) :
    Integrable (fun x => f (line u x)) := by
  have hc : Continuous (fun x => f (line u x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hf (line u x) (by simpa using hl) (by simpa using hr)).continuousAt.comp
      (f:=line u) (show ContinuousAt (line u) x by unfold line;fun_prop)
  refine (integrable_inv_one_add_sq.const_mul H).mono' hc.aestronglyMeasurable ?_
  filter_upwards with t
  simpa only [line_im,div_eq_mul_inv] using hg (line u t) (by simpa using hl) (by simpa using hr)

lemma tend_across (hab : a ≤ b) (hg : decays a b H f) :
    Tendsto (across a b f) atTop (𝓝 0) ∧ Tendsto (fun y => across a b f (-y)) atTop (𝓝 0) := by
  have h (y : ℝ) : ‖across a b f y‖ ≤ H/(1+y^2) * |b-a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hab] at hx
    simpa only [line_im] using hg (line x y) (by simpa using hx.1.le) (by simpa using hx.2)
  have ht : Tendsto (fun y : ℝ => H/(1+y^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun y => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2≠0)))
  have ht' : Tendsto (fun y : ℝ => H/(1+y^2) * |b-a|) atTop (𝓝 0) := by
    simpa using ht.mul_const |b-a|
  exact ⟨squeeze_zero_norm (fun y => h y) ht',squeeze_zero_norm
    (fun y => by simpa only [neg_sq] using h (-y)) ht'⟩

lemma shift (hab : a ≤ b) (hf : hol a b f) (hg : decays a b H f) :
    (∫ x : ℝ, f (line a x)) = ∫ x : ℝ, f (line b x) := by
  have h (u : ℝ) (h₁ : a ≤ u) (h₂ : u ≤ b) :
      Tendsto (along u f) atTop (𝓝 (∫ x : ℝ, f (line u x))) :=
    intervalIntegral_tendsto_integral (vertical hf hg h₁ h₂) tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨ht,hb⟩ := tend_across hab hg
  have hm := (((hb.sub ht).add ((h b hab le_rfl).const_mul Complex.I)).sub
    ((h a le_rfl hab).const_mul Complex.I))
  have he := tendsto_nhds_unique hm
    (show Tendsto _ atTop (𝓝 0) from tendsto_const_nhds.congr
      (fun y => (boundary hab hf y).symm))
  simp only [sub_self,zero_add,sub_eq_zero] at he
  exact (mul_left_cancel₀ Complex.I_ne_zero he).symm

end FixedShift
end

open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace FixedShift

variable {A B L x y u z c a b : ℝ} {d m j : ℕ}


open Real
def R (A B h x : ℝ) := (1+|x|)^A * exp (π*|x|/2 - h*exp (|x|-B))
def amp (A B : ℝ) := (1+B)^A * exp (π*B/2)
def J (A : ℝ) := exp (4 * (A + π/2 + 1)^2)
def bump (y : ℝ) := exp (-|y|)
def twin (B x : ℝ) := bump (x+(-B)) + bump (x+B)

lemma amp_pos (A : ℝ) (hb : 1 ≤ B) : 0 < amp A B := by unfold amp;positivity
lemma J_pos (A : ℝ) : 0 < J A := exp_pos _
lemma R_pos (A B h x : ℝ) : 0 < R A B h x := by unfold R;positivity
lemma R_cont (ha : 0 ≤ A) (B h : ℝ) : Continuous (R A B h) := by unfold R;fun_prop (disch:=assumption)

lemma basic (y : ℝ) (hy : 0 ≤ y) : 1 + y^2 ≤ 4 * exp y := by
  have he := add_one_le_exp (y/2)
  have h := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ y/2+1) he
  rw [← exp_add,show y/2+y/2=y by ring] at h
  nlinarith

lemma bump_integrable : Integrable bump := by
  have hc : Continuous bump := by unfold bump;fun_prop
  refine (integrable_inv_one_add_sq.const_mul 4).mono' hc.aestronglyMeasurable ?_
  filter_upwards with t
  rw [bump,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_neg,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [sq_abs] using basic |t| (abs_nonneg _)

lemma twin_integrable (B : ℝ) : Integrable (twin B) :=
  (bump_integrable.comp_add_right (-B)).add (bump_integrable.comp_add_right B)

lemma twin_mass (B : ℝ) : (∫ x, twin B x) = 2 * ∫ y, bump y := by
  unfold twin
  rw [integral_add (bump_integrable.comp_add_right (-B)) (bump_integrable.comp_add_right B),
    integral_add_right_eq_self,integral_add_right_eq_self,two_mul]

lemma R_small {y : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B) (hy : y ≤ B) (hy' : 0 ≤ y) :
    (1+y)^A * exp (π*y/2-0.3*exp (y-B)) ≤ J A * amp A B * bump (y-B) := by
  have hu : π*y/2-0.3*exp (y-B) ≤ 4*(A+π/2+1)^2 + π*B/2 + -|y-B| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hy)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr pi_gt_three.le),
      hy,exp_pos (y-B),sq_nonneg (A+π/2+1)]
  refine (mul_le_mul (rpow_le_rpow (by positivity) (add_le_add_right hy 1) ha)
    (exp_le_exp.mpr hu) (exp_pos _).le (by positivity)).trans_eq ?_
  unfold J amp bump
  rw [exp_add,exp_add]
  ring

lemma R_large {y : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B) (hy : B ≤ y) :
    (1+y)^A * exp (π*y/2-0.3*exp (y-B)) ≤ J A * amp A B * bump (y-B) := by
  have h₀ := sub_nonneg.mpr hy
  have he : 1+y ≤ (1+B)*exp (y-B) := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (y-B))
      (by positivity : 0≤1+B),mul_nonneg (by linarith : 0 ≤ B) h₀]
  have hu : (y-B)*A + (π*y/2-0.3*exp (y-B)) ≤
      4*(A+π/2+1)^2 + π*B/2 + -|y-B| := by
    rw [abs_of_nonneg h₀]
    nlinarith only [basic (y-B) h₀,sq_nonneg (y-B-8*(A+π/2+1)),exp_pos (y-B)]
  have hp : 0 ≤ y := by linarith
  refine (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) he ha) (exp_pos _).le).trans ?_
  rw [mul_rpow (by positivity) (exp_pos _).le,← exp_mul,mul_assoc,← exp_add]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (by positivity)).trans_eq ?_
  unfold J amp bump
  rw [exp_add,exp_add]
  ring

lemma dominate (ha : 0 ≤ A) (hb : 1 ≤ B) (x : ℝ) :
    R A B 0.3 x ≤ J A * amp A B * twin B x := by
  have h : R A B 0.3 x ≤ J A * amp A B * bump (|x|-B) := by
    rcases le_total |x| B with e|e
    · exact R_small ha hb e (abs_nonneg _)
    exact R_large ha hb e
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (J_pos _).le (amp_pos _ hb).le))
  unfold twin
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,sub_eq_add_neg]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,show -x-B=-(x+B) by ring]
  unfold bump
  rw [abs_neg]
  exact le_add_of_nonneg_left (exp_pos _).le


def cost (A : ℝ) := J A * (2 + 2 * ∫ y, bump y)
lemma bump_nn (y : ℝ) : 0 ≤ bump y := (exp_pos _).le
lemma cost_pos (A : ℝ) : 0 < cost A :=
  mul_pos (J_pos A) (add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (integral_nonneg bump_nn)))

lemma R_integrable (ha : 0 ≤ A) (hb : 1 ≤ B) : Integrable (R A B 0.3) := by
  refine ((twin_integrable B).const_mul (J A * amp A B)).mono'
    (R_cont ha _ _).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_pos (R_pos ..)]
  exact dominate ha hb t

lemma R_bound (ha : 0 ≤ A) (hb : 1 ≤ B) (x : ℝ) :
    R A B 0.3 x ≤ cost A * amp A B := by
  have h (y : ℝ) : bump y ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hq : twin B x ≤ 2 + 2 * ∫ y, bump y := by
    refine (add_le_add (h _) (h _)).trans ?_
    rw [one_add_one_eq_two]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg bump_nn))
  exact (dominate ha hb x).trans ((mul_le_mul_of_nonneg_left hq
    (mul_nonneg (J_pos _).le (amp_pos _ hb).le)).trans_eq (by unfold cost;ring))

lemma R_mass (ha : 0 ≤ A) (hb : 1 ≤ B) :
    (∫ x, R A B 0.3 x) ≤ cost A * amp A B := by
  refine (integral_mono (R_integrable ha hb) ((twin_integrable B).const_mul (J A * amp A B))
    (dominate ha hb)).trans ?_
  rw [integral_const_mul,twin_mass]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num))
    (mul_nonneg (J_pos _).le (amp_pos _ hb).le)).trans_eq (by unfold cost;ring)

lemma log_large (hL : 3 ≤ L) : 1 ≤ log L :=
  le_trans (by linarith only [log_three_gt_d9] : (1:ℝ) ≤ log 3)
    (log_le_log (by norm_num) hL)

def W (A L : ℝ) := (1+log L)^(2*A) * L^π
lemma square (hL : 3 ≤ L) (A : ℝ) : amp A (log L)^2 = W A L := by
  have he := log_large hL
  have hp : 0 < L := by linarith
  unfold amp W
  rw [mul_pow,show 2*A=A+A by ring,rpow_add (by positivity),← sq,
    sq (exp _),← exp_add,rpow_def_of_pos hp π]
  congr 2
  ring

def side (L : ℝ) := log L + log (100 * log L)
lemma R_split (_hL : 3 ≤ L) (A x : ℝ) :
    R A (log L) 0.8 x =
      R A (log L) 0.3 x * exp (-0.5*exp (|x|-log L)) := by
  unfold R
  rw [mul_assoc,← exp_add]
  congr 2
  ring
lemma R_le (hL : 3 ≤ L) (A x : ℝ) :
    R A (log L) 0.8 x ≤ R A (log L) 0.3 x := by
  rw [R_split hL]
  exact mul_le_of_le_one_right (R_pos ..).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le))
lemma R_tail (hL : 3 ≤ L) (A : ℝ) (hx : side L < |x|) :
    R A (log L) 0.8 x ≤ R A (log L) 0.3 x * L^(-50:ℝ) := by
  have hl := log_large hL
  have hp : 0 < L := by linarith
  have he : 100 * log L ≤ exp (|x|-log L) :=
    (log_le_iff_le_exp (by positivity)).mp (by unfold side at hx;linarith)
  rw [R_split hL,Real.rpow_def_of_pos hp]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [he])) (R_pos ..).le

end FixedShift
end

open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace FixedShift

variable {A B L x y u z c a b : ℝ} {d m j : ℕ}

open Real
def p (L : ℝ) := 1 + 1 / (2 * L)
def v (L : ℝ) (j : ℕ) := ((j : ℝ)+1) ^ (-p L)
def wt (L : ℝ) (j : ℕ) := log ((j : ℝ)+2) / ((j : ℝ)+2)^(1+1/L)
def mass (L : ℝ) (d j : ℕ) :=
  if (j+2) % d = 1 % d ∨ (j+3) % d = 0 then wt L j else 0
def P (L : ℝ) (d : ℕ) := (Nat.totient d : ℝ) * ∑' j, mass L d j
lemma wt_nn (L : ℝ) (j : ℕ) : 0 ≤ wt L j :=
  div_nonneg (log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) j)])) (by positivity)
lemma v_nn (L : ℝ) (j : ℕ) : 0 ≤ v L j := by unfold v; positivity
lemma sum_v (hL : 3 ≤ L) : Summable (v L) ∧ ∑' j, v L j ≤ 3*L := by
  have h : 0 < L := by linarith
  let a := -p L
  have ha : a < -1 := by unfold a p; linarith [show 0 < 1 / (2*L) by positivity]
  let f := fun t : ℝ => (t+1)^a
  have hi : IntegrableOn f (Set.Ioi 0) := integrableOn_add_rpow_Ioi_of_lt ha (by norm_num)
  have hn : ∀ t ∈ Set.Ioi 0, 0 ≤ f t := by
    intro t ht; change 0 < t at ht; unfold f; positivity
  have hm : AntitoneOn f (Set.Ici 0) := by
    intro x hx y _ hxy
    change 0 ≤ x at hx
    exact rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  refine ⟨hm.summable_of_integrableOn_Ioi_zero hi hn, (hm.tsum_le_integral hi hn).trans ?_⟩
  have hd : ∀ x ∈ Set.Ici (0:ℝ), HasDerivAt (fun t : ℝ => (t+1)^(a+1) / (a+1)) (f x) x := by
    intro x hx
    unfold f
    convert! (((hasDerivAt_id x).add_const (1:ℝ)).rpow_const _).div_const (a+1) using 1
    · simp [show a+1 ≠ 0 by linarith]
    left; change 0 ≤ x at hx; simp only [id_eq]; linarith
  have ht : Tendsto (fun t : ℝ => (t+1)^(a+1) / (a+1)) atTop (𝓝 (0 / (a+1))) := by
    rw [← neg_neg (a+1)]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id) |>.div_const _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  simp only [f, zero_add, one_rpow, zero_div, zero_sub]
  rw [show a + 1 = -(1 / (2 * L)) by unfold a p; ring]
  simp only [one_div,inv_neg,inv_inv,neg_neg]
  linarith

lemma wt_le (hL : 3 ≤ L) (j : ℕ) : wt L j ≤ 2*L / ((j:ℝ)+2)^p L := by
  let t := (j:ℝ)+2
  have ht : 0 < t := by unfold t; positivity
  have h : 0 < L := by linarith
  let ε := 1/(2*L)
  have he : 0 < ε := by unfold ε; positivity
  change log t / t^(1+1/L) ≤ 2*L / t^p L
  rw [show 1+1/L=ε+p L by unfold ε p;ring, Real.rpow_add ht]
  apply (div_le_div_of_nonneg_right (Real.log_le_rpow_div ht.le he) (by positivity)).trans
  unfold ε
  field_simp
  exact le_rfl


def addr (d k : ℕ) := k/d-1
lemma addr_eq (hd : 1 ≤ d) {k : ℕ} (hk : 0 < k) (hdv : d ∣ k) :
    (addr d k + 1)*d = k := by
  have hp : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hdv) hd
  rw [addr,Nat.sub_add_cancel hp,Nat.div_mul_cancel hdv]
lemma addr_cost (hL : 3 ≤ L) (hd : 1 ≤ d) {k : ℕ} (hk : 0 < k)
    (hdv : d ∣ k) (hjk : k ≤ 2*(j+2)) :
    (d:ℝ) * wt L j ≤ 8*L * v L (addr d k) := by
  let y := (addr d k:ℝ)+1
  let t := (j:ℝ)+2
  have hy : 0 < y := by unfold y;positivity
  have ht : 0 < t := by unfold t;positivity
  have h : 0 < L := by linarith
  have he : 1 ≤ p L := by unfold p; linarith [show 0<1/(2*L) by positivity]
  have he' : p L ≤ 2 := by
    unfold p
    have := (div_le_iff₀ (by positivity : 0 < 2*L)).mpr (show 1 ≤ 1*(2*L) by linarith)
    linarith
  have hy' : y * (d : ℝ) ≤ 2*t := by
    unfold y t
    exact_mod_cast (addr_eq hd hk hdv).le.trans hjk
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have heq : y^p L * (d:ℝ) ≤ 4*t^p L := calc
    _ ≤ y^p L * (d:ℝ)^p L := by gcongr;exact Real.self_le_rpow_of_one_le hd' he
    _ = (y*(d:ℝ))^p L := (Real.mul_rpow hy.le (by positivity)).symm
    _ ≤ (2*t)^p L := Real.rpow_le_rpow (by positivity) hy' (by linarith)
    _ = (2:ℝ)^p L * t^p L := Real.mul_rpow (by norm_num) ht.le
    _ ≤ (2:ℝ)^(2:ℝ) * t^p L := by gcongr;norm_num
    _ = _ := by norm_num
  apply (mul_le_mul_of_nonneg_left (wt_le hL j) (Nat.cast_nonneg d)).trans
  change (d:ℝ) * (2*L/t^p L) ≤ 8*L*y^(-p L)
  rw [Real.rpow_neg hy.le]
  field_simp
  nlinarith


lemma branch_cost (hL : 3 ≤ L) (hd : 1 ≤ d) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3)
    (s : Finset ℕ) :
    (∑ j ∈ s, if d ∣ j+r then (d:ℝ)*wt L j else 0) ≤ 24*L^2 := by
  let T := s.filter (fun j => d ∣ j+r)
  let f := fun j : ℕ => addr d (j+r)
  have hf : ∀ j ∈ T, (f j + 1)*d = j+r := by
    intro j hj
    exact addr_eq hd (by omega) (mem_filter.mp hj).2
  have hinj : Set.InjOn f T := by
    intro i hi j hj he
    have ht := hf i hi
    rw [he,hf j hj] at ht
    omega
  rw [← sum_filter]
  calc
    _ ≤ ∑ j ∈ T, 8*L * v L (f j) := by
      apply sum_le_sum
      intro j hj
      exact addr_cost hL hd (by omega) (mem_filter.mp hj).2 (by omega)
    _ = 8*L * ∑ j ∈ T.image f, v L j := by rw [sum_image hinj, mul_sum]
    _ ≤ 8*L * (3*L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ((sum_v hL).1.sum_le_tsum _ (fun i _ => v_nn _ _)).trans (sum_v hL).2
    _ = _ := by ring
lemma progression (hL : 3 ≤ L) (hd : 1 ≤ d) :
    Summable (mass L d) ∧ P L d ≤ 48*L^2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : 0 ≤ mass L d := by
    intro j
    change 0 ≤ mass _ _ _
    unfold mass
    split
    · exact wt_nn _ _
    · exact le_rfl
  have hs : ∀ s : Finset ℕ, (∑ j ∈ s, mass L d j) ≤ 48*L^2/d := by
    intro s
    rw [le_div_iff₀ hd',mul_comm,mul_sum]
    apply le_trans _ ((add_le_add (branch_cost hL hd 1 le_rfl (by decide) s)
      (branch_cost hL hd 3 (by decide) le_rfl s)).trans (by linarith))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h₁ : (j+2) % d = 1 % d → d ∣ j+1 := by
      intro e
      have h' : d ∣ (j+2)-1 := (Nat.modEq_iff_dvd' (by omega)).mp e.symm
      rwa [show j+2-1=j+1 by omega] at h'
    have h₂ : (j+3) % d = 0 → d ∣ j+3 := Nat.dvd_of_mod_eq_zero
    have := mul_nonneg hd'.le (wt_nn L j)
    unfold mass
    split_ifs <;> grind
  refine ⟨summable_of_sum_le hn hs, ?_⟩
  unfold P
  calc
    _ ≤ (d:ℝ) * (48*L^2/d) := by
      apply mul_le_mul _ (Real.tsum_le_of_sum_le hn hs) (tsum_nonneg hn) hd'.le
      exact_mod_cast Nat.totient_le d
    _ = _ := by field_simp

end FixedShift
end

open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace FixedShift

variable {A B L x y u z c a b : ℝ} {d m j : ℕ}

open Real
def small (g : ℝ → ℂ) (w : ℝ) :=
  Integrable g ∧ (∫ u, ‖g u‖) ≤ w ∧ ∀ u, ‖g u‖ ≤ w
def full (g : ℝ → ℝ → ℂ) (u : ℝ) := ∫ x, g u x
def cv (F : ℝ → ℝ) (u : ℝ) := ∫ x, F x * F (u-x)

variable {F : ℝ → ℝ} {M D : ℝ}

lemma cv_int (hc : Continuous F) (hn : ∀ x, 0 ≤ F x) (hi : Integrable F)
    (hb : ∀ x, F x ≤ M) (u : ℝ) : Integrable (fun x => F x * F (u-x)) := by
  refine (hi.mul_const M).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn _) (hn _))]
  exact mul_le_mul_of_nonneg_left (hb _) (hn _)

lemma cv_bds (hc : Continuous F) (hn : ∀ x, 0 ≤ F x) (hi : Integrable F)
    (hb : ∀ x, F x ≤ M) (hm : (∫ x, F x) ≤ M) :
    Integrable (cv F) ∧ (∫ u, cv F u) ≤ M^2 ∧ ∀ u, cv F u ≤ M^2 := by
  have h0 : 0 ≤ ∫ x, F x := integral_nonneg hn
  have hk : Integrable (Function.uncurry (fun u x => F x * F (u-x))) (volume.prod volume) := by
    apply (integrable_prod_iff' (by unfold Function.uncurry;fun_prop)).mpr
    constructor
    · refine Eventually.of_forall fun x => ?_
      simpa only [Function.uncurry_apply_pair,sub_eq_add_neg] using (hi.comp_add_right (-x)).const_mul (F x)
    · simp only [Function.uncurry_apply_pair, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hn _) (hn _)),integral_const_mul, sub_eq_add_neg,
        integral_add_right_eq_self]
      exact hi.mul_const _
  refine ⟨hk.integral_prod_left, ?_, fun u => ?_⟩
  · unfold cv
    rw [integral_integral_swap hk]
    simp_rw [integral_const_mul,sub_eq_add_neg,integral_add_right_eq_self]
    rw [integral_mul_const,←sq]
    exact pow_le_pow_left₀ h0 hm _
  · refine (integral_mono (cv_int hc hn hi hb u) (hi.mul_const M)
      (fun x => mul_le_mul_of_nonneg_left (hb _) (hn _))).trans ?_
    rw [integral_mul_const, sq]
    exact mul_le_mul_of_nonneg_right hm (h0.trans hm)

lemma cap {g : ℝ → ℂ} {k : ℝ → ℝ → ℂ} (ha : 0 ≤ A) (hL : 3 ≤ L)
    (hd : 0 ≤ D) (hg : Measurable g) (he : ∀ u, g u = ∫ x, k u x)
    (hk : ∀ u x, ‖k u x‖ ≤ D * R A (log L) 0.3 x * R A (log L) 0.3 (u-x)) :
    small g (D * (cost A)^2 * W A L) := by
  have hb := log_large hL
  let F := R A (log L) 0.3
  have hn : ∀ x, 0 ≤ F x := fun _ => (R_pos ..).le
  have hc : Continuous F := R_cont ha _ _
  have hi : Integrable F := R_integrable ha hb
  have h := cv_bds hc hn hi (R_bound ha hb) (R_mass ha hb)
  have hnorm (u : ℝ) : ‖g u‖ ≤ D * cv F u := by
    rw [he u,cv,← integral_const_mul]
    apply norm_integral_le_of_norm_le ((cv_int hc hn hi (R_bound ha hb) u).const_mul D)
    exact Eventually.of_forall fun x => by rw [← mul_assoc];exact hk u x
  have ht := h.1.const_mul D
  have hgi := ht.mono' hg.aestronglyMeasurable (Eventually.of_forall hnorm)
  rw [←square hL A, mul_assoc,← mul_pow]
  refine ⟨hgi, (integral_mono hgi.norm ht hnorm).trans ?_, fun u => (hnorm u).trans ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.2.1 hd
  · exact mul_le_mul_of_nonneg_left (h.2.2 u) hd

end FixedShift
end

open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace FixedShift

variable {A B L x y u z c a b : ℝ} {d m j : ℕ}

open Real
def box (L u : ℝ) := {x : ℝ | |x| ≤ side L ∧ |u-x| ≤ side L}
def cut (L : ℝ) (f : ℝ → ℝ → ℂ) (u : ℝ) := ∫ x in box L u, f u x
def outside (L : ℝ) (f : ℝ → ℝ → ℂ) (u x : ℝ) := (box L u)ᶜ.indicator (f u) x

variable {C : ℝ} {f : ℝ → ℝ → ℂ}
lemma box_meas (L u : ℝ) : MeasurableSet (box L u) :=
  (measurableSet_le (show Measurable (fun x : ℝ => |x|) by fun_prop)
    (measurable_const (a := side L))).inter
      (measurableSet_le (show Measurable (fun x : ℝ => |u-x|) by fun_prop)
        (measurable_const (a := side L)))
lemma measurable_full (hf : Measurable (Function.uncurry f)) :
    Measurable (full f) := hf.stronglyMeasurable.integral_prod_right.measurable
lemma measurable_outside (L : ℝ) (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (outside L f)) := by
  let s := {z : ℝ × ℝ | |z.2| ≤ side L ∧ |z.1-z.2| ≤ side L}
  have hs : MeasurableSet s :=
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.2|) by fun_prop)
      (measurable_const (a := side L))).inter
        (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.1-z.2|) by fun_prop)
          (measurable_const (a := side L)))
  exact hf.indicator hs.compl
def limited (A L C : ℝ) (f : ℝ → ℝ → ℂ) :=
  Measurable (Function.uncurry f) ∧
    ∀ u x : ℝ, ‖f u x‖ ≤ C*L^4*R A (log L) 0.8 x*R A (log L) 0.8 (u-x)
lemma low_int (ha : 0 ≤ A) (hL : 3 ≤ L) (hc : 0 ≤ C) (hf : limited A L C f)
    (u : ℝ) : Integrable (f u) := by
  have hb := log_large hL
  have hk := cv_int (R_cont ha _ _) (fun _ => (R_pos ..).le) (R_integrable ha hb)
    (R_bound ha hb) u
  have hm : Measurable (f u) := hf.1.comp (measurable_const.prodMk measurable_id)
  refine (hk.const_mul (C*L^4)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => (hf.2 u x).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (R_le hL A x) (by positivity))
    (R_le hL A (u-x)) (R_pos ..).le (mul_nonneg (by positivity) (R_pos ..).le)
lemma off_eq (ha : 0 ≤ A) (hL : 3 ≤ L) (hc : 0 ≤ C) (hf : limited A L C f)
    (u : ℝ) : full f u - cut L f u = full (outside L f) u := by
  unfold full cut outside
  rw [integral_indicator (box_meas _ _).compl,←integral_add_compl (box_meas L u)
    (low_int ha hL hc hf u),add_sub_cancel_left]
lemma outside_cap (hL : 3 ≤ L) (hc : 0 ≤ C) (hf : limited A L C f) (u x : ℝ) :
    ‖outside L f u x‖ ≤ C*L^(-46:ℝ)*R A (log L) 0.3 x*R A (log L) 0.3 (u-x) := by
  have hp : 0 < L := by linarith
  unfold outside
  by_cases hx : x ∈ box L u
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (R_pos ..).le) (R_pos ..).le
  rw [Set.indicator_of_mem hx]
  have hs : L^(-46:ℝ) = L^4*L^(-50:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hp];norm_num
  rw [hs]
  refine (hf.2 u x).trans ?_
  simp only [box,Set.mem_ofPred_eq, not_and_or,not_le] at hx
  rcases hx with h | h
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left (R_tail hL A h) (by positivity : 0 ≤ C*L^4))
      (R_le hL A (u-x)) (R_pos ..).le
      (mul_nonneg (by positivity) (mul_nonneg (R_pos ..).le (by positivity)))).trans_eq ?_
    ring
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left (R_le hL A x) (by positivity : 0 ≤ C*L^4))
      (R_tail hL A h) (R_pos ..).le (mul_nonneg (by positivity) (R_pos ..).le)).trans_eq ?_
    ring
lemma truncation (ha : 0 ≤ A) (hL : 3 ≤ L) (hc : 0 ≤ C) (hf : limited A L C f) :
    small (fun u => full f u - cut L f u) (C*L^(-46:ℝ)*(cost A)^2*W A L) := by
  rw [funext (off_eq ha hL hc hf)]
  exact cap ha hL (by positivity) (measurable_full (measurable_outside L hf.1))
    (fun _ => rfl) (outside_cap hL hc hf)

end FixedShift
end

open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace FixedShift

variable {A B L x y u z c a b : ℝ} {d m j : ℕ}

open Real
def K (A : ℝ) := 48 + 48 * (cost A)^2
lemma K_pos (A : ℝ) : 0 < K A := by unfold K; positivity
lemma progression_K (A : ℝ) (hL : 3 ≤ L) (d : ℕ) (hd : 1 ≤ d) :
    Summable (mass L d) ∧ P L d ≤ K A * L^2 := by
  obtain ⟨hm,hp⟩ := progression hL hd
  exact ⟨hm, hp.trans (mul_le_mul_of_nonneg_right
    (by unfold K; nlinarith [sq_nonneg (cost A)]) (sq_nonneg L))⟩
lemma small.mono {g : ℝ → ℂ} (hg : small g a) (h : a ≤ b) : small g b :=
  ⟨hg.1,hg.2.1.trans h,fun u => (hg.2.2 u).trans h⟩
lemma W_pos (A : ℝ) (hL : 3 ≤ L) : 0 < W A L :=
  (square hL A) ▸ pow_pos (amp_pos A (log_large hL)) 2
lemma truncation_K {C : ℝ} (ha : 0 ≤ A) (hL : 3 ≤ L) (hc : 0 ≤ C)
    (f : ℝ → ℝ → ℂ) (hf : limited A L C f) :
    small (fun u => full f u - cut L f u) (K A*C*L^(-46:ℝ)*W A L) := by
  refine (truncation ha hL hc hf).mono ?_
  have h : (cost A)^2 ≤ K A := by unfold K;nlinarith [sq_nonneg (cost A)]
  rw [mul_comm (C*_) _ ,←mul_assoc (cost A^2) C]
  have hw := W_pos A hL
  gcongr

def low (Y : ℝ → ℂ → ℂ) (L u x : ℝ) := Y u (line (lo L) x)
def high (Y : ℝ → ℂ → ℂ) (L u x : ℝ) := Y u (line (hi L) x)
lemma moved {D : ℝ} {S : Finset (ℕ × ℕ)} (r : ℝ) (Y : ℝ → ℂ → ℂ)
    (ha : 0 ≤ A) (hL : 3 ≤ L) (hd : 0 ≤ D) (hs : ∀ i ∈ S, 1 ≤ i.2)
    (hy : ∀ u, hol (lo L) (hi L) (Y u))
    (hg : ∀ u, ∃ H, decays (lo L) (hi L) H (Y u))
    (hh : ∀ u x, ‖high Y L u x‖ ≤ D*L^r/exp L*(∑ i ∈ S, P L i.2)*
      R A (log L) 0.3 x*R A (log L) 0.3 (u-x))
    (hm : Measurable (Function.uncurry (low Y L))) :
    small (full (low Y L)) (K A * D * L^(r+2) * S.card * W A L / exp L) := by
  have hl : 0 < L := by linarith
  have h₁ : lo L ≤ hi L := by unfold lo hi; linarith
  have he (u : ℝ) : full (low Y L) u = ∫ x, high Y L u x := by
    obtain ⟨_,hdc⟩ := hg u
    exact shift h₁ (hy u) hdc
  have hp : (∑ i ∈ S, P L i.2) ≤ S.card * (48 * L^2) := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=S) (fun i h => (progression hL (hs i h)).2))
  let d := D*L^r/exp L*(S.card * (48 * L^2))
  have hk (u x : ℝ) : ‖high Y L u x‖ ≤ d*R A (log L) 0.3 x*R A (log L) 0.3 (u-x) := by
    apply (hh u x).trans
    have hn := R_pos A (log L) 0.3 x
    have hn' := R_pos A (log L) 0.3 (u-x)
    unfold d
    gcongr
  refine (cap ha hL (by unfold d;positivity) (measurable_full hm) he hk).mono ?_
  have hw := W_pos A hL
  calc
    _ = (48 * (cost A)^2) * D * L^(r+2) * S.card * W A L / exp L := by
      unfold d
      rw [rpow_add hl,rpow_two]
      ring
    _ ≤ _ := by
      have ht : 48 * (cost A)^2 ≤ K A := by unfold K;linarith
      gcongr

end FixedShift
end

open FixedShift

theorem Conjectures.Goldbach.FixedEvenMovingFixedFrequencyCorrection : (by
  classical
  exact ∀ A : ℝ, 0 ≤ A → ∃ K : ℝ, 0 < K ∧
    ∀ (L C D r : ℝ) (S : Finset (ℕ × ℕ))
      (a b c : ℝ → ℂ → ℂ) (U V : ℝ → ℝ → ℂ),
    3 ≤ L → 0 ≤ C → 0 ≤ D → 0 ≤ r → (∀ i ∈ S, 1 ≤ i.2) →
    let N := Real.exp L
    let B := Real.log L
    let T := B + Real.log (100*B)
    let α := 2/L
    let lo := 1/2+1/L
    let hi := 1+1/L
    let line := fun σ x : ℝ => (σ : ℂ)+Complex.I*x
    let R := fun h x : ℝ => Real.rpow (1+|x|) A *
      Real.exp (Real.pi*|x|/2 - h*Real.exp (|x|-B))
    let W := Real.rpow (1+B) (2*A) * Real.rpow L Real.pi
    let m := fun (d j : ℕ) =>
      if (j+2) % d = 1 % d ∨ (j+3) % d = 0 then
        Real.log ((j : ℝ)+2) / Real.rpow ((j : ℝ)+2) (1+1/L) else 0
    let P := fun d => (Nat.totient d : ℝ) * ∑' j, m d j
    let inv := fun t : ℂ => (Complex.Gamma ((1-t)/2))⁻¹
    let det := fun (u : ℝ) (t : ℂ) =>
      let z := line α u;
      -4 * Complex.exp ((-1-z)*Real.log (2*Real.pi)) * Complex.Gamma (1+z-t) *
        Complex.Gamma t * Complex.sin ((Real.pi : ℂ)*z/2)
    let Y := fun (u : ℝ) (t : ℂ) =>
      (a u t * inv t + b u t * deriv inv t + c u t) / det u t
    (∀ u : ℝ, ∀ t : ℂ, lo ≤ t.re → t.re ≤ hi →
      DifferentiableAt ℂ (a u) t ∧ DifferentiableAt ℂ (b u) t ∧
      DifferentiableAt ℂ (c u) t) →
    (∀ u : ℝ, ∃ H : ℝ, ∀ t : ℂ, lo ≤ t.re → t.re ≤ hi →
      ‖Y u t‖ ≤ H/(1+t.im^2)) →
    (∀ u x : ℝ,
      ‖Y u (line hi x)‖ ≤ D*Real.rpow L r / N *
        (∑ i ∈ S, P i.2) * R 0.3 x * R 0.3 (u-x)) →
    let J := fun u x : ℝ => Y u (line lo x)
    let group := ({U,V,J} : Finset (ℝ → ℝ → ℂ))
    (∀ f ∈ group, Measurable (Function.uncurry f) ∧
      ∀ u x : ℝ, ‖f u x‖ ≤ C*L^4*R 0.8 x*R 0.8 (u-x)) →
    let full := fun (f : ℝ → ℝ → ℂ) (u : ℝ) => ∫ x : ℝ, f u x
    let cut := fun (f : ℝ → ℝ → ℂ) (u : ℝ) =>
      ∫ x in {x : ℝ | |x| ≤ T ∧ |u-x| ≤ T}, f u x
    let small := fun (g : ℝ → ℂ) (w : ℝ) =>
      MeasureTheory.Integrable g ∧ (∫ u, ‖g u‖) ≤ w ∧ ∀ u, ‖g u‖ ≤ w
    inv 1 = 0 ∧ deriv inv 1 = -1/2 ∧
    (∀ u : ℝ, ∀ t : ℂ, lo ≤ t.re → t.re ≤ hi → det u t ≠ 0) ∧
    (∀ d : ℕ, 1 ≤ d → Summable (m d) ∧ P d ≤ K*L^2) ∧
    small (full J) (K*D*Real.rpow L (r+2)*S.card*W/N) ∧
    (∀ f ∈ group, small (fun u => full f u - cut f u) (K*C*Real.rpow L (-46)*W))) := by
  classical
  intro A ha
  refine ⟨K A,K_pos A,?_⟩
  intro L C D r S a b c U V hL hC hD _ hS
  dsimp only
  intro hab hg hh hm
  let Y := quotient L a b c
  have hy : ∀ u, hol (lo L) (hi L) (Y u) :=
    fun u t hl hr => analytic hL a b c u t hl hr (hab u t hl hr)
  have hj : limited A L C (low Y L) := hm (low Y L) (by
    change low Y L ∈ ({U,V,low Y L} : Finset (ℝ → ℝ → ℂ))
    simp)
  exact ⟨recip_zero,recip_deriv,det_nonzero hL,progression_K A hL,
    moved (D:=D) (S:=S) r Y ha hL hD hS hy hg hh hj.1,
    fun f hf => truncation_K ha hL hC f (hm f hf)⟩

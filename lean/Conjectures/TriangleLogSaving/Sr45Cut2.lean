import Mathlib
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace SC2

def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
def g (x : ℝ) : ℝ := if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
def G (s : ℝ) : ℂ := ∫ x : ℝ, (g x : ℂ) * e (-s * x)
def b (r : ℤ) (d : ℝ) : ℂ :=
  ∫ x : ℝ, ((g (x + d) * g (x - d) : ℝ) : ℂ) * e (-2 * Real.pi * (r : ℝ) * x)

lemma helix (x : ℝ) : e x + e (-x) = 2 * (Real.cos x:ℂ) := by
  rw [e,e,mul_comm Complex.I,mul_comm Complex.I,
    Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma erule (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma interp (s x : ℝ) :
    ((Real.cos (Real.pi*x/2))^2:ℝ) * e (-s*x) =
      e (-s*x)/2 + e ((Real.pi-s)*x)/4 + e ((-Real.pi-s)*x)/4 := by
  have ht : 2 * (Real.cos (Real.pi*x/2))^2 = 1+Real.cos (Real.pi*x) := by
    linarith [show Real.cos (Real.pi*x) =
      2 * Real.cos (Real.pi*x/2)^2 - 1 by
      rw [← Real.cos_two_mul]; congr 1; ring]
  rw [show (Real.pi-s)*x = Real.pi*x + -s*x by ring,
    show (-Real.pi-s)*x = -(Real.pi*x)+ -s*x by ring, erule,erule]
  rw [show Real.cos (Real.pi*x/2)^2 = (1+Real.cos (Real.pi*x))/2 by linarith]
  rw [Complex.ofReal_div, Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show (Real.cos (Real.pi*x):ℂ) = (e (Real.pi*x) + e (-(Real.pi*x)))/2 by
    rw [helix]; ring]
  ring

lemma intfreq (w : ℝ) :
    (∫ x in Set.Icc (-1:ℝ) 1, e (w*x)) = 2 * (Real.sinc w:ℂ) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases hw : w = 0
  · subst w
    norm_num [e]
  have hex : e = (fun t : ℝ => Complex.exp ((t:ℂ) * Complex.I)) := by
    ext x
    rw [e,mul_comm]
  rw [intervalIntegral.integral_comp_mul_left e hw,hex, mul_neg_one, mul_one,
      integral_exp_mul_I_eq_sinc]
  simp only [Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hw]

lemma sum_form (s : ℝ) :
    G s = (Real.sinc s : ℂ) + (Real.sinc (Real.pi - s):ℂ)/2 +
      (Real.sinc (Real.pi+s):ℂ)/2 := by
  let S := Set.Icc (-1:ℝ) 1
  let H := fun x : ℝ => e (-s*x)/2 + e ((Real.pi-s)*x)/4 + e ((-Real.pi-s)*x)/4
  have he : (fun x : ℝ => (g x:ℂ)*e (-s*x)) = S.indicator H := by
    funext x
    by_cases hx : |x| ≤ 1
    · rw [Set.indicator_of_mem (show x ∈ S from abs_le.mp hx),g,ite_eq_left hx]
      exact interp s x
    · rw [Set.indicator_of_notMem (show x ∉ S from fun h => hx (abs_le.mpr h)),g,
        ite_eq_right hx,Complex.ofReal_zero,zero_mul]
  have hf' (w : ℝ) (a : ℂ) : Integrable (fun x : ℝ => e (w*x)/a) (volume.restrict (Set.Icc (-1:ℝ) 1)) := by
    unfold e
    exact Continuous.integrableOn_Icc (by fun_prop)
  rw [G,he,integral_indicator measurableSet_Icc]
  unfold H
  have hi : Integrable (fun x : ℝ => e (-s*x)/2 + e ((Real.pi-s)*x)/4)
      (volume.restrict (Set.Icc (-1:ℝ) 1)) := (hf' (-s) 2).add (hf' (Real.pi-s) 4)
  rw [integral_add hi (hf' (-Real.pi-s) 4),integral_add (hf' (-s) 2) (hf' (Real.pi-s) 4),
    integral_div,integral_div,integral_div]
  rw [intfreq,intfreq,intfreq,Real.sinc_neg,
    show -Real.pi-s = -(Real.pi+s) by ring,Real.sinc_neg]
  ring

lemma boundG (h : G 0 = 1) (s : ℝ) : ‖G s‖ ≤ 1 := by
  have h₀ : (∫ x : ℝ, g x) = 1 := by
    apply Complex.ofReal_injective
    simp only [G,e,neg_zero,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
      integral_complex_ofReal] at h
    simpa only [Complex.ofReal_one] using h
  unfold G
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← h₀]
  apply integral_congr_ae
  filter_upwards with x
  have hx : 0 ≤ g x := by unfold g;split <;> positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,e,
    mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma side : G 0 = 1 ∧ G Real.pi = (1 / 2 : ℂ) ∧ G (-Real.pi) = (1 / 2 : ℂ) := by
  have hp : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero,Real.sin_pi,zero_div]
  have hp2 : Real.sinc (Real.pi+Real.pi) = 0 := by
    rw [Real.sinc_of_ne_zero (by positivity),Real.sin_add, Real.sin_pi]
    simp
  rw [sum_form,sum_form,sum_form]
  simp [hp,hp2,sub_neg_eq_add]

lemma explicitG (s : ℝ) (h0 : s ≠ 0) (hp : s ≠ Real.pi) (hn : s ≠ -Real.pi) :
    G s = ((Real.pi ^ 2 * Real.sin s / (s * (Real.pi ^ 2 - s ^ 2)) : ℝ) : ℂ) := by
  have hp' : Real.pi-s ≠ 0 := sub_ne_zero.mpr hp.symm
  have hn' : Real.pi+s ≠ 0 := by intro h; exact hn (by linarith)
  have h₂ : Real.pi^2-s^2 ≠ 0 := by
    rw [sq_sub_sq];exact mul_ne_zero hn' hp'
  have hid : Real.sinc s+Real.sinc (Real.pi-s)/2+Real.sinc (Real.pi+s)/2 =
      Real.pi^2 * Real.sin s / (s*(Real.pi^2-s^2)) := by
    rw [Real.sinc_of_ne_zero h0,Real.sinc_of_ne_zero hp',Real.sinc_of_ne_zero hn',
      Real.sin_pi_sub,Real.sin_add,Real.sin_pi,Real.cos_pi]
    field_simp
    ring
  rw [sum_form,← hid]
  push_cast
  rfl

end SC2
end

open MeasureTheory
namespace SC2

theorem decayG (hsmall : ∀ s : ℝ, ‖G s‖ ≤ 1)
    (he : ∀ s : ℝ, s ≠ 0 → s ≠ Real.pi → s ≠ -Real.pi →
       G s = ((Real.pi ^ 2 * Real.sin s / (s * (Real.pi ^ 2 - s ^ 2)) : ℝ) : ℂ)) :
    ∀ s : ℝ, ‖G s‖ ≤ 100 / (1 + |s|) ^ 3 := by
  intro s
  by_cases hs : |s| ≤ 18 / 5
  · refine (hsmall s).trans ((le_div_iff₀ (by positivity : 0 < (1 + |s|) ^ 3)).mpr ?_)
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + |s| by positivity)
      (show 1 + |s| ≤ 1 + (18:ℝ) / 5 by linarith) 3
    linarith
  have hpi : Real.pi ^ 2 < 10 := by
    nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hsq : 0 < s^2 - Real.pi^2 := by
    nlinarith [sq_abs s]
  have hns : s ≠ 0 := abs_pos.mp (by linarith)
  rw [he s hns (by intro h; rw [h] at hsq; linarith)
      (by intro h; rw [h] at hsq; nlinarith), Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Real.pi),
      abs_of_neg (show Real.pi ^ 2 - s ^ 2 < 0 by linarith)]
  have h1 : |s|^2 * (22/100) ≤ -(Real.pi^2 - s^2) := by nlinarith [sq_abs s]
  have h2 : (1 + |s|)^3 ≤ (23/18*|s|)^3 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : Real.pi^2 * |Real.sin s| ≤ 10 := by
    nlinarith [Real.abs_sin_le_one s, sq_nonneg Real.pi]
  have hu : 0 < |s| := by linarith
  have hv : 0 < -(Real.pi^2 - s^2) := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 10 * (23/18*|s|)^3 := mul_le_mul h3 h2 (by positivity) (by norm_num)
    _ ≤ 100 * (|s| * (|s|^2 * (22/100))) := by
      nlinarith [show 0 ≤ |s|^3 by positivity]
    _ ≤ _ := by gcongr
end SC2
namespace SC2
open MeasureTheory
namespace BWall

lemma osc (a b t : ℝ) (f g : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (ha : f a = 0) (hb : f b = 0) :
    |t| * ‖∫ x in a..b, (f x:ℂ)*e (t*x)‖ = ‖∫ x in a..b, (g x:ℂ)*e (t*x)‖ := by
  let c := Complex.I*(t:ℂ)
  have h₁ : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h₂ : Continuous (fun x : ℝ => e (t*x)) := by unfold e; fun_prop
  have hi : IntervalIntegrable (fun x => (g x : ℂ)*e (t*x)) volume a b :=
    ((Complex.continuous_ofReal.comp hg).mul h₂).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => c*((f x : ℂ)*e (t*x))) volume a b :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp h₁).mul h₂)).intervalIntegrable _ _
  have hd (x : ℝ) (_ : x ∈ Set.uIcc a b) : HasDerivAt (fun x => (f x : ℂ)*e (t*x))
      ((g x:ℂ)*e (t*x)+c*((f x:ℂ)*e (t*x))) x := by
    have he : HasDerivAt (fun x : ℝ => e (t*x)) (e (t*x)*c) x := by
      have h : HasDerivAt (fun y : ℝ => t*y) t x := by
        simpa using (hasDerivAt_id' x).const_mul t
      exact (h.ofReal_comp.const_mul Complex.I).cexp
    convert (hf x).ofReal_comp.mul he using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.add hj)
  change (∫ x in a..b, (g x:ℂ)*e (t*x)+c*((f x:ℂ)*e (t*x))) = _ at h
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,ha,hb] at h
  simp only [Complex.ofReal_zero,zero_mul,sub_zero] at h
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg,norm_mul, show ‖c‖ = |t| by unfold c; simp] at he
  exact he.symm

lemma bounded (a b t M : ℝ) (f : ℝ → ℝ) (hab : a ≤ b) (hu : ∀ x, |f x| ≤ M) :
    ‖∫ x in a..b, (f x:ℂ) * e (t*x)‖ ≤ (b-a)*M := by
  have h : IntervalIntegrable (fun _ : ℝ => M) volume a b := intervalIntegrable_const
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ h).trans_eq ?_
  · exact Filter.Eventually.of_forall fun x _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖e (t*x)‖ = 1 from
        Complex.norm_exp_I_mul_ofReal _,mul_one]
      exact hu x
  · rw [intervalIntegral.integral_const,smul_eq_mul]

lemma twice (a b t M : ℝ) (f g h : ℝ → ℝ) (hab : a ≤ b) (ht : t ≠ 0)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) (hu : ∀ x, |h x| ≤ M)
    (fa : f a = 0) (fb : f b = 0) (ga : g a = 0) (gb : g b = 0) :
    ‖∫ x in a..b, (f x:ℂ) * e (t*x)‖ ≤ (b-a)*M/t^2 := by
  have h₁ : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  rw [le_div_iff₀ (by positivity),mul_comm,← sq_abs t,sq,mul_assoc,
    osc a b t f g hf h₁ fa fb,osc a b t g h hg hc ga gb]
  exact bounded a b t M h hab hu
end BWall
end SC2

noncomputable section
namespace SC2
open MeasureTheory
namespace BWall

def A (d x : ℝ) := (Real.cos (Real.pi*x)+Real.cos (Real.pi*d))/2
def A' (x : ℝ) := -Real.sin (Real.pi*x)*Real.pi/2
def A'' (x : ℝ) := -Real.cos (Real.pi*x)*Real.pi^2/2

lemma da (d x : ℝ) : HasDerivAt (A d) (A' x) x := by
  have hh : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  exact (hh.cos.add_const _).div_const _

lemma da' (x : ℝ) : HasDerivAt A' (A'' x) x := by
  have hh : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  convert (hh.sin.neg.mul_const Real.pi).div_const 2 using 1
  · rfl
  · unfold A'';ring

lemma abound (d x : ℝ) : |A d x| ≤ 1 := by
  unfold A
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((abs_add_le _ _).trans
    (by linarith only [Real.abs_cos_le_one (Real.pi*x), Real.abs_cos_le_one (Real.pi*d)]))

lemma ends (d : ℝ) : A d (|d|-1) = 0 ∧ A d (1-|d|) = 0 := by
  have he : Real.cos (Real.pi*|d|) = Real.cos (Real.pi*d) := by
    rw [← Real.cos_abs (Real.pi*d),abs_mul,abs_of_pos Real.pi_pos]
  unfold A
  rw [mul_sub,mul_one,Real.cos_sub_pi,mul_sub,mul_one,Real.cos_pi_sub,he]
  simp

lemma rep (d x : ℝ) : g (x+d)*g (x-d) =
    (Set.Icc (|d|-1) (1-|d|)).indicator (fun x => (A d x)^2) x := by
  have hm : |x+d| ≤ 1 ∧ |x-d| ≤ 1 ↔ x ∈ Set.Icc (|d|-1) (1-|d|) := by
    rw [abs_le,abs_le,Set.mem_Icc]
    rcases le_total 0 d with h|h
    · rw [abs_of_nonneg h]
      constructor <;> intro he <;> constructor <;> first | linarith | constructor <;> linarith
    · rw [abs_of_nonpos h]
      constructor <;> intro he <;> constructor <;> first | linarith | constructor <;> linarith
  by_cases hu : |x+d| ≤ 1 ∧ |x-d| ≤ 1
  · rw [Set.indicator_of_mem (hm.mp hu)]
    simp only [g,ite_eq_left hu.1,ite_eq_left hu.2,A,Real.cos_add_cos,← mul_add,← mul_sub]
    ring
  · rw [Set.indicator_of_notMem (mt hm.mpr hu)]
    by_cases hh : |x+d| ≤ 1
    · simp [g,show ¬ |x-d| ≤ 1 from fun hx => hu ⟨hh,hx⟩]
    · simp [g,hh]

lemma b_int (r : ℤ) (d : ℝ) : b r d =
    ∫ x in Set.Ioc (|d|-1) (1-|d|), (((A d x)^2:ℝ):ℂ)*e (-2*Real.pi*(r:ℝ)*x) := by
  rw [← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [rep]
  by_cases h : x ∈ Set.Icc (|d|-1) (1-|d|)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,Complex.ofReal_zero,zero_mul]

lemma shifted (d t : ℝ) (hd : |d| ≤ 1) (ht : t ≠ 0) :
    ‖∫ x in (|d|-1)..(1-|d|), (((A d x)^2:ℝ):ℂ) * e (t*x)‖ ≤
      ((1-|d|)-(|d|-1))*(2*Real.pi^2)/t^2 := by
  let S := fun x => 2*A d x*A' x
  let R := fun x => 2*A' x*A' x+2*A d x*A'' x
  have hs (x : ℝ) : HasDerivAt (fun x => (A d x)^2) (S x) x := by
    have h := (da d x).pow 2
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at h
    exact h
  have hr (x : ℝ) : HasDerivAt S (R x) x := ((da d x).const_mul 2).mul (da' x)
  have hr' : Continuous R := by unfold R A A' A'';fun_prop
  obtain ⟨h₁,h₂⟩ := ends d
  apply twice _ _ _ _ _ S R (by linarith) ht hs hr hr'
  · intro x
    have h₃ : |A' x| ≤ Real.pi/2 := by
      unfold A'
      rw [abs_div,abs_mul,abs_neg,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left Real.pi_pos.le
        (Real.abs_sin_le_one _)) (by norm_num)
    have h₄ : |A'' x| ≤ Real.pi^2/2 := by
      unfold A''
      rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg Real.pi),abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _)
        (Real.abs_cos_le_one _)) (by norm_num)
    unfold R
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*(Real.pi/2)*(Real.pi/2)+2*1*(Real.pi^2/2) := by
        have hw := abound d x
        gcongr
      _ ≤ _ := by nlinarith [sq_nonneg Real.pi]
  · simp [h₁]
  · simp [h₂]
  · simp [S,h₁]
  · simp [S,h₂]

end BWall

open BWall in
theorem decayB (r : ℤ) (d : ℝ) : (1 ≤ |d| → b r d = 0) ∧
    ‖b r d‖ ≤ 100 / (1 + |(r : ℝ)|) ^ 2 := by
  have h0 (hd : 1 ≤ |d|) : b r d = 0 := by
    rw [b_int,Set.Ioc_eq_empty_of_le (by linarith)]
    simp
  refine ⟨h0,?_⟩
  rcases le_total 1 |d| with hd | hd
  · rw [h0 hd,norm_zero]; positivity
  rw [b_int,← intervalIntegral.integral_of_le (by linarith : |d|-1 ≤ 1-|d|)]
  by_cases hr : r = 0
  · refine (bounded _ _ _ 1 _ (by linarith) ?_).trans ?_
    · intro x
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abound d x)
    · simp only [hr,Int.cast_zero,abs_zero,add_zero,one_pow,div_one]
      linarith [abs_nonneg d]
  have hr' : (1:ℝ) ≤ |(r:ℝ)| := by exact_mod_cast Int.one_le_abs hr
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  refine (shifted d _ hd (by exact mul_ne_zero (by positivity) hn)).trans ?_
  calc
    _ ≤ 2 * (2*Real.pi^2)/(-2*Real.pi*(r:ℝ))^2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg d])
        (by positivity)) (sq_nonneg _)
    _ = 1/|(r:ℝ)|^2 := by rw [sq_abs];field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hr',sq_nonneg (|(r:ℝ)|-1)]

end SC2
end

theorem Conjectures.TriangleLogSaving.Sr45Cut2 : (
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
let G : ℝ → ℂ := fun s => ∫ x : ℝ, (g x : ℂ) * e (-s * x)
let b : ℤ → ℝ → ℂ := fun r d =>
  ∫ x : ℝ, ((g (x + d) * g (x - d) : ℝ) : ℂ) * e (-2 * Real.pi * (r : ℝ) * x)
(G 0 = 1 ∧ G Real.pi = (1 / 2 : ℂ) ∧ G (-Real.pi) = (1 / 2 : ℂ)) ∧
(∀ s : ℝ, s ≠ 0 → s ≠ Real.pi → s ≠ -Real.pi →
  G s = ((Real.pi ^ 2 * Real.sin s / (s * (Real.pi ^ 2 - s ^ 2)) : ℝ) : ℂ)) ∧
(∀ s : ℝ, ‖G s‖ ≤ 100 / (1 + |s|) ^ 3) ∧
(∀ (r : ℤ) (d : ℝ), (1 ≤ |d| → b r d = 0) ∧ ‖b r d‖ ≤ 100 / (1 + |(r : ℝ)|) ^ 2)
) := by
  exact ⟨SC2.side, SC2.explicitG, SC2.decayG (SC2.boundG SC2.side.1) SC2.explicitG, SC2.decayB⟩


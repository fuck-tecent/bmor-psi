import Conjectures.Goldbach.Ogp04BoxesMain.Means

/- Lorentz -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory
open scoped FourierTransform

def kernel (r t : ℝ) := 2*r/(r^2+(2*π*t)^2)
def lap (r u : ℝ) : ℂ := Complex.exp (↑(-r * |u|):ℂ)

lemma kernel_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < kernel r t := by
  unfold kernel
  positivity

lemma kernel_int {r : ℝ} (hr : 1 ≤ r) : Integrable (kernel r) := by
  have h0 : 0 < r := by linarith
  refine (integrable_inv_one_add_sq.const_mul (2*r)).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact (show Continuous (kernel r) by unfold kernel; fun_prop (disch := intro x; positivity)).aestronglyMeasurable
  intro t
  rw [Real.norm_of_nonneg (kernel_pos h0 _).le,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [mul_pow]
  have hp : 1 ≤ (2*π)^2 := one_le_pow₀ (by linarith [pi_gt_three])
  exact add_le_add (one_le_pow₀ hr) (le_mul_of_one_le_left (sq_nonneg _) hp)

lemma lap_sides {r : ℝ} (hr : 0 < r) (t : ℝ) :
    let f (x : ℝ) := Complex.exp (↑(-2*π*x*t) * Complex.I) * lap r x
    Integrable f ∧ (∫ x, f x) = (kernel r t:ℂ) := by
  intro f
  let a : ℂ := ↑r - ↑(2*π*t) * Complex.I
  let b : ℂ := -↑r - ↑(2*π*t) * Complex.I
  have ha : 0 < a.re := by simp [a,hr]
  have hb : b.re < 0 := by simp [b,hr]
  have h1 : Set.EqOn f (fun x : ℝ => Complex.exp (a * x)) (Set.Iic 0) := by
    intro x hx
    unfold f lap a
    rw [← Complex.exp_add,abs_of_nonpos hx]
    congr 1
    push_cast
    ring
  have h2 : Set.EqOn f (fun x : ℝ => Complex.exp (b * x)) (Set.Ioi 0) := by
    intro x hx
    unfold f lap b
    rw [← Complex.exp_add,abs_of_pos hx]
    congr 1
    push_cast
    ring
  have hfi : Integrable f := by
    rw [← integrableOn_univ,← (show Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ from Set.Iic_union_Ioi),integrableOn_union]
    exact ⟨(integrableOn_exp_mul_complex_Iic ha 0).congr_fun h1.symm measurableSet_Iic,
      (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun h2.symm measurableSet_Ioi⟩
  refine ⟨hfi,?_⟩
  rw [← integral_add_compl measurableSet_Iic hfi,Set.compl_Iic,
    setIntegral_congr_fun measurableSet_Iic h1,setIntegral_congr_fun measurableSet_Ioi h2,
    integral_exp_mul_complex_Iic ha,integral_exp_mul_complex_Ioi hb]
  have ha' : a ≠ 0 := by intro he; simp [he] at ha
  have hb' : b ≠ 0 := by intro he; simp [he] at hb
  have hd : ((r^2+(2*π*t)^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_zero,mul_zero,mul_zero,Complex.exp_zero,kernel,Complex.ofReal_div,eq_div_iff hd]
  field_simp
  unfold a b
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma lap_fourier {r : ℝ} (hr : 0 < r) :
    𝓕 (lap r) = fun t => (kernel r t : ℂ) := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul]
  exact (lap_sides hr t).2

lemma kernel_transform {r : ℝ} (hr : 1 ≤ r) (x : ℝ) :
    (∫ t : ℝ, Complex.exp (↑(-2*π*t*x)*Complex.I) * (kernel r t:ℂ)) =
      (exp (-r*|x|):ℂ) := by
  have hr0 : 0 < r := by linarith
  have h1 : Integrable (lap r) := by simpa using (lap_sides hr0 0).1
  have h2 : Integrable (𝓕 (lap r)) := by
    rw [lap_fourier hr0]
    exact (kernel_int hr).ofReal
  have h3 := h1.fourierInv_fourier_eq h2
    ((show Continuous (lap r) by unfold lap; fun_prop).continuousAt (x:=-x))
  rw [lap_fourier hr0,Real.fourierInv_eq_fourier_neg,neg_neg,Real.fourier_real_eq_integral_exp_smul,
    lap,abs_neg,← Complex.ofReal_exp] at h3
  exact h3

end B2.Polar
end

/- Spectral -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

def sig (t : ℝ) (d : G) := Complex.exp (↑(-2*π*t*log (N d)) * Complex.I)
def sp (S : Finset G) (a : G → ℂ) (t : ℝ) := ∑ d ∈ S, a d * sig t d
def innerK (r : ℝ) (S : Finset G) (a : G → ℂ) :=
  ∑ d ∈ S, ∑ e ∈ S, (a d * star (a e)) * (exp (-r*|log (N d)-log (N e)|) : ℂ)

lemma sig_eq (t : ℝ) (d : G) : sig t d = arch 0 (-(2*π*t)) d := by
  unfold sig arch
  congr 1
  push_cast
  ring

lemma sig_one (t : ℝ) (d : G) : ‖sig t d‖ = 1 := by simp [sig,Complex.norm_exp]

lemma sig_pair (t : ℝ) (d e : G) :
    sig t d * star (sig t e) = Complex.exp (↑(-2*π*t*(log (N d)-log (N e))) * Complex.I) := by
  rw [sig,sig,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma sq_to_mul (a : ℂ) : ((‖a‖^2:ℝ):ℂ) = a * star a := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma sp_int {r : ℝ} (hr : 1 ≤ r) (S : Finset G) (a : G → ℂ) :
    Integrable (fun t => kernel r t * ‖sp S a t‖^2) := by
  have hr0 : 0 < r := by linarith
  have hc : Continuous (fun t => ‖sp S a t‖^2) := by unfold sp sig; fun_prop
  refine ((kernel_int hr).mul_const ((∑ d ∈ S, ‖a d‖)^2)).mono'
    ((kernel_int hr).aestronglyMeasurable.mul hc.aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
  intro t
  have h := kernel_pos hr0 t
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h.le
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [norm_mul,sig_one,mul_one]

lemma kernel_mass {r : ℝ} (hr : 1 ≤ r) : ∫ t, kernel r t = 1 := by
  have he := kernel_transform hr 0
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,abs_zero,
    Real.exp_zero,Complex.ofReal_one] at he
  exact_mod_cast he

lemma sp_formula {r : ℝ} (hr : 1 ≤ r) (S : Finset G) (a : G → ℂ) :
    ((∫ t, kernel r t * ‖sp S a t‖^2 : ℝ):ℂ) = innerK r S a := by
  let H (d e : G) (t : ℝ) := (a d * star (a e)) * (sig t d * star (sig t e) * (kernel r t:ℂ))
  have hi (d e : G) : Integrable (H d e) := by
    apply Integrable.const_mul
    refine (kernel_int hr).mono' ?_ (Filter.Eventually.of_forall ?_)
    · have h1 : Continuous (fun t => sig t d * star (sig t e)) := by unfold sig; fun_prop
      exact h1.aestronglyMeasurable.mul (kernel_int hr).ofReal.aestronglyMeasurable
    intro t
    rw [norm_mul,norm_mul,norm_star,sig_one,sig_one,one_mul,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (kernel_pos (by linarith) t).le]
  have he (t : ℝ) : ((kernel r t * ‖sp S a t‖^2:ℝ):ℂ) =
      ∑ d ∈ S, ∑ e ∈ S, H d e t := by
    rw [Complex.ofReal_mul,sq_to_mul]
    simp only [sp,star_sum,star_mul,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by unfold H; ring
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => hi d e))]
  unfold innerK
  refine sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum _ (fun e _ => hi d e)]
  refine sum_congr rfl fun e _ => ?_
  unfold H
  simp_rw [sig_pair]
  rw [integral_const_mul,kernel_transform hr]

end B2.Polar
end

/- Energy -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

lemma norm_decay {r : ℝ} (hr : 1 ≤ r) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    exp (-r*|log a-log b|) ≤ a/b := by
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log ha hab)),← le_log_iff_exp_le
    (div_pos ha (ha.trans_le hab)),log_div ha.ne' (ha.trans_le hab).ne']
  nlinarith [log_le_log ha hab]

lemma ordered_square (S : Finset G) (w : G → G → ℝ)
    (hw : ∀ d e, w d e = w e d) (hp : ∀ d e, 0 ≤ w d e) :
    (∑ d ∈ S, ∑ e ∈ S, w d e) ≤ 2*∑ d ∈ S, ∑ e ∈ S with N e ≤ N d, w d e := by
  let f (d e : G) := if N e ≤ N d then w d e else 0
  have he (d e : G) : w d e ≤ f d e + f e d := by
    unfold f
    rw [hw e d]
    split_ifs <;> linarith [hp d e]
  simp only [sum_filter,two_mul]
  apply le_trans (sum_le_sum (s:=S) fun d _ => sum_le_sum (s:=S) fun e _ => he d e)
  simp only [sum_add_distrib]
  exact add_le_add le_rfl (le_of_eq (sum_comm (f:=fun d e => f e d)))

def logCoeff (F : G → ℂ) (d : G) := F d * ((log (N d)/N d : ℝ):ℂ)

lemma logCoeff_norm {F : G → ℂ} (hf : Mult F) {d : G} (hd : 1 ≤ N d) :
    ‖logCoeff F d‖ ≤ log (N d)/N d := by
  have hh := log_nonneg hd
  have hn : 0 < N d := by linarith
  rw [logCoeff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (hf.2.1 _)

lemma prime_sp :
    ∃ C : ℝ, 0 < C ∧ ∀ {z r : ℝ}, 5 ≤ z → 1 ≤ r →
    ∀ {F : G → ℂ}, Mult F →
    (∫ t, kernel r t * ‖sp (primesAt z) (logCoeff F) t‖^2) ≤ C*log z := by
  obtain ⟨C,hC,ht⟩ := theta_bound
  obtain ⟨D,hD,hu⟩ := theta_cost
  refine ⟨2*C*D,by positivity,?_⟩
  intro z r hz hr F hf
  let S := primesAt z
  let a := logCoeff F
  let w (d e : G) := ‖a d‖*‖a e‖ * exp (-r*|log (N d)-log (N e)|)
  have he (d e : G) : w d e = w e d := by
    unfold w
    rw [abs_sub_comm,mul_comm ‖a d‖]
  have hn (d : G) (hd : d ∈ S) : 2 ≤ N d := p_two (primary_at hd).2
  have hrow (d : G) (hd : d ∈ S) :
      (∑ e ∈ S with N e ≤ N d, w d e) ≤ C*(log (N d)/N d) := by
    let U := S.filter (fun e => N e ≤ N d)
    have hd1 : 1 ≤ N d := by linarith [hn d hd]
    have hd0 : 0 < N d := by linarith
    have hsub : U ⊆ primesAt (N d) := by
      intro e he
      obtain ⟨he,hne⟩ := mem_filter.mp he
      exact mem_gPrimaryPrimes.mpr ⟨primary_at he,Nat.le_floor (by rwa [← norm_nat])⟩
    have hb : (∑ e ∈ U, log (N e)) ≤ C*N d :=
      (sum_le_sum_of_subset_of_nonneg hsub fun e h _ =>
        log_nonneg (by linarith [p_two (primary_at h).2])).trans (ht _ (hn d hd))
    have h' := log_nonneg hd1
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ log (N d)/N d/N d)).trans_eq (by field_simp))
    rw [mul_sum]
    refine sum_le_sum fun e he' => ?_
    obtain ⟨he',hne⟩ := mem_filter.mp he'
    have he1 : 1 ≤ N e := by linarith [hn e he']
    have he0 : 0 < N e := by linarith
    have he2 := log_nonneg he1
    unfold w a
    rw [abs_sub_comm]
    refine (mul_le_mul (mul_le_mul (logCoeff_norm hf hd1) (logCoeff_norm hf he1)
      (norm_nonneg _) (by positivity)) (norm_decay hr he0 hne) (exp_pos _).le (by positivity)).trans_eq ?_
    field_simp
  have hh := (ordered_square S w he (by intro d e; unfold w; positivity)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum hrow) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_sum] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hu z hz) hC.le) (by norm_num : (0:ℝ) ≤ 2))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,sp_formula hr]
  refine le_trans ?_ (hh'.trans_eq (by ring))
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

end B2.Polar
end

/- Hardy -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

def bowl (b : ℝ) (a : G → ℂ) (d : G) (u : ℝ) :=
  stepFn (Set.Ioc 0 (b/N d)) (a d * (N d:ℂ)^2) u
def hardy (b : ℝ) (a : G → ℂ) (S : Finset G) (u : ℝ) :=
  ∑ d ∈ S, bowl b a d u

lemma hardy_kernel {x y b : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    x^2*y^2*(min (b/x) (b/y))^4 = b^4*exp (-2*|log x - log y|) := by
  have h {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
      s^2*t^2*(min (b/s) (b/t))^4 = b^4*exp (-2*|log s - log t|) := by
    have ht := hs.trans_le hst
    rw [min_eq_right (div_le_div_of_nonneg_left hb.le hs hst),
      abs_of_nonpos (sub_nonpos.mpr (log_le_log hs hst)),
      show -2 * -(log s - log t) = (↑(2:ℕ):ℝ)*(log s-log t) by push_cast; ring,
      exp_nat_mul,exp_sub,exp_log hs,exp_log ht]
    field_simp
  rcases le_total x y with h1|h1
  · exact h hx h1
  rw [mul_comm (x^2),min_comm,abs_sub_comm]
  exact h hy h1

def cross (b : ℝ) (a : G → ℂ) (d e : G) (u : ℝ) :=
  bowl b a d u * star (bowl b a e u) * (u:ℂ)^3

lemma cross_eq (b : ℝ) (a : G → ℂ) (d e : G) :
    cross b a d e = (Set.Ioc 0 (min (b/N d) (b/N e))).indicator
      (fun u : ℝ => a d * star (a e) * (N d:ℂ)^2 * (N e:ℂ)^2 * (u:ℂ)^3) := by
  funext u
  unfold cross bowl stepFn
  simp only [Set.indicator,Set.mem_Ioc,le_min_iff]
  have h : star (a e * (N e:ℂ)^2) = star (a e) * (N e:ℂ)^2 := by
    rw [Complex.star_def,map_mul,map_pow,Complex.conj_ofReal]
  by_cases hu : 0 < u <;> by_cases h1 : u ≤ b/N d <;> by_cases h2 : u ≤ b/N e <;>
    simp only [hu,h1,h2,true_and,false_and,ite_true,ite_false,h,star_zero] <;> ring

lemma cross_int (b : ℝ) (a : G → ℂ) (d e : G) : Integrable (cross b a d e) := by
  rw [cross_eq,integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun u : ℝ =>
    a d * star (a e) * (N d:ℂ)^2 * (N e:ℂ)^2 * (u:ℂ)^3) by fun_prop).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

lemma cross_eval {b : ℝ} (hb : 0 < b) (a : G → ℂ) {d e : G} (hd : d ≠ 0) (he : e ≠ 0) :
    (∫ u, cross b a d e u) = ((b^4/4:ℝ):ℂ) * ((a d * star (a e)) *
      (exp (-2*|log (N d)-log (N e)|) : ℂ)) := by
  have hd' := npos hd
  have he' := npos he
  let m := min (b/N d) (b/N e)
  have hm : 0 ≤ m := le_min (by positivity) (by positivity)
  have h1 : (∫ u in Set.Ioc 0 m, (u:ℂ)^3) = ((m^4/4:ℝ):ℂ) := by
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal,← intervalIntegral.integral_of_le hm,integral_pow]
    norm_num
  rw [cross_eq,integral_indicator measurableSet_Ioc,integral_const_mul,h1]
  have hh : N d^2 * N e^2 * m^4 = b^4 * exp (-2*|log (N d)-log (N e)|) :=
    hardy_kernel hb hd' he'
  have hh' := congrArg Complex.ofReal hh
  push_cast at hh' ⊢
  linear_combination (a d * star (a e)/4) * hh'

lemma hardy_expand (b : ℝ) (a : G → ℂ) (S : Finset G) (u : ℝ) :
    ((‖hardy b a S u‖^2 * u^3:ℝ):ℂ) = ∑ d ∈ S, ∑ e ∈ S, cross b a d e u := by
  rw [Complex.ofReal_mul,sq_to_mul,Complex.ofReal_pow]
  simp only [hardy,star_sum,sum_mul]
  simp only [mul_sum,sum_mul,cross]

lemma hardy_int (b : ℝ) (a : G → ℂ) (S : Finset G) :
    Integrable (fun u => ‖hardy b a S u‖^2 * u^3) := by
  have h : Integrable (fun u => ((‖hardy b a S u‖^2 * u^3:ℝ):ℂ)) := by
    simp_rw [hardy_expand]
    exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => cross_int _ _ _ _
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using h.re

lemma hardy_eval {b : ℝ} (hb : 0 < b) (a : G → ℂ) {S : Finset G} (hs : ∀ d ∈ S, d ≠ 0) :
    (∫ u, ‖hardy b a S u‖^2 * u^3) =
      b^4/4 * ∫ t, kernel 2 t * ‖sp S a t‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_mul,sp_formula (by norm_num : (1:ℝ) ≤ 2)]
  simp_rw [hardy_expand]
  rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => cross_int b a d e)),
    innerK,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [integral_finsetSum _ (fun e _ => cross_int b a d e),mul_sum]
  exact sum_congr rfl fun e he => cross_eval hb a (hs d hd) (hs e he)

end B2.Polar
end

/- Spatial -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

def winSum (S : Finset G) (F : G → ℂ) (u : ℝ) :=
  ∑ d ∈ S, stepFn (smoothWin d) (F d * (4*(N d:ℂ))) u
def weighted (F : G → ℂ) (d : G) := F d * (log (N d):ℂ)

lemma log_bowl {S : Finset G} (hs : ∀ d ∈ S, d ≠ 0) (F : G → ℂ) (u : ℝ) :
    winSum S (weighted F) u =
      4*(hardy (5/4) (logCoeff F) S u - hardy 1 (logCoeff F) S u) := by
  unfold winSum hardy
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hn := npos (hs d hd)
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  have he : 5/(4*N d) = (5/4)/N d := by ring
  have hle : 1/N d ≤ (5/4)/N d := div_le_div_of_nonneg_right (by norm_num) hn.le
  have h1 : 0 < 1/N d := by positivity
  unfold bowl stepFn smoothWin
  simp only [Set.indicator,Set.mem_Ioc,he]
  split_ifs <;> try simp only [sub_self,mul_zero,sub_zero]
  all_goals try solve | exfalso; grind
  unfold logCoeff weighted
  push_cast
  field_simp

lemma hardy_nonneg (b : ℝ) (a : G → ℂ) (S : Finset G) (u : ℝ) :
    0 ≤ ‖hardy b a S u‖^2 * u^3 := by
  by_cases hu : 0 < u
  · positivity
  simp [hardy,bowl,stepFn,Set.indicator,hu]

lemma win_int {Y : ℝ} {S : Finset G} (F : G → ℂ) (hy : 0 < Y) :
    IntegrableOn (fun u => ‖winSum S F u‖^2 * u^3) (spanY Y) :=
  step_sq hy smoothWin (fun _ => measurableSet_Ioc) _ (continuousOn_id.pow 3)

lemma log_energy {Y : ℝ} (hy : 0 < Y) {S : Finset G} (hs : ∀ d ∈ S, d ≠ 0) (F : G → ℂ) :
    (∫ u in spanY Y, ‖winSum S (weighted F) u‖^2 * u^3) ≤
      100 * ∫ t, kernel 2 t * ‖sp S (logCoeff F) t‖^2 := by
  let a := logCoeff F
  let V (b u : ℝ) := ‖hardy b a S u‖^2 * u^3
  have hh : Integrable (fun u => 32*(V (5/4) u + V 1 u)) :=
    ((hardy_int _ _ _).add (hardy_int _ _ _)).const_mul _
  have hu (u : ℝ) (hu : u ∈ spanY Y) :
      ‖winSum S (weighted F) u‖^2 * u^3 ≤ 32*(V (5/4) u + V 1 u) := by
    have h0 := lt_trans (by positivity : 0 < 1/Y) hu.1
    rw [log_bowl hs,norm_mul,Complex.norm_ofNat,mul_pow]
    unfold V
    rw [← add_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    let x := hardy (5/4) a S u
    let y := hardy 1 a S u
    change 4^2*‖x-y‖^2 ≤ 32*(‖x‖^2 + ‖y‖^2)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2,sq_nonneg (‖x‖-‖y‖)]
  have h0 : ∀ u, 0 ≤ 32*(V (5/4) u + V 1 u) := fun u => mul_nonneg (by norm_num)
    (add_nonneg (hardy_nonneg _ _ _ _) (hardy_nonneg _ _ _ _))
  refine (setIntegral_mono_on (win_int _ hy) hh.integrableOn measurableSet_Ioc hu).trans ?_
  refine (setIntegral_le_integral hh (Filter.Eventually.of_forall h0)).trans ?_
  unfold V
  rw [integral_const_mul,integral_add (hardy_int _ _ _) (hardy_int _ _ _),
    hardy_eval (by norm_num : (0:ℝ)<5/4) _ hs,hardy_eval zero_lt_one _ hs]
  have hn : 0 ≤ ∫ t, kernel 2 t * ‖sp S a t‖^2 :=
    integral_nonneg fun _ => mul_nonneg (kernel_pos (by norm_num) _).le (sq_nonneg _)
  unfold a at *
  linarith

end B2.Polar
end

/- Local -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

def Covers (S P : Finset G) (Y : ℝ) :=
  (∀ d ∈ S, IsPrimary d ∧ gPrimeFactors d ⊆ P) ∧ soft P (2*Y) ⊆ S

lemma elem_one {d : G} (h : d ≠ 0) : 1 ≤ N d := by
  rw [norm_nat]
  exact_mod_cast (gnorm_pos_iff d).mpr h

lemma win_scale {d : G} (hd : d ≠ 0) {u : ℝ} (hu : u ∈ smoothWin d) :
    1 < u*N d ∧ u*N d ≤ 5/4 := by
  have hp := npos hd
  exact ⟨(div_lt_iff₀ hp).mp hu.1,(le_div_iff₀ hp).mp
    (show u ≤ 5/4/N d by rw [show 5/4/N d = 5/(4*N d) by ring]; exact hu.2)⟩

lemma win_point {S : Finset G} {F : G → ℂ} {u A : ℝ} (hu : 0 < u) (ha : 0 ≤ A)
    (hs : ∀ d ∈ S, d ≠ 0) (hf : ∀ d ∈ S, u ∈ smoothWin d → ‖F d‖ ≤ A) :
    ‖winSum S F u‖ ≤ 320*A/u^2 := by
  let V := S.filter (fun d => u ∈ smoothWin d)
  have hv : V ⊆ S := filter_subset _ _
  have hu' (d : G) (hd : d ∈ V) : N d ≤ 2/u := by
    have h := (win_scale (hs d (hv hd)) (mem_filter.mp hd).2).2
    rw [le_div_iff₀ hu,mul_comm]
    linarith
  have hc : (V.card:ℝ) ≤ 16*(2/u) :=
    (Nat.cast_le.mpr (card_le_card (show V ⊆ nzDisc (2/u) from fun d hd =>
      (nz_mem (by positivity)).mpr ⟨hs d (hv hd),hu' d hd⟩))).trans (nz_bound (by positivity))
  unfold winSum
  rw [← sum_subset hv]
  · have hi (d : G) (hd : d ∈ V) :
        ‖stepFn (smoothWin d) (F d * (4*(N d:ℂ))) u‖ ≤ A*(4*(2/u)) := by
      have hd' := (mem_filter.mp hd).2
      rw [stepFn,Set.indicator_of_mem hd',norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
        Real.norm_of_nonneg (npos (hs d (hv hd))).le]
      exact mul_le_mul (hf d (hv hd) hd') (mul_le_mul_of_nonneg_left (hu' d hd) (by norm_num))
        (by have := npos (hs d (hv hd)); positivity) ha
    refine (norm_sum_le_of_le V hi).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A*(4*(2/u)))).trans ?_
    field_simp
    linarith
  · exact fun _ hd h => Set.indicator_of_notMem (fun h' => h (mem_filter.mpr ⟨hd,h'⟩)) _

lemma win_switch {S : Finset G} {Y z : ℝ} (hy : 1 ≤ Y) (hs : Covers S (primesAt z) Y)
    (F : G → ℂ) {u : ℝ} (hu : 2/Y < u) :
    smallSum Y z F u = winSum S F u := by
  have hy0 : 0 < Y := by linarith
  have hsub : soft (primesAt z) Y ⊆ S := by
    refine Subset.trans ?_ hs.2
    intro d hd
    obtain ⟨⟨hd,h1⟩,h2⟩ := (soft_mem hy0.le).mp hd
    exact (soft_mem (by positivity)).mpr ⟨⟨hd,by linarith⟩,h2⟩
  refine sum_subset hsub ?_
  intro d hd hd'
  apply Set.indicator_of_notMem
  intro h
  obtain ⟨h1,h2⟩ := hs.1 _ hd
  have h3 := (win_scale (isPrimary_ne_zero h1) h).2
  have h4 := (div_lt_iff₀ hy0).mp hu
  have hu0 : 0 < u := (by positivity : 0 < 2/Y).trans hu
  exact hd' ((soft_mem hy0.le).mpr ⟨⟨h1,(mul_le_mul_iff_right₀ hu0).mp (by linarith)⟩,h2⟩)

lemma log_compare {S : Finset G} (hs : ∀ d ∈ S, d ≠ 0) {F : G → ℂ}
    (hf : Mult F) {u : ℝ} (hu : 0 < u) :
    ‖(-log u:ℂ) * winSum S F u - winSum S (weighted F) u‖ ≤ 320*1/u^2 := by
  let W (d : G) := F d * ((-log u - log (N d):ℝ):ℂ)
  have he : (-log u:ℂ) * winSum S F u - winSum S (weighted F) u = winSum S W u := by
    unfold winSum
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold stepFn Set.indicator weighted W
    split <;> push_cast <;> ring
  rw [he]
  apply win_point hu zero_le_one hs
  intro d hd hw
  obtain ⟨h1,h2⟩ := win_scale (hs d hd) hw
  have hn := npos (hs d hd)
  unfold W
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    show -log u - log (N d) = -log (u*N d) by rw [log_mul hu.ne' hn.ne']; ring,
    abs_neg,abs_of_nonneg (log_nonneg h1.le)]
  exact (mul_le_of_le_one_left (log_nonneg h1.le) (hf.2.1 _)).trans
    (by linarith [log_le_sub_one_of_pos (show 0 < u*N d by positivity)])

end B2.Polar
end

/- Major -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

def tollFn (a b c u : ℝ) := (Set.Ioc a b).indicator (fun v => c/v) u

lemma toll_pos' {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (b u : ℝ) : 0 ≤ tollFn a b c u := by
  unfold tollFn Set.indicator
  split
  · rename_i h
    exact div_nonneg hc (ha.trans h.1).le
  · exact le_rfl

lemma toll_eval {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (c : ℝ) :
    Integrable (tollFn a b c) ∧ (∫ u, tollFn a b c u) = c*(log b-log a) := by
  have hn (u : ℝ) (hu : u ∈ Set.Icc a b) := (ha.trans_le hu.1).ne'
  have h : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc a b) := continuousOn_id.inv₀ hn
  unfold tollFn
  simp only [div_eq_mul_inv]
  rw [integrable_indicator_iff measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    integral_const_mul,← intervalIntegral.integral_of_le hb]
  refine ⟨(h.const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=log)
    (fun u hu => hasDerivAt_log (hn u (by rwa [Set.uIcc_of_le hb] at hu)))
    (h.intervalIntegrable_of_Icc hb)]

def bill (Y U A : ℝ) (u : ℝ) :=
  tollFn (1/Y) 2 1 u + tollFn (1/Y) (2/Y) (U^2) u + tollFn (exp (-A)) 2 (A^2) u

lemma bill_nn {Y : ℝ} (hy : 0 < Y) (U A u : ℝ) : 0 ≤ bill Y U A u := add_nonneg (add_nonneg (toll_pos' (by positivity) zero_le_one _ _)
    (toll_pos' (by positivity) (sq_nonneg _) _ _)) (toll_pos' (exp_pos _) (sq_nonneg _) _ _)

lemma bill_integral {Y U A : ℝ} (hy : 1 ≤ Y) (hu : log Y ≤ U) (ha : 1 ≤ A) (hau : A ≤ U) :
    Integrable (bill Y U A) ∧ (∫ u, bill Y U A u) ≤ 3*U^2+2*A^3 := by
  have hy0 : 0 < Y := by linarith
  obtain ⟨hi,hi'⟩ := toll_eval (show 0 < 1/Y by positivity) (show 1/Y ≤ 2 by
    rw [div_le_iff₀ hy0]; linarith) 1
  obtain ⟨hj,hj'⟩ := toll_eval (show 0 < 1/Y by positivity)
    (div_le_div_of_nonneg_right (show (1:ℝ) ≤ 2 by norm_num) hy0.le) (U^2)
  obtain ⟨hk,hk'⟩ := toll_eval (exp_pos (-A))
    (show exp (-A) ≤ 2 from (exp_le_one_iff.mpr (by linarith)).trans (by norm_num)) (A^2)
  refine ⟨(hi.add hj).add hk,?_⟩
  unfold bill
  have hab : Integrable (fun u => tollFn (1/Y) 2 1 u + tollFn (1/Y) (2/Y) (U^2) u) := hi.add hj
  rw [integral_add hab hk,integral_add hi hj,hi',hj',hk',
    log_exp,log_div (by norm_num) hy0.ne',log_div (by norm_num) hy0.ne',log_one]
  have h1 := log_two_rng.2
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg U),mul_le_mul_of_nonneg_left h1 (sq_nonneg A),
    mul_le_mul_of_nonneg_left ha (sq_nonneg A)]

lemma win_price {Y U A z : ℝ} (hy : 1 ≤ Y) (hu : log Y ≤ U) (ha : 1 ≤ A) (hau : A ≤ U)
    {S : Finset G} (hs : Covers S (primesAt z) Y) {F : G → ℂ} (hf : Mult F)
    {u : ℝ} (h : u ∈ spanY Y) :
    ‖smallSum Y z F u‖^2 * price A u ≤
      2000000 * bill Y U A u + 18 * (‖winSum S (weighted F) u‖^2 * u^3) := by
  have hy0 : 0 < Y := by linarith
  have hu0 := lt_trans (by positivity : 0 < 1/Y) h.1
  have hw := wall_pos (by linarith : 0 < A) hu0 h.2
  have h1 := log_two_rng.2
  have hb : ‖smallSum Y z F u‖ ≤ 320*1/u^2 :=
    win_point hu0 zero_le_one (fun d hd => isPrimary_ne_zero ((soft_mem hy0.le).mp hd).1.1)
      (fun d _ _ => hf.2.1 d)
  have he : (0:ℝ) ≤ ‖winSum S (weighted F) u‖^2 * u^3 := by positivity
  have hi : 1/u + tollFn (1/Y) (2/Y) (U^2) u + tollFn (exp (-A)) 2 (A^2) u = bill Y U A u := by
    unfold bill
    rw [show tollFn (1/Y) 2 1 u = 1/u from Set.indicator_of_mem h _]
  have cheap (V : ℝ) (hv : wall A u ≤ 3*V) (hc : V^2/u ≤ bill Y U A u) :
      ‖smallSum Y z F u‖^2 * price A u ≤
      2000000 * bill Y U A u + 18 * (‖winSum S (weighted F) u‖^2 * u^3) := by
    refine le_trans ?_ (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hc
      (by norm_num : (0:ℝ) ≤ 2000000)) (by positivity))
    unfold price
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hv 2)
        (by positivity : 0 ≤ u^3)) (by positivity) (by positivity)).trans ?_
    field_simp
    nlinarith only [sq_nonneg V]
  by_cases h2 : u ≤ 2/Y
  · have hl := log_le_log (by positivity) h.1.le
    rw [log_div one_ne_zero hy0.ne',log_one] at hl
    apply cheap U (by unfold wall; linarith)
    rw [← hi,show tollFn (1/Y) (2/Y) (U^2) u = U^2/u from
      Set.indicator_of_mem (show u ∈ Set.Ioc (1/Y) (2/Y) from ⟨h.1,h2⟩) _]
    linarith only [toll_pos' (exp_pos (-A)) (sq_nonneg A) 2 u,show 0 ≤ 1/u by positivity]
  by_cases h3 : exp (-A) < u
  · have hl := (lt_log_iff_exp_lt hu0).mpr h3
    apply cheap A (by unfold wall; linarith)
    rw [← hi,show tollFn (exp (-A)) 2 (A^2) u = A^2/u from
      Set.indicator_of_mem (show u ∈ Set.Ioc (exp (-A)) 2 from ⟨h3,h.2⟩) _]
    linarith only [toll_pos' (show 0 < 1/Y by positivity) (sq_nonneg U) (2/Y) u,
      show 0 ≤ 1/u by positivity]
  have hl := (log_le_iff_le_exp hu0).mpr (le_of_not_gt h3)
  have hc : 1/u ≤ bill Y U A u := by
    rw [← hi]
    linarith only [toll_pos' (exp_pos (-A)) (sq_nonneg A) 2 u,
      toll_pos' (show 0 < 1/Y by positivity) (sq_nonneg U) (2/Y) u]
  rw [win_switch hy hs F (lt_of_not_ge h2)]
  let a := ‖winSum S F u‖
  let b := ‖winSum S (weighted F) u‖
  have hr := norm_sub_le ((-log u:ℂ)*winSum S F u-winSum S (weighted F) u) (-(winSum S (weighted F) u))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonpos (by linarith : log u ≤ 0)] at hr
  have hn := log_compare (fun d hd => isPrimary_ne_zero (hs.1 d hd).1) hf hu0
  have hj : a*wall A u ≤ 3*(320*1/u^2+b) := by
    have h4 : wall A u ≤ 3*(-log u) := by unfold wall; linarith
    exact (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans (by
      unfold b; linarith only [hr,hn])
  have hh : (a*wall A u)^2 ≤ 18*((320*1/u^2)^2+b^2) := by
    have h5 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hw.le) hj 2
    nlinarith only [h5,sq_nonneg (320*1/u^2-b)]
  have hv : 18*(320*1/u^2)^2*u^3 ≤ 2000000*(1/u) := by field_simp; norm_num
  change a^2*price A u ≤ 2000000*bill Y U A u + 18*(b^2*u^3)
  unfold price
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ u^3),hv,hc]

end B2.Polar
end

/- Bridge -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical


open MeasureTheory

lemma win_energy {Y U A z : ℝ} (hy : 1 ≤ Y) (hu : log Y ≤ U) (ha : 1 ≤ A) (hau : A ≤ U)
    {S : Finset G} (hs : Covers S (primesAt z) Y) {F : G → ℂ} (hf : Mult F) :
    (∫ u in spanY Y, ‖smallSum Y z F u‖^2 * price A u) ≤
      2000000*(3*U^2+2*A^3) + 1800 * ∫ t, kernel 2 t * ‖sp S (logCoeff F) t‖^2 := by
  obtain ⟨hi,hj⟩ := bill_integral hy hu ha hau
  have hy0 : 0 < Y := by linarith
  have hwin := win_int (S:=S) (weighted F) hy0
  have hm := setIntegral_mono_on (small_int hy0 z A F)
    ((hi.integrableOn.const_mul 2000000).add (hwin.const_mul 18)) measurableSet_Ioc
    (fun _ h => win_price hy hu ha hau hs hf h)
  simp only [Pi.add_apply] at hm
  rw [integral_add (hi.integrableOn.const_mul _) (hwin.const_mul _),integral_const_mul,
    integral_const_mul] at hm
  have hh := (setIntegral_le_integral (s:=spanY Y) hi
    (Filter.Eventually.of_forall (bill_nn hy0 U A))).trans hj
  have he := log_energy hy0 (fun d hd => isPrimary_ne_zero (hs.1 d hd).1) F
  linarith only [hm,hh,he]

def SpectralRMS : Prop :=
  ∃ C L₀ : ℝ, 0 < C ∧ ∀ {X L : ℝ}, 3 ≤ X → L₀ ≤ L →
    L^100000 ≤ log X → ∀ F : G → ℂ, Mult F → (∀ u, IsUnit u → F u = 1) →
    (∀ v : ℝ, |v| ≤ log X → 38*log L ≤ idealLoss X F v) →
    ∃ S : Finset G, Covers S (primesAt (smallZ X L)) (topY X) ∧
      (∫ t, kernel 2 t * ‖sp S (logCoeff F) t‖^2) ≤ C*(log X)^3/L^44

theorem rms_of_spectral (h : SpectralRMS) : SmoothRMS := by
  obtain ⟨C,M,hc,h⟩ := h
  refine ⟨10000000+1800*C,max M 2,by positivity,?_⟩
  intro X L hx hl hxl F hf hu hd
  obtain ⟨hm,hl⟩ := max_le_iff.mp hl
  obtain ⟨S,hs,he⟩ := h hx hm hxl F hf hu hd
  have hl1 : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have hlx := log_pos (by linarith : 1 < X)
  have hy : 1 ≤ topY X := one_le_exp_iff.mpr (by positivity)
  have hy' : log (topY X) ≤ log X := by rw [topY,log_exp]; linarith
  have ha : 1 ≤ pivot X L := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ hl1 (by norm_num : 16 ≤ 100000)).trans hxl)
  have ha' : pivot X L ≤ log X := div_le_self hlx.le (one_le_pow₀ hl1)
  have h1 : (log X)^2 ≤ (log X)^3/L^44 := by
    rw [le_div_iff₀ (by positivity),pow_succ _ 2]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl1 (by norm_num : 44 ≤ 100000)).trans hxl)
      (sq_nonneg _)
  have h2 : (pivot X L)^3 ≤ (log X)^3/L^44 := by
    rw [pivot,div_pow,← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hl1 (by norm_num))
  refine (win_energy hy hy' ha ha' hs hf).trans ?_
  rw [mul_div_assoc] at he ⊢
  linarith only [he,h1,h2]

end B2.Polar
end

import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.Z01bV2

/- Pair-correlation controls the squared norm on [0,3X] by reflection under
   u ↦ X²/u. For each dyadic block, keep Abel's finite endpoint correction
   and charge each gap [d,t) exactly (1/d - 1/t)*F(X,d). The sum is
   constant there. A weighted Cauchy inequality then sums the layers.
   The low block uses the derivative of the primitive, and the explicit
   formula remainder is precisely the verified Z01b estimate. -/

section

noncomputable section
namespace ZUpper
open Filter Set Topology MeasureTheory Complex
open scoped ComplexConjugate

def rho (y : ℝ) : ℂ := 1/2 + (y:ℂ)*I
def mult (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho y)
def full (s : Set ℝ) (S : Finset ℝ) := ∀ y : ℝ, y ∈ S ↔ y ∈ s ∧ 0 < mult y

def weight (x y z : ℝ) := ((mult y * mult z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x)
def F (x T : ℝ) :=
  ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
    (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then weight x y z else 0)
  else 0

def wave (y u : ℝ) := (mult y:ℂ)*(u:ℂ)^(rho y)
def P (S : Finset ℝ) (u : ℝ) := ∑ y ∈ S, wave y u
def W (S : Finset ℝ) (u : ℝ) := ∑ y ∈ S, wave y u / rho y
def M (X : ℝ) (f : ℝ → ℂ) := lpNorm f 2 (volume.restrict (Icc 0 X))

lemma rho_re (y : ℝ) : (rho y).re = 1 / 2 := by simp [rho]
lemma rho_im (y : ℝ) : (rho y).im = y := by simp [rho]
lemma rho_ne (y : ℝ) : rho y ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [rho_re, zero_re] at this
  norm_num at this

lemma rho_neg (y : ℝ) : rho (-y) = conj (rho y) := by
  simp [rho,map_ofNat]

lemma zeta_analytic (y : ℝ) : AnalyticAt ℂ riemannZeta (rho y) := by
  apply analyticOn_riemannZeta
  intro he
  have h := congrArg Complex.re he
  rw [rho_re, Complex.one_re] at h
  norm_num at h

/- The multiplicity symmetry follows the derivative criterion also used in
Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven (Apache-2.0). -/
lemma mult_neg (y : ℝ) : mult (-y) = mult y := by
  have hsymm (n : ℕ) : conj ∘ iteratedDeriv n riemannZeta ∘ conj = iteratedDeriv n riemannZeta := by
    induction n with
    | zero => funext s; simp
    | succ n ih => rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
  suffices h : analyticOrderAt riemannZeta (rho (-y)) = analyticOrderAt riemannZeta (rho y) by
    simp only [mult, analyticOrderNatAt,h]
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (zeta_analytic _),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (zeta_analytic _),rho_neg]
  have hh (m : ℕ) : iteratedDeriv m riemannZeta (conj (rho y)) =
      conj (iteratedDeriv m riemannZeta (rho y)) := by
    simpa only [Function.comp_apply, Complex.conj_conj] using
      (congrFun (hsymm m) (conj (rho y))).symm
  simp [hh]

lemma discrete : {y | mult y = 0} ∈ codiscrete ℝ := by
  rw [mem_codiscrete_iff_forall_mem_nhdsNE]
  intro x
  have hc : Continuous rho := by unfold rho; fun_prop
  rcases (zeta_analytic x).eventually_eq_zero_or_eventually_ne_zero with h|h
  · have hu := (hc.continuousAt (x:=x)).eventually (eventually_eventually_nhds.mpr h)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds] with y hy
    simp [mult,analyticOrderNatAt,analyticOrderAt_eq_top.mpr hy]
  · have hm : MapsTo rho {x}ᶜ {rho x}ᶜ := by
      intro y hy he
      have h' : rho y = rho x := he
      apply hy
      simpa [rho_im] using congrArg Complex.im h'
    have ht := (hc.continuousWithinAt (s:={x}ᶜ) (x:=x)).tendsto_nhdsWithin hm
    filter_upwards [ht.eventually h] with y hy
    simp [mult,analyticOrderNatAt,(zeta_analytic y).analyticOrderAt_eq_zero.mpr hy]

lemma full_exists (T : ℝ) : ∃ S, full (Ioc 0 T) S := by
  have h : (Icc 0 T \ {y | mult y = 0}).Finite :=
    isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin (((codiscreteWithin_le_codiscrete_inf_principal _).trans inf_le_left) discrete)
  have hf : {y | y ∈ Ioc 0 T ∧ 0 < mult y}.Finite := h.subset (fun _ hy =>
    ⟨Ioc_subset_Icc_self hy.1,ne_of_gt hy.2⟩)
  exact ⟨hf.toFinset, fun y => hf.mem_toFinset⟩

lemma F_eq (x T : ℝ) (S : Finset ℝ) (hs : full (Ioc 0 T) S) :
    F x T = ∑ y ∈ S, ∑ z ∈ S, weight x y z := by
  unfold F
  rw [finsum_eq_sum_of_support_subset _ (s:=S) ?_]
  · apply Finset.sum_congr rfl
    intro y hy
    rw [ite_eq_left (show 0 < y ∧ y ≤ T from ((hs y).mp hy).1), finsum_eq_sum_of_support_subset _ (s:=S) ?_]
    · exact Finset.sum_congr rfl (fun z hz => ite_eq_left (show 0 < z ∧ z ≤ T from ((hs z).mp hz).1))
    · intro z hz
      change (if 0 < z ∧ z ≤ T then weight x y z else 0) ≠ 0 at hz
      by_cases hm : mult z = 0
      · simp [hm, weight] at hz
      by_cases hc : 0 < z ∧ z ≤ T
      · exact (hs z).mpr ⟨hc,Nat.pos_of_ne_zero hm⟩
      simp [hc] at hz
  · intro y hy
    rw [Function.mem_support] at hy
    by_cases hm : mult y = 0
    · simp [hm, weight] at hy
    by_cases hc : 0 < y ∧ y ≤ T
    · exact (hs y).mpr ⟨hc,Nat.pos_of_ne_zero hm⟩
    simp [hc] at hy

lemma wave_cont (y : ℝ) : Continuous (wave y) :=
  continuous_const.mul (continuous_ofReal_cpow_const (by rw [rho_re]; norm_num))

lemma P_cont (S : Finset ℝ) : Continuous (P S) :=
  continuous_finsetSum _ (fun y _ => wave_cont y)

lemma W_cont (S : Finset ℝ) : Continuous (W S) :=
  continuous_finsetSum _ (fun y _ => (wave_cont y).div_const (rho y))

lemma M_eq {f : ℝ → ℂ} (hf : Continuous f) (X : ℝ) :
    M X f = Real.sqrt (∫ u in Icc (0:ℝ) X, ‖f u‖^2) := by
  rw [M,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, Real.sqrt_eq_rpow]
  norm_num

lemma M_sq {f : ℝ → ℂ} (hf : Continuous f) (X : ℝ) :
    (M X f)^2 = ∫ u in Icc (0:ℝ) X, ‖f u‖^2 := by
  rw [M_eq hf, Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

lemma M_add {f : ℝ → ℂ} (hf : Continuous f) (g : ℝ → ℂ) (X : ℝ) :
    M X (fun u => f u + g u) ≤ M X f + M X g := by
  apply lpNorm_add_le (p:=2) _ (by norm_num)
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

lemma M_mul (c : ℂ) (f : ℝ → ℂ) (X : ℝ) : M X (fun u => c*f u) = ‖c‖ * M X f :=
  lpNorm_const_smul c f _

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set Complex
open scoped ComplexConjugate

def phase (x a y : ℝ) := exp ((1-(a:ℂ))*(y:ℂ)*(Real.log x:ℂ)*I)

def psi (x a y u : ℝ) := (mult y:ℂ)*phase x a y*(u:ℂ)^rho (a*y)
def psiSum (x a : ℝ) (S : Finset ℝ) (u : ℝ) := ∑ y ∈ S, psi x a y u

def kernel (x a y z : ℝ) :=
  (mult y:ℂ)*(mult z:ℂ)*(x:ℂ)^2 * exp (((y-z:ℝ):ℂ)*(Real.log x:ℂ)*I) /
    (2+(a:ℂ)*((y-z:ℝ):ℂ)*I)

lemma conjpow {u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    conj ((u:ℂ)^(rho y)) = (u:ℂ)^(rho (-y)) := by
  have h : (u:ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hu]
    exact ne_of_lt Real.pi_pos
  rw [rho_neg,cpow_conj _ _ h,conj_ofReal]

lemma psi_cont (x a y : ℝ) : Continuous (psi x a y) :=
  continuous_const.mul (continuous_ofReal_cpow_const (by rw [rho_re];norm_num))

lemma psi_one (x : ℝ) (S : Finset ℝ) : psiSum x 1 S = P S := by
  funext u
  simp [psiSum,psi,phase,P,wave]

lemma int_product {x : ℝ} (hx : 0 < x) (a y z : ℝ) :
    (∫ u in Icc (0:ℝ) x, psi x a y u * conj (psi x a z u)) = kernel x a y z := by
  let r := rho (a*y)+rho (-(a*z))
  have hr : r.re = 1 := by unfold r; rw [add_re,rho_re,rho_re];norm_num
  have hr1 : r+1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    rw [add_re,hr,one_re,zero_re] at this
    norm_num at this
  let c := (mult y:ℂ)*(mult z:ℂ)*phase x a y*conj (phase x a z)
  have ht : (∫ u in Icc (0:ℝ) x, psi x a y u * conj (psi x a z u)) =
      (∫ u in Icc (0:ℝ) x, c * (u:ℂ)^r) := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hn : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    dsimp only [psi,c,r]
    rw [map_mul,map_mul,map_natCast,conjpow hu.1.le,cpow_add _ _ hn]
    ring
  rw [ht,integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.le,
    integral_cpow (Or.inl (by rw [hr];norm_num)),ofReal_zero,zero_cpow hr1,sub_zero]
  have he : r+1 = 2+(a:ℂ)*((y-z:ℝ):ℂ)*I := by unfold r rho; push_cast;ring
  have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hp : (x:ℂ)^(r+1) = (x:ℂ)^2 * exp ((a:ℂ)*((y-z:ℝ):ℂ)*(Real.log x:ℂ)*I) := by
    rw [he,cpow_add _ _ hn,cpow_ofNat,cpow_def_of_ne_zero hn,← ofReal_log hx.le]
    congr 2
    ring
  rw [hp,he,← mul_div_assoc,kernel]
  unfold c phase
  rw [← exp_conj]
  simp only [map_mul,map_sub,map_one,conj_ofReal,conj_I]
  have hv :
      exp ((1-(a:ℂ))*(y:ℂ)*(Real.log x:ℂ)*I) *
      exp ((1-(a:ℂ))*(z:ℂ)*(Real.log x:ℂ)* -I) *
      exp ((a:ℂ)*((y-z:ℝ):ℂ)*(Real.log x:ℂ)*I) =
      exp (((y-z:ℝ):ℂ)*(Real.log x:ℂ)*I) := by
    rw [← exp_add,← exp_add]
    congr 1
    push_cast
    ring
  rw [← hv]
  ring

lemma int_sq {x : ℝ} (hx : 0 < x) (a : ℝ) (S : Finset ℝ) :
    ((∫ u in Icc (0:ℝ) x, ‖psiSum x a S u‖^2 : ℝ):ℂ) =
      ∑ y ∈ S, ∑ z ∈ S, kernel x a y z := by
  have h (y z : ℝ) : IntegrableOn (fun u => psi x a y u * conj (psi x a z u)) (Icc 0 x) :=
    ((psi_cont x a y).mul (psi_cont x a z).star).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_complex_ofReal]
  have ht (u : ℝ) : ((‖psiSum x a S u‖^2:ℝ):ℂ) =
      ∑ y ∈ S, ∑ z ∈ S, psi x a y u * conj (psi x a z u) := by
    rw [← normSq_eq_norm_sq,← mul_conj,psiSum,map_sum,Finset.sum_mul_sum]
  simp_rw [ht]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ => h y z))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_finsetSum _ (fun z _ => h y z)]
  exact Finset.sum_congr rfl (fun z _ => int_product hx a y z)

lemma two_quot (d : ℝ) (v : ℂ) :
    v / (2+(d:ℂ)*I) + v / (2-(d:ℂ)*I) = v * ((4/(4+d^2):ℝ):ℂ) := by
  have h₁ : 2+(d:ℂ)*I ≠ 0 := fun e => by have := congrArg Complex.re e; norm_num at this
  have h₂ : 2-(d:ℂ)*I ≠ 0 := fun e => by have := congrArg Complex.re e; norm_num at this
  have h₃ : ((4+d^2:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hp : (2+(d:ℂ)*I)*(2-(d:ℂ)*I) = ((4+d^2:ℝ):ℂ) := by
    rw [← sq_sub_sq, mul_pow,I_sq]
    push_cast
    ring
  rw [div_add_div _ _ h₁ h₂,hp,ofReal_div]
  rw [← mul_div_assoc]
  congr 1
  push_cast
  ring

lemma kernels (x y z : ℝ) :
    (kernel x 1 y z + kernel x (-1) y z).re = x^2 * weight x y z := by
  simp only [kernel,ofReal_one,ofReal_neg,one_mul,neg_mul,← sub_eq_add_neg,two_quot]
  rw [← ofReal_pow]
  simp [mul_re,exp_re,weight, -ofReal_div, -ofReal_pow]
  ring

lemma mean_est {x : ℝ} (hx : 0 < x) (T : ℝ) (S : Finset ℝ) (hs : full (Ioc 0 T) S) :
    (M x (P S))^2 ≤ x^2 * F x T := by
  have hm : 0 ≤ ∫ u in Icc (0:ℝ) x, ‖psiSum x (-1) S u‖^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [M_sq (P_cont _),F_eq x T S hs,← psi_one x S]
  apply (le_add_of_nonneg_right hm).trans_eq
  rw [← ofReal_re (_+_),ofReal_add,int_sq hx 1 S,int_sq hx (-1) S,← Finset.sum_add_distrib,
    re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_add_distrib,re_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z _ => kernels x y z)

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set Complex
open scoped ComplexConjugate

def sym (s : Finset ℝ) := s ∪ s.image Neg.neg

lemma sym_full {A T : ℝ} (ha : 0 ≤ A) (s : Finset ℝ) (hs : full (Ioc A T) s) :
    full {y | A < |y| ∧ |y| ≤ T} (sym s) := by
  intro y
  have hh : y ∈ s.image Neg.neg ↔ -y ∈ s := by
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      simpa using hz
    · intro hy
      exact Finset.mem_image.mpr ⟨-y,hy,neg_neg _⟩
  rw [sym,Finset.mem_union,hh,hs,hs,mult_neg]
  change ((A < y ∧ y ≤ T) ∧ 0 < mult y) ∨
    ((A < -y ∧ -y ≤ T) ∧ 0 < mult y) ↔ (A < |y| ∧ |y| ≤ T) ∧ 0 < mult y
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy]
    constructor
    · rintro (h|h)
      · exact h
      exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,h.2⟩
    · exact Or.inl
  · rw [abs_of_nonpos hy]
    constructor
    · rintro (h|h)
      · exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,h.2⟩
      exact h
    · exact Or.inr

lemma wave_neg {u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    wave (-y) u / rho (-y) = conj (wave y u / rho y) := by
  rw [wave,wave,map_div₀,map_mul,map_natCast,conjpow hu,mult_neg,rho_neg]

lemma W_sym (s : Finset ℝ) (hs : ∀ y ∈ s, 0 < y) {u : ℝ} (hu : 0 ≤ u) :
    W (sym s) u = W s u + conj (W s u) := by
  have hd : Disjoint s (s.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro y hy hny
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hny
    linarith [hs z hz,hs _ hy]
  have hi : Set.InjOn (fun y : ℝ => -y) (↑s : Set ℝ) := neg_injective.injOn
  unfold W sym
  rw [Finset.sum_union hd,Finset.sum_image hi,map_sum]
  exact congrArg (W s u + ·) (Finset.sum_congr rfl (fun y _ => wave_neg hu y))

def g (H : ℝ) (S : Finset ℝ) (u : ℝ) :=
  ∑ y ∈ S, (mult y:ℂ)*(((u+H:ℝ):ℂ)^(rho y)-(u:ℂ)^(rho y))/rho y

lemma g_eq (H : ℝ) (S : Finset ℝ) : g H S = fun u => W S (u+H)-W S u := by
  funext u
  unfold g W
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  unfold wave
  ring

lemma g_cont (H : ℝ) (S : Finset ℝ) : Continuous (g H S) := by
  rw [g_eq]
  exact ((W_cont S).comp (continuous_id.add continuous_const)).sub (W_cont S)

lemma g_bound (s : Finset ℝ) (hs : ∀ y ∈ s, 0 < y) {u H : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ H) :
    ‖g H (sym s) u‖^2 ≤ 8*(‖W s (u+H)‖^2 + ‖W s u‖^2) := by
  simp only [g_eq,W_sym _ hs (add_nonneg hu hh),W_sym _ hs hu]
  have h (z : ℂ) : ‖z+conj z‖ ≤ 2*‖z‖ := by
    simpa [two_mul] using norm_add_le z (conj z)
  have hq := (norm_sub_le (W s (u+H)+conj (W s (u+H))) (W s u + conj (W s u))).trans
    (add_le_add (h _) (h _))
  apply (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans
  nlinarith [sq_nonneg (‖W s (u+H)‖-‖W s u‖)]

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set Complex

lemma shift_estimate {Y X H : ℝ} (hx : 0 < X) (hh : 0 ≤ H) (hy : 2*X+H ≤ Y)
    (s : Finset ℝ) :
    (∫ u in Icc X (2*X), ‖W s (u+H)‖^2) ≤ (M Y (W s))^2 := by
  let q : ℝ → ℝ := fun u => ‖W s u‖^2
  have hqi : IntegrableOn q (Icc 0 Y) := ((W_cont s).norm.pow 2).continuousOn.integrableOn_compact
    isCompact_Icc
  have hr : X ≤ 2*X := by linarith
  rw [M_sq (W_cont s)]
  change (∫ u in Icc X (2*X), q (u+H)) ≤ ∫ u in Icc 0 Y, q u
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_comp_add_right q H, intervalIntegral.integral_of_le (add_le_add_left hr _)]
  apply setIntegral_mono_set hqi (ae_of_all _ (fun _ => sq_nonneg _))
  exact Filter.Eventually.of_forall (fun u h => ⟨by linarith [h.1],h.2.trans hy⟩)

lemma integral_estimate {Y X H : ℝ} (hx : 0 < X) (hh : 0 ≤ H) (hy : 2*X+H ≤ Y)
    (s : Finset ℝ) (hs : ∀ y ∈ s, 0 < y) :
    IntegrableOn (fun u => ‖g H (sym s) u‖^2) (Icc X (2*X)) ∧
    (∫ u in Icc X (2*X), ‖g H (sym s) u‖^2) ≤ 16*(M Y (W s))^2 := by
  have hi : IntegrableOn (fun u => ‖g H (sym s) u‖^2) (Icc X (2*X)) :=
    ((g_cont H (sym s)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hq (v : ℝ) : IntegrableOn (fun u => ‖W s (u+v)‖^2) (Icc X (2*X)) := by
    exact (((W_cont s).comp (continuous_id.add continuous_const)).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc
  have h0 : IntegrableOn (fun u => ‖W s u‖^2) (Icc X (2*X)) := by simpa using hq 0
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ u in Icc X (2*X), (8:ℝ)*(‖W s (u+H)‖^2 + ‖W s u‖^2) := by
      apply setIntegral_mono_on hi (((hq H).add h0).const_mul 8) measurableSet_Icc
      intro u hu
      exact g_bound s hs (hx.le.trans hu.1) hh
    _ = 8*((∫ u in Icc X (2*X), ‖W s (u+H)‖^2) + (∫ u in Icc X (2*X), ‖W s u‖^2)) := by
      rw [integral_const_mul,integral_add (hq H) h0]
    _ ≤ _ := by
      have h₀ : (∫ u in Icc X (2*X), ‖W s u‖^2) ≤ (M Y (W s))^2 := by
        simpa only [add_zero] using shift_estimate (Y:=Y) hx (le_refl (0:ℝ)) (by linarith) s
      linarith [shift_estimate hx hh hy s]

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set Complex

lemma inv_weight {d : ℝ} (hd : 0 < d) : ‖(rho d)⁻¹‖ ≤ 1 / d := by
  rw [norm_inv,← one_div]
  exact one_div_le_one_div_of_le hd (by simpa [rho_im,abs_of_pos hd] using abs_im_le_norm (rho d))

lemma inv_step {d t : ℝ} (hd : 0 < d) (ht : d ≤ t) :
    ‖(rho d)⁻¹ - (rho t)⁻¹‖ ≤ (t-d) / (d*t) := by
  have hp : 0 < t := hd.trans_le ht
  have h (v : ℝ) (hv : 0 < v) : v ≤ ‖rho v‖ := by
    simpa [rho_im,abs_of_pos hv] using abs_im_le_norm (rho v)
  rw [inv_sub_inv (rho_ne _) (rho_ne _),norm_div,norm_mul]
  rw [show rho t - rho d = ((t-d:ℝ):ℂ)*I by unfold rho;push_cast;ring,
    norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht) (by positivity)
    (mul_le_mul (h d hd) (h t hp) hp.le (norm_nonneg _))

def residual (G s : Finset ℝ) (d : ℝ) (u : ℝ) :=
  W s u - (rho d)⁻¹ * P (G ∪ s) u

lemma res_cont (G s : Finset ℝ) (d : ℝ) : Continuous (residual G s d) :=
  (W_cont s).sub (continuous_const.mul (P_cont _))

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set

lemma f_nonneg {X : ℝ} (hx : 0 < X) (t : ℝ) : 0 ≤ F X t := by
  obtain ⟨S, hs⟩ := full_exists t
  have hh := (sq_nonneg _).trans (mean_est hx t S hs)
  exact nonneg_of_mul_nonneg_right hh (by positivity : 0 < X^2)

lemma fExpand (X : ℝ) {b : ℝ} {S : Finset ℝ} (hs : full (Ioc 0 b) S)
    {t : ℝ} (ht : t ≤ b) :
    F X t = ∑ y ∈ S, ∑ z ∈ S, if y ≤ t ∧ z ≤ t then weight X y z else 0 := by
  have hs' : full (Ioc 0 t) (S.filter (fun y => y ≤ t)) := by
    intro y
    rw [Finset.mem_filter,hs]
    constructor
    · rintro ⟨⟨⟨h1,_⟩,h2⟩,h3⟩
      exact ⟨⟨h1,h3⟩,h2⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨h1,h2.trans ht⟩,h3⟩,h2⟩
  rw [F_eq _ _ _ hs', Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y ≤ t <;> simp [h, Finset.sum_filter]

lemma constDivSq {a b : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun t => c/t^2) (Icc a b) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact continuousOn_const.div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne')

lemma f_int (X B : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (F X t + F X B)/t^2) volume a b := by
  obtain ⟨S,hs⟩ := full_exists b
  let f := fun y z : ℝ => (Ici (max y z)).indicator (fun t => weight X y z/t^2)
  have hi : IntegrableOn (fun t => ∑ y ∈ S, ∑ z ∈ S, f y z t) (Icc a b) :=
    integrable_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ =>
      (constDivSq ha (weight X y z)).indicator measurableSet_Ici))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (hi.add (constDivSq ha (F X B))).congr_fun ?_ measurableSet_Icc
  intro t ht
  dsimp only [Pi.add_apply]
  rw [add_div, fExpand X hs ht.2, Finset.sum_div]
  apply congrArg (· + F X B / t^2)
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  simp [f, Set.indicator, max_le_iff, ite_div]

lemma f_constant (X B : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ t ∈ Set.Ico a b, F X t = F X a) :
    (∫ t in a..b, (F X t + F X B)/t^2) = (a⁻¹ - b⁻¹)*(F X a + F X B) := by
  let c := F X a + F X B
  have h : (∫ t in a..b, (F X t + F X B)/t^2) = ∫ t in a..b, c/t^2 := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico (fun t ht => by rw [he t ht])
  rw [h]
  have hint : IntervalIntegrable (fun t => c/t^2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (constDivSq ha c)
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ => -(x⁻¹)*c) (c/t^2) t := by
    rw [uIcc_of_le hab]
    intro t ht
    have ht' := (lt_of_lt_of_le ha ht.1).ne'
    convert (((hasDerivAt_id' t).inv ht').neg.mul_const c) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold c
  ring

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set Complex

lemma psi_invert {X u : ℝ} (hx : 0 < X) (hu : 0 < u) (y : ℝ) :
    psi X (-1) y (X^2/u) = ((X/u:ℝ):ℂ)*wave y u := by
  have h1 : (↑(X^2/u:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h2 : (↑u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have h3 : (↑(X/u:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  unfold psi phase wave
  rw [cpow_def_of_ne_zero h1,cpow_def_of_ne_zero h2,
    ← ofReal_log (show 0 ≤ X^2/u by positivity), ← ofReal_log hu.le,
    ← exp_log h3,← ofReal_log (show 0 ≤ X/u by positivity),
    Real.log_div (pow_ne_zero _ hx.ne') hu.ne',Real.log_pow,Real.log_div hx.ne' hu.ne',
    mul_assoc, ← exp_add,mul_left_comm _ (mult y:ℂ),← exp_add]
  unfold rho
  push_cast
  congr 2
  ring

lemma psiSum_invert {X u : ℝ} (hx : 0 < X) (hu : 0 < u) (s : Finset ℝ) :
    psiSum X (-1) s (X^2/u) = ((X/u:ℝ):ℂ)*P s u := by
  rw [psiSum,P,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => psi_invert hx hu y)

lemma refl_int {X : ℝ} (hx : 0 < X) (s : Finset ℝ) :
    (∫ u in X..3*X, ‖P s u‖^2) ≤
      81*(∫ v in Icc (0:ℝ) X, ‖psiSum X (-1) s v‖^2) := by
  let g := fun v => ‖psiSum X (-1) s v‖^2
  let f := fun u : ℝ => X^2/u
  let f' := fun u : ℝ => -(X^2/u^2)
  have hlt : X ≤ 3*X := by linarith
  have hgc : Continuous g :=
    (continuous_finsetSum _ (fun y _ => psi_cont X (-1) y)).norm.pow 2
  have hp : ∀ u ∈ uIcc X (3*X), 0 < u := by
    rw [uIcc_of_le hlt]
    exact fun u hu => hx.trans_le hu.1
  have hf : ∀ u ∈ uIcc X (3*X), HasDerivAt f (f' u) u := by
    intro u hu
    have h := hp _ hu
    have hdiv := (hasDerivAt_const u (X^2)).div (hasDerivAt_id' u) h.ne'
    rw [show f' u = ((0:ℝ)*u-X^2*1)/u^2 by unfold f'; ring]
    exact hdiv
  have hc : ContinuousOn f' (uIcc X (3*X)) := by
    unfold f'
    fun_prop (disch:=intro u hu;exact pow_ne_zero _ (hp _ hu).ne')
  have hfc : ContinuousOn f (uIcc X (3*X)) :=
    fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have hmono : (∫ u in X..3*X, ‖P s u‖^2) ≤
      ∫ u in X..3*X, (-81:ℝ)*((g ∘ f) u*f' u) := by
    refine intervalIntegral.integral_mono_on hlt ((P_cont s).norm.pow 2 |>.intervalIntegrable _ _)
      ((continuousOn_const.mul ((hgc.comp_continuousOn hfc).mul hc)).intervalIntegrable) ?_
    intro u hu
    have hu0 : 0 < u := hx.trans_le hu.1
    have hm : 1 ≤ 81*(X/u)^4 := by
      have h : 1/3 ≤ X/u := (div_le_div_iff₀ (by norm_num) hu0).mpr (by linarith [hu.2])
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) h 4]
    dsimp only [Function.comp_apply,g,f,f']
    rw [psiSum_invert hx hu0,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hx hu0)]
    apply (le_mul_of_one_le_left (sq_nonneg ‖P s u‖) hm).trans_eq
    ring
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_deriv hf hc hgc] at hmono
  have hf1 : f X = X := by unfold f; field_simp
  have hf2 : f (3*X) = X/3 := by unfold f;field_simp
  rw [hf1,hf2,intervalIntegral.integral_of_ge (by linarith : X/3 ≤ X),neg_mul_neg] at hmono
  refine hmono.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply setIntegral_mono_set (hgc.integrableOn_Icc) (ae_of_all _ (fun _ => sq_nonneg _))
  exact Filter.Eventually.of_forall (fun u hu => ⟨by linarith [hu.1],hu.2⟩)

lemma mean_three {X t : ℝ} (hx : 0 < X) (S : Finset ℝ) (hs : full (Ioc 0 t) S) :
    (M (3*X) (P S))^2 ≤ 81*X^2 * F X t := by
  have he : (∫ u in Icc (0:ℝ) X, ‖P S u‖^2) + (∫ u in Icc (0:ℝ) X, ‖psiSum X (-1) S u‖^2)
      = X^2 * F X t := by
    rw [F_eq X t S hs,← psi_one X S]
    rw [← ofReal_re (_+_),ofReal_add,int_sq hx 1 S,int_sq hx (-1) S,← Finset.sum_add_distrib,
      re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_add_distrib,re_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => kernels X y z)
  have hf : Continuous (fun u => ‖P S u‖^2) := (P_cont S).norm.pow 2
  have hp := (show 0 ≤ ∫ u in Icc (0:ℝ) X, ‖P S u‖^2 from integral_nonneg fun _ => sq_nonneg _)
  rw [M_sq (P_cont _),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 3*X),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 X)
        (hf.intervalIntegrable X (3*X)),intervalIntegral.integral_of_le hx.le,
      ← integral_Icc_eq_integral_Ioc]
  linarith [refl_int hx S]

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set

def cost (X B t : ℝ) := F X B/B + ∫ u in B..t, (F X u + F X B)/u^2
def risk (X B : ℝ) := (F X (2*B)+F X B)/B + ∫ u in B..2*B, (F X u + F X B)/u^2
def capacity (B t : ℝ) := 2/B - t⁻¹

def good (X B : ℝ) (G s : Finset ℝ) (d : ℝ) :=
  (M (3*X) (residual G s d))^2 ≤ capacity B d * (81*X^2 * cost X B d)

lemma add_sq_weight {r s a l p q : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hr : r^2 ≤ l*p) (hs : s^2 ≤ q) :
    (r+a*s)^2 ≤ (l+a)*(p+a*q) := by
  have hm : 2*r*s ≤ p+l*q := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith [sq_nonneg (r-l*s),mul_le_mul_of_nonneg_left hs (sq_nonneg l)]
  nlinarith [mul_le_mul_of_nonneg_left hm ha,mul_le_mul_of_nonneg_left hs (sq_nonneg a)]

lemma capacity_positive {B d : ℝ} (hb : 0 < B) (hd : B ≤ d) : 0 < capacity B d := by
  have h := one_div_le_one_div_of_le hb hd
  rw [one_div,one_div] at h
  unfold capacity
  rw [div_eq_mul_inv]
  linarith [inv_pos.mpr hb]

lemma good_update {X B d t : ℝ} {G s r : Finset ℝ} (hb : 0 < B) (hbd : B ≤ d) (hdt : d ≤ t)
    (hg : good X B G s d)
    (hp : (M (3*X) (P (G ∪ s)))^2 ≤ 81*X^2 * F X d)
    (hc : cost X B d + (d⁻¹ - t⁻¹)*F X d ≤ cost X B t)
    (he : residual G r t = fun u =>
      residual G s d u + ((rho d)⁻¹-(rho t)⁻¹)*P (G ∪ s) u) :
    good X B G r t := by
  have hd := hb.trans_le hbd
  have ht := hd.trans_le hdt
  have ha : 0 ≤ d⁻¹ - t⁻¹ := by
    rw [inv_sub_inv hd.ne' ht.ne']
    exact div_nonneg (sub_nonneg.mpr hdt) (mul_pos hd ht).le
  have hi : ‖(rho d)⁻¹-(rho t)⁻¹‖ ≤ d⁻¹ - t⁻¹ := by
    rw [inv_sub_inv hd.ne' ht.ne']
    exact inv_step hd hdt
  have h₁ : M (3*X) (residual G r t) ≤
      M (3*X) (residual G s d) + (d⁻¹ - t⁻¹)*M (3*X) (P (G ∪ s)) := by
    rw [he]
    apply (M_add (res_cont _ _ _) _ _).trans
    rw [M_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hi lpNorm_nonneg)
  unfold good
  apply (pow_le_pow_left₀ (show 0 ≤ M (3*X) (residual G r t) from lpNorm_nonneg) h₁ 2).trans
  apply (add_sq_weight ha (capacity_positive hb hbd) hg hp).trans
  rw [show capacity B d + (d⁻¹-t⁻¹) = capacity B t by unfold capacity;ring]
  apply mul_le_mul_of_nonneg_left _ (capacity_positive hb (hbd.trans hdt)).le
  exact (show 81*X^2*cost X B d + (d⁻¹-t⁻¹)*(81*X^2*F X d) =
      81*X^2*(cost X B d+(d⁻¹-t⁻¹)*F X d) by ring).trans_le
    (mul_le_mul_of_nonneg_left hc (by positivity))

lemma good_start {X B : ℝ} (G : Finset ℝ) (hb : 0 < B)
    (hp : (M (3*X) (P G))^2 ≤ 81*X^2*F X B) : good X B G ∅ B := by
  have he : residual G ∅ B = fun u => -(rho B)⁻¹ * P G u := by
    funext u
    simp [residual,W]
  rw [good,he,M_mul,norm_neg,mul_pow,cost,intervalIntegral.integral_same,add_zero,capacity]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (inv_weight hb) 2)
    hp (sq_nonneg _) (sq_nonneg _)).trans_eq
  ring

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set

lemma positive_union {B t : ℝ} {G s : Finset ℝ} (hb : 0 < B) (hbt : B ≤ t)
    (hg : full (Ioc 0 B) G) (hs : full (Ioc B t) s) : full (Ioc 0 t) (G ∪ s) := by
  intro y
  rw [Finset.mem_union,hg,hs,← Ioc_union_Ioc_eq_Ioc hb.le hbt,mem_union]
  tauto

lemma cost_step {X B d t : ℝ} (hx : 0 < X) (hb : 0 < B) (hbd : B ≤ d) (hdt : d ≤ t)
    (he : ∀ u ∈ Ico d t, F X u = F X d) :
    cost X B d + (d⁻¹ - t⁻¹)*F X d ≤ cost X B t := by
  have hd := hb.trans_le hbd
  have hgap : 0 ≤ d⁻¹ - t⁻¹ := by
    rw [inv_sub_inv hd.ne' (hd.trans_le hdt).ne']
    exact div_nonneg (sub_nonneg.mpr hdt) (mul_pos hd (hd.trans_le hdt)).le
  unfold cost
  rw [← intervalIntegral.integral_add_adjacent_intervals (f_int X B hb hbd)
    (f_int X B hd hdt), f_constant X B hd hdt he,← add_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (f_nonneg hx B)) hgap)

lemma extend_good {X B d t : ℝ} {G s r : Finset ℝ}
    (hx : 0 < X) (hb : 0 < B) (hbd : B ≤ d) (hdt : d ≤ t)
    (hG : full (Ioc 0 B) G) (hs : full (Ioc B d) s) (hr : full (Ioc B t) r)
    (he : ∀ y ∈ r, y < t → y ∈ s) (_hsub : s ⊆ r)
    (hstep : residual G r t = fun u =>
      residual G s d u + ((rho d)⁻¹-(rho t)⁻¹)*P (G ∪ s) u)
    (hg : good X B G s d) : good X B G r t := by
  have hprefix := positive_union hb hbd hG hs
  apply good_update hb hbd hdt hg (mean_three hx _ hprefix) _ hstep
  apply cost_step hx hb hbd hdt
  intro u hu
  have hmid : full (Ioc B u) s := by
    intro y
    constructor
    · intro hy
      obtain ⟨⟨hyb,hyd⟩,hm⟩ := (hs y).mp hy
      exact ⟨⟨hyb,hyd.trans hu.1⟩,hm⟩
    · rintro ⟨⟨hyb,hyu⟩,hm⟩
      have hyt := hyu.trans_lt hu.2
      exact he y ((hr y).mpr ⟨⟨hyb,hyt.le⟩,hm⟩) hyt
  rw [F_eq X u _ (positive_union hb (hbd.trans hu.1) hG hmid), F_eq X d _ hprefix]

lemma bridge {X B d t : ℝ} {G s : Finset ℝ}
    (hx : 0 < X) (hb : 0 < B) (hbd : B ≤ d) (hdt : d ≤ t)
    (hG : full (Ioc 0 B) G) (hs : full (Ioc B d) s) (hr : full (Ioc B t) s)
    (hg : good X B G s d) : good X B G s t := by
  apply extend_good hx hb hbd hdt hG hs hr (fun _ hy _ => hy) (by rfl) _ hg
  funext u
  unfold residual
  ring

lemma restricted {B t d : ℝ} {s : Finset ℝ} (hs : full (Ioc B t) s)
    (hdt : d ≤ t) (h : ∀ y ∈ s, y ≤ d) : full (Ioc B d) s := by
  intro y
  rw [hs]
  exact ⟨fun hy => ⟨⟨hy.1.1,h y ((hs y).mpr hy)⟩,hy.2⟩,
    fun hy => ⟨⟨hy.1.1,hy.1.2.trans hdt⟩,hy.2⟩⟩

lemma good_end {X B t : ℝ} {G s : Finset ℝ}
    (hx : 0 < X) (hb : 0 < B) (hbt : B ≤ t)
    (hG : full (Ioc 0 B) G) (hs : full (Ioc B t) s) : good X B G s t := by
  classical
  induction s using Finset.induction_on_max generalizing t with
  | empty =>
    have hs' : full (Ioc B B) ∅ := by intro y;simp
    exact bridge hx hb le_rfl hbt hG hs' hs (good_start G hb (mean_three hx G hG))
  | insert y s hmax ih =>
    have hy := ((hs y).mp (Finset.mem_insert_self _ _)).1
    have hys : y ∉ s := fun h => lt_irrefl _ (hmax y h)
    have hyg : y ∉ G := fun h => ((hG y).mp h).1.2.not_gt hy.1
    have he : full (Ioc B y) (insert y s) := by
      apply restricted hs hy.2
      intro z hz
      rcases Finset.mem_insert.mp hz with h|h
      · exact h.le
      exact (hmax z h).le
    let d := (insert B s).max' (Finset.insert_nonempty B s)
    have hbd : B ≤ d := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hdy : d < y := by
      have hd : d ∈ insert B s := Finset.max'_mem _ _
      rcases Finset.mem_insert.mp hd with h|h
      · exact h.trans_lt hy.1
      exact hmax _ h
    have hd : full (Ioc B d) s := by
      intro z
      constructor
      · intro hz
        have ha := (he z).mp (Finset.mem_insert_of_mem hz)
        exact ⟨⟨ha.1.1,Finset.le_max' _ _ (Finset.mem_insert_of_mem hz)⟩,ha.2⟩
      · rintro ⟨⟨h₁,h₂⟩,hm⟩
        have hl := h₂.trans_lt hdy
        exact (Finset.mem_insert.mp ((he z).mpr ⟨⟨h₁,hl.le⟩,hm⟩)).resolve_left hl.ne
    apply bridge hx hb hy.1.le hy.2 hG he hs
    apply extend_good hx hb hbd hdy.le hG hd he
      (fun _ hz hl => (Finset.mem_insert.mp hz).resolve_left hl.ne)
      (Finset.subset_insert _ _) _ (ih hbd hd)
    funext u
    unfold residual W P
    rw [Finset.sum_insert hys,Finset.union_insert,Finset.sum_insert (by simp [hyg,hys])]
    ring

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open Set MeasureTheory

lemma decomposition (X B : ℝ) : risk X B = cost X B (2*B)+F X (2*B)/B := by
  unfold risk cost
  ring

lemma cost_pos {X B : ℝ} (hx : 0 < X) (hb : 0 < B) : 0 ≤ cost X B (2*B) := by
  unfold cost
  refine add_nonneg (div_nonneg (f_nonneg hx _) hb.le) (intervalIntegral.integral_nonneg
    (by linarith : B ≤ 2*B) ?_)
  intro t _
  exact div_nonneg (add_nonneg (f_nonneg hx _) (f_nonneg hx _)) (sq_nonneg _)

lemma risk_pos {X B : ℝ} (hx : 0 < X) (hb : 0 < B) : 0 ≤ risk X B := by
  rw [decomposition]
  exact add_nonneg (cost_pos hx hb) (div_nonneg (f_nonneg hx _) hb.le)

lemma block_estimate {X B : ℝ} (hx : 0 < X) (hb : 0 < B) (s : Finset ℝ)
    (hs : full (Ioc B (2*B)) s) :
    (M (3*X) (W s))^2 ≤ 324*X^2/B * risk X B := by
  have hbt : B ≤ 2*B := by linarith
  obtain ⟨G,hG⟩ := full_exists B
  have hp := mean_three hx _ (positive_union hb hbt hG hs)
  have hc := cost_pos hx hb
  have hg : (M (3*X) (residual G s (2*B)))^2 ≤ 2/B*(81*X^2*cost X B (2*B)) := by
    apply le_trans (good_end hx hb hbt hG hs)
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (show 0 ≤ (2*B)⁻¹ by positivity)) (by positivity)
  have he : W s = fun u => residual G s (2*B) u + (rho (2*B))⁻¹*P (G ∪ s) u := by
    funext u
    simp [residual]
  have ht : M (3*X) (W s) ≤ M (3*X) (residual G s (2*B)) + 1/B * M (3*X) (P (G ∪ s)) := by
    rw [he]
    apply (M_add (res_cont _ _ _) _ _).trans
    rw [M_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((inv_weight (hb.trans_le hbt)).trans (one_div_le_one_div_of_le hb hbt)) lpNorm_nonneg)
  have hF := f_nonneg hx (2*B)
  apply (pow_le_pow_left₀ (show 0 ≤ M (3*X) (W s) from lpNorm_nonneg) ht 2).trans
  calc
    _ ≤ 2*(M (3*X) (residual G s (2*B)))^2 + 2*(1/B * M (3*X) (P (G ∪ s)))^2 := by
      nlinarith [sq_nonneg (M (3*X) (residual G s (2*B)) - 1/B * M (3*X) (P (G ∪ s)))]
    _ ≤ 2*(2/B*(81*X^2*cost X B (2*B))) + 4*((1/B)^2 * (81*X^2 * F X (2*B))) := by
      rw [mul_pow (1/B)]
      gcongr
      norm_num
    _ = _ := by rw [decomposition]; ring

lemma g_block {X H T : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (ht : 0 < T) (hlo : X/(2*H) < T) (j : ℕ) (s : Finset ℝ)
    (hs : full (Ioc ((2:ℝ)^j*T) (2*((2:ℝ)^j*T))) s) :
    (∫ u in Icc X (2*X), ‖g H (sym s) u‖^2) ≤
      10368*H*X * risk X ((2:ℝ)^j*T) / (2:ℝ)^j := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  let B := (2:ℝ)^j*T
  have hb : 0 < B := by unfold B;positivity
  have hp (y : ℝ) (hy : y ∈ s) : 0 < y := hb.trans ((hs y).mp hy).1.1
  apply (integral_estimate hx0 hh0.le (show 2*X+H ≤ 3*X by linarith) s hp).2.trans
  apply (mul_le_mul_of_nonneg_left (block_estimate hx0 hb s hs) (by norm_num : (0:ℝ) ≤ 16)).trans
  rw [← mul_assoc, mul_div_right_comm (10368*H*X)]
  apply mul_le_mul_of_nonneg_right _ (risk_pos hx0 hb)
  have hlow := (div_lt_iff₀ (show 0 < 2*H by positivity)).mp hlo
  unfold B
  field_simp
  nlinarith

end ZUpper
end
end

section
namespace ZUpper
open Finset
lemma combine (J : ℕ) (A : ℝ) (f p : ℕ → ℝ) (ha : 0 ≤ A) (_hf : ∀ j < J, 0 ≤ f j)
    (hp : ∀ j < J, 0 ≤ p j) (hb : ∀ j < J, (f j)^2 ≤ A*p j/(2:ℝ)^j) :
    (∑ j ∈ Finset.range J, f j)^2 ≤ 4*A*(∑ j ∈ Finset.range J, (1/Real.sqrt 2)^j*p j) := by
  let w : ℝ := 1 / Real.sqrt 2
  have hw : 0 < w := by unfold w; positivity
  have h2 : w^2 = 1/2 := by unfold w; rw [div_pow,Real.sq_sqrt (by norm_num), one_pow]
  have hw' : w ≤ 3/4 := by nlinarith
  have hgeo : (∑ j ∈ range J, w^j) ≤ 4 := by
    rw [geom_sum_eq (by linarith : w ≠ 1), div_le_iff_of_neg (by linarith : w-1 < 0)]
    linarith [show 0 ≤ w^J by positivity]
  have hg : ∀ j ∈ range J, 0 ≤ A*(w^j*p j) :=
    fun j hj => mul_nonneg ha (mul_nonneg (by positivity) (hp j (mem_range.mp hj)))
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range J) (r:=f) (f:=fun j => w^j)
    (fun j _ => by positivity) hg ?_).trans ?_
  · intro j hj
    apply (hb _ (mem_range.mp hj)).trans_eq
    calc
      _ = A * p j * (w^2)^j := by rw [h2, div_pow, one_pow]; ring
      _ = w^j * (A * (w^j * p j)) := by rw [pow_right_comm]; ring
  · apply (mul_le_mul_of_nonneg_right hgeo (sum_nonneg hg)).trans_eq
    rw [← mul_sum, ← mul_assoc]
end ZUpper

end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set

def Mwin (X : ℝ) (f : ℝ → ℂ) := lpNorm f 2 (volume.restrict (Icc X (2*X)))
def upperList (t : ℝ) := Classical.choose (full_exists t)
def layer (T : ℝ) (j : ℕ) := upperList ((2:ℝ)^j*T)
def ringList (T : ℝ) (j : ℕ) := layer T (j+1) \ layer T j
def fee (X T : ℝ) (J : ℕ) :=
  ∑ j ∈ Finset.range J, (1/Real.sqrt 2)^j * risk X ((2:ℝ)^j*T)
def budget (X T : ℝ) (J : ℕ) := F X T / T + fee X T J

lemma Mwin_sq (X H : ℝ) (S : Finset ℝ) :
    (Mwin X (g H S))^2 = ∫ u in Icc X (2*X), ‖g H S u‖^2 := by
  rw [Mwin,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (g_cont H S).aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

lemma Mwin_union (X H : ℝ) (a b : Finset ℝ) (hd : Disjoint a b) :
    Mwin X (g H (a ∪ b)) ≤ Mwin X (g H a) + Mwin X (g H b) := by
  have he : g H (a ∪ b) = g H a + g H b := by
    funext u
    exact Finset.sum_union hd
  rw [he]
  apply lpNorm_add_le (p:=2) _ (by norm_num)
  apply (memLp_two_iff_integrable_sq_norm (g_cont _ _).aestronglyMeasurable).mpr
  exact ((g_cont _ _).norm.pow 2).integrableOn_Icc

lemma layer_full (T : ℝ) (j : ℕ) : full (Ioc 0 ((2:ℝ)^j*T)) (layer T j) :=
  Classical.choose_spec (full_exists _)

lemma layer_succ (T : ℝ) (j : ℕ) : full (Ioc 0 (2*((2:ℝ)^j*T))) (layer T (j+1)) := by
  rw [show 2*((2:ℝ)^j*T) = (2:ℝ)^(j+1)*T by ring]
  exact layer_full _ _

lemma ring_full {T : ℝ} (ht : 0 < T) (j : ℕ) :
    full (Ioc ((2:ℝ)^j*T) (2*((2:ℝ)^j*T))) (ringList T j) := by
  have hb : 0 < (2:ℝ)^j*T := by positivity
  intro y
  rw [ringList,Finset.mem_sdiff,layer_succ,layer_full]
  constructor
  · rintro ⟨⟨⟨h₀,h₂⟩,hm⟩,h₁⟩
    exact ⟨⟨lt_of_not_ge (fun h => h₁ ⟨⟨h₀,h⟩,hm⟩), h₂⟩,hm⟩
  · rintro ⟨⟨h₁,h₂⟩,hm⟩
    exact ⟨⟨⟨hb.trans h₁,h₂⟩,hm⟩,fun h => h₁.not_ge h.1.2⟩

lemma tower (X H : ℝ) {T : ℝ} (ht : 0 < T) (J : ℕ) :
    Mwin X (g H (sym (layer T J))) ≤ Mwin X (g H (sym (layer T 0))) +
      ∑ j ∈ Finset.range J, Mwin X (g H (sym (ringList T j))) := by
  induction J with
  | zero => simp
  | succ j ih =>
    let B := (2:ℝ)^j*T
    have hb : 0 < B := by unfold B;positivity
    have ha := sym_full (le_refl 0) _ (layer_full T j)
    have hr := sym_full hb.le _ (ring_full ht j)
    have hc := sym_full (le_refl 0) _ (layer_succ T j)
    have hdis : Disjoint (sym (layer T j)) (sym (ringList T j)) := by
      rw [Finset.disjoint_left]
      intro y hy hz
      exact ((hr y).mp hz).1.1.not_ge ((ha y).mp hy).1.2
    have he : sym (layer T (j+1)) = sym (layer T j) ∪ sym (ringList T j) := by
      ext y
      rw [Finset.mem_union,ha,hr,hc]
      change ((0 < |y| ∧ |y| ≤ 2*B) ∧ 0 < mult y) ↔
        ((0 < |y| ∧ |y| ≤ B) ∧ 0 < mult y) ∨ ((B < |y| ∧ |y| ≤ 2*B) ∧ 0 < mult y)
      constructor
      · rintro ⟨⟨h,h₂⟩,hm⟩
        rcases le_or_gt |y| B with hl|hl
        · exact Or.inl ⟨⟨h,hl⟩,hm⟩
        exact Or.inr ⟨⟨hl,h₂⟩,hm⟩
      · rintro (⟨⟨h,h₂⟩,hm⟩|⟨⟨h,h₂⟩,hm⟩)
        · exact ⟨⟨h,by linarith⟩,hm⟩
        exact ⟨⟨hb.trans h,h₂⟩,hm⟩
    rw [he,Finset.sum_range_succ,← add_assoc]
    exact (Mwin_union X H _ _ hdis).trans (add_le_add ih le_rfl)

lemma fee_pos {X T : ℝ} (hx : 0 < X) (ht : 0 < T) (J : ℕ) : 0 ≤ fee X T J := by
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (risk_pos hx (by positivity)))

lemma budget_pos {X T : ℝ} (hx : 0 < X) (ht : 0 < T) (J : ℕ) : 0 ≤ budget X T J := by
  exact add_nonneg (div_nonneg (f_nonneg hx _) ht.le) (fee_pos hx ht J)

lemma high_layers {X H T : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (ht : 0 < T) (hlo : X/(2*H) < T) (J : ℕ) :
    (∑ j ∈ Finset.range J, Mwin X (g H (sym (ringList T j))))^2 ≤
      4*(10368*H*X)*fee X T J := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  apply combine J _ (fun j => Mwin X (g H (sym (ringList T j))))
    (fun j => risk X ((2:ℝ)^j*T)) (by positivity) (fun _ _ => lpNorm_nonneg)
    (fun _ _ => risk_pos hx0 (by positivity))
  intro j _
  rw [Mwin_sq]
  exact g_block hx hh hhx ht hlo j _ (ring_full ht j)

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set Complex

lemma wDer (s : Finset ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (W s) (P s u / (u:ℂ)) u := by
  unfold P W
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro y _
  have h0 : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have h := (((hasDerivAt_id' (u:ℂ)).cpow_const (c:=rho y)
    (ofReal_mem_slitPlane.mpr hu)).comp_ofReal.const_mul (mult y:ℂ)).div_const (rho y)
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one] at h
  unfold wave
  convert h using 1
  have hy := rho_ne y
  field_simp

lemma intsq (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hc : Continuous f) :
    (∫ v in Icc a b, f v)^2 ≤ (b-a) * ∫ v in Icc a b, f v^2 := by
  let z := ∫ v in Icc a b, f v
  have h0 := sub_pos.mpr hab
  have hi : IntegrableOn f (Icc a b) := hc.continuousOn.integrableOn_Icc
  have hi2 : IntegrableOn (fun t => f t^2) (Icc a b) :=
    (hc.pow 2).continuousOn.integrableOn_Icc
  have h1 : IntegrableOn (fun _ => z^2) (Icc a b) := continuousOn_const.integrableOn_Icc
  have hx : 0 ≤ ∫ v in Icc a b, (b-a)^2 * f v ^ 2 + z^2 - (2*(b-a)*z) * f v :=
    integral_nonneg fun v => by dsimp; nlinarith [sq_nonneg ((b-a)*f v-z)]
  have hsum : IntegrableOn (fun v => (b-a)^2 * f v ^ 2 + z^2) (Icc a b) :=
    (hi2.const_mul ((b-a)^2)).add h1
  rw [integral_sub hsum (hi.const_mul _),
    integral_add (hi2.const_mul _) h1, integral_const_mul, setIntegral_const,
    integral_const_mul, Real.volume_real_Icc_of_le hab.le, smul_eq_mul] at hx
  apply le_of_mul_le_mul_left _ h0
  dsimp [z] at hx
  linarith only [hx]

lemma low_pt (s : Finset ℝ) {X u H : ℝ} (hx : 0 < X) (hu : X ≤ u) (hh : 0 < H) :
    ‖g H s u‖ ^ 2 ≤ H/X^2 * (∫ v in Icc 0 H, ‖P s (u+v)‖^2) := by
  let r := fun v : ℝ => P s v / (v : ℂ)
  have hq : u < u+H := by linarith
  have hc : ContinuousOn r (Icc u (u+H)) := by
    apply (P_cont s).continuousOn.div Complex.continuous_ofReal.continuousOn
    intro v hv
    exact_mod_cast (show 0 < v by linarith [hv.1]).ne'
  have he : g H s u = ∫ v in Icc u (u+H), r v := by
    rw [g_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq.le]
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W s) (fun t ht => ?_) ?_
    · rw [uIcc_of_le hq.le] at ht
      exact wDer s (by linarith [ht.1])
    · exact (by rw [uIcc_of_le hq.le]; exact hc : ContinuousOn r (uIcc u (u+H))).intervalIntegrable
  have hi : IntegrableOn (fun v => ‖P s v‖) (Icc u (u+H)) :=
    (P_cont s).norm.continuousOn.integrableOn_Icc
  have hn : ‖g H s u‖ ≤ (∫ v in Icc u (u+H), ‖P s v‖)/X := by
    rw [he, ← integral_div]
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hc.norm.integrableOn_Icc (hi.div_const X) measurableSet_Icc ?_)
    intro v hv
    dsimp [r]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hv.1] : 0 < v)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hx (hu.trans hv.1)
  have hsq := intsq u (u+H) hq _ (P_cont s).norm
  rw [add_sub_cancel_left] at hsq
  apply (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr hn |>.trans
  rw [div_pow]
  conv_rhs => rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
  conv_rhs => simp only [add_comm u]
  rw [intervalIntegral.integral_comp_add_right (fun t => ‖P s t‖^2) u,
    zero_add, add_comm H u, intervalIntegral.integral_of_le hq.le,
    ← integral_Icc_eq_integral_Ioc]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

lemma low (X H : ℝ) (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X) (s : Finset ℝ) :
    (∫ u in Icc X (2*X), ‖g H s u‖^2) ≤ H^2/X^2 * (M (3*X) (P s))^2 := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  let q := fun u v : ℝ => ‖P s (u+v)‖^2
  have hqi : Integrable (Function.uncurry q) ((volume.restrict (Icc X (2*X))).prod
      (volume.restrict (Icc (0:ℝ) H))) := by
    have hc : Continuous (Function.uncurry q) :=
      ((P_cont s).comp (continuous_fst.add continuous_snd)).norm.pow 2
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have he (v : ℝ) (hv : v ∈ Icc 0 H) :
      (∫ u in Icc X (2*X), q u v) ≤ (M (3*X) (P s))^2 := by
    have hpi : IntegrableOn (fun t => ‖P s t‖^2) (Icc 0 (3*X)) :=
      ((P_cont s).norm.pow 2).continuousOn.integrableOn_Icc
    have hr : X ≤ 2*X := by linarith
    unfold q
    rw [M_sq (P_cont s), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_comp_add_right (fun t => ‖P s t‖^2) v,
      intervalIntegral.integral_of_le (add_le_add_left hr _)]
    apply setIntegral_mono_set hpi (ae_of_all _ (fun _ => sq_nonneg _))
    exact Filter.Eventually.of_forall (fun u h => ⟨by linarith [h.1,hv.1],by linarith [h.2,hv.2]⟩)
  have hi : IntegrableOn (fun u => ‖g H s u‖^2) (Icc X (2*X)) :=
    ((g_cont H s).norm.pow 2).continuousOn.integrableOn_Icc
  have hm : IntegrableOn (fun _ => (M (3*X) (P s))^2) (Icc 0 H) :=
    continuousOn_const.integrableOn_Icc
  calc
    _ ≤ ∫ u in Icc X (2*X), H/X^2 * (∫ v in Icc 0 H, q u v) := by
      apply setIntegral_mono_on hi (hqi.integral_prod_left.const_mul _) measurableSet_Icc
      exact fun u hu => low_pt s hx0 hu.1 hh0
    _ = H/X^2 * (∫ v in Icc 0 H, ∫ u in Icc X (2*X), q u v) := by
      rw [integral_const_mul, integral_integral_swap hqi]
    _ ≤ H/X^2 * (∫ _v in Icc 0 H, (M (3*X) (P s))^2) :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hqi.integral_prod_right hm measurableSet_Icc he) (by positivity)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hh0.le, sub_zero, smul_eq_mul]
      ring
end ZUpper
end

end

section
noncomputable section
namespace ZUpper
open Complex

lemma nozero : mult 0 = 0 := by
  have hn : riemannZeta (rho 0) ≠ 0 := by
    simp only [rho, Complex.ofReal_zero, zero_mul, add_zero]
    intro he
    have hh := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZetaBoundary.zeta_second_order_remainder_explicit_of_pos
      (s:=1/2) (by norm_num) (by norm_num) (N:=1) (by norm_num)
    rw [he, Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow (by norm_num),
      Nat.cast_one, Nat.cast_one, Complex.one_cpow, Complex.one_cpow, Complex.one_cpow,
      Real.one_rpow] at hh
    norm_num [show (0:ℂ)-0-1/2-1/(1/2-1)-1/2*1/12 = 35/24 by ring,
      show (1:ℂ)/2 * (1/2+1) = 3/4 by ring, norm_div] at hh
  unfold mult
  rw [analyticOrderNatAt, (zeta_analytic _).analyticOrderAt_eq_zero.mpr hn]
  rfl

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set Complex
open scoped ComplexConjugate

lemma sym_eq {T : ℝ} {s S : Finset ℝ} (hs : full (Ioc 0 T) s)
    (hS : full (Icc (-T) T) S) : S = sym s := by
  ext y
  rw [hS, sym_full le_rfl s hs]
  change (-T ≤ y ∧ y ≤ T) ∧ 0 < mult y ↔ (0 < |y| ∧ |y| ≤ T) ∧ 0 < mult y
  rw [abs_le]
  refine ⟨fun h => ⟨⟨abs_pos.mpr ?_, h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
  intro he
  have hy := h.2
  rw [he,nozero] at hy
  exact (lt_irrefl 0) hy

lemma low_pos (X H T : ℝ) (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X) (ht : 0 < T)
    (htx : T ≤ X/H) (s : Finset ℝ) (hs : full (Ioc 0 T) s) :
    (∫ u in Icc X (2*X), ‖g H (sym s) u‖^2) ≤ 324*H*X*(F X T/T) := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hsp : ∀ y ∈ s, 0 < y := fun y hy => ((hs y).mp hy).1.1
  have hg (u : ℝ) (hu : u ∈ Icc X (2*X)) : ‖g H (sym s) u‖^2 ≤ 4*‖g H s u‖^2 := by
    have h1 := hx0.le.trans hu.1
    have h2 := add_nonneg h1 hh0.le
    have he : g H (sym s) u = g H s u + conj (g H s u) := by
      simp only [g_eq,W_sym _ hsp h2,W_sym _ hsp h1,map_sub]
      ring
    have hnorm : ‖g H (sym s) u‖ ≤ 2*‖g H s u‖ := by
      rw [he]
      simpa [two_mul] using norm_add_le (g H s u) (conj (g H s u))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
  have hi (U : Finset ℝ) : IntegrableOn (fun u => ‖g H U u‖^2) (Icc X (2*X)) :=
    ((g_cont H U).norm.pow 2).continuousOn.integrableOn_Icc
  have hM := mean_three hx0 s hs
  have hf : 0 ≤ F X T := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hM) (by positivity)
  calc
    _ ≤ ∫ u in Icc X (2*X), 4 * ‖g H s u‖ ^ 2 :=
      setIntegral_mono_on (hi _) ((hi s).const_mul 4) measurableSet_Icc hg
    _ ≤ 4 * (H^2/X^2 * (81*X^2 * F X T)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((low X H hx hh hhx s).trans
        (mul_le_mul_of_nonneg_left hM (by positivity))) (by norm_num)
    _ = 324 * H * (H * F X T) := by field_simp; ring
    _ ≤ 324 * H * (X/T * F X T) := by
      have h' := (le_div_iff₀ hh0).mp htx
      have h : H ≤ X/T := (le_div_iff₀ ht).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hf) (by positivity)
    _ = _ := by ring

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open MeasureTheory Set

def psiStep (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

lemma transfer (X H Z C D Q : ℝ) (hx : 2 ≤ X) (hh : 1 ≤ H) (hc : 0 < C) (hd : 0 < D)
    (hq : 0 ≤ Q) (S : Finset ℝ) (_hS : full (Set.Icc (-Z) Z) S)
    (hr : let r := fun x => ((psiStep (x+H)-psiStep x-H:ℝ):ℂ) + g H S x
          MeasureTheory.IntegrableOn (fun x => ‖r x‖^2) (Set.Icc X (2*X)) ∧
          (∫ x in Set.Icc X (2*X), ‖r x‖^2) ≤ C*Real.log (2*X)^2)
    (hg : (∫ x in Set.Icc X (2*X), ‖g H S x‖^2) ≤ D*H*X*Q) :
    MeasureTheory.IntegrableOn (fun x => (psiStep (x+H)-psiStep x-H)^2) (Set.Icc X (2*X)) ∧
    (∫ x in Set.Icc X (2*X), (psiStep (x+H)-psiStep x-H)^2) ≤
      (2*C+2*D)*(H*X*Q+Real.log (2*X)^2) := by
  let R := fun x => psiStep (x+H)-psiStep x-H
  let s := Set.Icc X (2*X)
  let f := fun x => ‖(R x : ℂ) + g H S x‖ ^ 2
  let h := fun x => ‖g H S x‖ ^ 2
  have hm : Measurable psiStep := by
    exact (measurable_of_countable (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n)).comp (show Measurable (fun x : ℝ => ⌊x⌋₊) by fun_prop)
  have hR : Measurable R := ((hm.comp (measurable_id.add measurable_const)).sub hm).sub measurable_const
  have hi : IntegrableOn h s := ((g_cont H S).norm.pow 2).integrableOn_Icc
  have hf : IntegrableOn f s := hr.1
  have hu : IntegrableOn (fun x => 2 * (f x + h x)) s := (hf.add hi).const_mul 2
  have hb : ∀ x, (R x)^2 ≤ 2 * (f x + h x) := by
    intro x
    have ha := norm_sub_le ((R x : ℂ) + g H S x) (g H S x)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at ha
    have ha' := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at ha'
    unfold f h
    nlinarith [sq_nonneg (‖(R x : ℂ) + g H S x‖ - ‖g H S x‖)]
  have hI : IntegrableOn (fun x => (R x)^2) s := by
    apply Integrable.mono' hu (hR.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hb x
  refine ⟨hI, (integral_mono hI hu hb).trans ?_⟩
  rw [integral_const_mul, integral_add hf hi]
  have hu' : (∫ x in s, f x) ≤ C*Real.log (2*X)^2 := hr.2
  have hu'' : (∫ x in s, h x) ≤ D*H*X*Q := hg
  have hX : 0 < X := by linarith
  have hH : 0 < H := by linarith
  linarith [show 0 ≤ C * H * X * Q by positivity, show 0 ≤ D * Real.log (2*X)^2 by positivity]

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open Set MeasureTheory

lemma tower_sq {X H T : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (ht : 0 < T) (hlo : X/(2*H) < T) (htx : T ≤ X/H) (J : ℕ) :
    (∫ u in Icc X (2*X), ‖g H (sym (layer T J)) u‖^2) ≤
      100000*H*X*(budget X T J+budget (2*X) T J) := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hs : full (Ioc 0 T) (layer T 0) := by simpa only [pow_zero,one_mul] using layer_full T 0
  have hl := low_pos X H T hx hh hhx ht htx _ hs
  rw [← Mwin_sq] at hl
  have hu := high_layers hx hh hhx ht hlo J
  let l := Mwin X (g H (sym (layer T 0)))
  let u := ∑ j ∈ Finset.range J, Mwin X (g H (sym (ringList T j)))
  have hmid : (l+u)^2 ≤ 2*(324*H*X*(F X T/T)) + 2*(4*(10368*H*X)*fee X T J) := by
    change l^2 ≤ _ at hl
    change u^2 ≤ _ at hu
    nlinarith [sq_nonneg (l-u)]
  rw [← Mwin_sq]
  apply (pow_le_pow_left₀ (show 0 ≤ Mwin X (g H (sym (layer T J))) from lpNorm_nonneg)
    (tower X H ht J) 2).trans
  apply hmid.trans
  have h1 := mul_nonneg (mul_pos hh0 hx0).le (div_nonneg (f_nonneg hx0 T) ht.le)
  have h2 := mul_nonneg (mul_pos hh0 hx0).le (fee_pos hx0 ht J)
  have h3 := mul_nonneg (mul_pos hh0 hx0).le (budget_pos (show 0 < 2*X by positivity) ht J)
  rw [budget]
  linarith

lemma final_est (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℝ) (m L : ℕ), 2 ≤ X → 1 ≤ H → H ≤ X →
      let T := (2:ℝ)^m
      X/(2*H) < T → T ≤ X/H → X^2 ≤ (2:ℝ)^L → (2:ℝ)^L < 2*X^2 →
      (∀ Y : ℝ, Y = X ∨ Y = 2*X → ∀ j < L-m, let B := (2:ℝ)^j*T
        IntervalIntegrable (fun t => (F Y t + F Y B)/t^2) volume B (2*B)) ∧
      IntegrableOn (fun x => (psiStep (x+H)-psiStep x-H)^2) (Icc X (2*X)) ∧
      (∫ x in Icc X (2*X), (psiStep (x+H)-psiStep x-H)^2) ≤
        C*(H*X*(budget X T (L-m)+budget (2*X) T (L-m))+Real.log (2*X)^2) := by
  obtain ⟨C,hC,hz⟩ := Conjectures.TriangleLogSaving.Z01bV2 hRH
  refine ⟨2*C+2*100000,by positivity,?_⟩
  intro X H m L hx hh hhx T hlo htx hz₁ hz₂
  have ht : 0 < T := by unfold T; positivity
  have hx0 : 0 < X := by linarith
  have hml : m ≤ L := by
    have h : T ≤ (2:ℝ)^L :=
      htx.trans ((div_le_self hx0.le hh).trans ((show X ≤ X^2 by nlinarith).trans hz₁))
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h
  have he : (2:ℝ)^(L-m)*T = (2:ℝ)^L := by unfold T;rw [← pow_add,Nat.sub_add_cancel hml]
  have hfull : full (Ioc 0 ((2:ℝ)^L)) (layer T (L-m)) := by
    simpa only [he] using layer_full T (L-m)
  obtain ⟨S,hS,hr⟩ := hz X H ((2:ℝ)^L) hx hh hhx hz₁ hz₂
  have hQ := add_nonneg (budget_pos hx0 ht (L-m))
    (budget_pos (show 0 < 2*X by positivity) ht (L-m))
  constructor
  · intro Y _ j _ B
    have hb : 0 < B := by unfold B; positivity
    exact f_int Y B hb (by linarith)
  apply transfer X H _ C 100000 _ hx hh hC (by norm_num) hQ S hS hr
  rw [sym_eq hfull hS]
  exact tower_sq hx hh hhx ht hlo htx (L-m)

end ZUpper
end
end

theorem Conjectures.TriangleLogSaving.D02aV2 :
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let F : ℝ → ℝ → ℝ := fun x T =>
 ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
  (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
   ((mult y*mult z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x) else 0)
 else 0
(∀ T : ℝ, 0 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ) ∧
let ψ : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
let J : ℝ → ℝ → ℝ := fun X H =>
  ∫ x in Set.Icc X (2*X), (ψ (x+H)-ψ x-H)^2
∃ C : ℝ, 0 < C ∧ ∀ (X H : ℝ) (m L : ℕ), 2 ≤ X → 1 ≤ H → H ≤ X →
 let T := (2:ℝ)^m
 X/(2*H) < T → T ≤ X/H → X^2 ≤ (2:ℝ)^L → (2:ℝ)^L < 2*X^2 →
 let g : ℝ → ℝ → ℝ → ℝ := fun Y B t => (F Y t+F Y B)/t^2
 let P : ℝ → ℝ → ℝ := fun Y B => (F Y (2*B)+F Y B)/B+(∫ t in B..(2*B), g Y B t)
 let Q : ℝ → ℝ := fun Y => F Y T/T +
  ∑ j ∈ Finset.range (L-m), (1/Real.sqrt 2)^j*P Y ((2:ℝ)^j*T)
 (∀ Y : ℝ, Y = X ∨ Y = 2*X → ∀ j < L-m, let B := (2:ℝ)^j*T
  IntervalIntegrable (g Y B) MeasureTheory.volume B (2*B)) ∧
 MeasureTheory.IntegrableOn (fun x => (ψ (x+H)-ψ x-H)^2) (Set.Icc X (2*X)) ∧
 J X H ≤ C*(H*X*(Q X+Q (2*X))+Real.log (2*X)^2) := by
  intro hRH ρ mult full F
  exact ⟨fun T _ => ZUpper.full_exists T, ZUpper.final_est hRH⟩

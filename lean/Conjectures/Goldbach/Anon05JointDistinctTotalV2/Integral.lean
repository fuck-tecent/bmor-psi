import Conjectures.Goldbach.Anon05JointDistinctTotalV2.Foundation

/- Adapted from littlett0704, Anon05Joint (d9dbe967b). -/

section
open Real MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace Aj05Aux.Fourier

/- Character extraction and the Gaussian integral are adapted from
   Conjectures.Goldbach.Ogp04ShortDifference (OgpSd), including the
   phase and bell functions from Ogp04ShortDifference.Arithmetic. -/

def phase (k : ℤ) (t : ℝ) := Complex.exp ((k:ℂ) * Complex.I * (t:ℂ))
def bell (m V t : ℝ) := Complex.exp ((m:ℂ) * Complex.I * (t:ℂ) - (V:ℂ) * (t:ℂ)^2/2)

lemma phase_add (a b : ℤ) (t : ℝ) : phase (a+b) t = phase a t * phase b t := by
  simp [phase,add_mul,Complex.exp_add]

private lemma phase_integral (j : ℤ) :
    (∫ t in -π..π, phase j t) = if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,phase,two_mul,sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold phase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

private lemma extract {α : Type} (T : Finset α) (A : α → ℂ) (M : α → ℤ) (k : ℤ) :
    (∫ t in -π..π, (∑ x ∈ T, A x * phase (M x) t) * phase (-k) t) =
      (∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← phase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,phase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show M x + -k ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

private lemma bell_factor (m V t : ℝ) (k : ℤ) :
    bell m V t * phase (-k) t =
      Complex.exp (Complex.I * ((m:ℂ) - k) * t) *
      Complex.exp (-((V:ℂ) / 2) * (t:ℂ)^2) := by
  rw [bell, phase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma bell_prefix {V : ℝ} (hV : 0 < V) :
    √(π / (V / 2)) * √(2 * π * V) = 2 * π := by
  rw [← sqrt_mul (by positivity)]
  rw [show π / (V / 2) * (2 * π * V) = (2 * π)^2 by field_simp]
  exact sqrt_sq (by positivity)

theorem bell_exact (m V : ℝ) (hV : 0 < V) (k : ℤ) :
    (∫ t : ℝ, bell m V t * phase (-k) t) / (2 * (π : ℂ)) =
      ((exp (-((k:ℝ)-m)^2/(2*V)) / √(2*π*V) : ℝ) : ℂ) := by
  have h : 0 < ((V:ℂ)/2).re := by simp; positivity
  have hr : ((√(π / (V / 2)) : ℝ) : ℂ) =
      ((π:ℂ) / ((V:ℂ) / 2))^(1/2:ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  simp_rw [bell_factor]
  rw [fourierIntegral_gaussian h, ← hr]
  have he : -((m:ℂ)-k)^2 / (4*((V:ℂ)/2)) = ((-((k:ℝ)-m)^2 / (2*V) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm, bell_prefix hV, mul_comm]

private lemma bell_osc_norm (m V t : ℝ) (k : ℤ) :
    ‖bell m V t * phase (-k) t‖ = exp (-(V/2)*t^2) := by
  rw [bell_factor, norm_mul, norm_cexp_neg_mul_sq, Complex.norm_exp]
  simp

private lemma bell_outside {V t : ℝ} (hV : 1 ≤ V)
    (ht : t ∈ (Set.Ioc (-π) π)ᶜ) :
    exp (-(V/2)*t^2) ≤ (4/V) * exp (-(1/4)*t^2) := by
  have ht' : 1 ≤ t^2 := by
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and, not_le] at ht
    rcases le_or_gt t (-π) with h|h
    · nlinarith [pi_gt_three, sq_nonneg (t+1)]
    · nlinarith [pi_gt_three, ht h, sq_nonneg (t-1)]
  have hV' : 0 < V := by linarith
  have h1 : exp (-(V / 4)) ≤ 4 / V := by
    rw [le_div_iff₀ hV']
    nlinarith [mul_exp_neg_le_exp_neg_one (V / 4), exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  nlinarith

theorem bell_bound : ∃ C : ℝ, 0 < C ∧ ∀ m V : ℝ, 1 ≤ V → ∀ k : ℤ,
    ‖(∫ t in -π..π, bell m V t * phase (-k) t) / (2 * (π : ℂ)) -
      ((exp (-((k:ℝ)-m)^2/(2*V)) / √(2*π*V) : ℝ) : ℂ)‖ ≤ C / V := by
  refine ⟨4 * √(π / (1/4)) / (2 * π), by positivity, ?_⟩
  intro m V hV k
  have hV' : 0 < V := by linarith
  let f := fun t : ℝ => bell m V t * phase (-k) t
  have hf : Integrable f := by
    refine ⟨by unfold f bell phase; fun_prop, ?_⟩
    rw [← hasFiniteIntegral_norm_iff]
    unfold f
    simp_rw [bell_osc_norm]
    exact (integrable_exp_neg_mul_sq (show 0 < V/2 by positivity)).hasFiniteIntegral
  have hi := (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/4 by norm_num)).const_mul (4/V)
  rw [← bell_exact m V hV' k, ← sub_div, norm_div, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos two_pi_pos,
    intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    ← integral_add_compl measurableSet_Ioc hf, sub_add_cancel_left, norm_neg]
  refine (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm f).trans
    ((setIntegral_mono_on hf.norm.integrableOn hi.integrableOn
      measurableSet_Ioc.compl (fun t ht => (bell_osc_norm m V t k).trans_le
      (bell_outside hV ht))).trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by dsimp; positivity))))
    two_pi_pos.le).trans_eq ?_
  rw [integral_const_mul, integral_gaussian]
  ring


def value (z : ℤ × ℤ) : ℤ :=
  (omega ⟨z.1+1,z.2⟩ : ℤ) - (omega (As05.Z z) : ℤ)

def prob (X : ℕ) (k : ℤ) : ℝ :=
  (((As05.S X).filter (fun z => value z = k)).card : ℝ) / (As05.S X).card

lemma total_repr (X : ℕ) (t : ℝ) :
    total X t = ∑ z ∈ As05.S X, (1/((As05.S X).card:ℂ)) * phase (value z) t := by
  rw [←mul_sum, one_div, inv_mul_eq_div]
  unfold total
  refine congrArg (fun u : ℂ => u / ((As05.S X).card:ℂ)) ?_
  refine sum_congr rfl ?_
  intro z _
  have hz : As05.Z z + 1 = ⟨z.1+1,z.2⟩ := by
    apply Zsqrtd.ext <;> simp [As05.Z]
  rw [hz, value, Aj05Aux.phase, phase]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma total_cont (X : ℕ) : Continuous (total X) := by
  change Continuous (fun t => total X t)
  simp_rw [total_repr,phase]
  fun_prop

lemma inversion (X : ℕ) (k : ℤ) :
    (∫ t in -π..π, total X t * phase (-k) t) / (2 * π : ℂ) = (prob X k : ℂ) := by
  simp_rw [total_repr]
  rw [extract (As05.S X) (fun _ => (1/((As05.S X).card : ℂ))) value k,
    mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)),
    sum_const,nsmul_eq_mul,prob]
  push_cast
  ring

def gauss (W t : ℝ) : ℂ := Real.exp (-W*t^2)
def density (W : ℝ) (k : ℤ) := exp (-(k:ℝ)^2/(4*W)) / (2 * √(π*W))

lemma gauss_bound : ∃ D : ℝ, 0 < D ∧ ∀ W : ℝ, 1 ≤ W → ∀ k : ℤ,
    ‖(∫ t in -π..π, gauss W t * phase (-k) t) / (2 * π : ℂ) - (density W k : ℂ)‖ ≤ D/W := by
  obtain ⟨D,hD,hd⟩ := bell_bound
  refine ⟨D,hD,?_⟩
  intro W hW k
  have he (t : ℝ) : gauss W t = bell 0 (2*W) t := by
    unfold gauss bell
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [he]
  have hh := hd 0 (2*W) (by linarith) k
  rw [sub_zero, show 2*(2*W) = 4*W by ring, show 2*π*(2*W) = 2^2*(π*W) by ring,
    sqrt_mul (by positivity),sqrt_sq (by norm_num)] at hh
  exact hh.trans (div_le_div_of_nonneg_left hD.le (by linarith) (by linarith))

lemma gauss_tail {W t : ℝ} (hW : 1 ≤ W) (ht : W^(-3/8:ℝ) ≤ |t|) :
    ‖gauss W t‖ ≤ 24/W := by
  have hw : 0 < W := by linarith
  have h : W^(1/4:ℝ) ≤ W*t^2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hw.le _) ht 2
    rw [sq_abs,←Real.rpow_mul_natCast hw.le] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hh hw.le)
    rw [show (1/4:ℝ) = 1 + (-3/8:ℝ)*(↑(2:ℕ)) by norm_num,
      Real.rpow_add hw,Real.rpow_one]
  have he := Real.pow_div_factorial_le_exp (W^(1/4:ℝ)) (by positivity) 4
  rw [←Real.rpow_mul_natCast hw.le,show (1/4:ℝ)*↑(4:ℕ)=1 by norm_num, Real.rpow_one,
    show ((4:ℕ).factorial:ℝ)=24 by norm_num [Nat.factorial]] at he
  unfold gauss
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have hh := he.trans (Real.exp_le_exp.mpr h)
  field_simp
  linarith

lemma three_intervals {r h l : ℝ} (hr : 0 < r) (hrπ : r ≤ π)
    (hh0 : 0 ≤ h) {f : ℝ → ℂ} (hf : Continuous f)
    (hl : ∀ t, |t| ≤ r → ‖f t‖ ≤ l)
    (hh : ∀ t, |t| ≤ π → r ≤ |t| → ‖f t‖ ≤ h) :
    ‖∫ t in -π..π, f t‖ ≤ 2 * π * h + 2 * r * l := by
  have hleft : ‖∫ t in -π..-r, f t‖ ≤ h * (π-r) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h) _).trans_eq
    · rw [abs_of_nonneg (by linarith : 0 ≤ -r - -π)]
      ring
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [Set.mem_Ioc] at hx
    apply hh
    · rw [abs_of_nonpos (by linarith : x ≤ 0)]; linarith
    rw [abs_of_nonpos (by linarith : x ≤ 0)]; linarith
  have hright : ‖∫ t in r..π, f t‖ ≤ h * (π-r) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h) _).trans_eq
    · rw [abs_of_nonneg (by linarith : 0 ≤ π-r)]
    intro x hx
    rw [Set.uIoc_of_le hrπ,Set.mem_Ioc] at hx
    apply hh
    · rw [abs_of_pos (by linarith : 0 < x)]; exact hx.2
    rw [abs_of_pos (by linarith : 0 < x)]; exact hx.1.le
  have hmid : ‖∫ t in -r..r, f t‖ ≤ l * (2*r) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=l) _).trans_eq
    · rw [abs_of_nonneg (by linarith : 0 ≤ r - -r)]
      ring
    intro x hx
    rw [Set.uIoc_of_le (by linarith),Set.mem_Ioc] at hx
    exact hl x (abs_le.mpr ⟨hx.1.le,hx.2⟩)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-π) r)
    (hf.intervalIntegrable r π),
    ←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-π) (-r))
      (hf.intervalIntegrable (-r) r)]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add hleft hmid)) hright).trans
  nlinarith only [mul_nonneg hr.le hh0]

lemma norm_phase (k : ℤ) (t : ℝ) : ‖phase k t‖ = 1 := by
  simp [phase,Complex.norm_exp]

lemma local_inv {X : ℕ} {H L : ℝ} (hH : 0 < H) (hW : 1 ≤ V X)
    (hh : ∀ t : ℝ, |t| ≤ π → (V X)^(-3/8:ℝ) ≤ |t| → ‖total X t‖ ≤ H / V X)
    (hl : ∀ t : ℝ, |t| ≤ (V X)^(-3/8:ℝ) →
      ‖total X t - (Real.exp (-(V X)*t^2):ℂ)‖ ≤ L * (V X)^(-1/4:ℝ)) (k : ℤ) :
    ‖(prob X k : ℂ) - (∫ t in -π..π, gauss (V X) t * phase (-k) t) / (2*π:ℂ)‖ ≤
      (H+24) / V X + (L/π)/(V X)^(5/8:ℝ) := by
  have hw : 0 < V X := by linarith
  let F := fun t => total X t * phase (-k) t
  let G := fun t => gauss (V X) t * phase (-k) t
  have hf : Continuous F := (total_cont X).mul (by unfold phase; fun_prop)
  have hg : Continuous G := by unfold G gauss phase; fun_prop
  have hnorm (t : ℝ) : ‖F t - G t‖ = ‖total X t - gauss (V X) t‖ := by
    simp only [F,G,←sub_mul,norm_mul,norm_phase,mul_one]
  have hrπ : (V X)^(-3/8:ℝ) ≤ π := (Real.rpow_le_one_of_one_le_of_nonpos hW
    (by norm_num : (-3/8:ℝ)≤0)).trans (by linarith only [Real.pi_gt_three])
  have h1 (t : ℝ) (ht : |t| ≤ (V X)^(-3/8:ℝ)) :
      ‖F t-G t‖ ≤ L * (V X)^(-1/4:ℝ) := by rw [hnorm]; exact hl t ht
  have h2 (t : ℝ) (ht : |t| ≤ π) (ht' : (V X)^(-3/8:ℝ) ≤ |t|) :
      ‖F t-G t‖ ≤ (H+24) / V X := by
    rw [hnorm,add_div]
    exact (norm_sub_le ..).trans (add_le_add (hh t ht ht') (gauss_tail hW ht'))
  rw [←inversion, ←sub_div,norm_div, ←Complex.ofReal_ofNat, ←Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.two_pi_pos]
  change ‖(∫ t in -π..π, F t) - (∫ t in -π..π, G t)‖ / (2*π) ≤ _
  rw [←intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
  apply (div_le_div_of_nonneg_right
    (three_intervals (by positivity) hrπ (by positivity : 0 ≤ (H+24)/V X)
      (hf.sub hg) h1 h2) Real.two_pi_pos.le).trans_eq
  have he : (V X)^(-3/8:ℝ) * (V X)^(-1/4:ℝ) = ((V X)^(5/8:ℝ))⁻¹ := by
    rw [←Real.rpow_add hw,←Real.rpow_neg hw.le]
    norm_num
  rw [show 2 * (V X)^(-3/8:ℝ) * (L * (V X)^(-1/4:ℝ)) =
        2*L*((V X)^(-3/8:ℝ) * (V X)^(-1/4:ℝ)) by ring, he]
  field_simp

lemma all_bounds {A B D W H L : ℝ} (hH : 0<H) (hD : 0<D) (hW : 1≤W)
    (a : ℂ)
    (h1 : ‖(A:ℂ)-a‖ ≤ (H+24)/W + (L/π)/W^(5/8:ℝ))
    (h2 : ‖a-(B:ℂ)‖ ≤ D/W) :
    |A-B| ≤ (H+24+L/π+D)/W^(5/8:ℝ) := by
  have h : W^(5/8:ℝ) ≤ W := (Real.rpow_le_rpow_of_exponent_le hW
    (by norm_num : (5/8:ℝ)≤1)).trans_eq (Real.rpow_one W)
  rw [←Real.norm_eq_abs, ←Complex.norm_real,Complex.ofReal_sub]
  apply (norm_sub_le_norm_sub_add_norm_sub _ a _).trans
  rw [add_div (H+24+L/π),add_div (H+24)]
  have hw : 0 < W := by linarith
  exact add_le_add (h1.trans (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h) le_rfl))
    (h2.trans (div_le_div_of_nonneg_left hD.le (by positivity) h))

end Aj05Aux.Fourier
namespace Aj05Aux

theorem fourier
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ π →
      (V X)^(-3/8:ℝ) ≤ |t| → ‖total X t‖ ≤ C / V X)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ (V X)^(-3/8:ℝ) →
      ‖total X t - (Real.exp (-(V X)*t^2):ℂ)‖ ≤ C * (V X)^(-1/4:ℝ)) :
    (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => ((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).card : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ m : ℤ, |((((S X).filter (fun z => F (z.1+1) z.2 - F z.1 z.2 = m)).card : ℝ)/(S X).card) - Real.exp (-((m : ℝ)^2)/(4*U X))/(2*Real.sqrt (Real.pi*U X))| ≤ C / (U X)^(5/8 : ℝ)) := by
  classical
  obtain ⟨H,hH,hhigh⟩ := hh
  obtain ⟨L,hL,hlow⟩ := hl
  obtain ⟨D,hD,hgauss⟩ := Fourier.gauss_bound
  have hv : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : ∀ᶠ X : ℕ in atTop, ∀ m : ℤ,
      |Fourier.prob X m - Fourier.density (V X) m| ≤ (H+24+L/π+D)/(V X)^(5/8:ℝ) := by
    filter_upwards [hhigh,hlow,hv.eventually (eventually_ge_atTop 1)] with X h1 h2 h3 m
    exact Fourier.all_bounds hH hD h3 _ (Fourier.local_inv hH h3 h1 h2 m) (hgauss _ h3 m)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  exact ⟨H+24+L/π+D,by positivity,N,hN⟩

end Aj05Aux
end
end

section
open Real MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace Aj05.Inversion

/- Adapted from the character extraction and joint Gaussian estimates in
   Conjectures.Goldbach.Ogp04ShortDifference (OgpSd). -/
open Aj05Aux.Fourier (phase phase_add bell_bound three_intervals norm_phase)
open Aj05Aux (omega V)

private lemma phase_integral (j : ℤ) :
    (∫ t in -π..π, phase j t) = if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,phase,two_mul,sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold phase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

private lemma extract {α : Type} (T : Finset α) (A : α → ℂ) (M : α → ℤ) (k : ℤ) :
    (∫ t in -π..π, (∑ x ∈ T, A x * phase (M x) t) * phase (-k) t) =
      (∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← phase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,phase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show M x + -k ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

private lemma gauss_peak {W : ℝ} (hW : 0 < W) (k : ℤ) :
    ‖((exp (-((k:ℝ)-W)^2/(2*W)) / √(2*π*W) : ℝ) : ℂ)‖ ≤ 1 / √W := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he : exp (-((k:ℝ)-W)^2/(2*W)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (div_le_div_of_nonneg_right he (by positivity)).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (sqrt_le_sqrt (by nlinarith [pi_gt_three])))

private lemma gauss_mul_est {W C : ℝ} (hW : 1 ≤ W) (hC : 0 < C) {a b x y : ℂ}
    (ha : ‖a - x‖ ≤ C / W) (hb : ‖b - y‖ ≤ C / W)
    (hx : ‖x‖ ≤ 1 / √W) (hy : ‖y‖ ≤ 1 / √W) :
    ‖a*b - x*y‖ ≤ C * (2+C) / (W * √W) := by
  have hw : 0 < W := by linarith
  have h1 : ‖b‖ ≤ C/√W + 1/√W :=
    (norm_le_norm_sub_add b y).trans (add_le_add
      (hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (sqrt_le_iff.mpr ⟨hw.le, by nlinarith⟩))) hy)
  rw [show a*b - x*y = (a-x)*b + x*(b-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul ha h1 (norm_nonneg _) (by positivity))
    (mul_le_mul hx hb (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem bell_joint : ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ i j : ℤ,
    ‖((∫ t in -π..π, bell W t * phase (-i) t) / (2 * (π : ℂ))) *
      ((∫ u in -π..π, bell W u * phase (-j) u) / (2 * (π : ℂ))) -
      ((exp (-(((i:ℝ)-W)^2+((j:ℝ)-W)^2)/(2*W))/(2*π*W) : ℝ) : ℂ)‖ ≤
    C / (W * √W) := by
  obtain ⟨C,hC,main⟩ := bell_bound
  refine ⟨C * (2+C),by positivity,?_⟩
  intro W hW i j
  have hw : 0 < W := by linarith
  have h := gauss_mul_est hW hC (main W W hW i) (main W W hW j)
    (gauss_peak hw i) (gauss_peak hw j)
  rw [← Complex.ofReal_mul,div_mul_div_comm (exp _), mul_self_sqrt (by positivity),
    ← exp_add, ← add_div, ← neg_add] at h
  exact h

def first (w : ℤ × ℤ) : ℤ := (omega (As05.Z w) : ℤ)
def second (w : ℤ × ℤ) : ℤ := (omega ⟨w.1+1,w.2⟩ : ℤ)
def prob (X : ℕ) (i j : ℤ) : ℝ :=
  (((As05.S X).filter (fun z => first z = i ∧ second z = j)).card : ℝ) / (As05.S X).card

lemma repr (X : ℕ) (s t : ℝ) :
    cf X s t = ∑ z ∈ As05.S X, 1/((As05.S X).card:ℂ) * phase (first z) s * phase (second z) t := by
  simp_rw [mul_assoc]
  rw [←mul_sum, one_div, inv_mul_eq_div]
  unfold cf
  refine congrArg (fun u : ℂ => u / ((As05.S X).card:ℂ)) ?_
  refine sum_congr rfl ?_
  intro z _
  have hz : As05.Z z + 1 = ⟨z.1+1,z.2⟩ := by
    apply Zsqrtd.ext <;> simp [As05.Z]
  rw [hz, first, second, Aj05Aux.phase, phase, phase, ←Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma cf_cont (X : ℕ) : Continuous (Function.uncurry (cf X)) := by
  change Continuous (fun p : ℝ × ℝ => cf X p.1 p.2)
  simp_rw [repr,phase]
  fun_prop

lemma inversion (X : ℕ) (i j : ℤ) :
    (∫ s in -π..π, (∫ t in -π..π, cf X s t * phase (-i) s * phase (-j) t)) /
      ((2 * π : ℂ)^2) = (prob X i j : ℂ) := by
  let T := (As05.S X).filter (fun z => second z = j)
  let A := 1/((As05.S X).card : ℂ)
  have he (s : ℝ) : (∫ t in -π..π, cf X s t * phase (-i) s * phase (-j) t) =
        ((∑ z ∈ T, A * phase (first z) s) * phase (-i) s) * (2 * π : ℂ) := by
    let H (z : ℤ × ℤ) := A * phase (first z) s * phase (-i) s
    have hf (t : ℝ) : cf X s t * phase (-i) s = ∑ z ∈ As05.S X, H z * phase (second z) t := by
      rw [repr,sum_mul]
      exact sum_congr rfl fun _ _ => by unfold H A; ring
    simp_rw [hf]
    rw [extract _ H second j, sum_mul]
    simp only [T,H,sum_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,extract T (fun _ => A) first i,
    mul_assoc,← sq,mul_div_cancel_right₀ _ (by
      exact pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)))]
  rw [sum_const,nsmul_eq_mul,show T.filter (fun z => first z = i) =
    (As05.S X).filter (fun z => first z = i ∧ second z = j) by
      ext z; simp only [T,mem_filter]; tauto]
  unfold prob A
  push_cast
  ring

lemma bell_norm (W t : ℝ) : ‖bell W t‖ = exp (-(W/2)*t^2) := by
  rw [bell,Complex.norm_exp]
  congr 1
  simp [←Complex.ofReal_pow]
  ring

lemma bell_tail {W t : ℝ} (hW : 1 ≤ W) (ht : W^(-7/16:ℝ) ≤ |t|) :
    ‖bell W t‖ ≤ ((16:ℕ).factorial:ℝ)*2^16 / W^2 := by
  have hw : 0 < W := by linarith
  have h : W^(1/8:ℝ)/2 ≤ W/2*t^2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hw.le _) ht 2
    rw [sq_abs,←Real.rpow_mul_natCast hw.le] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0≤W/2))
    rw [show (1/8:ℝ) = 1 + (-7/16:ℝ)*(↑(2:ℕ)) by norm_num,
      Real.rpow_add hw,Real.rpow_one]
    exact le_of_eq (by ring)
  have he := Real.pow_div_factorial_le_exp (W^(1/8:ℝ)/2) (by positivity) 16
  rw [div_pow,←Real.rpow_mul_natCast hw.le,show (1/8:ℝ)*↑(16:ℕ)=2 by norm_num,
    Real.rpow_two] at he
  rw [bell_norm,neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have hh := he.trans (Real.exp_le_exp.mpr h)
  field_simp at hh ⊢
  linarith

def tr (f : ℝ → ℝ → ℂ) : ℂ :=
  ∫ s in -π..π, (∫ t in -π..π, f s t)

lemma tr_sub {f g : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) :
    tr f - tr g = tr (fun s t => f s t - g s t) := by
  have hc {F : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry F)) :
      Continuous (fun s => ∫ t in -π..π, F s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _
  have hsi {F : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry F)) (s : ℝ) :
      IntervalIntegrable (F s) volume (-π) π :=
    (show Continuous (F s) from h.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  unfold tr
  rw [← intervalIntegral.integral_sub ((hc hf).intervalIntegrable ..) ((hc hg).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro s _
  exact (intervalIntegral.integral_sub (hsi hf s) (hsi hg s)).symm

lemma tr_bound {r h l : ℝ} (hr : 0 < r) (hrπ : r ≤ π) (hh0 : 0 ≤ h)
    {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hl : ∀ s t, |s| ≤ r → |t| ≤ r → ‖f s t‖ ≤ l)
    (hh : ∀ s t, |s| ≤ π → |t| ≤ π → r ≤ max |s| |t| → ‖f s t‖ ≤ h) :
    ‖tr f‖ ≤ 2*(2*π)^2*h + 4*r^2*l := by
  have hcont : Continuous (fun s => ∫ t in -π..π, f s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  have h1 (s : ℝ) (hs : |s| ≤ r) :
      ‖∫ t in -π..π, f s t‖ ≤ 2*π*h + 2*r*l := by
    refine three_intervals hr hrπ hh0 ?_ (fun t ht => hl s t hs ht) ?_
    · exact hf.comp (continuous_const.prodMk continuous_id)
    · intro t ht ht'
      exact hh s t (hs.trans hrπ) ht (ht'.trans (le_max_right ..))
  have h2 (s : ℝ) (hs : |s| ≤ π) (hs' : r ≤ |s|) :
      ‖∫ t in -π..π, f s t‖ ≤ 2*π*h := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h) _).trans_eq
    · rw [abs_of_nonneg (by linarith only [pi_pos] : 0 ≤ π - -π)]
      ring
    intro t ht
    rw [Set.uIoc_of_le (by linarith only [pi_pos]),Set.mem_Ioc] at ht
    exact hh s t hs (abs_le.mpr ⟨ht.1.le,ht.2⟩) (hs'.trans (le_max_left ..))
  apply (three_intervals hr hrπ (by positivity : 0 ≤ 2*π*h) hcont h1 h2).trans
  linarith only [mul_le_mul_of_nonneg_right hrπ (by positivity : 0 ≤ π*h)]

lemma bell_le_one {W : ℝ} (hW : 1 ≤ W) (s : ℝ) : ‖bell W s‖ ≤ 1 := by
  rw [bell_norm]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by linarith)) (sq_nonneg s))

def cost : ℝ := ((16:ℕ).factorial:ℝ)*2^16

lemma bell_joint_tail {W s t : ℝ} (hW : 1 ≤ W) (ht : W^(-7/16:ℝ) ≤ max |s| |t|) :
    ‖bell W s * bell W t‖ ≤ cost / W^2 := by
  rw [norm_mul]
  rcases le_max_iff.mp ht with hs|ht
  · exact (mul_le_of_le_one_right (norm_nonneg _) (bell_le_one hW _)).trans (bell_tail hW hs)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (bell_le_one hW _)).trans (bell_tail hW ht)

def joint (W : ℝ) (i j : ℤ) : ℝ :=
  exp (-(((i:ℝ)-W)^2+((j:ℝ)-W)^2)/(2*W))/(2*π*W)
def factor (W : ℝ) (i : ℤ) : ℂ := (∫ t in -π..π, bell W t * phase (-i) t)/(2 * π : ℂ)
def osc (f : ℝ → ℝ → ℂ) (i j : ℤ) (s t : ℝ) := f s t * phase (-i) s * phase (-j) t
def product (W s t : ℝ) := bell W s * bell W t

lemma product_cont (W : ℝ) : Continuous (Function.uncurry (product W)) := by
  change Continuous (fun z : ℝ × ℝ => product W z.1 z.2)
  unfold product bell
  fun_prop

lemma osc_cont {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) (i j : ℤ) :
    Continuous (Function.uncurry (osc f i j)) := by
  have hf' : Continuous (fun z : ℝ × ℝ => f z.1 z.2) := hf
  change Continuous (fun z : ℝ × ℝ => f z.1 z.2 * phase (-i) z.1 * phase (-j) z.2)
  exact (hf'.mul (by unfold phase; fun_prop)).mul (by unfold phase; fun_prop)

lemma osc_norm (f g : ℝ → ℝ → ℂ) (i j : ℤ) (s t : ℝ) :
    ‖osc f i j s t - osc g i j s t‖ = ‖f s t - g s t‖ := by
  simp only [osc,←sub_mul,norm_mul,norm_phase,mul_one]

lemma tr_product (W : ℝ) (i j : ℤ) :
    tr (osc (product W) i j) / (2*π:ℂ)^2 = factor W i * factor W j := by
  have he (s t : ℝ) : osc (product W) i j s t =
      (bell W s * phase (-i) s) * (bell W t * phase (-j) t) := by
    unfold osc product
    ring
  unfold tr factor
  simp_rw [he,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,div_mul_div_comm,←sq]

lemma join_bounds {H L D A B W : ℝ} (hH : 0 < H) (hD : 0 < D) (hW : 1 ≤ W)
    (z : ℂ) (h1 : ‖(A:ℂ)-z‖ ≤ 2*(H+cost)/W^2 + (L/π^2)/W^(9/8:ℝ))
    (h2 : ‖z-(B:ℂ)‖ ≤ D/(W*√W)) :
    |A-B| ≤ (2*(H+cost)+L/π^2+D)/W^(9/8:ℝ) := by
  have hw : 0<W := by linarith
  have hsq : W^(9/8:ℝ) ≤ W^2 := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
  have hs : W^(9/8:ℝ) ≤ W*√W := by
    apply (Real.rpow_le_rpow_of_exponent_le hW (by norm_num : (9/8:ℝ) ≤ 1+1/2)).trans_eq
    rw [Real.rpow_add hw,Real.rpow_one,Real.sqrt_eq_rpow]
  have hc : 0 ≤ cost := by unfold cost; positivity
  rw [←Real.norm_eq_abs, ←Complex.norm_real,Complex.ofReal_sub]
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  rw [add_div (2*(H+cost)+L/π^2),add_div (2*(H+cost))]
  exact add_le_add (h1.trans (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq) le_rfl))
    (h2.trans (div_le_div_of_nonneg_left hD.le (by positivity) hs))

end Aj05.Inversion
end
end

import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula

section
open MeasureTheory
namespace SmoothD2

theorem tail_sum (x : ℝ) (hx : 2 ≤ x) :
    Summable (fun n : ℕ => Real.exp ((-2*((n:ℝ)+1))*(Real.log x-1/2))) ∧
    (∑' n : ℕ, Real.exp ((-2*((n:ℝ)+1))*(Real.log x-1/2))) ≤ 20 / x^2 := by
  have hx0 : 0 < x := by linarith
  have hx2 : 4 ≤ x^2 := by nlinarith
  let r := Real.exp 1 / x^2
  have hr : 0 < r := by unfold r; positivity
  have hr3 : r ≤ 3/4 := by
    unfold r
    rw [div_le_iff₀ (by positivity : 0 < x^2)]
    linarith [Real.exp_one_lt_d9]
  have hr1 : r < 1 := by linarith
  have hrep : (fun n : ℕ => Real.exp ((-2*((n:ℝ)+1))*(Real.log x-1/2))) =
      fun n : ℕ => r^n * r := by
    funext n
    have he : r = Real.exp (1 - 2*Real.log x) := by
      unfold r
      rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hx0, sq]
    rw [he, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hrep]
  have hs := hasSum_geometric_of_lt_one hr.le hr1
  refine ⟨(hs.mul_right r).summable, ?_⟩
  rw [(hs.mul_right r).tsum_eq]
  calc
    _ ≤ 4*r := mul_le_mul_of_nonneg_right
      ((inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-r)).mpr (by linarith)) hr.le
    _ = (4*Real.exp 1)/x^2 := by unfold r; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)

theorem kernel_mass (x : ℝ) (hx : 2 ≤ x) (P ω : ℝ → ℝ) (hp : ∀ v, 0 ≤ P v)
    (hi : MeasureTheory.Integrable P) (hn : (∫ v : ℝ, P v) = 1)
    (hw : ∀ v, 0 ≤ ω v ∧ ω v ≤ 1 ∧ (1/2 ≤ |v| → ω v = 0)) :
    (∫ s : ℝ, ‖P (s - Real.log x) * ω (s - Real.log x) * Real.exp (-(s - Real.log x)/2) / x‖) ≤
      2 / x := by
  have hx0 : 0 < x := by linarith
  have he : ∀ v, ω v * Real.exp (-v/2) ≤ 2 := by
    intro v
    obtain ⟨_, hω, hz⟩ := hw v
    by_cases hv : 1/2 ≤ |v|
    · rw [hz hv, zero_mul]
      norm_num
    · have h : -v/2 ≤ Real.log 2 := by
        have h1 := (abs_lt.mp (lt_of_not_ge hv)).1
        linarith [Real.log_two_gt_d9]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hω).trans
        ((Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by norm_num : (0:ℝ) < 2)))
  calc
    _ ≤ ∫ s : ℝ, P (s - Real.log x) * (2 / x) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        ((hi.comp_sub_right _).mul_const _) ?_
      filter_upwards with s
      let v := s - Real.log x
      change ‖P v * ω v * Real.exp (-v/2) / x‖ ≤ P v * (2/x)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg
        (mul_nonneg (hp v) (hw v).1) (Real.exp_pos _).le) hx0.le),
        mul_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (he v) (hp v)) hx0.le
    _ = _ := by
      rw [integral_mul_const, integral_sub_right_eq_self, hn, one_mul]

end SmoothD2
end

section
open MeasureTheory FourierTransform Set
open scoped Real FourierTransform
namespace SmoothD2


noncomputable def damp (a : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((-(a * |x|) : ℝ):ℂ)

theorem transform_damp (a : ℝ) (ha : 0 < a) (v : ℝ) :
    let b := 2*π*v
    𝓕 (damp a) v = ((2*a/(a^2+b^2):ℝ):ℂ) := by
  intro b
  let c : ℂ := a - (b:ℂ) * Complex.I
  let d : ℂ := a + (b:ℂ) * Complex.I
  let F := fun x : ℝ => Complex.exp (((-2*π*x*v:ℝ):ℂ) * Complex.I) • damp a x
  have hc : 0 < c.re := by simp [c, ha]
  have hd : (-d).re < 0 := by simp [d, ha]
  have hn : c ≠ 0 := fun h => by rw [h, Complex.zero_re] at hc; exact lt_irrefl _ hc
  have hm : d ≠ 0 := fun h => by rw [h, neg_zero, Complex.zero_re] at hd; exact lt_irrefl _ hd
  have hleft (x : ℝ) (hx : x ∈ Iic (0:ℝ)) :
      F x = Complex.exp (c * (x:ℂ)) := by
    unfold F damp c b
    rw [smul_eq_mul, ← Complex.exp_add, abs_of_nonpos hx]
    congr 1
    push_cast
    ring
  have hright (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      F x = Complex.exp (-d * (x:ℂ)) := by
    unfold F damp d b
    rw [smul_eq_mul, ← Complex.exp_add, abs_of_pos hx]
    congr 1
    push_cast
    ring

  have hL : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hc 0).congr_fun
      (fun x hx => (hleft x hx).symm) measurableSet_Iic
  have hR : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hd 0).congr_fun
      (fun x hx => (hright x hx).symm) measurableSet_Ioi
  have hj : Disjoint (Iic (0:ℝ)) (Ioi 0) := disjoint_left.mpr fun x h k => not_lt_of_ge (show x ≤ 0 from h) (show 0 < x from k)
  have hsum := setIntegral_union hj measurableSet_Ioi hL hR
  rw [Iic_union_Ioi, setIntegral_univ] at hsum
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, F x) = _
  rw [hsum, setIntegral_congr_fun measurableSet_Iic (show EqOn F
        (fun x : ℝ => Complex.exp (c * (x:ℂ))) (Iic 0) from fun x h => hleft x h),
    setIntegral_congr_fun measurableSet_Ioi (show EqOn F
        (fun x : ℝ => Complex.exp (-d * (x:ℂ))) (Ioi 0) from fun x h => hright x h),
    integral_exp_mul_complex_Iic hc, integral_exp_mul_complex_Ioi hd]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  rw [div_add_div _ _ hn hm]
  have hprod : c*d = (a:ℂ)^2 + (b:ℂ)^2 := by
    unfold c d
    rw [mul_comm, ← sq_sub_sq, mul_pow, Complex.I_sq]
    ring
  rw [hprod]
  push_cast
  congr 1
  unfold c d
  ring

theorem int_damp (a : ℝ) (ha : 0 < a) : Integrable (damp a) := by
  have hL : IntegrableOn (damp a) (Iic 0) := by
    apply (integrableOn_exp_mul_complex_Iic (a := (a:ℂ)) (by simpa using ha) 0).congr_fun _ measurableSet_Iic
    intro x hx
    unfold damp
    rw [abs_of_nonpos hx]
    push_cast
    ring_nf
  have hR : IntegrableOn (damp a) (Ioi 0) := by
    apply (integrableOn_exp_mul_complex_Ioi (a := -(a:ℂ)) (by simpa using ha) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    unfold damp
    rw [abs_of_pos hx]
    push_cast
    ring_nf
  simpa only [Iic_union_Ioi, integrableOn_univ] using hL.union hR

theorem poisson (U : ℝ) (hU : 0 < U) :
    let P : ℝ → ℝ := fun v => U/(Real.pi*(1+U^2*v^2))
    MeasureTheory.Integrable P ∧ ∀ y : ℝ,
    (∫ v : ℝ, (P v:ℂ) * Complex.exp (Complex.I * ((y*v:ℝ):ℂ))) =
      (Real.exp (-|y|/U):ℂ) := by
  intro P
  have hi : Integrable P := by
    have hc := (integrable_comp_mul_left_iff _ hU.ne').mpr integrable_inv_one_add_sq
    apply (hc.const_mul (U/π)).congr
    filter_upwards with v
    unfold P
    rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
  refine ⟨hi, ?_⟩
  intro y
  let a := 2*π/U
  have ha : 0 < a := by unfold a; positivity
  have he : 𝓕 (damp a) = (fun v => (P v:ℂ)) := by
    funext v
    rw [transform_damp a ha]
    congr 1
    unfold a P
    field_simp
  have hf : Integrable (𝓕 (damp a)) := by rw [he]; exact hi.ofReal
  have hc : Continuous (damp a) := by unfold damp; fun_prop
  have h := congrFun (hc.fourierInv_fourier_eq (int_damp a ha) hf) (y/(2*π))
  rw [he, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  have hx : damp a (y/(2*π)) = (Real.exp (-|y|/U):ℂ) := by
    rw [damp, Complex.ofReal_exp]
    congr 2
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*π)]
    unfold a
    field_simp
  rw [← hx, ← h]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul, mul_comm]
  congr 2
  rw [show -2*π*v* -(y/(2*π)) = y*v by field_simp]
  exact mul_comm _ _

end SmoothD2
end

section
open MeasureTheory

namespace SmoothD2

theorem difference (U C : ℝ) (hU : 1 ≤ U) (ω : ℝ → ℝ) (k : ℕ) (y : ℝ) :
    let P : ℝ → ℝ := fun v => U/(Real.pi*(1+U^2*v^2))
    let g : ℝ → ℝ := fun v : ℝ => (1-ω v)/((1/U)^2+v^2)
    let e : ℝ → ℂ := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
    MeasureTheory.Integrable P →
    (∫ v : ℝ, (P v:ℂ)*e (y*v)) = (Real.exp (-|y|/U):ℂ) →
    MeasureTheory.Integrable g →
    ‖∫ v : ℝ, (g v:ℂ) * e (y*v)‖ ≤ C/(1+|y|)^k →
    ‖(∫ v : ℝ, ((P v * ω v:ℝ):ℂ)*e (y*v))-(Real.exp (-|y|/U):ℂ)‖ ≤
      (C/Real.pi)/(U*(1+|y|)^k) := by
  intro P g e hP hF hg hG
  have hu : 0 < U := by linarith
  let D := 1 / (Real.pi*U)
  have hd : 0 < D := by unfold D; positivity
  have he : Continuous (fun v : ℝ => e (y*v)) := by unfold e; fun_prop
  have hen : ∀ᵐ v : ℝ, ‖e (y*v)‖ ≤ 1 := by
    filter_upwards with v
    unfold e
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h₁ : Integrable (fun v : ℝ => (P v:ℂ)*e (y*v)) :=
    (hP.ofReal (𝕜 := ℂ)).mul_bdd he.aestronglyMeasurable hen
  have h₂ : Integrable (fun v : ℝ => (D:ℂ) * ((g v:ℂ)*e (y*v))) :=
    ((hg.ofReal (𝕜 := ℂ)).mul_bdd he.aestronglyMeasurable hen).const_mul _
  have hdiff : ∀ v, P v * ω v = P v - D * g v := by
    intro v
    unfold P D g
    have hden : 0 < (1/U)^2+v^2 := by positivity
    field_simp
    ring
  have hi : (∫ v : ℝ, ((P v * ω v:ℝ):ℂ)*e (y*v)) =
      (Real.exp (-|y|/U):ℂ) - (D:ℂ)*(∫ v : ℝ, (g v:ℂ) * e (y*v)) := by
    rw [← hF, ← integral_const_mul, ← integral_sub h₁ h₂]
    apply integral_congr_ae
    filter_upwards with v
    rw [hdiff, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc]
  rw [hi, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left hG hd.le).trans_eq ?_
  unfold D
  ring

theorem normalize (P : ℝ → ℝ)
    (h : (∫ v : ℝ, (P v:ℂ)*Complex.exp (Complex.I * (((0:ℝ)*v:ℝ):ℂ))) = (Real.exp 0:ℂ)) :
    (∫ v : ℝ, P v) = 1 := by
  simpa [integral_complex_ofReal] using h

end SmoothD2
end

section
section
open MeasureTheory FourierTransform Set
open scoped Real FourierTransform
namespace SmoothD2
set_option maxHeartbeats 600000 in
lemma high (g : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n g) (k : ℕ) (C : ℝ) (hc : 0 < C)
    (hd : ∀ m : ℕ, m ≤ k → ∀ v : ℝ, |iteratedDeriv m g v| * (1+v^2) ≤ C) :
    MeasureTheory.Integrable g ∧ ∀ y : ℝ,
    ‖∫ v : ℝ, (g v:ℂ) * Complex.exp (Complex.I * ((y*v:ℝ):ℂ))‖ ≤
      (2:ℝ)^k * C * (1 + |∫ v : ℝ, (1+v^2)⁻¹|)/(1+|y|)^k := by
  let G := fun x : ℝ => (g x:ℂ)
  let J := ∫ v : ℝ, (1+v^2)⁻¹
  let M := C * (1+|J|)
  have hg (m : ℕ) : ContDiff ℝ m G := Complex.ofRealCLM.contDiff.comp (hs m)
  have hdom (m : ℕ) (hm : m ≤ k) (v : ℝ) :
      |iteratedDeriv m g v| ≤ C * (1+v^2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (hd m hm v)
  have hi : Integrable (fun v : ℝ => C * (1+v^2)⁻¹) := integrable_inv_one_add_sq.const_mul C
  have hig : Integrable g := by
    apply hi.mono' (hs 0).continuous.aestronglyMeasurable
    filter_upwards with v
    simpa only [Real.norm_eq_abs, iteratedDeriv_zero] using hdom 0 (Nat.zero_le k) v
  refine ⟨hig, ?_⟩
  intro y
  let z := -y/(2*π)
  have he : (∫ v : ℝ, (g v:ℂ) * Complex.exp (Complex.I * ((y*v:ℝ):ℂ))) = 𝓕 G z := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with v
    rw [smul_eq_mul, mul_comm]
    have harg : -2*π*v*z = y*v := by unfold z; field_simp
    rw [harg, mul_comm Complex.I]
  have der (m : ℕ) : iteratedDeriv m G = (fun v => ((iteratedDeriv m g v:ℝ):ℂ)) := by
    induction m with
    | zero => simp [G]
    | succ m ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      have hdif : Differentiable ℝ (iteratedDeriv m g) := by
        apply ContDiff.differentiable_iteratedDeriv'
        simpa only [Nat.cast_add, Nat.cast_one] using hs (m+1)
      funext v
      exact (hdif v).hasDerivAt.ofReal_comp.deriv
  have hmajor (m : ℕ) (hm : m ≤ k) (v : ℝ) :
      ‖iteratedDeriv m G v‖ ≤ C * (1+v^2)⁻¹ := by
    rw [der, Complex.norm_real, Real.norm_eq_abs]
    exact hdom m hm v
  have hgi (m : ℕ) (hm : m ≤ k) : Integrable (iteratedDeriv m G) := by
    apply hi.mono' (ContDiff.continuous_iteratedDeriv' m (hg m)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (hmajor m hm)
  have hbound (m : ℕ) (hm : m ≤ k) : ‖𝓕 (iteratedDeriv m G) z‖ ≤ M := by
    apply (Real.norm_fourier_le_integral_norm _ z).trans
    apply (integral_mono (hgi m hm).norm hi (hmajor m hm)).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((le_abs_self J).trans (le_add_of_nonneg_left zero_le_one)) hc.le
  have h0 : ‖𝓕 G z‖ ≤ M := by simpa only [iteratedDeriv_zero] using hbound 0 (Nat.zero_le _)
  have hk : |y|^k * ‖𝓕 G z‖ ≤ M := by
    have h := hbound k le_rfl
    rw [Real.fourier_iteratedDeriv (n := k) (hg k) (fun m hm => hgi m (mod_cast hm)) le_rfl,
        norm_smul, norm_pow] at h
    have heq : ‖(2:ℂ) * (π:ℂ) * Complex.I * (z:ℂ)‖ = |y| := by
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_ofNat]
      unfold z
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2*π)]
      field_simp
    rw [heq] at h
    exact h
  rw [he, le_div_iff₀ (by positivity), mul_comm]
  change _ ≤ (2:ℝ)^k * C * (1+|J|)
  rcases le_total |y| 1 with h | h
  · calc
      _ ≤ 2^k * M := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+|y| ≤ 2) k)
          h0 (norm_nonneg _) (by positivity)
      _ = _ := by unfold M; ring
  · calc
      _ ≤ (2*|y|)^k * ‖𝓕 G z‖ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) k) (norm_nonneg _)
      _ = 2^k * (|y|^k * ‖𝓕 G z‖) := by rw [mul_pow, mul_assoc]
      _ ≤ 2^k * M := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by unfold M; ring

end SmoothD2

end
open MeasureTheory Finset Filter Topology
open scoped FourierTransform
noncomputable section
namespace SmoothD2


def dWin (ω : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, ω (-v) = ω v ∧ 0 ≤ ω v ∧ ω v ≤ 1 ∧
    (|v| ≤ 1/4 → ω v = 1) ∧ (1/2 ≤ |v| → ω v = 0)

def dNum (ω : ℝ → ℝ) (v : ℝ) := 1 - ω v
def dDen (a v : ℝ) := a^2 + v^2
def dTail (ω : ℝ → ℝ) (a v : ℝ) := (1-ω v)/(a^2+v^2)

lemma dDen_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < dDen a x := by unfold dDen; positivity
lemma dDen_C (a : ℝ) (n : ℕ) : ContDiff ℝ n (dDen a) :=
  contDiff_const.add (contDiff_id.pow 2)
lemma dNum_C {ω : ℝ → ℝ} (hs : ∀ n : ℕ, ContDiff ℝ n ω) (n : ℕ) :
    ContDiff ℝ n (dNum ω) := contDiff_const.sub (hs n)
lemma dTail_C {ω : ℝ → ℝ} (hs : ∀ n : ℕ, ContDiff ℝ n ω) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (dTail ω a) := (dNum_C hs n).div (dDen_C a n) (fun x => (dDen_pos ha x).ne')

lemma dDen_bound (a x : ℝ) {n : ℕ} (hn : 0 < n) :
    |iteratedDeriv n (dDen a) x| ≤ 2*(1+x^2) := by
  unfold dDen
  rw [iteratedDeriv_const_add hn, iteratedDeriv_pow]
  by_cases hn2 : 2 < n
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hn2]
    simp
    positivity
  interval_cases n
  · norm_num [Nat.descFactorial]
    nlinarith [sq_abs x, sq_nonneg (|x|-1/2)]
  · norm_num [Nat.descFactorial]
    nlinarith

lemma dNum_bound {ω : ℝ → ℝ} (hs : ∀ n : ℕ, ContDiff ℝ n ω) (hw : dWin ω) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |iteratedDeriv n (dNum ω) x| ≤ C := by
  have hcon := (dNum_C hs n).continuous_iteratedDeriv n le_rfl
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hcon.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro x
  by_cases hx : |x| ≤ 1
  · rw [← Real.norm_eq_abs]
    exact (hC x (abs_le.mp hx)).trans (by linarith [le_abs_self C])
  have hnear : dNum ω =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (lt_mem_nhds (show 1/2 < |x| by linarith))] with y hy
    exact sub_eq_self.mpr ((hw y).2.2.2.2 (le_of_lt hy))
  rw [hnear.iteratedDeriv_eq n,iteratedDeriv_const]
  split <;> simp
  positivity

lemma dTail_zero {ω : ℝ → ℝ} (hw : dWin ω) (a : ℝ) {x : ℝ} (hx : |x| < 1/4) (n : ℕ) :
    iteratedDeriv n (dTail ω a) x = 0 := by
  have hnear : dTail ω a =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    simp [dTail,(hw y).2.2.2.1 (le_of_lt hy)]
  rw [hnear.iteratedDeriv_eq n,iteratedDeriv_const]
  simp

lemma dTail_step {ω : ℝ → ℝ} (hs : ∀ n : ℕ, ContDiff ℝ n ω) (hw : dWin ω)
    (n : ℕ) {C : ℝ} (hc : 0 < C)
    (hq : ∀ (i : ℕ), i < n → ∀ (a : ℝ), 0 < a → ∀ x : ℝ,
      |iteratedDeriv i (dTail ω a) x| * (1+x^2) ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (a : ℝ), 0 < a → ∀ x : ℝ,
      |iteratedDeriv n (dTail ω a) x| * (1+x^2) ≤ D := by
  obtain ⟨B,hb,hh⟩ := dNum_bound hs hw n
  let M := ∑ i ∈ range n, (n.choose i : ℝ) * (2*C)
  have hm : 0 ≤ M := sum_nonneg (fun _ _ => by positivity)
  refine ⟨17*(B+M),by positivity,?_⟩
  intro a ha x
  by_cases hx : |x| < 1/4
  · rw [dTail_zero hw _ hx,abs_zero,zero_mul]
    positivity
  have hden : 1+x^2 ≤ 17*dDen a x := by
    unfold dDen
    nlinarith [sq_abs x,sq_nonneg a]
  let S := fun i : ℕ => (n.choose i:ℝ)*iteratedDeriv i (dTail ω a) x*iteratedDeriv (n-i) (dDen a) x
  have hsum : |∑ i ∈ range n, S i| ≤ M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro i hi
    have hil := mem_range.mp hi
    have h1 := hq i hil a ha x
    have h2 := dDen_bound a x (show 0 < n-i by omega)
    unfold S
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (by linarith)
  have he := iteratedDeriv_mul ((dTail_C hs ha n).contDiffAt (x:=x)) ((dDen_C a n).contDiffAt)
  have heq : dTail ω a * dDen a = dNum ω := by
    funext v
    exact div_mul_cancel₀ _ (dDen_pos ha v).ne'
  rw [heq,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,
    Nat.sub_self,iteratedDeriv_zero] at he
  have hi : iteratedDeriv n (dTail ω a) x * dDen a x =
      iteratedDeriv n (dNum ω) x - ∑ i ∈ range n, S i := by
    rw [he]
    exact (add_sub_cancel_left _ _).symm
  have hi' : |iteratedDeriv n (dTail ω a) x| * dDen a x ≤ B+M := by
    have h := abs_sub (iteratedDeriv n (dNum ω) x) (∑ i ∈ range n, S i)
    rw [← hi,abs_mul,abs_of_pos (dDen_pos ha _)] at h
    exact h.trans (add_le_add (hh x) hsum)
  exact (mul_le_mul_of_nonneg_left hden (abs_nonneg _)).trans (by linarith)

lemma dTail_all {ω : ℝ → ℝ} (hs : ∀ n : ℕ, ContDiff ℝ n ω) (hw : dWin ω) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m < k → ∀ a : ℝ, 0 < a → ∀ x : ℝ,
      |iteratedDeriv m (dTail ω a) x| * (1+x^2) ≤ C := by
  induction k with
  | zero => exact ⟨1,one_pos,fun _ hm => (Nat.not_lt_zero _ hm).elim⟩
  | succ k ih =>
    obtain ⟨C,hc,hq⟩ := ih
    obtain ⟨D,hd,hh⟩ := dTail_step hs hw k hc hq
    refine ⟨C+D,add_pos hc hd,?_⟩
    intro m hm a ha x
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h|rfl
    · exact (hq m h a ha x).trans (le_add_of_nonneg_right hd.le)
    · exact (hh a ha x).trans (le_add_of_nonneg_left hc.le)


theorem decay (ω : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n ω)
    (hw : ∀ v : ℝ, ω (-v) = ω v ∧ 0 ≤ ω v ∧ ω v ≤ 1 ∧
      (|v| ≤ 1/4 → ω v = 1) ∧ (1/2 ≤ |v| → ω v = 0)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      let g : ℝ → ℝ := fun v : ℝ => (1-ω v)/(a^2+v^2)
      MeasureTheory.Integrable g ∧ ∀ y : ℝ,
        ‖∫ v : ℝ, (g v:ℂ) * Complex.exp (Complex.I * ((y*v:ℝ):ℂ))‖ ≤ C/(1+|y|)^k := by
  obtain ⟨C,hc,hh⟩ := dTail_all hs hw (k+1)
  refine ⟨(2:ℝ)^k * C * (1 + |∫ v : ℝ, (1+v^2)⁻¹|),by positivity,?_⟩
  intro a ha _
  exact high (dTail ω a) (dTail_C hs ha) k C hc
    (fun m hm v => hh m (Nat.lt_succ_of_le hm) a ha v)

end SmoothD2
end
end

section
open MeasureTheory GoldbachR581
open scoped ContDiff
noncomputable section
namespace SmoothD2

abbrev principal := (1 : DirichletCharacter ℂ 1)

def line (y : ℝ) : ℂ := (1/2:ℂ)+(y:ℂ)*Complex.I

def osc (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))

def tilt (B : ℝ → ℝ) (x s : ℝ) : ℝ :=
  B (s-Real.log x) * Real.exp (-(s-Real.log x)/2) / x

def transform (B : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ v : ℝ, (B v:ℂ)*osc (y*v)

def zerosTerm (B : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (analyticOrderNatAt riemannZeta (line y):ℂ)*transform B y*osc (y*Real.log x)/(Real.sqrt x:ℂ)

lemma principal_primitive : principal.IsPrimitive := DirichletCharacter.conductor_one

lemma line_re (y : ℝ) : (line y).re = 1/2 := by simp [line]

lemma line_im (y : ℝ) : (line y).im = y := by simp [line]

lemma line_inj : Function.Injective line := by
  intro a b h
  have he := congrArg Complex.im h
  simpa only [line_im] using he

/-- Multiplicity identification, using the conductor-one specialization of the order
argument in Goldbach.AlpogeLiLiuFixedSmoothPrimeZeroTransfer. -/
lemma principal_order {z : ℂ} (hz : z.re < 1) :
    dirichletOrder principal z = (analyticOrderNatAt riemannZeta z : ℤ) := by
  have hne : z ≠ 1 := by intro he; norm_num [he] at hz
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta _ hne
  have hm := meromorphicOrderAt_dirichletL_ne_top principal z
  rw [DirichletCharacter.LFunction_modOne_eq,ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt riemannZeta z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, DirichletCharacter.LFunction_modOne_eq, ha.meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt hn]
  simp

lemma critical_support (hRH : RiemannHypothesis) (W : ℂ → ℂ) :
    Function.support (dirichletCriticalZeroTerm principal W) ⊆ Set.range line := by
  intro z hz
  rw [Function.mem_support, dirichletCriticalZeroTerm] at hz
  split at hz
  · rename_i hstrip
    have hne : z ≠ 1 := by
      intro he
      have hl := hstrip.2
      norm_num [he] at hl
    have hz0 : riemannZeta z = 0 := by
      by_contra hn
      have ho := (analyticOn_riemannZeta _ hne).analyticOrderAt_eq_zero.mpr hn
      rw [principal_order hstrip.2] at hz
      simp [analyticOrderNatAt,ho] at hz
    have htr : ¬∃ n : ℕ, z = -2*((n:ℂ)+1) := by
      rintro ⟨n,he⟩
      have hl := hstrip.1
      rw [he] at hl
      simp [Complex.mul_re] at hl
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨z.im,Complex.ext ?_ (line_im z.im)⟩
    rw [line_re,hRH z hz0 htr hne]
  · contradiction

lemma tilt_smooth {B : ℝ → ℝ} (hs : ContDiff ℝ ∞ B) {x : ℝ} (hx : 2 ≤ x) :
    ContDiff ℝ ∞ (tilt B x) := by
  have hx0 : x ≠ 0 := by linarith
  unfold tilt
  fun_prop

lemma tilt_support {B : ℝ → ℝ} (hb : ∀ v : ℝ, 1/2 ≤ |v| → B v = 0) (x : ℝ) :
    tsupport (tilt B x) ⊆ Set.Icc (Real.log x-1/2) (Real.log x+1/2) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  have hv : |s-Real.log x| < 1/2 := by
    by_contra! hn
    exact hs (by simp [tilt,hb _ hn])
  exact ⟨by linarith [(abs_lt.mp hv).1],by linarith [(abs_lt.mp hv).2]⟩

lemma laplace_at_one (B : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    laplaceTransform (tilt B x) 1 = ((∫ v : ℝ, B v * Real.exp (v/2) : ℝ):ℂ) := by
  have hx0 : 0 < x := by linarith
  rw [laplaceTransform, ← integral_add_right_eq_self _ (Real.log x), ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [tilt,add_sub_cancel_right,one_mul,← Complex.ofReal_exp, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, show -v/2 + (v+Real.log x) =
    v/2 + Real.log x by ring, Real.exp_add, Real.exp_log hx0]
  field_simp

lemma laplace_at_line (B : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ x) (y : ℝ) :
    laplaceTransform (tilt B x) (line y) =
      transform B y * osc (y*Real.log x) / (Real.sqrt x:ℂ) := by
  have hx0 : 0 < x := by linarith
  have hxC : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hsq : (Real.sqrt x:ℂ)^2 = (x:ℂ) := by exact_mod_cast Real.sq_sqrt hx0.le
  have hrs : (Real.sqrt x:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx0).ne'
  have hexp (v : ℝ) :
      (Real.exp (-v/2):ℂ) * Complex.exp (line y * ((v+Real.log x:ℝ):ℂ)) =
      (Real.sqrt x:ℂ) * osc (y*v) * osc (y*Real.log x) := by
    have hs : Real.sqrt x = Real.exp (Real.log x / 2) := by rw [Real.exp_half,Real.exp_log hx0]
    rw [hs,Complex.ofReal_exp,Complex.ofReal_exp,osc,osc,
      ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    congr 1
    unfold line
    push_cast
    ring
  rw [laplaceTransform,← integral_add_right_eq_self _ (Real.log x),transform,
    ← integral_mul_const, div_eq_mul_inv,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [tilt, add_sub_cancel_right, Complex.ofReal_div, Complex.ofReal_mul,
    div_mul_eq_mul_div,mul_assoc,hexp]
  field_simp
  rw [hsq]
  ring

lemma critical_line (B : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ x) (y : ℝ) :
    dirichletCriticalZeroTerm principal (laplaceTransform (tilt B x)) (line y) =
      zerosTerm B x y := by
  have hmem : (line y).re ∈ Set.Ioo (0:ℝ) 1 := by rw [line_re]; constructor <;> norm_num
  rw [dirichletCriticalZeroTerm,ite_eq_left hmem,principal_order hmem.2,
    Int.cast_natCast,laplace_at_line B hx y,zerosTerm]
  ring

def primeTerm (B : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  let v := Real.log ((n:ℝ)/x)
  ArithmeticFunction.vonMangoldt n * B v * Real.exp (-v/2)/x

lemma prime_sum (B : ℝ → ℝ) (hb : ∀ v : ℝ, 1/2 ≤ |v| → B v = 0)
    {x : ℝ} (hx : 2 ≤ x) :
    mangoldtSum principal (tilt B x) =
      ((∑ n ∈ Finset.Icc 1 ⌊2*x⌋₊, primeTerm B x n : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hterm (n : ℕ) (hn : n ≠ 0) :
      (principal (n:ZMod 1) * (ArithmeticFunction.vonMangoldt n:ℂ)) *
        (tilt B x (Real.log (n:ℝ)):ℂ) = (primeTerm B x n:ℂ) := by
    have he : principal (n:ZMod 1) = 1 := by rw [Subsingleton.elim (n:ZMod 1) 1, map_one]
    rw [he,one_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    dsimp only [primeTerm,tilt]
    rw [Real.log_div (by exact_mod_cast hn) hx0.ne']
    ring
  rw [mangoldtSum, tsum_eq_sum (s := Finset.Icc 1 ⌊2*x⌋₊),Complex.ofReal_sum]
  · exact Finset.sum_congr rfl (fun n hn => hterm n (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1))
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hlt : ⌊2*x⌋₊ < n := by
      rw [Finset.mem_Icc] at hn
      omega
    have h2 : 2*x < (n:ℝ) := (Nat.floor_lt (by positivity)).mp hlt
    have hv : 1/2 ≤ |Real.log ((n:ℝ)/x)| := by
      have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
        ((le_div_iff₀ hx0).mpr h2.le)
      exact (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
        (hl.trans (le_abs_self _))
    rw [hterm n hn0]
    simp [primeTerm,hb _ hv]

lemma tiny_trivial {B : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hs : ContDiff ℝ ∞ B) (hb : ∀ v : ℝ, 1/2 ≤ |v| → B v = 0)
    (hm : (∫ s : ℝ, ‖tilt B x s‖) ≤ 2 / x) :
    ‖∑' n : ℕ, laplaceTransform (tilt B x) (dirichletTrivialZero principal n)‖ ≤ 40 / x^3 := by
  have hx0 : 0 < x := by linarith
  have ht := tilt_support hb x
  have hc : HasCompactSupport (tilt B x) := isCompact_Icc.of_isClosed_subset isClosed_closure ht
  have hi := (tilt_smooth hs hx).continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have hsup : Function.support (tilt B x) ⊆ Set.Ici (Real.log x - 1/2) :=
    subset_closure.trans (ht.trans Set.Icc_subset_Ici_self)
  obtain ⟨hsum,hbound⟩ := tail_sum x hx
  have hzero (n : ℕ) :
      (dirichletTrivialZero principal n).re = -2*((n:ℝ)+1) := by
    simp [dirichletTrivialZero,Complex.mul_re]
  have hmajor (n : ℕ) :
      ‖laplaceTransform (tilt B x) (dirichletTrivialZero principal n)‖ ≤
        2/x * Real.exp ((-2*((n:ℝ)+1))*(Real.log x-1/2)) := by
    have hn : (dirichletTrivialZero principal n).re ≤ 0 := by
      rw [hzero]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (norm_laplaceTransform_le_of_re_nonpos hi hsup hn).trans ?_
    rw [hzero]
    exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  have hs1 := hsum.mul_left (2/x)
  have hs2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor hs1
  refine (norm_tsum_le_tsum_norm hs2).trans ((hs2.tsum_le_tsum hmajor hs1).trans ?_)
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2/x)).trans_eq ?_
  ring

lemma explicit_bound (hRH : RiemannHypothesis) {B : ℝ → ℝ} (hs : ContDiff ℝ ∞ B)
    (hb : ∀ v : ℝ, 1/2 ≤ |v| → B v = 0) {x : ℝ} (hx : 2 ≤ x)
    (hm : (∫ s : ℝ, ‖tilt B x s‖) ≤ 2 / x) :
    Summable (fun y => ‖zerosTerm B x y‖) ∧
    ‖(((∑ n ∈ Finset.Icc 1 ⌊2*x⌋₊, primeTerm B x n) -
      (∫ v : ℝ, B v * Real.exp (v/2)):ℝ):ℂ) + ∑' y, zerosTerm B x y‖ ≤ 40/x^3 := by
  have hh := tilt_smooth hs hx
  have ht := tilt_support hb x
  have ha : 0 < Real.log x - 1/2 := by
    linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num:(0:ℝ)<2) hx]
  have hf := mangoldtSum_eq_full_zero_sums principal_primitive hh ht ha
  have hz := (summable_norm_laplace_dirichletCriticalZero principal hh ht).comp_injective line_inj
  simp only [Function.comp_def, critical_line B hx] at hz
  have he := line_inj.tsum_eq (critical_support hRH (laplaceTransform (tilt B x)))
  simp_rw [critical_line B hx] at he
  rw [prime_sum B hb hx, ite_eq_left rfl, laplace_at_one B hx, ← he] at hf
  refine ⟨hz, ?_⟩
  rw [Complex.ofReal_sub, hf]
  set S := ∑' n : ℕ, laplaceTransform (tilt B x) (dirichletTrivialZero principal n)
  rw [show ∀ a b : ℂ, a - S - b - a + b = -S from fun a b => by ring, norm_neg]
  exact tiny_trivial hx hs hb hm

end SmoothD2
end
end

open MeasureTheory

theorem Conjectures.TriangleLogSaving.SD2V2 :
RiemannHypothesis →
∀ ω : ℝ → ℝ, (∀ order : ℕ, ContDiff ℝ order ω) →
 (∀ v : ℝ, ω (-v) = ω v ∧ 0 ≤ ω v ∧ ω v ≤ 1 ∧
   (|v| ≤ 1/4 → ω v = 1) ∧ (1/2 ≤ |v| → ω v = 0)) →
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let P : ℝ → ℝ := fun v => U/(Real.pi*(1+U^2*v^2))
let B : ℝ → ℝ := fun v => P v*ω v
let W : ℝ → ℂ := fun y => ∫ v : ℝ, (B v:ℂ)*e (y*v)
(∀ y : ℝ, ‖W y-(Real.exp (-|y|/U):ℂ)‖ ≤ C/(U*(1+|y|)^k)) ∧
∀ x : ℝ, 2 ≤ x →
 let D := (∑ n ∈ Finset.Icc 1 ⌊2*x⌋₊,
   let v := Real.log ((n:ℝ)/x)
   ArithmeticFunction.vonMangoldt n * B v * Real.exp (-v/2)/x)
    - (∫ v : ℝ, B v * Real.exp (v/2))
 let Z : ℝ → ℂ := fun y => (mult y:ℂ)*W y*e (y*Real.log x)/(Real.sqrt x:ℂ)
 Summable (fun y => ‖Z y‖) ∧ ‖(D:ℂ) + ∑' y, Z y‖ ≤ C/x^3 := by
  intro hRH ω hs hw e ρ mult k
  obtain ⟨C,hC,hdec⟩ := SmoothD2.decay ω hs hw k
  refine ⟨max (C/Real.pi) 40, lt_max_of_lt_right (by norm_num), ?_⟩
  intro X hX U P B W
  have hu : 1 ≤ U := by
    have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    exact one_le_pow₀ hx
  have hu0 : 0 < U := zero_lt_one.trans_le hu
  obtain ⟨hi,hpo⟩ := SmoothD2.poisson U hu0
  constructor
  · intro y
    obtain ⟨hg,hg'⟩ := hdec (1/U) (by positivity) ((div_le_one hu0).mpr hu)
    exact (SmoothD2.difference U C hu ω k y hi (hpo y) hg (hg' y)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  intro x hx D Z
  have hp : ∀ v, 0 ≤ P v := by intro v; dsimp [P]; positivity
  have hnorm : (∫ v : ℝ, P v) = 1 := by
    apply SmoothD2.normalize
    simpa only [abs_zero, neg_zero, zero_div] using hpo 0
  have hm := SmoothD2.kernel_mass x hx P ω hp hi hnorm
    (fun v => ⟨(hw v).2.1,(hw v).2.2.1,(hw v).2.2.2.2⟩)
  have hB : ∀ n : ℕ, ContDiff ℝ n B := by
    intro n
    have hwc := hs n
    unfold B P
    exact (contDiff_const.div (by fun_prop) (by intro v; positivity)).mul hwc
  have hzero : ∀ v : ℝ, 1/2 ≤ |v| → B v = 0 := by
    intro v hv
    simp [B,(hw v).2.2.2.2 hv]
  obtain ⟨hz,hbound⟩ := SmoothD2.explicit_bound hRH (contDiff_infty.mpr hB) hzero hx hm
  have hx0 : 0 < x := by linarith
  exact ⟨hz, hbound.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

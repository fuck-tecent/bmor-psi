import Conjectures.Goldbach.Anon05Joint.AjBase
import Conjectures.Goldbach.Anon05Joint.AdSFourier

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

lemma local_bound {X : ℕ} {H L : ℝ} (hH : 0 < H) (hW : 1 ≤ V X)
    (hh : ∀ s t : ℝ, |s| ≤ π → |t| ≤ π →
      (V X)^(-7/16:ℝ) ≤ max |s| |t| → ‖cf X s t‖ ≤ H / (V X)^2)
    (hl : ∀ s t : ℝ, |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - bell (V X) s * bell (V X) t‖ ≤ L * (V X)^(-1/4:ℝ)) (i j : ℤ) :
    ‖(prob X i j : ℂ) - factor (V X) i * factor (V X) j‖ ≤
      2*(H+cost)/(V X)^2 + (L/π^2)/(V X)^(9/8:ℝ) := by
  have hw : 0 < V X := by linarith
  let r := (V X)^(-7/16:ℝ)
  let F := osc (cf X) i j
  let G := osc (product (V X)) i j
  have hf : Continuous (Function.uncurry F) := osc_cont (cf_cont X) i j
  have hg : Continuous (Function.uncurry G) := osc_cont (product_cont _) i j
  have h1 (s t : ℝ) (hs : |s|≤r) (ht : |t|≤r) :
      ‖F s t - G s t‖ ≤ L * (V X)^(-1/4:ℝ) := by
    unfold F G
    rw [osc_norm]
    exact hl s t hs ht
  have h2 (s t : ℝ) (hs : |s|≤π) (ht : |t|≤π) (hr : r ≤ max |s| |t|) :
      ‖F s t - G s t‖ ≤ (H + cost)/(V X)^2 := by
    unfold F G
    rw [osc_norm,add_div]
    exact (norm_sub_le ..).trans (add_le_add (hh s t hs ht hr) (bell_joint_tail hW hr))
  have hrπ : r ≤ π := (Real.rpow_le_one_of_one_le_of_nonpos hW
    (by norm_num : (-7/16:ℝ)≤0)).trans (by linarith only [Real.pi_gt_three])
  have hr : 0 < r := by unfold r; positivity
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have hc : Continuous (Function.uncurry (fun s t => F s t - G s t)) := hf.sub hg
  have hu := tr_bound hr hrπ (by positivity : 0 ≤ (H+cost)/(V X)^2) hc h1 h2
  rw [←inversion,←tr_product,←sub_div,norm_div,norm_pow,
    ←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.two_pi_pos]
  change ‖tr F - tr G‖ / (2*π)^2 ≤ _
  rw [tr_sub hf hg]
  apply (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans_eq
  have he : r^2 * (V X)^(-1/4:ℝ) = ((V X)^(9/8:ℝ))⁻¹ := by
    unfold r
    rw [←Real.rpow_mul_natCast hw.le,←Real.rpow_add hw,←Real.rpow_neg hw.le]
    norm_num
  rw [show 4*r^2*(L * (V X)^(-1/4:ℝ)) =
    4*L*(r^2*(V X)^(-1/4:ℝ)) by ring,he]
  field_simp
  ring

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
namespace Aj05
open Aj05Aux (V)

theorem fourier
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ, |s| ≤ π → |t| ≤ π →
      (V X)^(-7/16:ℝ) ≤ max |s| |t| → ‖cf X s t‖ ≤ C / (V X)^2)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - bell (V X) s * bell (V X) t‖ ≤ C * (V X)^(-1/4:ℝ)) :
    (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => ((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).card : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a b : ℤ, |((((S X).filter (fun z => F z.1 z.2 = a ∧ F (z.1+1) z.2 = b)).card : ℝ)/(S X).card) - Real.exp (-(((a : ℝ)-U X)^2+((b : ℝ)-U X)^2)/(2*U X))/(2*Real.pi*U X)| ≤ C / (U X)^(9/8 : ℝ)) := by
  classical
  obtain ⟨H,hH,hhigh⟩ := hh
  obtain ⟨L,hL,hlow⟩ := hl
  obtain ⟨D,hD,hgauss⟩ := Inversion.bell_joint
  have hv : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : ∀ᶠ X : ℕ in atTop, ∀ i j : ℤ,
      |Inversion.prob X i j - Inversion.joint (V X) i j| ≤
        (2*(H+Inversion.cost)+L/π^2+D)/(V X)^(9/8:ℝ) := by
    filter_upwards [hhigh,hlow,hv.eventually (eventually_ge_atTop 1)] with X h1 h2 h3 i j
    exact Inversion.join_bounds hH hD h3 _ (Inversion.local_bound hH h3 h1 h2 i j)
      (hgauss _ h3 i j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  have hc : 0 ≤ Inversion.cost := by unfold Inversion.cost; positivity
  exact ⟨2*(H+Inversion.cost)+L/π^2+D,by positivity,N,hN⟩

end Aj05

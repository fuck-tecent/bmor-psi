import Mathlib
import Conjectures.Goldbach.SharpMultiplicativeLargeSieve

/- The window Plancherel argument below is from RayZhang3, Goldbach Research commit 5d0c883a7. -/
namespace HybridWindowKernel

/-!
# Plancherel for a half-open sliding logarithmic window

Translate the indicator of the reflected interval for each atom
and convolve it with the continuous part. Repetitions are kept
in the finite sum. Endpoints are changed only after integration.

The distributional comparison uses the method of the Fourier test
function lemmas in LiLiuHypothesisSRefutation (e55f64b25, tonymtu,
following Leiming Fu and subfish-zhou) and the real Plancherel
section of R32S0LeFour/Upper06 (33f617a9a, chiyahoho, following
Elliot Glazer, Charlie Reams and contributors).
-/

open MeasureTheory FourierTransform Set
open scoped ContDiff SchwartzMap Convolution

namespace LogBoxFourier

private lemma pl_ae {f : ℝ → ℂ} (hi : Integrable f) (hm : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (hm.toLp f) : Lp ℂ 2) := by
  have cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hi
  refine ae_eq_of_integral_contDiff_smul_eq cont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num)) ?_
  intro φ hφ hc
  have cs : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  let g : 𝓢(ℝ, ℂ) := cs.toSchwartzMap (by fun_prop)
  have flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; simp
  have test : (∫ t : ℝ, g t • 𝓕 f t) = ∫ t : ℝ, 𝓕 g t • f t := by
    have e := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (e := 𝐞) (μ := volume) (ν := volume)
      (f := (g : ℝ → ℂ)) (g := f) Real.continuous_fourierChar
      (by fun_prop) g.integrable hi
    rw [flip] at e
    exact e.symm
  have dist := congrArg (fun D : 𝓢'(ℝ, ℂ) => D g)
    (Lp.fourier_toTemperedDistribution_eq (hm.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at dist
  simp only [Complex.real_smul]
  change (∫ x, g x • 𝓕 f x) = ∫ x, g x • (𝓕 (hm.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x
  rw [test, ← dist]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with t ht
  rw [ht]

private lemma l2_mass (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖u x‖^2) = ‖u‖^2 := by
  have e := L2.inner_def (𝕜 := ℂ) u u
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at e
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  exact e.symm

private lemma pl {f : ℝ → ℂ} (hi : Integrable f) (hm : MemLp f 2) :
    Integrable (fun x => ‖𝓕 f x‖^2) ∧ (∫ x, ‖f x‖^2) = ∫ x, ‖𝓕 f x‖^2 := by
  have h := pl_ae hi hm
  have h' : MemLp (𝓕 f) 2 := (Lp.memLp _).ae_eq h.symm
  refine ⟨(memLp_two_iff_integrable_sq_norm h'.aestronglyMeasurable).mp h', ?_⟩
  calc
    _ = ∫ x, ‖(hm.toLp f) x‖^2 :=
      integral_congr_ae (hm.coeFn_toLp.mono fun x hx => by simp only; rw [hx])
    _ = ∫ x, ‖(𝓕 (hm.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x‖^2 := by
      rw [l2_mass, l2_mass, Lp.norm_fourier_eq]
    _ = _ := integral_congr_ae (h.mono fun x hx => by simp only; rw [hx])

private noncomputable def osc (t y : ℝ) : ℂ :=
  Complex.exp (↑(-2*Real.pi*(t*y)) * Complex.I)

private noncomputable def box (b : ℝ) : ℝ → ℂ :=
  (Ico (-b) 0).indicator (fun _ => 1)

private lemma ft (f : ℝ → ℂ) (t : ℝ) :
    𝓕 f t = ∫ y, f y * osc t y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, mul_comm, osc, show -2*Real.pi*y*t = -2*Real.pi*(t*y) by ring]

private lemma unit_osc (t y : ℝ) : ‖osc t y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma osc_int {f : ℝ → ℂ} (h : Integrable f) (t : ℝ) :
    Integrable (fun x => f x * osc t x) := by
  refine h.norm.mono' (h.aestronglyMeasurable.mul
    (show Continuous (osc t) from by unfold osc; fun_prop).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, unit_osc, mul_one]

private lemma box_int (b : ℝ) : Integrable (box b) :=
  (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico

private lemma arc (x : ℝ) :
    ‖1 - Complex.exp (2 * (x : ℂ) * Complex.I)‖ = 2*|Real.sin x| := by
  have h : (1 - Complex.exp (2*(x:ℂ)*Complex.I))*Complex.I/2 =
      (Real.sin x : ℂ) * Complex.exp ((x:ℂ)*Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, div_mul_eq_mul_div,
      mul_right_comm _ Complex.I, sub_mul _ _ (Complex.exp ((x:ℂ)*Complex.I)), ← Complex.exp_add, ← Complex.exp_add,
      show -(x:ℂ)*Complex.I + (x:ℂ)*Complex.I = 0 by ring, Complex.exp_zero,
      show (x:ℂ)*Complex.I + (x:ℂ)*Complex.I = 2*(x:ℂ)*Complex.I by ring]
  have hn := congrArg norm h
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at hn
  linarith

private lemma box_energy {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    ‖𝓕 (box b) t‖^2 =
      if t = 0 then b^2 else (Real.sin (Real.pi*b*t)/(Real.pi*t))^2 := by
  let c := ↑(-2*Real.pi*t) * Complex.I
  have e : 𝓕 (box b) t = ∫ x in (-b)..0, Complex.exp (c * x) := by
    rw [ft, intervalIntegral.integral_of_le (by linarith : -b ≤ 0),
      ← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ico (-b) 0
    · rw [box, indicator_of_mem hx, indicator_of_mem hx, one_mul, osc]
      congr 1
      unfold c
      push_cast
      ring
    · rw [box, indicator_of_notMem hx, zero_mul, indicator_of_notMem hx]
  rw [e]
  split_ifs with ht
  · subst t
    simp [c, intervalIntegral.integral_const, Complex.norm_real, sq_abs]
  · have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    have hd : c * ((-b:ℝ):ℂ) = 2 * ((Real.pi*b*t : ℝ):ℂ) * Complex.I := by
      unfold c
      push_cast
      ring
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      hd, norm_div, arc]
    have hn : ‖c‖ = 2 * |Real.pi*t| := by
      unfold c
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc, abs_mul]
      norm_num
    rw [hn, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), div_pow, sq_abs, sq_abs, div_pow]

private lemma box_eval (b u y : ℝ) :
    box b (u-y) = if y ∈ Ioc u (u+b) then 1 else 0 := by
  have e : u-y ∈ Ico (-b) 0 ↔ y ∈ Ioc u (u+b) := by
    simp only [mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  simp only [box, indicator, e]

private lemma translated (t z b : ℝ) (a : ℂ) :
    𝓕 (fun u => a * box b (u-z)) t = a * osc t z * 𝓕 (box b) t := by
  rw [ft, ft, ← integral_const_mul, ← integral_add_right_eq_self
      (fun u => a * box b (u-z) * osc t u) z]
  apply integral_congr_ae
  filter_upwards with u
  have h : osc t (u+z) = osc t u * osc t z := by
    unfold osc
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [add_sub_cancel_right, h]
  ring

private lemma square_integrable {f : ℝ → ℂ} (hf : Integrable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

end LogBoxFourier

open LogBoxFourier

theorem plancherel : (by
  classical
  exact
    let phase := fun t : ℝ => Complex.exp (((-2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∀ (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ) (ρ : ℝ → ℂ) (b : ℝ),
      0 ≤ b → MeasureTheory.Integrable ρ →
      let W := fun u : ℝ =>
        (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => z i ∈ Set.Ioc u (u+b)), a i) -
          ∫ y in Set.Ioc u (u+b), ρ y
      let F := fun t : ℝ => (∑ i, a i*phase (t*z i)) - ∫ y : ℝ, ρ y*phase (t*y)
      let K := fun t : ℝ =>
        if t = 0 then b^2 else (Real.sin (Real.pi*b*t)/(Real.pi*t))^2
      MeasureTheory.Integrable (fun u => ‖W u‖^2) ∧
      MeasureTheory.Integrable (fun t => ‖F t‖^2*K t) ∧
      (∫ u : ℝ, ‖W u‖^2) = ∫ t : ℝ, ‖F t‖^2*K t) := by

  classical
  intro phase N z a ρ b hb hρ W F K
  let atom := fun i u => a i * box b (u-z i)
  let avg : ℝ → ℂ := ρ ⋆[ContinuousLinearMap.mul ℂ ℂ] box b
  have ha (i : Fin N) : Integrable (atom i) :=
    ((box_int b).comp_sub_right (z i)).const_mul _
  have hi : Integrable avg :=
    hρ.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (box_int b)
  have hsum : Integrable (fun u => ∑ i, atom i u) :=
    integrable_finsetSum _ (fun i _ => ha i)
  have hw : W = fun u => (∑ i, atom i u) - avg u := by
    funext u
    unfold W
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold atom
      rw [box_eval]
      split <;> simp
    · unfold avg
      rw [convolution_mul, ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with y
      rw [box_eval]
      by_cases h : y ∈ Ioc u (u+b) <;> simp [h]
  have hw₁ : Integrable W := hw.symm ▸ (show Integrable (fun u => (∑ i, atom i u) - avg u)
    from hsum.sub hi)
  have hw₂ : MemLp W 2 := by
    apply square_integrable hw₁ (C := (∑ i, ‖a i‖) + ∫ y, ‖ρ y‖)
    intro u
    unfold W
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
    · exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hρ.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _)))
  have hatom (t : ℝ) : 𝓕 (fun u => ∑ i, atom i u) t =
      (∑ i, a i * phase (t*z i)) * 𝓕 (box b) t := by
    rw [ft]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => osc_int (ha i) t)]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← ft]
    exact translated t (z i) b (a i)
  have spectral (t : ℝ) : 𝓕 W t = F t * 𝓕 (box b) t := by
    have hadd : 𝓕 W t = 𝓕 (fun u => ∑ i, atom i u) t - 𝓕 avg t := by
      rw [hw, ft, ft, ft]
      simp_rw [sub_mul]
      exact integral_sub (osc_int hsum t) (osc_int hi t)
    rw [hadd, hatom]
    unfold avg
    rw [Real.fourier_mul_convolution_eq hρ (box_int b), ft ρ, ← sub_mul]
    rfl
  have energy : (fun t => ‖F t‖^2*K t) = (fun t => ‖𝓕 W t‖^2) := by
    funext t
    rw [spectral, norm_mul, mul_pow, box_energy hb]
  rw [energy]
  exact ⟨(memLp_two_iff_integrable_sq_norm hw₁.aestronglyMeasurable).mp hw₂, pl hw₁ hw₂⟩

end HybridWindowKernel

open Finset Real MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace HybridPrimitive

def width (T : ℝ) := 1/(2*T)
def position (n : ℕ) := Real.log (n:ℝ)/(2*Real.pi)
def kernel (b t : ℝ) := if t=0 then b^2 else (Real.sin (Real.pi*b*t)/(Real.pi*t))^2

theorem kernel_nonneg (b t : ℝ) : 0 ≤ kernel b t := by unfold kernel; split <;> positivity

theorem width_mul {T : ℝ} (hT : 0 < T) : width T*T = 1/2 := by unfold width; field_simp

theorem kernel_floor {T t : ℝ} (hT : 0 < T) (ht : |t| ≤ T) :
    (width T/2)^2 ≤ kernel (width T) t := by
  let b := width T
  have hb : 0 < b := by dsimp [b,width]; positivity
  have hsmall : Real.pi*b*|t| ≤ Real.pi/2 := by
    calc
      _ ≤ Real.pi*b*T := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by rw [mul_assoc, width_mul hT]; ring
  by_cases ht0 : t=0
  · rw [ht0,kernel,ite_eq_left rfl]
    nlinarith [sq_nonneg (width T)]
  change (b/2)^2 ≤ kernel b t
  rw [kernel,ite_eq_right ht0]
  have harg : |Real.pi*b*t| ≤ Real.pi/2 := by
    simpa [abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hb] using hsmall
  have hs := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hb)] at hs
  have hadd : 2/Real.pi*(Real.pi*b*|t|) = 2*b*|t| := by field_simp
  rw [hadd] at hs
  have h' : b/2 ≤ |Real.sin (Real.pi*b*t)/(Real.pi*t)| := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos, le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr ht0))]
    calc
      b/2*(Real.pi*|t|) ≤ 2*b*|t| := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.pi_le_four hb.le) (abs_nonneg t)
        linarith
      _ ≤ _ := hs
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ b/2) h' 2

theorem log_spacing {m n N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ N) :
    (n:ℝ)-m ≤ (N:ℝ)*(Real.log (n:ℝ)-Real.log (m:ℝ)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := Real.log_le_sub_one_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne'] at hl
  have ha : (Real.log (m:ℝ)-Real.log (n:ℝ)+1)*(n:ℝ) ≤ m :=
    (le_div_iff₀ hn').1 (by linarith)
  have hlog := Real.log_le_log hm' (show (m:ℝ) ≤ n by exact_mod_cast hmn)
  have hN : (n:ℝ) ≤ N := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)*(Real.log (n:ℝ)-Real.log (m:ℝ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr hlog)

theorem short_window {T u : ℝ} (hT : 0 < T) {m n N : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ N)
    (hu : position m ∈ Set.Ioc u (u+width T))
    (hv : position n ∈ Set.Ioc u (u+width T)) :
    (n:ℝ)-m ≤ Real.pi*(N:ℝ)/T := by
  have hpi : 0 < 2*Real.pi := by positivity
  have ha := (lt_div_iff₀ hpi).1 hu.1
  have hb := (div_le_iff₀ hpi).1 hv.2
  have h : Real.log (n:ℝ)-Real.log (m:ℝ) ≤ width T*(2*Real.pi) := by linarith
  calc
    _ ≤ _ := log_spacing hm hmn hn
    _ ≤ (N:ℝ)*(width T*(2*Real.pi)) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by unfold width; field_simp

def phase (y : ℝ) : ℂ := Complex.exp (((-2*Real.pi*y:ℝ):ℂ)*Complex.I)
def transform {M : ℕ} (z : Fin M → ℝ) (a : Fin M → ℂ) (t : ℝ) : ℂ :=
  ∑ i, a i*phase (t*z i)
def window {M : ℕ} (z : Fin M → ℝ) (a : Fin M → ℂ) (b u : ℝ) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => z i ∈ Set.Ioc u (u+b)), a i

theorem transform_continuous {M : ℕ} (z : Fin M → ℝ) (a : Fin M → ℂ) :
    Continuous (transform z a) := by unfold transform phase; fun_prop

theorem gallagher {M : ℕ} (z : Fin M → ℝ) (a : Fin M → ℂ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun u : ℝ => ‖window z a (width T) u‖^2) ∧
    (width T/2)^2*(∫ t in (-T)..T, ‖transform z a t‖^2) ≤
      ∫ u : ℝ, ‖window z a (width T) u‖^2 := by
  have hb : 0 ≤ width T := by unfold width; positivity
  have hp := HybridWindowKernel.plancherel M z a (fun _ => 0)
    (width T) hb (by simp)
  have HP :
      Integrable (fun u : ℝ => ‖window z a (width T) u‖^2) ∧
      Integrable (fun t : ℝ => ‖transform z a t‖^2*kernel (width T) t) ∧
      (∫ u : ℝ, ‖window z a (width T) u‖^2) =
        ∫ t : ℝ, ‖transform z a t‖^2*kernel (width T) t := by
    simpa only [window,transform,kernel,phase,zero_mul,integral_zero,sub_zero] using hp
  refine ⟨HP.1,?_⟩
  rw [HP.2.2,intervalIntegral.integral_of_le (by linarith), ←integral_const_mul]
  apply le_trans _ (setIntegral_le_integral HP.2.1 (Filter.Eventually.of_forall
    (fun t => mul_nonneg (sq_nonneg _) (kernel_nonneg _ t))) (s := Set.Ioc (-T) T))
  apply setIntegral_mono_on _ HP.2.1.integrableOn measurableSet_Ioc
  · intro t ht
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact kernel_floor hT (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  · exact (continuous_const.mul ((transform_continuous z a).norm.pow 2)).integrableOn_Ioc

theorem phase_integer {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    phase (t*position n) = (n:ℂ)^(-Complex.I*(t:ℂ)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hc, ← Complex.ofReal_natCast, ←Complex.ofReal_log hp.le]
  unfold phase position
  apply congrArg Complex.exp
  push_cast
  field_simp [Real.pi_ne_zero, (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero)]

def slice (N : ℕ) (b u : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => position n ∈ Set.Ioc u (u+b)

def lengthBound (N : ℕ) (T : ℝ) : ℕ := ⌈Real.pi*N/T⌉₊+1

theorem slice_cover (N : ℕ) {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∃ M : ℕ, slice N (width T) u ⊆ Finset.Ico M (M+lengthBound N T) := by
  classical
  by_cases h : (slice N (width T) u).Nonempty
  · let M := (slice N (width T) u).min' h
    have hM : M ∈ slice N (width T) u := Finset.min'_mem _ _
    obtain ⟨hMi,hMu⟩ := Finset.mem_filter.mp hM
    refine ⟨M,?_⟩
    intro n hn
    have hmn : M ≤ n := Finset.min'_le _ _ hn
    obtain ⟨hni,hnu⟩ := Finset.mem_filter.mp hn
    have hlen := short_window hT (Finset.mem_Icc.mp hMi).1 hmn (Finset.mem_Icc.mp hni).2 hMu hnu
    have hc := Nat.le_ceil (Real.pi*N/T)
    have hnr : (n:ℝ) ≤ (M:ℝ)+(⌈Real.pi*N/T⌉₊:ℝ) := by linarith
    have hna : n ≤ M+⌈Real.pi*N/T⌉₊ := by exact_mod_cast hnr
    exact Finset.mem_Ico.mpr ⟨hmn,by unfold lengthBound; omega⟩
  · refine ⟨0,?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact Finset.empty_subset _

def energyAtom (z b c : ℝ) : ℝ → ℝ := (Set.Ico (z-b) z).indicator (fun _ => c)

theorem atom_int (z b c : ℝ) : Integrable (energyAtom z b c) := by
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by simp)

theorem atom_total (z b c : ℝ) (hb : 0 ≤ b) : (∫ u : ℝ, energyAtom z b c u) = b*c := by
  unfold energyAtom
  rw [integral_indicator measurableSet_Ico, setIntegral_const]
  simp [Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal hb]

theorem energy_eq (N : ℕ) (b u : ℝ) (a : ℕ → ℂ) :
    (∑ n ∈ slice N b u, ‖a n‖^2) =
      ∑ n ∈ Finset.Icc 1 N, energyAtom (position n) b (‖a n‖^2) u := by
  unfold slice
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  have h : position n ∈ Set.Ioc u (u+b) ↔ u ∈ Set.Ico (position n-b) (position n) := by
    simp only [Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro z <;> constructor <;> linarith [z.1,z.2]
  simp only [h,energyAtom,Set.indicator_apply]

theorem energy_total (N : ℕ) (a : ℕ → ℂ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun u => ∑ n ∈ slice N b u, ‖a n‖^2) ∧
    (∫ u : ℝ, ∑ n ∈ slice N b u, ‖a n‖^2) = b*∑ n ∈ Finset.Icc 1 N, ‖a n‖^2 := by
  simp_rw [energy_eq]
  constructor
  · exact integrable_finsetSum _ (fun n _ => atom_int _ _ _)
  · rw [integral_finsetSum _ (fun n _ => atom_int _ _ _), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => atom_total _ _ _ hb)

open scoped Classical

def aggregate (Q : ℕ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q:ℝ)/(q.totient:ℝ))*
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive), F q χ

theorem aggregate_mono (Q : ℕ) {F G : (q : ℕ) → DirichletCharacter ℂ q → ℝ}
    (h : ∀ q χ, F q χ ≤ G q χ) : aggregate Q F ≤ aggregate Q G := by
  unfold aggregate
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun χ _ => h q χ

theorem aggregate_mul (Q : ℕ) (D : ℝ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    aggregate Q (fun q χ => D * F q χ) = D*aggregate Q F := by
  unfold aggregate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.mul_sum]
  ring

theorem integrated_aggregate (Q : ℕ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ)
    (h : ∀ q χ, Integrable (F q χ)) :
    Integrable (fun u => aggregate Q (fun q χ => F q χ u)) ∧
    (∫ u : ℝ, aggregate Q (fun q χ => F q χ u)) = aggregate Q (fun q χ => ∫ u : ℝ, F q χ u) := by
  unfold aggregate
  have hrow (q : ℕ) : Integrable (fun u => ((q:ℝ)/(q.totient:ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive), F q χ u) :=
    (integrable_finsetSum _ (fun χ _ => h q χ)).const_mul _
  refine ⟨integrable_finsetSum _ (fun q _ => hrow q),?_⟩
  rw [integral_finsetSum _ (fun q _ => hrow q)]
  apply Finset.sum_congr rfl
  intro q _
  rw [integral_const_mul, integral_finsetSum _ (fun χ _ => h q χ)]

private theorem sum_mask {E : Type*} [AddCommMonoid E] (f : ℕ → E) (s I : Finset ℕ) (hs : s ⊆ I) :
    (∑ n ∈ I, if n ∈ s then f n else 0) = ∑ n ∈ s, f n := by
  rw [←Finset.sum_filter]
  congr 1
  ext x; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hs h,h⟩⟩

def localSum (N : ℕ) (a : ℕ → ℂ) (b u : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ slice N b u, a n * χ (n : ZMod q)

theorem local_sieve (Q N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) (u : ℝ) :
    aggregate Q (fun q χ => ‖localSum N a (width T) u q χ‖^2) ≤
      ((lengthBound N T:ℝ)+(Q:ℝ)^2)*∑ n ∈ slice N (width T) u, ‖a n‖^2 := by
  classical
  obtain ⟨M,hM⟩ := slice_cover N hT u
  let S := slice N (width T) u
  let H := Finset.Ico M (M+lengthBound N T)
  let c := fun n => if n ∈ S then a n else 0
  have hsum (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ H, c n * χ (n : ZMod q)) = localSum N a (width T) u q χ := by
    change _ = ∑ n ∈ S, a n * χ (n : ZMod q)
    rw [← sum_mask (fun n => a n * χ (n : ZMod q)) S H hM]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n ∈ S <;> simp [c,h]
  have hnorm : (∑ n ∈ H, ‖c n‖^2) = ∑ n ∈ S, ‖a n‖^2 := by
    rw [← sum_mask (fun n => ‖a n‖^2) S H hM]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n ∈ S <;> simp [c,h]
  have h := Conjectures.Goldbach.SharpMultiplicativeLargeSieve M (lengthBound N T) Q c
  change aggregate Q (fun q χ => ‖∑ n ∈ H, c n * χ (n : ZMod q)‖^2) ≤ _ * ∑ n ∈ H, ‖c n‖^2 at h
  simpa only [hsum,hnorm] using h

theorem index_sum {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → E) :
    (∑ i : Fin N, f (i.val+1)) = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega : 1 ≤ N+1)]
    exact congrArg (fun z => z+f (N+1)) ih

def dirichletSum (N : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, c n*(n:ℂ)^(-Complex.I*(t:ℂ))

theorem gallagher_nat (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun u => ‖∑ n ∈ slice N (width T) u, c n‖^2) ∧
    (width T/2)^2*(∫ t in (-T)..T, ‖dirichletSum N c t‖^2) ≤
      ∫ u : ℝ, ‖∑ n ∈ slice N (width T) u, c n‖^2 := by
  let z := fun i : Fin N => position (i.val+1)
  let a := fun i : Fin N => c (i.val+1)
  have hw (u : ℝ) : window z a (width T) u = ∑ n ∈ slice N (width T) u, c n := by
    unfold window slice
    simp only [Finset.sum_filter]
    exact index_sum N (fun n => if position n ∈ Set.Ioc u (u+width T) then c n else 0)
  have hf (t : ℝ) : transform z a t = dirichletSum N c t := by
    unfold transform dirichletSum
    calc
      _ = ∑ i : Fin N, c (i.val+1)*((i.val+1:ℕ):ℂ)^(-Complex.I*(t:ℂ)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun y => c (i.val+1)*y) (phase_integer (by omega : 1 ≤ i.val+1) t)
      _ = _ := index_sum N (fun n => c n*(n:ℂ)^(-Complex.I*(t:ℂ)))
  simpa only [hw,hf] using gallagher z a hT

private theorem scale_budget {N Q : ℕ} (hQ : 1 ≤ Q) {T : ℝ} (hT : 0 < T) :
    8*T*((lengthBound N T:ℝ)+(Q:ℝ)^2) ≤ 32*((Q:ℝ)^2*T+N) := by
  have hL : (lengthBound N T:ℝ) ≤ Real.pi*N/T+2 := by
    unfold lengthBound
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.pi*N/T)]
  have h₁ := mul_le_mul_of_nonneg_right hL hT.le
  rw [add_mul,div_mul_cancel₀ _ hT.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α := ℝ) N)
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have h₃ : 1 ≤ (Q:ℝ)^2 := one_le_pow₀ hQr
  have h₄ := mul_le_mul_of_nonneg_right h₃ hT.le
  nlinarith

theorem final_estimate (Q N : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    aggregate Q (fun q χ => ∫ t in (-T)..T,
      ‖dirichletSum N (fun n => a n * χ (n : ZMod q)) t‖^2) ≤
        32*((Q:ℝ)^2*T+N)*∑ n ∈ Finset.Icc 1 N, ‖a n‖^2 := by
  let b := width T
  let K : ℝ := (lengthBound N T:ℝ)+(Q:ℝ)^2
  let E (u : ℝ) := ∑ n ∈ slice N b u, ‖a n‖^2
  let S := ∑ n ∈ Finset.Icc 1 N, ‖a n‖^2
  let A (q : ℕ) (χ : DirichletCharacter ℂ q) := ∫ t in (-T)..T,
    ‖dirichletSum N (fun n => a n*χ (n : ZMod q)) t‖^2
  let W (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) :=
    ‖localSum N a b u q χ‖^2
  have hb : 0 < b := by dsimp [b,width]; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hG (q : ℕ) (χ : DirichletCharacter ℂ q) : Integrable (W q χ) ∧
      (b/2)^2*A q χ ≤ ∫ u : ℝ, W q χ u := gallagher_nat N (fun n => a n*χ (n : ZMod q)) hT
  have hagg := integrated_aggregate Q W (fun q χ => (hG q χ).1)
  have henergy := energy_total N a hb.le
  have htot : (b/2)^2*aggregate Q A ≤ K*(b*S) := by
    calc
      _ = aggregate Q (fun q χ => (b/2)^2*A q χ) := (aggregate_mul _ _ _).symm
      _ ≤ aggregate Q (fun q χ => ∫ u : ℝ, W q χ u) := aggregate_mono _ (fun q χ => (hG q χ).2)
      _ = ∫ u : ℝ, aggregate Q (fun q χ => W q χ u) := hagg.2.symm
      _ ≤ ∫ u : ℝ, K*E u := integral_mono hagg.1 (henergy.1.const_mul K) (local_sieve Q N a hT)
      _ = _ := by rw [integral_const_mul]; exact congrArg (K*·) henergy.2
  change aggregate Q A ≤ 32*((Q:ℝ)^2*T+N)*S
  calc
    _ ≤ (K*(b*S))/(b/2)^2 := (le_div_iff₀ (by positivity)).2 (by linarith [htot])
    _ = 8*T*K*S := by dsimp only [b,width]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (scale_budget hQ hT) hS

end HybridPrimitive
end

theorem Conjectures.Goldbach.HybridSievePrimitiveCharacterFamily : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ Q N : ℕ, 1 ≤ Q → 1 ≤ N → ∀ T : ℝ, 1 ≤ T →
        ∀ a : ℕ → ℂ,
        (∑ q ∈ Finset.Icc 1 Q, if h : q = 0 then (0 : ℝ) else
          letI : NeZero q := ⟨h⟩
          (q : ℝ) / (q.totient : ℝ) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
              ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
                a n * χ (n : ZMod q) * ((n : ℂ) ^ (-Complex.I * (t : ℂ)))‖^2) ≤
          C * ((Q : ℝ)^2*T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖^2) := by
  classical
  refine ⟨32,by norm_num,?_⟩
  intro Q N hQ _ T hT a
  have h := HybridPrimitive.final_estimate Q N hQ a (by linarith : 0 < T)
  calc
    _ = HybridPrimitive.aggregate Q (fun q χ => ∫ t in (-T)..T,
      ‖HybridPrimitive.dirichletSum N (fun n => a n * χ (n : ZMod q)) t‖^2) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hne : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
        rw [dite_eq_right hne]
        rfl
    _ ≤ _ := h

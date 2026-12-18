import Mathlib
namespace NearReal18
open MeasureTheory

private lemma align (z : ℂ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (star ω * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  refine ⟨z/(‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  rw [Complex.star_def, map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm _ z,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,
    mul_div_cancel_right₀ _ hn,Complex.ofReal_re]

private lemma cross (z ω : ℂ) (hω : ‖ω‖ = 1) (v : ℝ) :
    v * ‖z-ω*star z‖^2 = 2*(v*‖z‖^2-(star ω*((v:ℂ)*z^2)).re) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_mul,hω,one_mul,norm_star,← starRingEnd_apply]
  rw [Complex.star_def, map_mul, starRingEnd_self_apply]
  rw [show (starRingEnd ℂ) ω*((v:ℂ)*z^2) = (v:ℂ)*(z*((starRingEnd ℂ) ω*z)) by ring]
  rw [Complex.mul_re (v:ℂ), Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

lemma energy (w : ℝ → ℝ) (U : ℝ → ℂ) (hw : ∀ x, 0 ≤ w x)
    (hQ : Integrable (fun x => (w x:ℂ)*(U x)^2)) :
    let E := ∫ x, w x*‖U x‖^2
    let Q := ∫ x, (w x:ℂ)*(U x)^2
    ‖Q‖ ≤ E ∧ (∀ ω : ℂ, ‖ω‖ = 1 → 2*(E-‖Q‖) ≤ ∫ x, w x*‖U x-ω*star (U x)‖^2) ∧
      ∃ ω : ℂ, ‖ω‖ = 1 ∧ (∫ x, w x*‖U x-ω*star (U x)‖^2) = 2*(E-‖Q‖) := by
  intro E Q
  have ht : (fun x => ‖(w x:ℂ)*(U x)^2‖) = (fun x => w x*‖U x‖^2) := by
    funext x
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)]
  have hi : Integrable (fun x => w x*‖U x‖^2) := ht ▸ hQ.norm
  have h (ω : ℂ) (hω : ‖ω‖ = 1) :
      (∫ x, w x * ‖U x-ω*star (U x)‖^2) = 2*(E-(star ω * Q).re) := by
    simp_rw [cross _ _ hω]
    have hr := hQ.const_mul (star ω)
    have hpr : Integrable (fun x => (star ω * ((w x:ℂ)*(U x)^2)).re) := hr.re
    rw [integral_const_mul, integral_sub hi hpr]
    have hh := integral_re hr
    rw [integral_const_mul] at hh
    exact congrArg (fun z : ℝ => 2*(E-z)) hh
  refine ⟨?_,?_,?_⟩
  · exact (norm_integral_le_integral_norm _).trans_eq (congrArg (fun f : ℝ → ℝ => ∫ x, f x) ht)
  · intro ω hω
    rw [h ω hω]
    have hh := Complex.re_le_norm (star ω*Q)
    rw [norm_mul,norm_star,hω,one_mul] at hh
    linarith
  · obtain ⟨ω,hω,hw'⟩ := align Q
    exact ⟨ω,hω,by rw [h ω hω, hw']⟩

end NearReal18

theorem Conjectures.TriangleLogSaving.Si18Cut1 :
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
∀ (c a : ℝ) (U : ℝ → ℂ), 0 < a → Continuous U →
  let E : ℝ := ∫ u : ℝ, g ((u - c) / a) * ‖U u‖ ^ 2
  let Q : ℂ := ∫ u : ℝ, (g ((u - c) / a) : ℂ) * (U u) ^ 2
  ‖Q‖ ≤ E ∧
  (∀ ω : ℂ, ‖ω‖ = 1 →
    2 * (E - ‖Q‖) ≤ ∫ u : ℝ, g ((u - c) / a) * ‖U u - ω * star (U u)‖ ^ 2) ∧
  (∃ ω : ℂ, ‖ω‖ = 1 ∧
    (∫ u : ℝ, g ((u - c) / a) * ‖U u - ω * star (U u)‖ ^ 2) = 2 * (E - ‖Q‖)) := by
  intro g c a U ha hu
  refine NearReal18.energy (fun x => g ((x-c)/a)) U ?_ ?_
  · intro x
    unfold g
    split <;> positivity
  · let f : ℝ → ℂ := fun x => ((Real.cos (Real.pi*((x-c)/a)/2)^2:ℝ):ℂ)*(U x)^2
    have hc : Continuous f := by unfold f;fun_prop
    have hi := (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      (hc.integrableOn_Icc (a:=c-a) (b:=c+a) (μ:=MeasureTheory.volume))
    have hf : (fun x : ℝ => (g ((x-c)/a):ℂ)*(U x)^2) = (Set.Icc (c-a) (c+a)).indicator f := by
      funext x
      have he : |(x-c)/a| ≤ 1 ↔ x ∈ Set.Icc (c-a) (c+a) := by
        rw [abs_le,le_div_iff₀ ha, div_le_iff₀ ha,Set.mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith
      by_cases h : x ∈ Set.Icc (c-a) (c+a)
      · rw [Set.indicator_of_mem h]
        simp only [g,ite_eq_left (he.mpr h),f]
      · rw [Set.indicator_of_notMem h]
        simp only [g,ite_eq_right (mt he.mp h),Complex.ofReal_zero,zero_mul]
    rw [hf]
    exact hi

import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.BohrModel

open Finset MeasureTheory Real
open scoped BigOperators Pointwise
namespace ShortIntervalExceptions.Spectrum
noncomputable section

abbrev Circle₁ := AddCircle (1 : ℝ)
abbrev μ : Measure Circle₁ := AddCircle.haarAddCircle
abbrev char (k : ℤ) := fourier (T := 1) k

def poly (A : Finset ℤ) (p : ℤ → ℝ) : C(Circle₁,ℂ) :=
  ∑ a ∈ A, (p a : ℂ) • char a

lemma poly_apply (A : Finset ℤ) (p : ℤ → ℝ) (ξ : Circle₁) :
    poly A p ξ = ∑ a ∈ A, (p a:ℂ)*char a ξ := by simp [poly]

theorem parseval (A : Finset ℤ) (p : ℤ → ℝ) :
    ∫ ξ, ‖poly A p ξ‖^2 ∂μ = ∑ a ∈ A, (p a)^2 := by
  classical
  let P := poly A p
  let u := ContinuousMap.toLp (E := ℂ) 2 μ ℂ P
  have hu := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) μ (𝕜 := ℂ) P
  have hcoef (i : ℤ) : fourierCoeff (T := 1) P i =
      if i ∈ A then (p i : ℂ) else 0 := by
    let f (a : ℤ) : Circle₁ → ℂ := fun ξ => p a * char a ξ
    have he : (P : Circle₁ → ℂ) = ∑ a ∈ A, f a := by
      funext x; simp [P,poly_apply,f]
    rw [he,fourierCoeff.sum]
    · simp only [Finset.sum_apply,f,fourierCoeff.const_mul,fourierCoeff_fourier]
      simp [Pi.single_apply,mul_ite]
    · intro a _
      exact ((continuous_const.mul (char a).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  calc
    _ = ∫ ξ, ‖u ξ‖^2 ∂μ := integral_congr_ae (by filter_upwards [hu] with x hx; rw [hx])
    _ = ∑' i : ℤ, ‖fourierCoeff u i‖^2 := (tsum_sq_fourierCoeff u).symm
    _ = ∑ i ∈ A, ‖fourierCoeff u i‖^2 := tsum_eq_sum (fun i hi => by
      rw [fourierCoeff_congr_ae hu,hcoef,ite_eq_right hi]; simp)
    _ = _ := sum_congr rfl fun i hi => by
      rw [fourierCoeff_congr_ae hu,hcoef,ite_eq_left hi,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def rep (ξ : Circle₁) : ℝ := Quotient.out ξ

lemma rep_coe (ξ : Circle₁) : (rep ξ : Circle₁) = ξ := Quotient.out_eq _

lemma char_re (k : ℤ) (ξ : Circle₁) :
    (char k ξ).re = Real.cos (2*π*(rep ξ*k)) := by
  conv_lhs => rw [← rep_coe ξ, fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  have he : 2*(π:ℂ)*Complex.I*k*(rep ξ:ℂ) =
      (((2*π*(rep ξ*k):ℝ):ℂ))*Complex.I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I_re]

lemma near_re (k : ℤ) (ξ : Circle₁) (h : ∃ n : ℤ, |rep ξ*k-n| ≤ 1/8) :
    Real.sqrt 2/2 ≤ (char k ξ).re := by
  obtain ⟨n,hn⟩ := h
  rw [char_re,← Real.cos_sub_int_mul_two_pi _ n,← Real.cos_abs,
    show 2*π*(rep ξ*k)-n*(2*π) = 2*π*(rep ξ*k-n) by ring,
    abs_mul,abs_of_pos (by positivity : 0 < 2*π),← Real.cos_pi_div_four]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  nlinarith [mul_le_mul_of_nonneg_left hn Real.pi_pos.le]

def Gamma (Y : Finset ℤ) (p : ℤ → ℝ) (ε : ℝ) : Set Circle₁ :=
  {ξ | 1-ε^2 ≤ ‖poly Y p ξ‖}

lemma measurable_gamma (Y : Finset ℤ) (p : ℤ → ℝ) (ε : ℝ) :
    MeasurableSet (Gamma Y p ε) :=
  (isClosed_le continuous_const (poly Y p).continuous.norm).measurableSet

def nearSet (G : Set Circle₁) (ρ : ℝ) : Set ℤ :=
  {k | BohrModel.Near (fun ξ : G => rep ξ) ρ k}

/-- Positive Haar measure of the spectrum bounds the entire integer Bohr set,
including integers outside the original support. -/
theorem wide_card (G : Set Circle₁) (hm : MeasurableSet G) (F : Finset ℤ)
    (hF : (F : Set ℤ) ⊆ nearSet G (1/8)) : μ.real G * F.card ≤ 2 := by
  classical
  let P := poly F (fun _ => 1)
  have hpoint (ξ : Circle₁) (hξ : ξ ∈ G) : (F.card:ℝ)^2/2 ≤ ‖P ξ‖^2 := by
    have hh : ∑ _ ∈ F, Real.sqrt 2/2 ≤ ∑ k ∈ F, (char k ξ).re :=
      sum_le_sum fun k hk => near_re k ξ (hF hk ⟨ξ,hξ⟩)
    have hr : (F.card:ℝ)*(Real.sqrt 2/2) ≤ ‖P ξ‖ := by
      refine le_trans ?_ (Complex.re_le_norm (P ξ))
      simpa [P,poly_apply,Complex.re_sum] using hh
    have hh' := pow_le_pow_left₀ (show 0 ≤ (F.card:ℝ)*(Real.sqrt 2/2) by positivity) hr 2
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      congrArg (fun t : ℝ => (F.card:ℝ)^2*t) (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]
  have hi : Integrable (fun ξ => ‖P ξ‖^2) μ :=
    (P.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : μ.real G*((F.card:ℝ)^2/2) ≤ F.card := calc
    _ = ∫ _ in G, (F.card:ℝ)^2/2 ∂μ := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ ξ in G, ‖P ξ‖^2 ∂μ := setIntegral_mono_on (integrable_const _) hi.integrableOn hm hpoint
    _ ≤ ∫ ξ, ‖P ξ‖^2 ∂μ := setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    _ = _ := by simpa [P] using parseval F (fun _ => 1)
  by_cases h : F.card=0
  · simp [h]
  · apply le_of_mul_le_mul_right (a := (F.card:ℝ)) _ (by exact_mod_cast Nat.pos_of_ne_zero h)
    nlinarith only [hbound]

theorem finite_wide (G : Set Circle₁) (hm : MeasurableSet G) (hp : 0 < μ.real G) :
    ∃ F : Finset ℤ, (∀ k, k ∈ F ↔ k ∈ nearSet G (1/8)) ∧ (F.card:ℝ) ≤ 2/μ.real G := by
  have bound (F : Finset ℤ) (hF : (F : Set ℤ) ⊆ nearSet G (1/8)) :
      (F.card:ℝ) ≤ 2/μ.real G := (le_div_iff₀ hp).mpr (by simpa [mul_comm] using wide_card G hm F hF)
  have hf : (nearSet G (1/8)).Finite := by
    by_contra! hinf
    obtain ⟨n,hn⟩ := exists_nat_gt (2/μ.real G)
    obtain ⟨F,hF,hc⟩ := hinf.exists_subset_card_eq n
    have hh := bound F hF
    rw [hc] at hh
    linarith
  exact ⟨hf.toFinset,fun _ => hf.mem_toFinset,bound _ (by simp)⟩

end
end ShortIntervalExceptions.Spectrum

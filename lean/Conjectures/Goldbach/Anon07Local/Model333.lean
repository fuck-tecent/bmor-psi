import Conjectures.Goldbach.Anon07Local.Base333

-- The prime model, local limit theorem and inversion are from
-- OurGoldbachProofs/anon-manuscript, aeb26a667, Apache-2.0.
-- We bound the smoothing error off the central square by exponential decay.
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform
namespace Sq333

private theorem prob333 (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    IsProbabilityMeasure (primeModel2D .total .total S) := by
  let probs (p : S) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hs p p.2).two_le))
  unfold primeModel2D independentJumpLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

private theorem oneFactor333 {p : ℕ} (hp : p.Prime) (a b : ℝ) :
    ‖factor2D .total .total (p:ℝ)⁻¹ (2*π*a) (2*π*b)‖ ≤ 1 := by
  have hs : ∀ q ∈ ({p}:Finset ℕ), q.Prime := by simpa
  have hprob := prob333 {p} hs
  have hc : ‖charFun2D (primeModel2D .total .total {p}) a b‖ ≤ 1 := by
    unfold charFun2D
    have h := norm_integral_le_of_norm_le_const
      (μ := primeModel2D .total .total {p})
      (f := fun x => additiveChar a x.1 * additiveChar b x.2) (C := 1)
      (Eventually.of_forall fun x => by simp [norm_additiveChar])
    simpa using h
  rw [charFun2D_primeModel2D _ _ _ hs, prod_coe_sort {p}
    (fun q : ℕ => factor2D .total .total (q:ℝ)⁻¹ (2*π*a) (2*π*b)),prod_singleton] at hc
  exact hc

private theorem modelDecay333 (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (a b : ℝ) (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
    ‖charFun2D (primeModel2D .total .total S) a b‖ ≤
      exp (-2 * (∑ p ∈ S.filter (5 ≤ ·), (p:ℝ)⁻¹) * (a^2+b^2)) := by
  have ht (t : ℝ) (h : |t| ≤ 1/2) : |2*π*t| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  let F := fun p : ℕ => factor2D .total .total (p:ℝ)⁻¹ (2*π*a) (2*π*b)
  rw [charFun2D_primeModel2D _ _ _ hs, prod_coe_sort S F, norm_prod,
    ← prod_filter_mul_prod_filter_not S (5 ≤ ·)]
  have hsmall : (∏ p ∈ S.filter (fun p => ¬ 5 ≤ p), ‖F p‖) ≤ 1 := by
    calc
      _ ≤ ∏ _p ∈ S.filter (fun p => ¬ 5 ≤ p), (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => oneFactor333 (hs p (mem_filter.mp hp).1) a b
      _ = _ := prod_const_one
  refine (mul_le_of_le_one_right (by positivity) hsmall).trans ?_
  calc
    _ ≤ ∏ p ∈ S.filter (5 ≤ ·), exp (-(p:ℝ)⁻¹ * ((2*π*a)^2+(2*π*b)^2) / (2*π^2)) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
        norm_factor2D_le .total .total (by positivity) ?_ (ht a ha) (ht b hb)
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ p by have := (mem_filter.mp hp).2; omega))
    _ = _ := by
      rw [← Real.exp_sum, ← sum_div, ← sum_mul, sum_neg_distrib]
      congr 1
      field_simp [Real.pi_ne_zero]

private theorem decayScale333 :
    ∀ᶠ X : ℕ in atTop, 2 ≤ U X ∧ 4 < R X ∧ exp (-(U X ^ (1/16 : ℝ))) ≤
      1 / (U X) ^ (4/3 : ℝ) := by
  have hu : Tendsto U atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 15/32 by norm_num)).comp hu
  have ho := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hu.eventually (eventually_ge_atTop 2),hr.eventually (eventually_gt_atTop 4),
    hu.eventually ho] with X hx hR h
  refine ⟨hx,hR,?_⟩
  have hx' : 1 < U X := by linarith
  have hx0 := zero_lt_one.trans hx'
  have hpos := Real.log_pos hx'
  simp only [Real.norm_eq_abs,abs_of_pos hpos,abs_of_pos (Real.rpow_pos_of_pos hx0 (1/16))] at h
  rw [Real.exp_neg,one_div ((U X) ^ (4/3 : ℝ))]
  refine inv_anti₀ (by positivity) ?_
  rw [Real.rpow_def_of_pos hx0 (4/3),Real.exp_le_exp]
  linarith only [h,hpos]

private theorem off333 {X : ℕ} (hu : 2 ≤ U X) (hR : 4 < R X)
    (he : exp (-(U X ^ (1/16 : ℝ))) ≤ 1 / (U X) ^ (4/3 : ℝ))
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hv : U X / 2 ≤ ∑ p ∈ S.filter (5 ≤ ·), (p:ℝ)⁻¹) (a b : ℝ)
    (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (h : 1 / R X ≤ |a| ∨ 1 / R X ≤ |b|) :
    ‖charFun2D (primeModel2D .total .total S) a b‖ ≤ 1 / (U X) ^ (4/3 : ℝ) := by
  have hu0 : 0 < U X := by linarith
  have hr0 : 0 < R X := by linarith
  have h2 : (1 / R X)^2 ≤ a^2 + b^2 := by
    rcases h with h|h
    · have h' := pow_le_pow_left₀ (by positivity) h 2
      rw [sq_abs] at h'
      linarith only [h',sq_nonneg b]
    · have h' := pow_le_pow_left₀ (by positivity) h 2
      rw [sq_abs] at h'
      linarith only [h',sq_nonneg a]
  have hid : U X * (1 / R X)^2 = U X ^ (1/16 : ℝ) := by
    unfold R
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_eq_iff (by positivity),
      ← Real.rpow_two, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
    norm_num
  refine (modelDecay333 S hs a b ha hb).trans (le_trans ?_ he)
  rw [Real.exp_le_exp,← hid]
  linarith only [mul_le_mul_of_nonneg_left h2 hu0.le,
    mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ a^2+b^2)]

theorem model333 (η : 𝓢(ℝ, ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hone : ∀ y : ℝ, |y| ≤ 1 → η y = 1) (hoff : ∀ y : ℝ, 2 < |y| → η y = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime) →
      (let V := ∑ p ∈ S.filter (5 ≤ ·), ((p : ℝ))⁻¹
       U X / 2 ≤ V → |V - U X| ≤ (U X) ^ (1/8 : ℝ) → ∀ a b : ℤ,
       ‖smoothed2D (primeModel2D .total .total S) η (R X) a b -
          (gaussian2D (U X) a b : ℂ)‖ ≤ K / (U X)^(4/3 : ℝ)) := by
  obtain ⟨K,hK,hllt⟩ := primeModel2D_allPrimes_llt
  let C := 1 + (SchwartzMap.seminorm ℝ 0 0 η)^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C + K * (2:ℝ)^(3/2:ℝ) + 12,by positivity,?_⟩
  filter_upwards [decayScale333] with X hX
  obtain ⟨hu,hR,he⟩ := hX
  intro S hS V hv hv' a b
  have hu1 : 1 ≤ U X := by linarith
  have hu0 : 0 < U X := by linarith
  have hv1 : 1 ≤ V := by linarith
  have hv0 : 0 < V := by linarith
  let M := primeModel2D .total .total S
  have hprob : IsProbabilityMeasure M := prob333 S hS
  have hh : ‖smoothed2D M η (R X) a b - (M.real {(a,b)}:ℂ)‖ ≤ C / (U X)^(4/3:ℝ) := by
    rw [norm_sub_rev]
    have hh' := point_mass_unsmoothing_2D M η heven hone hoff hR
      (show 0 ≤ 1 / (U X)^(4/3:ℝ) by positivity) (off333 hu hR he S hS hv) a b
    rw [← mul_div_assoc,mul_one] at hh'
    exact hh'
  have hll : ‖(M.real {(a,b)}:ℂ) - (gaussian2D V a b:ℂ)‖ ≤
      K * (2:ℝ)^(3/2:ℝ) / (U X)^(4/3:ℝ) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (hllt .total .total S hS hv1 a b).trans ?_
    have hden : U X ^ (4/3:ℝ) ≤ (2:ℝ)^(3/2:ℝ) * V^(3/2:ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hv0.le]
      exact (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num : (4/3:ℝ) ≤ 3/2)).trans
        (Real.rpow_le_rpow hu0.le (by linarith) (by norm_num))
    change K / V^(3/2:ℝ) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc K]
    exact mul_le_mul_of_nonneg_left hden hK.le
  have hvar : ‖(gaussian2D V a b:ℂ) - (gaussian2D (U X) a b:ℂ)‖ ≤
      12 / (U X)^(4/3:ℝ) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (gaussian2D_var_V hu1 hv a b).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ (U X)^(4/3:ℝ))).trans ?_
    rw [← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  rw [add_div,add_div]
  have tri (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  exact (tri _ (gaussian2D V a b:ℂ) _).trans
    (add_le_add ((tri _ (M.real {(a,b)}:ℂ) _).trans (add_le_add hh hll)) hvar)

end Sq333
end

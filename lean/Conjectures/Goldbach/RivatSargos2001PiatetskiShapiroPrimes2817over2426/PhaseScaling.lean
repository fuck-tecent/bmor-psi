import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Normalized phase in Rivat–Sargos, section 10.2

For a positive line slope m and t = N x, put σ = r/(m N) and τ = θ N/r.
Then στ = θ/m. The divided differences extend the normalized phase
across σ = 0, allowing x-derivatives to be controlled uniformly near
(σ, τ) = (0, 0) on the full interval 1 ≤ x ≤ 2.
-/

namespace RivatSargos2001

open Set Filter
open scoped Topology

private noncomputable def shiftPower (γ z : ℝ) : ℝ := (1 + z) ^ γ

noncomputable def normalizedBase (γ σ τ x : ℝ) : ℝ :=
  x ^ γ * (τ * dslope (shiftPower γ) 0 (σ * τ) +
    x⁻¹ * dslope (shiftPower γ) 0 (-σ / x))

noncomputable def normalizedPhase (γ σ τ x : ℝ) : ℝ :=
  normalizedBase γ σ τ x ^ (1 - γ)⁻¹

theorem normalizedBase_difference {γ σ τ x : ℝ} (hx : 0 < x)
    (hσ : σ ≠ 0) (hbase : 0 ≤ x - σ) :
    normalizedBase γ σ τ x =
      ((1 + σ * τ) ^ γ * x ^ γ - (x - σ) ^ γ) / σ := by
  have hr : 0 ≤ 1 + -σ / x := by
    have h : 1 + -σ / x = (x - σ) / x := by field_simp; ring
    rw [h]
    exact div_nonneg hbase hx.le
  have hfactor : (x - σ) ^ γ = x ^ γ * (1 + -σ / x) ^ γ := by
    rw [← Real.mul_rpow hx.le hr]
    congr 1
    field_simp
    ring
  have ha := sub_smul_dslope (shiftPower γ) 0 (σ * τ)
  have hb := sub_smul_dslope (shiftPower γ) 0 (-σ / x)
  simp only [sub_zero, smul_eq_mul, shiftPower, add_zero, Real.one_rpow] at ha hb
  apply (eq_div_iff hσ).mpr
  rw [hfactor]
  unfold normalizedBase
  simp only [div_eq_mul_inv] at hb ⊢
  linear_combination x ^ γ * ha - x ^ γ * hb

private theorem shiftPower_dslope_zero (γ : ℝ) : dslope (shiftPower γ) 0 0 = γ := by
  rw [dslope_same]
  have h : HasDerivAt (fun z : ℝ => 1 + z) 1 0 := (hasDerivAt_id 0).const_add 1
  change deriv (fun z : ℝ => (1 + z) ^ γ) 0 = γ
  simpa using (h.rpow_const (p := γ) (Or.inl (by norm_num))).deriv

theorem normalizedBase_center {γ x : ℝ} (hx : 0 < x) :
    normalizedBase γ 0 0 x = γ * x ^ (γ - 1) := by
  simp only [normalizedBase, zero_mul, neg_zero, zero_add, shiftPower_dslope_zero,
    Real.rpow_sub_one hx.ne', div_eq_mul_inv]
  ring

theorem normalizedPhase_center {γ x : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hx : 0 < x) :
    normalizedPhase γ 0 0 x = γ ^ (1 - γ)⁻¹ / x := by
  rw [normalizedPhase, normalizedBase_center hx, Real.mul_rpow hγ.le (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul hx.le]
  have he : (γ - 1) * (1 - γ)⁻¹ = -1 := by
    field_simp [(sub_pos.mpr hγ1).ne']
    ring
  rw [he, Real.rpow_neg_one, div_eq_mul_inv]

private theorem analyticAt_positive_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} (hf : AnalyticAt ℝ f p) (hp : 0 < f p) (a : ℝ) :
    AnalyticAt ℝ (fun z => f z ^ a) p := by
  apply (((analyticAt_log hp).comp hf).mul (analyticAt_const (v := a))).rexp'.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with z hz
  exact (Real.rpow_def_of_pos hz a).symm

theorem normalizedBase_analyticAt {γ x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => normalizedBase γ z.1.1 z.1.2 z.2) ((0, 0), x) := by
  have hG : AnalyticAt ℝ (shiftPower γ) 0 :=
    analyticAt_positive_power (f := fun z : ℝ => 1 + z) (by fun_prop) (by norm_num) _
  have hds := hG.dslope 0
  have hσ : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.1) ((0, 0), x) :=
    analyticAt_fst.comp analyticAt_fst
  have hτ : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) ((0, 0), x) :=
    analyticAt_snd.comp analyticAt_fst
  have hX : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.2) ((0, 0), x) := analyticAt_snd
  have h1 := hds.comp_of_eq (hσ.mul hτ) (by simp)
  have h2 := hds.comp_of_eq (hσ.neg.div hX hx.ne') (by simp)
  exact (analyticAt_positive_power hX hx γ).mul
    ((hτ.mul h1).add ((hX.inv hx.ne').mul h2))

theorem normalizedPhase_analyticAt {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => normalizedPhase γ z.1.1 z.1.2 z.2) ((0, 0), x) := by
  apply analyticAt_positive_power (normalizedBase_analyticAt hx)
  change 0 < normalizedBase γ 0 0 x
  rw [normalizedBase_center hx]
  exact mul_pos hγ (Real.rpow_pos_of_pos hx _)

private theorem analyticAt_right_deriv {F : (ℝ × ℝ) × ℝ → ℝ}
    {p : (ℝ × ℝ) × ℝ} (h : AnalyticAt ℝ F p) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => deriv (fun x => F (z.1, x)) z.2) p := by
  apply (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ × ℝ), (1 : ℝ))).analyticAt _).comp h.fderiv).congr
  filter_upwards [h.eventually_analyticAt] with z hz
  have hh : HasDerivAt (fun x : ℝ => (z.1, x)) ((0 : ℝ × ℝ), 1) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id z.2)
  exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 hh).deriv.symm

private theorem analyticAt_right_iteratedDeriv {F : (ℝ × ℝ) × ℝ → ℝ}
    {p : (ℝ × ℝ) × ℝ} (h : AnalyticAt ℝ F p) (n : ℕ) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => iteratedDeriv n (fun x => F (z.1, x)) z.2) p := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [iteratedDeriv_succ] using analyticAt_right_deriv ih

theorem normalizedPhase_deriv_five_center {γ x : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hx : 0 < x) :
    iteratedDeriv 5 (normalizedPhase γ 0 0) x = -(120 * γ ^ (1 - γ)⁻¹) / x ^ 6 := by
  let C : ℝ := γ ^ (1 - γ)⁻¹
  have heq : normalizedPhase γ 0 0 =ᶠ[𝓝 x] (C • (fun y : ℝ => 1 / y)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simpa [C, div_eq_mul_inv] using normalizedPhase_center hγ hγ1 hy
  rw [(heq.iteratedDeriv 5).eq_of_nhds, iteratedDeriv_const_smul_field, smul_eq_mul]
  have hrecip := iteratedDerivWithin_one_div (𝕜 := ℝ) 5 isOpen_univ (Set.mem_univ x)
  rw [iteratedDerivWithin_univ] at hrecip
  rw [hrecip]
  norm_num [C, zpow_neg, div_eq_mul_inv]
  ring


private theorem uniform_band_on_Icc (H : (ℝ × ℝ) × ℝ → ℝ) {a b : ℝ}
    (hc : ∀ x ∈ Icc (1 : ℝ) 2, ContinuousAt H ((0, 0), x))
    (hlevel : ∀ x ∈ Icc (1 : ℝ) 2, H ((0, 0), x) ∈ Ioo a b) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∀ x ∈ Icc (1 : ℝ) 2, H (p, x) ∈ Ioo a b := by
  let V : Set ((ℝ × ℝ) × ℝ) := H ⁻¹' Ioo a b
  have hs : ({((0, 0) : ℝ × ℝ)} : Set (ℝ × ℝ)) ×ˢ Icc (1 : ℝ) 2 ⊆ interior V := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hp' : p = (0, 0) := hp
    subst p
    exact mem_interior_iff_mem_nhds.mpr
      ((hc x hx).preimage_mem_nhds (isOpen_Ioo.mem_nhds (hlevel x hx)))
  obtain ⟨u, v, hu, _, hp, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  filter_upwards [hu.mem_nhds (hp (mem_singleton _))] with p hpu
  exact fun x hx => (show (p, x) ∈ V from interior_subset (huv ⟨hpu, hv hx⟩))

private theorem central_abs_bounds {C x : ℝ} (hC : 0 < C) (hx : x ∈ Icc (1 : ℝ) 2) :
    |-(120 * C) / x ^ 6| ∈ Ioo C (121 * C) := by
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  rw [abs_div, abs_neg, abs_of_pos (mul_pos (by norm_num) hC), abs_of_pos (pow_pos hx' 6)]
  have hlow : 1 ≤ x ^ 6 := one_le_pow₀ hx.1
  have hupp : x ^ 6 ≤ 64 := by
    convert pow_le_pow_left₀ hx'.le hx.2 6 using 1
    norm_num
  constructor
  · apply (lt_div_iff₀ (pow_pos hx' 6)).mpr
    nlinarith only [hC, mul_le_mul_of_nonneg_left hupp hC.le]
  · apply (div_lt_iff₀ (pow_pos hx' 6)).mpr
    nlinarith only [hC, mul_le_mul_of_nonneg_left hlow hC.le]

private theorem normalized_fifth_continuousAt {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    ContinuousAt (fun z : (ℝ × ℝ) × ℝ => |iteratedDeriv 5 (normalizedPhase γ z.1.1 z.1.2) z.2|)
      ((0, 0), x) := by
  have h := @analyticAt_right_iteratedDeriv
    (fun z : (ℝ × ℝ) × ℝ => normalizedPhase γ z.1.1 z.1.2 z.2) ((0, 0), x)
    (normalizedPhase_analyticAt hγ hx) 5
  exact h.continuousAt.abs

/-- Uniform nondegeneracy of the fifth x-derivative in a common parameter
neighborhood of (0,0) over the entire dyadic interval. -/
theorem normalizedPhase_uniform_fifth {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∀ x ∈ Icc (1 : ℝ) 2,
      γ ^ (1 - γ)⁻¹ < |iteratedDeriv 5 (normalizedPhase γ p.1 p.2) x| ∧
      |iteratedDeriv 5 (normalizedPhase γ p.1 p.2) x| < 121 * γ ^ (1 - γ)⁻¹ := by
  apply uniform_band_on_Icc
    (fun z : (ℝ × ℝ) × ℝ => |iteratedDeriv 5 (normalizedPhase γ z.1.1 z.1.2) z.2|)
  · exact fun x hx => normalized_fifth_continuousAt hγ (lt_of_lt_of_le (by norm_num) hx.1)
  · intro x hx
    change |iteratedDeriv 5 (normalizedPhase γ 0 0) x| ∈ Ioo _ _
    rw [normalizedPhase_deriv_five_center hγ hγ1 (lt_of_lt_of_le (by norm_num) hx.1)]
    exact central_abs_bounds (Real.rpow_pos_of_pos hγ _) hx

end RivatSargos2001

/-!
# The phase on a line in Rivat–Sargos, section 10.2

The line is `(t,m*t-r)` and `(h₁/h₂)^(1/γ)=m+θ`. The normalization
uses `σ = r/(m*N)` and `τ = θ*N/r`. The signed constant `A` represents
the coefficient of the power in the paper's function `g`.
-/

namespace RivatSargos2001

open Set Filter
open scoped Topology

noncomputable def originalRowBase (γ h₁ h₂ m r t : ℝ) : ℝ :=
  h₁ * t ^ γ - h₂ * (m * t - r) ^ γ

noncomputable def originalRowPhase (γ h₁ h₂ m r A t : ℝ) : ℝ :=
  A * originalRowBase γ h₁ h₂ m r t ^ (1 - γ)⁻¹

noncomputable def rowAmplitude (γ h₂ m N r : ℝ) : ℝ :=
  h₂ * (m * N) ^ γ * (r / (m * N))

theorem row_parameter_product {r m N θ : ℝ} (hr : r ≠ 0) (hm : m ≠ 0) (hN : N ≠ 0) :
    r / (m * N) * (θ * N / r) = θ / m := by
  field_simp

private theorem positive_mul_rpow {a : ℝ} (ha : 0 < a) (b q : ℝ) :
    (a * b) ^ q = a ^ q * b ^ q := by
  rcases le_or_gt 0 b with hb | hb
  · exact Real.mul_rpow ha.le hb
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg ha hb),
      Real.rpow_def_of_neg hb, Real.rpow_def_of_pos ha, Real.log_mul ha.ne' hb.ne]
    rw [add_mul, Real.exp_add, mul_assoc]

theorem originalRowBase_rescale {γ h₁ h₂ m r θ N x : ℝ}
    (hγ : γ ≠ 0) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hm : 0 < m) (hr : 0 < r)
    (hN : 0 < N) (hx : 0 < x) (hcut : 0 ≤ x - r / (m * N))
    (hratio : (h₁ / h₂) ^ γ⁻¹ = m + θ) :
    originalRowBase γ h₁ h₂ m r (N * x) =
      rowAmplitude γ h₂ m N r * normalizedBase γ (r / (m * N)) (θ * N / r) x := by
  let σ := r / (m * N)
  let τ := θ * N / r
  have hσ : 0 < σ := div_pos hr (mul_pos hm hN)
  have hratio' : (m + θ) ^ γ = h₁ / h₂ := by
    rw [← hratio, ← Real.rpow_mul (div_pos hh₁ hh₂).le, inv_mul_cancel₀ hγ, Real.rpow_one]
  have hc : m * (1 + σ * τ) = m + θ := by
    dsimp [σ, τ]
    rw [row_parameter_product hr.ne' hm.ne' hN.ne']
    field_simp
  have hfirst : h₁ = h₂ * (m ^ γ * (1 + σ * τ) ^ γ) := by
    rw [← positive_mul_rpow hm, hc, hratio']
    field_simp
  have hsecond : (m * N) * (x - σ) = m * (N * x) - r := by
    dsimp [σ]
    field_simp
  change originalRowBase γ h₁ h₂ m r (N * x) = h₂ * (m * N) ^ γ * σ * normalizedBase γ σ τ x
  have hpow : (m * (N * x) - r) ^ γ = (m * N) ^ γ * (x - σ) ^ γ := by
    rw [← hsecond, positive_mul_rpow (mul_pos hm hN)]
  have hdis : σ * normalizedBase γ σ τ x = (1 + σ * τ) ^ γ * x ^ γ - (x - σ) ^ γ := by
    rw [mul_comm σ, ← eq_div_iff hσ.ne']
    exact normalizedBase_difference hx hσ.ne' hcut
  rw [mul_assoc _ σ, hdis, originalRowBase, hfirst, hpow, Real.mul_rpow hN.le hx.le,
    Real.mul_rpow hm.le hN.le]
  ring

private theorem scaled_iteratedDeriv (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    iteratedDeriv n (fun x => f (c * x)) = fun x => c ^ n * iteratedDeriv n f (c * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_const_mul_field, deriv_comp_mul_left, iteratedDeriv_succ]
    simp only [smul_eq_mul, pow_succ, mul_assoc]

theorem originalRowPhase_lattice_deriv (γ h₁ h₂ m r A n₀ b v : ℝ) :
    iteratedDeriv 5 (fun w => originalRowPhase γ h₁ h₂ m r A (n₀ + b * w)) v =
      b ^ 5 * iteratedDeriv 5 (originalRowPhase γ h₁ h₂ m r A) (n₀ + b * v) := by
  let F := originalRowPhase γ h₁ h₂ m r A
  change iteratedDeriv 5 (fun w => (fun y => F (n₀ + y)) (b * w)) v = _
  rw [scaled_iteratedDeriv 5 b (fun y => F (n₀ + y)), iteratedDeriv_comp_const_add]

theorem originalRowPhase_deriv_rescale {γ h₁ h₂ m r θ N t : ℝ}
    (A : ℝ) (hγ : γ ≠ 0) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hm : 0 < m) (hr : 0 < r)
    (hN : 0 < N) (ht : r / (m * N) < t / N) (hratio : (h₁ / h₂) ^ γ⁻¹ = m + θ) :
    iteratedDeriv 5 (originalRowPhase γ h₁ h₂ m r A) t =
      A * rowAmplitude γ h₂ m N r ^ (1 - γ)⁻¹ / N ^ 5 *
        iteratedDeriv 5 (normalizedPhase γ (r / (m * N)) (θ * N / r)) (t / N) := by
  let F := normalizedPhase γ (r / (m * N)) (θ * N / r)
  let D := rowAmplitude γ h₂ m N r
  let q := (1 - γ)⁻¹
  have hσ : 0 < r / (m * N) := div_pos hr (mul_pos hm hN)
  have hD : 0 < D := mul_pos (mul_pos hh₂ (Real.rpow_pos_of_pos (mul_pos hm hN) _)) hσ
  have hn : ∀ᶠ y in 𝓝 t, r / (m * N) < y / N :=
    (continuousAt_id.div_const N).eventually (lt_mem_nhds ht)
  have heq : originalRowPhase γ h₁ h₂ m r A =ᶠ[𝓝 t]
      (fun y => (A * D ^ q) * F (N⁻¹ * y)) := by
    filter_upwards [hn] with y hy
    have hb := originalRowBase_rescale hγ hh₁ hh₂ hm hr hN (hσ.trans hy) (sub_nonneg.mpr hy.le) hratio
    rw [show N * (y / N) = y by field_simp] at hb
    change A * originalRowBase γ h₁ h₂ m r y ^ q =
      (A * D ^ q) * normalizedBase γ (r / (m * N)) (θ * N / r) (N⁻¹ * y) ^ q
    rw [hb, positive_mul_rpow hD, ← mul_assoc, div_eq_inv_mul y N]
  rw [(heq.iteratedDeriv 5).eq_of_nhds, iteratedDeriv_const_mul_field, scaled_iteratedDeriv]
  change A * D ^ q * (N⁻¹ ^ 5 * iteratedDeriv 5 F (N⁻¹ * t)) =
    A * D ^ q / N ^ 5 * iteratedDeriv 5 F (t / N)
  rw [← div_eq_inv_mul t N, inv_pow, div_eq_mul_inv (A * D ^ q) (N ^ 5)]
  ring

/-- For every fixed exponent in (0,1) there is one tolerance for all lines
and all points of the dyadic interval. -/
theorem originalRowPhase_uniform_fifth {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ {h₁ h₂ m r θ N t A : ℝ},
      0 < h₁ → 0 < h₂ → 0 < m → 0 < r → 0 < N → A ≠ 0 →
      (h₁ / h₂) ^ γ⁻¹ = m + θ →
      r / (m * N) < ε → |θ * N / r| < ε → t ∈ Icc N (2 * N) →
      let B := |A| * rowAmplitude γ h₂ m N r ^ (1 - γ)⁻¹ / N ^ 5
      B * γ ^ (1 - γ)⁻¹ < |iteratedDeriv 5 (originalRowPhase γ h₁ h₂ m r A) t| ∧
      |iteratedDeriv 5 (originalRowPhase γ h₁ h₂ m r A) t| < B * (121 * γ ^ (1 - γ)⁻¹) := by
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (normalizedPhase_uniform_fifth hγ hγ1)
  refine ⟨min e (1 / 2), lt_min he (by norm_num), min_le_right _ _, ?_⟩
  intro h₁ h₂ m r θ N t A hh₁ hh₂ hm hr hN hA hratio hσ hτ ht
  let D := rowAmplitude γ h₂ m N r
  have hpσ : 0 < r / (m * N) := div_pos hr (mul_pos hm hN)
  have hD : 0 < D := mul_pos (mul_pos hh₂ (Real.rpow_pos_of_pos (mul_pos hm hN) _)) hpσ
  have hB : 0 < |A| * D ^ (1 - γ)⁻¹ / N ^ 5 :=
    div_pos (mul_pos (abs_pos.mpr hA) (Real.rpow_pos_of_pos hD _)) (pow_pos hN 5)
  have hx : t / N ∈ Icc (1 : ℝ) 2 :=
    ⟨(le_div_iff₀ hN).mpr (by simpa using ht.1), (div_le_iff₀ hN).mpr ht.2⟩
  have hcut : r / (m * N) < t / N :=
    lt_of_lt_of_le (lt_trans (hσ.trans_le (min_le_right _ _)) (by norm_num : (1 : ℝ)/2 < 1)) hx.1
  have hp : (r / (m * N), θ * N / r) ∈ Metric.ball ((0,0) : ℝ × ℝ) e := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, abs_of_pos hpσ]
    exact max_lt (hσ.trans_le (min_le_left _ _)) (hτ.trans_le (min_le_left _ _))
  obtain ⟨hl, hu⟩ := hball hp (t / N) hx
  dsimp only
  rw [originalRowPhase_deriv_rescale A hγ.ne' hh₁ hh₂ hm hr hN hcut hratio, abs_mul, abs_div,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hD _), abs_of_pos (pow_pos hN 5)]
  exact ⟨mul_lt_mul_of_pos_left hl hB, mul_lt_mul_of_pos_left hu hB⟩

/-- The power of the dual frequency in section 7. The factors η and ζ are
the ratios of D and m* to their respective dyadic scales. -/
theorem originalRowPhase_dual_amplitude {γ Δ H N M η ζ D mStar : ℝ}
    (hγ1 : γ < 1) (hΔ : 0 < Δ) (hH : 0 < H) (hN : 0 < N) (hM : 0 < M)
    (hη : 0 < η) (hζ : 0 < ζ)
    (hD : D = η * (Δ * H * N ^ γ))
    (hStar : mStar = ζ * ((Δ * H * N ^ γ) * M ^ (γ - 1))) :
    mStar ^ (-γ / (1 - γ)) * D ^ (1 - γ)⁻¹ =
      ζ ^ (-γ / (1 - γ)) * η ^ (1 - γ)⁻¹ * (Δ * H * (M * N) ^ γ) := by
  let S := Δ * H * N ^ γ
  let a := -γ / (1 - γ)
  let q := (1 - γ)⁻¹
  have hS : 0 < S := mul_pos (mul_pos hΔ hH) (Real.rpow_pos_of_pos hN _)
  have hM' : 0 < M ^ (γ - 1) := Real.rpow_pos_of_pos hM _
  have ha : (γ - 1) * a = γ := by
    dsimp [a]
    field_simp [(sub_pos.mpr hγ1).ne']
    ring
  have haq : a + q = 1 := by
    dsimp [a, q]
    field_simp [(sub_pos.mpr hγ1).ne']
    ring
  have hprod : S ^ a * S ^ q = S := by
    rw [← Real.rpow_add hS, haq, Real.rpow_one]
  rw [hD, hStar]
  change (ζ * (S * M ^ (γ - 1))) ^ a * (η * S) ^ q = _
  rw [Real.mul_rpow hζ.le (mul_pos hS hM').le, Real.mul_rpow hS.le hM'.le,
    Real.mul_rpow hη.le hS.le, ← Real.rpow_mul hM.le, ha, Real.mul_rpow hM.le hN.le]
  calc
    _ = ζ ^ a * η ^ q * ((S ^ a * S ^ q) * M ^ γ) := by ring
    _ = _ := by rw [hprod]; dsimp [S, a, q]; ring

/-- At a point of the open strip the ordinary row phase is real analytic. -/
theorem originalRowPhase_analyticAt {γ h₁ h₂ m r A t : ℝ}
    (ht : 0 < t) (hcut : 0 < m * t - r) (hu : 0 < originalRowBase γ h₁ h₂ m r t) :
    AnalyticAt ℝ (originalRowPhase γ h₁ h₂ m r A) t := by
  have hpow (f : ℝ → ℝ) (a : ℝ) (hf : AnalyticAt ℝ f t) (hp : 0 < f t) :
      AnalyticAt ℝ (fun y => f y ^ a) t := by
    apply (((analyticAt_log hp).comp hf).mul (analyticAt_const (v := a))).rexp'.congr
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with z hz
    exact (Real.rpow_def_of_pos hz a).symm
  have hf : AnalyticAt ℝ (originalRowBase γ h₁ h₂ m r) t :=
    (analyticAt_const.mul (hpow id γ analyticAt_id ht)).sub
      (analyticAt_const.mul (hpow (fun y => m * y - r) γ (by fun_prop) hcut))
  exact analyticAt_const.mul (hpow _ _ hf hu)

/-- An affine twist, including the ξ term in section 10.3, has zero
fifth derivative throughout the open strip. -/
theorem originalRowPhase_twisted_lattice_fifth {γ h₁ h₂ m r A n₀ b v : ℝ}
    (c d : ℝ) (ht : 0 < n₀ + b * v) (hcut : 0 < m * (n₀ + b * v) - r)
    (hu : 0 < originalRowBase γ h₁ h₂ m r (n₀ + b * v)) :
    iteratedDeriv 5 (fun w => originalRowPhase γ h₁ h₂ m r A (n₀ + b * w) + (c + d * w)) v =
      b ^ 5 * iteratedDeriv 5 (originalRowPhase γ h₁ h₂ m r A) (n₀ + b * v) := by
  have hsub : AnalyticAt ℝ (fun w : ℝ => n₀ + b * w) v := by fun_prop
  have hf : ContDiffAt ℝ 5 (fun w => originalRowPhase γ h₁ h₂ m r A (n₀ + b * w)) v :=
    ((originalRowPhase_analyticAt (A := A) ht hcut hu).comp_of_eq hsub rfl).contDiffAt
  have hg : ContDiffAt ℝ 5 (fun w : ℝ => c + d * w) v := by fun_prop
  rw [iteratedDeriv_fun_add hf hg, originalRowPhase_lattice_deriv, iteratedDeriv_const_add (by decide)]
  change _ + iteratedDeriv 5 (fun w => d * id w) v = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_id]
  norm_num

end RivatSargos2001

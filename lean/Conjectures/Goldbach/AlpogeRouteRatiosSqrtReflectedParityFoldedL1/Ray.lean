import Mathlib

/- Adapted from AlpogeRouteRatiosSqrtReflectedParityAnalyticAux in the Goldbach proof library, revision d2fef81aa. -/

namespace FoldedRay
open Complex Filter Topology Finset Set MeasureTheory Asymptotics
/-! ### Section 6: Mellin ray rotation bound and continuity along vertical lines -/

private lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    have hre : (w * Complex.I).re = -w.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    have hre : (-w * Complex.I).re = w.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  calc
    ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / ‖(2 : ℂ)‖ := norm_div _ _
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        rw [Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by linarith
    _ = Real.exp |w.im| := by ring

private lemma norm_sin_le_norm_mul_exp_abs_im (w : ℂ) :
    ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp |w.im| := by
  let f : ℝ → ℂ := fun t => Complex.sin ((t : ℂ) * w)
  let f' : ℝ → ℂ := fun t => Complex.cos ((t : ℂ) * w) * w
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t _
    have h3 : HasDerivAt f (f' t) t := by
      have hc := (((hasDerivAt_id (t : ℂ)).mul_const w).csin).comp_ofReal
      simpa [f, f'] using hc
    exact h3.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ ‖w‖ * Real.exp |w.im| := by
    intro t ht
    have hcos : ‖Complex.cos ((t : ℂ) * w)‖ ≤ Real.exp |w.im| := by
      refine (norm_cos_le_exp_abs_im ((t : ℂ) * w)).trans ?_
      apply Real.exp_le_exp.mpr
      have him : ((t : ℂ) * w).im = t * w.im := by simp
      rw [him, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg w.im) ht.2
    calc
      ‖f' t‖ = ‖Complex.cos ((t : ℂ) * w)‖ * ‖w‖ := norm_mul _ _
      _ ≤ Real.exp |w.im| * ‖w‖ := by gcongr
      _ = ‖w‖ * Real.exp |w.im| := mul_comm _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := (0 : ℝ)) (y := (1 : ℝ))
    hderiv hbound (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f] using hmvt

private noncomputable def csinc (z : ℂ) : ℂ :=
  if z = 1 then 1 else Complex.sin ((Real.pi : ℂ) * (z - 1)) / ((Real.pi : ℂ) * (z - 1))

private lemma csinc_ofReal (x : ℝ) :
    csinc (x : ℂ) =
      ((if x = 1 then (1 : ℝ)
        else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1)) : ℝ) : ℂ) := by
  unfold csinc
  by_cases hx : x = 1
  · subst hx
    simp
  · have hxc : (x : ℂ) ≠ 1 := by
      intro h
      exact hx (Complex.ofReal_injective (by simpa using h))
    simp [hx, hxc, Complex.ofReal_sin]

private lemma differentiable_csinc : Differentiable ℂ csinc := by
  let g : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * (z - 1)) / (Real.pi : ℂ)
  have hg_diff : Differentiable ℂ g :=
    (Complex.differentiable_sin.comp
      ((differentiable_id.sub (differentiable_const (1 : ℂ))).const_mul (Real.pi : ℂ))).div_const
      (Real.pi : ℂ)
  have hg1 : g 1 = 0 := by simp [g]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg_deriv : HasDerivAt g 1 1 := by
    have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * (z - 1)) (Real.pi : ℂ) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).const_mul (Real.pi : ℂ)
    have hsin : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * (z - 1))) (Real.pi : ℂ) 1 := by
      simpa using hlin.csin
    simpa [g, div_self hpi] using hsin.div_const (Real.pi : ℂ)
  have heq : csinc = dslope g 1 := by
    funext z
    by_cases hz : z = 1
    · subst hz
      rw [dslope_same, hg_deriv.deriv]
      simp [csinc]
    · rw [dslope_of_ne g hz, slope_def_field, hg1, sub_zero]
      simp only [csinc, hz, ↓reduceIte, g]
      rw [div_div]
  rw [heq, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg_diff.differentiableOn

private lemma norm_csinc_le (z : ℂ) :
    ‖csinc z‖ ≤ 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
  by_cases hsmall : ‖z - 1‖ < 1 / 2
  · have hnorm_z : 1 / 2 ≤ ‖z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖z‖ + ‖z - 1‖ := by
        calc
          ‖(1 : ℂ)‖ = ‖z - (z - 1)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - 1‖ := norm_sub_le _ _
      simp only [norm_one] at htri
      linarith
    have hcs : ‖csinc z‖ ≤ Real.exp (Real.pi * |z.im|) := by
      unfold csinc
      by_cases hz : z = 1
      · subst hz
        simp
      · simp only [hz, ↓reduceIte]
        set w : ℂ := (Real.pi : ℂ) * (z - 1)
        have hw0 : w ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr hz)
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hwim : |w.im| = Real.pi * |z.im| := by
          have him : w.im = Real.pi * z.im := by simp [w]
          rw [him, abs_mul, abs_of_pos Real.pi_pos]
        calc
          ‖Complex.sin w / w‖ = ‖Complex.sin w‖ / ‖w‖ := norm_div _ _
          _ ≤ (‖w‖ * Real.exp |w.im|) / ‖w‖ := by
              gcongr
              exact norm_sin_le_norm_mul_exp_abs_im w
          _ = Real.exp |w.im| := mul_div_cancel_left₀ _ hwn.ne'
          _ = Real.exp (Real.pi * |z.im|) := by rw [hwim]
    calc
      ‖csinc z‖ ≤ 1 * Real.exp (Real.pi * |z.im|) := by linarith
      _ ≤ (2 * ‖z‖) * Real.exp (Real.pi * |z.im|) := by
          gcongr
          linarith
  · have hsmall' : 1 / 2 ≤ ‖z - 1‖ := not_lt.mp hsmall
    have hz : z ≠ 1 := by
      intro h
      subst h
      simp at hsmall'
      linarith
    unfold csinc
    simp only [hz, ↓reduceIte]
    have hsin_eq : Complex.sin ((Real.pi : ℂ) * (z - 1)) = -Complex.sin ((Real.pi : ℂ) * z) := by
      have harg : (Real.pi : ℂ) * (z - 1) = (Real.pi : ℂ) * z - (Real.pi : ℂ) := by ring
      rw [harg, Complex.sin_sub_pi]
    have hnum : ‖Complex.sin ((Real.pi : ℂ) * (z - 1))‖ ≤
        Real.pi * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
      rw [hsin_eq, norm_neg]
      have hb := norm_sin_le_norm_mul_exp_abs_im ((Real.pi : ℂ) * z)
      have hnorm_piz : ‖(Real.pi : ℂ) * z‖ = Real.pi * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have him_piz : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
        have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
        rw [him, abs_mul, abs_of_pos Real.pi_pos]
      rwa [hnorm_piz, him_piz] at hb
    have hden : Real.pi / 2 ≤ ‖(Real.pi : ℂ) * (z - 1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [hsmall']
    have hden_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
    calc
      ‖Complex.sin ((Real.pi : ℂ) * (z - 1)) / ((Real.pi : ℂ) * (z - 1))‖
        = ‖Complex.sin ((Real.pi : ℂ) * (z - 1))‖ / ‖(Real.pi : ℂ) * (z - 1)‖ := norm_div _ _
      _ ≤ (Real.pi * ‖z‖ * Real.exp (Real.pi * |z.im|)) / (Real.pi / 2) := by
          gcongr
      _ = 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]

private noncomputable def entireIntegrand (d : ℝ) (s : ℂ) (ζ : ℂ) : ℂ :=
  Complex.exp (s * ζ) * (Complex.exp ((d : ℂ) * (1 - Complex.exp ζ)) * (csinc (Complex.exp ζ)) ^ 2)

private lemma differentiable_entireIntegrand (d : ℝ) (s : ℂ) :
    Differentiable ℂ (entireIntegrand d s) := by
  intro ζ
  unfold entireIntegrand
  have h1 : DifferentiableAt ℂ (fun z => Complex.exp (s * z)) ζ :=
    Complex.differentiableAt_exp.comp ζ (differentiableAt_id.const_mul s)
  have h2 : DifferentiableAt ℂ (fun z => Complex.exp ((d : ℂ) * (1 - Complex.exp z))) ζ :=
    Complex.differentiableAt_exp.comp ζ
      (((differentiableAt_const (1 : ℂ)).sub Complex.differentiableAt_exp).const_mul (d : ℂ))
  have h3 : DifferentiableAt ℂ (fun z => (csinc (Complex.exp z)) ^ 2) ζ :=
    ((differentiable_csinc (Complex.exp ζ)).comp ζ Complex.differentiableAt_exp).pow 2
  exact h1.mul (h2.mul h3)

private lemma norm_entireIntegrand_le {d θ σ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hk : 0 < d * Real.cos θ - 2 * Real.pi * Real.sin θ)
    (u α : ℝ) (hα : |α| ≤ θ) :
    ‖entireIntegrand d ((σ : ℂ) + (y : ℂ) * Complex.I) ((u : ℂ) + (α : ℂ) * Complex.I)‖ ≤
      4 * Real.exp d * Real.exp (-y * α) *
        Real.exp ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hθ_lt_pi2 : θ < Real.pi / 2 := by linarith
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hd_pos : 0 < d := by
    have hmul : 0 < d * Real.cos θ := by nlinarith [Real.pi_pos]
    exact pos_of_mul_pos_left hmul hcosθ_pos.le
  have hcos_le : Real.cos θ ≤ Real.cos α := by
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith) hα
  have hsin_le : |Real.sin α| ≤ Real.sin θ := by
    rw [abs_le]
    have hα_bounds := abs_le.mp hα
    constructor
    · rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα_bounds.1
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα_bounds.2
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set ζ : ℂ := (u : ℂ) + (α : ℂ) * Complex.I
  set z : ℂ := Complex.exp ζ
  have hζ_re : ζ.re = u := by simp [ζ]
  have hζ_im : ζ.im = α := by simp [ζ]
  have hz_norm : ‖z‖ = Real.exp u := by
    rw [Complex.norm_exp, hζ_re]
  have hz_re : z.re = Real.exp u * Real.cos α := by
    rw [Complex.exp_re, hζ_re, hζ_im]
  have hz_im : z.im = Real.exp u * Real.sin α := by
    rw [Complex.exp_im, hζ_re, hζ_im]
  have hb1 : ‖Complex.exp (s * ζ)‖ = Real.exp (σ * u - y * α) := by
    rw [Complex.norm_exp]
    have hre : (s * ζ).re = σ * u - y * α := by
      simp [s, ζ, Complex.mul_re]
    rw [hre]
  have hb2 : ‖Complex.exp ((d : ℂ) * (1 - z))‖ ≤
      Real.exp (d - d * Real.cos θ * Real.exp u) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((d : ℂ) * (1 - z)).re = d * (1 - z.re) := by simp
    rw [hre, hz_re]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hprod : 0 < d * Real.exp u := mul_pos hd_pos hexp_pos
    nlinarith
  have hb3 : ‖(csinc z) ^ 2‖ ≤
      4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u) := by
    rw [norm_pow]
    have hcs := norm_csinc_le z
    have hzim : |z.im| ≤ Real.exp u * Real.sin θ := by
      rw [hz_im, abs_mul, abs_of_pos (Real.exp_pos u)]
      gcongr
    have hcs' : ‖csinc z‖ ≤ 2 * Real.exp u * Real.exp (Real.pi * Real.sin θ * Real.exp u) := by
      calc
        ‖csinc z‖ ≤ 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := hcs
        _ = 2 * Real.exp u * Real.exp (Real.pi * |z.im|) := by rw [hz_norm]
        _ ≤ 2 * Real.exp u * Real.exp (Real.pi * (Real.exp u * Real.sin θ)) := by
            gcongr
        _ = 2 * Real.exp u * Real.exp (Real.pi * Real.sin θ * Real.exp u) := by ring_nf
    calc
      ‖csinc z‖ ^ 2 ≤ (2 * Real.exp u * Real.exp (Real.pi * Real.sin θ * Real.exp u)) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hcs' 2
      _ = 4 * (Real.exp u) ^ 2 * (Real.exp (Real.pi * Real.sin θ * Real.exp u)) ^ 2 := by ring
      _ = 4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
          ring_nf
  unfold entireIntegrand
  rw [norm_mul, norm_mul, hb1]
  calc
    Real.exp (σ * u - y * α) * (‖Complex.exp ((d : ℂ) * (1 - z))‖ * ‖(csinc z) ^ 2‖)
      ≤ Real.exp (σ * u - y * α) *
          (Real.exp (d - d * Real.cos θ * Real.exp u) *
            (4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u))) := by
        gcongr
    _ = 4 * (Real.exp d * Real.exp (-y * α) *
          Real.exp ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u)) := by
        have hexp_eq :
            σ * u - y * α + (d - d * Real.cos θ * Real.exp u +
              (2 * u + 2 * Real.pi * Real.sin θ * Real.exp u)) =
            d + -y * α + ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u) := by
          ring
        calc
          Real.exp (σ * u - y * α) *
              (Real.exp (d - d * Real.cos θ * Real.exp u) *
                (4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u)))
            = 4 * (Real.exp (σ * u - y * α) *
                (Real.exp (d - d * Real.cos θ * Real.exp u) *
                  (Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin θ * Real.exp u)))) := by ring
          _ = 4 * Real.exp (σ * u - y * α + (d - d * Real.cos θ * Real.exp u +
                (2 * u + 2 * Real.pi * Real.sin θ * Real.exp u))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          _ = 4 * Real.exp (d + -y * α +
                ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u)) := by
              rw [hexp_eq]
          _ = 4 * (Real.exp d * Real.exp (-y * α) *
                Real.exp ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u)) := by
              rw [Real.exp_add, Real.exp_add]
    _ = 4 * Real.exp d * Real.exp (-y * α) *
          Real.exp ((σ + 2) * u - (d * Real.cos θ - 2 * Real.pi * Real.sin θ) * Real.exp u) := by
        ring

private lemma integrable_and_integral_exp_gamma {σ k : ℝ} (hσ : -2 < σ) (hk : 0 < k) :
    Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) ∧
      (∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u)) = Real.Gamma (σ + 2) / k ^ (σ + 2) := by
  have hσ2 : 0 < σ + 2 := by linarith
  let f : ℝ → ℝ := fun u => k * Real.exp u
  let f' : ℝ → ℝ := fun u => k * Real.exp u
  let g : ℝ → ℝ := fun t => Real.exp (-t) * t ^ ((σ + 2) - 1)
  have hf_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt f (f' u) Set.univ u := by
    intro u _
    exact ((Real.hasDerivAt_exp u).const_mul k).hasDerivWithinAt
  have hf_inj : Set.InjOn f Set.univ := by
    intro u _ v _ huv
    exact Real.exp_injective (mul_left_cancel₀ hk.ne' huv)
  have hf_image : f '' Set.univ = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, f]
    constructor
    · rintro ⟨u, rfl⟩
      exact mul_pos hk (Real.exp_pos u)
    · intro hx
      refine ⟨Real.log (x / k), ?_⟩
      rw [Real.exp_log (div_pos hx hk)]
      exact mul_div_cancel₀ x hk.ne'
  have hpoint : ∀ u : ℝ,
      |f' u| • g (f u) = k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
    intro u
    have hfu_pos : 0 < k * Real.exp u := mul_pos hk (Real.exp_pos u)
    simp only [smul_eq_mul, f, f', g]
    rw [abs_of_pos hfu_pos]
    calc
      (k * Real.exp u) * (Real.exp (-(k * Real.exp u)) * (k * Real.exp u) ^ ((σ + 2) - 1))
        = Real.exp (-(k * Real.exp u)) *
            ((k * Real.exp u) ^ (1 : ℝ) * (k * Real.exp u) ^ ((σ + 2) - 1)) := by
          rw [Real.rpow_one]
          ring
      _ = Real.exp (-(k * Real.exp u)) * (k * Real.exp u) ^ (σ + 2) := by
          rw [← Real.rpow_add hfu_pos]
          ring_nf
      _ = Real.exp (-(k * Real.exp u)) * (k ^ (σ + 2) * (Real.exp u) ^ (σ + 2)) := by
          rw [Real.mul_rpow hk.le (Real.exp_pos u).le]
      _ = k ^ (σ + 2) * (Real.exp (u * (σ + 2)) * Real.exp (-(k * Real.exp u))) := by
          rw [← Real.exp_mul]
          ring
      _ = k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hg_int : IntegrableOn g (f '' Set.univ) volume := by
    rw [hf_image]
    exact Real.GammaIntegral_convergent hσ2
  have hmul_int : Integrable (fun u : ℝ => k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u)) := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hf_deriv hf_inj g).mp hg_int
    rw [integrableOn_univ] at h1
    have hfun : (fun u : ℝ => |f' u| • g (f u)) =
        (fun u : ℝ => k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u)) := funext hpoint
    rwa [hfun] at h1
  have hk_pow_pos : 0 < k ^ (σ + 2) := Real.rpow_pos_of_pos hk (σ + 2)
  have hint : Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) := by
    have h2 := hmul_int.const_mul (k ^ (σ + 2))⁻¹
    simpa [inv_mul_cancel_left₀ hk_pow_pos.ne'] using h2
  have heval : (∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u)) =
      Real.Gamma (σ + 2) / k ^ (σ + 2) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ hf_deriv hf_inj g
    rw [hf_image, ← Real.Gamma_eq_integral hσ2, MeasureTheory.setIntegral_univ] at hchg
    have hchg2 : Real.Gamma (σ + 2) =
        k ^ (σ + 2) * ∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u) := by
      calc
        Real.Gamma (σ + 2) = ∫ u : ℝ, |f' u| • g (f u) := hchg
        _ = ∫ u : ℝ, k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
            congr 1; funext u; exact hpoint u
        _ = k ^ (σ + 2) * ∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u) :=
            MeasureTheory.integral_const_mul _ _
    exact eq_div_of_mul_eq hk_pow_pos.ne' (by linarith)
  exact ⟨hint, heval⟩

private lemma tendsto_exp_left {σ k : ℝ} (hσ : -2 < σ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))))
      atTop (nhds 0) := by
  have hσ2 : 0 < σ + 2 := by linarith
  refine squeeze_zero (g := fun n : ℕ => Real.exp ((σ + 2) * (-(n : ℝ))))
    (fun n => (Real.exp_pos _).le) ?_ ?_
  · intro n
    apply Real.exp_le_exp.mpr
    have hkn : 0 ≤ k * Real.exp (-(n : ℝ)) := (mul_pos hk (Real.exp_pos _)).le
    linarith
  · have hlin : Tendsto (fun n : ℕ => (σ + 2) * (-(n : ℝ))) atTop atBot := by
      have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      exact hneg.const_mul_atBot hσ2
    exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_exp_right (σ : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)))
      atTop (nhds 0) := by
  refine squeeze_zero' (g := fun n : ℕ => Real.exp (-(n : ℝ)))
    (Eventually.of_forall (fun n => (Real.exp_pos _).le)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 * (σ + 3) / k))] with n hn
    have hn_ge : 4 * (σ + 3) / k ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hhalf : (n : ℝ) / 2 ≤ Real.exp ((n : ℝ) / 2) := by
      have := Real.add_one_le_exp ((n : ℝ) / 2)
      linarith
    have hsq : ((n : ℝ) / 2) ^ 2 ≤ Real.exp (n : ℝ) := by
      calc
        ((n : ℝ) / 2) ^ 2 ≤ (Real.exp ((n : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hhalf 2
        _ = Real.exp (2 * ((n : ℝ) / 2)) := by
          rw [← Real.exp_nat_mul]
          norm_num
        _ = Real.exp (n : ℝ) := by ring_nf
    apply Real.exp_le_exp.mpr
    have hk_n : 4 * (σ + 3) ≤ (n : ℝ) * k := (div_le_iff₀ hk).mp hn_ge
    nlinarith
  · have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp hneg

private lemma mellin_eq_integral_entireIntegrand (d : ℝ) (s : ℂ) :
    let sinc : ℝ → ℝ := fun x =>
      if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))
    let w : ℝ → ℂ := fun x => ((Real.exp (d * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)
    mellin w s = ∫ u : ℝ, entireIntegrand d s (u : ℂ) := by
  intro sinc w
  change ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • w x = ∫ u : ℝ, entireIntegrand d s (u : ℂ)
  have hexp_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) Set.univ u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hexp_inj : Set.InjOn Real.exp Set.univ := Real.exp_injective.injOn
  have hexp_image : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← hexp_image]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hexp_deriv hexp_inj]
  rw [MeasureTheory.setIntegral_univ]
  congr 1
  funext u
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, smul_eq_mul, Complex.ofReal_exp]
  have hcpow : (Complex.exp (u : ℂ)) ^ (s - 1) = Complex.exp ((u : ℂ) * (s - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
    have hlog : Complex.log (Complex.exp (u : ℂ)) = (u : ℂ) := by
      apply Complex.log_exp
      · simp [Real.pi_pos]
      · simp [Real.pi_pos.le]
    rw [hlog]
  have hw : w (Real.exp u) =
      Complex.exp ((d : ℂ) * (1 - Complex.exp (u : ℂ))) * (csinc (Complex.exp (u : ℂ))) ^ 2 := by
    simp only [w, sinc]
    rw [← Complex.ofReal_exp, csinc_ofReal]
    push_cast
    rfl
  rw [hcpow, hw]
  unfold entireIntegrand
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma mellin_bound (d θ σ y : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : -2 < σ)
    (hk : 0 < d * Real.cos θ - 2 * Real.pi * Real.sin θ) :
    let sinc : ℝ → ℝ := fun x =>
      if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))
    let w : ℝ → ℂ := fun x => ((Real.exp (d * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)
    ‖mellin w ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      4 * Real.exp d * Real.Gamma (σ + 2) / (d * Real.cos θ - 2 * Real.pi * Real.sin θ) ^ (σ + 2) *
        Real.exp (-θ * |y|) := by
  intro sinc w
  set k : ℝ := d * Real.cos θ - 2 * Real.pi * Real.sin θ
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set φ : ℝ := if 0 ≤ y then θ else -θ
  have hφ_abs : |φ| = θ := by
    by_cases hy : 0 ≤ y
    · simp [φ, hy, abs_of_pos hθ0]
    · simp [φ, hy, abs_of_pos hθ0]
  have hyφ : -y * φ = -θ * |y| := by
    by_cases hy : 0 ≤ y
    · simp [φ, hy, abs_of_nonneg hy]
      ring
    · have hy' : y < 0 := not_le.mp hy
      simp [φ, hy, abs_of_neg hy']
      ring
  have hγ := integrable_and_integral_exp_gamma hσ hk
  set h : ℝ → ℝ := fun u => Real.exp ((σ + 2) * u - k * Real.exp u)
  have hh_int : Integrable h := hγ.1
  have hh_eval : (∫ u : ℝ, h u) = Real.Gamma (σ + 2) / k ^ (σ + 2) := hγ.2
  have hG_diff : Differentiable ℂ (entireIntegrand d s) := differentiable_entireIntegrand d s
  have hG_cont : Continuous (entireIntegrand d s) := hG_diff.continuous
  have hint_bot : Integrable (fun u : ℝ => entireIntegrand d s (u : ℂ)) := by
    refine (hh_int.const_mul (4 * Real.exp d)).mono' ?_ ?_
    · exact (hG_cont.comp Complex.continuous_ofReal).aestronglyMeasurable
    · refine Eventually.of_forall (fun u => ?_)
      have hb := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk u 0 (by simp [hθ0.le])
      simpa [s, k, h] using hb
  have hint_top : Integrable (fun u : ℝ => entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)) := by
    refine (hh_int.const_mul (4 * Real.exp d * Real.exp (-θ * |y|))).mono' ?_ ?_
    · exact (hG_cont.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall (fun u => ?_)
      have hb := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk u φ hφ_abs.le
      simpa [s, k, h, hyφ, mul_assoc] using hb
  have hshift :
      (∫ u : ℝ, entireIntegrand d s (u : ℂ)) =
        ∫ u : ℝ, entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    let B : ℕ → ℂ := fun n => ∫ u in (-(n : ℝ))..(n : ℝ), entireIntegrand d s (u : ℂ)
    let T : ℕ → ℂ := fun n =>
      ∫ u in (-(n : ℝ))..(n : ℝ), entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)
    let R : ℕ → ℂ := fun n =>
      ∫ α in (0 : ℝ)..φ, entireIntegrand d s ((n : ℂ) + (α : ℂ) * Complex.I)
    let L : ℕ → ℂ := fun n =>
      ∫ α in (0 : ℝ)..φ, entireIntegrand d s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)
    have hrect : ∀ n : ℕ, (B n - T n) + Complex.I • R n - Complex.I • L n = 0 := by
      intro n
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (entireIntegrand d s) (-(n : ℝ) : ℂ) ((n : ℝ) + (φ : ℂ) * Complex.I)
        hG_diff.differentiableOn
      have hzre : ((-(n : ℝ) : ℂ)).re = -(n : ℝ) := by simp
      have hzim : ((-(n : ℝ) : ℂ)).im = 0 := by simp
      have hwre : (((n : ℝ) : ℂ) + (φ : ℂ) * Complex.I).re = (n : ℝ) := by simp
      have hwim : (((n : ℝ) : ℂ) + (φ : ℂ) * Complex.I).im = φ := by simp
      simpa [B, T, R, L, hzre, hzim, hwre, hwim] using h
    have hB : Tendsto B atTop (nhds (∫ u : ℝ, entireIntegrand d s (u : ℂ))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_bot
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    have hT : Tendsto T atTop
        (nhds (∫ u : ℝ, entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_top
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    have hα_bound : ∀ α ∈ Set.uIoc (0 : ℝ) φ, |α| ≤ θ := by
      intro α hα
      have hmem := Set.uIoc_subset_uIcc hα
      rcases Set.mem_uIcc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]
        have hφle : φ ≤ θ := (le_abs_self φ).trans hφ_abs.le
        linarith
      · rw [abs_of_nonpos h2]
        have hφge : -θ ≤ φ := by linarith [neg_abs_le φ, hφ_abs]
        linarith
    have hR : Tendsto R atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ =>
          (4 * Real.exp d * Real.exp (|y| * θ) * |φ - 0|) *
            Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ))) ?_ ?_
      · intro n
        have hb : ∀ α ∈ Set.uIoc (0 : ℝ) φ,
            ‖entireIntegrand d s ((n : ℂ) + (α : ℂ) * Complex.I)‖ ≤
              (4 * Real.exp d * Real.exp (|y| * θ)) *
                Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)) := by
          intro α hα
          have hαθ : |α| ≤ θ := hα_bound α hα
          have hstep := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk (n : ℝ) α hαθ
          have hyα : Real.exp (-y * α) ≤ Real.exp (|y| * θ) := by
            apply Real.exp_le_exp.mpr
            calc
              -y * α ≤ |-y * α| := le_abs_self _
              _ = |y| * |α| := by rw [abs_mul, abs_neg]
              _ ≤ |y| * θ := by gcongr
          calc
            ‖entireIntegrand d s ((n : ℂ) + (α : ℂ) * Complex.I)‖
              ≤ 4 * Real.exp d * Real.exp (-y * α) *
                  Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)) := by
                simpa [s, k] using hstep
            _ ≤ 4 * Real.exp d * Real.exp (|y| * θ) *
                  Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)) := by
                gcongr
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
        simpa [R, mul_assoc, mul_left_comm, mul_comm] using hi
      · simpa using (tendsto_exp_right σ hk).const_mul (4 * Real.exp d * Real.exp (|y| * θ) * |φ - 0|)
    have hL : Tendsto L atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ =>
          (4 * Real.exp d * Real.exp (|y| * θ) * |φ - 0|) *
            Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ)))) ?_ ?_
      · intro n
        have hb : ∀ α ∈ Set.uIoc (0 : ℝ) φ,
            ‖entireIntegrand d s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)‖ ≤
              (4 * Real.exp d * Real.exp (|y| * θ)) *
                Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))) := by
          intro α hα
          have hαθ : |α| ≤ θ := hα_bound α hα
          have hstep := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk (-(n : ℝ)) α hαθ
          have hyα : Real.exp (-y * α) ≤ Real.exp (|y| * θ) := by
            apply Real.exp_le_exp.mpr
            calc
              -y * α ≤ |-y * α| := le_abs_self _
              _ = |y| * |α| := by rw [abs_mul, abs_neg]
              _ ≤ |y| * θ := by gcongr
          calc
            ‖entireIntegrand d s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)‖
              ≤ 4 * Real.exp d * Real.exp (-y * α) *
                  Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))) := by
                simpa [s, k] using hstep
            _ ≤ 4 * Real.exp d * Real.exp (|y| * θ) *
                  Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))) := by
                gcongr
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
        simpa [L, mul_assoc, mul_left_comm, mul_comm] using hi
      · simpa using (tendsto_exp_left hσ hk).const_mul (4 * Real.exp d * Real.exp (|y| * θ) * |φ - 0|)
    have hcomb :
        Tendsto (fun n : ℕ => (B n - T n) + Complex.I • R n - Complex.I • L n) atTop
          (nhds ((∫ u : ℝ, entireIntegrand d s (u : ℂ)) -
            (∫ u : ℝ, entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)))) := by
      have h1 := ((hB.sub hT).add (hR.const_smul Complex.I)).sub (hL.const_smul Complex.I)
      simpa using h1
    have hzero :
        Tendsto (fun n : ℕ => (B n - T n) + Complex.I • R n - Complex.I • L n) atTop (nhds 0) := by
      simp only [hrect]
      exact tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique hcomb hzero)
  have hmellin : mellin w s = ∫ u : ℝ, entireIntegrand d s (u : ℂ) :=
    mellin_eq_integral_entireIntegrand d s
  rw [hmellin, hshift]
  calc
    ‖∫ u : ℝ, entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)‖
      ≤ ∫ u : ℝ, ‖entireIntegrand d s ((u : ℂ) + (φ : ℂ) * Complex.I)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (4 * Real.exp d * Real.exp (-θ * |y|)) * h u := by
        refine MeasureTheory.integral_mono hint_top.norm (hh_int.const_mul _) ?_
        intro u
        have hb := norm_entireIntegrand_le (σ := σ) (y := y) hθ0 hθ1 hk u φ hφ_abs.le
        simpa [s, k, h, hyφ, mul_assoc] using hb
    _ = (4 * Real.exp d * Real.exp (-θ * |y|)) * ∫ u : ℝ, h u :=
        MeasureTheory.integral_const_mul _ _
    _ = (4 * Real.exp d * Real.exp (-θ * |y|)) * (Real.Gamma (σ + 2) / k ^ (σ + 2)) := by
        rw [hh_eval]
    _ = 4 * Real.exp d * Real.Gamma (σ + 2) / k ^ (σ + 2) * Real.exp (-θ * |y|) := by
        ring

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t - Real.sin t) t := by
    intro t
    have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      convert (hasDerivAt_const t (1 : ℝ)).sub hsq using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      linarith [Real.sin_le ht.le]
  have h0x := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
  dsimp [g] at h0x
  norm_num at h0x
  linarith

lemma fourteen_le_radial_rate :
    (14 : ℝ) ≤ 20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2) := by
  have hcos : (7 / 8 : ℝ) ≤ Real.cos (1 / 2) := by
    have h := one_sub_sq_div_two_le_cos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hsin : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

private lemma real_Gamma_four_add_le_seven :
    Real.Gamma (4 + 1 / 96 : ℝ) ≤ 7 := by
  have hG2 : Real.Gamma 2 = 1 := by
    have h : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma 3 = 2 := by
    have h : (3 : ℝ) = 2 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), hG2]
    norm_num
  have hG4 : Real.Gamma 4 = 6 := by
    have h : (4 : ℝ) = 3 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), hG3]
    norm_num
  have hG5 : Real.Gamma 5 = 24 := by
    have h : (5 : ℝ) = 4 + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), hG4]
    norm_num
  have hconv := Real.convexOn_Gamma.2
    (show (4 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (5 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 95 / 96 by norm_num) (show (0 : ℝ) ≤ 1 / 96 by norm_num)
    (by norm_num)
  have hcomb : (95 / 96 : ℝ) • (4 : ℝ) + (1 / 96 : ℝ) • (5 : ℝ) = 4 + 1 / 96 := by
    simp only [smul_eq_mul]
    norm_num
  rw [hcomb, smul_eq_mul, smul_eq_mul, hG4, hG5] at hconv
  linarith

lemma mellin_const_le :
    4 * Real.exp 20 * Real.Gamma (4 + 1 / 96) /
      (20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2)) ^ (4 + 1 / 96 : ℝ) ≤ 370000 := by
  set k : ℝ := 20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2)
  have hk14 : (14 : ℝ) ≤ k := fourteen_le_radial_rate
  have hexp1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hexp2 : Real.exp 2 ≤ 37 / 5 := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    have hsq : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 2
    linarith [show (272 / 100 : ℝ) ^ 2 ≤ 37 / 5 by norm_num]
  have hexp20 : Real.exp 20 ≤ (37 / 5 : ℝ) ^ 10 := by
    have h20 : Real.exp 20 = (Real.exp 2) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h20]
    exact pow_le_pow_left₀ (Real.exp_pos 2).le hexp2 10
  have hG : Real.Gamma (4 + 1 / 96) ≤ 7 := real_Gamma_four_add_le_seven
  have hk_pow : (38416 : ℝ) ≤ k ^ (4 + 1 / 96 : ℝ) := by
    have h1 : (14 : ℝ) ^ (4 : ℝ) ≤ (14 : ℝ) ^ (4 + 1 / 96 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (14 : ℝ) ^ (4 + 1 / 96 : ℝ) ≤ k ^ (4 + 1 / 96 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hk14 (by norm_num)
    have h14 : (14 : ℝ) ^ (4 : ℝ) = 38416 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  have hG_nn : 0 ≤ Real.Gamma (4 + 1 / 96) := (Real.Gamma_pos_of_pos (by norm_num)).le
  calc
    4 * Real.exp 20 * Real.Gamma (4 + 1 / 96) / k ^ (4 + 1 / 96 : ℝ)
      ≤ 4 * (37 / 5 : ℝ) ^ 10 * 7 / 38416 := by
        gcongr
    _ ≤ 370000 := by norm_num

lemma zeta_const_le :
    16 * (1 / (1 / 2 : ℝ) + 2 / (1 / 2 : ℝ) ^ 2 + 2 / (1 / 2 : ℝ) ^ 3) +
      2 * Real.pi / (1 / 96 : ℝ) ≤ 1020 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  linarith


end FoldedRay

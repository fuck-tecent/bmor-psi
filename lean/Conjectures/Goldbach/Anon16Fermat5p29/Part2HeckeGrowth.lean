import Conjectures.Goldbach.Anon16Fermat5p29.Part2Euler
import Conjectures.Erdos.Beal55SplitPrimeEstimate.StripGrowth

/- Growth in the half-plane of absolute convergence. -/
noncomputable section
namespace Fermat529.HalfPlane
open Filter NumberField OAI.NumberTheory.Transcendence.Arith
  OAI.NumberTheory.Transcendence.Arith.CFT
open scoped Real Topology Classical

private lemma hecke_norm_le {K : Type} [Field K] [NumberField K] (ψ : Hecke K)
    (hu : ∀ w, ψ.Unramified w)
    {z : ℂ} (hz : 3/2 ≤ z.re) : ‖ψ.L ∅ z‖ ≤ (3 : ℝ)^Module.finrank ℚ K := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hz' : 1 < z.re := by linarith
  have hs : 3/2 ≤ (z.re : ℂ).re := hz
  have hs' : 1 < (z.re : ℂ).re := hz'
  refine le_trans ?_ (Beal55Split.norm_dedekindZeta_le_three_pow K hs)
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K hs']
  refine le_of_tendsto_of_tendsto' ((continuous_norm.tendsto _).comp (ψ.L_empty_hasProd hz'))
    ((continuous_norm.tendsto _).comp ((1 : Hecke K).L_empty_hasProd hs')) fun S => ?_
  dsimp only [Function.comp_apply]
  rw [norm_prod,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  have hp : (1:ℝ) < v.asIdeal.absNorm := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hlt : 0 < 1 - (v.asIdeal.absNorm:ℝ)^(-z.re) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  have he : (1 : Hecke K).eulerDen v z.re = ↑(1 - (v.asIdeal.absNorm:ℝ)^(-z.re)) := by
    rw [Hecke.eulerDen,Hecke.euler_one,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_cpow (by linarith : 0 ≤ (v.asIdeal.absNorm:ℝ)),Complex.ofReal_natCast,
      Complex.ofReal_neg]
    change 1 - 1 * _ = _
    rw [one_mul]
  rw [norm_inv,norm_inv,he,Complex.norm_of_nonneg hlt.le]
  apply inv_anti₀ hlt
  unfold Hecke.eulerDen
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_one]
  exact sub_le_sub_left (ψ.norm_euler_term v (hu v) z).le _

private lemma gamma_edge {z w : ℂ} (hz : 3/2 ≤ z.re) (ha : 1/2 ≤ w.re) (hb : w.re ≤ z.re) :
    ‖Complex.Gamma w‖ ≤ 3 * Real.exp (2 * ‖z‖ ^ (3/2:ℝ)) := by
  have hx : 1 < z.re := by linarith
  have hx' := zero_lt_one.trans hx
  have hd := Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds hx')
  have hg := Real.Gamma_pos_of_pos hx'
  have h := Real.convexOn_log_Gamma.slope_le_deriv (x := 1) (y := z.re)
    (by norm_num : (1:ℝ) ∈ Set.Ioi 0) hx' hx (hd.log hg.ne')
  have ht := (h.trans (psi_le hx')).trans (Real.log_le_rpow_div hx'.le (by norm_num : (0:ℝ) < 1/2))
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,Real.Gamma_one,Real.log_one,
    sub_zero,div_le_iff₀ (by linarith)] at ht
  have hu : Real.Gamma z.re ≤ Real.exp (2 * ‖z‖ ^ (3/2:ℝ)) := by
    rw [← Real.log_le_iff_le_exp hg]
    refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx'.le (Complex.re_le_norm z) (by norm_num : (0:ℝ) ≤ 3/2))
      (by norm_num : (0:ℝ) ≤ 2)))
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add hx',Real.rpow_one]
    linarith [Real.rpow_nonneg hx'.le (1/2)]
  have hl : Real.Gamma (1/2) ≤ 2 := by
    rw [Real.Gamma_one_half_eq,Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  refine (Beal55Split.norm_Gamma_le_on_strip (by norm_num : (0:ℝ) < 1/2)
    (by linarith : 1/2 ≤ z.re) ha hb).trans ?_
  linarith [Real.one_le_exp (by positivity : (0:ℝ) ≤ 2 * ‖z‖ ^ (3/2:ℝ))]

private lemma gamma_factor_edge {K : Type} [Field K] [NumberField K] (ψ : Hecke K)
    (hp : ∀ w, ψ.parityBit w = 0) (w : InfinitePlace K) {z : ℂ} (hz : 3/2 ≤ z.re) :
    ‖ψ.gammaFactor w z‖ ≤ 3 * Real.exp (2 * ‖z‖ ^ (3/2:ℝ)) := by
  unfold Hecke.gammaFactor
  split
  · rw [hp,Nat.cast_zero,add_zero,Complex.Gammaℝ_def,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_))
    · exact gamma_edge hz (by rw [Complex.div_ofNat_re]; linarith)
        (by rw [Complex.div_ofNat_re]; linarith)
    · rw [Complex.div_ofNat_re,Complex.neg_re]
      linarith
  · have he : (π : ℂ) * Complex.Gammaℂ z =
        (((2*π:ℝ):ℂ)^(1-z)) * Complex.Gamma z := by
      rw [Complex.Gammaℂ_def,sub_eq_add_neg,Complex.cpow_add _ _
        (Complex.ofReal_ne_zero.mpr (by positivity)),Complex.cpow_one]
      push_cast
      ring
    rw [he,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 2*π)]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_))
      (gamma_edge hz (by linarith) le_rfl)
    rw [Complex.sub_re,Complex.one_re]
    linarith

theorem edge (K : Type) [Field K] [NumberField K] (ψ : Hecke K)
    (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0) :
    ∃ C > (0:ℝ), ∀ z : ℂ, 3/2 ≤ z.re →
      ‖Thesis.Z ψ.standard ψ z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ (3/2 : ℝ))) := by
  let m : ℕ := Fintype.card (InfinitePlace K)
  let n : ℕ := Module.finrank ℚ K
  refine ⟨3 * m + 3 * n + 1,by positivity,fun z hz => ?_⟩
  have hn := ψ.invArch_ne (s:=z) (by linarith)
  have he : Thesis.Z ψ.standard ψ z = (∏ w, ψ.gammaFactor w z) * ψ.L ∅ z := by
    rw [ψ.L_eq_arch_mul_Z hn, Hecke.invArch,Finset.prod_inv_distrib,
      mul_inv_cancel_left₀ (Finset.prod_ne_zero_iff.mpr
        (fun w _ => ψ.gammaFactor_ne w (by linarith : 0 < z.re)))]
  rw [he,norm_mul,norm_prod]
  let u := ‖z‖ ^ (3/2 : ℝ)
  have hu' : 0 ≤ u := by unfold u; positivity
  have hg : (∏ w, ‖ψ.gammaFactor w z‖) ≤ (3 * Real.exp (2 * u)) ^ m := by
    simpa only [Finset.prod_const,Finset.card_univ] using
      (Finset.prod_le_prod₀ (s:=Finset.univ) (fun w _ => norm_nonneg _)
        (fun w _ => gamma_factor_edge ψ hp w hz))
  apply le_trans (mul_le_mul hg (hecke_norm_le ψ hu hz) (norm_nonneg _) (by positivity))
  have h3 : (3:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  apply le_trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2*u)).le) m)
    (pow_le_pow_left₀ (by norm_num) h3 n) (by positivity) (by positivity))
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  change _ ≤ _ * (1 + u)
  nlinarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]

end Fermat529.HalfPlane
end

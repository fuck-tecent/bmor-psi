import Conjectures.Goldbach.Anon16Fermat5p29.Part2CompletedFE

/- Adapted from sariabell's Beal55SplitPrimeEstimate.StripGrowth. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open scoped Classical BigOperators Real
namespace Fermat529.HalfPlane
namespace Completed
variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

lemma denom_eq_periodic (a : Idele K) (ha_mc : Idele.moduleCharacter a = Real.exp 1) (ha : ψ a = 1) (w : ℂ) :
    Tate.denom ψ a w = (1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w)) := by
  have hdelta : ∀ u : ℂ, Tate.delta ψ a u = 1 - Complex.exp (-u) := by
    intro u
    rw [Tate.delta, Hecke.zetaTwist_apply, map_inv, ha, inv_one, map_inv, ha_mc]
    change 1 - (1 : ℂ) * (((Real.exp 1)⁻¹ : ℝ) : ℂ) ^ u = 1 - Complex.exp (-u)
    rw [one_mul, ← Real.exp_neg, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp; exact Real.pi_pos.le), neg_one_mul]
  rw [Tate.denom, hdelta w, hdelta (w - 1), show -(w - 1) = 1 - w by ring]

lemma denom_mul_reg_eq (a : Idele K) (ha_ne : Idele.moduleCharacter a ≠ 1) (w : ℂ) :
    Tate.denom ψ a w * reg ψ w =
      poly ψ w * Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ w := by
  have hpair := ψ.test_standard.zetaPair
  have hL : Differentiable ℂ (fun s => Tate.denom ψ a s * reg ψ s) := fun s =>
    (Tate.denom_analytic ψ a s).differentiableAt.mul (reg_entire ψ s)
  have hR : Differentiable ℂ (fun s => poly ψ s *
      Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ s) := fun s =>
    (poly_entire ψ s).mul (hpair.center_analytic ψ a s).differentiableAt
  have heq := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
    (fun s _ => hL.analyticAt s) (fun s _ => hR.analyticAt s) (by
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
      have hne1 : s ≠ 1 := by rintro rfl; norm_num at hs
      have hne0 : s ≠ 0 := by rintro rfl; norm_num at hs
      have hZs : Thesis.Z ψ.standard ψ s =
          Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ s / Tate.denom ψ a s := by
        have h1 := hpair.completed_eq ψ hs
        have h2 := hpair.left.raw_eq ψ ha_ne hs
        rw [Thesis.Z, h1, ← h2, Tate.raw, Pi.div_apply]
      have hdn : Tate.denom ψ a s ≠ 0 := Tate.denom_ne ψ ha_ne hs
      rw [reg_eq ψ s (fun _ => ⟨hne0,hne1⟩), hZs]
      field_simp)
  exact congrFun heq w

lemma norm_Tate_zeta_of_pair {F G : Idele K → ℂ} (hp : Tate.Pair F G 0 0)
    (hF : Tate.Regular F) (hG : Tate.Regular G) :
    ∃ M > 0, ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖Tate.zeta F ψ w‖ ≤ M := by
  have hint_hi : Integrable (Tate.twist F ψ (3 / 2 : ℂ)) (Idele.classSlice K) :=
    hp.center_integrable ψ hF hG (3 / 2 : ℂ)
  have hint_lo : Integrable (Tate.twist F ψ (-1 / 2 : ℂ)) (Idele.classSlice K) :=
    hp.center_integrable ψ hF hG (-1 / 2 : ℂ)
  let M : ℝ := (∫ t, ‖Tate.twist F ψ (3 / 2 : ℂ) t‖ ∂Idele.classSlice K) +
    (∫ t, ‖Tate.twist F ψ (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K) + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∫ t, ‖Tate.twist F ψ (3 / 2 : ℂ) t‖ ∂Idele.classSlice K :=
      integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ t, ‖Tate.twist F ψ (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K :=
      integral_nonneg fun _ => norm_nonneg _
    dsimp only [M]; linarith
  refine ⟨M, hM_pos, fun w hw1 hw2 => ?_⟩
  unfold Tate.zeta
  calc
    ‖∫ t, Tate.twist F ψ w t ∂Idele.classSlice K‖
      ≤ ∫ t, ‖Tate.twist F ψ w t‖ ∂Idele.classSlice K :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (‖Tate.twist F ψ (3 / 2 : ℂ) t‖ + ‖Tate.twist F ψ (-1 / 2 : ℂ) t‖)
          ∂Idele.classSlice K := by
        refine integral_mono (hp.center_integrable ψ hF hG w).norm (hint_hi.norm.add hint_lo.norm) fun t => ?_
        simp only [Tate.twist, norm_mul, Hecke.norm_zetaTwist, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hmt := Idele.moduleCharacter_pos t
        have hre_hi : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
        have hre_lo : ((-1 / 2 : ℂ)).re = -1 / 2 := by norm_num
        rw [hre_hi, hre_lo]
        rcases le_total 1 (Idele.moduleCharacter t) with hge | hle
        · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hge hw2) (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge hmt hle hw1)
    _ = (∫ t, ‖Tate.twist F ψ (3 / 2 : ℂ) t‖ ∂Idele.classSlice K) +
        (∫ t, ‖Tate.twist F ψ (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K) :=
        integral_add hint_hi.norm hint_lo.norm
    _ ≤ M := by dsimp only [M]; linarith

lemma strip : ∃ M > (0:ℝ), ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖reg ψ z‖ ≤ M * (‖z‖ + 12) ^ 2 := by
  obtain ⟨a, ha_mc, ha⟩ := Tate.exists_exp ψ 1
  have ha_ne : Idele.moduleCharacter a ≠ 1 := by
    rw [ha_mc]; exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  have hpair := ψ.test_standard.zetaPair
  obtain ⟨u, v, hp⟩ := hpair.pair
  obtain ⟨M, hM, hbd⟩ := norm_Tate_zeta_of_pair ψ (hp.centered a)
    (hpair.left.centered a) (hpair.right.centered a⁻¹)
  let c₀ : ℝ := (1 - Real.exp (-1 / 2)) ^ 2
  have hc₀_pos : 0 < c₀ := by
    have : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  refine ⟨M/c₀, by positivity, fun z hz1 hz2 => ?_⟩
  let k : ℤ := ⌊z.im / (2 * Real.pi) + 1 / 2⌋
  have hk_le : (2 * k - 1 : ℝ) * Real.pi ≤ z.im := by
    have hfl : (k : ℝ) ≤ z.im / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := mul_le_mul_of_nonneg_right hfl h2pi.le
    field_simp [Real.pi_ne_zero] at h1
    linarith
  have hk_ge : z.im ≤ (2 * k + 1 : ℝ) * Real.pi := by
    have hfl : z.im / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := mul_lt_mul_of_pos_right hfl h2pi
    field_simp [Real.pi_ne_zero] at h1
    linarith
  let U : Set ℂ := Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ Icc ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)
  have hU_bdd : Bornology.IsBounded U := (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  have hU_closed : IsClosed U := isClosed_Icc.reProdIm isClosed_Icc
  have hzU : z ∈ closure U := by
    rw [hU_closed.closure_eq]
    exact ⟨⟨hz1, hz2⟩, ⟨hk_le, hk_ge⟩⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd (reg_entire ψ).diffContOnCl (fun w hw => ?_) hzU
  have hwU : w ∈ U := by
    have := frontier_subset_closure hw
    rwa [hU_closed.closure_eq] at this
  have hw_edge : w.re = -1 / 2 ∨ w.re = 3 / 2 ∨
      w.im = (2 * k - 1 : ℝ) * Real.pi ∨ w.im = (2 * k + 1 : ℝ) * Real.pi := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hopen : IsOpen (Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ
        Ioo ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hsub : (Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ) ×ℂ
        Ioo ((2 * k - 1 : ℝ) * Real.pi) ((2 * k + 1 : ℝ) * Real.pi)) ⊆ U :=
      fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    have hw_int : w ∈ interior U := interior_maximal hsub hopen ⟨
      ⟨lt_of_le_of_ne hwU.1.1 (Ne.symm h1), lt_of_le_of_ne hwU.1.2 h2⟩,
      ⟨lt_of_le_of_ne hwU.2.1 (Ne.symm h3), lt_of_le_of_ne hwU.2.2 h4⟩⟩
    exact hw.2 hw_int

  have hdn_ge : c₀ ≤ ‖Tate.denom ψ a w‖ := by
    rw [denom_eq_periodic ψ a ha_mc ha]
    exact Beal55Split.norm_periodic_denom_edge_ge k w hw_edge
  have hwim : |w.im| ≤ |z.im| + 2 * Real.pi := by
    have hdiff : |w.im - z.im| ≤ 2 * Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hwU.2.1, hwU.2.2]
    linarith [abs_sub_abs_le_abs_sub w.im z.im]
  have hwn : ‖w‖ + 1 ≤ ‖z‖ + 12 := by
    have hwr : |w.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hwU.1.1, hwU.1.2]
    linarith [Complex.norm_le_abs_re_add_abs_im w,Complex.abs_im_le_norm z, Real.pi_lt_four]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
  calc
    ‖reg ψ w‖ * c₀ ≤ ‖Tate.denom ψ a w‖ * ‖reg ψ w‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hdn_ge (norm_nonneg _)
    _ = ‖poly ψ w‖ * ‖Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ w‖ := by
      rw [← norm_mul, denom_mul_reg_eq ψ a ha_ne,norm_mul]
    _ ≤ M * (‖z‖ + 12)^2 := by
      rw [mul_comm]
      exact mul_le_mul (hbd w hwU.1.1 hwU.1.2)
        ((poly_norm ψ w).trans (pow_le_pow_left₀ (by positivity) hwn 2))
        (norm_nonneg _) hM.le

end Completed
end Fermat529.HalfPlane
end

import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Base

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace YuAlmostEqual

def integralModel (L R : ℕ) (β : ℝ) : ℂ :=
  ∫ y in (L:ℝ)..(R:ℝ), wave (y*β)

theorem norm_integralModel_le {L R : ℕ} (hLR : L ≤ R) (β : ℝ) :
    ‖integralModel L R β‖ ≤ ((R-L : ℕ) : ℝ) := by
  unfold integralModel
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ => wave (y*β)) (a := (L:ℝ)) (b := (R:ℝ)) (C := 1)
    (fun x _ => le_of_eq (norm_wave _))
  rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hLR)), ← Nat.cast_sub hLR] at h

theorem norm_integralModel_le_inv (L R : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    ‖integralModel L R β‖ ≤ 1/|β| := by
  let c : ℂ := ((2*Real.pi*β:ℝ):ℂ)*Complex.I
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hc : c ≠ 0 := by
    dsimp [c]
    have ht : (2*Real.pi*β : ℝ) ≠ 0 := mul_ne_zero (by positivity) hβ
    exact mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero
  have hw (y : ℝ) : wave (y*β) = Complex.exp (c*(y:ℂ)) := by
    unfold wave c
    apply congrArg Complex.exp
    push_cast
    ring
  unfold integralModel
  rw [intervalIntegral.integral_congr (fun y _ => hw y), integral_exp_mul_complex hc]
  rw [← hw, ← hw, norm_div]
  have hnorm : ‖c‖ = 2*Real.pi*|β| := by
    simp [c, norm_mul, abs_mul, abs_of_pos Real.pi_pos]
  have htop : ‖wave ((R:ℝ)*β) - wave ((L:ℝ)*β)‖ ≤ 2 := by
    simpa [norm_wave, one_add_one_eq_two] using norm_sub_le (wave ((R:ℝ)*β)) (wave ((L:ℝ)*β))
  rw [hnorm]
  refine (div_le_div_of_nonneg_right htop (by positivity)).trans ?_
  apply (div_le_div_iff₀ (by positivity : 0 < 2*Real.pi*|β|) (abs_pos.mpr hβ)).2
  nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith) (abs_nonneg β)]

private theorem norm_wave_sub_le (x y : ℝ) : ‖wave x - wave y‖ ≤ 2*Real.pi*|x-y| := by
  rw [show wave x - wave y = wave y * (wave (x-y) - 1) by
    rw [mul_sub, ← wave_add, show y+(x-y) = x by ring, mul_one]]
  rw [norm_mul, norm_wave, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y))
  simpa [wave, mul_comm Complex.I, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h

theorem norm_model_sub_integral {L R : ℕ} (hLR : L ≤ R) (β : ℝ) :
    ‖modelSum L R β - integralModel L R β‖ ≤
      2*Real.pi*|β| * ((R-L : ℕ):ℝ) := by
  induction R, hLR using Nat.le_induction with
  | base => simp [modelSum, integralModel]
  | succ R hLR ih =>
    have hnext : insert (R+1) (Ioc L R) = Ioc L (R+1) := insert_Ioc_right_eq_Ioc_succ hLR
    have hs : modelSum L (R+1) β = modelSum L R β + wave (((R+1 : ℕ):ℝ)*β) := by
      simp [modelSum, ← hnext, sum_insert, add_comm]
    have hcont : Continuous (fun t : ℝ => wave (t*β)) := continuous_wave.comp (by fun_prop)
    have hᵢ : integralModel L (R+1) β = integralModel L R β + integralModel R (R+1) β := by
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hstep : ‖wave (((R+1:ℕ):ℝ)*β) - integralModel R (R+1) β‖ ≤ 2*Real.pi*|β| := by
      let x : ℝ := ((R+1:ℕ):ℝ)
      have hconst : (∫ _ in (R:ℝ)..x, wave (x*β)) = wave (x*β) := by simp [x]
      rw [show ((R+1:ℕ):ℝ) = x from rfl, ← hconst]
      unfold integralModel
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
      have he : (R:ℝ) ≤ x := by
        dsimp [x]
        push_cast
        linarith
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (R:ℝ)) (b := x) (C := 2*Real.pi*|β|)
        (f := fun y => wave (x*β) - wave (y*β)) (by
          intro y hy
          rw [Set.uIoc_of_le he] at hy
          have hy₁ := hy.1
          have hy₂ := hy.2
          have hdist : 0 ≤ x - y ∧ x-y ≤ 1 := ⟨by linarith, by dsimp [x]; push_cast; linarith⟩
          apply (norm_wave_sub_le _ _).trans
          rw [← sub_mul, abs_mul, abs_of_nonneg hdist.1]
          calc
            _ ≤ (2*Real.pi)*(1*|β|) := by gcongr; exact hdist.2
            _ = _ := by ring)
      simpa [x] using h
    rw [hs, hᵢ, show modelSum L R β + wave (((R+1:ℕ):ℝ)*β)
        - (integralModel L R β + integralModel R (R+1) β) =
      (modelSum L R β - integralModel L R β) +
        (wave (((R+1:ℕ):ℝ)*β) - integralModel R (R+1) β) by ring]
    refine (norm_add_le _ _).trans ((add_le_add ih hstep).trans_eq ?_)
    rw [show R+1-L = R-L+1 by omega, Nat.cast_add, Nat.cast_one]
    ring

theorem norm_ramanujanFactor_le (q : ℕ) :
    ‖ramanujanFactor q‖ ≤ 1/(q.totient : ℝ) := by
  have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  simp only [ramanujanFactor, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hμ (by positivity)

theorem norm_ramanujanFactor_le_one {q : ℕ} (hq : 1 ≤ q) : ‖ramanujanFactor q‖ ≤ 1 := by
  have h : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  exact (norm_ramanujanFactor_le q).trans ((div_le_one (by positivity)).2 h)

theorem norm_modelSum_le (L R : ℕ) (x : ℝ) : ‖modelSum L R x‖ ≤ ((R-L:ℕ):ℝ) := by
  unfold modelSum
  apply (norm_sum_le _ _).trans
  simp [norm_wave]

def majorModelTerm (k P N U q a : ℕ) (β : ℝ) : ℂ :=
  (ramanujanFactor q * modelSum (N-U) (N+U) β)^2 *
    polynomialSum k P (ratCenter q a + β) * wave (-(2*(N:ℝ))*(ratCenter q a+β))

theorem norm_polynomialSum_le (k P : ℕ) (α : ℝ) : ‖polynomialSum k P α‖ ≤ P := by
  unfold polynomialSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_wave, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_filter_le _ _).trans (by simp)

private theorem norm_quadratic_swap {s m t w : ℂ} {u p E : ℝ}
    (hs : ‖s‖ ≤ 2*u) (hm : ‖m‖ ≤ 2*u) (he : ‖s-m‖ ≤ E)
    (ht : ‖t‖ ≤ p) (hw : ‖w‖ = 1) :
    ‖s^2*t*w - m^2*t*w‖ ≤ 4*u*p*E := by
  rw [show s^2*t*w - m^2*t*w = (s-m)*(s+m)*t*w by ring]
  simp only [norm_mul, hw, mul_one]
  have hsm : ‖s+m‖ ≤ 4*u := (norm_add_le _ _).trans (by linarith)
  have hE : 0 ≤ E := (norm_nonneg _).trans he
  have hu : 0 ≤ 4*u := (norm_nonneg _).trans hsm
  calc
    _ ≤ E*(4*u)*p := by gcongr
    _ = _ := by ring

theorem major_error {N U Q k P : ℕ} {Δ E : ℝ} (hU : U ≤ N) (hΔ : 0 < Δ)
    (hN : 1 ≤ Real.log (N:ℝ)) (hE : 0 ≤ E)
    (hpoint : ∀ qa ∈ arcReps Q, ∀ β : ℝ, |β| ≤ Δ →
      ‖primeSum (N-U) (N+U) (ratCenter qa.1 qa.2+β) -
        ramanujanFactor qa.1 * modelSum (N-U) (N+U) β / (Real.log (N:ℝ):ℂ)‖ ≤ E) :
    ‖(∑ qa ∈ arcReps Q, ∫ β in (-Δ)..Δ, integrand k P N U (ratCenter qa.1 qa.2+β)) -
      (∑ qa ∈ arcReps Q, ∫ β in (-Δ)..Δ, majorModelTerm k P N U qa.1 qa.2 β) /
        (Real.log (N:ℝ):ℂ)^2‖ ≤
      8 * (U:ℝ) * P * Δ * (Q:ℝ)^2 * E := by
  let l : ℂ := (Real.log (N:ℝ):ℂ)
  have hl : ‖l‖ = Real.log (N:ℝ) := by
    change ‖(Real.log (N:ℝ):ℂ)‖ = Real.log (N:ℝ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hlen : ((N+U-(N-U):ℕ):ℝ) = 2*(U:ℝ) := by
    exact_mod_cast (show N+U-(N-U)=2*U by omega)
  have hcont (q a : ℕ) : Continuous (majorModelTerm k P N U q a) := by
    unfold majorModelTerm
    exact (((continuous_const.mul (continuous_modelSum _ _)).pow 2).mul
      ((continuous_polynomialSum _ _).comp (by fun_prop))).mul
      (continuous_wave.comp (by fun_prop))
  change ‖_ - _ / l^2‖ ≤ _
  rw [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have heach : ∀ qa ∈ arcReps Q,
      ‖(∫ β in (-Δ)..Δ, integrand k P N U (ratCenter qa.1 qa.2+β)) -
        (∫ β in (-Δ)..Δ, majorModelTerm k P N U qa.1 qa.2 β) * (l^2)⁻¹‖ ≤
        8 * (U:ℝ) * P * Δ * E := by
    intro qa hqa
    have hf : Continuous (fun β => integrand k P N U (ratCenter qa.1 qa.2+β)) :=
      (continuous_integrand k P N U).comp (continuous_const.add continuous_id)
    have hg : Continuous (fun β => majorModelTerm k P N U qa.1 qa.2 β * (l^2)⁻¹) :=
      (hcont qa.1 qa.2).mul continuous_const
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -Δ) (b := Δ) (C := 4*(U:ℝ)*P*E)
      (f := fun β => integrand k P N U (ratCenter qa.1 qa.2+β) -
        majorModelTerm k P N U qa.1 qa.2 β * (l^2)⁻¹) (by
          intro β hβ
          rw [Set.uIoc_of_le (by linarith : -Δ ≤ Δ)] at hβ
          let x := ratCenter qa.1 qa.2+β
          let s := primeSum (N-U) (N+U) x
          let m := ramanujanFactor qa.1 * modelSum (N-U) (N+U) β / l
          have he : ‖s-m‖ ≤ E := hpoint qa hqa β (abs_le.mpr ⟨hβ.1.le, hβ.2⟩)
          have hs : ‖s‖ ≤ 2*(U:ℝ) := (norm_primeSum_le _ _ _).trans_eq hlen
          have hm : ‖m‖ ≤ 2*(U:ℝ) := by
            have hc := norm_ramanujanFactor_le_one (mem_arcReps.mp hqa).1
            have hv := (norm_modelSum_le (N-U) (N+U) β).trans_eq hlen
            dsimp only [m]
            rw [norm_div, norm_mul, hl]
            apply (div_le_iff₀ (by linarith : 0 < Real.log (N:ℝ))).2
            calc
              _ ≤ 1 * (2*(U:ℝ)) := mul_le_mul hc hv (norm_nonneg _) zero_le_one
              _ ≤ 2*(U:ℝ)*Real.log (N:ℝ) := by nlinarith
          have hmodel : majorModelTerm k P N U qa.1 qa.2 β * (l^2)⁻¹ =
              m^2 * polynomialSum k P x * wave (-(2*(N:ℝ))*x) := by
            unfold majorModelTerm
            dsimp only [m, x]
            rw [div_eq_mul_inv, ← inv_pow]
            ring
          rw [hmodel]
          exact norm_quadratic_swap hs hm he (norm_polynomialSum_le k P x) (norm_wave _))
    rw [show Δ - -Δ = 2*Δ by ring, abs_of_pos (by positivity : 0 < 2*Δ)] at hh
    exact hh.trans_eq (by ring)
  refine (sum_le_sum heach).trans ?_
  simp only [sum_const, nsmul_eq_mul]
  have hcard : ((arcReps Q).card:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast arcReps_card_le Q
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

end YuAlmostEqual

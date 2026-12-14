import Conjectures.Goldbach.Ogp12SieveShift.SsAKernel

-- Portions adapted from Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.BorelCaratheodoryPerron.
namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped BigOperators Classical Topology
open Complex MeasureTheory Metric Set
noncomputable section


-- Also from the companion AnalyticContinuationL module.
theorem summable_rpow_neg_succ {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have h2 := h1.comp_injective Nat.succ_injective
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

def perronMean (D : ℂ → ℂ) (X0 T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, D (2 + (t : ℂ) * Complex.I) *
      ((X0 : ℂ) ^ (2 + (t : ℂ) * Complex.I)) / (2 + (t : ℂ) * Complex.I)

theorem perronMean_hasSum {D : ℂ → ℂ} {a : ℕ → ℂ} {X0 T : ℝ}
    (hX0_pos : 0 < X0)
    (hdCoeff_bd : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 4 * Real.log (n : ℝ))
    (hSeries : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ D s = LSeries a s) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * perronIntegral (X0 / (n : ℝ)) 2 T)
      (perronMean D X0 T) := by
  let σ0 : ℝ := 2
  have hS32 : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_rpow_neg_succ (by norm_num)
  -- Apply intervalIntegral.hasSum_integral_of_dominated_convergence!
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else a n * (((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
      ((σ0 : ℂ) + (t : ℂ) * Complex.I)
  let bnd : ℕ → ℝ → ℝ := fun n _ =>
    if n = 0 then 0 else 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / 2
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc (-T) T)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; exact aestronglyMeasurable_const
    · have hpos : (0 : ℝ) < X0 / (n : ℝ) := div_pos hX0_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hcont : Continuous (F n) := by
        simp only [F, hn, ↓reduceIte]
        have h1 : Continuous (fun t : ℝ => ((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) :=
          (Differentiable.continuous (fun w => ((hasDerivAt_id w).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).differentiableAt)).comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        have h2 : Continuous (fun t : ℝ => (σ0 : ℂ) + (t : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (continuous_const.mul h1).div h2 fun t h0 => by
          have := congrArg Complex.re h0; simp [σ0] at this
      exact hcont.aestronglyMeasurable
  have hF_bd : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T → ‖F n t‖ ≤ bnd n t := by
    intro n
    refine ae_of_all _ fun t _ => ?_
    by_cases hn : n = 0
    · subst hn; simp [F, bnd]
    · simp only [F, bnd, hn, ↓reduceIte, norm_div, norm_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hpos : (0 : ℝ) < X0 / (n : ℝ) := div_pos hX0_pos hn_pos
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have hre : ((σ0 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp [σ0]
      rw [hre, Real.rpow_two]
      have hden : (2 : ℝ) ≤ ‖(σ0 : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm ((σ0 : ℂ) + (t : ℂ) * Complex.I)
        simpa [σ0] using this
      have hnum := mul_le_mul_of_nonneg_right (hdCoeff_bd n (Nat.pos_of_ne_zero hn)) (sq_nonneg (X0 / (n : ℝ)))
      exact div_le_div₀ (by positivity) hnum (by norm_num) hden
  have hbnd_sum : Summable (fun n : ℕ => bnd n 0) := by
    have hdom : Summable (fun n : ℕ => (4 * X0 ^ 2) * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      hS32.mul_left _
    have hshift : Summable (fun n : ℕ => bnd (n + 1) 0) := by
      refine Summable.of_nonneg_of_le (fun n => by
        simp only [bnd, Nat.succ_ne_zero, ↓reduceIte]
        have : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
        positivity) (fun n => ?_) hdom
      simp only [bnd, Nat.succ_ne_zero, ↓reduceIte]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      -- log (n + 1) ≤ 2 * (n + 1)^(1/2)
      have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn1 (1 / 2))
        have h2 : Real.log (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) = (1 / 2) * Real.log ((n : ℝ) + 1) :=
          Real.log_rpow hn1 (1 / 2)
        push_cast; linarith
      have hpow_eq : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hn1]; norm_num
      calc 4 * Real.log ((n + 1 : ℕ) : ℝ) * (X0 / ((n + 1 : ℕ) : ℝ)) ^ 2 / 2
          = 2 * X0 ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ^ 2) := by
              have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
              rw [hcast]; field_simp [hn1.ne']; ring
        _ ≤ 2 * X0 ^ 2 * ((2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le (by positivity)) (by positivity)
        _ = 4 * X0 ^ 2 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
        _ = (4 * X0 ^ 2) * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [hpow_eq]
    exact (summable_nat_add_iff 1).mp hshift
  have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-T) T →
      HasSum (fun n => F n t)
        (D ((σ0 : ℂ) + (t : ℂ) * Complex.I) *
          ((X0 : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) / ((σ0 : ℂ) + (t : ℂ) * Complex.I)) := by
    refine ae_of_all _ fun t _ => ?_
    set s : ℂ := (σ0 : ℂ) + (t : ℂ) * Complex.I
    have hs1 : 1 < s.re := by simp [s, σ0]
    rw [(hSeries s hs1).2]
    have hhs := ((hSeries s hs1).1).hasSum
    have hmul := (hhs.mul_right ((X0 : ℂ) ^ s)).div_const s
    refine hmul.congr_fun fun n => ?_
    cases n with
    | zero => simp [F, LSeries.term]
    | succ k =>
      simp only [F, LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hcp_div : (((X0 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ s) =
          ((X0 : ℂ) ^ s) / (((k + 1 : ℕ) : ℂ) ^ s) := by
        rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hX0_pos.le hk_pos.le,
          Complex.ofReal_natCast]
      rw [hcp_div]; ring
  have hdom_sum := intervalIntegral.hasSum_integral_of_dominated_convergence
    bnd hF_meas hF_bd (ae_of_all _ fun _ _ => hbnd_sum)
    (intervalIntegrable_const (c := ∑' n : ℕ, bnd n 0)) hlim
  have hsc := hdom_sum.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  refine hsc.congr_fun fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [F]
  · simp only [F, hn, ↓reduceIte, perronIntegral]
    rw [show (fun t : ℝ => a n * (((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
          ((σ0 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => a n * ((((X0 / (n : ℝ) : ℝ) : ℂ) ^ ((σ0 : ℂ) + (t : ℂ) * Complex.I)) /
          ((σ0 : ℂ) + (t : ℂ) * Complex.I)) by ext t; ring,
      intervalIntegral.integral_const_mul]
    ring

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

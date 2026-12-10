import Mathlib

/-!
Step 0 of the soft route: Mellin inversion for a compactly supported C^4 test function,
with decay bounds uniform in the scale X.
-/

namespace DISoft

open MeasureTheory Complex Set Filter Topology

/-- The Mellin-type transform used in Step 0: Phi(w) = int_0^infty phi(X u) u^(-w-1) du. -/
noncomputable def Phi (X : ℝ) (φ : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0:ℝ), (φ (X * u) : ℂ) * (u : ℂ) ^ (-w - 1)

/-- The rescaled test function, complex valued. -/
noncomputable def psiC (X : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℂ := (φ (X * u) : ℂ)

lemma Phi_eq_mellin (X : ℝ) (φ : ℝ → ℝ) (w : ℂ) :
    Phi X φ w = mellin (psiC X φ) (-w) := by
  unfold Phi mellin psiC
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  rw [smul_eq_mul, mul_comm]

/-- The truncated integrals appearing in the integrations by parts. -/
noncomputable def Jint (ψ : ℝ → ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  ∫ u in (1/4:ℝ)..4, ((iteratedDeriv k ψ u : ℝ) : ℂ) * (u : ℂ) ^ ((k : ℂ) - w - 1)

lemma Jint_step (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 4 ψ) (k : ℕ) (hk : k < 4)
    (h14 : iteratedDeriv k ψ (1/4) = 0) (h4 : iteratedDeriv k ψ 4 = 0)
    (w : ℂ) (hw : w ≠ (k : ℂ)) :
    Jint ψ k w * (w - k) = Jint ψ (k + 1) w := by
  set r : ℂ := (k : ℂ) - w - 1 with hr
  have hr1 : r + 1 ≠ 0 := by
    rw [hr]; intro h; apply hw; linear_combination -h
  have hrm : r ≠ -1 := by
    intro h; apply hr1; rw [h]; ring
  have hpos : ∀ x ∈ uIcc (1/4:ℝ) 4, 0 < x := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    linarith [hx.1]
  have hdiff := hψ.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hcont : Continuous (iteratedDeriv (k + 1) ψ) :=
    hψ.continuous_iteratedDeriv (k + 1) (by exact_mod_cast (Nat.succ_le_of_lt hk))
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (1/4:ℝ)) (b := 4)
    (u := fun x => ((iteratedDeriv k ψ x : ℝ) : ℂ))
    (u' := fun x => ((iteratedDeriv (k + 1) ψ x : ℝ) : ℂ))
    (v := fun y : ℝ => (y : ℂ) ^ (r + 1) / (r + 1))
    (v' := fun x : ℝ => (x : ℂ) ^ r)
    (fun x _ => by
      have h1 := (hdiff x).hasDerivAt
      rw [← iteratedDeriv_succ] at h1
      exact h1.ofReal_comp)
    (fun x hx => hasDerivAt_ofReal_cpow_const' (hpos x hx).ne' hrm)
    ((continuous_ofReal.comp hcont).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (fun x hx =>
      (continuousAt_ofReal_cpow_const x r (Or.inr (hpos x hx).ne')).continuousWithinAt))
  simp only [h14, h4, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at key
  have hJ : Jint ψ k w = -((Jint ψ (k + 1) w) / (r + 1)) := by
    unfold Jint
    rw [key, ← intervalIntegral.integral_div]
    have he : r + 1 = (((k + 1 : ℕ) : ℂ) - w - 1) := by rw [hr]; push_cast; ring
    congr 1
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [← he, mul_div_assoc]
  rw [hJ]
  have : w - (k : ℂ) = -(r + 1) := by rw [hr]; ring
  rw [this, neg_mul_neg, div_mul_cancel₀ _ hr1]

lemma Jint_bound (ψ : ℝ → ℝ) (k : ℕ) (hk : k ≤ 4) (hψk : ∀ u, |iteratedDeriv k ψ u| ≤ 1)
    (A : ℝ) (w : ℂ) (hw : |w.re| ≤ A) :
    ‖Jint ψ k w‖ ≤ 4 * Real.exp (Real.log 4 * (A + 4)) := by
  set M := Real.exp (Real.log 4 * (A + 4)) with hM
  have hpt : ∀ x ∈ Set.uIoc (1/4:ℝ) 4,
      ‖((iteratedDeriv k ψ x : ℝ) : ℂ) * (x : ℂ) ^ ((k : ℂ) - w - 1)‖ ≤ M := by
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : ((k : ℂ) - w - 1).re = (k : ℝ) - w.re - 1 := by simp
    rw [hre]
    set t : ℝ := (k : ℝ) - w.re - 1 with ht
    have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have habs := abs_le.mp hw
    have htA : |t| ≤ A + 4 := by
      rw [abs_le]; constructor <;> linarith [habs.1, habs.2]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlogx : |Real.log x| ≤ Real.log 4 := by
      rw [abs_le]; constructor
      · have h1 : Real.log (1/4) ≤ Real.log x := Real.log_le_log (by norm_num) hx.1.le
        rw [one_div, Real.log_inv] at h1
        linarith
      · exact Real.log_le_log hx0 hx.2
    have hrp : x ^ t ≤ M := by
      rw [Real.rpow_def_of_pos hx0, hM]
      apply Real.exp_le_exp.mpr
      calc Real.log x * t ≤ |Real.log x * t| := le_abs_self _
        _ = |Real.log x| * |t| := abs_mul _ _
        _ ≤ Real.log 4 * (A + 4) :=
          mul_le_mul hlogx htA (abs_nonneg _) hlog4
    have hpsi := hψk x
    calc |iteratedDeriv k ψ x| * x ^ t ≤ 1 * M :=
          mul_le_mul hpsi hrp (Real.rpow_nonneg hx0.le _) zero_le_one
      _ = M := one_mul M
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  unfold Jint
  calc _ ≤ M * |(4:ℝ) - 1/4| := this
    _ ≤ 4 * M := by
      rw [abs_of_pos (by norm_num)]
      have : 0 ≤ M := (Real.exp_pos _).le
      nlinarith

section Scaled

variable {X : ℝ} {φ : ℝ → ℝ}

lemma phi_scaled_zero (hX : 0 < X) (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (y : ℝ) (hy : y < 1/2 ∨ 2 < y) : φ (X * y) = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := hsupp (Function.mem_support.mpr h)
  rcases hy with hy | hy
  · nlinarith
  · nlinarith

lemma scaled_contDiff (hφ : ContDiff ℝ 4 φ) : ContDiff ℝ 4 (fun u => φ (X * u)) :=
  hφ.comp (contDiff_const.mul contDiff_id)

lemma scaled_deriv_bound (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    (k : ℕ) (hk : k ≤ 4) (u : ℝ) : |iteratedDeriv k (fun u => φ (X * u)) u| ≤ 1 := by
  rw [show iteratedDeriv k (fun u => φ (X * u)) u = X ^ k * iteratedDeriv k φ (X * u) from
    congrFun (iteratedDeriv_comp_const_mul (hφ.of_le (by exact_mod_cast hk)) X) u]
  rw [abs_mul, abs_of_pos (pow_pos hX k)]
  have h := hder k hk (X * u)
  calc X ^ k * |iteratedDeriv k φ (X * u)| ≤ X ^ k * X ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_left h (pow_pos hX k).le
    _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos hX k).ne']

lemma scaled_iter_zero (hX : 0 < X) (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (k : ℕ) (u : ℝ) (hu : u < 1/2 ∨ 2 < u) : iteratedDeriv k (fun y => φ (X * y)) u = 0 := by
  have hev : (fun y => φ (X * y)) =ᶠ[𝓝 u] (fun _ => (0:ℝ)) := by
    rcases hu with hu | hu
    · filter_upwards [Iio_mem_nhds hu] with y hy using phi_scaled_zero hX hsupp y (Or.inl hy)
    · filter_upwards [Ioi_mem_nhds hu] with y hy using phi_scaled_zero hX hsupp y (Or.inr hy)
  rw [(hev.iteratedDeriv k).eq_of_nhds]
  simp

lemma Phi_eq_Jint (hX : 0 < X) (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (w : ℂ) : Phi X φ w = Jint (fun u => φ (X * u)) 0 w := by
  unfold Phi Jint
  rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (s := Ioc (1/4) 4) (fun x hx => lt_trans (by norm_num) hx.1) ?_]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    simp
  · intro x hx
    obtain ⟨_, hx1⟩ := hx
    have hx2 : x < 1/2 ∨ 2 < x := by
      by_cases h : x ≤ 1/4
      · left; linarith
      · right
        by_contra h'
        exact hx1 ⟨by linarith, by linarith⟩
    rw [phi_scaled_zero hX hsupp x hx2]
    simp

end Scaled

/-- Item 1: decay of Phi, uniform in X and phi. -/
theorem Phi_decay (A : ℝ) : ∃ C : ℝ, ∀ (X : ℝ) (φ : ℝ → ℝ), 0 < X → ContDiff ℝ 4 φ →
    Function.support φ ⊆ Set.Icc (X / 2) (2 * X) →
    (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) →
    ∀ w : ℂ, |w.re| ≤ A → ‖Phi X φ w‖ ≤ C / (1 + ‖w‖) ^ 4 := by
  set M := Real.exp (Real.log 4 * (A + 4)) with hM
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  refine ⟨2401 * (4 * M), ?_⟩
  intro X φ hX hφ hsupp hder w hw
  have hψ : ContDiff ℝ 4 (fun u => φ (X * u)) := scaled_contDiff hφ
  have hb := scaled_deriv_bound hX hφ hder
  have hz := scaled_iter_zero hX hsupp
  have hJ0 := Jint_bound (fun u => φ (X * u)) 0 (by norm_num) (hb 0 (by norm_num)) A w hw
  have hJ4 := Jint_bound (fun u => φ (X * u)) 4 le_rfl (hb 4 le_rfl) A w hw
  rw [Phi_eq_Jint hX hsupp w]
  have hn0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hpos : 0 < (1 + ‖w‖) ^ 4 := by positivity
  rw [le_div_iff₀ hpos]
  by_cases hn : ‖w‖ < 6
  · have h7 : (1 + ‖w‖) ^ 4 ≤ 2401 := by
      have : (1 + ‖w‖) ^ 4 ≤ 7 ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      linarith
    calc ‖Jint (fun u => φ (X * u)) 0 w‖ * (1 + ‖w‖) ^ 4 ≤ (4 * M) * 2401 :=
          mul_le_mul hJ0 h7 hpos.le (by positivity)
      _ = 2401 * (4 * M) := by ring
  · rw [not_lt] at hn
    have hwk : ∀ k : ℕ, k ≤ 3 → w ≠ (k : ℂ) ∧ ‖w‖ / 2 ≤ ‖w - k‖ := by
      intro k hk
      have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
      have h1 : ‖w‖ - k ≤ ‖w - k‖ := by
        have := norm_sub_norm_le w (k : ℂ)
        simpa using this
      refine ⟨fun h => ?_, by linarith⟩
      rw [h, sub_self, norm_zero] at h1
      rw [h] at hn
      simp at hn
      linarith
    have s0 : Jint (fun u => φ (X * u)) 0 w * (w - ((0 : ℕ) : ℂ)) =
        Jint (fun u => φ (X * u)) 1 w :=
      Jint_step _ hψ 0 (by norm_num) (hz 0 (1/4) (Or.inl (by norm_num)))
        (hz 0 4 (Or.inr (by norm_num))) w (hwk 0 (by norm_num)).1
    have s1 : Jint (fun u => φ (X * u)) 1 w * (w - ((1 : ℕ) : ℂ)) =
        Jint (fun u => φ (X * u)) 2 w :=
      Jint_step _ hψ 1 (by norm_num) (hz 1 (1/4) (Or.inl (by norm_num)))
        (hz 1 4 (Or.inr (by norm_num))) w (hwk 1 (by norm_num)).1
    have s2 : Jint (fun u => φ (X * u)) 2 w * (w - ((2 : ℕ) : ℂ)) =
        Jint (fun u => φ (X * u)) 3 w :=
      Jint_step _ hψ 2 (by norm_num) (hz 2 (1/4) (Or.inl (by norm_num)))
        (hz 2 4 (Or.inr (by norm_num))) w (hwk 2 (by norm_num)).1
    have s3 : Jint (fun u => φ (X * u)) 3 w * (w - ((3 : ℕ) : ℂ)) =
        Jint (fun u => φ (X * u)) 4 w :=
      Jint_step _ hψ 3 (by norm_num) (hz 3 (1/4) (Or.inl (by norm_num)))
        (hz 3 4 (Or.inr (by norm_num))) w (hwk 3 (by norm_num)).1
    have hchain : Jint (fun u => φ (X * u)) 0 w * ((w - ((0 : ℕ) : ℂ)) * (w - ((1 : ℕ) : ℂ)) *
        (w - ((2 : ℕ) : ℂ)) * (w - ((3 : ℕ) : ℂ))) = Jint (fun u => φ (X * u)) 4 w := by
      rw [← s3, ← s2, ← s1, ← s0]; ring
    have hnorm := congrArg norm hchain
    simp only [norm_mul] at hnorm
    have h0 := (hwk 0 (by norm_num)).2
    have h1 := (hwk 1 (by norm_num)).2
    have h2 := (hwk 2 (by norm_num)).2
    have h3 := (hwk 3 (by norm_num)).2
    have hP : (‖w‖ / 2) ^ 4 ≤ ‖w - ((0 : ℕ) : ℂ)‖ * ‖w - ((1 : ℕ) : ℂ)‖ *
        ‖w - ((2 : ℕ) : ℂ)‖ * ‖w - ((3 : ℕ) : ℂ)‖ := by
      have he : (‖w‖ / 2) ^ 4 = (‖w‖ / 2) * (‖w‖ / 2) * (‖w‖ / 2) * (‖w‖ / 2) := by ring
      rw [he]
      gcongr
    have h1n : (1 + ‖w‖) ^ 4 ≤ (2 * ‖w‖) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hJn := norm_nonneg (Jint (fun u => φ (X * u)) 0 w)
    calc ‖Jint (fun u => φ (X * u)) 0 w‖ * (1 + ‖w‖) ^ 4
        ≤ ‖Jint (fun u => φ (X * u)) 0 w‖ * (256 * (‖w - ((0 : ℕ) : ℂ)‖ * ‖w - ((1 : ℕ) : ℂ)‖ *
          ‖w - ((2 : ℕ) : ℂ)‖ * ‖w - ((3 : ℕ) : ℂ)‖)) := by
          apply mul_le_mul_of_nonneg_left _ hJn
          have h256 : (2 * ‖w‖) ^ 4 = 256 * (‖w‖ / 2) ^ 4 := by ring
          refine le_trans h1n ?_
          rw [h256]
          exact mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = 256 * ‖Jint (fun u => φ (X * u)) 4 w‖ := by rw [← hnorm]; ring
      _ ≤ 256 * (4 * M) := by linarith
      _ ≤ 2401 * (4 * M) := by nlinarith

section Inversion

variable {X : ℝ} {φ : ℝ → ℝ}

lemma psiC_continuous (hφ : ContDiff ℝ 4 φ) : Continuous (psiC X φ) := by
  unfold psiC
  exact continuous_ofReal.comp (hφ.continuous.comp (continuous_const.mul continuous_id))

lemma psiC_isBigO_top (hX : 0 < X) (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (a : ℝ) : psiC X φ =O[atTop] (· ^ (-a)) := by
  have h : psiC X φ =ᶠ[atTop] (fun _ => (0 : ℂ)) := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with y hy
    simp [psiC, phi_scaled_zero hX hsupp y (Or.inr hy)]
  exact h.trans_isBigO (Asymptotics.isBigO_zero _ _)

lemma psiC_isBigO_bot (hX : 0 < X) (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (b : ℝ) : psiC X φ =O[𝓝[>] 0] (· ^ (-b)) := by
  have h : psiC X φ =ᶠ[𝓝[>] 0] (fun _ => (0 : ℂ)) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with y hy
    simp [psiC, phi_scaled_zero hX hsupp y (Or.inl hy)]
  exact h.trans_isBigO (Asymptotics.isBigO_zero _ _)

lemma psiC_mellinConvergent (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) (s : ℂ) :
    MellinConvergent (psiC X φ) s :=
  mellinConvergent_of_isBigO_rpow
    ((psiC_continuous hφ).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (psiC_isBigO_top hX hsupp (s.re + 1)) (by linarith)
    (psiC_isBigO_bot hX hsupp (s.re - 1)) (by linarith)

lemma mellin_psiC_differentiable (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) :
    Differentiable ℂ (mellin (psiC X φ)) := fun s =>
  mellin_differentiableAt_of_isBigO_rpow
    ((psiC_continuous hφ).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (psiC_isBigO_top hX hsupp (s.re + 1)) (by linarith)
    (psiC_isBigO_bot hX hsupp (s.re - 1)) (by linarith)

/-- Item 2: Phi is entire. -/
theorem Phi_differentiable (X : ℝ) (φ : ℝ → ℝ) (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) :
    Differentiable ℂ (Phi X φ) := by
  have h : Phi X φ = fun w => mellin (psiC X φ) (-w) := funext (Phi_eq_mellin X φ)
  rw [h]
  exact (mellin_psiC_differentiable hX hφ hsupp).comp differentiable_neg

/-- Item 3: Mellin inversion on the line Re w = sigma. -/
theorem Phi_inversion (X : ℝ) (φ : ℝ → ℝ) (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    (σ : ℝ) (x : ℝ) (hx : 0 < x) :
    (φ x : ℂ) = (1 / (2 * Real.pi)) * ∫ t : ℝ, Phi X φ (σ + t * Complex.I) *
      ((x / X : ℝ) : ℂ) ^ ((σ : ℂ) + t * Complex.I) := by
  have hxX : 0 < x / X := div_pos hx hX
  obtain ⟨C, hC⟩ := Phi_decay (|σ| + 1)
  have hC0 : 0 ≤ C := by
    have h := le_trans (norm_nonneg _) (hC X φ hX hφ hsupp hder 0 (by simp; positivity))
    simpa using h
  have hdiff := mellin_psiC_differentiable hX hφ hsupp
  have hVI : VerticalIntegrable (mellin (psiC X φ)) (-σ) := by
    unfold VerticalIntegrable
    have hint : Integrable (fun y : ℝ => C * (1 + ‖y‖) ^ (-(4:ℝ))) :=
      (integrable_one_add_norm (by norm_num)).const_mul C
    refine hint.mono' ?_ (Eventually.of_forall (fun y => ?_))
    · exact (hdiff.continuous.comp (by fun_prop)).aestronglyMeasurable
    · set w : ℂ := (σ : ℂ) + ((-y : ℝ) : ℂ) * I with hwdef
      have hm : mellin (psiC X φ) (((-σ : ℝ) : ℂ) + (y : ℂ) * I) = Phi X φ w := by
        rw [Phi_eq_mellin, hwdef]; congr 1; push_cast; ring
      rw [hm]
      have hre : w.re = σ := by simp [hwdef]
      have him : w.im = -y := by simp [hwdef]
      have hb := hC X φ hX hφ hsupp hder w (by rw [hre]; linarith [le_abs_self σ])
      refine le_trans hb ?_
      have hyw : ‖y‖ ≤ ‖w‖ := by
        have := Complex.abs_im_le_norm w
        rw [him, abs_neg] at this
        rwa [Real.norm_eq_abs]
      rw [Real.rpow_neg (by positivity), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
        ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hC0 (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have hinv := mellinInv_mellin_eq (-σ) (psiC X φ) hxX (psiC_mellinConvergent hX hφ hsupp _) hVI
    (psiC_continuous hφ).continuousAt
  have hval : psiC X φ (x / X) = (φ x : ℂ) := by
    unfold psiC
    congr 2
    field_simp
  rw [← hval, ← hinv]
  unfold mellinInv
  rw [Complex.real_smul]
  congr 1
  · push_cast; ring
  · rw [← integral_neg_eq_self (fun y : ℝ => ((x / X : ℝ) : ℂ) ^ (-(((-σ : ℝ) : ℂ) + y * I)) •
      mellin (psiC X φ) (((-σ : ℝ) : ℂ) + y * I)) volume]
    congr 1
    funext t
    rw [smul_eq_mul, Phi_eq_mellin, mul_comm]
    congr 2 <;> push_cast <;> ring

/-- Item 4: the shape used with Kloosterman sums. -/
theorem Phi_inversion_kloosterman (X : ℝ) (φ : ℝ → ℝ) (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    (σ : ℝ) (m n c : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, Phi X φ (σ + t * Complex.I) *
        ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X : ℝ) : ℂ) ^ ((σ : ℂ) + t * Complex.I) *
        (c : ℂ) ^ (-((σ : ℂ) + t * Complex.I)) := by
  have hmn : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
    have : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ha : 0 < 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) := by
    have := Real.sqrt_pos.mpr hmn
    positivity
  have hpow : ∀ s : ℂ, (((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) / X : ℝ) : ℂ) ^ s =
      ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X : ℝ) : ℂ) ^ s * (c : ℂ) ^ (-s) := by
    intro s
    have hsplit : (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) / X =
        (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X) * (c : ℝ)⁻¹ := by
      field_simp
    rw [hsplit, Complex.ofReal_mul, mul_cpow_ofReal_nonneg (div_pos ha hX).le
      (inv_nonneg.mpr hc0.le), Complex.ofReal_inv, inv_cpow_ofReal_nonneg hc0.le,
      Complex.cpow_neg, Complex.ofReal_natCast]
  rw [Phi_inversion X φ hX hφ hsupp hder σ _ (div_pos ha hc0)]
  congr 2
  funext t
  rw [hpow]
  exact (mul_assoc _ _ _).symm

end Inversion

end DISoft

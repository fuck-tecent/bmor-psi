import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Logic.Equiv.Fin.Basic

namespace Conjectures.Goldbach.SaffTotikLogEnergyDual_aux

open Real MeasureTheory Set
open scoped RealInnerProductSpace

private lemma exp_neg_mul_interval_integral {a b t : ℝ} (ht : 0 < t) :
    ∫ s in a..b, Real.exp (-s * t) = (Real.exp (-a * t) - Real.exp (-b * t)) / t := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -Real.exp (-x * t) / t) (Real.exp (-s * t)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => -x * t) (-t) s := by
      simpa using (hasDerivAt_id s).neg.mul_const t
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-x * t) / t)
        (-(Real.exp (-s * t) * (-t)) / t) s := (h1.exp.neg).div_const t
    convert h2 using 1
    field_simp [ht.ne']
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (-s * t)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [ht.ne']
  ring

private lemma frullani_exp_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => (Real.exp (-a * t) - Real.exp (-b * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (Real.exp (-a * t) - Real.exp (-b * t)) / t =
        Real.log b - Real.log a := by
  let g : ℝ → ℝ := fun t => (Real.exp (-a * t) - Real.exp (-b * t)) / t
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hg_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hle : Real.exp (-b * t) ≤ Real.exp (-a * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact div_nonneg (sub_nonneg.mpr hle) ht0.le
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    exact ((Continuous.continuousAt (by fun_prop)).div continuousAt_id ht0).continuousWithinAt
  have hswap :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t) =
        ∫⁻ s in Ioc a b, ENNReal.ofReal (1 / s) := by
    have hleft :
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t) =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioc a b, ENNReal.ofReal (Real.exp (-s * t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht0 : 0 < t := ht
      have hint_s : IntegrableOn (fun s : ℝ => Real.exp (-s * t)) (Ioc a b) :=
        (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * t)).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have h_eq := ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_of_all _ fun s => (Real.exp_pos _).le)
      rw [← h_eq]
      congr 1
      rw [← intervalIntegral.integral_of_le hab, exp_neg_mul_interval_integral ht0]
    have hright :
        ∫⁻ s in Ioc a b, ENNReal.ofReal (1 / s) =
          ∫⁻ s in Ioc a b, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      have hs0 : 0 < s := lt_of_lt_of_le ha hs.1.le
      have hint_t : IntegrableOn (fun t : ℝ => Real.exp (-s * t)) (Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
      have h_eq := ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_of_all _ fun t => (Real.exp_pos _).le)
      rw [← h_eq]
      congr 1
      rw [integral_exp_mul_Ioi (a := -s) (by linarith) 0]
      simp
    rw [hleft, hright]
    refine lintegral_lintegral_swap ?_
    exact (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-p.2 * p.1))).measurable.aemeasurable
  have hlog :
      ∫⁻ s in Ioc a b, ENNReal.ofReal (1 / s) = ENNReal.ofReal (Real.log b - Real.log a) := by
    have hint_inv : IntegrableOn (fun s : ℝ => 1 / s) (Ioc a b) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      intro s hs
      exact continuousAt_const.div continuousAt_id (ne_of_gt (lt_of_lt_of_le ha hs.1)) |>.continuousWithinAt
    have h_eq := ofReal_integral_eq_lintegral_ofReal hint_inv
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        one_div_nonneg.mpr (lt_of_lt_of_le ha hs.1.le).le)
    rw [← h_eq, ← intervalIntegral.integral_of_le hab,
      integral_one_div_of_pos ha hb, Real.log_div hb.ne' ha.ne']
  have hlint_eq :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t) = ENNReal.ofReal (Real.log b - Real.log a) :=
    hswap.trans hlog
  have h_ae_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g :=
    ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg
  have hint_g : IntegrableOn g (Ioi (0 : ℝ)) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hg_meas h_ae_nn).mp ?_
    rw [hlint_eq]
    exact ENNReal.ofReal_ne_top
  refine ⟨hint_g, ?_⟩
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint_g h_ae_nn
  rw [hlint_eq] at h_ofReal
  have h_int_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), g t :=
    setIntegral_nonneg measurableSet_Ioi hg_nonneg
  have h_log_nn : 0 ≤ Real.log b - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log ha hab)
  exact (ENNReal.ofReal_eq_ofReal_iff h_int_nn h_log_nn).mp h_ofReal

private lemma gaussian_kernel_nonneg (m : ℕ) (z : Fin m → ℂ) (c : Fin m → ℝ)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ Finset.sum Finset.univ (fun j : Fin m =>
      Finset.sum Finset.univ (fun k : Fin m =>
        c j * c k * Real.exp (-t * ‖z j - z k‖ ^ 2))) := by
  let b : ℂ := (((4 * t)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by
    change 0 < (((4 * t)⁻¹ : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    positivity
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hb
    exact lt_irrefl 0 hb
  have h_gauss : ∀ j k : Fin m,
      ∫ v : ℂ, Complex.exp (-b * (‖v‖ : ℂ) ^ 2 + Complex.I * ⟪z j - z k, v⟫) =
        (4 * Real.pi * t : ℂ) * Complex.exp ((-t * ‖z j - z k‖ ^ 2 : ℝ) : ℂ) := by
    intro j k
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I (z j - z k)
    have h_rank : (Module.finrank ℝ ℂ / 2 : ℂ) = 1 := by
      rw [Complex.finrank_real_complex]
      norm_num
    rw [h_rank, Complex.cpow_one] at h
    rw [h]
    congr 1
    · simp only [b]
      push_cast
      field_simp [ht.ne']
    · congr 1
      simp only [b]
      rw [Complex.I_sq]
      push_cast
      field_simp [ht.ne']
  let F : Fin m → ℂ → ℂ := fun j v =>
    (c j : ℂ) * Complex.exp (Complex.I * (⟪z j, v⟫ : ℂ))
  have h_pair : ∀ j k : Fin m,
      (c j : ℂ) * (c k : ℂ) *
          (∫ v : ℂ, Complex.exp (-b * (‖v‖ : ℂ) ^ 2 + Complex.I * ⟪z j - z k, v⟫)) =
        ∫ v : ℂ, Complex.exp (-b * (‖v‖ : ℂ) ^ 2) * (F j v * starRingEnd ℂ (F k v)) := by
    intro j k
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext v
    have hconj : starRingEnd ℂ (F k v) =
        (c k : ℂ) * Complex.exp (-Complex.I * (⟪z k, v⟫ : ℂ)) := by
      simp only [F, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
    rw [hconj, inner_sub_left]
    push_cast
    simp only [F, mul_assoc, mul_left_comm, ← Complex.exp_add]
    ring_nf
  have hint_jk : ∀ j k : Fin m,
      Integrable (fun v : ℂ =>
        Complex.exp (-b * (‖v‖ : ℂ) ^ 2) * (F j v * starRingEnd ℂ (F k v))) := by
    intro j k
    have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb Complex.I (z j - z k)).const_mul
      ((c j : ℂ) * (c k : ℂ))
    refine hi.congr (ae_of_all _ fun v => ?_)
    dsimp only
    have hconj : starRingEnd ℂ (F k v) =
        (c k : ℂ) * Complex.exp (-Complex.I * (⟪z k, v⟫ : ℂ)) := by
      simp only [F, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
    rw [hconj, inner_sub_left]
    push_cast
    simp only [F, mul_assoc, mul_left_comm, ← Complex.exp_add]
    ring_nf
  have h_sum_eq :
      ((4 * Real.pi * t : ℝ) : ℂ) *
          ((Finset.sum Finset.univ (fun j : Fin m =>
            Finset.sum Finset.univ (fun k : Fin m =>
              c j * c k * Real.exp (-t * ‖z j - z k‖ ^ 2))) : ℝ) : ℂ) =
        ∫ v : ℂ,
          ((Real.exp (-(4 * t)⁻¹ * ‖v‖ ^ 2) *
            ‖Finset.sum Finset.univ (fun j : Fin m => F j v)‖ ^ 2 : ℝ) : ℂ) := by
    have h1 :
        ((4 * Real.pi * t : ℝ) : ℂ) *
            ((Finset.sum Finset.univ (fun j : Fin m =>
              Finset.sum Finset.univ (fun k : Fin m =>
                c j * c k * Real.exp (-t * ‖z j - z k‖ ^ 2))) : ℝ) : ℂ) =
          Finset.sum Finset.univ (fun j : Fin m =>
            Finset.sum Finset.univ (fun k : Fin m =>
              (c j : ℂ) * (c k : ℂ) *
                ((4 * Real.pi * t : ℂ) *
                  Complex.exp ((-t * ‖z j - z k‖ ^ 2 : ℝ) : ℂ)))) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h1]
    simp_rw [← h_gauss, h_pair]
    simp_rw [← integral_finsetSum _ (fun k _ => hint_jk _ k)]
    rw [← integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => hint_jk j k))]
    congr 1
    ext v
    have h_inner_sum :
        Finset.sum Finset.univ (fun j : Fin m =>
          Finset.sum Finset.univ (fun k : Fin m =>
            Complex.exp (-b * (‖v‖ : ℂ) ^ 2) * (F j v * starRingEnd ℂ (F k v)))) =
          Complex.exp (-b * (‖v‖ : ℂ) ^ 2) *
            ((Finset.sum Finset.univ (fun j : Fin m => F j v)) *
              starRingEnd ℂ (Finset.sum Finset.univ (fun k : Fin m => F k v))) := by
      simp_rw [← Finset.mul_sum, map_sum, Finset.sum_mul]
    rw [h_inner_sum, Complex.mul_conj']
    simp only [b]
    push_cast
    rfl
  rw [integral_complex_ofReal, ← Complex.ofReal_mul] at h_sum_eq
  have h_real :
      (4 * Real.pi * t) *
          Finset.sum Finset.univ (fun j : Fin m =>
            Finset.sum Finset.univ (fun k : Fin m =>
              c j * c k * Real.exp (-t * ‖z j - z k‖ ^ 2))) =
        ∫ v : ℂ,
          Real.exp (-(4 * t)⁻¹ * ‖v‖ ^ 2) *
            ‖Finset.sum Finset.univ (fun j : Fin m => F j v)‖ ^ 2 :=
    Complex.ofReal_inj.mp h_sum_eq
  have h_int_nn :
      0 ≤ ∫ v : ℂ,
          Real.exp (-(4 * t)⁻¹ * ‖v‖ ^ 2) *
            ‖Finset.sum Finset.univ (fun j : Fin m => F j v)‖ ^ 2 :=
    integral_nonneg fun v => by positivity
  have h_factor_pos : 0 < 4 * Real.pi * t := by positivity
  nlinarith

private lemma saff_totik_conj1 {ε : ℝ} (hε : 0 < ε) (m : ℕ) (z : Fin m → ℂ) (c : Fin m → ℝ)
    (hc : Finset.sum Finset.univ c = 0) :
    0 ≤ Finset.sum Finset.univ (fun j : Fin m =>
      Finset.sum Finset.univ (fun k : Fin m =>
        c j * c k * (-(1 / 2 : ℝ) * Real.log (‖z j - z k‖ ^ 2 + ε ^ 2)))) := by
  let g : Fin m → Fin m → ℝ → ℝ := fun j k t =>
    (Real.exp (-ε ^ 2 * t) - Real.exp (-(‖z j - z k‖ ^ 2 + ε ^ 2) * t)) / t
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hg : ∀ j k : Fin m,
      IntegrableOn (g j k) (Ioi (0 : ℝ)) ∧
        ∫ t in Ioi (0 : ℝ), g j k t =
          Real.log (‖z j - z k‖ ^ 2 + ε ^ 2) - Real.log (ε ^ 2) := by
    intro j k
    have hab : ε ^ 2 ≤ ‖z j - z k‖ ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    exact frullani_exp_log hε2 hab
  have h_zero_sum :
      Finset.sum Finset.univ (fun j : Fin m =>
        Finset.sum Finset.univ (fun k : Fin m =>
          c j * c k * (-(1 / 2 : ℝ) * Real.log (ε ^ 2)))) = 0 := by
    have hfac :
        Finset.sum Finset.univ (fun j : Fin m =>
          Finset.sum Finset.univ (fun k : Fin m =>
            c j * c k * (-(1 / 2 : ℝ) * Real.log (ε ^ 2)))) =
          (Finset.sum Finset.univ c) * (Finset.sum Finset.univ c) *
            (-(1 / 2 : ℝ) * Real.log (ε ^ 2)) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, hc, zero_mul, zero_mul]
  have h_rewrite :
      Finset.sum Finset.univ (fun j : Fin m =>
        Finset.sum Finset.univ (fun k : Fin m =>
          c j * c k * (-(1 / 2 : ℝ) * Real.log (‖z j - z k‖ ^ 2 + ε ^ 2)))) =
        (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ),
          Finset.sum Finset.univ (fun j : Fin m =>
            Finset.sum Finset.univ (fun k : Fin m => -(c j * c k * g j k t))) := by
    have hsub :
        Finset.sum Finset.univ (fun j : Fin m =>
          Finset.sum Finset.univ (fun k : Fin m =>
            c j * c k * (-(1 / 2 : ℝ) * Real.log (‖z j - z k‖ ^ 2 + ε ^ 2)))) =
          Finset.sum Finset.univ (fun j : Fin m =>
            Finset.sum Finset.univ (fun k : Fin m =>
              (1 / 2 : ℝ) * -(c j * c k * (Real.log (‖z j - z k‖ ^ 2 + ε ^ 2) - Real.log (ε ^ 2))))) := by
      rw [← sub_zero (Finset.sum Finset.univ fun j => Finset.sum Finset.univ fun k =>
        c j * c k * (-(1 / 2 : ℝ) * Real.log (‖z j - z k‖ ^ 2 + ε ^ 2))), ← h_zero_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hsub, ← Finset.mul_sum]
    congr 1
    have hint_neg : ∀ j k : Fin m,
        IntegrableOn (fun t : ℝ => -(c j * c k * g j k t)) (Ioi (0 : ℝ)) := by
      intro j k
      exact ((hg j k).1.const_mul (c j * c k)).neg
    rw [integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => hint_neg j k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => hint_neg j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_neg, integral_const_mul, (hg j k).2]
  rw [h_rewrite]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := ht
  have h_pt :
      Finset.sum Finset.univ (fun j : Fin m =>
        Finset.sum Finset.univ (fun k : Fin m => -(c j * c k * g j k t))) =
        (Real.exp (-ε ^ 2 * t) / t) *
          Finset.sum Finset.univ (fun j : Fin m =>
            Finset.sum Finset.univ (fun k : Fin m =>
              c j * c k * Real.exp (-t * ‖z j - z k‖ ^ 2))) := by
    have h_g_eq : ∀ j k : Fin m,
        -(c j * c k * g j k t) =
          (Real.exp (-ε ^ 2 * t) / t) * (c j * c k * Real.exp (-t * ‖z j - z k‖ ^ 2)) -
            (Real.exp (-ε ^ 2 * t) / t) * (c j * c k) := by
      intro j k
      simp only [g]
      have h_exp : Real.exp (-(‖z j - z k‖ ^ 2 + ε ^ 2) * t) =
          Real.exp (-ε ^ 2 * t) * Real.exp (-t * ‖z j - z k‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h_exp]
      ring
    simp_rw [h_g_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hc, zero_mul, mul_zero, sub_zero]
  rw [h_pt]
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le ht0.le) (gaussian_kernel_nonneg m z c ht0)

private lemma saff_totik_conj2 {ε : ℝ} (hε : 0 < ε) (N M : ℕ)
    (s : Fin N → ℂ) (y : Fin M → ℂ) (q : Fin M → ℝ)
    (hq : Finset.sum Finset.univ q = (N : ℝ)) :
    let K : ℂ → ℂ → ℝ := fun u v => -(1 / 2 : ℝ) * Real.log (‖u - v‖ ^ 2 + ε ^ 2)
    Finset.sum Finset.univ (fun i : Fin N =>
      Finset.sum (Finset.univ.filter (fun j : Fin N => j ≠ i))
        (fun j : Fin N => (1 / 2 : ℝ) * Real.log (‖s i - s j‖ ^ 2 + ε ^ 2))) ≤
      Finset.sum Finset.univ (fun r : Fin M =>
        Finset.sum Finset.univ (fun t : Fin M => q r * q t * K (y r) (y t))) -
        2 * Finset.sum Finset.univ (fun i : Fin N =>
          Finset.sum Finset.univ (fun r : Fin M => q r * K (s i) (y r))) -
        (N : ℝ) * Real.log ε := by
  intro K
  let e := finSumFinEquiv (m := N) (n := M)
  let z : Fin (N + M) → ℂ := Sum.elim s y ∘ e.symm
  let c : Fin (N + M) → ℝ := Sum.elim (fun _ => (1 : ℝ)) (fun r => -q r) ∘ e.symm
  have hc : Finset.sum Finset.univ c = 0 := by
    change ∑ a : Fin (N + M), c a = 0
    rw [← Equiv.sum_comp e]
    simp only [c, Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_neg_distrib, hq, add_neg_cancel]
  have h1 := saff_totik_conj1 hε (N + M) z c hc
  have h_expand :
      Finset.sum Finset.univ (fun a : Fin (N + M) =>
        Finset.sum Finset.univ (fun b : Fin (N + M) => c a * c b * K (z a) (z b))) =
        Finset.sum Finset.univ (fun i : Fin N =>
          Finset.sum Finset.univ (fun j : Fin N => K (s i) (s j))) -
        2 * Finset.sum Finset.univ (fun i : Fin N =>
          Finset.sum Finset.univ (fun r : Fin M => q r * K (s i) (y r))) +
        Finset.sum Finset.univ (fun r : Fin M =>
          Finset.sum Finset.univ (fun t : Fin M => q r * q t * K (y r) (y t))) := by
    have h_symm : ∀ u v : ℂ, K u v = K v u := by
      intro u v
      simp only [K, norm_sub_rev]
    change ∑ a : Fin (N + M), ∑ b : Fin (N + M), c a * c b * K (z a) (z b) = _
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    simp only [z, c, Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, neg_mul, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have h_cross :
        Finset.sum Finset.univ (fun r : Fin M =>
          Finset.sum Finset.univ (fun i : Fin N => q r * K (y r) (s i))) =
          Finset.sum Finset.univ (fun i : Fin N =>
            Finset.sum Finset.univ (fun r : Fin M => q r * K (s i) (y r))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      rw [h_symm]
    rw [h_cross]
    ring
  have h_diag :
      Finset.sum Finset.univ (fun i : Fin N =>
        Finset.sum Finset.univ (fun j : Fin N => K (s i) (s j))) =
        -(N : ℝ) * Real.log ε -
          Finset.sum Finset.univ (fun i : Fin N =>
            Finset.sum (Finset.univ.filter (fun j : Fin N => j ≠ i))
              (fun j : Fin N => (1 / 2 : ℝ) * Real.log (‖s i - s j‖ ^ 2 + ε ^ 2))) := by
    have h_split : ∀ i : Fin N,
        Finset.sum Finset.univ (fun j : Fin N => K (s i) (s j)) =
          -Real.log ε -
            Finset.sum (Finset.univ.filter (fun j : Fin N => j ≠ i))
              (fun j : Fin N => (1 / 2 : ℝ) * Real.log (‖s i - s j‖ ^ 2 + ε ^ 2)) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j = i)]
      have h_eq_i : Finset.univ.filter (fun j : Fin N => j = i) = {i} := by
        ext j
        simp
      have h_ne_i : Finset.univ.filter (fun j : Fin N => ¬j = i) =
          Finset.univ.filter (fun j : Fin N => j ≠ i) := rfl
      rw [h_eq_i, h_ne_i, Finset.sum_singleton]
      have h_self : K (s i) (s i) = -Real.log ε := by
        simp only [K, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add, Real.log_pow, Nat.cast_ofNat]
        ring
      have h_off :
          Finset.sum (Finset.univ.filter (fun j : Fin N => j ≠ i)) (fun j : Fin N => K (s i) (s j)) =
            -Finset.sum (Finset.univ.filter (fun j : Fin N => j ≠ i))
              (fun j : Fin N => (1 / 2 : ℝ) * Real.log (‖s i - s j‖ ^ 2 + ε ^ 2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [K]
        ring
      rw [h_self, h_off]
      ring
    simp_rw [h_split, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  change 0 ≤ Finset.sum Finset.univ (fun a : Fin (N + M) =>
    Finset.sum Finset.univ (fun b : Fin (N + M) => c a * c b * K (z a) (z b))) at h1
  rw [h_expand, h_diag] at h1
  linarith

end Conjectures.Goldbach.SaffTotikLogEnergyDual_aux

theorem Conjectures.Goldbach.SaffTotikLogEnergyDual : (∀ (ε : ℝ), 0 < ε → let K : ℂ → ℂ → ℝ := fun u v => -(1 / 2 : ℝ) * Real.log (‖u - v‖ ^ 2 + ε ^ 2); (∀ (m : ℕ) (z : Fin m → ℂ) (c : Fin m → ℝ), Finset.sum Finset.univ c = 0 → 0 ≤ Finset.sum Finset.univ (fun j : Fin m => Finset.sum Finset.univ (fun k : Fin m => c j * c k * K (z j) (z k)))) ∧ (∀ (N M : ℕ) (s : Fin N → ℂ) (y : Fin M → ℂ) (q : Fin M → ℝ), Finset.sum Finset.univ q = (N : ℝ) → Finset.sum Finset.univ (fun i : Fin N => Finset.sum (Finset.univ.filter (fun j : Fin N => j ≠ i)) (fun j : Fin N => (1 / 2 : ℝ) * Real.log (‖s i - s j‖ ^ 2 + ε ^ 2))) ≤ Finset.sum Finset.univ (fun r : Fin M => Finset.sum Finset.univ (fun t : Fin M => q r * q t * K (y r) (y t))) - 2 * Finset.sum Finset.univ (fun i : Fin N => Finset.sum Finset.univ (fun r : Fin M => q r * K (s i) (y r))) - (N : ℝ) * Real.log ε)) := by
  intro ε hε K
  exact ⟨fun m z c hc => Conjectures.Goldbach.SaffTotikLogEnergyDual_aux.saff_totik_conj1 hε m z c hc,
    fun N M s y q hq => Conjectures.Goldbach.SaffTotikLogEnergyDual_aux.saff_totik_conj2 hε N M s y q hq⟩

import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Characters
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice3
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL2
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Theta1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Theta2

/-!
# Qualitative Analytic Continuation of Hecke L-Functions and Unconditional `L(1, χ) > 0`

Completes Pillar 3's theta-function analytic continuation layer:
* `theta_zeta_continuation`: continuation of `hecke_LSeries 1 1 0 0 0` to `Re(s) > 0` with a simple pole at `s = 1`
* `theta_L_continuation`: entire continuation of `hecke_LSeries q χ 0 0 0` to `Re(s) > 0` for non-principal unit-trivial `χ`
* `theta_hecke_L_one_pos_of_cont` & `theta_hecke_L_one_pos`: unconditional `0 < (hecke_LFunction q χ 0 0 0 1).re`
  for every real non-principal unit-trivial quadratic character `χ`
-/

namespace Cyc5Mitsui

open Complex Real MeasureTheory Filter Topology

/-! ### Section 3: Qualitative Analytic Continuation to `Re(s) > 0` -/

/-- Continuity of `heckeTheta` in `(u, l)` on `u > 0`, `l ∈ [0, 4 log φ]`. -/
private lemma theta_continuousOn_heckeTheta (q : ℕ) [NeZero q] (χ : hecke_Char q) :
    ContinuousOn (fun p : ℝ × ℝ =>
      heckeTheta q χ (p.1 * Real.exp (p.2 / 2)) (p.1 * Real.exp (-(p.2 / 2))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) (4 * Real.log phi)) := by
  intro ⟨u₀, l₀⟩ ⟨hu₀, hl₀⟩
  have hu₀_pos : 0 < u₀ := hu₀
  -- On a compact box [u₀/2, 2*u₀] × [0, 4 log φ], the theta series converges uniformly
  let K : Set (ℝ × ℝ) := Set.Icc (u₀ / 2) (2 * u₀) ×ˢ Set.Icc 0 (4 * Real.log phi)
  have hK_nhds : K ∈ 𝓝[Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) (4 * Real.log phi)] (u₀, l₀) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo (u₀ / 2) (2 * u₀) ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
    rintro ⟨u, l⟩ ⟨⟨hu1, _⟩, ⟨_, hl1⟩⟩
    exact ⟨⟨hu1.1.le, hu1.2.le⟩, hl1⟩
  have hdom := (theta_summable_heckeTheta 1 1 (div_pos (half_pos hu₀_pos) (pow_pos phi_pos 2))
    (div_pos (half_pos hu₀_pos) (pow_pos phi_pos 2))).norm
  have hcont_K : ContinuousOn (fun p : ℝ × ℝ =>
      heckeTheta q χ (p.1 * Real.exp (p.2 / 2)) (p.1 * Real.exp (-(p.2 / 2)))) K := by
    unfold heckeTheta
    refine continuousOn_tsum (f := fun (x : Cyc5) (p : ℝ × ℝ) => hecke_charEval χ x *
        Complex.exp (-Real.pi * ((p.1 * Real.exp (p.2 / 2) * ‖emb1 x‖ ^ 2 +
          p.1 * Real.exp (-(p.2 / 2)) * ‖emb2 x‖ ^ 2 : ℝ) : ℂ)))
      (u := fun x : Cyc5 => ‖hecke_charEval (1 : hecke_Char 1) x *
        Complex.exp (-Real.pi * ((u₀ / 2 / phi ^ 2 * ‖emb1 x‖ ^ 2 +
          u₀ / 2 / phi ^ 2 * ‖emb2 x‖ ^ 2 : ℝ) : ℂ))‖)
      (fun x => by fun_prop) hdom (fun x ⟨u, l⟩ ⟨⟨hu1, _⟩, ⟨hl1, hl2⟩⟩ => ?_)
    have h1 : hecke_charEval (1 : hecke_Char 1) x = 1 := by
      rw [hecke_charEval_principal]; simp [isCoprime_one_right]
    rw [h1, one_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-Real.pi * ((u * Real.exp (l / 2) * ‖emb1 x‖ ^ 2 +
        u * Real.exp (-(l / 2)) * ‖emb2 x‖ ^ 2 : ℝ) : ℂ)).re =
        -Real.pi * (u * Real.exp (l / 2) * ‖emb1 x‖ ^ 2 +
          u * Real.exp (-(l / 2)) * ‖emb2 x‖ ^ 2) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre2 : (-Real.pi * ((u₀ / 2 / phi ^ 2 * ‖emb1 x‖ ^ 2 +
        u₀ / 2 / phi ^ 2 * ‖emb2 x‖ ^ 2 : ℝ) : ℂ)).re =
        -Real.pi * (u₀ / 2 / phi ^ 2 * ‖emb1 x‖ ^ 2 +
          u₀ / 2 / phi ^ 2 * ‖emb2 x‖ ^ 2) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre1, hre2]
    calc ‖hecke_charEval χ x‖ * _
        ≤ 1 * _ := mul_le_mul_of_nonneg_right (hecke_norm_charEval_le_one χ x) (Real.exp_pos _).le
      _ ≤ _ := by
          rw [one_mul]; apply Real.exp_le_exp.mpr
          have he1 : (phi ^ 2)⁻¹ ≤ Real.exp (l / 2) :=
            (inv_le_one_of_one_le₀ (by nlinarith [phi_gt_one])).trans (Real.one_le_exp (by linarith))
          have he2 : (phi ^ 2)⁻¹ ≤ Real.exp (-(l / 2)) := by
            rw [← Real.exp_log (pow_pos phi_pos 2), ← Real.exp_neg]
            apply Real.exp_le_exp.mpr
            rw [Real.log_pow]; push_cast; linarith
          have ht1 : u₀ / 2 / phi ^ 2 ≤ u * Real.exp (l / 2) := by
            rw [div_eq_mul_inv]; exact mul_le_mul hu1 he1 (by positivity) (by linarith)
          have ht2 : u₀ / 2 / phi ^ 2 ≤ u * Real.exp (-(l / 2)) := by
            rw [div_eq_mul_inv]; exact mul_le_mul hu1 he2 (by positivity) (by linarith)
          have hm1 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg ‖emb1 x‖)
          have hm2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg ‖emb2 x‖)
          nlinarith [Real.pi_pos, hm1, hm2]
  exact (hcont_K (u₀, l₀) ⟨⟨by linarith, by linarith⟩, hl₀⟩).mono_of_mem_nhdsWithin hK_nhds

private lemma theta_continuousOn_l_integral_aux {F : ℝ × ℝ → ℂ} {L : ℝ}
    (hF : ContinuousOn F (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) L)) :
    ContinuousOn (fun u : ℝ => ∫ l in Set.Ioc (0 : ℝ) L, F (u, l)) (Set.Ioi 0) := by
  intro u₀ hu₀
  have hu₀_pos : 0 < u₀ := hu₀
  let K : Set ℝ := Set.Icc (u₀ / 2) (2 * u₀)
  have hK : K ∈ 𝓝[Set.Ioi (0 : ℝ)] u₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioo (u₀ / 2) (2 * u₀), isOpen_Ioo, ⟨by linarith, by linarith⟩,
      fun u hu => ⟨hu.1.1.le, hu.1.2.le⟩⟩
  have hcomp : IsCompact (K ×ˢ Set.Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  have hsub : K ×ˢ Set.Icc (0 : ℝ) L ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) L :=
    Set.prod_mono (fun u hu => by show 0 < u; linarith [hu.1]) Set.Subset.rfl
  have hcont_sub : ContinuousOn F (K ×ˢ Set.Icc (0 : ℝ) L) := hF.mono hsub
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_sub
  have hcont_at : ContinuousWithinAt (fun u : ℝ => ∫ l in Set.Ioc (0 : ℝ) L, F (u, l)) K u₀ := by
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ : ℝ => max B 0) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · exact eventually_nhdsWithin_of_forall fun u hu =>
        (hcont_sub.comp ((continuousOn_const (c := u)).prodMk continuousOn_id)
          (fun l hl => ⟨hu, Set.Ioc_subset_Icc_self hl⟩)).aestronglyMeasurable measurableSet_Ioc
    · exact eventually_nhdsWithin_of_forall fun u hu =>
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun l hl =>
          (hB (u, l) ⟨hu, Set.Ioc_subset_Icc_self hl⟩).trans (le_max_left _ _))
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun l hl => ?_)
      have hcu : ContinuousOn (fun u : ℝ => F (u, l)) K :=
        hcont_sub.comp (continuousOn_id.prodMk (continuousOn_const (c := l)))
          (fun u hu => ⟨hu, Set.Ioc_subset_Icc_self hl⟩)
      exact hcu u₀ ⟨by linarith, by linarith⟩
  exact hcont_at.mono_of_mem_nhdsWithin hK

private lemma theta_continuousOn_l_integral (q : ℕ) [NeZero q] (χ : hecke_Char q) (c : ℂ) :
    ContinuousOn (fun u : ℝ =>
      ∫ l in Set.Ioc (0 : ℝ) (4 * Real.log phi),
        (heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - c)) (Set.Ioi 0) :=
  theta_continuousOn_l_integral_aux
    (F := fun p : ℝ × ℝ =>
      heckeTheta q χ (p.1 * Real.exp (p.2 / 2)) (p.1 * Real.exp (-(p.2 / 2))) - c)
    (L := 4 * Real.log phi)
    ((theta_continuousOn_heckeTheta q χ).sub continuousOn_const)

/-- Entireness of `s ↦ ∫_{u ∈ Ioi 1} g(u) * u^(2s - 1) du` whenever `‖g u‖ ≤ C * exp(-c * u)`. -/
private lemma theta_differentiable_Ioi_one {g : ℝ → ℂ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hg_meas : AEStronglyMeasurable g ((volume : Measure ℝ).restrict (Set.Ioi 1)))
    (hg_bd : ∀ u ∈ Set.Ioi (1 : ℝ), ‖g u‖ ≤ C * Real.exp (-c * u)) :
    Differentiable ℂ (fun s : ℂ => ∫ u in Set.Ioi (1 : ℝ), g u * (u : ℂ) ^ (2 * s - 1)) := by
  intro s₀
  let R : ℝ := |s₀.re| + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hs_nhds : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
  let F : ℂ → ℝ → ℂ := fun s u => g u * (u : ℂ) ^ (2 * s - 1)
  let F' : ℂ → ℝ → ℂ := fun s u => g u * ((u : ℂ) ^ (2 * s - 1) * (2 * Real.log u))
  -- Domination bound on Ioi 1: 2 * C * u^(2R) * exp(-c u) ≤ C' * exp(-(c/2) u)
  -- Since log u ≤ u and u^(2R) ≤ (2R / (c/2))^(2R) * exp((c/2) u) (via t^k ≤ k! e^t), use integer power!
  let m : ℕ := ⌈2 * R + 1⌉₊
  have hm_ge : 2 * R + 1 ≤ (m : ℝ) := Nat.le_ceil _
  let K : ℝ := 2 * C * ((m.factorial : ℝ) / (c / 2) ^ m)
  let bound : ℝ → ℝ := fun u => K * Real.exp (-(c / 2) * u)
  have hbound_int : IntegrableOn bound (Set.Ioi 1) :=
    (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul K
  have hpoly_exp : ∀ u : ℝ, 1 < u → u ^ (2 * R + 1) ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u) := by
    intro u hu
    have h1 : u ^ (2 * R + 1) ≤ u ^ m := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hu.le hm_ge
    have h2 : ((c / 2) * u) ^ m / (m.factorial : ℝ) ≤ Real.exp ((c / 2) * u) :=
      Real.pow_div_factorial_le_exp ((c / 2) * u) (by positivity) m
    rw [mul_pow] at h2
    have h3 : u ^ m ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u) := by
      have hpos : (0 : ℝ) < (c / 2) ^ m := by positivity
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      rw [div_le_iff₀ hfac] at h2
      calc u ^ m = ((c / 2) ^ m * u ^ m) / (c / 2) ^ m := by field_simp [hpos.ne']
        _ ≤ (Real.exp ((c / 2) * u) * (m.factorial : ℝ)) / (c / 2) ^ m := by gcongr
        _ = ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u) := by ring
    exact h1.trans h3
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) ((volume : Measure ℝ).restrict (Set.Ioi 1)) := fun s =>
    hg_meas.mul ((Complex.continuous_ofReal.continuousOn.cpow_const fun u hu =>
      Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
      measurableSet_Ioi)
  have hF'_meas : AEStronglyMeasurable (F' s₀) ((volume : Measure ℝ).restrict (Set.Ioi 1)) := by
    have hlog : AEStronglyMeasurable (fun u : ℝ => (2 * (Real.log u : ℂ)))
        ((volume : Measure ℝ).restrict (Set.Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hpos : u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      have h1 : ContinuousAt (fun x : ℝ => (2 : ℂ) * (Real.log x : ℂ)) u :=
        continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hpos))
      exact h1.continuousWithinAt
    have hcp : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (2 * s₀ - 1))
        ((volume : Measure ℝ).restrict (Set.Ioi 1)) :=
      (Complex.continuous_ofReal.continuousOn.cpow_const fun u hu =>
        Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
        measurableSet_Ioi
    exact hg_meas.mul (hcp.mul hlog)
  have hF_int : IntegrableOn (F s₀) (Set.Ioi 1) := by
    refine hbound_int.mono' (hF_meas s₀) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun u hu => ?_))
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    dsimp [F, bound, K]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hre : (2 * s₀ - 1).re ≤ 2 * R + 1 := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero, Complex.one_re]
      dsimp [R]; linarith [le_abs_self s₀.re]
    have hp1 : u ^ (2 * s₀ - 1).re ≤ u ^ (2 * R + 1) :=
      Real.rpow_le_rpow_of_exponent_le hu1.le hre
    calc ‖g u‖ * u ^ (2 * s₀ - 1).re
        ≤ (C * Real.exp (-c * u)) * (((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u)) :=
          mul_le_mul (hg_bd u hu) (hp1.trans (hpoly_exp u hu1)) (Real.rpow_nonneg hu0.le _) (by positivity)
      _ = C * ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * u) := by
          rw [show C * Real.exp (-c * u) * (((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u)) =
            C * ((m.factorial : ℝ) / (c / 2) ^ m) * (Real.exp (-c * u) * Real.exp ((c / 2) * u)) by ring,
            ← Real.exp_add]
          congr 2; ring
      _ ≤ 2 * C * ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * u) := by
          have hnn : 0 ≤ C * ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * u) := by positivity
          linarith
  have h_bound : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Set.Ioi 1)),
      ∀ s ∈ Metric.ball s₀ 1, ‖F' s u‖ ≤ bound u := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu s hs => ?_)
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    dsimp [F', bound, K]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu1.le)]
    have hsre : s.re ≤ R := by
      have hdist : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      have hlt : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      dsimp [R]; linarith [(abs_le.mp (hdist.trans hlt.le)).2, le_abs_self s₀.re]
    have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
    have hp_le : u ^ (2 * s - 1).re * Real.log u ≤ u ^ (2 * R + 1) := by
      have hre : (2 * s - 1).re ≤ 2 * R := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, Complex.one_re]; linarith
      calc u ^ (2 * s - 1).re * Real.log u
          ≤ u ^ (2 * R) * u := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu1.le hre)
            hlog_le (Real.log_nonneg hu1.le) (Real.rpow_nonneg hu0.le _)
        _ = u ^ (2 * R + 1) := by
            conv_lhs => arg 2; rw [← Real.rpow_one u]
            rw [← Real.rpow_add hu0]
    calc ‖g u‖ * (u ^ (2 * s - 1).re * (2 * Real.log u))
        = 2 * ‖g u‖ * (u ^ (2 * s - 1).re * Real.log u) := by ring
      _ ≤ 2 * (C * Real.exp (-c * u)) * (((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg_bd u hu) (by norm_num))
            (hp_le.trans (hpoly_exp u hu1))
            (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.log_nonneg hu1.le)) (by positivity)
      _ = 2 * C * ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * u) := by
          rw [show 2 * (C * Real.exp (-c * u)) * (((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u)) =
            2 * C * ((m.factorial : ℝ) / (c / 2) ^ m) * (Real.exp (-c * u) * Real.exp ((c / 2) * u)) by ring,
            ← Real.exp_add]
          congr 2; ring
  have h_diff : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Set.Ioi 1)),
      ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun z => F z u) (F' s u) s := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu s _ => ?_)
    have hu0 : (0 : ℝ) < u := by linarith [Set.mem_Ioi.mp hu]
    have hlin : HasDerivAt (fun z : ℂ => 2 * z - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℂ)).sub_const (1 : ℂ)
    have hcp : HasDerivAt (fun z : ℂ => (u : ℂ) ^ (2 * z - 1))
        ((u : ℂ) ^ (2 * s - 1) * Complex.log (u : ℂ) * 2) s :=
      (HasDerivAt.const_cpow hlin (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne')))
    have hcp' : HasDerivAt (fun z : ℂ => (u : ℂ) ^ (2 * z - 1))
        ((u : ℂ) ^ (2 * s - 1) * (2 * (Real.log u : ℂ))) s := by
      refine hcp.congr_deriv ?_
      rw [← Complex.ofReal_log hu0.le]; ring
    exact hcp'.const_mul (g u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

/-- Entireness of `s ↦ ∫_{u ∈ Ioc 0 1} g(u) * u^(2s - 1) du` whenever `‖g u‖ ≤ (C / u^2) * exp(-c / u)`. -/
private lemma theta_differentiable_Ioc_zero_one {g : ℝ → ℂ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hg_meas : AEStronglyMeasurable g ((volume : Measure ℝ).restrict (Set.Ioc 0 1)))
    (hg_bd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖g u‖ ≤ (C / u ^ 2) * Real.exp (-c / u)) :
    Differentiable ℂ (fun s : ℂ => ∫ u in Set.Ioc (0 : ℝ) 1, g u * (u : ℂ) ^ (2 * s - 1)) := by
  -- Change variable u = 1 / v (v ∈ Ioi 1): ∫_{Ioc 0 1} g(u) u^(2s - 1) du = ∫_{Ioi 1} g(v⁻¹) * v^(2(-s) - 1) dv!
  let gtilde : ℝ → ℂ := fun v => g v⁻¹
  have hgt_eq : (fun s : ℂ => ∫ u in Set.Ioc (0 : ℝ) 1, g u * (u : ℂ) ^ (2 * s - 1)) =
      fun s : ℂ => ∫ v in Set.Ioi (1 : ℝ), gtilde v * (v : ℂ) ^ (2 * (-s) - 1) := by
    ext s
    let f : ℝ → ℝ := fun v => v⁻¹
    have himg : f '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, f]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hv⟩
      · rintro ⟨hy0, hy1⟩; exact ⟨y⁻¹, one_lt_inv₀ hy0 |>.mpr hy1, inv_inv y⟩
    have hderiv : ∀ v ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt f (-(v ^ 2)⁻¹) (Set.Ioi 1) v := fun v hv =>
      (hasDerivAt_inv (by linarith [Set.mem_Ioi.mp hv])).hasDerivWithinAt
    have hinj : Set.InjOn f (Set.Ioi 1) := fun _ _ _ _ h => inv_injective h
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun u : ℝ => g u * (u : ℂ) ^ (2 * s - 1))
    rw [himg, ← integral_Ioc_eq_integral_Ioo] at hch
    rw [hch]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv1 : (1 : ℝ) < v := hv
    have hv0 : (0 : ℝ) < v := by linarith
    rw [Complex.real_smul, abs_neg, abs_of_pos (by positivity)]
    dsimp [f, gtilde]
    have hcp : ((v⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) = (v : ℂ) ^ (-(2 * s - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hv0).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0.ne'),
        ← Complex.ofReal_log (inv_pos.mpr hv0).le, ← Complex.ofReal_log hv0.le, Real.log_inv]
      congr 1; push_cast; ring
    have hv2 : (((v ^ 2)⁻¹ : ℝ) : ℂ) * (v : ℂ) ^ (-(2 * s - 1)) = (v : ℂ) ^ (2 * (-s) - 1) := by
      have h1 : (((v ^ 2)⁻¹ : ℝ) : ℂ) = (v : ℂ) ^ (-2 : ℂ) := by
        rw [Complex.cpow_neg, Complex.cpow_two, Complex.ofReal_inv, Complex.ofReal_pow]
      rw [h1, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv0.ne')]
      congr 1; ring
    rw [hcp, mul_left_comm, hv2]
  rw [hgt_eq]
  have hgt_meas : AEStronglyMeasurable gtilde ((volume : Measure ℝ).restrict (Set.Ioi 1)) := by
    have hmeas_inv : Measurable (fun v : ℝ => v⁻¹) := measurable_inv
    -- Pushforward / quasi-measure-preserving via measurable diffeomorphism on Ioi 1
    have hmap : QuasiMeasurePreserving (fun v : ℝ => v⁻¹)
        ((volume : Measure ℝ).restrict (Set.Ioi 1)) ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) := by
      refine ⟨hmeas_inv.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      -- s ∩ Ioc 0 1 has volume 0 => (inv ⁻¹' s) ∩ Ioi 1 has volume 0 via addHaar_preimage_inv / change of vars
      have himg_zero : volume (s ∩ Set.Ioo (0 : ℝ) 1) = 0 :=
        measure_mono_null (Set.inter_subset_inter_right s Set.Ioo_subset_Ioc_self)
          (by simpa [Measure.restrict_apply hs] using h0)
      have hpre : (fun v : ℝ => v⁻¹) ⁻¹' s ∩ Set.Ioi (1 : ℝ) =
          (fun v : ℝ => v⁻¹) '' (s ∩ Set.Ioo (0 : ℝ) 1) := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨hvs, hv1⟩
          exact ⟨v⁻¹, ⟨hvs, inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hv1⟩, inv_inv v⟩
        · rintro ⟨u, ⟨hus, hu0, hu1⟩, rfl⟩
          exact ⟨by simpa [inv_inv] using hus, one_lt_inv₀ hu0 |>.mpr hu1⟩
      rw [Measure.map_apply hmeas_inv hs, Measure.restrict_apply (hmeas_inv hs), hpre]
      have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := s ∩ Set.Ioo (0 : ℝ) 1)
        (hs.inter measurableSet_Ioo)
        (fun u hu => (hasDerivAt_inv hu.2.1.ne').hasDerivWithinAt)
        (fun _ _ _ _ h => inv_injective h) (fun _ => (1 : ENNReal))
      simpa [setLIntegral_one, Measure.restrict_eq_zero.mpr himg_zero] using h1
    exact hg_meas.comp_quasiMeasurePreserving hmap
  have hgt_bd : ∀ v ∈ Set.Ioi (1 : ℝ), ‖gtilde v‖ ≤ (C * (8 / c ^ 2)) * Real.exp (-(c / 2) * v) := by
    intro v hv
    have hv1 : (1 : ℝ) < v := hv
    have hv0 : (0 : ℝ) < v := by linarith
    have hv_mem : v⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hv0, (inv_lt_one_of_one_lt₀ hv1).le⟩
    have h1 := hg_bd v⁻¹ hv_mem
    have hsq_exp : v ^ 2 ≤ (8 / c ^ 2) * Real.exp ((c / 2) * v) := by
      have h2 := Real.pow_div_factorial_le_exp ((c / 2) * v) (by positivity) 2
      have h2' : (c / 2) ^ 2 * v ^ 2 / 2 ≤ Real.exp ((c / 2) * v) := by
        simpa [mul_pow] using h2
      have hpos : (0 : ℝ) < (c / 2) ^ 2 := by positivity
      calc v ^ 2 = ((c / 2) ^ 2 * v ^ 2 / 2) * (8 / c ^ 2) := by field_simp [hc.ne']; ring
        _ ≤ Real.exp ((c / 2) * v) * (8 / c ^ 2) :=
            mul_le_mul_of_nonneg_right h2' (by positivity)
        _ = (8 / c ^ 2) * Real.exp ((c / 2) * v) := by ring
    dsimp [gtilde]
    calc ‖g v⁻¹‖ ≤ (C / (v⁻¹) ^ 2) * Real.exp (-c / v⁻¹) := h1
      _ = C * v ^ 2 * Real.exp (-c * v) := by rw [inv_pow, div_inv_eq_mul, div_inv_eq_mul]
      _ ≤ C * ((8 / c ^ 2) * Real.exp ((c / 2) * v)) * Real.exp (-c * v) := by
          gcongr
      _ = (C * (8 / c ^ 2)) * Real.exp (-(c / 2) * v) := by
          rw [show C * ((8 / c ^ 2) * Real.exp ((c / 2) * v)) * Real.exp (-c * v) =
            (C * (8 / c ^ 2)) * (Real.exp ((c / 2) * v) * Real.exp (-c * v)) by ring,
            ← Real.exp_add]
          congr 2; ring
  have hdiff := theta_differentiable_Ioi_one (mul_pos hC (by positivity : 0 < 8 / c ^ 2))
    (half_pos hc) hgt_meas hgt_bd
  exact hdiff.comp differentiable_neg

private lemma theta_charEval_zero_eq_zero_of_ne_one {q : ℕ} [NeZero q] {χ : hecke_Char q}
    (hχ : χ ≠ 1) : hecke_charEval χ 0 = 0 := by
  rw [hecke_charEval_eq_zero_iff]
  intro hcop
  have hu : IsUnit (q : Cyc5) := by
    rcases hcop with ⟨a, b, hab⟩
    rw [mul_zero, zero_add] at hab
    exact isUnit_iff_exists_inv.mpr ⟨b, by rw [mul_comm, hab]⟩
  have hnorm : cyc5Norm (q : Cyc5) = 1 := (isUnit_iff_cyc5Norm_eq_one _).mp hu
  rw [cyc5Norm_natCast] at hnorm
  have hq1 : q = 1 := by
    rcases lt_trichotomy q 1 with hlt | heq | hgt
    · exact absurd (Nat.lt_one_iff.mp hlt) (NeZero.ne q)
    · exact heq
    · have : 1 < q ^ 4 := one_lt_pow₀ hgt (by decide : 4 ≠ 0)
      omega
  subst hq1
  apply hχ
  ext u
  rw [MulChar.one_apply_coe]
  have hsub : Subsingleton (hecke_Mod 1) := ⟨fun a b => by
    apply hecke_Mod.ext <;> exact Subsingleton.elim _ _⟩
  have hu1 : (u : hecke_Mod 1) = 1 := Subsingleton.elim _ _
  rw [hu1, map_one]

set_option maxHeartbeats 400000 in
/-- **Qualitative Analytic Continuation of `(s - 1) * ζ_{ℚ(ζ₅)}(s)` to `Re(s) > 0`**. -/
theorem theta_zeta_continuation :
    ∃ zetaMul : ℂ → ℂ,
      DifferentiableOn ℂ zetaMul {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → zetaMul s = (s - 1) * hecke_LSeries 1 1 0 0 0 s := by
  let L : ℝ := 4 * Real.log phi
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_pos phi_gt_one]
  let g_hi : ℝ → ℂ := fun u =>
    ∫ l in Set.Ioc (0 : ℝ) L,
      (heckeTheta 1 1 (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - 1)
  let g_lo : ℝ → ℂ := fun u =>
    ∫ l in Set.Ioc (0 : ℝ) L,
      (heckeTheta 1 1 (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) -
        ((thetaDensityConst / u ^ 2 : ℝ) : ℂ))
  -- Both I_hi(s) = ∫_{u > 1} g_hi(u) u^(2s - 1) and I_lo(s) = ∫_{0 < u ≤ 1} g_lo(u) u^(2s - 1) are entire!
  let I_hi : ℂ → ℂ := fun s => ∫ u in Set.Ioi (1 : ℝ), g_hi u * (u : ℂ) ^ (2 * s - 1)
  let I_lo : ℂ → ℂ := fun s => ∫ u in Set.Ioc (0 : ℝ) 1, g_lo u * (u : ℂ) ^ (2 * s - 1)
  let N : ℂ → ℂ := fun s =>
    (s - 1) * (I_hi s + I_lo s) + (L : ℂ) * ((thetaDensityConst : ℂ) / 2 - (s - 1) / (2 * s))
  let zetaMul : ℂ → ℂ := fun s =>
    N s / (10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2)
  -- Check continuity of g_hi and g_lo on u > 0
  have hcont_th := theta_continuousOn_heckeTheta 1 1
  have hcont_ghi : ContinuousOn g_hi (Set.Ioi 0) := theta_continuousOn_l_integral 1 1 1
  have hcont_glo : ContinuousOn g_lo (Set.Ioi 0) := by
    have heq : ∀ u ∈ Set.Ioi (0 : ℝ),
        g_lo u = g_hi u + (L : ℂ) * (1 - ((thetaDensityConst / u ^ 2 : ℝ) : ℂ)) := by
      intro u _
      dsimp [g_lo, g_hi]
      have hdiff : ∀ l ∈ Set.Ioc (0 : ℝ) L,
          heckeTheta 1 1 (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) -
            ((thetaDensityConst / u ^ 2 : ℝ) : ℂ) =
          (heckeTheta 1 1 (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - 1) +
            (1 - ((thetaDensityConst / u ^ 2 : ℝ) : ℂ)) := fun _ _ => by ring
      rw [setIntegral_congr_fun measurableSet_Ioc hdiff, integral_add]
      · rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hL.le, Complex.real_smul]
      · refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
        exact (hcont_th.comp (continuousOn_const.prodMk continuousOn_id)
          (fun l hl => ⟨‹u ∈ Set.Ioi 0›, hl⟩)).sub continuousOn_const
      · exact integrableOn_const (by simp)
    refine ContinuousOn.congr ?_ heq
    refine hcont_ghi.add (continuousOn_const.mul (continuousOn_const.sub ?_))
    exact Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_const.div (continuousOn_id.pow 2) fun u hu => (pow_pos hu 2).ne')
      (Set.mapsTo_univ _ _)
  -- Exponential decay bounds on g_hi and g_lo from Cyc5Theta1
  obtain ⟨C1, c1, hC1, hc1, hbd1⟩ := theta_heckeTheta_large_u 1 1
  have hg_hi_bd : ∀ u ∈ Set.Ioi (1 : ℝ), ‖g_hi u‖ ≤ (L * C1) * Real.exp (-c1 * u) := by
    intro u hu
    have hch0 : hecke_charEval (1 : hecke_Char 1) 0 = 1 := by
      rw [hecke_charEval_principal]; simp [isCoprime_one_right]
    dsimp [g_hi]
    calc ‖∫ l in Set.Ioc (0 : ℝ) L, _‖
        ≤ ∫ l in Set.Ioc (0 : ℝ) L,
            ‖heckeTheta 1 1 (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - 1‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _l in Set.Ioc (0 : ℝ) L, C1 * Real.exp (-c1 * u) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc
            (fun l hl => by
              have h := hbd1 u l (Set.mem_Ioi.mp hu).le hl.1.le hl.2
              rwa [hch0] at h)
          exact ((hcont_th.comp
            (continuousOn_const.prodMk continuousOn_id)
            (fun l hl => ⟨by show (0 : ℝ) < u; linarith [Set.mem_Ioi.mp hu], hl⟩)).sub
            continuousOn_const).norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      _ = (L * C1) * Real.exp (-c1 * u) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hL.le, smul_eq_mul]; ring
  obtain ⟨C2, c2, hC2, hc2, hbd2⟩ := theta_heckeTheta_small_u 1 1
  have htot1 : cTotientNat 1 = 1 := by
    have h := hecke_sum_completeRep_charEval 1 (1 : hecke_Char 1)
    simp only [↓reduceIte] at h
    have hcard := hecke_card_completeRep 1
    have h1 : (hecke_completeRep 1).card = 1 := by simpa using hcard
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
    rw [hr, Finset.sum_singleton, hecke_charEval_principal] at h
    simp only [Nat.cast_one, isCoprime_one_right, ↓reduceIte] at h
    exact_mod_cast h.symm
  have hg_lo_bd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖g_lo u‖ ≤ ((L * C2) / u ^ 2) * Real.exp (-c2 / u) := by
    intro u ⟨hu0, hu1⟩
    dsimp [g_lo]
    calc ‖∫ l in Set.Ioc (0 : ℝ) L, _‖
        ≤ ∫ l in Set.Ioc (0 : ℝ) L,
            ‖heckeTheta 1 1 (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) -
              ((thetaDensityConst / u ^ 2 : ℝ) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _l in Set.Ioc (0 : ℝ) L, (C2 / u ^ 2) * Real.exp (-c2 / u) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc
            (fun l hl => by
              have h := hbd2 u l hu0 hu1 hl.1.le hl.2
              simpa [htot1] using h)
          exact ((hcont_th.comp
            (continuousOn_const.prodMk continuousOn_id)
            (fun l hl => ⟨hu0, hl⟩)).sub continuousOn_const).norm.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
      _ = ((L * C2) / u ^ 2) * Real.exp (-c2 / u) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hL.le, smul_eq_mul]; ring
  have hdiff_hi : Differentiable ℂ I_hi :=
    theta_differentiable_Ioi_one (mul_pos hL hC1) hc1
      ((hcont_ghi.mono (t := Set.Ioi 1)
        (fun u hu => by show (0 : ℝ) < u; linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
        measurableSet_Ioi) hg_hi_bd
  have hdiff_lo : Differentiable ℂ I_lo :=
    theta_differentiable_Ioc_zero_one (mul_pos hL hC2) hc2
      ((hcont_glo.mono (t := Set.Ioc 0 1) (fun u hu => hu.1)).aestronglyMeasurable
        measurableSet_Ioc) hg_lo_bd
  refine ⟨zetaMul, ?_, ?_⟩
  · -- DifferentiableOn zetaMul {s | 0 < s.re}
    intro s hs
    have hsre : 0 < s.re := hs
    have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hsre; exact lt_irrefl 0 hsre
    have hden_ne : 10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_)
        (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos hsre))
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    have hnum_diff : DifferentiableAt ℂ N s := by
      have h1 : DifferentiableAt ℂ I_hi s := hdiff_hi.differentiableAt
      have h2 : DifferentiableAt ℂ I_lo s := hdiff_lo.differentiableAt
      have h3 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
        differentiableAt_id.sub (differentiableAt_const (1 : ℂ))
      have h4 : DifferentiableAt ℂ (fun z : ℂ => 2 * z) s :=
        (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
      have h5 : DifferentiableAt ℂ (fun z : ℂ => (z - 1) / (2 * z)) s :=
        h3.div h4 (mul_ne_zero (by norm_num) hs0)
      have h6 : DifferentiableAt ℂ (fun z : ℂ => (L : ℂ) * ((thetaDensityConst : ℂ) / 2 - (z - 1) / (2 * z))) s :=
        (differentiableAt_const (L : ℂ)).mul ((differentiableAt_const ((thetaDensityConst : ℂ) / 2)).sub h5)
      exact (h3.mul (h1.add h2)).add h6
    have hden_diff : DifferentiableAt ℂ
        (fun z : ℂ => 10 * (Real.pi : ℂ) ^ (-2 * z) * (Complex.Gamma z) ^ 2) s := by
      refine DifferentiableAt.mul ?_ ?_
      · refine DifferentiableAt.const_mul ?_ 10
        exact ((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      · refine (Complex.differentiableAt_Gamma s fun m hm => ?_).pow 2
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (hnum_diff.div hden_diff hden_ne).differentiableWithinAt
  · -- Agreement with (s - 1) * hecke_LSeries 1 1 0 0 0 s for Re(s) > 1
    intro s hs
    have hch0 : hecke_charEval (1 : hecke_Char 1) 0 = 1 := by
      rw [hecke_charEval_principal]; simp [isCoprime_one_right]
    have hunit1 : ∀ u : Cyc5, IsUnit u → hecke_charEval (1 : hecke_Char 1) u = 1 := fun u _ => by
      rw [hecke_charEval_principal]; simp [isCoprime_one_right]
    have hmellin := theta_mellin_eq_LSeries 1 1 hunit1 hs
    simp only [hch0] at hmellin
    have hM_eq : I_hi s + I_lo s + (L : ℂ) * ((thetaDensityConst : ℂ) / (2 * (s - 1)) - 1 / (2 * s)) =
        ∫ u in Set.Ioi (0 : ℝ), g_hi u * (u : ℂ) ^ (2 * s - 1) := by
      -- Split Ioi 0 = Ioc 0 1 ∪ Ioi 1
      have h_int_hi : IntegrableOn (fun u : ℝ => g_hi u * (u : ℂ) ^ (2 * s - 1)) (Set.Ioi 1) := by
        -- Directly bound by C * exp(-c1 u) * u^(2 s.re - 1)
        let m : ℕ := ⌈max (2 * s.re - 1) 0⌉₊
        have hdom : IntegrableOn (fun u : ℝ =>
            (L * C1 * ((m.factorial : ℝ) / (c1 / 2) ^ m)) * Real.exp (-(c1 / 2) * u)) (Set.Ioi 1) :=
          (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul _
        refine hdom.mono' (((hcont_ghi.mono (t := Set.Ioi 1)
          (fun u hu => by show (0 : ℝ) < u; linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
          measurableSet_Ioi).mul ((Complex.continuous_ofReal.continuousOn.cpow_const fun u hu =>
            Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
            measurableSet_Ioi)) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
        have hu1 : (1 : ℝ) < u := hu
        have hu0 : (0 : ℝ) < u := by linarith
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hre : (2 * s - 1).re ≤ (m : ℝ) := by
          have : (2 * s - 1).re = 2 * s.re - 1 := by simp
          rw [this]; exact (le_max_left _ _).trans (Nat.le_ceil _)
        have hpow : u ^ (2 * s - 1).re ≤ ((m.factorial : ℝ) / (c1 / 2) ^ m) * Real.exp ((c1 / 2) * u) := by
          have h1' : u ^ (2 * s - 1).re ≤ u ^ m := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hu1.le hre
          have h2' := Real.pow_div_factorial_le_exp ((c1 / 2) * u) (by positivity) m
          rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)] at h2'
          have h3' : u ^ m ≤ ((m.factorial : ℝ) / (c1 / 2) ^ m) * Real.exp ((c1 / 2) * u) := by
            have hpos : (0 : ℝ) < (c1 / 2) ^ m := by positivity
            calc u ^ m = ((c1 / 2) ^ m * u ^ m) / (c1 / 2) ^ m := by field_simp [hpos.ne']
              _ ≤ (Real.exp ((c1 / 2) * u) * (m.factorial : ℝ)) / (c1 / 2) ^ m := by gcongr
              _ = _ := by ring
          exact h1'.trans h3'
        calc ‖g_hi u‖ * u ^ (2 * s - 1).re
            ≤ (L * C1 * Real.exp (-c1 * u)) * (((m.factorial : ℝ) / (c1 / 2) ^ m) * Real.exp ((c1 / 2) * u)) :=
              mul_le_mul (hg_hi_bd u hu) hpow (Real.rpow_nonneg hu0.le _) (by positivity)
          _ = (L * C1 * ((m.factorial : ℝ) / (c1 / 2) ^ m)) * Real.exp (-(c1 / 2) * u) := by
              rw [show L * C1 * Real.exp (-c1 * u) * (((m.factorial : ℝ) / (c1 / 2) ^ m) * Real.exp ((c1 / 2) * u)) =
                L * C1 * ((m.factorial : ℝ) / (c1 / 2) ^ m) * (Real.exp (-c1 * u) * Real.exp ((c1 / 2) * u)) by ring,
                ← Real.exp_add]; congr 2; ring
      have h_int_lo_rem : IntegrableOn (fun u : ℝ => g_lo u * (u : ℂ) ^ (2 * s - 1)) (Set.Ioc 0 1) := by
        have hdom : IntegrableOn (fun _u : ℝ => (L * C2) * ((2 : ℝ) / c2) ^ 2) (Set.Ioc (0 : ℝ) 1) :=
          integrableOn_const (by simp)
        refine hdom.mono' (((hcont_glo.mono (t := Set.Ioc 0 1) (fun u hu => hu.1)).aestronglyMeasurable
          measurableSet_Ioc).mul (((Complex.continuous_ofReal.continuousOn (s := Set.Ioc (0 : ℝ) 1)).cpow_const
            fun u hu => Complex.ofReal_mem_slitPlane.mpr hu.1).aestronglyMeasurable measurableSet_Ioc)) ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u ⟨hu0, hu1⟩ => ?_)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hre : 0 ≤ (2 * s - 1).re := by
          have : (2 * s - 1).re = 2 * s.re - 1 := by simp
          linarith
        have hu_le : u ^ (2 * s - 1).re ≤ 1 := Real.rpow_le_one hu0.le hu1 hre
        have hexp_le : (1 / u ^ 2) * Real.exp (-c2 / u) ≤ (2 / c2) ^ 2 := by
          have h2 := Real.pow_div_factorial_le_exp (c2 / u) (by positivity) 2
          rw [show -c2 / u = -(c2 / u) by ring, Real.exp_neg]
          have hpos : 0 < Real.exp (c2 / u) := Real.exp_pos _
          have hsq : (c2 / u) ^ 2 / 2 ≤ Real.exp (c2 / u) := by simpa using h2
          calc (1 / u ^ 2) * (Real.exp (c2 / u))⁻¹
              ≤ (1 / u ^ 2) * ((c2 / u) ^ 2 / 2)⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by positivity)
            _ = 2 / c2 ^ 2 := by field_simp [hu0.ne', hc2.ne']
            _ ≤ (2 / c2) ^ 2 := by rw [div_pow]; gcongr; norm_num
        calc ‖g_lo u‖ * u ^ (2 * s - 1).re
            ≤ ((L * C2 / u ^ 2) * Real.exp (-c2 / u)) * 1 :=
              mul_le_mul (hg_lo_bd u ⟨hu0, hu1⟩) hu_le (Real.rpow_nonneg hu0.le _) (by positivity)
          _ = (L * C2) * ((1 / u ^ 2) * Real.exp (-c2 / u)) := by ring
          _ ≤ (L * C2) * (2 / c2) ^ 2 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have h_int_pole : IntegrableOn (fun u : ℝ =>
          ((thetaDensityConst : ℂ) * (u : ℂ) ^ (2 * (s - 1) - 1) - (u : ℂ) ^ (2 * s - 1))) (Set.Ioc 0 1) := by
        have hp1 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (2 * (s - 1) - 1)) (Set.Ioc 0 1) := by
          have h1 := intervalIntegral.intervalIntegrable_cpow' (a := (0 : ℝ)) (b := 1) (r := 2 * (s - 1) - 1)
            (by simp; linarith)
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1
        have hp2 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (2 * s - 1)) (Set.Ioc 0 1) := by
          have h2 := intervalIntegral.intervalIntegrable_cpow' (a := (0 : ℝ)) (b := 1) (r := 2 * s - 1)
            (by simp; linarith)
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h2
        exact (hp1.const_mul _).sub hp2
      have h_pole_val :
          ∫ u in Set.Ioc (0 : ℝ) 1,
            ((thetaDensityConst : ℂ) * (u : ℂ) ^ (2 * (s - 1) - 1) - (u : ℂ) ^ (2 * s - 1)) =
          (thetaDensityConst : ℂ) / (2 * (s - 1)) - 1 / (2 * s) := by
        have hp1 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (2 * (s - 1) - 1)) (Set.Ioc 0 1) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
        have hp2 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (2 * s - 1)) (Set.Ioc 0 1) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
        rw [integral_sub (hp1.const_mul _) hp2, integral_const_mul]
        have hv1 : ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s - 1) - 1) = 1 / (2 * (s - 1)) := by
          rw [← intervalIntegral.integral_of_le zero_le_one,
            integral_cpow (Or.inl (by simp; linarith))]
          have hne : (2 * (s - 1) : ℂ) ≠ 0 := by
            intro h0
            have hre := congrArg Complex.re h0
            simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
              Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
            linarith
          have hexp : 2 * (s - 1) - 1 + 1 = 2 * (s - 1) := by ring
          rw [hexp, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
            Complex.zero_cpow hne, sub_zero, one_div]
        have hv2 : ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * s - 1) = 1 / (2 * s) := by
          rw [← intervalIntegral.integral_of_le zero_le_one,
            integral_cpow (Or.inl (by simp; linarith))]
          have hne : (2 * s : ℂ) ≠ 0 := by
            intro h0
            have hre := congrArg Complex.re h0
            simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
              Complex.zero_re] at hre
            linarith
          have hexp : 2 * s - 1 + 1 = 2 * s := by ring
          rw [hexp, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
            Complex.zero_cpow hne, sub_zero, one_div]
        rw [hv1, hv2]; ring
      have h_lo_split : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
          g_hi u * (u : ℂ) ^ (2 * s - 1) =
          g_lo u * (u : ℂ) ^ (2 * s - 1) +
            (L : ℂ) * ((thetaDensityConst : ℂ) * (u : ℂ) ^ (2 * (s - 1) - 1) - (u : ℂ) ^ (2 * s - 1)) := by
        intro u ⟨hu0, _⟩
        have hrel : g_hi u = g_lo u + (L : ℂ) * (((thetaDensityConst / u ^ 2 : ℝ) : ℂ) - 1) := by
          dsimp [g_hi, g_lo]
          have hd : ∀ l ∈ Set.Ioc (0 : ℝ) L,
              heckeTheta 1 1 (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) - 1 =
              (heckeTheta 1 1 (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) -
                ((thetaDensityConst / u ^ 2 : ℝ) : ℂ)) +
              (((thetaDensityConst / u ^ 2 : ℝ) : ℂ) - 1) := fun _ _ => by ring
          rw [setIntegral_congr_fun measurableSet_Ioc hd, integral_add]
          · rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hL.le, Complex.real_smul]
          · exact ((hcont_th.comp
              (continuousOn_const.prodMk continuousOn_id)
              (fun l hl => ⟨hu0, hl⟩)).sub continuousOn_const).integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          · exact integrableOn_const (by simp)
        rw [hrel]
        have hu2 : ((thetaDensityConst / u ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ (2 * s - 1) =
            (thetaDensityConst : ℂ) * (u : ℂ) ^ (2 * (s - 1) - 1) := by
          have hpow : (u : ℂ) ^ (2 * s - 1) = (u : ℂ) ^ (2 : ℂ) * (u : ℂ) ^ (2 * (s - 1) - 1) := by
            rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne')]; congr 1; ring
          rw [hpow, Complex.ofReal_div, Complex.ofReal_pow, Complex.cpow_two]
          have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
          field_simp [hne]
        linear_combination (L : ℂ) * hu2
      have h_int_lo_full : IntegrableOn (fun u : ℝ => g_hi u * (u : ℂ) ^ (2 * s - 1)) (Set.Ioc 0 1) :=
        (h_int_lo_rem.add (h_int_pole.const_mul (L : ℂ))).congr_fun
          (fun u hu => (h_lo_split u hu).symm) measurableSet_Ioc
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h_int_lo_full h_int_hi,
        setIntegral_congr_fun measurableSet_Ioc h_lo_split,
        integral_add h_int_lo_rem (h_int_pole.const_mul (L : ℂ)),
        integral_const_mul, h_pole_val]
      dsimp [I_hi, I_lo]; ring
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h, Complex.one_re] at hs; linarith)
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
    have hN_eq : N s = (s - 1) * (∫ u in Set.Ioi (0 : ℝ), g_hi u * (u : ℂ) ^ (2 * s - 1)) := by
      rw [← hM_eq]; dsimp [N]; field_simp [hs1, hs0]
    dsimp [zetaMul]
    rw [hN_eq, hmellin]
    have hden_ne : 10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_)
        (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos (by linarith)))
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    rw [show (s - 1) * (10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2 * hecke_LSeries 1 1 0 0 0 s) =
        (10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2) * ((s - 1) * hecke_LSeries 1 1 0 0 0 s) by ring]
    exact mul_div_cancel_left₀ _ hden_ne

/-- **Qualitative Analytic Continuation of `L(s, χ)` to `Re(s) > 0`** for any non-principal
unit-trivial character `χ : hecke_Char q`. -/
theorem theta_L_continuation (q : ℕ) [NeZero q] (χ : hecke_Char q)
    (hχ : χ ≠ 1) (hunit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) :
    ∃ LCont : ℂ → ℂ,
      DifferentiableOn ℂ LCont {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → LCont s = hecke_LSeries q χ 0 0 0 s := by
  let L : ℝ := 4 * Real.log phi
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_pos phi_gt_one]
  have hch0 : hecke_charEval χ 0 = 0 := theta_charEval_zero_eq_zero_of_ne_one hχ
  let g : ℝ → ℂ := fun u =>
    ∫ l in Set.Ioc (0 : ℝ) L, heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2)))
  let I_hi : ℂ → ℂ := fun s => ∫ u in Set.Ioi (1 : ℝ), g u * (u : ℂ) ^ (2 * s - 1)
  let I_lo : ℂ → ℂ := fun s => ∫ u in Set.Ioc (0 : ℝ) 1, g u * (u : ℂ) ^ (2 * s - 1)
  let LCont : ℂ → ℂ := fun s =>
    (I_hi s + I_lo s) / (10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2)
  have hcont_th := theta_continuousOn_heckeTheta q χ
  have hcont_g : ContinuousOn g (Set.Ioi 0) := by
    simpa [g, sub_zero] using theta_continuousOn_l_integral q χ 0
  obtain ⟨C1, c1, hC1, hc1, hbd1⟩ := theta_heckeTheta_large_u q χ
  have hg_hi_bd : ∀ u ∈ Set.Ioi (1 : ℝ), ‖g u‖ ≤ (L * C1) * Real.exp (-c1 * u) := by
    intro u hu
    dsimp [g]
    calc ‖∫ l in Set.Ioc (0 : ℝ) L, _‖
        ≤ ∫ l in Set.Ioc (0 : ℝ) L,
            ‖heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _l in Set.Ioc (0 : ℝ) L, C1 * Real.exp (-c1 * u) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc
            (fun l hl => by
              have h := hbd1 u l (Set.mem_Ioi.mp hu).le hl.1.le hl.2
              rwa [hch0, sub_zero] at h)
          exact (hcont_th.comp (continuousOn_const.prodMk continuousOn_id)
            (fun l hl => ⟨show (0 : ℝ) < u by linarith [Set.mem_Ioi.mp hu], hl⟩)).norm.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
      _ = (L * C1) * Real.exp (-c1 * u) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hL.le, smul_eq_mul]; ring
  obtain ⟨C2, c2, hC2, hc2, hbd2⟩ := theta_heckeTheta_small_u q χ
  have hg_lo_bd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖g u‖ ≤ ((L * C2) / u ^ 2) * Real.exp (-c2 / u) := by
    intro u ⟨hu0, hu1⟩
    dsimp [g]
    calc ‖∫ l in Set.Ioc (0 : ℝ) L, _‖
        ≤ ∫ l in Set.Ioc (0 : ℝ) L,
            ‖heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _l in Set.Ioc (0 : ℝ) L, (C2 / u ^ 2) * Real.exp (-c2 / u) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc
            (fun l hl => by
              have h := hbd2 u l hu0 hu1 hl.1.le hl.2
              simpa [hχ] using h)
          exact (hcont_th.comp (continuousOn_const.prodMk continuousOn_id)
            (fun l hl => ⟨hu0, hl⟩)).norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      _ = ((L * C2) / u ^ 2) * Real.exp (-c2 / u) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hL.le, smul_eq_mul]; ring
  have hdiff_hi : Differentiable ℂ I_hi :=
    theta_differentiable_Ioi_one (mul_pos hL hC1) hc1
      ((hcont_g.mono (t := Set.Ioi 1) (fun u hu => show (0 : ℝ) < u by linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
        measurableSet_Ioi) hg_hi_bd
  have hdiff_lo : Differentiable ℂ I_lo :=
    theta_differentiable_Ioc_zero_one (mul_pos hL hC2) hc2
      ((hcont_g.mono (t := Set.Ioc 0 1) (fun u hu => hu.1)).aestronglyMeasurable measurableSet_Ioc) hg_lo_bd
  refine ⟨LCont, ?_, ?_⟩
  · intro s hs
    have hsre : 0 < s.re := hs
    have hden_ne : 10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_)
        (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos hsre))
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    have hden_diff : DifferentiableAt ℂ
        (fun z : ℂ => 10 * (Real.pi : ℂ) ^ (-2 * z) * (Complex.Gamma z) ^ 2) s := by
      refine DifferentiableAt.mul ?_ ?_
      · refine DifferentiableAt.const_mul ?_ 10
        exact (differentiableAt_id.const_mul (-2 : ℂ)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      · refine (Complex.differentiableAt_Gamma s fun m hm => ?_).pow 2
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((hdiff_hi.differentiableAt.add hdiff_lo.differentiableAt).div hden_diff hden_ne).differentiableWithinAt
  · intro s hs
    have hmellin := theta_mellin_eq_LSeries q χ hunit hs
    simp only [hch0, sub_zero] at hmellin
    have h_int_hi : IntegrableOn (fun u : ℝ => g u * (u : ℂ) ^ (2 * s - 1)) (Set.Ioi 1) := by
      let m : ℕ := ⌈max (2 * s.re - 1) 0⌉₊
      have hdom : IntegrableOn (fun u : ℝ =>
          (L * C1 * ((m.factorial : ℝ) / (c1 / 2) ^ m)) * Real.exp (-(c1 / 2) * u)) (Set.Ioi 1) :=
        (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul _
      refine hdom.mono' (((hcont_g.mono (t := Set.Ioi 1)
          (fun u hu => show (0 : ℝ) < u by linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
        measurableSet_Ioi).mul ((Complex.continuous_ofReal.continuousOn.cpow_const fun u hu =>
          Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
          measurableSet_Ioi)) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      have hu1 : (1 : ℝ) < u := hu
      have hu0 : (0 : ℝ) < u := by linarith
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (2 * s - 1).re ≤ (m : ℝ) := by
        have : (2 * s - 1).re = 2 * s.re - 1 := by simp
        rw [this]; exact (le_max_left _ _).trans (Nat.le_ceil _)
      have hpow : u ^ (2 * s - 1).re ≤ ((m.factorial : ℝ) / (c1 / 2) ^ m) * Real.exp ((c1 / 2) * u) := by
        have h1' : u ^ (2 * s - 1).re ≤ u ^ m := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hu1.le hre
        have h2' := Real.pow_div_factorial_le_exp ((c1 / 2) * u) (by positivity) m
        rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)] at h2'
        have h3' : u ^ m ≤ ((m.factorial : ℝ) / (c1 / 2) ^ m) * Real.exp ((c1 / 2) * u) := by
          have hpos : (0 : ℝ) < (c1 / 2) ^ m := by positivity
          calc u ^ m = ((c1 / 2) ^ m * u ^ m) / (c1 / 2) ^ m := by field_simp [hpos.ne']
            _ ≤ (Real.exp ((c1 / 2) * u) * (m.factorial : ℝ)) / (c1 / 2) ^ m := by gcongr
            _ = _ := by ring
        exact h1'.trans h3'
      calc ‖g u‖ * u ^ (2 * s - 1).re
          ≤ (L * C1 * Real.exp (-c1 * u)) * (((m.factorial : ℝ) / (c1 / 2) ^ m) * Real.exp ((c1 / 2) * u)) :=
            mul_le_mul (hg_hi_bd u hu) hpow (Real.rpow_nonneg hu0.le _) (by positivity)
        _ = (L * C1 * ((m.factorial : ℝ) / (c1 / 2) ^ m)) * Real.exp (-(c1 / 2) * u) := by
            rw [show L * C1 * Real.exp (-c1 * u) * (((m.factorial : ℝ) / (c1 / 2) ^ m) * Real.exp ((c1 / 2) * u)) =
              L * C1 * ((m.factorial : ℝ) / (c1 / 2) ^ m) * (Real.exp (-c1 * u) * Real.exp ((c1 / 2) * u)) by ring,
              ← Real.exp_add]; congr 2; ring
    have h_int_lo : IntegrableOn (fun u : ℝ => g u * (u : ℂ) ^ (2 * s - 1)) (Set.Ioc 0 1) := by
      have hdom : IntegrableOn (fun _u : ℝ => (L * C2) * ((2 : ℝ) / c2) ^ 2) (Set.Ioc (0 : ℝ) 1) :=
        integrableOn_const (by simp)
      refine hdom.mono' (((hcont_g.mono (t := Set.Ioc 0 1) (fun u hu => hu.1)).aestronglyMeasurable
        measurableSet_Ioc).mul (((Complex.continuous_ofReal.continuousOn.mono (t := Set.Ioc 0 1)
          (Set.subset_univ _)).cpow_const fun u hu =>
          Complex.ofReal_mem_slitPlane.mpr hu.1).aestronglyMeasurable measurableSet_Ioc)) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u ⟨hu0, hu1⟩ => ?_)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : 0 ≤ (2 * s - 1).re := by
        have : (2 * s - 1).re = 2 * s.re - 1 := by simp
        linarith
      have hu_le : u ^ (2 * s - 1).re ≤ 1 := Real.rpow_le_one hu0.le hu1 hre
      have hexp_le : (1 / u ^ 2) * Real.exp (-c2 / u) ≤ (2 / c2) ^ 2 := by
        have h2 := Real.pow_div_factorial_le_exp (c2 / u) (by positivity) 2
        rw [show -c2 / u = -(c2 / u) by ring, Real.exp_neg]
        have hsq : (c2 / u) ^ 2 / 2 ≤ Real.exp (c2 / u) := by simpa using h2
        calc (1 / u ^ 2) * (Real.exp (c2 / u))⁻¹
            ≤ (1 / u ^ 2) * ((c2 / u) ^ 2 / 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by positivity)
          _ = 2 / c2 ^ 2 := by field_simp [hu0.ne', hc2.ne']
          _ ≤ (2 / c2) ^ 2 := by
            rw [div_pow]
            exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c2)
      calc ‖g u‖ * u ^ (2 * s - 1).re
          ≤ ((L * C2 / u ^ 2) * Real.exp (-c2 / u)) * 1 :=
            mul_le_mul (hg_lo_bd u ⟨hu0, hu1⟩) hu_le (Real.rpow_nonneg hu0.le _) (by positivity)
        _ = (L * C2) * ((1 / u ^ 2) * Real.exp (-c2 / u)) := by ring
        _ ≤ (L * C2) * (2 / c2) ^ 2 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hsum_int : I_hi s + I_lo s = ∫ u in Set.Ioi (0 : ℝ), g u * (u : ℂ) ^ (2 * s - 1) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h_int_lo h_int_hi, add_comm]
    dsimp [LCont]
    rw [hsum_int, hmellin]
    have hden_ne : 10 * (Real.pi : ℂ) ^ (-2 * s) * (Complex.Gamma s) ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_)
        (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos (by linarith)))
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    exact mul_div_cancel_left₀ _ hden_ne

/-! ### Section 4: Unconditional Non-Vanishing `L(1, χ) > 0` for Real Quadratic `χ` -/

private lemma theta_iteratedDeriv_re_ofReal {f : ℂ → ℂ} {r : ℝ} (_hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball 0 r) ∧
      ∀ t : ℝ, |t| < r →
        iteratedDeriv k (fun x : ℝ => (f (x : ℂ)).re) t = (iteratedDeriv k f (t : ℂ)).re := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa using hf, fun t _ => by simp⟩
  | succ k ih =>
    have hdiff_succ : DifferentiableOn ℂ (iteratedDeriv (k + 1) f) (Metric.ball 0 r) := by
      rw [iteratedDeriv_succ]; exact ih.1.deriv Metric.isOpen_ball
    refine ⟨hdiff_succ, fun t ht => ?_⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
    have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using ht
    have hdiff_k : DifferentiableAt ℂ (iteratedDeriv k f) (t : ℂ) :=
      ih.1.differentiableAt (hopen.mem_nhds hmem)
    have hev : iteratedDeriv k (fun x : ℝ => (f (x : ℂ)).re) =ᶠ[𝓝 t]
        (fun x : ℝ => (iteratedDeriv k f (x : ℂ)).re) := by
      have hopenR : IsOpen {x : ℝ | |x| < r} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopenR.mem_nhds ht] with x hx
      exact ih.2 x hx
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    have hd1 : HasDerivAt (fun x : ℝ => iteratedDeriv k f (x : ℂ))
        (deriv (iteratedDeriv k f) (t : ℂ)) t :=
      hdiff_k.hasDerivAt.comp_ofReal
    have hd2 : HasDerivAt (fun x : ℝ => Complex.reCLM (iteratedDeriv k f (x : ℂ)))
        (Complex.reCLM (deriv (iteratedDeriv k f) (t : ℂ))) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd1
    simpa [Complex.reCLM_apply] using hd2.deriv

private lemma theta_re_eq_tsum_iteratedDeriv {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {w : ℝ} (hw : |w| < r) :
    HasSum (fun k : ℕ => (iteratedDeriv k (fun x : ℝ => (f (x : ℂ)).re) 0 / (k.factorial : ℝ)) * w ^ k)
      (f (w : ℂ)).re := by
  have hw_mem : (w : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hsumC := Complex.hasSum_taylorSeries_on_ball hf hw_mem
  have hre := Complex.reCLM.hasSum hsumC
  refine hre.congr_fun fun k => ?_
  simp only [Complex.reCLM_apply, smul_eq_mul, sub_zero]
  have h0 : iteratedDeriv k (fun x : ℝ => (f (x : ℂ)).re) 0 = (iteratedDeriv k f 0).re :=
    (theta_iteratedDeriv_re_ofReal hr hf k).2 0 (by simpa using hr)
  have hc : ((k.factorial : ℕ) : ℂ)⁻¹ * (w : ℂ) ^ k = (((k.factorial : ℝ)⁻¹ * w ^ k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h0, ← mul_assoc, hc, Complex.re_ofReal_mul]
  ring

open scoped Classical in
/-- **Unconditional Non-Vanishing `L(1, χ) > 0`** for every real non-principal unit-trivial
quadratic character `χ : hecke_Char q`. -/
theorem theta_hecke_L_one_pos_of_cont (q : ℕ) [NeZero q] (χ : hecke_Char q)
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (hunit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1)
    (L : ℂ → ℂ) (hcont : ContinuousAt L 1)
    (heq : ∀ s : ℂ, 1 < s.re → L s = hecke_LSeries q χ 0 0 0 s) :
    0 < (L 1).re ∧ L 1 ≠ 0 := by
  obtain ⟨zetaMul, hzeta_diff, hzeta_eq⟩ := theta_zeta_continuation
  obtain ⟨LCont, hL_diff, hL_eq⟩ := theta_L_continuation q χ hχ hunit
  have hLCont_cont : ContinuousAt LCont 1 :=
    (hL_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (0 : ℝ) < (1 : ℂ).re))).continuousAt
  have ht1 : Tendsto (fun n : ℕ => ((1 + (1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
  -- Step 1: L 1 = LCont 1 via limit along σ → 1⁺
  have hL_eq_1 : L 1 = LCont 1 := by
    have hL1 := hcont.tendsto.comp ht1
    have hL2 := hLCont_cont.tendsto.comp ht1
    refine tendsto_nhds_unique hL1 (hL2.congr fun n => ?_)
    dsimp [Function.comp_apply]
    have hre : (1 : ℝ) < (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_re]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [hL_eq _ hre, heq _ hre]
  -- Step 2: L 1 is real and nonnegative (from exp ∘ hecke_logSum on σ > 1)
  have hL_real_nn : (L 1).im = 0 ∧ 0 ≤ (L 1).re := by
    have hvals : ∀ n : ℕ, (L ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)).im = 0 ∧
        0 ≤ (L ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re := by
      intro n
      have hσ : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hre : (1 : ℝ) < (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re := by
        rw [Complex.ofReal_re]; exact hσ
      rw [heq _ hre, hecke_LSeries_eq_exp_logSum q χ 0 0 0 hre,
        hecke_logSum_real_of_real_quad χ hsq (hunit _ isUnit_negZeta) (hunit _ isUnit_phiUnit) hσ,
        ← Complex.ofReal_exp]
      exact ⟨Complex.ofReal_im _, (Real.exp_pos _).le⟩
    have him := tendsto_nhds_unique ((Complex.continuous_im.tendsto (L 1)).comp (hcont.tendsto.comp ht1))
      (tendsto_const_nhds.congr fun n => (hvals n).1.symm)
    have hre : 0 ≤ (L 1).re :=
      ge_of_tendsto ((Complex.continuous_re.tendsto (L 1)).comp (hcont.tendsto.comp ht1))
        (Eventually.of_forall fun n => (hvals n).2)
    exact ⟨him, hre⟩
  -- Step 3: Rule out LCont 1 = 0 via Landau's power series positivity argument
  have hne : LCont 1 ≠ 0 := by
    intro hzero
    let G0 : ℂ → ℂ := fun s => zetaMul s * dslope LCont 1 s
    have hG0_diff : DifferentiableOn ℂ G0 {s : ℂ | 0 < s.re} := by
      refine hzeta_diff.mul ?_
      exact (Complex.differentiableOn_dslope (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
        (by simp : (0 : ℝ) < (1 : ℂ).re))).mpr hL_diff
    have hG0_eq : ∀ s : ℂ, 1 < s.re → G0 s = hecke_LSeries 1 1 0 0 0 s * hecke_LSeries q χ 0 0 0 s := by
      intro s hs
      have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; exact lt_irrefl 1 hs
      dsimp [G0]
      rw [dslope_of_ne _ hs1, slope_def_field, hzero, sub_zero, hzeta_eq s hs, hL_eq s hs]
      have hne1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hne1]
    -- Translate to w = 2 - s on Metric.ball 0 2
    let F_G : ℂ → ℂ := fun w => G0 (2 - w)
    have hFG_diff : DifferentiableOn ℂ F_G (Metric.ball 0 2) := by
      refine hG0_diff.comp (differentiableOn_const 2 |>.sub differentiableOn_id) fun w hw => ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hre : |w.re| < 2 := (Complex.abs_re_le_norm w).trans_lt hw
      show 0 < (2 - w).re
      simp only [Complex.sub_re, Complex.re_ofNat]
      linarith [(abs_lt.mp hre).2]
    let F_L2 : ℂ → ℂ := fun w => hecke_LSeries q 1 0 0 0 (4 - 2 * w)
    have hFL2_diff : DifferentiableOn ℂ F_L2 (Metric.ball 0 (3 / 2)) := by
      refine (hecke_LSeries_differentiableOn q 1 0 0 0).comp
        (differentiableOn_const 4 |>.sub (differentiableOn_const 2 |>.mul differentiableOn_id))
        fun w hw => ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hre : |w.re| < 3 / 2 := (Complex.abs_re_le_norm w).trans_lt hw
      show 1 < (4 - 2 * w).re
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith [(abs_lt.mp hre).2]
    have hderiv_agree : ∀ k : ℕ,
        iteratedDeriv k (fun x : ℝ => (F_G (x : ℂ)).re) 0 =
        iteratedDeriv k (fun x : ℝ =>
          (hecke_LSeries 1 1 0 0 0 ((2 - x : ℝ) : ℂ) * hecke_LSeries q χ 0 0 0 ((2 - x : ℝ) : ℂ)).re) 0 := by
      intro k
      refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
      have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds (by norm_num : |(0 : ℝ)| < 1)] with x hx
      have hre : 1 < (2 - (x : ℂ)).re := by
        simp only [Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re]
        linarith [(abs_lt.mp hx).2]
      dsimp [F_G]
      rw [hG0_eq _ hre]
      have hcast : (2 : ℂ) - (x : ℂ) = ((2 - x : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
    have hL2_fn_eq : (fun x : ℝ => (F_L2 (x : ℂ)).re) =
        fun x : ℝ => (hecke_LSeries q 1 0 0 0 ((4 - 2 * x : ℝ) : ℂ)).re := by
      ext x
      have hcast : (4 : ℂ) - 2 * (x : ℂ) = ((4 - 2 * x : ℝ) : ℂ) := by push_cast; rfl
      dsimp [F_L2]; rw [hcast]
    have h2fac := hecke_twoFactor_iteratedDeriv_ge χ hsq (hunit _ isUnit_negZeta) (hunit _ isUnit_phiUnit)
    -- Every real w ∈ (0, 3/2) satisfies (F_L2 w).re ≤ (F_G (3/2)).re
    have hbound_L2 : ∀ δ : ℝ, 0 < δ → δ < 1 →
        (hecke_LSeries q 1 0 0 0 ((1 + δ : ℝ) : ℂ)).re ≤ (F_G ((3 / 2 : ℝ) : ℂ)).re := by
      intro δ hδ0 hδ1
      let w : ℝ := 3 / 2 - δ / 2
      have hw0 : 0 < w := by dsimp [w]; linarith
      have hw_lt : |w| < 3 / 2 := by rw [abs_of_pos hw0]; dsimp [w]; linarith
      have hsumG := theta_re_eq_tsum_iteratedDeriv (by norm_num : (0 : ℝ) < 2) hFG_diff
        (w := (3 / 2 : ℝ)) (by norm_num)
      have hsumL2 := theta_re_eq_tsum_iteratedDeriv (by norm_num : (0 : ℝ) < 3 / 2) hFL2_diff hw_lt
      have heq_s : (4 : ℂ) - 2 * (w : ℂ) = ((1 + δ : ℝ) : ℂ) := by
        dsimp [w]; push_cast; ring
      rw [← heq_s]
      change (F_L2 (w : ℂ)).re ≤ (F_G ((3 / 2 : ℝ) : ℂ)).re
      rw [← hsumL2.tsum_eq, ← hsumG.tsum_eq]
      refine hsumL2.summable.tsum_le_tsum (fun k => ?_) hsumG.summable
      rw [hL2_fn_eq, hderiv_agree k]
      have hnn := h2fac.2.1 k
      have hle := h2fac.2.2 k
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      calc (iteratedDeriv k (fun x : ℝ => (hecke_LSeries q 1 0 0 0 ((4 - 2 * x : ℝ) : ℂ)).re) 0 /
              (k.factorial : ℝ)) * w ^ k
          ≤ (iteratedDeriv k (fun x : ℝ =>
              (hecke_LSeries 1 1 0 0 0 ((2 - x : ℝ) : ℂ) * hecke_LSeries q χ 0 0 0 ((2 - x : ℝ) : ℂ)).re) 0 /
              (k.factorial : ℝ)) * w ^ k := by gcongr
        _ ≤ (iteratedDeriv k (fun x : ℝ =>
              (hecke_LSeries 1 1 0 0 0 ((2 - x : ℝ) : ℂ) * hecke_LSeries q χ 0 0 0 ((2 - x : ℝ) : ℂ)).re) 0 /
              (k.factorial : ℝ)) * (3 / 2 : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0.le (by dsimp [w]; linarith) k) ?_
            exact div_nonneg (hnn.trans hle) hfac_pos.le
    -- Meanwhile hecke_LSeries q 1 0 0 0 (1 + δ) = hecke_LSeries 1 1 0 0 0 (1 + δ) * ∏_{p|q} (1 - N(p)^(-(1+δ)))
    -- is UNBOUNDED as δ → 0⁺!
    have hq_ne : (q : Cyc5) ≠ 0 := by
      intro h0
      have := congrArg Cyc5.c0 h0
      simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
      exact NeZero.ne q (by exact_mod_cast this)
    let P := (cPrimeDivisors (q : Cyc5)).filter (fun p => ¬ p ∣ ((1 : ℕ) : Cyc5))
    let c_q : ℝ := (4 / 5 : ℝ) ^ P.card
    have hc_q : 0 < c_q := by dsimp [c_q]; positivity
    obtain ⟨N, hN⟩ := sum_inv_cyc5Norm_unbounded ((|(F_G ((3 / 2 : ℝ) : ℂ)).re| + 1) / c_q + 1)
    -- By continuity of δ ↦ ∑_{x ∈ cPrimaryBall N} N(x)^(-(1+δ)) at δ = 0, pick small δ ∈ (0, 1)
    have hcont_fin : Continuous (fun δ : ℝ =>
        ∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + δ))) := by
      have hterm : ∀ x ∈ cPrimaryBall N, Continuous (fun δ : ℝ => (cyc5Norm x : ℝ) ^ (-(1 + δ))) := by
        intro x hx
        have hpos : (0 : ℝ) < (cyc5Norm x : ℝ) := by
          exact_mod_cast cyc5Norm_pos (mem_cPrimaryBall.mp hx).1.1
        exact continuous_const.rpow (continuous_const.add continuous_id).neg (fun _ => Or.inl hpos.ne')
      exact Finset.induction_on (cPrimaryBall N)
        (by simp; exact continuous_const)
        (fun a s ha ih hterm' => by
          simp_rw [Finset.sum_insert ha]
          exact (hterm' a (Finset.mem_insert_self a s)).add
            (ih fun x hx => hterm' x (Finset.mem_insert_of_mem hx))) hterm
    have ht_zero : Tendsto (fun δ : ℝ => ∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + δ)))
        (𝓝 0) (𝓝 (∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ)⁻¹)) := by
      have h0 : (∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + (0 : ℝ)))) =
          ∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun x _ => by rw [add_zero, Real.rpow_neg_one]
      rw [← h0]; exact hcont_fin.tendsto 0
    have hev_gt : ∀ᶠ δ : ℝ in 𝓝 0,
        (|(F_G ((3 / 2 : ℝ) : ℂ)).re| + 1) / c_q <
          ∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + δ)) :=
      ht_zero.eventually (lt_mem_nhds (by linarith))
    rcases Metric.mem_nhds_iff.mp hev_gt with ⟨ε, hε, hball⟩
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_mem : δ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hsum_big : (|(F_G ((3 / 2 : ℝ) : ℂ)).re| + 1) / c_q <
        ∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + δ)) := hball hδ_mem
    -- Relate hecke_LSeries q 1 0 0 0 (1 + δ) to hecke_LSeries 1 1 0 0 0 (1 + δ) via hecke_LSeries_lift_eq
    have hre_s : (1 : ℝ) < (((1 + δ : ℝ) : ℂ)).re := by simpa using hδ0
    have hlift := hecke_LSeries_lift_eq 1 q (1 : hecke_Char 1)
      (by rw [hecke_charEval_principal]; simp [isCoprime_one_right])
      (by rw [hecke_charEval_principal]; simp [isCoprime_one_right]) hre_s
    have hlift1 : hecke_liftChar 1 q (1 : hecke_Char 1) = (1 : hecke_Char (1 * q)) :=
      hecke_liftChar_one 1 q
    rw [hlift1] at hlift
    have hcast_L : ∀ {m : ℕ} [NeZero m], m = q →
        hecke_LSeries m (1 : hecke_Char m) 0 0 0 ((1 + δ : ℝ) : ℂ) =
        hecke_LSeries q 1 0 0 0 ((1 + δ : ℝ) : ℂ) := by
      rintro m _ rfl; rfl
    rw [hcast_L (one_mul q)] at hlift
    have hprod_real : (∏ p ∈ P, (1 - hecke_charEval (1 : hecke_Char 1) p *
          (cyc5Norm p : ℂ) ^ (-((1 + δ : ℝ) : ℂ)))) =
        (((∏ p ∈ P, (1 - (cyc5Norm p : ℝ) ^ (-(1 + δ)))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pr := (mem_cPrimeDivisors hq_ne).mp (Finset.mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < (cyc5Norm p : ℝ) := by exact_mod_cast cyc5Norm_pos hp_pr.1.1
      rw [hecke_charEval_principal, Nat.cast_one, ite_eq_left isCoprime_one_right, one_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp_pos.le,
        ← Complex.ofReal_one, ← Complex.ofReal_sub]
    have hterm_ge : ∀ p ∈ P, (4 / 5 : ℝ) ≤ 1 - (cyc5Norm p : ℝ) ^ (-(1 + δ)) := by
      intro p hp
      have hp_pr := (mem_cPrimeDivisors hq_ne).mp (Finset.mem_filter.mp hp).1
      have h5 : (5 : ℝ) ≤ (cyc5Norm p : ℝ) := by exact_mod_cast five_le_cyc5Norm_of_prime hp_pr.2.1
      have hpow : (cyc5Norm p : ℝ) ^ (-(1 + δ)) ≤ (5 : ℝ) ^ (-1 : ℝ) := by
        calc (cyc5Norm p : ℝ) ^ (-(1 + δ))
            ≤ (cyc5Norm p : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (5 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h5 (by norm_num)
      have h5inv : (5 : ℝ) ^ (-1 : ℝ) = 1 / 5 := by rw [Real.rpow_neg_one, one_div]
      rw [h5inv] at hpow
      linarith
    have hprod_ge : c_q ≤ ∏ p ∈ P, (1 - (cyc5Norm p : ℝ) ^ (-(1 + δ))) := by
      dsimp [c_q]
      have hind : ∀ S : Finset Cyc5, (∀ p ∈ S, (4 / 5 : ℝ) ≤ 1 - (cyc5Norm p : ℝ) ^ (-(1 + δ))) →
          (4 / 5 : ℝ) ^ S.card ≤ ∏ p ∈ S, (1 - (cyc5Norm p : ℝ) ^ (-(1 + δ))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hS
          rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
          exact mul_le_mul (hS a (Finset.mem_insert_self a s))
            (ih fun p hp => hS p (Finset.mem_insert_of_mem hp)) (by positivity)
            (by linarith [hS a (Finset.mem_insert_self a s)])
      exact hind P hterm_ge
    have hzeta_real : hecke_LSeries 1 1 0 0 0 ((1 + δ : ℝ) : ℂ) =
        (((∑' n : ℕ, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-(1 + δ))) : ℝ) : ℂ) := by
      unfold hecke_LSeries
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hecke_coeff_zero, hecke_normSlice_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hcoeff_eq : hecke_coeff 1 1 0 0 0 n = ((hecke_normSlice n).card : ℂ) := by
          unfold hecke_coeff
          calc ∑ x ∈ hecke_normSlice n, hecke_grossen 1 1 0 0 0 x
              = ∑ _x ∈ hecke_normSlice n, (1 : ℂ) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [hecke_grossen_principal_zero 1 (mem_hecke_normSlice.mp hx).1.1,
                  hecke_charEval_principal]; simp [isCoprime_one_right]
            _ = _ := by simp
        rw [hcoeff_eq, show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
          ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le,
          show ((hecke_normSlice n).card : ℂ) = (((hecke_normSlice n).card : ℝ) : ℂ) from
            (Complex.ofReal_natCast _).symm, ← Complex.ofReal_mul]
    have hzeta_ge : ∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + δ)) ≤
        ∑' n : ℕ, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-(1 + δ)) := by
      have hfin_eq : ∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + δ)) =
          ∑ n ∈ Finset.Icc 1 N, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-(1 + δ)) := by
        rw [hecke_sum_cPrimaryBall_eq_sum_normSlice]
        refine Finset.sum_congr rfl fun n _ => ?_
        calc ∑ x ∈ hecke_normSlice n, (cyc5Norm x : ℝ) ^ (-(1 + δ))
            = ∑ _x ∈ hecke_normSlice n, (n : ℝ) ^ (-(1 + δ)) :=
              Finset.sum_congr rfl fun x hx => by rw [(mem_hecke_normSlice.mp hx).2]
          _ = _ := by simp
      rw [hfin_eq]
      exact (hecke_summable_normSlice_rpow (by linarith : 1 < 1 + δ)).sum_le_tsum (Finset.Icc 1 N)
        fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hLq_re : (hecke_LSeries q 1 0 0 0 ((1 + δ : ℝ) : ℂ)).re =
        (∑' n : ℕ, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-(1 + δ))) *
          ∏ p ∈ P, (1 - (cyc5Norm p : ℝ) ^ (-(1 + δ))) := by
      rw [hlift, hprod_real, hzeta_real, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hcontra : (F_G ((3 / 2 : ℝ) : ℂ)).re < (hecke_LSeries q 1 0 0 0 ((1 + δ : ℝ) : ℂ)).re := by
      rw [hLq_re]
      have h1 : |(F_G ((3 / 2 : ℝ) : ℂ)).re| + 1 <
          (∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + δ))) * c_q :=
        (div_lt_iff₀ hc_q).mp hsum_big
      have h2 : (∑ x ∈ cPrimaryBall N, (cyc5Norm x : ℝ) ^ (-(1 + δ))) * c_q ≤
          (∑' n : ℕ, ((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-(1 + δ))) *
            ∏ p ∈ P, (1 - (cyc5Norm p : ℝ) ^ (-(1 + δ))) :=
        mul_le_mul hzeta_ge hprod_ge hc_q.le
          (tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      linarith [le_abs_self (F_G ((3 / 2 : ℝ) : ℂ)).re]
    linarith [hbound_L2 δ hδ0 hδ1]
  have hL_ne : L 1 ≠ 0 := by rwa [hL_eq_1]
  have hL_pos : 0 < (L 1).re := by
    refine lt_of_le_of_ne hL_real_nn.2 (fun h0 => hL_ne ?_)
    exact Complex.ext h0.symm hL_real_nn.1
  exact ⟨hL_pos, hL_ne⟩


/-- **Unconditional Non-Vanishing `0 < (hecke_LFunction q χ 0 0 0 1).re`** for every real
non-principal unit-trivial quadratic character `χ : hecke_Char q`. -/
theorem theta_hecke_L_one_pos
    (q : ℕ) [NeZero q] (χ : hecke_Char q)
    (hχ_ne : χ ≠ 1) (hχ_sq : χ ^ 2 = 1)
    (hχ_unit : ∀ u : Cyc5, IsUnit u → hecke_charEval χ u = 1) :
    0 < (hecke_LFunction q χ 0 0 0 1).re := by
  have hne : ¬(χ = 1 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) := fun h => hχ_ne h.1
  have hdiff := hecke_LFunction_differentiableOn q χ 0 0 0 hne
  have hcont : ContinuousAt (hecke_LFunction q χ 0 0 0) 1 :=
    (hdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (3 / 4 : ℝ) < (1 : ℂ).re))).continuousAt
  exact (theta_hecke_L_one_pos_of_cont q χ hχ_ne hχ_sq hχ_unit
    (hecke_LFunction q χ 0 0 0) hcont
    (fun s hs => hecke_LFunction_eq_LSeries q χ 0 0 0 hs)).1

end Cyc5Mitsui

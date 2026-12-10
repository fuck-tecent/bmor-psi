import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MellinAux3

/-!
Helpers for the MELLIN family, part 4: the Fejer line `δ = cxi ξ / N`, and the double Mellin
representation of `Schi` and `Tq` (`Tq_double_integral`).
-/

namespace GouB2

open MeasureTheory Set Filter

theorem mel_div_cpow {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (z / (r : ℂ)) ^ (-w) = z ^ (-w) * (r : ℂ) ^ w := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog : Complex.log (z / (r : ℂ)) = Complex.log z - Complex.log (r : ℂ) := by
    have h1 : z / (r : ℂ) = ((r⁻¹ : ℝ) : ℂ) * z := by
      push_cast
      field_simp
    rw [h1, Complex.log_ofReal_mul (inv_pos.mpr hr) hz, Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_log hr.le]
    ring
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hz hr0), Complex.cpow_def_of_ne_zero hz,
    Complex.cpow_def_of_ne_zero hr0, hlog, ← Complex.exp_add]
  congr 1
  ring

theorem mel_div_cpow_nat {z : ℂ} (hz : z ≠ 0) {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    (z / (N : ℂ)) ^ (-w) = z ^ (-w) * (N : ℂ) ^ w := by
  have h := mel_div_cpow hz (r := (N : ℝ)) (by exact_mod_cast hN) w
  simpa using h

theorem mel_delta_re (ξ : ℝ) (N : ℕ) : (cxi ξ / (N : ℂ)).re = 20 / (N : ℝ) := by
  rw [Complex.div_natCast_re, mel_cxi_re]

theorem mel_delta_im (ξ : ℝ) (N : ℕ) :
    (cxi ξ / (N : ℂ)).im = -(2 * Real.pi * ξ) / (N : ℝ) := by
  rw [Complex.div_natCast_im, mel_cxi_im]

theorem mel_delta_pos (ξ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < (cxi ξ / (N : ℂ)).re := by
  rw [mel_delta_re]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

theorem mel_delta_arg (ξ : ℝ) (hξ : |ξ| ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    |Complex.arg (cxi ξ / (N : ℂ))| ≤ 1 / 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h := mel_abs_arg_le (mel_delta_pos ξ hN)
  rw [mel_delta_re, mel_delta_im, abs_div, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hNpos] at h
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h2 : 2 * Real.pi * |ξ| / (N : ℝ) / (20 / (N : ℝ)) = 2 * Real.pi * |ξ| / 20 := by
    field_simp
  rw [h2] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [abs_nonneg ξ, Real.pi_pos]

theorem mel_delta_rpow (ξ : ℝ) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) (ha : 0 ≤ a) :
    ‖cxi ξ / (N : ℂ)‖ ^ (-a) ≤ (N : ℝ) ^ a := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ)⁻¹ ≤ ‖cxi ξ / (N : ℂ)‖ := by
    have h := Complex.re_le_norm (cxi ξ / (N : ℂ))
    rw [mel_delta_re] at h
    have h2 : (N : ℝ)⁻¹ ≤ 20 / (N : ℝ) := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
    linarith
  have h3 : ((N : ℝ)⁻¹) ^ a ≤ ‖cxi ξ / (N : ℂ)‖ ^ a :=
    Real.rpow_le_rpow (inv_nonneg.mpr hNpos.le) h1 ha
  have h4 : 0 < ((N : ℝ)⁻¹) ^ a := Real.rpow_pos_of_pos (inv_pos.mpr hNpos) _
  rw [Real.rpow_neg (norm_nonneg _)]
  calc (‖cxi ξ / (N : ℂ)‖ ^ a)⁻¹ ≤ (((N : ℝ)⁻¹) ^ a)⁻¹ := inv_anti₀ h4 h3
    _ = (N : ℝ) ^ a := by rw [Real.inv_rpow hNpos.le, inv_inv]

theorem mel_continuous_cxi : Continuous cxi := by
  unfold cxi
  fun_prop

/-- Bound on the line `Re s = 1/2 + η` for `δ` on the Fejer line, uniform in `ξ` and `N`. -/
theorem mel_fejer_bound (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ ξ : ℝ, |ξ| ≤ 1 → ∀ y : ℝ,
      ‖mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ (sg η y)‖ ≤ C * (N : ℝ) ^ (1 / 2 + η) *
        ((1 + |y|) ^ 4 * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|))) := by
  obtain ⟨C, hC, hb⟩ := mel_line_bound hGRH η hη hη' χ hχ
  refine ⟨C, hC, fun N hN ξ hξ y => ?_⟩
  refine (hb _ (mel_delta_pos ξ hN) y).trans ?_
  have h1 := mel_delta_rpow ξ hN (1 / 2 + η) (by linarith)
  have h2 : Real.exp (-((Real.pi / 2 - |Complex.arg (cxi ξ / (N : ℂ))|) * |y|)) ≤
      Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mel_delta_arg ξ hξ hN, abs_nonneg y]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le)
    (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) (by positivity)

theorem mel_J_continuous (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (N : ℕ) (hN : 1 ≤ N) :
    Continuous (fun a : ℝ × ℝ => mel_gk (cxi a.1 / (N : ℂ)) (sg η a.2) * LD χ (sg η a.2)) := by
  have hsg : Continuous (fun y : ℝ => sg η y) := continuous_vln (1 / 2 + η)
  have hΓ : Continuous (fun y : ℝ => Complex.Gamma (sg η y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (mel_gamma_continuousAt (z := sg η y) (by rw [sg_re]; linarith)).comp_of_eq
        hsg.continuousAt rfl
  have hbase : Continuous (fun a : ℝ × ℝ => cxi a.1 / (N : ℂ)) :=
    (mel_continuous_cxi.comp continuous_fst).div_const _
  have hpow : Continuous (fun a : ℝ × ℝ => (cxi a.1 / (N : ℂ)) ^ (-(sg η a.2))) :=
    hbase.cpow (hsg.comp continuous_snd).neg
      (fun a => Complex.mem_slitPlane_iff.mpr (Or.inl (mel_delta_pos a.1 hN)))
  have hLD : Continuous (fun a : ℝ × ℝ => LD χ (sg η a.2)) :=
    (mel_line_continuous hGRH η hη hη' χ hχ).comp continuous_snd
  show Continuous (fun a : ℝ × ℝ =>
    Complex.Gamma (sg η a.2) * (cxi a.1 / (N : ℂ)) ^ (-(sg η a.2)) * LD χ (sg η a.2))
  exact ((hΓ.comp continuous_snd).mul hpow).mul hLD

set_option maxHeartbeats 1000000 in
/-- Double Mellin representation of the Fejer integral of `Ψ(χ,δ) Ψ(χ',δ)`, `q > 1`. -/
theorem mel_Schi_eq (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (q N : ℕ) [NeZero q]
    (hq : 1 < q) (hN : 1 ≤ N) (χ χ' : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hχ' : χ'.IsPrimitive) :
    Integrable (fun p : ℝ × ℝ => kerN η N p * (LD χ (sg η p.1) * LD χ' (sg η p.2))) ∧
      (∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
        (Psi χ (cxi ξ / (N : ℂ)) * Psi χ' (cxi ξ / (N : ℂ)))) =
        (1 / (2 * (Real.pi : ℂ))) ^ 2 *
          ∫ p : ℝ × ℝ, kerN η N p * (LD χ (sg η p.1) * LD χ' (sg η p.2)) := by
  have hq1 : q ≠ 1 := hq.ne'
  have hN0 : (N : ℂ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨C₁, hC₁, hb₁⟩ := mel_fejer_bound hGRH η hη hη' χ hχ
  obtain ⟨C₂, hC₂, hb₂⟩ := mel_fejer_bound hGRH η hη hη' χ' hχ'
  have ha : 0 < Real.pi / 2 - 1 / 3 := by linarith [Real.pi_gt_three]
  obtain ⟨J₁, hJ₁⟩ : ∃ J : ℝ → ℝ → ℂ,
      J = fun ξ y => mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ (sg η y) := ⟨_, rfl⟩
  obtain ⟨J₂, hJ₂⟩ : ∃ J : ℝ → ℝ → ℂ,
      J = fun ξ y => mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ' (sg η y) := ⟨_, rfl⟩
  have hJ₁a : ∀ ξ y, J₁ ξ y = mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ (sg η y) := by
    intro ξ y
    rw [hJ₁]
  have hJ₂a : ∀ ξ y, J₂ ξ y = mel_gk (cxi ξ / (N : ℂ)) (sg η y) * LD χ' (sg η y) := by
    intro ξ y
    rw [hJ₂]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ × ℝ → ℂ, Φ = fun ξ p =>
      ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (J₁ ξ p.1 * J₂ ξ p.2) := ⟨_, rfl⟩
  have hΦa : ∀ ξ p, Φ ξ p =
      ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (J₁ ξ p.1 * J₂ ξ p.2) := by
    intro ξ p
    rw [hΦ]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
      g = fun y => (1 + |y|) ^ 4 * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)) := ⟨_, rfl⟩
  have hga : ∀ y, g y = (1 + |y|) ^ 4 * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)) := by
    intro y
    rw [hg]
  have hgi : Integrable g := by
    rw [hg]
    exact mel_g_integrable 4 _ ha
  have hg0 : ∀ y, 0 ≤ g y := by
    intro y
    rw [hga]
    positivity
  -- continuity
  have hJ₁c : Continuous (fun a : ℝ × ℝ => J₁ a.1 a.2) := by
    rw [hJ₁]
    exact mel_J_continuous hGRH η hη hη' χ hχ N hN
  have hJ₂c : Continuous (fun a : ℝ × ℝ => J₂ a.1 a.2) := by
    rw [hJ₂]
    exact mel_J_continuous hGRH η hη hη' χ' hχ' N hN
  have hΦc : Continuous (Function.uncurry Φ) := by
    have h1 : Continuous (fun a : ℝ × (ℝ × ℝ) => J₁ a.1 a.2.1) :=
      hJ₁c.comp (by fun_prop : Continuous (fun a : ℝ × (ℝ × ℝ) => (a.1, a.2.1)))
    have h2 : Continuous (fun a : ℝ × (ℝ × ℝ) => J₂ a.1 a.2.2) :=
      hJ₂c.comp (by fun_prop : Continuous (fun a : ℝ × (ℝ × ℝ) => (a.1, a.2.2)))
    have hc := mel_continuous_cxi
    have h3 : Continuous (fun a : ℝ × (ℝ × ℝ) =>
        ((1 - |a.1| : ℝ) : ℂ) * Complex.exp (cxi a.1)) := by fun_prop
    have h4 : Function.uncurry Φ = fun a : ℝ × (ℝ × ℝ) =>
        ((1 - |a.1| : ℝ) : ℂ) * Complex.exp (cxi a.1) * (J₁ a.1 a.2.1 * J₂ a.1 a.2.2) := by
      funext a
      exact hΦa a.1 a.2
    rw [h4]
    exact h3.mul (h1.mul h2)
  -- the dominating constant
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp 20 * (C₁ * (N : ℝ) ^ (1 / 2 + η)) *
      (C₂ * (N : ℝ) ^ (1 / 2 + η)) := ⟨_, rfl⟩
  have hΦb : ∀ ξ : ℝ, ξ ∈ Set.Ioc (-1 : ℝ) 1 → ∀ p : ℝ × ℝ,
      ‖Φ ξ p‖ ≤ M * (g p.1 * g p.2) := by
    intro ξ hξ p
    have hξ1 : |ξ| ≤ 1 := abs_le.mpr ⟨hξ.1.le, hξ.2⟩
    have h1 : ‖((1 - |ξ| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [abs_nonneg ξ]
    have h2 : ‖Complex.exp (cxi ξ)‖ = Real.exp 20 := by
      rw [Complex.norm_exp, mel_cxi_re]
    have h3 := hb₁ N hN ξ hξ1 p.1
    have h4 := hb₂ N hN ξ hξ1 p.2
    rw [← hJ₁a, ← hga] at h3
    rw [← hJ₂a, ← hga] at h4
    rw [hΦa, norm_mul, norm_mul, norm_mul, h2, hM]
    have hg1 := hg0 p.1
    have hg2 := hg0 p.2
    calc ‖((1 - |ξ| : ℝ) : ℂ)‖ * Real.exp 20 * (‖J₁ ξ p.1‖ * ‖J₂ ξ p.2‖)
        ≤ 1 * Real.exp 20 * ((C₁ * (N : ℝ) ^ (1 / 2 + η) * g p.1) *
            (C₂ * (N : ℝ) ^ (1 / 2 + η) * g p.2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (mul_le_mul h3 h4 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = Real.exp 20 * (C₁ * (N : ℝ) ^ (1 / 2 + η)) * (C₂ * (N : ℝ) ^ (1 / 2 + η)) *
            (g p.1 * g p.2) := by ring
  have hΦi : Integrable (Function.uncurry Φ)
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume : Measure (ℝ × ℝ))) := by
    have hdom : Integrable (fun a : ℝ × (ℝ × ℝ) => M * (g a.2.1 * g a.2.2))
        ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume : Measure (ℝ × ℝ))) :=
      Integrable.mul_prod (f := fun _ : ℝ => M) (g := fun p : ℝ × ℝ => g p.1 * g p.2)
        (integrable_const M) (hgi.mul_prod hgi)
    refine hdom.mono' hΦc.aestronglyMeasurable ?_
    have hmem : ∀ᵐ a ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
        (volume : Measure (ℝ × ℝ))), a.1 ∈ Set.Ioc (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with a ha
    exact hΦb a.1 ha a.2
  -- the inner integral over the Fejer variable
  have hinner : ∀ p : ℝ × ℝ, (∫ ξ in Set.Ioc (-1 : ℝ) 1, Φ ξ p) =
      kerN η N p * (LD χ (sg η p.1) * LD χ' (sg η p.2)) := by
    intro p
    have hpt : ∀ ξ : ℝ, Φ ξ p =
        (Complex.Gamma (sg η p.1) * Complex.Gamma (sg η p.2) * (N : ℂ) ^ (sg η p.1 + sg η p.2) *
          (LD χ (sg η p.1) * LD χ' (sg η p.2))) *
        (((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (cxi ξ) ^ (-(sg η p.1 + sg η p.2))) := by
      intro ξ
      rw [hΦa, hJ₁a, hJ₂a]
      unfold mel_gk
      rw [mel_div_cpow_nat (mel_cxi_ne_zero ξ) hN, mel_div_cpow_nat (mel_cxi_ne_zero ξ) hN,
        neg_add, Complex.cpow_add _ _ (mel_cxi_ne_zero ξ), Complex.cpow_add _ _ hN0]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num)]
    unfold kerN Wker Efun
    ring
  have hfst : Integrable (fun p : ℝ × ℝ => kerN η N p * (LD χ (sg η p.1) * LD χ' (sg η p.2))) := by
    have h := hΦi.integral_prod_right
    refine h.congr (Eventually.of_forall fun p => ?_)
    exact hinner p
  refine ⟨hfst, ?_⟩
  -- the two one-variable Mellin representations
  have hPsi₁ : ∀ ξ : ℝ, Psi χ (cxi ξ / (N : ℂ)) =
      -(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, J₁ ξ y := by
    intro ξ
    have h2 := (Psi_mellin_aux hGRH η hη hη' q χ hχ (cxi ξ / (N : ℂ)) (mel_delta_pos ξ hN)).2
    rw [ite_eq_right hq1, zero_sub] at h2
    rw [h2, hJ₁]
    unfold mel_gk
    ring
  have hPsi₂ : ∀ ξ : ℝ, Psi χ' (cxi ξ / (N : ℂ)) =
      -(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, J₂ ξ y := by
    intro ξ
    have h2 := (Psi_mellin_aux hGRH η hη hη' q χ' hχ' (cxi ξ / (N : ℂ)) (mel_delta_pos ξ hN)).2
    rw [ite_eq_right hq1, zero_sub] at h2
    rw [h2, hJ₂]
    unfold mel_gk
    ring
  have hint_eq : ∀ ξ : ℝ, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
      (Psi χ (cxi ξ / (N : ℂ)) * Psi χ' (cxi ξ / (N : ℂ))) =
        (1 / (2 * (Real.pi : ℂ))) ^ 2 * ∫ p : ℝ × ℝ, Φ ξ p := by
    intro ξ
    have h1 : (∫ p : ℝ × ℝ, Φ ξ p) = ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
        ((∫ y : ℝ, J₁ ξ y) * (∫ y : ℝ, J₂ ξ y)) := by
      rw [← integral_prod_mul (J₁ ξ) (J₂ ξ), ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      exact hΦa ξ p
    rw [hPsi₁, hPsi₂, h1]
    ring
  simp_rw [hint_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
    integral_integral_swap hΦi]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  exact hinner p

theorem mel_star_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : (star χ).IsPrimitive := by
  rw [MulChar.star_eq_inv χ, DirichletCharacter.isPrimitive_def,
    DirichletCharacter.conductor_inv]
  exact (DirichletCharacter.isPrimitive_def χ).mp hχ

theorem Tq_double_integral_aux (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (q N : ℕ)
    [NeZero q] (hq : 1 < q) (hN : 1 ≤ N) :
    MeasureTheory.Integrable
        (fun p : ℝ × ℝ => kerN η N p * Lam q (sg η p.1) (sg η p.2)) ∧
      Tq q N = (1 / (2 * (Real.pi : ℂ))) ^ 2 *
        ∫ p : ℝ × ℝ, kerN η N p * Lam q (sg η p.1) (sg η p.2) := by
  classical
  have hq0 : q ≠ 0 := by omega
  have hprim : ∀ χ ∈ prim q, χ.IsPrimitive := by
    intro χ hχ
    have h := hχ
    simp only [prim, Finset.mem_filter] at h
    exact h.2
  have hS := fun χ (hχ : χ ∈ prim q) => mel_Schi_eq hGRH η hη hη' q N hq hN χ (star χ)
    (hprim χ hχ) (mel_star_primitive χ (hprim χ hχ))
  have hLam : (fun p : ℝ × ℝ => kerN η N p * Lam q (sg η p.1) (sg η p.2)) =
      fun p : ℝ × ℝ => ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (kerN η N p * (LD χ (sg η p.1) * LD (star χ) (sg η p.2))) := by
    funext p
    unfold Lam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hTq : Tq q N = ∑ χ ∈ prim q, χ (-1 : ZMod q) * Schi χ N := by
    unfold Tq
    rw [dite_eq_right hq0]
  rw [hLam]
  refine ⟨integrable_finsetSum _ fun χ hχ => (hS χ hχ).1.const_mul _, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun χ hχ => (hS χ hχ).1.const_mul _, hTq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  rw [MeasureTheory.integral_const_mul]
  have h := (hS χ hχ).2
  unfold Schi
  rw [h]
  ring

end GouB2

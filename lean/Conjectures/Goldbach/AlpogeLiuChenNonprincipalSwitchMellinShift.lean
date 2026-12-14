import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic

namespace AlpogeLiuChenNonprincipalSwitchMellinShift

open MeasureTheory Set Filter Topology Complex

private noncomputable def kernelK (s : ℂ) : ℂ :=
  (6 / 5 : ℂ) / ((s + 1) * (s + 2) * (s + 3))

private noncomputable def polyQ (P : Finset ℕ) (c : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ p ∈ P, c p * Complex.exp (-s * (Real.log (p : ℝ) : ℂ))

private noncomputable def integrandH (N : ℝ) (P : Finset ℕ) (c : ℕ → ℂ)
    (F G : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log N : ℂ)) * kernelK s * polyQ P c s * F s * G s

private lemma norm_exp_mul_ofReal (u t a : ℝ) :
    ‖Complex.exp (((u : ℂ) + (t : ℂ) * I) * (a : ℂ))‖ = Real.exp (u * a) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

private lemma norm_exp_neg_mul_ofReal (u t a : ℝ) :
    ‖Complex.exp (-((u : ℂ) + (t : ℂ) * I) * (a : ℂ))‖ = Real.exp (-u * a) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

private lemma norm_polyQ_le {P : Finset ℕ} {c : ℕ → ℂ} {σ u t : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hσu : σ ≤ u) :
    ‖polyQ P c ((u : ℂ) + (t : ℂ) * I)‖ ≤ ∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ := by
  unfold polyQ
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p hp).pos
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).one_le
  rw [norm_mul, norm_exp_neg_mul_ofReal]
  have hexp : Real.exp (-u * Real.log (p : ℝ)) = ((p : ℝ) ^ u)⁻¹ := by
    rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_neg]
    congr 1
    ring
  rw [hexp, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hp_pos σ)
    (Real.rpow_le_rpow_of_exponent_le hp_one hσu)

private lemma norm_add_nat_ge_abs_im (u t k : ℝ) :
    |t| ≤ ‖((u : ℂ) + (t : ℂ) * I) + (k : ℂ)‖ := by
  have him : (((u : ℂ) + (t : ℂ) * I) + (k : ℂ)).im = t := by simp
  simpa [him] using Complex.abs_im_le_norm (((u : ℂ) + (t : ℂ) * I) + (k : ℂ))

private lemma norm_add_nat_ge_re {u k : ℝ} (huk : 0 ≤ u + k) (t : ℝ) :
    u + k ≤ ‖((u : ℂ) + (t : ℂ) * I) + (k : ℂ)‖ := by
  have hre : (((u : ℂ) + (t : ℂ) * I) + (k : ℂ)).re = u + k := by simp
  have := Complex.abs_re_le_norm (((u : ℂ) + (t : ℂ) * I) + (k : ℂ))
  rwa [hre, abs_of_nonneg huk] at this

private lemma norm_sq_add_nat_ge {u k : ℝ} (huk : 1 ≤ u + k) (t : ℝ) :
    1 + t ^ 2 ≤ ‖((u : ℂ) + (t : ℂ) * I) + (k : ℂ)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (((u : ℂ) + (t : ℂ) * I) + (k : ℂ)).re = u + k := by simp
  have him : (((u : ℂ) + (t : ℂ) * I) + (k : ℂ)).im = t := by simp
  rw [hre, him]
  nlinarith

private lemma one_add_log_sq_le_four_mul (t : ℝ) :
    (1 + Real.log (1 + |t|)) ^ 2 ≤ 4 * (1 + |t|) := by
  set y : ℝ := Real.sqrt (1 + |t|)
  have hx : 0 < 1 + |t| := by positivity
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hx
  have hy_sq : y ^ 2 = 1 + |t| := Real.sq_sqrt hx.le
  have hlog : Real.log (1 + |t|) ≤ 2 * (y - 1) := by
    rw [← hy_sq, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hnonneg : 0 ≤ 1 + Real.log (1 + |t|) := by
    have : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  have hlin : 1 + Real.log (1 + |t|) ≤ 2 * y := by linarith
  have hsq : (1 + Real.log (1 + |t|)) ^ 2 ≤ (2 * y) ^ 2 :=
    sq_le_sq' (by linarith) hlin
  calc
    (1 + Real.log (1 + |t|)) ^ 2 ≤ (2 * y) ^ 2 := hsq
    _ = 4 * y ^ 2 := by ring
    _ = 4 * (1 + |t|) := by rw [hy_sq]

private lemma norm_kernelK_mul_log_sq_le {u : ℝ} (hu : 1 / 2 < u) (t : ℝ) :
    ‖kernelK ((u : ℂ) + (t : ℂ) * I)‖ * (1 + Real.log (1 + |t|)) ^ 2 ≤
      (48 / 5 : ℝ) * (1 + t ^ 2)⁻¹ := by
  set s : ℂ := (u : ℂ) + (t : ℂ) * I
  have h1_re : (1 : ℝ) ≤ ‖s + (1 : ℂ)‖ := by
    have h1 := norm_add_nat_ge_re (u := u) (k := 1) (by linarith) t
    simp only [Complex.ofReal_one] at h1
    linarith
  have h1_im : |t| ≤ ‖s + (1 : ℂ)‖ := norm_add_nat_ge_abs_im u t 1
  have h1_sum : 1 + |t| ≤ 2 * ‖s + (1 : ℂ)‖ := by linarith
  have h2_sq : 1 + t ^ 2 ≤ ‖s + (2 : ℂ)‖ ^ 2 := by
    simpa [s] using norm_sq_add_nat_ge (u := u) (k := 2) (by linarith) t
  have h3_sq : 1 + t ^ 2 ≤ ‖s + (3 : ℂ)‖ ^ 2 := by
    simpa [s] using norm_sq_add_nat_ge (u := u) (k := 3) (by linarith) t
  have h23 : 1 + t ^ 2 ≤ ‖s + (2 : ℂ)‖ * ‖s + (3 : ℂ)‖ := by
    have h2 : Real.sqrt (1 + t ^ 2) ≤ ‖s + (2 : ℂ)‖ :=
      (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h2_sq⟩
    have h3 : Real.sqrt (1 + t ^ 2) ≤ ‖s + (3 : ℂ)‖ :=
      (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h3_sq⟩
    calc
      1 + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
        (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖s + (2 : ℂ)‖ * ‖s + (3 : ℂ)‖ :=
        mul_le_mul h2 h3 (Real.sqrt_nonneg _) (norm_nonneg _)
  have hden_pos : 0 < (1 + |t|) * (1 + t ^ 2) := by positivity
  have hden_le : (1 + |t|) * (1 + t ^ 2) ≤ 2 * (‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) := by
    have h123 : (1 + |t|) * (1 + t ^ 2) ≤ (2 * ‖s + 1‖) * (‖s + 2‖ * ‖s + 3‖) :=
      mul_le_mul h1_sum h23 (by positivity) (by positivity)
    linarith
  have hnormK : ‖kernelK s‖ = (6 / 5 : ℝ) / (‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) := by
    unfold kernelK
    rw [norm_div, norm_mul, norm_mul]
    congr 1
    have : (6 / 5 : ℂ) = ((6 / 5 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hprod_pos : 0 < ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := by
    have : 0 < (1 + |t|) * (1 + t ^ 2) := hden_pos
    linarith
  rw [hnormK]
  have hlog := one_add_log_sq_le_four_mul t
  have hK_le : (6 / 5 : ℝ) / (‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) ≤
      (12 / 5 : ℝ) / ((1 + |t|) * (1 + t ^ 2)) := by
    rw [div_le_div_iff₀ hprod_pos hden_pos]
    linarith
  calc
    (6 / 5 : ℝ) / (‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) * (1 + Real.log (1 + |t|)) ^ 2
      ≤ (12 / 5 : ℝ) / ((1 + |t|) * (1 + t ^ 2)) * (4 * (1 + |t|)) :=
        mul_le_mul hK_le hlog (sq_nonneg _) (by positivity)
    _ = (48 / 5 : ℝ) * (1 + t ^ 2)⁻¹ := by
        have h1t : (1 + |t|) ≠ 0 := by positivity
        have h2t : (1 + t ^ 2) ≠ 0 := by positivity
        field_simp [h1t, h2t]
        ring

private lemma norm_integrandH_le_inv_sq {N σ b C u t : ℝ} {P : Finset ℕ} {c : ℕ → ℂ}
    {F G : ℂ → ℂ}
    (hN : 1 ≤ N) (hP : ∀ p ∈ P, p.Prime) (hσ : 1 / 2 < σ)
    (hσu : σ ≤ u) (hub : u ≤ b) (hC : 0 ≤ C)
    (hFG : ∀ (u' t' : ℝ), σ ≤ u' → u' ≤ b →
      ‖F ((u' : ℂ) + (t' : ℂ) * I)‖ ≤ C * (1 + Real.log (1 + |t'|)) ∧
      ‖G ((u' : ℂ) + (t' : ℂ) * I)‖ ≤ C * (1 + Real.log (1 + |t'|))) :
    ‖integrandH N P c F G ((u : ℂ) + (t : ℂ) * I)‖ ≤
      ((48 / 5 : ℝ) * N ^ b * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) * C ^ 2) * (1 + t ^ 2)⁻¹ := by
  unfold integrandH
  have hN_pos : 0 < N := by linarith
  have hu : 1 / 2 < u := lt_of_lt_of_le hσ hσu
  have hQ_nonneg : 0 ≤ ∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ :=
    Finset.sum_nonneg fun p hp =>
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (by exact_mod_cast (hP p hp).pos.le) _)
  have hexp : ‖Complex.exp (((u : ℂ) + (t : ℂ) * I) * (Real.log N : ℂ))‖ ≤ N ^ b := by
    rw [norm_exp_mul_ofReal]
    have heq : Real.exp (u * Real.log N) = N ^ u := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hN hub
  have hQ := norm_polyQ_le (c := c) (t := t) hP hσu
  have hFG' := hFG u t hσu hub
  have hlog_nonneg : 0 ≤ 1 + Real.log (1 + |t|) := by
    have : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  have hFG_prod : ‖F ((u : ℂ) + (t : ℂ) * I)‖ * ‖G ((u : ℂ) + (t : ℂ) * I)‖ ≤
      C ^ 2 * (1 + Real.log (1 + |t|)) ^ 2 := by
    have h1 := mul_le_mul hFG'.1 hFG'.2 (norm_nonneg _) (mul_nonneg hC hlog_nonneg)
    linarith [show C * (1 + Real.log (1 + |t|)) * (C * (1 + Real.log (1 + |t|))) =
      C ^ 2 * (1 + Real.log (1 + |t|)) ^ 2 by ring]
  have hK := norm_kernelK_mul_log_sq_le hu t
  simp only [norm_mul]
  calc
    ‖Complex.exp (((u : ℂ) + (t : ℂ) * I) * (Real.log N : ℂ))‖ *
        ‖kernelK ((u : ℂ) + (t : ℂ) * I)‖ *
        ‖polyQ P c ((u : ℂ) + (t : ℂ) * I)‖ *
        ‖F ((u : ℂ) + (t : ℂ) * I)‖ *
        ‖G ((u : ℂ) + (t : ℂ) * I)‖
      = ‖Complex.exp (((u : ℂ) + (t : ℂ) * I) * (Real.log N : ℂ))‖ *
        ‖polyQ P c ((u : ℂ) + (t : ℂ) * I)‖ *
        (‖kernelK ((u : ℂ) + (t : ℂ) * I)‖ *
          (‖F ((u : ℂ) + (t : ℂ) * I)‖ * ‖G ((u : ℂ) + (t : ℂ) * I)‖)) := by ring
    _ ≤ N ^ b * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) *
        (‖kernelK ((u : ℂ) + (t : ℂ) * I)‖ * (C ^ 2 * (1 + Real.log (1 + |t|)) ^ 2)) := by
        refine mul_le_mul (mul_le_mul hexp hQ (norm_nonneg _) (Real.rpow_nonneg hN_pos.le b))
          (mul_le_mul_of_nonneg_left hFG_prod (norm_nonneg _))
          (by positivity) (mul_nonneg (Real.rpow_nonneg hN_pos.le b) hQ_nonneg)
    _ = N ^ b * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) * C ^ 2 *
        (‖kernelK ((u : ℂ) + (t : ℂ) * I)‖ * (1 + Real.log (1 + |t|)) ^ 2) := by ring
    _ ≤ N ^ b * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) * C ^ 2 *
        ((48 / 5 : ℝ) * (1 + t ^ 2)⁻¹) := by
        exact mul_le_mul_of_nonneg_left hK
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hN_pos.le b) hQ_nonneg) (sq_nonneg C))
    _ = ((48 / 5 : ℝ) * N ^ b * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) * C ^ 2) * (1 + t ^ 2)⁻¹ := by
        ring

private lemma differentiableOn_integrandH {N : ℝ} {P : Finset ℕ} {c : ℕ → ℂ}
    {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re})
    (hG : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re}) :
    DifferentiableOn ℂ (integrandH N P c F G) {s : ℂ | 1 / 2 < s.re} := by
  unfold integrandH
  have hexp : Differentiable ℂ (fun s : ℂ => Complex.exp (s * (Real.log N : ℂ))) :=
    (differentiable_id.mul_const _).cexp
  have hK : DifferentiableOn ℂ kernelK {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hre : 1 / 2 < s.re := hs
    have h1 : s + 1 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h2 : s + 2 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h3 : s + 3 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hd : DifferentiableAt ℂ (fun z : ℂ => (z + 1) * (z + 2) * (z + 3)) s :=
      ((differentiableAt_id.add_const 1).mul (differentiableAt_id.add_const 2)).mul
        (differentiableAt_id.add_const 3)
    exact ((differentiableAt_const (6 / 5 : ℂ)).div hd (mul_ne_zero (mul_ne_zero h1 h2) h3)).differentiableWithinAt
  have hQ : Differentiable ℂ (polyQ P c) := by
    intro s
    unfold polyQ
    refine DifferentiableAt.fun_sum fun p _ => ?_
    exact (differentiableAt_const (c p)).mul
      ((differentiableAt_id.neg.mul_const _).cexp)
  exact (((hexp.differentiableOn.mul hK).mul hQ.differentiableOn).mul hF).mul hG

private lemma integrable_vertical {N σ b C u : ℝ} {P : Finset ℕ} {c : ℕ → ℂ}
    {F G : ℂ → ℂ}
    (hN : 1 ≤ N) (hP : ∀ p ∈ P, p.Prime) (hσ : 1 / 2 < σ)
    (hσu : σ ≤ u) (hub : u ≤ b) (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re})
    (hG : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hFG : ∀ (u' t' : ℝ), σ ≤ u' → u' ≤ b →
      ‖F ((u' : ℂ) + (t' : ℂ) * I)‖ ≤ C * (1 + Real.log (1 + |t'|)) ∧
      ‖G ((u' : ℂ) + (t' : ℂ) * I)‖ ≤ C * (1 + Real.log (1 + |t'|))) :
    Integrable (fun t : ℝ => integrandH N P c F G ((u : ℂ) + (t : ℂ) * I)) := by
  have hcont : Continuous (fun t : ℝ => integrandH N P c F G ((u : ℂ) + (t : ℂ) * I)) := by
    have hH := (differentiableOn_integrandH (N := N) (P := P) (c := c) hF hG).continuousOn
    refine hH.comp_continuous (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) ?_
    intro t
    show 1 / 2 < ((u : ℂ) + (t : ℂ) * I).re
    simp
    linarith
  let K₀ : ℝ := (48 / 5 : ℝ) * N ^ b * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) * C ^ 2
  have hdom : Integrable (fun t : ℝ => K₀ * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K₀
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  exact norm_integrandH_le_inv_sq hN hP hσ hσu hub hC hFG

private lemma contour_shift {N σ b C : ℝ} {P : Finset ℕ} {c : ℕ → ℂ}
    {F G : ℂ → ℂ}
    (hN : 1 ≤ N) (hP : ∀ p ∈ P, p.Prime) (hσ : 1 / 2 < σ)
    (hσb : σ ≤ b) (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re})
    (hG : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hFG : ∀ (u' t' : ℝ), σ ≤ u' → u' ≤ b →
      ‖F ((u' : ℂ) + (t' : ℂ) * I)‖ ≤ C * (1 + Real.log (1 + |t'|)) ∧
      ‖G ((u' : ℂ) + (t' : ℂ) * I)‖ ≤ C * (1 + Real.log (1 + |t'|))) :
    (∫ t : ℝ, integrandH N P c F G ((σ : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, integrandH N P c F G ((b : ℂ) + (t : ℂ) * I) := by
  let h := integrandH N P c F G
  have hH_diff : DifferentiableOn ℂ h {s : ℂ | 1 / 2 < s.re} :=
    differentiableOn_integrandH hF hG
  have hMσ : Integrable (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * I)) :=
    integrable_vertical hN hP hσ le_rfl hσb hC hF hG hFG
  have hMb : Integrable (fun t : ℝ => h ((b : ℂ) + (t : ℂ) * I)) :=
    integrable_vertical hN hP hσ hσb le_rfl hC hF hG hFG
  let K₀ : ℝ := (48 / 5 : ℝ) * N ^ b * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) * C ^ 2
  have hK₀_nonneg : 0 ≤ K₀ := by
    have hN_pos : 0 < N := by linarith
    have hQ_nonneg : 0 ≤ ∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ :=
      Finset.sum_nonneg fun p hp =>
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg (by exact_mod_cast (hP p hp).pos.le) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hN_pos.le b)) hQ_nonneg) (sq_nonneg C)
  have hrect : ∀ T : ℝ,
      (∫ u : ℝ in σ..b, h ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u : ℝ in σ..b, h ((u : ℂ) + (T : ℂ) * I)) +
      I • (∫ t : ℝ in (-T)..T, h ((b : ℂ) + (t : ℂ) * I)) -
      I • (∫ t : ℝ in (-T)..T, h ((σ : ℂ) + (t : ℂ) * I)) = 0 := by
    intro T
    let z : ℂ := (σ : ℂ) + ((-T : ℝ) : ℂ) * I
    let w : ℂ := (b : ℂ) + (T : ℂ) * I
    have hz_re : z.re = σ := by simp [z]
    have hz_im : z.im = -T := by simp [z]
    have hw_re : w.re = b := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have hsub : (uIcc z.re w.re ×ℂ uIcc z.im w.im) ⊆ {s : ℂ | 1 / 2 < s.re} := by
      intro s hs
      rw [hz_re, hw_re, uIcc_of_le hσb] at hs
      show 1 / 2 < s.re
      linarith [hs.1.1]
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z w (hH_diff.mono hsub)
    simpa only [hz_re, hz_im, hw_re, hw_im] using hcauchy
  have hhoriz_bound : ∀ (T : ℝ),
      ‖∫ u : ℝ in σ..b, h ((u : ℂ) + (T : ℂ) * I)‖ ≤ K₀ * (1 + T ^ 2)⁻¹ * (b - σ) := by
    intro T
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := σ) (b := b) (f := fun u : ℝ => h ((u : ℂ) + (T : ℂ) * I))
      (C := K₀ * (1 + T ^ 2)⁻¹) fun u hu => by
        rw [uIoc_of_le hσb] at hu
        exact norm_integrandH_le_inv_sq hN hP hσ hu.1.le hu.2 hC hFG
    rwa [abs_of_nonneg (sub_nonneg.mpr hσb)] at hbnd
  have hlim_inv : Tendsto (fun T : ℝ => K₀ * (1 + T ^ 2)⁻¹ * (b - σ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      have hsq : Tendsto (fun T : ℝ => T ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      exact tendsto_atTop_add_const_left atTop (1 : ℝ) hsq
    simpa using (h1.const_mul K₀).mul_const (b - σ)
  have htop : Tendsto (fun T : ℝ => ∫ u : ℝ in σ..b, h ((u : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hhoriz_bound hlim_inv
  have hbot : Tendsto (fun T : ℝ => ∫ u : ℝ in σ..b, h ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) hlim_inv
    simpa [neg_sq] using hhoriz_bound (-T)
  have hright : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, h ((b : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, h ((b : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hMb tendsto_neg_atTop_atBot tendsto_id
  have hleft : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, h ((σ : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, h ((σ : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hMσ tendsto_neg_atTop_atBot tendsto_id
  have hlim_all : Tendsto (fun T : ℝ =>
      (∫ u : ℝ in σ..b, h ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u : ℝ in σ..b, h ((u : ℂ) + (T : ℂ) * I)) +
      I • (∫ t : ℝ in (-T)..T, h ((b : ℂ) + (t : ℂ) * I)) -
      I • (∫ t : ℝ in (-T)..T, h ((σ : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 (0 - 0 + I • (∫ t : ℝ, h ((b : ℂ) + (t : ℂ) * I)) -
        I • (∫ t : ℝ, h ((σ : ℂ) + (t : ℂ) * I)))) :=
    (((hbot.sub htop).add (hright.const_smul I)).sub (hleft.const_smul I))
  have hzero : Tendsto (fun T : ℝ =>
      (∫ u : ℝ in σ..b, h ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u : ℝ in σ..b, h ((u : ℂ) + (T : ℂ) * I)) +
      I • (∫ t : ℝ in (-T)..T, h ((b : ℂ) + (t : ℂ) * I)) -
      I • (∫ t : ℝ in (-T)..T, h ((σ : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 0) := by
    simp_rw [hrect]
    exact tendsto_const_nhds
  have heq0 := tendsto_nhds_unique hlim_all hzero
  simp only [sub_zero, zero_add, smul_eq_mul] at heq0
  have heq1 : I * (∫ t : ℝ, h ((b : ℂ) + (t : ℂ) * I)) =
      I * (∫ t : ℝ, h ((σ : ℂ) + (t : ℂ) * I)) := sub_eq_zero.mp heq0
  exact (mul_left_cancel₀ Complex.I_ne_zero heq1).symm

private lemma log_tail_ratio_bound {R t : ℝ} (hR : 2 ≤ R) (ht : R < |t|) :
    (1 + Real.log (1 + |t|)) ^ 2 / |t| ^ 3 ≤
      ((1 + Real.log (1 + R)) ^ 2 / R) * |t| ^ (-2 : ℝ) := by
  have hR_pos : 0 < R := by linarith
  have ht_pos : 0 < |t| := lt_trans hR_pos ht
  have h1R_pos : 0 < 1 + R := by linarith
  have h1t_pos : 0 < 1 + |t| := by linarith
  have hlogR_ge : 1 ≤ Real.log (1 + R) := by
    have hexp1 : Real.exp 1 ≤ 1 + R := by linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 + R) := Real.log_le_log (Real.exp_pos 1) hexp1
  have hA_ge : 2 ≤ 1 + Real.log (1 + R) := by linarith
  set y : ℝ := Real.sqrt (|t| / R)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos ht_pos hR_pos)
  have hy_ge1 : 1 ≤ y := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg ht_pos.le hR_pos.le), one_pow, one_le_div hR_pos]
    linarith
  have hy_sq : y ^ 2 = |t| / R := Real.sq_sqrt (div_nonneg ht_pos.le hR_pos.le)
  have hratio : (1 + |t|) / (1 + R) ≤ |t| / R := by
    rw [div_le_div_iff₀ h1R_pos hR_pos]
    nlinarith
  have hlog_diff : Real.log (1 + |t|) - Real.log (1 + R) ≤ 2 * (y - 1) := by
    rw [← Real.log_div h1t_pos.ne' h1R_pos.ne']
    calc
      Real.log ((1 + |t|) / (1 + R)) ≤ Real.log (|t| / R) :=
        Real.log_le_log (div_pos h1t_pos h1R_pos) hratio
      _ = Real.log (y ^ 2) := by rw [hy_sq]
      _ = 2 * Real.log y := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * (y - 1) := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hlin : 1 + Real.log (1 + |t|) ≤ (1 + Real.log (1 + R)) * y := by
    have h1 : 2 * (y - 1) ≤ (1 + Real.log (1 + R)) * (y - 1) :=
      mul_le_mul_of_nonneg_right hA_ge (by linarith)
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (1 + |t|) := by
    have : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith)
    linarith
  have hsq : (1 + Real.log (1 + |t|)) ^ 2 ≤ (1 + Real.log (1 + R)) ^ 2 * (|t| / R) := by
    calc
      (1 + Real.log (1 + |t|)) ^ 2 ≤ ((1 + Real.log (1 + R)) * y) ^ 2 :=
        sq_le_sq' (by linarith) hlin
      _ = (1 + Real.log (1 + R)) ^ 2 * y ^ 2 := by ring
      _ = (1 + Real.log (1 + R)) ^ 2 * (|t| / R) := by rw [hy_sq]
  have hrpow : |t| ^ (-2 : ℝ) = (|t| ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
  rw [hrpow]
  calc
    (1 + Real.log (1 + |t|)) ^ 2 / |t| ^ 3
      ≤ ((1 + Real.log (1 + R)) ^ 2 * (|t| / R)) / |t| ^ 3 :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ = ((1 + Real.log (1 + R)) ^ 2 / R) * (|t| ^ 2)⁻¹ := by
        field_simp [ht_pos.ne', hR_pos.ne']

private lemma tail_bound {N σ b C R : ℝ} {P : Finset ℕ} {c : ℕ → ℂ}
    {F G : ℂ → ℂ}
    (hN : 1 ≤ N) (hP : ∀ p ∈ P, p.Prime)
    (hσb : σ ≤ b) (hC : 0 ≤ C) (hR : 2 ≤ R)
    (hFG : ∀ (u' t' : ℝ), σ ≤ u' → u' ≤ b →
      ‖F ((u' : ℂ) + (t' : ℂ) * I)‖ ≤ C * (1 + Real.log (1 + |t'|)) ∧
      ‖G ((u' : ℂ) + (t' : ℂ) * I)‖ ≤ C * (1 + Real.log (1 + |t'|))) :
    ‖∫ t in {t : ℝ | R < |t|}, integrandH N P c F G ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      12 * N ^ σ * C ^ 2 * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) *
        (1 + Real.log (1 + R)) ^ 2 / R ^ 2 := by
  have hN_pos : 0 < N := by linarith
  have hR_pos : 0 < R := by linarith
  let A : ℝ := N ^ σ * C ^ 2 * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ)
  have hQ_nonneg : 0 ≤ ∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ :=
    Finset.sum_nonneg fun p hp =>
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (by exact_mod_cast (hP p hp).pos.le) _)
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hN_pos.le σ) (sq_nonneg C)) hQ_nonneg
  let B₀ : ℝ := (6 / 5 : ℝ) * A * ((1 + Real.log (1 + R)) ^ 2 / R)
  have hB₀_nonneg : 0 ≤ B₀ :=
    mul_nonneg (mul_nonneg (by norm_num) hA_nonneg) (div_nonneg (sq_nonneg _) hR_pos.le)
  have hpt : ∀ t ∈ {t : ℝ | R < |t|},
      ‖integrandH N P c F G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B₀ * |t| ^ (-2 : ℝ) := by
    intro t ht
    have ht_lt : R < |t| := ht
    have ht_pos : 0 < |t| := lt_trans hR_pos ht_lt
    unfold integrandH
    simp only [norm_mul]
    have hexp : ‖Complex.exp (((σ : ℂ) + (t : ℂ) * I) * (Real.log N : ℂ))‖ = N ^ σ := by
      rw [norm_exp_mul_ofReal, Real.rpow_def_of_pos hN_pos, mul_comm]
    have hQ := norm_polyQ_le (c := c) (t := t) hP (le_refl σ)
    have hFG' := hFG σ t le_rfl hσb
    have hlog_nonneg : 0 ≤ 1 + Real.log (1 + |t|) := by
      have : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith)
      linarith
    have hFG_prod : ‖F ((σ : ℂ) + (t : ℂ) * I)‖ * ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C ^ 2 * (1 + Real.log (1 + |t|)) ^ 2 := by
      have h1 := mul_le_mul hFG'.1 hFG'.2 (norm_nonneg _) (mul_nonneg hC hlog_nonneg)
      linarith [show C * (1 + Real.log (1 + |t|)) * (C * (1 + Real.log (1 + |t|))) =
        C ^ 2 * (1 + Real.log (1 + |t|)) ^ 2 by ring]
    have hK_le : ‖kernelK ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (6 / 5 : ℝ) / |t| ^ 3 := by
      set s : ℂ := (σ : ℂ) + (t : ℂ) * I
      have h1 : |t| ≤ ‖s + (1 : ℂ)‖ := norm_add_nat_ge_abs_im σ t 1
      have h2 : |t| ≤ ‖s + (2 : ℂ)‖ := norm_add_nat_ge_abs_im σ t 2
      have h3 : |t| ≤ ‖s + (3 : ℂ)‖ := norm_add_nat_ge_abs_im σ t 3
      have hprod : |t| ^ 3 ≤ ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := by
        have h12 : |t| * |t| ≤ ‖s + 1‖ * ‖s + 2‖ :=
          mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg _)
        have h123 : |t| * |t| * |t| ≤ ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ :=
          mul_le_mul h12 h3 (abs_nonneg t) (by positivity)
        calc
          |t| ^ 3 = |t| * |t| * |t| := by ring
          _ ≤ ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := h123
      unfold kernelK
      rw [norm_div, norm_mul, norm_mul]
      have h65 : ‖(6 / 5 : ℂ)‖ = (6 / 5 : ℝ) := by
        have : (6 / 5 : ℂ) = ((6 / 5 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [h65]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ht_pos 3) hprod
    have htail := log_tail_ratio_bound hR ht_lt
    calc
      ‖Complex.exp (((σ : ℂ) + (t : ℂ) * I) * (Real.log N : ℂ))‖ *
          ‖kernelK ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖polyQ P c ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖F ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖G ((σ : ℂ) + (t : ℂ) * I)‖
        = N ^ σ * ‖polyQ P c ((σ : ℂ) + (t : ℂ) * I)‖ *
          (‖kernelK ((σ : ℂ) + (t : ℂ) * I)‖ *
            (‖F ((σ : ℂ) + (t : ℂ) * I)‖ * ‖G ((σ : ℂ) + (t : ℂ) * I)‖)) := by
            rw [hexp]; ring
      _ ≤ N ^ σ * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) *
          (((6 / 5 : ℝ) / |t| ^ 3) * (C ^ 2 * (1 + Real.log (1 + |t|)) ^ 2)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hN_pos.le σ))
              (mul_le_mul hK_le hFG_prod (by positivity) (by positivity))
              (by positivity) (mul_nonneg (Real.rpow_nonneg hN_pos.le σ) hQ_nonneg)
      _ = (6 / 5 : ℝ) * A * ((1 + Real.log (1 + |t|)) ^ 2 / |t| ^ 3) := by
            dsimp [A]; ring
      _ ≤ (6 / 5 : ℝ) * A * (((1 + Real.log (1 + R)) ^ 2 / R) * |t| ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left htail (mul_nonneg (by norm_num) hA_nonneg)
      _ = B₀ * |t| ^ (-2 : ℝ) := by dsimp [B₀]; ring
  have hset_eq : {t : ℝ | R < |t|} = Ioi R ∪ Iio (-R) := by
    ext t
    simp [lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi R) (Iio (-R)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [mem_Ioi] at ht1
    rw [mem_Iio] at ht2
    linarith
  have hint_pos : IntegrableOn (fun t : ℝ => |t| ^ (-2 : ℝ)) (Ioi R) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (lt_trans hR_pos ht)]
  have hint_neg : IntegrableOn (fun t : ℝ => |t| ^ (-2 : ℝ)) (Iio (-R)) := by
    have hcomp : IntegrableOn (fun t : ℝ => |-t| ^ (-2 : ℝ)) (Ioi R) := by
      simpa [abs_neg] using hint_pos
    have hpre : (fun t : ℝ => -t) ⁻¹' Iio (-R) = Ioi R := by
      ext t; simp
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Iio (-R)) (f := fun t : ℝ => |t| ^ (-2 : ℝ))
    rw [hpre] at h1
    exact h1.mp hcomp
  have hint_union : IntegrableOn (fun t : ℝ => B₀ * |t| ^ (-2 : ℝ)) {t : ℝ | R < |t|} := by
    rw [hset_eq]
    exact (hint_pos.union hint_neg).const_mul B₀
  have hInt_pos : (∫ t in Ioi R, |t| ^ (-2 : ℝ)) = R⁻¹ := by
    have heq : (∫ t in Ioi R, |t| ^ (-2 : ℝ)) = ∫ t in Ioi R, t ^ (-2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [abs_of_pos (lt_trans hR_pos ht)]
    rw [heq, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos]
    norm_num
    rw [Real.rpow_neg_one]
  have hInt_neg : (∫ t in Iio (-R), |t| ^ (-2 : ℝ)) = R⁻¹ := by
    have hpre : (fun t : ℝ => -t) ⁻¹' Iio (-R) = Ioi R := by
      ext t; simp
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => |t| ^ (-2 : ℝ)) (Iio (-R))
    rw [hpre] at h1
    have h2 : (∫ t in Ioi R, |-t| ^ (-2 : ℝ)) = R⁻¹ := by
      simpa [abs_neg] using hInt_pos
    exact h1.symm.trans h2
  have hInt_union : (∫ t in {t : ℝ | R < |t|}, B₀ * |t| ^ (-2 : ℝ)) = B₀ * (2 * R⁻¹) := by
    rw [hset_eq, integral_const_mul, setIntegral_union hdisj measurableSet_Iio hint_pos hint_neg,
      hInt_pos, hInt_neg]
    ring
  have hmeas_set : MeasurableSet {t : ℝ | R < |t|} := by
    rw [hset_eq]
    exact measurableSet_Ioi.union measurableSet_Iio
  have hnorm_le : ‖∫ t in {t : ℝ | R < |t|}, integrandH N P c F G ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      ∫ t in {t : ℝ | R < |t|}, B₀ * |t| ^ (-2 : ℝ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint_union ?_
    filter_upwards [ae_restrict_mem hmeas_set] with t ht
    exact hpt t ht
  calc
    ‖∫ t in {t : ℝ | R < |t|}, integrandH N P c F G ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ B₀ * (2 * R⁻¹) := by rwa [hInt_union] at hnorm_le
    _ = (12 / 5 : ℝ) * (A * (1 + Real.log (1 + R)) ^ 2 / R ^ 2) := by
        dsimp [B₀, A]
        field_simp [hR_pos.ne']
        ring
    _ ≤ 12 * (A * (1 + Real.log (1 + R)) ^ 2 / R ^ 2) := by
        have hrest : 0 ≤ A * (1 + Real.log (1 + R)) ^ 2 / R ^ 2 :=
          div_nonneg (mul_nonneg hA_nonneg (sq_nonneg _)) (sq_nonneg R)
        exact mul_le_mul_of_nonneg_right (by norm_num) hrest
    _ = 12 * N ^ σ * C ^ 2 * (∑ p ∈ P, ‖c p‖ / (p : ℝ) ^ σ) *
        (1 + Real.log (1 + R)) ^ 2 / R ^ 2 := by
        dsimp [A]; ring

end AlpogeLiuChenNonprincipalSwitchMellinShift

theorem Conjectures.Goldbach.AlpogeLiuChenNonprincipalSwitchMellinShift : (by
  classical
  exact
    let K := fun s : ℂ => (6/5)/((s+1)*(s+2)*(s+3))
    ∀ (N : ℝ) (P : Finset ℕ) (c : ℕ → ℂ) (F G : ℂ → ℂ) (σ b C : ℝ),
      1 ≤ N → (∀ p ∈ P, p.Prime) → 1/2 < σ → σ ≤ b → 0 ≤ C →
      DifferentiableOn ℂ F {s : ℂ | 1/2 < s.re} →
      DifferentiableOn ℂ G {s : ℂ | 1/2 < s.re} →
      (∀ (u t : ℝ), σ ≤ u → u ≤ b →
        ‖F ((u : ℂ)+(t : ℂ)*Complex.I)‖ ≤ C*(1+Real.log (1+|t|)) ∧
        ‖G ((u : ℂ)+(t : ℂ)*Complex.I)‖ ≤ C*(1+Real.log (1+|t|))) →
      let Q := fun s : ℂ =>
        ∑ p ∈ P, c p * Complex.exp (-s*(Real.log (p : ℝ) : ℂ))
      let M := fun (u t : ℝ) =>
        let s := (u : ℂ)+(t : ℂ)*Complex.I
        Complex.exp (s*(Real.log N : ℂ))*K s*Q s*F s*G s
      MeasureTheory.Integrable (M σ) ∧ MeasureTheory.Integrable (M b) ∧
        (∫ t : ℝ, M σ t) = (∫ t : ℝ, M b t) ∧
        (∀ R : ℝ, 2 ≤ R →
          ‖∫ t in {t : ℝ | R < |t|}, M σ t‖ ≤
            12*N^σ*C^2*(∑ p ∈ P, ‖c p‖/(p : ℝ)^σ)*
              (1+Real.log (1+R))^2/R^2)) := by
  dsimp only
  intro N P c F G σ b C hN hP hσ hσb hC hF hG hFG
  exact ⟨
    AlpogeLiuChenNonprincipalSwitchMellinShift.integrable_vertical hN hP hσ le_rfl hσb hC hF hG hFG,
    AlpogeLiuChenNonprincipalSwitchMellinShift.integrable_vertical hN hP hσ hσb le_rfl hC hF hG hFG,
    AlpogeLiuChenNonprincipalSwitchMellinShift.contour_shift hN hP hσ hσb hC hF hG hFG,
    fun R hR => AlpogeLiuChenNonprincipalSwitchMellinShift.tail_bound hN hP hσb hC hR hFG⟩

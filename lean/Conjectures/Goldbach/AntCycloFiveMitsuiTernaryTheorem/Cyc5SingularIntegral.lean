import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared

/-!
# 4D Singular Integral for `Cyc5`

Defines the 1D Dirichlet kernel `sing_dirichletSum`, the 4D box kernel `sing_boxKernel`,
the 1D singular integral `sing_integral1D`, and the 4D singular integral `sing_integral4D`,
and proves:
* Exact 4D factorization of `sing_boxKernel` and `sing_integral4D`
* Reality `(sing_integral4D z δ).im = 0`
* Dirichlet kernel bound `‖sing_dirichletSum H β‖ ≤ 1 / (2 * |β|)` for `0 < |β| ≤ 1/2`
* Exact evaluation of `sing_integral1D H r (1 / 2)` as ternary interval counting
* Tail bound `‖sing_integral1D H r (1 / 2) - sing_integral1D H r δ‖ ≤ 1 / (8 * δ ^ 2)`
* Strict lower bound `(sing_integral4D z δ).re ≥ ((boxHalfWidth z : ℝ)^2 / 4)^4`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory intervalIntegral

/-- 1D centered Dirichlet sum `∑_{m = -H}^H e(t * m)`. -/
noncomputable def sing_dirichletSum (H : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), e1 (t * (m : ℝ))

/-- 4D box exponential kernel `∑_{x ∈ primeBox z} e4(β, x)`. -/
noncomputable def sing_boxKernel (z : Cyc5) (β0 β1 β2 β3 : ℝ) : ℂ :=
  ∑ x ∈ primeBox z, e4 β0 β1 β2 β3 x

/-- 1D singular integral `∫_{-δ}^{δ} D_H(β)^3 e(-β * r) dβ`. -/
noncomputable def sing_integral1D (H : ℕ) (r : ℤ) (δ : ℝ) : ℂ :=
  ∫ β in (-δ)..δ, (sing_dirichletSum H β) ^ 3 * e1 (-β * (r : ℝ))

/-- 4D singular integral `∫_{[-δ, δ]^4} K_z(β)^3 e4(-β, z) dβ`. -/
noncomputable def sing_integral4D (z : Cyc5) (δ : ℝ) : ℂ :=
  ∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ,
    (sing_boxKernel z β0 β1 β2 β3) ^ 3 * e4 (-β0) (-β1) (-β2) (-β3) z

lemma continuous_sing_dirichletSum (H : ℕ) : Continuous (sing_dirichletSum H) := by
  classical
  unfold sing_dirichletSum
  induction Finset.Icc (-(H : ℤ)) (H : ℤ) using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_e1_mul a).add ih

lemma continuous_sing_boxKernel (z : Cyc5) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => sing_boxKernel z p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  classical
  unfold sing_boxKernel
  induction primeBox z using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ × ℝ => (0 : ℂ))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_e4 a).add ih

lemma norm_sing_boxKernel_le (z : Cyc5) (β0 β1 β2 β3 : ℝ) :
    ‖sing_boxKernel z β0 β1 β2 β3‖ ≤ ((primeBox z).card : ℝ) := by
  unfold sing_boxKernel
  calc ‖∑ x ∈ primeBox z, e4 β0 β1 β2 β3 x‖
      ≤ ∑ x ∈ primeBox z, ‖e4 β0 β1 β2 β3 x‖ := norm_sum_le _ _
    _ = ∑ _x ∈ primeBox z, (1 : ℝ) := by simp_rw [norm_e4]
    _ = ((primeBox z).card : ℝ) := by simp

/-- Exact factorization of the 4D box kernel into a phase times four 1D Dirichlet sums. -/
lemma sing_boxKernel_factor (z : Cyc5) (β0 β1 β2 β3 : ℝ) :
    sing_boxKernel z β0 β1 β2 β3 =
      e4 β0 β1 β2 β3 (boxCenter z) *
      sing_dirichletSum (boxHalfWidth z) β0 *
      sing_dirichletSum (boxHalfWidth z) β1 *
      sing_dirichletSum (boxHalfWidth z) β2 *
      sing_dirichletSum (boxHalfWidth z) β3 := by
  unfold sing_boxKernel primeBox
  set c := boxCenter z
  set H : ℤ := (boxHalfWidth z : ℤ)
  have hinj : Function.Injective (fun p : ((ℤ × ℤ) × ℤ) × ℤ => (⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩ : Cyc5)) := by
    rintro ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ h
    simp only [Cyc5.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  simp_rw [e4_factor, mul_assoc]
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hshift : ∀ (ci : ℤ) (β : ℝ),
      ∑ m ∈ Finset.Icc (ci - H) (ci + H), e1 (β * (m : ℝ)) =
        e1 (β * (ci : ℝ)) * sing_dirichletSum (boxHalfWidth z) β := by
    intro ci β
    unfold sing_dirichletSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => ci + k) ?_ ?_ ?_ ?_ |>.symm
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      constructor <;> omega
    · intro k1 _ k2 _ heq; omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m - ci, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      rw [← e1_add]; congr 1; push_cast; ring
  rw [hshift c.c0 β0, hshift c.c1 β1, hshift c.c2 β2, hshift c.c3 β3]
  ring

/-- Exact factorization of the 4D singular integral into four 1D singular integrals. -/
lemma sing_integral4D_factor (z : Cyc5) (δ : ℝ) :
    sing_integral4D z δ =
      sing_integral1D (boxHalfWidth z) (z.c0 - 3 * (boxCenter z).c0) δ *
      sing_integral1D (boxHalfWidth z) (z.c1 - 3 * (boxCenter z).c1) δ *
      sing_integral1D (boxHalfWidth z) (z.c2 - 3 * (boxCenter z).c2) δ *
      sing_integral1D (boxHalfWidth z) (z.c3 - 3 * (boxCenter z).c3) δ := by
  unfold sing_integral4D sing_integral1D
  have hintegrand : ∀ β0 β1 β2 β3 : ℝ,
      (sing_boxKernel z β0 β1 β2 β3) ^ 3 * e4 (-β0) (-β1) (-β2) (-β3) z =
        ((sing_dirichletSum (boxHalfWidth z) β0) ^ 3 *
          e1 (-β0 * ((z.c0 - 3 * (boxCenter z).c0 : ℤ) : ℝ))) *
        ((sing_dirichletSum (boxHalfWidth z) β1) ^ 3 *
          e1 (-β1 * ((z.c1 - 3 * (boxCenter z).c1 : ℤ) : ℝ))) *
        ((sing_dirichletSum (boxHalfWidth z) β2) ^ 3 *
          e1 (-β2 * ((z.c2 - 3 * (boxCenter z).c2 : ℤ) : ℝ))) *
        ((sing_dirichletSum (boxHalfWidth z) β3) ^ 3 *
          e1 (-β3 * ((z.c3 - 3 * (boxCenter z).c3 : ℤ) : ℝ))) := by
    intro β0 β1 β2 β3
    rw [sing_boxKernel_factor, e4_factor, e4_factor]
    have hphase : ∀ (β : ℝ) (ci zi : ℤ),
        (e1 (β * (ci : ℝ))) ^ 3 * e1 (-β * (zi : ℝ)) =
          e1 (-β * ((zi - 3 * ci : ℤ) : ℝ)) := by
      intro β ci zi
      rw [pow_three, ← e1_add, ← e1_add, ← e1_add]
      congr 1; push_cast; ring
    have h0 := hphase β0 (boxCenter z).c0 z.c0
    have h1 := hphase β1 (boxCenter z).c1 z.c1
    have h2 := hphase β2 (boxCenter z).c2 z.c2
    have h3 := hphase β3 (boxCenter z).c3 z.c3
    calc (e1 (β0 * (boxCenter z).c0) * e1 (β1 * (boxCenter z).c1) *
            e1 (β2 * (boxCenter z).c2) * e1 (β3 * (boxCenter z).c3) *
            sing_dirichletSum (boxHalfWidth z) β0 *
            sing_dirichletSum (boxHalfWidth z) β1 *
            sing_dirichletSum (boxHalfWidth z) β2 *
            sing_dirichletSum (boxHalfWidth z) β3) ^ 3 *
          (e1 (-β0 * z.c0) * e1 (-β1 * z.c1) * e1 (-β2 * z.c2) * e1 (-β3 * z.c3))
        = ((sing_dirichletSum (boxHalfWidth z) β0) ^ 3 *
            ((e1 (β0 * (boxCenter z).c0)) ^ 3 * e1 (-β0 * z.c0))) *
          ((sing_dirichletSum (boxHalfWidth z) β1) ^ 3 *
            ((e1 (β1 * (boxCenter z).c1)) ^ 3 * e1 (-β1 * z.c1))) *
          ((sing_dirichletSum (boxHalfWidth z) β2) ^ 3 *
            ((e1 (β2 * (boxCenter z).c2)) ^ 3 * e1 (-β2 * z.c2))) *
          ((sing_dirichletSum (boxHalfWidth z) β3) ^ 3 *
            ((e1 (β3 * (boxCenter z).c3)) ^ 3 * e1 (-β3 * z.c3))) := by ring
      _ = _ := by rw [h0, h1, h2, h3]
  let f0 : ℝ → ℂ := fun β0 =>
    (sing_dirichletSum (boxHalfWidth z) β0) ^ 3 *
      e1 (-β0 * ((z.c0 - 3 * (boxCenter z).c0 : ℤ) : ℝ))
  let f1 : ℝ → ℂ := fun β1 =>
    (sing_dirichletSum (boxHalfWidth z) β1) ^ 3 *
      e1 (-β1 * ((z.c1 - 3 * (boxCenter z).c1 : ℤ) : ℝ))
  let f2 : ℝ → ℂ := fun β2 =>
    (sing_dirichletSum (boxHalfWidth z) β2) ^ 3 *
      e1 (-β2 * ((z.c2 - 3 * (boxCenter z).c2 : ℤ) : ℝ))
  let f3 : ℝ → ℂ := fun β3 =>
    (sing_dirichletSum (boxHalfWidth z) β3) ^ 3 *
      e1 (-β3 * ((z.c3 - 3 * (boxCenter z).c3 : ℤ) : ℝ))
  have hint_f : ∀ β0 β1 β2 β3 : ℝ,
      (sing_boxKernel z β0 β1 β2 β3) ^ 3 * e4 (-β0) (-β1) (-β2) (-β3) z =
        f0 β0 * (f1 β1 * (f2 β2 * f3 β3)) := fun β0 β1 β2 β3 => by
    rw [hintegrand]; simp only [f0, f1, f2, f3]; ring
  simp_rw [hint_f, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  change (∫ β0 in (-δ)..δ, f0 β0) * ((∫ β1 in (-δ)..δ, f1 β1) *
    ((∫ β2 in (-δ)..δ, f2 β2) * (∫ β3 in (-δ)..δ, f3 β3))) =
    (((∫ β0 in (-δ)..δ, f0 β0) * (∫ β1 in (-δ)..δ, f1 β1)) *
      (∫ β2 in (-δ)..δ, f2 β2)) * (∫ β3 in (-δ)..δ, f3 β3)
  ring

lemma sing_dirichletSum_im_eq_zero (H : ℕ) (β : ℝ) :
    (sing_dirichletSum H β).im = 0 := by
  have hconj : starRingEnd ℂ (sing_dirichletSum H β) = sing_dirichletSum H β := by
    unfold sing_dirichletSum
    rw [map_sum]
    refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro m1 _ m2 _ h; omega
    · intro m hm; exact ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩
    · intro m _
      unfold e1
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
      push_cast; ring
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

lemma sing_dirichletSum_neg (H : ℕ) (β : ℝ) :
    sing_dirichletSum H (-β) = sing_dirichletSum H β := by
  unfold sing_dirichletSum
  refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro m1 _ m2 _ h; omega
  · intro m hm; exact ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩
  · intro m _; congr 1; push_cast; ring

lemma sing_integral1D_im_eq_zero (H : ℕ) (r : ℤ) (δ : ℝ) :
    (sing_integral1D H r δ).im = 0 := by
  unfold sing_integral1D
  let f : ℝ → ℂ := fun β => (sing_dirichletSum H β) ^ 3 * e1 (-β * (r : ℝ))
  have hf_cont : Continuous f := by
    refine ((continuous_sing_dirichletSum H).pow 3).mul ?_
    unfold e1; fun_prop
  have him_pull : (∫ β in (-δ)..δ, f β).im = ∫ β in (-δ)..δ, (f β).im := by
    simpa using (Complex.imCLM.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (-δ) δ)).symm
  rw [him_pull]
  have hodd : ∀ β : ℝ, (f (-β)).im = -(f β).im := by
    intro β
    have hconj : f (-β) = starRingEnd ℂ (f β) := by
      simp only [f, sing_dirichletSum_neg, map_mul, map_pow]
      have hd : starRingEnd ℂ (sing_dirichletSum H β) = sing_dirichletSum H β := by
        apply Complex.ext
        · simp
        · simp [sing_dirichletSum_im_eq_zero]
      rw [hd]
      congr 1
      unfold e1
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hconj, Complex.conj_im]
  have hsym : ∫ β in (-δ)..δ, (f (-β)).im = ∫ β in (-δ)..δ, (f β).im := by
    simpa [neg_neg] using intervalIntegral.integral_comp_neg (fun β => (f β).im) (a := -δ) (b := δ)
  have hneg : ∫ β in (-δ)..δ, (f (-β)).im = -(∫ β in (-δ)..δ, (f β).im) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

/-- Classic Dirichlet kernel bound: `‖D_H(β)‖ ≤ 1 / (2 * |β|)` for `0 < |β| ≤ 1 / 2`. -/
lemma sing_dirichletSum_norm_le (H : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβhalf : |β| ≤ 1 / 2) :
    ‖sing_dirichletSum H β‖ ≤ 1 / (2 * |β|) := by
  have htel : (e1 (β / 2) - e1 (-β / 2)) * sing_dirichletSum H β =
      e1 (β * ((H : ℝ) + 1 / 2)) - e1 (β * (-(H : ℝ) - 1 / 2)) := by
    unfold sing_dirichletSum
    rw [Finset.mul_sum]
    have hstep : ∀ m : ℤ,
        (e1 (β / 2) - e1 (-β / 2)) * e1 (β * (m : ℝ)) =
          e1 (β * ((m : ℝ) + 1 / 2)) - e1 (β * ((m : ℝ) - 1 / 2)) := by
      intro m
      rw [sub_mul, ← e1_add, ← e1_add]
      congr 2 <;> ring
    simp_rw [hstep]
    -- Telescoping sum over Finset.Icc (-(H : ℤ)) (H : ℤ)
    have hsum : ∀ n : ℕ,
        ∑ m ∈ Finset.Icc (-(H : ℤ)) (-(H : ℤ) + (n : ℤ)),
          (e1 (β * ((m : ℝ) + 1 / 2)) - e1 (β * ((m : ℝ) - 1 / 2))) =
        e1 (β * ((-(H : ℝ) + (n : ℝ)) + 1 / 2)) - e1 (β * (-(H : ℝ) - 1 / 2)) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc (-(H : ℤ)) (-(H : ℤ) + ((k + 1 : ℕ) : ℤ)) =
            insert (-(H : ℤ) + ((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(H : ℤ)) (-(H : ℤ) + (k : ℤ))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        push_cast
        have heq : (-(H : ℝ) + ((k : ℝ) + 1)) - 1 / 2 = (-(H : ℝ) + (k : ℝ)) + 1 / 2 := by ring
        rw [heq]; ring
    have h2H := hsum (2 * H)
    have hhi : -(H : ℤ) + ((2 * H : ℕ) : ℤ) = (H : ℤ) := by omega
    rw [hhi] at h2H
    rw [h2H]
    congr 2; push_cast; ring
  have hnorm_lhs : ‖e1 (β / 2) - e1 (-β / 2)‖ = 2 * |Real.sin (Real.pi * β)| := by
    have hdiff : e1 (β / 2) - e1 (-β / 2) = ((2 * Real.sin (Real.pi * β) : ℝ) : ℂ) * Complex.I := by
      unfold e1
      have h1 : ((2 * Real.pi * (β / 2) : ℝ) : ℂ) * Complex.I = ((Real.pi * β : ℝ) : ℂ) * Complex.I := by
        congr 1; push_cast; ring
      have h2 : ((2 * Real.pi * (-β / 2) : ℝ) : ℂ) * Complex.I = ((-(Real.pi * β) : ℝ) : ℂ) * Complex.I := by
        congr 1; push_cast; ring
      rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
          Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    simp
  have hnorm_rhs : ‖e1 (β * ((H : ℝ) + 1 / 2)) - e1 (β * (-(H : ℝ) - 1 / 2))‖ ≤ 2 := by
    calc ‖e1 (β * ((H : ℝ) + 1 / 2)) - e1 (β * (-(H : ℝ) - 1 / 2))‖
        ≤ ‖e1 (β * ((H : ℝ) + 1 / 2))‖ + ‖e1 (β * (-(H : ℝ) - 1 / 2))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e1, norm_e1]; norm_num
  have hjordan : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    have h0 : 0 ≤ Real.pi * |β| := mul_nonneg Real.pi_pos.le (abs_nonneg β)
    have hle : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h0 hle
    have hlhs : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by
      field_simp [Real.pi_ne_zero]
    rw [hlhs] at hsin
    have habs_sin : Real.sin (Real.pi * |β|) = |Real.sin (Real.pi * β)| := by
      rcases le_or_gt 0 β with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hpos)
          (by nlinarith [Real.pi_pos, abs_of_nonneg hpos])
      · rw [abs_of_neg hneg, mul_neg, Real.sin_neg]
        symm
        rw [abs_of_nonpos]
        have hpos_sin : 0 ≤ Real.sin (Real.pi * (-β)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos, abs_of_neg hneg])
        rw [mul_neg, Real.sin_neg] at hpos_sin
        linarith
    rw [← habs_sin]; exact hsin
  have habs_pos : 0 < |β| := abs_pos.mpr hβ0
  have hmul : 4 * |β| * ‖sing_dirichletSum H β‖ ≤ 2 := by
    calc 4 * |β| * ‖sing_dirichletSum H β‖
        ≤ (2 * |Real.sin (Real.pi * β)|) * ‖sing_dirichletSum H β‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖(e1 (β / 2) - e1 (-β / 2)) * sing_dirichletSum H β‖ := by rw [norm_mul, hnorm_lhs]
      _ = ‖e1 (β * ((H : ℝ) + 1 / 2)) - e1 (β * (-(H : ℝ) - 1 / 2))‖ := by rw [htel]
      _ ≤ 2 := hnorm_rhs
  rw [le_div_iff₀ (by positivity : 0 < 2 * |β|)]
  linarith

lemma sing_integral_finset_sum {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x t)
    have hft : IntervalIntegrable (fun u => ∑ i ∈ t, f i u) volume a b := by
      have hfun : (fun u => ∑ i ∈ t, f i u) = ∑ i ∈ t, f i :=
        funext fun u => (Finset.sum_apply u t f).symm
      rw [hfun]
      exact IntervalIntegrable.sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hxt]
    rw [intervalIntegral.integral_add hfx hft, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma sing_integral_e1_half (m : ℤ) :
    ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), e1 (β * (m : ℝ)) = if m = 0 then 1 else 0 := by
  have hper : Function.Periodic (fun β : ℝ => e1 (β * (m : ℝ))) 1 := by
    intro β
    dsimp only
    have : (β + 1) * (m : ℝ) = β * (m : ℝ) + (m : ℝ) := by ring
    rw [this, e1_add_int]
  have hshift := hper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  have h1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have h2 : (0 : ℝ) + 1 = 1 := by norm_num
  rw [h1, h2] at hshift
  rw [hshift, integral_e1_int_01]

/-- Exact evaluation of `sing_integral1D H r (1 / 2)` as ternary interval counting. -/
lemma sing_integral1D_half_re_ge (H : ℕ) (hH : 4 ≤ H) {r : ℤ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    (H : ℝ) ^ 2 / 2 ≤ (sing_integral1D H r (1 / 2)).re := by
  classical
  unfold sing_integral1D
  let I := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hexp : ∀ β : ℝ,
      (sing_dirichletSum H β) ^ 3 * e1 (-β * (r : ℝ)) =
        ∑ t ∈ (I ×ˢ I) ×ˢ I, e1 (β * ((t.1.1 + t.1.2 + t.2 - r : ℤ) : ℝ)) := by
    intro β
    unfold sing_dirichletSum
    rw [pow_three, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ =>
      Finset.sum_congr rfl fun m3 _ => ?_
    rw [← e1_add, ← e1_add, ← e1_add]
    congr 1; push_cast; ring
  simp_rw [hexp]
  have hswap : ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      ∑ t ∈ (I ×ˢ I) ×ˢ I, e1 (β * ((t.1.1 + t.1.2 + t.2 - r : ℤ) : ℝ)) =
      ∑ t ∈ (I ×ˢ I) ×ˢ I, ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        e1 (β * ((t.1.1 + t.1.2 + t.2 - r : ℤ) : ℝ)) := by
    apply sing_integral_finset_sum
    intro t _
    exact (continuous_e1_mul _).intervalIntegrable _ _
  rw [hswap]
  simp_rw [sing_integral_e1_half, sub_eq_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [Complex.natCast_re]
  -- Injection from Icc 0 (H - 2) × Icc (-(H - 2)) 0 into the filtered set
  let A := Finset.Icc (0 : ℤ) ((H : ℤ) - 2) ×ˢ Finset.Icc (-((H : ℤ) - 2)) (0 : ℤ)
  have hcard_le : A.card ≤ (((I ×ˢ I) ×ˢ I).filter (fun t => t.1.1 + t.1.2 + t.2 = r)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((p.1, p.2), r - p.1 - p.2)) ?_ ?_
    · intro p hp
      simp only [A, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩⟩, by omega⟩
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 h.1.2
  have hA_card : A.card = (H - 1) ^ 2 := by
    simp only [A, Finset.card_product, Int.card_Icc]
    have h1 : ((H : ℤ) - 2 + 1 - 0).toNat = H - 1 := by omega
    have h2 : (0 + 1 - -((H : ℤ) - 2)).toNat = H - 1 := by omega
    rw [h1, h2, sq]
  have hle_R : ((H - 1 : ℕ) : ℝ) ^ 2 ≤
      ((((I ×ˢ I) ×ˢ I).filter (fun t => t.1.1 + t.1.2 + t.2 = r)).card : ℝ) := by
    exact_mod_cast (hA_card ▸ hcard_le)
  have hcast : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ H)
  rw [hcast] at hle_R
  have hH4 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  nlinarith

/-- Tail bound for the 1D singular integral:
`‖sing_integral1D H r (1 / 2) - sing_integral1D H r δ‖ ≤ 1 / (8 * δ ^ 2)` for `0 < δ ≤ 1 / 2`. -/
lemma sing_integral1D_tail_le (H : ℕ) (r : ℤ) {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ‖sing_integral1D H r (1 / 2) - sing_integral1D H r δ‖ ≤ 1 / (8 * δ ^ 2) := by
  let f : ℝ → ℂ := fun β => (sing_dirichletSum H β) ^ 3 * e1 (-β * (r : ℝ))
  have hf_cont : Continuous f := by
    refine ((continuous_sing_dirichletSum H).pow 3).mul ?_
    unfold e1; fun_prop
  have hsplit : sing_integral1D H r (1 / 2) - sing_integral1D H r δ =
      (∫ β in (-(1 / 2 : ℝ))..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β) := by
    unfold sing_integral1D
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-δ))
      (hf_cont.intervalIntegrable (μ := volume) (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) δ)
      (hf_cont.intervalIntegrable (μ := volume) δ (1 / 2 : ℝ))
    linear_combination -h2 - h1
  rw [hsplit]
  have hcont_g : ContinuousOn (fun β : ℝ => 1 / (8 * β ^ 3)) (Set.uIcc δ (1 / 2 : ℝ)) := by
    intro β hβ
    rw [Set.uIcc_of_le hδhalf] at hβ
    have hβpos : 0 < β := lt_of_lt_of_le hδ0 hβ.1
    have hne : (8 : ℝ) * β ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hβpos.ne')
    exact (ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (continuousAt_id.pow 3)) hne).continuousWithinAt
  have heval_g : ∫ β in δ..(1 / 2 : ℝ), (1 / (8 * β ^ 3)) = 1 / (16 * δ ^ 2) - 1 / 4 := by
    have hderiv : ∀ β ∈ Set.uIcc δ (1 / 2 : ℝ),
        HasDerivAt (fun x : ℝ => -(1 / (16 * x ^ 2))) (1 / (8 * β ^ 3)) β := by
      intro β hβ
      rw [Set.uIcc_of_le hδhalf] at hβ
      have hβne : β ≠ 0 := (lt_of_lt_of_le hδ0 hβ.1).ne'
      have h1 : HasDerivAt (fun x : ℝ => 16 * x ^ 2) (16 * (2 * β ^ (2 - 1))) β :=
        (hasDerivAt_pow 2 β).const_mul (16 : ℝ)
      have h2 := (h1.inv (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβne))).neg
      convert h2 using 1
      · ext x; simp [one_div]
      · field_simp [hβne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable]
    norm_num; ring
  have hbound_pos : ‖∫ β in δ..(1 / 2 : ℝ), f β‖ ≤ 1 / (16 * δ ^ 2) := by
    have hle1 : ‖∫ β in δ..(1 / 2 : ℝ), f β‖ ≤ ∫ β in δ..(1 / 2 : ℝ), (1 / (8 * β ^ 3)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hδhalf ?_ hcont_g.intervalIntegrable
      refine Filter.Eventually.of_forall fun β hβ => ?_
      have hβpos : 0 < β := lt_of_lt_of_le hδ0 hβ.1.le
      have hβabs : |β| = β := abs_of_pos hβpos
      have hD := sing_dirichletSum_norm_le H hβpos.ne' (by rw [hβabs]; exact hβ.2)
      rw [hβabs] at hD
      simp only [f, norm_mul, norm_pow, norm_e1, mul_one]
      calc ‖sing_dirichletSum H β‖ ^ 3
          ≤ (1 / (2 * β)) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hD 3
        _ = 1 / (8 * β ^ 3) := by ring
    linarith [heval_g]
  have hbound_neg : ‖∫ β in (-(1 / 2 : ℝ))..(-δ), f β‖ ≤ 1 / (16 * δ ^ 2) := by
    have hcomp : ∫ β in (-(1 / 2 : ℝ))..(-δ), f β = ∫ β in δ..(1 / 2 : ℝ), f (-β) := by
      rw [← intervalIntegral.integral_comp_neg f (a := δ) (b := 1 / 2)]
    rw [hcomp]
    have hle1 : ‖∫ β in δ..(1 / 2 : ℝ), f (-β)‖ ≤ ∫ β in δ..(1 / 2 : ℝ), (1 / (8 * β ^ 3)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hδhalf ?_ hcont_g.intervalIntegrable
      refine Filter.Eventually.of_forall fun β hβ => ?_
      have hβpos : 0 < β := lt_of_lt_of_le hδ0 hβ.1.le
      have hβabs : |β| = β := abs_of_pos hβpos
      have hD := sing_dirichletSum_norm_le H hβpos.ne' (by rw [hβabs]; exact hβ.2)
      rw [hβabs] at hD
      simp only [f, sing_dirichletSum_neg, norm_mul, norm_pow, norm_e1, mul_one]
      calc ‖sing_dirichletSum H β‖ ^ 3
          ≤ (1 / (2 * β)) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hD 3
        _ = 1 / (8 * β ^ 3) := by ring
    linarith [heval_g]
  calc ‖(∫ β in (-(1 / 2 : ℝ))..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β)‖
      ≤ ‖∫ β in (-(1 / 2 : ℝ))..(-δ), f β‖ + ‖∫ β in δ..(1 / 2 : ℝ), f β‖ := norm_add_le _ _
    _ ≤ 1 / (16 * δ ^ 2) + 1 / (16 * δ ^ 2) := add_le_add hbound_neg hbound_pos
    _ = 1 / (8 * δ ^ 2) := by ring

/-- Strict lower bound and reality for the 4D singular integral `sing_integral4D z δ`. -/
theorem sing_integral4D_lower_bound (z : Cyc5) {δ : ℝ}
    (hH : 4 ≤ boxHalfWidth z) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (htail : 1 / (8 * δ ^ 2) ≤ (boxHalfWidth z : ℝ) ^ 2 / 4) :
    ((boxHalfWidth z : ℝ) ^ 2 / 4) ^ 4 ≤ (sing_integral4D z δ).re ∧
    (sing_integral4D z δ).im = 0 := by
  rw [sing_integral4D_factor]
  have h1D : ∀ a : ℤ,
      ((boxHalfWidth z : ℝ) ^ 2 / 4) ≤ (sing_integral1D (boxHalfWidth z) (a - 3 * (a / 3)) δ).re ∧
      (sing_integral1D (boxHalfWidth z) (a - 3 * (a / 3)) δ).im = 0 := by
    intro a
    refine ⟨?_, sing_integral1D_im_eq_zero _ _ _⟩
    have hr0 : 0 ≤ a - 3 * (a / 3) := by omega
    have hr2 : a - 3 * (a / 3) ≤ 2 := by omega
    have hhalf := sing_integral1D_half_re_ge (boxHalfWidth z) hH hr0 hr2
    have hdt := sing_integral1D_tail_le (boxHalfWidth z) (a - 3 * (a / 3)) hδ0 hδhalf
    have hre_diff : |(sing_integral1D (boxHalfWidth z) (a - 3 * (a / 3)) (1 / 2)).re -
        (sing_integral1D (boxHalfWidth z) (a - 3 * (a / 3)) δ).re| ≤ 1 / (8 * δ ^ 2) := by
      have := Complex.abs_re_le_norm (sing_integral1D (boxHalfWidth z) (a - 3 * (a / 3)) (1 / 2) -
        sing_integral1D (boxHalfWidth z) (a - 3 * (a / 3)) δ)
      simpa using this.trans hdt
    linarith [(abs_le.mp hre_diff).2]
  have h0 := h1D z.c0
  have h1 := h1D z.c1
  have h2 := h1D z.c2
  have h3 := h1D z.c3
  simp only [boxCenter]
  have him : (sing_integral1D (boxHalfWidth z) (z.c0 - 3 * (z.c0 / 3)) δ *
      sing_integral1D (boxHalfWidth z) (z.c1 - 3 * (z.c1 / 3)) δ *
      sing_integral1D (boxHalfWidth z) (z.c2 - 3 * (z.c2 / 3)) δ *
      sing_integral1D (boxHalfWidth z) (z.c3 - 3 * (z.c3 / 3)) δ).im = 0 := by
    simp only [Complex.mul_im, Complex.mul_re, h0.2, h1.2, h2.2, h3.2]
    ring
  have hre : (sing_integral1D (boxHalfWidth z) (z.c0 - 3 * (z.c0 / 3)) δ *
      sing_integral1D (boxHalfWidth z) (z.c1 - 3 * (z.c1 / 3)) δ *
      sing_integral1D (boxHalfWidth z) (z.c2 - 3 * (z.c2 / 3)) δ *
      sing_integral1D (boxHalfWidth z) (z.c3 - 3 * (z.c3 / 3)) δ).re =
      (sing_integral1D (boxHalfWidth z) (z.c0 - 3 * (z.c0 / 3)) δ).re *
      (sing_integral1D (boxHalfWidth z) (z.c1 - 3 * (z.c1 / 3)) δ).re *
      (sing_integral1D (boxHalfWidth z) (z.c2 - 3 * (z.c2 / 3)) δ).re *
      (sing_integral1D (boxHalfWidth z) (z.c3 - 3 * (z.c3 / 3)) δ).re := by
    simp only [Complex.mul_re, Complex.mul_im, h0.2, h1.2, h2.2, h3.2]
    ring
  refine ⟨?_, him⟩
  rw [hre]
  have hnn : 0 ≤ (boxHalfWidth z : ℝ) ^ 2 / 4 := by positivity
  have h01 : ((boxHalfWidth z : ℝ) ^ 2 / 4) ^ 2 ≤
      (sing_integral1D (boxHalfWidth z) (z.c0 - 3 * (z.c0 / 3)) δ).re *
      (sing_integral1D (boxHalfWidth z) (z.c1 - 3 * (z.c1 / 3)) δ).re := by
    rw [sq]; exact mul_le_mul h0.1 h1.1 hnn (le_trans hnn h0.1)
  have h23 : ((boxHalfWidth z : ℝ) ^ 2 / 4) ^ 2 ≤
      (sing_integral1D (boxHalfWidth z) (z.c2 - 3 * (z.c2 / 3)) δ).re *
      (sing_integral1D (boxHalfWidth z) (z.c3 - 3 * (z.c3 / 3)) δ).re := by
    rw [sq]; exact mul_le_mul h2.1 h3.1 hnn (le_trans hnn h2.1)
  calc ((boxHalfWidth z : ℝ) ^ 2 / 4) ^ 4
      = ((boxHalfWidth z : ℝ) ^ 2 / 4) ^ 2 * ((boxHalfWidth z : ℝ) ^ 2 / 4) ^ 2 := by ring
    _ ≤ ((sing_integral1D (boxHalfWidth z) (z.c0 - 3 * (z.c0 / 3)) δ).re *
          (sing_integral1D (boxHalfWidth z) (z.c1 - 3 * (z.c1 / 3)) δ).re) *
        ((sing_integral1D (boxHalfWidth z) (z.c2 - 3 * (z.c2 / 3)) δ).re *
          (sing_integral1D (boxHalfWidth z) (z.c3 - 3 * (z.c3 / 3)) δ).re) :=
        mul_le_mul h01 h23 (sq_nonneg _) (le_trans (sq_nonneg _) h01)
    _ = _ := by ring

end Cyc5Mitsui

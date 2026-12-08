import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-!
Region K1 of the kernel plan (kc-shift-lem142 / lem115 / lem141 / lem44 / lem45):
Lindelof-type bound for non-principal Dirichlet L-functions, uniform in the modulus, from GRH.
-/

namespace KcKer

open Complex

/-- constant of the GRH logarithmic derivative bound -/
noncomputable def ldK (η : ℝ) : ℝ := (1440 + (1440 * Real.log 48 + 1 / η) / Real.log (47/46)) * 9

theorem ldK_pos {η : ℝ} (hη : 0 < η) : 0 < ldK η := by
  have h1 : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
  unfold ldK; positivity

/-- GRH input: logarithmic derivative of a non-principal L-function, uniformly in the modulus. -/
theorem ld_nonprincipal (η : ℝ) (hη : 0 < η) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) (h1 : 1 / 2 + η ≤ s.re) (h2 : s.re ≤ 2) :
    ‖logDeriv χ.LFunction s‖ ≤ ldK η * Real.log ((q : ℝ) * (2 + |s.im|)) := by
  have key : ‖logDeriv χ.LFunction s‖ ≤
      (1440 + (1440 * Real.log 48 + 1 / η) / Real.log (47/46)) *
        (9 * Real.log ((q : ℝ) * (2 + |s.im|))) := by
    refine GoldbachDensityProgression.nonprincipal_strip_logDeriv_of_separation χ hχ s
      (by linarith) h2 hη ?_
    intro ρ h0 h1' hL
    have hre : ρ.re = 1 / 2 := LFunction_eq_zero_re q χ ρ h0 h1' hL
    have h := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hre] at h
    exact (by linarith : η ≤ s.re - 1 / 2).trans ((le_abs_self _).trans h)
  unfold ldK
  linarith [key]

theorem L_ne_zero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ)
    (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 := by
  intro h0
  by_cases h1 : s.re < 1
  · have := LFunction_eq_zero_re q χ s (by linarith) h1 h0
    linarith
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp h1) h0

/-- Bounds on the half plane Re s ≥ 3/2, uniform in the character. -/
theorem right_bounds : ∃ c : ℝ, 1 ≤ c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    3 / 2 ≤ s.re → ‖χ.LFunction s‖ ≤ c ∧ ‖logDeriv χ.LFunction s‖ ≤ c := by
  have h32 : (1 : ℝ) < (((3 / 2 : ℝ) : ℂ)).re := by simp; norm_num
  have hS1 : LSeriesSummable (1 : ℕ → ℂ) ((3 / 2 : ℝ) : ℂ) := LSeriesSummable_one_iff.mpr h32
  have hSL : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) ((3 / 2 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt h32
  set c1 : ℝ := ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((3 / 2 : ℝ) : ℂ) n‖ with hc1
  set c2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) ((3 / 2 : ℝ) : ℂ) n‖ with hc2
  have hc1n : 0 ≤ c1 := tsum_nonneg (fun _ => norm_nonneg _)
  have hc2n : 0 ≤ c2 := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨1 + c1 + c2, by linarith, ?_⟩
  intro q _ χ s hs
  have hs1 : 1 < s.re := by linarith
  have hre : (((3 / 2 : ℝ) : ℂ)).re ≤ s.re := by simpa using hs
  constructor
  · rw [χ.LFunction_eq_LSeries hs1]
    have hsum : LSeriesSummable (fun n : ℕ => χ (n : ZMod q)) s :=
      (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hs1
    calc ‖LSeries (fun n : ℕ => χ (n : ZMod q)) s‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n‖ :=
          norm_tsum_le_tsum_norm hsum.norm
      _ ≤ c1 := by
          refine hsum.norm.tsum_le_tsum (fun n => ?_) hS1.norm
          calc ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n‖
              ≤ ‖LSeries.term (1 : ℕ → ℂ) s n‖ :=
                LSeries.norm_term_le s (by simpa using χ.norm_le_one _)
            _ ≤ ‖LSeries.term (1 : ℕ → ℂ) ((3 / 2 : ℝ) : ℂ) n‖ :=
                LSeries.norm_term_le_of_re_le_re _ hre n
      _ ≤ 1 + c1 + c2 := by linarith
  · have heq : LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s
        = -logDeriv χ.LFunction s := by
      rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hs1, χ.LFunction_eq_LSeries hs1,
        ← neg_div]
      exact χ.LSeries_twist_vonMangoldt_eq hs1
    have hsum : LSeriesSummable (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
      χ.LSeriesSummable_twist_vonMangoldt hs1
    have hn : ‖logDeriv χ.LFunction s‖ =
        ‖LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ := by
      rw [heq, norm_neg]
    rw [hn]
    calc ‖LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
          norm_tsum_le_tsum_norm hsum.norm
      _ ≤ c2 := by
          refine hsum.norm.tsum_le_tsum (fun n => ?_) hSL.norm
          calc ‖LSeries.term (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖
              ≤ ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
                refine LSeries.norm_term_le s ?_
                rw [norm_mul]
                exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
            _ ≤ ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) ((3 / 2 : ℝ) : ℂ) n‖ :=
                LSeries.norm_term_le_of_re_le_re _ hre n
      _ ≤ 1 + c1 + c2 := by linarith


theorem abs_mul_exp_neg_sq_le (y : ℝ) : |y| * Real.exp (-(y ^ 2)) ≤ 1 := by
  have h1 : |y| ≤ Real.exp (y ^ 2) := by
    have h2 : y ^ 2 + 1 ≤ Real.exp (y ^ 2) := Real.add_one_le_exp _
    have h3 : |y| ≤ y ^ 2 + 1 := by
      have h4 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
    linarith
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp (y ^ 2) := Real.exp_pos _
  rw [← div_eq_mul_inv, div_le_one hpos]
  exact h1

theorem one_le_qt (q : ℝ) (hq : 1 ≤ q) (a : ℝ) (ha : 0 ≤ a) : 1 ≤ q * (2 + a) := by
  nlinarith

theorem log_shift (q : ℝ) (hq : 1 ≤ q) (y t : ℝ) :
    Real.log (q * (2 + |y + t|)) ≤ Real.log (q * (2 + |t|)) + |y| := by
  have hle : q * (2 + |y + t|) ≤ (q * (2 + |t|)) * (1 + |y|) := by
    have habs : |y + t| ≤ |y| + |t| := abs_add_le _ _
    have h3 : 2 + |y + t| ≤ (2 + |t|) * (1 + |y|) := by
      nlinarith [abs_nonneg y, abs_nonneg t, mul_nonneg (abs_nonneg t) (abs_nonneg y)]
    calc q * (2 + |y + t|) ≤ q * ((2 + |t|) * (1 + |y|)) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = (q * (2 + |t|)) * (1 + |y|) := by ring
  have hpos1 : 0 < q * (2 + |y + t|) := by
    have := one_le_qt q hq _ (abs_nonneg (y + t)); linarith
  have hpos2 : 0 < q * (2 + |t|) := by
    have := one_le_qt q hq _ (abs_nonneg t); linarith
  have hpos3 : 0 < 1 + |y| := by linarith [abs_nonneg y]
  calc Real.log (q * (2 + |y + t|))
      ≤ Real.log ((q * (2 + |t|)) * (1 + |y|)) := Real.log_le_log hpos1 hle
    _ = Real.log (q * (2 + |t|)) + Real.log (1 + |y|) := by rw [Real.log_mul hpos2.ne' hpos3.ne']
    _ ≤ Real.log (q * (2 + |t|)) + |y| := by
        have := Real.log_le_sub_one_of_pos hpos3
        linarith

theorem norm_exp_sq (z : ℂ) :
    ‖Complex.exp ((z - 1) ^ 2)‖ = Real.exp ((z.re - 1) ^ 2 - z.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re]

theorem exp_sq_le (x y : ℝ) (h1 : 1 / 2 ≤ x) (h2 : x ≤ 3 / 2) :
    Real.exp ((x - 1) ^ 2 - y ^ 2) ≤ Real.exp (1 / 4) * Real.exp (-(y ^ 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h4 : (x - 1) ^ 2 ≤ 1 / 4 := by
    have h5 : -(1 / 2) ≤ x - 1 := by linarith
    have h6 : x - 1 ≤ 1 / 2 := by linarith
    nlinarith
  linarith

/-- The damped logarithmic derivative on the strip. -/
theorem damp_bound (K ℓ ℓ' D y E : ℝ) (hK : 0 ≤ K) (hℓ : 0 ≤ ℓ) (hD : D ≤ K * ℓ') (hℓ' : ℓ' ≤ ℓ + |y|)
    (_hD0 : 0 ≤ D) (hE : E ≤ Real.exp (1 / 4) * Real.exp (-(y ^ 2))) (hE0 : 0 ≤ E) :
    D * E ≤ K * Real.exp (1 / 4) * (ℓ + 1) := by
  have hy := abs_mul_exp_neg_sq_le y
  have hey1 : Real.exp (-(y ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg y]
  have hey0 : 0 < Real.exp (-(y ^ 2)) := Real.exp_pos _
  have he : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have h1 : D ≤ K * (ℓ + |y|) := hD.trans (mul_le_mul_of_nonneg_left hℓ' hK)
  calc D * E ≤ (K * (ℓ + |y|)) * (Real.exp (1 / 4) * Real.exp (-(y ^ 2))) :=
        mul_le_mul h1 hE hE0 (mul_nonneg hK (by linarith [abs_nonneg y]))
    _ = K * Real.exp (1 / 4) * (ℓ * Real.exp (-(y ^ 2)) + |y| * Real.exp (-(y ^ 2))) := by ring
    _ ≤ K * Real.exp (1 / 4) * (ℓ + 1) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK he.le)
        have : ℓ * Real.exp (-(y ^ 2)) ≤ ℓ * 1 := mul_le_mul_of_nonneg_left hey1 hℓ
        linarith

theorem interp_final (A X θ η : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) (hθη : η ≤ θ) :
    (A * X) ^ (1 - θ) * A ^ θ ≤ A * X ^ (1 - η) := by
  have hA0 : 0 < A := by linarith
  rw [Real.mul_rpow hA0.le (by linarith)]
  have h1 : A ^ (1 - θ) * A ^ θ = A := by
    rw [← Real.rpow_add hA0]; simp
  have h2 : X ^ (1 - θ) ≤ X ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc A ^ (1 - θ) * X ^ (1 - θ) * A ^ θ = (A ^ (1 - θ) * A ^ θ) * X ^ (1 - θ) := by ring
    _ = A * X ^ (1 - θ) := by rw [h1]
    _ ≤ A * X ^ (1 - η) := mul_le_mul_of_nonneg_left h2 hA0.le

theorem logDeriv_differentiableAt (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (logDeriv χ.LFunction) s := by
  have hL : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
  have hd' : DifferentiableAt ℂ (deriv χ.LFunction) s :=
    ((hL.analyticAt s).deriv).differentiableAt
  have : logDeriv χ.LFunction = fun w => deriv χ.LFunction w / χ.LFunction w := by
    funext w; exact logDeriv_apply _ _
  rw [this]
  exact hd'.div (hL s) (L_ne_zero q χ hχ s hs)

set_option maxHeartbeats 1600000 in
/-- Three lines theorem applied to the logarithmic derivative: sublogarithmic growth. -/
theorem ld_interp (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ σ t : ℝ, 1 / 2 + 2 * η ≤ σ → σ ≤ 3 / 2 →
        ‖logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          A * (Real.log ((q : ℝ) * (2 + |t|)) + 1) ^ (1 - η) := by
  obtain ⟨c, hc1, hc⟩ := right_bounds
  have hK := ldK_pos hη
  have he1 : (1 : ℝ) ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
  have hAc : c * Real.exp (1 / 4) ≤ (ldK η + c) * Real.exp (1 / 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hAK : ldK η * Real.exp (1 / 4) ≤ (ldK η + c) * Real.exp (1 / 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hA1' : 1 ≤ (ldK η + c) * Real.exp (1 / 4) := by
    have : (1 : ℝ) * 1 ≤ c * Real.exp (1 / 4) := mul_le_mul hc1 he1 (by norm_num) (by linarith)
    linarith
  refine ⟨(ldK η + c) * Real.exp (1 / 4), hA1', ?_⟩
  intro q _ χ hχ σ t hσ1 hσ2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hℓ0 : 0 ≤ Real.log ((q : ℝ) * (2 + |t|)) :=
    Real.log_nonneg (one_le_qt _ hq1 _ (abs_nonneg t))
  have hlu : (1 / 2 + η : ℝ) < 3 / 2 := by linarith
  let F : ℂ → ℂ := fun z => logDeriv χ.LFunction (z + (t : ℂ) * I) * Complex.exp ((z - 1) ^ 2)
  have hFnorm : ∀ z : ℂ, ‖F z‖ = ‖logDeriv χ.LFunction (z + (t : ℂ) * I)‖ *
      Real.exp ((z.re - 1) ^ 2 - z.im ^ 2) := by
    intro z
    show ‖logDeriv χ.LFunction (z + (t : ℂ) * I) * Complex.exp ((z - 1) ^ 2)‖ = _
    rw [norm_mul, norm_exp_sq]
  have hd : DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip (1 / 2 + η) (3 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hzc : z ∈ HadamardThreeLines.verticalClosedStrip (1 / 2 + η) (3 / 2) := by
      have hsub : HadamardThreeLines.verticalStrip (1 / 2 + η) (3 / 2) ⊆
          HadamardThreeLines.verticalClosedStrip (1 / 2 + η) (3 / 2) :=
        fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
      have hcl : IsClosed (HadamardThreeLines.verticalClosedStrip (1 / 2 + η) (3 / 2)) :=
        isClosed_Icc.preimage Complex.continuous_re
      exact (closure_minimal hsub hcl) hz
    have hre : 1 / 2 < (z + (t : ℂ) * I).re := by
      have h0 : (z + (t : ℂ) * I).re = z.re := by simp
      rw [h0]
      have h1 : 1 / 2 + η ≤ z.re := hzc.1
      linarith
    apply DifferentiableAt.differentiableWithinAt
    have h1 : DifferentiableAt ℂ (fun z : ℂ => logDeriv χ.LFunction (z + (t : ℂ) * I)) z :=
      (logDeriv_differentiableAt q χ hχ _ hre).comp z (differentiableAt_id.add_const _)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((z - 1) ^ 2)) z := by fun_prop
    exact h1.mul h2
  have hbound : ∀ z ∈ HadamardThreeLines.verticalClosedStrip (1 / 2 + η) (3 / 2),
      ‖F z‖ ≤ (ldK η + c) * Real.exp (1 / 4) * (Real.log ((q : ℝ) * (2 + |t|)) + 1) := by
    intro z hz
    have hz1 : 1 / 2 + η ≤ z.re := hz.1
    have hz2 : z.re ≤ 3 / 2 := hz.2
    have hsre : (z + (t : ℂ) * I).re = z.re := by simp
    have hsim : (z + (t : ℂ) * I).im = z.im + t := by simp
    have h1 := ld_nonprincipal η hη q χ hχ (z + (t : ℂ) * I) (by rw [hsre]; exact hz1)
      (by rw [hsre]; linarith)
    rw [hsim] at h1
    rw [hFnorm]
    have h2 := damp_bound (ldK η) (Real.log ((q : ℝ) * (2 + |t|)))
      (Real.log ((q : ℝ) * (2 + |z.im + t|))) _ z.im _ hK.le hℓ0 h1
      (log_shift _ hq1 z.im t) (norm_nonneg _)
      (exp_sq_le z.re z.im (by linarith) hz2) (Real.exp_pos _).le
    exact h2.trans (mul_le_mul_of_nonneg_right hAK (by linarith))
  have hB : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip (1 / 2 + η) (3 / 2)) := by
    refine ⟨(ldK η + c) * Real.exp (1 / 4) * (Real.log ((q : ℝ) * (2 + |t|)) + 1), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbound z hz
  have ha : ∀ z ∈ re ⁻¹' {(1 / 2 + η : ℝ)},
      ‖F z‖ ≤ (ldK η + c) * Real.exp (1 / 4) * (Real.log ((q : ℝ) * (2 + |t|)) + 1) := by
    intro z hz
    have hz' : z.re = 1 / 2 + η := hz
    exact hbound z ⟨by rw [hz'], by rw [hz']; exact hlu.le⟩
  have hb : ∀ z ∈ re ⁻¹' {(3 / 2 : ℝ)}, ‖F z‖ ≤ (ldK η + c) * Real.exp (1 / 4) := by
    intro z hz
    have hz' : z.re = 3 / 2 := hz
    have hsre : (z + (t : ℂ) * I).re = z.re := by simp
    have h1 := (hc q χ (z + (t : ℂ) * I) (by rw [hsre, hz'])).2
    have hexp : Real.exp ((z.re - 1) ^ 2 - z.im ^ 2) ≤ Real.exp (1 / 4) := by
      apply Real.exp_le_exp.mpr
      rw [hz']
      nlinarith [sq_nonneg z.im]
    rw [hFnorm]
    exact (mul_le_mul h1 hexp (Real.exp_pos _).le (by linarith)).trans hAc
  have hσmem : (σ : ℂ) ∈ HadamardThreeLines.verticalClosedStrip (1 / 2 + η) (3 / 2) := by
    constructor
    · show (1 / 2 + η : ℝ) ≤ ((σ : ℂ)).re
      rw [Complex.ofReal_re]; linarith
    · show ((σ : ℂ)).re ≤ 3 / 2
      rw [Complex.ofReal_re]; exact hσ2
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := F) hlu hσmem hd hB ha hb
  rw [Complex.ofReal_re] at key
  have hul : (0 : ℝ) < 3 / 2 - (1 / 2 + η) := by linarith
  have hθη : η ≤ (σ - (1 / 2 + η)) / (3 / 2 - (1 / 2 + η)) := by
    rw [le_div_iff₀ hul]
    nlinarith
  have hFσ : ‖logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ‖F (σ : ℂ)‖ := by
    rw [hFnorm]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have h1 : 1 ≤ Real.exp ((σ - 1) ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith [sq_nonneg (σ - 1)])
    exact le_mul_of_one_le_right (norm_nonneg _) h1
  exact hFσ.trans (key.trans (interp_final _ _ _ _ hA1' (by linarith) hθη))


theorem absorb (A η η' : ℝ) (hA : 0 < A) (hη : 0 < η) (hη1 : η ≤ 1) (hη' : 0 < η') :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℝ, 1 ≤ X → A * X ^ (1 - η) ≤ η' * X + C₀ := by
  set X₀ : ℝ := (A / η') ^ (1 / η) with hX₀
  have hX₀pos : 0 < X₀ := Real.rpow_pos_of_pos (div_pos hA hη') _
  refine ⟨A * X₀ ^ (1 - η), by positivity, ?_⟩
  intro X hX
  have hX0 : 0 < X := by linarith
  by_cases hc : X₀ ≤ X
  · have h1 : A / η' ≤ X ^ η := by
      have h2 : X₀ ^ η ≤ X ^ η := Real.rpow_le_rpow hX₀pos.le hc hη.le
      have h3 : X₀ ^ η = A / η' := by
        rw [hX₀, ← Real.rpow_mul (div_pos hA hη').le]
        have : 1 / η * η = 1 := by field_simp
        rw [this, Real.rpow_one]
      linarith
    have h4 : A ≤ η' * X ^ η := by
      rw [div_le_iff₀ hη'] at h1
      linarith
    have h5 : X ^ (1 - η) * X ^ η = X := by
      rw [← Real.rpow_add hX0]; simp
    have h6 : 0 < X ^ (1 - η) := Real.rpow_pos_of_pos hX0 _
    have h7 : A * X ^ (1 - η) ≤ η' * X := by
      calc A * X ^ (1 - η) ≤ (η' * X ^ η) * X ^ (1 - η) := mul_le_mul_of_nonneg_right h4 h6.le
        _ = η' * (X ^ (1 - η) * X ^ η) := by ring
        _ = η' * X := by rw [h5]
    have h8 : 0 ≤ A * X₀ ^ (1 - η) := by positivity
    linarith
  · have hlt : X ≤ X₀ := le_of_lt (not_le.mp hc)
    have h2 : X ^ (1 - η) ≤ X₀ ^ (1 - η) := Real.rpow_le_rpow hX0.le hlt (by linarith)
    have h3 : A * X ^ (1 - η) ≤ A * X₀ ^ (1 - η) := mul_le_mul_of_nonneg_left h2 hA.le
    have h4 : 0 ≤ η' * X := by positivity
    linarith

/-- horizontal path ending on the line Re s = 3/2 -/
noncomputable def hpath (t : ℝ) (y : ℝ) : ℂ := (((3 / 2 - y : ℝ)) : ℂ) + (t : ℂ) * I

theorem hpath_re (t y : ℝ) : (hpath t y).re = 3 / 2 - y := by
  simp [hpath]

theorem hpath_hasDerivAt (t x : ℝ) : HasDerivAt (hpath t) ((-1 : ℝ) : ℂ) x := by
  have h0 : HasDerivAt (fun y : ℝ => (3 / 2 - y : ℝ)) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (3 / 2 : ℝ)
  exact (h0.ofReal_comp).add_const _

set_option maxHeartbeats 800000 in
/-- Gronwall along a horizontal segment ending on the line Re s = 3/2. -/
theorem horizontal_gronwall (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (c K σ t : ℝ) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 3 / 2)
    (hc : ‖χ.LFunction (hpath t 0)‖ ≤ c)
    (hK : ∀ y : ℝ, 0 ≤ y → y ≤ 3 / 2 - σ → ‖logDeriv χ.LFunction (hpath t y)‖ ≤ K) :
    ‖χ.LFunction (hpath t (3 / 2 - σ))‖ ≤ c * Real.exp (K * (3 / 2 - σ)) := by
  have hL : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
  have hder : ∀ x : ℝ, HasDerivAt (χ.LFunction ∘ hpath t)
      (((-1 : ℝ) : ℂ) • deriv χ.LFunction (hpath t x)) x := by
    intro x
    have hout : HasDerivAt χ.LFunction (deriv χ.LFunction (hpath t x)) (hpath t x) :=
      (hL _).hasDerivAt
    exact HasDerivAt.scomp (h := hpath t) (g₁ := χ.LFunction) x hout (hpath_hasDerivAt t x)
  have hcont : ContinuousOn (χ.LFunction ∘ hpath t) (Set.Icc 0 (3 / 2 - σ)) :=
    fun x _ => (hder x).continuousAt.continuousWithinAt
  have ha : ‖(χ.LFunction ∘ hpath t) 0‖ ≤ c := by
    rw [Function.comp_apply]; exact hc
  have hbd : ∀ x ∈ Set.Ico (0 : ℝ) (3 / 2 - σ),
      ‖((-1 : ℝ) : ℂ) • deriv χ.LFunction (hpath t x)‖ ≤ K * ‖(χ.LFunction ∘ hpath t) x‖ + 0 := by
    intro x hx
    have hk := hK x hx.1 hx.2.le
    have hre : 1 / 2 < (hpath t x).re := by
      rw [hpath_re]; linarith [hx.2]
    have hne := L_ne_zero q χ hχ _ hre
    have hd : deriv χ.LFunction (hpath t x) =
        logDeriv χ.LFunction (hpath t x) * χ.LFunction (hpath t x) := by
      rw [logDeriv_apply, div_mul_cancel₀ _ hne]
    rw [Function.comp_apply, norm_smul, hd, norm_mul, add_zero]
    have h1 : ‖((-1 : ℝ) : ℂ)‖ = 1 := by simp
    rw [h1, one_mul]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := χ.LFunction ∘ hpath t)
    (f' := fun x => ((-1 : ℝ) : ℂ) • deriv χ.LFunction (hpath t x)) (δ := c) (K := K)
    (ε := 0) (a := 0) (b := 3 / 2 - σ) hcont (fun x _ => (hder x).hasDerivWithinAt) ha hbd
    (3 / 2 - σ) ⟨by linarith, le_refl _⟩
  rw [gronwallBound_ε0, sub_zero, Function.comp_apply] at hgron
  exact hgron

/-- Lindelof-type bound for non-principal characters, uniform in the modulus (GRH). -/
theorem lindelof_nonprincipal (η η' : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hη' : 0 < η') :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 / 2 + 2 * η ≤ s.re →
        ‖χ.LFunction s‖ ≤ C * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
  obtain ⟨c, hc1, hc⟩ := right_bounds
  obtain ⟨A, hA1, hA⟩ := ld_interp η hη hη4
  obtain ⟨C₀, hC₀, habs⟩ := absorb A η η' (by linarith) hη (by linarith) hη'
  refine ⟨c * Real.exp (η' + C₀), by positivity, ?_⟩
  intro q _ χ hχ s hs
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hbase : 1 ≤ (q : ℝ) * (2 + |s.im|) := one_le_qt _ hq1 _ (abs_nonneg _)
  have hbase0 : 0 < (q : ℝ) * (2 + |s.im|) := by linarith
  have hpow1 : 1 ≤ ((q : ℝ) * (2 + |s.im|)) ^ η' := Real.one_le_rpow hbase hη'.le
  have hexp1 : 1 ≤ Real.exp (η' + C₀) := Real.one_le_exp (by linarith)
  by_cases h32 : 3 / 2 ≤ s.re
  · have h1 := (hc q χ s h32).1
    have h2 : c ≤ c * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
      have : c * 1 * 1 ≤ c * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by linarith)) hpow1 (by norm_num) (by positivity)
      linarith
    linarith
  · have hlt : s.re ≤ 3 / 2 := le_of_lt (not_le.mp h32)
    set ℓ : ℝ := Real.log ((q : ℝ) * (2 + |s.im|)) with hℓ
    have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hbase
    set K : ℝ := A * (ℓ + 1) ^ (1 - η) with hK
    have hK0 : 0 ≤ K := by
      have : 0 ≤ (ℓ + 1) ^ (1 - η) := Real.rpow_nonneg (by linarith) _
      rw [hK]; exact mul_nonneg (by linarith) this
    have hs_eq : hpath s.im (3 / 2 - s.re) = s := by
      have h0 : (3 / 2 - (3 / 2 - s.re) : ℝ) = s.re := by ring
      rw [hpath, h0]
      exact Complex.re_add_im s
    have h1 := horizontal_gronwall q χ hχ c K s.re s.im (by linarith) hlt
      (hc q χ _ (by rw [hpath_re]; linarith)).1
      (fun y hy1 hy2 => by
        have h3 := hA q χ hχ (3 / 2 - y) s.im (by linarith) (by linarith)
        exact h3)
    rw [hs_eq] at h1
    have h2 : K * (3 / 2 - s.re) ≤ η' * ℓ + (η' + C₀) := by
      have h3 : K * (3 / 2 - s.re) ≤ K * 1 := mul_le_mul_of_nonneg_left (by linarith) hK0
      have h4 := habs (ℓ + 1) (by linarith)
      rw [hK]; rw [hK] at h3
      linarith
    have h5 : Real.exp (K * (3 / 2 - s.re)) ≤ Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
      calc Real.exp (K * (3 / 2 - s.re)) ≤ Real.exp (η' * ℓ + (η' + C₀)) := Real.exp_le_exp.mpr h2
        _ = Real.exp (η' + C₀) * Real.exp (ℓ * η') := by rw [Real.exp_add]; ring_nf
        _ = Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by
            rw [Real.rpow_def_of_pos hbase0]
    calc ‖χ.LFunction s‖ ≤ c * Real.exp (K * (3 / 2 - s.re)) := h1
      _ ≤ c * (Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η') :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
      _ = c * Real.exp (η' + C₀) * ((q : ℝ) * (2 + |s.im|)) ^ η' := by ring

end KcKer

import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis

/-!
Lemma 11.5 of Karalis and Cleveland: a large sieve inequality for few pairs of a character and a
frequency.  Under GRH (a theorem of this library) the smooth twisted character sums over n of
size M₂ have a power saving, uniformly in the modulus and in the twist; the Schur test with a
smooth majorant of the interval then gives the inequality with an absolute constant.

Layout: K1 Lindelof bound for non-principal characters; K2 principal character and the regular
part of every L-function; K3 smooth Perron formula on the line Re s = 3/4; kernel bound;
S1 Schur test; assembly; numerical choices; final statement.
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

namespace KcKer

open Complex

/-- Lindelof bound for the zeta function away from the real axis (RH). -/
theorem zeta_far (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 / 4 ≤ s.re → 4 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * (|s.im| + 2) ^ ε := by
  have hRH : AnalyticNumberTheory.RiemannZeta.RiemannHypothesisProp :=
    AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr riemannHypothesis
  obtain ⟨C, hC, hbd⟩ :=
    AnalyticNumberTheory.RiemannZeta.riemannZeta_and_inv_bounds_of_riemannHypothesisProp hRH
      (σ₀ := 3 / 4) (ε := ε) (by norm_num) hε
  refine ⟨C, hC, ?_⟩
  intro s hs ht
  have h1 := (hbd hs ht).1
  rwa [Complex.re_add_im s] at h1

/-- The zeta function is bounded on the segment of the line Re s = 3/4 near the real axis. -/
theorem zeta_seg : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ t : ℝ, |t| ≤ 4 →
    ‖riemannZeta (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Z := by
  have hcont : ContinuousOn (fun t : ℝ => riemannZeta (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I))
      (Set.Icc (-4) 4) := by
    intro t _
    have hne : ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      norm_num at this
    have h1 : ContinuousAt riemannZeta (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) :=
      (differentiableAt_riemannZeta hne).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) t := by fun_prop
    exact (ContinuousAt.comp (g := riemannZeta)
      (f := fun t : ℝ => ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) (x := t) h1 h2).continuousWithinAt
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|Z|, abs_nonneg Z, ?_⟩
  intro t ht
  exact (hZ t (abs_le.mp ht)).trans (le_abs_self Z)

/-- The Euler factors removed from the principal character. -/
theorem euler_factor_norm (q : ℕ) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ (2 : ℝ) ^ q.primeFactors.card := by
  rw [norm_prod, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp0]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact_mod_cast hp0
    · simpa using hs
  calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by rw [norm_one]; linarith
    _ = 2 := by norm_num

/-- The residue of the principal L-function has modulus at most one. -/
theorem residue_norm (q : ℕ) : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro p hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have h1 : (1 - (p : ℂ)⁻¹) = (((1 - (p : ℝ)⁻¹ : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h2 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have h3 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  constructor <;> linarith

/-- The number of prime factors: 2 ^ omega(q) is at most a constant times q ^ η. -/
theorem omega_bound (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 1 ≤ q →
    (2 : ℝ) ^ q.primeFactors.card ≤ C * (q : ℝ) ^ η := by
  obtain ⟨B, hB⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / η))
  refine ⟨(2 : ℝ) ^ B, one_le_pow₀ (by norm_num), ?_⟩
  intro q hq
  have hsplit : (2 : ℝ) ^ q.primeFactors.card =
      (∏ p ∈ q.primeFactors.filter (fun p => p < B), (2 : ℝ)) *
        ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < B), (2 : ℝ) := by
    rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_const]
  have h1 : (∏ p ∈ q.primeFactors.filter (fun p => p < B), (2 : ℝ)) ≤ (2 : ℝ) ^ B := by
    rw [Finset.prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    calc (q.primeFactors.filter (fun p => p < B)).card ≤ (Finset.range B).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr hp.2
      _ = B := Finset.card_range B
  have h2 : (∏ p ∈ q.primeFactors.filter (fun p => ¬ p < B), (2 : ℝ)) ≤ (q : ℝ) ^ η := by
    calc (∏ p ∈ q.primeFactors.filter (fun p => ¬ p < B), (2 : ℝ))
        ≤ ∏ p ∈ q.primeFactors.filter (fun p => ¬ p < B), ((p : ℝ)) ^ η := by
          apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
          intro p hp
          rw [Finset.mem_filter] at hp
          have hpB : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast not_lt.mp hp.2
          have h3 : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := hB.trans hpB
          have h4 : ((2 : ℝ) ^ (1 / η)) ^ η ≤ (p : ℝ) ^ η :=
            Real.rpow_le_rpow (by positivity) h3 hη.le
          have h5 : ((2 : ℝ) ^ (1 / η)) ^ η = 2 := by
            rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one]
          linarith
      _ = (∏ p ∈ q.primeFactors.filter (fun p => ¬ p < B), ((p : ℝ))) ^ η :=
          Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _
      _ ≤ (q : ℝ) ^ η := by
          apply Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) _ hη.le
          have hdvd : (∏ p ∈ q.primeFactors.filter (fun p => ¬ p < B), p) ∣ q :=
            (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
              (Nat.prod_primeFactors_dvd q)
          have hle : (∏ p ∈ q.primeFactors.filter (fun p => ¬ p < B), p) ≤ q :=
            Nat.le_of_dvd hq hdvd
          rw [← Nat.cast_prod]
          exact_mod_cast hle
  rw [hsplit]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => by norm_num)) (by positivity)

/-- The regular part of the principal L-function. -/
noncomputable def Ereg (q : ℕ) [NeZero q] : ℂ → ℂ :=
  dslope (DirichletCharacter.LFunctionTrivChar₁ q) 1

theorem Ereg_differentiable (q : ℕ) [NeZero q] : Differentiable ℂ (Ereg q) := by
  have h := (Complex.differentiableOn_dslope (f := DirichletCharacter.LFunctionTrivChar₁ q)
    (s := Set.univ) (c := 1) Filter.univ_mem).mpr
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableOn
  exact differentiableOn_univ.mp h

theorem Ereg_eq (q : ℕ) [NeZero q] (s : ℂ) (hs : s ≠ 1) :
    (1 : DirichletCharacter ℂ q).LFunction s =
      Ereg q s + (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) * (s - 1)⁻¹ := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  unfold Ereg
  rw [dslope_of_ne _ hs, slope_def_field]
  have h1 : DirichletCharacter.LFunctionTrivChar₁ q s =
      (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s := by
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  have h2 : DirichletCharacter.LFunctionTrivChar₁ q 1 =
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) := by
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
  rw [h1, h2]
  field_simp
  ring

/-- Norm of the principal L-function in terms of the zeta function. -/
theorem principal_norm_le (q : ℕ) [NeZero q] (s : ℂ) (hs : s ≠ 1) (hre : 0 ≤ s.re) :
    ‖(1 : DirichletCharacter ℂ q).LFunction s‖ ≤
      (2 : ℝ) ^ q.primeFactors.card * ‖riemannZeta s‖ := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs
  have h' : (1 : DirichletCharacter ℂ q).LFunction s =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s := h
  rw [h', norm_mul]
  exact mul_le_mul_of_nonneg_right (euler_factor_norm q s hre) (norm_nonneg _)

theorem Ereg_norm_le (q : ℕ) [NeZero q] (s : ℂ) (hs : s ≠ 1) (hre : 0 ≤ s.re) :
    ‖Ereg q s‖ ≤ (2 : ℝ) ^ q.primeFactors.card * ‖riemannZeta s‖ + ‖(s - 1)⁻¹‖ := by
  have h1 := Ereg_eq q s hs
  have h2 : Ereg q s = (1 : DirichletCharacter ℂ q).LFunction s -
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) * (s - 1)⁻¹ := by
    rw [h1]; ring
  rw [h2]
  calc ‖(1 : DirichletCharacter ℂ q).LFunction s -
        (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) * (s - 1)⁻¹‖
      ≤ ‖(1 : DirichletCharacter ℂ q).LFunction s‖ +
        ‖(∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) * (s - 1)⁻¹‖ := norm_sub_le _ _
    _ ≤ (2 : ℝ) ^ q.primeFactors.card * ‖riemannZeta s‖ + ‖(s - 1)⁻¹‖ := by
        apply add_le_add (principal_norm_le q s hs hre)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (residue_norm q)

/-- Polynomial bound of the regular part on the strip 3/4 ≤ Re s ≤ 2 (not uniform in q). -/
theorem Ereg_strip (q : ℕ) [NeZero q] : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 →
    ‖Ereg q s‖ ≤ B * (2 + |s.im|) := by
  obtain ⟨C, hC, hfar⟩ := zeta_far 1 one_pos
  have hcomp : IsCompact (Set.Icc (3 / 4 : ℝ) 2 ×ℂ Set.Icc (-4 : ℝ) 4) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn
    (Ereg_differentiable q).continuous.continuousOn
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := by positivity
  refine ⟨(2 : ℝ) ^ q.primeFactors.card * C + 1 + |B₀|, by positivity, ?_⟩
  intro s h1 h2
  have habs : 0 ≤ |s.im| := abs_nonneg _
  by_cases ht : 4 ≤ |s.im|
  · have hs1 : s ≠ 1 := by
      intro h
      rw [h] at ht
      simp at ht
      linarith
    have hE := Ereg_norm_le q s hs1 (by linarith)
    have hz := hfar s h1 ht
    rw [Real.rpow_one] at hz
    have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      apply inv_le_one_of_one_le₀
      have h3 : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h3
      linarith
    have hB0 : 0 ≤ |B₀| := abs_nonneg _
    calc ‖Ereg q s‖ ≤ (2 : ℝ) ^ q.primeFactors.card * ‖riemannZeta s‖ + ‖(s - 1)⁻¹‖ := hE
      _ ≤ (2 : ℝ) ^ q.primeFactors.card * (C * (|s.im| + 2)) + 1 :=
          (add_le_add (mul_le_mul_of_nonneg_left hz hpow) hinv)
      _ ≤ ((2 : ℝ) ^ q.primeFactors.card * C + 1 + |B₀|) * (2 + |s.im|) := by
          have hCp : 0 ≤ (2 : ℝ) ^ q.primeFactors.card * C := mul_nonneg hpow hC.le
          nlinarith [mul_nonneg hB0 habs]
  · have ht' : |s.im| ≤ 4 := le_of_lt (not_le.mp ht)
    have hmem : s ∈ (Set.Icc (3 / 4 : ℝ) 2 ×ℂ Set.Icc (-4 : ℝ) 4) :=
      Complex.mem_reProdIm.mpr ⟨⟨h1, h2⟩, abs_le.mp ht'⟩
    have h3 := hB₀ s hmem
    have hCp : 0 ≤ (2 : ℝ) ^ q.primeFactors.card * C := mul_nonneg hpow hC.le
    have h4 : ‖Ereg q s‖ ≤ |B₀| := h3.trans (le_abs_self _)
    nlinarith [abs_nonneg B₀, mul_nonneg (abs_nonneg B₀) habs, mul_nonneg hCp habs]

/-- Uniform bound of the regular part of the principal L-function on the line Re s = 3/4. -/
theorem Ereg_line (η' : ℝ) (hη : 0 < η') : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (t : ℝ),
    ‖Ereg q (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C * ((q : ℝ) * (2 + |t|)) ^ η' := by
  obtain ⟨Cz, hCz, hfar⟩ := zeta_far η' hη
  obtain ⟨Z, hZ, hseg⟩ := zeta_seg
  obtain ⟨Cw, hCw, hom⟩ := omega_bound η' hη
  refine ⟨Cw * (Cz + Z) + 4, by positivity, ?_⟩
  intro q _ t
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have habs : 0 ≤ |t| := abs_nonneg t
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := by positivity
  have hre : (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I).re = 3 / 4 := by simp
  have him : (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
  have hs1 : ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    norm_num at this
  have hE := Ereg_norm_le q _ hs1 (by rw [hre]; norm_num)
  have hinv : ‖((((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) - 1)⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    have h3 : |((((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) - 1).re| ≤
        ‖(((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, hre, Complex.one_re] at h3
    have h4 : |(3 / 4 : ℝ) - 1| = 1 / 4 := by norm_num [abs_of_neg]
    rw [h4] at h3
    calc ‖(((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) - 1‖⁻¹ ≤ (1 / 4 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) h3
      _ = 4 := by norm_num
  have hqη : (1 : ℝ) ≤ (q : ℝ) ^ η' := Real.one_le_rpow hq1 hη.le
  have htη : (1 : ℝ) ≤ (2 + |t|) ^ η' := Real.one_le_rpow (by linarith) hη.le
  have hmul : ((q : ℝ) * (2 + |t|)) ^ η' = (q : ℝ) ^ η' * (2 + |t|) ^ η' :=
    Real.mul_rpow hq0 (by linarith)
  have hom' := hom q (Nat.pos_of_ne_zero (NeZero.ne q))
  have hzeta : ‖riemannZeta (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ (Cz + Z) * (2 + |t|) ^ η' := by
    by_cases ht : 4 ≤ |t|
    · have h1 := hfar _ (by rw [hre]) (by rw [him]; exact ht)
      rw [him, add_comm |t| 2] at h1
      nlinarith [mul_nonneg hZ (by linarith : (0 : ℝ) ≤ (2 + |t|) ^ η')]
    · have h1 := hseg t (le_of_lt (not_le.mp ht))
      nlinarith [mul_nonneg hCz.le (by linarith : (0 : ℝ) ≤ (2 + |t|) ^ η'),
        mul_nonneg hZ (by linarith : (0 : ℝ) ≤ (2 + |t|) ^ η' - 1)]
  have hCZ : 0 ≤ Cz + Z := by linarith
  calc ‖Ereg q (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖
      ≤ (2 : ℝ) ^ q.primeFactors.card * ‖riemannZeta (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ +
        ‖((((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) - 1)⁻¹‖ := hE
    _ ≤ (Cw * (q : ℝ) ^ η') * ((Cz + Z) * (2 + |t|) ^ η') + 4 :=
        (add_le_add (mul_le_mul hom' hzeta (norm_nonneg _) (by positivity)) hinv)
    _ ≤ (Cw * (Cz + Z) + 4) * ((q : ℝ) ^ η' * (2 + |t|) ^ η') := by
        have h6 : 1 ≤ (q : ℝ) ^ η' * (2 + |t|) ^ η' := by nlinarith
        nlinarith
    _ = (Cw * (Cz + Z) + 4) * ((q : ℝ) * (2 + |t|)) ^ η' := by rw [hmul]

/-- Regular parts of all L-functions: an entire function, a residue of modulus at most one,
a polynomial bound on the strip and a uniform bound on the line Re s = 3/4. -/
theorem Edata (η' : ℝ) (hη : 0 < η') : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q),
    ∃ (E : ℂ → ℂ) (c : ℂ) (B : ℝ), Differentiable ℂ E ∧ ‖c‖ ≤ 1 ∧ (ξ ≠ 1 → c = 0) ∧ 0 ≤ B ∧
      (∀ s : ℂ, s ≠ 1 → ξ.LFunction s = E s + c * (s - 1)⁻¹) ∧
      (∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 → ‖E s‖ ≤ B * (2 + |s.im|)) ∧
      (∀ t : ℝ, ‖E (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C * ((q : ℝ) * (2 + |t|)) ^ η') := by
  obtain ⟨C₁, hC₁, hnp⟩ := lindelof_nonprincipal (1 / 8) η' (by norm_num) (by norm_num) hη
  obtain ⟨C₂, hC₂, hnp2⟩ := lindelof_nonprincipal (1 / 8) 1 (by norm_num) (by norm_num) one_pos
  obtain ⟨C₃, hC₃, hpr⟩ := Ereg_line η' hη
  refine ⟨C₁ + C₃, by positivity, ?_⟩
  intro q _ ξ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases hξ : ξ = 1
  · obtain ⟨B, hB0, hB⟩ := Ereg_strip q
    refine ⟨Ereg q, ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹), B, Ereg_differentiable q,
      residue_norm q, fun h => absurd hξ h, hB0, ?_, hB, ?_⟩
    · intro s hs
      rw [hξ]
      exact Ereg_eq q s hs
    · intro t
      have h1 := hpr q t
      have h2 : 0 ≤ ((q : ℝ) * (2 + |t|)) ^ η' :=
        Real.rpow_nonneg (by nlinarith [abs_nonneg t]) _
      nlinarith
  · refine ⟨ξ.LFunction, 0, C₂ * (q : ℝ), ξ.differentiable_LFunction hξ, by simp,
      fun _ => rfl, by positivity, ?_, ?_, ?_⟩
    · intro s _
      simp
    · intro s h1 _
      have h3 := hnp2 q ξ hξ s (by linarith)
      rw [Real.rpow_one] at h3
      calc ‖ξ.LFunction s‖ ≤ C₂ * ((q : ℝ) * (2 + |s.im|)) := h3
        _ = C₂ * (q : ℝ) * (2 + |s.im|) := by ring
    · intro t
      have h3 := hnp q ξ hξ (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I) (by simp; norm_num)
      have him : (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
      rw [him] at h3
      have h2 : 0 ≤ ((q : ℝ) * (2 + |t|)) ^ η' :=
        Real.rpow_nonneg (by nlinarith [abs_nonneg t]) _
      nlinarith

end KcKer

namespace KcKer

open MeasureTheory Complex GoldbachR581

/-- A Dirichlet series term as an exponential in the logarithmic variable. -/
theorem term_exp {f : ℕ → ℂ} (hf : f 0 = 0) (z : ℂ) (n : ℕ) :
    LSeries.term f z n = f n * Complex.exp (-z * (Real.log (n : ℝ) : ℂ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf]
  · have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    rw [LSeries.term_def₀ hf, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), hlog,
      mul_comm (Real.log (n : ℝ) : ℂ) (-z)]

/-- Smooth sum of a Dirichlet series as an integral over a vertical line of absolute
convergence. -/
theorem rightLine (a : ℕ → ℂ) (ha0 : a 0 = 0) {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) {σ : ℝ} (hsum : LSeriesSummable a (σ : ℂ)) :
    (∑' n : ℕ, a n * (h (Real.log (n : ℝ)) : ℂ)) = (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ t : ℝ, laplaceTransform h (verticalPoint σ t) *
        LSeries a (verticalPoint σ t) := by
  let H : ℝ → ℂ := fun t => laplaceTransform h (verticalPoint σ t)
  let F : ℕ → ℝ → ℂ := fun n t => H t * LSeries.term a (verticalPoint σ t) n
  have hintegrable : Integrable H := integrable_laplace_vertical hs hc σ
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖H t‖ * ‖LSeries.term a (σ : ℂ) n‖ := by
    simp only [F, norm_mul, LSeries.norm_term_eq, verticalPoint_re,
      Complex.ofReal_re]
  have hF (n : ℕ) : Integrable (F n) := by
    apply (hintegrable.norm.mul_const ‖LSeries.term a (σ : ℂ) n‖).mono'
    · apply hintegrable.aestronglyMeasurable.mul
      apply Continuous.aestronglyMeasurable
      simp_rw [term_exp ha0]
      unfold verticalPoint
      fun_prop
    · exact Filter.Eventually.of_forall fun t => (hnorm n t).le
  have hDirichlet : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖ := hsum.norm
  have hS : Summable fun n => ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hnorm, integral_mul_const]
    exact hDirichlet.mul_left _
  calc
    (∑' n : ℕ, a n * (h (Real.log (n : ℝ)) : ℂ))
        = ∑' n : ℕ, (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, F n t := by
      apply tsum_congr
      intro n
      rw [laplace_inversion hs hc σ (Real.log (n : ℝ)), ← mul_assoc,
        mul_comm (a n), mul_assoc, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, H, term_exp ha0]
      ring
    _ = (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, ∑' n : ℕ, F n t := by
      rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hF hS]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, tsum_mul_left, H]
      rfl

/-- The polar term: the inverse transform of 1 / (z - w) on a line to the right of w. -/
theorem pole_term {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {α β : ℝ} (hα : 0 < α)
    (hsupp : tsupport h ⊆ Set.Icc α β) (σ : ℝ) (w : ℂ) (hw : w.re < σ) :
    (↑(2 * Real.pi) : ℂ)⁻¹ *
      (∫ t : ℝ, laplaceTransform h (verticalPoint σ t) *
        (verticalPoint σ t - w)⁻¹) = laplaceTransform h w := by
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  have hHint : Integrable (fun t : ℝ =>
      laplaceTransform h (verticalPoint σ t)) :=
    integrable_laplace_vertical hs hc σ
  have hvp : Continuous (fun t : ℝ => verticalPoint σ t) := by
    unfold verticalPoint
    fun_prop
  have hHcont : Continuous (fun t : ℝ =>
      laplaceTransform h (verticalPoint σ t)) :=
    (differentiable_laplaceTransform hs.continuous hc).continuous.comp hvp
  have hδ : -(σ - w.re) < 0 := by linarith
  have hzero : ∀ s : ℝ, s ∉ Set.Ioi (0 : ℝ) → h s = 0 := by
    intro s hs0
    by_contra hne
    have hmem : s ∈ Set.Icc α β := hsupp (subset_tsupport h (Function.mem_support.mpr hne))
    exact hs0 (lt_of_lt_of_le hα hmem.1)
  have hinner : ∀ t : ℝ, (∫ s in Set.Ioi (0 : ℝ),
      Complex.exp (-(verticalPoint σ t - w) * (s : ℂ))) =
      (verticalPoint σ t - w)⁻¹ := by
    intro t
    have hre : (-(verticalPoint σ t - w)).re < 0 := by
      simp only [Complex.neg_re, Complex.sub_re, verticalPoint_re]
      linarith
    have hne : verticalPoint σ t - w ≠ 0 := by
      intro h0
      rw [h0] at hre
      simp at hre
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp
  have hint : Integrable (Function.uncurry fun (s t : ℝ) =>
      laplaceTransform h (verticalPoint σ t) *
        Complex.exp (-(verticalPoint σ t - w) * (s : ℂ)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hg : Integrable (fun z : ℝ × ℝ => Real.exp (-(σ - w.re) * z.1) *
        ‖laplaceTransform h (verticalPoint σ z.2)‖)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      Integrable.mul_prod (integrableOn_exp_mul_Ioi hδ 0) hHint.norm
    refine hg.mono' ?_ (Filter.Eventually.of_forall ?_)
    · apply Continuous.aestronglyMeasurable
      have h1 : Continuous (fun z : ℝ × ℝ =>
          laplaceTransform h (verticalPoint σ z.2)) :=
        hHcont.comp continuous_snd
      have h3 : Continuous (fun z : ℝ × ℝ => verticalPoint σ z.2) :=
        hvp.comp continuous_snd
      have h2 : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (-(verticalPoint σ z.2 - w) * ((z.1 : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (((h3.sub continuous_const).neg).mul
          (Complex.continuous_ofReal.comp continuous_fst))
      exact h1.mul h2
    · rintro ⟨s, t⟩
      simp only [Function.uncurry_apply_pair]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(verticalPoint σ t - w) * (s : ℂ)).re = -(σ - w.re) * s := by
        simp [Complex.mul_re]
      rw [hre, mul_comm]
  have hswap : (∫ s in Set.Ioi (0 : ℝ), ∫ t : ℝ,
        laplaceTransform h (verticalPoint σ t) *
          Complex.exp (-(verticalPoint σ t - w) * (s : ℂ))) =
      ∫ t : ℝ, ∫ s in Set.Ioi (0 : ℝ),
        laplaceTransform h (verticalPoint σ t) *
          Complex.exp (-(verticalPoint σ t - w) * (s : ℂ)) :=
    integral_integral_swap hint
  have hpt : ∀ s : ℝ, (h s : ℂ) * Complex.exp (w * (s : ℂ)) = (↑(2 * Real.pi) : ℂ)⁻¹ *
      ∫ t : ℝ, laplaceTransform h (verticalPoint σ t) *
        Complex.exp (-(verticalPoint σ t - w) * (s : ℂ)) := by
    intro s
    have h1 := laplace_inversion hs hc σ s
    have h2 : (∫ t : ℝ, laplaceTransform h (verticalPoint σ t) *
        Complex.exp (-(verticalPoint σ t - w) * (s : ℂ))) =
        (∫ t : ℝ, laplaceTransform h (verticalPoint σ t) *
          Complex.exp (-(verticalPoint σ t) * (s : ℂ))) *
          Complex.exp (w * (s : ℂ)) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with t
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    rw [h2, ← mul_assoc, ← h1]
  have hfirst : laplaceTransform h w =
      ∫ s in Set.Ioi (0 : ℝ), (h s : ℂ) * Complex.exp (w * (s : ℂ)) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs0
    rw [hzero s hs0]
    simp
  have hsecond : (∫ s in Set.Ioi (0 : ℝ), (h s : ℂ) * Complex.exp (w * (s : ℂ))) =
      (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), ∫ t : ℝ,
        laplaceTransform h (verticalPoint σ t) *
          Complex.exp (-(verticalPoint σ t - w) * (s : ℂ)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    exact hpt s
  have hthird : (∫ t : ℝ, ∫ s in Set.Ioi (0 : ℝ),
        laplaceTransform h (verticalPoint σ t) *
          Complex.exp (-(verticalPoint σ t - w) * (s : ℂ))) =
      ∫ t : ℝ, laplaceTransform h (verticalPoint σ t) *
        (verticalPoint σ t - w)⁻¹ := by
    apply integral_congr_ae
    filter_upwards with t
    rw [integral_const_mul, hinner t]
  rw [hfirst, hsecond, hswap, hthird]

/-- Vertical integrals on two lines agree for an entire integrand with quadratic decay. -/
theorem vshift {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hF : Differentiable ℂ F)
    (hdecay : ∀ x ∈ Set.Icc a b, ∀ y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y ^ 2)) :
    (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) := by
  have hintl : ∀ x ∈ Set.Icc a b, Integrable (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * I)) := by
    intro x hx
    refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Filter.Eventually.of_forall ?_)
    · apply Continuous.aestronglyMeasurable
      exact hF.continuous.comp (by fun_prop)
    · intro y
      have := hdecay x hx y
      rwa [div_eq_mul_inv] at this
  have ha : Integrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I)) :=
    hintl a ⟨le_refl a, hab⟩
  have hb : Integrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I)) :=
    hintl b ⟨hab, le_refl b⟩
  let T (n : ℕ) : ℝ := (n : ℝ) + 1
  let B (n : ℕ) : ℂ := ∫ x : ℝ in a..b, F ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)
  let U (n : ℕ) : ℂ := ∫ x : ℝ in a..b, F ((x : ℂ) + ((T n : ℝ) : ℂ) * I)
  let L (n : ℕ) : ℂ := ∫ y : ℝ in -T n..T n, F ((a : ℂ) + (y : ℂ) * I)
  let R (n : ℕ) : ℂ := ∫ y : ℝ in -T n..T n, F ((b : ℂ) + (y : ℂ) * I)
  have hT (n : ℕ) : 1 ≤ T n := by
    dsimp [T]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have ht : Filter.Tendsto T Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  have htn : Filter.Tendsto (fun n => -T n) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp ht
  have hvertL : Filter.Tendsto L Filter.atTop (nhds (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral ha htn ht
  have hvertR : Filter.Tendsto R Filter.atTop (nhds (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hb htn ht
  have hrect (n : ℕ) : B n - U n + I * R n - I * L n = 0 := by
    have hh : DifferentiableOn ℂ F
        (Set.uIcc (Complex.re ⟨a, -T n⟩) (Complex.re ⟨b, T n⟩) ×ℂ
          Set.uIcc (Complex.im ⟨a, -T n⟩) (Complex.im ⟨b, T n⟩)) := hF.differentiableOn
    simpa only [B, U, R, L, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, -T n⟩ ⟨b, T n⟩ hh
  have hside (ε : ℝ) (hε : |ε| = 1) (n : ℕ) :
      ‖∫ x : ℝ in a..b, F ((x : ℂ) + ((ε * T n : ℝ) : ℂ) * I)‖ ≤ C * (b - a) / T n := by
    have ht0 : 0 < T n := lt_of_lt_of_le zero_lt_one (hT n)
    have hε2 : ε ^ 2 = 1 := by
      nlinarith only [sq_abs ε, show |ε| ^ 2 = 1 by rw [hε]; norm_num]
    have hconst : ∀ x ∈ Set.uIoc a b,
        ‖F ((x : ℂ) + ((ε * T n : ℝ) : ℂ) * I)‖ ≤ C / (1 + (T n) ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have h1 := hdecay x ⟨hx.1.le, hx.2⟩ (ε * T n)
      rwa [mul_pow, hε2, one_mul] at h1
    have hf := intervalIntegral.norm_integral_le_of_norm_le_const hconst
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hf
    apply hf.trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (mul_nonneg hC (sub_nonneg.mpr hab)) ht0
    nlinarith only [hT n, sq_nonneg (T n - 1)]
  have hbound : Filter.Tendsto (fun n : ℕ => C * (b - a) / T n) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ht).const_mul (C * (b - a))
  have hbot : Filter.Tendsto B Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
    simpa only [B, neg_one_mul] using hside (-1) (by norm_num) n
  have htop : Filter.Tendsto U Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
    simpa only [U, one_mul] using hside 1 (by norm_num) n
  have hlim := ((hbot.sub htop).add (hvertR.const_mul I)).sub (hvertL.const_mul I)
  have h0 := tendsto_nhds_unique hlim
    (show Filter.Tendsto (fun n : ℕ => B n - U n + I * R n - I * L n) Filter.atTop (nhds 0) by
      simp only [hrect]; exact tendsto_const_nhds)
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [sub_zero, zero_add, sub_eq_zero] using h0

/-- Product of a cubic decay and a linear growth is a quadratic decay. -/
theorem decay_alg (X Y A B s : ℝ) (hs : 0 ≤ s) (hX : (1 + s ^ 3) * X ≤ A) (hY : Y ≤ B * (2 + s))
    (hX0 : 0 ≤ X) (_hY0 : 0 ≤ Y) (hB : 0 ≤ B) : X * Y ≤ 6 * A * B / (1 + s ^ 2) := by
  have h1 : 0 < 1 + s ^ 2 := by positivity
  rw [le_div_iff₀ h1]
  have h2 : (2 + s) * (1 + s ^ 2) ≤ 6 * (1 + s ^ 3) := by
    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), mul_nonneg hs hs,
      mul_nonneg hs (mul_nonneg hs hs)]
  have h3 : X * Y ≤ X * (B * (2 + s)) := mul_le_mul_of_nonneg_left hY hX0
  have h4 : X * (B * (2 + s)) * (1 + s ^ 2) ≤ X * B * (6 * (1 + s ^ 3)) := by
    have : 0 ≤ X * B := mul_nonneg hX0 hB
    nlinarith [mul_le_mul_of_nonneg_left h2 this]
  have h5 : X * B * (6 * (1 + s ^ 3)) ≤ 6 * A * B := by
    nlinarith [mul_le_mul_of_nonneg_right hX hB]
  nlinarith [mul_le_mul_of_nonneg_right h3 h1.le]

/-- The transform of a test function supported on [α, β] on the strip 0 ≤ Re z ≤ κ. -/
theorem laplace_strip_bound {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) (hsupp : tsupport h ⊆ Set.Icc α β) (κ : ℝ) (z : ℂ) (hz0 : 0 ≤ z.re)
    (hzκ : z.re ≤ κ) :
    (1 + |z.im| ^ 3) * ‖laplaceTransform h z‖ ≤
      ((∫ x : ℝ, ‖h x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 h x‖) * Real.exp (κ * β) := by
  have h1 := laplaceTransform_contour_bound hs hsupp 3 z
  have hβ : 0 ≤ β := by linarith
  have h2 : max (z.re * α) (z.re * β) ≤ κ * β := by
    apply max_le
    · calc z.re * α ≤ z.re * β := mul_le_mul_of_nonneg_left hαβ hz0
        _ ≤ κ * β := mul_le_mul_of_nonneg_right hzκ hβ
    · exact mul_le_mul_of_nonneg_right hzκ hβ
  have h3 : 0 ≤ (∫ x : ℝ, ‖h x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 h x‖ :=
    (add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
      (integral_nonneg (fun _ => norm_nonneg _)))
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) h3)

set_option maxHeartbeats 800000 in
/-- Smooth Perron formula with the contour moved to the line Re s = 3/4. -/
theorem perron_core (a : ℕ → ℂ) (ha0 : a 0 = 0) (hsum : LSeriesSummable a ((2 : ℝ) : ℂ))
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) (c w : ℂ) (hw : w.re < 2)
    (hL : ∀ z : ℂ, z.re = 2 → LSeries a z = F z + c * (z - w)⁻¹)
    {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hsupp : tsupport h ⊆ Set.Icc α β) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z : ℂ, 3 / 4 ≤ z.re → z.re ≤ 2 → ‖F z‖ ≤ B * (2 + |z.im|)) :
    (∑' n : ℕ, a n * (h (Real.log (n : ℝ)) : ℂ)) =
      c * laplaceTransform h w + (↑(2 * Real.pi) : ℂ)⁻¹ *
        ∫ t : ℝ, laplaceTransform h (verticalPoint (3 / 4) t) *
          F (verticalPoint (3 / 4) t) := by
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  have hHd : Differentiable ℂ (laplaceTransform h) :=
    differentiable_laplaceTransform hs.continuous hc
  set Ch : ℝ := (∫ x : ℝ, ‖h x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 h x‖ with hCh
  have hCh0 : 0 ≤ Ch := add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (integral_nonneg (fun _ => norm_nonneg _))
  have hΦd : Differentiable ℂ (fun z : ℂ => laplaceTransform h z * F z) :=
    hHd.mul hF
  have hdecay : ∀ x ∈ Set.Icc (3 / 4 : ℝ) 2, ∀ y : ℝ,
      ‖laplaceTransform h ((x : ℂ) + (y : ℂ) * I) * F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (6 * (Ch * Real.exp (2 * β)) * B) / (1 + y ^ 2) := by
    intro x hx y
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    have h1 := laplace_strip_bound hs hα hαβ hsupp 2 ((x : ℂ) + (y : ℂ) * I)
      (by rw [hre]; linarith [hx.1]) (by rw [hre]; exact hx.2)
    have h2 := hB ((x : ℂ) + (y : ℂ) * I) (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2)
    rw [him] at h1 h2
    rw [norm_mul]
    have h3 := decay_alg _ _ _ _ |y| (abs_nonneg y) h1 h2 (norm_nonneg _) (norm_nonneg _) hB0
    rwa [sq_abs] at h3
  have hshift := vshift (F := fun z : ℂ => laplaceTransform h z * F z)
    (a := 3 / 4) (b := 2) (C := 6 * (Ch * Real.exp (2 * β)) * B) (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCh0 (Real.exp_pos _).le)) hB0) hΦd
    (by
      intro x hx y
      exact hdecay x hx y)
  have hint2 : Integrable (fun t : ℝ =>
      laplaceTransform h (verticalPoint 2 t) *
        F (verticalPoint 2 t)) := by
    refine (integrable_inv_one_add_sq.const_mul (6 * (Ch * Real.exp (2 * β)) * B)).mono' ?_
      (Filter.Eventually.of_forall ?_)
    · apply Continuous.aestronglyMeasurable
      have hvp : Continuous (fun t : ℝ => verticalPoint 2 t) := by
        unfold verticalPoint
        fun_prop
      exact hΦd.continuous.comp hvp
    · intro t
      have := hdecay 2 ⟨by norm_num, le_refl _⟩ t
      rw [div_eq_mul_inv] at this
      simpa [verticalPoint] using this
  have hHint : Integrable (fun t : ℝ =>
      laplaceTransform h (verticalPoint 2 t)) :=
    integrable_laplace_vertical hs hc 2
  have hne : ∀ t : ℝ, verticalPoint 2 t - w ≠ 0 := by
    intro t h0
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, verticalPoint_re, Complex.zero_re] at this
    linarith
  have hintp : Integrable (fun t : ℝ =>
      laplaceTransform h (verticalPoint 2 t) *
        (verticalPoint 2 t - w)⁻¹) := by
    refine (hHint.norm.mul_const (2 - w.re)⁻¹).mono' ?_ (Filter.Eventually.of_forall ?_)
    · apply Continuous.aestronglyMeasurable
      have hvp : Continuous (fun t : ℝ => verticalPoint 2 t) := by
        unfold verticalPoint
        fun_prop
      exact (hHd.continuous.comp hvp).mul ((hvp.sub continuous_const).inv₀ hne)
    · intro t
      rw [norm_mul, norm_inv]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h1 : 2 - w.re ≤ ‖verticalPoint 2 t - w‖ := by
        have h2 := Complex.re_le_norm (verticalPoint 2 t - w)
        simpa using h2
      exact inv_anti₀ (by linarith) h1
  have hpole := pole_term hs hα hsupp 2 w hw
  rw [rightLine a ha0 hs hc hsum]
  have hsplit : (∫ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
        LSeries a (verticalPoint 2 t)) =
      (∫ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
        F (verticalPoint 2 t)) +
      c * ∫ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
        (verticalPoint 2 t - w)⁻¹ := by
    rw [← integral_const_mul, ← integral_add hint2 (hintp.const_mul c)]
    apply integral_congr_ae
    filter_upwards with t
    rw [hL _ (verticalPoint_re 2 t)]
    ring
  have hshift' : (∫ t : ℝ, laplaceTransform h (verticalPoint 2 t) *
        F (verticalPoint 2 t)) =
      ∫ t : ℝ, laplaceTransform h (verticalPoint (3 / 4) t) *
        F (verticalPoint (3 / 4) t) := by
    have := hshift
    simp only [verticalPoint]
    convert this using 3
  rw [hsplit, hshift', mul_add, ← hpole]
  ring

/-- Bound for the integral on the line Re s = 3/4. -/
theorem perron_line_bound {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) (hsupp : tsupport h ⊆ Set.Icc α β) (F : ℂ → ℂ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ t : ℝ, ‖F (verticalPoint (3 / 4) t)‖ ≤ D * (2 + |t|)) :
    ‖(↑(2 * Real.pi) : ℂ)⁻¹ *
        ∫ t : ℝ, laplaceTransform h (verticalPoint (3 / 4) t) *
          F (verticalPoint (3 / 4) t)‖ ≤
      3 * (((∫ x : ℝ, ‖h x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 h x‖) * Real.exp (3 / 4 * β)) * D := by
  set Ch : ℝ := (∫ x : ℝ, ‖h x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 h x‖ with hCh
  have hCh0 : 0 ≤ Ch := add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (integral_nonneg (fun _ => norm_nonneg _))
  have hpt : ∀ t : ℝ, ‖laplaceTransform h (verticalPoint (3 / 4) t) *
      F (verticalPoint (3 / 4) t)‖ ≤
      (6 * (Ch * Real.exp (3 / 4 * β)) * D) * (1 + t ^ 2)⁻¹ := by
    intro t
    have h1 := laplace_strip_bound hs hα hαβ hsupp (3 / 4) (verticalPoint (3 / 4) t)
      (by rw [verticalPoint_re]; norm_num)
      (by rw [verticalPoint_re])
    rw [verticalPoint_im] at h1
    rw [norm_mul]
    have h3 := decay_alg _ _ _ _ |t| (abs_nonneg t) h1 (hD t) (norm_nonneg _) (norm_nonneg _) hD0
    rwa [sq_abs, div_eq_mul_inv] at h3
  have hI := norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul (6 * (Ch * Real.exp (3 / 4 * β)) * D))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hI
  have hpi : ‖(↑(2 * Real.pi) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hpi]
  have hpos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ,
        laplaceTransform h (verticalPoint (3 / 4) t) *
          F (verticalPoint (3 / 4) t)‖
      ≤ (2 * Real.pi)⁻¹ * (6 * (Ch * Real.exp (3 / 4 * β)) * D * Real.pi) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 3 * (Ch * Real.exp (3 / 4 * β)) * D := by
        field_simp
        ring

end KcKer

namespace KcKer

open MeasureTheory Complex GoldbachR581

/-- Twisted character coefficients. -/
noncomputable def twc {q : ℕ} (ξ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ξ (n : ZMod q) * (n : ℂ) ^ (I * (v : ℂ))

/-- Smooth twisted character sum. -/
noncomputable def Gs {q : ℕ} (ξ : DirichletCharacter ℂ q) (v : ℝ) (h : ℝ → ℝ) : ℂ :=
  ∑' n : ℕ, twc ξ v n * (h (Real.log (n : ℝ)) : ℂ)

/-- Size of a test function. -/
noncomputable def Chh (h : ℝ → ℝ) : ℝ := (∫ x : ℝ, ‖h x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 h x‖

theorem Chh_nonneg (h : ℝ → ℝ) : 0 ≤ Chh h :=
  (add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (integral_nonneg (fun _ => norm_nonneg _)))

theorem twc_norm_le {q : ℕ} (ξ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ‖twc ξ v n‖ ≤ 1 := by
  unfold twc
  split_ifs with hn
  · simp
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have h0 : (I * (v : ℂ)).re = 0 := by simp
    rw [h0, Real.rpow_zero, mul_one]
    exact ξ.norm_le_one _

theorem twc_summable {q : ℕ} (ξ : DirichletCharacter ℂ q) (v : ℝ) :
    LSeriesSummable (twc ξ v) ((2 : ℝ) : ℂ) := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := 1) (by simp)
  refine ⟨1, fun n _ => ?_⟩
  simpa using twc_norm_le ξ v n

theorem twc_term {q : ℕ} (ξ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ) (n : ℕ) :
    LSeries.term (twc ξ v) z n =
      LSeries.term (fun m : ℕ => ξ (m : ZMod q)) (z - I * (v : ℂ)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : (n : ℂ) ^ (I * (v : ℂ)) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl hn0
    have h2 : (n : ℂ) ^ z ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl hn0
    have h3 : twc ξ v n = ξ (n : ZMod q) * (n : ℂ) ^ (I * (v : ℂ)) := ite_eq_right hn.ne'
    rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', h3,
      Complex.cpow_sub _ _ hn0]
    field_simp

theorem twc_LSeries {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ)
    (hz : 1 < z.re) : LSeries (twc ξ v) z = ξ.LFunction (z - I * (v : ℂ)) := by
  have hre : 1 < (z - I * (v : ℂ)).re := by simpa using hz
  rw [ξ.LFunction_eq_LSeries hre]
  exact tsum_congr (fun n => twc_term ξ v z n)

theorem shift_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) (hc : c ≤ a + b) :
    2 + c ≤ (2 + a) * (2 + b) := by
  nlinarith [mul_nonneg ha hb]

set_option maxHeartbeats 800000 in
/-- Kernel bound: the smooth twisted sum of a character is the polar term plus a power saving,
uniformly in the modulus and in the twist (GRH). -/
theorem kernel (η' : ℝ) (hη : 0 < η') (hη1 : η' ≤ 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q) (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h →
    ∀ α β : ℝ, 0 < α → α ≤ β → tsupport h ⊆ Set.Icc α β → ∀ v : ℝ,
      (‖Gs ξ v h‖ ≤ ‖laplaceTransform h (1 + I * (v : ℂ))‖ +
          C * (Chh h * Real.exp (3 / 4 * β)) * ((q : ℝ) * (2 + |v|)) ^ η') ∧
      (ξ ≠ 1 → ‖Gs ξ v h‖ ≤
          C * (Chh h * Real.exp (3 / 4 * β)) * ((q : ℝ) * (2 + |v|)) ^ η') := by
  obtain ⟨C₀, hC₀, hE⟩ := Edata η' hη
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro q _ ξ h hs α β hα hαβ hsupp v
  obtain ⟨E, c, B, hEd, hc1, hc0, hB0, hLE, hstrip, hline⟩ := hE q ξ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have hbase : 1 ≤ (q : ℝ) * (2 + |v|) := one_le_qt _ hq1 _ hv0
  have hpow0 : 0 ≤ ((q : ℝ) * (2 + |v|)) ^ η' := Real.rpow_nonneg (by linarith) _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C₀ * ((q : ℝ) * (2 + |v|)) ^ η' := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact mul_nonneg hC₀.le hpow0
  have hFd : Differentiable ℂ (fun z : ℂ => E (z - I * (v : ℂ))) :=
    hEd.comp (differentiable_id.sub_const _)
  have hL : ∀ z : ℂ, z.re = 2 → LSeries (twc ξ v) z =
      E (z - I * (v : ℂ)) + c * (z - (1 + I * (v : ℂ)))⁻¹ := by
    intro z hz
    rw [twc_LSeries ξ v z (by rw [hz]; norm_num)]
    have hne : z - I * (v : ℂ) ≠ 1 := by
      intro h1
      have h2 := congrArg Complex.re h1
      simp at h2
      rw [hz] at h2
      norm_num at h2
    rw [hLE _ hne]
    have h3 : z - I * (v : ℂ) - 1 = z - (1 + I * (v : ℂ)) := by ring
    rw [h3]
  have hB' : ∀ z : ℂ, 3 / 4 ≤ z.re → z.re ≤ 2 →
      ‖E (z - I * (v : ℂ))‖ ≤ (B * (2 + |v|)) * (2 + |z.im|) := by
    intro z h1 h2
    have hre : (z - I * (v : ℂ)).re = z.re := by simp
    have him : (z - I * (v : ℂ)).im = z.im - v := by simp
    have h3 := hstrip (z - I * (v : ℂ)) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
    rw [him] at h3
    have h4 : |z.im - v| ≤ |v| + |z.im| := by
      have := abs_sub z.im v
      linarith
    have h5 := shift_two |v| |z.im| hv0 (abs_nonneg _) _ h4
    calc ‖E (z - I * (v : ℂ))‖ ≤ B * (2 + |z.im - v|) := h3
      _ ≤ B * ((2 + |v|) * (2 + |z.im|)) := mul_le_mul_of_nonneg_left h5 hB0
      _ = (B * (2 + |v|)) * (2 + |z.im|) := by ring
  have hlineF : ∀ t : ℝ, ‖E (verticalPoint (3 / 4) t - I * (v : ℂ))‖ ≤
      D * (2 + |t|) := by
    intro t
    have heq : verticalPoint (3 / 4) t - I * (v : ℂ) =
        (((3 / 4 : ℝ)) : ℂ) + ((t - v : ℝ) : ℂ) * I := by
      unfold verticalPoint
      push_cast
      ring
    rw [heq]
    have h1 := hline (t - v)
    have ht0 : 0 ≤ |t| := abs_nonneg t
    have h4 : |t - v| ≤ |v| + |t| := by
      have := abs_sub t v
      linarith
    have h5 := shift_two |v| |t| hv0 ht0 _ h4
    have h2 : (q : ℝ) * (2 + |t - v|) ≤ ((q : ℝ) * (2 + |v|)) * (2 + |t|) := by
      calc (q : ℝ) * (2 + |t - v|) ≤ (q : ℝ) * ((2 + |v|) * (2 + |t|)) :=
            mul_le_mul_of_nonneg_left h5 (by linarith)
        _ = ((q : ℝ) * (2 + |v|)) * (2 + |t|) := by ring
    have h3 : ((q : ℝ) * (2 + |t - v|)) ^ η' ≤ (((q : ℝ) * (2 + |v|)) * (2 + |t|)) ^ η' :=
      Real.rpow_le_rpow (by nlinarith [abs_nonneg (t - v)]) h2 hη.le
    have h6 : (((q : ℝ) * (2 + |v|)) * (2 + |t|)) ^ η' =
        ((q : ℝ) * (2 + |v|)) ^ η' * (2 + |t|) ^ η' :=
      Real.mul_rpow (by linarith) (by linarith)
    have h7 : (2 + |t|) ^ η' ≤ 2 + |t| := by
      calc (2 + |t|) ^ η' ≤ (2 + |t|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hη1
        _ = 2 + |t| := Real.rpow_one _
    calc ‖E ((((3 / 4 : ℝ)) : ℂ) + ((t - v : ℝ) : ℂ) * I)‖
        ≤ C₀ * ((q : ℝ) * (2 + |t - v|)) ^ η' := h1
      _ ≤ C₀ * (((q : ℝ) * (2 + |v|)) ^ η' * (2 + |t|) ^ η') := by
          rw [← h6]
          exact mul_le_mul_of_nonneg_left h3 hC₀.le
      _ ≤ C₀ * (((q : ℝ) * (2 + |v|)) ^ η' * (2 + |t|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hpow0) hC₀.le
      _ = D * (2 + |t|) := by rw [hD]; ring
  have hw : (1 + I * (v : ℂ)).re < 2 := by simp
  have hcore := perron_core (twc ξ v) (by simp [twc]) (twc_summable ξ v)
    (fun z : ℂ => E (z - I * (v : ℂ))) hFd c (1 + I * (v : ℂ)) hw hL hs hα hαβ hsupp
    (B * (2 + |v|)) (mul_nonneg hB0 (by linarith)) hB'
  have hbound := perron_line_bound hs hα hαβ hsupp (fun z : ℂ => E (z - I * (v : ℂ))) D hD0
    hlineF
  have hG : Gs ξ v h = c * laplaceTransform h (1 + I * (v : ℂ)) +
      (↑(2 * Real.pi) : ℂ)⁻¹ *
        ∫ t : ℝ, laplaceTransform h (verticalPoint (3 / 4) t) *
          E (verticalPoint (3 / 4) t - I * (v : ℂ)) := hcore
  have hbound' : ‖(↑(2 * Real.pi) : ℂ)⁻¹ *
        ∫ t : ℝ, laplaceTransform h (verticalPoint (3 / 4) t) *
          E (verticalPoint (3 / 4) t - I * (v : ℂ))‖ ≤
      3 * C₀ * (Chh h * Real.exp (3 / 4 * β)) * ((q : ℝ) * (2 + |v|)) ^ η' := by
    refine hbound.trans (le_of_eq ?_)
    rw [hD]
    unfold Chh
    ring
  constructor
  · rw [hG]
    refine (norm_add_le _ _).trans (add_le_add ?_ hbound')
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1
  · intro hξ
    rw [hG, hc0 hξ, zero_mul, zero_add]
    exact hbound'

/-- The polar term has cubic decay in the twist. -/
theorem main_term_bound {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) (hsupp : tsupport h ⊆ Set.Icc α β) (v : ℝ) :
    ‖laplaceTransform h (1 + I * (v : ℂ))‖ ≤
      2 * (Chh h * Real.exp β) * (1 + v ^ 2)⁻¹ := by
  have hre : (1 + I * (v : ℂ)).re = 1 := by simp
  have him : (1 + I * (v : ℂ)).im = v := by simp
  have h1 := laplace_strip_bound hs hα hαβ hsupp 1 (1 + I * (v : ℂ)) (by rw [hre]; norm_num)
    (by rw [hre])
  rw [him, one_mul] at h1
  have h2 : 0 < 1 + v ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h2]
  have h3 : 1 + v ^ 2 ≤ 2 * (1 + |v| ^ 3) := by
    have hv0 : 0 ≤ |v| := abs_nonneg v
    have hsq : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    rw [hsq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |v| + 1) (sq_nonneg (|v| - 1))]
  have h4 : ‖laplaceTransform h (1 + I * (v : ℂ))‖ * (1 + v ^ 2) ≤
      ‖laplaceTransform h (1 + I * (v : ℂ))‖ * (2 * (1 + |v| ^ 3)) :=
    mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  unfold Chh
  nlinarith

end KcKer

namespace KcKer

open MeasureTheory

section Schur

theorem intc {E : Type*} [NormedAddCommGroup E] {S : Set ℝ} {a b : ℝ} (hS : S ⊆ Set.Icc a b)
    {f : ℝ → E} (hf : Continuous f) : Integrable f (volume.restrict S) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set hS

theorem intc2 {E : Type*} [NormedAddCommGroup E] {S₁ S₂ : Set ℝ} {a b : ℝ}
    (h₁ : S₁ ⊆ Set.Icc a b) (h₂ : S₂ ⊆ Set.Icc a b) {f : ℝ × ℝ → E} (hf : Continuous f) :
    Integrable f ((volume.restrict S₁).prod (volume.restrict S₂)) := by
  rw [Measure.prod_restrict]
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hK).mono_set (Set.prod_mono h₁ h₂)

/-- Product of two restricted Lebesgue measures. -/
noncomputable abbrev m2 {ι : Type*} (T : ι → Set ℝ) (i j : ι) : Measure (ℝ × ℝ) :=
  (volume.restrict (T i)).prod (volume.restrict (T j))

/-- The Dirichlet polynomial attached to the index i. -/
noncomputable def sF {ι : Type*} (A : ι → ℕ → ℝ → ℂ) (I : Finset ℕ) (b : ℕ → ℂ) (i : ι) (x : ℝ) : ℂ :=
  ∑ n ∈ I, b n * A i n x

/-- The kernel of the Schur test. -/
noncomputable def sG {ι : Type*} (A : ι → ℕ → ℝ → ℂ) (J : Finset ℕ) (w : ℕ → ℝ) (i j : ι) (x y : ℝ) : ℂ :=
  ∑ n ∈ J, (w n : ℂ) * A i n x * (starRingEnd ℂ) (A j n y)

/-- The dual coefficients. -/
noncomputable def sPhi {ι : Type*} [Fintype ι] (T : ι → Set ℝ) (A : ι → ℕ → ℝ → ℂ) (I : Finset ℕ) (b : ℕ → ℂ)
    (n : ℕ) : ℂ :=
  ∑ i, ∫ x in T i, (starRingEnd ℂ) (sF A I b i x) * A i n x

theorem sF_cont {ι : Type*} (A : ι → ℕ → ℝ → ℂ) (hA : ∀ i n, Continuous (A i n)) (I : Finset ℕ)
    (b : ℕ → ℂ) (i : ι) : Continuous (sF A I b i) := by
  unfold sF
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (hA i n))

theorem sG_cont {ι : Type*} (A : ι → ℕ → ℝ → ℂ) (hA : ∀ i n, Continuous (A i n)) (J : Finset ℕ)
    (w : ℕ → ℝ) (i j : ι) : Continuous (fun p : ℝ × ℝ => sG A J w i j p.1 p.2) := by
  unfold sG
  exact continuous_finsetSum _ (fun n _ =>
    (continuous_const.mul ((hA i n).comp continuous_fst)).mul
      (Complex.continuous_conj.comp ((hA j n).comp continuous_snd)))

theorem sG_symm {ι : Type*} (A : ι → ℕ → ℝ → ℂ) (J : Finset ℕ) (w : ℕ → ℝ) (i j : ι) (x y : ℝ) :
    ‖sG A J w i j x y‖ = ‖sG A J w j i y x‖ := by
  have h : sG A J w j i y x = (starRingEnd ℂ) (sG A J w i j x y) := by
    unfold sG
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  rw [h, RCLike.norm_conj]

theorem schur_dual {ι : Type*} [Fintype ι] (T : ι → Set ℝ) (a₀ b₀ : ℝ) (hT : ∀ i, T i ⊆ Set.Icc a₀ b₀)
    (A : ι → ℕ → ℝ → ℂ) (hA : ∀ i n, Continuous (A i n)) (I : Finset ℕ) (b : ℕ → ℂ) :
    ((∑ i, ∫ x in T i, ‖sF A I b i x‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ I, b n * sPhi T A I b n := by
  have hFc := fun i => sF_cont A hA I b i
  symm
  calc ∑ n ∈ I, b n * sPhi T A I b n
      = ∑ n ∈ I, ∑ i, ∫ x in T i, b n * ((starRingEnd ℂ) (sF A I b i x) * A i n x) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        unfold sPhi
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_const_mul]
    _ = ∑ i, ∑ n ∈ I, ∫ x in T i, b n * ((starRingEnd ℂ) (sF A I b i x) * A i n x) :=
        Finset.sum_comm
    _ = ∑ i, ∫ x in T i, ((‖sF A I b i x‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← integral_finsetSum]
        · apply integral_congr_ae
          filter_upwards with x
          have h1 : ∑ n ∈ I, b n * ((starRingEnd ℂ) (sF A I b i x) * A i n x) =
              (starRingEnd ℂ) (sF A I b i x) * ∑ n ∈ I, b n * A i n x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun n _ => ?_)
            ring
          have h2 : ∑ n ∈ I, b n * A i n x = sF A I b i x := rfl
          rw [h1, h2, Complex.conj_mul']
          push_cast
          rfl
        · intro n _
          exact intc (hT i) (continuous_const.mul
            ((Complex.continuous_conj.comp (hFc i)).mul (hA i n)))
    _ = ((∑ i, ∫ x in T i, ‖sF A I b i x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact integral_ofReal

theorem schur_quad {ι : Type*} [Fintype ι] (T : ι → Set ℝ) (a₀ b₀ : ℝ) (hT : ∀ i, T i ⊆ Set.Icc a₀ b₀)
    (A : ι → ℕ → ℝ → ℂ) (hA : ∀ i n, Continuous (A i n)) (J : Finset ℕ) (w : ℕ → ℝ)
    (I : Finset ℕ) (b : ℕ → ℂ) :
    ((∑ n ∈ J, w n * ‖sPhi T A I b n‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ∫ p : ℝ × ℝ, (starRingEnd ℂ) (sF A I b i p.1) * sF A I b j p.2 *
        sG A J w i j p.1 p.2 ∂(m2 T i j) := by
  have hFc := fun i => sF_cont A hA I b i
  have hconj : ∀ n, (starRingEnd ℂ) (sPhi T A I b n) =
      ∑ j, ∫ y in T j, sF A I b j y * (starRingEnd ℂ) (A j n y) := by
    intro n
    unfold sPhi
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with y
    rw [map_mul, Complex.conj_conj]
  have hsq : ∀ n, ((‖sPhi T A I b n‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, ∫ p : ℝ × ℝ,
      ((starRingEnd ℂ) (sF A I b i p.1) * A i n p.1) *
        (sF A I b j p.2 * (starRingEnd ℂ) (A j n p.2))
        ∂(m2 T i j) := by
    intro n
    have h1 : ((‖sPhi T A I b n‖ ^ 2 : ℝ) : ℂ) =
        sPhi T A I b n * (starRingEnd ℂ) (sPhi T A I b n) := by
      rw [Complex.mul_conj']
      push_cast
      rfl
    rw [h1, hconj n]
    unfold sPhi
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact (integral_prod_mul (μ := volume.restrict (T i)) (ν := volume.restrict (T j))
      (fun x => (starRingEnd ℂ) (sF A I b i x) * A i n x)
      (fun y => sF A I b j y * (starRingEnd ℂ) (A j n y))).symm
  have hterm : ∀ i j, (∫ p : ℝ × ℝ, (starRingEnd ℂ) (sF A I b i p.1) * sF A I b j p.2 *
        sG A J w i j p.1 p.2 ∂(m2 T i j)) =
      ∑ n ∈ J, (w n : ℂ) * ∫ p : ℝ × ℝ,
        ((starRingEnd ℂ) (sF A I b i p.1) * A i n p.1) *
          (sF A I b j p.2 * (starRingEnd ℂ) (A j n p.2))
          ∂(m2 T i j) := by
    intro i j
    have h2 : ∀ n ∈ J, Integrable (fun p : ℝ × ℝ => (w n : ℂ) *
        (((starRingEnd ℂ) (sF A I b i p.1) * A i n p.1) *
          (sF A I b j p.2 * (starRingEnd ℂ) (A j n p.2))))
        (m2 T i j) := by
      intro n _
      apply intc2 (hT i) (hT j)
      exact continuous_const.mul
        (((Complex.continuous_conj.comp ((hFc i).comp continuous_fst)).mul
          ((hA i n).comp continuous_fst)).mul
        (((hFc j).comp continuous_snd).mul
          (Complex.continuous_conj.comp ((hA j n).comp continuous_snd))))
    have h3 : (∑ n ∈ J, (w n : ℂ) * ∫ p : ℝ × ℝ,
        ((starRingEnd ℂ) (sF A I b i p.1) * A i n p.1) *
          (sF A I b j p.2 * (starRingEnd ℂ) (A j n p.2))
          ∂(m2 T i j)) =
        ∫ p : ℝ × ℝ, ∑ n ∈ J, (w n : ℂ) *
          (((starRingEnd ℂ) (sF A I b i p.1) * A i n p.1) *
            (sF A I b j p.2 * (starRingEnd ℂ) (A j n p.2)))
          ∂(m2 T i j) := by
      rw [integral_finsetSum _ h2]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [integral_const_mul]
    rw [h3]
    apply integral_congr_ae
    filter_upwards with p
    unfold sG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  have hsum : ((∑ n ∈ J, w n * ‖sPhi T A I b n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ J, ∑ i, ∑ j, (w n : ℂ) * ∫ p : ℝ × ℝ,
        ((starRingEnd ℂ) (sF A I b i p.1) * A i n p.1) *
          (sF A I b j p.2 * (starRingEnd ℂ) (A j n p.2))
          ∂(m2 T i j) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.ofReal_mul, hsq n, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hterm i j]

theorem schur_quad_le {ι : Type*} [Fintype ι] (T : ι → Set ℝ) (a₀ b₀ : ℝ) (hT : ∀ i, T i ⊆ Set.Icc a₀ b₀)
    (A : ι → ℕ → ℝ → ℂ) (hA : ∀ i n, Continuous (A i n)) (J : Finset ℕ) (w : ℕ → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (I : Finset ℕ) (b : ℕ → ℂ) :
    ∑ n ∈ J, w n * ‖sPhi T A I b n‖ ^ 2 ≤
      ∑ i, ∑ j, ∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
        ∂(m2 T i j) := by
  have hFc := fun i => sF_cont A hA I b i
  have hGc := fun i j => sG_cont A hA J w i j
  have hQ0 : 0 ≤ ∑ n ∈ J, w n * ‖sPhi T A I b n‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (hw0 n) (sq_nonneg _))
  have h1 : ∑ n ∈ J, w n * ‖sPhi T A I b n‖ ^ 2 =
      ‖((∑ n ∈ J, w n * ‖sPhi T A I b n‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hQ0]
  have hi1 : ∀ i j, Integrable (fun p : ℝ × ℝ =>
      ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖)
      (m2 T i j) := fun i j =>
    intc2 (hT i) (hT j) ((((hFc i).comp continuous_fst).norm.pow 2).mul (hGc i j).norm)
  have hi2 : ∀ i j, Integrable (fun p : ℝ × ℝ =>
      ‖sF A I b j p.2‖ ^ 2 * ‖sG A J w i j p.1 p.2‖)
      (m2 T i j) := fun i j =>
    intc2 (hT i) (hT j) ((((hFc j).comp continuous_snd).norm.pow 2).mul (hGc i j).norm)
  have hpair : ∀ i j, ‖∫ p : ℝ × ℝ, (starRingEnd ℂ) (sF A I b i p.1) * sF A I b j p.2 *
        sG A J w i j p.1 p.2 ∂(m2 T i j)‖ ≤
      (1 / 2) * (∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
        ∂(m2 T i j)) +
      (1 / 2) * (∫ p : ℝ × ℝ, ‖sF A I b j p.2‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
        ∂(m2 T i j)) := by
    intro i j
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi1 i j).const_mul _) ((hi2 i j).const_mul _)]
    apply norm_integral_le_of_norm_le (((hi1 i j).const_mul _).add ((hi2 i j).const_mul _))
    filter_upwards with p
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hg := norm_nonneg (sG A J w i j p.1 p.2)
    show ‖sF A I b i p.1‖ * ‖sF A I b j p.2‖ * ‖sG A J w i j p.1 p.2‖ ≤
      1 / 2 * (‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖) +
        1 / 2 * (‖sF A I b j p.2‖ ^ 2 * ‖sG A J w i j p.1 p.2‖)
    nlinarith [mul_nonneg (sq_nonneg (‖sF A I b i p.1‖ - ‖sF A I b j p.2‖)) hg]
  have hswap : (∑ i, ∑ j, ∫ p : ℝ × ℝ, ‖sF A I b j p.2‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
        ∂(m2 T i j)) =
      ∑ i, ∑ j, ∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
        ∂(m2 T i j) := by
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    have hsw := integral_prod_swap (μ := volume.restrict (T i)) (ν := volume.restrict (T j))
      (fun p : ℝ × ℝ => ‖sF A I b j p.2‖ ^ 2 * ‖sG A J w i j p.1 p.2‖)
    rw [← hsw]
    apply integral_congr_ae
    filter_upwards with p
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [sG_symm A J w i j p.2 p.1]
  rw [h1, schur_quad T a₀ b₀ hT A hA J w I b]
  calc ‖∑ i, ∑ j, ∫ p : ℝ × ℝ, (starRingEnd ℂ) (sF A I b i p.1) * sF A I b j p.2 *
        sG A J w i j p.1 p.2 ∂(m2 T i j)‖
      ≤ ∑ i, ∑ j, ‖∫ p : ℝ × ℝ, (starRingEnd ℂ) (sF A I b i p.1) * sF A I b j p.2 *
        sG A J w i j p.1 p.2 ∂(m2 T i j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ i, ∑ j, ((1 / 2) * (∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
          ∂(m2 T i j)) +
        (1 / 2) * (∫ p : ℝ × ℝ, ‖sF A I b j p.2‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
          ∂(m2 T i j))) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
    _ = (1 / 2) * (∑ i, ∑ j, ∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
          ∂(m2 T i j)) +
        (1 / 2) * (∑ i, ∑ j, ∫ p : ℝ × ℝ, ‖sF A I b j p.2‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
          ∂(m2 T i j)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
          ∂(m2 T i j) := by
        rw [hswap]
        ring

theorem schur_row {ι : Type*} [Fintype ι] (T : ι → Set ℝ) (hTm : ∀ i, MeasurableSet (T i)) (a₀ b₀ : ℝ)
    (hT : ∀ i, T i ⊆ Set.Icc a₀ b₀) (A : ι → ℕ → ℝ → ℂ) (hA : ∀ i n, Continuous (A i n))
    (J : Finset ℕ) (w : ℕ → ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (K : ℝ)
    (hK : ∀ i, ∀ x ∈ T i, ∑ j, ∫ y in T j, ‖sG A J w i j x y‖ ≤ K) :
    ∑ i, ∑ j, ∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
        ∂(m2 T i j) ≤
      K * ∑ i, ∫ x in T i, ‖sF A I b i x‖ ^ 2 := by
  have hFc := fun i => sF_cont A hA I b i
  have hGc := fun i j => sG_cont A hA J w i j
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hi1 : ∀ j, Integrable (fun p : ℝ × ℝ =>
      ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖)
      (m2 T i j) := fun j =>
    intc2 (hT i) (hT j) ((((hFc i).comp continuous_fst).norm.pow 2).mul (hGc i j).norm)
  have hstep : ∀ j, (∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
        ∂(m2 T i j)) =
      ∫ x in T i, ‖sF A I b i x‖ ^ 2 * ∫ y in T j, ‖sG A J w i j x y‖ := by
    intro j
    rw [integral_prod _ (hi1 j)]
    apply integral_congr_ae
    filter_upwards with x
    show (∫ y in T j, ‖sF A I b i x‖ ^ 2 * ‖sG A J w i j x y‖) = _
    rw [integral_const_mul]
  have hint : ∀ j, Integrable (fun x : ℝ =>
      ‖sF A I b i x‖ ^ 2 * ∫ y in T j, ‖sG A J w i j x y‖) (volume.restrict (T i)) := by
    intro j
    have h := (hi1 j).integral_prod_left
    refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
    show (∫ y in T j, ‖sF A I b i x‖ ^ 2 * ‖sG A J w i j x y‖) = _
    rw [integral_const_mul]
  have hsum : (∑ j, ∫ p : ℝ × ℝ, ‖sF A I b i p.1‖ ^ 2 * ‖sG A J w i j p.1 p.2‖
        ∂(m2 T i j)) =
      ∫ x in T i, ∑ j, ‖sF A I b i x‖ ^ 2 * ∫ y in T j, ‖sG A J w i j x y‖ := by
    rw [integral_finsetSum _ (fun j _ => hint j)]
    exact Finset.sum_congr rfl (fun j _ => hstep j)
  rw [hsum, ← integral_const_mul]
  apply setIntegral_mono_on
  · exact integrable_finsetSum _ (fun j _ => hint j)
  · exact (intc (hT i) ((hFc i).norm.pow 2)).const_mul K
  · exact hTm i
  · intro x hx
    rw [← Finset.mul_sum, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK i x hx) (sq_nonneg _)

/-- Schur test: a large sieve inequality from row sums of the kernel. -/
theorem schur {ι : Type*} [Fintype ι] (T : ι → Set ℝ) (hTm : ∀ i, MeasurableSet (T i)) (a₀ b₀ : ℝ)
    (hT : ∀ i, T i ⊆ Set.Icc a₀ b₀) (A : ι → ℕ → ℝ → ℂ) (hA : ∀ i n, Continuous (A i n))
    (J : Finset ℕ) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (I : Finset ℕ) (hIJ : I ⊆ J)
    (hw1 : ∀ n ∈ I, 1 ≤ w n) (b : ℕ → ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i, ∀ x ∈ T i, ∑ j, ∫ y in T j, ‖sG A J w i j x y‖ ≤ K) :
    ∑ i, ∫ x in T i, ‖sF A I b i x‖ ^ 2 ≤ K * ∑ n ∈ I, ‖b n‖ ^ 2 := by
  have hdual := schur_dual T a₀ b₀ hT A hA I b
  have hquad := (schur_quad_le T a₀ b₀ hT A hA J w hw0 I b).trans
    (schur_row T hTm a₀ b₀ hT A hA J w I b K hK)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ i, ∫ x in T i, ‖sF A I b i x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = ∑ n ∈ I, ‖b n‖ ^ 2 := ⟨_, rfl⟩
  rw [← hL] at hdual hquad
  rw [← hL, ← hBb]
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => sq_nonneg _))
  have hB0 : 0 ≤ Bb := by
    rw [hBb]
    exact Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hLle : L ≤ ∑ n ∈ I, ‖b n‖ * ‖sPhi T A I b n‖ := by
    have h1 : L = ‖((L : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL0]
    rw [h1, hdual]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => (norm_mul _ _).le))
  have hCS : (∑ n ∈ I, ‖b n‖ * ‖sPhi T A I b n‖) ^ 2 ≤
      Bb * ∑ n ∈ I, ‖sPhi T A I b n‖ ^ 2 := by
    rw [hBb]
    exact Finset.sum_mul_sq_le_sq_mul_sq I _ _
  have hΦ : ∑ n ∈ I, ‖sPhi T A I b n‖ ^ 2 ≤ ∑ n ∈ J, w n * ‖sPhi T A I b n‖ ^ 2 := by
    calc ∑ n ∈ I, ‖sPhi T A I b n‖ ^ 2 ≤ ∑ n ∈ I, w n * ‖sPhi T A I b n‖ ^ 2 :=
          Finset.sum_le_sum (fun n hn => le_mul_of_one_le_left (sq_nonneg _) (hw1 n hn))
      _ ≤ ∑ n ∈ J, w n * ‖sPhi T A I b n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hIJ
            (fun n _ _ => mul_nonneg (hw0 n) (sq_nonneg _))
  have hsq : L ^ 2 ≤ Bb * (K * L) := by
    calc L ^ 2 ≤ (∑ n ∈ I, ‖b n‖ * ‖sPhi T A I b n‖) ^ 2 := pow_le_pow_left₀ hL0 hLle 2
      _ ≤ Bb * ∑ n ∈ I, ‖sPhi T A I b n‖ ^ 2 := hCS
      _ ≤ Bb * (K * L) := mul_le_mul_of_nonneg_left (hΦ.trans hquad) hB0
  by_cases hLz : L = 0
  · rw [hLz]
    exact mul_nonneg hK0 hB0
  · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hLpos]

end Schur

end KcKer

namespace KcKer

open MeasureTheory Complex GoldbachR581

/-- A fixed smooth bump, equal to 1 on [-1, 1] and supported in [-2, 2]. -/
noncomputable def bump0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- The test function in the logarithmic variable, centered at c. -/
noncomputable def hW (c : ℝ) (s : ℝ) : ℝ := bump0 (s - c)

theorem hW_contDiff (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (hW c) := by
  unfold hW
  exact bump0.contDiff.comp (contDiff_id.sub contDiff_const)

theorem hW_nonneg (c s : ℝ) : 0 ≤ hW c s := bump0.nonneg

theorem hW_eq_one (c s : ℝ) (h : |s - c| ≤ 1) : hW c s = 1 := by
  unfold hW
  apply bump0.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact h

theorem hW_eq_zero (c s : ℝ) (h : 2 ≤ |s - c|) : hW c s = 0 := by
  unfold hW
  apply bump0.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact h

theorem hW_tsupport (c : ℝ) : tsupport (hW c) ⊆ Set.Icc (c - 2) (c + 2) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hmem
  apply hs
  apply hW_eq_zero
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  rcases hmem with h | h
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

theorem Chh_hW (c : ℝ) : Chh (hW c) = Chh (hW 0) := by
  have h3 : hW c = fun z => hW 0 (z - c) := by
    funext z
    simp [hW]
  have h1 : (∫ x : ℝ, ‖hW c x‖) = ∫ x : ℝ, ‖hW 0 x‖ := by
    rw [h3]
    exact integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ => ‖hW 0 x‖) c
  have h2 : iteratedDeriv 3 (hW c) = fun t => iteratedDeriv 3 (hW 0) (t - c) := by
    rw [h3]
    exact iteratedDeriv_comp_sub_const 3 (hW 0) c
  have h4 : (∫ x : ℝ, ‖iteratedDeriv 3 (hW c) x‖) = ∫ x : ℝ, ‖iteratedDeriv 3 (hW 0) x‖ := by
    rw [h2]
    exact integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun x : ℝ => ‖iteratedDeriv 3 (hW 0) x‖) c
  unfold Chh
  rw [h1, h4]

/-- The weights of the smooth majorant. -/
noncomputable def wW (c : ℝ) (n : ℕ) : ℝ := hW c (Real.log (n : ℝ))

/-- The twisted characters as functions of the frequency. -/
noncomputable def Atw (q : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) (τ : ℝ) : ℂ := twc ψ τ n

theorem Atw_cont (q : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) : Continuous (Atw q ψ n) := by
  unfold Atw twc
  split_ifs with hn
  · exact continuous_const
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

theorem cpow_conj (n : ℕ) (hn : n ≠ 0) (τ : ℝ) :
    (starRingEnd ℂ) ((n : ℂ) ^ (I * (τ : ℂ))) = (n : ℂ) ^ (-(I * (τ : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_conj,
    ← Complex.natCast_log]
  congr 1
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem twc_mul_conj {q : ℕ} [NeZero q] (ψ ψ' : DirichletCharacter ℂ q) (τ τ' : ℝ) (n : ℕ) :
    twc ψ τ n * (starRingEnd ℂ) (twc ψ' τ' n) = twc (ψ * ψ'⁻¹) (τ - τ') n := by
  by_cases hn : n = 0
  · simp [twc, hn]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : twc ψ τ n = ψ (n : ZMod q) * (n : ℂ) ^ (I * (τ : ℂ)) := ite_eq_right hn
    have h2 : twc ψ' τ' n = ψ' (n : ZMod q) * (n : ℂ) ^ (I * (τ' : ℂ)) := ite_eq_right hn
    have h3 : twc (ψ * ψ'⁻¹) (τ - τ') n =
        (ψ * ψ'⁻¹) (n : ZMod q) * (n : ℂ) ^ (I * ((τ - τ' : ℝ) : ℂ)) := ite_eq_right hn
    have h4 : (starRingEnd ℂ) (ψ' (n : ZMod q)) = ψ'⁻¹ (n : ZMod q) :=
      MulChar.star_apply' ψ' _
    have h5 : (n : ℂ) ^ (I * ((τ - τ' : ℝ) : ℂ)) =
        (n : ℂ) ^ (I * (τ : ℂ)) * (n : ℂ) ^ (-(I * (τ' : ℂ))) := by
      rw [← Complex.cpow_add _ _ hn0]
      congr 1
      push_cast
      ring
    rw [h1, h2, h3, map_mul, h4, cpow_conj n hn τ', MulChar.mul_apply, h5]
    ring

theorem sF_eq (q : ℕ) (S : Finset ℕ) (hS : ∀ n ∈ S, n ≠ 0) (b : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ q) (τ : ℝ) :
    (∑ n ∈ S, b n * ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ))) =
      sF (Atw q) S b ψ τ := by
  unfold sF
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have h1 : Atw q ψ n τ = ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ)) :=
    ite_eq_right (hS n hn)
  rw [h1]
  ring

theorem sG_eq_Gs (q : ℕ) [NeZero q] (c : ℝ) (N : ℕ) (hN : Real.exp (c + 2) ≤ (N : ℝ))
    (ψ ψ' : DirichletCharacter ℂ q) (τ τ' : ℝ) :
    sG (Atw q) (Finset.Icc 1 N) (wW c) ψ ψ' τ τ' = Gs (ψ * ψ'⁻¹) (τ - τ') (hW c) := by
  unfold sG Gs
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    have h1 : Atw q ψ n τ * (starRingEnd ℂ) (Atw q ψ' n τ') = twc (ψ * ψ'⁻¹) (τ - τ') n :=
      twc_mul_conj ψ ψ' τ τ' n
    rw [mul_assoc, h1, mul_comm]
    rfl
  · intro n hn
    by_cases hn0 : n = 0
    · have h0 : twc (ψ * ψ'⁻¹) (τ - τ') n = 0 := ite_eq_left hn0
      rw [h0, zero_mul]
    · have hnN : N < n := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with h | h
        · omega
        · exact h
      have h1 : Real.exp (c + 2) < (n : ℝ) :=
        lt_of_le_of_lt hN (by exact_mod_cast hnN)
      have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) h1
      have h2 : c + 2 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hnpos).mpr h1
      have h3 : hW c (Real.log (n : ℝ)) = 0 :=
        hW_eq_zero c _ (by rw [abs_of_pos (by linarith)]; linarith)
      rw [h3]
      simp

/-- Row sums of the kernel. -/
theorem kernel_row (η' : ℝ) (hη : 0 < η') (hη1 : η' ≤ 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (M₂ : ℝ), Real.exp 2 < M₂ → ∀ N : ℕ,
    Real.exp (Real.log M₂ + 2) ≤ (N : ℝ) → ∀ T₀ D : ℝ, 0 ≤ D →
    ∀ T : DirichletCharacter ℂ q → Set ℝ, (∀ ψ, MeasurableSet (T ψ)) →
    (∀ ψ, T ψ ⊆ Set.Icc T₀ (T₀ + D)) → ∀ (ψ : DirichletCharacter ℂ q) (τ : ℝ), τ ∈ T ψ →
    ∑ ψ' : DirichletCharacter ℂ q, ∫ τ' in T ψ',
        ‖sG (Atw q) (Finset.Icc 1 N) (wW (Real.log M₂)) ψ ψ' τ τ'‖ ≤
      2 * Real.pi * (Chh (hW 0) * Real.exp 2) * M₂ +
        (∑ ψ' : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ')) *
          (C * (Chh (hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) * ((q : ℝ) * (2 + D)) ^ η') := by
  obtain ⟨C, hC, hker⟩ := kernel η' hη hη1
  refine ⟨C, hC, ?_⟩
  intro q _ M₂ hM N hN T₀ D hD T hTm hT ψ τ hτ
  classical
  have hM0 : 0 < M₂ := lt_trans (Real.exp_pos 2) hM
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log M₂ := ⟨_, rfl⟩
  rw [← hc] at hN ⊢
  have hc2 : 2 < c := by
    rw [hc]
    exact (Real.lt_log_iff_exp_lt hM0).mpr hM
  have hexpc : Real.exp c = M₂ := by
    rw [hc]
    exact Real.exp_log hM0
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hCφ : 0 ≤ Chh (hW 0) := Chh_nonneg _
  obtain ⟨Emax, hEmax⟩ : ∃ Emax : ℝ, Emax =
      C * (Chh (hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) * ((q : ℝ) * (2 + D)) ^ η' :=
    ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℝ, m0 = 2 * (Chh (hW 0) * Real.exp 2) * M₂ := ⟨_, rfl⟩
  have hm00 : 0 ≤ m0 := by
    rw [hm0]
    have := Real.exp_pos 2
    positivity
  have hEmax0 : 0 ≤ Emax := by
    rw [hEmax]
    have h1 : 0 ≤ M₂ ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM0.le _
    have h2 : 0 ≤ ((q : ℝ) * (2 + D)) ^ η' := Real.rpow_nonneg (by nlinarith) _
    have h3 := Real.exp_pos (3 / 2 : ℝ)
    positivity
  rw [← hEmax]
  have hexp34 : Real.exp (3 / 4 * (c + 2)) = Real.exp (3 / 2) * M₂ ^ (3 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hM0, ← hc, ← Real.exp_add]
    congr 1
    ring
  have hdist : ∀ ψ' : DirichletCharacter ℂ q, ∀ τ' ∈ T ψ', |τ - τ'| ≤ D := by
    intro ψ' τ' hτ'
    have h1 := hT ψ hτ
    have h2 := hT ψ' hτ'
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hErr : ∀ v : ℝ, |v| ≤ D →
      C * (Chh (hW c) * Real.exp (3 / 4 * (c + 2))) * ((q : ℝ) * (2 + |v|)) ^ η' ≤ Emax := by
    intro v hv
    rw [Chh_hW c, hexp34, hEmax]
    have h1 : ((q : ℝ) * (2 + |v|)) ^ η' ≤ ((q : ℝ) * (2 + D)) ^ η' :=
      Real.rpow_le_rpow (by nlinarith [abs_nonneg v]) (by nlinarith) hη.le
    have h2 : 0 ≤ C * (Chh (hW 0) * (Real.exp (3 / 2) * M₂ ^ (3 / 4 : ℝ))) := by
      have h3 : 0 ≤ M₂ ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM0.le _
      have h4 := Real.exp_pos (3 / 2 : ℝ)
      positivity
    calc C * (Chh (hW 0) * (Real.exp (3 / 2) * M₂ ^ (3 / 4 : ℝ))) * ((q : ℝ) * (2 + |v|)) ^ η'
        ≤ C * (Chh (hW 0) * (Real.exp (3 / 2) * M₂ ^ (3 / 4 : ℝ))) * ((q : ℝ) * (2 + D)) ^ η' :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = C * (Chh (hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) * ((q : ℝ) * (2 + D)) ^ η' := by
          ring
  have hmain : ∀ v : ℝ, ‖laplaceTransform (hW c) (1 + I * (v : ℂ))‖ ≤
      m0 * (1 + v ^ 2)⁻¹ := by
    intro v
    have h1 := main_term_bound (hW_contDiff c) (by linarith : (0 : ℝ) < c - 2)
      (by linarith : c - 2 ≤ c + 2) (hW_tsupport c) v
    rw [Chh_hW c, Real.exp_add, hexpc] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hm0]
    ring
  have hGcont : ∀ ψ' : DirichletCharacter ℂ q, Continuous (fun τ' : ℝ =>
      ‖sG (Atw q) (Finset.Icc 1 N) (wW c) ψ ψ' τ τ'‖) := by
    intro ψ'
    have h1 := sG_cont (Atw q) (Atw_cont q) (Finset.Icc 1 N) (wW c) ψ ψ'
    exact (h1.comp (continuous_const.prodMk continuous_id)).norm
  have hrow : ∀ ψ' : DirichletCharacter ℂ q, (∫ τ' in T ψ',
      ‖sG (Atw q) (Finset.Icc 1 N) (wW c) ψ ψ' τ τ'‖) ≤
      (if ψ' = ψ then m0 * Real.pi else 0) + MeasureTheory.volume.real (T ψ') * Emax := by
    intro ψ'
    have hk := fun v : ℝ => hker q (ψ * ψ'⁻¹) (hW c) (hW_contDiff c) (c - 2) (c + 2)
      (by linarith) (by linarith) (hW_tsupport c) v
    by_cases hψ : ψ' = ψ
    · rw [ite_eq_left hψ]
      have hgc : Continuous (fun τ' : ℝ => m0 * (1 + (τ - τ') ^ 2)⁻¹ + Emax) := by
        have h1 : Continuous (fun τ' : ℝ => (1 + (τ - τ') ^ 2)⁻¹) :=
          (continuous_const.add ((continuous_const.sub continuous_id).pow 2)).inv₀
            (fun x => (by positivity : (0 : ℝ) < 1 + (τ - x) ^ 2).ne')
        exact (continuous_const.mul h1).add continuous_const
      have hle : (∫ τ' in T ψ', ‖sG (Atw q) (Finset.Icc 1 N) (wW c) ψ ψ' τ τ'‖) ≤
          ∫ τ' in T ψ', (m0 * (1 + (τ - τ') ^ 2)⁻¹ + Emax) := by
        apply setIntegral_mono_on (intc (hT ψ') (hGcont ψ')) (intc (hT ψ') hgc) (hTm ψ')
        intro τ' hτ'
        rw [sG_eq_Gs q c N hN]
        exact ((hk (τ - τ')).1).trans
          (add_le_add (hmain (τ - τ')) (hErr _ (hdist ψ' τ' hτ')))
      have hi1 : Integrable (fun τ' : ℝ => (1 + (τ - τ') ^ 2)⁻¹) :=
        integrable_inv_one_add_sq.comp_sub_left τ
      have hsplit : (∫ τ' in T ψ', (m0 * (1 + (τ - τ') ^ 2)⁻¹ + Emax)) =
          m0 * (∫ τ' in T ψ', (1 + (τ - τ') ^ 2)⁻¹) + MeasureTheory.volume.real (T ψ') * Emax := by
        have hc1 : Continuous (fun τ' : ℝ => m0 * (1 + (τ - τ') ^ 2)⁻¹) :=
          continuous_const.mul
            ((continuous_const.add ((continuous_const.sub continuous_id).pow 2)).inv₀
              (fun x => (by positivity : (0 : ℝ) < 1 + (τ - x) ^ 2).ne'))
        rw [integral_add (intc (hT ψ') hc1) (intc (hT ψ') continuous_const), integral_const_mul,
          setIntegral_const, smul_eq_mul]
      have hpi : (∫ τ' in T ψ', (1 + (τ - τ') ^ 2)⁻¹) ≤ Real.pi := by
        have h1 : (∫ τ' in T ψ', (1 + (τ - τ') ^ 2)⁻¹) ≤ ∫ τ' : ℝ, (1 + (τ - τ') ^ 2)⁻¹ :=
          setIntegral_le_integral hi1 (Filter.Eventually.of_forall (fun x => by positivity))
        have h2 : (∫ τ' : ℝ, (1 + (τ - τ') ^ 2)⁻¹) = Real.pi := by
          rw [integral_sub_left_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) volume τ]
          exact integral_univ_inv_one_add_sq
        linarith
      rw [hsplit] at hle
      nlinarith [mul_le_mul_of_nonneg_left hpi hm00]
    · rw [ite_eq_right hψ, zero_add]
      have hξ : ψ * ψ'⁻¹ ≠ 1 := by
        intro h1
        exact hψ (mul_inv_eq_one.mp h1).symm
      have hle : (∫ τ' in T ψ', ‖sG (Atw q) (Finset.Icc 1 N) (wW c) ψ ψ' τ τ'‖) ≤
          ∫ τ' in T ψ', Emax := by
        apply setIntegral_mono_on (intc (hT ψ') (hGcont ψ')) (intc (hT ψ') continuous_const)
          (hTm ψ')
        intro τ' hτ'
        rw [sG_eq_Gs q c N hN]
        exact ((hk (τ - τ')).2 hξ).trans (hErr _ (hdist ψ' τ' hτ'))
      rw [setIntegral_const, smul_eq_mul] at hle
      exact hle
  calc ∑ ψ' : DirichletCharacter ℂ q, ∫ τ' in T ψ',
        ‖sG (Atw q) (Finset.Icc 1 N) (wW c) ψ ψ' τ τ'‖
      ≤ ∑ ψ' : DirichletCharacter ℂ q,
          ((if ψ' = ψ then m0 * Real.pi else 0) + MeasureTheory.volume.real (T ψ') * Emax) :=
        Finset.sum_le_sum (fun ψ' _ => hrow ψ')
    _ = m0 * Real.pi + (∑ ψ' : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ')) * Emax := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ ψ),
          Finset.sum_mul]
    _ = 2 * Real.pi * (Chh (hW 0) * Real.exp 2) * M₂ +
          (∑ ψ' : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ')) * Emax := by
        rw [hm0]
        ring

/-- Large sieve inequality with an explicit constant, before the numerical choices. -/
theorem assembly (η' : ℝ) (hη : 0 < η') (hη1 : η' ≤ 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (M₂ : ℝ), Real.exp 2 < M₂ → ∀ u v : ℝ, M₂ ≤ u → u ≤ v → v ≤ 2 * M₂ →
    ∀ (T₀ D : ℝ), 0 ≤ D → ∀ T : DirichletCharacter ℂ q → Set ℝ, (∀ ψ, MeasurableSet (T ψ)) →
    (∀ ψ, T ψ ⊆ Set.Icc T₀ (T₀ + D)) → ∀ b : ℕ → ℂ,
    (∑ ψ : DirichletCharacter ℂ q, ∫ τ in T ψ, ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
        b n * ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) ≤
      (2 * Real.pi * (Chh (hW 0) * Real.exp 2) * M₂ +
        (∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ)) *
          (C * (Chh (hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) *
            ((q : ℝ) * (2 + D)) ^ η')) *
        ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), ‖b n‖ ^ 2 := by
  obtain ⟨C, hC, hrow⟩ := kernel_row η' hη hη1
  refine ⟨C, hC, ?_⟩
  intro q _ M₂ hM u v hMu huv hvM T₀ D hD T hTm hT b
  have hM0 : 0 < M₂ := lt_trans (Real.exp_pos 2) hM
  have hexpc : Real.exp (Real.log M₂) = M₂ := Real.exp_log hM0
  have hc2 : 2 < Real.log M₂ := (Real.lt_log_iff_exp_lt hM0).mpr hM
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Nat.ceil (Real.exp (Real.log M₂ + 2)) := ⟨_, rfl⟩
  have hNle : Real.exp (Real.log M₂ + 2) ≤ (N : ℝ) := by
    rw [hN]
    exact Nat.le_ceil _
  have hI : ∀ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), M₂ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * M₂ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    constructor
    · have h1 : u < (n : ℝ) := (Nat.floor_lt (by linarith)).mp hn.1
      linarith
    · have h2 : (n : ℝ) ≤ v := (Nat.le_floor_iff (by linarith)).mp hn.2
      linarith
  have hI0 : ∀ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), n ≠ 0 := by
    intro n hn h0
    have h1 := (hI n hn).1
    rw [h0] at h1
    simp at h1
    linarith
  have hw1 : ∀ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), 1 ≤ wW (Real.log M₂) n := by
    intro n hn
    obtain ⟨h1, h2⟩ := hI n hn
    have hn0 : 0 < (n : ℝ) := lt_trans hM0 h1
    have h3 : Real.log M₂ < Real.log (n : ℝ) := Real.log_lt_log hM0 h1
    have h4 : Real.log (n : ℝ) ≤ Real.log (2 * M₂) := Real.log_le_log hn0 h2
    rw [Real.log_mul (by norm_num) hM0.ne'] at h4
    have h5 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h6 : |Real.log (n : ℝ) - Real.log M₂| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact (hW_eq_one _ _ h6).ge
  have hIJ : Finset.Ioc (Nat.floor u) (Nat.floor v) ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨h1, h2⟩ := hI n hn
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (hI0 n hn)
    · have h3 : (n : ℝ) ≤ (N : ℝ) := by
        have h4 : 2 * M₂ ≤ Real.exp (Real.log M₂ + 2) := by
          rw [Real.exp_add, hexpc]
          have h5 : (2 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (2 : ℝ)
            linarith
          nlinarith
        linarith
      exact_mod_cast h3
  have hK0 : 0 ≤ 2 * Real.pi * (Chh (hW 0) * Real.exp 2) * M₂ +
      (∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ)) *
        (C * (Chh (hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) * ((q : ℝ) * (2 + D)) ^ η') := by
    have h1 : 0 ≤ Chh (hW 0) := Chh_nonneg _
    have h2 := Real.exp_pos (2 : ℝ)
    have h3 := Real.exp_pos (3 / 2 : ℝ)
    have h4 : 0 ≤ M₂ ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM0.le _
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h5 : 0 ≤ ((q : ℝ) * (2 + D)) ^ η' := Real.rpow_nonneg (by nlinarith) _
    have h6 : 0 ≤ ∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ) :=
      Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
    have h7 := Real.pi_pos
    positivity
  have hmain := schur T hTm T₀ (T₀ + D) hT (Atw q) (Atw_cont q) (Finset.Icc 1 N)
    (wW (Real.log M₂)) (fun n => hW_nonneg _ _) (Finset.Ioc (Nat.floor u) (Nat.floor v)) hIJ hw1
    b _ hK0
    (fun ψ τ hτ => hrow q M₂ hM N hNle T₀ D hD T hTm hT ψ τ hτ)
  have hL : (∑ ψ : DirichletCharacter ℂ q, ∫ τ in T ψ,
        ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
          b n * ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) =
      ∑ ψ : DirichletCharacter ℂ q, ∫ τ in T ψ,
        ‖sF (Atw q) (Finset.Ioc (Nat.floor u) (Nat.floor v)) b ψ τ‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    apply integral_congr_ae
    filter_upwards with τ
    rw [sF_eq q _ hI0 b ψ τ]
  rw [hL]
  exact hmain

end KcKer

namespace KcKer

open MeasureTheory Complex

/-- Numerical choices for Lemma 11.5. -/
theorem numerics115 (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (A : ℝ) (hA : 0 ≤ A) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ q M₂ : ℝ, 1 ≤ q → q * x ^ ε ≤ M₂ → M₂ ≤ x →
      Real.exp 2 < M₂ ∧ 1 ≤ Real.log x ∧
      x ^ (ε ^ 3 / 600) * (A * M₂ ^ (3 / 4 : ℝ) * (q * (2 + 5 * x ^ 2)) ^ (ε / 100)) ≤ M₂ := by
  refine ⟨max 3 ((7 * A + 9) ^ (8 / ε)), le_max_left _ _, ?_⟩
  intro x hx q M₂ hq hqM hMx
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxB : (7 * A + 9) ^ (8 / ε) ≤ x := (le_max_right _ _).trans hx
  have hB0 : (0 : ℝ) < 7 * A + 9 := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ (ε / 8) := ⟨_, rfl⟩
  have hy9 : 7 * A + 9 ≤ y := by
    have h1 : ((7 * A + 9) ^ (8 / ε)) ^ (ε / 8) ≤ x ^ (ε / 8) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hxB (by positivity)
    have h2 : ((7 * A + 9) ^ (8 / ε)) ^ (ε / 8) = 7 * A + 9 := by
      rw [← Real.rpow_mul hB0.le]
      have h3 : 8 / ε * (ε / 8) = 1 := by field_simp
      rw [h3, Real.rpow_one]
    rw [hy]
    linarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hxε : x ^ ε = y ^ 8 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have hy8 : y ≤ y ^ 8 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
  have hxε9 : 9 ≤ x ^ ε := by
    rw [hxε]
    linarith
  have hM9 : 9 ≤ M₂ := by
    have h1 : x ^ ε ≤ q * x ^ ε := le_mul_of_one_le_left (by linarith) hq
    linarith
  have hM0 : 0 < M₂ := by linarith
  have hqx : q ≤ x := by
    have h1 : q * 1 ≤ q * x ^ ε := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have he1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he2 : Real.exp 2 < 9 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h2 := Real.exp_pos 1
    rw [h1]
    nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hx0]
    linarith
  · -- the two small powers of x
    have h1 : x ^ (ε ^ 3 / 600) ≤ x ^ (ε / 2400) := by
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have h2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have h3 : (q * (2 + 5 * x ^ 2)) ^ (ε / 100) ≤ 7 * x ^ (3 * ε / 100) := by
      have h4 : q * (2 + 5 * x ^ 2) ≤ 7 * x ^ 3 := by
        have h5 : 2 + 5 * x ^ 2 ≤ 7 * x ^ 2 := by nlinarith
        calc q * (2 + 5 * x ^ 2) ≤ x * (7 * x ^ 2) :=
              mul_le_mul hqx h5 (by positivity) hx0.le
          _ = 7 * x ^ 3 := by ring
      have h6 : (q * (2 + 5 * x ^ 2)) ^ (ε / 100) ≤ (7 * x ^ 3) ^ (ε / 100) :=
        Real.rpow_le_rpow (by positivity) h4 (by positivity)
      have h7 : (7 * x ^ 3) ^ (ε / 100) = (7 : ℝ) ^ (ε / 100) * x ^ (3 * ε / 100) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hx0.le]
        congr 2
        push_cast
        ring
      have h8 : (7 : ℝ) ^ (ε / 100) ≤ 7 := by
        calc (7 : ℝ) ^ (ε / 100) ≤ (7 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 7 := Real.rpow_one 7
      rw [h7] at h6
      exact h6.trans (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hx0.le _))
    have h9 : x ^ (ε / 2400) * x ^ (3 * ε / 100) ≤ y := by
      rw [← Real.rpow_add hx0, hy]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      linarith
    have h10 : x ^ (ε ^ 3 / 600) * (q * (2 + 5 * x ^ 2)) ^ (ε / 100) ≤ 7 * y := by
      calc x ^ (ε ^ 3 / 600) * (q * (2 + 5 * x ^ 2)) ^ (ε / 100)
          ≤ x ^ (ε / 2400) * (7 * x ^ (3 * ε / 100)) :=
            mul_le_mul h1 h3 (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hx0.le _)
        _ = 7 * (x ^ (ε / 2400) * x ^ (3 * ε / 100)) := by ring
        _ ≤ 7 * y := mul_le_mul_of_nonneg_left h9 (by norm_num)
    -- the quarter power of M₂
    have h11 : y * y ≤ M₂ ^ (1 / 4 : ℝ) := by
      have h12 : x ^ ε ≤ M₂ := by
        have : x ^ ε ≤ q * x ^ ε := le_mul_of_one_le_left (by linarith) hq
        linarith
      have h13 : (x ^ ε) ^ (1 / 4 : ℝ) ≤ M₂ ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h12 (by norm_num)
      have h14 : (x ^ ε) ^ (1 / 4 : ℝ) = y * y := by
        rw [← Real.rpow_mul hx0.le, hy, ← Real.rpow_add hx0]
        congr 1
        ring
      linarith
    have h15 : M₂ ^ (3 / 4 : ℝ) * M₂ ^ (1 / 4 : ℝ) = M₂ := by
      rw [← Real.rpow_add hM0]
      norm_num
    have hM34 : 0 ≤ M₂ ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM0.le _
    calc x ^ (ε ^ 3 / 600) * (A * M₂ ^ (3 / 4 : ℝ) * (q * (2 + 5 * x ^ 2)) ^ (ε / 100))
        = A * M₂ ^ (3 / 4 : ℝ) *
            (x ^ (ε ^ 3 / 600) * (q * (2 + 5 * x ^ 2)) ^ (ε / 100)) := by ring
      _ ≤ A * M₂ ^ (3 / 4 : ℝ) * (7 * y) :=
          mul_le_mul_of_nonneg_left h10 (mul_nonneg hA hM34)
      _ = M₂ ^ (3 / 4 : ℝ) * ((7 * A) * y) := by ring
      _ ≤ M₂ ^ (3 / 4 : ℝ) * (y * y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hy0.le) hM34
      _ ≤ M₂ ^ (3 / 4 : ℝ) * M₂ ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h11 hM34
      _ = M₂ := h15

end KcKer

theorem Conjectures.Goldbach.KcShiftLem115LargeSieveCharacterPairs : (∃ C₈ : ℝ, 0 < C₈ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (q : ℕ) [NeZero q], 1 ≤ q → ∀ M₂ : ℝ, (q : ℝ) * x ^ ε ≤ M₂ → M₂ ≤ x →
    ∀ u v : ℝ, M₂ ≤ u → u ≤ v → v ≤ 2 * M₂ →
      ∀ T₀ : ℝ, ∀ T : DirichletCharacter ℂ q → Set ℝ, (∀ ψ, MeasurableSet (T ψ)) → (∀ ψ, T ψ ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2)) →
        (∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ)) ≤ x ^ (ε ^ 3 / 600) →
          ∀ b : ℕ → ℂ,
            (∑ ψ : DirichletCharacter ℂ q, ∫ τ in T ψ, ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), b n * ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) ≤
              C₈ * M₂ * Real.log x * ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), ‖b n‖ ^ 2) := by
  have hCφ : 0 ≤ KcKer.Chh (KcKer.hW 0) := KcKer.Chh_nonneg _
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨2 * Real.pi * (KcKer.Chh (KcKer.hW 0) * Real.exp 2) + 1, by positivity, ?_⟩
  intro ε hε hε2
  obtain ⟨C, hC, hasm⟩ := KcKer.assembly (ε / 100) (by positivity) (by linarith)
  have hA : 0 ≤ C * (KcKer.Chh (KcKer.hW 0) * Real.exp (3 / 2)) := by
    have := Real.exp_pos (3 / 2 : ℝ)
    positivity
  obtain ⟨x₀, hx₀, hnum⟩ := KcKer.numerics115 ε hε hε2 _ hA
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx q _ hq M₂ hqM hMx u v hMu huv hvM T₀ T hTm hT hmeas b
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  obtain ⟨hM, hlog, hsmall⟩ := hnum x hx (q : ℝ) M₂ hq1 hqM hMx
  have hM0 : 0 < M₂ := lt_trans he2 hM
  have hmain := hasm q M₂ hM u v hMu huv hvM T₀ (5 * x ^ 2) (by positivity) T hTm hT b
  have hS0 : 0 ≤ ∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ) :=
    Finset.sum_nonneg (fun _ _ => MeasureTheory.measureReal_nonneg)
  have hB0 : 0 ≤ ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), ‖b n‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE0 : 0 ≤ C * (KcKer.Chh (KcKer.hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) *
      ((q : ℝ) * (2 + 5 * x ^ 2)) ^ (ε / 100) := by
    have h1 : 0 ≤ M₂ ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM0.le _
    have h2 : 0 ≤ ((q : ℝ) * (2 + 5 * x ^ 2)) ^ (ε / 100) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg hA h1) h2
  have hK : 2 * Real.pi * (KcKer.Chh (KcKer.hW 0) * Real.exp 2) * M₂ +
      (∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ)) *
        (C * (KcKer.Chh (KcKer.hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) *
          ((q : ℝ) * (2 + 5 * x ^ 2)) ^ (ε / 100)) ≤
      (2 * Real.pi * (KcKer.Chh (KcKer.hW 0) * Real.exp 2) + 1) * M₂ * Real.log x := by
    have h1 : (∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ)) *
        (C * (KcKer.Chh (KcKer.hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) *
          ((q : ℝ) * (2 + 5 * x ^ 2)) ^ (ε / 100)) ≤ M₂ :=
      (mul_le_mul_of_nonneg_right hmeas hE0).trans hsmall
    have h2 : 0 ≤ (2 * Real.pi * (KcKer.Chh (KcKer.hW 0) * Real.exp 2) + 1) * M₂ := by
      positivity
    calc 2 * Real.pi * (KcKer.Chh (KcKer.hW 0) * Real.exp 2) * M₂ +
          (∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ)) *
            (C * (KcKer.Chh (KcKer.hW 0) * Real.exp (3 / 2)) * M₂ ^ (3 / 4 : ℝ) *
              ((q : ℝ) * (2 + 5 * x ^ 2)) ^ (ε / 100))
        ≤ 2 * Real.pi * (KcKer.Chh (KcKer.hW 0) * Real.exp 2) * M₂ + M₂ := by linarith
      _ = (2 * Real.pi * (KcKer.Chh (KcKer.hW 0) * Real.exp 2) + 1) * M₂ * 1 := by ring
      _ ≤ (2 * Real.pi * (KcKer.Chh (KcKer.hW 0) * Real.exp 2) + 1) * M₂ * Real.log x :=
          mul_le_mul_of_nonneg_left hlog h2
  exact hmain.trans (mul_le_mul_of_nonneg_right hK hB0)

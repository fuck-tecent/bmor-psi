import Mathlib
import Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms.QuadraticGauss
import Conjectures.Goldbach.Kloosterman1926QuaternaryDiagonalQuadraticForms.GaussianPoisson

namespace KloostermanQuaternary

open Complex MeasureTheory
open scoped BigOperators

noncomputable section

def diagonalValue {n : ℕ} (A : Fin n → ℕ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, (A i : ℤ) * x i ^ 2

private theorem coordinate_sq_le_diagonalValue {n : ℕ} (A : Fin n → ℕ)
    (hA : ∀ i, 0 < A i) (x : Fin n → ℤ) (i : Fin n) :
    x i ^ 2 ≤ diagonalValue A x := by
  have hi : (1 : ℤ) ≤ A i := by exact_mod_cast hA i
  calc
    x i ^ 2 = 1 * x i ^ 2 := by ring
    _ ≤ (A i : ℤ) * x i ^ 2 := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    _ ≤ diagonalValue A x :=
      Finset.single_le_sum (f := fun j => (A j : ℤ) * x j ^ 2)
        (fun j _ => mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)

theorem finite_diagonalFiber {n : ℕ} (A : Fin n → ℕ) (hA : ∀ i, 0 < A i) (N : ℤ) :
    {x : Fin n → ℤ | diagonalValue A x = N}.Finite := by
  refine (Set.Finite.pi fun _ => Set.finite_Icc (-N) N).subset ?_
  intro x hx
  change diagonalValue A x = N at hx
  intro i _
  have hi := coordinate_sq_le_diagonalValue A hA x i
  rw [hx] at hi
  have habs : |x i| ≤ N := (Int.natCast_natAbs (x i)) ▸
    (Int.natAbs_le_self_sq (x i)).trans hi
  exact abs_le.mp habs

def diagonalRepresentationCount {n : ℕ} (A : Fin n → ℕ) (hA : ∀ i, 0 < A i) (N : ℤ) :
    ℕ := (finite_diagonalFiber A hA N).toFinset.card

theorem diagonalRepresentationCount_pos_iff {n : ℕ} (A : Fin n → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℤ) :
    0 < diagonalRepresentationCount A hA N ↔ ∃ x : Fin n → ℤ, diagonalValue A x = N := by
  simp [diagonalRepresentationCount, Finset.card_pos, Finset.Nonempty]

theorem diagonalValue_natAbs {n : ℕ} (A : Fin n → ℕ) (x : Fin n → ℤ) :
    diagonalValue A x = (↑(∑ i, A i * (x i).natAbs ^ 2) : ℤ) := by
  simp only [diagonalValue, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]

private theorem summable_norm_fin_product {n : ℕ} (f : Fin n → ℤ → ℂ)
    (hf : ∀ i, Summable fun k => ‖f i k‖) :
    Summable fun x : Fin n → ℤ => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    apply (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).summable_iff.mp
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv, norm_mul]
      using (hf 0).mul_of_nonneg (ih (fun i => f i.succ) (fun i => hf i.succ))
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem tsum_fin_product {n : ℕ} (f : Fin n → ℤ → ℂ)
    (hf : ∀ i, Summable fun k => ‖f i k‖) :
    (∑' x : Fin n → ℤ, ∏ i, f i (x i)) = ∏ i, ∑' k, f i k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq, Fin.prod_univ_succ]
    rw [← ih (fun i => f i.succ) (fun i => hf i.succ)]
    rw [tsum_mul_tsum_of_summable_norm (hf 0) (summable_norm_fin_product _ (fun i => hf i.succ))]
    simp [Fin.prod_univ_succ, Fin.consEquiv]

def circleCharacter (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((k : ℂ) * (2 * (Real.pi : ℂ) * I)) * t)

theorem integral_circleCharacter (k : ℤ) :
    (∫ t in (0 : ℝ)..1, circleCharacter k t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, circleCharacter]
  · have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc : (k : ℂ) * (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) (mul_ne_zero (mul_ne_zero (by norm_num) hπ) I_ne_zero)
    simp [circleCharacter, integral_exp_mul_complex hc, exp_int_mul_two_pi_mul_I, hk]

def thetaProduct {n : ℕ} (A : Fin n → ℕ) (s t : ℝ) : ℂ :=
  ∏ i, jacobiTheta₂ 0 ((A i : ℂ) * (2 * (t : ℂ) + (s : ℂ) * I))

private theorem thetaProduct_term (a : ℕ) (s t : ℝ) (k : ℤ) :
    jacobiTheta₂_term k 0 ((a : ℂ) * (2 * (t : ℂ) + (s : ℂ) * I)) =
      Complex.exp ((-((Real.pi : ℂ) * (s : ℂ)) +
        (2 * Real.pi * I) * t) * ((a : ℂ) * (k : ℂ) ^ 2)) := by
  unfold jacobiTheta₂_term
  rw [mul_zero, zero_add]
  apply congrArg Complex.exp
  calc
    _ = (Real.pi : ℂ) * (a : ℂ) * (k : ℂ) ^ 2 *
      (2 * (t : ℂ) * I + (s : ℂ) * I ^ 2) := by ring
    _ = _ := by rw [I_sq]; ring

set_option maxHeartbeats 1000000 in
private theorem summable_thetaProduct_norm {n : ℕ} (A : Fin n → ℕ)
    (hA : ∀ i, 0 < A i) (s : ℝ) (hs : 0 < s) (t : ℝ) (i : Fin n) :
    Summable fun k => ‖jacobiTheta₂_term k 0 ((A i : ℂ) * (2 * (t : ℂ) + (s : ℂ) * I))‖ := by
  apply (summable_norm_iff (E := ℂ)).mpr
  apply (summable_jacobiTheta₂_term_iff _ _).mpr
  simpa [Complex.mul_im, Complex.add_im] using mul_pos (Nat.cast_pos.mpr (hA i)) hs

private theorem diagonalTerm_eq (s t : ℝ) (k N : ℤ) :
    Complex.exp ((-((Real.pi : ℂ) * (s : ℂ)) + (2 * Real.pi * I) * t) * (k : ℂ)) *
      circleCharacter (-N) t =
      (Real.exp (-Real.pi * s * (k : ℝ)) : ℂ) * circleCharacter (k - N) t := by
  rw [circleCharacter, circleCharacter, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_circleCharacter (k : ℤ) (t : ℝ) : ‖circleCharacter k t‖ = 1 := by
  simp [circleCharacter, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem thetaProduct_expansion {n : ℕ} (A : Fin n → ℕ)
    (hA : ∀ i, 0 < A i) (s : ℝ) (hs : 0 < s) (t : ℝ) (N : ℤ) :
    thetaProduct A s t * circleCharacter (-N) t =
      ∑' x : Fin n → ℤ, (Real.exp (-Real.pi * s * (diagonalValue A x : ℝ)) : ℂ) *
        circleCharacter (diagonalValue A x - N) t := by
  unfold thetaProduct jacobiTheta₂
  rw [← tsum_fin_product _ (summable_thetaProduct_norm A hA s hs t), ← tsum_mul_right]
  apply tsum_congr
  intro x
  simp only [thetaProduct_term, ← Complex.exp_sum, ← Finset.mul_sum]
  have hcast : (∑ i, (A i : ℂ) * (x i : ℂ) ^ 2) = (diagonalValue A x : ℂ) := by
    simp [diagonalValue]
  rw [hcast]
  exact diagonalTerm_eq s t _ N

private theorem summable_diagonalWeight {n : ℕ} (A : Fin n → ℕ)
    (hA : ∀ i, 0 < A i) (s : ℝ) (hs : 0 < s) :
    Summable fun x : Fin n → ℤ => Real.exp (-Real.pi * s * (diagonalValue A x : ℝ)) := by
  have h := summable_norm_fin_product
    (fun i k => jacobiTheta₂_term k 0 ((A i : ℂ) * (2 * ((0 : ℝ) : ℂ) + (s : ℂ) * I)))
    (summable_thetaProduct_norm A hA s hs 0)
  refine h.congr fun x => ?_
  simp_rw [thetaProduct_term]
  simp only [Complex.ofReal_zero, mul_zero, add_zero,
    ← Complex.exp_sum, ← Finset.mul_sum, Complex.norm_exp]
  have hcast : (∑ i, (A i : ℂ) * (x i : ℂ) ^ 2) = ((diagonalValue A x : ℝ) : ℂ) := by
    simp [diagonalValue]
  rw [hcast]
  simp [Complex.mul_re, neg_mul]

theorem integral_thetaProduct {n : ℕ} (A : Fin n → ℕ) (hA : ∀ i, 0 < A i)
    (s : ℝ) (hs : 0 < s) (N : ℤ) :
    (∫ t in (0 : ℝ)..1, thetaProduct A s t * circleCharacter (-N) t) =
      (diagonalRepresentationCount A hA N : ℂ) * Real.exp (-Real.pi * s * (N : ℝ)) := by
  classical
  let W : (Fin n → ℤ) → ℝ := fun x => Real.exp (-Real.pi * s * (diagonalValue A x : ℝ))
  let F : (Fin n → ℤ) → ℝ → ℂ :=
    fun x t => (W x : ℂ) * circleCharacter (diagonalValue A x - N) t
  have hW : Summable W := summable_diagonalWeight A hA s hs
  have hnorm (x : Fin n → ℤ) (t : ℝ) : ‖F x t‖ = W x := by
    change ‖(W x : ℂ) * circleCharacter (diagonalValue A x - N) t‖ = W x
    rw [norm_mul, norm_circleCharacter, mul_one, Complex.norm_real]
    exact abs_of_pos (Real.exp_pos _)
  have hF (x : Fin n → ℤ) : Continuous (F x) := by
    unfold F circleCharacter
    fun_prop
  have hs' : HasSum (fun x => ∫ t in (0 : ℝ)..1, F x t)
      (∫ t in (0 : ℝ)..1, thetaProduct A s t * circleCharacter (-N) t) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun x _ => W x) (fun x => (hF x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun t _ => (hnorm x t).le)
      (ae_of_all _ fun _ _ => hW) intervalIntegrable_const
      (ae_of_all _ fun t _ => by
        rw [thetaProduct_expansion A hA s hs t]
        exact (hW.congr fun x => (hnorm x t).symm).of_norm.hasSum)
  rw [← hs'.tsum_eq]
  let S := (finite_diagonalFiber A hA N).toFinset
  have hterm (x : Fin n → ℤ) :
      (∫ t in (0 : ℝ)..1, F x t) =
        if x ∈ S then (Real.exp (-Real.pi * s * (N : ℝ)) : ℂ) else 0 := by
    simp only [F, intervalIntegral.integral_const_mul, integral_circleCharacter, sub_eq_zero]
    by_cases h : diagonalValue A x = N
    · simp [S, W, h]
    · simp [S, h]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_congr rfl (fun x hx => ite_eq_left hx), Finset.sum_const, nsmul_eq_mul]
    rfl
  · intro x hx
    simp [hx]

theorem continuous_thetaProduct {n : ℕ} (A : Fin n → ℕ) (hA : ∀ i, 0 < A i)
    (s : ℝ) (hs : 0 < s) : Continuous (thetaProduct A s) := by
  apply continuous_finsetProd _ fun i _ => ?_
  apply continuous_iff_continuousAt.mpr fun t => ?_
  let g : ℝ → ℂ × ℂ := fun t => (0, (A i : ℂ) * (2 * (t : ℂ) + (s : ℂ) * I))
  have hg : Continuous g := by unfold g; fun_prop
  have hτ : 0 < (g t).2.im := by
    simpa [g, Complex.mul_im, Complex.add_im] using mul_pos (Nat.cast_pos.mpr (hA i)) hs
  have hj : ContinuousAt (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) (g t) :=
    continuousAt_jacobiTheta₂ 0 hτ
  exact hj.comp (hg.continuousAt (x := t))

theorem continuous_thetaIntegrand {n : ℕ} (A : Fin n → ℕ) (hA : ∀ i, 0 < A i)
    (s : ℝ) (hs : 0 < s) (N : ℤ) :
    Continuous (fun t => thetaProduct A s t * circleCharacter (-N) t) :=
  (continuous_thetaProduct A hA s hs).mul (by unfold circleCharacter; fun_prop)

theorem circleCharacter_periodic (k : ℤ) : Function.Periodic (circleCharacter k) 1 := by
  intro t
  simp only [circleCharacter, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]

theorem thetaIntegrand_periodic {n : ℕ} (A : Fin n → ℕ) (hA : ∀ i, 0 < A i)
    (s : ℝ) (hs : 0 < s) (N : ℤ) :
    Function.Periodic (fun t => thetaProduct A s t * circleCharacter (-N) t) 1 := by
  intro t
  dsimp only
  rw [thetaProduct_expansion A hA s hs, thetaProduct_expansion A hA s hs]
  apply tsum_congr fun x => ?_
  rw [circleCharacter_periodic]

def gaussianArcParameter (s u : ℝ) : ℂ := (s : ℂ) - 2 * I * u

private theorem gaussianArcParameter_re (s u : ℝ) : (gaussianArcParameter s u).re = s := by
  simp [gaussianArcParameter, Complex.mul_re]

def dualGaussianTerm (q a : ℕ) (s u : ℝ) (m : ℤ) : ℂ :=
  Complex.exp (-Real.pi / ((q : ℂ) ^ 2 * ((a : ℂ) * gaussianArcParameter s u)) * (m : ℂ) ^ 2)

private theorem summable_dualGaussianTerm (q a : ℕ) [NeZero q] (ha : 0 < a)
    (s u : ℝ) (hs : 0 < s) : Summable fun m => dualGaussianTerm q a s u m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hz : 0 < (((q : ℂ) ^ 2) * ((a : ℂ) * gaussianArcParameter s u)).re := by
    simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      gaussianArcParameter_re]
    positivity
  simpa only [dualGaussianTerm, div_eq_mul_inv] using gaussianIntSummable (gaussianInvRe hz)

private theorem norm_poissonGaussSum_le (q : ℕ) [NeZero q] (a m : ℤ) :
    ‖poissonGaussSum q a m‖ ≤ q := by
  rw [poissonGaussSum_eq_stdAddChar]
  exact (norm_sum_le _ _).trans_eq (by simp [AddChar.norm_apply])

private theorem summable_dual_gauss_norm (q a : ℕ) [NeZero q] (ha : 0 < a)
    (h : ℤ) (s u : ℝ) (hs : 0 < s) :
    Summable (fun m => ‖dualGaussianTerm q a s u m * poissonGaussSum q ((a : ℤ) * h) m‖) := by
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    (((summable_dualGaussianTerm q a ha s u hs).norm).mul_right (q : ℝ))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_poissonGaussSum_le q _ _) (norm_nonneg _)

def diagonalGaussianFactor (A : Fin 4 → ℕ) : ℂ :=
  (∏ i, (A i : ℂ) ^ (1 / 2 : ℂ))⁻¹

private theorem gaussianPrefactor_four (q : ℕ) (A : Fin 4 → ℕ) (s u : ℝ) :
    (∏ i, 1 / ((q : ℂ) * ((A i : ℂ) * gaussianArcParameter s u) ^ (1 / 2 : ℂ))) =
      ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A * ((gaussianArcParameter s u) ^ 2)⁻¹ := by
  let z := gaussianArcParameter s u
  have h (i : Fin 4) : ((A i : ℂ) * z) ^ (1 / 2 : ℂ) =
      (A i : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) := by
    apply Complex.mul_cpow
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _), zero_add]
    exact Complex.arg_mem_Ioc z
  have hz : (z ^ (1 / 2 : ℂ)) ^ 4 = z ^ 2 := by
    rw [← Complex.cpow_nat_mul, show ((4 : ℕ) : ℂ) * (1 / 2) = 2 by norm_num, Complex.cpow_two]
  change (∏ i, 1 / ((q : ℂ) * ((A i : ℂ) * z) ^ (1 / 2 : ℂ))) = _ * (z ^ 2)⁻¹
  calc
    _ = ∏ i, ((q : ℂ) * ((A i : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ)))⁻¹ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [h i, one_div]
    _ = _ := by
      rw [diagonalGaussianFactor, ← hz]
      simp only [Fin.prod_univ_four, mul_inv, ← inv_pow]
      ring

set_option maxHeartbeats 1000000 in
theorem thetaProduct_gaussianPoisson (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (h : ℤ) (s u : ℝ) (hs : 0 < s) :
    thetaProduct A s ((h : ℝ) / q + u) =
      ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A * ((gaussianArcParameter s u) ^ 2)⁻¹ *
        ∑' m : Fin 4 → ℤ, ∏ i, dualGaussianTerm q (A i) s u (m i) *
          poissonGaussSum q ((A i : ℤ) * h) (m i) := by
  have hterm (i : Fin 4) :
      jacobiTheta₂ 0 ((A i : ℂ) * (2 * (((h : ℝ) / q + u : ℝ) : ℂ) + (s : ℂ) * I)) =
        (1 / (q * ((A i : ℂ) * gaussianArcParameter s u) ^ (1 / 2 : ℂ))) *
          ∑' m : ℤ, dualGaussianTerm q (A i) s u m * poissonGaussSum q ((A i : ℤ) * h) m := by
    push_cast
    exact jacobiTheta₂_gaussianPoisson q (A i) (hA i) h s u hs
  simp_rw [thetaProduct, hterm, Finset.prod_mul_distrib, gaussianPrefactor_four]
  rw [← tsum_fin_product _ fun i => summable_dual_gauss_norm q (A i) (hA i) h s u hs]
  simp_rw [Finset.prod_mul_distrib]

private theorem summable_nonzeroDualGaussianProductNorm (q : ℕ) [NeZero q]
    (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Summable (fun m : Fin 4 → ℤ => if m = 0 then 0 else
      ‖∏ i, dualGaussianTerm q (A i) s u (m i)‖) := by
  classical
  refine (summable_norm_fin_product (fun i => dualGaussianTerm q (A i) s u)
    (fun i => (summable_dualGaussianTerm q (A i) (hA i) s u hs).norm)).of_nonneg_of_le ?_ ?_
  · intro m
    split_ifs <;> positivity
  · intro m
    split_ifs <;> first | exact norm_nonneg _ | rfl

theorem gaussianWeighted_nonzero_norm_le (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i)
    {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (s u : ℝ), 0 < s →
      (q : ℝ) ^ 2 * (s ^ 2 + 4 * u ^ 2) ≤ K * s →
      ∀ (F : (Fin 4 → ℤ) → ℂ) (B : ℝ), 0 ≤ B → (∀ m ≠ 0, ‖F m‖ ≤ B) →
      ‖((gaussianArcParameter s u) ^ 2)⁻¹ *
        (∑' m : Fin 4 → ℤ, if m = 0 then 0 else
          (∏ i, dualGaussianTerm q (A i) s u (m i)) * F m)‖ ≤
        C * (q : ℝ) ^ 2 * B / s := by
  classical
  obtain ⟨C, hC, hGaussian⟩ := gaussianDualProduct_nonzero_bound A hA hK
  refine ⟨C, hC, ?_⟩
  intro q _ s u hs hsize F B hB hF
  let g (m : Fin 4 → ℤ) := ∏ i, dualGaussianTerm q (A i) s u (m i)
  let T (m : Fin 4 → ℤ) := if m = 0 then 0 else ‖g m‖
  let H (m : Fin 4 → ℤ) := if m = 0 then 0 else g m * F m
  have hT : Summable T := summable_nonzeroDualGaussianProductNorm q A hA hs u
  have hle (m : Fin 4 → ℤ) : ‖H m‖ ≤ T m * B := by
    by_cases hm : m = 0
    · simp [H, T, hm]
    · simpa only [H, T, ite_eq_right hm, norm_mul] using
        mul_le_mul_of_nonneg_left (hF m hm) (norm_nonneg (g m))
  have hH : Summable (fun m => ‖H m‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hle (hT.mul_right B)
  have hsum : ‖∑' m, H m‖ ≤ (∑' m, T m) * B := by
    rw [← hT.tsum_mul_right]
    exact (norm_tsum_le_tsum_norm hH).trans (hH.tsum_le_tsum hle (hT.mul_right B))
  have hG : (∑' m, T m) ≤ C * ((q : ℝ) ^ 2 * (s ^ 2 + 4 * u ^ 2)) / s := by
    exact hGaussian q (NeZero.pos q) s u hs hsize
  have hd : 0 < s ^ 2 + 4 * u ^ 2 := by positivity
  change ‖((gaussianArcParameter s u) ^ 2)⁻¹ * ∑' m, H m‖ ≤ _
  rw [norm_mul, gaussianArcParameter, gaussianArc_inv_sq_norm, one_div]
  calc
    _ ≤ (s ^ 2 + 4 * u ^ 2)⁻¹ * ((∑' m, T m) * B) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (s ^ 2 + 4 * u ^ 2)⁻¹ * (C * ((q : ℝ) ^ 2 * (s ^ 2 + 4 * u ^ 2)) / s * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG hB) (by positivity)
    _ = C * (q : ℝ) ^ 2 * B / s := by
      field_simp

private theorem circleCharacter_add (N : ℤ) (t u : ℝ) :
    circleCharacter N (t + u) = circleCharacter N t * circleCharacter N u := by
  simp [circleCharacter, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem circleCharacter_rational (q : ℕ) [NeZero q] (N a : ℤ) :
    circleCharacter N ((a : ℝ) / q) = ZMod.stdAddChar ((N : ZMod q) * (a : ZMod q)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe, circleCharacter]
  push_cast
  congr 1
  ring

def arcDualCoefficient (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (N : ℤ) (h : ZMod q) (m : Fin 4 → ℤ) : ℂ :=
  ZMod.stdAddChar (-(N : ZMod q) * h) *
    ∏ i, quadraticGauss (h * (A i : ZMod q)) (m i : ZMod q)

theorem thetaIntegrand_gaussianPoisson (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (h N : ℤ) (s u : ℝ) (hs : 0 < s) :
    thetaProduct A s ((h : ℝ) / q + u) * circleCharacter (-N) ((h : ℝ) / q + u) =
      ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A * ((gaussianArcParameter s u) ^ 2)⁻¹ *
        circleCharacter (-N) u *
        (∑' m : Fin 4 → ℤ, (∏ i, dualGaussianTerm q (A i) s u (m i)) *
          arcDualCoefficient q A N (h : ZMod q) m) := by
  have hG (i : Fin 4) (m : ℤ) :
      poissonGaussSum q ((A i : ℤ) * h) m =
        quadraticGauss ((h : ZMod q) * (A i : ZMod q)) (m : ZMod q) := by
    rw [poissonGaussSum_eq_stdAddChar, quadraticGauss]
    push_cast
    rw [mul_comm (A i : ZMod q) (h : ZMod q)]
  rw [thetaProduct_gaussianPoisson q A hA h s u hs, circleCharacter_add, circleCharacter_rational]
  simp_rw [arcDualCoefficient, hG, ← tsum_mul_left]
  simp only [Finset.prod_mul_distrib]
  rw [← tsum_mul_right]
  apply tsum_congr
  intro m
  push_cast
  ring


def weightedArcTerm (q : ℕ) [NeZero q] (A : Fin 4 → ℕ) (N : ℤ) (s u : ℝ)
    (W : (ZMod q)ˣ → ℂ) : ℂ :=
  ∑ h : (ZMod q)ˣ, W h *
    (thetaProduct A s (((h : ZMod q).val : ℝ) / q + u) *
      circleCharacter (-N) (((h : ZMod q).val : ℝ) / q + u))

def weightedArcDual (q : ℕ) [NeZero q] (A : Fin 4 → ℕ) (N : ℤ)
    (W : (ZMod q)ˣ → ℂ) (m : Fin 4 → ℤ) : ℂ :=
  ∑ h : (ZMod q)ˣ, W h * arcDualCoefficient q A N (h : ZMod q) m

def weightedArcMainTerm (q : ℕ) [NeZero q] (A : Fin 4 → ℕ) (N : ℤ) (s u : ℝ)
    (W : (ZMod q)ˣ → ℂ) : ℂ :=
  ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A * ((gaussianArcParameter s u) ^ 2)⁻¹ *
    circleCharacter (-N) u * weightedArcDual q A N W 0

def weightedArcCutoff {ι : Type*} (radius : ι → ℝ) (t : ℝ) (h : ι) : ℂ :=
  if t ≤ radius h then 1 else 0

private theorem intervalIntegrable_weightedArcCutoff_sum {ι : Type*} [Fintype ι]
    (radius : ι → ℝ) (f : ι → ℝ → ℂ) (hf : ∀ h, Continuous (f h)) (a b : ℝ) :
    IntervalIntegrable (fun t => ∑ h, if t ≤ radius h then f h t else 0) volume a b := by
  let g (h : ι) := (Set.Iic (radius h)).indicator (f h)
  have hg (h : ι) : IntervalIntegrable (g h) volume a b := by
    have hh : IntervalIntegrable (f h) volume a b := (hf h).intervalIntegrable a b
    exact ⟨hh.1.indicator measurableSet_Iic, hh.2.indicator measurableSet_Iic⟩
  have he : (∑ h, g h) = fun t => ∑ h, if t ≤ radius h then f h t else 0 := by
    funext t
    simp only [Finset.sum_apply, g, Set.indicator_apply, Set.mem_Iic]
  rw [← he]
  exact IntervalIntegrable.sum (f := g) Finset.univ (fun h _ => hg h)

theorem intervalIntegrable_weightedArcTerm_cutoff (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℤ) {s : ℝ} (hs : 0 < s) (u : ℝ → ℝ) (hu : Continuous u)
    (radius : (ZMod q)ˣ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => weightedArcTerm q A N s (u t) (weightedArcCutoff radius t))
      volume a b := by
  let f (h : (ZMod q)ˣ) (t : ℝ) :=
    thetaProduct A s (((h : ZMod q).val : ℝ) / q + u t) *
      circleCharacter (-N) (((h : ZMod q).val : ℝ) / q + u t)
  have hf (h : (ZMod q)ˣ) : Continuous (f h) :=
    (continuous_thetaIntegrand A hA s hs N).comp (continuous_const.add hu)
  simpa only [weightedArcTerm, weightedArcCutoff, ite_mul, one_mul, zero_mul, f] using
    intervalIntegrable_weightedArcCutoff_sum radius f hf a b

theorem intervalIntegrable_weightedArcMainTerm_cutoff (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (N : ℤ) {s : ℝ} (hs : 0 < s) (u : ℝ → ℝ) (hu : Continuous u)
    (radius : (ZMod q)ˣ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => weightedArcMainTerm q A N s (u t) (weightedArcCutoff radius t))
      volume a b := by
  let P (t : ℝ) := ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A *
    ((gaussianArcParameter s (u t)) ^ 2)⁻¹ * circleCharacter (-N) (u t)
  have hpar : Continuous (fun t => (gaussianArcParameter s (u t)) ^ 2) := by
    unfold gaussianArcParameter
    fun_prop
  have hinv := hpar.inv₀ fun t => pow_ne_zero 2 fun hz => by
    have he := gaussianArcParameter_re s (u t)
    rw [hz, Complex.zero_re] at he
    exact hs.ne' he.symm
  have hcircle : Continuous (fun t => circleCharacter (-N) (u t)) := by
    unfold circleCharacter
    fun_prop
  have hP : Continuous P := (continuous_const.mul hinv).mul hcircle
  let f (h : (ZMod q)ˣ) (t : ℝ) := P t * arcDualCoefficient q A N (h : ZMod q) 0
  have hf (h : (ZMod q)ˣ) : Continuous (f h) := hP.mul continuous_const
  simpa only [weightedArcMainTerm, weightedArcDual, weightedArcCutoff, Finset.mul_sum,
    ite_mul, mul_ite, one_mul, zero_mul, mul_zero, f, P] using
    intervalIntegrable_weightedArcCutoff_sum radius f hf a b

private theorem norm_arcDualCoefficient_le (q : ℕ) [NeZero q] (A : Fin 4 → ℕ) (N : ℤ)
    (h : ZMod q) (m : Fin 4 → ℤ) : ‖arcDualCoefficient q A N h m‖ ≤ (q : ℝ) ^ 4 := by
  have hgauss (a b : ZMod q) : ‖quadraticGauss a b‖ ≤ (q : ℝ) := by
    unfold quadraticGauss
    exact (norm_sum_le _ _).trans_eq (by simp [AddChar.norm_apply])
  simp only [arcDualCoefficient, norm_mul, AddChar.norm_apply, one_mul, norm_prod]
  calc
    _ ≤ ∏ _ : Fin 4, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hgauss ..)
    _ = _ := by simp

private theorem summable_weightedArcDual_single (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℤ) (s u : ℝ) (hs : 0 < s) (h : ZMod q) (w : ℂ) :
    Summable (fun m : Fin 4 → ℤ =>
      w * ((∏ i, dualGaussianTerm q (A i) s u (m i)) * arcDualCoefficient q A N h m)) := by
  let g (m : Fin 4 → ℤ) := ∏ i, dualGaussianTerm q (A i) s u (m i)
  have hg : Summable (fun m => ‖g m‖) := summable_norm_fin_product _
    (fun i => (summable_dualGaussianTerm q (A i) (hA i) s u hs).norm)
  apply (hg.mul_right (‖w‖ * (q : ℝ) ^ 4)).of_norm_bounded
  intro m
  change ‖w * (g m * arcDualCoefficient q A N h m)‖ ≤ ‖g m‖ * (‖w‖ * (q : ℝ) ^ 4)
  rw [norm_mul, norm_mul, mul_left_comm ‖w‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_arcDualCoefficient_le q A N h m) (norm_nonneg _))
    (norm_nonneg _)

private theorem summable_weightedArcDual (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℤ) (s u : ℝ) (hs : 0 < s) (W : (ZMod q)ˣ → ℂ) :
    Summable (fun m : Fin 4 → ℤ =>
      (∏ i, dualGaussianTerm q (A i) s u (m i)) * weightedArcDual q A N W m) := by
  have hint := summable_sum (s := (Finset.univ : Finset (ZMod q)ˣ))
    (fun h _ => summable_weightedArcDual_single q A hA N s u hs (h : ZMod q) (W h))
  convert hint using 1
  ext m
  rw [weightedArcDual, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem weightedArcTerm_gaussianPoisson (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℤ) (s u : ℝ) (hs : 0 < s) (W : (ZMod q)ˣ → ℂ) :
    weightedArcTerm q A N s u W =
      ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A * ((gaussianArcParameter s u) ^ 2)⁻¹ *
        circleCharacter (-N) u *
        ∑' m : Fin 4 → ℤ, (∏ i, dualGaussianTerm q (A i) s u (m i)) * weightedArcDual q A N W m := by
  let P := ((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A * ((gaussianArcParameter s u) ^ 2)⁻¹ *
    circleCharacter (-N) u
  let g (m : Fin 4 → ℤ) := ∏ i, dualGaussianTerm q (A i) s u (m i)
  change weightedArcTerm q A N s u W = P * ∑' m, g m * weightedArcDual q A N W m
  calc
    _ = ∑ h : (ZMod q)ˣ, P * ∑' m, W h * (g m * arcDualCoefficient q A N (h : ZMod q) m) := by
      unfold weightedArcTerm
      apply Finset.sum_congr rfl
      intro h _
      have hh := thetaIntegrand_gaussianPoisson q A hA ((h : ZMod q).val : ℤ) N s u hs
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hh
      rw [hh, tsum_mul_left]
      change W h * (P * ∑' m, g m * arcDualCoefficient q A N (h : ZMod q) m) = _
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun (h : (ZMod q)ˣ) _ =>
        summable_weightedArcDual_single q A hA N s u hs (h : ZMod q) (W h))]
      apply congrArg (fun z : ℂ => P * z)
      apply tsum_congr
      intro m
      rw [weightedArcDual, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring

theorem weightedArcTerm_sub_main (q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℤ) (s u : ℝ) (hs : 0 < s) (W : (ZMod q)ˣ → ℂ) :
    weightedArcTerm q A N s u W - weightedArcMainTerm q A N s u W =
      (((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A * circleCharacter (-N) u) *
        (((gaussianArcParameter s u) ^ 2)⁻¹ * ∑' m : Fin 4 → ℤ, if m = 0 then 0 else
          (∏ i, dualGaussianTerm q (A i) s u (m i)) * weightedArcDual q A N W m) := by
  classical
  have hsum := summable_weightedArcDual q A hA N s u hs W
  have hzero (i : Fin 4) : dualGaussianTerm q (A i) s u (0 : ℤ) = 1 := by
    simp [dualGaussianTerm]
  rw [weightedArcTerm_gaussianPoisson q A hA N s u hs W, hsum.tsum_eq_add_tsum_ite 0]
  simp only [weightedArcMainTerm, Pi.zero_apply, hzero, Finset.prod_const_one, one_mul]
  ring

theorem weightedArcTerm_nonzero_error_le (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i)
    {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (N : ℤ) (s u : ℝ), 0 < s →
      (q : ℝ) ^ 2 * (s ^ 2 + 4 * u ^ 2) ≤ K * s →
      ∀ (W : (ZMod q)ˣ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ m ≠ 0, ‖weightedArcDual q A N W m‖ ≤ B) →
      ‖weightedArcTerm q A N s u W - weightedArcMainTerm q A N s u W‖ ≤
        C * B / ((q : ℝ) ^ 2 * s) := by
  classical
  obtain ⟨C, hC, hE⟩ := gaussianWeighted_nonzero_norm_le A hA hK
  refine ⟨(1 + ‖diagonalGaussianFactor A‖) * C, by positivity, ?_⟩
  intro q _ N s u hs hsize W B hB hW
  have hnorm : ‖((q : ℂ) ^ 4)⁻¹ * diagonalGaussianFactor A * circleCharacter (-N) u‖ =
      ((q : ℝ) ^ 4)⁻¹ * ‖diagonalGaussianFactor A‖ := by
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_circleCharacter, mul_one]
  rw [weightedArcTerm_sub_main q A hA N s u hs W, norm_mul, hnorm]
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  calc
    _ ≤ ((q : ℝ) ^ 4)⁻¹ * ‖diagonalGaussianFactor A‖ * (C * (q : ℝ) ^ 2 * B / s) :=
      mul_le_mul_of_nonneg_left (hE q s u hs hsize (weightedArcDual q A N W) B hB hW) (by positivity)
    _ ≤ ((q : ℝ) ^ 4)⁻¹ * (1 + ‖diagonalGaussianFactor A‖) * (C * (q : ℝ) ^ 2 * B / s) := by
      have hd : ‖diagonalGaussianFactor A‖ ≤ 1 + ‖diagonalGaussianFactor A‖ := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    _ = _ := by
      field_simp [hqR.ne', hs.ne']

theorem weightedArcTerm_integrated_nonzero_error_le (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q N : ℕ) [NeZero q], 0 < N → q ≤ N.sqrt →
      let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
      ∀ (u : ℝ → ℝ) (W : ℝ → (ZMod q)ˣ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ t ∈ Set.Ioc 0 U, |u t| ≤ U) →
      (∀ t ∈ Set.Ioc 0 U, ∀ m ≠ 0, ‖weightedArcDual q A N (W t) m‖ ≤ B) →
      ‖∫ t in (0 : ℝ)..U, weightedArcTerm q A N (2 / (N : ℝ)) (u t) (W t) -
        weightedArcMainTerm q A N (2 / (N : ℝ)) (u t) (W t)‖ ≤
        (C * B / ((q : ℝ) ^ 2 * (2 / (N : ℝ)))) * U := by
  obtain ⟨C, hC, hE⟩ := weightedArcTerm_nonzero_error_le A hA (by norm_num : (0 : ℝ) < 4)
  refine ⟨C, hC, ?_⟩
  intro q N _ hN hqN
  dsimp only
  let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
  intro u W B hB hu hW
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := U) (C := C * B / ((q : ℝ) ^ 2 * (2 / (N : ℝ))))
    (f := fun t => weightedArcTerm q A (N : ℤ) (2 / (N : ℝ)) (u t) (W t) -
      weightedArcMainTerm q A (N : ℤ) (2 / (N : ℝ)) (u t) (W t)) (by
    intro t ht
    rw [Set.uIoc_of_le hU] at ht
    exact hE q N (2 / (N : ℝ)) (u t) (by positivity)
      (gaussianArc_farey_scale hN (NeZero.pos q) hqN (hu t ht)) (W t) B hB (hW t ht))
  simpa only [sub_zero, abs_of_nonneg hU] using hbound


def fareyLeftArcRadius (Q q : ℕ) [NeZero q] (h : (ZMod q)ˣ) : ℝ :=
  fareyWidth Q q ((h : ZMod q)⁻¹)

def fareyRightArcRadius (Q q : ℕ) [NeZero q] (h : (ZMod q)ˣ) : ℝ :=
  fareyWidth Q q (-(h : ZMod q)⁻¹)

set_option maxHeartbeats 1000000 in
theorem integral_thetaIntegrand_farey_sides {Q : ℕ} (hQ : 1 ≤ Q) (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℤ) {s : ℝ} (hs : 0 < s) :
    (∫ t in (0 : ℝ)..1, thetaProduct A s t * circleCharacter (-N) t) =
      ∑ q ∈ Finset.range Q,
        ((∫ t in (0 : ℝ)..(1 / ((q + 1 : ℝ) * (Q + 1))),
          weightedArcTerm (q + 1) A N s (-t) (weightedArcCutoff (fareyLeftArcRadius Q (q + 1)) t)) +
        (∫ t in (0 : ℝ)..(1 / ((q + 1 : ℝ) * (Q + 1))),
          weightedArcTerm (q + 1) A N s t (weightedArcCutoff (fareyRightArcRadius Q (q + 1)) t))) := by
  classical
  let f (t : ℝ) := thetaProduct A s t * circleCharacter (-N) t
  have hf : Continuous f := continuous_thetaIntegrand A hA s hs N
  have hp : Function.Periodic f 1 := thetaIntegrand_periodic A hA s hs N
  let arc (q a : ℕ) :=
    ∫ u in -(fareyWidth Q q ((a : ZMod q)⁻¹))..fareyWidth Q q (-(a : ZMod q)⁻¹),
      f ((a : ℝ) / q + u)
  calc
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), arc q a :=
      integral_eq_sum_farey_arcs hQ hf hp
    _ = ∑ q ∈ Finset.range Q, ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime (q + 1)),
          arc (q + 1) a := by
      symm
      refine Finset.sum_bij (fun q _ => q + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq
        simp only [Finset.mem_range, Finset.mem_Icc] at hq ⊢
        omega
      · intro q _ r _ hqr
        omega
      · intro q hq
        simp only [Finset.mem_Icc] at hq
        refine ⟨q - 1, Finset.mem_range.mpr (by omega), by omega⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrQ : r + 1 ≤ Q := by have := Finset.mem_range.mp hr; omega
      let q := r + 1
      have hqQ : q ≤ Q := hrQ
      let _ : NeZero q := ⟨by dsimp [q]; omega⟩
      rw [farey_sum_reduced_eq_units]
      let fArc (h : (ZMod q)ˣ) (t : ℝ) := f (((h : ZMod q).val : ℝ) / q + t)
      have hfArc (h : (ZMod q)ˣ) : Continuous (fArc h) :=
        hf.comp (continuous_const.add continuous_id)
      have hsplit (h : (ZMod q)ˣ) :
          arc q (h : ZMod q).val =
            (∫ t in (0 : ℝ)..fareyLeftArcRadius Q q h, fArc h (-t)) +
            (∫ t in (0 : ℝ)..fareyRightArcRadius Q q h, fArc h t) := by
        unfold arc
        rw [ZMod.natCast_zmod_val]
        have hneg : (∫ t in (0 : ℝ)..fareyLeftArcRadius Q q h, fArc h (-t)) =
            ∫ t in -(fareyLeftArcRadius Q q h)..(0 : ℝ), fArc h t := by
          rw [intervalIntegral.integral_comp_neg, neg_zero]
        rw [hneg, intervalIntegral.integral_add_adjacent_intervals
          ((hfArc h).intervalIntegrable ..) ((hfArc h).intervalIntegrable ..)]
        rfl
      change (∑ h : (ZMod q)ˣ, arc q (h : ZMod q).val) = _
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hleft := sum_integral_farey_cutoff hqQ (Finset.univ : Finset (ZMod q)ˣ)
        (fun h => (h : ZMod q)⁻¹) (fun h t => fArc h (-t))
        (fun h _ => (hfArc h).comp continuous_neg)
      have hright := sum_integral_farey_cutoff hqQ (Finset.univ : Finset (ZMod q)ˣ)
        (fun h => -(h : ZMod q)⁻¹) fArc (fun h _ => hfArc h)
      simp only [weightedArcTerm, weightedArcCutoff, ite_mul, one_mul, zero_mul]
      simp only [fareyLeftArcRadius, fareyRightArcRadius]
      rw [hleft, hright]
      simp only [fArc, f, q, Nat.cast_add, Nat.cast_one]

def twoSidedFareyCutoff (Q q : ℕ) [NeZero q] (t : ℝ) (h : (ZMod q)ˣ) : ℂ :=
  if 0 ≤ t then weightedArcCutoff (fareyRightArcRadius Q q) t h
  else weightedArcCutoff (fareyLeftArcRadius Q q) (-t) h

theorem twoSidedFareyCutoff_of_nonneg (Q q : ℕ) [NeZero q] {t : ℝ} (ht : 0 ≤ t) :
    twoSidedFareyCutoff Q q t = weightedArcCutoff (fareyRightArcRadius Q q) t := by
  funext h
  simp [twoSidedFareyCutoff, ht]

theorem twoSidedFareyCutoff_neg_of_nonneg (Q q : ℕ) [NeZero q] {t : ℝ} (ht : 0 ≤ t) :
    twoSidedFareyCutoff Q q (-t) = weightedArcCutoff (fareyLeftArcRadius Q q) t := by
  by_cases hz : t = 0
  · subst t
    funext h
    have hl : 0 ≤ fareyLeftArcRadius Q q h := by unfold fareyLeftArcRadius fareyWidth; positivity
    have hr : 0 ≤ fareyRightArcRadius Q q h := by unfold fareyRightArcRadius fareyWidth; positivity
    simp [twoSidedFareyCutoff, weightedArcCutoff, hl, hr]
  · have htpos : 0 < t := lt_of_le_of_ne ht (fun h => hz h.symm)
    have htneg : ¬ (0 : ℝ) ≤ -t := by linarith
    funext h
    simp [twoSidedFareyCutoff, htneg]

theorem intervalIntegral_twoSidedFareyCutoff (Q q : ℕ) [NeZero q]
    (F : ℝ → ((ZMod q)ˣ → ℂ) → ℂ) {U : ℝ} (hU : 0 ≤ U)
    (hl : IntervalIntegrable (fun t => F (-t) (weightedArcCutoff (fareyLeftArcRadius Q q) t))
      volume 0 U)
    (hr : IntervalIntegrable (fun t => F t (weightedArcCutoff (fareyRightArcRadius Q q) t))
      volume 0 U) :
    IntervalIntegrable (fun t => F t (twoSidedFareyCutoff Q q t)) volume (-U) U ∧
      ((∫ t in (0 : ℝ)..U, F (-t) (weightedArcCutoff (fareyLeftArcRadius Q q) t)) +
        (∫ t in (0 : ℝ)..U, F t (weightedArcCutoff (fareyRightArcRadius Q q) t))) =
      ∫ t in (-U)..U, F t (twoSidedFareyCutoff Q q t) := by
  let FL (t : ℝ) := F (-t) (weightedArcCutoff (fareyLeftArcRadius Q q) t)
  let FR (t : ℝ) := F t (weightedArcCutoff (fareyRightArcRadius Q q) t)
  let fullSum (t : ℝ) := F t (twoSidedFareyCutoff Q q t)
  have hL : Set.EqOn FL (fun t => fullSum (-t)) (Set.uIcc 0 U) := by
    intro t ht
    rw [Set.uIcc_of_le hU] at ht
    dsimp only [FL, fullSum]
    rw [twoSidedFareyCutoff_neg_of_nonneg Q q ht.1]
  have hR : Set.EqOn FR fullSum (Set.uIcc 0 U) := by
    intro t ht
    rw [Set.uIcc_of_le hU] at ht
    dsimp only [FR, fullSum]
    rw [twoSidedFareyCutoff_of_nonneg Q q ht.1]
  have hflpos := hl.congr (hL.mono Set.uIoc_subset_uIcc)
  have hfl : IntervalIntegrable fullSum volume (-U) 0 := by
    apply (IntervalIntegrable.iff_comp_neg (by finiteness)).mpr
    simpa only [neg_neg, neg_zero] using hflpos.symm
  have hfr : IntervalIntegrable fullSum volume 0 U :=
    hr.congr (hR.mono Set.uIoc_subset_uIcc)
  refine ⟨hfl.trans hfr, ?_⟩
  change (∫ t in (0 : ℝ)..U, FL t) + (∫ t in (0 : ℝ)..U, FR t) = ∫ t in (-U)..U, fullSum t
  rw [intervalIntegral.integral_congr hL, intervalIntegral.integral_congr hR,
    intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_add_adjacent_intervals hfl hfr]

theorem integral_thetaIntegrand_farey_two_sided {Q : ℕ} (hQ : 1 ≤ Q) (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℤ) {s : ℝ} (hs : 0 < s) :
    (∫ t in (0 : ℝ)..1, thetaProduct A s t * circleCharacter (-N) t) =
      ∑ q ∈ Finset.range Q,
        ∫ t in -(1 / ((q + 1 : ℝ) * (Q + 1)))..(1 / ((q + 1 : ℝ) * (Q + 1))),
          weightedArcTerm (q + 1) A N s t (twoSidedFareyCutoff Q (q + 1) t) := by
  rw [integral_thetaIntegrand_farey_sides hQ A hA N hs]
  apply Finset.sum_congr rfl
  intro q _
  let U : ℝ := 1 / ((q + 1 : ℝ) * (Q + 1))
  have hl := intervalIntegrable_weightedArcTerm_cutoff (q + 1) A hA N hs
    (fun t => -t) continuous_neg (fareyLeftArcRadius Q (q + 1)) 0 U
  have hr := intervalIntegrable_weightedArcTerm_cutoff (q + 1) A hA N hs
    (fun t => t) continuous_id (fareyRightArcRadius Q (q + 1)) 0 U
  exact (intervalIntegral_twoSidedFareyCutoff Q (q + 1) (weightedArcTerm (q + 1) A N s)
    (by dsimp only [U]; positivity) hl hr).2

theorem weightedArcTerm_two_sided_nonzero_error_le (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q N : ℕ) [NeZero q], 0 < N → q ≤ N.sqrt →
      let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
      ∀ B : ℝ, 0 ≤ B →
      (∀ t ∈ Set.Ioc 0 U, ∀ m ≠ 0,
        ‖weightedArcDual q A N (weightedArcCutoff (fareyLeftArcRadius N.sqrt q) t) m‖ ≤ B) →
      (∀ t ∈ Set.Ioc 0 U, ∀ m ≠ 0,
        ‖weightedArcDual q A N (weightedArcCutoff (fareyRightArcRadius N.sqrt q) t) m‖ ≤ B) →
      ‖∫ t in (-U)..U, weightedArcTerm q A N (2 / (N : ℝ)) t (twoSidedFareyCutoff N.sqrt q t) -
        weightedArcMainTerm q A N (2 / (N : ℝ)) t (twoSidedFareyCutoff N.sqrt q t)‖ ≤
        (C * B / ((q : ℝ) ^ 2 * (2 / (N : ℝ)))) * U := by
  obtain ⟨C, hC, hBound⟩ := weightedArcTerm_integrated_nonzero_error_le A hA
  refine ⟨2 * C, by positivity, ?_⟩
  intro q N _ hN hqN
  dsimp only
  intro B hB hLeft hRight
  let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
  let s : ℝ := 2 / (N : ℝ)
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have hLeftBound := hBound q N hN hqN (fun t => -t)
    (weightedArcCutoff (fareyLeftArcRadius N.sqrt q)) B hB
    (fun t ht => by rw [abs_neg, abs_of_nonneg ht.1.le]; exact ht.2) hLeft
  have hRightBound := hBound q N hN hqN (fun t => t)
    (weightedArcCutoff (fareyRightArcRadius N.sqrt q)) B hB
    (fun t ht => by rw [abs_of_nonneg ht.1.le]; exact ht.2) hRight
  let F (t : ℝ) (W : (ZMod q)ˣ → ℂ) :=
    weightedArcTerm q A N s t W - weightedArcMainTerm q A N s t W
  have hLI : IntervalIntegrable (fun t => F (-t) (weightedArcCutoff (fareyLeftArcRadius N.sqrt q) t))
      volume 0 U :=
    (intervalIntegrable_weightedArcTerm_cutoff q A hA N hs (fun t => -t) continuous_neg
      (fareyLeftArcRadius N.sqrt q) 0 U).sub
      (intervalIntegrable_weightedArcMainTerm_cutoff q A N hs (fun t => -t) continuous_neg
        (fareyLeftArcRadius N.sqrt q) 0 U)
  have hRI : IntervalIntegrable (fun t => F t (weightedArcCutoff (fareyRightArcRadius N.sqrt q) t))
      volume 0 U :=
    (intervalIntegrable_weightedArcTerm_cutoff q A hA N hs (fun t => t) continuous_id
      (fareyRightArcRadius N.sqrt q) 0 U).sub
      (intervalIntegrable_weightedArcMainTerm_cutoff q A N hs (fun t => t) continuous_id
        (fareyRightArcRadius N.sqrt q) 0 U)
  change ‖∫ t in (-U)..U, F t (twoSidedFareyCutoff N.sqrt q t)‖ ≤
    (2 * C * B / ((q : ℝ) ^ 2 * s)) * U
  rw [← (intervalIntegral_twoSidedFareyCutoff N.sqrt q F hU hLI hRI).2]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (C * B / ((q : ℝ) ^ 2 * s)) * U + (C * B / ((q : ℝ) ^ 2 * s)) * U := by
      linarith only [hLeftBound, hRightBound]
    _ = _ := by ring


def archimedeanArcWeight (A : Fin 4 → ℕ) (N q : ℕ) : ℝ :=
  let g := fareyGoodPart (2 * ∏ i, A i).primeFactors q
  (3 + 2 * Real.log q) * (g.divisors.card : ℝ) *
    (Real.sqrt (g.gcd N) / Real.sqrt g)

def archimedeanGaussBound (A : Fin 4 → ℕ) (N q : ℕ) : ℝ :=
  (q : ℝ) ^ 3 * (∏ i, Real.sqrt (2 * (A i : ℝ))) * archimedeanArcWeight A N q

theorem archimedeanArcWeight_nonneg (A : Fin 4 → ℕ) (N q : ℕ) [NeZero q] :
    0 ≤ archimedeanArcWeight A N q := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
  dsimp only [archimedeanArcWeight]
  positivity

theorem archimedeanGaussBound_nonneg (A : Fin 4 → ℕ) (N q : ℕ) [NeZero q] :
    0 ≤ archimedeanGaussBound A N q := by
  have hW := archimedeanArcWeight_nonneg A N q
  dsimp only [archimedeanGaussBound]
  positivity

private theorem weightedArcDual_farey_bound (Q q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℕ) {t : ℝ} (ht : 0 < t) (m : Fin 4 → ℤ)
    (e : (ZMod q)ˣ) (radius : (ZMod q)ˣ → ℝ)
    (hrad : ∀ h, radius h = fareyWidth Q q ((e : ZMod q) * ↑(h⁻¹))) :
    ‖weightedArcDual q A N (weightedArcCutoff radius t) m‖ ≤
      archimedeanGaussBound A N q := by
  have h := farey_four_gauss_weil_modulus (Q := Q) (q := q)
    A hA (fun i => (m i : ZMod q)) (-(N : ℤ)) e ht
  have he : weightedArcDual q A N (weightedArcCutoff radius t) m =
      ∑ u : (ZMod q)ˣ, if t ≤ fareyWidth Q q ((e : ZMod q) * ↑(u⁻¹)) then
        ZMod.stdAddChar (((-(N : ℤ) : ℤ) : ZMod q) * (u : ZMod q)) *
          ∏ i, quadraticGauss ((u : ZMod q) * (A i : ZMod q)) (m i : ZMod q) else 0 := by
    unfold weightedArcDual
    apply Finset.sum_congr rfl
    intro u _
    rw [← hrad u]
    simp only [weightedArcCutoff, ite_mul, one_mul, zero_mul, arcDualCoefficient, Int.cast_neg]
  rw [he]
  simpa only [archimedeanGaussBound, archimedeanArcWeight, Int.natAbs_neg, Int.natAbs_natCast] using h

theorem weightedArcDual_left_bound (Q q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℕ) {t : ℝ} (ht : 0 < t) (m : Fin 4 → ℤ) :
    ‖weightedArcDual q A N (weightedArcCutoff (fareyLeftArcRadius Q q) t) m‖ ≤
      archimedeanGaussBound A N q := by
  apply weightedArcDual_farey_bound Q q A hA N ht m 1
  intro h
  simp only [fareyLeftArcRadius, Units.val_one, one_mul, ZMod.inv_coe_unit]

theorem weightedArcDual_right_bound (Q q : ℕ) [NeZero q] (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℕ) {t : ℝ} (ht : 0 < t) (m : Fin 4 → ℤ) :
    ‖weightedArcDual q A N (weightedArcCutoff (fareyRightArcRadius Q q) t) m‖ ≤
      archimedeanGaussBound A N q := by
  apply weightedArcDual_farey_bound Q q A hA N ht m (-1)
  intro h
  simp only [fareyRightArcRadius, Units.coe_neg_one, neg_one_mul, ZMod.inv_coe_unit]

theorem weightedArcDual_one_bound (Q q : ℕ) [NeZero q] (hqQ : q ≤ Q) (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℕ) (m : Fin 4 → ℤ) :
    ‖weightedArcDual q A N (fun _ => 1) m‖ ≤ archimedeanGaussBound A N q := by
  let L : ℝ := 1 / (2 * (q : ℝ) * Q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (NeZero.pos q).trans_le hqQ
  have hL : 0 < L := by dsimp only [L]; positivity
  have he : weightedArcCutoff (fareyLeftArcRadius Q q) L = fun _ => 1 := by
    funext h
    have hw : L ≤ fareyLeftArcRadius Q q h := (farey_width_bounds hqQ ((h : ZMod q)⁻¹)).1
    simp [weightedArcCutoff, hw]
  simpa only [he] using weightedArcDual_left_bound Q q A hA N hL m

theorem weightedArcDual_twoSided_bound (Q q : ℕ) [NeZero q] (hqQ : q ≤ Q) (A : Fin 4 → ℕ)
    (hA : ∀ i, 0 < A i) (N : ℕ) (t : ℝ) (m : Fin 4 → ℤ) :
    ‖weightedArcDual q A N (twoSidedFareyCutoff Q q t) m‖ ≤ archimedeanGaussBound A N q := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hw := twoSidedFareyCutoff_neg_of_nonneg Q q (neg_nonneg.mpr ht.le)
    rw [neg_neg] at hw
    rw [hw]
    exact weightedArcDual_left_bound Q q A hA N (neg_pos.mpr ht) m
  · rw [twoSidedFareyCutoff_of_nonneg Q q le_rfl]
    have he : weightedArcCutoff (fareyRightArcRadius Q q) 0 = fun _ => 1 := by
      funext h
      have hw : 0 ≤ fareyRightArcRadius Q q h := by unfold fareyRightArcRadius fareyWidth; positivity
      simp [weightedArcCutoff, hw]
    rw [he]
    exact weightedArcDual_one_bound Q q hqQ A hA N m
  · rw [twoSidedFareyCutoff_of_nonneg Q q ht.le]
    exact weightedArcDual_right_bound Q q A hA N ht m

private theorem div_succ_natSqrt_le_realSqrt (N : ℕ) :
    (N : ℝ) / ((N.sqrt : ℝ) + 1) ≤ Real.sqrt (N : ℝ) := by
  have hQ : (0 : ℝ) < (N.sqrt : ℝ) + 1 := by positivity
  have hNs : (N : ℝ) ≤ ((N.sqrt : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' N).le
  have hS := (Real.sqrt_le_left hQ.le).mpr hNs
  apply (div_le_iff₀ hQ).2
  calc
    (N : ℝ) = Real.sqrt N * Real.sqrt N :=
      (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
    _ ≤ Real.sqrt N * ((N.sqrt : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)

theorem weightedArcTerm_modulus_nonzero_error_le (A : Fin 4 → ℕ) (hA : ∀ i, 0 < A i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q N : ℕ) [NeZero q], 0 < N → q ≤ N.sqrt →
      let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
      ‖∫ t in (-U)..U, weightedArcTerm q A N (2 / (N : ℝ)) t (twoSidedFareyCutoff N.sqrt q t) -
        weightedArcMainTerm q A N (2 / (N : ℝ)) t (twoSidedFareyCutoff N.sqrt q t)‖ ≤
        C * Real.sqrt N * archimedeanArcWeight A N q := by
  obtain ⟨C, hC, hE⟩ := weightedArcTerm_two_sided_nonzero_error_le A hA
  let P : ℝ := ∏ i, Real.sqrt (2 * (A i : ℝ))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  refine ⟨C * P / 2, by positivity, ?_⟩
  intro q N _ hN hqQ
  dsimp only
  let U : ℝ := 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))
  have hQ : (0 : ℝ) < (N.sqrt : ℝ) + 1 := by positivity
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hW : 0 ≤ archimedeanArcWeight A N q := archimedeanArcWeight_nonneg A N q
  have hB := hE q N hN hqQ (archimedeanGaussBound A N q) (archimedeanGaussBound_nonneg A N q)
    (fun t ht m _ => weightedArcDual_left_bound N.sqrt q A hA N ht.1 m)
    (fun t ht m _ => weightedArcDual_right_bound N.sqrt q A hA N ht.1 m)
  refine hB.trans ?_
  change (C * ((q : ℝ) ^ 3 * P * archimedeanArcWeight A N q) /
      ((q : ℝ) ^ 2 * (2 / (N : ℝ)))) * U ≤ _
  calc
    _ = C * P / 2 * ((N : ℝ) / ((N.sqrt : ℝ) + 1)) * archimedeanArcWeight A N q := by
      dsimp only [U]
      field_simp [hqR.ne', hNR.ne', hQ.ne']
    _ ≤ C * P / 2 * Real.sqrt N * archimedeanArcWeight A N q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_succ_natSqrt_le_realSqrt N)
        (by positivity)) hW


end

end KloostermanQuaternary

import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityEnergyIdentity.MellinInv
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel

/-!
Triangular frequency factorization with 65 binomial moments for the concentrated selector.
Adapts the Fubini and Mellin-inversion argument of
`Conjectures.Goldbach.AlpogeRouteRatiosSqrtZeroWindowTriangularFactorization`
to `x^64 * exp(84*(1-x)) * sinc(x)^2`, reusing `ConcentratedKernel84.fejer_integral`
and `ConcentratedKernel84.triangle_integral` from `AlpogeRouteRatiosSqrtConcentratedMellinKernel`.
-/

namespace ConcentratedParityEnergy

open Complex Real Set Filter MeasureTheory Metric Finset
open ConcentratedKernel
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
  (integrable_exp_neg_mul_abs)
open scoped BigOperators Topology Classical

noncomputable section

private lemma triangular_fourier_sinc_sq (r : ℝ) :
    ((selSinc r ^ 2 : ℝ) : ℂ) =
      ∫ θ : ℝ in Icc (-1 : ℝ) 1,
        ((1 - |θ| : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * ((r : ℂ) - 1)) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  set α : ℝ := Real.pi * (r - 1)
  have hcongr :
      (∫ θ in (-1 : ℝ)..1,
        ((1 - |θ| : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * ((r : ℂ) - 1))) =
      ∫ θ in (-1 : ℝ)..1,
        ((1 - |θ| : ℝ) : ℂ) * Complex.exp ((2 * (α : ℂ) * I) * (θ : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 2
    dsimp [α]
    push_cast
    ring
  rw [hcongr, selSinc_eq_sinc]
  change ((Real.sinc α ^ 2 : ℝ) : ℂ) = _
  by_cases hα : α = 0
  · rw [hα]
    simp only [Real.sinc_zero, one_pow, Complex.ofReal_one, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_ofReal, ConcentratedKernel84.triangle_integral, Complex.ofReal_one]
  · have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have ha : 2 * (α : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hαC) Complex.I_ne_zero
    rw [ConcentratedKernel84.fejer_integral (2 * (α : ℂ) * I) ha]
    have hcos : Complex.exp (2 * (α : ℂ) * I) + Complex.exp (-(2 * (α : ℂ) * I)) =
        2 * Complex.cos (2 * (α : ℂ)) := by
      rw [show -(2 * (α : ℂ) * I) = -(2 * (α : ℂ)) * I by ring]
      exact (Complex.two_cos (2 * (α : ℂ))).symm
    rw [hcos, Complex.cos_two_mul_eq_one_sub, Real.sinc_of_ne_zero hα,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sin,
      mul_pow (2 * (α : ℂ)) I, Complex.I_sq]
    field_simp [hαC]
    ring

set_option maxRecDepth 6500 in
private lemma selW_add_eq_triangular_sum (x z : ℝ) :
    selW (x + z) =
      (Real.exp 84 : ℂ) *
        ∫ θ : ℝ in Icc (-1 : ℝ) 1,
          ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
            (∑ j ∈ Finset.range 65,
              ((Nat.choose 64 j : ℝ) : ℂ) * ((x ^ j : ℝ) : ℂ) * ((z ^ (64 - j) : ℝ) : ℂ)) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (z : ℂ)) := by
  unfold selW
  rw [Complex.ofReal_mul, Complex.ofReal_mul, triangular_fourier_sinc_sq (x + z)]
  have hpow : (((x + z) ^ 64 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range 65,
        ((Nat.choose 64 j : ℝ) : ℂ) * ((x ^ j : ℝ) : ℂ) * ((z ^ (64 - j) : ℝ) : ℂ) := by
    rw [add_pow x z 64, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hexp : ((Real.exp (84 * (1 - (x + z))) : ℝ) : ℂ) =
      (Real.exp 84 : ℂ) * Complex.exp (-84 * (x : ℂ) + -84 * (z : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hpow, hexp]
  set P : ℂ := ∑ j ∈ Finset.range 65,
    ((Nat.choose 64 j : ℝ) : ℂ) * ((x ^ j : ℝ) : ℂ) * ((z ^ (64 - j) : ℝ) : ℂ)
  set Iθ : ℂ := ∫ θ : ℝ in Icc (-1 : ℝ) 1,
    ((1 - |θ| : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * (((x + z : ℝ) : ℂ) - 1))
  calc
    P * ((Real.exp 84 : ℂ) * Complex.exp (-84 * (x : ℂ) + -84 * (z : ℂ))) * Iθ
        = (Real.exp 84 : ℂ) * ((P * Complex.exp (-84 * (x : ℂ) + -84 * (z : ℂ))) * Iθ) := by ring
    _ = (Real.exp 84 : ℂ) * ∫ θ : ℝ in Icc (-1 : ℝ) 1,
          ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) * P *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (z : ℂ)) := by
          congr 1
          dsimp [Iθ]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
          have hmul :
              Complex.exp (-84 * (x : ℂ) + -84 * (z : ℂ)) *
                Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * (((x + z : ℝ) : ℂ) - 1)) =
              Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
                Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)) *
                Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (z : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc
            P * Complex.exp (-84 * (x : ℂ) + -84 * (z : ℂ)) *
                (((1 - |θ| : ℝ) : ℂ) *
                  Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * (((x + z : ℝ) : ℂ) - 1)))
                = ((1 - |θ| : ℝ) : ℂ) * P *
                    (Complex.exp (-84 * (x : ℂ) + -84 * (z : ℂ)) *
                      Complex.exp (2 * (Real.pi : ℂ) * (θ : ℂ) * I * (((x + z : ℝ) : ℂ) - 1))) := by
                    ring
            _ = ((1 - |θ| : ℝ) : ℂ) * P *
                  (Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
                    Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)) *
                    Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (z : ℂ))) := by
                  rw [hmul]
            _ = _ := by ring

private def dampBound : ℝ := (Nat.factorial 66 : ℝ)

private lemma dampBound_pos : 0 < dampBound := by
  unfold dampBound
  exact_mod_cast Nat.factorial_pos 66

private lemma one_le_dampBound : (1 : ℝ) ≤ dampBound := by
  unfold dampBound
  exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos 66)

set_option maxRecDepth 6500 in
private lemma rpow_mul_exp_neg_84_le {x η : ℝ} {j : ℕ}
    (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hj : j ≤ 64) :
    x ^ (1 + η + (j : ℝ)) * Real.exp (-84 * x) ≤ dampBound := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ^ (1 + η + (j : ℝ)) ≤ 1 := Real.rpow_le_one hx.le hx1 (by positivity)
    have h2 : Real.exp (-84 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      x ^ (1 + η + (j : ℝ)) * Real.exp (-84 * x) ≤ 1 * 1 :=
        mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ dampBound := one_le_dampBound
  · have hjR : (j : ℝ) ≤ 64 := by exact_mod_cast hj
    have h1 : x ^ (1 + η + (j : ℝ)) ≤ x ^ (66 : ℕ) := by
      calc
        x ^ (1 + η + (j : ℝ)) ≤ x ^ ((66 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by push_cast; linarith)
        _ = x ^ (66 : ℕ) := Real.rpow_natCast x 66
    have hsum := Real.sum_le_exp_of_nonneg hx.le 67
    have hmem : 66 ∈ Finset.range 67 := Finset.mem_range.mpr (by omega)
    have hterm : x ^ 66 / dampBound ≤ Real.exp x := by
      unfold dampBound
      exact (Finset.single_le_sum (f := fun k : ℕ => x ^ k / (k.factorial : ℝ))
        (fun k _ => div_nonneg (pow_nonneg hx.le k) (Nat.cast_nonneg _)) hmem).trans hsum
    have hexp : Real.exp x ≤ Real.exp (84 * x) := Real.exp_le_exp.mpr (by linarith)
    have h2 : x ^ 66 ≤ dampBound * Real.exp (84 * x) := by
      have h' := (div_le_iff₀ dampBound_pos).mp (hterm.trans hexp)
      linarith
    have hinv : Real.exp (84 * x) * Real.exp (-84 * x) = 1 := by
      rw [← Real.exp_add]
      have hz : 84 * x + -84 * x = 0 := by ring
      rw [hz, Real.exp_zero]
    calc
      x ^ (1 + η + (j : ℝ)) * Real.exp (-84 * x) ≤ x ^ 66 * Real.exp (-84 * x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ (dampBound * Real.exp (84 * x)) * Real.exp (-84 * x) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = dampBound * (Real.exp (84 * x) * Real.exp (-84 * x)) := by ring
      _ = dampBound := by rw [hinv, mul_one]

private lemma norm_exp_neg_mul_I (r : ℝ) : ‖Complex.exp (-((r : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma norm_exp_mul_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma fourier_laplace_continuous_and_bound
    {B T : ℝ → ℂ} (hB : IntegrableOn B (Ioi (0 : ℝ)))
    (hT : ∀ y : ℝ, T y = ∫ u in Ioi (0 : ℝ), Complex.exp (-(((y * u : ℝ) : ℂ) * I)) * B u) :
    Continuous T ∧ ∀ y : ℝ, ‖T y‖ ≤ ∫ u in Ioi (0 : ℝ), ‖B u‖ := by
  have hcont : Continuous T := by
    have hfun : T = fun y => ∫ u in Ioi (0 : ℝ), Complex.exp (-(((y * u : ℝ) : ℂ) * I)) * B u :=
      funext hT
    rw [hfun]
    refine MeasureTheory.continuous_of_dominated
      (F := fun y u => Complex.exp (-(((y * u : ℝ) : ℂ) * I)) * B u)
      (bound := fun u => ‖B u‖) ?_ ?_ hB.norm ?_
    · intro y
      have hm : Measurable (fun u : ℝ => Complex.exp (-(((y * u : ℝ) : ℂ) * I))) := by fun_prop
      exact hm.aestronglyMeasurable.mul hB.aestronglyMeasurable
    · intro y
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul, norm_exp_neg_mul_I, one_mul]
    · refine Eventually.of_forall fun u => ?_
      fun_prop
  have hbd : ∀ y : ℝ, ‖T y‖ ≤ ∫ u in Ioi (0 : ℝ), ‖B u‖ := by
    intro y
    rw [hT y]
    refine norm_integral_le_of_norm_le hB.norm ?_
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_exp_neg_mul_I, one_mul]
  exact ⟨hcont, hbd⟩

private lemma exp_factor_norm_le {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {j : ℕ} (hj : j ≤ 64) (θ u : ℝ) :
    let x := Real.exp u / (N : ℝ)
    ‖((x ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ))‖ ≤ dampBound := by
  intro x
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx : 0 < x := div_pos (Real.exp_pos u) hN0
  have hre : ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)).re = -84 * x := by
    simp [Complex.mul_re, Complex.add_re]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    Complex.norm_exp, hre]
  exact rpow_mul_exp_neg_84_le hx hη0 hη1 hj

private lemma Jfn_continuous {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {j : ℕ} (hj : j ≤ 64) {B : ℝ → ℂ} (hB : IntegrableOn B (Ioi (0 : ℝ))) :
    Continuous (fun θ : ℝ =>
      ∫ u : ℝ in Ioi (0 : ℝ),
        let x := Real.exp u / (N : ℝ)
        B u * ((x ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ))) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine MeasureTheory.continuous_of_dominated
    (F := fun (θ : ℝ) (u : ℝ) =>
      let x := Real.exp u / (N : ℝ)
      B u * ((x ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ)))
    (bound := fun u => dampBound * ‖B u‖) ?_ ?_ (hB.norm.const_mul dampBound) ?_
  · intro θ
    have hcont_k : Continuous (fun u : ℝ =>
        (((Real.exp u / (N : ℝ)) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) := by
      have h1 : Continuous (fun u : ℝ => (Real.exp u / (N : ℝ)) ^ (1 + η + (j : ℝ))) :=
        Continuous.rpow_const (by fun_prop) fun u => Or.inl (div_pos (Real.exp_pos u) hN0).ne'
      exact (Complex.continuous_ofReal.comp h1).mul (by fun_prop)
    have heq : (fun u : ℝ =>
        B u * (((Real.exp u / (N : ℝ)) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) =
        fun u => B u * ((((Real.exp u / (N : ℝ)) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) := by
      funext u; ring
    rw [heq]
    exact hB.aestronglyMeasurable.mul hcont_k.aestronglyMeasurable
  · intro θ
    refine Eventually.of_forall fun u => ?_
    dsimp only
    rw [mul_assoc, norm_mul]
    calc
      ‖B u‖ * ‖(((Real.exp u / (N : ℝ)) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))‖
          ≤ ‖B u‖ * dampBound :=
            mul_le_mul_of_nonneg_left (exp_factor_norm_le hN hη0 hη1 hj θ u) (norm_nonneg _)
      _ = dampBound * ‖B u‖ := mul_comm _ _
  · refine Eventually.of_forall fun u => ?_
    fun_prop

private lemma phase_mellin_split {N : ℕ} (hN : 2 ≤ N) (σ u y : ℝ) :
    let x := Real.exp u / (N : ℝ)
    Complex.exp ((((Real.log (N : ℝ) * y : ℝ) : ℂ)) * I) *
      Complex.exp (-(((y * u : ℝ) : ℂ) * I)) =
    ((x ^ σ : ℝ) : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) := by
  intro x
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx : 0 < x := div_pos (Real.exp_pos u) hN0
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hlog : Real.log x = u - Real.log (N : ℝ) := by
    dsimp [x]
    rw [Real.log_div (Real.exp_pos u).ne' hN0.ne', Real.log_exp]
  rw [Complex.ofReal_cpow hx.le, Complex.cpow_def_of_ne_zero hxC,
    Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.ofReal_log hx.le, hlog]
  congr 1
  push_cast
  ring

private lemma continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma integral_prod_mul_complex {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {f g : ℝ → ℂ} (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ q : ℝ × ℝ, f q.1 * g q.2 ∂(μ.prod ν)) = (∫ u, f u ∂μ) * (∫ v, g v ∂ν) := by
  rw [MeasureTheory.integral_prod (fun q : ℝ × ℝ => f q.1 * g q.2) (hf.mul_prod hg)]
  simp_rw [integral_const_mul]
  exact integral_mul_const _ _

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2000000 in
theorem analytic_triangular_factorization
    {B₁ B₂ T₁ T₂ : ℝ → ℂ} {N : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hB₁ : IntegrableOn B₁ (Ioi (0 : ℝ)))
    (hB₂ : IntegrableOn B₂ (Ioi (0 : ℝ)))
    (hT₁ : ∀ y : ℝ, T₁ y = ∫ u in Ioi (0 : ℝ), Complex.exp (-(((y * u : ℝ) : ℂ) * I)) * B₁ u)
    (hT₂ : ∀ y : ℝ, T₂ y = ∫ v in Ioi (0 : ℝ), Complex.exp (-(((y * v : ℝ) : ℂ) * I)) * B₂ v) :
    let pt := fun (y : ℝ) => ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I
    let Jfn := fun (B : ℝ → ℂ) (j : ℕ) (θ : ℝ) =>
      ∫ u : ℝ in Ioi (0 : ℝ),
        let x := Real.exp u / (N : ℝ)
        B u * ((x ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (x : ℂ))
    let F := fun p : ℝ × ℝ =>
      Wfn (pt p.1) (pt p.2) *
        Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I) *
        T₁ p.1 * T₂ p.2
    let A := fun θ : ℝ =>
      ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
        ∑ j ∈ Finset.range 65,
          ((Nat.choose 64 j : ℝ) : ℂ) * Jfn B₁ j θ * Jfn B₂ (64 - j) θ
    Integrable F ∧
    IntegrableOn A (Icc (-1 : ℝ) 1) ∧
    (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
      (Real.exp 84 : ℂ) * (∫ θ : ℝ in Icc (-1 : ℝ) 1, A θ) := by
  intro pt Jfn F A
  set σ : ℝ := 1 / 2 + η
  have hσ0 : 1 / 2 ≤ σ := by dsimp [σ]; linarith
  have hσ1 : σ ≤ 3 / 2 := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hη_le1 : η ≤ 1 := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hT₁_cont, hT₁_bd⟩ := fourier_laplace_continuous_and_bound hB₁ hT₁
  obtain ⟨hT₂_cont, hT₂_bd⟩ := fourier_laplace_continuous_and_bound hB₂ hT₂
  set C₁ : ℝ := ∫ u in Ioi (0 : ℝ), ‖B₁ u‖
  set C₂ : ℝ := ∫ v in Ioi (0 : ℝ), ‖B₂ v‖
  have hC₁ : 0 ≤ C₁ := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  have hC₂ : 0 ≤ C₂ := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  have hexp_int : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) :=
    (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
      (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2))
  -- Part 1: Integrable F
  have hF_cont : Continuous F := by
    have hW : Continuous (fun p : ℝ × ℝ => Wfn (pt p.1) (pt p.2)) :=
      Wfn_continuous_on_lines hσ_pos hσ_pos
    have hex : Continuous (fun p : ℝ × ℝ =>
        Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I)) := by fun_prop
    exact ((hW.mul hex).mul (hT₁_cont.comp continuous_fst)).mul (hT₂_cont.comp continuous_snd)
  have hF_int : Integrable F := by
    refine (hexp_int.const_mul (WConst * C₁ * C₂)).mono' hF_cont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_mul_I, mul_one]
    have hW := decay_proof.bound (s := pt p.1) (t := pt p.2)
      (by simp [pt]; linarith) (by simp [pt]; linarith)
      (by simp [pt]; linarith) (by simp [pt]; linarith)
    simp only [pt, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hW
    have hWnn : 0 ≤ WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|) := by
      have := WConst_pos.le
      positivity
    calc
      ‖Wfn (pt p.1) (pt p.2)‖ * ‖T₁ p.1‖ * ‖T₂ p.2‖
          ≤ (WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) * C₁ * C₂ := by
            have h12 : ‖Wfn (pt p.1) (pt p.2)‖ * ‖T₁ p.1‖ ≤
                (WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) * C₁ :=
              mul_le_mul hW (hT₁_bd p.1) (norm_nonneg _) hWnn
            exact mul_le_mul h12 (hT₂_bd p.2) (norm_nonneg _) (mul_nonneg hWnn hC₁)
      _ = WConst * C₁ * C₂ * (Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) := by ring
  -- Part 2: IntegrableOn A (Icc (-1) 1)
  have hA_cont : Continuous A := by
    dsimp [A]
    have h1 : Continuous (fun θ : ℝ => ((1 - |θ| : ℝ) : ℂ)) := by fun_prop
    have h2 : Continuous (fun θ : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I))) := by fun_prop
    have hsum_cont : Continuous (fun θ : ℝ =>
        ∑ j ∈ Finset.range 65,
          ((Nat.choose 64 j : ℝ) : ℂ) * Jfn B₁ j θ * Jfn B₂ (64 - j) θ) := by
      refine continuous_finset_sum_local _ fun j hj => ?_
      have hj64 : j ≤ 64 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj64' : 64 - j ≤ 64 := Nat.sub_le 64 j
      exact (continuous_const.mul (Jfn_continuous hN hη0 hη_le1 hj64 hB₁)).mul
        (Jfn_continuous hN hη0 hη_le1 hj64' hB₂)
    exact (h1.mul h2).mul hsum_cont
  have hA_int : IntegrableOn A (Icc (-1 : ℝ) 1) := hA_cont.integrableOn_Icc
  -- Part 3: Fubini 1 + Double Mellin Inversion + Fubini 2
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μ₂ : Measure (ℝ × ℝ) := μ₀.prod μ₀
  let μI : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  let xof : ℝ → ℝ := fun u => Real.exp u / (N : ℝ)
  let H : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun p q =>
    Wfn (pt p.1) (pt p.2) *
      Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I) *
      (Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I)) * B₁ q.1) *
      (Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I)) * B₂ q.2)
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) ((volume : Measure (ℝ × ℝ)).prod μ₂) := by
    have hcont_part : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
        Wfn (pt pq.1.1) (pt pq.1.2) *
          Complex.exp ((((Real.log (N : ℝ) * (pq.1.1 + pq.1.2) : ℝ) : ℂ)) * I) *
          Complex.exp (-(((pq.1.1 * pq.2.1 : ℝ) : ℂ) * I)) *
          Complex.exp (-(((pq.1.2 * pq.2.2 : ℝ) : ℂ) * I))) := by
      have hW : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => Wfn (pt pq.1.1) (pt pq.1.2)) :=
        (Wfn_continuous_on_lines hσ_pos hσ_pos).comp continuous_fst
      have he1 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp ((((Real.log (N : ℝ) * (pq.1.1 + pq.1.2) : ℝ) : ℂ)) * I)) := by fun_prop
      have he2 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp (-(((pq.1.1 * pq.2.1 : ℝ) : ℂ) * I))) := by fun_prop
      have he3 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp (-(((pq.1.2 * pq.2.2 : ℝ) : ℂ) * I))) := by fun_prop
      exact ((hW.mul he1).mul he2).mul he3
    have hB₁_m : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => B₁ pq.2.1)
        ((volume : Measure (ℝ × ℝ)).prod μ₂) :=
      hB₁.aestronglyMeasurable.comp_fst.comp_snd
    have hB₂_m : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => B₂ pq.2.2)
        ((volume : Measure (ℝ × ℝ)).prod μ₂) :=
      hB₂.aestronglyMeasurable.comp_snd.comp_snd
    have heq : Function.uncurry H = fun pq =>
        (Wfn (pt pq.1.1) (pt pq.1.2) *
          Complex.exp ((((Real.log (N : ℝ) * (pq.1.1 + pq.1.2) : ℝ) : ℂ)) * I) *
          Complex.exp (-(((pq.1.1 * pq.2.1 : ℝ) : ℂ) * I)) *
          Complex.exp (-(((pq.1.2 * pq.2.2 : ℝ) : ℂ) * I))) *
        B₁ pq.2.1 * B₂ pq.2.2 := by
      funext ⟨p, q⟩
      dsimp [Function.uncurry, H]
      ring
    rw [heq]
    exact (hcont_part.aestronglyMeasurable.mul hB₁_m).mul hB₂_m
  have hH_int : Integrable (Function.uncurry H) ((volume : Measure (ℝ × ℝ)).prod μ₂) := by
    have hdom : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
        (WConst * (Real.exp (-(1 / 2) * |pq.1.1|) * Real.exp (-(1 / 2) * |pq.1.2|))) *
          (‖B₁ pq.2.1‖ * ‖B₂ pq.2.2‖))
        ((volume : Measure (ℝ × ℝ)).prod μ₂) :=
      (hexp_int.const_mul WConst).mul_prod (hB₁.norm.mul_prod hB₂.norm)
    refine hdom.mono' hH_meas ?_
    refine Eventually.of_forall fun ⟨p, q⟩ => ?_
    dsimp [Function.uncurry, H]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_exp_mul_I, norm_exp_neg_mul_I, norm_exp_neg_mul_I, mul_one, one_mul, one_mul]
    have hW := decay_proof.bound (s := pt p.1) (t := pt p.2)
      (by simp [pt]; linarith) (by simp [pt]; linarith)
      (by simp [pt]; linarith) (by simp [pt]; linarith)
    simp only [pt, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hW
    calc
      ‖Wfn (pt p.1) (pt p.2)‖ * ‖B₁ q.1‖ * ‖B₂ q.2‖
          ≤ (WConst * Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) *
              ‖B₁ q.1‖ * ‖B₂ q.2‖ := by gcongr
      _ = WConst * (Real.exp (-(1 / 2) * |p.1|) * Real.exp (-(1 / 2) * |p.2|)) *
            (‖B₁ q.1‖ * ‖B₂ q.2‖) := by ring
  have hF_eq_int (p : ℝ × ℝ) : F p = ∫ q, H p q ∂μ₂ := by
    have hfac : (fun q : ℝ × ℝ => H p q) = fun q =>
        (Wfn (pt p.1) (pt p.2) *
          Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I)) *
        ((Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I)) * B₁ q.1) *
          (Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I)) * B₂ q.2)) := by
      funext q; dsimp [H]; ring
    have hf1 : Integrable (fun u : ℝ => Complex.exp (-(((p.1 * u : ℝ) : ℂ) * I)) * B₁ u) μ₀ := by
      refine hB₁.norm.mono' ((by fun_prop : Measurable fun u : ℝ =>
        Complex.exp (-(((p.1 * u : ℝ) : ℂ) * I))).aestronglyMeasurable.mul hB₁.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul, norm_exp_neg_mul_I, one_mul]
    have hf2 : Integrable (fun v : ℝ => Complex.exp (-(((p.2 * v : ℝ) : ℂ) * I)) * B₂ v) μ₀ := by
      refine hB₂.norm.mono' ((by fun_prop : Measurable fun v : ℝ =>
        Complex.exp (-(((p.2 * v : ℝ) : ℂ) * I))).aestronglyMeasurable.mul hB₂.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul, norm_exp_neg_mul_I, one_mul]
    rw [hfac, integral_const_mul]
    change _ = (Wfn (pt p.1) (pt p.2) *
        Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I)) *
      ∫ q : ℝ × ℝ, (Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I)) * B₁ q.1) *
        (Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I)) * B₂ q.2) ∂(μ₀.prod μ₀)
    rw [integral_prod_mul_complex hf1 hf2, ← hT₁ p.1, ← hT₂ p.2]
    dsimp [F]
    ring
  have hinner_mellin (q : ℝ × ℝ) :
      (∫ p : ℝ × ℝ, H p q) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
          selW (xof q.1 + xof q.2) := by
    have hx1 : 0 < xof q.1 := div_pos (Real.exp_pos q.1) hN0
    have hx2 : 0 < xof q.2 := div_pos (Real.exp_pos q.2) hN0
    have hrew (p : ℝ × ℝ) : H p q =
        (B₁ q.1 * B₂ q.2 * (((xof q.1) ^ σ : ℝ) : ℂ) * (((xof q.2) ^ σ : ℝ) : ℂ)) *
        ((xof q.1 : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * I)) *
          (xof q.2 : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * I)) *
          Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I)) := by
      have h1 := phase_mellin_split hN σ q.1 p.1
      have h2 := phase_mellin_split hN σ q.2 p.2
      have hNsplit :
          Complex.exp ((((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ)) * I) =
          Complex.exp ((((Real.log (N : ℝ) * p.1 : ℝ) : ℂ)) * I) *
            Complex.exp ((((Real.log (N : ℝ) * p.2 : ℝ) : ℂ)) * I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp only [H, pt]
      rw [hNsplit]
      calc
        Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I) *
            (Complex.exp ((((Real.log (N : ℝ) * p.1 : ℝ) : ℂ)) * I) *
              Complex.exp ((((Real.log (N : ℝ) * p.2 : ℝ) : ℂ)) * I)) *
            (Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I)) * B₁ q.1) *
            (Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I)) * B₂ q.2)
            = B₁ q.1 * B₂ q.2 *
                (Complex.exp ((((Real.log (N : ℝ) * p.1 : ℝ) : ℂ)) * I) *
                  Complex.exp (-(((p.1 * q.1 : ℝ) : ℂ) * I))) *
                (Complex.exp ((((Real.log (N : ℝ) * p.2 : ℝ) : ℂ)) * I) *
                  Complex.exp (-(((p.2 * q.2 : ℝ) : ℂ) * I))) *
                Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I) := by ring
        _ = B₁ q.1 * B₂ q.2 *
              ((((xof q.1) ^ σ : ℝ) : ℂ) * (xof q.1 : ℂ) ^ (-((σ : ℂ) + (p.1 : ℂ) * I))) *
              ((((xof q.2) ^ σ : ℝ) : ℂ) * (xof q.2 : ℂ) ^ (-((σ : ℂ) + (p.2 : ℂ) * I))) *
              Wfn ((σ : ℂ) + (p.1 : ℂ) * I) ((σ : ℂ) + (p.2 : ℂ) * I) := by
              rw [h1, h2]
        _ = _ := by ring
    simp_rw [hrew]
    rw [integral_const_mul, mul_div_assoc, double_mellin_inversion hx1 hx2 hσ0 hσ1]
    unfold sqrtSel
    have hpow :
        (((xof q.1) ^ σ : ℝ) : ℂ) * (((xof q.2) ^ σ : ℝ) : ℂ) *
          ((Real.sqrt (xof q.1 * xof q.2) : ℝ) : ℂ) =
        (((xof q.1) ^ (1 + η) : ℝ) : ℂ) * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) := by
      have hreal : (xof q.1) ^ σ * (xof q.2) ^ σ * Real.sqrt (xof q.1 * xof q.2) =
          (xof q.1) ^ (1 + η) * (xof q.2) ^ (1 + η) := by
        rw [Real.sqrt_mul hx1.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        calc
          (xof q.1) ^ σ * (xof q.2) ^ σ * ((xof q.1) ^ (1 / 2 : ℝ) * (xof q.2) ^ (1 / 2 : ℝ))
              = ((xof q.1) ^ σ * (xof q.1) ^ (1 / 2 : ℝ)) *
                  ((xof q.2) ^ σ * (xof q.2) ^ (1 / 2 : ℝ)) := by ring
          _ = (xof q.1) ^ (σ + 1 / 2) * (xof q.2) ^ (σ + 1 / 2) := by
                rw [← Real.rpow_add hx1, ← Real.rpow_add hx2]
          _ = (xof q.1) ^ (1 + η) * (xof q.2) ^ (1 + η) := by
                have hse : σ + 1 / 2 = 1 + η := by dsimp [σ]; ring
                rw [hse]
      exact_mod_cast hreal
    calc
      B₁ q.1 * B₂ q.2 * (((xof q.1) ^ σ : ℝ) : ℂ) * (((xof q.2) ^ σ : ℝ) : ℂ) *
          (((Real.sqrt (xof q.1 * xof q.2) : ℝ) : ℂ) * selW (xof q.1 + xof q.2))
          = B₁ q.1 * B₂ q.2 *
              ((((xof q.1) ^ σ : ℝ) : ℂ) * (((xof q.2) ^ σ : ℝ) : ℂ) *
                ((Real.sqrt (xof q.1 * xof q.2) : ℝ) : ℂ)) * selW (xof q.1 + xof q.2) := by ring
      _ = B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
            selW (xof q.1 + xof q.2) := by rw [hpow]; ring
  have hstep_mellin :
      (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        ∫ q, B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
          (((xof q.2) ^ (1 + η) : ℝ) : ℂ) * selW (xof q.1 + xof q.2) ∂μ₂ := by
    calc
      (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
          = (∫ p : ℝ × ℝ, (∫ q, H p q ∂μ₂)) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
            congr 1
            refine integral_congr_ae (Eventually.of_forall hF_eq_int)
      _ = (∫ q, (∫ p : ℝ × ℝ, H p q) ∂μ₂) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
            rw [MeasureTheory.integral_integral_swap hH_int]
      _ = ∫ q, (∫ p : ℝ × ℝ, H p q) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ∂μ₂ := by
            rw [integral_div]
      _ = ∫ q, B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
            (((xof q.2) ^ (1 + η) : ℝ) : ℂ) * selW (xof q.1 + xof q.2) ∂μ₂ := by
            refine integral_congr_ae (Eventually.of_forall hinner_mellin)
  -- Second Fubini swap over q ∈ (0, ∞)² and θ ∈ [-1, 1]
  let G : (ℝ × ℝ) → ℝ → ℂ := fun q θ =>
    ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
      ∑ j ∈ Finset.range 65,
        ((Nat.choose 64 j : ℝ) : ℂ) *
        (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
        (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ₂.prod μI) := by
    have hcont_part : Continuous (fun qθ : (ℝ × ℝ) × ℝ =>
        ((1 - |qθ.2| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I)) *
          ∑ j ∈ Finset.range 65,
            ((Nat.choose 64 j : ℝ) : ℂ) *
            ((((xof qθ.1.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.1 : ℂ))) *
            ((((xof qθ.1.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.2 : ℂ)))) := by
      have ha1 : Continuous (fun qθ : (ℝ × ℝ) × ℝ => ((1 - |qθ.2| : ℝ) : ℂ)) := by fun_prop
      have ha2 : Continuous (fun qθ : (ℝ × ℝ) × ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I))) := by fun_prop
      have he1 : Continuous (fun qθ : (ℝ × ℝ) × ℝ =>
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.1 : ℂ))) := by
        dsimp [xof]; fun_prop
      have he2 : Continuous (fun qθ : (ℝ × ℝ) × ℝ =>
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.2 : ℂ))) := by
        dsimp [xof]; fun_prop
      refine (ha1.mul ha2).mul (continuous_finset_sum_local _ fun j _ => ?_)
      have hp1 : Continuous (fun qθ : (ℝ × ℝ) × ℝ => (xof qθ.1.1) ^ (1 + η + (j : ℝ))) :=
        Continuous.rpow_const (by dsimp [xof]; fun_prop) fun qθ =>
          Or.inl (div_pos (Real.exp_pos qθ.1.1) hN0).ne'
      have hp2 : Continuous (fun qθ : (ℝ × ℝ) × ℝ => (xof qθ.1.2) ^ (1 + η + ((64 - j : ℕ) : ℝ))) :=
        Continuous.rpow_const (by dsimp [xof]; fun_prop) fun qθ =>
          Or.inl (div_pos (Real.exp_pos qθ.1.2) hN0).ne'
      exact (continuous_const.mul ((Complex.continuous_ofReal.comp hp1).mul he1)).mul
        ((Complex.continuous_ofReal.comp hp2).mul he2)
    have hB₁_m : AEStronglyMeasurable (fun qθ : (ℝ × ℝ) × ℝ => B₁ qθ.1.1) (μ₂.prod μI) :=
      hB₁.aestronglyMeasurable.comp_fst.comp_fst
    have hB₂_m : AEStronglyMeasurable (fun qθ : (ℝ × ℝ) × ℝ => B₂ qθ.1.2) (μ₂.prod μI) :=
      hB₂.aestronglyMeasurable.comp_snd.comp_fst
    have heq : Function.uncurry G = fun qθ =>
        (((1 - |qθ.2| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I)) *
          ∑ j ∈ Finset.range 65,
            ((Nat.choose 64 j : ℝ) : ℂ) *
            ((((xof qθ.1.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.1 : ℂ))) *
            ((((xof qθ.1.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (qθ.2 : ℂ) * I) * (xof qθ.1.2 : ℂ)))) *
        B₁ qθ.1.1 * B₂ qθ.1.2 := by
      funext ⟨q, θ⟩
      dsimp [Function.uncurry, G]
      rw [mul_assoc _ (B₁ q.1), mul_assoc (((1 - |θ| : ℝ) : ℂ) * _), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [heq]
    exact (hcont_part.aestronglyMeasurable.mul hB₁_m).mul hB₂_m
  have hμI_fin : IsFiniteMeasure μI := by
    dsimp [μI]
    infer_instance
  have hG_int : Integrable (Function.uncurry G) (μ₂.prod μI) := by
    set Kbin : ℝ := (∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ)) * (dampBound * dampBound)
    have hdom : Integrable (fun qθ : (ℝ × ℝ) × ℝ =>
        Kbin * ((‖B₁ qθ.1.1‖ * ‖B₂ qθ.1.2‖) * (1 : ℝ)))
        (μ₂.prod μI) :=
      ((hB₁.norm.mul_prod hB₂.norm).mul_prod (integrable_const (1 : ℝ))).const_mul Kbin
    refine hdom.mono' hG_meas ?_
    have hθ_ae : ∀ᵐ qθ ∂(μ₂.prod μI), qθ.2 ∈ Icc (-1 : ℝ) 1 := by
      exact MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hθ_ae] with ⟨q, θ⟩ hθ
    dsimp [Function.uncurry, G]
    have habs_le : |θ| ≤ 1 := abs_le.mpr hθ
    have htri : ‖((1 - |θ| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [abs_nonneg θ]
    have hphase : ‖Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    have hsum_le :
        ‖∑ j ∈ Finset.range 65,
          ((Nat.choose 64 j : ℝ) : ℂ) *
          (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
          (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))‖ ≤
        Kbin * (‖B₁ q.1‖ * ‖B₂ q.2‖) := by
      calc
        _ ≤ ∑ j ∈ Finset.range 65,
            ‖((Nat.choose 64 j : ℝ) : ℂ) *
              (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
                Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
              (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
                Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℝ) * (dampBound * dampBound) * (‖B₁ q.1‖ * ‖B₂ q.2‖) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj64 : j ≤ 64 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hj64' : 64 - j ≤ 64 := Nat.sub_le 64 j
          have hk1 := exp_factor_norm_le hN hη0 hη_le1 hj64 θ q.1
          have hk2 := exp_factor_norm_le hN hη0 hη_le1 hj64' θ q.2
          set k1 : ℂ := (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))
          set k2 : ℂ := (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ))
          rw [mul_assoc (B₁ q.1), mul_assoc (B₂ q.2)]
          change ‖((Nat.choose 64 j : ℝ) : ℂ) * (B₁ q.1 * k1) * (B₂ q.2 * k2)‖ ≤ _
          rw [norm_mul (((Nat.choose 64 j : ℝ) : ℂ) * (B₁ q.1 * k1)) (B₂ q.2 * k2),
            norm_mul ((Nat.choose 64 j : ℝ) : ℂ) (B₁ q.1 * k1),
            norm_mul (B₁ q.1) k1, norm_mul (B₂ q.2) k2,
            Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          change ‖k1‖ ≤ dampBound at hk1
          change ‖k2‖ ≤ dampBound at hk2
          have hDnn : 0 ≤ dampBound := dampBound_pos.le
          calc
            (Nat.choose 64 j : ℝ) * (‖B₁ q.1‖ * ‖k1‖) * (‖B₂ q.2‖ * ‖k2‖)
                ≤ (Nat.choose 64 j : ℝ) * (‖B₁ q.1‖ * dampBound) * (‖B₂ q.2‖ * dampBound) := by
                  gcongr
            _ = (Nat.choose 64 j : ℝ) * (dampBound * dampBound) * (‖B₁ q.1‖ * ‖B₂ q.2‖) := by ring
        _ = Kbin * (‖B₁ q.1‖ * ‖B₂ q.2‖) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [norm_mul, norm_mul, hphase, mul_one]
    calc
      ‖((1 - |θ| : ℝ) : ℂ)‖ *
          ‖∑ j ∈ Finset.range 65,
            ((Nat.choose 64 j : ℝ) : ℂ) *
            (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
            (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))‖
          ≤ 1 * (Kbin * (‖B₁ q.1‖ * ‖B₂ q.2‖)) :=
            mul_le_mul htri hsum_le (norm_nonneg _) zero_le_one
      _ = Kbin * ((‖B₁ q.1‖ * ‖B₂ q.2‖) * 1) := by ring
  have hinner_tri (q : ℝ × ℝ) :
      B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
        (((xof q.2) ^ (1 + η) : ℝ) : ℂ) * selW (xof q.1 + xof q.2) =
      (Real.exp 84 : ℂ) * ∫ θ, G q θ ∂μI := by
    have hx1 : 0 < xof q.1 := div_pos (Real.exp_pos q.1) hN0
    have hx2 : 0 < xof q.2 := div_pos (Real.exp_pos q.2) hN0
    rw [selW_add_eq_triangular_sum (xof q.1) (xof q.2)]
    set ccoef : ℂ := B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
        (((xof q.2) ^ (1 + η) : ℝ) : ℂ)
    set Iθ : ℂ := ∫ θ : ℝ in Icc (-1 : ℝ) 1,
      ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I)) *
        (∑ j ∈ Finset.range 65,
          ((Nat.choose 64 j : ℝ) : ℂ) * (((xof q.1) ^ j : ℝ) : ℂ) *
            (((xof q.2) ^ (64 - j) : ℝ) : ℂ)) *
        Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ)) *
        Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ))
    change ccoef * ((Real.exp 84 : ℂ) * Iθ) = (Real.exp 84 : ℂ) * ∫ θ in Icc (-1 : ℝ) 1, G q θ
    rw [show ccoef * ((Real.exp 84 : ℂ) * Iθ) = (Real.exp 84 : ℂ) * (ccoef * Iθ) by ring]
    congr 1
    dsimp [Iθ]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    dsimp [G, ccoef]
    have hpow1 (j : ℕ) :
        (((xof q.1) ^ (1 + η) : ℝ) : ℂ) * (((xof q.1) ^ j : ℝ) : ℂ) =
          (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) := by
      have hreal : (xof q.1) ^ (1 + η) * (xof q.1) ^ j = (xof q.1) ^ (1 + η + (j : ℝ)) := by
        rw [← Real.rpow_natCast (xof q.1) j, ← Real.rpow_add hx1]
      exact_mod_cast hreal
    have hpow2 (j : ℕ) :
        (((xof q.2) ^ (1 + η) : ℝ) : ℂ) * (((xof q.2) ^ (64 - j) : ℝ) : ℂ) =
          (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) := by
      have hreal : (xof q.2) ^ (1 + η) * (xof q.2) ^ (64 - j) =
          (xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (xof q.2) (64 - j), ← Real.rpow_add hx2]
      exact_mod_cast hreal
    set e1 : ℂ := Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))
    set e2 : ℂ := Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ))
    set pref : ℂ := ((1 - |θ| : ℝ) : ℂ) * Complex.exp (-(2 * (Real.pi : ℂ) * (θ : ℂ) * I))
    calc
      B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) * (((xof q.2) ^ (1 + η) : ℝ) : ℂ) *
          (pref * (∑ j ∈ Finset.range 65,
            ((Nat.choose 64 j : ℝ) : ℂ) * (((xof q.1) ^ j : ℝ) : ℂ) *
              (((xof q.2) ^ (64 - j) : ℝ) : ℂ)) * e1 * e2)
          = pref * ((B₁ q.1 * B₂ q.2 * (((xof q.1) ^ (1 + η) : ℝ) : ℂ) *
              (((xof q.2) ^ (1 + η) : ℝ) : ℂ) * e1 * e2) *
            ∑ j ∈ Finset.range 65,
              ((Nat.choose 64 j : ℝ) : ℂ) * (((xof q.1) ^ j : ℝ) : ℂ) *
                (((xof q.2) ^ (64 - j) : ℝ) : ℂ)) := by ring
      _ = pref * ∑ j ∈ Finset.range 65,
            ((Nat.choose 64 j : ℝ) : ℂ) *
            (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) * e1) *
            (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) * e2) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hpow1 j, ← hpow2 j]
          ring
  have hinner_J (θ : ℝ) : (∫ q, G q θ ∂μ₂) = A θ := by
    have hcont_k (j : ℕ) : Continuous (fun u : ℝ =>
        (((xof u) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) := by
      have hp : Continuous (fun u : ℝ => (xof u) ^ (1 + η + (j : ℝ))) :=
        Continuous.rpow_const (by dsimp [xof]; fun_prop) fun u =>
          Or.inl (div_pos (Real.exp_pos u) hN0).ne'
      have he : Continuous (fun u : ℝ =>
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) := by
        dsimp [xof]; fun_prop
      exact (Complex.continuous_ofReal.comp hp).mul he
    have hj1 (j : ℕ) (hj : j ≤ 64) : Integrable (fun u : ℝ =>
        B₁ u * (((xof u) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) μ₀ := by
      have heq : (fun u : ℝ => B₁ u * (((xof u) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) =
          fun u => B₁ u * ((((xof u) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))) := by
        funext u; ring
      rw [heq]
      refine (hB₁.norm.const_mul dampBound).mono'
        (hB₁.aestronglyMeasurable.mul (hcont_k j).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul]
      calc
        ‖B₁ u‖ * ‖(((xof u) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof u : ℂ))‖
            ≤ ‖B₁ u‖ * dampBound :=
              mul_le_mul_of_nonneg_left (exp_factor_norm_le hN hη0 hη_le1 hj θ u) (norm_nonneg _)
        _ = dampBound * ‖B₁ u‖ := mul_comm _ _
    have hj2 (j : ℕ) (hj : j ≤ 64) : Integrable (fun v : ℝ =>
        B₂ v * (((xof v) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof v : ℂ))) μ₀ := by
      have heq : (fun v : ℝ => B₂ v * (((xof v) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof v : ℂ))) =
          fun v => B₂ v * ((((xof v) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof v : ℂ))) := by
        funext v; ring
      rw [heq]
      refine (hB₂.norm.const_mul dampBound).mono'
        (hB₂.aestronglyMeasurable.mul (hcont_k j).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul]
      calc
        ‖B₂ v‖ * ‖(((xof v) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof v : ℂ))‖
            ≤ ‖B₂ v‖ * dampBound :=
              mul_le_mul_of_nonneg_left (exp_factor_norm_le hN hη0 hη_le1 hj θ v) (norm_nonneg _)
        _ = dampBound * ‖B₂ v‖ := mul_comm _ _
    dsimp only [G, A]
    rw [integral_const_mul]
    congr 1
    have hterm_int (j : ℕ) (hj : j ∈ Finset.range 65) :
        Integrable (fun q : ℝ × ℝ =>
          ((Nat.choose 64 j : ℝ) : ℂ) *
          (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
          (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))) μ₂ := by
      have hj64 : j ≤ 64 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj64' : 64 - j ≤ 64 := Nat.sub_le 64 j
      have hprod := (hj1 j hj64).mul_prod (hj2 (64 - j) hj64')
      have heq : (fun q : ℝ × ℝ =>
          ((Nat.choose 64 j : ℝ) : ℂ) *
          (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
          (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))) =
          fun q => ((Nat.choose 64 j : ℝ) : ℂ) *
            ((B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
            (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))) := by
        funext q; ring
      rw [heq]
      exact hprod.const_mul _
    rw [MeasureTheory.integral_finsetSum (Finset.range 65) hterm_int]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj64 : j ≤ 64 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj64' : 64 - j ≤ 64 := Nat.sub_le 64 j
    have heq : (fun q : ℝ × ℝ =>
        ((Nat.choose 64 j : ℝ) : ℂ) *
        (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
        (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))) =
        fun q => ((Nat.choose 64 j : ℝ) : ℂ) *
          ((B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
          (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ)))) := by
      funext q; ring
    rw [heq, integral_const_mul]
    change ((Nat.choose 64 j : ℝ) : ℂ) *
      (∫ q : ℝ × ℝ,
        (B₁ q.1 * (((xof q.1) ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.1 : ℂ))) *
        (B₂ q.2 * (((xof q.2) ^ (1 + η + ((64 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * I) * (xof q.2 : ℂ))) ∂(μ₀.prod μ₀)) = _
    rw [integral_prod_mul_complex (hj1 j hj64) (hj2 (64 - j) hj64')]
    dsimp [Jfn, xof, μ₀]
    ring
  refine ⟨hF_int, hA_int, ?_⟩
  calc
    (∫ p : ℝ × ℝ, F p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
        = ∫ q, (Real.exp 84 : ℂ) * (∫ θ, G q θ ∂μI) ∂μ₂ := by
          rw [hstep_mellin]
          refine integral_congr_ae (Eventually.of_forall hinner_tri)
    _ = (Real.exp 84 : ℂ) * ∫ q, (∫ θ, G q θ ∂μI) ∂μ₂ := integral_const_mul _ _
    _ = (Real.exp 84 : ℂ) * ∫ θ, (∫ q, G q θ ∂μ₂) ∂μI := by
          rw [MeasureTheory.integral_integral_swap hG_int]
    _ = (Real.exp 84 : ℂ) * ∫ θ in Icc (-1 : ℝ) 1, A θ := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall hinner_J)

end
end ConcentratedParityEnergy

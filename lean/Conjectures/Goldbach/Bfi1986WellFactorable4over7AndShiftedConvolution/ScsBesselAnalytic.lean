import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSingletonWeil

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Sharp Bessel kernel & 1D oscillatory integral bounds (`ScsBesselAnalytic`).

Five self-contained analytic engines:
1. `r7_kernel_decay_iter`: arbitrary-order (`m : ℕ`) Bessel ODE decay `(F₀ / 2^(2j))^(2m)` for `R7LogKernel`.
2. `r7BesselK_sharp_decomp`: sharp leading Gamma-pair + `O(x^2 (1 + |log x| + log(1 + |t|)) / |t|)`
   remainder decomposition for `r7BesselK (t : ℂ) x` (`|t| ≥ 1/2`, `0 < x ≤ 2`).
3. `vdc_second_deriv`: 1D Van der Corput second-derivative oscillatory integral bound (`|φ''| ≥ c > 0`).
4. `ibp_nonstationary_exp_linear`: 4-fold 1D IBP decay `O(Λ^(-4))` for `φ(w) = -λ e^w + α w`
   outside the stationary window.
5. `ode_deriv_bounds_le_four` & `ibp_exp_phase_m4`: Landau–Kolmogorov derivative bounds (`k ≤ 4`)
   for radial ODE solutions `g'' = (ε X^2 e^(2u) + Λ) g` (`‖Λ‖ ≤ 16`) and 1-fold / 4-fold IBP
   against `e^(-i λ e^u)`.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology Pointwise
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window

/-! ### 1. Arbitrary-order Bessel ODE decay `r7_kernel_decay_iter` -/

private theorem iteratedDeriv_r7Potential (ε : ℂ) (X : ℝ) :
    ∀ n : ℕ, ∀ u : ℝ, iteratedDeriv n (r7Potential ε X) u = (2 : ℂ) ^ n * r7Potential ε X u := by
  intro n
  induction n with
  | zero => intro u; simp
  | succ n ih =>
    intro u
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (r7Potential ε X) = fun x => (2 : ℂ) ^ n * r7Potential ε X x :=
      funext ih
    rw [heq]
    have hd : HasDerivAt (fun x => (2 : ℂ) ^ n * r7Potential ε X x)
        ((2 : ℂ) ^ n * (2 * r7Potential ε X u)) u :=
      (r7_potential_deriv ε X u).const_mul ((2 : ℂ) ^ n)
    rw [hd.deriv, pow_succ]
    ring

private theorem r7_op_iteratedDeriv_bound {ε : ℂ} (he : ‖ε‖ ≤ 1) {X F₀ A : ℝ}
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hF1 : 1 ≤ F₀) (hA : 0 ≤ A)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ)
    (hb : ∀ k ≤ n + 2, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k φ u‖ ≤ A * F₀ ^ k) :
    ∀ k ≤ n, ∀ u ∈ Set.Icc (-8 : ℝ) 8,
      ‖iteratedDeriv k (r7Op (r7Potential ε X) φ) u‖ ≤
        ((1 + 4 * Real.exp 16 * (3 : ℝ) ^ n) * (A * F₀ ^ 2)) * F₀ ^ k := by
  intro k hk u hu
  let V := r7Potential ε X
  have hV_sm : ContDiff ℝ ∞ V := r7_potential_smooth ε X
  have hdd_sm : ContDiff ℝ ∞ (deriv (deriv φ)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  have hVφ_sm : ContDiff ℝ ∞ (fun x => V x * φ x) := hV_sm.mul hφ
  have hadd : iteratedDeriv k (r7Op V φ) u =
      iteratedDeriv k (deriv (deriv φ)) u + iteratedDeriv k (fun x => V x * φ x) u := by
    have heq : r7Op V φ = (fun x => deriv (deriv φ) x) + (fun x => V x * φ x) := rfl
    rw [heq]
    exact iteratedDeriv_add (hdd_sm.contDiffAt.of_le (by simp)) (hVφ_sm.contDiffAt.of_le (by simp))
  have h1 : ‖iteratedDeriv k (deriv (deriv φ)) u‖ ≤ (A * F₀ ^ 2) * F₀ ^ k := by
    have hshift : iteratedDeriv k (deriv (deriv φ)) u = iteratedDeriv (k + 2) φ u := by
      have h1' : iteratedDeriv k (deriv (deriv φ)) = iteratedDeriv (k + 1) (deriv φ) :=
        (iteratedDeriv_succ' (f := deriv φ) (n := k)).symm
      have h2' : iteratedDeriv (k + 1) (deriv φ) = iteratedDeriv (k + 2) φ :=
        (iteratedDeriv_succ' (f := φ) (n := k + 1)).symm
      rw [h1', h2']
    rw [hshift]
    calc ‖iteratedDeriv (k + 2) φ u‖ ≤ A * F₀ ^ (k + 2) := hb (k + 2) (by omega) u hu
      _ = (A * F₀ ^ 2) * F₀ ^ k := by rw [pow_add]; ring
  have hV_bd : ‖V u‖ ≤ 4 * Real.exp 16 := by
    have h := r7_potential_bound he hX0 hu
    have h1X : (1 + X) ^ 2 ≤ 4 := by nlinarith only [hX0, hX1]
    exact h.trans (by nlinarith only [h1X, Real.exp_pos 16])
  have h2 : ‖iteratedDeriv k (fun x => V x * φ x) u‖ ≤
      (4 * Real.exp 16 * (3 : ℝ) ^ n * (A * F₀ ^ 2)) * F₀ ^ k := by
    change ‖iteratedDeriv k (V * φ) u‖ ≤ _
    rw [iteratedDeriv_mul (hV_sm.contDiffAt.of_le (by simp)) (hφ.contDiffAt.of_le (by simp))]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℂ) * iteratedDeriv i V u * iteratedDeriv (k - i) φ u‖
        ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * (2 : ℝ) ^ i * (4 * Real.exp 16) * (A * F₀ ^ k) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast, iteratedDeriv_r7Potential, norm_mul,
            norm_pow, Complex.norm_ofNat]
          have hFi : F₀ ^ (k - i) ≤ F₀ ^ k := pow_le_pow_right₀ hF1 (Nat.sub_le k i)
          have hφi : ‖iteratedDeriv (k - i) φ u‖ ≤ A * F₀ ^ k :=
            (hb (k - i) (by omega) u hu).trans (mul_le_mul_of_nonneg_left hFi hA)
          calc (k.choose i : ℝ) * ((2 : ℝ) ^ i * ‖V u‖) * ‖iteratedDeriv (k - i) φ u‖
              ≤ (k.choose i : ℝ) * ((2 : ℝ) ^ i * (4 * Real.exp 16)) * (A * F₀ ^ k) := by gcongr
            _ = (k.choose i : ℝ) * (2 : ℝ) ^ i * (4 * Real.exp 16) * (A * F₀ ^ k) := by ring
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 : ℝ) ^ i) *
            (4 * Real.exp 16 * (A * F₀ ^ k)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (3 : ℝ) ^ k * (4 * Real.exp 16 * (A * F₀ ^ k)) := by
          have hbino := add_pow (2 : ℝ) (1 : ℝ) k
          simp only [one_pow, mul_one] at hbino
          rw [show (2 : ℝ) + 1 = 3 by norm_num] at hbino
          have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 : ℝ) ^ i) = (3 : ℝ) ^ k := by
            rw [hbino]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hsum]
      _ ≤ (3 : ℝ) ^ n * (4 * Real.exp 16 * (A * F₀ ^ k)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ ≤ (4 * Real.exp 16 * (3 : ℝ) ^ n * (A * F₀ ^ 2)) * F₀ ^ k := by
          have hF2 : (1 : ℝ) ≤ F₀ ^ 2 := one_le_pow₀ hF1
          have hnn : 0 ≤ (3 : ℝ) ^ n * (4 * Real.exp 16) * A * F₀ ^ k := by positivity
          calc (3 : ℝ) ^ n * (4 * Real.exp 16 * (A * F₀ ^ k))
              = ((3 : ℝ) ^ n * (4 * Real.exp 16) * A * F₀ ^ k) * 1 := by ring
            _ ≤ ((3 : ℝ) ^ n * (4 * Real.exp 16) * A * F₀ ^ k) * F₀ ^ 2 :=
                mul_le_mul_of_nonneg_left hF2 hnn
            _ = _ := by ring
  rw [hadd]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem r7_kernel_transfer_iter {V K : ℝ → ℂ} {Λ : ℂ} (hg : ContDiff ℝ 2 K)
    (hv : ContDiff ℝ ∞ V) (heq : r7Op V K = fun x => Λ * K x) :
    ∀ m : ℕ, ∀ (φ : ℝ → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Λ ^ m * (∫ x : ℝ, φ x * K x) = ∫ x : ℝ, ((r7Op V)^[m] φ) x * K x := by
  intro m
  induction m with
  | zero => intro φ _ _; simp
  | succ m ih =>
    intro φ hφ hcs
    rw [pow_succ, mul_assoc, r7_kernel_transfer hφ hcs hg hv.continuous heq,
      Function.iterate_succ_apply]
    exact ih (r7Op V φ) (r7_op_smooth hv hφ) (r7_op_compact V hcs)

/-- Arbitrary-order (`m : ℕ`) Bessel ODE decay for `R7LogKernel j X B (fun u => K (X * exp u))`
(`j ≥ 2`, `0 < X ≤ 1`, `1 ≤ F₀`): gains `(F₀ / 2^(2j))^(2m)`. -/
theorem r7_kernel_decay_iter (m : ℕ) :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ {j : ℕ} {X F₀ A B : ℝ} {φ K : ℝ → ℂ},
        2 ≤ j → 0 < X → X ≤ 1 → 1 ≤ F₀ → 0 ≤ A → 0 ≤ B →
        ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 →
        (∀ k ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k φ u‖ ≤ A * F₀ ^ k) →
        R7LogKernel j X B (fun u => K (X * Real.exp u)) →
        ‖r7SpectralIntegral X φ K‖ ≤
          C_m * A * B * ((j : ℝ) + 1) * (F₀ / (2 : ℝ) ^ (2 * j)) ^ (2 * m) := by
  let stepRec : ℕ → ℝ := Nat.rec 1 (fun k acc => acc * (1 + 4 * Real.exp 16 * (3 : ℝ) ^ (2 * k)))
  have hstepRec_pos : ∀ k, 0 < stepRec k := fun k => by
    induction k with
    | zero => exact one_pos
    | succ k ih => exact mul_pos ih (by positivity)
  refine ⟨16 * (16 : ℝ) ^ m * stepRec m, mul_pos (by positivity) (hstepRec_pos m), ?_⟩
  intro j X F₀ A B φ K hj hX0 hX1 hF1 hA hB hφ hs hb hk
  let Klog : ℝ → ℂ := fun u => K (X * Real.exp u)
  have hEqInt : r7SpectralIntegral X φ K = ∫ u : ℝ, φ u * Klog u := by
    unfold r7SpectralIntegral
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have h0 : φ u = 0 := not_ne_iff.mp fun he => hu (hs he)
    rw [h0, zero_mul]
  rw [hEqInt]
  rcases hk with ⟨hj1, _⟩ | ⟨ε, Λ, he, hlam, hg, heq, hKbd⟩
  · omega
  have hRec : ∀ r : ℕ, ∀ (A' : ℝ), 0 ≤ A' → ∀ (ψ : ℝ → ℂ), ContDiff ℝ ∞ ψ →
      Function.support ψ ⊆ Set.Icc (-8 : ℝ) 8 →
      (∀ k ≤ 2 * r, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k ψ u‖ ≤ A' * F₀ ^ k) →
      Function.support ((r7Op (r7Potential ε X))^[r] ψ) ⊆ Set.Icc (-8 : ℝ) 8 ∧
      (∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖((r7Op (r7Potential ε X))^[r] ψ) u‖ ≤ stepRec r * A' * F₀ ^ (2 * r)) := by
    intro r
    induction r with
    | zero =>
      intro A' _ ψ _ hs' hb'
      refine ⟨hs', fun u hu => ?_⟩
      change ‖ψ u‖ ≤ (1 : ℝ) * A' * F₀ ^ (2 * 0)
      simpa only [one_mul, mul_zero, pow_zero, mul_one, iteratedDeriv_zero] using hb' 0 le_rfl u hu
    | succ r ihr =>
      intro A' hA' ψ hψ' hs' hb'
      rw [Function.iterate_succ_apply]
      have hψ1 := r7_op_smooth (r7_potential_smooth ε X) hψ'
      have hs1 := r7_op_support (r7Potential ε X) hs'
      have hb1 := r7_op_iteratedDeriv_bound he hX0.le hX1 hF1 hA' hψ' (2 * r) (fun k hk => hb' k (by omega))
      obtain ⟨hsp, hbd⟩ := ihr ((1 + 4 * Real.exp 16 * (3 : ℝ) ^ (2 * r)) * (A' * F₀ ^ 2)) (by positivity) _ hψ1 hs1 hb1
      refine ⟨hsp, fun u hu => (hbd u hu).trans_eq ?_⟩
      change _ = (stepRec r * (1 + 4 * Real.exp 16 * (3 : ℝ) ^ (2 * r))) * A' * F₀ ^ (2 * (r + 1))
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring
  obtain ⟨hsp_m, hbd_m⟩ := hRec m A hA φ hφ hs hb
  have hcs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have htr := r7_kernel_transfer_iter hg (r7_potential_smooth ε X) heq m φ hφ hcs
  have hint := r7_integral_norm hsp_m (A := stepRec m * A * F₀ ^ (2 * m))
    (mul_nonneg (mul_nonneg (hstepRec_pos m).le hA) (by positivity)) hbd_m hKbd
  rw [← htr, norm_mul, norm_pow] at hint
  have hΛpos : 0 < ‖Λ‖ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (4 * j) := by positivity
    linarith only [hlam, h2]
  have hΛinv : ((2 : ℝ) ^ (2 * j)) ^ (2 * m) ≤ (16 : ℝ) ^ m * ‖Λ‖ ^ m := by
    calc ((2 : ℝ) ^ (2 * j)) ^ (2 * m)
        = ((2 : ℝ) ^ (4 * j)) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (16 * ‖Λ‖) ^ m := pow_le_pow_left₀ (by positivity) hlam m
      _ = (16 : ℝ) ^ m * ‖Λ‖ ^ m := mul_pow _ _ _
  have hTpos : (0 : ℝ) < ((2 : ℝ) ^ (2 * j)) ^ (2 * m) := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ hTpos]
  apply le_of_mul_le_mul_left _ (pow_pos hΛpos m)
  calc ‖Λ‖ ^ m * (‖∫ u : ℝ, φ u * Klog u‖ * ((2 : ℝ) ^ (2 * j)) ^ (2 * m))
      = (‖Λ‖ ^ m * ‖∫ u : ℝ, φ u * Klog u‖) * ((2 : ℝ) ^ (2 * j)) ^ (2 * m) := by ring
    _ ≤ (16 * (stepRec m * A * F₀ ^ (2 * m)) * (B * ((j : ℝ) + 1))) * ((16 : ℝ) ^ m * ‖Λ‖ ^ m) :=
        mul_le_mul hint hΛinv (by positivity) (mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (hstepRec_pos m).le hA) (by positivity))) (by positivity))
    _ = ‖Λ‖ ^ m * (16 * (16 : ℝ) ^ m * stepRec m * A * B * ((j : ℝ) + 1) * F₀ ^ (2 * m)) := by ring

/-! ### 2. Sharp `r7BesselK` Gamma-pair + `O(x^2 (1 + |log x| + log(1 + |t|)) / |t|)` remainder -/

/-- Leading positive-phase coefficient of `r7BesselK (t : ℂ) x`. -/
def scsKPosCoeff (t : ℝ) : ℂ :=
  4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * Complex.Gamma (-(((2 * t : ℝ) : ℂ) * I))

/-- Leading negative-phase coefficient of `r7BesselK (t : ℂ) x`. -/
def scsKNegCoeff (t : ℝ) : ℂ :=
  4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * Complex.Gamma (((2 * t : ℝ) : ℂ) * I)

/-- Remainder of `r7BesselK (t : ℂ) x` after subtracting the leading pure-phase Gamma pair. -/
def scsKRem (t x : ℝ) : ℂ :=
  r7BesselK (t : ℂ) x -
    (scsKPosCoeff t * ((x / 2 : ℝ) : ℂ) ^ (((2 * t : ℝ) : ℂ) * I) +
      scsKNegCoeff t * ((x / 2 : ℝ) : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I)))

set_option maxHeartbeats 800000 in
private theorem norm_scsK_coeffs_le {t : ℝ} (ht : (1 / 2 : ℝ) ≤ |t|) :
    ‖scsKPosCoeff t‖ ≤ 8 / Real.sqrt |t| ∧ ‖scsKNegCoeff t‖ ≤ 8 / Real.sqrt |t| := by
  have ht_pos : 0 < |t| := by linarith only [ht]
  have h2t_pos : 0 < 2 * |t| := by linarith only [ht_pos]
  have hcosh_norm : ‖Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.cosh (Real.pi * |t|) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _), ← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos]
  have hgam_eq : ∀ s : ℤ, |s| = 1 →
      ‖Complex.Gamma ((s : ℂ) * (((2 * t : ℝ) : ℂ) * I))‖ ^ 2 =
        Real.pi / (2 * |t| * Real.sinh (2 * Real.pi * |t|)) := by
    intro s hs
    have hnorm_conj : ∀ r : ℝ, ‖Complex.Gamma (-(r : ℂ) * I)‖ = ‖Complex.Gamma ((r : ℂ) * I)‖ := fun r => by
      have h1 : -(r : ℂ) * I = starRingEnd ℂ ((r : ℂ) * I) := by simp
      rw [h1, Complex.Gamma_conj, RCLike.norm_conj]
    have hcases : (s : ℂ) * (((2 * t : ℝ) : ℂ) * I) = ((2 * |t| : ℝ) : ℂ) * I ∨
        (s : ℂ) * (((2 * t : ℝ) : ℂ) * I) = -(((2 * |t| : ℝ) : ℂ) * I) := by
      rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl <;>
      rcases le_or_gt 0 t with ht0 | ht0
      · left; rw [abs_of_nonneg ht0]; simp
      · right; rw [abs_of_neg ht0]; push_cast; ring
      · right; rw [abs_of_nonneg ht0]; push_cast; ring
      · left; rw [abs_of_neg ht0]; push_cast; ring
    rcases hcases with hpos | hneg
    · rw [hpos, norm_Gamma_imaginary_sq h2t_pos]; congr 2; ring
    · rw [hneg, show -(((2 * |t| : ℝ) : ℂ) * I) = -((2 * |t| : ℝ) : ℂ) * I by ring,
        hnorm_conj, norm_Gamma_imaginary_sq h2t_pos]; congr 2; ring
  have hratio : Real.cosh (Real.pi * |t|) ^ 2 / Real.sinh (2 * Real.pi * |t|) ≤ 1 := by
    have hy : 1 ≤ Real.pi * |t| := by nlinarith only [ht, Real.pi_gt_three]
    have hs2 : Real.sinh (2 * Real.pi * |t|) = 2 * Real.sinh (Real.pi * |t|) * Real.cosh (Real.pi * |t|) := by
      rw [show 2 * Real.pi * |t| = 2 * (Real.pi * |t|) by ring, Real.sinh_two_mul]
    have hsp : 0 < Real.sinh (Real.pi * |t|) := Real.sinh_pos_iff.mpr (by linarith only [hy])
    have hcp : 0 < Real.cosh (Real.pi * |t|) := Real.cosh_pos _
    rw [hs2, div_le_iff₀ (by positivity)]
    have hexp : 2 ≤ Real.exp (Real.pi * |t|) := by linarith only [Real.add_one_le_exp (Real.pi * |t|), hy]
    have hexp_neg : Real.exp (-(Real.pi * |t|)) ≤ 1 / 2 := by
      rw [Real.exp_neg]; exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith only [hexp])
    have hsc : Real.cosh (Real.pi * |t|) ≤ 2 * Real.sinh (Real.pi * |t|) := by
      rw [Real.cosh_eq, Real.sinh_eq]; linarith only [hexp, hexp_neg]
    nlinarith only [hsc, hcp]
  have hbound : ∀ g : ℂ, ‖g‖ ^ 2 = Real.pi / (2 * |t| * Real.sinh (2 * Real.pi * |t|)) →
      ‖4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * g‖ ≤ 8 / Real.sqrt |t| := by
    intro g hg
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    have hsq : ‖4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * g‖ ^ 2 ≤ (8 / Real.sqrt |t|) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, hcosh_norm, mul_pow, mul_pow, hg, div_pow,
        Real.sq_sqrt ht_pos.le]
      have hsh : 0 < Real.sinh (2 * Real.pi * |t|) := Real.sinh_pos_iff.mpr (by positivity)
      calc (4 : ℝ) ^ 2 * Real.cosh (Real.pi * |t|) ^ 2 * (Real.pi / (2 * |t| * Real.sinh (2 * Real.pi * |t|)))
          = (8 * Real.pi / |t|) * (Real.cosh (Real.pi * |t|) ^ 2 / Real.sinh (2 * Real.pi * |t|)) := by
              field_simp [ht_pos.ne', hsh.ne']; ring
        _ ≤ (8 * Real.pi / |t|) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
        _ ≤ 8 ^ 2 / |t| := by
              rw [mul_one]
              exact div_le_div_of_nonneg_right (by nlinarith only [Real.pi_lt_four]) ht_pos.le
    simpa only [pow_two] using hsq
  refine ⟨hbound _ ?_, hbound _ ?_⟩
  · simpa using hgam_eq (-1) (by norm_num)
  · simpa using hgam_eq 1 (by norm_num)

private def scsKRemF (a : ℝ) (w : ℂ) : ℂ :=
  (Complex.exp (-(a : ℂ) * Complex.exp w) - 1) * (Complex.exp (-(a : ℂ) * Complex.exp (-w)) - 1)

private def scsKRemF' (a : ℝ) (w : ℂ) : ℂ :=
  -((a : ℂ) * Complex.exp w * Complex.exp (-(a : ℂ) * Complex.exp w)) *
      (Complex.exp (-(a : ℂ) * Complex.exp (-w)) - 1) +
    (Complex.exp (-(a : ℂ) * Complex.exp w) - 1) *
      ((a : ℂ) * Complex.exp (-w) * Complex.exp (-(a : ℂ) * Complex.exp (-w)))

private theorem hasDerivAt_scsKRemF (a : ℝ) (w : ℂ) :
    HasDerivAt (scsKRemF a) (scsKRemF' a w) w := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-(a : ℂ) * Complex.exp z) - 1)
      (-((a : ℂ) * Complex.exp w * Complex.exp (-(a : ℂ) * Complex.exp w))) w := by
    have hd := ((Complex.hasDerivAt_exp w).const_mul (-(a : ℂ))).cexp.sub_const 1
    convert hd using 1; ring
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-(a : ℂ) * Complex.exp (-z)) - 1)
      ((a : ℂ) * Complex.exp (-w) * Complex.exp (-(a : ℂ) * Complex.exp (-w))) w := by
    have hd := ((((hasDerivAt_neg w).cexp).const_mul (-(a : ℂ))).cexp).sub_const 1
    convert hd using 1; ring
  exact h1.mul h2

private theorem norm_cexp_edge_bounds {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ Real.cos θ) (u : ℝ) :
    ‖Complex.exp (-(a : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * I))‖ =
      Real.exp (-a * Real.exp u * Real.cos θ) ∧
    ‖Complex.exp (-(a : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * I)) - 1‖ ≤ a * Real.exp u ∧
    ‖Complex.exp (-(a : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * I)) - 1‖ ≤ 2 := by
  have hre : (Complex.exp ((u : ℂ) + (θ : ℂ) * I)).re = Real.exp u * Real.cos θ := by
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
  have hre_arg : (-(a : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * I)).re = -a * Real.exp u * Real.cos θ := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero, hre]; ring
  have hnorm_e : ‖Complex.exp (-(a : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * I))‖ =
      Real.exp (-a * Real.exp u * Real.cos θ) := by
    rw [Complex.norm_exp, hre_arg]
  have hnp : (-(a : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * I)).re ≤ 0 := by
    rw [hre_arg]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)) hθ
  refine ⟨hnorm_e, ?_, ?_⟩
  · refine (norm_cexp_sub_one_of_re_nonpos hnp).trans_eq ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, Complex.norm_exp]
    simp [Complex.add_re]
  · refine (norm_sub_le _ _).trans ?_
    rw [hnorm_e, norm_one]
    have : Real.exp (-a * Real.exp u * Real.cos θ) ≤ 1 := Real.exp_le_one_iff.mpr (by rwa [← hre_arg])
    linarith only [this]

private theorem norm_scsKRemF'_nonneg_le {a θ u : ℝ} (ha : 0 < a) (hθ : 0 < Real.cos θ) (hu : 0 ≤ u) :
    ‖scsKRemF' a ((u : ℂ) + (θ : ℂ) * I)‖ ≤
      a ^ 2 * min 1 ((a * Real.cos θ)⁻¹ * Real.exp (-u)) +
        min (a ^ 2) (2 * a * Real.exp (-u)) := by
  have hθ' : 0 ≤ Real.cos (-θ) := by rw [Real.cos_neg]; exact hθ.le
  have hb1 := norm_cexp_edge_bounds ha.le hθ.le u
  have hb2 := norm_cexp_edge_bounds ha.le hθ' (-u)
  have hneg : -((u : ℂ) + (θ : ℂ) * I) = ((-u : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * I := by push_cast; ring
  have hnorm_exp_u : ‖Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ = Real.exp u := by
    rw [Complex.norm_exp]; simp [Complex.add_re]
  have hnorm_exp_nu : ‖Complex.exp ((-u : ℝ) + (-θ : ℝ) * I)‖ = Real.exp (-u) := by
    rw [Complex.norm_exp]; simp [Complex.add_re]
  unfold scsKRemF'
  rw [hneg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      hnorm_exp_u, hb1.1]
    have h1 : a * Real.exp u * Real.exp (-a * Real.exp u * Real.cos θ) *
        ‖Complex.exp (-(a : ℂ) * Complex.exp (((-u : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * I)) - 1‖ ≤
        a ^ 2 * Real.exp (-(a * Real.cos θ * Real.exp u)) := by
      calc _ ≤ a * Real.exp u * Real.exp (-a * Real.exp u * Real.cos θ) * (a * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left hb2.2.1 (by positivity)
        _ = a ^ 2 * Real.exp (-(a * Real.cos θ * Real.exp u)) := by
            have hcancel : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have harg : -a * Real.exp u * Real.cos θ = -(a * Real.cos θ * Real.exp u) := by ring
            rw [harg]
            calc a * Real.exp u * Real.exp (-(a * Real.cos θ * Real.exp u)) * (a * Real.exp (-u))
                = a ^ 2 * Real.exp (-(a * Real.cos θ * Real.exp u)) * (Real.exp u * Real.exp (-u)) := by ring
              _ = a ^ 2 * Real.exp (-(a * Real.cos θ * Real.exp u)) := by rw [hcancel, mul_one]
    refine h1.trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (sq_nonneg a))
    · have hnn : 0 ≤ a * Real.cos θ * Real.exp u := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith only [hnn])
    · have hy : 0 < a * Real.cos θ * Real.exp u := by positivity
      have hexp : a * Real.cos θ * Real.exp u ≤ Real.exp (a * Real.cos θ * Real.exp u) := by
        linarith only [Real.add_one_le_exp (a * Real.cos θ * Real.exp u)]
      rw [Real.exp_neg]
      calc (Real.exp (a * Real.cos θ * Real.exp u))⁻¹
          ≤ (a * Real.cos θ * Real.exp u)⁻¹ := inv_anti₀ hy hexp
        _ = (a * Real.cos θ)⁻¹ * Real.exp (-u) := by rw [mul_inv, Real.exp_neg]
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      hnorm_exp_nu, hb2.1]
    have he1 : Real.exp (-a * Real.exp (-u) * Real.cos (-θ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)) hθ')
    refine le_min ?_ ?_
    · calc ‖Complex.exp (-(a : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * I)) - 1‖ *
            (a * Real.exp (-u) * Real.exp (-a * Real.exp (-u) * Real.cos (-θ)))
          ≤ (a * Real.exp u) * (a * Real.exp (-u) * 1) :=
            mul_le_mul hb1.2.1 (mul_le_mul_of_nonneg_left he1 (by positivity)) (by positivity) (by positivity)
        _ = a ^ 2 * (Real.exp u * Real.exp (-u)) := by ring
        _ = a ^ 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · calc ‖Complex.exp (-(a : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * I)) - 1‖ *
            (a * Real.exp (-u) * Real.exp (-a * Real.exp (-u) * Real.cos (-θ)))
          ≤ 2 * (a * Real.exp (-u) * 1) :=
            mul_le_mul hb1.2.2 (mul_le_mul_of_nonneg_left he1 (by positivity)) (by positivity) (by norm_num)
        _ = 2 * a * Real.exp (-u) := by ring

private theorem integral_Ioi_min_exp_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    IntegrableOn (fun u : ℝ => min 1 (b⁻¹ * Real.exp (-u))) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), min 1 (b⁻¹ * Real.exp (-u))) ≤ 1 - Real.log b := by
  let U : ℝ := -Real.log b
  have hU : 0 ≤ U := neg_nonneg.mpr (Real.log_nonpos hb.le hb1)
  have hInt_exp : IntegrableOn (fun u : ℝ => b⁻¹ * Real.exp (-u)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun (fun u _ => by simp) measurableSet_Ioi
      |>.const_mul b⁻¹
  have hInt : IntegrableOn (fun u : ℝ => min 1 (b⁻¹ * Real.exp (-u))) (Set.Ioi 0) :=
    hInt_exp.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
      exact min_le_right _ _)
  refine ⟨hInt, ?_⟩
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 U ∪ Set.Ioi U := (Set.Ioc_union_Ioi_eq_Ioi hU).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) U) (Set.Ioi U) := Set.Ioc_disjoint_Ioi_same
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi (hInt.mono_set Set.Ioc_subset_Ioi_self)
    (hInt.mono_set (Set.Ioi_subset_Ioi hU))]
  have h1 : (∫ u in Set.Ioc (0 : ℝ) U, min 1 (b⁻¹ * Real.exp (-u))) ≤ U := by
    have hle : (∫ u in Set.Ioc (0 : ℝ) U, min 1 (b⁻¹ * Real.exp (-u))) ≤ ∫ _ in Set.Ioc (0 : ℝ) U, (1 : ℝ) :=
      setIntegral_mono_on (hInt.mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) measurableSet_Ioc
        (fun u _ => min_le_left _ _)
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hU, sub_zero]
  have h2 : (∫ u in Set.Ioi U, min 1 (b⁻¹ * Real.exp (-u))) ≤ 1 := by
    have hle : (∫ u in Set.Ioi U, min 1 (b⁻¹ * Real.exp (-u))) ≤ ∫ u in Set.Ioi U, b⁻¹ * Real.exp (-u) :=
      setIntegral_mono_on (hInt.mono_set (Set.Ioi_subset_Ioi hU))
        (hInt_exp.mono_set (Set.Ioi_subset_Ioi hU)) measurableSet_Ioi (fun u _ => min_le_right _ _)
    refine hle.trans_eq ?_
    rw [integral_const_mul]
    have hev : (∫ u in Set.Ioi U, Real.exp (-u)) = Real.exp (-U) := by
      have h := integral_exp_mul_Ioi (a := -1) (by norm_num) U
      simpa only [neg_one_mul, div_neg, div_one, neg_neg] using h
    rw [hev, show -U = Real.log b by dsimp only [U]; ring, Real.exp_log hb, inv_mul_cancel₀ hb.ne']
  linarith only [h1, h2]

set_option maxHeartbeats 1600000 in
/-- Sharp `r7BesselK (t : ℂ) x` decomposition for `|t| ≥ 1/2` and `0 < x ≤ 2`:
leading pure-phase Gamma pair with `O(|t|⁻¹/²)` coefficients plus remainder
`O(x^2 (1 + |log x| + log(1 + |t|)) / |t|)`! -/
theorem r7BesselK_sharp_decomp :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (t x : ℝ), (1 / 2 : ℝ) ≤ |t| → 0 < x → x ≤ 2 →
      r7BesselK (t : ℂ) x =
        scsKPosCoeff t * ((x / 2 : ℝ) : ℂ) ^ (((2 * t : ℝ) : ℂ) * I) +
        scsKNegCoeff t * ((x / 2 : ℝ) : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I)) +
        scsKRem t x ∧
      ‖scsKPosCoeff t‖ ≤ 8 / Real.sqrt |t| ∧
      ‖scsKNegCoeff t‖ ≤ 8 / Real.sqrt |t| ∧
      ‖scsKRem t x‖ ≤ C_K * x ^ 2 * (1 + |Real.log x| + Real.log (1 + |t|)) / |t| := by
  refine ⟨64 * Real.exp 1, by positivity, ?_⟩
  intro t x ht hx hx2
  have heq : r7BesselK (t : ℂ) x =
      scsKPosCoeff t * ((x / 2 : ℝ) : ℂ) ^ (((2 * t : ℝ) : ℂ) * I) +
      scsKNegCoeff t * ((x / 2 : ℝ) : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I)) +
      scsKRem t x := by unfold scsKRem; ring
  obtain ⟨hc1, hc2⟩ := norm_scsK_coeffs_le ht
  refine ⟨heq, hc1, hc2, ?_⟩
  -- Bound `‖scsKRem t x‖` using `eisensteinBesselK_imaginary_eq_gamma_pair_add_remainder` + horizontal contour shift + 1 IBP!
  let a : ℝ := x / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith only [hx2]
  let s : ℝ := 2 * |t|
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith only [ht]
  have hs0 : 0 < s := by linarith only [hs1]
  have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht; linarith
  have h2t_ne : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht_ne
  have hrem_eq : scsKRem t x =
      4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) *
        ∫ u : ℝ, scsKRemF a (u : ℂ) * Complex.exp ((s : ℂ) * I * (u : ℂ)) := by
    have hK := eisensteinBesselK_imaginary_eq_gamma_pair_add_remainder (a := a) (t := 2 * t) ha h2t_ne
    have h2a : 2 * a = x := by dsimp only [a]; ring
    have h2it : 2 * I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
    unfold scsKRem r7BesselK scsKPosCoeff scsKNegCoeff
    rw [h2it, ← h2a, hK]
    have hcan :
        8 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) *
          ((1 / 2 : ℂ) * ((a : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I)) * Complex.Gamma (((2 * t : ℝ) : ℂ) * I) +
              (a : ℂ) ^ (((2 * t : ℝ) : ℂ) * I) * Complex.Gamma (-(((2 * t : ℝ) : ℂ) * I))) +
            (1 / 2 : ℂ) * ∫ u : ℝ, scsKRemF a (u : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * I * (u : ℂ))) -
        (4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * Complex.Gamma (-(((2 * t : ℝ) : ℂ) * I)) *
            (a : ℂ) ^ (((2 * t : ℝ) : ℂ) * I) +
          4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * Complex.Gamma (((2 * t : ℝ) : ℂ) * I) *
            (a : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I))) =
        4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) *
          ∫ u : ℝ, scsKRemF a (u : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * I * (u : ℂ)) := by ring
    have h2a2 : (2 * a / 2 : ℝ) = a := by ring
    rw [h2a2]
    -- Use evenness of `scsKRemF a u` to replace `2 * t` by `s = 2 * |t|`!
    have heven : (∫ u : ℝ, scsKRemF a (u : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * I * (u : ℂ))) =
        ∫ u : ℝ, scsKRemF a (u : ℂ) * Complex.exp ((s : ℂ) * I * (u : ℂ)) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · dsimp only [s]; rw [abs_of_nonneg ht0]
      · have hch := Measure.integral_comp_mul_left
            (g := fun u : ℝ => scsKRemF a (u : ℂ) * Complex.exp ((s : ℂ) * I * (u : ℂ))) (-1 : ℝ)
        simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hch
        rw [← hch]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        have hF : scsKRemF a ((-u : ℝ) : ℂ) = scsKRemF a (u : ℂ) := by
          unfold scsKRemF; push_cast; rw [neg_neg]; ring
        have hs' : (s : ℂ) = -((2 * t : ℝ) : ℂ) := by dsimp only [s]; rw [abs_of_neg ht0]; push_cast; ring
        dsimp only; rw [hF, hs']; congr 2; push_cast; ring
    rw [← heven]; exact hcan
  -- Shift contour horizontally to `θ = π/2 - arctan(1 / (1 + s))`!
  let d : ℝ := 1 / (1 + s)
  let θ : ℝ := Real.pi / 2 - Real.arctan d
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_le1 : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hs1])
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Real.arctan_lt_pi_div_two d).le
  have hθ_lt : θ < Real.pi / 2 := by
    have := Real.arctan_strictMono hd_pos; rw [Real.arctan_zero] at this; dsimp only [θ]; linarith
  have hCos_ge : d / 2 ≤ Real.cos θ := by
    have hsq : Real.sqrt (1 + d ^ 2) ≤ 2 := by
      have hd2 : d ^ 2 ≤ 1 := by nlinarith only [hd_pos, hd_le1]
      have hr := Real.sq_sqrt (show 0 ≤ 1 + d ^ 2 by positivity)
      nlinarith only [hd2, hr, Real.sqrt_nonneg (1 + d ^ 2)]
    dsimp only [θ]; rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
    exact div_le_div_of_nonneg_left hd_pos.le (by positivity) hsq
  have hCos_pos : 0 < Real.cos θ := (half_pos hd_pos).trans_le hCos_ge
  have hCos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hExp_sθ : Real.exp (-s * θ) ≤ Real.exp 1 * Real.exp (-(Real.pi * s) / 2) := by
    have hsd : s * d ≤ 1 := by dsimp only [d]; rw [mul_one_div]; exact (div_le_one (by positivity)).mpr (by linarith)
    have harc := mul_le_mul_of_nonneg_left (Real.arctan_le_self hd_pos.le) hs0.le
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp only [θ]; nlinarith only [harc, hsd]
  -- Pointwise exponential decay of `scsKRemF a (u + i v)` for `v ∈ [0, θ]`
  have hF_decay : ∀ u v : ℝ, v ∈ Set.Icc 0 θ →
      ‖scsKRemF a ((u : ℂ) + (v : ℂ) * I) * Complex.exp ((s : ℂ) * I * ((u : ℂ) + (v : ℂ) * I))‖ ≤
        (2 * a) * Real.exp (-|u|) := by
    intro u v hv
    have hvCos : 0 ≤ Real.cos v :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hv.1, Real.pi_pos], hv.2.trans hθ_lt.le⟩
    have hvCos' : 0 ≤ Real.cos (-v) := by rw [Real.cos_neg]; exact hvCos
    have hph : ‖Complex.exp ((s : ℂ) * I * ((u : ℂ) + (v : ℂ) * I))‖ = Real.exp (-s * v) := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    have hneg : -((u : ℂ) + (v : ℂ) * I) = ((-u : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * I := by push_cast; ring
    have h1 : ‖scsKRemF a ((u : ℂ) + (v : ℂ) * I)‖ ≤ 2 * a * Real.exp (-|u|) := by
      unfold scsKRemF; rw [hneg, norm_mul]
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
        exact (mul_le_mul (norm_cexp_edge_bounds ha.le hvCos u).2.2
          (norm_cexp_edge_bounds ha.le hvCos' (-u)).2.1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      · rw [abs_of_neg hu0, neg_neg]
        exact (mul_le_mul (norm_cexp_edge_bounds ha.le hvCos u).2.1
          (norm_cexp_edge_bounds ha.le hvCos' (-u)).2.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [norm_mul, hph]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith only [hs0, hv.1])))
  have hInt_exp_abs : Integrable (fun u : ℝ => Real.exp (-|u|)) := by
    have hpos : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun (fun u _ => by simp) measurableSet_Ioi
    have hneg : IntegrableOn (fun u : ℝ => Real.exp u) (Set.Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).congr_fun (fun u _ => by simp) measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨hneg.congr_fun (fun u hu => by rw [abs_of_nonpos hu, neg_neg]) measurableSet_Iic,
      hpos.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi⟩
  have hshift :
      (∫ u : ℝ, scsKRemF a (u : ℂ) * Complex.exp ((s : ℂ) * I * (u : ℂ))) =
        ∫ u : ℝ, scsKRemF a ((u : ℂ) + (θ : ℂ) * I) * Complex.exp ((s : ℂ) * I * ((u : ℂ) + (θ : ℂ) * I)) := by
    let F (z : ℂ) : ℂ := scsKRemF a z * Complex.exp ((s : ℂ) * I * z)
    have hF_diff : Differentiable ℂ F := fun z =>
      ((hasDerivAt_scsKRemF a z).mul (((hasDerivAt_id z).const_mul ((s : ℂ) * I)).cexp)).differentiableAt
    have hInt0 : Integrable (fun u : ℝ => F (u : ℂ)) :=
      (hInt_exp_abs.const_mul (2 * a)).mono' (hF_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          simpa only [F, Complex.ofReal_zero, zero_mul, add_zero] using hF_decay u 0 ⟨le_rfl, hθ0⟩)
    have hIntθ : Integrable (fun u : ℝ => F ((u : ℂ) + (θ : ℂ) * I)) :=
      (hInt_exp_abs.const_mul (2 * a)).mono'
        (hF_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => hF_decay u θ ⟨hθ0, le_rfl⟩)
    have hlim : ∀ l : Filter ℝ, Tendsto (fun u : ℝ => |u|) l atTop →
        Tendsto (fun u : ℝ => (2 * a) * Real.exp (-|u|)) l (𝓝 0) := fun l hl => by
      have h1 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)).const_mul (2 * a)
      rw [mul_zero] at h1; exact h1
    exact integral_horizontal_strip_eq F hθ0 hF_diff.differentiableOn hInt0 hIntθ
      (fun u => (2 * a) * Real.exp (-|u|)) hF_decay
      (hlim atTop tendsto_abs_atTop_atTop) (hlim atBot tendsto_abs_atBot_atTop)
  -- Integrate by parts once on the shifted line!
  let G (u : ℝ) : ℂ := scsKRemF a ((u : ℂ) + (θ : ℂ) * I) * Complex.exp ((s : ℂ) * I * ((u : ℂ) + (θ : ℂ) * I))
  let D (u : ℝ) : ℂ := scsKRemF' a ((u : ℂ) + (θ : ℂ) * I) * Complex.exp ((s : ℂ) * I * ((u : ℂ) + (θ : ℂ) * I))
  have hG_int : Integrable G :=
    (hInt_exp_abs.const_mul (2 * a)).mono' (by unfold G scsKRemF; fun_prop)
      (Filter.Eventually.of_forall fun u => hF_decay u θ ⟨hθ0, le_rfl⟩)
  -- Bound `∫ ‖scsKRemF' a (u + i θ)‖` using `norm_scsKRemF'_nonneg_le` + `integral_Ioi_min_exp_le`!
  let M_maj (u : ℝ) : ℝ :=
    a ^ 2 * min 1 ((a * Real.cos θ)⁻¹ * Real.exp (-|u|)) + min (a ^ 2) (2 * a * Real.exp (-|u|))
  have hM_pt : ∀ u : ℝ, ‖scsKRemF' a ((u : ℂ) + (θ : ℂ) * I)‖ ≤ M_maj u := fun u => by
    rcases le_or_gt 0 u with hu0 | hu0
    · simpa only [M_maj, abs_of_nonneg hu0] using norm_scsKRemF'_nonneg_le ha hCos_pos hu0
    · have hodd : scsKRemF' a (-((u : ℂ) + (θ : ℂ) * I)) = -scsKRemF' a ((u : ℂ) + (θ : ℂ) * I) := by
        unfold scsKRemF'; rw [neg_neg]; ring
      have hneg : -((u : ℂ) + (θ : ℂ) * I) = ((-u : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * I := by push_cast; ring
      have h := norm_scsKRemF'_nonneg_le (u := -u) (θ := -θ) ha (by rw [Real.cos_neg]; exact hCos_pos) (by linarith only [hu0])
      rw [← hneg, hodd, norm_neg, Real.cos_neg] at h
      simpa only [M_maj, abs_of_neg hu0] using h
  have hM_int_pos : IntegrableOn M_maj (Set.Ioi 0) ∧
      (∫ u in Set.Ioi (0 : ℝ), M_maj u) ≤ a ^ 2 * (3 - Real.log (a * Real.cos θ) - 2 * Real.log a) := by
    have hb_pos : 0 < a * Real.cos θ := mul_pos ha hCos_pos
    have hb_le1 : a * Real.cos θ ≤ 1 := mul_le_one₀ ha1 hCos_pos.le hCos_le1
    obtain ⟨hi1, hbd1⟩ := integral_Ioi_min_exp_le hb_pos hb_le1
    obtain ⟨hi2, hbd2⟩ := integral_Ioi_min_exp_le ha ha1
    have hM_eq : ∀ u ∈ Set.Ioi (0 : ℝ), M_maj u =
        a ^ 2 * min 1 ((a * Real.cos θ)⁻¹ * Real.exp (-u)) +
        a ^ 2 * min 1 (a⁻¹ * (2 * Real.exp (-u))) := fun u hu => by
      dsimp only [M_maj]; rw [abs_of_pos hu]; congr 1
      have hmin : min (a ^ 2) (2 * a * Real.exp (-u)) = a ^ 2 * min 1 (a⁻¹ * (2 * Real.exp (-u))) := by
        rw [mul_min_of_nonneg _ _ (sq_nonneg a), mul_one]
        congr 1; field_simp [ha.ne']
      exact hmin
    have hInt2_le : IntegrableOn (fun u : ℝ => min (a ^ 2) (2 * a * Real.exp (-u))) (Set.Ioi 0) ∧
        (∫ u in Set.Ioi (0 : ℝ), min (a ^ 2) (2 * a * Real.exp (-u))) ≤ 2 * a ^ 2 * (1 - Real.log a) := by
      have hpt2 : ∀ u ∈ Set.Ioi (0 : ℝ), min (a ^ 2) (2 * a * Real.exp (-u)) ≤
          2 * a ^ 2 * min 1 (a⁻¹ * Real.exp (-u)) := fun u _ => by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        refine min_le_min (by nlinarith only [sq_nonneg a]) ?_
        have heq2 : 2 * a ^ 2 * (a⁻¹ * Real.exp (-u)) = 2 * a * Real.exp (-u) := by field_simp [ha.ne']
        rw [heq2]
      have hi2' : IntegrableOn (fun u : ℝ => min (a ^ 2) (2 * a * Real.exp (-u))) (Set.Ioi 0) :=
        (hi2.const_mul (2 * a ^ 2)).mono' (by fun_prop)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
            rw [Real.norm_of_nonneg (le_min (sq_nonneg a) (by positivity))]; exact hpt2 u hu)
      refine ⟨hi2', (setIntegral_mono_on hi2' (hi2.const_mul (2 * a ^ 2)) measurableSet_Ioi hpt2).trans ?_⟩
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hbd2 (by positivity)
    have hM_int : IntegrableOn M_maj (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hi1.const_mul (a ^ 2)).add hInt2_le.1)
        (fun u hu => by change _ + _ = M_maj u; dsimp only [M_maj]; rw [abs_of_pos hu]) measurableSet_Ioi
    refine ⟨hM_int, ?_⟩
    have heq_int : (∫ u in Set.Ioi (0 : ℝ), M_maj u) =
        (∫ u in Set.Ioi (0 : ℝ), a ^ 2 * min 1 ((a * Real.cos θ)⁻¹ * Real.exp (-u))) +
        (∫ u in Set.Ioi (0 : ℝ), min (a ^ 2) (2 * a * Real.exp (-u))) := by
      rw [← integral_add (hi1.const_mul (a ^ 2)) hInt2_le.1]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by dsimp only [M_maj]; rw [abs_of_pos hu]
    rw [heq_int, integral_const_mul]
    have h1' := mul_le_mul_of_nonneg_left hbd1 (sq_nonneg a)
    nlinarith only [h1', hInt2_le.2, sq_nonneg a]
  have hM_int_all : Integrable M_maj ∧
      (∫ u : ℝ, M_maj u) ≤ 2 * a ^ 2 * (3 - Real.log (a * Real.cos θ) - 2 * Real.log a) := by
    have hMeven : ∀ u : ℝ, M_maj (-u) = M_maj u := fun u => by dsimp only [M_maj]; rw [abs_neg]
    have hIic : IntegrableOn M_maj (Set.Iic 0) ∧ (∫ u in Set.Iic (0 : ℝ), M_maj u) = ∫ u in Set.Ioi (0 : ℝ), M_maj u := by
      have h1 := hM_int_pos.1.comp_neg
      have hpre : -Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext u; simp
      rw [hpre] at h1
      have hIio1 : IntegrableOn M_maj (Set.Iio 0) := h1.congr_fun (fun u _ => hMeven u) measurableSet_Iio
      have h2 := integral_comp_neg_Ioi (f := M_maj) (0 : ℝ)
      rw [neg_zero] at h2
      refine ⟨(integrableOn_Iic_iff_integrableOn_Iio (μ := volume)).mpr hIio1, ?_⟩
      simpa only [hMeven] using h2.symm
    have hall : Integrable M_maj := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      exact ⟨hIic.1, hM_int_pos.1⟩
    refine ⟨hall, ?_⟩
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic.1 hM_int_pos.1, hIic.2]
    linarith only [hM_int_pos.2]
  have hD_pt : ∀ u : ℝ, ‖D u‖ ≤ Real.exp (-s * θ) * M_maj u := fun u => by
    dsimp only [D]
    rw [norm_mul, Complex.norm_exp]
    have hre : ((s : ℂ) * I * ((u : ℂ) + (θ : ℂ) * I)).re = -s * θ := by simp [Complex.mul_re, Complex.mul_im]
    rw [hre, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (hM_pt u) (Real.exp_nonneg _)
  have hD_int : Integrable D :=
    (hM_int_all.1.const_mul (Real.exp (-s * θ))).mono' (by unfold D scsKRemF'; fun_prop)
      (Filter.Eventually.of_forall hD_pt)
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (D u + ((s : ℂ) * I) * G u) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (θ : ℂ) * I) 1 u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((θ : ℂ) * I))
    have h2 : HasDerivAt (fun x : ℝ => scsKRemF a ((x : ℂ) + (θ : ℂ) * I))
        (scsKRemF' a ((u : ℂ) + (θ : ℂ) * I)) u := by
      have h := ((hasDerivAt_scsKRemF a ((u : ℂ) + (θ : ℂ) * I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u h1
      exact h.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply])
    have h3 : HasDerivAt (fun x : ℝ => Complex.exp ((s : ℂ) * I * ((x : ℂ) + (θ : ℂ) * I)))
        (((s : ℂ) * I) * Complex.exp ((s : ℂ) * I * ((u : ℂ) + (θ : ℂ) * I))) u := by
      have := (h1.const_mul ((s : ℂ) * I)).cexp
      convert this using 1; ring
    convert h2.mul h3 using 1; dsimp only [D, G]; ring
  have hG_lim : ∀ l : Filter ℝ, Tendsto (fun u : ℝ => |u|) l atTop → Tendsto G l (𝓝 0) := fun l hl => by
    have h1 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)).const_mul (2 * a)
    rw [mul_zero] at h1
    exact squeeze_zero_norm (fun u => hF_decay u θ ⟨hθ0, le_rfl⟩) h1
  have hFTC : (∫ u : ℝ, D u + ((s : ℂ) * I) * G u) = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hG_deriv (hD_int.add (hG_int.const_mul _))
      (hG_lim atBot tendsto_abs_atBot_atTop) (hG_lim atTop tendsto_abs_atTop_atTop)
    simpa only [sub_self] using h
  rw [integral_add hD_int (hG_int.const_mul _), integral_const_mul] at hFTC
  have hG_ibp : ((s : ℂ) * I) * (∫ u : ℝ, G u) = -(∫ u : ℝ, D u) := eq_neg_of_add_eq_zero_right hFTC
  have hInt_norm : ‖∫ u : ℝ, G u‖ ≤ Real.exp (-s * θ) * (∫ u : ℝ, M_maj u) / s := by
    rw [le_div_iff₀ hs0]
    have h1 : s * ‖∫ u : ℝ, G u‖ = ‖∫ u : ℝ, D u‖ := by
      have := congrArg norm hG_ibp
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, Complex.norm_I, mul_one,
        norm_neg] at this
      exact this
    rw [mul_comm _ s, h1]
    exact (norm_integral_le_integral_norm D).trans
      ((integral_mono hD_int.norm (hM_int_all.1.const_mul _) hD_pt).trans_eq (integral_const_mul _ _))
  -- Combine `4 * cosh(π |t|) * (e * e^(-π s / 2) / s) * (2 a^2 * (3 - log(a cos θ) - log a))`!
  have hcosh_exp : ‖4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ * Real.exp (-(Real.pi * s) / 2) ≤ 4 := by
    rw [norm_mul, Complex.norm_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), ← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos]
    have harg : -(Real.pi * s) / 2 = -(Real.pi * |t|) := by dsimp only [s]; ring
    rw [harg, Real.cosh_eq]
    have h1 : Real.exp (-(Real.pi * |t|)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (Real.pi * |t|) * Real.exp (-(Real.pi * |t|)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : (Real.exp (Real.pi * |t|) + Real.exp (-(Real.pi * |t|))) / 2 * Real.exp (-(Real.pi * |t|)) ≤ 1 := by
      calc _ = (Real.exp (Real.pi * |t|) * Real.exp (-(Real.pi * |t|)) +
                Real.exp (-(Real.pi * |t|)) * Real.exp (-(Real.pi * |t|))) / 2 := by ring
        _ ≤ (1 + 1 * 1) / 2 := by rw [h2]; gcongr
        _ = 1 := by norm_num
    linarith only [h3]
  have hlogs : 3 - Real.log (a * Real.cos θ) - 2 * Real.log a ≤ 8 * (1 + |Real.log x| + Real.log (1 + |t|)) := by
    rw [Real.log_mul ha.ne' hCos_pos.ne']
    have hlog_a : -Real.log a ≤ 1 + |Real.log x| := by
      have ha_eq : Real.log a = Real.log x - Real.log 2 := Real.log_div hx.ne' (by norm_num)
      rw [ha_eq]
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      have habs : -Real.log x ≤ |Real.log x| := neg_le_abs _
      linarith only [hlog2, habs]
    have hlog_cos : -Real.log (Real.cos θ) ≤ 2 + Real.log (1 + |t|) := by
      have h1 : 1 / (4 * (1 + |t|)) ≤ Real.cos θ := by
        refine le_trans ?_ hCos_ge
        dsimp only [d, s]
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [ht])
      have h2 := Real.log_le_log (by positivity) h1
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity)] at h2
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith only [Real.log_two_lt_d9]
      linarith only [h2, hlog4]
    have hlog_t_nn : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith only [ht])
    linarith only [hlog_a, hlog_cos, hlog_t_nn, abs_nonneg (Real.log x)]
  rw [hrem_eq, hshift, norm_mul]
  calc ‖4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ * ‖∫ u : ℝ, G u‖
      ≤ ‖4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ * (Real.exp (-s * θ) * (∫ u : ℝ, M_maj u) / s) :=
        mul_le_mul_of_nonneg_left hInt_norm (norm_nonneg _)
    _ ≤ ‖4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ *
          ((Real.exp 1 * Real.exp (-(Real.pi * s) / 2)) *
            (2 * a ^ 2 * (3 - Real.log (a * Real.cos θ) - 2 * Real.log a)) / s) := by
        gcongr
        exact hM_int_all.2
    _ = (‖4 * Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ * Real.exp (-(Real.pi * s) / 2)) *
          (Real.exp 1 * (2 * a ^ 2 * (3 - Real.log (a * Real.cos θ) - 2 * Real.log a)) / s) := by ring
    _ ≤ 4 * (Real.exp 1 * (2 * (x / 2) ^ 2 * (8 * (1 + |Real.log x| + Real.log (1 + |t|)))) / (2 * |t|)) := by
        have h3_nn : 0 ≤ 3 - Real.log (a * Real.cos θ) - 2 * Real.log a := by
          have : Real.log (a * Real.cos θ) ≤ 0 := Real.log_nonpos (by positivity) (mul_le_one₀ ha1 hCos_pos.le hCos_le1)
          have : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1
          linarith
        dsimp only [s, a]
        gcongr
    _ ≤ 64 * Real.exp 1 * x ^ 2 * (1 + |Real.log x| + Real.log (1 + |t|)) / |t| := by
        have hpos_rhs : 0 ≤ Real.exp 1 * x ^ 2 * (1 + |Real.log x| + Real.log (1 + |t|)) / |t| := by
          have : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith only [ht])
          positivity
        calc 4 * (Real.exp 1 * (2 * (x / 2) ^ 2 * (8 * (1 + |Real.log x| + Real.log (1 + |t|)))) / (2 * |t|))
            = 8 * (Real.exp 1 * x ^ 2 * (1 + |Real.log x| + Real.log (1 + |t|)) / |t|) := by ring
          _ ≤ 64 * (Real.exp 1 * x ^ 2 * (1 + |Real.log x| + Real.log (1 + |t|)) / |t|) := by linarith only [hpos_rhs]
          _ = _ := by ring

/-! ### 3. 1D Van der Corput second-derivative oscillatory integral bound -/

set_option maxHeartbeats 800000 in
/-- One-sided Van der Corput first-derivative lemma when `φ'` is monotonic and `≥ μ > 0`. -/
private theorem vdc_monotone_pos {a b μ M₀ M₁ : ℝ} (hab : a ≤ b) (hμ : 0 < μ) (hM₀ : 0 ≤ M₀)
    {f : ℝ → ℂ} {φ : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 2 φ)
    (hf0 : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ M₀) (hf1 : ∀ x ∈ Set.Icc a b, ‖deriv f x‖ ≤ M₁)
    (hφ' : ∀ x ∈ Set.Icc a b, μ ≤ deriv φ x) (hφ'' : ∀ x ∈ Set.Icc a b, 0 ≤ deriv (deriv φ) x) :
    ‖∫ x in a..b, f x * Complex.exp (I * (φ x : ℂ))‖ ≤ (3 * M₀ + (b - a) * M₁) / μ := by
  let g (x : ℝ) : ℂ := f x / (I * ((deriv φ x : ℝ) : ℂ))
  let E (x : ℝ) : ℂ := Complex.exp (I * (φ x : ℂ))
  have hφ_d1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hφ_ne : ∀ x ∈ Set.Icc a b, ((deriv φ x : ℝ) : ℂ) ≠ 0 := fun x hx =>
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hμ (hφ' x hx)).ne'
  have hE_deriv : ∀ x : ℝ, HasDerivAt E (I * ((deriv φ x : ℝ) : ℂ) * E x) x := fun x => by
    have h1 := ((hφ.differentiable (by norm_num) x).hasDerivAt.ofReal_comp).const_mul I
    simpa only [E, mul_comm (E x)] using h1.cexp
  have hg_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt g
      ((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
        (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) x := fun x hx => by
    have h1 := (hf.differentiable (by simp) x).hasDerivAt
    have h2 := ((hφ_d1.differentiable (by simp) x).hasDerivAt.ofReal_comp).const_mul I
    have h3 := h1.div h2 (mul_ne_zero Complex.I_ne_zero (hφ_ne x hx))
    convert h3 using 1
    field_simp [Complex.I_ne_zero, hφ_ne x hx]
  have hprod_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => g y * E y)
        (f x * E x +
          ((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
            (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) * E x) x := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx
    have h := (hg_deriv x hx).mul (hE_deriv x)
    convert h using 1
    dsimp only [g]
    field_simp [Complex.I_ne_zero, hφ_ne x hx]; ring
  have hCont_fE : ContinuousOn (fun x => f x * E x) (Set.uIcc a b) :=
    (hf.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous)))).continuousOn
  have hCont_rem : ContinuousOn (fun x =>
      ((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
        (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) * E x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hc_num : Continuous (fun x : ℝ =>
        deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) :=
      ((hf.continuous_deriv le_rfl).mul (Complex.continuous_ofReal.comp hφ_d1.continuous)).sub
        (hf.continuous.mul (Complex.continuous_ofReal.comp (hφ_d1.continuous_deriv le_rfl)))
    have hc_den : Continuous (fun x : ℝ => I * (((deriv φ x : ℝ) : ℂ) ^ 2)) :=
      continuous_const.mul ((Complex.continuous_ofReal.comp hφ_d1.continuous).pow 2)
    have hc_E : Continuous E :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
    exact (hc_num.continuousOn.div hc_den.continuousOn
      fun x hx => mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (hφ_ne x hx))).mul hc_E.continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) hprod_deriv
    (hCont_fE.add hCont_rem).intervalIntegrable
  rw [intervalIntegral.integral_add hCont_fE.intervalIntegrable hCont_rem.intervalIntegrable] at hFTC
  have hEq : (∫ x in a..b, f x * E x) =
      (g b * E b - g a * E a) -
      ∫ x in a..b, ((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
        (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) * E x := eq_sub_of_add_eq hFTC
  have hE_norm : ∀ x, ‖E x‖ = 1 := fun x => by
    dsimp only [E]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hbd_end : ∀ x ∈ Set.Icc a b, ‖g x * E x‖ ≤ M₀ / μ := fun x hx => by
    dsimp only [g]
    rw [norm_mul, hE_norm, mul_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hμ (hφ' x hx))]
    exact div_le_div₀ hM₀ (hf0 x hx) hμ (hφ' x hx)
  have hbd_int : ‖∫ x in a..b, ((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
      (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) * E x‖ ≤ (M₀ + (b - a) * M₁) / μ := by
    have hpt : ∀ x ∈ Set.Icc a b,
        ‖((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
          (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) * E x‖ ≤
        M₁ / μ + M₀ * (deriv (deriv φ) x / (deriv φ x) ^ 2) := fun x hx => by
      have hd_pos : 0 < deriv φ x := lt_of_lt_of_le hμ (hφ' x hx)
      rw [norm_mul, hE_norm, mul_one, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos]
      calc ‖deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)‖ / (deriv φ x) ^ 2
          ≤ (‖deriv f x * ((deriv φ x : ℝ) : ℂ)‖ + ‖f x * ((deriv (deriv φ) x : ℝ) : ℂ)‖) / (deriv φ x) ^ 2 :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)
        _ = ‖deriv f x‖ / deriv φ x + ‖f x‖ * (deriv (deriv φ) x / (deriv φ x) ^ 2) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos hd_pos, abs_of_nonneg (hφ'' x hx)]
            field_simp [hd_pos.ne']
        _ ≤ M₁ / μ + M₀ * (deriv (deriv φ) x / (deriv φ x) ^ 2) := by
            exact add_le_add (div_le_div₀ ((norm_nonneg _).trans (hf1 x hx)) (hf1 x hx) hμ (hφ' x hx))
              (mul_le_mul_of_nonneg_right (hf0 x hx) (div_nonneg (hφ'' x hx) (sq_nonneg _)))
    have hinv_ftc : (∫ x in a..b, deriv (deriv φ) x / (deriv φ x) ^ 2) = (deriv φ a)⁻¹ - (deriv φ b)⁻¹ := by
      have hd : ∀ x ∈ Set.uIcc a b,
          HasDerivAt (fun y => -(deriv φ y)⁻¹) (deriv (deriv φ) x / (deriv φ x) ^ 2) x := fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        have hd_ne : deriv φ x ≠ 0 := (lt_of_lt_of_le hμ (hφ' x hx)).ne'
        have h := ((hφ_d1.differentiable (by simp) x).hasDerivAt.inv hd_ne).neg
        convert h using 1; ring
      have hc : ContinuousOn (fun x => deriv (deriv φ) x / (deriv φ x) ^ 2) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact (hφ_d1.continuous_deriv le_rfl).continuousOn.div
          (hφ_d1.continuous.pow 2).continuousOn fun x hx => pow_ne_zero 2 (lt_of_lt_of_le hμ (hφ' x hx)).ne'
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      linarith only [h]
    have hMaj_int : IntervalIntegrable (fun x => M₁ / μ + M₀ * (deriv (deriv φ) x / (deriv φ x) ^ 2)) volume a b := by
      refine intervalIntegrable_const.add ?_
      have hc : ContinuousOn (fun x => deriv (deriv φ) x / (deriv φ x) ^ 2) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact (hφ_d1.continuous_deriv le_rfl).continuousOn.div
          (hφ_d1.continuous.pow 2).continuousOn fun x hx => pow_ne_zero 2 (lt_of_lt_of_le hμ (hφ' x hx)).ne'
      exact (hc.const_mul M₀).intervalIntegrable
    calc ‖∫ x in a..b, ((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
            (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) * E x‖
        ≤ ∫ x in a..b, ‖((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
            (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) * E x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ x in a..b, (M₁ / μ + M₀ * (deriv (deriv φ) x / (deriv φ x) ^ 2)) :=
          intervalIntegral.integral_mono_on hab hCont_rem.norm.intervalIntegrable hMaj_int hpt
      _ = (b - a) * (M₁ / μ) + M₀ * ((deriv φ a)⁻¹ - (deriv φ b)⁻¹) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((ContinuousOn.const_mul (by
              rw [Set.uIcc_of_le hab]
              exact (hφ_d1.continuous_deriv le_rfl).continuousOn.div
                (hφ_d1.continuous.pow 2).continuousOn fun x hx => pow_ne_zero 2 (lt_of_lt_of_le hμ (hφ' x hx)).ne') M₀).intervalIntegrable),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hinv_ftc]
      _ ≤ (b - a) * (M₁ / μ) + M₀ * (1 / μ) := by
          have ha_inv : (deriv φ a)⁻¹ ≤ 1 / μ := by
            rw [one_div]; exact inv_anti₀ hμ (hφ' a ⟨le_rfl, hab⟩)
          have hb_inv : 0 ≤ (deriv φ b)⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hμ (hφ' b ⟨hab, le_rfl⟩)).le
          nlinarith only [ha_inv, hb_inv, hM₀]
      _ = (M₀ + (b - a) * M₁) / μ := by ring
  rw [hEq]
  calc ‖g b * E b - g a * E a - _‖
      ≤ ‖g b * E b‖ + ‖g a * E a‖ + ‖∫ x in a..b, _‖ := by
        linarith only [norm_sub_le (g b * E b - g a * E a)
          (∫ x in a..b, ((deriv f x * ((deriv φ x : ℝ) : ℂ) - f x * ((deriv (deriv φ) x : ℝ) : ℂ)) /
            (I * (((deriv φ x : ℝ) : ℂ) ^ 2))) * E x), norm_sub_le (g b * E b) (g a * E a)]
    _ ≤ M₀ / μ + M₀ / μ + (M₀ + (b - a) * M₁) / μ := by
        exact add_le_add (add_le_add (hbd_end b ⟨hab, le_rfl⟩) (hbd_end a ⟨le_rfl, hab⟩)) hbd_int
    _ = (3 * M₀ + (b - a) * M₁) / μ := by ring

set_option maxHeartbeats 800000 in
/-- 1D Van der Corput second-derivative bound (`|φ''| ≥ c > 0` on `[a, b]`):
`‖∫ x in a..b, f x * exp (I * φ x)‖ ≤ (8 / √c) * (M₀ + (b - a) * M₁)`! -/
theorem vdc_second_deriv {a b c M₀ M₁ : ℝ} (hab : a ≤ b) (hc : 0 < c) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {f : ℝ → ℂ} {φ : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 2 φ)
    (hf0 : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ M₀) (hf1 : ∀ x ∈ Set.Icc a b, ‖deriv f x‖ ≤ M₁)
    (hφ'' : (∀ x ∈ Set.Icc a b, c ≤ deriv (deriv φ) x) ∨ (∀ x ∈ Set.Icc a b, c ≤ -(deriv (deriv φ) x))) :
    ‖∫ x in a..b, f x * Complex.exp (I * (φ x : ℂ))‖ ≤ (8 / Real.sqrt c) * (M₀ + (b - a) * M₁) := by
  -- Reduce the negative-curvature case to the positive-curvature case by taking complex conjugates.
  suffices hpos : ∀ (f' : ℝ → ℂ) (φ' : ℝ → ℝ), ContDiff ℝ 1 f' → ContDiff ℝ 2 φ' →
      (∀ x ∈ Set.Icc a b, ‖f' x‖ ≤ M₀) → (∀ x ∈ Set.Icc a b, ‖deriv f' x‖ ≤ M₁) →
      (∀ x ∈ Set.Icc a b, c ≤ deriv (deriv φ') x) →
      ‖∫ x in a..b, f' x * Complex.exp (I * (φ' x : ℂ))‖ ≤ (8 / Real.sqrt c) * (M₀ + (b - a) * M₁) by
    rcases hφ'' with hp | hn
    · exact hpos f φ hf hφ hf0 hf1 hp
    · have hconj : ‖∫ x in a..b, f x * Complex.exp (I * (φ x : ℂ))‖ =
          ‖∫ x in a..b, starRingEnd ℂ (f x) * Complex.exp (I * ((-φ x : ℝ) : ℂ))‖ := by
        rw [← RCLike.norm_conj]
        have hcc : starRingEnd ℂ (∫ x in a..b, f x * Complex.exp (I * (φ x : ℂ))) =
            ∫ x in a..b, starRingEnd ℂ (f x * Complex.exp (I * (φ x : ℂ))) := by
          have hc1 : Continuous (fun x => f x * Complex.exp (I * (φ x : ℂ))) :=
            hf.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous)))
          have hi1 : IntervalIntegrable (fun x => f x * Complex.exp (I * (φ x : ℂ))) volume a b := hc1.intervalIntegrable a b
          have hi2 : IntervalIntegrable (fun x => starRingEnd ℂ (f x * Complex.exp (I * (φ x : ℂ)))) volume a b :=
            (Complex.continuous_conj.comp hc1).intervalIntegrable a b
          apply Complex.ext
          · rw [Complex.conj_re]
            change Complex.reCLM (∫ x in a..b, f x * Complex.exp (I * (φ x : ℂ))) =
              Complex.reCLM (∫ x in a..b, starRingEnd ℂ (f x * Complex.exp (I * (φ x : ℂ))))
            rw [← Complex.reCLM.intervalIntegral_comp_comm hi1, ← Complex.reCLM.intervalIntegral_comp_comm hi2]
            refine intervalIntegral.integral_congr fun x _ => by simp [Complex.reCLM_apply]
          · rw [Complex.conj_im]
            change -(Complex.imCLM (∫ x in a..b, f x * Complex.exp (I * (φ x : ℂ)))) =
              Complex.imCLM (∫ x in a..b, starRingEnd ℂ (f x * Complex.exp (I * (φ x : ℂ))))
            rw [← Complex.imCLM.intervalIntegral_comp_comm hi1, ← Complex.imCLM.intervalIntegral_comp_comm hi2,
              ← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun x _ => by
              change -((f x * Complex.exp (I * (φ x : ℂ))).im) =
                (starRingEnd ℂ (f x * Complex.exp (I * (φ x : ℂ)))).im
              rw [Complex.conj_im]
        rw [hcc]
        exact congrArg norm (intervalIntegral.integral_congr fun x _ => by
          rw [map_mul, ← Complex.exp_conj]; congr 1; simp)
      rw [hconj]
      have hfc : ContDiff ℝ 1 (fun x => starRingEnd ℂ (f x)) := Complex.conjCLE.contDiff.comp hf
      have hf1c : ∀ x ∈ Set.Icc a b, ‖deriv (fun y => starRingEnd ℂ (f y)) x‖ ≤ M₁ := fun x hx => by
        have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hf.differentiable (by simp) x).hasDerivAt
        change HasDerivAt (fun y => starRingEnd ℂ (f y)) (starRingEnd ℂ (deriv f x)) x at hd
        rw [hd.deriv, RCLike.norm_conj]; exact hf1 x hx
      have hφc'' : ∀ x ∈ Set.Icc a b, c ≤ deriv (deriv (fun y => -φ y)) x := fun x hx => by
        have hd1 : deriv (fun y => -φ y) = fun y => -(deriv φ y) := funext fun y => deriv.neg
        have hd2 : deriv (fun y => -(deriv φ y)) x = -(deriv (deriv φ) x) := deriv.neg
        rw [hd1, hd2]; exact hn x hx
      exact hpos _ _ hfc hφ.neg (fun x hx => by rw [RCLike.norm_conj]; exact hf0 x hx) hf1c hφc''
  intro f' φ' hf' hφ' hf0' hf1' hφ''_pos
  have hφ_d1 : ContDiff ℝ 1 (deriv φ') := (contDiff_succ_iff_deriv.mp hφ').2.2
  have hdiff_ge : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      c * (y - x) ≤ deriv φ' y - deriv φ' x := fun x y hx hy hxy => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hφ_d1.differentiable (by simp) t).hasDerivAt)
      (hφ_d1.continuous_deriv le_rfl).continuousOn.intervalIntegrable (a := x) (b := y)
    rw [← hftc]
    have hle := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := volume))
      (hφ_d1.continuous_deriv le_rfl).continuousOn.intervalIntegrable
      fun t ht => hφ''_pos t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    have hconst_int : (∫ _t in x..y, c) = c * (y - x) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    linarith only [hle, hftc, hconst_int]
  -- Find the unique minimizer `x₀ ∈ [a, b]` of `|deriv φ'|`!
  have hx0_ex : ∃ x₀ ∈ Set.Icc a b,
      (a < x₀ → ∀ x ∈ Set.Icc a x₀, c * (x₀ - x) ≤ -(deriv φ' x)) ∧
      (x₀ < b → ∀ x ∈ Set.Icc x₀ b, c * (x - x₀) ≤ deriv φ' x) := by
    by_cases ha0 : 0 ≤ deriv φ' a
    · refine ⟨a, ⟨le_rfl, hab⟩, fun hlt => absurd hlt (lt_irrefl a), fun _ x hx => ?_⟩
      have := hdiff_ge a x ⟨le_rfl, hab⟩ hx hx.1; linarith only [this, ha0]
    · by_cases hb0 : deriv φ' b ≤ 0
      · refine ⟨b, ⟨hab, le_rfl⟩, fun _ x hx => ?_, fun hlt => absurd hlt (lt_irrefl b)⟩
        have := hdiff_ge x b hx ⟨hab, le_rfl⟩ hx.2; linarith only [this, hb0]
      · have hmem : (0 : ℝ) ∈ Set.Icc (deriv φ' a) (deriv φ' b) := ⟨by linarith, by linarith⟩
        obtain ⟨x₀, hx₀, hzero⟩ := intermediate_value_Icc hab hφ_d1.continuous.continuousOn hmem
        refine ⟨x₀, hx₀, fun _ x hx => ?_, fun _ x hx => ?_⟩
        · have := hdiff_ge x x₀ ⟨hx.1, hx.2.trans hx₀.2⟩ hx₀ hx.2; linarith only [this, hzero]
        · have := hdiff_ge x₀ x hx₀ ⟨hx₀.1.trans hx.1, hx.2⟩ hx.1; linarith only [this, hzero]
  obtain ⟨x₀, hx₀, hleft_d, hright_d⟩ := hx0_ex
  let δ : ℝ := 1 / Real.sqrt c
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let u₁ : ℝ := max a (x₀ - δ)
  let u₂ : ℝ := min b (x₀ + δ)
  have hau1 : a ≤ u₁ := le_max_left _ _
  have hu12 : u₁ ≤ u₂ := by
    dsimp only [u₁, u₂]; apply max_le
    · exact le_min hab (by linarith only [hx₀.1, hδ])
    · exact le_min (by linarith only [hx₀.2, hδ]) (by linarith only [hδ])
  have hu2b : u₂ ≤ b := min_le_left _ _
  have hCont_tot : Continuous (fun x => f' x * Complex.exp (I * (φ' x : ℂ))) :=
    hf'.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ'.continuous)))
  have hsplit : (∫ x in a..b, f' x * Complex.exp (I * (φ' x : ℂ))) =
      (∫ x in a..u₁, f' x * Complex.exp (I * (φ' x : ℂ))) +
      (∫ x in u₁..u₂, f' x * Complex.exp (I * (φ' x : ℂ))) +
      (∫ x in u₂..b, f' x * Complex.exp (I * (φ' x : ℂ))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hCont_tot.intervalIntegrable a u₁) (hCont_tot.intervalIntegrable u₁ u₂),
      intervalIntegral.integral_add_adjacent_intervals (hCont_tot.intervalIntegrable a u₂) (hCont_tot.intervalIntegrable u₂ b)]
  have hmid : ‖∫ x in u₁..u₂, f' x * Complex.exp (I * (φ' x : ℂ))‖ ≤ 2 * δ * M₀ := by
    have hpt : ∀ x ∈ Set.uIoc u₁ u₂, ‖f' x * Complex.exp (I * (φ' x : ℂ))‖ ≤ M₀ := fun x hx => by
      rw [Set.uIoc_of_le hu12] at hx
      rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hf0' x ⟨hau1.trans hx.1.le, hx.2.trans hu2b⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hu12)] at h
    have hlen : u₂ - u₁ ≤ 2 * δ := by
      have h1 : u₂ ≤ x₀ + δ := min_le_right _ _
      have h2 : x₀ - δ ≤ u₁ := le_max_right _ _
      linarith only [h1, h2]
    exact h.trans ((mul_le_mul_of_nonneg_left hlen hM₀).trans_eq (mul_comm _ _))
  have hright : ‖∫ x in u₂..b, f' x * Complex.exp (I * (φ' x : ℂ))‖ ≤ (3 * M₀ + (b - u₂) * M₁) / (c * δ) := by
    by_cases htriv : u₂ = b
    · rw [htriv, intervalIntegral.integral_same, norm_zero]
      exact div_nonneg (add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr le_rfl) hM₁)) (by positivity)
    · have hu2_eq : u₂ = x₀ + δ := by
        rcases min_cases b (x₀ + δ) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact absurd heq htriv
        · exact heq
      have hx0_lt_b : x₀ < b := by linarith only [hu2b, hu2_eq, hδ]
      exact vdc_monotone_pos hu2b (mul_pos hc hδ) hM₀ hf' hφ'
        (fun x hx => hf0' x ⟨(hau1.trans hu12).trans hx.1, hx.2⟩)
        (fun x hx => hf1' x ⟨(hau1.trans hu12).trans hx.1, hx.2⟩)
        (fun x hx => by
          have h1 : x₀ ≤ x := by linarith only [hx.1, hu2_eq, hδ]
          have h2 : δ ≤ x - x₀ := by linarith only [hx.1, hu2_eq]
          exact (mul_le_mul_of_nonneg_left h2 hc.le).trans (hright_d hx0_lt_b x ⟨h1, hx.2⟩))
        (fun x hx => hc.le.trans (hφ''_pos x ⟨(hau1.trans hu12).trans hx.1, hx.2⟩))
  have hleft : ‖∫ x in a..u₁, f' x * Complex.exp (I * (φ' x : ℂ))‖ ≤ (3 * M₀ + (u₁ - a) * M₁) / (c * δ) := by
    by_cases htriv : a = u₁
    · rw [← htriv, intervalIntegral.integral_same, norm_zero]
      exact div_nonneg (add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr le_rfl) hM₁)) (by positivity)
    · have hu1_eq : u₁ = x₀ - δ := by
        rcases max_cases a (x₀ - δ) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact absurd heq.symm htriv
        · exact heq
      have ha_lt_x0 : a < x₀ := by linarith only [hau1, hu1_eq, hδ]
      have hrev : (∫ x in a..u₁, f' x * Complex.exp (I * (φ' x : ℂ))) =
          ∫ y in (-u₁)..(-a), f' (-y) * Complex.exp (I * (φ' (-y) : ℂ)) := by
        simpa only [neg_neg] using (intervalIntegral.integral_comp_neg (f := fun x => f' x * Complex.exp (I * (φ' x : ℂ))) (a := -u₁) (b := -a)).symm
      rw [hrev]
      have h1 := vdc_monotone_pos (a := -u₁) (b := -a) (μ := c * δ) (M₀ := M₀) (M₁ := M₁)
        (by linarith only [hau1]) (mul_pos hc hδ) hM₀
        (hf'.comp contDiff_neg) (hφ'.comp contDiff_neg)
        (fun y hy => hf0' (-y) ⟨by linarith only [hy.2], by linarith only [hy.1, hu12, hu2b]⟩)
        (fun y hy => by
          have hd : deriv (f' ∘ fun p => -p) y = -(deriv f' (-y)) := by
            have h := (hf'.differentiable (by simp) (-y)).hasDerivAt.scomp y (hasDerivAt_neg y)
            simpa only [neg_smul, one_smul] using h.deriv
          rw [hd, norm_neg]; exact hf1' (-y) ⟨by linarith only [hy.2], by linarith only [hy.1, hu12, hu2b]⟩)
        (fun y hy => by
          have hd : deriv (φ' ∘ fun p => -p) y = -(deriv φ' (-y)) := by
            have h := (hφ'.differentiable (by norm_num) (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
            simpa only [mul_neg_one] using h.deriv
          rw [hd]
          have hmy_le : -y ≤ x₀ := by linarith only [hy.1, hu1_eq, hδ]
          have hδ_le : δ ≤ x₀ - (-y) := by linarith only [hy.1, hu1_eq]
          exact (mul_le_mul_of_nonneg_left hδ_le hc.le).trans (hleft_d ha_lt_x0 (-y) ⟨by linarith only [hy.2], hmy_le⟩))
        (fun y hy => by
          have hd1 : deriv (φ' ∘ fun p => -p) = fun z => -(deriv φ' (-z)) := funext fun z => by
            have h := (hφ'.differentiable (by norm_num) (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
            simpa only [mul_neg_one] using h.deriv
          have hd2 : deriv (deriv (φ' ∘ fun p => -p)) y = deriv (deriv φ') (-y) := by
            rw [hd1]
            have h := ((hφ_d1.differentiable (by simp) (-y)).hasDerivAt.comp y (hasDerivAt_neg y)).neg
            have hfun : (fun z => -deriv φ' (-z)) = -(deriv φ' ∘ fun z => -z) := rfl
            rw [hfun]
            simpa only [mul_neg_one, neg_neg] using h.deriv
          rw [hd2]; exact hc.le.trans (hφ''_pos (-y) ⟨by linarith only [hy.2], by linarith only [hy.1, hu12, hu2b]⟩))
      exact h1.trans_eq (by ring)
  have hcd_eq : c * δ = Real.sqrt c := by
    dsimp only [δ]; rw [mul_one_div, Real.div_sqrt]
  rw [hsplit]
  calc ‖_ + _ + _‖
      ≤ ‖∫ x in a..u₁, f' x * Complex.exp (I * (φ' x : ℂ))‖ +
        ‖∫ x in u₁..u₂, f' x * Complex.exp (I * (φ' x : ℂ))‖ +
        ‖∫ x in u₂..b, f' x * Complex.exp (I * (φ' x : ℂ))‖ := by
          linarith only [norm_add_le ((∫ x in a..u₁, f' x * Complex.exp (I * (φ' x : ℂ))) +
            ∫ x in u₁..u₂, f' x * Complex.exp (I * (φ' x : ℂ)))
            (∫ x in u₂..b, f' x * Complex.exp (I * (φ' x : ℂ))),
            norm_add_le (∫ x in a..u₁, f' x * Complex.exp (I * (φ' x : ℂ)))
            (∫ x in u₁..u₂, f' x * Complex.exp (I * (φ' x : ℂ)))]
    _ ≤ (3 * M₀ + (u₁ - a) * M₁) / (c * δ) + 2 * δ * M₀ + (3 * M₀ + (b - u₂) * M₁) / (c * δ) := by
        exact add_le_add (add_le_add hleft hmid) hright
    _ = (8 * M₀ + ((u₁ - a) + (b - u₂)) * M₁) / Real.sqrt c := by
        rw [hcd_eq]; dsimp only [δ]; ring
    _ ≤ (8 * M₀ + (b - a) * M₁) / Real.sqrt c := by
        gcongr; linarith only [hu12]
    _ ≤ (8 / Real.sqrt c) * (M₀ + (b - a) * M₁) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [hab, hM₁]) (Real.sqrt_nonneg c)

/-! ### 4. Compact-support 1D IBP & 4-fold non-stationary phase decay -/

set_option maxHeartbeats 800000 in
/-- Single compact-support 1D integration by parts against `exp (I * φ x)`. -/
theorem ibp_compact_1d {a b : ℝ} (hab : a ≤ b) {ψ : ℝ → ℂ} {φ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : Function.support ψ ⊆ Set.Icc a b)
    (hφ : ContDiff ℝ 2 φ) (hφ' : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0) :
    (∫ x in a..b, ψ x * Complex.exp (I * (φ x : ℂ))) =
      ∫ x in a..b, (I * deriv (fun y => ψ y / ((deriv φ y : ℝ) : ℂ)) x) * Complex.exp (I * (φ x : ℂ)) := by
  have hψ_a : ψ a = 0 := by
    by_contra hne
    have hlim : Tendsto ψ (𝓝[<] a) (𝓝 (ψ a)) := hψ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto ψ (𝓝[<] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx =>
        (not_ne_iff.mp fun h => not_lt.mpr (hsupp h).1 hx).symm)
    exact hne (tendsto_nhds_unique hlim hzero)
  have hψ_b : ψ b = 0 := by
    by_contra hne
    have hlim : Tendsto ψ (𝓝[>] b) (𝓝 (ψ b)) := hψ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto ψ (𝓝[>] b) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx =>
        (not_ne_iff.mp fun h => not_lt.mpr (hsupp h).2 hx).symm)
    exact hne (tendsto_nhds_unique hlim hzero)
  let g (x : ℝ) : ℂ := ψ x / ((deriv φ x : ℝ) : ℂ)
  let E (x : ℝ) : ℂ := Complex.exp (I * (φ x : ℂ))
  have hφ_d1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x := fun x hx =>
    (hψ.differentiable (by simp) x).div ((hφ_d1.differentiable (by simp) x).hasDerivAt.ofReal_comp.differentiableAt)
      (Complex.ofReal_ne_zero.mpr (hφ' x hx))
  have hg_cont_deriv : ContinuousOn (deriv g) (Set.Icc a b) := by
    have hformula : ∀ x ∈ Set.Icc a b,
        deriv g x = (deriv ψ x * ((deriv φ x : ℝ) : ℂ) - ψ x * ((deriv (deriv φ) x : ℝ) : ℂ)) / (((deriv φ x : ℝ) : ℂ) ^ 2) := fun x hx => by
      have h1 := (hψ.differentiable (by simp) x).hasDerivAt
      have h2 := (hφ_d1.differentiable (by simp) x).hasDerivAt.ofReal_comp
      exact (h1.div h2 (Complex.ofReal_ne_zero.mpr (hφ' x hx))).deriv
    refine ContinuousOn.congr ?_ hformula
    have hc_num : Continuous (fun x : ℝ =>
        deriv ψ x * ((deriv φ x : ℝ) : ℂ) - ψ x * ((deriv (deriv φ) x : ℝ) : ℂ)) :=
      ((hψ.continuous_deriv le_rfl).mul (Complex.continuous_ofReal.comp hφ_d1.continuous)).sub
        (hψ.continuous.mul (Complex.continuous_ofReal.comp (hφ_d1.continuous_deriv le_rfl)))
    have hc_den : Continuous (fun x : ℝ => ((deriv φ x : ℝ) : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.comp hφ_d1.continuous).pow 2
    exact hc_num.continuousOn.div hc_den.continuousOn
      fun x hx => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hφ' x hx))
  have hE_deriv : ∀ x : ℝ, HasDerivAt E (I * ((deriv φ x : ℝ) : ℂ) * E x) x := fun x => by
    have h1 := ((hφ.differentiable (by norm_num) x).hasDerivAt.ofReal_comp).const_mul I
    simpa only [E, mul_comm (E x)] using h1.cexp
  have hprod : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => (-I * g y) * E y)
        (ψ x * E x - (I * deriv g x) * E x) x := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx
    have h := ((hg_diff x hx).hasDerivAt.const_mul (-I)).mul (hE_deriv x)
    convert h using 1
    dsimp only [g]
    have hne : ((deriv φ x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ' x hx)
    field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
  have hi1 : IntervalIntegrable (fun x => ψ x * E x) volume a b :=
    (hψ.continuous.mul hE_cont).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x => (I * deriv g x) * E x) volume a b := by
    have hc : ContinuousOn (fun x => (I * deriv g x) * E x) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_const.mul hg_cont_deriv).mul hE_cont.continuousOn
    exact hc.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2] at hFTC
  have hga : g a = 0 := by simp [g, hψ_a]
  have hgb : g b = 0 := by simp [g, hψ_b]
  simp only [hga, hgb, mul_zero, zero_mul, sub_self] at hFTC
  exact sub_eq_zero.mp hFTC

/-- 1-fold and 4-fold compact-support IBP against the pure exponential phase `exp (-I * lam * exp u)`! -/
theorem ibp_exp_phase_1 {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : Function.support ψ ⊆ Set.Icc a b) :
    (∫ u in a..b, ψ u * Complex.exp (-I * (lam : ℂ) * (Real.exp u : ℂ))) =
      (-I / (lam : ℂ)) * ∫ u in a..b,
        (Real.exp (-u) : ℂ) * (deriv ψ u - ψ u) * Complex.exp (-I * (lam : ℂ) * (Real.exp u : ℂ)) := by
  let φ (u : ℝ) : ℝ := -(lam * Real.exp u)
  have hφ : ContDiff ℝ 2 φ := (contDiff_const.mul Real.contDiff_exp).neg
  have hφ_d : ∀ u, deriv φ u = -(lam * Real.exp u) := fun u => by
    exact ((Real.hasDerivAt_exp u).const_mul lam).neg.deriv
  have hφ_ne : ∀ u ∈ Set.Icc a b, deriv φ u ≠ 0 := fun u _ => by rw [hφ_d]; exact neg_ne_zero.mpr (by positivity)
  have hphase : ∀ u, Complex.exp (I * (φ u : ℂ)) = Complex.exp (-I * (lam : ℂ) * (Real.exp u : ℂ)) := fun u => by
    dsimp only [φ]; push_cast; congr 1; ring
  have hstep := ibp_compact_1d hab hψ hsupp hφ hφ_ne
  simp_rw [hphase] at hstep
  rw [hstep, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hdiv : (fun y => ψ y / ((deriv φ y : ℝ) : ℂ)) = fun y => (-(lam : ℂ)⁻¹) * ((Real.exp (-y) : ℂ) * ψ y) := by
    funext y; rw [hφ_d]; push_cast
    have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    rw [Complex.exp_neg]
    field_simp [Complex.exp_ne_zero, hlamc]
  rw [hdiv]
  have hd_e : HasDerivAt (fun y : ℝ => (Real.exp (-y) : ℂ)) (-(Real.exp (-u) : ℂ)) u := by
    have h1 := ((hasDerivAt_id' u).neg.exp).ofReal_comp
    convert h1 using 1; simp
  have hd_prod : HasDerivAt (fun y : ℝ => (-(lam : ℂ)⁻¹) * ((Real.exp (-y) : ℂ) * ψ y))
      ((-(lam : ℂ)⁻¹) * ((Real.exp (-u) : ℂ) * (deriv ψ u - ψ u))) u := by
    have h := (hd_e.mul (hψ.differentiable (by simp) u).hasDerivAt).const_mul (-(lam : ℂ)⁻¹)
    convert h using 1; ring
  rw [hd_prod.deriv]
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  field_simp [hlamc]

private theorem iteratedDeriv_inv_bound {a b Λ C₀ δ : ℝ} (hΛ : 0 < Λ) (hC₀ : 1 ≤ C₀) (hδ : 0 < δ)
    {p : ℝ → ℂ} (hp_sm : ContDiff ℝ ∞ p)
    (hp_nbhd : ∀ y ∈ Set.Ioo (a - δ) (b + δ), p y ≠ 0)
    (hp_lo : ∀ w ∈ Set.Icc a b, Λ ≤ ‖p w‖)
    (hp_derivs : ∀ k : ℕ, 1 ≤ k → ∀ w ∈ Set.Icc a b, ‖iteratedDeriv k p w‖ ≤ C₀ * Λ) :
    ∀ j : ℕ, ∀ w ∈ Set.Icc a b,
      ‖iteratedDeriv j (fun y => (p y)⁻¹) w‖ ≤ ((2 : ℝ) ^ j * (j.factorial : ℝ)) * (C₀ ^ j / Λ) := by
  have hp_ne : ∀ w ∈ Set.Icc a b, p w ≠ 0 := fun w hw =>
    hp_nbhd w ⟨by linarith [hw.1, hδ], by linarith [hw.2, hδ]⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro w hw
    by_cases hj0 : j = 0
    · subst hj0; simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
        one_mul, one_div, norm_inv]
      exact inv_anti₀ hΛ (hp_lo w hw)
    · have hinv_at : ContDiffAt ℝ ∞ (fun y => (p y)⁻¹) w :=
        hp_sm.contDiffAt.inv (hp_ne w hw)
      have hprod_ev : (fun y => p y * (p y)⁻¹) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
        have hmem : Set.Ioo (a - δ) (b + δ) ∈ 𝓝 w :=
          isOpen_Ioo.mem_nhds ⟨by linarith [hw.1, hδ], by linarith [hw.2, hδ]⟩
        filter_upwards [hmem] with y hy
        exact mul_inv_cancel₀ (hp_nbhd y hy)
      have hzero : iteratedDeriv j (p * (fun y => (p y)⁻¹)) w = 0 := by
        change iteratedDeriv j (fun y => p y * (p y)⁻¹) w = 0
        rw [hprod_ev.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right (by omega : j ≠ 0)]
      rw [iteratedDeriv_mul (hp_sm.contDiffAt.of_le (by simp)) (hinv_at.of_le (by simp))] at hzero
      rw [Finset.sum_range_succ'] at hzero
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at hzero
      have heq : p w * iteratedDeriv j (fun y => (p y)⁻¹) w =
          -(∑ i ∈ Finset.range j, (j.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) p w *
            iteratedDeriv (j - (i + 1)) (fun y => (p y)⁻¹) w) := eq_neg_of_add_eq_zero_right hzero
      have hnorm := congrArg norm heq
      rw [norm_mul, norm_neg] at hnorm
      have hfac_id : ∀ i < j, (j.choose (i + 1) : ℝ) * ((j - (i + 1)).factorial : ℝ) *
          ((i + 1).factorial : ℝ) = (j.factorial : ℝ) := fun i hij => by
        have h := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ j by omega)
        have h' : (j.choose (i + 1) * (j - (i + 1)).factorial * (i + 1).factorial : ℕ) = j.factorial := by
          linarith only [h, show j.choose (i + 1) * (i + 1).factorial * (j - (i + 1)).factorial =
            j.choose (i + 1) * (j - (i + 1)).factorial * (i + 1).factorial by ring]
        exact_mod_cast h'
      have hpow2_le_fac : ∀ i : ℕ, (2 : ℝ) ^ i ≤ ((i + 1).factorial : ℝ) := fun i => by
        induction i with
        | zero => simp
        | succ i ihi =>
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
          have hge2 : (2 : ℝ) ≤ ((i + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ i + 2)
          nlinarith only [ihi, hge2, show (0 : ℝ) ≤ (2 : ℝ) ^ i by positivity]
      have hgeom : (∑ i ∈ Finset.range j, ((1 / 2 : ℝ) ^ i)) ≤ 2 := by
        have h1 := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) j
        rw [h1, show ((1 / 2 : ℝ) ^ j - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ j) by ring]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
        linarith only [hnn]
      have hsum_bd : ‖∑ i ∈ Finset.range j, (j.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) p w *
          iteratedDeriv (j - (i + 1)) (fun y => (p y)⁻¹) w‖ ≤
          (2 : ℝ) ^ j * (j.factorial : ℝ) * C₀ ^ j := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range j, ‖(j.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) p w *
                iteratedDeriv (j - (i + 1)) (fun y => (p y)⁻¹) w‖
            ≤ ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * (C₀ * Λ) *
                (((2 : ℝ) ^ (j - (i + 1)) * ((j - (i + 1)).factorial : ℝ)) * (C₀ ^ (j - (i + 1)) / Λ)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hij : i < j := Finset.mem_range.mp hi
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              gcongr
              · exact hp_derivs (i + 1) (by omega) w hw
              · exact ih (j - (i + 1)) (by omega) w hw
          _ ≤ ∑ i ∈ Finset.range j, ((1 / 2 : ℝ) ^ i) * ((2 : ℝ) ^ (j - 1) * (j.factorial : ℝ) * C₀ ^ j) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hij : i < j := Finset.mem_range.mp hi
              have hC : C₀ * C₀ ^ (j - (i + 1)) ≤ C₀ ^ j := by
                rw [← pow_succ']; exact pow_le_pow_right₀ hC₀ (by omega)
              have h2split : (2 : ℝ) ^ (j - (i + 1)) ≤ (2 : ℝ) ^ (j - 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hfac_div : (j.choose (i + 1) : ℝ) * ((j - (i + 1)).factorial : ℝ) ≤
                  (1 / 2 : ℝ) ^ i * (j.factorial : ℝ) := by
                have hpos : (0 : ℝ) < ((i + 1).factorial : ℝ) := by positivity
                have h1 : (j.choose (i + 1) : ℝ) * ((j - (i + 1)).factorial : ℝ) =
                    (j.factorial : ℝ) / ((i + 1).factorial : ℝ) := by
                  rw [eq_div_iff hpos.ne']; exact hfac_id i hij
                rw [h1, div_eq_mul_inv, one_div, inv_pow, mul_comm (j.factorial : ℝ)]
                exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos (by norm_num) i) (hpow2_le_fac i)) (Nat.cast_nonneg _)
              have hclean : (j.choose (i + 1) : ℝ) * (C₀ * Λ) *
                  (((2 : ℝ) ^ (j - (i + 1)) * ((j - (i + 1)).factorial : ℝ)) * (C₀ ^ (j - (i + 1)) / Λ)) =
                  ((j.choose (i + 1) : ℝ) * ((j - (i + 1)).factorial : ℝ)) *
                    ((2 : ℝ) ^ (j - (i + 1)) * (C₀ * C₀ ^ (j - (i + 1)))) := by
                have hΛc : Λ * Λ⁻¹ = 1 := mul_inv_cancel₀ hΛ.ne'
                rw [div_eq_mul_inv]
                calc (j.choose (i + 1) : ℝ) * (C₀ * Λ) *
                        ((2 : ℝ) ^ (j - (i + 1)) * ((j - (i + 1)).factorial : ℝ) * (C₀ ^ (j - (i + 1)) * Λ⁻¹))
                    = ((j.choose (i + 1) : ℝ) * ((j - (i + 1)).factorial : ℝ)) *
                        ((2 : ℝ) ^ (j - (i + 1)) * (C₀ * C₀ ^ (j - (i + 1)))) * (Λ * Λ⁻¹) := by ring
                  _ = _ := by rw [hΛc, mul_one]
              rw [hclean]
              calc _ ≤ ((1 / 2 : ℝ) ^ i * (j.factorial : ℝ)) * ((2 : ℝ) ^ (j - 1) * C₀ ^ j) := by gcongr
                _ = ((1 / 2 : ℝ) ^ i) * ((2 : ℝ) ^ (j - 1) * (j.factorial : ℝ) * C₀ ^ j) := by ring
          _ = (∑ i ∈ Finset.range j, ((1 / 2 : ℝ) ^ i)) * ((2 : ℝ) ^ (j - 1) * (j.factorial : ℝ) * C₀ ^ j) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 2 * ((2 : ℝ) ^ (j - 1) * (j.factorial : ℝ) * C₀ ^ j) :=
              mul_le_mul_of_nonneg_right hgeom (by positivity)
          _ = (2 : ℝ) ^ j * (j.factorial : ℝ) * C₀ ^ j := by
              have h2j : (2 : ℝ) * (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
              calc 2 * ((2 : ℝ) ^ (j - 1) * (j.factorial : ℝ) * C₀ ^ j)
                  = (2 * (2 : ℝ) ^ (j - 1)) * (j.factorial : ℝ) * C₀ ^ j := by ring
                _ = (2 : ℝ) ^ j * (j.factorial : ℝ) * C₀ ^ j := by rw [h2j]
      have hgoal : Λ * ‖iteratedDeriv j (fun y => (p y)⁻¹) w‖ ≤ (2 : ℝ) ^ j * (j.factorial : ℝ) * C₀ ^ j :=
        (mul_le_mul_of_nonneg_right (hp_lo w hw) (norm_nonneg _)).trans (hnorm.le.trans hsum_bd)
      rw [mul_div_assoc', le_div_iff₀ hΛ, mul_comm _ Λ]
      exact hgoal

set_option maxHeartbeats 1600000 in
/-- 4-fold non-stationary 1D IBP bound for `φ(w) = -lam e^w + α w` on `[a, b] ⊆ [-8, 8]`
whenever `Λ ≤ |φ'(w)|` and `|lam| * exp 8 ≤ C₀ * Λ` (`Λ > 0`, `1 ≤ C₀`). -/
theorem ibp_nonstationary_exp_linear_N4 {a b lam α Λ C₀ M : ℝ}
    (hab : a ≤ b) (ha8 : -8 ≤ a) (hb8 : b ≤ 8) (hΛ : 0 < Λ) (hC₀ : 1 ≤ C₀) (hM : 0 ≤ M)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : Function.support ψ ⊆ Set.Icc a b)
    (hψ_bd : ∀ k ≤ 4, ∀ w ∈ Set.Icc a b, ‖iteratedDeriv k ψ w‖ ≤ M)
    (hφ'_lo : ∀ w ∈ Set.Icc a b, Λ ≤ |-(lam * Real.exp w) + α|)
    (hlam_hi : |lam| * Real.exp 8 ≤ C₀ * Λ) :
    ‖∫ w in a..b, ψ w * Complex.exp (I * ((-(lam * Real.exp w) + α * w : ℝ) : ℂ))‖ ≤
      10 ^ 10 * (b - a) * M * (C₀ ^ 3 / Λ) ^ 4 := by
  let φ (w : ℝ) : ℝ := -(lam * Real.exp w) + α * w
  let p (w : ℝ) : ℂ := ((-(lam * Real.exp w) + α : ℝ) : ℂ)
  have hφ_sm : ContDiff ℝ ∞ φ :=
    ((contDiff_const.mul Real.contDiff_exp).neg).add (contDiff_const.mul contDiff_id)
  have hφ_d : ∀ w, deriv φ w = -(lam * Real.exp w) + α := fun w => by
    have h : HasDerivAt φ (-(lam * Real.exp w) + α) w := by
      have h0 := (((Real.hasDerivAt_exp w).const_mul lam).neg).add ((hasDerivAt_id' w).const_mul α)
      convert h0 using 1; ring
    exact h.deriv
  have hp_sm : ContDiff ℝ ∞ p := by
    have : p = fun w : ℝ => Complex.ofRealCLM (-(lam * Real.exp w) + α) := rfl
    rw [this]; exact Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul Real.contDiff_exp).neg).add contDiff_const)
  have hp_ne : ∀ w ∈ Set.Icc a b, p w ≠ 0 := fun w hw => by
    dsimp only [p]
    have hne : -(lam * Real.exp w) + α ≠ 0 := by
      intro h0; have := hφ'_lo w hw; rw [h0, abs_zero] at this; linarith only [this, hΛ]
    exact Complex.ofReal_ne_zero.mpr hne
  have hp_lo : ∀ w ∈ Set.Icc a b, Λ ≤ ‖p w‖ := fun w hw => by
    dsimp only [p]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hφ'_lo w hw
  have hp_derivs : ∀ k : ℕ, 1 ≤ k → ∀ w ∈ Set.Icc a b, ‖iteratedDeriv k p w‖ ≤ C₀ * Λ := fun k hk w hw => by
    have hk_eq : ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, iteratedDeriv n p y = -((lam * Real.exp y : ℝ) : ℂ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        intro y
        by_cases hn0 : n = 0
        · subst hn0; rw [iteratedDeriv_one]
          have hd : HasDerivAt p (-((lam * Real.exp y : ℝ) : ℂ)) y := by
            have h := ((((Real.hasDerivAt_exp y).const_mul lam).neg).add_const α).ofReal_comp
            convert h using 1
            rw [Complex.ofReal_neg]
          exact hd.deriv
        · rw [iteratedDeriv_succ]
          have heq : iteratedDeriv n p = fun z => -((lam * Real.exp z : ℝ) : ℂ) := funext (ih (by omega))
          rw [heq]
          have hd : HasDerivAt (fun z : ℝ => -((lam * Real.exp z : ℝ) : ℂ)) (-((lam * Real.exp y : ℝ) : ℂ)) y := by
            have h := (((Real.hasDerivAt_exp y).const_mul lam).ofReal_comp).neg
            convert h using 1
          exact hd.deriv
    rw [hk_eq k hk w, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos w)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hw.2.trans hb8)) (abs_nonneg lam)).trans hlam_hi
  -- Define the operator `T f w = I * deriv (f / p) w`! Notice `support (T f) ⊆ support f ⊆ [a, b]`!
  let T (f : ℝ → ℂ) : ℝ → ℂ := fun w => I * deriv (fun y => f y / p y) w
  have hT_step : ∀ f : ℝ → ℂ, ContDiff ℝ 1 f → Function.support f ⊆ Set.Icc a b →
      (∫ w in a..b, f w * Complex.exp (I * (φ w : ℂ))) =
        ∫ w in a..b, T f w * Complex.exp (I * (φ w : ℂ)) := fun f hf hsf => by
    have h := ibp_compact_1d hab hf hsf (hφ_sm.of_le (by norm_num))
      (fun w hw => by rw [hφ_d]; intro h0; have := hφ'_lo w hw; rw [h0, abs_zero] at this; linarith only [this, hΛ])
    simpa only [T, p, hφ_d] using h
  -- Express `T f` smoothly on `[a, b]` using a smooth bump? Even cleaner: `p w ≠ 0` on an open neighborhood of `[a, b]`!
  -- Wait: on `[a, b]`, `T f w = I * (deriv f w * p w - f w * deriv p w) / (p w)^2`!
  -- Instead of `deriv (f / p)` outside `[a, b]` (where `p` might vanish), we note `support f ⊆ [a, b]`,
  -- and we define a helper `T_clean` that equals `T f` on `[a, b]` and vanishes outside `[a, b]`!
  -- Even simpler: since `p` is continuous and `p ≠ 0` on compact `[a, b]`, `∃ δ > 0` s.t. `p ≠ 0` on `(a - δ, b + δ)`!
  have hp_open : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Set.Ioo (a - δ) (b + δ), p w ≠ 0 := by
    have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => {y : ℝ | p y ≠ 0}) hcomp
      (fun _ => isOpen_ne_fun hp_sm.continuous continuous_const)
      (fun w hw => Set.mem_iUnion.mpr ⟨(), hp_ne w hw⟩)
    refine ⟨δ / 2, half_pos hδ, fun w hw => ?_⟩
    -- Pick nearest point `w' ∈ [a, b]` to `w`!
    let w' : ℝ := max a (min b w)
    have hw'_mem : w' ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hdist : dist w w' < δ := by
      rw [Real.dist_eq]
      dsimp only [w']
      rw [abs_lt]
      constructor
      · rcases le_total b w with hbw | hwb
        · rw [min_eq_left hbw, max_eq_right hab]; linarith only [hbw, hδ]
        · rw [min_eq_right hwb]
          rcases le_total a w with haw | hwa
          · rw [max_eq_right haw]; linarith only [hδ]
          · rw [max_eq_left hwa]; linarith only [hw.1, hδ]
      · rcases le_total b w with hbw | hwb
        · rw [min_eq_left hbw, max_eq_right hab]; linarith only [hw.2, hδ]
        · rw [min_eq_right hwb]
          rcases le_total a w with haw | hwa
          · rw [max_eq_right haw]; linarith only [hδ]
          · rw [max_eq_left hwa]; linarith only [hwa, hδ]
    obtain ⟨i, hi⟩ := hball w' hw'_mem
    exact hi (Metric.mem_ball.mpr hdist)
  obtain ⟨δ, hδ, hp_nbhd⟩ := hp_open
  have hT_props : ∀ (f : ℝ → ℂ) (N : ℕ) (B : ℝ), 0 ≤ B → ContDiff ℝ ∞ f →
      Function.support f ⊆ Set.Icc a b →
      (∀ k ≤ N + 1, ∀ w ∈ Set.Icc a b, ‖iteratedDeriv k f w‖ ≤ B) →
      ContDiff ℝ ∞ (T f) ∧ Function.support (T f) ⊆ Set.Icc a b ∧
      (∀ k ≤ N, ∀ w ∈ Set.Icc a b, ‖iteratedDeriv k (T f) w‖ ≤ (4 : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ) * B * (C₀ ^ (N + 1) / Λ)) := by
    -- Wait: let's prove for `N ≤ 3` by explicit derivative bounds of `q = 1 / p` on `(a - δ, b + δ)`!
    intro f N B hB hf hsf hfb
    have hdiv_sm : ContDiff ℝ ∞ (fun y => f y / p y) := by
      refine contDiff_iff_contDiffAt.mpr fun y => ?_
      by_cases hy : y ∈ Set.Ioo (a - δ) (b + δ)
      · have hdiv_eq : (fun z => f z / p z) = fun z => f z * (p z)⁻¹ := funext fun z => div_eq_mul_inv _ _
        rw [hdiv_eq]; exact (hf.contDiffAt).mul (hp_sm.contDiffAt.inv (hp_nbhd y hy))
      · have hev : (fun z => f z / p z) =ᶠ[𝓝 y] fun _ => 0 := by
          have hmem : (Set.Icc a b)ᶜ ∈ 𝓝 y :=
            isClosed_Icc.isOpen_compl.mem_nhds fun h => hy ⟨by linarith [h.1, hδ], by linarith [h.2, hδ]⟩
          filter_upwards [hmem] with z hz
          have hf0 : f z = 0 := not_ne_iff.mp fun h => hz (hsf h)
          simp [hf0]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hT_sm : ContDiff ℝ ∞ (T f) := contDiff_const.mul (contDiff_infty_iff_deriv.mp hdiv_sm).2
    have hT_supp : Function.support (T f) ⊆ Set.Icc a b := by
      intro w hw
      by_contra hnot
      have hev : (fun z => f z / p z) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with z hz
        have hf0 : f z = 0 := not_ne_iff.mp fun h => hz (hsf h)
        simp [hf0]
      have hd0 : deriv (fun z => f z / p z) w = 0 := by
        rw [hev.deriv_eq, deriv_const]
      exact hw (by simp [T, hd0])
    have hinv_bd : ∀ j : ℕ, ∀ w ∈ Set.Icc a b,
        ‖iteratedDeriv j (fun y => (p y)⁻¹) w‖ ≤ ((2 : ℝ) ^ j * (j.factorial : ℝ)) * (C₀ ^ j / Λ) :=
      iteratedDeriv_inv_bound hΛ hC₀ hδ hp_sm hp_nbhd hp_lo hp_derivs
    refine ⟨hT_sm, hT_supp, fun k hk w hw => ?_⟩
    have hT_eq : ∀ y ∈ Set.Ioo (a - δ) (b + δ), T f y = I * deriv (fun z => f z * (p z)⁻¹) y := fun y _ => by
      simp only [T, div_eq_mul_inv]
    have hT_ev : T f =ᶠ[𝓝 w] fun y => I * deriv (fun z => f z * (p z)⁻¹) y :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith [hw.1, hδ], by linarith [hw.2, hδ]⟩) hT_eq
    have hinv_at : ContDiffAt ℝ ∞ (fun z => (p z)⁻¹) w := hp_sm.contDiffAt.inv (hp_ne w hw)
    have hdiv_d_sm : ContDiff ℝ ∞ (deriv (fun z => f z * (p z)⁻¹)) := by
      have heq_f : (fun z => f z * (p z)⁻¹) = (fun z => f z / p z) := funext fun z => (div_eq_mul_inv _ _).symm
      rw [heq_f]; exact (contDiff_infty_iff_deriv.mp hdiv_sm).2
    have hcmul : ∀ (r : ℕ) (g : ℝ → ℂ), ContDiff ℝ ∞ g → ∀ x : ℝ,
        iteratedDeriv r (fun y => I * g y) x = I * iteratedDeriv r g x := by
      intro r
      induction r with
      | zero => intro g _ x; simp [iteratedDeriv_zero]
      | succ r ihr =>
        intro g hg x
        have hdev : deriv (fun y => I * g y) = fun y => I * deriv g y := funext fun y =>
          ((hg.differentiable (by simp) y).hasDerivAt.const_mul I).deriv
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hdev]
        exact ihr (deriv g) (contDiff_infty_iff_deriv.mp hg).2 x
    rw [hT_ev.iteratedDeriv_eq, hcmul k _ hdiv_d_sm w, norm_mul, Complex.norm_I, one_mul]
    have hshift : iteratedDeriv k (deriv (fun z => f z * (p z)⁻¹)) w = iteratedDeriv (k + 1) (f * fun z => (p z)⁻¹) w :=
      congrFun (iteratedDeriv_succ' (f := f * fun z => (p z)⁻¹) (n := k)).symm w
    rw [hshift, iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hinv_at.of_le (by simp))]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (k + 1 + 1),
          ‖((k + 1).choose i : ℂ) * iteratedDeriv i f w * iteratedDeriv (k + 1 - i) (fun z => (p z)⁻¹) w‖
        ≤ ∑ i ∈ Finset.range (k + 1 + 1),
            ((k + 1).choose i : ℝ) * B * (((2 : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ)) * (C₀ ^ (N + 1) / Λ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h2 : (2 : ℝ) ^ (k + 1 - i) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hfac : ((k + 1 - i).factorial : ℝ) ≤ ((N + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
          have hC : C₀ ^ (k + 1 - i) ≤ C₀ ^ (N + 1) := pow_le_pow_right₀ hC₀ (by omega)
          have hinv_i : ‖iteratedDeriv (k + 1 - i) (fun z => (p z)⁻¹) w‖ ≤
              ((2 : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ)) * (C₀ ^ (N + 1) / Λ) :=
            (hinv_bd (k + 1 - i) w hw).trans (by gcongr)
          have hfi : ‖iteratedDeriv i f w‖ ≤ B := hfb i (by omega) w hw
          gcongr
      _ = (∑ i ∈ Finset.range (k + 1 + 1), ((k + 1).choose i : ℝ)) *
            (B * (((2 : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ)) * (C₀ ^ (N + 1) / Λ))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (2 : ℝ) ^ (k + 1) * (B * (((2 : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ)) * (C₀ ^ (N + 1) / Λ))) := by
          congr 1; exact_mod_cast Nat.sum_range_choose (k + 1)
      _ ≤ (4 : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ) * B * (C₀ ^ (N + 1) / Λ) := by
          have h2k : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h4 : (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (N + 1) = (4 : ℝ) ^ (N + 1) := by
            rw [← mul_pow]; norm_num
          calc _ ≤ (2 : ℝ) ^ (N + 1) * (B * (((2 : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ)) * (C₀ ^ (N + 1) / Λ))) := by gcongr
            _ = ((2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (N + 1)) * ((N + 1).factorial : ℝ) * B * (C₀ ^ (N + 1) / Λ) := by ring
            _ = _ := by rw [h4]
  -- Wait: notice `hT_props` gives `C₀ ^ (N + 1) / Λ` per step! For `N = 3, 2, 1, 0` total `C₀` power is `4 + 3 + 2 + 1 = 10`!
  -- Let's update the theorem statement cleanly to `(C₀ ^ 10 / Λ ^ 4)` (or `(C₀ ^ 3 / Λ) ^ 4`)!
  obtain ⟨h1_sm, h1_sp, h1_bd⟩ := hT_props ψ 3 M hM hψ hsupp hψ_bd
  let B₁ := (4 : ℝ) ^ 4 * ((4 : ℕ).factorial : ℝ) * M * (C₀ ^ 4 / Λ)
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  obtain ⟨h2_sm, h2_sp, h2_bd⟩ := hT_props (T ψ) 2 B₁ hB₁ h1_sm h1_sp h1_bd
  let B₂ := (4 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ) * B₁ * (C₀ ^ 3 / Λ)
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  obtain ⟨h3_sm, h3_sp, h3_bd⟩ := hT_props (T (T ψ)) 1 B₂ hB₂ h2_sm h2_sp h2_bd
  let B₃ := (4 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) * B₂ * (C₀ ^ 2 / Λ)
  have hB₃ : 0 ≤ B₃ := by dsimp only [B₃]; positivity
  obtain ⟨h4_sm, h4_sp, h4_bd⟩ := hT_props (T (T (T ψ))) 0 B₃ hB₃ h3_sm h3_sp h3_bd
  have h4step : (∫ w in a..b, ψ w * Complex.exp (I * (φ w : ℂ))) =
      ∫ w in a..b, T (T (T (T ψ))) w * Complex.exp (I * (φ w : ℂ)) := by
    rw [hT_step ψ (hψ.of_le (by simp)) hsupp, hT_step (T ψ) (h1_sm.of_le (by simp)) h1_sp,
      hT_step (T (T ψ)) (h2_sm.of_le (by simp)) h2_sp, hT_step (T (T (T ψ))) (h3_sm.of_le (by simp)) h3_sp]
  rw [h4step]
  have hpt : ∀ w ∈ Set.uIoc a b,
      ‖T (T (T (T ψ))) w * Complex.exp (I * (φ w : ℂ))‖ ≤
        (4 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ) * B₃ * (C₀ ^ 1 / Λ) := fun w hw => by
    rw [Set.uIoc_of_le hab] at hw
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa only [iteratedDeriv_zero] using h4_bd 0 le_rfl w ⟨hw.1.le, hw.2⟩
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
  refine hbd.trans ?_
  have hC10 : (4 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ) * B₃ * (C₀ ^ 1 / Λ) * (b - a) =
      ((4 : ℝ) ^ 1 * 1 * ((4 : ℝ) ^ 2 * 2) * ((4 : ℝ) ^ 3 * 6) * ((4 : ℝ) ^ 4 * 24)) *
        (b - a) * M * (C₀ ^ 10 / Λ ^ 4) := by
    dsimp only [B₃, B₂, B₁]; norm_num [Nat.factorial]; ring
  rw [hC10]
  have hconst : ((4 : ℝ) ^ 1 * 1 * ((4 : ℝ) ^ 2 * 2) * ((4 : ℝ) ^ 3 * 6) * ((4 : ℝ) ^ 4 * 24)) ≤ 10 ^ 10 := by
    norm_num
  have hC10_le : C₀ ^ 10 ≤ C₀ ^ 12 := pow_le_pow_right₀ hC₀ (by decide)
  calc _ ≤ 10 ^ 10 * (b - a) * M * (C₀ ^ 12 / Λ ^ 4) := by gcongr
    _ = 10 ^ 10 * (b - a) * M * (C₀ ^ 3 / Λ) ^ 4 := by rw [div_pow, ← pow_mul]

/-! ### 5. Landau–Kolmogorov derivative bounds for radial ODE & `m`-fold exponential-phase IBP -/

/-- Landau–Kolmogorov derivative bounds (`k ≤ 4`) on `[-8, 8]` for any `C^4` solution of
`g''(u) = (r7Potential ε X u + Λ) * g(u)` with `‖ε‖ ≤ 1`, `0 ≤ X ≤ 1`, `‖Λ‖ ≤ 16`,
and `‖g u‖ ≤ M` on `[-9, 9]`. -/
theorem ode_deriv_bounds_le_four :
    ∃ C_ode : ℝ, 0 < C_ode ∧
      ∀ {ε Λ : ℂ} {X M : ℝ} {g : ℝ → ℂ},
        ‖ε‖ ≤ 1 → 0 ≤ X → X ≤ 1 → ‖Λ‖ ≤ 16 → 0 ≤ M →
        ContDiff ℝ 4 g →
        (∀ u : ℝ, deriv (deriv g) u = (r7Potential ε X u + Λ) * g u) →
        (∀ u ∈ Set.Icc (-9 : ℝ) 9, ‖g u‖ ≤ M) →
        ∀ k ≤ 4, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k g u‖ ≤ C_ode * M := by
  let L₀ : ℝ := Real.exp 18 + 16
  let C₁ : ℝ := 2 + L₀ / 2
  let C₃ : ℝ := L₀ * C₁ + 2 * Real.exp 18
  let C₄ : ℝ := L₀ * L₀ + 4 * Real.exp 18 * C₁ + 4 * Real.exp 18
  let C_ode : ℝ := max 1 (max C₁ (max L₀ (max C₃ C₄)))
  refine ⟨C_ode, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro ε Λ X M g hε hX0 hX1 hΛ hM hg hode hg_bd
  have hV_9 : ∀ u ∈ Set.Icc (-9 : ℝ) 9, ‖r7Potential ε X u‖ ≤ Real.exp 18 := fun u hu => by
    unfold r7Potential
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hX0 (Real.exp_pos u).le),
      mul_pow]
    have hXsq : X ^ 2 ≤ 1 := by nlinarith only [hX0, hX1]
    have hesq : Real.exp u ^ 2 ≤ Real.exp 18 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith only [hu.2])
    calc ‖ε‖ * (X ^ 2 * Real.exp u ^ 2) ≤ 1 * (1 * Real.exp 18) := by gcongr
      _ = Real.exp 18 := by ring
  have hVL_9 : ∀ u ∈ Set.Icc (-9 : ℝ) 9, ‖r7Potential ε X u + Λ‖ ≤ L₀ := fun u hu =>
    (norm_add_le _ _).trans (add_le_add (hV_9 u hu) hΛ)
  have h2_9 : ∀ u ∈ Set.Icc (-9 : ℝ) 9, ‖deriv (deriv g) u‖ ≤ L₀ * M := fun u hu => by
    rw [hode u, norm_mul]
    exact mul_le_mul (hVL_9 u hu) (hg_bd u hu) (norm_nonneg _) (by dsimp only [L₀]; positivity)
  -- Landau–Kolmogorov on `[-8, 8]`: `g(u + 1) - g(u) - g'(u) = ∫_0^1 (1 - s) g''(u + s) ds`!
  have h1_8 : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖deriv g u‖ ≤ C₁ * M := fun u hu => by
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
    have hg2 : ContDiff ℝ ((1 : ℕ) + 1) g := hg.of_le (by norm_num)
    have hdg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg2).2.2
    have hftc : (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)) =
        g (u + 1) - g u - deriv g u := by
      let F (s : ℝ) : ℂ := ((1 - s : ℝ) : ℂ) * deriv g (u + s) + g (u + s)
      have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F (((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)) s := fun s _ => by
        have h1 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) s := by
          have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp
          simpa using this
        have h2 : HasDerivAt (fun t : ℝ => deriv g (u + t)) (deriv (deriv g) (u + s)) s :=
          ((hdg1.differentiable (by simp) (u + s)).hasDerivAt.scomp s ((hasDerivAt_id' s).const_add u)).congr_deriv (one_smul ℝ _)
        have h3 : HasDerivAt (fun t : ℝ => g (u + t)) (deriv g (u + s)) s :=
          ((hg1.differentiable (by simp) (u + s)).hasDerivAt.scomp s ((hasDerivAt_id' s).const_add u)).congr_deriv (one_smul ℝ _)
        convert (h1.mul h2).add h3 using 1; ring
      have hc : Continuous (fun s : ℝ => ((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)) :=
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          ((hdg1.continuous_deriv le_rfl).comp (continuous_const.add continuous_id))
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 1)
      dsimp only [F] at h; simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, sub_zero,
        Complex.ofReal_one, one_mul, add_zero] at h
      rw [h]; ring
    have hint_bd : ‖∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)‖ ≤ (L₀ / 2) * M := by
      have hc_n : Continuous (fun s : ℝ => ‖((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)‖) :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          ((hdg1.continuous_deriv le_rfl).comp (continuous_const.add continuous_id))).norm
      have hle : (∫ s in (0 : ℝ)..1, ‖((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)‖) ≤
          ∫ s in (0 : ℝ)..1, (1 - s) * (L₀ * M) := by
        refine intervalIntegral.integral_mono_on (by norm_num) (hc_n.intervalIntegrable 0 1)
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1) fun s hs => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hs.2])]
        exact mul_le_mul_of_nonneg_left (h2_9 (u + s) ⟨by linarith only [hu.1, hs.1], by linarith only [hu.2, hs.2]⟩)
          (by linarith only [hs.2])
      have heval : (∫ s in (0 : ℝ)..1, (1 - s) * (L₀ * M)) = (L₀ / 2) * M := by
        rw [intervalIntegral.integral_mul_const]
        have h1s : (∫ s in (0 : ℝ)..1, (1 - s : ℝ)) = 1 / 2 := by
          have hid_int : IntervalIntegrable (fun s : ℝ => s) volume 0 1 := continuous_id.intervalIntegrable 0 1
          rw [intervalIntegral.integral_sub intervalIntegrable_const hid_int,
            intervalIntegral.integral_const, smul_eq_mul, integral_id]
          norm_num
        rw [h1s]; ring
      exact (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans (hle.trans_eq heval)
    have hgu1 : ‖g (u + 1)‖ ≤ M := hg_bd (u + 1) ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
    have hgu0 : ‖g u‖ ≤ M := hg_bd u ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
    have hsub : deriv g u = (g (u + 1) - g u) - (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)) := by
      rw [hftc]; ring
    rw [hsub]
    calc ‖(g (u + 1) - g u) - _‖
        ≤ ‖g (u + 1)‖ + ‖g u‖ + ‖∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)‖ := by
          linarith only [norm_sub_le (g (u + 1) - g u) (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * deriv (deriv g) (u + s)),
            norm_sub_le (g (u + 1)) (g u)]
      _ ≤ M + M + (L₀ / 2) * M := add_le_add (add_le_add hgu1 hgu0) hint_bd
      _ = C₁ * M := by dsimp only [C₁]; ring
  -- Differentiate the ODE once & twice for `k = 3, 4`!
  have hd3_eq : ∀ u : ℝ, deriv (deriv (deriv g)) u =
      (r7Potential ε X u + Λ) * deriv g u + (2 * r7Potential ε X u) * g u := fun u => by
    have heq : deriv (deriv g) = fun y => (r7Potential ε X y + Λ) * g y := funext hode
    rw [heq]
    have h1 : HasDerivAt (fun y => r7Potential ε X y + Λ) (2 * r7Potential ε X u) u :=
      (r7_potential_deriv ε X u).add_const Λ
    have h2 : HasDerivAt g (deriv g u) u := (hg.differentiable (by norm_num) u).hasDerivAt
    convert (h1.mul h2).deriv using 1; ring
  have hd4_eq : ∀ u : ℝ, deriv (deriv (deriv (deriv g))) u =
      (r7Potential ε X u + Λ) * deriv (deriv g) u +
      (4 * r7Potential ε X u) * deriv g u + (4 * r7Potential ε X u) * g u := fun u => by
    have heq : deriv (deriv (deriv g)) = fun y => (r7Potential ε X y + Λ) * deriv g y + (2 * r7Potential ε X y) * g y :=
      funext hd3_eq
    rw [heq]
    have h1 : HasDerivAt (fun y => r7Potential ε X y + Λ) (2 * r7Potential ε X u) u :=
      (r7_potential_deriv ε X u).add_const Λ
    have hg2 : ContDiff ℝ ((1 : ℕ) + 1) g := hg.of_le (by norm_num)
    have h2 : HasDerivAt (deriv g) (deriv (deriv g) u) u :=
      ((contDiff_succ_iff_deriv.mp hg2).2.2.differentiable (by simp) u).hasDerivAt
    have h3 : HasDerivAt (fun y => 2 * r7Potential ε X y) (4 * r7Potential ε X u) u := by
      convert (r7_potential_deriv ε X u).const_mul 2 using 1; ring
    have h4 : HasDerivAt g (deriv g u) u := (hg.differentiable (by norm_num) u).hasDerivAt
    convert ((h1.mul h2).add (h3.mul h4)).deriv using 1; ring
  intro k hk u hu
  have hu9 : u ∈ Set.Icc (-9 : ℝ) 9 := ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  interval_cases k
  · rw [iteratedDeriv_zero]
    exact (hg_bd u hu9).trans (le_mul_of_one_le_left hM (le_max_left _ _))
  · rw [iteratedDeriv_one]
    exact (h1_8 u hu).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hM)
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (h2_9 u hu9).trans (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hM)
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3_eq u]
    have h3 : ‖(r7Potential ε X u + Λ) * deriv g u + (2 * r7Potential ε X u) * g u‖ ≤ C₃ * M := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      have h1' := mul_le_mul (hVL_9 u hu9) (h1_8 u hu) (norm_nonneg _) (by dsimp only [L₀]; positivity)
      have h2' := mul_le_mul (mul_le_mul_of_nonneg_left (hV_9 u hu9) (by norm_num : (0 : ℝ) ≤ 2)) (hg_bd u hu9)
        (norm_nonneg _) (by positivity)
      dsimp only [C₃]; linarith only [h1', h2']
    exact h3.trans (mul_le_mul_of_nonneg_right
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hM)
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd4_eq u]
    have h4 : ‖(r7Potential ε X u + Λ) * deriv (deriv g) u +
        (4 * r7Potential ε X u) * deriv g u + (4 * r7Potential ε X u) * g u‖ ≤ C₄ * M := by
      have htri : ‖(r7Potential ε X u + Λ) * deriv (deriv g) u +
          (4 * r7Potential ε X u) * deriv g u + (4 * r7Potential ε X u) * g u‖ ≤
          ‖(r7Potential ε X u + Λ) * deriv (deriv g) u‖ +
          ‖(4 * r7Potential ε X u) * deriv g u‖ + ‖(4 * r7Potential ε X u) * g u‖ := by
        linarith only [norm_add_le ((r7Potential ε X u + Λ) * deriv (deriv g) u + (4 * r7Potential ε X u) * deriv g u)
          ((4 * r7Potential ε X u) * g u),
          norm_add_le ((r7Potential ε X u + Λ) * deriv (deriv g) u) ((4 * r7Potential ε X u) * deriv g u)]
      refine htri.trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      have h1' := mul_le_mul (hVL_9 u hu9) (h2_9 u hu9) (norm_nonneg _) (by dsimp only [L₀]; positivity)
      have h2' := mul_le_mul (mul_le_mul_of_nonneg_left (hV_9 u hu9) (by norm_num : (0 : ℝ) ≤ 4)) (h1_8 u hu)
        (norm_nonneg _) (by positivity)
      have h3' := mul_le_mul (mul_le_mul_of_nonneg_left (hV_9 u hu9) (by norm_num : (0 : ℝ) ≤ 4)) (hg_bd u hu9)
        (norm_nonneg _) (by positivity)
      dsimp only [C₄]; linarith only [h1', h2', h3']
    exact h4.trans (mul_le_mul_of_nonneg_right
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hM)

end Bfi47Scs


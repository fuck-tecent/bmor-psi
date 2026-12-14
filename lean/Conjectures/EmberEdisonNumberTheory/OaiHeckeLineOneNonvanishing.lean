import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original module DirichletL/Hecke/Boundary. SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.PortedHeckeBoundary

noncomputable section

open Complex Filter Asymptotics NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators Classical Topology

theorem re_log_comb_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re +
      (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

theorem re_log_cpow_comb_nonneg {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x)
    (y : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - (n : ℂ) ^ (-x : ℂ))).re +
      4 * (-log (1 - z * (n : ℂ) ^ (-(x + I * y)))).re +
      (-log (1 - z ^ 2 * (n : ℂ) ^ (-(x + 2 * I * y)))).re := by
  have hn' : (n : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), inv_lt_one_iff₀]
    exact .inr <| Real.one_lt_rpow (mod_cast one_lt_two.trans_le hn) <| zero_lt_one.trans hx
  have hz' : ‖z * (n : ℂ) ^ (-(I * y))‖ = 1 := by
    rw [norm_mul, hz, ← ofReal_natCast,
      norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (by omega : (0 : ℕ) < n))]
    simp
  convert! re_log_comb_nonneg (by positivity) hn' hz' using 6
  · simp only [ofReal_cpow n.cast_nonneg (-x), ofReal_natCast, ofReal_neg]
  · congr 2
    rw [neg_add, cpow_add _ _ <| mod_cast by omega, ← ofReal_neg,
      ofReal_cpow n.cast_nonneg (-x), ofReal_natCast, mul_left_comm]
  · rw [neg_add, cpow_add _ _ <| mod_cast by omega, ← ofReal_neg,
      ofReal_cpow n.cast_nonneg (-x), ofReal_natCast,
      show -(2 * I * y) = (2 : ℕ) * -(I * y) by ring, cpow_nat_mul, mul_pow,
      mul_left_comm]

theorem horizontal_isBigO_of_zero (F : ℂ → ℂ) (t : ℝ)
    (hF : DifferentiableAt ℂ F (1 + I * t)) (hz : F (1 + I * t) = 0) :
    (fun x : ℝ => F (1 + x + I * t)) =O[𝓝[>] 0] fun x : ℝ => (x : ℂ) := by
  simp_rw [add_comm (1 : ℂ), add_assoc]
  have h := hF.hasDerivAt
  rw [← zero_add (1 + _)] at h
  simpa only [zero_add, hz, sub_zero]
    using (Complex.isBigO_comp_ofReal_nhds
      (h.comp_add_const 0 _).differentiableAt.isBigO_sub) |>.mono nhdsWithin_le_nhds

theorem horizontal_isBigO_one (F : ℂ → ℂ) (t : ℝ)
    (hF : ContinuousAt F (1 + I * t)) :
    (fun x : ℝ => F (1 + x + I * t)) =O[𝓝[>] 0] fun _ => (1 : ℂ) := by
  refine IsBigO.mono ?_ nhdsWithin_le_nhds
  simp_rw [add_comm (1 : ℂ), add_assoc]
  rw [← zero_add (1 + _)] at hF
  exact hF.comp (f := fun x : ℝ => x + (1 + I * t)) (x := 0) (by fun_prop)
    |>.tendsto.isBigO_one ℂ

variable {K : Type} [Field K] [NumberField K] [Thesis.LTheory.{0}]

private theorem norm_product_ge_one (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (hS : ∀ v ∉ S, ψ.Unramified v) {x : ℝ} (hx : 1 < x) (t : ℝ) :
    1 ≤ ‖(1 : CFT.Hecke K).L S (x : ℂ) ^ 3 * ψ.L S (x + I * t) ^ 4 *
      (ψ ^ (2 : ℕ)).L S (x + 2 * I * t)‖ := by
  let f (η : CFT.Hecke K) (s : ℂ) (v : FinPlace K) : ℂ :=
    if v ∈ S then 1 else (η.eulerDen v s)⁻¹
  have hprod (η : CFT.Hecke K) (s : ℂ) (hs : 1 < s.re) :
      Tendsto (fun T : Finset (FinPlace K) => ∏ v ∈ T, f η s v) atTop (𝓝 (η.L S s)) :=
    η.L_hasProd S hs
  have hx₀ : 1 < (x : ℂ).re := by simpa using hx
  have hx₁ : 1 < (x + I * t : ℂ).re := by simpa using hx
  have hx₂ : 1 < (x + 2 * I * t : ℂ).re := by simpa using hx
  have h := (((hprod 1 x hx₀).pow 3).mul
    ((hprod ψ (x + I * t) hx₁).pow 4)).mul (hprod (ψ ^ (2 : ℕ)) (x + 2 * I * t) hx₂)
  apply ge_of_tendsto h.norm
  refine Eventually.of_forall fun T => ?_
  change 1 ≤ ‖(∏ v ∈ T, f 1 x v) ^ 3 * (∏ v ∈ T, f ψ (x + I * t) v) ^ 4 *
    (∏ v ∈ T, f (ψ ^ (2 : ℕ)) (x + 2 * I * t) v)‖
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, norm_prod]
  apply Finset.one_le_prod₀
  intro v _
  by_cases hv : v ∈ S
  · simp [f, hv]
  simp only [f, if_neg hv]
  have hexp (z : ℂ) (hz : z ≠ 0) : z⁻¹ = exp (-log z) := by rw [exp_neg, exp_log hz]
  rw [hexp _ ((1 : CFT.Hecke K).eulerDen_ne_zero v (zero_lt_one.trans hx₀).ne'),
    hexp _ (ψ.eulerDen_ne_zero v (zero_lt_one.trans hx₁).ne'),
    hexp _ ((ψ ^ (2 : ℕ)).eulerDen_ne_zero v (zero_lt_one.trans hx₂).ne')]
  simp only [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  have hnorm : ‖(ψ.euler v : ℂ)‖ = 1 := by rw [(hS v hv).euler_eq]; simp
  simpa only [CFT.Hecke.eulerDen, CFT.Hecke.euler_one, IntermediateField.coe_one,
    one_mul, (hS v hv).euler_pow, IntermediateField.coe_pow] using
      re_log_cpow_comb_nonneg (HeightOneSpectrum.one_lt_absNorm v) hx t hnorm

private theorem trivial_pole (S : Finset (FinPlace K)) :
    (fun x : ℝ => (1 : CFT.Hecke K).L S (1 + x)) =O[𝓝[>] 0] fun x => (1 : ℂ) / x := by
  obtain ⟨g, hg⟩ := exists_of_trivialL K
  let G : ℂ → ℂ := fun s => g s * ∏ v ∈ S, (1 : CFT.Hecke K).eulerDen v s
  have hG : ContinuousAt G 1 := by
    apply (hg.1 1).continuousAt.mul
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using
        (continuousAt_const : ContinuousAt (fun _ : ℂ => (1 : ℂ)) 1)
    | insert v T hv ih =>
      have h : ContinuousAt (fun s : ℂ => (1 : CFT.Hecke K).eulerDen v s *
          ∏ w ∈ T, (1 : CFT.Hecke K).eulerDen w s) 1 :=
        ((1 : CFT.Hecke K).analyticAt_eulerDen v 1).continuousAt.mul ih
      simpa only [Finset.prod_insert hv] using h
  have hR : (fun x : ℝ => G (1 + x)) =O[𝓝[>] 0] fun _ => (1 : ℂ) := by
    simpa only [ofReal_zero, mul_zero, add_zero] using horizontal_isBigO_one G 0 (by simpa using hG)
  have hB : (fun x : ℝ => (x : ℂ) * (1 : CFT.Hecke K).L S (1 + x)) =O[𝓝[>] 0]
      fun _ => (1 : ℂ) := hR.congr'
    (eventually_nhdsWithin_of_forall fun x hx => by
      have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
      dsimp only [G]
      rw [(1 : CFT.Hecke K).L_excision S, ← hg.meromorphicZeta_eq_L,
        meromorphicZeta, add_sub_cancel_left, ← mul_assoc, mul_div_cancel₀ _ hx'])
    (Filter.EventuallyEq.refl _ _)
  exact (isBigO_mul_iff_isBigO_div (eventually_nhdsWithin_of_forall
    (fun x hx => ofReal_ne_zero.mpr (ne_of_gt hx)))).mp hB

private theorem nonzero_off_real (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (hS : ∀ v ∉ S, ψ.Unramified v) (t : ℝ) (ht : t ≠ 0) :
    ψ.L S (1 + I * t) ≠ 0 := by
  intro hz
  have hpoint (y : ℝ) (hy : y ≠ 0) : (1 + I * y : ℂ) ≠ 1 := by
    intro h
    apply hy
    simpa using congrArg Complex.im h
  have h1 : DifferentiableAt ℂ (ψ.L S) (1 + I * t) :=
    (ψ.L_analyticAt S (fun _ => hpoint t ht)).differentiableAt
  have ht2 : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
  have h2 : ContinuousAt ((ψ ^ (2 : ℕ)).L S) (1 + I * ((2 * t : ℝ) : ℂ)) :=
    ((ψ ^ (2 : ℕ)).L_analyticAt S (fun _ => hpoint (2 * t) ht2)).continuousAt
  have hLower (x : ℝ) (hx : 0 < x) := norm_product_ge_one ψ S hS (show 1 < 1 + x by linarith) t
  have help (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ofReal_zero, zero_pow (by decide), mul_zero, mul_one]
    · rw [one_div, inv_pow, pow_succ _ 3, ← mul_assoc,
        inv_mul_cancel₀ <| pow_ne_zero 3 (ofReal_ne_zero.mpr hx), one_mul, mul_one]
  have H₀ : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0]
      fun x => (1 : CFT.Hecke K).L S (1 + x) ^ 3 *
        ψ.L S (1 + x + I * t) ^ 4 * (ψ ^ (2 : ℕ)).L S (1 + x + 2 * I * t) :=
    IsBigO.of_bound' <| eventually_nhdsWithin_of_forall fun x hx => by
      simpa only [norm_one, ofReal_add, ofReal_one] using hLower x hx
  have H := ((trivial_pole S).pow 3).mul ((horizontal_isBigO_of_zero (ψ.L S) t h1 hz).pow 4)
    |>.mul (horizontal_isBigO_one ((ψ ^ (2 : ℕ)).L S) (2 * t) h2)
  simp only [ofReal_mul, ofReal_ofNat, mul_left_comm I, ← mul_assoc, help] at H
  replace H := (H₀.trans H).norm_right
  simp only [norm_real] at H
  exact isLittleO_irrefl (.of_forall (fun _ => one_ne_zero)) <|
    H.of_norm_right.trans_isLittleO <| isLittleO_id_one.mono nhdsWithin_le_nhds

theorem nonzero (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (s : ℂ)
    (hs : s.re = 1) (hpole : s ≠ 1 ∨ ψ ≠ 1) : ψ.L S s ≠ 0 := by
  by_cases ht : s.im = 0
  · have hs1 : s = 1 := Complex.ext (by simpa using hs) (by simpa using ht)
    subst s
    have hp := hpole.resolve_left (fun h => h rfl)
    exact (ψ.L_meromorphicNFAt S 1).meromorphicOrderAt_eq_zero_iff.mp
      (by rw [ψ.L_order_one, if_neg hp])
  · have he : s = 1 + I * s.im := by apply Complex.ext <;> simp [hs]
    obtain ⟨T, hT⟩ := Thesis.outside_finset ψ.eventually_unramified
    have hST : (ψ.L (S ∪ T)) s ≠ 0 := by
      rw [he]
      exact nonzero_off_real ψ (S ∪ T) (fun v hv => hT v (fun h => hv (Finset.mem_union_right S h))) s.im ht
    rw [ψ.L_excision_of_subset (Finset.subset_union_left : S ⊆ S ∪ T)] at hST
    exact left_ne_zero_of_mul hST

end

end OAI.SevenEighths.PortedHeckeBoundary

theorem Conjectures.EmberEdisonNumberTheory.OaiHeckeLineOneNonvanishing :
    ∀ (K : Type) [Field K] [NumberField K] (ψ : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K)
      (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K)) (s : ℂ),
      s.re = 1 → (s ≠ 1 ∨ ψ ≠ 1) → ψ.L S s ≠ 0 := by
  intro K _ _ ψ S s hs hpole
  letI : OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{0} := OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory
  exact OAI.SevenEighths.PortedHeckeBoundary.nonzero ψ S s hs hpole

import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev003
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev011
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev013
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev014
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev015
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.BigOperators

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.BinomialPoly -/
section
open Polynomial Finset

namespace Matveev

variable (R : Type*) [Field R]

noncomputable def binomPoly (k : ℕ) : R[X] :=
  C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C ((i : R) + 1))

noncomputable def binomDelta (k l m : ℕ) (x : R) : R :=
  (hasseDeriv m (binomPoly R k ^ l)).eval x

variable {R}

lemma binomDelta_eq_coeff (k l m : ℕ) (x : R) :
    binomDelta R k l m x = (taylor x (binomPoly R k) ^ l).coeff m := by
  rw [binomDelta, ← taylor_coeff, taylor_pow]

lemma taylor_binomPoly (k : ℕ) (x : R) :
    taylor x (binomPoly R k) = C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C (x + i + 1)) := by
  rw [binomPoly, taylor_mul, taylor_C]
  congr 1
  rw [← taylorAlgHom_apply, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [taylorAlgHom_apply, taylor_apply, add_comp, X_comp, C_comp, add_assoc, ← C_add]
  ring_nf

variable [CharZero R]

lemma inv_factorial_mul_prod (k x : ℕ) :
    ((k.factorial : R))⁻¹ * ∏ i ∈ range k, ((x : R) + i + 1) = ((x + k).choose k : R) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose x k
  rw [Nat.ascFactorial_eq_prod_range] at h
  have h' : (∏ i ∈ range k, ((x : R) + i + 1)) = (k.factorial : R) * ((x + k).choose k : R) := by
    have := congrArg (fun n : ℕ ↦ (n : R)) h
    push_cast at this
    rw [← this]
    exact prod_congr rfl fun i _ ↦ by ring
  rw [h', ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

lemma eval_binomPoly_natCast (k x : ℕ) :
    (binomPoly R k).eval (x : R) = ((x + k).choose k : R) := by
  rw [binomPoly, eval_mul, eval_C, eval_prod, ← inv_factorial_mul_prod]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  ring

omit [CharZero R] in
 
lemma pow_mul_coeff_prod_one_add (a : R) (s : Multiset R) (m : ℕ) :
    a ^ m * ((s.map fun c ↦ 1 + C c * X).prod).coeff m =
      ((s.map fun c ↦ 1 + C (a * c) * X).prod).coeff m := by
  induction s using Multiset.induction_on generalizing m with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h <;> simp [h]
  | cons c s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, coeff_add, mul_assoc,
      coeff_C_mul]
    cases m with
    | zero => simpa using ih 0
    | succ m =>
      rw [coeff_X_mul, coeff_X_mul, mul_add, ih, ← ih m, pow_succ]
      ring

noncomputable def binomNat (k l m x V : ℕ) : ℕ :=
  (x + k).choose k ^ l *
    ((∏ i ∈ range k, (1 + Polynomial.C (V / (x + i + 1)) * X : ℕ[X])) ^ l).coeff m

theorem pow_mul_binomDelta_eq_binomNat (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    (V : R) ^ m * binomDelta R k l m x = binomNat k l m x V := by
  classical
  set s : Multiset R := (range k).val.map fun i : ℕ ↦ ((x : R) + i + 1)⁻¹ with hs
  have hne : ∀ i : ℕ, ((x : R) + i + 1) ≠ 0 := fun i ↦ by
    have : ((x + i + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    push_cast at this
    exact this
  
  have hfac : ∀ i : ℕ, X + C ((x : R) + i + 1) =
      C ((x : R) + i + 1) * (1 + C (((x : R) + i + 1)⁻¹) * X) := fun i ↦ by
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hne i), C_1, one_mul, add_comm]
  have htaylor : taylor (x : R) (binomPoly R k) =
      C ((x + k).choose k : R) * (s.map fun c ↦ 1 + C c * X).prod := by
    rw [taylor_binomPoly, prod_congr rfl (fun i _ ↦ hfac i), prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, inv_factorial_mul_prod, hs, Multiset.map_map, ← prod_eq_multiset_prod]
    rfl
  
  have hu : ∀ i ∈ range k, (V : R) * ((x : R) + i + 1)⁻¹ = ((V / (x + i + 1) : ℕ) : R) :=
    fun i hi ↦ by
      rw [Nat.cast_div (hV i (mem_range.mp hi)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
      push_cast
      ring
  rw [binomNat, binomDelta_eq_coeff, htaylor, mul_pow, ← C_pow, coeff_C_mul]
  have hmul : (s.map fun c ↦ 1 + C c * X).prod ^ l =
      ((l • s).map fun c ↦ 1 + C c * X).prod := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]
  rw [hmul, mul_left_comm, pow_mul_coeff_prod_one_add]
  have hprod : ((l • s).map fun c ↦ 1 + C ((V : R) * c) * X).prod =
      (∏ i ∈ range k, (1 + C ((V / (x + i + 1) : ℕ) : R) * X)) ^ l := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul, hs, Multiset.map_map, prod_eq_multiset_prod]
    congr 2
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    simp only [Function.comp_apply]
    rw [hu i (by simpa using hi)]
  have hmap : (∏ i ∈ range k, (1 + C ((V / (x + i + 1) : ℕ) : R) * X)) ^ l =
      Polynomial.map (Nat.castRingHom R)
        ((∏ i ∈ range k, (1 + Polynomial.C (V / (x + i + 1)) * X : ℕ[X])) ^ l) := by
    simp [Polynomial.map_prod]
  rw [hprod, hmap, coeff_map]
  push_cast
  rfl

theorem exists_pow_mul_binomDelta_eq (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    ∃ n : ℕ, (V : R) ^ m * binomDelta R k l m x = n :=
  ⟨_, pow_mul_binomDelta_eq_binomNat k l m x V hV⟩

theorem norm_binomDelta_le (k l m : ℕ) (z : ℂ) :
    ‖binomDelta ℂ k l m z‖ ≤ 2 ^ ((⌈‖z‖⌉₊ + k + 1) * l) := by
  classical
  set Y := ⌈‖z‖⌉₊
  
  set t : Multiset ℂ := l • (range k).val.map fun i : ℕ ↦ -(z + i + 1) with ht
  have hpoly : taylor z (binomPoly ℂ k) ^ l =
      C (((k.factorial : ℂ))⁻¹ ^ l) * (t.map fun a ↦ X - C a).prod := by
    rw [taylor_binomPoly, mul_pow, C_pow, ht, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_map, ← prod_eq_multiset_prod]
    congr 2
    refine prod_congr rfl fun i _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [binomDelta_eq_coeff, hpoly, coeff_C_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hcoeff := Baker.norm_coeff_prod_X_sub_C_le t m
  have hprod : (t.map fun a ↦ 1 + ‖a‖).prod ≤ ((k.factorial : ℝ) * 2 ^ (Y + 1 + k)) ^ l := by
    rw [ht, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map, ← prod_eq_multiset_prod]
    refine pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ by simp only [Function.comp_apply]; positivity)
      ?_ _
    have h1 : ∀ i ∈ range k, (Function.comp (fun a : ℂ ↦ 1 + ‖a‖) fun i : ℕ ↦ -(z + i + 1)) i ≤
        ((Y + 2 + i : ℕ) : ℝ) := fun i _ ↦ by
      simp only [Function.comp_apply, norm_neg]
      have hz : ‖z‖ ≤ Y := Nat.le_ceil _
      have := norm_add_le z ((i : ℂ) + 1)
      have h2 : ‖(i : ℂ) + 1‖ = i + 1 := by
        rw [show (i : ℂ) + 1 = ((i + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      push_cast
      rw [show z + (i : ℂ) + 1 = z + ((i : ℂ) + 1) by ring]
      linarith
    refine (prod_le_prod₀ (fun _ _ ↦ by simp only [Function.comp_apply]; positivity) h1).trans ?_
    have hasc := Nat.ascFactorial_eq_factorial_mul_choose (Y + 1) k
    rw [Nat.ascFactorial_eq_prod_range] at hasc
    have hch : ((Y + 1 + k).choose k : ℝ) ≤ 2 ^ (Y + 1 + k) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    calc ∏ i ∈ range k, ((Y + 2 + i : ℕ) : ℝ) = (((Y + 1 + 1).ascFactorial k : ℕ) : ℝ) := by
          rw [Nat.ascFactorial_eq_prod_range]; push_cast; exact prod_congr rfl fun i _ ↦ by ring
      _ = (k.factorial : ℝ) * ((Y + 1 + k).choose k : ℝ) := by
          rw [Nat.ascFactorial_eq_factorial_mul_choose]; push_cast; ring
      _ ≤ (k.factorial : ℝ) * 2 ^ (Y + 1 + k) := by gcongr
  have hk : (0 : ℝ) < k.factorial := by positivity
  calc ((k.factorial : ℝ))⁻¹ ^ l * ‖((t.map fun a ↦ X - C a).prod).coeff m‖
      ≤ ((k.factorial : ℝ))⁻¹ ^ l * ((k.factorial : ℝ) * 2 ^ (Y + 1 + k)) ^ l := by
        gcongr; exact hcoeff.trans hprod
    _ = 2 ^ ((Y + k + 1) * l) := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, ← pow_mul]
        congr 2
        ring

theorem binomNat_le (k l m x V : ℕ) (hV : ∀ i < k, x + i + 1 ∣ V) :
    (binomNat k l m x V : ℝ) ≤ (V : ℝ) ^ m * 2 ^ ((x + k + 1) * l) := by
  have h := pow_mul_binomDelta_eq_binomNat (R := ℂ) k l m x V hV
  have h2 := norm_binomDelta_le k l m (x : ℂ)
  rw [Complex.norm_natCast, Nat.ceil_natCast] at h2
  have h3 : ‖((binomNat k l m x V : ℕ) : ℂ)‖ = binomNat k l m x V := Complex.norm_natCast _
  rw [← h, norm_mul, norm_pow, Complex.norm_natCast] at h3
  rw [← h3]
  gcongr

end Matveev
end

/- Matveev.Cited.Blichfeldt -/
section
open MeasureTheory

namespace Matveev

theorem blichfeldt_count {ι : Type*} [Fintype ι] (Λ : AddSubgroup (ι → ℝ))
    (hΛ : intLattice ι ≤ Λ) (hN : (intLattice ι).relIndex Λ ≠ 0) (S : Set (ι → ℝ))
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)), (↑P ⊆ S) ∧ (∀ p ∈ P, p - v₀ ∈ Λ) ∧
      ((intLattice ι).relIndex Λ : ENNReal) * volume S ≤ P.card :=
  BlichfeldtProof.blichfeldt_count' Λ hΛ hN S hS hSb

end Matveev
end

/- Matveev.Cited.Interpolation -/
section
open Finset

namespace Matveev

theorem interp_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (X T : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} {r R B₁ B₂ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ / 2) (hzR : ‖z‖ < R)
    (hdisc : ∀ k < X, |apPt X δ k| + r < R) (hz : ∀ k < X, 2 * r ≤ ‖z - (apPt X δ k : ℂ)‖)
    (hB₁ : ∀ ζ : ℂ, ‖ζ‖ = R →
      ‖apPc X δ z ^ (T + 1)‖ * ‖f ζ‖ ≤ B₁ * ‖apPc X δ ζ ^ (T + 1)‖)
    (hB₂ : ∀ k < X, ∀ ξ : ℂ, ‖ξ - (apPt X δ k : ℂ)‖ = r →
      ‖apPc X δ z ^ (T + 1)‖ ≤ B₂ * ‖apPc X δ ξ ^ (T + 1)‖) :
    ‖f z‖ ≤ R / (R - ‖z‖) * B₁ +
      ∑ k ∈ range X, ∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * r ^ τ * B₂ :=
  InterpFormula.interp_bound' hf X T hδ hr hrδ hzR hdisc hz hB₁ hB₂

theorem lemma161_small_circle (X : ℕ) (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) {z : ℝ}
    (hz : ∀ k < X, z ≠ apPt X δ k) (k : ℕ) (hk : k < X) {ξ : ℂ}
    (hξ : ‖ξ - (apPt X δ k : ℂ)‖ =
      1 / 2 * min δ ((range X).inf' (nonempty_range_iff.mpr (by omega)) fun j ↦ |z - apPt X δ j|)) :
    ‖apPc X δ (z : ℂ)‖ ≤
      (2 * Real.exp 1 * max |z| ((X : ℝ) / 2 * δ) / (δ * X)) ^ X * ‖apPc X δ ξ‖ :=
  SmallCircle.small_circle X hX hδ hz k hk hξ

end Matveev
end

/- Matveev.ConstMono -/
section
open Real

namespace Matveev

lemma Cn_one_le_two (n : ℕ) (hn : 2 ≤ n) : Cn n 1 ≤ Cn n 2 := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he := exp_one_gt_d9
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set P := 16 / (n.factorial : ℝ) * exp 1 ^ n * ((n : ℝ) + 2) * (4 * ((n : ℝ) + 1)) ^ (n + 1)
    with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn n 1 = P * ((2 * n + 3) * (exp 1 * n / 2)) := by
    unfold Cn; rw [hP]; push_cast; ring
  have e2 : Cn n 2 = P * ((1 / 2) * (2 * n + 5) * (exp 1 * n / 2) ^ 2) := by
    unfold Cn; rw [hP]; push_cast; ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hP0
  set y := exp 1 * n / 2 with hy
  have hy2 : 2 ≤ y := by rw [hy]; nlinarith
  have h3 : 0 ≤ (1 / 2) * (2 * (n : ℝ) + 5) * y - (2 * n + 3) := by nlinarith
  have h4 := mul_nonneg (show (0 : ℝ) ≤ y by linarith) h3
  nlinarith

lemma Cn_chi_mono {n χ χ' : ℕ} (hn : 2 ≤ n) (hχ : χ = 1 ∨ χ = 2) (hχ' : χ' = 1 ∨ χ' = 2)
    (h : χ' ≤ χ) : Cn n χ' ≤ Cn n χ := by
  rcases hχ with rfl | rfl <;> rcases hχ' with rfl | rfl
  · exact le_rfl
  · omega
  · exact Cn_one_le_two n hn
  · exact le_rfl

lemma chi_comp_le {K : Type*} [Field K] (σ : K →+* ℂ) {E : Type*} [Field E] (f : E →+* K) :
    chi (σ.comp f) ≤ chi σ := by
  unfold chi
  by_cases h2 : ∀ x, (σ x).im = 0
  · have h1 : ∀ x, ((σ.comp f) x).im = 0 := fun x ↦ h2 (f x)
    simp only [h1, h2, implies_true, ↓reduceIte, le_refl]
  · simp only [h2, ↓reduceIte]
    split_ifs <;> omega

lemma C0_mono_D {n : ℕ} (hn : 1 ≤ n) {D D' : ℝ} (hD : 1 ≤ D) (hDD : D ≤ D') :
    C0 n D ≤ C0 n D' := by
  unfold C0
  have hD0 : 0 < D := by linarith
  have hl : 0 < log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply log_le_log (by positivity)
  have hl' : log (exp 1 * D) ≤ log (exp 1 * D') :=
    log_le_log (by positivity) (by nlinarith [exp_pos 1])
  gcongr

lemma W0_mono_D {B D D' : ℝ} (hB : 0 < B) (hD : 1 ≤ D) (hDD : D ≤ D') : W0 B D ≤ W0 B D' := by
  unfold W0
  have hD0 : 0 < D := by linarith
  have hl : 0 < log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  apply log_le_log (by positivity)
  have hl' : log (exp 1 * D) ≤ log (exp 1 * D') :=
    log_le_log (by positivity) (by nlinarith [exp_pos 1])
  have : 0 < D' := by linarith
  gcongr

lemma C0_pos' {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 1 ≤ D) : 0 < C0 n D := by
  unfold C0
  have hD0 : 0 < D := by linarith
  have hl : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply log_pos
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5.5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have h2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD
  have h3 : (1 : ℝ) < exp (4.4 * n + 7) := one_lt_exp_iff.mpr (by positivity)
  calc (1 : ℝ) < exp (4.4 * n + 7) * 1 * 1 * 1 := by linarith
    _ ≤ _ := by gcongr

end Matveev
end

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 1 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/BesselSeries/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselSeries

noncomputable section

open scoped BigOperators Topology

def orderProduct (z : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, ((k : ℂ) + 1 + z)

def term (w z : ℂ) (n : ℕ) : ℂ :=
  w ^ n / ((n.factorial : ℂ) * orderProduct z n)

def orderSum (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, ((k : ℂ) + 1 + z)⁻¹

def termDeriv (w z : ℂ) (n : ℕ) : ℂ := -term w z n * orderSum z n

def remainder (w z : ℂ) : ℂ := ∑' n : ℕ, term w z (n + 1)

def remainderDeriv (w z : ℂ) : ℂ := ∑' n : ℕ, termDeriv w z (n + 1)

@[simp] lemma orderProduct_zero (z : ℂ) : orderProduct z 0 = 1 := by
  simp [orderProduct]

lemma orderProduct_succ (z : ℂ) (n : ℕ) :
    orderProduct z (n + 1) = orderProduct z n * ((n : ℂ) + 1 + z) := by
  simp [orderProduct, Finset.prod_range_succ]

@[simp] lemma term_zero (w z : ℂ) : term w z 0 = 1 := by simp [term]

lemma term_succ (w z : ℂ) (n : ℕ) :
    term w z (n + 1) = term w z n * (w / (n + 1) / ((n : ℂ) + 1 + z)) := by
  simp only [term, pow_succ, Nat.factorial_succ, Nat.cast_mul, orderProduct_succ,
    Nat.cast_add, Nat.cast_one, div_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

@[simp] lemma orderSum_zero (z : ℂ) : orderSum z 0 = 0 := by simp [orderSum]

lemma orderSum_succ (z : ℂ) (n : ℕ) :
    orderSum z (n + 1) = orderSum z n + ((n : ℂ) + 1 + z)⁻¹ := by
  simp [orderSum, Finset.sum_range_succ]

lemma half_le_norm_factor {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    (1 / 2 : ℝ) ≤ ‖(n : ℂ) + 1 + z‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + z)
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma factor_ne_zero {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    (n : ℂ) + 1 + z ≠ 0 := by
  have h := half_le_norm_factor hz n
  intro he
  norm_num [he] at h

lemma hasDerivAt_term {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    HasDerivAt (fun z ↦ term w z n) (termDeriv w z n) z := by
  induction n with
  | zero => simpa [termDeriv] using (hasDerivAt_const z (1 : ℂ))
  | succ n ih =>
    have hfac : HasDerivAt (fun z : ℂ ↦ (n : ℂ) + 1 + z) 1 z :=
      (hasDerivAt_id z).const_add _
    have hdiv := (hasDerivAt_const z (w / (n + 1))).div hfac (factor_ne_zero hz n)
    have hmul := ih.mul hdiv
    simp only [term_succ] at hmul ⊢
    convert hmul using 1
    dsimp [termDeriv]
    rw [term_succ, orderSum_succ]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp [factor_ne_zero hz n, hn]
    ring

end
end Erdos287.BesselSeries
end

-- Source: Erdos287/BesselSeries/Bounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselSeries

noncomputable section

open scoped BigOperators Topology

lemma norm_inv_factor_le_two {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    ‖((n : ℂ) + 1 + z)⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  have h := half_le_norm_factor hz n
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h
  simpa using hi

lemma norm_term_le_geometric {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖term w z n‖ ≤ (2 * ‖w‖) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ ‖(n : ℂ) + 1‖ := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hdiv : ‖w / (n + 1) / ((n : ℂ) + 1 + z)‖ ≤ 2 * ‖w‖ := by
      rw [div_eq_mul_inv _ ((n : ℂ) + 1 + z), norm_mul]
      calc
        ‖w / ((n : ℂ) + 1)‖ * ‖((n : ℂ) + 1 + z)⁻¹‖ ≤ ‖w‖ * 2 := by
          apply mul_le_mul
          · rw [norm_div]
            exact div_le_self (norm_nonneg _) hn
          · exact norm_inv_factor_le_two hz n
          · positivity
          · positivity
        _ = _ := mul_comm _ _
    rw [term_succ, norm_mul]
    calc
      _ ≤ (2 * ‖w‖) ^ n * (2 * ‖w‖) :=
        mul_le_mul ih hdiv (norm_nonneg _) (by positivity)
      _ = _ := (pow_succ _ _).symm

lemma norm_orderSum_le {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    ‖orderSum z n‖ ≤ 2 * n := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖((k : ℂ) + 1 + z)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (2 : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ norm_inv_factor_le_two hz k
    _ = _ := by simp; ring

lemma norm_termDeriv_le {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖termDeriv w z n‖ ≤ 2 * (4 * ‖w‖) ^ n := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ = ‖term w z n‖ * ‖orderSum z n‖ := by simp [termDeriv]
    _ ≤ (2 * ‖w‖) ^ n * (2 * n) :=
      mul_le_mul (norm_term_le_geometric hz w n) (norm_orderSum_le hz n)
        (norm_nonneg _) (by positivity)
    _ ≤ (2 * ‖w‖) ^ n * (2 * 2 ^ n) := by gcongr
    _ = 2 * ((2 * ‖w‖) ^ n * 2 ^ n) := by ring
    _ = _ := by rw [← mul_pow]; congr 2; ring

theorem summable_norm_term {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 2 * ‖w‖ < 1) : Summable (fun n : ℕ ↦ ‖term w z n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_term_le_geometric hz w) (summable_geometric_of_lt_one (by positivity) hw)

theorem summable_term {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 2 * ‖w‖ < 1) : Summable (term w z) :=
  (summable_norm_term hz hw).of_norm

theorem summable_norm_termDeriv {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 4 * ‖w‖ < 1) : Summable (fun n : ℕ ↦ ‖termDeriv w z n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_termDeriv_le hz w) ((summable_geometric_of_lt_one (by positivity) hw).mul_left 2)

theorem norm_remainder_le {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 2 * ‖w‖ < 1) : ‖remainder w z‖ ≤ (2 * ‖w‖) / (1 - 2 * ‖w‖) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * ‖w‖) hw
  have hnorm := (summable_norm_term hz hw).comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  calc
    _ ≤ ∑' n : ℕ, ‖term w z (n + 1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (2 * ‖w‖) ^ (n + 1) :=
      hnorm.tsum_le_tsum (fun n ↦ norm_term_le_geometric hz w (n + 1))
        (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h))
    _ = _ := by
      simp_rw [pow_succ, mul_comm _ (2 * ‖w‖)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hw]
      ring

theorem norm_remainderDeriv_le {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re)
    (hw : 4 * ‖w‖ < 1) :
    ‖remainderDeriv w z‖ ≤ 2 * (4 * ‖w‖) / (1 - 4 * ‖w‖) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 4 * ‖w‖) hw
  have hnorm := (summable_norm_termDeriv hz hw).comp_injective
    (fun _ _ h ↦ Nat.succ.inj h)
  calc
    _ ≤ ∑' n : ℕ, ‖termDeriv w z (n + 1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, 2 * (4 * ‖w‖) ^ (n + 1) :=
      hnorm.tsum_le_tsum (fun n ↦ norm_termDeriv_le hz w (n + 1))
        ((hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left 2)
    _ = _ := by
      simp_rw [pow_succ]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hw]
      ring

end
end Erdos287.BesselSeries
end

-- Source: Erdos287/BesselSeries/FactorialBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselSeries

noncomputable section

lemma three_quarters_factor_le_norm {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) (n : ℕ) :
    (3 / 4 : ℝ) * (n + 1) ≤ ‖(n : ℂ) + 1 + z‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + z)
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma factorial_product_le_norm {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) (n : ℕ) :
    (3 / 4 : ℝ) ^ n * n.factorial ≤ ‖orderProduct z n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderProduct_succ, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    calc
      _ = ((3 / 4 : ℝ) ^ n * n.factorial) * ((3 / 4 : ℝ) * (n + 1)) := by ring
      _ ≤ _ := mul_le_mul ih (three_quarters_factor_le_norm hz n) (by positivity)
        (norm_nonneg _)

theorem norm_term_le_factorial {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖term w z n‖ ≤ (4 * ‖w‖ / 3) ^ n / (n.factorial : ℝ) ^ 2 := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp := factorial_product_le_norm hz n
  calc
    _ = ‖w‖ ^ n / ((n.factorial : ℝ) * ‖orderProduct z n‖) := by
      simp [term, norm_pow]
    _ ≤ ‖w‖ ^ n / ((n.factorial : ℝ) * ((3 / 4 : ℝ) ^ n * n.factorial)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hp hf.le)
    _ = _ := by
      rw [show 4 * ‖w‖ / 3 = ‖w‖ / (3 / 4) by ring, div_pow ‖w‖ (3 / 4 : ℝ) n, div_div]
      congr 1
      ring

end
end Erdos287.BesselSeries
end

-- Source: Erdos287/BesselSeries/OrderAnalytic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselSeries

noncomputable section

open scoped Topology

def orderDomain : Set ℂ := {z | -(1 / 2 : ℝ) < z.re}

lemma isOpen_orderDomain : IsOpen orderDomain :=
  isOpen_lt continuous_const Complex.continuous_re

lemma isPreconnected_orderDomain : IsPreconnected orderDomain :=
  (convex_halfSpace_gt Complex.reLm.isLinear (-(1 / 2 : ℝ))).isPreconnected

theorem hasDerivAt_remainder {w z : ℂ} (hw : 4 * ‖w‖ < 1)
    (hz : z ∈ orderDomain) :
    HasDerivAt (remainder w) (remainderDeriv w z) z := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 4 * ‖w‖) hw
  have hu : Summable (fun n : ℕ ↦ 2 * (4 * ‖w‖) ^ (n + 1)) :=
    (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left 2
  have hw' : 2 * ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  have hz' : -(1 / 2 : ℝ) < z.re := hz
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (y : ℂ) ↦ term w y (n + 1))
    (g' := fun (n : ℕ) (y : ℂ) ↦ termDeriv w y (n + 1)) hu isOpen_orderDomain
    isPreconnected_orderDomain
    (fun n y (hy : -(1 / 2 : ℝ) < y.re) ↦ hasDerivAt_term (le_of_lt hy) w (n + 1))
    (fun n y (hy : -(1 / 2 : ℝ) < y.re) ↦ norm_termDeriv_le (le_of_lt hy) w (n + 1))
    hz ((summable_term (le_of_lt hz') hw').comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)) hz
  exact h

end
end Erdos287.BesselSeries
end

-- Source: Erdos287/BesselSeries/Native.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselSeries

noncomputable section

open scoped BigOperators Topology

lemma orderProduct_eq_pochhammer (z : ℂ) (n : ℕ) :
    orderProduct z n = (ascPochhammer ℂ n).eval (z + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderProduct_succ, ascPochhammer_succ_eval, ih]
    congr 1
    ring

lemma gamma_orderProduct {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    Complex.Gamma (z + 1 + n) = Complex.Gamma (z + 1) * orderProduct z n := by
  have hgamma : Complex.Gamma (z + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (z + 1) (fun k he ↦ by
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  rw [← orderProduct_eq_pochhammer] at h
  exact (div_eq_iff hgamma).mp h |>.trans (mul_comm _ _)

lemma regularized_term_eq {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {z + 1} n * w ^ n =
      term w z n / Complex.Gamma (z + 1) := by
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton]
  rw [gamma_orderProduct hz]
  simp only [term, div_eq_mul_inv, mul_inv_rev]
  ring

lemma regularized_eq_tsum {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    Complex.regularizedHGFun 0 {z + 1} w =
      (∑' n : ℕ, term w z n) / Complex.Gamma (z + 1) := by
  change (∑' n : ℕ, Complex.regularizedHGFunSeries 0 {z + 1} n (fun _ ↦ w)) = _
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  simp_rw [regularized_term_eq hz]
  exact tsum_div_const

theorem summable_term_all {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    Summable (term w z) := by
  have hs : Summable (fun n : ℕ ↦
      Complex.regularizedHGFunSeries 0 {z + 1} n (fun _ ↦ w)) :=
    (Complex.regularizedHGFunSeries 0 {z + 1}).summable
      (by simp [Complex.radius_regularizedHGFunSeries_zero_eq_top])
  have hgamma : Complex.Gamma (z + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  apply (hs.mul_right (Complex.Gamma (z + 1))).congr
  intro n
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, regularized_term_eq hz]
  exact div_mul_cancel₀ _ hgamma

theorem summable_norm_term_all {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    Summable (fun n : ℕ ↦ ‖term w z n‖) :=
  (summable_term_all hz w).norm

lemma tsum_term_eq_one_add_remainder {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    (∑' n : ℕ, term w z n) = 1 + remainder w z := by
  rw [← (summable_term_all hz w).sum_add_tsum_nat_add 1]
  simp [remainder]

def I (z x : ℂ) : ℂ :=
  (x / 2) ^ z * Complex.regularizedHGFun 0 {z + 1} ((x / 2) ^ 2)

theorem besselJ_eq_prefactor_mul_remainder {z x : ℂ}
    (hz : -(1 / 2 : ℝ) ≤ z.re) :
    Complex.besselJ z x =
      (x / 2) ^ z / Complex.Gamma (z + 1) * (1 + remainder (-(x / 2) ^ 2) z) := by
  rw [Complex.besselJ, regularized_eq_tsum hz, tsum_term_eq_one_add_remainder hz]
  ring

theorem I_eq_prefactor_mul_remainder {z x : ℂ}
    (hz : -(1 / 2 : ℝ) ≤ z.re) :
    I z x = (x / 2) ^ z / Complex.Gamma (z + 1) *
      (1 + remainder ((x / 2) ^ 2) z) := by
  rw [I, regularized_eq_tsum hz, tsum_term_eq_one_add_remainder hz]
  ring

end
end Erdos287.BesselSeries
end

-- Source: Erdos287/BesselSeries/SmallArgument.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselSeries

noncomputable section

def R (x : ℝ) (z : ℂ) : ℂ := remainder (-((x : ℂ) / 2) ^ 2) z

lemma norm_square_argument {x : ℝ} (hx : 0 ≤ x) :
    ‖((x : ℂ) / 2) ^ 2‖ = x ^ 2 / 4 := by
  simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  ring

lemma small_argument_sq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100) :
    x ^ 2 ≤ 1 / 10000 := by nlinarith

lemma small_argument_norm {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100) :
    4 * ‖((x : ℂ) / 2) ^ 2‖ < 1 := by
  rw [norm_square_argument hx]
  nlinarith [small_argument_sq hx hx']

lemma norm_remainder_small {x : ℝ} {w z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) (hw : ‖w‖ = x ^ 2 / 4) :
    ‖remainder w z‖ ≤ x ^ 2 := by
  have hsq := small_argument_sq hx hx'
  have hw' : 2 * ‖w‖ < 1 := by rw [hw]; nlinarith
  have h := norm_remainder_le hz hw'
  rw [hw] at h
  refine h.trans ((div_le_iff₀ (by nlinarith : 0 < 1 - 2 * (x ^ 2 / 4))).mpr ?_)
  have hm := mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - x ^ 2 by linarith)
  nlinarith

lemma norm_remainderDeriv_small {x : ℝ} {w z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) (hw : ‖w‖ = x ^ 2 / 4) :
    ‖remainderDeriv w z‖ ≤ 3 * x ^ 2 := by
  have hsq := small_argument_sq hx hx'
  have hw' : 4 * ‖w‖ < 1 := by rw [hw]; nlinarith
  have h := norm_remainderDeriv_le hz hw'
  rw [hw] at h
  refine h.trans ((div_le_iff₀ (by nlinarith : 0 < 1 - 4 * (x ^ 2 / 4))).mpr ?_)
  have hm := mul_nonneg (sq_nonneg x) (show 0 ≤ 1 / 3 - x ^ 2 by linarith)
  nlinarith

theorem norm_R_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) : ‖R x z‖ ≤ x ^ 2 := by
  exact norm_remainder_small hx hx' (by linarith) (by rw [norm_neg, norm_square_argument hx])

theorem hasDerivAt_R {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) :
    HasDerivAt (R x) (remainderDeriv (-((x : ℂ) / 2) ^ 2) z) z := by
  apply hasDerivAt_remainder
  · simpa only [norm_neg] using small_argument_norm hx hx'
  · change -(1 / 2 : ℝ) < z.re
    linarith

theorem norm_deriv_R_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) : ‖deriv (R x) z‖ ≤ 3 * x ^ 2 := by
  rw [(hasDerivAt_R hx hx' hz).deriv]
  exact norm_remainderDeriv_small hx hx' (by linarith)
    (by rw [norm_neg, norm_square_argument hx])

theorem besselJ_eq {x : ℝ} {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) :
    Complex.besselJ z x = ((x : ℂ) / 2) ^ z / Complex.Gamma (z + 1) * (1 + R x z) :=
  besselJ_eq_prefactor_mul_remainder (by linarith)

end
end Erdos287.BesselSeries
end

-- Source: Erdos287/BesselSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section

end

-- Source: Erdos287/BesselOrder/GammaBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselOrder

noncomputable section

open scoped Topology

def logGamma (s : ℝ) : ℝ := Real.log (Real.Gamma s)

def psi (s : ℝ) : ℝ := deriv logGamma s

lemma differentiableAt_logGamma {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ logGamma s :=
  (Real.differentiableAt_Gamma (fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)).log (Real.Gamma_pos_of_pos hs).ne'

lemma psi_eq {s : ℝ} (hs : 0 < s) :
    psi s = deriv Real.Gamma s / Real.Gamma s := by
  exact deriv.log (Real.differentiableAt_Gamma (fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)) (Real.Gamma_pos_of_pos hs).ne'

lemma monotoneOn_psi : MonotoneOn psi (Set.Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv (fun _ hs ↦ differentiableAt_logGamma hs)

lemma psi_one_half : psi (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  rw [psi_eq (by norm_num), Real.hasDerivAt_Gamma_one_half.deriv, Real.Gamma_one_half_eq]
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

lemma psi_two : psi 2 = 1 - Real.eulerMascheroniConstant := by
  have hd := Real.deriv_Gamma_nat 1
  norm_num [harmonic_succ] at hd
  rw [psi_eq (by norm_num), hd]
  norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  ring

theorem abs_psi_le_three {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 2) : |psi s| ≤ 3 := by
  have hlo := monotoneOn_psi (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
    (by change 0 < s; linarith) hs
  have hhi := monotoneOn_psi (by change 0 < s; linarith)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) hs'
  rw [psi_one_half] at hlo
  rw [psi_two] at hhi
  have hglo := Real.one_half_lt_eulerMascheroniConstant
  have hghi := Real.eulerMascheroniConstant_lt_two_thirds
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_psi_one_add_le_three {z : ℝ} (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) :
    |psi (1 + z)| ≤ 3 :=
  abs_psi_le_three (by linarith) (by linarith)

theorem Gamma_le_two {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 2) : Real.Gamma s ≤ 2 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (show s ∈ Set.Icc (1 / 2) 2 from ⟨hs, hs'⟩)
  apply h.trans
  rw [max_le_iff, Real.Gamma_one_half_eq]
  constructor
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [Real.pi_lt_four]⟩
  · norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

end
end Erdos287.BesselOrder
end

-- Source: Erdos287/BesselConnection/IFundamental/PowerSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Filter Metric Set
open scoped Topology

def powerSum (c : ℕ → ℂ) (w : ℂ) : ℂ := ∑' n : ℕ, c n * w ^ n
def shiftedCoefficient (c : ℕ → ℂ) (n : ℕ) : ℂ := (n + 1 : ℕ) * c (n + 1)

lemma norm_shiftedCoefficient_le {c : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ A * B ^ n) (n : ℕ) :
    ‖shiftedCoefficient c n‖ ≤ (2 * A * B) * (2 * B) ^ n := by
  have hn : (n + 1 : ℕ) ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
  have hnr : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hn
  rw [shiftedCoefficient, norm_mul, Complex.norm_natCast]
  have hh := mul_le_mul hnr (hc (n + 1)) (norm_nonneg _) (by positivity)
  convert hh using 1
  rw [pow_succ, pow_succ, mul_pow]
  ring

lemma summable_power_terms {c : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ A * B ^ n) {w : ℂ} (hw : B * ‖w‖ < 1) :
    Summable (fun n => c n * w ^ n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hw).mul_left A)
  intro n
  rw [norm_mul, norm_pow, mul_pow]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg w) n)

lemma powerSum_eq_zero_add {c : ℕ → ℂ} {w : ℂ} (hs : Summable (fun n => c n * w ^ n)) :
    powerSum c w = c 0 + ∑' n : ℕ, c (n + 1) * w ^ (n + 1) := by
  have h := hs.sum_add_tsum_nat_add 1
  simpa only [powerSum, Finset.sum_range_one, pow_zero, mul_one] using h.symm

theorem hasDerivAt_powerSum {c : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hc : ∀ n, ‖c n‖ ≤ A * B ^ n) {w : ℂ} (hw : ‖w‖ < 1 / (4 * B)) :
    HasDerivAt (powerSum c) (powerSum (shiftedCoefficient c) w) w := by
  let R : ℝ := 1 / (4 * B)
  have hR : 0 < R := by dsimp [R]; positivity
  have hsum : Summable (fun n : ℕ => (2 * A * B) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hder (n : ℕ) (z : ℂ) :
      HasDerivAt (fun z : ℂ => c (n + 1) * z ^ (n + 1))
        (shiftedCoefficient c n * z ^ n) z := by
    convert! ((hasDerivAt_id z).pow (n + 1)).const_mul (c (n + 1)) using 1 <;>
      simp only [shiftedCoefficient, Nat.add_sub_cancel, mul_one, id_eq] <;> ring
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      ‖shiftedCoefficient c n * z ^ n‖ ≤ (2 * A * B) * (1 / 2 : ℝ) ^ n := by
    have hzR : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    have hbase : (2 * B) * ‖z‖ ≤ 1 / 2 := by
      have hh := (lt_div_iff₀ (show 0 < 4 * B by positivity)).mp hzR
      linarith
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ((2 * A * B) * (2 * B) ^ n) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (norm_shiftedCoefficient_le hA hB.le hc n) (by positivity)
      _ = (2 * A * B) * ((2 * B) * ‖z‖) ^ n := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ (2 * B) * ‖z‖) hbase _) (by positivity)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_self] using hR
  have hwR : w ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right] using hw
  have hd := hasDerivAt_tsum_of_isPreconnected hsum isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n z _ => hder n z) hbound h0 (by simp : Summable (fun n : ℕ => c (n + 1) * (0 : ℂ) ^ (n + 1))) hwR
  have heq : powerSum c =ᶠ[𝓝 w] fun z => c 0 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1) := by
    filter_upwards [isOpen_ball.mem_nhds hwR] with z hz
    apply powerSum_eq_zero_add
    apply summable_power_terms hA hB.le hc
    have hzR : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    have hh := (lt_div_iff₀ (show 0 < 4 * B by positivity)).mp hzR
    linarith
  simpa only [zero_add, powerSum] using ((hasDerivAt_const w (c 0)).add hd).congr_of_eventuallyEq heq

end

end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/IFundamental/Normalized.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries

def normalizedCoefficient (ν : ℂ) (n : ℕ) : ℂ := term 1 ν n
def normalizedSeries (ν : ℂ) : ℂ → ℂ := powerSum (normalizedCoefficient ν)
def normalizedFirst (ν : ℂ) : ℂ → ℂ := powerSum (shiftedCoefficient (normalizedCoefficient ν))
def normalizedSecond (ν : ℂ) : ℂ → ℂ := powerSum (shiftedCoefficient (shiftedCoefficient (normalizedCoefficient ν)))

lemma normalizedCoefficient_bound {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    ‖normalizedCoefficient ν n‖ ≤ (2 : ℝ) ^ n := by
  simpa only [normalizedCoefficient, norm_one, mul_one] using norm_term_le_geometric hν 1 n

lemma normalizedFirstCoefficient_bound {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    ‖shiftedCoefficient (normalizedCoefficient ν) n‖ ≤ 4 * (4 : ℝ) ^ n := by
  convert norm_shiftedCoefficient_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
    (fun n => by simpa using normalizedCoefficient_bound hν n) n
    using 1 <;> norm_num

lemma normalizedCoefficient_step {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    ((n : ℂ) + 1 + ν) * shiftedCoefficient (normalizedCoefficient ν) n = normalizedCoefficient ν n := by
  rw [shiftedCoefficient, normalizedCoefficient, term_succ, normalizedCoefficient]
  have hfac := factor_ne_zero hν n
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp

theorem hasDerivAt_normalizedSeries {ν w : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (hw : ‖w‖ < 1 / 8) :
    HasDerivAt (normalizedSeries ν) (normalizedFirst ν w) w := by
  apply hasDerivAt_powerSum (A := 1) (B := 2) (by norm_num) (by norm_num)
    (fun n => by simpa using normalizedCoefficient_bound hν n)
  norm_num
  exact hw

theorem hasDerivAt_normalizedFirst {ν w : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (hw : ‖w‖ < 1 / 16) :
    HasDerivAt (normalizedFirst ν) (normalizedSecond ν w) w := by
  apply hasDerivAt_powerSum (A := 4) (B := 4) (by norm_num) (by norm_num)
    (normalizedFirstCoefficient_bound hν)
  norm_num
  exact hw

lemma normalizedSeries_eq_tsum {ν : ℂ} (w : ℂ) : normalizedSeries ν w = ∑' n : ℕ, term w ν n := by
  unfold normalizedSeries powerSum
  apply tsum_congr
  intro n
  simp only [normalizedCoefficient, term, one_pow]
  ring

theorem normalized_bessel_equation {ν w : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (hw : ‖w‖ < 1 / 16) :
    w * normalizedSecond ν w + (ν + 1) * normalizedFirst ν w - normalizedSeries ν w = 0 := by
  have hs0 : Summable (fun n => normalizedCoefficient ν n * w ^ n) :=
    summable_power_terms (A := 1) (B := 2) (by norm_num) (by norm_num)
      (fun n => by simpa using normalizedCoefficient_bound hν n) (by linarith)
  have hs1 : Summable (fun n => shiftedCoefficient (normalizedCoefficient ν) n * w ^ n) :=
    summable_power_terms (A := 4) (B := 4) (by norm_num) (by norm_num)
      (normalizedFirstCoefficient_bound hν) (by linarith)
  let m : ℕ → ℂ := fun n => (n : ℂ) * shiftedCoefficient (normalizedCoefficient ν) n
  have hterm (n : ℕ) : normalizedCoefficient ν n * w ^ n -
      (ν + 1) * (shiftedCoefficient (normalizedCoefficient ν) n * w ^ n) = m n * w ^ n := by
    have hh := normalizedCoefficient_step hν n
    dsimp only [m]
    linear_combination -(w ^ n) * hh
  have hm : Summable (fun n => m n * w ^ n) :=
    (hs0.sub (hs1.mul_left (ν + 1))).congr hterm
  have hmoment : powerSum m w = w * normalizedSecond ν w := by
    rw [powerSum_eq_zero_add hm]
    have hm0 : m 0 = 0 := by simp [m]
    rw [hm0, zero_add]
    unfold normalizedSecond powerSum
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [m, shiftedCoefficient]
    ring
  have heq : normalizedSeries ν w = (ν + 1) * normalizedFirst ν w + powerSum m w := by
    calc
      _ = ∑' n : ℕ, ((ν + 1) * (shiftedCoefficient (normalizedCoefficient ν) n * w ^ n) + m n * w ^ n) := by
        apply tsum_congr
        intro n
        have hh := hterm n
        linear_combination hh
      _ = _ := by rw [(hs1.mul_left _).tsum_add hm, tsum_mul_left]; rfl
  rw [hmoment] at heq
  linear_combination -heq

end

end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/IFundamental/Argument.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries

def IPrefactor (ν z : ℂ) : ℂ := (z / 2) ^ ν / Complex.Gamma (ν + 1)
def IFirst (ν z : ℂ) : ℂ := IPrefactor ν z *
  (ν / z * normalizedSeries ν ((z / 2) ^ 2) + z / 2 * normalizedFirst ν ((z / 2) ^ 2))
def ISecond (ν z : ℂ) : ℂ := IPrefactor ν z *
  (ν * (ν - 1) / z ^ 2 * normalizedSeries ν ((z / 2) ^ 2) +
    (ν + 1 / 2) * normalizedFirst ν ((z / 2) ^ 2) + z ^ 2 / 4 * normalizedSecond ν ((z / 2) ^ 2))

lemma I_eq_normalized {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (z : ℂ) :
    I ν z = IPrefactor ν z * normalizedSeries ν ((z / 2) ^ 2) := by
  rw [normalizedSeries_eq_tsum, tsum_term_eq_one_add_remainder hν]
  exact I_eq_prefactor_mul_remainder hν

lemma hasDerivAt_IPrefactor (ν : ℂ) {z : ℂ} (hz : z / 2 ∈ Complex.slitPlane) :
    HasDerivAt (IPrefactor ν) (IPrefactor ν z * ν / z) z := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simpa using hz
  have hb : z / 2 ≠ 0 := div_ne_zero hz0 (by norm_num)
  have hd := (((hasDerivAt_id z).div_const (2 : ℂ)).cpow_const (c := ν) hz).div_const (Complex.Gamma (ν + 1))
  convert! hd using 1
  dsimp only [IPrefactor, id_eq]
  rw [Complex.cpow_sub ν 1 hb, Complex.cpow_one]
  field_simp

lemma hasDerivAt_IArgument (z : ℂ) :
    HasDerivAt (fun z : ℂ => (z / 2) ^ 2) (z / 2) z := by
  convert! ((hasDerivAt_id z).div_const (2 : ℂ)).pow 2 using 1
  simp only [id_eq]
  ring

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_I_complex {ν z : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re)
    (hz : z / 2 ∈ Complex.slitPlane) (hw : ‖(z / 2) ^ 2‖ < 1 / 8) :
    HasDerivAt (I ν) (IFirst ν z) z := by
  have hG := (hasDerivAt_normalizedSeries hν hw).comp z (hasDerivAt_IArgument z)
  have hd := (hasDerivAt_IPrefactor ν hz).mul hG
  convert! hd using 1
  · exact funext (fun z => I_eq_normalized hν z)
  · dsimp [IFirst]
    ring

theorem hasDerivAt_IFirst_complex {ν z : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re)
    (hz : z / 2 ∈ Complex.slitPlane) (hw : ‖(z / 2) ^ 2‖ < 1 / 16) :
    HasDerivAt (IFirst ν) (ISecond ν z) z := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simpa using hz
  have hG := (hasDerivAt_normalizedSeries hν (hw.trans (by norm_num))).comp z (hasDerivAt_IArgument z)
  have hG1 := (hasDerivAt_normalizedFirst hν hw).comp z (hasDerivAt_IArgument z)
  have hQ := (hasDerivAt_const z ν).div (hasDerivAt_id z) hz0
  have hZ := (hasDerivAt_id z).div_const (2 : ℂ)
  have hd := (hasDerivAt_IPrefactor ν hz).mul ((hQ.mul hG).add (hZ.mul hG1))
  convert! hd using 1
  dsimp [ISecond]
  field_simp
  ring

theorem I_bessel_equation {ν z : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re)
    (hz : z ≠ 0) (hw : ‖(z / 2) ^ 2‖ < 1 / 16) :
    z ^ 2 * ISecond ν z + z * IFirst ν z - (z ^ 2 + ν ^ 2) * I ν z = 0 := by
  have hG := normalized_bessel_equation hν hw
  have heq : z ^ 2 * ISecond ν z + z * IFirst ν z - (z ^ 2 + ν ^ 2) * I ν z =
      IPrefactor ν z * z ^ 2 * ((z / 2) ^ 2 * normalizedSecond ν ((z / 2) ^ 2) +
        (ν + 1) * normalizedFirst ν ((z / 2) ^ 2) - normalizedSeries ν ((z / 2) ^ 2)) := by
    rw [I_eq_normalized hν]
    dsimp only [ISecond, IFirst]
    field_simp
    ring
  rw [heq, hG, mul_zero]

lemma small_argument_norm {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    ‖((x : ℂ) / 2) ^ 2‖ < 1 / 16 := by
  rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  nlinarith

theorem hasDerivAt_I {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    HasDerivAt (fun x : ℝ => I ν x) (IFirst ν x) x := by
  have hs : (x : ℂ) / 2 ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      (Complex.ofReal_mem_slitPlane.mpr (by positivity : (0 : ℝ) < x / 2))
  exact (hasDerivAt_I_complex hν hs ((small_argument_norm hx hx').trans (by norm_num))).comp_ofReal

theorem hasDerivAt_IFirst {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    HasDerivAt (fun x : ℝ => IFirst ν x) (ISecond ν x) x := by
  have hs : (x : ℂ) / 2 ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      (Complex.ofReal_mem_slitPlane.mpr (by positivity : (0 : ℝ) < x / 2))
  exact (hasDerivAt_IFirst_complex hν hs (small_argument_norm hx hx')).comp_ofReal

end

end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/IFundamental/Recurrence.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries

lemma orderProduct_head (ν : ℂ) (n : ℕ) :
    orderProduct ν (n + 1) = (ν + 1) * orderProduct (ν + 1) n := by
  induction n with
  | zero => simp [orderProduct_succ]; ring
  | succ n ih =>
    rw [orderProduct_succ, ih, orderProduct_succ]
    push_cast
    ring

lemma shifted_normalizedCoefficient {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    shiftedCoefficient (normalizedCoefficient ν) n = normalizedCoefficient (ν + 1) n / (ν + 1) := by
  have hν1 : ν + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [shiftedCoefficient, normalizedCoefficient, term, one_pow, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, orderProduct_head]
  field_simp

theorem normalizedFirst_order_shift {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (z : ℂ) :
    normalizedFirst ν z = normalizedSeries (ν + 1) z / (ν + 1) := by
  unfold normalizedFirst normalizedSeries powerSum
  simp_rw [shifted_normalizedCoefficient hν]
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  ring

theorem IFirst_order_shift {ν z : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (hz : z ≠ 0) :
    IFirst ν z = ν / z * I ν z + I (ν + 1) z := by
  have hνp : -(1 / 2 : ℝ) ≤ (ν + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hν1 : ν + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hb : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  rw [I_eq_normalized hν, I_eq_normalized hνp, IFirst, normalizedFirst_order_shift hν]
  dsimp only [IPrefactor]
  rw [Complex.cpow_add ν 1 hb, Complex.cpow_one, Complex.Gamma_add_one (ν + 1) hν1]
  field_simp

end

end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/IOrderAnalytic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Set Filter
open scoped Topology

open BesselSeries

theorem differentiableOn_I_order {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    DifferentiableOn ℂ (fun ν => I ν x) orderDomain := by
  have ha : ((x : ℂ) / 2) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (by norm_num)
  have hw : 4 * ‖((x : ℂ) / 2) ^ 2‖ < 1 := by
    rw [norm_square_argument hx.le]
    nlinarith
  intro ν hν
  have hν' : -(1 / 2 : ℝ) < ν.re := hν
  have hg : 0 < (ν + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hpow : DifferentiableAt ℂ (fun z : ℂ => ((x : ℂ) / 2) ^ z) ν :=
    differentiableAt_id.const_cpow (Or.inl ha)
  have hGamma : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1)) ν :=
    (Complex.hasDerivAt_Gamma_of_re_pos hg).differentiableAt.comp ν
      (differentiableAt_id.add_const 1)
  have hrem := (hasDerivAt_remainder hw hν).differentiableAt
  have hd := (hpow.div hGamma (Complex.Gamma_ne_zero_of_re_pos hg)).mul
    (differentiableAt_const (1 : ℂ) |>.add hrem)
  apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_orderDomain.mem_nhds hν] with z hz
  exact I_eq_prefactor_mul_remainder (x := (x : ℂ)) (le_of_lt hz)

theorem analyticOnNhd_I_order {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    AnalyticOnNhd ℂ (fun ν => I ν x) orderDomain :=
  (differentiableOn_I_order hx hx').analyticOnNhd isOpen_orderDomain

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/IFundamental/OrderAnalytic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries Set Filter
open scoped Topology

theorem analyticOnNhd_IFirst_order {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    AnalyticOnNhd ℂ (fun ν => IFirst ν x) orderDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_orderDomain
  intro ν hν
  change -(1 / 2 : ℝ) < ν.re at hν
  have hνp : ν + 1 ∈ orderDomain := by
    change -(1 / 2 : ℝ) < (ν + 1).re
    simp only [Complex.add_re, Complex.one_re]
    linarith [hν]
  have hI := (analyticOnNhd_I_order hx hx' ν hν).differentiableAt
  have hIp := (analyticOnNhd_I_order hx hx' (ν + 1) hνp).differentiableAt.comp ν
    (differentiableAt_id.add_const 1)
  have hd := ((differentiableAt_id.div_const (x : ℂ)).mul hI).add hIp
  apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_orderDomain.mem_nhds hν] with z hz
  exact IFirst_order_shift hz.le (Complex.ofReal_ne_zero.mpr hx.ne')

end

end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/ILimits.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Filter Set
open scoped Topology

open BesselSeries

lemma normalized_I_eq (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ((x / 2 : ℝ) : ℂ) ^ (-ν) * I ν x =
      Complex.regularizedHGFun 0 {ν + 1} (((x / 2 : ℝ) : ℂ) ^ 2) := by
  have ha : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  simp only [I, Complex.ofReal_div, Complex.ofReal_ofNat] at *
  rw [Complex.cpow_neg, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

lemma tendsto_I_regularized (ν : ℂ) :
    Tendsto (fun x : ℝ => Complex.regularizedHGFun 0 {ν + 1}
      (((x / 2 : ℝ) : ℂ) ^ 2)) (𝓝 0) (𝓝 ((Complex.Gamma (ν + 1))⁻¹)) := by
  have hz : Complex.regularizedHGFun 0 {ν + 1} 0 = (Complex.Gamma (ν + 1))⁻¹ := by
    simp [Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff]
  rw [← hz]
  apply (Complex.analyticAt_regularizedHGFun_zero (b := {ν + 1}) 0).continuousAt.tendsto.comp
  have hc : Continuous (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ 2) := by fun_prop
  simpa using hc.continuousAt.tendsto (x := (0 : ℝ))

theorem tendsto_cpow_neg_mul_I (ν : ℂ) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * I ν x)
      (𝓝[>] 0) (𝓝 ((Complex.Gamma (ν + 1))⁻¹)) := by
  apply ((tendsto_I_regularized ν).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (normalized_I_eq ν hx).symm

theorem tendsto_cpow_mul_I_neg (ν : ℂ) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * I (-ν) x)
      (𝓝[>] 0) (𝓝 ((Complex.Gamma (1 - ν))⁻¹)) := by
  simpa only [neg_neg, neg_add_eq_sub] using tendsto_cpow_neg_mul_I (-ν)

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/KuznetsovRadial/TwoLimits.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

open Filter
open scoped Topology

theorem tendsto_of_uniform_band_sq_tail (F : ℕ → ℝ → ℂ) (f : ℕ → ℂ) (G : ℝ → ℂ)
    (L : ℂ) (R : ℕ → ℝ) (J₀ : ℕ)
    (hf : ∀ j, Tendsto (F j) atTop (𝓝 (f j)))
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j => F j D) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) (hR : Tendsto R atTop (𝓝 0))
    (htail : ∀ j, J₀ ≤ j → ∀ k, j ≤ k → ∀ D, 1 ≤ D → ‖F k D - F j D‖ ^ 2 ≤ R j) :
    Tendsto f atTop (𝓝 L) := by
  have hclose (j : ℕ) (hj : J₀ ≤ j) (D : ℝ) (hD : 1 ≤ D) : ‖G D - F j D‖ ^ 2 ≤ R j := by
    apply le_of_tendsto (((hG D hD).sub_const (F j D)).norm.pow 2)
    filter_upwards [eventually_ge_atTop j] with k hk
    exact htail j hj k hk D hD
  have hclose' : ∀ᶠ j : ℕ in atTop, ‖f j - L‖ ^ 2 ≤ R j := by
    filter_upwards [eventually_ge_atTop J₀] with j hj
    have hh : ‖L - f j‖ ^ 2 ≤ R j := by
      apply le_of_tendsto (((hL.sub (hf j)).norm).pow 2)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
      exact hclose j hj D hD
    simpa only [norm_sub_rev] using hh
  have hs : Tendsto (fun j => ‖f j - L‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) hclose' hR
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  change Tendsto (fun j => Real.sqrt (‖f j - L‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hh
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/SpectralGap/HilbertTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem hasSum_hilbert_tail_norm_sq [DecidableEq ι] (b : HilbertBasis ι ℂ H) (I : Finset ι) (x : H) :
    HasSum (fun i => if i ∈ I then 0 else ‖b.repr x i‖ ^ 2)
      (‖x - ∑ i ∈ I, b.repr x i • b i‖ ^ 2) := by
  classical
  let y := x - ∑ i ∈ I, b.repr x i • b i
  have hrepr : b.repr y = b.repr x - ∑ i ∈ I, lp.single 2 i (b.repr x i) := by
    dsimp only [y]
    simp only [map_sub, map_sum, map_smul, b.repr_self, ← lp.single_smul, smul_eq_mul, mul_one]
  have hcoord (i : ι) : b.repr y i = if i ∈ I then 0 else b.repr x i := by
    rw [hrepr]
    simp only [lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_single, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_pi_single]
    split_ifs <;> simp
  have hs := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr y)
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  rw [b.repr.norm_map] at hs
  convert hs using 1
  funext i
  rw [hcoord]
  split_ifs <;> simp

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/Hardy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set

noncomputable section


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma hardy_square_identity (u v : E) {y : ℝ} (hy : y ≠ 0) :
    ‖v - (1 / (2 * y)) • u‖ ^ 2 =
      ‖v‖ ^ 2 - (1 / 4) * (‖u‖ ^ 2 / y ^ 2) -
        (1 / 2) * ((2 * inner ℝ u v * y - ‖u‖ ^ 2) / y ^ 2) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm v u]
  field_simp
  ring

theorem hardy_interval {f f' : ℝ → E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y) :
    (1 / 4) * (∫ y in a..b, ‖f y‖ ^ 2 / y ^ 2) + ‖f b‖ ^ 2 / (2 * b) -
      ‖f a‖ ^ 2 / (2 * a) ≤ ∫ y in a..b, ‖f' y‖ ^ 2 := by
  let G : ℝ → ℝ := fun y => (2 * inner ℝ (f y) (f' y) * y - ‖f y‖ ^ 2) / y ^ 2
  have hpos {y : ℝ} (hy : y ∈ Icc a b) : 0 < y := ha.trans_le hy.1
  have hid : ContinuousOn (fun y : ℝ => y) (Icc a b) := continuousOn_id
  have hden : ∀ y ∈ Icc a b, y ^ 2 ≠ 0 := fun y hy => pow_ne_zero _ (hpos hy).ne'
  have hmass : IntervalIntegrable (fun y => ‖f y‖ ^ 2 / y ^ 2) volume a b :=
    ((hf.norm.pow 2).div (hid.pow 2) hden).intervalIntegrable_of_Icc hab
  have henergy : IntervalIntegrable (fun y => ‖f' y‖ ^ 2) volume a b :=
    (hf'.norm.pow 2).intervalIntegrable_of_Icc hab
  have hG : IntervalIntegrable G volume a b :=
    (((((hf.inner hf').const_mul 2).mul hid).sub (hf.norm.pow 2)).div
      (hid.pow 2) hden).intervalIntegrable_of_Icc hab
  have hFTC : (∫ y in a..b, G y) = ‖f b‖ ^ 2 / b - ‖f a‖ ^ 2 / a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hf.norm.pow 2 |>.div hid (fun y hy => (hpos hy).ne')) _ hG
    intro y hy
    convert! (hder y ⟨hy.1.le, hy.2.le⟩).norm_sq.div (hasDerivAt_id y)
      (hpos ⟨hy.1.le, hy.2.le⟩).ne' using 1
    simp only [G, id_eq, mul_one]
  have hn : 0 ≤ ∫ y in a..b,
      ‖f' y‖ ^ 2 - (1 / 4) * (‖f y‖ ^ 2 / y ^ 2) - (1 / 2) * G y := by
    apply intervalIntegral.integral_nonneg_of_forall hab
    intro y
    by_cases hy : y = 0
    · simp [G, hy]
    · rw [← hardy_square_identity (f y) (f' y) hy]
      exact sq_nonneg _
  rw [intervalIntegral.integral_sub (henergy.sub (hmass.const_mul _)) (hG.const_mul _),
    intervalIntegral.integral_sub henergy (hmass.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC] at hn
  have hboundary (t : ℝ) (q : ℝ) : q / (2 * t) = (1 / 2) * (q / t) := by ring
  rw [hboundary, hboundary]
  linarith

theorem hardy_tail {f f' : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Ici a)) (hf' : ContinuousOn f' (Ici a))
    (hder : ∀ y ∈ Ici a, HasDerivAt f (f' y) y)
    (hmass : IntegrableOn (fun y => ‖f y‖ ^ 2 / y ^ 2) (Ici a))
    (henergy : IntegrableOn (fun y => ‖f' y‖ ^ 2) (Ici a)) :
    (1 / 4) * (∫ y in Ici a, ‖f y‖ ^ 2 / y ^ 2) - ‖f a‖ ^ 2 / (2 * a) ≤
      ∫ y in Ici a, ‖f' y‖ ^ 2 := by
  have hm := intervalIntegral_tendsto_integral_Ioi a
    (hmass.mono_set Ioi_subset_Ici_self) Filter.tendsto_id
  have he := intervalIntegral_tendsto_integral_Ioi a
    (henergy.mono_set Ioi_subset_Ici_self) Filter.tendsto_id
  rw [← integral_Ici_eq_integral_Ioi] at hm he
  apply le_of_tendsto_of_tendsto ((hm.const_mul (1 / 4)).sub_const _) he
  filter_upwards [Filter.eventually_ge_atTop a] with b hab
  change (1 / 4) * (∫ y in a..b, ‖f y‖ ^ 2 / y ^ 2) -
    ‖f a‖ ^ 2 / (2 * a) ≤ ∫ y in a..b, ‖f' y‖ ^ 2
  have hsub : Icc a b ⊆ Ici a := fun _ hy => hy.1
  have hh := hardy_interval ha hab (hf.mono hsub) (hf'.mono hsub)
    (fun y hy => hder y (hsub hy))
  have hb : 0 < b := ha.trans_le hab
  have hbound : 0 ≤ ‖f b‖ ^ 2 / (2 * b) := by positivity
  linarith

theorem hardy_tail_collar {f f' : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Ici a)) (hf' : ContinuousOn f' (Ici a))
    (hder : ∀ y ∈ Ici a, HasDerivAt f (f' y) y)
    (hmass : IntegrableOn (fun y => ‖f y‖ ^ 2 / y ^ 2) (Ici a))
    (henergy : IntegrableOn (fun y => ‖f' y‖ ^ 2) (Ici a)) :
    (∫ y in Ici a, ‖f y‖ ^ 2 / y ^ 2) ≤
      4 * (∫ y in Ici a, ‖f' y‖ ^ 2) + 5 * (∫ y in a..2 * a, ‖f y‖ ^ 2 / y ^ 2) := by
  have ha2 : a ≤ 2 * a := by linarith
  have htwo : Ici (2 * a) ⊆ Ici a := Ici_subset_Ici.mpr ha2
  have hlocal : IntervalIntegrable (fun y => ‖f y‖ ^ 2 / y ^ 2) volume a (2 * a) :=
    (((hf.mono (show Icc a (2 * a) ⊆ Ici a from fun _ hy => hy.1)).norm.pow 2).div
      (continuousOn_id.pow 2) (fun y hy => pow_ne_zero _
        (by simpa only [id_eq] using (ha.trans_le hy.1).ne'))).intervalIntegrable_of_Icc ha2
  have hpoint (b : ℝ) (hb : b ∈ Icc a (2 * a)) :
      (1 / 4) * (∫ y in Ici (2 * a), ‖f y‖ ^ 2 / y ^ 2) -
        (∫ y in Ici a, ‖f' y‖ ^ 2) ≤ a * (‖f b‖ ^ 2 / b ^ 2) := by
    have hb0 : 0 < b := ha.trans_le hb.1
    have hsub : Ici b ⊆ Ici a := Ici_subset_Ici.mpr hb.1
    have hm := hmass.mono_set hsub
    have he := henergy.mono_set hsub
    have hh := hardy_tail hb0 (hf.mono hsub) (hf'.mono hsub)
      (fun y hy => hder y (hsub hy)) hm he
    have hM : (∫ y in Ici (2 * a), ‖f y‖ ^ 2 / y ^ 2) ≤
        ∫ y in Ici b, ‖f y‖ ^ 2 / y ^ 2 :=
      setIntegral_mono_set hm
        (Filter.Eventually.of_forall (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)))
        (Filter.Eventually.of_forall (fun _ hy => hb.2.trans hy))
    have hE : (∫ y in Ici b, ‖f' y‖ ^ 2) ≤ ∫ y in Ici a, ‖f' y‖ ^ 2 :=
      setIntegral_mono_set henergy (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hsub)
    have htrace : ‖f b‖ ^ 2 / (2 * b) ≤ a * (‖f b‖ ^ 2 / b ^ 2) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * b) (sq_pos_of_pos hb0)).mpr
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖f b‖) hb0.le) (sub_nonneg.mpr hb.2)]
    linarith
  have hh := intervalIntegral.integral_mono_on ha2
    intervalIntegrable_const (hlocal.const_mul a) hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    smul_eq_mul, show 2 * a - a = a by ring] at hh
  have hh' := (mul_le_mul_iff_right₀ ha).mp hh
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hmass (hmass.mono_set htwo)
  linarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/ProductHardy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set

noncomputable section


theorem product_hardy_collar {X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' : X → ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ∀ x, ContinuousOn (f x) (Ici a)) (hf' : ∀ x, ContinuousOn (f' x) (Ici a))
    (hder : ∀ x y, y ∈ Ici a → HasDerivAt (f x) (f' x y) y)
    (hmass : Integrable (fun p : X × ℝ => ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2)
      (μ.prod (volume.restrict (Ici a))))
    (henergy : Integrable (fun p : X × ℝ => ‖f' p.1 p.2‖ ^ 2)
      (μ.prod (volume.restrict (Ici a)))) :
    (∫ p : X × ℝ, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 ∂μ.prod (volume.restrict (Ici a))) ≤
      4 * (∫ p : X × ℝ, ‖f' p.1 p.2‖ ^ 2 ∂μ.prod (volume.restrict (Ici a))) +
      5 * (∫ p : X × ℝ, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2
        ∂μ.prod (volume.restrict (Icc a (2 * a)))) := by
  have hcollar : Integrable (fun p : X × ℝ => ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2)
      (μ.prod (volume.restrict (Icc a (2 * a)))) :=
    hmass.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl))
  rw [integral_prod _ hmass, integral_prod _ henergy, integral_prod _ hcollar,
    ← integral_const_mul, ← integral_const_mul, ← integral_add
      (henergy.integral_prod_left.const_mul _) (hcollar.integral_prod_left.const_mul _)]
  apply integral_mono_ae hmass.integral_prod_left
    ((henergy.integral_prod_left.const_mul _).add (hcollar.integral_prod_left.const_mul _))
  filter_upwards [hmass.prod_right_ae, henergy.prod_right_ae] with x hm he
  have hh := hardy_tail_collar ha (hf x) (hf' x) (hder x) hm he
  rwa [intervalIntegral.integral_of_le (show a ≤ 2 * a by linarith),
    ← integral_Icc_eq_integral_Ioc] at hh

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/BesselSeries/GlobalOrderAnalytic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselSeries

noncomputable section

open scoped Topology

lemma norm_term_le_exponential {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖term w z n‖ ≤ (2 * ‖w‖) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hdiv : ‖w / (n + 1) / ((n : ℂ) + 1 + z)‖ ≤ 2 * ‖w‖ / ((n : ℝ) + 1) := by
      rw [div_eq_mul_inv _ ((n : ℂ) + 1 + z), norm_mul, norm_div, hn]
      calc
        _ ≤ (‖w‖ / ((n : ℝ) + 1)) * 2 :=
          mul_le_mul_of_nonneg_left (norm_inv_factor_le_two hz n) (by positivity)
        _ = _ := by ring
    rw [term_succ, norm_mul]
    calc
      _ ≤ ((2 * ‖w‖) ^ n / (n.factorial : ℝ)) * (2 * ‖w‖ / ((n : ℝ) + 1)) :=
        mul_le_mul ih hdiv (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, div_mul_div_comm]
        congr 1 <;> ring

lemma norm_termDeriv_le_exponential {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖termDeriv w z n‖ ≤ 2 * ((4 * ‖w‖) ^ n / (n.factorial : ℝ)) := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ = ‖term w z n‖ * ‖orderSum z n‖ := by simp [termDeriv]
    _ ≤ ((2 * ‖w‖) ^ n / (n.factorial : ℝ)) * (2 * n) :=
      mul_le_mul (norm_term_le_exponential hz w n) (norm_orderSum_le hz n)
        (norm_nonneg _) (by positivity)
    _ ≤ ((2 * ‖w‖) ^ n / (n.factorial : ℝ)) * (2 * 2 ^ n) := by gcongr
    _ = _ := by rw [show (4 * ‖w‖) ^ n = (2 * ‖w‖) ^ n * 2 ^ n by rw [← mul_pow]; congr 1; ring]; ring

theorem summable_term_all_argument {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    Summable (term w z) :=
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_term_le_exponential hz w) (Real.summable_pow_div_factorial (2 * ‖w‖))).of_norm

theorem hasDerivAt_remainder_all_argument {w z : ℂ} (hz : z ∈ orderDomain) :
    HasDerivAt (remainder w) (remainderDeriv w z) z := by
  have hu := ((Real.summable_pow_div_factorial (4 * ‖w‖)).mul_left 2).comp_injective
    (fun _ _ h ↦ Nat.succ.inj h)
  have hz' : -(1 / 2 : ℝ) < z.re := hz
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (y : ℂ) ↦ term w y (n + 1))
    (g' := fun (n : ℕ) (y : ℂ) ↦ termDeriv w y (n + 1)) hu isOpen_orderDomain isPreconnected_orderDomain
    (fun n y (hy : -(1 / 2 : ℝ) < y.re) ↦ hasDerivAt_term (le_of_lt hy) w (n + 1))
    (fun n y (hy : -(1 / 2 : ℝ) < y.re) ↦ norm_termDeriv_le_exponential (le_of_lt hy) w (n + 1))
    hz ((summable_term_all_argument (w := w) (le_of_lt hz')).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)) hz
  exact h

end
end Erdos287.BesselSeries
end

-- Source: Erdos287/ClassicalDI/Bessel/FullOrder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselSeries
open scoped Topology

lemma factor_ne_zero {z : ℂ} (hz : -1 < z.re) (n : ℕ) :
    (n : ℂ) + 1 + z ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma hasDerivAt_term {z : ℂ} (hz : -1 < z.re) (w : ℂ) (n : ℕ) :
    HasDerivAt (fun z ↦ term w z n) (termDeriv w z n) z := by
  induction n with
  | zero => simpa [termDeriv] using (hasDerivAt_const z (1 : ℂ))
  | succ n ih =>
    have hfac : HasDerivAt (fun z : ℂ ↦ (n : ℂ) + 1 + z) 1 z :=
      (hasDerivAt_id z).const_add _
    have hdiv := (hasDerivAt_const z (w / (n + 1))).div hfac (factor_ne_zero hz n)
    have hmul := ih.mul hdiv
    simp only [term_succ] at hmul ⊢
    convert hmul using 1
    dsimp [termDeriv]
    rw [term_succ, orderSum_succ]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp [factor_ne_zero hz n, hn]
    ring

lemma gamma_orderProduct {z : ℂ} (hz : -1 < z.re) (n : ℕ) :
    Complex.Gamma (z + 1 + n) = Complex.Gamma (z + 1) * orderProduct z n := by
  have hgamma : Complex.Gamma (z + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (z + 1) (fun k he ↦ by
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  rw [← orderProduct_eq_pochhammer] at h
  exact (div_eq_iff hgamma).mp h |>.trans (mul_comm _ _)

lemma regularized_term_eq {z : ℂ} (hz : -1 < z.re) (w : ℂ) (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {z + 1} n * w ^ n =
      term w z n / Complex.Gamma (z + 1) := by
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton]
  rw [gamma_orderProduct hz]
  simp only [term, div_eq_mul_inv, mul_inv_rev]
  ring

lemma regularized_eq_tsum {z : ℂ} (hz : -1 < z.re) (w : ℂ) :
    Complex.regularizedHGFun 0 {z + 1} w =
      (∑' n : ℕ, term w z n) / Complex.Gamma (z + 1) := by
  change (∑' n : ℕ, Complex.regularizedHGFunSeries 0 {z + 1} n (fun _ ↦ w)) = _
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  simp_rw [regularized_term_eq hz]
  exact tsum_div_const

lemma summable_term_all {z : ℂ} (hz : -1 < z.re) (w : ℂ) : Summable (term w z) := by
  have hs : Summable (fun n : ℕ ↦
      Complex.regularizedHGFunSeries 0 {z + 1} n (fun _ ↦ w)) :=
    (Complex.regularizedHGFunSeries 0 {z + 1}).summable
      (by simp [Complex.radius_regularizedHGFunSeries_zero_eq_top])
  have hgamma : Complex.Gamma (z + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  apply (hs.mul_right (Complex.Gamma (z + 1))).congr
  intro n
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, regularized_term_eq hz]
  exact div_mul_cancel₀ _ hgamma

lemma besselJ_eq_prefactor_mul_remainder {z x : ℂ} (hz : -1 < z.re) :
    Complex.besselJ z x =
      (x / 2) ^ z / Complex.Gamma (z + 1) * (1 + remainder (-(x / 2) ^ 2) z) := by
  have ht : (∑' n : ℕ, term (-(x / 2) ^ 2) z n) =
      1 + remainder (-(x / 2) ^ 2) z := by
    rw [← (summable_term_all hz _).sum_add_tsum_nat_add 1]
    simp [remainder]
  rw [Complex.besselJ, regularized_eq_tsum hz, ht]
  ring

lemma norm_inv_factor_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -1 + δ ≤ z.re) (n : ℕ) :
    ‖((n : ℂ) + 1 + z)⁻¹‖ ≤ δ⁻¹ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + z)
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlo : δ ≤ ‖(n : ℂ) + 1 + z‖ := by linarith
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hδ hlo

lemma norm_term_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -1 + δ ≤ z.re)
    (w : ℂ) (n : ℕ) : ‖term w z n‖ ≤ (‖w‖ / δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ ‖(n : ℂ) + 1‖ := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hdiv : ‖w / (n + 1) / ((n : ℂ) + 1 + z)‖ ≤ ‖w‖ / δ := by
      rw [div_eq_mul_inv _ ((n : ℂ) + 1 + z), norm_mul]
      exact (mul_le_mul (by rw [norm_div]; exact div_le_self (norm_nonneg _) hn)
        (norm_inv_factor_le hδ hz n) (by positivity) (by positivity)).trans_eq (div_eq_mul_inv _ _).symm
    rw [term_succ, norm_mul]
    exact (mul_le_mul ih hdiv (by positivity) (by positivity)).trans_eq (pow_succ _ _).symm

lemma norm_orderSum_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -1 + δ ≤ z.re) (n : ℕ) :
    ‖orderSum z n‖ ≤ n / δ := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖((k : ℂ) + 1 + z)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, δ⁻¹ := Finset.sum_le_sum fun k _ ↦ norm_inv_factor_le hδ hz k
    _ = _ := by simp [div_eq_mul_inv]

lemma norm_termDeriv_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -1 + δ ≤ z.re)
    (w : ℂ) (n : ℕ) : ‖termDeriv w z n‖ ≤ δ⁻¹ * (2 * ‖w‖ / δ) ^ n := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ = ‖term w z n‖ * ‖orderSum z n‖ := by simp [termDeriv]
    _ ≤ (‖w‖ / δ) ^ n * (n / δ) :=
      mul_le_mul (norm_term_le hδ hz w n) (norm_orderSum_le hδ hz n) (by positivity) (by positivity)
    _ ≤ (‖w‖ / δ) ^ n * (2 ^ n / δ) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv, mul_pow]; ring

lemma norm_remainder_le {δ : ℝ} (hδ : 0 < δ) {z w : ℂ} (hz : -1 + δ ≤ z.re)
    (hw : ‖w‖ / δ < 1) :
    ‖remainder w z‖ ≤ (‖w‖ / δ) / (1 - ‖w‖ / δ) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖w‖ / δ) hw
  have hs := ((summable_term_all (by linarith : -1 < z.re) w).norm).comp_injective
    (fun _ _ h ↦ Nat.succ.inj h)
  calc
    _ ≤ ∑' n : ℕ, ‖term w z (n + 1)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, (‖w‖ / δ) ^ (n + 1) :=
      hs.tsum_le_tsum (fun n ↦ norm_term_le hδ hz w (n + 1))
        (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h))
    _ = _ := by
      simp_rw [pow_succ, mul_comm _ (‖w‖ / δ)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hw]
      ring

lemma hasDerivAt_remainder {δ : ℝ} (hδ : 0 < δ) {w z : ℂ} (hw : 2 * ‖w‖ / δ < 1)
    (hz : -1 + δ < z.re) :
    HasDerivAt (remainder w) (remainderDeriv w z) z := by
  let D : Set ℂ := {z | -1 + δ < z.re}
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * ‖w‖ / δ) hw
  have hu : Summable (fun n : ℕ ↦ δ⁻¹ * (2 * ‖w‖ / δ) ^ (n + 1)) :=
    (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left _
  have h := hasDerivAt_tsum_of_isPreconnected (t := D)
    (g := fun (n : ℕ) (y : ℂ) ↦ term w y (n + 1)) (g' := fun (n : ℕ) (y : ℂ) ↦ termDeriv w y (n + 1)) hu
    (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_gt Complex.reLm.isLinear (-1 + δ)).isPreconnected
    (fun n y (hy : -1 + δ < y.re) ↦ hasDerivAt_term (by linarith) w (n + 1))
    (fun n y (hy : -1 + δ < y.re) ↦ norm_termDeriv_le hδ (le_of_lt hy) w (n + 1))
    hz ((summable_term_all (by linarith : -1 < z.re) w).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)) hz
  exact h

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/HalfStrip.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselSeries Erdos287.BesselOrder
open scoped Topology

lemma norm_R_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) : ‖R x z‖ ≤ x ^ 2 :=
  norm_remainder_small hx hx' hz (by rw [norm_neg, norm_square_argument hx])

lemma hasDerivAt_R {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) :
    HasDerivAt (R x) (remainderDeriv (-((x : ℂ) / 2) ^ 2) z) z := by
  apply hasDerivAt_remainder (δ := 1 / 4) (by norm_num)
  · rw [norm_neg, norm_square_argument hx]
    have h := small_argument_sq hx hx'
    nlinarith
  · linarith

lemma norm_deriv_R_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) : ‖deriv (R x) z‖ ≤ 3 * x ^ 2 := by
  rw [(hasDerivAt_R hx hx' hz).deriv]
  exact norm_remainderDeriv_small hx hx' hz (by rw [norm_neg, norm_square_argument hx])

lemma besselJ_eq {x : ℝ} {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    Complex.besselJ z x = ((x : ℂ) / 2) ^ z / Complex.Gamma (z + 1) * (1 + R x z) :=
  besselJ_eq_prefactor_mul_remainder (by linarith)

def realR (x z : ℝ) : ℝ := (R x z).re

lemma conj_R (x z : ℝ) : starRingEnd ℂ (R x z) = R x z := by
  rw [R, remainder, Complex.conj_tsum]
  apply tsum_congr
  intro n
  have ht : starRingEnd ℂ (2 : ℂ) = 2 := by
    exact map_ofNat (starRingEnd ℂ) 2
  simp [term, orderProduct, ht]

lemma R_eq_ofReal (x z : ℝ) : R x z = (realR x z : ℂ) := by
  have h := congrArg Complex.im (conj_R x z)
  have hi : (R x z).im = 0 := by
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · simpa using hi

lemma abs_realR_le {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : |realR x z| ≤ x ^ 2 :=
  (Complex.abs_re_le_norm _).trans (norm_R_le hx hx' (by simpa using hz))

lemma hasDerivAt_realR {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) :
    HasDerivAt (realR x) (deriv (R x) (z : ℂ)).re z := by
  have h := hasDerivAt_R hx hx' (z := (z : ℂ)) (by simpa using hz)
  change HasDerivAt (fun y : ℝ ↦ (R x (y : ℂ)).re) _ z
  rw [h.deriv]
  convert! h.real_of_complex using 1

lemma abs_deriv_realR_le {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : |deriv (realR x) z| ≤ 3 * x ^ 2 := by
  rw [(hasDerivAt_realR hx hx' hz).deriv]
  exact (Complex.abs_re_le_norm _).trans (norm_deriv_R_le hx hx' (by simpa using hz))

def J (x z : ℝ) : ℝ := (x / 2) ^ z / Real.Gamma (z + 1) * (1 + realR x z)

lemma besselJ_eq_ofReal {x z : ℝ} (hx : 0 ≤ x) (hz : -(1 / 2 : ℝ) ≤ z) :
    Complex.besselJ z x = (J x z : ℂ) := by
  rw [besselJ_eq (by simpa using hz), R_eq_ofReal]
  have hpow := Complex.ofReal_cpow (show 0 ≤ x / 2 by positivity) z
  push_cast at hpow
  rw [← hpow]
  simp only [J, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one]
  rw [show (z : ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]

lemma one_add_realR_pos {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : 0 < 1 + realR x z := by
  have h := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hsq := small_argument_sq hx hx'
  linarith

lemma J_pos {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : 0 < J x z :=
  mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)))
    (one_add_realR_pos hx.le hx' hz)

def logJ (x z : ℝ) : ℝ :=
  z * Real.log (x / 2) - logGamma (z + 1) + Real.log (1 + realR x z)

lemma exp_logJ {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : Real.exp (logJ x z) = J x z := by
  rw [logJ, Real.exp_add, Real.exp_sub, logGamma, Real.exp_log
    (Real.Gamma_pos_of_pos (by linarith)), Real.exp_log (one_add_realR_pos hx.le hx' hz)]
  rw [J, Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm z (Real.log (x / 2))]

lemma hasDerivAt_logJ {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) :
    HasDerivAt (logJ x)
      (Real.log (x / 2) - psi (z + 1) + deriv (realR x) z / (1 + realR x z)) z := by
  have hr := (hasDerivAt_realR hx.le hx' hz)
  have hr' : HasDerivAt (realR x) (deriv (realR x) z) z := hr.differentiableAt.hasDerivAt
  have hg := (differentiableAt_logGamma (s := z + 1) (by linarith)).hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hl := ((hr'.const_add 1).log (one_add_realR_pos hx.le hx' hz).ne')
  change HasDerivAt (fun y : ℝ ↦ y * Real.log (x / 2) - logGamma (y + 1) +
    Real.log (1 + realR x y)) _ z
  convert! (((hasDerivAt_id z).mul_const (Real.log (x / 2))).sub hg).add hl using 1
  simp [psi]

end
end Erdos287.ClassicalDI.Bessel
end


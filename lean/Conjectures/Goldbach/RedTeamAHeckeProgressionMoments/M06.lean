import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.Bounds
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M05

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.TraceVAux
section
section
namespace RamanujanPetersson
open Finset Polynomial
lemma trace_algAct (ξ : HeckeAlg) :
    LinearMap.trace ℂ V10 ((algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P)) =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) *
        LinearMap.trace ℂ V10 ((polyAct M).restrict (fun P _ => polyAct_mem_V10 M P)) := by
  have : (algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P) =
      (∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) •
        (polyAct M).restrict (fun P _ => polyAct_mem_V10 M P) : V10 →ₗ[ℂ] V10) := by
    refine LinearMap.ext fun P => Subtype.ext ?_
    simp [algAct, LinearMap.sum_apply]
  rw [this, map_sum]
  simp
lemma sum_Icc_even (g : ℤ → ℚ) (hg : ∀ t, g (-t) = g t) (m : ℕ) :
    ∑ t ∈ Icc (-(m : ℤ)) m, g t = ∑ t ∈ range (m + 1), (if t = 0 then g 0 else 2 * g t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Icc (-(m : ℤ)) m)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [this, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ _ (m + 1), hg]
    simp
    ring
lemma hurwitzExt_eq_zero_of_gt (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : 2 * n < t) :
    hurwitzExt (4 * n - (t : ℤ) ^ 2) = 0 := by
  have hneg : ¬ (0 : ℤ) ≤ 4 * n - (t : ℤ) ^ 2 := by
    have : (2 * n : ℤ) < t := by exact_mod_cast ht
    nlinarith
  have hsq : ¬ IsSquare (-(4 * (n : ℤ) - (t : ℤ) ^ 2)) := by
    rintro ⟨r, hr⟩
    set s := r.natAbs with hs
    have h1 : (s : ℤ) ^ 2 = r * r := by rw [hs]; simp [sq]
    have h2 : (t : ℤ) ^ 2 = (s : ℤ) ^ 2 + 4 * n := by linarith
    have h3 : s < t := by
      by_contra h
      have : (t : ℤ) ≤ s := by exact_mod_cast not_lt.1 h
      nlinarith
    have ht' : (2 * n : ℤ) < t := by exact_mod_cast ht
    rcases Nat.lt_or_ge (s + 1) t with h4 | h4
    · have : (s : ℤ) + 2 ≤ t := by exact_mod_cast h4
      nlinarith
    · have : t = s + 1 := by omega
      subst this
      push_cast at h2
      have : 2 * (s : ℤ) + 1 = 4 * n := by nlinarith
      omega
  unfold hurwitzExt
  rw [ite_eq_right hneg, ite_eq_right hsq]
lemma class_sum_trace (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hC : PropC n ξ) :
    ∑ M ∈ ξ.coeff.support, ξ.coeff M * (symTrace 10 M.trace n : ℚ) =
      -∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace 10 t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) : ℚ) := by
  classical
  set q : ℤ → ℚ := fun t => (symTrace 10 t n : ℚ) with hq
  have hqe : ∀ t, q (-t) = q t := fun t => by
    simp only [hq]; rw [symTrace_neg_of_even 10 (by decide)]
  set N : ℕ := ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * n with hN
  set F : ℕ → ℚ :=
    fun t => if t = 0 then -hurwitzExt (4 * n) else -2 * hurwitzExt (4 * n - (t : ℤ) ^ 2) with hF
  have hmaps : ∀ M ∈ ξ.coeff.support, M.trace.natAbs ∈ range (N + 1) := by
    intro M hM
    have : M.trace.natAbs ≤ ξ.coeff.support.sup (fun M => M.trace.natAbs) :=
      Finset.le_sup (f := fun M => M.trace.natAbs) hM
    simp only [mem_range]; omega
  have step1 : ∑ M ∈ ξ.coeff.support, ξ.coeff M * q M.trace =
      ∑ t ∈ range (N + 1), q t * F t := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfib : ∀ M ∈ ξ.coeff.support.filter (fun M => M.trace.natAbs = t),
        ξ.coeff M * q M.trace = q t * ξ.coeff M := by
      intro M hM
      have h := (Finset.mem_filter.1 hM).2
      have : q M.trace = q t := by
        rcases Int.natAbs_eq M.trace with h' | h'
        · rw [h', h]
        · rw [h', hqe, h]
      rw [this]; ring
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    congr 1
    exact classSum_hurwitzExt n hn ξ.coeff.support ξ.coeff hS hC t
  have step2 : ∑ t ∈ range (N + 1), q t * F t = ∑ t ∈ range (2 * n + 1), q t * F t := by
    symm
    refine Finset.sum_subset (by intro x; simp only [mem_range]; omega) ?_
    intro t ht ht2
    simp only [mem_range, not_lt] at ht ht2
    have : F t = 0 := by
      simp only [hF]
      rw [ite_eq_right (by omega), hurwitzExt_eq_zero_of_gt n hn t (by omega)]; ring
    rw [this]; ring
  rw [step1, step2]
  have := sum_Icc_even (fun t => q t * hurwitzExt (4 * n - t ^ 2)) (fun t => by
    simp [hqe]) (2 * n)
  push_cast at this
  rw [this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · subst ht; simp [hF]
  · simp [hF, ht]; ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.TraceV
section
section
namespace RamanujanPetersson
open Finset Polynomial
theorem trace_polyAct (M : Mat2) :
    LinearMap.trace ℂ V10 ((polyAct M).restrict (fun P _ => polyAct_mem_V10 M P)) =
      (symTrace 10 M.trace M.det : ℂ) := by
  exact trace_polyAct_eq M _
theorem trace_V10_eq_classSum (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hC : PropC n ξ) :
    LinearMap.trace ℂ V10 ((algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P)) =
      -∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace 10 t n : ℂ) * (hurwitzExt (4 * n - t ^ 2) : ℂ) := by
  rw [trace_algAct]
  have h1 : ∀ M ∈ ξ.coeff.support,
      (ξ.coeff M : ℂ) *
          LinearMap.trace ℂ V10 ((polyAct M).restrict (fun P _ => polyAct_mem_V10 M P))
        = ((ξ.coeff M * (symTrace 10 M.trace n : ℚ) : ℚ) : ℂ) := by
    intro M hM
    rw [trace_polyAct_eq, hS M hM]
    push_cast; rfl
  rw [Finset.sum_congr rfl h1, ← Rat.cast_sum, class_sum_trace n hn ξ hS hC]
  push_cast
  rfl
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.ActHelpers
section
section
namespace RamanujanPetersson
open Polynomial
theorem algAct_neg (ξ : HeckeAlg) : algAct (-ξ) = -algAct ξ := by
  unfold algAct
  simp only [MonoidAlgebra.coeff_neg, Finsupp.support_neg, Finsupp.neg_apply, Rat.cast_neg]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun M _ => neg_smul (ξ.coeff M : ℂ) (polyAct M)
theorem algAct_sum {ι : Type*} (s : Finset ι) (f : ι → HeckeAlg) :
    algAct (∑ i ∈ s, f i) = ∑ i ∈ s, algAct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algAct_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algAct_add, ih]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.W10Basis
section
section
namespace RamanujanPetersson
open Polynomial
theorem sum_form (P : ℂ[X]) (hP : P ∈ V10) : P = ∑ i ∈ Finset.range 11, C (P.coeff i) * X ^ i := by
  have h : P.natDegree < 11 := by
    simp only [V10, Polynomial.mem_degreeLT] at hP
    by_cases h0 : P = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
  conv_lhs => rw [Polynomial.as_sum_range' P 11 h]
  simp [← Polynomial.C_mul_X_pow_eq_monomial]
theorem algAct_S_formula (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (1 + hk matS) P = C (P.coeff 0 + P.coeff 10) * X ^ 0 +
      C (P.coeff 1 - P.coeff 9) * X ^ 1 + C (P.coeff 2 + P.coeff 8) * X ^ 2 +
      C (P.coeff 3 - P.coeff 7) * X ^ 3 + C (P.coeff 4 + P.coeff 6) * X ^ 4 + C (0) * X ^ 5 +
      C (P.coeff 4 + P.coeff 6) * X ^ 6 + C (-P.coeff 3 + P.coeff 7) * X ^ 7 +
      C (P.coeff 2 + P.coeff 8) * X ^ 8 + C (-P.coeff 1 + P.coeff 9) * X ^ 9 +
      C (P.coeff 0 + P.coeff 10) * X ^ 10 := by
  rw [algAct_add, LinearMap.add_apply, algAct_one _ hP, algAct_hk]
  conv_lhs => arg 1; rw [sum_form P hP]
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, matS]
  simp
  ring
theorem algAct_U_formula (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (1 + hk matU + hk (matU * matU)) P =
      C (2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
          P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9) * X ^ 0 +
      C (-10 * P.coeff 0 - 8 * P.coeff 1 - 10 * P.coeff 10 - 8 * P.coeff 2 - 7 * P.coeff 3 -
          6 * P.coeff 4 - 5 * P.coeff 5 - 4 * P.coeff 6 - 3 * P.coeff 7 - 2 * P.coeff 8 -
          2 * P.coeff 9) * X ^ 1 +
      C (45 * P.coeff 0 + 36 * P.coeff 1 + 45 * P.coeff 10 + 29 * P.coeff 2 + 21 * P.coeff 3 +
          15 * P.coeff 4 + 10 * P.coeff 5 + 6 * P.coeff 6 + 3 * P.coeff 7 + 2 * P.coeff 8 +
          9 * P.coeff 9) * X ^ 2 +
      C (-120 * P.coeff 0 - 84 * P.coeff 1 - 120 * P.coeff 10 - 56 * P.coeff 2 - 34 * P.coeff 3 -
          20 * P.coeff 4 - 10 * P.coeff 5 - 4 * P.coeff 6 - 2 * P.coeff 7 - 8 * P.coeff 8 -
          36 * P.coeff 9) * X ^ 3 +
      C (210 * P.coeff 0 + 126 * P.coeff 1 + 210 * P.coeff 10 + 70 * P.coeff 2 + 35 * P.coeff 3 +
          16 * P.coeff 4 + 5 * P.coeff 5 + 2 * P.coeff 6 + 7 * P.coeff 7 + 28 * P.coeff 8 +
          84 * P.coeff 9) * X ^ 4 +
      C (-252 * P.coeff 0 - 126 * P.coeff 1 - 252 * P.coeff 10 - 56 * P.coeff 2 - 21 * P.coeff 3 -
          6 * P.coeff 4 - P.coeff 5 - 6 * P.coeff 6 - 21 * P.coeff 7 - 56 * P.coeff 8 -
          126 * P.coeff 9) * X ^ 5 +
      C (210 * P.coeff 0 + 84 * P.coeff 1 + 210 * P.coeff 10 + 28 * P.coeff 2 + 7 * P.coeff 3 +
          2 * P.coeff 4 + 5 * P.coeff 5 + 16 * P.coeff 6 + 35 * P.coeff 7 + 70 * P.coeff 8 +
          126 * P.coeff 9) * X ^ 6 +
      C (-120 * P.coeff 0 - 36 * P.coeff 1 - 120 * P.coeff 10 - 8 * P.coeff 2 - 2 * P.coeff 3 -
          4 * P.coeff 4 - 10 * P.coeff 5 - 20 * P.coeff 6 - 34 * P.coeff 7 - 56 * P.coeff 8 -
          84 * P.coeff 9) * X ^ 7 +
      C (45 * P.coeff 0 + 9 * P.coeff 1 + 45 * P.coeff 10 + 2 * P.coeff 2 + 3 * P.coeff 3 +
          6 * P.coeff 4 + 10 * P.coeff 5 + 15 * P.coeff 6 + 21 * P.coeff 7 + 29 * P.coeff 8 +
          36 * P.coeff 9) * X ^ 8 +
      C (-10 * P.coeff 0 - 2 * P.coeff 1 - 10 * P.coeff 10 - 2 * P.coeff 2 - 3 * P.coeff 3 -
          4 * P.coeff 4 - 5 * P.coeff 5 - 6 * P.coeff 6 - 7 * P.coeff 7 - 8 * P.coeff 8 -
          8 * P.coeff 9) * X ^ 9 +
      C (2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
          P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9) * X ^ 10 := by
  rw [algAct_add, algAct_add]
  simp only [LinearMap.add_apply, algAct_one _ hP, algAct_hk]
  conv_lhs => arg 1; arg 1; rw [sum_form P hP]
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, matU, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  simp only [map_ofNat]
  ring
theorem mem_W10_iff (P : ℂ[X]) :
    P ∈ W10 ↔ P ∈ V10 ∧ (P.coeff 0 = -P.coeff 10 ∧ P.coeff 1 = P.coeff 9 ∧ P.coeff 2 = -P.coeff 8 ∧
      P.coeff 3 = -(25/4 : ℂ) * P.coeff 9 ∧ P.coeff 4 = 3 * P.coeff 8 ∧
      P.coeff 5 = (21/2 : ℂ) * P.coeff 9 ∧ P.coeff 6 = -3 * P.coeff 8 ∧
      P.coeff 7 = -(25/4 : ℂ) * P.coeff 9) := by
  constructor
  · rintro ⟨⟨hV, hS⟩, hU⟩
    have h1 := algAct_S_formula P hV
    have h2 := algAct_U_formula P hV
    rw [show algAct (1 + hk matS) P = 0 from hS] at h1
    rw [show algAct (1 + hk matU + hk (matU * matU)) P = 0 from hU] at h2
    have a0 : P.coeff 0 + P.coeff 10 = 0 := by
      have := congrArg (fun q => q.coeff 0) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a1 : P.coeff 1 - P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 1) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a2 : P.coeff 2 + P.coeff 8 = 0 := by
      have := congrArg (fun q => q.coeff 2) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a3 : P.coeff 3 - P.coeff 7 = 0 := by
      have := congrArg (fun q => q.coeff 3) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a4 : P.coeff 4 + P.coeff 6 = 0 := by
      have := congrArg (fun q => q.coeff 4) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a6 : P.coeff 4 + P.coeff 6 = 0 := by
      have := congrArg (fun q => q.coeff 6) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a7 : -P.coeff 3 + P.coeff 7 = 0 := by
      have := congrArg (fun q => q.coeff 7) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a8 : P.coeff 2 + P.coeff 8 = 0 := by
      have := congrArg (fun q => q.coeff 8) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a9 : -P.coeff 1 + P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 9) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have a10 : P.coeff 0 + P.coeff 10 = 0 := by
      have := congrArg (fun q => q.coeff 10) h1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b0 : 2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
        P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 0) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b1 : -10 * P.coeff 0 - 8 * P.coeff 1 - 10 * P.coeff 10 - 8 * P.coeff 2 - 7 * P.coeff 3 -
        6 * P.coeff 4 - 5 * P.coeff 5 - 4 * P.coeff 6 - 3 * P.coeff 7 - 2 * P.coeff 8 -
        2 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 1) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b2 : 45 * P.coeff 0 + 36 * P.coeff 1 + 45 * P.coeff 10 + 29 * P.coeff 2 + 21 * P.coeff 3 +
        15 * P.coeff 4 + 10 * P.coeff 5 + 6 * P.coeff 6 + 3 * P.coeff 7 + 2 * P.coeff 8 +
        9 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 2) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b3 : -120 * P.coeff 0 - 84 * P.coeff 1 - 120 * P.coeff 10 - 56 * P.coeff 2 -
        34 * P.coeff 3 - 20 * P.coeff 4 - 10 * P.coeff 5 - 4 * P.coeff 6 - 2 * P.coeff 7 -
        8 * P.coeff 8 - 36 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 3) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b4 : 210 * P.coeff 0 + 126 * P.coeff 1 + 210 * P.coeff 10 + 70 * P.coeff 2 +
        35 * P.coeff 3 + 16 * P.coeff 4 + 5 * P.coeff 5 + 2 * P.coeff 6 + 7 * P.coeff 7 +
        28 * P.coeff 8 + 84 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 4) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b5 : -252 * P.coeff 0 - 126 * P.coeff 1 - 252 * P.coeff 10 - 56 * P.coeff 2 -
        21 * P.coeff 3 - 6 * P.coeff 4 - P.coeff 5 - 6 * P.coeff 6 - 21 * P.coeff 7 -
        56 * P.coeff 8 - 126 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 5) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b6 : 210 * P.coeff 0 + 84 * P.coeff 1 + 210 * P.coeff 10 + 28 * P.coeff 2 +
        7 * P.coeff 3 + 2 * P.coeff 4 + 5 * P.coeff 5 + 16 * P.coeff 6 + 35 * P.coeff 7 +
        70 * P.coeff 8 + 126 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 6) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b7 : -120 * P.coeff 0 - 36 * P.coeff 1 - 120 * P.coeff 10 - 8 * P.coeff 2 -
        2 * P.coeff 3 - 4 * P.coeff 4 - 10 * P.coeff 5 - 20 * P.coeff 6 - 34 * P.coeff 7 -
        56 * P.coeff 8 - 84 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 7) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b8 : 45 * P.coeff 0 + 9 * P.coeff 1 + 45 * P.coeff 10 + 2 * P.coeff 2 + 3 * P.coeff 3 +
        6 * P.coeff 4 + 10 * P.coeff 5 + 15 * P.coeff 6 + 21 * P.coeff 7 + 29 * P.coeff 8 +
        36 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 8) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b9 : -10 * P.coeff 0 - 2 * P.coeff 1 - 10 * P.coeff 10 - 2 * P.coeff 2 - 3 * P.coeff 3 -
        4 * P.coeff 4 - 5 * P.coeff 5 - 6 * P.coeff 6 - 7 * P.coeff 7 - 8 * P.coeff 8 -
        8 * P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 9) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    have b10 : 2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
        P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9 = 0 := by
      have := congrArg (fun q => q.coeff 10) h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linear_combination -this
    refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (1) * a0
    · linear_combination (1) * a1
    · linear_combination (1) * a2
    · linear_combination (-(25/4 : ℂ)) * a0 + (-(25/8 : ℂ)) * a1 + (-(11/8 : ℂ)) * a2 +
        ((1/2 : ℂ)) * a3 + (-(1/8 : ℂ)) * a4 + ((25/8 : ℂ)) * b0 + ((9/8 : ℂ)) * b1 +
        ((1/4 : ℂ)) * b2
    · linear_combination (-(3/2 : ℂ)) * a1 + (-(3/2 : ℂ)) * a2 + (-1) * a3 + ((1/2 : ℂ)) * a4 +
        (-(5/2 : ℂ)) * b0 + (-(1/2 : ℂ)) * b1
    · linear_combination ((21/2 : ℂ)) * a0 + ((21/4 : ℂ)) * a1 + ((7/4 : ℂ)) * a2 +
        (-(3/4 : ℂ)) * a4 + (-(21/4 : ℂ)) * b0 + (-(9/4 : ℂ)) * b1 + (-(1/2 : ℂ)) * b2
    · linear_combination ((3/2 : ℂ)) * a1 + ((3/2 : ℂ)) * a2 + (1) * a3 + ((1/2 : ℂ)) * a4 +
        ((5/2 : ℂ)) * b0 + ((1/2 : ℂ)) * b1
    · linear_combination (-(25/4 : ℂ)) * a0 + (-(25/8 : ℂ)) * a1 + (-(11/8 : ℂ)) * a2 +
        (-(1/2 : ℂ)) * a3 + (-(1/8 : ℂ)) * a4 + ((25/8 : ℂ)) * b0 + ((9/8 : ℂ)) * b1 +
        ((1/4 : ℂ)) * b2
  · rintro ⟨hV, r0, r1, r2, r3, r4, r5, r6, r7⟩
    refine ⟨⟨hV, ?_⟩, ?_⟩
    · change algAct (1 + hk matS) P = 0
      rw [algAct_S_formula P hV]
      have a0 : P.coeff 0 + P.coeff 10 = 0 := by linear_combination (1) * (r0)
      have a1 : P.coeff 1 - P.coeff 9 = 0 := by linear_combination (1) * (r1)
      have a2 : P.coeff 2 + P.coeff 8 = 0 := by linear_combination (1) * (r2)
      have a3 : P.coeff 3 - P.coeff 7 = 0 := by linear_combination (1) * (r3) + (-1) * (r7)
      have a4 : P.coeff 4 + P.coeff 6 = 0 := by linear_combination (1) * (r4) + (1) * (r6)
      have a6 : P.coeff 4 + P.coeff 6 = 0 := by linear_combination (1) * (r4) + (1) * (r6)
      have a7 : -P.coeff 3 + P.coeff 7 = 0 := by linear_combination (-1) * (r3) + (1) * (r7)
      have a8 : P.coeff 2 + P.coeff 8 = 0 := by linear_combination (1) * (r2)
      have a9 : -P.coeff 1 + P.coeff 9 = 0 := by linear_combination (-1) * (r1)
      have a10 : P.coeff 0 + P.coeff 10 = 0 := by linear_combination (1) * (r0)
      rw [a0, a1, a2, a3, a4, a7, a9]
      simp
    · change algAct (1 + hk matU + hk (matU * matU)) P = 0
      rw [algAct_U_formula P hV]
      have b0 : 2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
          P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9 = 0 := by
        linear_combination (2) * (r0) + (1) * (r1) + (1) * (r2) + (1) * (r3) + (1) * (r4) +
          (1) * (r5) + (1) * (r6) + (1) * (r7)
      have b1 : -10 * P.coeff 0 - 8 * P.coeff 1 - 10 * P.coeff 10 - 8 * P.coeff 2 - 7 * P.coeff 3 -
          6 * P.coeff 4 - 5 * P.coeff 5 - 4 * P.coeff 6 - 3 * P.coeff 7 - 2 * P.coeff 8 -
          2 * P.coeff 9 = 0 := by
        linear_combination (-10) * (r0) + (-8) * (r1) + (-8) * (r2) + (-7) * (r3) + (-6) * (r4) +
          (-5) * (r5) + (-4) * (r6) + (-3) * (r7)
      have b2 : 45 * P.coeff 0 + 36 * P.coeff 1 + 45 * P.coeff 10 + 29 * P.coeff 2 +
          21 * P.coeff 3 + 15 * P.coeff 4 + 10 * P.coeff 5 + 6 * P.coeff 6 + 3 * P.coeff 7 +
          2 * P.coeff 8 + 9 * P.coeff 9 = 0 := by
        linear_combination (45) * (r0) + (36) * (r1) + (29) * (r2) + (21) * (r3) + (15) * (r4) +
          (10) * (r5) + (6) * (r6) + (3) * (r7)
      have b3 : -120 * P.coeff 0 - 84 * P.coeff 1 - 120 * P.coeff 10 - 56 * P.coeff 2 -
          34 * P.coeff 3 - 20 * P.coeff 4 - 10 * P.coeff 5 - 4 * P.coeff 6 - 2 * P.coeff 7 -
          8 * P.coeff 8 - 36 * P.coeff 9 = 0 := by
        linear_combination (-120) * (r0) + (-84) * (r1) + (-56) * (r2) + (-34) * (r3) +
          (-20) * (r4) + (-10) * (r5) + (-4) * (r6) + (-2) * (r7)
      have b4 : 210 * P.coeff 0 + 126 * P.coeff 1 + 210 * P.coeff 10 + 70 * P.coeff 2 +
          35 * P.coeff 3 + 16 * P.coeff 4 + 5 * P.coeff 5 + 2 * P.coeff 6 + 7 * P.coeff 7 +
          28 * P.coeff 8 + 84 * P.coeff 9 = 0 := by
        linear_combination (210) * (r0) + (126) * (r1) + (70) * (r2) + (35) * (r3) + (16) * (r4) +
          (5) * (r5) + (2) * (r6) + (7) * (r7)
      have b5 : -252 * P.coeff 0 - 126 * P.coeff 1 - 252 * P.coeff 10 - 56 * P.coeff 2 -
          21 * P.coeff 3 - 6 * P.coeff 4 - P.coeff 5 - 6 * P.coeff 6 - 21 * P.coeff 7 -
          56 * P.coeff 8 - 126 * P.coeff 9 = 0 := by
        linear_combination (-252) * (r0) + (-126) * (r1) + (-56) * (r2) + (-21) * (r3) +
          (-6) * (r4) + (-1) * (r5) + (-6) * (r6) + (-21) * (r7)
      have b6 : 210 * P.coeff 0 + 84 * P.coeff 1 + 210 * P.coeff 10 + 28 * P.coeff 2 +
          7 * P.coeff 3 + 2 * P.coeff 4 + 5 * P.coeff 5 + 16 * P.coeff 6 + 35 * P.coeff 7 +
          70 * P.coeff 8 + 126 * P.coeff 9 = 0 := by
        linear_combination (210) * (r0) + (84) * (r1) + (28) * (r2) + (7) * (r3) + (2) * (r4) +
          (5) * (r5) + (16) * (r6) + (35) * (r7)
      have b7 : -120 * P.coeff 0 - 36 * P.coeff 1 - 120 * P.coeff 10 - 8 * P.coeff 2 -
          2 * P.coeff 3 - 4 * P.coeff 4 - 10 * P.coeff 5 - 20 * P.coeff 6 - 34 * P.coeff 7 -
          56 * P.coeff 8 - 84 * P.coeff 9 = 0 := by
        linear_combination (-120) * (r0) + (-36) * (r1) + (-8) * (r2) + (-2) * (r3) + (-4) * (r4) +
          (-10) * (r5) + (-20) * (r6) + (-34) * (r7)
      have b8 : 45 * P.coeff 0 + 9 * P.coeff 1 + 45 * P.coeff 10 + 2 * P.coeff 2 + 3 * P.coeff 3 +
          6 * P.coeff 4 + 10 * P.coeff 5 + 15 * P.coeff 6 + 21 * P.coeff 7 + 29 * P.coeff 8 +
          36 * P.coeff 9 = 0 := by
        linear_combination (45) * (r0) + (9) * (r1) + (2) * (r2) + (3) * (r3) + (6) * (r4) +
          (10) * (r5) + (15) * (r6) + (21) * (r7)
      have b9 : -10 * P.coeff 0 - 2 * P.coeff 1 - 10 * P.coeff 10 - 2 * P.coeff 2 - 3 * P.coeff 3 -
          4 * P.coeff 4 - 5 * P.coeff 5 - 6 * P.coeff 6 - 7 * P.coeff 7 - 8 * P.coeff 8 -
          8 * P.coeff 9 = 0 := by
        linear_combination (-10) * (r0) + (-2) * (r1) + (-2) * (r2) + (-3) * (r3) + (-4) * (r4) +
          (-5) * (r5) + (-6) * (r6) + (-7) * (r7)
      have b10 : 2 * P.coeff 0 + P.coeff 1 + 2 * P.coeff 10 + P.coeff 2 + P.coeff 3 + P.coeff 4 +
          P.coeff 5 + P.coeff 6 + P.coeff 7 + P.coeff 8 + P.coeff 9 = 0 := by
        linear_combination (2) * (r0) + (1) * (r1) + (1) * (r2) + (1) * (r3) + (1) * (r4) +
          (1) * (r5) + (1) * (r6) + (1) * (r7)
      rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
      simp
theorem V10_of_natDegree_le {P : ℂ[X]} (h : P.natDegree ≤ 10) : P ∈ V10 := by
  simp only [V10, Polynomial.mem_degreeLT]
  exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le h)
theorem coeff_eq_zero_of_V10 {P : ℂ[X]} (h : P ∈ V10) {k : ℕ} (hk : 11 ≤ k) : P.coeff k = 0 := by
  simp only [V10, Polynomial.mem_degreeLT] at h
  exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h (by exact_mod_cast hk))
theorem p0_mem_W10 : (X ^ 10 - 1 : ℂ[X]) ∈ W10 := by
  rw [mem_W10_iff]
  refine ⟨V10_of_natDegree_le ?_, ?_⟩
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
noncomputable def q9 : ℂ[X] :=
  X - C (25/4 : ℂ) * X ^ 3 + C (21/2 : ℂ) * X ^ 5 - C (25/4 : ℂ) * X ^ 7 + X ^ 9
noncomputable def q8 : ℂ[X] := -X ^ 2 + C 3 * X ^ 4 - C 3 * X ^ 6 + X ^ 8
theorem coeff_q9 (k : ℕ) : q9.coeff k =
    if k = 1 ∨ k = 9 then 1 else if k = 3 ∨ k = 7 then -(25/4 : ℂ)
    else if k = 5 then (21/2 : ℂ) else 0 := by
  simp only [q9, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X]
  by_cases h1 : k = 1 <;> by_cases h3 : k = 3 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
    by_cases h9 : k = 9 <;> simp [h1, h3, h5, h7, h9, eq_comm]
theorem coeff_q8 (k : ℕ) : q8.coeff k = if k = 8 then 1 else if k = 2 then -1 else if k = 4 then 3
    else if k = 6 then -3 else 0 := by
  simp only [q8, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h2 : k = 2 <;> by_cases h4 : k = 4 <;> by_cases h6 : k = 6 <;> by_cases h8 : k = 8 <;>
    simp [h2, h4, h6, h8]
theorem linearIndependent_basis : LinearIndependent ℂ ![(X ^ 10 - 1 : ℂ[X]), q9, q8] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • (X ^ 10 - 1 : ℂ[X]) + g 1 • q9 + g 2 • q8 = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have k10 := congrArg (fun P => P.coeff 10) hg'
  have k9 := congrArg (fun P => P.coeff 9) hg'
  have k8 := congrArg (fun P => P.coeff 8) hg'
  simp [coeff_q9, coeff_q8, Polynomial.coeff_X_pow, Polynomial.coeff_one] at k10 k9 k8
  intro i; fin_cases i <;> simpa using ‹_›
theorem W10_eq_span : W10 = Submodule.span ℂ (Set.range ![(X ^ 10 - 1 : ℂ[X]), q9, q8]) := by
  ext P
  constructor
  · intro hP
    obtain ⟨hV, r0, r1, r2, r3, r4, r5, r6, r7⟩ := (mem_W10_iff P).mp hP
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![P.coeff 10, P.coeff 9, P.coeff 8], ?_⟩
    ext k
    simp only [Fin.sum_univ_three, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply]
    by_cases hk : 11 ≤ k
    · rw [coeff_eq_zero_of_V10 hV hk]
      simp [coeff_q9, coeff_q8, Polynomial.coeff_X_pow, Polynomial.coeff_one, show k ≠ 0 by omega,
        show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega,
        show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega,
        show k ≠ 9 by omega, show k ≠ 10 by omega]
    · interval_cases k <;> simp [coeff_q9, coeff_q8, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        r0, r1, r2, r3, r4, r5, r6, r7] <;> ring
  · intro hP
    refine Submodule.span_le.mpr ?_ hP
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact p0_mem_W10
    · change q9 ∈ W10
      rw [mem_W10_iff]
      refine ⟨V10_of_natDegree_le ?_, ?_⟩
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [coeff_q9]
        split_ifs <;> first | omega | rfl
      · simp [coeff_q9]
    · change q8 ∈ W10
      rw [mem_W10_iff]
      refine ⟨V10_of_natDegree_le ?_, ?_⟩
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [coeff_q8]
        split_ifs <;> first | omega | rfl
      · simp [coeff_q8]
theorem finrank_W10 : Module.finrank ℂ W10 = 3 := by
  rw [W10_eq_span, finrank_span_eq_card linearIndependent_basis]
  simp
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.Eisenstein
section
section
namespace RamanujanPetersson
open Polynomial
theorem one_mem_V10 : (1 : ℂ[X]) ∈ V10 := by
  simp [V10, Polynomial.mem_degreeLT]
theorem polyAct_one_poly (M : Mat2) :
    polyAct M 1 = (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ 10 := by
  simp [polyAct, Finset.sum_range_succ', coeff_one]
theorem algAct_S_one : algAct (1 - hk matS) 1 = 1 - X ^ 10 := by
  rw [algAct_sub, LinearMap.sub_apply, algAct_one _ one_mem_V10, algAct_hk, polyAct_one_poly]
  simp [matS]
theorem algAct_T_one : algAct (1 - hk matT) 1 = 0 := by
  rw [algAct_sub, LinearMap.sub_apply, algAct_one _ one_mem_V10, algAct_hk, polyAct_one_poly]
  simp [matT]
theorem algAct_heckeInfty_one (n : ℕ) :
    algAct (heckeInfty n) 1 = (ArithmeticFunction.sigma 11 n : ℂ) • (1 : ℂ[X]) := by
  unfold heckeInfty
  rw [algAct_sum, LinearMap.sum_apply]
  have : ∀ a ∈ n.divisors, algAct (∑ b ∈ Finset.range (n / a),
      hk !![(a : ℤ), b; 0, (n / a : ℕ)]) 1 = (((n / a : ℕ) : ℂ) ^ 11) • (1 : ℂ[X]) := by
    intro a ha
    rw [algAct_sum, LinearMap.sum_apply]
    simp only [algAct_hk, polyAct_one_poly]
    have h : ∀ x ∈ Finset.range (n / a), (C (((!![(a : ℤ), (x : ℤ); 0, ((n / a : ℕ) : ℤ)] :
        Mat2) 1 0 : ℤ) : ℂ) * X + C (((!![(a : ℤ), (x : ℤ); 0, ((n / a : ℕ) : ℤ)] :
        Mat2) 1 1 : ℤ) : ℂ)) ^ 10 = C (((n / a : ℕ) : ℂ) ^ 10) := by
      intro x _
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_zero, map_zero, zero_mul, zero_add,
        Int.cast_natCast, C_pow]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← C_eq_natCast,
      ← C_mul, smul_eq_C_mul, mul_one]
    congr 1; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_smul, ArithmeticFunction.sigma_apply]
  congr 1
  push_cast
  rw [Nat.sum_div_divisors n (fun d => (d : ℂ) ^ 11)]
theorem algAct_p0 (n : ℕ) (_hn : 1 ≤ n) (ξ : HeckeAlg) (_hS : SupportedDet n ξ) (hA : PropA n ξ) :
    algAct ξ (X ^ 10 - 1 : ℂ[X]) = (ArithmeticFunction.sigma 11 n : ℂ) • (X ^ 10 - 1 : ℂ[X]) := by
  obtain ⟨η, hη⟩ := hA
  have h := algAct_eq_of_pmEq hη 1 one_mem_V10
  rw [algAct_sub, LinearMap.sub_apply, algAct_mul _ _ _ one_mem_V10, algAct_mul _ _ _ one_mem_V10,
    algAct_mul _ _ _ one_mem_V10,
    algAct_S_one, algAct_heckeInfty_one, map_smul, algAct_S_one, algAct_T_one, map_zero] at h
  have h2 : algAct ξ (1 - X ^ 10) = (ArithmeticFunction.sigma 11 n : ℂ) • (1 - X ^ 10 : ℂ[X]) := by
    exact sub_eq_zero.mp h
  have h3 : (X ^ 10 - 1 : ℂ[X]) = -(1 - X ^ 10) := by ring
  rw [h3, map_neg, h2, smul_neg]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Hecke.QExp
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane Finset Function.Periodic
lemma qParam_one_eq (w : ℂ) :
    Function.Periodic.qParam 1 w = Complex.exp (2 * Real.pi * Complex.I * w) := by
  simp [Function.Periodic.qParam]
lemma sum_root_pow (D n : ℕ) (hD : 0 < D) :
    ∑ b ∈ range D, (Complex.exp (2 * Real.pi * Complex.I / D) ^ n) ^ b =
      if D ∣ n then (D : ℂ) else 0 := by
  have hprim := Complex.isPrimitiveRoot_exp D hD.ne'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  split_ifs with h
  · have : Complex.exp (2 * Real.pi * Complex.I / D) ^ n = 1 := (hprim.pow_eq_one_iff_dvd n).2 h
    simp [this]
  · have hne : Complex.exp (2 * Real.pi * Complex.I / D) ^ n ≠ 1 := fun h' =>
      h ((hprim.pow_eq_one_iff_dvd n).1 h')
    rw [geom_sum_eq hne]
    have : (Complex.exp (2 * Real.pi * Complex.I / D) ^ n) ^ D = 1 := by
      rw [← pow_mul, mul_comm n D, pow_mul, hprim.pow_eq_one, one_pow]
    simp [this]
lemma hasSum_hecke_piece (a : ℕ → ℂ) (F : ℍ → ℂ)
    (hF : ∀ w : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 (w : ℂ) ^ n) (F w))
    (A D : ℕ) (hA : 0 < A) (hD : 0 < D) (z : ℍ) :
    HasSum (fun N : ℕ =>
        if A ∣ N then (D : ℂ) * a (D * (N / A)) * Function.Periodic.qParam 1 (z : ℂ) ^ N else 0)
      (∑ b ∈ range D, F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)))) := by
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hw : ∀ b : ℕ, 0 < (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)).im := by
    intro b
    have : (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)).im = (A * z.im) / D := by
      rw [Complex.div_natCast_im]; simp
    rw [this]; have := z.im_pos; positivity
  set Q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (A * (z : ℂ)) / D) with hQ
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / D) with hω
  have hq : ∀ b : ℕ,
      Function.Periodic.qParam 1 (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)) = Q * ω ^ b := by
    intro b
    rw [qParam_one_eq, hQ, hω, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; field_simp
  have h1 : HasSum (fun n : ℕ => ∑ b ∈ range D, a n * Function.Periodic.qParam 1
      ((ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)) : ℍ) : ℂ) ^ n)
      (∑ b ∈ range D, F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)))) :=
    hasSum_sum (fun b _ => hF _)
  have h2 : (fun n : ℕ => ∑ b ∈ range D, a n * Function.Periodic.qParam 1
      ((ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)) : ℍ) : ℂ) ^ n) =
      fun n => if D ∣ n then (D : ℂ) * a n * Q ^ n else 0 := by
    funext n
    have : ∀ b ∈ range D, a n * Function.Periodic.qParam 1
      ((ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)) : ℍ) : ℂ) ^ n =
        a n * Q ^ n * (ω ^ n) ^ b := by
      intro b _
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hw b)]
      simp only [hq, mul_pow]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hω, sum_root_pow D n hD]
    split_ifs <;> ring
  rw [h2] at h1
  have hinj : Function.Injective (fun k : ℕ => D * k) :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hD h
  have hQD : Q ^ D = Function.Periodic.qParam 1 (z : ℂ) ^ A := by
    rw [hQ, ← Complex.exp_nat_mul, qParam_one_eq, ← Complex.exp_nat_mul]
    congr 1; field_simp
  have h3 : HasSum
      (fun k : ℕ => (D : ℂ) * a (D * k) * Function.Periodic.qParam 1 (z : ℂ) ^ (A * k))
      (∑ b ∈ range D, F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)))) := by
    have h := (hinj.hasSum_iff (f := fun n : ℕ => if D ∣ n then (D : ℂ) * a n * Q ^ n else 0) (by
      intro n hn
      have : ¬ D ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
      simp [this])).2 h1
    convert h using 1
    funext k
    simp only [Function.comp, ite_eq_left (dvd_mul_right D k)]
    rw [pow_mul Q, hQD, ← pow_mul]
  have hinj' : Function.Injective (fun k : ℕ => A * k) :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hA h
  refine (hinj'.hasSum_iff (f := fun N : ℕ =>
      if A ∣ N then (D : ℂ) * a (D * (N / A)) * Function.Periodic.qParam 1 (z : ℂ) ^ N else 0)
      (by
        intro n hn
        have : ¬ A ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
        simp [this])).1 ?_
  convert h3 using 1
  funext k
  simp only [Function.comp, ite_eq_left (dvd_mul_right A k), Nat.mul_div_cancel_left _ hA]
lemma hecke_coeff_term (m N A : ℕ) (hA : A ∣ m) (hm : 0 < m) (a : ℕ → ℂ) (q : ℂ) :
    (m : ℂ) ^ 11 * (((m / A : ℕ) : ℂ) ^ (-12 : ℤ) *
      (if A ∣ N then ((m / A : ℕ) : ℂ) * a ((m / A) * (N / A)) * q ^ N else 0)) =
    if A ∣ N then (A : ℂ) ^ 11 * a (m * N / A ^ 2) * q ^ N else 0 := by
  split_ifs with hN
  · obtain ⟨D, hD⟩ := hA
    obtain ⟨k, hk⟩ := hN
    have hApos : 0 < A := Nat.pos_of_dvd_of_pos ⟨D, hD⟩ hm
    have hDpos : 0 < D := by rcases Nat.eq_zero_or_pos D with h | h <;> simp_all
    have e1 : m / A = D := by rw [hD]; exact Nat.mul_div_cancel_left _ hApos
    have e2 : N / A = k := by rw [hk]; exact Nat.mul_div_cancel_left _ hApos
    have e3 : m * N / A ^ 2 = D * k := by
      rw [hD, hk]
      have : A * D * (A * k) = A ^ 2 * (D * k) := by ring
      rw [this]; exact Nat.mul_div_cancel_left _ (by positivity)
    rw [e1, e2, e3, hD, hk]
    have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
    have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    rw [zpow_neg, zpow_ofNat]
    push_cast
    field_simp
  · simp
lemma gcd_divisors_sum (m N : ℕ) (hm : 0 < m) (g : ℕ → ℂ) :
    ∑ d ∈ (m.gcd N).divisors, g d = ∑ A ∈ m.divisors, if A ∣ N then g A else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp [Nat.dvd_gcd_iff, hm.ne']
lemma hasSum_heckeFun_expr (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℂ) (F : ℍ → ℂ)
    (hF : ∀ w : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 (w : ℂ) ^ n) (F w)) (z : ℍ) :
    HasSum (fun N : ℕ => (∑ d ∈ (m.gcd N).divisors, (d : ℂ) ^ 11 * a (m * N / d ^ 2)) *
        Function.Periodic.qParam 1 (z : ℂ) ^ N)
      ((m : ℂ) ^ 11 * ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
        ((m / a : ℕ) : ℂ) ^ (-12 : ℤ) *
          F (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / a : ℕ) : ℂ)))) := by
  have hm0 : 0 < m := hm
  have key : ∀ A ∈ m.divisors, HasSum (fun N : ℕ =>
      if A ∣ N then (A : ℂ) ^ 11 * a (m * N / A ^ 2) * Function.Periodic.qParam 1 (z : ℂ) ^ N
      else 0)
      ((m : ℂ) ^ 11 * ∑ b ∈ Finset.range (m / A),
        ((m / A : ℕ) : ℂ) ^ (-12 : ℤ) *
          F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / A : ℕ) : ℂ)))) := by
    intro A hAm
    have hA : A ∣ m := (Nat.mem_divisors.1 hAm).1
    have hApos : 0 < A := Nat.pos_of_dvd_of_pos hA hm0
    have hDpos : 0 < m / A := Nat.div_pos (Nat.le_of_dvd hm0 hA) hApos
    have h := hasSum_hecke_piece a F hF A (m / A) hApos hDpos z
    have h' := h.mul_left ((m : ℂ) ^ 11 * ((m / A : ℕ) : ℂ) ^ (-12 : ℤ))
    have e1 : (fun N : ℕ =>
        if A ∣ N then (A : ℂ) ^ 11 * a (m * N / A ^ 2) * Function.Periodic.qParam 1 (z : ℂ) ^ N
        else 0) =
        fun N => ((m : ℂ) ^ 11 * ((m / A : ℕ) : ℂ) ^ (-12 : ℤ)) *
          (if A ∣ N then
            ((m / A : ℕ) : ℂ) * a ((m / A) * (N / A)) * Function.Periodic.qParam 1 (z : ℂ) ^ N
          else 0) := by
      funext N
      rw [← hecke_coeff_term m N A hA hm0 a]; ring
    have e2 : (m : ℂ) ^ 11 * ∑ b ∈ Finset.range (m / A),
        ((m / A : ℕ) : ℂ) ^ (-12 : ℤ) *
          F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / A : ℕ) : ℂ))) =
        ((m : ℂ) ^ 11 * ((m / A : ℕ) : ℂ) ^ (-12 : ℤ)) *
          ∑ b ∈ range (m / A),
            F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / A : ℕ) : ℂ))) := by
      rw [← Finset.mul_sum, mul_assoc]
    rw [e1, e2]; exact h'
  have hs := hasSum_sum key
  have e1 : (fun N : ℕ => (∑ d ∈ (m.gcd N).divisors, (d : ℂ) ^ 11 * a (m * N / d ^ 2)) *
        Function.Periodic.qParam 1 (z : ℂ) ^ N) =
      fun N => ∑ A ∈ m.divisors, (if A ∣ N then (A : ℂ) ^ 11 * a (m * N / A ^ 2) *
        Function.Periodic.qParam 1 (z : ℂ) ^ N else 0) := by
    funext N
    rw [gcd_divisors_sum m N hm0 (fun d => (d : ℂ) ^ 11 * a (m * N / d ^ 2)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    split_ifs <;> simp
  have e2 : (m : ℂ) ^ 11 * ∑ a_1 ∈ m.divisors, ∑ b ∈ Finset.range (m / a_1),
      ((m / a_1 : ℕ) : ℂ) ^ (-12 : ℤ) *
        F (ofComplex (((a_1 : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / a_1 : ℕ) : ℂ))) =
      ∑ A ∈ m.divisors, (m : ℂ) ^ 11 * ∑ b ∈ Finset.range (m / A),
        ((m / A : ℕ) : ℂ) ^ (-12 : ℤ) *
          F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / A : ℕ) : ℂ))) := by
    rw [Finset.mul_sum]
  rw [e1, e2]; exact hs
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Hecke.Cosets
section
section
namespace RamanujanPetersson
open scoped MatrixGroups
theorem exists_hnf (m : ℕ) (hm : 1 ≤ m) (n00 n01 n10 n11 : ℤ)
    (hdet : n00 * n11 - n01 * n10 = m) :
    ∃ (ε : SL(2, ℤ)) (a b : ℕ), a ∣ m ∧ b < m / a ∧
      (ε : Matrix (Fin 2) (Fin 2) ℤ) * !![n00, n01; n10, n11] =
        !![(a : ℤ), (b : ℤ); 0, ((m / a : ℕ) : ℤ)] := by
  set g : ℕ := Int.gcd n00 n10 with hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, Int.gcd_eq_zero_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    rw [h1, h2] at hdet
    simp at hdet
    omega
  have hgpos : (0 : ℤ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
  obtain ⟨u, hu⟩ : (g : ℤ) ∣ n00 := Int.gcd_dvd_left n00 n10
  obtain ⟨v, hv⟩ : (g : ℤ) ∣ n10 := Int.gcd_dvd_right n00 n10
  have hbez := Int.gcd_eq_gcd_ab n00 n10
  rw [← hg] at hbez
  set x := Int.gcdA n00 n10
  set y := Int.gcdB n00 n10
  have h1 : u * x + v * y = 1 := by
    have : (g : ℤ) * (u * x + v * y) = (g : ℤ) * 1 := by
      rw [mul_one]; calc (g : ℤ) * (u * x + v * y) = (g * u) * x + (g * v) * y := by ring
        _ = n00 * x + n10 * y := by rw [← hu, ← hv]
        _ = g := hbez.symm
    exact mul_left_cancel₀ hgpos.ne' this
  set b0 := x * n01 + y * n11 with hb0
  set d0 := -v * n01 + u * n11 with hd0
  have hgd : (g : ℤ) * d0 = m := by
    rw [← hdet, hd0, hu, hv]; ring
  have hd0pos : 0 < d0 := by
    by_contra hneg
    push Not at hneg
    have : (g : ℤ) * d0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hgpos.le hneg
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    omega
  set q := b0 / d0 with hq
  have hdm : ((m / g : ℕ) : ℤ) = d0 := by
    have : (m : ℤ) = g * d0 := hgd.symm
    have h2 : m = g * d0.toNat := by
      have : ((g * d0.toNat : ℕ) : ℤ) = m := by
        push_cast; rw [Int.toNat_of_nonneg hd0pos.le]; exact hgd
      exact_mod_cast this.symm
    rw [h2, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg0), Int.toNat_of_nonneg hd0pos.le]
  have hbnn : 0 ≤ b0 % d0 := Int.emod_nonneg _ hd0pos.ne'
  have hblt : b0 % d0 < d0 := Int.emod_lt_of_pos _ hd0pos
  have hr : (((b0 % d0).toNat : ℕ) : ℤ) = b0 % d0 := Int.toNat_of_nonneg hbnn
  refine ⟨⟨!![x + q * v, y - q * u; -v, u], ?_⟩, g, (b0 % d0).toNat, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination h1
  · exact Int.natCast_dvd_natCast.mp ⟨d0, hgd.symm⟩
  · have : ((b0 % d0).toNat : ℤ) < ((m / g : ℕ) : ℤ) := by rw [hr, hdm]; exact hblt
    exact_mod_cast this
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, neg_mul, hr, hdm]
    all_goals first
      | (rw [hd0]; ring1)
      | (rw [hu, hv]; linear_combination (g : ℤ) * h1)
      | (rw [hu, hv]; ring1)
      | (have : b0 % d0 = b0 - d0 * q := Int.emod_def b0 d0
         rw [this, hb0, hd0]; ring1)
theorem hnf_unique (a b d a' b' d' : ℤ) (ha : 0 < a) (ha' : 0 < a') (hd : 0 < d) (_hd' : 0 < d')
    (hb : 0 ≤ b) (hbd : b < d) (hb' : 0 ≤ b') (hbd' : b' < d') (ε : SL(2, ℤ))
    (h : (ε : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] = !![a', b'; 0, d']) :
    a = a' ∧ b = b' ∧ d = d' := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have hdet := ε.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.cons_val_one, mul_zero, add_zero, mul_eq_zero] at h00 h01 h10 h11
  generalize (ε : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = p at *
  generalize (ε : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = q at *
  generalize (ε : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = r at *
  generalize (ε : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = s at *
  have hr : r = 0 := by
    rcases h10 with h | h
    · exact h
    · omega
  subst hr
  have hps : p * s = 1 := by linarith
  have hp : p = 1 := by
    have hp0 : 0 < p := by
      by_contra hn
      push Not at hn
      nlinarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with h | h
    · exact h
    · omega
  subst hp
  have hs : s = 1 := by linarith
  subst hs
  have hq : q = 0 := by
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with hl | hl <;> nlinarith
  subst hq
  refine ⟨by linarith, by linarith, by linarith⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Hecke.Slash
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold
def upper (a b d : ℕ) : GL (Fin 2) ℝ :=
  if h : a ≠ 0 ∧ d ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), b; 0, d]
      (by simp [Matrix.det_fin_two_of, h.1, h.2])
  else 1
theorem upper_val {a b d : ℕ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ((upper a b d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; 0, d] := by
  simp [upper, ha, hd]
theorem upper_val_int {a b d : ℕ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ((upper a b d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Int.castRingHom ℝ).mapMatrix !![(a : ℤ), b; 0, d] := by
  rw [upper_val ha hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
def hset (m : ℕ) : Finset (Σ _ : ℕ, ℕ) := m.divisors.sigma fun a => Finset.range (m / a)
theorem mem_hset {m : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ hset m ↔ (x.1 ∣ m ∧ m ≠ 0) ∧ x.2 < m / x.1 := by
  simp [hset, Finset.mem_sigma]
theorem slash_upper (a b d : ℕ) (ha : a ≠ 0) (hd : d ≠ 0) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(12 : ℤ)] upper a b d) z =
      ((a : ℂ) * d) ^ 11 * (d : ℂ) ^ (-12 : ℤ) *
        f (ofComplex (((a : ℂ) * (z : ℂ) + b) / d)) := by
  have hdet : (upper a b d).det.val = (a : ℝ) * d := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, upper_val ha hd]
    simp [Matrix.det_fin_two_of]
  have hpos : 0 < (upper a b d).det.val := by
    rw [hdet]; positivity
  rw [ModularForm.slash_apply]
  have hden : denom (upper a b d) z = d := by
    simp [denom, upper_val ha hd]
  have hsm : ((upper a b d • z : ℍ) : ℂ) = ((a : ℂ) * (z : ℂ) + b) / d := by
    rw [coe_smul_of_det_pos hpos]
    simp [num, denom, upper_val ha hd]
  have : (upper a b d • z) = ofComplex (((a : ℂ) * (z : ℂ) + b) / d) := by
    rw [← hsm, ofComplex_apply]
  rw [this, hden, hdet, σ, ite_eq_left hpos]
  simp only [ContinuousAlgEquiv.refl_apply]
  rw [abs_of_pos (by positivity)]
  push_cast
  norm_num
  ring
theorem hecke_expr_eq_sum_slash (m : ℕ) (hm : 1 ≤ m) (f : ℍ → ℂ) :
    (fun z : ℍ => (m : ℂ) ^ 11 * ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
      ((m / a : ℕ) : ℂ) ^ (-12 : ℤ) *
        f (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / a : ℕ) : ℂ)))) =
      ∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1) := by
  ext z
  rw [Finset.sum_apply, hset, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hadiv : a ∣ m := Nat.dvd_of_mem_divisors ha
  have ha0 : a ≠ 0 := (Nat.pos_of_mem_divisors ha).ne'
  have hd0 : m / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hadiv)
    (Nat.pos_of_ne_zero ha0)).ne'
  rw [slash_upper a b _ ha0 hd0]
  have : (a : ℂ) * ((m / a : ℕ) : ℂ) = m := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hadiv]
  rw [this]
  ring
theorem mapGL_val (γ : SL(2, ℤ)) :
    ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Int.castRingHom ℝ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; simp
theorem upper_mul_exists (m : ℕ) (hm : 1 ≤ m) (x : Σ _ : ℕ, ℕ) (hx : x ∈ hset m) (γ : SL(2, ℤ)) :
    ∃ (y : Σ _ : ℕ, ℕ) (δ : SL(2, ℤ)), y ∈ hset m ∧
      upper x.1 x.2 (m / x.1) * mapGL ℝ γ = mapGL ℝ δ * upper y.1 y.2 (m / y.1) := by
  obtain ⟨⟨hxa, hm0⟩, hxb⟩ := mem_hset.mp hx
  have ha0 : x.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hxa; exact hm0 hxa
  have hd0 : m / x.1 ≠ 0 := by omega
  set N : Matrix (Fin 2) (Fin 2) ℤ :=
    !![(x.1 : ℤ), x.2; 0, ((m / x.1 : ℕ) : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) with hN
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = m := by
    have h1 : N.det = m := by
      rw [hN, Matrix.det_mul, γ.det_coe, mul_one, Matrix.det_fin_two_of]
      have : ((x.1 : ℤ)) * ((m / x.1 : ℕ) : ℤ) = m := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hxa]
      linarith
    rw [Matrix.det_fin_two] at h1
    exact h1
  obtain ⟨ε, a, b, hadiv, hb, hε⟩ := exists_hnf m hm _ _ _ _ hdet
  have hε' : (ε : Matrix (Fin 2) (Fin 2) ℤ) * N = !![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] := by
    rw [Matrix.eta_fin_two N]; exact hε
  refine ⟨⟨a, b⟩, ε⁻¹, mem_hset.mpr ⟨⟨hadiv, hm0⟩, hb⟩, ?_⟩
  have ha0' : a ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hadiv; exact hm0 hadiv
  have hd0' : m / a ≠ 0 := by omega
  have hint : N = ((ε⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      !![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] := by
    rw [← hε', ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mapGL_val, mapGL_val, upper_val_int ha0 hd0,
    upper_val_int ha0' hd0', ← map_mul, ← map_mul, ← hint]
theorem upper_unique (m : ℕ) (x y : Σ _ : ℕ, ℕ) (hx : x ∈ hset m) (hy : y ∈ hset m)
    (δ : SL(2, ℤ))
    (h : upper x.1 x.2 (m / x.1) = mapGL ℝ δ * upper y.1 y.2 (m / y.1)) : x = y := by
  obtain ⟨⟨hxa, hm0⟩, hxb⟩ := mem_hset.mp hx
  obtain ⟨⟨hya, -⟩, hyb⟩ := mem_hset.mp hy
  have ha0 : x.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hxa; exact hm0 hxa
  have hb0 : y.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hya; exact hm0 hya
  have hd0 : m / x.1 ≠ 0 := by omega
  have hd0' : m / y.1 ≠ 0 := by omega
  have h2 := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ)) h
  simp only [Units.val_mul, mapGL_val, upper_val_int ha0 hd0, upper_val_int hb0 hd0',
    ← map_mul] at h2
  have h3 : (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(y.1 : ℤ), y.2; 0, ((m / y.1 : ℕ) : ℤ)] =
      !![(x.1 : ℤ), x.2; 0, ((m / x.1 : ℕ) : ℤ)] := by
    ext i j
    have := congrFun (congrFun h2 i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    exact Int.cast_injective (α := ℝ) (by simpa using this.symm)
  have := hnf_unique _ _ _ _ _ _ (by positivity : (0 : ℤ) < y.1) (by positivity : (0 : ℤ) < x.1)
    (by exact_mod_cast Nat.pos_of_ne_zero hd0') (by exact_mod_cast Nat.pos_of_ne_zero hd0)
    (by positivity) (by exact_mod_cast hyb) (by positivity) (by exact_mod_cast hxb) δ h3
  obtain ⟨h1, h2, -⟩ := this
  exact Sigma.ext (by exact_mod_cast h1.symm) (heq_of_eq (by exact_mod_cast h2.symm))
theorem sum_upper_slash_invariant (m : ℕ) (hm : 1 ≤ m) (f : ℍ → ℂ)
    (hf : ∀ γ : SL(2, ℤ), f ∣[(12 : ℤ)] γ = f) (γ : SL(2, ℤ)) :
    (∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1)) ∣[(12 : ℤ)] γ =
      ∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1) := by
  rw [← Finset.sum_coe_sort (hset m), SlashAction.sum_slash]
  have key : ∀ x : hset m, ∃ (y : hset m) (δ : SL(2, ℤ)),
      upper x.1.1 x.1.2 (m / x.1.1) * mapGL ℝ γ = mapGL ℝ δ * upper y.1.1 y.1.2 (m / y.1.1) :=
    fun x => by
      obtain ⟨y, δ, hy, h⟩ := upper_mul_exists m hm x.1 x.2 γ
      exact ⟨⟨y, hy⟩, δ, h⟩
  choose σ δ hσ using key
  have hinj : Function.Injective σ := by
    intro x x' hxx
    have h1 := hσ x
    have h2 := hσ x'
    rw [hxx] at h1
    have hR : upper x.1.1 x.1.2 (m / x.1.1) =
        mapGL ℝ (δ x * (δ x')⁻¹) * upper x'.1.1 x'.1.2 (m / x'.1.1) := by
      have e1 := eq_mul_inv_of_mul_eq h1
      have e2 : upper (σ x').1.1 (σ x').1.2 (m / (σ x').1.1) =
          (mapGL ℝ (δ x'))⁻¹ * (upper x'.1.1 x'.1.2 (m / x'.1.1) * mapGL ℝ γ) :=
        eq_inv_mul_of_mul_eq h2.symm
      rw [e1, e2]
      simp [mul_assoc]
    exact Subtype.ext (upper_unique m _ _ x.2 x'.2 _ hR)
  have hbij := Finite.injective_iff_bijective.mp hinj
  rw [← Equiv.sum_comp (Equiv.ofBijective σ hbij)
    (fun y : hset m => f ∣[(12 : ℤ)] upper y.1.1 y.1.2 (m / y.1.1))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = f ∣[(12 : ℤ)] upper (σ x).1.1 (σ x).1.2 (m / (σ x).1.1)
  have hs : ∀ (g : ℍ → ℂ) (A : GL (Fin 2) ℝ), g ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ) = g ∣[(12 : ℤ)] γ :=
    fun _ _ => rfl
  rw [show ((f ∣[(12 : ℤ)] upper x.1.1 x.1.2 (m / x.1.1)) ∣[(12 : ℤ)] γ) =
      (f ∣[(12 : ℤ)] upper x.1.1 x.1.2 (m / x.1.1)) ∣[(12 : ℤ)] (mapGL ℝ γ) from rfl,
    ← SlashAction.slash_mul, hσ x, SlashAction.slash_mul]
  have := hf (δ x)
  rw [show f ∣[(12 : ℤ)] (δ x) = f ∣[(12 : ℤ)] (mapGL ℝ (δ x)) from rfl] at this
  rw [this]
theorem sum_upper_mdifferentiable (m : ℕ) (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1)) := by
  refine Finset.sum_induction _ (fun g => MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (fun g h hg hh => hg.add hh) mdifferentiable_const fun x _ => ?_
  exact hf.slash 12 _
theorem sum_upper_isZeroAtImInfty (m : ℕ) (_hm : 1 ≤ m) (f : ℍ → ℂ) (hf : IsZeroAtImInfty f) :
    IsZeroAtImInfty (∑ x ∈ hset m, f ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1)) := by
  refine Finset.sum_induction _ (fun g => IsZeroAtImInfty g)
    (fun g h hg hh => hg.add hh) (Filter.zero_zeroAtFilter _) fun x hx => ?_
  obtain ⟨⟨hxa, hm0⟩, hxb⟩ := mem_hset.mp hx
  have ha0 : x.1 ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hxa; exact hm0 hxa
  have hd0 : m / x.1 ≠ 0 := by omega
  refine IsZeroAtImInfty.slash 12 ?_ hf
  simp [upper_val ha0 hd0]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Hecke.Operator
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold
def heckeFun (m : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (m : ℂ) ^ 11 * ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
    ((m / a : ℕ) : ℂ) ^ (-12 : ℤ) *
      f (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / a : ℕ) : ℂ)))
theorem exists_cuspForm_heckeFun (m : ℕ) (hm : 1 ≤ m)
    (f : CuspForm 𝒮ℒ 12) :
    ∃ g : CuspForm 𝒮ℒ 12, ⇑g = heckeFun m ⇑f := by
  have hfun : heckeFun m ⇑f = ∑ x ∈ hset m, (⇑f) ∣[(12 : ℤ)] upper x.1 x.2 (m / x.1) :=
    hecke_expr_eq_sum_slash m hm ⇑f
  have hf : ∀ γ : SL(2, ℤ), (⇑f) ∣[(12 : ℤ)] γ = ⇑f := fun γ =>
    SlashInvariantFormClass.slash_action_eq f _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  have hinv : ∀ γ : SL(2, ℤ), heckeFun m ⇑f ∣[(12 : ℤ)] γ = heckeFun m ⇑f := fun γ => by
    rw [hfun]; exact sum_upper_slash_invariant m hm _ hf γ
  have hzero : IsZeroAtImInfty (heckeFun m ⇑f) := by
    rw [hfun]
    exact sum_upper_isZeroAtImInfty m hm _ (CuspFormClass.zero_at_infty f)
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (heckeFun m ⇑f) := by
    rw [hfun]; exact sum_upper_mdifferentiable m _ f.holo'
  refine ⟨{ toFun := heckeFun m ⇑f
            slash_action_eq' := fun A hA => by obtain ⟨A, rfl⟩ := hA; exact hinv A
            holo' := hmd
            zero_at_cusps' := ?_ }, rfl⟩
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [hinv γ]
    exact hzero
theorem qExpansion_coeff_heckeFun (m : ℕ) (hm : 1 ≤ m)
    (f g : CuspForm 𝒮ℒ 12) (hg : ⇑g = heckeFun m ⇑f)
    (n : ℕ) :
    (qExpansion 1 g).coeff n =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ 11 * (qExpansion 1 f).coeff (m * n / d ^ 2) := by
  have hf : ∀ w : ℍ, HasSum
      (fun n => (qExpansion 1 (⇑f)).coeff n * Function.Periodic.qParam 1 (w : ℂ) ^ n) (f w) :=
    fun w => ModularForm.hasSum_qExpansion f one_pos (by simp) w
  have := ModularFormClass.qExpansion_coeff_unique (F := CuspForm 𝒮ℒ 12) (Γ := 𝒮ℒ) (k := 12)
    (f := g) (h := 1)
    (c := fun n => ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ 11 * (qExpansion 1 f).coeff (m * n / d ^ 2))
    one_pos (by simp) (fun τ => by
      have := hasSum_heckeFun_expr m hm (fun n => (qExpansion 1 (⇑f)).coeff n) (⇑f) hf τ
      simpa [hg, heckeFun] using this) n
  exact this.symm
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Hecke.Tau
section
section
namespace RamanujanPetersson
open scoped MatrixGroups
open ModularForm UpperHalfPlane in
theorem exists_smul_discriminant (f : CuspForm 𝒮ℒ 12) : ∃ c : ℂ, c • CuspForm.discriminant = f :=
  (finrank_eq_one_iff_of_ne_zero' _
      (DFunLike.ne_iff.mpr ⟨UpperHalfPlane.I, discriminant_ne_zero _⟩)).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp CuspForm.rank_eq_one_of_weight_eq_twelve) f
open ModularForm UpperHalfPlane in
theorem tau_mul_tau (m n : ℕ) (hm : 1 ≤ m) (_hn : 1 ≤ n) :
    tau m * tau n = ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ 11 * tau (m * n / d ^ 2) := by
  obtain ⟨g, hg⟩ := exists_cuspForm_heckeFun m hm CuspForm.discriminant
  obtain ⟨c, hc⟩ := exists_smul_discriminant g
  have hcoeff : ∀ k, (qExpansion 1 g).coeff k = c * tau k := by
    intro k
    rw [← hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, tau, CuspForm.coe_discriminant]
  have h1 := qExpansion_coeff_heckeFun m hm CuspForm.discriminant g hg 1
  have h1' : c = tau m := by
    have := hcoeff 1
    rw [h1] at this
    simpa [tau, CuspForm.coe_discriminant, discriminant_qExpansion_coeff_one] using this.symm
  have h2 := qExpansion_coeff_heckeFun m hm CuspForm.discriminant g hg n
  rw [hcoeff n, h1'] at h2
  rw [h2]
  simp [tau, CuspForm.coe_discriminant]
theorem tau_prime_pow_add_two (p : ℕ) (hp : p.Prime) (k : ℕ) :
    tau (p ^ (k + 2)) = tau p * tau (p ^ (k + 1)) - (p : ℂ) ^ 11 * tau (p ^ k) := by
  have h := tau_mul_tau p (p ^ (k + 1)) hp.one_le (Nat.one_le_pow _ _ hp.pos)
  have hg : p.gcd (p ^ (k + 1)) = p := Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero k))
  rw [hg, Nat.Prime.divisors hp, Finset.sum_insert (by simpa using hp.one_lt.ne),
    Finset.sum_singleton] at h
  have e1 : p * p ^ (k + 1) / 1 ^ 2 = p ^ (k + 2) := by
    rw [one_pow, Nat.div_one]; ring
  have e2 : p * p ^ (k + 1) / p ^ 2 = p ^ k := by
    rw [show p * p ^ (k + 1) = p ^ 2 * p ^ k by ring]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
  rw [e1, e2] at h
  simp only [Nat.cast_one, one_pow, one_mul] at h
  linear_combination -h
theorem pow_add_pow_eq_tau (p : ℕ) (hp : p.Prime) (α β : ℂ) (hs : α + β = tau p)
    (hprod : α * β = (p : ℂ) ^ 11) (n : ℕ) (hn : 1 ≤ n) :
    α ^ n + β ^ n = tau (p ^ n) - if 2 ≤ n then (p : ℂ) ^ 11 * tau (p ^ (n - 2)) else 0 := by
  have tau1 : tau 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
  have main : ∀ n : ℕ,
      α ^ (n + 2) + β ^ (n + 2) = tau (p ^ (n + 2)) - (p : ℂ) ^ 11 * tau (p ^ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · have h3 := tau_prime_pow_add_two p hp 0
        simp only [zero_add, pow_zero, pow_one, tau1, mul_one] at h3 ⊢
        have : α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β) := by ring
        rw [this, hs, hprod]
        linear_combination -h3
      · have h0 := ih 0 (by omega)
        have h3 := tau_prime_pow_add_two p hp 1
        have e : α ^ 3 + β ^ 3 = (α + β) * (α ^ 2 + β ^ 2) - α * β * (α + β) := by ring
        rw [show 0 + 2 = 2 from rfl] at h0
        simp only [zero_add, pow_zero, pow_one, tau1, mul_one] at h0 ⊢
        simp only [Nat.reduceAdd, pow_one] at h3 ⊢
        rw [e, hs, hprod, h0]
        linear_combination -h3
      · have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        have h3 := tau_prime_pow_add_two p hp (n + 2)
        have h4 := tau_prime_pow_add_two p hp n
        have e : α ^ (n + 1 + 1 + 2) + β ^ (n + 1 + 1 + 2) =
            (α + β) * (α ^ (n + 1 + 2) + β ^ (n + 1 + 2)) -
              α * β * (α ^ (n + 2) + β ^ (n + 2)) := by ring
        rw [e, hs, hprod, h1, h0]
        have h5 : n + 1 + 1 + 2 = n + 4 := by ring
        have h6 : n + 1 + 2 = n + 3 := by ring
        rw [h5, h6]
        rw [h5] at *
        linear_combination -h3 + (p : ℂ) ^ 11 * h4
  rcases n with _ | _ | n
  · omega
  · simp [hs]
  · simp only [show 2 ≤ n + 1 + 1 by omega, ite_true]
    exact main n
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.EichlerSeries
section
noncomputable section
namespace RamanujanPetersson
open ModularForm UpperHalfPlane Filter Asymptotics
open scoped MatrixGroups
theorem tau_zero : tau 0 = 0 := by
  have := CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  simpa [tau, CuspForm.coe_discriminant] using this
theorem tau_bound : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ‖tau m‖ ≤ C * (m : ℝ) ^ 12 := by
  have h := ModularFormClass.qExpansion_isBigO (k := 12) (by norm_num) (Γ := 𝒮ℒ)
    (CuspForm.discriminant)
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  obtain ⟨C, hCpos, hC⟩ := h.exists_pos
  rw [isBigOWith_iff, eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  refine ⟨max C (∑ n ∈ Finset.range N, ‖tau n‖) + 1, by positivity, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [tau_zero]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 12 := one_le_pow₀ (by exact_mod_cast hm)
  by_cases hmN : N ≤ m
  · have := hN m hmN
    simp only [zpow_ofNat] at this
    calc ‖tau m‖ ≤ C * (m : ℝ) ^ 12 := by simpa [tau, CuspForm.coe_discriminant] using this
      _ ≤ (max C _ + 1) * (m : ℝ) ^ 12 := by
        gcongr; linarith [le_max_left C (∑ n ∈ Finset.range N, ‖tau n‖)]
  · have hlt : m < N := not_le.mp hmN
    have : ‖tau m‖ ≤ ∑ n ∈ Finset.range N, ‖tau n‖ :=
      Finset.single_le_sum (f := fun n => ‖tau n‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr hlt)
    calc ‖tau m‖ ≤ max C (∑ n ∈ Finset.range N, ‖tau n‖) + 1 := by
          linarith [le_max_right C (∑ n ∈ Finset.range N, ‖tau n‖)]
      _ ≤ _ := by nlinarith [le_max_right C (∑ n ∈ Finset.range N, ‖tau n‖), norm_nonneg (tau 0),
              Finset.sum_nonneg (fun n (_ : n ∈ Finset.range N) => norm_nonneg (tau n)),
              le_max_left C (∑ n ∈ Finset.range N, ‖tau n‖)]
def eterm (m : ℕ) (z : ℂ) : ℂ :=
  tau m * (m : ℂ) ^ (-11 : ℤ) * Complex.exp (2 * Real.pi * Complex.I * m * z)
def etilde (z : ℂ) : ℂ := ∑' m : ℕ, eterm m z
theorem norm_exp_term (m : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * m * z)‖ = Real.exp (-(2 * Real.pi * m * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
theorem norm_eterm_le {C : ℝ} (hC : ∀ m : ℕ, ‖tau m‖ ≤ C * (m : ℝ) ^ 12) {ε : ℝ} (_hε : 0 < ε)
    (m : ℕ) {z : ℂ} (hz : ε ≤ z.im) :
    ‖eterm m z‖ ≤ C * (m * Real.exp (-(2 * Real.pi * ε)) ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [eterm, tau_zero]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * m * z)‖ ≤
      Real.exp (-(2 * Real.pi * ε)) ^ m := by
    rw [norm_exp_term, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 * Real.pi * m)
    nlinarith [this]
  have h2 : ‖(m : ℂ) ^ (-11 : ℤ)‖ = ((m : ℝ) ^ 11)⁻¹ := by
    rw [norm_zpow, Complex.norm_natCast, zpow_neg, zpow_ofNat]
  have hC0 : 0 ≤ C := by
    have := hC 1
    simp only [Nat.cast_one, one_pow, mul_one] at this
    linarith [norm_nonneg (tau 1)]
  unfold eterm
  rw [norm_mul, norm_mul, h2]
  have h3 : ‖tau m‖ * ((m : ℝ) ^ 11)⁻¹ ≤ C * m := by
    calc ‖tau m‖ * ((m : ℝ) ^ 11)⁻¹ ≤ C * (m : ℝ) ^ 12 * ((m : ℝ) ^ 11)⁻¹ := by
          gcongr; exact hC m
      _ = C * m := by field_simp
  calc ‖tau m‖ * ((m : ℝ) ^ 11)⁻¹ * ‖Complex.exp (2 * Real.pi * Complex.I * m * z)‖
      ≤ (C * m) * (Real.exp (-(2 * Real.pi * ε)) ^ m) := by gcongr
    _ = _ := by ring
theorem summable_bound {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Summable (fun m : ℕ => C * (m * Real.exp (-(2 * Real.pi * ε)) ^ m)) := by
  refine Summable.mul_left C ?_
  have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (r := Real.exp (-(2 * Real.pi * ε))) (by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi * ε) < 0 by nlinarith [Real.pi_pos]))
  simpa using this
theorem summable_eterm {z : ℂ} (hz : 0 < z.im) : Summable (fun m => ‖eterm m z‖) := by
  obtain ⟨C, _, hC⟩ := tau_bound
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => norm_eterm_le hC hz m le_rfl) (summable_bound hz C)
theorem differentiableOn_etilde_series :
    DifferentiableOn ℂ (fun z : ℂ => ∑' m : ℕ, eterm m z) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, _, hC⟩ := tau_bound
  intro z hz0
  have hz : 0 < z.im := hz0
  have hε : 0 < z.im / 2 := half_pos hz
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' m : ℕ, eterm m w) {w : ℂ | z.im / 2 < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_bound hε C) (fun m => ?_) hU
      (fun m w hw => norm_eterm_le hC hε m (le_of_lt hw))
    unfold eterm
    exact (by fun_prop : Differentiable ℂ _).differentiableOn
  exact (hd.differentiableAt (hU.mem_nhds (by simpa using half_lt_self hz))).differentiableWithinAt
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.EichlerHecke
section
noncomputable section
namespace RamanujanPetersson
theorem sum_roots (d m : ℕ) (hd : 0 < d) :
    ∑ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I * m * b / d) =
      if d ∣ m then (d : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / d) with hζ
  have hpow : ∀ b : ℕ, Complex.exp (2 * Real.pi * Complex.I * m * b / d) = ζ ^ b := by
    intro b
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hpow]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases h : d ∣ m
  · obtain ⟨q, rfl⟩ := h
    have : ζ = 1 := by
      rw [hζ, show 2 * (Real.pi : ℂ) * Complex.I * ((d * q : ℕ) : ℂ) / d =
          (q : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I q
    simp [this]
  · have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨j, hj⟩ := h1
      apply h
      have h2 : (m : ℂ) = (j * d : ℤ) := by
        have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        field_simp at hj
        push_cast
        linear_combination hj
      have h3 : (m : ℤ) = j * d := by exact_mod_cast h2
      exact ⟨j.toNat, by
        have : 0 ≤ j := by
          by_contra hneg
          rw [not_le] at hneg
          have : (j * d : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast hd)
          omega
        zify; rw [Int.toNat_of_nonneg this, h3]; ring⟩
    have hζd : ζ ^ d = 1 := by
      rw [hζ, ← Complex.exp_nat_mul]
      rw [show (d : ℂ) * (2 * Real.pi * Complex.I * m / d) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I m
    rw [ite_eq_right h, geom_sum_eq hne, hζd]
    simp
theorem im_shift_pos (a d b : ℕ) (ha : 0 < a) (hd : 0 < d) {z : ℂ} (hz : 0 < z.im) :
    0 < (((a : ℂ) * z + b) / d).im := by
  have : (((a : ℂ) * z + b) / d).im = a * z.im / d := by
    rw [Complex.div_natCast_im]
    simp
  rw [this]
  have : (0 : ℝ) < a := by exact_mod_cast ha
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity
theorem eterm_shift (m b d : ℕ) (w : ℂ) (hd : 0 < d) :
    eterm m (w + b / d) = eterm m w * Complex.exp (2 * Real.pi * Complex.I * m * b / d) := by
  unfold eterm
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (2 * Real.pi * Complex.I * m * (w + b / d) : ℂ) =
      2 * Real.pi * Complex.I * m * w + 2 * Real.pi * Complex.I * m * b / d by field_simp]
  rw [Complex.exp_add]
  ring
theorem sum_etilde_shift (a d : ℕ) (ha : 0 < a) (hd : 0 < d) {z : ℂ} (hz : 0 < z.im) :
    ∑ b ∈ Finset.range d, etilde (((a : ℂ) * z + b) / d) =
      d * ∑' m' : ℕ, eterm (d * m') ((a : ℂ) * z / d) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold etilde
  rw [← Summable.tsum_finsetSum (fun b _ => (summable_eterm (im_shift_pos a d b ha hd hz)).of_norm)]
  have key : ∀ m : ℕ, ∑ b ∈ Finset.range d, eterm m (((a : ℂ) * z + b) / d) =
      if d ∣ m then (d : ℂ) * eterm m ((a : ℂ) * z / d) else 0 := by
    intro m
    have : ∀ b ∈ Finset.range d, eterm m (((a : ℂ) * z + b) / d) =
        eterm m ((a : ℂ) * z / d) * Complex.exp (2 * Real.pi * Complex.I * m * b / d) := by
      intro b _
      rw [← eterm_shift m b d _ hd]
      congr 1
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_roots d m hd]
    split_ifs <;> simp [mul_comm]
  simp only [key]
  have hinj : Function.Injective (fun m' : ℕ => d * m') :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hd h
  rw [← tsum_mul_left]
  rw [← hinj.tsum_eq (f := fun m => if d ∣ m then (d : ℂ) * eterm m ((a : ℂ) * z / d) else 0)]
  · refine tsum_congr fun m' => ?_
    simp
  · intro m hm
    by_cases h : d ∣ m
    · obtain ⟨q, rfl⟩ := h
      exact ⟨q, rfl⟩
    · exact absurd (by simp [h]) hm
def hv (z : ℂ) (a d m : ℕ) : ℂ :=
  tau (d * m) * (m : ℂ) ^ (-11 : ℤ) * Complex.exp (2 * Real.pi * Complex.I * ((a * m : ℕ) : ℂ) * z)
theorem hv_eq (z : ℂ) (a d m : ℕ) (_ha : 0 < a) (hd : 0 < d) :
    hv z a d m = (d : ℂ) ^ 11 * eterm (d * m) ((a : ℂ) * z / d) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold hv eterm
  push_cast
  rw [mul_zpow, show (2 * Real.pi * Complex.I * (d * m) * (a * z / d) : ℂ) =
      2 * Real.pi * Complex.I * (a * m) * z by field_simp]
  have : (d : ℂ) ^ 11 * (d : ℂ) ^ (-11 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hd']; simp
  calc _ = (tau (d * m) * (m : ℂ) ^ (-11 : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * (a * m) * z)) *
        ((d : ℂ) ^ 11 * (d : ℂ) ^ (-11 : ℤ)) := by rw [this]; ring
    _ = _ := by ring
theorem summable_hv (z : ℂ) (hz : 0 < z.im) (a d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    Summable (hv z a d) := by
  have hinj : Function.Injective (fun m' : ℕ => d * m') :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hd h
  have h1 : Summable (fun m => eterm m ((a : ℂ) * z / d)) := by
    refine (summable_eterm ?_).of_norm
    have := im_shift_pos a d 0 ha hd hz
    simpa using this
  have h2 := (h1.comp_injective hinj).mul_left ((d : ℂ) ^ 11)
  refine h2.congr fun m => ?_
  rw [hv_eq z a d m ha hd]
  rfl
def hw (z : ℂ) (n a k : ℕ) : ℂ := if a ∣ k then hv z a (n / a) (k / a) else 0
theorem hw_sum (z : ℂ) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∑ a ∈ n.divisors, hw z n a k = tau n * eterm k z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hw, hv, eterm, tau_zero]
  have hfilt : n.divisors.filter (· ∣ k) = (Nat.gcd n k).divisors := by
    ext a
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left (by omega)⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h1, by omega⟩, h2⟩
  unfold hw
  have e : tau n * eterm k z = (tau n * tau k) *
      ((k : ℂ) ^ (-11 : ℤ) * Complex.exp (2 * Real.pi * Complex.I * k * z)) := by
    unfold eterm; ring
  rw [← Finset.sum_filter, hfilt, e, tau_mul_tau n k hn hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Nat.mem_divisors.mp ha
  have hak : a ∣ Nat.gcd n k := Nat.dvd_of_mem_divisors ha
  have han : a ∣ n := ha'.1.trans (Nat.gcd_dvd_left n k)
  have hakk : a ∣ k := ha'.1.trans (Nat.gcd_dvd_right n k)
  have hapos : 0 < a := Nat.pos_of_mem_divisors ha
  unfold hv
  obtain ⟨n', rfl⟩ := han
  obtain ⟨k', rfl⟩ := hakk
  have h1 : a * n' / a = n' := Nat.mul_div_cancel_left _ hapos
  have h2 : a * k' / a = k' := Nat.mul_div_cancel_left _ hapos
  have h3 : a * n' * (a * k') / a ^ 2 = n' * k' := by
    rw [show a * n' * (a * k') = a ^ 2 * (n' * k') by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [h1, h2, h3]
  have hapos' : (a : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  push_cast
  rw [mul_zpow]
  have : (a : ℂ) ^ 11 * (a : ℂ) ^ (-11 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hapos']; simp
  linear_combination (-(tau (n' * k') * (k' : ℂ) ^ (-11 : ℤ) *
    Complex.exp (2 * Real.pi * Complex.I * (a * k') * z))) * this
theorem etilde_hecke (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : 0 < z.im) :
    ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), (((n / a : ℕ) : ℂ)) ^ 10 *
        etilde (((a : ℂ) * z + b) / ((n / a : ℕ) : ℂ)) = tau n * etilde z := by
  have hcomp : ∀ a ∈ n.divisors, ∀ m' : ℕ, hw z n a (a * m') = hv z a (n / a) m' := by
    intro a ha m'
    have hapos : 0 < a := Nat.pos_of_mem_divisors ha
    simp [hw, Nat.mul_div_cancel_left _ hapos]
  have hinj : ∀ a ∈ n.divisors, Function.Injective (fun m' : ℕ => a * m') := by
    intro a ha x y h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors ha) h
  have hsupp : ∀ a ∈ n.divisors, ∀ k, k ∉ Set.range (fun m' : ℕ => a * m') → hw z n a k = 0 := by
    intro a ha k hk
    unfold hw
    rw [ite_eq_right]
    rintro ⟨q, rfl⟩
    exact hk ⟨q, rfl⟩
  have hdpos : ∀ a ∈ n.divisors, 0 < n / a := fun a ha =>
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha)) (Nat.pos_of_mem_divisors ha)
  have hsum : ∀ a ∈ n.divisors, Summable (hw z n a) := by
    intro a ha
    rw [← (hinj a ha).summable_iff (hsupp a ha)]
    have : (hw z n a ∘ fun m' => a * m') = hv z a (n / a) := funext (hcomp a ha)
    rw [this]
    exact summable_hv z hz a (n / a) (Nat.pos_of_mem_divisors ha) (hdpos a ha)
  have step1 : ∀ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), (((n / a : ℕ) : ℂ)) ^ 10 *
        etilde (((a : ℂ) * z + b) / ((n / a : ℕ) : ℂ)) = ∑' k, hw z n a k := by
    intro a ha
    have hapos := Nat.pos_of_mem_divisors ha
    rw [← Finset.mul_sum, sum_etilde_shift a (n / a) hapos (hdpos a ha) hz,
      ← (hinj a ha).tsum_eq (fun k hk => by_contra fun h => hk (hsupp a ha k h))]
    simp only [hcomp a ha]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m' => ?_
    rw [hv_eq z a (n / a) m' hapos (hdpos a ha)]
    ring
  rw [Finset.sum_congr rfl step1, ← Summable.tsum_finsetSum hsum]
  unfold etilde
  rw [← tsum_mul_left]
  exact tsum_congr fun k => hw_sum z n hn k
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ES.TauReal
section
section
namespace RamanujanPetersson
open ModularForm UpperHalfPlane Complex
theorem neg_conj_im_pos (z : ℍ) : 0 < (-(starRingEnd ℂ) (z : ℂ)).im := by
  simpa using z.im_pos
def negConj (z : ℍ) : ℍ := ⟨-(starRingEnd ℂ) (z : ℂ), neg_conj_im_pos z⟩
theorem qParam_negConj (z : ℍ) :
    Function.Periodic.qParam 1 ((negConj z : ℍ) : ℂ) =
      (starRingEnd ℂ) (Function.Periodic.qParam 1 (z : ℂ)) := by
  simp only [Function.Periodic.qParam, negConj, ← Complex.exp_conj, map_div₀, map_mul,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  congr 1
  push_cast
  ring
theorem discriminant_negConj (z : ℍ) :
    discriminant (negConj z) = (starRingEnd ℂ) (discriminant z) := by
  rw [discriminant_eq_q_prod, discriminant_eq_q_prod, map_mul, qParam_negConj]
  refine congrArg (fun x : ℂ => (starRingEnd ℂ) (Function.Periodic.qParam 1 z) * x) ?_
  have hemb : Topology.IsClosedEmbedding (⇑(starRingEnd ℂ)) :=
    Complex.conjCLE.toHomeomorph.isClosedEmbedding
  rw [Topology.IsClosedEmbedding.map_tprod (g := starRingEnd ℂ) _ hemb]
  refine tprod_congr fun n => ?_
  simp only [eta_q, map_pow, map_sub, map_one, qParam_negConj]
theorem tau_im_eq_zero (n : ℕ) : (tau n).im = 0 := by
  have hf : ∀ z : ℍ, HasSum (fun m : ℕ => (fun m => (starRingEnd ℂ) (tau m)) m •
      Function.Periodic.qParam 1 (z : ℂ) ^ m) (CuspForm.discriminant z) := by
    intro z
    have h := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL (negConj z)
    have h2 := h.star
    rw [CuspForm.coe_discriminant] at h2 ⊢
    convert h2 using 1
    · funext m
      simp [tau, qParam_negConj]
    · rw [discriminant_negConj]; simp
  have := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := CuspForm.discriminant) hf n
  have h3 : (starRingEnd ℂ) (tau n) = tau n := by
    simpa [tau, CuspForm.coe_discriminant] using this
  exact Complex.conj_eq_iff_im.mp h3
end RamanujanPetersson
end
end

import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L2Fourier
import Conjectures.Goldbach.Ogp07ResiduesDistinct.L2GrhTwist

/-!
# PROB-L2 Pretentious-Distance Lower Bound Under GRH (`L2PretDist`)

Proves `PretDistConstRootHyp` from `L2GrhHyp` (Dirichlet GRH) using:
- Mertens' second theorem (`Mertens1874ThreePrimeTheorems`) for the prime-reciprocal main mass,
- Elementary phase stability on `[2, Q₁]` when `χ = 1` and `|t| ≤ (log X)^(-3/4)`,
- `L2GrhTwist.twistedArchPrimeLogPrefix` + discrete Abel summation on `(Q₂, ⌊X/2⌋₊]` +
  one integration by parts for the oscillatory principal integral when `χ ≠ 1` or
  `|t| > (log X)^(-3/4)`.
-/

namespace Conjectures.Goldbach.Ogp07.L2

open Complex MeasureTheory Set Finset
open scoped BigOperators Interval Classical

noncomputable section

/-! ### 1. Elementary Phase, Root-of-Unity, and Mertens Helpers -/

lemma norm_exp_neg_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (-I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hDeriv : ∀ u ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun x : ℝ => Complex.exp (-I * (x : ℂ)))
        (Complex.exp (-I * (u : ℂ)) * (-I)) u := by
    intro u _
    have hReal : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := by
      have hf : (Complex.ofRealCLM : ℝ → ℂ) = (fun s : ℝ => (s : ℂ)) := rfl
      simpa only [hf, Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x := u))
    have hMul : HasDerivAt (fun x : ℝ => -I * (x : ℂ)) (-I) u := by
      simpa only [mul_one] using hReal.const_mul (-I)
    exact hMul.cexp
  have hCont : ContinuousOn (fun u : ℝ => Complex.exp (-I * (u : ℂ)) * (-I)) (Set.uIcc 0 θ) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const).continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable
  have h0 : Complex.exp (-I * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [h0] at hFTC
  rw [← hFTC]
  have hNorm : ∀ u ∈ Set.uIoc (0 : ℝ) θ, ‖Complex.exp (-I * (u : ℂ)) * (-I)‖ ≤ 1 := by
    intro u _
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
    rw [show -I * (u : ℂ) = ((-u : ℝ) : ℂ) * I by push_cast; ring]
    exact le_of_eq (Complex.norm_exp_ofReal_mul_I (-u))
  simpa only [one_mul, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hNorm

lemma one_sub_re_rootZeta_bounds {b r : ℕ} (hr1 : 1 ≤ r) (hrb : r < b) :
    0 < 1 - (Complex.exp (2 * Real.pi * I * ((r : ℝ) / (b : ℝ)))).re ∧
    1 - (Complex.exp (2 * Real.pi * I * ((r : ℝ) / (b : ℝ)))).re ≤ 2 := by
  let θ : ℝ := Real.pi * ((r : ℝ) / (b : ℝ))
  have hArg : (2 : ℂ) * (Real.pi : ℂ) * I * (((r : ℝ) : ℂ) / ((b : ℝ) : ℂ)) =
      ((2 * θ : ℝ) : ℂ) * I := by
    dsimp [θ]; push_cast; ring
  have hRe : (Complex.exp (2 * Real.pi * I * ((r : ℝ) / (b : ℝ)))).re = Real.cos (2 * θ) := by
    rw [hArg, Complex.exp_ofReal_mul_I_re]
  rw [hRe]
  have hOneSubCos : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
    have h1 := Real.cos_two_mul' θ
    have h2 := Real.sin_sq_add_cos_sq θ
    linarith
  have hbPos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrLt : (r : ℝ) < (b : ℝ) := by exact_mod_cast hrb
  have hθPos : 0 < θ := mul_pos Real.pi_pos (div_pos hrPos hbPos)
  have hθLt : θ < Real.pi := by
    dsimp [θ]
    have hFrac : (r : ℝ) / (b : ℝ) < 1 := (div_lt_one hbPos).mpr hrLt
    nlinarith [Real.pi_pos]
  have hSinPos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθPos hθLt
  constructor
  · rw [hOneSubCos]; positivity
  · linarith [Real.neg_one_le_cos (2 * θ)]

lemma mertens2_bounds :
    ∃ M_mm C_m : ℝ, 0 < C_m ∧ ∀ N : ℕ, 3 ≤ N →
      Real.log (Real.log (N : ℝ)) + M_mm - C_m ≤
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (N : ℝ)) + M_mm + C_m := by
  obtain ⟨M_mm, _, C_mert, hCmertPos, _, hMain⟩ :=
    Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main (Classical.decPred Nat.Prime)
  refine ⟨M_mm, C_mert, hCmertPos, ?_⟩
  intro N hN
  have hMert := (hMain N hN).2.1
  have hLogN1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog3 : 1 ≤ Real.log 3 := by
      have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    exact hlog3.trans (Real.log_le_log (by norm_num) h3)
  have hDivLe : C_mert / Real.log (N : ℝ) ≤ C_mert := div_le_self hCmertPos.le hLogN1
  have hSumEq :
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      Finset.sum (@Finset.filter ℕ Nat.Prime (Classical.decPred Nat.Prime) (Finset.Icc 2 N))
        (fun p : ℕ => (1 : ℝ) / (p : ℝ)) := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp [Finset.mem_filter]
  rw [hSumEq]
  have hAbs := abs_le.mp hMert
  constructor <;> linarith

lemma mertens2_interval_lower {M_mm C_m : ℝ}
    (hMert : ∀ N : ℕ, 3 ≤ N →
      Real.log (Real.log (N : ℝ)) + M_mm - C_m ≤
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (N : ℝ)) + M_mm + C_m)
    {Q M : ℕ} (hQ : 3 ≤ Q) (hQM : Q < M) :
    Real.log (Real.log (M : ℝ)) - Real.log (Real.log (Q : ℝ)) - 2 * C_m ≤
      ∑ p ∈ (Finset.Icc (Q + 1) M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hDisj : Disjoint ((Finset.Icc 2 Q).filter Nat.Prime) ((Finset.Icc (Q + 1) M).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hUnion : (Finset.Icc 2 M).filter Nat.Prime =
      ((Finset.Icc 2 Q).filter Nat.Prime) ∪ ((Finset.Icc (Q + 1) M).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hM⟩, hp⟩
      by_cases hle : p ≤ Q
      · exact Or.inl ⟨⟨h2, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hM⟩, hp⟩
    · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hge, hM⟩, hp⟩)
      · exact ⟨⟨h2, by omega⟩, hp⟩
      · exact ⟨⟨by omega, hM⟩, hp⟩
  have hSplit :
      (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ (Finset.Icc 2 Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ (Finset.Icc (Q + 1) M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [hUnion, Finset.sum_union hDisj]
  have hLo := (hMert M (by omega)).1
  have hHi := (hMert Q hQ).2
  linarith

/-! ### 2. Discrete Abel Summation and Telescoping Bounds -/

private def invLogWeight (k : ℕ) : ℝ :=
  1 / ((k : ℝ) * Real.log (k : ℝ))

private lemma half_le_log_nat {k : ℕ} (hk : 2 ≤ k) : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact hlog2.trans (Real.log_le_log (by norm_num) hkR)

private lemma invLogWeight_sub_bounds {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ invLogWeight k - invLogWeight (k + 1) ∧
    invLogWeight k - invLogWeight (k + 1) ≤ 6 / (k : ℝ) ^ 2 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1Pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hlogK : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := half_le_log_nat hk
  have hlogK1 : (1 / 2 : ℝ) ≤ Real.log ((k : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using half_le_log_nat (show 2 ≤ k + 1 by omega)
  have hlogPosK : 0 < Real.log (k : ℝ) := by linarith
  have hlogPosK1 : 0 < Real.log ((k : ℝ) + 1) := by linarith
  have hlogMono : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log hkPos (by linarith)
  have hDenMono : (k : ℝ) * Real.log (k : ℝ) ≤ ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) :=
    mul_le_mul (by linarith) hlogMono hlogPosK.le hk1Pos.le
  constructor
  · unfold invLogWeight
    push_cast
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hkPos hlogPosK) hDenMono)
  · have hLogJump : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div hk1Pos.ne' hkPos.ne']
      calc
        Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hk1Pos hkPos)
        _ = 1 / (k : ℝ) := by field_simp [hkPos.ne']; ring
    have hId : invLogWeight k - invLogWeight (k + 1) =
        1 / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ)) +
          (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) /
            (((k : ℝ) + 1) * Real.log (k : ℝ) * Real.log ((k : ℝ) + 1)) := by
      unfold invLogWeight
      push_cast
      field_simp [hkPos.ne', hk1Pos.ne', hlogPosK.ne', hlogPosK1.ne']
      ring
    rw [hId]
    have hT1 : 1 / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ)) ≤ 2 / (k : ℝ) ^ 2 := by
      have hD : (k : ℝ) ^ 2 / 2 ≤ (k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hlogK (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 1))]
      calc
        1 / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ))
            ≤ 1 / ((k : ℝ) ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) hD
        _ = 2 / (k : ℝ) ^ 2 := by field_simp [hkPos.ne']
    have hT2 : (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) /
          (((k : ℝ) + 1) * Real.log (k : ℝ) * Real.log ((k : ℝ) + 1)) ≤ 4 / (k : ℝ) ^ 2 := by
      have hD : (k : ℝ) / 4 ≤ ((k : ℝ) + 1) * Real.log (k : ℝ) * Real.log ((k : ℝ) + 1) := by
        have hLL : (1 / 4 : ℝ) ≤ Real.log (k : ℝ) * Real.log ((k : ℝ) + 1) := by nlinarith
        have hKL : ((k : ℝ) + 1) * (1 / 4 : ℝ) ≤ ((k : ℝ) + 1) * (Real.log (k : ℝ) * Real.log ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hLL hk1Pos.le
        linarith
      calc
        (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) /
            (((k : ℝ) + 1) * Real.log (k : ℝ) * Real.log ((k : ℝ) + 1))
            ≤ (1 / (k : ℝ)) / (((k : ℝ) + 1) * Real.log (k : ℝ) * Real.log ((k : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hLogJump (by positivity)
        _ ≤ (1 / (k : ℝ)) / ((k : ℝ) / 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hD
        _ = 4 / (k : ℝ) ^ 2 := by field_simp [hkPos.ne']
    calc
      1 / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ)) +
          (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) /
            (((k : ℝ) + 1) * Real.log (k : ℝ) * Real.log ((k : ℝ) + 1))
          ≤ 2 / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2 := add_le_add hT1 hT2
      _ = 6 / (k : ℝ) ^ 2 := by ring

private lemma sqrt_mul_inv_sq_le_telescope {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (k : ℝ) * (6 / (k : ℝ) ^ 2) ≤
      12 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1Eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hk1Eq]
  have hk1Pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hSk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkPos
  have hSk1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hk1Pos
  have hSk1Le : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hDiffSq : (Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1)) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) = 1 := by
    have h1 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkPos.le
    have h2 : Real.sqrt ((k : ℝ) - 1) ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt hk1Pos.le
    nlinarith
  have hDiffGe : 1 / (2 * Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1) := by
    have hSumLe : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤ 2 * Real.sqrt (k : ℝ) := by linarith
    have hPosSum : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) := by positivity
    have hEq : Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1) =
        1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) := by
      rw [eq_div_iff hPosSum.ne']
      exact hDiffSq
    rw [hEq]
    exact one_div_le_one_div_of_le hPosSum hSumLe
  have hSubGe : 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) ≤
      1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) := by
    have hEq : 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
        (Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1)) / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ)) := by
      field_simp [hSk.ne', hSk1.ne']
    rw [hEq]
    have hProdLe : Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      calc
        Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
          mul_le_mul_of_nonneg_right hSk1Le hSk.le
        _ = (k : ℝ) := Real.mul_self_sqrt hkPos.le
    calc
      1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))
          = (1 / (2 * Real.sqrt (k : ℝ))) / (k : ℝ) := by field_simp [hkPos.ne', hSk.ne']
      _ ≤ (1 / (2 * Real.sqrt (k : ℝ))) / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hProdLe
      _ ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1)) /
            (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ)) :=
          div_le_div_of_nonneg_right hDiffGe (by positivity)
  have hLHS : Real.sqrt (k : ℝ) * (6 / (k : ℝ) ^ 2) = 12 * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))) := by
    have hSq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkPos.le
    rw [mul_div_assoc', mul_one_div, div_eq_div_iff (pow_ne_zero 2 hkPos.ne') (by positivity)]
    calc
      Real.sqrt (k : ℝ) * 6 * (2 * (k : ℝ) * Real.sqrt (k : ℝ))
          = 12 * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      _ = 12 * (k : ℝ) * (k : ℝ) := by rw [hSq]
      _ = 12 * (k : ℝ) ^ 2 := by ring
  rw [hLHS]
  exact mul_le_mul_of_nonneg_left hSubGe (by norm_num)

private lemma inv_sq_le_telescope {k : ℕ} (hk : 2 ≤ k) :
    6 / (k : ℝ) ^ 2 ≤ 6 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1Eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hk1Eq]
  have hk1Pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hEq : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
    field_simp [hkPos.ne', hk1Pos.ne']; ring
  rw [hEq]
  have hLe : 1 / (k : ℝ) ^ 2 ≤ 1 / (((k : ℝ) - 1) * (k : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hLe (show (0 : ℝ) ≤ 6 by norm_num)

private lemma abel_summation_Icc (F : ℕ → ℂ) (w : ℕ → ℝ) {Q M : ℕ} (hQM : Q < M) :
    (∑ k ∈ Finset.Icc (Q + 1) M, (F k - F (k - 1)) * (w k : ℂ)) =
      F M * (w M : ℂ) - F Q * (w (Q + 1) : ℂ) +
        ∑ k ∈ Finset.Icc (Q + 1) (M - 1), F k * ((w k - w (k + 1) : ℝ) : ℂ) := by
  have hLe : Q + 1 ≤ M := hQM
  refine Nat.le_induction ?_ ?_ M hLe
  · simp
    ring
  · intro m hm ih
    have hIcc1 : Finset.Icc (Q + 1) (m + 1) = insert (m + 1) (Finset.Icc (Q + 1) m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNotMem1 : m + 1 ∉ Finset.Icc (Q + 1) m := by simp
    have hIcc2 : Finset.Icc (Q + 1) m = insert m (Finset.Icc (Q + 1) (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNotMem2 : m ∉ Finset.Icc (Q + 1) (m - 1) := by simp; omega
    rw [hIcc1, Finset.sum_insert hNotMem1, ih]
    simp only [Nat.add_sub_cancel]
    rw [hIcc2, Finset.sum_insert hNotMem2]
    push_cast
    ring

private lemma abel_mid_sum_bound {Q M : ℕ} (hQ : 2 ≤ Q) (hQM : Q < M) {A : ℝ} (hA : 0 ≤ A)
    (E : ℕ → ℂ) (hE : ∀ k ∈ Finset.Icc Q M, ‖E k‖ ≤ A * Real.sqrt (k : ℝ)) :
    ‖∑ k ∈ Finset.Icc (Q + 1) (M - 1), E k * ((invLogWeight k - invLogWeight (k + 1) : ℝ) : ℂ)‖ ≤
      12 * A / Real.sqrt (Q : ℝ) := by
  by_cases hEmpty : M - 1 < Q + 1
  · rw [Finset.Icc_eq_empty (not_le.mpr hEmpty), Finset.sum_empty, norm_zero]
    positivity
  · push Not at hEmpty
    have hTerm : ∀ k ∈ Finset.Icc (Q + 1) (M - 1),
        ‖E k * ((invLogWeight k - invLogWeight (k + 1) : ℝ) : ℂ)‖ ≤
          (12 * A) * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
      intro k hk
      have hkIcc := Finset.mem_Icc.mp hk
      have hk2 : 2 ≤ k := by omega
      have hwDiff := invLogWeight_sub_bounds hk2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwDiff.1]
      have hEk := hE k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      calc
        ‖E k‖ * (invLogWeight k - invLogWeight (k + 1))
            ≤ (A * Real.sqrt (k : ℝ)) * (6 / (k : ℝ) ^ 2) :=
              mul_le_mul hEk hwDiff.2 hwDiff.1 (by positivity)
        _ = A * (Real.sqrt (k : ℝ) * (6 / (k : ℝ) ^ 2)) := by ring
        _ ≤ A * (12 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (sqrt_mul_inv_sq_le_telescope hk2) hA
        _ = (12 * A) * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by ring
    have hTel :
        (∑ k ∈ Finset.Icc (Q + 1) (M - 1),
          (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ))) =
        1 / Real.sqrt (Q : ℝ) - 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      have hShift :
          (∑ k ∈ Finset.Icc (Q + 1) (M - 1),
            (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ))) =
          ∑ j ∈ Finset.Icc Q (M - 2),
            (1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1]
      rw [hShift]
      have hLeQM2 : Q ≤ M - 2 := by omega
      have hSub := Finset.sum_Icc_sub hLeQM2 (fun j : ℕ => -(1 / Real.sqrt (j : ℝ)))
      have hEq1 : (∑ j ∈ Finset.Icc Q (M - 2),
            (1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt ((j + 1 : ℕ) : ℝ))) =
          ∑ j ∈ Finset.Icc Q (M - 2),
            (-(1 / Real.sqrt ((j + 1 : ℕ) : ℝ)) - -(1 / Real.sqrt (j : ℝ))) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hEq1, hSub]
      have hM1 : M - 2 + 1 = M - 1 := by omega
      rw [hM1]
      ring
    calc
      ‖∑ k ∈ Finset.Icc (Q + 1) (M - 1),
          E k * ((invLogWeight k - invLogWeight (k + 1) : ℝ) : ℂ)‖
          ≤ ∑ k ∈ Finset.Icc (Q + 1) (M - 1),
              ‖E k * ((invLogWeight k - invLogWeight (k + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (Q + 1) (M - 1),
            (12 * A) * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum hTerm
      _ = (12 * A) * (1 / Real.sqrt (Q : ℝ) - 1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, hTel]
      _ ≤ (12 * A) * (1 / Real.sqrt (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = 12 * A / Real.sqrt (Q : ℝ) := by ring

private lemma abel_sqrt_error_bound {Q M : ℕ} (hQ : 2 ≤ Q) (hQM : Q < M) {A : ℝ} (hA : 0 ≤ A)
    (E : ℕ → ℂ) (hE : ∀ k ∈ Finset.Icc Q M, ‖E k‖ ≤ A * Real.sqrt (k : ℝ)) :
    ‖∑ k ∈ Finset.Icc (Q + 1) M, (E k - E (k - 1)) * (invLogWeight k : ℂ)‖ ≤
      16 * A / Real.sqrt (Q : ℝ) := by
  rw [abel_summation_Icc E invLogWeight hQM]
  have hQPos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hSQ : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQPos
  have hSM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMPos
  have hSQLeSM : Real.sqrt (Q : ℝ) ≤ Real.sqrt (M : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hQM.le)
  have hLogM : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := half_le_log_nat (by omega)
  have hLogQ1 : (1 / 2 : ℝ) ≤ Real.log ((Q + 1 : ℕ) : ℝ) := half_le_log_nat (by omega)
  have hBoundM : ‖E M * (invLogWeight M : ℂ)‖ ≤ 2 * A / Real.sqrt (Q : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hwPos : 0 ≤ invLogWeight M := by unfold invLogWeight; positivity
    rw [abs_of_nonneg hwPos]
    have hEM := hE M (Finset.mem_Icc.mpr ⟨hQM.le, le_rfl⟩)
    calc
      ‖E M‖ * invLogWeight M ≤ (A * Real.sqrt (M : ℝ)) * invLogWeight M :=
        mul_le_mul_of_nonneg_right hEM hwPos
      _ ≤ (A * Real.sqrt (M : ℝ)) * (2 / (M : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold invLogWeight
        have h1 : (M : ℝ) / 2 ≤ (M : ℝ) * Real.log (M : ℝ) := by nlinarith only [hMPos, hLogM]
        calc
          1 / ((M : ℝ) * Real.log (M : ℝ)) ≤ 1 / ((M : ℝ) / 2) :=
            one_div_le_one_div_of_le (by positivity) h1
          _ = 2 / (M : ℝ) := by field_simp [hMPos.ne']
      _ = 2 * A / Real.sqrt (M : ℝ) := by
        rw [mul_div_assoc', div_eq_div_iff hMPos.ne' hSM.ne']
        calc
          A * Real.sqrt (M : ℝ) * 2 * Real.sqrt (M : ℝ)
              = 2 * A * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
          _ = 2 * A * (M : ℝ) := by rw [Real.mul_self_sqrt hMPos.le]
      _ ≤ 2 * A / Real.sqrt (Q : ℝ) := div_le_div_of_nonneg_left (by positivity) hSQ hSQLeSM
  have hBoundQ : ‖E Q * (invLogWeight (Q + 1) : ℂ)‖ ≤ 2 * A / Real.sqrt (Q : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hwPos : 0 ≤ invLogWeight (Q + 1) := by unfold invLogWeight; positivity
    rw [abs_of_nonneg hwPos]
    have hEQ := hE Q (Finset.mem_Icc.mpr ⟨le_rfl, hQM.le⟩)
    have hQ1GeQ : (Q : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ Q
    calc
      ‖E Q‖ * invLogWeight (Q + 1) ≤ (A * Real.sqrt (Q : ℝ)) * invLogWeight (Q + 1) :=
        mul_le_mul_of_nonneg_right hEQ hwPos
      _ ≤ (A * Real.sqrt (Q : ℝ)) * (2 / (Q : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold invLogWeight
        have h1 : (Q : ℝ) / 2 ≤ ((Q + 1 : ℕ) : ℝ) * Real.log ((Q + 1 : ℕ) : ℝ) := by
          nlinarith only [hQPos, hQ1GeQ, hLogQ1]
        calc
          1 / (((Q + 1 : ℕ) : ℝ) * Real.log ((Q + 1 : ℕ) : ℝ)) ≤ 1 / ((Q : ℝ) / 2) :=
            one_div_le_one_div_of_le (by positivity) h1
          _ = 2 / (Q : ℝ) := by field_simp [hQPos.ne']
      _ = 2 * A / Real.sqrt (Q : ℝ) := by
        rw [mul_div_assoc', div_eq_div_iff hQPos.ne' hSQ.ne']
        calc
          A * Real.sqrt (Q : ℝ) * 2 * Real.sqrt (Q : ℝ)
              = 2 * A * (Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ)) := by ring
          _ = 2 * A * (Q : ℝ) := by rw [Real.mul_self_sqrt hQPos.le]
  have hBoundMid := abel_mid_sum_bound hQ hQM hA E hE
  calc
    ‖E M * (invLogWeight M : ℂ) - E Q * (invLogWeight (Q + 1) : ℂ) +
        ∑ k ∈ Finset.Icc (Q + 1) (M - 1), E k * ((invLogWeight k - invLogWeight (k + 1) : ℝ) : ℂ)‖
        ≤ ‖E M * (invLogWeight M : ℂ) - E Q * (invLogWeight (Q + 1) : ℂ)‖ +
            ‖∑ k ∈ Finset.Icc (Q + 1) (M - 1),
              E k * ((invLogWeight k - invLogWeight (k + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖E M * (invLogWeight M : ℂ)‖ + ‖E Q * (invLogWeight (Q + 1) : ℂ)‖) +
          ‖∑ k ∈ Finset.Icc (Q + 1) (M - 1),
            E k * ((invLogWeight k - invLogWeight (k + 1) : ℝ) : ℂ)‖ := by
        exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (2 * A / Real.sqrt (Q : ℝ) + 2 * A / Real.sqrt (Q : ℝ)) + 12 * A / Real.sqrt (Q : ℝ) := by
        exact add_le_add (add_le_add hBoundM hBoundQ) hBoundMid
    _ = 16 * A / Real.sqrt (Q : ℝ) := by ring

/-! ### 3. Principal Main-Term Oscillatory Integral Bound -/

private lemma principal_step_eq_integral {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    ((k : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I) -
      (((k - 1 : ℕ) : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I) =
    ∫ u : ℝ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) := by
  let s : ℂ := (1 : ℂ) - (t : ℂ) * I
  have hsNe : s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [s] at hre
  have hk1Le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hk1Pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hF : ∀ u ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ),
      HasDerivAt (fun x : ℝ => Complex.exp (s * (Real.log x : ℂ)) / s)
        (Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ))) u := by
    intro u hu
    rw [Set.uIcc_of_le hk1Le] at hu
    have huPos : 0 < u := hk1Pos.trans_le hu.1
    have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr huPos.ne'
    have hLog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      (Real.hasDerivAt_log huPos.ne').ofReal_comp
    have hExp := (hLog.const_mul s).cexp
    have hDiv := hExp.div_const s
    have hEqVal : Complex.exp (s * (Real.log u : ℂ)) * (s * ((u⁻¹ : ℝ) : ℂ)) / s =
        Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) := by
      have hSplit : Complex.exp (s * (Real.log u : ℂ)) =
          (u : ℂ) * Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) := by
        rw [show s * (Real.log u : ℂ) = (Real.log u : ℂ) + (-I * (t : ℂ) * (Real.log u : ℂ)) by
              dsimp [s]; ring,
          Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log huPos]
      rw [hSplit]
      push_cast
      field_simp [hsNe, huC]
    rwa [hEqVal] at hDiv
  have hCont : ContinuousOn (fun u : ℝ => Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)))
      (Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
    rw [Set.uIcc_of_le hk1Le]
    have hLogCont : ContinuousOn Real.log (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      Real.continuousOn_log.mono fun u hu => (hk1Pos.trans_le hu.1).ne'
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hLogCont))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hCont.intervalIntegrable
  have hCpow (n : ℕ) (hn : 0 < n) :
      ((n : ℂ) ^ s) = Complex.exp (s * (Real.log (n : ℝ) : ℂ)) := by
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (by positivity), mul_comm]
  change ((k : ℂ) ^ s) / s - (((k - 1 : ℕ) : ℂ) ^ s) / s = _
  rw [hCpow k (by omega), hCpow (k - 1) (by omega), ← hFTC]

private lemma oscillatory_integral_ibp_bound {Q M : ℕ} (hQ : 2 ≤ Q) (hQM : Q < M)
    {t : ℝ} (ht : t ≠ 0) :
    ‖∫ u : ℝ in (Q : ℝ)..(M : ℝ),
        Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) / (((u : ℝ) * Real.log u : ℝ) : ℂ)‖ ≤
      2 / (|t| * Real.log (Q : ℝ)) := by
  have hQMLe : (Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hQM.le
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQPos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hLogQPos : 0 < Real.log (Q : ℝ) := by linarith [half_le_log_nat hQ]
  have hLogMPos : 0 < Real.log (M : ℝ) := by linarith [half_le_log_nat (show 2 ≤ M by omega)]
  have htAbs : 0 < |t| := abs_pos.mpr ht
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  let G : ℝ → ℂ := fun u =>
    Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) / (-I * (t : ℂ) * (Real.log u : ℂ))
  let R : ℝ → ℂ := fun u =>
    Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) /
      (-I * (t : ℂ) * ((u : ℂ) * (Real.log u : ℂ) ^ 2))
  let F : ℝ → ℂ := fun u =>
    Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) / (((u : ℝ) * Real.log u : ℝ) : ℂ)
  have hLogPosOn : ∀ u ∈ Set.Icc (Q : ℝ) (M : ℝ), 0 < Real.log u := fun u hu =>
    hLogQPos.trans_le (Real.log_le_log hQPos hu.1)
  have hGDeriv : ∀ u ∈ Set.uIcc (Q : ℝ) (M : ℝ), HasDerivAt G (F u - R u) u := by
    intro u hu
    rw [Set.uIcc_of_le hQMLe] at hu
    have huPos : 0 < u := hQPos.trans_le hu.1
    have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr huPos.ne'
    have hLogPos : 0 < Real.log u := hLogPosOn u hu
    have hLogC : (Real.log u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hLogPos.ne'
    have hDenNe : -I * (t : ℂ) * (Real.log u : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) htC) hLogC
    have hLogD : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      (Real.hasDerivAt_log huPos.ne').ofReal_comp
    have hArgD : HasDerivAt (fun x : ℝ => -I * (t : ℂ) * (Real.log x : ℂ))
        (-I * (t : ℂ) * ((u⁻¹ : ℝ) : ℂ)) u := hLogD.const_mul (-I * (t : ℂ))
    have hExpD := hArgD.cexp
    have hDiv := hExpD.div hArgD hDenNe
    have hEqVal :
        (Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) * (-I * (t : ℂ) * ((u⁻¹ : ℝ) : ℂ)) *
          (-I * (t : ℂ) * (Real.log u : ℂ)) -
          Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) * (-I * (t : ℂ) * ((u⁻¹ : ℝ) : ℂ))) /
          (-I * (t : ℂ) * (Real.log u : ℂ)) ^ 2 = F u - R u := by
      dsimp only [F, R]
      push_cast
      field_simp [huC, hLogC, htC, Complex.I_ne_zero, hDenNe]
    rwa [hEqVal] at hDiv
  have hLogCont : ContinuousOn Real.log (Set.Icc (Q : ℝ) (M : ℝ)) :=
    Real.continuousOn_log.mono fun u hu => (hQPos.trans_le hu.1).ne'
  have hExpCont : ContinuousOn (fun u : ℝ => Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)))
      (Set.Icc (Q : ℝ) (M : ℝ)) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hLogCont))
  have hFCont : ContinuousOn F (Set.uIcc (Q : ℝ) (M : ℝ)) := by
    rw [Set.uIcc_of_le hQMLe]
    refine hExpCont.div (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul hLogCont)) ?_
    intro u hu
    exact ofReal_ne_zero.mpr (mul_ne_zero (hQPos.trans_le hu.1).ne' (hLogPosOn u hu).ne')
  have hRCont : ContinuousOn R (Set.uIcc (Q : ℝ) (M : ℝ)) := by
    rw [Set.uIcc_of_le hQMLe]
    refine hExpCont.div (continuousOn_const.mul
      ((Complex.continuous_ofReal.comp_continuousOn continuousOn_id).mul
        ((Complex.continuous_ofReal.comp_continuousOn hLogCont).pow 2))) ?_
    intro u hu
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) htC)
      (mul_ne_zero (ofReal_ne_zero.mpr (hQPos.trans_le hu.1).ne')
        (pow_ne_zero 2 (ofReal_ne_zero.mpr (hLogPosOn u hu).ne')))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hGDeriv
    (hFCont.sub hRCont).intervalIntegrable
  have hIntF : (∫ u : ℝ in (Q : ℝ)..(M : ℝ), F u) =
      (G (M : ℝ) - G (Q : ℝ)) + ∫ u : ℝ in (Q : ℝ)..(M : ℝ), R u := by
    have hSubInt := intervalIntegral.integral_sub (μ := volume)
      (hFCont.intervalIntegrable (μ := volume)) (hRCont.intervalIntegrable (μ := volume))
    rw [hSubInt] at hFTC
    linear_combination hFTC
  have hNormG (N : ℕ) (hN : 2 ≤ N) : ‖G (N : ℝ)‖ = 1 / (|t| * Real.log (N : ℝ)) := by
    have hLogPos : 0 < Real.log (N : ℝ) := by linarith [half_le_log_nat hN]
    dsimp only [G]
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hLogPos]
    rw [show -I * (t : ℂ) * (Real.log (N : ℝ) : ℂ) =
      ((-(t * Real.log (N : ℝ)) : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  have hNormRInt : ‖∫ u : ℝ in (Q : ℝ)..(M : ℝ), R u‖ ≤
      1 / (|t| * Real.log (Q : ℝ)) - 1 / (|t| * Real.log (M : ℝ)) := by
    let rBound : ℝ → ℝ := fun u => 1 / (|t| * u * Real.log u ^ 2)
    have hRLe : ∀ u ∈ Set.Ioc (Q : ℝ) (M : ℝ), ‖R u‖ ≤ rBound u := by
      intro u hu
      have huPos : 0 < u := hQPos.trans hu.1
      have hLogPos : 0 < Real.log u := hLogPosOn u ⟨hu.1.le, hu.2⟩
      dsimp only [R, rBound]
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos huPos, abs_of_pos hLogPos]
      rw [show -I * (t : ℂ) * (Real.log u : ℂ) = ((-(t * Real.log u) : ℝ) : ℂ) * I by
        push_cast; ring]
      rw [Complex.norm_exp_ofReal_mul_I]
      exact le_of_eq (by ring)
    have hRBoundCont : ContinuousOn rBound (Set.uIcc (Q : ℝ) (M : ℝ)) := by
      rw [Set.uIcc_of_le hQMLe]
      refine continuousOn_const.div ((continuousOn_const.mul continuousOn_id).mul (hLogCont.pow 2)) ?_
      intro u hu
      exact mul_ne_zero (mul_ne_zero htAbs.ne' (hQPos.trans_le hu.1).ne')
        (pow_ne_zero 2 (hLogPosOn u hu).ne')
    have hAntiDeriv : ∀ u ∈ Set.uIcc (Q : ℝ) (M : ℝ),
        HasDerivAt (fun x : ℝ => -(1 / (|t| * Real.log x))) (rBound u) u := by
      intro u hu
      rw [Set.uIcc_of_le hQMLe] at hu
      have huPos : 0 < u := hQPos.trans_le hu.1
      have hLogPos : 0 < Real.log u := hLogPosOn u hu
      have h1 : HasDerivAt (fun x : ℝ => |t| * Real.log x) (|t| * u⁻¹) u :=
        (Real.hasDerivAt_log huPos.ne').const_mul |t|
      have h2 := h1.inv (mul_ne_zero htAbs.ne' hLogPos.ne')
      have h3 := h2.neg
      have hFunEq : (fun x : ℝ => -(1 / (|t| * Real.log x))) = fun x : ℝ => -(|t| * Real.log x)⁻¹ := by
        ext x; simp [one_div]
      rw [hFunEq]
      have hValEq : -(-(|t| * u⁻¹) / (|t| * Real.log u) ^ 2) = rBound u := by
        dsimp only [rBound]
        field_simp [htAbs.ne', huPos.ne', hLogPos.ne']
      rwa [hValEq] at h3
    have hEval := intervalIntegral.integral_eq_sub_of_hasDerivAt hAntiDeriv hRBoundCont.intervalIntegrable
    calc
      ‖∫ u : ℝ in (Q : ℝ)..(M : ℝ), R u‖
          ≤ ∫ u : ℝ in (Q : ℝ)..(M : ℝ), rBound u :=
            intervalIntegral.norm_integral_le_of_norm_le hQMLe (ae_of_all _ hRLe) hRBoundCont.intervalIntegrable
      _ = -(1 / (|t| * Real.log (M : ℝ))) - -(1 / (|t| * Real.log (Q : ℝ))) := hEval
      _ = 1 / (|t| * Real.log (Q : ℝ)) - 1 / (|t| * Real.log (M : ℝ)) := by ring
  change ‖∫ u : ℝ in (Q : ℝ)..(M : ℝ), F u‖ ≤ _
  rw [hIntF]
  calc
    ‖(G (M : ℝ) - G (Q : ℝ)) + ∫ u : ℝ in (Q : ℝ)..(M : ℝ), R u‖
        ≤ ‖G (M : ℝ) - G (Q : ℝ)‖ + ‖∫ u : ℝ in (Q : ℝ)..(M : ℝ), R u‖ := norm_add_le _ _
    _ ≤ (‖G (M : ℝ)‖ + ‖G (Q : ℝ)‖) + ‖∫ u : ℝ in (Q : ℝ)..(M : ℝ), R u‖ := by
        exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (1 / (|t| * Real.log (M : ℝ)) + 1 / (|t| * Real.log (Q : ℝ))) +
          (1 / (|t| * Real.log (Q : ℝ)) - 1 / (|t| * Real.log (M : ℝ))) := by
        rw [hNormG M (by omega), hNormG Q hQ]
        exact add_le_add le_rfl hNormRInt
    _ = 2 / (|t| * Real.log (Q : ℝ)) := by ring

private lemma main_term_oscillatory_bound {Q M : ℕ} (hQ : 3 ≤ Q) (hQM : Q < M)
    {t : ℝ} (ht : t ≠ 0) :
    ‖∑ k ∈ Finset.Icc (Q + 1) M,
        (((k : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I) -
          (((k - 1 : ℕ) : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I)) *
          (invLogWeight k : ℂ)‖ ≤
      6 / ((Q : ℝ) - 1) + 2 / (|t| * Real.log (Q : ℝ)) := by
  let F : ℝ → ℂ := fun u =>
    Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) / (((u : ℝ) * Real.log u : ℝ) : ℂ)
  have hQPos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hLogQPos : 0 < Real.log (Q : ℝ) := by linarith [half_le_log_nat (show 2 ≤ Q by omega)]
  have hFInt : ∀ k ∈ Finset.Icc (Q + 1) M,
      IntervalIntegrable F volume ((k - 1 : ℕ) : ℝ) (k : ℝ) := by
    intro k hk
    have hkIcc := Finset.mem_Icc.mp hk
    have hk1Le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hk1Pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hLogK1Pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) := by
      linarith [half_le_log_nat (show 2 ≤ k - 1 by omega)]
    have hCont : ContinuousOn F (Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
      rw [Set.uIcc_of_le hk1Le]
      have hLogC : ContinuousOn Real.log (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
        Real.continuousOn_log.mono fun u hu => (hk1Pos.trans_le hu.1).ne'
      have hExpC : ContinuousOn (fun u : ℝ => Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)))
          (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
        Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hLogC))
      refine hExpC.div (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul hLogC)) ?_
      intro u hu
      exact ofReal_ne_zero.mpr (mul_ne_zero (hk1Pos.trans_le hu.1).ne'
        (hLogK1Pos.trans_le (Real.log_le_log hk1Pos hu.1)).ne')
    exact hCont.intervalIntegrable
  have hSumInt :
      (∑ k ∈ Finset.Icc (Q + 1) M, ∫ u : ℝ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), F u) =
        ∫ u : ℝ in (Q : ℝ)..(M : ℝ), F u := by
    have hShift :
        (∑ k ∈ Finset.Icc (Q + 1) M, ∫ u : ℝ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), F u) =
        ∑ i ∈ Finset.range (M - Q), ∫ u : ℝ in ((Q + i : ℕ) : ℝ)..((Q + (i + 1) : ℕ) : ℝ), F u := by
      refine Finset.sum_bij (fun k _ => k - (Q + 1)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro i hi; refine ⟨Q + 1 + i, ?_, by omega⟩
        simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have h1 : Q + (k - (Q + 1)) = k - 1 := by omega
        have h2 : Q + (k - (Q + 1) + 1) = k := by omega
        rw [h2, h1]
    rw [hShift]
    have hAdj := intervalIntegral.sum_integral_adjacent_intervals
      (f := F) (a := fun i : ℕ => ((Q + i : ℕ) : ℝ)) (n := M - Q)
      (fun i hi => by
        have hMem : Q + (i + 1) ∈ Finset.Icc (Q + 1) M := by
          simp only [Finset.mem_Icc]; omega
        have hSub : Q + (i + 1) - 1 = Q + i := by omega
        simpa only [hSub] using hFInt (Q + (i + 1)) hMem)
    have hEnd : Q + (M - Q) = M := by omega
    simpa only [add_zero, hEnd] using hAdj
  have hStepDiff : ∀ k ∈ Finset.Icc (Q + 1) M,
      ‖(((k : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I) -
          (((k - 1 : ℕ) : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I)) *
          (invLogWeight k : ℂ) -
        ∫ u : ℝ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), F u‖ ≤
      6 / ((k - 1 : ℕ) : ℝ) ^ 2 := by
    intro k hk
    have hkIcc := Finset.mem_Icc.mp hk
    have hk2 : 2 ≤ k := by omega
    have hk1_2 : 2 ≤ k - 1 := by omega
    have hk1Le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hk1Pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hLogK1Pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) := by linarith [half_le_log_nat hk1_2]
    rw [principal_step_eq_integral hk2 t, ← intervalIntegral.integral_mul_const]
    have hExpInt : IntervalIntegrable
        (fun u : ℝ => Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) * (invLogWeight k : ℂ))
        volume ((k - 1 : ℕ) : ℝ) (k : ℝ) := by
      have hCont : ContinuousOn
          (fun u : ℝ => Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) * (invLogWeight k : ℂ))
          (Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
        rw [Set.uIcc_of_le hk1Le]
        have hLogC : ContinuousOn Real.log (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
          Real.continuousOn_log.mono fun u hu => (hk1Pos.trans_le hu.1).ne'
        exact (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hLogC))).mul
          continuousOn_const
      exact hCont.intervalIntegrable
    rw [← intervalIntegral.integral_sub hExpInt (hFInt k hk)]
    have hPt : ∀ u ∈ Set.uIoc ((k - 1 : ℕ) : ℝ) (k : ℝ),
        ‖Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) * (invLogWeight k : ℂ) - F u‖ ≤
          6 / ((k - 1 : ℕ) : ℝ) ^ 2 := by
      intro u hu
      rw [Set.uIoc_of_le hk1Le] at hu
      have huPos : 0 < u := hk1Pos.trans hu.1
      have hLogU : 0 < Real.log u := hLogK1Pos.trans_le (Real.log_le_log hk1Pos hu.1.le)
      have hFactor :
          Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) * (invLogWeight k : ℂ) - F u =
          Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ)) *
            ((invLogWeight k - 1 / (u * Real.log u) : ℝ) : ℂ) := by
        dsimp only [F]; push_cast; ring
      rw [hFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hExp1 : ‖Complex.exp (-I * (t : ℂ) * (Real.log u : ℂ))‖ = 1 := by
        rw [show -I * (t : ℂ) * (Real.log u : ℂ) = ((-(t * Real.log u) : ℝ) : ℂ) * I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hExp1, one_mul]
      have hMono1 : invLogWeight k ≤ 1 / (u * Real.log u) := by
        unfold invLogWeight
        exact one_div_le_one_div_of_le (mul_pos huPos hLogU)
          (mul_le_mul hu.2 (Real.log_le_log huPos hu.2) hLogU.le (by positivity))
      have hMono2 : 1 / (u * Real.log u) ≤ invLogWeight (k - 1) := by
        unfold invLogWeight
        exact one_div_le_one_div_of_le (mul_pos hk1Pos hLogK1Pos)
          (mul_le_mul hu.1.le (Real.log_le_log hk1Pos hu.1.le) hLogK1Pos.le huPos.le)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hMono1)]
      have hDiffLe := (invLogWeight_sub_bounds hk1_2).2
      have hk1Succ : k - 1 + 1 = k := by omega
      rw [hk1Succ] at hDiffLe
      linarith
    have hLen : |(k : ℝ) - ((k - 1 : ℕ) : ℝ)| = 1 := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; norm_num
    simpa only [hLen, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hPt
  have hDiffSum :
      ‖(∑ k ∈ Finset.Icc (Q + 1) M,
          (((k : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I) -
            (((k - 1 : ℕ) : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I)) *
            (invLogWeight k : ℂ)) -
        ∫ u : ℝ in (Q : ℝ)..(M : ℝ), F u‖ ≤ 6 / ((Q : ℝ) - 1) := by
    rw [← hSumInt, ← Finset.sum_sub_distrib]
    have hTel :
        (∑ k ∈ Finset.Icc (Q + 1) M, (6 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2) ≤ 6 / ((Q : ℝ) - 1) := by
      have hShift :
          (∑ k ∈ Finset.Icc (Q + 1) M, (6 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2) =
          ∑ j ∈ Finset.Icc Q (M - 1), (6 : ℝ) / (j : ℝ) ^ 2 := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro k _; rfl
      rw [hShift]
      have hLe : Q ≤ M - 1 := by omega
      have hTelSum :
          (∑ j ∈ Finset.Icc Q (M - 1), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ))) =
            1 / ((Q - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) := by
        have hShift2 :
            (∑ j ∈ Finset.Icc Q (M - 1), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ))) =
            ∑ i ∈ Finset.Icc (Q - 1) (M - 2), (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
          · intro i hi; refine ⟨i + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            have : j - 1 + 1 = j := by omega
            rw [this]
        rw [hShift2]
        have hSub := Finset.sum_Icc_sub (show Q - 1 ≤ M - 2 by omega) (fun i : ℕ => -(1 / (i : ℝ)))
        have hEq1 : (∑ i ∈ Finset.Icc (Q - 1) (M - 2), (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ))) =
            ∑ i ∈ Finset.Icc (Q - 1) (M - 2), (-(1 / ((i + 1 : ℕ) : ℝ)) - -(1 / (i : ℝ))) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hEq1, hSub]
        have hM1 : M - 2 + 1 = M - 1 := by omega
        rw [hM1]
        ring
      have hQ1Eq : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      calc
        (∑ j ∈ Finset.Icc Q (M - 1), (6 : ℝ) / (j : ℝ) ^ 2)
            ≤ ∑ j ∈ Finset.Icc Q (M - 1), 6 * (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) :=
              Finset.sum_le_sum fun j hj => inv_sq_le_telescope (by have := (Finset.mem_Icc.mp hj).1; omega)
        _ = 6 * (1 / ((Q - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum, hTelSum]
        _ ≤ 6 * (1 / ((Q - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
        _ = 6 / ((Q : ℝ) - 1) := by rw [hQ1Eq]; ring
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hStepDiff)).trans hTel
  have hIBP := oscillatory_integral_ibp_bound (show 2 ≤ Q by omega) hQM ht
  calc
    ‖∑ k ∈ Finset.Icc (Q + 1) M, _‖
        = ‖((∑ k ∈ Finset.Icc (Q + 1) M, _) - ∫ u : ℝ in (Q : ℝ)..(M : ℝ), F u) +
            ∫ u : ℝ in (Q : ℝ)..(M : ℝ), F u‖ := by rw [sub_add_cancel]
    _ ≤ ‖(∑ k ∈ Finset.Icc (Q + 1) M, _) - ∫ u : ℝ in (Q : ℝ)..(M : ℝ), F u‖ +
          ‖∫ u : ℝ in (Q : ℝ)..(M : ℝ), F u‖ := norm_add_le _ _
    _ ≤ 6 / ((Q : ℝ) - 1) + 2 / (|t| * Real.log (Q : ℝ)) := add_le_add hDiffSum hIBP

/-! ### 4. Prime-Reciprocal Abel Identity and Main Proof of `PretDistConstRootHyp` -/

private lemma prime_inv_sum_eq_abel_diff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {Q M : ℕ} (hQ : 2 ≤ Q) (_hQM : Q < M) :
    (∑ p ∈ (Finset.Icc (Q + 1) M).filter Nat.Prime,
        star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) / (p : ℂ)) =
      ∑ k ∈ Finset.Icc (Q + 1) M,
        ((∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * star (χ (p : ZMod q)) *
              Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))) -
          (∑ p ∈ (Finset.Icc 2 (k - 1)).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * star (χ (p : ZMod q)) *
              Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)))) *
          (invLogWeight k : ℂ) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkIcc := Finset.mem_Icc.mp hk
  have hk2 : 2 ≤ k := by omega
  have hLogNe : (Real.log (k : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by linarith [half_le_log_nat hk2])
  have hDiff :
      (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * star (χ (p : ZMod q)) *
            Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))) -
        (∑ p ∈ (Finset.Icc 2 (k - 1)).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * star (χ (p : ZMod q)) *
            Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))) =
      if k.Prime then
        (Real.log (k : ℝ) : ℂ) * star (χ (k : ZMod q)) *
          Complex.exp (-I * (t : ℂ) * (Real.log (k : ℝ) : ℂ))
      else 0 := by
    have hIcc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNotMem : k ∉ Finset.Icc 2 (k - 1) := by simp; omega
    rw [hIcc, Finset.filter_insert]
    split_ifs with hkp
    · rw [Finset.sum_insert (fun h => hNotMem (Finset.mem_filter.mp h).1), add_sub_cancel_right]
    · rw [sub_self]
  rw [hDiff]
  split_ifs with hkp
  · rw [invLogWeight, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp [hLogNe, hkC]
  · simp

private lemma pretDist_term_nonneg_l2 {q : ℕ} (χ : DirichletCharacter ℂ q) {f : ℕ → ℂ} {p : ℕ}
    (hf : ‖f p‖ ≤ 1) (t : ℝ) :
    0 ≤ (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
      (p : ℝ) := by
  have hExp : ‖Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ = 1 := by
    rw [show -I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) = ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hNorm : ‖f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_star, hExp, mul_one]
    exact (mul_le_mul hf (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hRe : (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re ≤ 1 :=
    (Complex.re_le_norm _).trans hNorm
  exact div_nonneg (by linarith) (Nat.cast_nonneg p)

private lemma exp_ge_cube_div_27 {z : ℝ} (hz : 0 ≤ z) : (z / 3) ^ 3 ≤ Real.exp z := by
  have h1 : z / 3 ≤ Real.exp (z / 3) :=
    (by linarith : z / 3 ≤ z / 3 + 1).trans (Real.add_one_le_exp (z / 3))
  have h3 := pow_le_pow_left₀ (by positivity) h1 3
  rw [← Real.exp_nat_mul] at h3
  simpa only [show (3 : ℕ) * (z / 3) = z by push_cast; ring] using h3

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h1 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    exact h3
  simpa [Real.log_exp] using Real.log_le_log (by norm_num) h1

private lemma log_factor_le_seven_log {X : ℝ} (hX6 : (6 : ℝ) ≤ X) {q k : ℕ}
    (hq1 : 1 ≤ q) (hqLe : (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ))
    {t : ℝ} (htLe : |t| ≤ X ^ 2) (hkPos : 0 < k) (hkLeX : (k : ℝ) ≤ X) :
    Real.log (2 * (q : ℝ) * (2 + |t|) * (k : ℝ)) ≤ 7 * Real.log X := by
  have hXPos : 0 < X := by linarith
  have hqLe2X2 : (q : ℝ) ≤ 2 * X ^ 2 := by
    have hLog2X2Ge1 : (1 : ℝ) ≤ Real.log (2 * X ^ 2) := by
      have h1 : Real.exp 1 ≤ 2 * X ^ 2 := by
        have := Real.exp_one_lt_d9
        nlinarith only [this, hX6]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    calc
      (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) := hqLe
      _ ≤ Real.log (2 * X ^ 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hLog2X2Ge1 (by norm_num)
      _ = Real.log (2 * X ^ 2) := Real.rpow_one _
      _ ≤ 2 * X ^ 2 := Real.log_le_self (by positivity)
  have hArgLe : 2 * (q : ℝ) * (2 + |t|) * (k : ℝ) ≤ X ^ 7 := by
    have h2t : 2 + |t| ≤ 3 * X ^ 2 := by nlinarith only [htLe, hX6]
    have h1 : 2 * (q : ℝ) * (2 + |t|) ≤ 2 * (2 * X ^ 2) * (3 * X ^ 2) :=
      mul_le_mul (by linarith only [hqLe2X2]) h2t (by positivity) (by positivity)
    have hProd : 2 * (q : ℝ) * (2 + |t|) * (k : ℝ) ≤ 2 * (2 * X ^ 2) * (3 * X ^ 2) * X :=
      mul_le_mul h1 hkLeX (by positivity) (by positivity)
    have hX2 : (12 : ℝ) ≤ X ^ 2 := by nlinarith only [hX6]
    have h12 : (12 : ℝ) * X ^ 5 ≤ X ^ 7 := by
      have := mul_le_mul_of_nonneg_right hX2 (pow_nonneg hXPos.le 5)
      linarith
    linarith only [hProd, h12]
  have hPos : 0 < 2 * (q : ℝ) * (2 + |t|) * (k : ℝ) := by
    have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hkRPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
    positivity
  calc
    Real.log (2 * (q : ℝ) * (2 + |t|) * (k : ℝ)) ≤ Real.log (X ^ 7) :=
      Real.log_le_log hPos hArgLe
    _ = 7 * Real.log X := by rw [Real.log_pow]; push_cast; ring

private lemma pretDist_case1_small {M_mm C_m : ℝ}
    (hMert : ∀ N : ℕ, 3 ≤ N →
      Real.log (Real.log (N : ℝ)) + M_mm - C_m ≤
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (N : ℝ)) + M_mm + C_m)
    {ζ : ℂ} (hNormζ : ‖ζ‖ = 1) (hδPos : 0 < 1 - ζ.re) (hδLe2 : 1 - ζ.re ≤ 2)
    {X : ℝ} (hX6 : (6 : ℝ) ≤ X) (hL256 : (256 : ℝ) ≤ Real.log X)
    (hLδ : (2 / (1 - ζ.re)) ^ 4 ≤ Real.log X)
    (hLL1 : 4 * (1 + |M_mm| + C_m) ≤ Real.log (Real.log X))
    {f : ℕ → ℂ} (hfNorm : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (hfPrime : ∀ p : ℕ, p.Prime → f p = ζ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ1 : χ = 1)
    {t : ℝ} (htSmall : |t| ≤ Real.log X ^ (-(3 / 4 : ℝ))) :
    ((1 - ζ.re) / 8) * Real.log (Real.log X) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
        (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
          (p : ℝ) := by
  let δ : ℝ := 1 - ζ.re
  let L : ℝ := Real.log X
  let LL : ℝ := Real.log L
  let M : ℕ := ⌊X / 2⌋₊
  let Q₁ : ℕ := ⌊Real.exp (L ^ (1 / 2 : ℝ))⌋₊
  have hLPos : 0 < L := by linarith
  have hXPos : 0 < X := by linarith
  have hMGeX4 : X / 4 ≤ (M : ℝ) := by
    have hX2 : (10 : ℝ) ≤ X / 2 := by
      have h1 := Real.add_one_le_exp L
      rw [Real.exp_log hXPos] at h1
      linarith
    have hLt := Nat.lt_floor_add_one (X / 2)
    change X / 2 < (M : ℝ) + 1 at hLt
    linarith
  have hSqrtL : (16 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hLPos.le).mpr (by norm_num; linarith)
  have hSqrtLLe : L ^ (1 / 2 : ℝ) ≤ L / 4 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hL256]⟩
  have hExpQ1Ge : (17 : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (L ^ (1 / 2 : ℝ))]
  have hQ1Ge3 : 3 ≤ Q₁ := Nat.le_floor (by linarith)
  have hQ1LeM : Q₁ ≤ M := by
    have hExpLeX4 : Real.exp (L ^ (1 / 2 : ℝ)) ≤ X / 4 := by
      have hLog4 := log_four_le_two
      have h1 : Real.exp (L ^ (1 / 2 : ℝ)) ≤ Real.exp (L - Real.log 4) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_sub, Real.exp_log hXPos, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h1
      exact h1
    have hFloor : (Q₁ : ℝ) ≤ (M : ℝ) :=
      (Nat.floor_le (Real.exp_pos _).le).trans (hExpLeX4.trans hMGeX4)
    exact_mod_cast hFloor
  have hSub : (Finset.Icc 2 Q₁).filter Nat.Prime ⊆ (Finset.Icc 2 M).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hQ1LeM⟩, hP⟩
  have hTermLower : ∀ p ∈ (Finset.Icc 2 Q₁).filter Nat.Prime,
      (δ / 2) * (1 / (p : ℝ)) ≤
        (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
          (p : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hP⟩
    rw [hfPrime p hP]
    have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP.pos
    have hNum : δ / 2 ≤ 1 - (ζ * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re := by
      by_cases hu : IsUnit (p : ZMod q)
      · have hχp : χ (p : ZMod q) = 1 := by rw [hχ1]; exact MulChar.one_apply hu
        rw [hχp, star_one, mul_one]
        have hpLeQ1 : (p : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ)) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2).trans (Nat.floor_le (Real.exp_pos _).le)
        have hLogpLe : Real.log (p : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
          have := Real.log_le_log hpPos hpLeQ1
          simpa [Real.log_exp] using this
        have hLogpNN : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hP.one_le)
        have hPhaseSmall : |t * Real.log (p : ℝ)| ≤ δ / 2 := by
          rw [abs_mul, abs_of_nonneg hLogpNN]
          have hLNeg : L ^ (-(1 / 4 : ℝ)) ≤ δ / 2 := by
            have hPos2δ : 0 < 2 / δ := by positivity
            have h1 : ((2 / δ) ^ 4) ^ (1 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hLδ (by norm_num)
            have h2 : ((2 / δ) ^ 4) ^ (1 / 4 : ℝ) = 2 / δ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hPos2δ.le]; norm_num
            rw [h2] at h1
            rw [Real.rpow_neg hLPos.le]
            simpa [inv_div] using inv_anti₀ hPos2δ h1
          calc
            |t| * Real.log (p : ℝ) ≤ L ^ (-(3 / 4 : ℝ)) * L ^ (1 / 2 : ℝ) :=
              mul_le_mul htSmall hLogpLe hLogpNN (by positivity)
            _ = L ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hLPos]; norm_num
            _ ≤ δ / 2 := hLNeg
        have hDiffNorm : ‖ζ * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) - ζ‖ ≤ δ / 2 := by
          have hArgEq : -I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
              -I * ((t * Real.log (p : ℝ) : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul]; ring
          rw [hArgEq, show ζ * Complex.exp (-I * ((t * Real.log (p : ℝ) : ℝ) : ℂ)) - ζ =
                ζ * (Complex.exp (-I * ((t * Real.log (p : ℝ) : ℝ) : ℂ)) - 1) by ring,
              norm_mul, hNormζ, one_mul]
          exact (norm_exp_neg_I_mul_sub_one_le _).trans hPhaseSmall
        have hReDiff : (ζ * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re - ζ.re ≤ δ / 2 := by
          have := Complex.re_le_norm (ζ * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) - ζ)
          simpa only [Complex.sub_re] using this.trans hDiffNorm
        dsimp [δ]; linarith
      · have hχp : χ (p : ZMod q) = 0 := MulChar.map_nonunit χ hu
        rw [hχp, star_zero, mul_zero, zero_mul, Complex.zero_re, sub_zero]
        dsimp [δ]; linarith
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hNum hpPos.le
  have hLogQ1Ge : (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ Real.log (Q₁ : ℝ) := by
    have hQ1GeHalf : (1 / 2 : ℝ) * Real.exp (L ^ (1 / 2 : ℝ)) ≤ (Q₁ : ℝ) := by
      have hLt := Nat.lt_floor_add_one (Real.exp (L ^ (1 / 2 : ℝ)))
      change Real.exp (L ^ (1 / 2 : ℝ)) < (Q₁ : ℝ) + 1 at hLt
      linarith
    have h1 := Real.log_le_log (by positivity) hQ1GeHalf
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hLogHalf : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
    linarith
  have hLogLogQ1 : (1 / 2 : ℝ) * LL - 1 ≤ Real.log (Real.log (Q₁ : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hLogQ1Ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hLPos] at h1
    have hLogHalf : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
    dsimp [LL]; linarith
  have hSumMert : (1 / 4 : ℝ) * LL ≤ ∑ p ∈ (Finset.Icc 2 Q₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hLo := (hMert Q₁ hQ1Ge3).1
    have hAbsM : -|M_mm| ≤ M_mm := neg_abs_le M_mm
    linarith
  calc
    (δ / 8) * LL = (δ / 2) * ((1 / 4 : ℝ) * LL) := by ring
    _ ≤ (δ / 2) * ∑ p ∈ (Finset.Icc 2 Q₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        mul_le_mul_of_nonneg_left hSumMert (by positivity)
    _ = ∑ p ∈ (Finset.Icc 2 Q₁).filter Nat.Prime, (δ / 2) * (1 / (p : ℝ)) := Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ (Finset.Icc 2 Q₁).filter Nat.Prime,
          (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
            (p : ℝ) := Finset.sum_le_sum hTermLower
    _ ≤ ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
          (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
            (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun p hp _ =>
          pretDist_term_nonneg_l2 χ (hfNorm p (Finset.mem_filter.mp hp).2.pos) t

private lemma pretDist_case23_large {C_g M_mm C_m : ℝ} (hCgPos : 0 < C_g)
    (hGrhPrime : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ), 2 ≤ X →
      ‖(∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * star (χ (p : ZMod q)) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))) -
        (if χ = 1 then
          ((X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I) else 0)‖ ≤
      C_g * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (2 + |τ|) * (X : ℝ)) ^ 2)
    (hMert : ∀ N : ℕ, 3 ≤ N →
      Real.log (Real.log (N : ℝ)) + M_mm - C_m ≤
        (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (N : ℝ)) + M_mm + C_m)
    {ζ : ℂ} (hNormζ : ‖ζ‖ = 1)
    {X : ℝ} (hX6 : (6 : ℝ) ≤ X) (hL256 : (256 : ℝ) ≤ Real.log X)
    (hLCg : (16 * 49 * 432 * C_g) ^ 2 ≤ Real.log X)
    (hLL2 : 16 * (5 + 2 * C_m) ≤ Real.log (Real.log X))
    {f : ℕ → ℂ} (hfNorm : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (hfPrime : ∀ p : ℕ, p.Prime → f p = ζ)
    {q : ℕ} [NeZero q] (hq1 : 1 ≤ q) (hqLe : (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ))
    (χ : DirichletCharacter ℂ q) {t : ℝ} (htLe : |t| ≤ X ^ 2)
    (hNotCase1 : ¬ (χ = 1 ∧ |t| ≤ Real.log X ^ (-(3 / 4 : ℝ)))) :
    (1 / 16 : ℝ) * Real.log (Real.log X) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
        (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
          (p : ℝ) := by
  let L : ℝ := Real.log X
  let LL : ℝ := Real.log L
  let M : ℕ := ⌊X / 2⌋₊
  let Q₂ : ℕ := ⌊Real.exp (L ^ (7 / 8 : ℝ))⌋₊
  have hXPos : 0 < X := by linarith
  have hLPos : 0 < L := by linarith
  have hMGeX4 : X / 4 ≤ (M : ℝ) := by
    have hX2 : (10 : ℝ) ≤ X / 2 := by
      have h1 := Real.add_one_le_exp L
      rw [Real.exp_log hXPos] at h1; linarith
    have hLt := Nat.lt_floor_add_one (X / 2)
    change X / 2 < (M : ℝ) + 1 at hLt
    linarith
  have hMLeX2 : (M : ℝ) ≤ X / 2 := Nat.floor_le (by positivity)
  have hLogMGe : L / 2 ≤ Real.log (M : ℝ) := by
    have hLog4 := log_four_le_two
    have h1 : Real.log (X / 4) ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hMGeX4
    rw [Real.log_div hXPos.ne' (by norm_num)] at h1
    change L - Real.log 4 ≤ Real.log (M : ℝ) at h1
    linarith
  have hLogLogMGe : LL - 1 ≤ Real.log (Real.log (M : ℝ)) := by
    have h1 : Real.log (L / 2) ≤ Real.log (Real.log (M : ℝ)) := Real.log_le_log (by positivity) hLogMGe
    rw [Real.log_div hLPos.ne' (by norm_num)] at h1
    have hLog2Le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    dsimp [LL]; linarith
  have hL18Ge2 : (2 : ℝ) ≤ L ^ (1 / 8 : ℝ) := by
    have h1 : (256 : ℝ) ^ (1 / 8 : ℝ) ≤ L ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hL256 (by norm_num)
    have h2 : (256 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hL78LeHalf : L ^ (7 / 8 : ℝ) ≤ L / 2 := by
    have hMul : L ^ (7 / 8 : ℝ) * L ^ (1 / 8 : ℝ) = L := by
      rw [← Real.rpow_add hLPos]; norm_num
    nlinarith only [hMul, hL18Ge2, Real.rpow_nonneg hLPos.le (7 / 8 : ℝ)]
  have hL78Ge16 : (16 : ℝ) ≤ L ^ (7 / 8 : ℝ) := by
    have hSqrt : (16 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) hLPos.le).mpr (by norm_num; linarith)
    exact hSqrt.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hExpQ2Ge17 : (17 : ℝ) ≤ Real.exp (L ^ (7 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (L ^ (7 / 8 : ℝ))]
  have hQ2Ge15 : 15 ≤ Q₂ := Nat.le_floor (by linarith)
  have hQ2Ge3 : 3 ≤ Q₂ := by omega
  have hQ2LtM : Q₂ < M := by
    have hExpLt : Real.exp (L ^ (7 / 8 : ℝ)) + 1 ≤ X / 4 := by
      have hLog4 := log_four_le_two
      have hHalfExp : Real.exp (L ^ (7 / 8 : ℝ)) ≤ Real.exp (L / 2) :=
        Real.exp_le_exp.mpr hL78LeHalf
      have h1 : Real.exp (L / 2) ≤ (1 / 2 : ℝ) * Real.exp (L - Real.log 4) := by
        have hLog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have h2 : Real.exp (L / 2 + Real.log 2) ≤ Real.exp (L - Real.log 4) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2
        linarith
      have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (L - Real.log 4) := by
        have := Real.add_one_le_exp (L - Real.log 4)
        linarith
      rw [Real.exp_sub, Real.exp_log hXPos, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h1 h2
      linarith
    have hCast : (Q₂ : ℝ) + 1 ≤ (M : ℝ) := by
      have hFl := Nat.floor_le (Real.exp_pos (L ^ (7 / 8 : ℝ))).le
      change (Q₂ : ℝ) ≤ Real.exp (L ^ (7 / 8 : ℝ)) at hFl
      linarith
    have : Q₂ + 1 ≤ M := by exact_mod_cast hCast
    omega
  have hQ2GeHalf : (1 / 2 : ℝ) * Real.exp (L ^ (7 / 8 : ℝ)) ≤ (Q₂ : ℝ) := by
    have hLt := Nat.lt_floor_add_one (Real.exp (L ^ (7 / 8 : ℝ)))
    change Real.exp (L ^ (7 / 8 : ℝ)) < (Q₂ : ℝ) + 1 at hLt
    linarith
  have hLogQ2Ge : (1 / 2 : ℝ) * L ^ (7 / 8 : ℝ) ≤ Real.log (Q₂ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hQ2GeHalf
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hLogHalf : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
    linarith
  have hLogQ2Pos : 0 < Real.log (Q₂ : ℝ) := by linarith
  have hLogQ2Le : Real.log (Q₂ : ℝ) ≤ L ^ (7 / 8 : ℝ) := by
    have h1 : (Q₂ : ℝ) ≤ Real.exp (L ^ (7 / 8 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have h2 := Real.log_le_log (by exact_mod_cast (show 0 < Q₂ by omega)) h1
    simpa [Real.log_exp] using h2
  have hLogLogQ2Le : Real.log (Real.log (Q₂ : ℝ)) ≤ (7 / 8 : ℝ) * LL := by
    have h1 := Real.log_le_log hLogQ2Pos hLogQ2Le
    rwa [Real.log_rpow hLPos] at h1
  let A : ℝ := 49 * C_g * L ^ 2
  have hANonneg : 0 ≤ A := by dsimp [A]; positivity
  have hAbelErrLe1 : 16 * A / Real.sqrt (Q₂ : ℝ) ≤ 1 := by
    have hSqrtQ2 : (1 / 432 : ℝ) * L ^ 2 * Real.sqrt L ≤ Real.sqrt (Q₂ : ℝ) := by
      have hHalfSqrt : (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * L ^ (7 / 8 : ℝ)) ≤ Real.sqrt (Q₂ : ℝ) := by
        refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
        rw [mul_pow, ← Real.exp_nat_mul]
        have hEqExp : (2 : ℕ) * ((1 / 2 : ℝ) * L ^ (7 / 8 : ℝ)) = L ^ (7 / 8 : ℝ) := by
          push_cast; ring
        rw [hEqExp]
        linarith [Real.exp_pos (L ^ (7 / 8 : ℝ))]
      have hCube := exp_ge_cube_div_27 (show (0 : ℝ) ≤ (1 / 2 : ℝ) * L ^ (7 / 8 : ℝ) by positivity)
      have hPow21 : L ^ 2 * Real.sqrt L ≤ (L ^ (7 / 8 : ℝ)) ^ 3 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLPos.le]
        have hL2 : L ^ 2 * L ^ (1 / 2 : ℝ) = L ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLPos]; norm_num
        rw [hL2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hCubeSimp : ((1 / 2 : ℝ) * L ^ (7 / 8 : ℝ) / 3) ^ 3 = (1 / 216 : ℝ) * (L ^ (7 / 8 : ℝ)) ^ 3 := by
        ring
      linarith
    have hSqrtLGe : 16 * 49 * 432 * C_g ≤ Real.sqrt L :=
      (Real.le_sqrt (by positivity) hLPos.le).mpr hLCg
    have h16ALe : 16 * A ≤ (1 / 432 : ℝ) * L ^ 2 * Real.sqrt L := by
      dsimp [A]
      have := mul_le_mul_of_nonneg_left hSqrtLGe (show (0 : ℝ) ≤ (1 / 432 : ℝ) * L ^ 2 by positivity)
      linarith
    exact (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Q₂ by omega)))).mpr
      (h16ALe.trans hSqrtQ2)
  let S : ℕ → ℂ := fun k =>
    ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
      (Real.log (p : ℝ) : ℂ) * star (χ (p : ZMod q)) *
        Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))
  let P : ℕ → ℂ := fun k =>
    if χ = 1 then ((k : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I) else 0
  let E : ℕ → ℂ := fun k => S k - P k
  have hEBound : ∀ k ∈ Finset.Icc Q₂ M, ‖E k‖ ≤ A * Real.sqrt (k : ℝ) := by
    intro k hk
    have hkIcc := Finset.mem_Icc.mp hk
    have hk2 : 2 ≤ k := by omega
    have hkLeX : (k : ℝ) ≤ X := (Nat.cast_le.mpr hkIcc.2).trans (hMLeX2.trans (by linarith))
    have hBase := hGrhPrime q χ t k hk2
    have hLogLe := log_factor_le_seven_log hX6 hq1 hqLe htLe (by omega) hkLeX
    have hLogNN : 0 ≤ Real.log (2 * (q : ℝ) * (2 + |t|) * (k : ℝ)) := by
      apply Real.log_nonneg
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have h2q : (2 : ℝ) ≤ 2 * (q : ℝ) * (2 + |t|) := by nlinarith only [hqR, abs_nonneg t]
      nlinarith only [h2q, hkR]
    have hLogSq : Real.log (2 * (q : ℝ) * (2 + |t|) * (k : ℝ)) ^ 2 ≤ (7 * L) ^ 2 :=
      pow_le_pow_left₀ hLogNN hLogLe 2
    change ‖S k - P k‖ ≤ A * Real.sqrt (k : ℝ)
    calc
      ‖S k - P k‖ ≤ C_g * Real.sqrt (k : ℝ) * Real.log (2 * (q : ℝ) * (2 + |t|) * (k : ℝ)) ^ 2 := hBase
      _ ≤ C_g * Real.sqrt (k : ℝ) * (7 * L) ^ 2 :=
          mul_le_mul_of_nonneg_left hLogSq (by positivity)
      _ = A * Real.sqrt (k : ℝ) := by dsimp [A]; ring
  have hPrimeSumBound :
      ‖∑ p ∈ (Finset.Icc (Q₂ + 1) M).filter Nat.Prime,
          star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) / (p : ℂ)‖ ≤ 4 := by
    rw [prime_inv_sum_eq_abel_diff χ t (show 2 ≤ Q₂ by omega) hQ2LtM]
    have hSplitEP :
        (∑ k ∈ Finset.Icc (Q₂ + 1) M, (S k - S (k - 1)) * (invLogWeight k : ℂ)) =
        (∑ k ∈ Finset.Icc (Q₂ + 1) M, (E k - E (k - 1)) * (invLogWeight k : ℂ)) +
          ∑ k ∈ Finset.Icc (Q₂ + 1) M, (P k - P (k - 1)) * (invLogWeight k : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [E]; ring
    change ‖∑ k ∈ Finset.Icc (Q₂ + 1) M, (S k - S (k - 1)) * (invLogWeight k : ℂ)‖ ≤ 4
    rw [hSplitEP]
    have hErrNorm := (abel_sqrt_error_bound (show 2 ≤ Q₂ by omega) hQ2LtM hANonneg E hEBound).trans hAbelErrLe1
    have hMainNorm : ‖∑ k ∈ Finset.Icc (Q₂ + 1) M, (P k - P (k - 1)) * (invLogWeight k : ℂ)‖ ≤ 3 := by
      by_cases hχ1 : χ = 1
      · have htGt : L ^ (-(3 / 4 : ℝ)) < |t| := by
          by_contra hLe; push Not at hLe; exact hNotCase1 ⟨hχ1, hLe⟩
        have htNe : t ≠ 0 := by
          intro h0; subst h0; simp at htGt
          linarith [Real.rpow_pos_of_pos hLPos (-(3 / 4 : ℝ))]
        have hPRewrite :
            (∑ k ∈ Finset.Icc (Q₂ + 1) M, (P k - P (k - 1)) * (invLogWeight k : ℂ)) =
            ∑ k ∈ Finset.Icc (Q₂ + 1) M,
              (((k : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I) -
                (((k - 1 : ℕ) : ℂ) ^ ((1 : ℂ) - (t : ℂ) * I)) / ((1 : ℂ) - (t : ℂ) * I)) *
                (invLogWeight k : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [P, hχ1]
        rw [hPRewrite]
        have hOsc := main_term_oscillatory_bound hQ2Ge3 hQ2LtM htNe
        have h6Le1 : 6 / ((Q₂ : ℝ) - 1) ≤ 1 := by
          have hQ2R : (15 : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hQ2Ge15
          exact (div_le_one (by linarith)).mpr (by linarith)
        have h2Le2 : 2 / (|t| * Real.log (Q₂ : ℝ)) ≤ 2 := by
          have hProdGe1 : (1 : ℝ) ≤ |t| * Real.log (Q₂ : ℝ) := by
            calc
              (1 : ℝ) = (1 / 2 : ℝ) * 2 := by norm_num
              _ ≤ (1 / 2 : ℝ) * L ^ (1 / 8 : ℝ) := by linarith
              _ = L ^ (-(3 / 4 : ℝ)) * ((1 / 2 : ℝ) * L ^ (7 / 8 : ℝ)) := by
                rw [mul_left_comm, ← Real.rpow_add hLPos]; norm_num
              _ ≤ |t| * Real.log (Q₂ : ℝ) :=
                mul_le_mul htGt.le hLogQ2Ge (by positivity) (abs_nonneg t)
          exact (div_le_iff₀ (by linarith)).mpr (by linarith)
        exact hOsc.trans (by linarith)
      · have hP0 : (∑ k ∈ Finset.Icc (Q₂ + 1) M, (P k - P (k - 1)) * (invLogWeight k : ℂ)) = 0 := by
          simp [P, hχ1]
        rw [hP0, norm_zero]; norm_num
    exact (norm_add_le _ _).trans (by linarith)
  have hSub : (Finset.Icc (Q₂ + 1) M).filter Nat.Prime ⊆ (Finset.Icc 2 M).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hP.two_le, (Finset.mem_Icc.mp hI).2⟩, hP⟩
  have hIntervalEq :
      (∑ p ∈ (Finset.Icc (Q₂ + 1) M).filter Nat.Prime,
        (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
          (p : ℝ)) =
      (∑ p ∈ (Finset.Icc (Q₂ + 1) M).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (ζ * ∑ p ∈ (Finset.Icc (Q₂ + 1) M).filter Nat.Prime,
          star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) / (p : ℂ)).re := by
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hP := (Finset.mem_filter.mp hp).2
    rw [hfPrime p hP]
    have hEqDiv :
        ζ * (star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) / (p : ℂ)) =
        (ζ * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))) *
          (((1 / (p : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hEqDiv, Complex.re_mul_ofReal]
    ring
  have hReTailLe :
      (ζ * ∑ p ∈ (Finset.Icc (Q₂ + 1) M).filter Nat.Prime,
        star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) / (p : ℂ)).re ≤ 4 := by
    calc
      (ζ * _).re ≤ ‖ζ * _‖ := Complex.re_le_norm _
      _ = ‖ζ‖ * ‖_‖ := norm_mul _ _
      _ = ‖_‖ := by rw [hNormζ, one_mul]
      _ ≤ 4 := hPrimeSumBound
  have hMertInt := mertens2_interval_lower hMert hQ2Ge3 hQ2LtM
  calc
    (1 / 16 : ℝ) * LL ≤ (1 / 8 : ℝ) * LL - 1 - 2 * C_m - 4 := by linarith
    _ ≤ (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (Q₂ : ℝ)) - 2 * C_m) - 4 := by linarith
    _ ≤ (∑ p ∈ (Finset.Icc (Q₂ + 1) M).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (ζ * ∑ p ∈ (Finset.Icc (Q₂ + 1) M).filter Nat.Prime,
            star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) / (p : ℂ)).re := by
        linarith
    _ = ∑ p ∈ (Finset.Icc (Q₂ + 1) M).filter Nat.Prime,
          (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
            (p : ℝ) := hIntervalEq.symm
    _ ≤ ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
          (1 - (f p * star (χ (p : ZMod q)) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
            (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun p hp _ =>
          pretDist_term_nonneg_l2 χ (hfNorm p (Finset.mem_filter.mp hp).2.pos) t

/-- Complete proof of `PretDistConstRootHyp` from Dirichlet GRH (`L2GrhHyp`). -/
theorem pretDistConstRoot_of_grh (hGRH : L2GrhHyp) : PretDistConstRootHyp := by
  obtain ⟨C_g, hCgPos, hGrhPrime⟩ := twistedArchPrimeLogPrefix hGRH
  obtain ⟨M_mm, C_m, hCmPos, hMert⟩ := mertens2_bounds
  intro b r hb hr1 hrb
  let ζ : ℂ := Complex.exp (2 * Real.pi * I * ((r : ℝ) / (b : ℝ)))
  let δ : ℝ := 1 - ζ.re
  have hδBounds := one_sub_re_rootZeta_bounds hr1 hrb
  have hδPos : 0 < δ := hδBounds.1
  have hδLe2 : δ ≤ 2 := hδBounds.2
  have hNormζ : ‖ζ‖ = 1 := by
    convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((r : ℝ) / (b : ℝ))) using 2
    dsimp [ζ]; push_cast; ring
  let c_b : ℝ := min (δ / 8) (1 / 16)
  have hcbPos : 0 < c_b := lt_min (by positivity) (by norm_num)
  let L₀ : ℝ := max 256
    (max ((2 / δ) ^ 4)
      (max (Real.exp (4 * (1 + |M_mm| + C_m)))
        (max ((16 * 49 * 432 * C_g) ^ 2)
          (Real.exp (16 * (5 + 2 * C_m))))))
  let X₀ : ℝ := Real.exp L₀
  have hL0Ge256 : (256 : ℝ) ≤ L₀ := le_max_left _ _
  have hX0Ge6 : (6 : ℝ) ≤ X₀ := by
    have h1 := Real.add_one_le_exp L₀
    dsimp [X₀]; linarith
  refine ⟨c_b, hcbPos, X₀, hX0Ge6, ?_⟩
  intro X f hX hfNorm hfPrime
  have hX6 : (6 : ℝ) ≤ X := hX0Ge6.trans hX
  have hLGeL0 : L₀ ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos L₀) hX
    simpa [X₀] using this
  have hL256 : (256 : ℝ) ≤ Real.log X := hL0Ge256.trans hLGeL0
  have hLLNonneg : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
  have hNonempty :
      ({s : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ∧
        ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 ∧
          s = ∑ p ∈ (Finset.Icc 2 ⌊X / 2⌋₊).filter Nat.Prime,
            (1 - (f p * star (χ p) * Complex.exp (-I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) /
              (p : ℝ)}).Nonempty := by
    refine ⟨_, 1, le_rfl, ?_, 1, 0, by simp; positivity, rfl⟩
    have hLog2X2 : (1 : ℝ) ≤ Real.log (2 * X ^ 2) := by
      have h1 : Real.exp 1 ≤ 2 * X ^ 2 := by
        have := Real.exp_one_lt_d9
        nlinarith only [this, hX6]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    simpa using Real.one_le_rpow hLog2X2 (by norm_num : (0 : ℝ) ≤ 1 / 125)
  refine le_csInf hNonempty ?_
  rintro s ⟨q, hq1, hqLe, χ, t, htLe, rfl⟩
  have : NeZero q := ⟨by omega⟩
  by_cases hCase1 : χ = 1 ∧ |t| ≤ Real.log X ^ (-(3 / 4 : ℝ))
  · have hLδ : (2 / δ) ^ 4 ≤ Real.log X :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hLGeL0
    have hLL1 : 4 * (1 + |M_mm| + C_m) ≤ Real.log (Real.log X) := by
      have hB : Real.exp (4 * (1 + |M_mm| + C_m)) ≤ Real.log X :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLGeL0
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hB
    have h1 := pretDist_case1_small hMert hNormζ hδPos hδLe2 hX6 hL256 hLδ hLL1 hfNorm hfPrime χ
      hCase1.1 hCase1.2
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hLLNonneg).trans h1
  · have hLCg : (16 * 49 * 432 * C_g) ^ 2 ≤ Real.log X :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hLGeL0
    have hLL2 : 16 * (5 + 2 * C_m) ≤ Real.log (Real.log X) := by
      have hB : Real.exp (16 * (5 + 2 * C_m)) ≤ Real.log X :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hLGeL0
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hB
    have h2 := pretDist_case23_large hCgPos hGrhPrime hMert hNormζ hX6 hL256 hLCg hLL2
      hfNorm hfPrime hq1 hqLe χ htLe hCase1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hLLNonneg).trans h2

end

end Conjectures.Goldbach.Ogp07.L2

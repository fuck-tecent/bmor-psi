import Conjectures.Tfc.Tf076.CertChecker
import Conjectures.Tfc.Tf076.KroneckerSound
import Conjectures.Tfc.Q4CandidateSourceMoments

namespace Tf076MomentSound

open MeasureTheory Real Set Filter Topology
open scoped ENNReal BigOperators InnerProductSpace
open Route255Helpers Route255Banach Route255CertData Route255Cert Route255Linearize
open Tf076CertChecker Tf076RefBoost Tf076HighBlock Tf076KroneckerSound

/-! ### Section 1: Probability Measure and Elementary Helper Lemmas -/

lemma isProbabilityMeasure_mu : IsProbabilityMeasure mu := by
  refine ⟨?_⟩
  have h1 : (mu Set.univ).toReal = 1 := by
    simpa [Measure.real] using mu_univ_eq_one
  rw [← ENNReal.ofReal_toReal (measure_ne_top mu Set.univ), h1, ENNReal.ofReal_one]

private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl

lemma minSqInt_le {L U : Int} {y : ℝ} (hL : (L : ℝ) ≤ y) (hU : y ≤ (U : ℝ)) :
    (minSqInt L U : ℝ) ≤ y ^ 2 := by
  dsimp only [minSqInt]
  by_cases h0 : (L ≤ 0 && 0 ≤ U) = true
  · simp only [h0, ↓reduceIte, Int.cast_zero]; exact sq_nonneg y
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le] at h0
    rw [Int.cast_min, Int.cast_mul, Int.cast_mul]
    rcases h0 with hLpos | hUneg
    · have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
      exact le_trans (min_le_left _ _) (by nlinarith)
    · have hUR : (U : ℝ) < 0 := by exact_mod_cast hUneg
      exact le_trans (min_le_right _ _) (by nlinarith)

lemma le_maxSqInt {L U : Int} {y : ℝ} (hL : (L : ℝ) ≤ y) (hU : y ≤ (U : ℝ)) :
    y ^ 2 ≤ (maxSqInt L U : ℝ) := by
  dsimp only [maxSqInt]
  rw [Int.cast_max, Int.cast_mul, Int.cast_mul]
  rcases le_total y 0 with hy | hy
  · exact le_trans (by nlinarith) (le_max_left _ _)
  · exact le_trans (by nlinarith) (le_max_right _ _)

/-! ### Section 2: Exact Quartic Chebyshev-U Integral Identity (polyV4Two) -/

private lemma U_eval_zero (x : ℝ) : (Polynomial.Chebyshev.U ℝ (0 : ℤ)).eval x = 1 := by
  simp [Polynomial.Chebyshev.U_zero]

private lemma U_eval_one (x : ℝ) : (Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval x = 2 * x := by
  simp [Polynomial.Chebyshev.U_one]

private lemma U_eval_two (x : ℝ) : (Polynomial.Chebyshev.U ℝ (2 : ℤ)).eval x = 4 * x ^ 2 - 1 := by
  simp [Polynomial.Chebyshev.U_two]

private lemma U_eval_three (x : ℝ) : (Polynomial.Chebyshev.U ℝ (3 : ℤ)).eval x = 8 * x ^ 3 - 4 * x := by
  have h := Polynomial.Chebyshev.U_add_two ℝ (1 : ℤ)
  rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num] at h
  rw [h]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  rw [U_eval_two, U_eval_one]; ring

private lemma U_eval_four (x : ℝ) : (Polynomial.Chebyshev.U ℝ (4 : ℤ)).eval x = 16 * x ^ 4 - 12 * x ^ 2 + 1 := by
  have h := Polynomial.Chebyshev.U_add_two ℝ (2 : ℤ)
  rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at h
  rw [h]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  rw [U_eval_three, U_eval_two]; ring

private lemma U_eval_five (x : ℝ) : (Polynomial.Chebyshev.U ℝ (5 : ℤ)).eval x = 32 * x ^ 5 - 32 * x ^ 3 + 6 * x := by
  have h := Polynomial.Chebyshev.U_add_two ℝ (3 : ℤ)
  rw [show (3 : ℤ) + 2 = 5 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num] at h
  rw [h]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  rw [U_eval_four, U_eval_three]; ring

private lemma UFun_zero_eval (t : ISet) : UFun 0 t = 1 := U_eval_zero t.val
private lemma UFun_one_eval (t : ISet) : UFun 1 t = 2 * t.val := U_eval_one t.val
private lemma UFun_two_eval (t : ISet) : UFun 2 t = 4 * t.val ^ 2 - 1 := U_eval_two t.val
private lemma UFun_three_eval (t : ISet) : UFun 3 t = 8 * t.val ^ 3 - 4 * t.val := U_eval_three t.val
private lemma UFun_four_eval (t : ISet) : UFun 4 t = 16 * t.val ^ 4 - 12 * t.val ^ 2 + 1 := U_eval_four t.val
private lemma UFun_five_eval (t : ISet) : UFun 5 t = 32 * t.val ^ 5 - 32 * t.val ^ 3 + 6 * t.val := U_eval_five t.val

private lemma toLpC_sum6 (a : Fin 6 → ℝ) (hf : FieldT)
    (hfeq : ∀ t : ISet, hf t = ∑ i : Fin 6, a i * UFun i.val t) :
    toLpC hf = ∑ i : Fin 6, a i • U_Lp i.val := by
  have hmem : (∑ i : Fin 6, a i • U_Lp i.val) ∈ L2H :=
    Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i.val, rfl⟩))
  have hH : toH hf = ⟨∑ i : Fin 6, a i • U_Lp i.val, hmem⟩ := by
    apply hBasis.repr.injective
    ext k
    rw [hBasis_repr_apply, hBasis_repr_apply]
    change ⟪U_Lp k, toLpC hf⟫_ℝ = ⟪U_Lp k, ∑ i : Fin 6, a i • U_Lp i.val⟫_ℝ
    rw [inner_sum]
    simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) k]
    rw [inner_toLpC_U]
    dsimp only [cfFun]
    have hrew : (fun t : ISet => hf t * UFun k t) =
        fun t => ∑ i : Fin 6, a i * (UFun i.val t * UFun k t) := by
      ext t; rw [hfeq t, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, integral_finsetSum (f := fun (i : Fin 6) (t : ISet) => a i * (UFun i.val t * UFun k t))
      Finset.univ fun i _ =>
        integrable_mu_of_continuous (by have := continuous_U i.val; have := continuous_U k; fun_prop)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    have hcf := cf_U i.val k
    change (∫ t : ISet, UFun i.val t * UFun k t ∂mu) = if k = i.val then 1 else 0 at hcf
    rw [hcf]
  exact congrArg Subtype.val hH

private lemma integral_sum6_U_mul (a b : Fin 6 → ℝ) :
    (∫ t : ISet, (∑ i : Fin 6, a i * UFun i.val t) * (∑ j : Fin 6, b j * UFun j.val t) ∂mu) =
      ∑ i : Fin 6, a i * b i := by
  let hf : FieldT := ⟨fun t => ∑ i : Fin 6, a i * UFun i.val t, by
    have hc : ∀ i : Fin 6, Continuous (fun t : ISet => a i * UFun i.val t) :=
      fun i => continuous_const.mul (continuous_U i.val)
    fun_prop⟩
  let hg : FieldT := ⟨fun t => ∑ j : Fin 6, b j * UFun j.val t, by
    have hc : ∀ j : Fin 6, Continuous (fun t : ISet => b j * UFun j.val t) :=
      fun j => continuous_const.mul (continuous_U j.val)
    fun_prop⟩
  have h1 : (∫ t : ISet, hf t * hg t ∂mu) = ⟪toLpC hf, toLpC hg⟫_ℝ := (inner_toLpC hf hg).symm
  have hf_lp := toLpC_sum6 a hf (fun _ => rfl)
  have hg_lp := toLpC_sum6 b hg (fun _ => rfl)
  have heq : (∫ t : ISet, (∑ i : Fin 6, a i * UFun i.val t) * (∑ j : Fin 6, b j * UFun j.val t) ∂mu) =
      ∫ t : ISet, hf t * hg t ∂mu := rfl
  rw [heq, h1, hf_lp, hg_lp, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum]
  simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) i.val, conj_trivial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : i.val ≠ j.val := fun he => hji (Fin.ext he.symm)
    rw [ite_eq_right hne, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

lemma integral_v_quartic_eq (p0 p1 p2 : ℝ) :
    (∫ t : ISet, vFun t * (p0 + 2 * p1 * t.val + p2 * (4 * (t.val) ^ 2 - 1)) ^ 4 ∂mu) =
      (p0 ^ 4 + 2 * p0 ^ 3 * p1 + 6 * p0 ^ 2 * p1 ^ 2 +
        6 * p0 ^ 2 * p1 * p2 + 6 * p0 ^ 2 * p2 ^ 2 + 4 * p0 * p1 ^ 3 +
        12 * p0 * p1 ^ 2 * p2 + 12 * p0 * p1 * p2 ^ 2 + 4 * p0 * p2 ^ 3 +
        2 * p1 ^ 4 + 6 * p1 ^ 3 * p2 + 12 * p1 ^ 2 * p2 ^ 2 +
        8 * p1 * p2 ^ 3 + 3 * p2 ^ 4) / 2 := by
  let a0 := p0 ^ 2 + p1 ^ 2 + p2 ^ 2
  let a1 := 2 * p0 * p1 + 2 * p1 * p2
  let a2 := 2 * p0 * p2 + p1 ^ 2 + p2 ^ 2
  let a3 := 2 * p1 * p2
  let a4 := p2 ^ 2
  let aVec : Fin 6 → ℝ := fun i => match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => 0
  let bVec : Fin 6 → ℝ := fun i => match i.val with
    | 0 => (a0 + a1 / 2) / 2
    | 1 => (a1 + (a0 + a2) / 2) / 2
    | 2 => (a2 + (a1 + a3) / 2) / 2
    | 3 => (a3 + (a2 + a4) / 2) / 2
    | 4 => (a4 + a3 / 2) / 2
    | _ => a4 / 4
  have hpt (t : ISet) :
      vFun t * (p0 + 2 * p1 * t.val + p2 * (4 * (t.val) ^ 2 - 1)) ^ 4 =
      (∑ i : Fin 6, aVec i * UFun i.val t) * (∑ j : Fin 6, bVec j * UFun j.val t) := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six]
    change vFun t * (p0 + 2 * p1 * t.val + p2 * (4 * (t.val) ^ 2 - 1)) ^ 4 =
      (a0 * UFun 0 t + a1 * UFun 1 t + a2 * UFun 2 t + a3 * UFun 3 t + a4 * UFun 4 t + 0 * UFun 5 t) *
      ((a0 + a1 / 2) / 2 * UFun 0 t + (a1 + (a0 + a2) / 2) / 2 * UFun 1 t +
       (a2 + (a1 + a3) / 2) / 2 * UFun 2 t + (a3 + (a2 + a4) / 2) / 2 * UFun 3 t +
       (a4 + a3 / 2) / 2 * UFun 4 t + a4 / 4 * UFun 5 t)
    rw [UFun_zero_eval, UFun_one_eval, UFun_two_eval, UFun_three_eval, UFun_four_eval, UFun_five_eval]
    dsimp only [vFun, a0, a1, a2, a3, a4]
    ring
  simp_rw [hpt]
  rw [integral_sum6_U_mul aVec bVec, Fin.sum_univ_six]
  change a0 * ((a0 + a1 / 2) / 2) + a1 * ((a1 + (a0 + a2) / 2) / 2) +
    a2 * ((a2 + (a1 + a3) / 2) / 2) + a3 * ((a3 + (a2 + a4) / 2) / 2) +
    a4 * ((a4 + a3 / 2) / 2) + 0 * (a4 / 4) = _
  dsimp only [a0, a1, a2, a3, a4]
  ring

lemma polyV4Two_cast (p0 p1 p2 : Int) :
    ((polyV4Two p0 p1 p2 : Int) : ℝ) =
      (p0 : ℝ) ^ 4 + 2 * (p0 : ℝ) ^ 3 * (p1 : ℝ) + 6 * (p0 : ℝ) ^ 2 * (p1 : ℝ) ^ 2 +
      6 * (p0 : ℝ) ^ 2 * (p1 : ℝ) * (p2 : ℝ) + 6 * (p0 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 +
      4 * (p0 : ℝ) * (p1 : ℝ) ^ 3 + 12 * (p0 : ℝ) * (p1 : ℝ) ^ 2 * (p2 : ℝ) +
      12 * (p0 : ℝ) * (p1 : ℝ) * (p2 : ℝ) ^ 2 + 4 * (p0 : ℝ) * (p2 : ℝ) ^ 3 +
      2 * (p1 : ℝ) ^ 4 + 6 * (p1 : ℝ) ^ 3 * (p2 : ℝ) + 12 * (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 +
      8 * (p1 : ℝ) * (p2 : ℝ) ^ 3 + 3 * (p2 : ℝ) ^ 4 := by
  dsimp only [polyV4Two]; push_cast; ring

/-! ### Section 3: Candidate Properties for Any c ∈ Tf076GroundEmbed.candSet -/

lemma minSet_all_modes {c : Fin 5 → ℝ} (hc : c ∈ Tf076GroundEmbed.candSet) (k : ℕ) :
    ((k : ℝ) + 1) * cfFun (field5 c) k = cfFun (nsFun (field5 c)) k := by
  have hspec := field5_spec c
  by_cases hk : k < 5
  · have hres := congrFun hc.1.1.2.1 ⟨k, hk⟩
    change cfFun (nsFun (field5 c)) k / ((k : ℝ) + 1) - c ⟨k, hk⟩ = 0 at hres
    have hck : cfFun (field5 c) k = c ⟨k, hk⟩ := hspec.1 ⟨k, hk⟩
    rw [hck]
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hdiv : cfFun (nsFun (field5 c)) k / ((k : ℝ) + 1) = c ⟨k, hk⟩ := sub_eq_zero.mp hres
    rw [← hdiv]; field_simp [hpos]
  · exact hspec.2 k (not_lt.mp hk)

structure MinSetMomentFacts (c : Fin 5 → ℝ) : Prop where
  x0_pos : 0 < cfFun (field5 c) 0
  x0_lt_41_100 : cfFun (field5 c) 0 < 41 / 100
  abs_x1_le : |cfFun (field5 c) 1| ≤ cfFun (field5 c) 0
  x0_add_3x2_nn : 0 ≤ cfFun (field5 c) 0 + 3 * cfFun (field5 c) 2
  x2_le_x0 : cfFun (field5 c) 2 ≤ cfFun (field5 c) 0
  four_x1_sq_le : 4 * (cfFun (field5 c) 1) ^ 2 ≤ cfFun (field5 c) 0 * (cfFun (field5 c) 0 + 3 * cfFun (field5 c) 2)
  energy_low3_le : (cfFun (field5 c) 0) ^ 2 + 2 * (cfFun (field5 c) 1) ^ 2 + 3 * (cfFun (field5 c) 2) ^ 2 ≤
    45 * 41827 / 7000000
  cube_le : (cfFun (field5 c) 0 / 5) ^ 3 ≤
    (cfFun (field5 c) 0 / 2 + cfFun (field5 c) 1 / 4) * (41827 / 1000000) ^ 2
  lin6_le : (5 * cfFun (field5 c) 0 - 8 * cfFun (field5 c) 1 + 3 * cfFun (field5 c) 2) / 16 ≤
    5 * (12 / 25) ^ 2 * (cfFun (field5 c) 0 / 2 + cfFun (field5 c) 1 / 4)
  quartic_ratio : 2 * (153 : ℝ) ^ 3 * (cfFun (field5 c) 0) ^ 4 ≤
    625 * (28 : ℝ) ^ 3 *
      (3 * (cfFun (field5 c) 0) ^ 2 + 4 * (cfFun (field5 c) 1) ^ 2 + 3 * (cfFun (field5 c) 2) ^ 2) ^ 3
  poly8_le : ∀ p0 p1 p2 : Int,
    2000000000000000000 * |(p0 : ℝ) * cfFun (field5 c) 0 + 2 * (p1 : ℝ) * cfFun (field5 c) 1 +
      3 * (p2 : ℝ) * cfFun (field5 c) 2| ^ 4 ≤
    625 * (41827 : ℝ) ^ 3 * ((polyV4Two p0 p1 p2 : Int) : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem minSet_moment_facts {c : Fin 5 → ℝ} (hc : c ∈ Tf076GroundEmbed.candSet) :
    MinSetMomentFacts c := by
  have hprob : IsProbabilityMeasure mu := isProbabilityMeasure_mu
  have hlegal : Route256Part02Helpers.legalFun c := hc.1.1
  let W : FieldT := field5 c
  let y : ISet → ℝ := Route256Part02Helpers.YYFun c
  let N : ISet → ℝ := nsFun W
  let x : Fin 3 → ℝ := fun i => cfFun W i.val
  let a : ℝ := ∫ t : ISet, vFun t * (y t) ^ 4 ∂mu
  have hmodes : ∀ k : ℕ, ((k : ℝ) + 1) * cfFun W k = cfFun N k := minSet_all_modes hc
  have hy_nn (t : ISet) : 0 ≤ y t := Tf076GroundEmbed.yy_nonnegative c hlegal t
  have hW_eq (t : ISet) : W t = y t + (vFun t) ^ 4 * (y t) ^ 5 :=
    (Route256Part02Helpers.phiV_inv (vFun t) (W t)).symm
  have hband (t : ISet) : 0 ≤ W t ∧ vFun t * W t ≤ 3 ∧ (1 - vFun t) * W t ≤ 12 / 25 :=
    hlegal.2.2.1 t
  have hN_eq (t : ISet) : N t = 5 * vFun t * (y t) ^ 3 := by
    have hv := (vFun_bounds t).1
    have hv1 := (vFun_bounds t).2
    have hh := hband t
    have hh1 : |vFun t * W t| ≤ 3 := by rw [abs_of_nonneg (mul_nonneg hv hh.1)]; exact hh.2.1
    have hh2 : |(1 - vFun t) * W t| ≤ 12 / 25 := by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hv1) hh.1)]; exact hh.2.2
    have eqn : y t + (vFun t) ^ 4 * (y t) ^ 5 = W t := (hW_eq t).symm
    change Route256Part02Helpers.srcFun t (W t) = 5 * vFun t * (y t) ^ 3
    rw [← eqn]
    exact Tf076GroundEmbed.src_physical t (y t) (eqn ▸ hh1) (eqn ▸ hh2)
  have hW_le_87 (t : ISet) : W t ≤ 87 / 25 := by
    obtain ⟨_, h1, h2⟩ := hband t; linarith
  have hy_le_W (t : ISet) : y t ≤ W t := by
    rw [hW_eq t]
    have hv : 0 ≤ vFun t := (vFun_bounds t).1
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hv 4) (pow_nonneg (hy_nn t) 5))
  have ha_cap : a ≤ 41827 / 1000000 := Tf076RefBoost.ground_a_le_cap c hc
  have hpi_pos : (0 : ℝ) < 250 * Real.pi ^ 2 := by positivity
  have hb_eq : (∫ t : ISet, (vFun t) ^ 5 * (y t) ^ 8 ∂mu) = 2 * a / 7 := by
    have hBA : Route256Part02Helpers.BFun c = 2 * Route256Part02Helpers.AFun c / 7 := hlegal.2.2.2
    change 250 * Real.pi ^ 2 * (∫ t : ISet, (vFun t) ^ 5 * (y t) ^ 8 ∂mu) =
      2 * (250 * Real.pi ^ 2 * a) / 7 at hBA
    have hmul : 250 * Real.pi ^ 2 * (∫ t : ISet, (vFun t) ^ 5 * (y t) ^ 8 ∂mu) =
        250 * Real.pi ^ 2 * (2 * a / 7) := by linarith
    exact mul_left_cancel₀ hpi_pos.ne' hmul
  have h0 : (∫ t : ISet, N t ∂mu) = x 0 := by
    have hm0 := hmodes 0
    simp only [Nat.cast_zero, zero_add, one_mul] at hm0
    change (∫ t : ISet, N t ∂mu) = cfFun W 0
    rw [hm0]
    dsimp only [cfFun]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [UFun_zero_eval, mul_one]
  have h1 : (∫ t : ISet, t.val * N t ∂mu) = x 1 := by
    have hm1 := hmodes 1
    simp only [Nat.cast_one] at hm1
    have hcf1 : cfFun N 1 = 2 * ∫ t : ISet, t.val * N t ∂mu := by
      dsimp only [cfFun]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [UFun_one_eval]; ring
    rw [hcf1] at hm1
    change _ = cfFun W 1; linarith
  have hN_cont : Continuous N := continuous_ns W
  have h2 : (∫ t : ISet, (t.val) ^ 2 * N t ∂mu) = (x 0 + 3 * x 2) / 4 := by
    have hm2 := hmodes 2
    simp only [Nat.cast_ofNat] at hm2
    have hcf2 : cfFun N 2 = 4 * (∫ t : ISet, (t.val) ^ 2 * N t ∂mu) - (∫ t : ISet, N t ∂mu) := by
      dsimp only [cfFun]
      have hrew : (fun t : ISet => N t * UFun 2 t) = fun t => 4 * ((t.val) ^ 2 * N t) - N t := by
        ext t; rw [UFun_two_eval]; ring
      have hi1 : Integrable (fun t : ISet => 4 * ((t.val) ^ 2 * N t)) mu :=
        integrable_mu_of_continuous (by fun_prop)
      have hi2 : Integrable (fun t : ISet => N t) mu :=
        integrable_mu_of_continuous hN_cont
      rw [hrew, integral_sub hi1 hi2, integral_const_mul]
    rw [hcf2, h0] at hm2
    change _ = (x 0 + 3 * cfFun W 2) / 4; linarith
  have hvw : (∫ t : ISet, vFun t * W t ∂mu) = x 0 / 2 + x 1 / 4 := by
    have hrew : (fun t : ISet => vFun t * W t) =
        fun t => (1 / 2 : ℝ) * (W t * UFun 0 t) + (1 / 4 : ℝ) * (W t * UFun 1 t) := by
      ext t; dsimp only [vFun]; rw [UFun_zero_eval, UFun_one_eval]; ring
    have hi0 : Integrable (fun t : ISet => (1 / 2 : ℝ) * (W t * UFun 0 t)) mu :=
      integrable_mu_of_continuous (by have := W.continuous; have := continuous_U 0; fun_prop)
    have hi1 : Integrable (fun t : ISet => (1 / 4 : ℝ) * (W t * UFun 1 t)) mu :=
      integrable_mu_of_continuous (by have := W.continuous; have := continuous_U 1; fun_prop)
    rw [hrew, integral_add hi0 hi1, integral_const_mul, integral_const_mul]
    change (1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 = _; ring
  have hBdd_all : ∀ f ∈ ({(Subtype.val : ISet → ℝ), (W : ISet → ℝ), y} : Set (ISet → ℝ)),
      Measurable f ∧ ∃ M : ℝ, ∀ t : ISet, |f t| ≤ M := by
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨continuous_subtype_val.measurable, 1, fun t => abs_le.mpr ⟨t.property.1, t.property.2⟩⟩
    · exact ⟨W.continuous.measurable, 87 / 25, fun t => by rw [abs_of_nonneg (hband t).1]; exact hW_le_87 t⟩
    · exact ⟨(Route256Part02Helpers.continuous_YY_t c).measurable, 87 / 25,
        fun t => by rw [abs_of_nonneg (hy_nn t)]; exact le_trans (hy_le_W t) (hW_le_87 t)⟩
  have hpt_all : ∀ t : ISet, -1 ≤ t.val ∧ t.val ≤ 1 ∧ 0 ≤ y t ∧
      W t = y t + (vFun t) ^ 4 * (y t) ^ 5 ∧ (1 - vFun t) * W t ≤ 12 / 25 :=
    fun t => ⟨t.property.1, t.property.2, hy_nn t, hW_eq t, (hband t).2.2⟩
  have h0' : (∫ s : ISet, 5 * ((1 + s.val) / 2) * (y s) ^ 3 ∂mu) = x 0 := by
    convert h0 using 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => (hN_eq t).symm)
  have h1' : (∫ s : ISet, s.val * (5 * ((1 + s.val) / 2) * (y s) ^ 3) ∂mu) = x 1 := by
    convert h1 using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [← hN_eq t]
  have h2' : (∫ s : ISet, (s.val) ^ 2 * (5 * ((1 + s.val) / 2) * (y s) ^ 3) ∂mu) = (x 0 + 3 * x 2) / 4 := by
    convert h2 using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [← hN_eq t]
  have hmom := Conjectures.Tfc.Q4CandidateSourceMoments ISet mu Subtype.val W y x hBdd_all hpt_all
    h0' h1' h2' hvw hb_eq ha_cap
  obtain ⟨hN2_raw, hx03x2, hx1sq, hx0cube, hlin6, hpoly8⟩ := hmom
  have hN2 : (∫ t : ISet, (N t) ^ 2 ∂mu) ≤ (63 / 20 : ℝ) * (45 * a / 7) := by
    have heqL : (∫ t : ISet, (N t) ^ 2 ∂mu) = ∫ s : ISet, (5 * ((1 + s.val) / 2) * (y s) ^ 3) ^ 2 ∂mu :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; rw [hN_eq t])
    rw [heqL]; exact hN2_raw
  -- Parseval identities for S = ∫ W * N and T = ∫ N^2
  let NField : FieldT := ⟨N, continuous_ns W⟩
  have hNField_cf (k : ℕ) : cfFun NField k = ((k : ℝ) + 1) * cfFun W k := (hmodes k).symm
  have hT_parse := parseval_field NField
  have hT_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (cfFun W k) ^ 2) := by
    refine hT_parse.1.congr fun k => ?_
    rw [hNField_cf k, mul_pow]
  have hT_eq : (∫ t : ISet, (N t) ^ 2 ∂mu) = ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * (cfFun W k) ^ 2 := by
    change (∫ t : ISet, (NField t) ^ 2 ∂mu) = _
    rw [← hT_parse.2]
    refine tsum_congr fun k => ?_
    rw [hNField_cf k, mul_pow]
  have hS_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) * (cfFun W k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hT_sum
    have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hS_eq_tsum : (∫ t : ISet, W t * N t ∂mu) = ∑' k : ℕ, ((k : ℝ) + 1) * (cfFun W k) ^ 2 := by
    have hinner : (∫ t : ISet, W t * N t ∂mu) = ⟪(toH W).val, (toH NField).val⟫_ℝ :=
      (inner_toLpC W NField).symm
    rw [hinner, inner_HSpace_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [hBasis_repr_apply, hBasis_repr_apply]
    change ⟪U_Lp k, toLpC W⟫_ℝ * ⟪U_Lp k, toLpC NField⟫_ℝ = _
    rw [inner_toLpC_U, inner_toLpC_U, hNField_cf k]; ring
  have hS_eq_a : (∫ t : ISet, W t * N t ∂mu) = 45 * a / 7 := by
    have hrew : (fun t : ISet => W t * N t) =
        fun t => 5 * (vFun t * (y t) ^ 4) + 5 * ((vFun t) ^ 5 * (y t) ^ 8) := by
      ext t; rw [hW_eq t, hN_eq t]; ring
    have hv_cont : Continuous vFun := (continuous_const.add continuous_subtype_val).div_const 2
    have hy_cont : Continuous y := Route256Part02Helpers.continuous_YY_t c
    have hi1 : Integrable (fun t : ISet => 5 * (vFun t * (y t) ^ 4)) mu :=
      integrable_mu_of_continuous (by fun_prop)
    have hi2 : Integrable (fun t : ISet => 5 * ((vFun t) ^ 5 * (y t) ^ 8)) mu :=
      integrable_mu_of_continuous (by fun_prop)
    rw [hrew, integral_add hi1 hi2, integral_const_mul, integral_const_mul, hb_eq]
    change 5 * a + 5 * (2 * a / 7) = 45 * a / 7; ring
  have hS_tsum_a : (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun W k) ^ 2) = 45 * a / 7 := by
    rw [← hS_eq_tsum, hS_eq_a]
  have hN_nn (t : ISet) : 0 ≤ N t := by
    rw [hN_eq t]; have := (vFun_bounds t).1; have := hy_nn t; positivity
  -- Energy low-3 bound (kind 4)
  have henergy_low3 : (cfFun W 0) ^ 2 + 2 * (cfFun W 1) ^ 2 + 3 * (cfFun W 2) ^ 2 ≤ 45 * 41827 / 7000000 := by
    have hpart : ∑ k ∈ Finset.range 3, ((k : ℝ) + 1) * (cfFun W k) ^ 2 ≤
        ∑' k : ℕ, ((k : ℝ) + 1) * (cfFun W k) ^ 2 :=
      hS_sum.sum_le_tsum (Finset.range 3) fun k _ => by positivity
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hS_tsum_a] at hpart
    norm_num at hpart
    linarith
  -- Strict positivity of x 0
  have hx0_pos : 0 < cfFun W 0 := by
    have hx0_nn : 0 ≤ cfFun W 0 := by
      change 0 ≤ x 0; rw [← h0]; exact integral_nonneg hN_nn
    rcases hx0_nn.eq_or_lt with hzero | hpos
    · exfalso
      have ha_le : a ≤ (87 / 125 : ℝ) * x 0 := by
        rw [← h0, ← integral_const_mul]
        have hv_cont : Continuous vFun := (continuous_const.add continuous_subtype_val).div_const 2
        have hy_cont : Continuous y := Route256Part02Helpers.continuous_YY_t c
        refine integral_mono (integrable_mu_of_continuous (by fun_prop))
          (integrable_mu_of_continuous (by fun_prop)) fun t => ?_
        rw [hN_eq t]
        have hyle : y t ≤ 87 / 25 := le_trans (hy_le_W t) (hW_le_87 t)
        have h1 : vFun t * (y t) ^ 4 = (vFun t * (y t) ^ 3) * y t := by ring
        have h2 : (87 / 125 : ℝ) * (5 * vFun t * (y t) ^ 3) = (vFun t * (y t) ^ 3) * (87 / 25) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hyle (mul_nonneg (vFun_bounds t).1 (pow_nonneg (hy_nn t) 3))
      have ha_nn : 0 ≤ a := integral_nonneg fun t => mul_nonneg (vFun_bounds t).1 (pow_nonneg (hy_nn t) 4)
      have ha0 : a = 0 := by change 0 = x 0 at hzero; linarith
      have hS0 : (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun W k) ^ 2) = 0 := by rw [hS_tsum_a, ha0]; ring
      have hc0 : c = 0 := by
        funext i
        have hle : ((i.val : ℝ) + 1) * (cfFun W i.val) ^ 2 ≤ ∑' k : ℕ, ((k : ℝ) + 1) * (cfFun W k) ^ 2 :=
          hS_sum.le_tsum i.val fun k _ => by positivity
        rw [hS0] at hle
        have hsq0 : (cfFun W i.val) ^ 2 = 0 := by
          nlinarith [sq_nonneg (cfFun W i.val), (by positivity : (0 : ℝ) < (i.val : ℝ) + 1)]
        have hcf0 : cfFun W i.val = 0 := sq_eq_zero_iff.mp hsq0
        rw [← (field5_spec c).1 i]; exact hcf0
      exact hlegal.1 hc0
    · exact hpos
  -- Upper bound x 0 < 41 / 100 from Tf076GroundEmbed.physical_gap
  have hx0_lt : cfFun W 0 < 41 / 100 := by
    by_contra hge
    push Not at hge
    have hc0 : (41 / 100 : ℝ) ≤ c 0 := by
      have hspec0 := (field5_spec c).1 0
      change cfFun W 0 = c 0 at hspec0
      linarith
    have hgap := Tf076GroundEmbed.physical_gap c hlegal hc0
    have hcap : Route256Part02Helpers.AFun c ≤ 250 * Real.pi ^ 2 * Route256Part02Helpers.capConst := hc.1.2
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 / 72 := by positivity
    linarith
  -- |x 1| ≤ x 0 (kind 0)
  have habs_x1 : |cfFun W 1| ≤ cfFun W 0 := by
    change |x 1| ≤ x 0
    rw [abs_le, ← h0, ← h1]
    have hiN : Integrable (fun t : ISet => N t) mu := integrable_mu_of_continuous hN_cont
    have hitN : Integrable (fun t : ISet => t.val * N t) mu :=
      integrable_mu_of_continuous (by fun_prop)
    constructor
    · rw [← integral_neg]
      refine integral_mono hiN.neg hitN fun t => ?_
      have ht := t.property.1; have hnn := hN_nn t; nlinarith
    · refine integral_mono hitN hiN fun t => ?_
      have ht := t.property.2; have hnn := hN_nn t; nlinarith
  -- x 2 ≤ x 0 (kind 2)
  have hx2_le : cfFun W 2 ≤ cfFun W 0 := by
    have hle : (∫ t : ISet, (t.val) ^ 2 * N t ∂mu) ≤ ∫ t : ISet, N t ∂mu := by
      refine integral_mono
        (integrable_mu_of_continuous (by fun_prop))
        (integrable_mu_of_continuous hN_cont) fun t => ?_
      have ht2 : (t.val) ^ 2 ≤ 1 := by
        have := t.property.1; have := t.property.2; nlinarith
      nlinarith [hN_nn t]
    rw [h2, h0] at hle
    change x 2 ≤ x 0; linarith
  -- Quartic ratio bound (kind 7)
  have hquartic : 2 * (153 : ℝ) ^ 3 * (cfFun W 0) ^ 4 ≤
      625 * (28 : ℝ) ^ 3 *
        (3 * (cfFun W 0) ^ 2 + 4 * (cfFun W 1) ^ 2 + 3 * (cfFun W 2) ^ 2) ^ 3 := by
    have h4ST : 4 * (45 * a / 7) - (∫ t : ISet, (N t) ^ 2 ∂mu) ≤
        3 * (cfFun W 0) ^ 2 + 4 * (cfFun W 1) ^ 2 + 3 * (cfFun W 2) ^ 2 := by
      rw [← hS_tsum_a, hT_eq, ← tsum_mul_left, ← (hS_sum.mul_left 4).tsum_sub hT_sum]
      have hdiff_sum : Summable (fun k : ℕ => 4 * (((k : ℝ) + 1) * (cfFun W k) ^ 2) -
          ((k : ℝ) + 1) ^ 2 * (cfFun W k) ^ 2) := (hS_sum.mul_left 4).sub hT_sum
      rw [← hdiff_sum.sum_add_tsum_nat_add 3]
      have htail_le : (∑' n : ℕ, (4 * ((((n + 3 : ℕ) : ℝ) + 1) * (cfFun W (n + 3)) ^ 2) -
          (((n + 3 : ℕ) : ℝ) + 1) ^ 2 * (cfFun W (n + 3)) ^ 2)) ≤ 0 := by
        refine tsum_nonpos fun n => ?_
        set m : ℝ := ((n + 3 : ℕ) : ℝ) + 1
        have hge4 : (4 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 4 ≤ n + 3 + 1)
        have hfac : 4 * (m * (cfFun W (n + 3)) ^ 2) - m ^ 2 * (cfFun W (n + 3)) ^ 2 =
            -(m * (m - 4) * (cfFun W (n + 3)) ^ 2) := by ring
        rw [hfac]
        have hm0 : 0 ≤ m := by linarith
        have hm4 : 0 ≤ m - 4 := by linarith
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hm0 hm4) (sq_nonneg _))
      have hhead : (∑ k ∈ Finset.range 3, (4 * (((k : ℝ) + 1) * (cfFun W k) ^ 2) -
          ((k : ℝ) + 1) ^ 2 * (cfFun W k) ^ 2)) =
          3 * (cfFun W 0) ^ 2 + 4 * (cfFun W 1) ^ 2 + 3 * (cfFun W 2) ^ 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num; ring
      linarith
    have ha_quad : (153 : ℝ) * a ≤
        28 * (3 * (cfFun W 0) ^ 2 + 4 * (cfFun W 1) ^ 2 + 3 * (cfFun W 2) ^ 2) := by
      linarith
    have hx0_a3 : 2 * (cfFun W 0) ^ 4 ≤ 625 * a ^ 3 := by
      have bv : SourceMom.Bdd vFun := ⟨((continuous_const.add continuous_subtype_val).div_const 2).measurable,
        1, fun t => by rw [abs_of_nonneg (vFun_bounds t).1]; exact (vFun_bounds t).2⟩
      have by' : SourceMom.Bdd y := ⟨(Route256Part02Helpers.continuous_YY_t c).measurable,
        87 / 25, fun t => by rw [abs_of_nonneg (hy_nn t)]; exact le_trans (hy_le_W t) (hW_le_87 t)⟩
      have hH4 := SourceMom.holder4 mu vFun y (fun _ => (1 : ℝ))
        (fun t => (vFun_bounds t).1) hy_nn bv by' (SourceMom.bdd_const 1)
      have hlhs : (∫ t : ISet, vFun t * (y t) ^ 3 * 1 ∂mu) = cfFun W 0 / 5 := by
        have hrew : (fun t : ISet => vFun t * (y t) ^ 3 * 1) = fun t => (1 / 5 : ℝ) * N t := by
          ext t; rw [hN_eq t]; ring
        rw [hrew, integral_const_mul, h0]; change (1 / 5 : ℝ) * cfFun W 0 = _; ring
      have hrhs : (∫ t : ISet, vFun t * (1 : ℝ) ^ 4 ∂mu) = 1 / 2 := by
        simp only [one_pow, mul_one]; exact Tf076GroundEmbed.v_integral
      rw [hlhs, hrhs] at hH4
      rw [abs_of_pos (div_pos hx0_pos (by norm_num : (0 : ℝ) < 5))] at hH4
      change (cfFun W 0 / 5) ^ 4 ≤ a ^ 3 * (1 / 2) at hH4
      linarith [show (cfFun W 0 / 5) ^ 4 = (cfFun W 0) ^ 4 / 625 by ring]
    have ha_nn : 0 ≤ a := integral_nonneg fun t => mul_nonneg (vFun_bounds t).1 (pow_nonneg (hy_nn t) 4)
    have hcube := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 153) ha_nn) ha_quad 3
    rw [mul_pow, mul_pow] at hcube
    calc 2 * (153 : ℝ) ^ 3 * (cfFun W 0) ^ 4
        = (153 : ℝ) ^ 3 * (2 * (cfFun W 0) ^ 4) := by ring
      _ ≤ (153 : ℝ) ^ 3 * (625 * a ^ 3) := mul_le_mul_of_nonneg_left hx0_a3 (by positivity)
      _ = 625 * ((153 : ℝ) ^ 3 * a ^ 3) := by ring
      _ ≤ 625 * ((28 : ℝ) ^ 3 * (3 * (cfFun W 0) ^ 2 + 4 * (cfFun W 1) ^ 2 + 3 * (cfFun W 2) ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = _ := by ring
  -- Kind 8 bound via hpoly8 + integral_v_quartic_eq
  have hpoly8' : ∀ p0 p1 p2 : Int,
      2000000000000000000 * |(p0 : ℝ) * cfFun W 0 + 2 * (p1 : ℝ) * cfFun W 1 + 3 * (p2 : ℝ) * cfFun W 2| ^ 4 ≤
      625 * (41827 : ℝ) ^ 3 * ((polyV4Two p0 p1 p2 : Int) : ℝ) := by
    intro p0 p1 p2
    let pVec : Fin 3 → ℝ := fun i => match i.val with | 0 => (p0 : ℝ) | 1 => (p1 : ℝ) | _ => (p2 : ℝ)
    have hp := hpoly8 pVec
    change |(p0 : ℝ) * cfFun W 0 + 2 * (p1 : ℝ) * cfFun W 1 + 3 * (p2 : ℝ) * cfFun W 2| ^ 4 ≤
      625 * (41827 / 1000000 : ℝ) ^ 3 *
        (∫ t : ISet, vFun t * ((p0 : ℝ) + 2 * (p1 : ℝ) * t.val + (p2 : ℝ) * (4 * (t.val) ^ 2 - 1)) ^ 4 ∂mu) at hp
    rw [integral_v_quartic_eq (p0 : ℝ) (p1 : ℝ) (p2 : ℝ), ← polyV4Two_cast p0 p1 p2] at hp
    have hscale : 625 * (41827 / 1000000 : ℝ) ^ 3 * (((polyV4Two p0 p1 p2 : Int) : ℝ) / 2) * 2000000000000000000 =
        625 * (41827 : ℝ) ^ 3 * ((polyV4Two p0 p1 p2 : Int) : ℝ) := by ring
    have hmul := mul_le_mul_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2000000000000000000)
    rw [hscale] at hmul
    linarith
  exact ⟨hx0_pos, hx0_lt, habs_x1, hx03x2, hx2_le, hx1sq, henergy_low3, hx0cube, hlin6, hquartic, hpoly8'⟩

/-! ### Section 4: Root Box Containment and checkMoment Soundness -/

theorem minSet_mem_rootBox {c : Fin 5 → ℝ} (hc : c ∈ Tf076GroundEmbed.candSet) :
    inBox rootBox (fun i : Fin 3 => cfFun (field5 c) i.val) := by
  have hf := minSet_moment_facts hc
  set x0 := cfFun (field5 c) 0
  set x1 := cfFun (field5 c) 1
  set x2 := cfFun (field5 c) 2
  have hx0_pos : 0 < x0 := hf.x0_pos
  have hx1_sq : x1 ^ 2 ≤ x0 ^ 2 := by
    have := abs_le.mp hf.abs_x1_le; nlinarith
  have hx2_sq : x2 ^ 2 ≤ x0 ^ 2 := by
    have h1 := hf.x0_add_3x2_nn
    have h2 := hf.x2_le_x0
    nlinarith
  have hq_le : 3 * x0 ^ 2 + 4 * x1 ^ 2 + 3 * x2 ^ 2 ≤ 10 * x0 ^ 2 := by linarith
  have hq_nn : 0 ≤ 3 * x0 ^ 2 + 4 * x1 ^ 2 + 3 * x2 ^ 2 := by positivity
  have hq_cube : (3 * x0 ^ 2 + 4 * x1 ^ 2 + 3 * x2 ^ 2) ^ 3 ≤ (10 * x0 ^ 2) ^ 3 :=
    pow_le_pow_left₀ hq_nn hq_le 3
  have hx0_lo : (1 / 64 : ℝ) ≤ x0 := by
    have h1 := hf.quartic_ratio
    have h2 : 2 * (153 : ℝ) ^ 3 * x0 ^ 4 ≤ 625 * (28 : ℝ) ^ 3 * (10 * x0 ^ 2) ^ 3 :=
      le_trans h1 (mul_le_mul_of_nonneg_left hq_cube (by positivity))
    have hx04_pos : 0 < x0 ^ 4 := pow_pos hx0_pos 4
    have h3 : 2 * (153 : ℝ) ^ 3 ≤ 625 * (28 : ℝ) ^ 3 * 1000 * x0 ^ 2 := by
      have hmul : (2 * (153 : ℝ) ^ 3) * x0 ^ 4 ≤ (625 * (28 : ℝ) ^ 3 * 1000 * x0 ^ 2) * x0 ^ 4 := by
        linarith [show 625 * (28 : ℝ) ^ 3 * (10 * x0 ^ 2) ^ 3 = (625 * (28 : ℝ) ^ 3 * 1000 * x0 ^ 2) * x0 ^ 4 by ring]
      exact le_of_mul_le_mul_right hmul hx04_pos
    nlinarith
  have hx0_hi : x0 ≤ 27 / 64 := by linarith [hf.x0_lt_41_100]
  have he := hf.energy_low3_le
  have hx1_bd : -(25 / 64 : ℝ) ≤ x1 ∧ x1 ≤ 25 / 64 := by
    have hsq : x1 ^ 2 ≤ (25 / 64 : ℝ) ^ 2 := by nlinarith [sq_nonneg x0, sq_nonneg x2]
    exact ⟨by nlinarith, by nlinarith⟩
  have hx2_bd : -(20 / 64 : ℝ) ≤ x2 ∧ x2 ≤ 20 / 64 := by
    have hsq : x2 ^ 2 ≤ (20 / 64 : ℝ) ^ 2 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
    exact ⟨by nlinarith, by nlinarith⟩
  dsimp only [inBox, rootBox]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1600000 in
theorem checkMoment_sound (b : Box) (kind : Nat) (p0 p1 p2 : Int)
    (hchk : checkMoment b kind p0 p1 p2 = true)
    {c : Fin 5 → ℝ} (hc : c ∈ Tf076GroundEmbed.candSet)
    (hmem : inBox b (fun i : Fin 3 => cfFun (field5 c) i.val)) : False := by
  have hf := minSet_moment_facts hc
  set sm := max b.s0 (max b.s1 b.s2)
  set S : Int := Int.ofNat (Nat.pow 2 sm)
  set L0 : Int := b.l0 * Int.ofNat (Nat.pow 2 (sm - b.s0))
  set U0 : Int := b.u0 * Int.ofNat (Nat.pow 2 (sm - b.s0))
  set L1 : Int := b.l1 * Int.ofNat (Nat.pow 2 (sm - b.s1))
  set U1 : Int := b.u1 * Int.ofNat (Nat.pow 2 (sm - b.s1))
  set L2 : Int := b.l2 * Int.ofNat (Nat.pow 2 (sm - b.s2))
  set U2 : Int := b.u2 * Int.ofNat (Nat.pow 2 (sm - b.s2))
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    dsimp only [S]; rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
  have hpow_eq (s : Nat) (hs : s ≤ sm) : (2 : ℝ) ^ s * ((Int.ofNat (Nat.pow 2 (sm - s)) : Int) : ℝ) = (S : ℝ) := by
    dsimp only [S]; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, nat_pow_eq, nat_pow_eq]
    push_cast; rw [← pow_add, show s + (sm - s) = sm by omega]
  set x0 := cfFun (field5 c) 0
  set x1 := cfFun (field5 c) 1
  set x2 := cfFun (field5 c) 2
  set X0 : ℝ := (S : ℝ) * x0
  set X1 : ℝ := (S : ℝ) * x1
  set X2 : ℝ := (S : ℝ) * x2
  obtain ⟨hl0, hu0, hl1, hu1, hl2, hu2⟩ := hmem
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hl0 hu0 hl1 hu1 hl2 hu2
  have hX0 : (L0 : ℝ) ≤ X0 ∧ X0 ≤ (U0 : ℝ) := by
    have hp := hpow_eq b.s0 (le_max_left _ _)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ b.s0 := by positivity
    have hf0 : (0 : ℝ) < ((Int.ofNat (Nat.pow 2 (sm - b.s0)) : Int) : ℝ) := by
      rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
    dsimp only [L0, U0, X0]; rw [Int.cast_mul, Int.cast_mul, ← hp]
    constructor
    · have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hl0) hf0.le; linarith
    · have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h2).mp hu0) hf0.le; linarith
  have hX1 : (L1 : ℝ) ≤ X1 ∧ X1 ≤ (U1 : ℝ) := by
    have hp := hpow_eq b.s1 (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 : (0 : ℝ) < (2 : ℝ) ^ b.s1 := by positivity
    have hf1 : (0 : ℝ) < ((Int.ofNat (Nat.pow 2 (sm - b.s1)) : Int) : ℝ) := by
      rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
    dsimp only [L1, U1, X1]; rw [Int.cast_mul, Int.cast_mul, ← hp]
    constructor
    · have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hl1) hf1.le; linarith
    · have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h2).mp hu1) hf1.le; linarith
  have hX2 : (L2 : ℝ) ≤ X2 ∧ X2 ≤ (U2 : ℝ) := by
    have hp := hpow_eq b.s2 (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : (0 : ℝ) < (2 : ℝ) ^ b.s2 := by positivity
    have hf2 : (0 : ℝ) < ((Int.ofNat (Nat.pow 2 (sm - b.s2)) : Int) : ℝ) := by
      rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
    dsimp only [L2, U2, X2]; rw [Int.cast_mul, Int.cast_mul, ← hp]
    constructor
    · have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hl2) hf2.le; linarith
    · have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h2).mp hu2) hf2.le; linarith
  have hX0_pos : 0 < X0 := mul_pos hS_pos hf.x0_pos
  dsimp only [checkMoment] at hchk
  match kind with
  | 0 =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have habs := abs_le.mp hf.abs_x1_le
    have hX1_lo : -X0 ≤ X1 := by dsimp only [X0, X1]; nlinarith
    have hX1_hi : X1 ≤ X0 := by dsimp only [X0, X1]; nlinarith
    rcases hchk with hgt | hlt
    · have : (U0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hgt
      linarith
    · have : (U1 : ℝ) < -(U0 : ℝ) := by exact_mod_cast hlt
      linarith
  | 1 =>
    simp only [decide_eq_true_eq] at hchk
    have hlt : (U0 : ℝ) + 3 * (U2 : ℝ) < 0 := by exact_mod_cast hchk
    have hnn : 0 ≤ X0 + 3 * X2 := by dsimp only [X0, X2]; nlinarith [hf.x0_add_3x2_nn]
    linarith
  | 2 =>
    simp only [decide_eq_true_eq] at hchk
    have hgt : (U0 : ℝ) < (L2 : ℝ) := by exact_mod_cast hchk
    have hle : X2 ≤ X0 := by dsimp only [X0, X2]; nlinarith [hf.x2_le_x0]
    linarith
  | 3 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨_, _⟩, hgt⟩ := hchk
    have hgtR : (U0 : ℝ) * ((U0 : ℝ) + 3 * (U2 : ℝ)) < 4 * (minSqInt L1 U1 : ℝ) := by exact_mod_cast hgt
    have hmin1 := minSqInt_le hX1.1 hX1.2
    have hX03_nn : 0 ≤ X0 + 3 * X2 := by dsimp only [X0, X2]; nlinarith [hf.x0_add_3x2_nn]
    have hsq : 4 * X1 ^ 2 ≤ X0 * (X0 + 3 * X2) := by
      have h4 := hf.four_x1_sq_le
      have hS2 : (0 : ℝ) ≤ (S : ℝ) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_left h4 hS2
      dsimp only [X0, X1, X2]; linarith
    have hprod : X0 * (X0 + 3 * X2) ≤ (U0 : ℝ) * ((U0 : ℝ) + 3 * (U2 : ℝ)) :=
      mul_le_mul hX0.2 (by linarith) hX03_nn (le_trans hX0_pos.le hX0.2)
    linarith
  | 4 =>
    simp only [decide_eq_true_eq] at hchk
    have hgtR : 45 * 41827 * (S : ℝ) * (S : ℝ) <
        7000000 * (((max 0 L0 : Int) : ℝ) * ((max 0 L0 : Int) : ℝ) +
          2 * (minSqInt L1 U1 : ℝ) + 3 * (minSqInt L2 U2 : ℝ)) := by exact_mod_cast hchk
    have hx0ms : ((max 0 L0 : Int) : ℝ) * ((max 0 L0 : Int) : ℝ) ≤ X0 ^ 2 := by
      rw [Int.cast_max, Int.cast_zero]
      have h1 : 0 ≤ max (0 : ℝ) (L0 : ℝ) := le_max_left _ _
      have h2 : max (0 : ℝ) (L0 : ℝ) ≤ X0 := max_le hX0_pos.le hX0.1
      nlinarith
    have hx1ms := minSqInt_le hX1.1 hX1.2
    have hx2ms := minSqInt_le hX2.1 hX2.2
    have he := hf.energy_low3_le
    have hsum : 7000000 * (X0 ^ 2 + 2 * X1 ^ 2 + 3 * X2 ^ 2) ≤ 45 * 41827 * (S : ℝ) * (S : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left he (sq_nonneg (S : ℝ))
      dsimp only [X0, X1, X2]; linarith
    linarith
  | 5 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hL0p, hgt⟩ := hchk
    have hL0R : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast hL0p
    have hgtR : 125 * (2 * (U0 : ℝ) + (U1 : ℝ)) * (41827 * 41827) * ((S : ℝ) * (S : ℝ)) <
        4000000000000 * ((L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ)) := by exact_mod_cast hgt
    have hL3 : (L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ) ≤ X0 ^ 3 := by
      have := pow_le_pow_left₀ hL0R.le hX0.1 3
      linarith [show (L0 : ℝ) ^ 3 = (L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ) by ring]
    have hcube := hf.cube_le
    have hS3 : (0 : ℝ) < (S : ℝ) ^ 3 := pow_pos hS_pos 3
    have hscaled : 4000000000000 * X0 ^ 3 ≤
        125 * (2 * X0 + X1) * (41827 * 41827) * ((S : ℝ) * (S : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hcube hS3.le
      dsimp only [X0, X1]
      linarith [show (S : ℝ) ^ 3 * (x0 / 5) ^ 3 = ((S : ℝ) * x0) ^ 3 / 125 by ring,
        show (S : ℝ) ^ 3 * ((x0 / 2 + x1 / 4) * (41827 / 1000000) ^ 2) =
          (2 * ((S : ℝ) * x0) + (S : ℝ) * x1) * (41827 * 41827) * ((S : ℝ) * (S : ℝ)) / 4000000000000 by ring]
    have hU : 2 * X0 + X1 ≤ 2 * (U0 : ℝ) + (U1 : ℝ) := by linarith
    have hU' : 125 * (2 * X0 + X1) * (41827 * 41827) * ((S : ℝ) * (S : ℝ)) ≤
        125 * (2 * (U0 : ℝ) + (U1 : ℝ)) * (41827 * 41827) * ((S : ℝ) * (S : ℝ)) := by
      nlinarith [sq_nonneg (S : ℝ)]
    linarith
  | 6 =>
    simp only [decide_eq_true_eq] at hchk
    have hgtR : 0 < -527 * (U0 : ℝ) - 1576 * (U1 : ℝ) + 375 * (L2 : ℝ) := by exact_mod_cast hchk
    have hl6 : -527 * x0 - 1576 * x1 + 375 * x2 ≤ 0 := by linarith [hf.lin6_le]
    have hX6 : -527 * X0 - 1576 * X1 + 375 * X2 ≤ 0 := by
      dsimp only [X0, X1, X2]; nlinarith
    linarith
  | 7 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hL0p, hgt⟩ := hchk
    set qmax : Int := 3 * maxSqInt L0 U0 + 4 * maxSqInt L1 U1 + 3 * maxSqInt L2 U2
    have hL0R : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast hL0p
    have hgtR : 625 * (28 * 28 * 28 : ℝ) * ((qmax : ℝ) * (qmax : ℝ) * (qmax : ℝ)) <
        2 * (153 * 153 * 153 : ℝ) * ((L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ)) * ((S : ℝ) * (S : ℝ)) := by
      exact_mod_cast hgt
    have hL4 : (L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ) ≤ X0 ^ 4 := by
      have := pow_le_pow_left₀ hL0R.le hX0.1 4
      linarith [show (L0 : ℝ) ^ 4 = (L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ) by ring]
    have hq_le : 3 * X0 ^ 2 + 4 * X1 ^ 2 + 3 * X2 ^ 2 ≤ (qmax : ℝ) := by
      dsimp only [qmax]; push_cast
      linarith [le_maxSqInt hX0.1 hX0.2, le_maxSqInt hX1.1 hX1.2, le_maxSqInt hX2.1 hX2.2]
    have hq3 : (3 * X0 ^ 2 + 4 * X1 ^ 2 + 3 * X2 ^ 2) ^ 3 ≤ (qmax : ℝ) * (qmax : ℝ) * (qmax : ℝ) := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * X0 ^ 2 + 4 * X1 ^ 2 + 3 * X2 ^ 2) hq_le 3
      linarith [show (qmax : ℝ) ^ 3 = (qmax : ℝ) * (qmax : ℝ) * (qmax : ℝ) by ring]
    have hS6 : (0 : ℝ) ≤ (S : ℝ) ^ 6 := by positivity
    have hqr := mul_le_mul_of_nonneg_left hf.quartic_ratio hS6
    have hscaled : 2 * (153 * 153 * 153 : ℝ) * X0 ^ 4 * ((S : ℝ) * (S : ℝ)) ≤
        625 * (28 * 28 * 28 : ℝ) * (3 * X0 ^ 2 + 4 * X1 ^ 2 + 3 * X2 ^ 2) ^ 3 := by
      dsimp only [X0, X1, X2]
      linarith [show (S : ℝ) ^ 6 * (2 * (153 : ℝ) ^ 3 * x0 ^ 4) =
          2 * (153 * 153 * 153 : ℝ) * ((S : ℝ) * x0) ^ 4 * ((S : ℝ) * (S : ℝ)) by ring,
        show (S : ℝ) ^ 6 * (625 * (28 : ℝ) ^ 3 * (3 * x0 ^ 2 + 4 * x1 ^ 2 + 3 * x2 ^ 2) ^ 3) =
          625 * (28 * 28 * 28 : ℝ) * (3 * ((S : ℝ) * x0) ^ 2 + 4 * ((S : ℝ) * x1) ^ 2 + 3 * ((S : ℝ) * x2) ^ 2) ^ 3 by ring]
    have hL4' : 2 * (153 * 153 * 153 : ℝ) * ((L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ) * (L0 : ℝ)) * ((S : ℝ) * (S : ℝ)) ≤
        2 * (153 * 153 * 153 : ℝ) * X0 ^ 4 * ((S : ℝ) * (S : ℝ)) := by
      nlinarith [sq_nonneg (S : ℝ)]
    have hq3' : 625 * (28 * 28 * 28 : ℝ) * (3 * X0 ^ 2 + 4 * X1 ^ 2 + 3 * X2 ^ 2) ^ 3 ≤
        625 * (28 * 28 * 28 : ℝ) * ((qmax : ℝ) * (qmax : ℝ) * (qmax : ℝ)) := by
      nlinarith
    linarith
  | 8 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hmpos, hgt⟩ := hchk
    set w0 : Int := p0
    set w1 : Int := 2 * p1
    set w2 : Int := 3 * p2
    set lmin : Int := (if 0 < w0 then w0 * L0 else w0 * U0) +
                      (if 0 < w1 then w1 * L1 else w1 * U1) +
                      (if 0 < w2 then w2 * L2 else w2 * U2)
    set lmax : Int := (if 0 < w0 then w0 * U0 else w0 * L0) +
                      (if 0 < w1 then w1 * U1 else w1 * L1) +
                      (if 0 < w2 then w2 * U2 else w2 * L2)
    set mAbs : Int := if 0 < lmin then lmin else if lmax < 0 then -lmax else 0
    set pv : Int := polyV4Two p0 p1 p2
    have hterm_lo (w L U : Int) (X : ℝ) (hL : (L : ℝ) ≤ X) (hU : X ≤ (U : ℝ)) :
        ((if 0 < w then w * L else w * U : Int) : ℝ) ≤ (w : ℝ) * X := by
      split_ifs with hw
      · have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
        push_cast; nlinarith
      · have hwR : (w : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hw)
        push_cast; nlinarith
    have hterm_hi (w L U : Int) (X : ℝ) (hL : (L : ℝ) ≤ X) (hU : X ≤ (U : ℝ)) :
        (w : ℝ) * X ≤ ((if 0 < w then w * U else w * L : Int) : ℝ) := by
      split_ifs with hw
      · have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
        push_cast; nlinarith
      · have hwR : (w : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hw)
        push_cast; nlinarith
    set Lval : ℝ := (w0 : ℝ) * X0 + (w1 : ℝ) * X1 + (w2 : ℝ) * X2
    have hLmin_le : (lmin : ℝ) ≤ Lval := by
      dsimp only [lmin, Lval]
      rw [Int.cast_add, Int.cast_add]
      linarith [hterm_lo w0 L0 U0 X0 hX0.1 hX0.2, hterm_lo w1 L1 U1 X1 hX1.1 hX1.2, hterm_lo w2 L2 U2 X2 hX2.1 hX2.2]
    have hLmax_ge : Lval ≤ (lmax : ℝ) := by
      dsimp only [lmax, Lval]
      rw [Int.cast_add, Int.cast_add]
      linarith [hterm_hi w0 L0 U0 X0 hX0.1 hX0.2, hterm_hi w1 L1 U1 X1 hX1.1 hX1.2, hterm_hi w2 L2 U2 X2 hX2.1 hX2.2]
    have hmAbs_pos : (0 : ℝ) < (mAbs : ℝ) := by exact_mod_cast hmpos
    have hmAbs_le : (mAbs : ℝ) ≤ |Lval| := by
      dsimp only [mAbs] at hmpos ⊢
      split_ifs with h1 h2
      · exact le_trans hLmin_le (le_abs_self Lval)
      · push_cast; exact le_trans (neg_le_neg hLmax_ge) (neg_le_abs Lval)
      · omega
    have hm4_le : ((mAbs : ℝ) * (mAbs : ℝ)) * ((mAbs : ℝ) * (mAbs : ℝ)) ≤ |Lval| ^ 4 := by
      have := pow_le_pow_left₀ hmAbs_pos.le hmAbs_le 4
      linarith [show (mAbs : ℝ) ^ 4 = ((mAbs : ℝ) * (mAbs : ℝ)) * ((mAbs : ℝ) * (mAbs : ℝ)) by ring]
    have hLval_eq : |Lval| ^ 4 = (S : ℝ) ^ 4 * |(p0 : ℝ) * x0 + 2 * (p1 : ℝ) * x1 + 3 * (p2 : ℝ) * x2| ^ 4 := by
      have heq : Lval = (S : ℝ) * ((p0 : ℝ) * x0 + 2 * (p1 : ℝ) * x1 + 3 * (p2 : ℝ) * x2) := by
        dsimp only [Lval, w0, w1, w2, X0, X1, X2]; push_cast; ring
      rw [heq, abs_mul, abs_of_pos hS_pos, mul_pow]
    have hgtR : 625 * (41827 * 41827 * 41827 : ℝ) * (pv : ℝ) * (((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ))) <
        2000000000000000000 * (((mAbs : ℝ) * (mAbs : ℝ)) * ((mAbs : ℝ) * (mAbs : ℝ))) := by
      exact_mod_cast hgt
    have hp8 := mul_le_mul_of_nonneg_left (hf.poly8_le p0 p1 p2) (pow_nonneg hS_pos.le 4)
    have hscaled : 2000000000000000000 * |Lval| ^ 4 ≤
        625 * (41827 * 41827 * 41827 : ℝ) * (pv : ℝ) * (((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ))) := by
      rw [hLval_eq]
      dsimp only [pv]
      linarith [show (S : ℝ) ^ 4 * (625 * (41827 : ℝ) ^ 3 * ((polyV4Two p0 p1 p2 : Int) : ℝ)) =
          625 * (41827 * 41827 * 41827 : ℝ) * ((polyV4Two p0 p1 p2 : Int) : ℝ) *
            (((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ))) by ring]
    linarith
  | _ + 9 =>
    simp at hchk

end Tf076MomentSound

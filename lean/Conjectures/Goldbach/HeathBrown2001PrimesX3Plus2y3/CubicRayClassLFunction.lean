import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassBound
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.MitsuiPrimeIdealTheorem

/-!
# Ray-Class Hecke L-Functions in Z[2^(1/3)]

Defines the ray-class Hecke L-function `rayHeckeL χ j k s` for any modulus `M ≥ 1`,
ray character `χ : RayChar M`, and Grossencharacter frequencies `(j, k) : ℤ × ℤ`.

Main results:
1. Character multiplication/squaring (`RayChar.mul`, `RayChar.sq`, `sqShift`, `rayGrossenchar_sq`).
2. Absolute convergence and holomorphicity on `{Re(s) > 1}` (`summable_rayHeckeL`, `differentiableOn_rayHeckeL`).
3. Euler product (`tendsto_rayFiniteEulerProd`), nonvanishing on `{Re(s) > 1}` (`rayHeckeL_ne_zero_of_re_gt_one`),
   and 3-4-1 inequality (`rayHeckeL_three_four_one`).
4. Analytic / meromorphic continuation `rayHeckeLExt` to `{Re(s) > 2/3}` via discrete Abel summation
   using `sum_rayGrossenchar_bound` and `sum_rayGrossenchar_trivial_main`.
5. Nonvanishing on `Re(s) = 1` for all Case A pairs (`(χ.sq).isNontrivial ∨ (2*j + sqShift χ, 2*k) ≠ (0, 0) ∨ t ≠ 0`).
-/

namespace HeathBrown2001

open Complex Filter Topology BigOperators
open scoped Classical

/-! ## Section 1: Character Algebra and Squaring Identity -/

/-- Square of a ray-class character modulo `M`. -/
def RayChar.sq {M : ℕ} (χ : RayChar M) : RayChar M := χ.mul χ

lemma RayChar.sq_val {M : ℕ} (χ : RayChar M) (z : CubicInt) :
    χ.sq.val z = (χ.val z) ^ 2 := by
  change χ.val z * χ.val z = (χ.val z) ^ 2
  ring

lemma RayChar.val_neg_one_sq {M : ℕ} (χ : RayChar M) : (χ.val (-1)) ^ 2 = 1 := by
  rw [pow_two, ← χ.map_mul]; simp [χ.map_one]

lemma deltaOf_sq {M : ℕ} (χ : RayChar M) : deltaOf χ.sq = false := by
  unfold deltaOf
  rw [RayChar.sq_val, χ.val_neg_one_sq]
  simp only [decide_eq_false_iff_not]
  norm_num

/-- Integer carry `sqShift χ ∈ {0, 1}` satisfying `2 * thetaOf χ = sqShift χ + thetaOf χ.sq`. -/
noncomputable def sqShift {M : ℕ} (χ : RayChar M) : ℤ :=
  if 2 * thetaOf χ < 1 then 0 else 1

lemma thetaOf_nonneg {M : ℕ} (χ : RayChar M) : 0 ≤ thetaOf χ := by
  unfold thetaOf
  dsimp only
  split_ifs with h
  · exact div_nonneg (neg_nonneg.mpr h) (by positivity)
  · push Not at h
    have hle : (χ.val CubicInt.fundUnit).arg ≤ Real.pi := Complex.arg_le_pi _
    have hdiv : (χ.val CubicInt.fundUnit).arg / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

lemma thetaOf_lt_one {M : ℕ} (χ : RayChar M) : thetaOf χ < 1 := by
  unfold thetaOf
  dsimp only
  split_ifs with h
  · have hgt : -Real.pi < (χ.val CubicInt.fundUnit).arg := Complex.neg_pi_lt_arg _
    have hdiv : -(χ.val CubicInt.fundUnit).arg / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · push Not at h
    have hpos : 0 < (χ.val CubicInt.fundUnit).arg / (2 * Real.pi) := div_pos h (by positivity)
    linarith

lemma two_mul_thetaOf_eq {M : ℕ} (χ : RayChar M) :
    2 * thetaOf χ = (sqShift χ : ℝ) + thetaOf χ.sq := by
  have h1 := thetaOf_spec χ
  have h2 := thetaOf_spec χ.sq
  have hfu_cop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by
    have hfu : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; norm_num
    rw [hfu]; exact Nat.coprime_one_left M
  have hchi_ne : χ.val CubicInt.fundUnit ≠ 0 := by
    intro h0
    have hn := χ.norm_eq_one_of_coprime CubicInt.fundUnit hfu_cop
    rw [h0, norm_zero] at hn; norm_num at hn
  have he_eq : Complex.exp (I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ)) *
      Complex.exp (I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ)) =
      Complex.exp (I * ((2 * Real.pi * thetaOf χ.sq : ℝ) : ℂ)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hchi_ne)
    calc (χ.val CubicInt.fundUnit) ^ 2 *
          (Complex.exp (I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ)) *
            Complex.exp (I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ)))
        = (χ.val CubicInt.fundUnit * Complex.exp (I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ))) *
          (χ.val CubicInt.fundUnit * Complex.exp (I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ))) := by ring
      _ = 1 * 1 := by rw [h1]
      _ = 1 := mul_one 1
      _ = χ.sq.val CubicInt.fundUnit * Complex.exp (I * ((2 * Real.pi * thetaOf χ.sq : ℝ) : ℂ)) := h2.symm
      _ = (χ.val CubicInt.fundUnit) ^ 2 * Complex.exp (I * ((2 * Real.pi * thetaOf χ.sq : ℝ) : ℂ)) := by
          rw [RayChar.sq_val]
  have hexp_eq : Complex.exp (2 * Real.pi * I * ((2 * thetaOf χ - thetaOf χ.sq : ℝ) : ℂ)) = 1 := by
    have hrew : 2 * Real.pi * I * ((2 * thetaOf χ - thetaOf χ.sq : ℝ) : ℂ) =
        (I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ) + I * ((2 * Real.pi * thetaOf χ : ℝ) : ℂ)) -
        I * ((2 * Real.pi * thetaOf χ.sq : ℝ) : ℂ) := by push_cast; ring
    rw [hrew, Complex.exp_sub, Complex.exp_add, he_eq, div_self (Complex.exp_ne_zero _)]
  have hcomm : 2 * Real.pi * I * ((2 * thetaOf χ - thetaOf χ.sq : ℝ) : ℂ) =
      ((2 * thetaOf χ - thetaOf χ.sq : ℝ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [hcomm, Complex.exp_eq_one_iff] at hexp_eq
  rcases hexp_eq with ⟨m, hm⟩
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hsub_eq : ((2 * thetaOf χ - thetaOf χ.sq : ℝ) : ℂ) = (m : ℂ) :=
    mul_right_cancel₀ h2pi_ne hm
  have hsub_real : 2 * thetaOf χ - thetaOf χ.sq = (m : ℝ) := by
    have := congrArg Complex.re hsub_eq
    simpa using this
  have ht0 := thetaOf_nonneg χ
  have ht1 := thetaOf_lt_one χ
  have ht20 := thetaOf_nonneg χ.sq
  have ht21 := thetaOf_lt_one χ.sq
  unfold sqShift
  split_ifs with hlt
  · have hm0 : m = 0 := by
      have hm_lt : (m : ℝ) < 1 := by linarith
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
      have h1' : m < 1 := by exact_mod_cast hm_lt
      have h2' : -1 < m := by exact_mod_cast hm_gt
      omega
    subst hm0; simp at hsub_real ⊢; linarith
  · push Not at hlt
    have hm1 : m = 1 := by
      have hm_lt : (m : ℝ) < 2 := by linarith
      have hm_gt : (0 : ℝ) < (m : ℝ) := by linarith
      have h1' : m < 2 := by exact_mod_cast hm_lt
      have h2' : 0 < m := by exact_mod_cast hm_gt
      omega
    subst hm1; simp at hsub_real ⊢; linarith

/-- Squaring identity for `rayGrossenchar`:
    `(rayGrossenchar χ j k z)^2 = rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) z`. -/
theorem rayGrossenchar_sq {M : ℕ} (χ : RayChar M) (j k : ℤ) (z : CubicInt) :
    (rayGrossenchar χ j k z) ^ 2 = rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) z := by
  by_cases hz : z = 0
  · subst hz
    simp only [rayGrossenchar, grossencharReal, ↓reduceIte, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
  · unfold rayGrossenchar
    rw [mul_pow, RayChar.sq_val, deltaOf_sq]
    congr 1
    unfold grossencharReal
    simp only [hz, ↓reduceIte]
    rw [mul_pow, mul_pow]
    have hsign_sq : (if deltaOf χ = true then (if 0 < sigmaReal z then (1 : ℂ) else -1) else 1) ^ 2 = 1 := by
      cases deltaOf χ <;> split_ifs <;> norm_num
    rw [hsign_sq, show (if false = true then (if 0 < sigmaReal z then (1 : ℂ) else -1) else (1 : ℂ)) = 1 from rfl,
      one_mul, one_mul, ← zpow_natCast _ 2, ← zpow_mul, ← Complex.exp_nat_mul]
    have hk_eq : k * ((2 : ℕ) : ℤ) = 2 * k := by ring
    rw [hk_eq]
    congr 1
    have hcoeff : 2 * ((2 * Real.pi * ((j : ℝ) + thetaOf χ) - (k : ℝ) * phi0) / (3 * Real.log eps0)) =
        (2 * Real.pi * (((2 * j + sqShift χ : ℤ) : ℝ) + thetaOf χ.sq) - ((2 * k : ℤ) : ℝ) * phi0) /
          (3 * Real.log eps0) := by
      have hth := two_mul_thetaOf_eq χ
      push_cast
      rw [show 2 * (j : ℝ) + (sqShift χ : ℝ) + thetaOf χ.sq = 2 * (j : ℝ) + ((sqShift χ : ℝ) + thetaOf χ.sq) by ring, ← hth]
      ring
    have hcast : ((2 * ((2 * Real.pi * ((j : ℝ) + thetaOf χ) - (k : ℝ) * phi0) / (3 * Real.log eps0)) : ℝ) : ℂ) =
        (((2 * Real.pi * (((2 * j + sqShift χ : ℤ) : ℝ) + thetaOf χ.sq) - ((2 * k : ℤ) : ℝ) * phi0) /
          (3 * Real.log eps0) : ℝ) : ℂ) := by
      exact_mod_cast hcoeff
    congr 1
    calc ((2 : ℕ) : ℂ) * (I * (((2 * Real.pi * ((j : ℝ) + thetaOf χ) - (k : ℝ) * phi0) / (3 * Real.log eps0) : ℝ) : ℂ) *
            (Real.log (sigmaReal z ^ 2 / sigma1NormSq z) : ℂ))
        = I * (((2 * ((2 * Real.pi * ((j : ℝ) + thetaOf χ) - (k : ℝ) * phi0) / (3 * Real.log eps0)) : ℝ) : ℂ) *
            (Real.log (sigmaReal z ^ 2 / sigma1NormSq z) : ℂ)) := by push_cast; ring
      _ = I * ((((2 * Real.pi * (((2 * j + sqShift χ : ℤ) : ℝ) + thetaOf χ.sq) - ((2 * k : ℤ) : ℝ) * phi0) /
            (3 * Real.log eps0) : ℝ) : ℂ) * (Real.log (sigmaReal z ^ 2 / sigma1NormSq z) : ℂ)) := by rw [hcast]
      _ = I * (((2 * Real.pi * (((2 * j + sqShift χ : ℤ) : ℝ) + thetaOf χ.sq) - ((2 * k : ℤ) : ℝ) * phi0) /
            (3 * Real.log eps0) : ℝ) : ℂ) * (Real.log (sigmaReal z ^ 2 / sigma1NormSq z) : ℂ) := by ring

lemma rayGrossenchar_one {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    rayGrossenchar χ j k 1 = 1 := by
  unfold rayGrossenchar; rw [χ.map_one, one_mul]
  have h10 : (1 : CubicInt) ≠ 0 := by decide
  unfold grossencharReal; rw [ite_eq_right_iff.mpr (fun h => absurd h h10)]
  have hs0 : sigmaReal 1 = 1 := map_one _
  have hs1 : sigma1 1 = 1 := map_one _
  have hnsq : sigma1NormSq 1 = 1 := by unfold sigma1NormSq; rw [hs1, Complex.normSq_one]
  rw [hs0, hs1, hnsq]
  cases deltaOf χ <;> simp

lemma norm_rayGrossenchar_of_coprime {M : ℕ} (χ : RayChar M) (j k : ℤ) {z : CubicInt}
    (hz : z ≠ 0) (hcop : Nat.Coprime z.norm.natAbs M) :
    ‖rayGrossenchar χ j k z‖ = 1 := by
  unfold rayGrossenchar
  rw [norm_mul, χ.norm_eq_one_of_coprime z hcop, norm_grossencharReal _ _ _ hz, one_mul]

lemma rayGrossenchar_canonRep {M : ℕ} (χ : RayChar M) (j k : ℤ) (z : CubicInt) :
    rayGrossenchar χ j k (canonRep z) = rayGrossenchar χ j k z := by
  by_cases hz : z = 0
  · subst hz; rw [canonRep_zero]
  · exact rayGrossenchar_associated χ j k (canonRep_associated hz)

lemma rayGrossenchar_trivial_eq_of_not_isNontrivial {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (htriv : ¬ χ.isNontrivial) (z : CubicInt) :
    χ.val z = (RayChar.trivial M).val z := by
  by_cases hcop : Nat.Coprime z.norm.natAbs M
  · have hmem : cubicMod M z ∈ cubicUnitResidues M := by
      refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM z, ?_⟩
      exact (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp hcop
    have hval1 : χ.val (cubicMod M z) = 1 := by
      by_contra hne; exact htriv ⟨cubicMod M z, hmem, hne⟩
    rw [χ.periodic z (cubicMod M z) (cubicCongr_cubicMod z), hval1]
    unfold RayChar.trivial; dsimp only; split_ifs; rfl
  · rw [χ.eq_zero_of_not_coprime z hcop, (RayChar.trivial M).eq_zero_of_not_coprime z hcop]

lemma rayGrossenchar_eq_trivial_of_not_isNontrivial {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (htriv : ¬ χ.isNontrivial) (j k : ℤ) (z : CubicInt) :
    rayGrossenchar χ j k z = rayGrossenchar (RayChar.trivial M) j k z := by
  have hval : ∀ w : CubicInt, χ.val w = (RayChar.trivial M).val w :=
    rayGrossenchar_trivial_eq_of_not_isNontrivial hM htriv
  have hd : deltaOf χ = deltaOf (RayChar.trivial M) := by unfold deltaOf; rw [hval (-1)]
  have hth : thetaOf χ = thetaOf (RayChar.trivial M) := by unfold thetaOf; rw [hval CubicInt.fundUnit]
  unfold rayGrossenchar; rw [hval z, hd, hth]

/-! ## Section 2: Dirichlet Series `rayHeckeL` on `{Re(s) > 1}` -/

/-- Sum of `rayGrossenchar χ j k z` over all fundamental-domain elements of norm `n`. -/
noncomputable def rayIdealCoeff {M : ℕ} (χ : RayChar M) (j k : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ idealNormFinset n, rayGrossenchar χ j k z

lemma rayIdealCoeff_zero {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    rayIdealCoeff χ j k 0 = 0 := by
  unfold rayIdealCoeff; rw [idealNormFinset_zero, Finset.sum_empty]

lemma norm_rayIdealCoeff_le {M : ℕ} (χ : RayChar M) (j k : ℤ) (n : ℕ) :
    ‖rayIdealCoeff χ j k n‖ ≤ (idealNormCount n : ℝ) := by
  unfold rayIdealCoeff idealNormCount
  calc ‖∑ z ∈ idealNormFinset n, rayGrossenchar χ j k z‖
      ≤ ∑ z ∈ idealNormFinset n, ‖rayGrossenchar χ j k z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ idealNormFinset n, (1 : ℝ) := Finset.sum_le_sum (fun z _ => norm_rayGrossenchar_le_one χ j k z)
    _ = ((idealNormFinset n).card : ℝ) := by simp

private lemma biUnion_idealNormFinset_eq (N : ℕ) :
    (Finset.Icc 1 N).biUnion idealNormFinset = fundDomainFinset (N : ℝ) := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_Icc, idealNormFinset, Finset.mem_filter,
    mem_fundDomainFinset]
  constructor
  · rintro ⟨n, ⟨_, hnN⟩, ⟨hdom, _⟩, hnorm⟩
    refine ⟨hdom, ?_⟩
    have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
    have heq : (z.norm : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : z.norm = (n : ℤ))
    rw [heq]; exact_mod_cast hnN
  · rintro ⟨hdom, hle⟩
    have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
    have hleZ : z.norm ≤ (N : ℤ) := by exact_mod_cast hle
    have hna_pos : 1 ≤ z.norm.natAbs := by omega
    have hna_le : z.norm.natAbs ≤ N := by omega
    have hna_eq : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hpos.le
    have hle_na : (z.norm : ℝ) ≤ (z.norm.natAbs : ℝ) := by
      rw [← Int.cast_natCast, hna_eq]
    exact ⟨z.norm.natAbs, ⟨hna_pos, hna_le⟩, ⟨hdom, hle_na⟩, rfl⟩

lemma sum_Icc_rayIdealCoeff_eq {M : ℕ} (χ : RayChar M) (j k : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, rayIdealCoeff χ j k n =
      ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar χ j k z := by
  unfold rayIdealCoeff
  rw [← biUnion_idealNormFinset_eq N, Finset.sum_biUnion]
  intro a _ b _ hab
  simp only [Function.onFun, Finset.disjoint_left, idealNormFinset, Finset.mem_filter]
  intro z hza hzb
  exact hab (hza.2.symm.trans hzb.2)

/-- The ray-class Hecke L-function `L(s, χ, j, k) = ∑_{n ≥ 1} rayIdealCoeff χ j k n * n^(-s)`. -/
noncomputable def rayHeckeL {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)

theorem summable_rayHeckeL {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)) := by
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (summable_idealNormCount_rpow hs)
  intro n
  cases n with
  | zero => simp [rayIdealCoeff_zero]
  | succ m =>
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_rayIdealCoeff_le χ j k (m + 1)) (by positivity)

theorem differentiableOn_rayHeckeL {M : ℕ} (χ : RayChar M) (j k : ℤ) :
    DifferentiableOn ℂ (rayHeckeL χ j k) {s : ℂ | 1 < s.re} := by
  intro s0 hs0
  set σ : ℝ := (1 + s0.re) / 2
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [Set.mem_ofPred.mp hs0]
  have hσs : σ < s0.re := by dsimp only [σ]; linarith [Set.mem_ofPred.mp hs0]
  set r : ℝ := (s0.re - σ) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  set U : Set ℂ := Metric.ball s0 r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hs0U : s0 ∈ U := Metric.mem_ball_self hr_pos
  have hdiffU : DifferentiableOn ℂ (rayHeckeL χ j k) U := by
    unfold rayHeckeL
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_idealNormCount_rpow hσ1) ?_ hU_open ?_
    · intro n
      cases n with
      | zero =>
        simp only [rayIdealCoeff_zero, zero_mul]
        exact differentiableOn_const 0
      | succ m =>
        have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact (differentiableOn_const _).mul
          ((differentiable_id.neg.const_cpow (Or.inl hm_ne)).differentiableOn)
    · intro n s hsU
      cases n with
      | zero => simp [rayIdealCoeff_zero]
      | succ m =>
        have hdist : ‖s - s0‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hsU
        have hsre : σ < s.re := by
          have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by
            have := Complex.abs_re_le_norm (s - s0)
            simpa using this
          dsimp only [r] at hdist
          linarith [(abs_le.mp (h1.trans hdist.le)).1]
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re]
        calc ‖rayIdealCoeff χ j k (m + 1)‖ * ((m + 1 : ℕ) : ℝ) ^ (-s.re)
            ≤ (idealNormCount (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (norm_rayIdealCoeff_le χ j k (m + 1)) (by positivity)
          _ ≤ (idealNormCount (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-σ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)) (Nat.cast_nonneg _)
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs0U)).differentiableWithinAt

/-! ## Section 3: Euler Product and 3-4-1 Inequality for `rayHeckeL` -/

/-- Local Euler factor `(1 - rayGrossenchar χ j k π * N(π)^(-s))⁻¹`. -/
noncomputable def rayEulerFactor {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) (π : CubicInt) : ℂ :=
  (1 - rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-s))⁻¹

/-- Finite Euler product over a finite set `S` of canonical primes. -/
noncomputable def rayFiniteEulerProd {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) (S : Finset CubicInt) : ℂ :=
  ∏ π ∈ S, rayEulerFactor χ j k s π

lemma norm_rayEulerTerm_lt_one {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re)
    {π : CubicInt} (hπ : isCanonPrime π) :
    ‖rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-s)‖ < 1 := by
  have hgt1 : 1 < π.norm.natAbs := norm_natAbs_gt_one_of_isCanonPrime hπ
  have hpos : (0 : ℝ) < (π.norm.natAbs : ℝ) := by positivity
  have hgt1R : (1 : ℝ) < (π.norm.natAbs : ℝ) := by exact_mod_cast hgt1
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  calc ‖rayGrossenchar χ j k π‖ * (π.norm.natAbs : ℝ) ^ (-s.re)
      ≤ 1 * (π.norm.natAbs : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
    _ = (π.norm.natAbs : ℝ) ^ (-s.re) := one_mul _
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hgt1R (by linarith)

lemma rayTerm_canonRep_prod_pow {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) {S : Finset CubicInt}
    (hS : ∀ π ∈ S, isCanonPrime π) (e : CubicInt → ℕ) :
    rayGrossenchar χ j k (canonRep (∏ π ∈ S, π ^ (e π))) *
      ((canonRep (∏ π ∈ S, π ^ (e π))).norm.natAbs : ℂ) ^ (-s) =
    ∏ π ∈ S, (rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-s)) ^ (e π) := by
  rw [rayGrossenchar_canonRep, canonRep_norm_natAbs]
  induction S using Finset.induction_on with
  | empty =>
    simp [rayGrossenchar_one]
  | insert a t ha ih =>
    have ha_p : isCanonPrime a := hS a (Finset.mem_insert_self a t)
    have ht_p : ∀ q ∈ t, isCanonPrime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, rayGrossenchar_mul,
      CubicInt.norm_mul, Int.natAbs_mul, Nat.cast_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hpow : rayGrossenchar χ j k (a ^ (e a)) * ((a ^ (e a)).norm.natAbs : ℂ) ^ (-s) =
        (rayGrossenchar χ j k a * (a.norm.natAbs : ℂ) ^ (-s)) ^ (e a) := by
      induction (e a) with
      | zero => simp [rayGrossenchar_one]
      | succ m ihm =>
        rw [pow_succ, pow_succ, rayGrossenchar_mul, CubicInt.norm_mul, Int.natAbs_mul, Nat.cast_mul,
          ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Complex.ofReal_natCast, Complex.ofReal_natCast]
        calc (rayGrossenchar χ j k (a ^ m) * rayGrossenchar χ j k a) *
              (((a ^ m).norm.natAbs : ℂ) ^ (-s) * (a.norm.natAbs : ℂ) ^ (-s))
            = (rayGrossenchar χ j k (a ^ m) * ((a ^ m).norm.natAbs : ℂ) ^ (-s)) *
              (rayGrossenchar χ j k a * (a.norm.natAbs : ℂ) ^ (-s)) := by ring
          _ = (rayGrossenchar χ j k a * (a.norm.natAbs : ℂ) ^ (-s)) ^ m *
              (rayGrossenchar χ j k a * (a.norm.natAbs : ℂ) ^ (-s)) := by rw [ihm]
    calc (rayGrossenchar χ j k (a ^ (e a)) * rayGrossenchar χ j k (∏ q ∈ t, q ^ (e q))) *
          (((a ^ (e a)).norm.natAbs : ℂ) ^ (-s) * ((∏ q ∈ t, q ^ (e q)).norm.natAbs : ℂ) ^ (-s))
        = (rayGrossenchar χ j k (a ^ (e a)) * ((a ^ (e a)).norm.natAbs : ℂ) ^ (-s)) *
          (rayGrossenchar χ j k (∏ q ∈ t, q ^ (e q)) * ((∏ q ∈ t, q ^ (e q)).norm.natAbs : ℂ) ^ (-s)) := by ring
      _ = (rayGrossenchar χ j k a * (a.norm.natAbs : ℂ) ^ (-s)) ^ (e a) *
          ∏ q ∈ t, (rayGrossenchar χ j k q * (q.norm.natAbs : ℂ) ^ (-s)) ^ (e q) := by
        rw [hpow, ih ht_p]

/-- Finite product of absolutely convergent geometric series over a `Finset` (with norm summability). -/
private lemma hasSum_finset_prod_geometric_ray {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : Type*} [DecidableEq α] (S : Finset α) (u : α → 𝕜) (hu : ∀ a ∈ S, ‖u a‖ < 1) :
    HasSum (fun e : S → ℕ => ∏ a : S, (u a.1) ^ (e a)) (∏ a ∈ S, (1 - u a)⁻¹) ∧
    Summable (fun e : S → ℕ => ‖∏ a : S, (u a.1) ^ (e a)‖) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have huniq : Unique ((∅ : Finset α) → ℕ) :=
      { default := fun x => nomatch x.2
        uniq := fun f => funext fun x => nomatch x.2 }
    have := huniq
    constructor
    · simp
    · exact (hasSum_fintype (fun e : (∅ : Finset α) → ℕ => ‖∏ a : (∅ : Finset α), (u a.1) ^ (e a)‖)).summable
  | insert a s ha ih =>
    have hua : ‖u a‖ < 1 := hu a (Finset.mem_insert_self a s)
    have hus : ∀ b ∈ s, ‖u b‖ < 1 := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    obtain ⟨hs_sum, hs_abs⟩ := ih hus
    have ha_sum : HasSum (fun m : ℕ => (u a) ^ m) (1 - u a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hua
    have ha_abs : Summable (fun m : ℕ => ‖(u a) ^ m‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) hua
    let eqv : ℕ × (s → ℕ) ≃ (↑(insert a s) → ℕ) :=
      { toFun := fun p ⟨x, hx⟩ =>
          if h : x = a then p.1 else p.2 ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩
        invFun := fun g =>
          (g ⟨a, Finset.mem_insert_self a s⟩, fun ⟨x, hx⟩ => g ⟨x, Finset.mem_insert_of_mem hx⟩)
        left_inv := fun ⟨m, f⟩ => by
          ext1
          · simp
          · funext ⟨x, hx⟩
            have hne : x ≠ a := fun h => ha (h ▸ hx)
            simp [hne]
        right_inv := fun g => by
          funext ⟨x, hx⟩
          by_cases h : x = a
          · subst h; simp
          · simp [h] }
    have hprod_eqv : ∀ p : ℕ × (s → ℕ),
        (∏ b : ↑(insert a s), (u b.1) ^ (eqv p b)) = (u a) ^ p.1 * ∏ b : s, (u b.1) ^ (p.2 b) := by
      intro ⟨m, f⟩
      have hL : (∏ b : ↑(insert a s), (u b.1) ^ (eqv (m, f) b)) =
          ∏ x ∈ insert a s, (u x) ^ (if h : x ∈ insert a s then eqv (m, f) ⟨x, h⟩ else 0) := by
        rw [← Finset.prod_coe_sort (insert a s)]
        apply Finset.prod_congr rfl; intro ⟨x, hx⟩ _; simp [hx]
      rw [hL, Finset.prod_insert ha]
      have h1 : (if h : a ∈ insert a s then eqv (m, f) ⟨a, h⟩ else 0) = m := by simp [eqv]
      rw [h1]
      congr 1
      rw [← Finset.prod_coe_sort s]
      apply Finset.prod_congr rfl
      intro ⟨x, hx⟩ _
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      simp [eqv, hne, Finset.mem_insert_of_mem hx]
    have hnorm_prod_summable : Summable (fun p : ℕ × (s → ℕ) => ‖(u a) ^ p.1 * ∏ b : s, (u b.1) ^ (p.2 b)‖) := by
      have h1 := Summable.mul_of_nonneg ha_abs hs_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      convert h1 using 1
      ext p; rw [norm_mul]
    have hprod_summable : Summable (fun p : ℕ × (s → ℕ) => (u a) ^ p.1 * ∏ b : s, (u b.1) ^ (p.2 b)) :=
      hnorm_prod_summable.of_norm
    have hmul_sum : HasSum (fun p : ℕ × (↑s → ℕ) => (u a) ^ p.1 * ∏ b : ↑s, (u b.1) ^ (p.2 b))
        ((1 - u a)⁻¹ * ∏ b ∈ s, (1 - u b)⁻¹) :=
      HasSum.mul (f := fun m : ℕ => (u a) ^ m)
        (g := fun e : ↑s → ℕ => ∏ b : ↑s, (u b.1) ^ (e b)) ha_sum hs_sum hprod_summable
    have hfun : (fun e : ↑(insert a s) → ℕ => ∏ b : ↑(insert a s), (u b.1) ^ (e b)) ∘ eqv =
        (fun p : ℕ × (↑s → ℕ) => (u a) ^ p.1 * ∏ b : ↑s, (u b.1) ^ (p.2 b)) :=
      funext hprod_eqv
    have hfun_norm : (fun e : ↑(insert a s) → ℕ => ‖∏ b : ↑(insert a s), (u b.1) ^ (e b)‖) ∘ eqv =
        (fun p : ℕ × (↑s → ℕ) => ‖(u a) ^ p.1 * ∏ b : ↑s, (u b.1) ^ (p.2 b)‖) :=
      funext fun p => congrArg norm (hprod_eqv p)
    rw [Finset.prod_insert ha]
    constructor
    · exact (eqv.hasSum_iff (f := fun e : ↑(insert a s) → ℕ => ∏ b : ↑(insert a s), (u b.1) ^ (e b))).mp
        (hfun ▸ hmul_sum)
    · exact (eqv.summable_iff (f := fun e : ↑(insert a s) → ℕ => ‖∏ b : ↑(insert a s), (u b.1) ^ (e b)‖)).mp
        (hfun_norm ▸ hnorm_prod_summable)

/-- Expansion of `rayFiniteEulerProd` as an absolutely convergent sum over `S`-smooth ideals. -/
theorem rayFiniteEulerProd_eq_tsum {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re)
    (S : Finset CubicInt) (hS : ∀ π ∈ S, isCanonPrime π) :
    HasSum (fun e : S → ℕ =>
        rayGrossenchar χ j k (canonRep (∏ π : S, (π : CubicInt) ^ (e π))) *
        ((canonRep (∏ π : S, (π : CubicInt) ^ (e π))).norm.natAbs : ℂ) ^ (-s))
      (rayFiniteEulerProd χ j k s S) := by
  have hterm : ∀ e : S → ℕ,
      rayGrossenchar χ j k (canonRep (∏ π : S, (π : CubicInt) ^ (e π))) *
        ((canonRep (∏ π : S, (π : CubicInt) ^ (e π))).norm.natAbs : ℂ) ^ (-s) =
      ∏ π : S, (rayGrossenchar χ j k π * ((π : CubicInt).norm.natAbs : ℂ) ^ (-s)) ^ (e π) := by
    intro e
    let eExt : CubicInt → ℕ := fun π => if h : π ∈ S then e ⟨π, h⟩ else 0
    have hprod : ∏ π : S, (π : CubicInt) ^ (e π) = ∏ π ∈ S, π ^ (eExt π) := by
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl (fun π _ => ?_)
      simp [eExt, π.2]
    rw [hprod, rayTerm_canonRep_prod_pow χ j k s hS eExt, ← Finset.prod_attach S]
    refine Finset.prod_congr rfl (fun π _ => ?_)
    simp [eExt, π.2]
  simp_rw [hterm]
  exact (hasSum_finset_prod_geometric_ray S
    (fun π => rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-s))
    (fun π hπ => norm_rayEulerTerm_lt_one χ j k hs (hS π hπ))).1

/-- Convergence of the finite Euler product over `canonPrimesLe P` to `rayHeckeL χ j k s` for `Re(s) > 1`. -/
theorem tendsto_rayFiniteEulerProd {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun P : ℕ => rayFiniteEulerProd χ j k s (canonPrimesLe P))
      atTop (nhds (rayHeckeL χ j k s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum_tail := summable_idealNormCount_rpow hs
  have htail_tend : Tendsto (fun P : ℕ =>
      ∑' k : ℕ, (idealNormCount (k + (P + 1)) : ℝ) * ((k + (P + 1) : ℕ) : ℝ) ^ (-s.re))
      atTop (nhds 0) := by
    have h1 := hsum_tail.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun P : ℕ => (∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) -
        ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re))).sub
        (h1.comp (tendsto_add_atTop_nat 1))
      simpa using this
    refine h2.congr fun P => ?_
    have hsplit := hsum_tail.sum_add_tsum_nat_add (P + 1)
    linarith
  rcases (Metric.tendsto_atTop.mp htail_tend (ε / 2) (by linarith)) with ⟨P0, hP0⟩
  refine ⟨P0, fun P hP => ?_⟩
  have hS : ∀ π ∈ canonPrimesLe P, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
  have hE_hasSum := rayFiniteEulerProd_eq_tsum χ j k hs (canonPrimesLe P) hS
  rw [dist_eq_norm, ← hE_hasSum.tsum_eq]
  set tailVal : ℝ := ∑' k : ℕ, (idealNormCount (k + (P + 1)) : ℝ) * ((k + (P + 1) : ℕ) : ℝ) ^ (-s.re)
  set partialSum : ℂ := ∑ n ∈ Finset.range (P + 1), rayIdealCoeff χ j k n * (n : ℂ) ^ (-s)
  have hdiff_L : ‖rayHeckeL χ j k s - partialSum‖ ≤ tailVal := by
    have hsumL := summable_rayHeckeL χ j k hs
    have hsplit := hsumL.sum_add_tsum_nat_add (P + 1)
    have hsub : rayHeckeL χ j k s - partialSum =
        ∑' m : ℕ, rayIdealCoeff χ j k (m + (P + 1)) * ((m + (P + 1) : ℕ) : ℂ) ^ (-s) := by
      unfold rayHeckeL partialSum; linear_combination hsplit.symm
    rw [hsub]
    refine (norm_tsum_le_tsum_norm (hsumL.comp_injective (add_left_injective (P + 1))).norm).trans ?_
    refine Summable.tsum_le_tsum (fun m => ?_) (hsumL.comp_injective (add_left_injective (P + 1))).norm
      (hsum_tail.comp_injective (add_left_injective (P + 1)))
    have hpos : (0 : ℝ) < ((m + (P + 1) : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_rayIdealCoeff_le χ j k _) (by positivity)
  let Φ : (canonPrimesLe P → ℕ) → CubicInt := fun e => canonRep (∏ π : canonPrimesLe P, (π : CubicInt) ^ (e π))
  have hΦ_inj : Function.Injective Φ := by
    intro e₁ e₂ heq
    let e₁' : CubicInt → ℕ := fun π => if h : π ∈ canonPrimesLe P then e₁ ⟨π, h⟩ else 0
    let e₂' : CubicInt → ℕ := fun π => if h : π ∈ canonPrimesLe P then e₂ ⟨π, h⟩ else 0
    have hp1 : ∏ π : canonPrimesLe P, (π : CubicInt) ^ (e₁ π) = ∏ π ∈ canonPrimesLe P, π ^ (e₁' π) := by
      rw [← Finset.prod_attach (canonPrimesLe P)]
      exact Finset.prod_congr rfl (fun π _ => by simp [e₁', π.2])
    have hp2 : ∏ π : canonPrimesLe P, (π : CubicInt) ^ (e₂ π) = ∏ π ∈ canonPrimesLe P, π ^ (e₂' π) := by
      rw [← Finset.prod_attach (canonPrimesLe P)]
      exact Finset.prod_congr rfl (fun π _ => by simp [e₂', π.2])
    have hcr : canonRep (∏ π ∈ canonPrimesLe P, π ^ (e₁' π)) =
        canonRep (∏ π ∈ canonPrimesLe P, π ^ (e₂' π)) := by
      simpa only [Φ, hp1, hp2] using heq
    have hagree := canonRep_prod_pow_injective hS hcr
    funext π
    have := hagree π.1 π.2
    simpa [e₁', e₂', π.2] using this
  have hΦ_fd : ∀ e : canonPrimesLe P → ℕ, inFundDomain (Φ e) := fun e => by
    apply canonRep_inFundDomain
    exact Finset.prod_ne_zero_iff.mpr (fun π _ => pow_ne_zero _ (hS π.1 π.2).2.ne_zero)
  have hΦ_surj : ∀ z ∈ fundDomainFinset (P : ℝ), ∃ e : canonPrimesLe P → ℕ, Φ e = z := by
    intro z hz
    refine ⟨fun π => canonMultiplicity π.1 z, ?_⟩
    dsimp only [Φ]
    have he := eq_canonRep_prod_canonPrimesLe hz
    conv_rhs => rw [he]
    congr 1
    rw [← Finset.prod_coe_sort (canonPrimesLe P)]
  have hsum_e_norm : Summable (fun e : canonPrimesLe P → ℕ =>
      ‖rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s)‖) := by
    have hgeom := (hasSum_finset_prod_geometric_ray (canonPrimesLe P)
      (fun π => rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-s))
      (fun π hπ => norm_rayEulerTerm_lt_one χ j k hs (hS π hπ))).2
    refine hgeom.congr fun e => ?_
    congr 1
    let eExt : CubicInt → ℕ := fun π => if h : π ∈ canonPrimesLe P then e ⟨π, h⟩ else 0
    have hpe : ∏ π : canonPrimesLe P, (π : CubicInt) ^ (e π) = ∏ π ∈ canonPrimesLe P, π ^ (eExt π) := by
      rw [← Finset.prod_attach (canonPrimesLe P)]
      exact Finset.prod_congr rfl (fun π _ => by simp [eExt, π.2])
    dsimp only [Φ]
    rw [hpe, rayTerm_canonRep_prod_pow χ j k s hS eExt, ← Finset.prod_attach (canonPrimesLe P)]
    exact (Finset.prod_congr rfl (fun π _ => by simp [eExt, π.2])).symm
  have hsum_e : Summable (fun e : canonPrimesLe P → ℕ =>
      rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s)) := hsum_e_norm.of_norm
  have hfin_le : Set.Finite {e : canonPrimesLe P → ℕ | (Φ e).norm.natAbs ≤ P} := by
    refine Set.Finite.of_finite_image (f := Φ) ?_ (hΦ_inj.injOn)
    refine (fundDomainFinset (P : ℝ)).finite_toSet.subset ?_
    rintro _ ⟨e, he, rfl⟩
    rw [Finset.mem_coe, mem_fundDomainFinset]
    have hpos : 0 < (Φ e).norm := norm_pos_of_inFundDomain (hΦ_fd e)
    have hna : ((Φ e).norm.natAbs : ℤ) = (Φ e).norm := Int.natAbs_of_nonneg hpos.le
    refine ⟨hΦ_fd e, ?_⟩
    have he' : (Φ e).norm.natAbs ≤ P := he
    have hleZ : (Φ e).norm ≤ (P : ℤ) := by omega
    exact_mod_cast hleZ
  set E_le : Finset (canonPrimesLe P → ℕ) := hfin_le.toFinset
  have hE_le_sum : ∑ e ∈ E_le, rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s) = partialSum := by
    have hpart_fd : partialSum = ∑ z ∈ fundDomainFinset (P : ℝ),
        rayGrossenchar χ j k z * (z.norm.natAbs : ℂ) ^ (-s) := by
      unfold partialSum
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos P)]
      simp only [rayIdealCoeff_zero, zero_mul, zero_add]
      rw [show Finset.Ico 1 (P + 1) = Finset.Icc 1 P from rfl]
      rw [← biUnion_idealNormFinset_eq P, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun n _ => ?_)
        unfold rayIdealCoeff
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2])
      · intro a _ b _ hab
        simp only [Function.onFun, Finset.disjoint_left, idealNormFinset, Finset.mem_filter]
        intro z hza hzb
        exact hab (hza.2.symm.trans hzb.2)
    rw [hpart_fd]
    refine Finset.sum_bij (fun e _ => Φ e) ?_ (fun e₁ _ e₂ _ h => hΦ_inj h) ?_ (fun _ _ => rfl)
    · intro e he
      have hle : (Φ e).norm.natAbs ≤ P := hfin_le.mem_toFinset.mp he
      rw [mem_fundDomainFinset]
      have hpos : 0 < (Φ e).norm := norm_pos_of_inFundDomain (hΦ_fd e)
      have hna : ((Φ e).norm.natAbs : ℤ) = (Φ e).norm := Int.natAbs_of_nonneg hpos.le
      have hleZ : (Φ e).norm ≤ (P : ℤ) := by omega
      exact ⟨hΦ_fd e, by exact_mod_cast hleZ⟩
    · intro z hz
      rcases hΦ_surj z hz with ⟨e, rfl⟩
      refine ⟨e, hfin_le.mem_toFinset.mpr ?_, rfl⟩
      have hdom := (mem_fundDomainFinset.mp hz).1
      have hpos : 0 < (Φ e).norm := norm_pos_of_inFundDomain hdom
      have hna : ((Φ e).norm.natAbs : ℤ) = (Φ e).norm := Int.natAbs_of_nonneg hpos.le
      have hleZ : (Φ e).norm ≤ (P : ℤ) := by exact_mod_cast (mem_fundDomainFinset.mp hz).2
      exact_mod_cast (show ((Φ e).norm.natAbs : ℤ) ≤ (P : ℤ) by omega)
  have hdiff_E : ‖(∑' e : canonPrimesLe P → ℕ, rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s)) -
      partialSum‖ ≤ tailVal := by
    rw [← hE_le_sum]
    have hsplit : (∑' e : canonPrimesLe P → ℕ, rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s)) -
        ∑ e ∈ E_le, rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s) =
        ∑' e : {x // x ∉ E_le}, rayGrossenchar χ j k (Φ e.1) * ((Φ e.1).norm.natAbs : ℂ) ^ (-s) := by
      have h1 := hsum_e.sum_add_tsum_compl (s := E_le)
      linear_combination h1.symm
    rw [hsplit]
    have hsum_compl_norm : Summable (fun e : {x // x ∉ E_le} =>
        ‖rayGrossenchar χ j k (Φ e.1) * ((Φ e.1).norm.natAbs : ℂ) ^ (-s)‖) :=
      hsum_e_norm.subtype _
    refine (norm_tsum_le_tsum_norm hsum_compl_norm).trans ?_
    -- Map `e ∉ E_le` injectively into `Σ k : ℕ, {z // z ∈ idealNormFinset (k + (P + 1))}`!
    let ι : {x // x ∉ E_le} → Σ k : ℕ, {z // z ∈ idealNormFinset (k + (P + 1))} := fun e =>
      have hgt : P < (Φ e.1).norm.natAbs := by
        have hnot := mt hfin_le.mem_toFinset.mpr e.2
        simp only [Set.mem_setOf_eq, not_le] at hnot
        exact hnot
      have hpos : 0 < (Φ e.1).norm := norm_pos_of_inFundDomain (hΦ_fd e.1)
      have hna : ((Φ e.1).norm.natAbs : ℤ) = (Φ e.1).norm := Int.natAbs_of_nonneg hpos.le
      ⟨(Φ e.1).norm.natAbs - (P + 1), ⟨Φ e.1, by
        simp only [idealNormFinset, Finset.mem_filter, mem_fundDomainFinset]
        have hkeq : (Φ e.1).norm.natAbs - (P + 1) + (P + 1) = (Φ e.1).norm.natAbs := by omega
        refine ⟨⟨hΦ_fd e.1, ?_⟩, hkeq.symm⟩
        rw [hkeq]
        have hle_na : ((Φ e.1).norm : ℝ) ≤ ((Φ e.1).norm.natAbs : ℝ) := by rw [← Int.cast_natCast, hna]
        exact hle_na⟩⟩
    have hι_inj : Function.Injective ι := by
      intro e₁ e₂ h
      have h2 : Φ e₁.1 = Φ e₂.1 := congrArg (fun p => p.2.1) h
      exact Subtype.ext (hΦ_inj h2)
    let g : (Σ k : ℕ, {z // z ∈ idealNormFinset (k + (P + 1))}) → ℝ :=
      fun p => ((p.1 + (P + 1) : ℕ) : ℝ) ^ (-s.re)
    have hg_nonneg : ∀ p, 0 ≤ g p := fun p => by dsimp only [g]; positivity
    have hg_sum : Summable g := by
      rw [summable_sigma_of_nonneg hg_nonneg]
      refine ⟨fun k => (hasSum_fintype _).summable, ?_⟩
      refine (hsum_tail.comp_injective (add_left_injective (P + 1))).congr fun m => ?_
      simp only [Function.comp_apply, g]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rfl
    have hle1 : ∑' e : {x // x ∉ E_le}, ‖rayGrossenchar χ j k (Φ e.1) * ((Φ e.1).norm.natAbs : ℂ) ^ (-s)‖ ≤
        ∑' e : {x // x ∉ E_le}, g (ι e) := by
      refine Summable.tsum_le_tsum (fun e => ?_) hsum_compl_norm (hg_sum.comp_injective hι_inj)
      have hgt : P < (Φ e.1).norm.natAbs := by
        have hnot := mt hfin_le.mem_toFinset.mpr e.2
        simp only [Set.mem_setOf_eq, not_le] at hnot
        exact hnot
      have hkeq : (Φ e.1).norm.natAbs - (P + 1) + (P + 1) = (Φ e.1).norm.natAbs := by omega
      have hpos : (0 : ℝ) < ((Φ e.1).norm.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
      dsimp only [g, ι]
      rw [hkeq]
      calc ‖rayGrossenchar χ j k (Φ e.1)‖ * ((Φ e.1).norm.natAbs : ℝ) ^ (-s.re)
          ≤ 1 * ((Φ e.1).norm.natAbs : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k _) (by positivity)
        _ = ((Φ e.1).norm.natAbs : ℝ) ^ (-s.re) := one_mul _
    refine hle1.trans ?_
    have hle_sig := tsum_comp_le_tsum_of_inj hg_sum hg_nonneg hι_inj
    refine hle_sig.trans_eq ?_
    rw [hg_sum.tsum_sigma' (fun k => (hasSum_fintype _).summable)]
    refine tsum_congr (fun m => ?_)
    simp only [g]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rfl
  have hP_lt := hP0 P hP
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => by positivity))] at hP_lt
  have htri : ‖(∑' e : canonPrimesLe P → ℕ, rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s)) -
      rayHeckeL χ j k s‖ ≤
      ‖(∑' e : canonPrimesLe P → ℕ, rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s)) - partialSum‖ +
      ‖rayHeckeL χ j k s - partialSum‖ := by
    calc ‖(∑' e : canonPrimesLe P → ℕ, rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s)) -
            rayHeckeL χ j k s‖
        = ‖((∑' e : canonPrimesLe P → ℕ, rayGrossenchar χ j k (Φ e) * ((Φ e).norm.natAbs : ℂ) ^ (-s)) - partialSum) -
            (rayHeckeL χ j k s - partialSum)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- Logarithm term `∑_{m ≥ 1} (rayGrossenchar χ j k π)^m * N(π)^(-m*s) / m`. -/
noncomputable def rayLogTerm {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) (π : CubicInt) : ℂ :=
  ∑' m : ℕ, (rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)

lemma exp_rayLogTerm {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re)
    {π : CubicInt} (hπ : isCanonPrime π) :
    Complex.exp (rayLogTerm χ j k s π) = rayEulerFactor χ j k s π := by
  set z : ℂ := rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-s)
  have hz : ‖z‖ < 1 := norm_rayEulerTerm_lt_one χ j k hs hπ
  have hlog := Complex.hasSum_taylorSeries_neg_log hz
  have hneg : rayLogTerm χ j k s π = -Complex.log (1 - z) := by
    have h1 := hlog.tsum_eq
    unfold rayLogTerm
    rw [← h1]
    have hshift := hlog.summable.tsum_eq_zero_add
    simp only [Nat.cast_zero, div_zero, zero_add] at hshift
    rw [hshift]
  rw [hneg, Complex.exp_neg, Complex.exp_log (sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hz; linarith))]
  rfl

lemma rayFiniteEulerProd_eq_exp_sum {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re)
    (S : Finset CubicInt) (hS : ∀ π ∈ S, isCanonPrime π) :
    rayFiniteEulerProd χ j k s S = Complex.exp (∑ π ∈ S, rayLogTerm χ j k s π) := by
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl (fun π hπ => (exp_rayLogTerm χ j k hs (hS π hπ)).symm)

/-- Nonvanishing of `rayHeckeL χ j k s` for all `Re(s) > 1`. -/
theorem rayHeckeL_ne_zero_of_re_gt_one {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    rayHeckeL χ j k s ≠ 0 := by
  -- Show `∑_{π ∈ canonPrimesLe P} ‖rayLogTerm χ j k s π‖` is uniformly bounded in `P`.
  have hbound : ∃ B : ℝ, ∀ P : ℕ, ‖∑ π ∈ canonPrimesLe P, rayLogTerm χ j k s π‖ ≤ B := by
    have hsum_n := summable_idealNormCount_rpow hs
    have hconst_pos : (0 : ℝ) < (1 - (2 : ℝ) ^ (-s.re))⁻¹ := by
      have h2 : (2 : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      exact inv_pos.mpr (by linarith)
    refine ⟨(1 - (2 : ℝ) ^ (-s.re))⁻¹ * ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re), fun P => ?_⟩
    have hS : ∀ π ∈ canonPrimesLe P, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
    calc ‖∑ π ∈ canonPrimesLe P, rayLogTerm χ j k s π‖
        ≤ ∑ π ∈ canonPrimesLe P, ‖rayLogTerm χ j k s π‖ := norm_sum_le _ _
      _ ≤ ∑ π ∈ canonPrimesLe P, (1 - (2 : ℝ) ^ (-s.re))⁻¹ * (π.norm.natAbs : ℝ) ^ (-s.re) := by
            refine Finset.sum_le_sum (fun π hπ => ?_)
            have hπc := hS π hπ
            set z : ℂ := rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-s)
            have hN_ge2 : 2 ≤ π.norm.natAbs := norm_natAbs_gt_one_of_isCanonPrime hπc
            have hN_pos : (0 : ℝ) < (π.norm.natAbs : ℝ) := by positivity
            have hz_le : ‖z‖ ≤ (π.norm.natAbs : ℝ) ^ (-s.re) := by
              rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re]
              calc ‖rayGrossenchar χ j k π‖ * (π.norm.natAbs : ℝ) ^ (-s.re)
                  ≤ 1 * (π.norm.natAbs : ℝ) ^ (-s.re) :=
                    mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
                _ = (π.norm.natAbs : ℝ) ^ (-s.re) := one_mul _
            have hz_lt1 : ‖z‖ < 1 := norm_rayEulerTerm_lt_one χ j k hs hπc
            have hz_le2 : ‖z‖ ≤ (2 : ℝ) ^ (-s.re) :=
              hz_le.trans (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hN_ge2) (by linarith))
            have hsum_z : Summable (fun m : ℕ => ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) := by
              refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
                ((summable_geometric_of_lt_one (norm_nonneg z) hz_lt1).mul_left ‖z‖)
              rw [norm_div, norm_pow, pow_succ, mul_comm (‖z‖ ^ m), Complex.norm_natCast]
              exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
            refine (norm_tsum_le_tsum_norm hsum_z).trans ?_
            have hgeo : Summable (fun m : ℕ => ‖z‖ * ‖z‖ ^ m) :=
              (summable_geometric_of_lt_one (norm_nonneg z) hz_lt1).mul_left ‖z‖
            calc ∑' m : ℕ, ‖z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖
                ≤ ∑' m : ℕ, ‖z‖ * ‖z‖ ^ m := by
                  refine Summable.tsum_le_tsum (fun m => ?_) hsum_z hgeo
                  rw [norm_div, norm_pow, pow_succ, mul_comm (‖z‖ ^ m), Complex.norm_natCast]
                  exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)
              _ = ‖z‖ * (1 - ‖z‖)⁻¹ := by
                  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz_lt1]
              _ ≤ (π.norm.natAbs : ℝ) ^ (-s.re) * (1 - (2 : ℝ) ^ (-s.re))⁻¹ := by
                  have h1z : 0 < 1 - (2 : ℝ) ^ (-s.re) := by
                    have h2 : (2 : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
                    linarith
                  have hinv : (1 - ‖z‖)⁻¹ ≤ (1 - (2 : ℝ) ^ (-s.re))⁻¹ :=
                    inv_anti₀ h1z (by linarith)
                  exact mul_le_mul hz_le hinv (by positivity) (by positivity)
              _ = (1 - (2 : ℝ) ^ (-s.re))⁻¹ * (π.norm.natAbs : ℝ) ^ (-s.re) := mul_comm _ _
      _ = (1 - (2 : ℝ) ^ (-s.re))⁻¹ * ∑ π ∈ canonPrimesLe P, (π.norm.natAbs : ℝ) ^ (-s.re) := by
            rw [← Finset.mul_sum]
      _ ≤ (1 - (2 : ℝ) ^ (-s.re))⁻¹ * ∑' n : ℕ, (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
            refine mul_le_mul_of_nonneg_left ?_ hconst_pos.le
            have hle_fd : ∑ π ∈ canonPrimesLe P, (π.norm.natAbs : ℝ) ^ (-s.re) ≤
                ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
              have hsub : canonPrimesLe P ⊆ (Finset.range (P + 1)).biUnion idealNormFinset := by
                intro π hπ
                rcases mem_canonPrimesLe.mp hπ with ⟨hπc, hleP⟩
                refine Finset.mem_biUnion.mpr ⟨π.norm.natAbs, Finset.mem_range.mpr (by omega), ?_⟩
                simp only [idealNormFinset, Finset.mem_filter, mem_fundDomainFinset]
                have hpos : 0 < π.norm := norm_pos_of_inFundDomain hπc.1
                have hna : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg hpos.le
                have hle_na : (π.norm : ℝ) ≤ (π.norm.natAbs : ℝ) := by rw [← Int.cast_natCast, hna]
                exact ⟨⟨hπc.1, hle_na⟩, trivial⟩
              calc ∑ π ∈ canonPrimesLe P, (π.norm.natAbs : ℝ) ^ (-s.re)
                  ≤ ∑ π ∈ (Finset.range (P + 1)).biUnion idealNormFinset, (π.norm.natAbs : ℝ) ^ (-s.re) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
                _ = ∑ n ∈ Finset.range (P + 1), ∑ z ∈ idealNormFinset n, (z.norm.natAbs : ℝ) ^ (-s.re) := by
                    rw [Finset.sum_biUnion]
                    intro a _ b _ hab
                    simp only [Function.onFun, Finset.disjoint_left, idealNormFinset, Finset.mem_filter]
                    intro z hza hzb
                    exact hab (hza.2.symm.trans hzb.2)
                _ = ∑ n ∈ Finset.range (P + 1), (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
                    refine Finset.sum_congr rfl (fun n _ => ?_)
                    have hcongr : ∑ z ∈ idealNormFinset n, (z.norm.natAbs : ℝ) ^ (-s.re) =
                        ∑ _z ∈ idealNormFinset n, (n : ℝ) ^ (-s.re) :=
                      Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2])
                    rw [hcongr, Finset.sum_const, nsmul_eq_mul]; rfl
            exact hle_fd.trans (hsum_n.sum_le_tsum (Finset.range (P + 1)) (fun _ _ => by positivity))
  rcases hbound with ⟨B, hB⟩
  have hge : ∀ P : ℕ, Real.exp (-B) ≤ ‖rayFiniteEulerProd χ j k s (canonPrimesLe P)‖ := by
    intro P
    have hS : ∀ π ∈ canonPrimesLe P, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
    rw [rayFiniteEulerProd_eq_exp_sum χ j k hs (canonPrimesLe P) hS, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : -(∑ π ∈ canonPrimesLe P, rayLogTerm χ j k s π).re ≤
        ‖∑ π ∈ canonPrimesLe P, rayLogTerm χ j k s π‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith [hB P]
  have hlim := ge_of_tendsto (tendsto_rayFiniteEulerProd χ j k hs).norm (Filter.Eventually.of_forall hge)
  intro h0
  rw [h0, norm_zero] at hlim
  linarith [Real.exp_pos (-B)]

private lemma three_four_one_rayLogTerm {M : ℕ} (χ : RayChar M) (j k : ℤ)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {π : CubicInt} (hπ : isCanonPrime π) :
    0 ≤ 3 * (rayLogTerm (RayChar.trivial M) 0 0 (σ : ℂ) π).re +
        4 * (rayLogTerm χ j k ((σ : ℂ) + (t : ℂ) * I) π).re +
        (rayLogTerm χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) π).re := by
  by_cases hcop : Nat.Coprime π.norm.natAbs M
  · -- Unit-modulus character value `ψ(π) = exp(i * θ0)`.
    have hnorm1 : ‖rayGrossenchar χ j k π‖ = 1 :=
      norm_rayGrossenchar_of_coprime χ j k hπ.2.ne_zero hcop
    set θ0 : ℝ := Complex.arg (rayGrossenchar χ j k π)
    have hψ1 : rayGrossenchar χ j k π = Complex.exp ((θ0 : ℂ) * I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (rayGrossenchar χ j k π)
      rw [hnorm1, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hψ2 : rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) π = Complex.exp ((2 * θ0 : ℝ) * I) := by
      rw [← rayGrossenchar_sq, hψ1, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hψ0 : rayGrossenchar (RayChar.trivial M) 0 0 π = 1 := by
      have hfu : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; norm_num
      have hfu_cop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by rw [hfu]; exact Nat.coprime_one_left M
      have hval_fu : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
        unfold RayChar.trivial; dsimp only; split_ifs; rfl
      have hth : thetaOf (RayChar.trivial M) = 0 := by
        unfold thetaOf; rw [hval_fu, Complex.arg_one]; simp
      have hneg1 : (-1 : CubicInt).norm.natAbs = 1 := by unfold CubicInt.norm; norm_num
      have hval_neg1 : (RayChar.trivial M).val (-1) = 1 := by
        have hnc : Nat.Coprime (-1 : CubicInt).norm.natAbs M := by rw [hneg1]; exact Nat.coprime_one_left M
        unfold RayChar.trivial; dsimp only; split_ifs; rfl
      have hd : deltaOf (RayChar.trivial M) = false := by
        unfold deltaOf; rw [hval_neg1]; simp only [decide_eq_false_iff_not]; norm_num
      have hval_π : (RayChar.trivial M).val π = 1 := by
        unfold RayChar.trivial; dsimp only; split_ifs; rfl
      unfold rayGrossenchar grossencharReal
      simp [hval_π, hd, hth, hπ.2.ne_zero]
    have hNpos : (0 : ℝ) < (π.norm.natAbs : ℝ) := by
      have := norm_natAbs_gt_one_of_isCanonPrime hπ; positivity
    have hre_term : ∀ (c : ℂ) (φ0 τ : ℝ) (m : ℕ), c = Complex.exp ((φ0 : ℂ) * I) →
        ((c * (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re =
        ((π.norm.natAbs : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) / ((m + 1 : ℕ) : ℝ)) *
          Real.cos (((m + 1 : ℕ) : ℝ) * (φ0 - τ * Real.log (π.norm.natAbs : ℝ))) := by
      intro c φ0 τ m hc
      rw [hc, ← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNpos.ne'),
        ← Complex.ofReal_log hNpos.le, ← Complex.exp_add, ← Complex.exp_nat_mul]
      have hexp : ((m + 1 : ℕ) : ℂ) * ((φ0 : ℂ) * I + (Real.log (π.norm.natAbs : ℝ) : ℂ) * -((σ : ℂ) + (τ : ℂ) * I)) =
          ((-((m + 1 : ℕ) : ℝ) * σ * Real.log (π.norm.natAbs : ℝ) : ℝ) : ℂ) +
          ((((m + 1 : ℕ) : ℝ) * (φ0 - τ * Real.log (π.norm.natAbs : ℝ)) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
      have hpow_eq : Real.exp (-((m + 1 : ℕ) : ℝ) * σ * Real.log (π.norm.natAbs : ℝ)) =
          (π.norm.natAbs : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) := by
        rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
      rw [hpow_eq, div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
      ring
    -- Term-by-term 3-4-1 on the convergent `tsum`!
    have hs0 : Summable (fun m : ℕ => (rayGrossenchar (RayChar.trivial M) 0 0 π * (π.norm.natAbs : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
      have hz := norm_rayEulerTerm_lt_one (RayChar.trivial M) 0 0 (s := (σ : ℂ)) (by simpa using hσ) hπ
      exact ((Complex.hasSum_taylorSeries_neg_log hz).summable).comp_injective Nat.succ_injective
    have hs1 : Summable (fun m : ℕ => (rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
      have hz := norm_rayEulerTerm_lt_one χ j k (s := (σ : ℂ) + (t : ℂ) * I) (by simp [hσ]) hπ
      exact ((Complex.hasSum_taylorSeries_neg_log hz).summable).comp_injective Nat.succ_injective
    have hs2 : Summable (fun m : ℕ => (rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) π * (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (2 * t : ℂ) * I))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
      have hz := norm_rayEulerTerm_lt_one χ.sq (2 * j + sqShift χ) (2 * k) (s := (σ : ℂ) + (2 * t : ℂ) * I) (by simp [hσ]) hπ
      exact ((Complex.hasSum_taylorSeries_neg_log hz).summable).comp_injective Nat.succ_injective
    unfold rayLogTerm
    have hre0 : Summable (fun m : ℕ => ((rayGrossenchar (RayChar.trivial M) 0 0 π * (π.norm.natAbs : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re) :=
      (Complex.hasSum_re hs0.hasSum).summable
    have hre1 : Summable (fun m : ℕ => ((rayGrossenchar χ j k π * (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re) :=
      (Complex.hasSum_re hs1.hasSum).summable
    have hre2 : Summable (fun m : ℕ => ((rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) π * (π.norm.natAbs : ℂ) ^ (-((σ : ℂ) + (2 * t : ℂ) * I))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re) :=
      (Complex.hasSum_re hs2.hasSum).summable
    rw [Complex.re_tsum hs0, Complex.re_tsum hs1, Complex.re_tsum hs2,
      ← tsum_mul_left, ← tsum_mul_left,
      ← (hre0.mul_left 3).tsum_add (hre1.mul_left 4),
      ← ((hre0.mul_left 3).add (hre1.mul_left 4)).tsum_add hre2]
    refine tsum_nonneg (fun m => ?_)
    have hr0 := hre_term (rayGrossenchar (RayChar.trivial M) 0 0 π) 0 0 m (by simp [hψ0])
    have hr1 := hre_term (rayGrossenchar χ j k π) θ0 t m hψ1
    have hr2 := hre_term (rayGrossenchar χ.sq (2 * j + sqShift χ) (2 * k) π) (2 * θ0) (2 * t) m (by push_cast at hψ2 ⊢; exact hψ2)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero, mul_zero, Real.cos_zero, mul_one] at hr0
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hr2
    rw [hr0, hr1, hr2]
    set a : ℝ := (π.norm.natAbs : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) / ((m + 1 : ℕ) : ℝ)
    set φ : ℝ := ((m + 1 : ℕ) : ℝ) * (θ0 - t * Real.log (π.norm.natAbs : ℝ))
    have h2φ : ((m + 1 : ℕ) : ℝ) * (2 * θ0 - 2 * t * Real.log (π.norm.natAbs : ℝ)) = 2 * φ := by
      dsimp only [φ]; ring
    rw [h2φ]
    have hfact : 3 * a + 4 * (a * Real.cos φ) + a * Real.cos (2 * φ) =
        a * (3 + 4 * Real.cos φ + Real.cos (2 * φ)) := by ring
    rw [hfact]
    exact mul_nonneg (by dsimp only [a]; positivity) (three_four_one_trig φ)
  · -- Not coprime to `M`: all three character values vanish, so all three log terms are `0`.
    have h0 : rayLogTerm (RayChar.trivial M) 0 0 (σ : ℂ) π = 0 := by
      unfold rayLogTerm rayGrossenchar
      rw [(RayChar.trivial M).eq_zero_of_not_coprime π hcop]
      simp
    have h1 : rayLogTerm χ j k ((σ : ℂ) + (t : ℂ) * I) π = 0 := by
      unfold rayLogTerm rayGrossenchar
      rw [χ.eq_zero_of_not_coprime π hcop]
      simp
    have h2 : rayLogTerm χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) π = 0 := by
      unfold rayLogTerm rayGrossenchar
      rw [χ.sq.eq_zero_of_not_coprime π hcop]
      simp
    rw [h0, h1, h2]; simp

/-- **3-4-1 Inequality for Ray-Class Hecke L-Functions**:
    `1 ≤ ‖L(σ, χ₀, 0, 0)‖^3 * ‖L(σ + it, χ, j, k)‖^4 * ‖L(σ + 2it, χ², 2j + sqShift χ, 2k)‖`. -/
theorem rayHeckeL_three_four_one {M : ℕ} (χ : RayChar M) (j k : ℤ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ)‖ ^ 3 *
        ‖rayHeckeL χ j k ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
        ‖rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I)‖ := by
  have hP_ge : ∀ P : ℕ,
      1 ≤ ‖rayFiniteEulerProd (RayChar.trivial M) 0 0 (σ : ℂ) (canonPrimesLe P)‖ ^ 3 *
          ‖rayFiniteEulerProd χ j k ((σ : ℂ) + (t : ℂ) * I) (canonPrimesLe P)‖ ^ 4 *
          ‖rayFiniteEulerProd χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * t : ℂ) * I) (canonPrimesLe P)‖ := by
    intro P
    have hS : ∀ π ∈ canonPrimesLe P, isCanonPrime π := fun π hπ => (mem_canonPrimesLe.mp hπ).1
    rw [rayFiniteEulerProd_eq_exp_sum (RayChar.trivial M) 0 0 (by simpa using hσ) (canonPrimesLe P) hS,
      rayFiniteEulerProd_eq_exp_sum χ j k (by simp [hσ]) (canonPrimesLe P) hS,
      rayFiniteEulerProd_eq_exp_sum χ.sq (2 * j + sqShift χ) (2 * k) (by simp [hσ]) (canonPrimesLe P) hS,
      Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    simp only [Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg (fun π hπ => ?_)
    have h341 := three_four_one_rayLogTerm χ j k hσ t (hS π hπ)
    push_cast; linarith
  have ht0 := ((tendsto_rayFiniteEulerProd (RayChar.trivial M) 0 0 (s := (σ : ℂ)) (by simpa using hσ)).norm).pow 3
  have ht1 := ((tendsto_rayFiniteEulerProd χ j k (s := (σ : ℂ) + (t : ℂ) * I) (by simp [hσ])).norm).pow 4
  have ht2 := (tendsto_rayFiniteEulerProd χ.sq (2 * j + sqShift χ) (2 * k)
    (s := (σ : ℂ) + (2 * t : ℂ) * I) (by simp [hσ])).norm
  exact ge_of_tendsto ((ht0.mul ht1).mul ht2) (Filter.Eventually.of_forall hP_ge)

/-! ## Section 4: Analytic / Meromorphic Continuation to `{Re(s) > 2/3}` -/

/-- General Abel-summation continuation for a Dirichlet series `∑ a_n n^{-s}` whose truncated sums
    satisfy `A_N = c * N + O(N^(2/3))`: holomorphic remainder on `{Re(s) > 2/3}` and identity on `{Re(s) > 1}`. -/
private lemma abelDirichlet_continuation (a : ℕ → ℂ) (A : ℕ → ℂ) (c : ℂ) (C : ℝ) (hC : 0 < C)
    (ha0 : a 0 = 0)
    (hsum : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, a n = A N)
    (hbnd : ∀ N : ℕ, 1 ≤ N → ‖A N - c * (N : ℂ)‖ ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)) :
    DifferentiableOn ℂ
      (fun s => ∑' n : ℕ, if n = 0 then (0 : ℂ) else (A n - c * (n : ℂ)) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)))
      {s : ℂ | (2 : ℝ) / 3 < s.re} ∧
    ∀ {s : ℂ}, 1 < s.re → Summable (fun n : ℕ => a n * (n : ℂ) ^ (-s)) →
      ∑' n : ℕ, a n * (n : ℂ) ^ (-s) =
        c * riemannZeta s +
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else (A n - c * (n : ℂ)) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  let F : ℂ → ℂ := fun s =>
    ∑' n : ℕ, if n = 0 then (0 : ℂ) else (A n - c * (n : ℂ)) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))
  have hF_sum : ∀ {s : ℂ}, (2 : ℝ) / 3 < s.re →
      Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else (A n - c * (n : ℂ)) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))) := by
    intro s hs
    have hs_pos : 0 < s.re := by linarith
    have hexp_gt1 : 1 < s.re + (1 : ℝ) / 3 := by linarith
    have hp_sum : Summable (fun n : ℕ => (C * ‖s‖) * (n : ℝ) ^ (-(s.re + (1 : ℝ) / 3))) := by
      have h1 := Real.summable_nat_rpow_inv.mpr hexp_gt1
      refine (by convert h1 using 1; ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)] :
        Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + (1 : ℝ) / 3)))).mul_left (C * ‖s‖)
    rw [← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hp_sum
    intro n
    cases n with
    | zero => simp; positivity
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, norm_mul]
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      calc ‖A (m + 1) - c * ((m + 1 : ℕ) : ℂ)‖ * ‖((m + 1 : ℕ) : ℂ) ^ (-s) - ((m + 1 + 1 : ℕ) : ℂ) ^ (-s)‖
          ≤ (C * ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) * (‖s‖ * ((m + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
            mul_le_mul (hbnd (m + 1) hm1) (norm_nat_cpow_sub_succ_le hm1 hs_pos) (norm_nonneg _) (by positivity)
        _ = (C * ‖s‖) * (((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((m + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by ring
        _ = (C * ‖s‖) * ((m + 1 : ℕ) : ℝ) ^ (-(s.re + (1 : ℝ) / 3)) := by
            congr 1; rw [← Real.rpow_add hm_pos]; congr 1; ring
  constructor
  · -- Holomorphicity on `{Re(s) > 2/3}`.
    intro s0 hs0
    set σ : ℝ := ((2 : ℝ) / 3 + s0.re) / 2
    have hσ23 : (2 : ℝ) / 3 < σ := by dsimp only [σ]; linarith [Set.mem_ofPred.mp hs0]
    have hσs : σ < s0.re := by dsimp only [σ]; linarith [Set.mem_ofPred.mp hs0]
    set r : ℝ := (s0.re - σ) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    set U : Set ℂ := Metric.ball s0 r
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hs0U : s0 ∈ U := Metric.mem_ball_self hr_pos
    set R : ℝ := ‖s0‖ + r
    have hexp_gt1 : 1 < σ + (1 : ℝ) / 3 := by linarith
    have hu_sum : Summable (fun n : ℕ => (C * R) * (n : ℝ) ^ (-(σ + (1 : ℝ) / 3))) := by
      have h1 := Real.summable_nat_rpow_inv.mpr hexp_gt1
      refine (by convert h1 using 1; ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)] :
        Summable (fun n : ℕ => (n : ℝ) ^ (-(σ + (1 : ℝ) / 3)))).mul_left (C * R)
    have hdiffU : DifferentiableOn ℂ F U := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu_sum ?_ hU_open ?_
      · intro n
        cases n with
        | zero => simp only [↓reduceIte]; exact differentiableOn_const 0
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hm2 : ((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
          exact (differentiableOn_const _).mul
            (((differentiable_id.neg.const_cpow (Or.inl hm1)).sub
              (differentiable_id.neg.const_cpow (Or.inl hm2))).differentiableOn)
      · intro n s hsU
        cases n with
        | zero => simp; positivity
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, norm_mul]
          have hdist : ‖s - s0‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hsU
          have hsre : σ < s.re := by
            have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
            dsimp only [r] at hdist
            linarith [(abs_le.mp (h1.trans hdist.le)).1]
          have hsnorm : ‖s‖ ≤ R := by
            calc ‖s‖ = ‖(s - s0) + s0‖ := by congr 1; ring
              _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
              _ ≤ R := by dsimp only [R]; linarith
          have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
          have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
          calc ‖A (m + 1) - c * ((m + 1 : ℕ) : ℂ)‖ * ‖((m + 1 : ℕ) : ℂ) ^ (-s) - ((m + 1 + 1 : ℕ) : ℂ) ^ (-s)‖
              ≤ (C * ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) * (‖s‖ * ((m + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
                mul_le_mul (hbnd (m + 1) hm1) (norm_nat_cpow_sub_succ_le hm1 (by linarith)) (norm_nonneg _) (by positivity)
            _ ≤ (C * ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) * (R * ((m + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by
                have hrp : ((m + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (-σ - 1) :=
                  Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
                exact mul_le_mul_of_nonneg_left (mul_le_mul hsnorm hrp (by positivity) (by dsimp only [R]; positivity)) (by positivity)
            _ = (C * R) * (((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((m + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by ring
            _ = (C * R) * ((m + 1 : ℕ) : ℝ) ^ (-(σ + (1 : ℝ) / 3)) := by
                congr 1; rw [← Real.rpow_add hm_pos]; congr 1; ring
    exact (hdiffU.differentiableAt (hU_open.mem_nhds hs0U)).differentiableWithinAt
  · -- Identity on `{Re(s) > 1}` via `sum_by_parts_Icc`!
    intro s hs hsum_a
    have hsum_z : Summable (fun n : ℕ => c * (n : ℂ) ^ (-s)) := by
      have hz_real : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) := by
        have h1 := Real.summable_nat_rpow_inv.mpr hs
        convert h1 using 1; ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)]
      have hz : Summable (fun n : ℕ => (n : ℂ) ^ (-s)) := by
        rw [← summable_norm_iff]
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hz_real
        cases n with
        | zero =>
          have hne0 : -s ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
          rw [Nat.cast_zero, Complex.zero_cpow hne0, norm_zero]
          exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
        | succ m =>
          have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re]
      exact hz.mul_left c
    have hzeta_eq : c * riemannZeta s = ∑' n : ℕ, c * (n : ℂ) ^ (-s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs, ← tsum_mul_left]
      refine tsum_congr (fun n => by rw [one_div, cpow_neg])
    have hsum_diff : Summable (fun n : ℕ => (a n - (if n = 0 then 0 else c)) * (n : ℂ) ^ (-s)) := by
      have hsub := hsum_a.sub hsum_z
      refine hsub.congr (fun n => ?_)
      cases n with
      | zero =>
        have hne0 : -s ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
        simp [ha0, Complex.zero_cpow hne0]
      | succ m => simp [sub_mul]
    have hlhs_tend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (a n - c) * (n : ℂ) ^ (-s))
        atTop (nhds ((∑' n : ℕ, a n * (n : ℂ) ^ (-s)) - c * riemannZeta s)) := by
      have h1 := hsum_diff.hasSum.tendsto_sum_nat
      have hts : ∑' n : ℕ, (a n - (if n = 0 then 0 else c)) * (n : ℂ) ^ (-s) =
          (∑' n : ℕ, a n * (n : ℂ) ^ (-s)) - c * riemannZeta s := by
        rw [hzeta_eq, ← hsum_a.tsum_sub hsum_z]
        refine tsum_congr (fun n => ?_)
        cases n with
        | zero =>
          have hne0 : -s ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
          simp [ha0, Complex.zero_cpow hne0]
        | succ m => simp [sub_mul]
      rw [hts] at h1
      refine (h1.comp (tendsto_add_atTop_nat 1)).congr (fun N => ?_)
      simp only [Function.comp_apply]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
      simp only [ha0, ↓reduceIte, sub_self, zero_mul, zero_add]
      rw [show Finset.Ico 1 (N + 1) = Finset.Icc 1 N from rfl]
      exact Finset.sum_congr rfl (fun n hn => by
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [hn0])
    have hF_tend : Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.Icc 1 (N - 1), (A n - c * (n : ℂ)) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)))
        atTop (nhds (F s)) := by
      have h1 := (hF_sum (s := s) (by linarith)).hasSum.tendsto_sum_nat
      refine (h1.comp (tendsto_sub_atTop_nat 0)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [Function.comp_apply, Nat.sub_zero]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]
      simp only [↓reduceIte, zero_add]
      have hIco : Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by ext n; simp; omega
      rw [hIco]
      exact Finset.sum_congr rfl (fun n hn => by
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [hn0])
    have hbdry_tend : Tendsto (fun N : ℕ => (A N - c * (N : ℂ)) * ((N : ℂ) ^ (-s))) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hexp : s.re - (2 : ℝ) / 3 > 0 := by linarith
      have hrp : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(s.re - (2 : ℝ) / 3))) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul C
      refine squeeze_zero_norm' ?_ hrp
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re]
      calc ‖A N - c * (N : ℂ)‖ * (N : ℝ) ^ (-s.re)
          ≤ (C * (N : ℝ) ^ ((2 : ℝ) / 3)) * (N : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (hbnd N hN) (by positivity)
        _ = C * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-s.re)) := by ring
        _ = C * (N : ℝ) ^ (-(s.re - (2 : ℝ) / 3)) := by
            congr 1; rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hrhs_tend := hF_tend.add hbdry_tend
    simp only [add_zero] at hrhs_tend
    have heq_ev : ∀ᶠ N : ℕ in atTop,
        ∑ n ∈ Finset.Icc 1 N, (a n - c) * (n : ℂ) ^ (-s) =
        (∑ n ∈ Finset.Icc 1 (N - 1), (A n - c * (n : ℂ)) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))) +
        (A N - c * (N : ℂ)) * ((N : ℂ) ^ (-s)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hsbp := sum_by_parts_Icc (fun n => a n - c) (fun n => (n : ℂ) ^ (-s)) N hN
      have hpart_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (a k - c) = A n - c * (n : ℂ) := by
        intro n
        rw [Finset.sum_sub_distrib, hsum n, Finset.sum_const, Nat.card_Icc,
          show n + 1 - 1 = n by omega, nsmul_eq_mul, mul_comm]
      simp_rw [hpart_eq] at hsbp
      rw [hsbp]; ring
    have heq_lim : (∑' n : ℕ, a n * (n : ℂ) ^ (-s)) - c * riemannZeta s = F s :=
      tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' (heq_ev.mono fun _ h => h.symm))
    linear_combination heq_lim

/-- Principal-character residue `res_M = (φ_K(M) / M^3) * γ₀`. -/
noncomputable def rayPrincipalResidue (M : ℕ) : ℝ :=
  (((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0

lemma rayPrincipalResidue_pos {M : ℕ} (hM : 1 ≤ M) : 0 < rayPrincipalResidue M := by
  unfold rayPrincipalResidue
  have h1_mem : cubicMod M 1 ∈ cubicUnitResidues M := by
    refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM 1, ?_⟩
    rw [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod 1)]
    have : (1 : CubicInt).norm.natAbs = 1 := by unfold CubicInt.norm; norm_num
    rw [this]; exact Nat.coprime_one_left M
  have hcard_pos : (0 : ℝ) < ((cubicUnitResidues M).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨cubicMod M 1, h1_mem⟩)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hgamma0_pos : 0 < gamma0 := by
    unfold gamma0
    exact div_pos (mul_pos Real.pi_pos (Real.log_pos eps0_gt_one)) (Real.sqrt_pos.mpr (by norm_num))
  positivity

/-- Holomorphic Abel-summed remainder for `rayHeckeL χ j k` on `{Re(s) > 2/3}`. -/
noncomputable def rayHeckeLRemainder {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) : ℂ :=
  let c : ℂ := if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (rayPrincipalResidue M : ℂ)
  ∑' n : ℕ, if n = 0 then (0 : ℂ) else
    ((∑ z ∈ fundDomainFinset (n : ℝ), rayGrossenchar χ j k z) - c * (n : ℂ)) *
      ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

/-- Meromorphic continuation of `rayHeckeL χ j k` to `{Re(s) > 2/3}`:
    holomorphic everywhere on `{Re(s) > 2/3}` when `χ.isNontrivial ∨ (j, k) ≠ (0, 0)`,
    and meromorphic with a simple pole of residue `rayPrincipalResidue M > 0` at `s = 1` otherwise. -/
noncomputable def rayHeckeLExt {M : ℕ} (χ : RayChar M) (j k : ℤ) (s : ℂ) : ℂ :=
  (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (rayPrincipalResidue M : ℂ) * riemannZeta s) +
    rayHeckeLRemainder χ j k s

theorem differentiableOn_rayHeckeLRemainder {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ) :
    DifferentiableOn ℂ (rayHeckeLRemainder χ j k) {s : ℂ | (2 : ℝ) / 3 < s.re} := by
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · obtain ⟨C, hCpos, hC⟩ := sum_rayGrossenchar_bound hM χ j k hnt
    have hab := abelDirichlet_continuation (rayIdealCoeff χ j k)
      (fun N => ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar χ j k z) 0 C hCpos
      (rayIdealCoeff_zero χ j k) (sum_Icc_rayIdealCoeff_eq χ j k)
      (fun N hN => by
        simp only [zero_mul, sub_zero]
        exact hC (N : ℝ) (by exact_mod_cast hN))
    convert hab.1 using 1
    funext s; unfold rayHeckeLRemainder; dsimp only; rw [if_pos hnt]
  · push Not at hnt
    rcases hnt with ⟨htriv, hjk⟩
    have hj0 : j = 0 := congrArg Prod.fst hjk
    have hk0 : k = 0 := congrArg Prod.snd hjk
    subst hj0; subst hk0
    obtain ⟨C, hCpos, hC⟩ := sum_rayGrossenchar_trivial_main hM
    have hab := abelDirichlet_continuation (rayIdealCoeff χ 0 0)
      (fun N => ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar χ 0 0 z)
      (rayPrincipalResidue M : ℂ) C hCpos
      (rayIdealCoeff_zero χ 0 0) (sum_Icc_rayIdealCoeff_eq χ 0 0)
      (fun N hN => by
        have hrew : ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar χ 0 0 z =
            ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar (RayChar.trivial M) 0 0 z :=
          Finset.sum_congr rfl (fun z _ => rayGrossenchar_eq_trivial_of_not_isNontrivial hM htriv 0 0 z)
        rw [hrew]
        have hmul : (rayPrincipalResidue M : ℂ) * (N : ℂ) =
            (((((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0 * (N : ℝ) : ℝ) : ℂ) := by
          unfold rayPrincipalResidue; push_cast; ring
        rw [hmul]
        exact hC (N : ℝ) (by exact_mod_cast hN))
    have hnot : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
    convert hab.1 using 1
    funext s; unfold rayHeckeLRemainder; dsimp only; rw [if_neg hnot]

theorem rayHeckeLExt_eq_of_re_gt_one {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    rayHeckeLExt χ j k s = rayHeckeL χ j k s := by
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · obtain ⟨C, hCpos, hC⟩ := sum_rayGrossenchar_bound hM χ j k hnt
    have hab := abelDirichlet_continuation (rayIdealCoeff χ j k)
      (fun N => ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar χ j k z) 0 C hCpos
      (rayIdealCoeff_zero χ j k) (sum_Icc_rayIdealCoeff_eq χ j k)
      (fun N hN => by simp only [zero_mul, sub_zero]; exact hC (N : ℝ) (by exact_mod_cast hN))
    have heq := hab.2 hs (summable_rayHeckeL χ j k hs)
    unfold rayHeckeLExt rayHeckeLRemainder; dsimp only
    rw [if_pos hnt, if_pos hnt, zero_add]
    rw [zero_mul, zero_add] at heq
    exact heq.symm
  · push Not at hnt
    rcases hnt with ⟨htriv, hjk⟩
    have hj0 : j = 0 := congrArg Prod.fst hjk
    have hk0 : k = 0 := congrArg Prod.snd hjk
    subst hj0; subst hk0
    obtain ⟨C, hCpos, hC⟩ := sum_rayGrossenchar_trivial_main hM
    have hab := abelDirichlet_continuation (rayIdealCoeff χ 0 0)
      (fun N => ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar χ 0 0 z)
      (rayPrincipalResidue M : ℂ) C hCpos
      (rayIdealCoeff_zero χ 0 0) (sum_Icc_rayIdealCoeff_eq χ 0 0)
      (fun N hN => by
        have hrew : ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar χ 0 0 z =
            ∑ z ∈ fundDomainFinset (N : ℝ), rayGrossenchar (RayChar.trivial M) 0 0 z :=
          Finset.sum_congr rfl (fun z _ => rayGrossenchar_eq_trivial_of_not_isNontrivial hM htriv 0 0 z)
        rw [hrew]
        have hmul : (rayPrincipalResidue M : ℂ) * (N : ℂ) =
            (((((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0 * (N : ℝ) : ℝ) : ℂ) := by
          unfold rayPrincipalResidue; push_cast; ring
        rw [hmul]
        exact hC (N : ℝ) (by exact_mod_cast hN))
    have heq := hab.2 hs (summable_rayHeckeL χ 0 0 hs)
    have hnot : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
    unfold rayHeckeLExt rayHeckeLRemainder; dsimp only
    rw [if_neg hnot, if_neg hnot]
    exact heq.symm

theorem differentiableAt_rayHeckeLExt_nontrivial {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    (hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)) {s : ℂ} (hs : (2 : ℝ) / 3 < s.re) :
    DifferentiableAt ℂ (rayHeckeLExt χ j k) s := by
  have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : rayHeckeLExt χ j k = rayHeckeLRemainder χ j k := by
    funext w; unfold rayHeckeLExt; rw [if_pos hnt, zero_add]
  rw [heq]
  exact (differentiableOn_rayHeckeLRemainder hM χ j k).differentiableAt (hU_open.mem_nhds hs)

theorem differentiableAt_rayHeckeLExt {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    {s : ℂ} (hs : (2 : ℝ) / 3 < s.re) (hne : s ≠ 1) :
    DifferentiableAt ℂ (rayHeckeLExt χ j k) s := by
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · exact differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt hs
  · have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : DifferentiableAt ℂ (fun w => (rayPrincipalResidue M : ℂ) * riemannZeta w) s :=
      (differentiableAt_const _).mul (differentiableAt_riemannZeta hne)
    have h2 : DifferentiableAt ℂ (rayHeckeLRemainder χ j k) s :=
      (differentiableOn_rayHeckeLRemainder hM χ j k).differentiableAt (hU_open.mem_nhds hs)
    have heq : rayHeckeLExt χ j k = fun w => (rayPrincipalResidue M : ℂ) * riemannZeta w + rayHeckeLRemainder χ j k w := by
      funext w; unfold rayHeckeLExt; rw [if_neg hnt]
    rw [heq]
    exact h1.add h2

/-! ## Section 5: Nonvanishing on `Re(s) = 1` (All Case A via 3-4-1) -/

/-- **Nonvanishing on `Re(s) = 1` (Case A)**:
    For every `M ≥ 1`, `χ : RayChar M`, `j k : ℤ`, `t : ℝ`, if
    `(χ.sq).isNontrivial ∨ (2 * j + sqShift χ, 2 * k) ≠ (0, 0) ∨ t ≠ 0`,
    then `rayHeckeLExt χ j k (1 + it) ≠ 0`. -/
theorem rayHeckeLExt_ne_zero_of_sq_nontrivial_or_t_ne_zero {M : ℕ} (hM : 1 ≤ M)
    (χ : RayChar M) (j k : ℤ) (t : ℝ)
    (hA : χ.sq.isNontrivial ∨ (2 * j + sqShift χ, 2 * k) ≠ (0, 0) ∨ t ≠ 0) :
    rayHeckeLExt χ j k (1 + (t : ℂ) * I) ≠ 0 := by
  -- Note: `(χ, j, k, t)` cannot be `(trivial, 0, 0, 0)` since `hA` holds.
  have h1_diff : DifferentiableAt ℂ (rayHeckeLExt χ j k) (1 + (t : ℂ) * I) := by
    by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
    · exact differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt (by simp; norm_num)
    · have ht : t ≠ 0 := by
        push Not at hnt
        rcases hA with hsq | h2jk | ht
        · exfalso
          rcases hsq with ⟨r, hr, hne⟩
          have hval1 : χ.val r = 1 := by by_contra h; exact hnt.1 ⟨r, hr, h⟩
          rw [RayChar.sq_val, hval1, one_pow] at hne; exact hne rfl
        · exfalso
          have hj0 : j = 0 := congrArg Prod.fst hnt.2
          have hk0 : k = 0 := congrArg Prod.snd hnt.2
          have hfu : χ.val CubicInt.fundUnit = 1 := by
            rw [rayGrossenchar_trivial_eq_of_not_isNontrivial hM hnt.1]
            have hfu1 : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; norm_num
            have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by rw [hfu1]; exact Nat.coprime_one_left M
            unfold RayChar.trivial; dsimp only; split_ifs; rfl
          have hth : thetaOf χ = 0 := by unfold thetaOf; rw [hfu, Complex.arg_one]; simp
          have hsh : sqShift χ = 0 := by unfold sqShift; rw [hth]; norm_num
          rw [hj0, hk0, hsh] at h2jk; simp at h2jk
        · exact ht
      have hne1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; exact ht this
      exact differentiableAt_rayHeckeLExt hM χ j k (by simp; norm_num) hne1
  have h2_cont : ContinuousAt (rayHeckeLExt χ.sq (2 * j + sqShift χ) (2 * k)) (1 + (2 * t : ℂ) * I) := by
    rcases hA with hsq | h2jk | ht
    · exact (differentiableAt_rayHeckeLExt_nontrivial hM χ.sq (2 * j + sqShift χ) (2 * k)
        (Or.inl hsq) (by simp; norm_num)).continuousAt
    · exact (differentiableAt_rayHeckeLExt_nontrivial hM χ.sq (2 * j + sqShift χ) (2 * k)
        (Or.inr h2jk) (by simp; norm_num)).continuousAt
    · have hne1 : (1 : ℂ) + (2 * t : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; exact ht this
      exact (differentiableAt_rayHeckeLExt hM χ.sq (2 * j + sqShift χ) (2 * k)
        (by simp; norm_num) hne1).continuousAt
  intro hzero
  let σseq : ℕ → ℝ := fun n => 1 + 1 / ((n + 1 : ℕ) : ℝ)
  have hσ_gt1 : ∀ n : ℕ, 1 < σseq n := fun n => by
    dsimp only [σseq]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
  have hσ_tend : Tendsto σseq atTop (nhds 1) := by
    simpa [σseq] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hδ_tend : Tendsto (fun n : ℕ => σseq n - 1) atTop (nhds 0) := by
    simpa [sub_self] using hσ_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))
  -- Limit 1: `(σ_n - 1) * L(σ_n, χ₀, 0, 0) → rayPrincipalResidue M`.
  have htriv_not : ¬ ((RayChar.trivial M).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
    refine not_or.mpr ⟨?_, not_not.mpr rfl⟩
    rintro ⟨r, hr, hne⟩
    have hcop : Nat.Coprime r.norm.natAbs M := (Finset.mem_filter.mp hr).2
    have h1 : (RayChar.trivial M).val r = 1 := by unfold RayChar.trivial; dsimp only; split_ifs; rfl
    exact hne h1
  have hlim_pole : Tendsto (fun n : ℕ =>
      ((σseq n - 1 : ℝ) : ℂ) * rayHeckeLExt (RayChar.trivial M) 0 0 (σseq n : ℂ))
      atTop (nhds (rayPrincipalResidue M : ℂ)) := by
    have hσC_tend : Tendsto (fun n : ℕ => (σseq n : ℂ)) atTop (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).comp hσ_tend, Eventually.of_forall fun n => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; have := congrArg Complex.re h; simp at this; linarith [hσ_gt1 n]
    have hzeta_res : Tendsto (fun n : ℕ => ((σseq n : ℂ) - 1) * riemannZeta (σseq n : ℂ))
        atTop (nhds 1) := riemannZeta_residue_one.comp hσC_tend
    have hrem_cont : ContinuousAt (rayHeckeLRemainder (RayChar.trivial M) 0 0) 1 := by
      have hU_open : IsOpen {w : ℂ | (2 : ℝ) / 3 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      exact ((differentiableOn_rayHeckeLRemainder hM (RayChar.trivial M) 0 0).differentiableAt
        (hU_open.mem_nhds (by simp; norm_num))).continuousAt
    have hrem_tend : Tendsto (fun n : ℕ =>
        ((σseq n - 1 : ℝ) : ℂ) * rayHeckeLRemainder (RayChar.trivial M) 0 0 (σseq n : ℂ))
        atTop (nhds 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hδ_tend).mul
        (hrem_cont.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).comp hσ_tend))
    have hmain := (hzeta_res.const_mul (rayPrincipalResidue M : ℂ)).add hrem_tend
    simp only [mul_one, add_zero] at hmain
    convert hmain using 1
    ext n; simp only [rayHeckeLExt, htriv_not, ↓reduceIte]; push_cast; ring
  -- Limit 2: `L(σ_n + it, χ, j, k) / (σ_n - 1) → L'(1 + it, χ, j, k)`.
  have hlim_zero : Tendsto (fun n : ℕ =>
      rayHeckeLExt χ j k ((σseq n : ℂ) + (t : ℂ) * I) / ((σseq n - 1 : ℝ) : ℂ))
      atTop (nhds (deriv (rayHeckeLExt χ j k) (1 + (t : ℂ) * I))) := by
    have hδC_tend : Tendsto (fun n : ℕ => ((σseq n - 1 : ℝ) : ℂ)) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 0).comp hδ_tend, Eventually.of_forall fun n => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith [hσ_gt1 n]
    have hcomp := (h1_diff.hasDerivAt.tendsto_slope_zero).comp hδC_tend
    convert hcomp using 1
    ext n
    simp only [Function.comp_apply, smul_eq_mul, hzero, sub_zero, div_eq_inv_mul]
    congr 2; push_cast; ring
  -- Limit 3: `L(σ_n + 2it, χ², 2j + sqShift χ, 2k) → L(1 + 2it, χ², 2j + sqShift χ, 2k)`.
  have hlim_2t : Tendsto (fun n : ℕ =>
      rayHeckeLExt χ.sq (2 * j + sqShift χ) (2 * k) ((σseq n : ℂ) + (2 * t : ℂ) * I))
      atTop (nhds (rayHeckeLExt χ.sq (2 * j + sqShift χ) (2 * k) (1 + (2 * t : ℂ) * I))) := by
    have harg : Tendsto (fun n : ℕ => (σseq n : ℂ) + (2 * t : ℂ) * I)
        atTop (nhds (1 + (2 * t : ℂ) * I)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hσ_tend).add tendsto_const_nhds
    exact h2_cont.tendsto.comp harg
  have hprod_tend : Tendsto (fun n : ℕ =>
      ‖((σseq n - 1 : ℝ) : ℂ) * rayHeckeLExt (RayChar.trivial M) 0 0 (σseq n : ℂ)‖ ^ 3 *
      ‖rayHeckeLExt χ j k ((σseq n : ℂ) + (t : ℂ) * I) / ((σseq n - 1 : ℝ) : ℂ)‖ ^ 4 *
      ‖rayHeckeLExt χ.sq (2 * j + sqShift χ) (2 * k) ((σseq n : ℂ) + (2 * t : ℂ) * I)‖ *
      (σseq n - 1)) atTop (nhds 0) := by
    simpa using (((hlim_pole.norm.pow 3).mul (hlim_zero.norm.pow 4)).mul hlim_2t.norm).mul hδ_tend
  have hprod_ge1 : ∀ n : ℕ, 1 ≤
      ‖((σseq n - 1 : ℝ) : ℂ) * rayHeckeLExt (RayChar.trivial M) 0 0 (σseq n : ℂ)‖ ^ 3 *
      ‖rayHeckeLExt χ j k ((σseq n : ℂ) + (t : ℂ) * I) / ((σseq n - 1 : ℝ) : ℂ)‖ ^ 4 *
      ‖rayHeckeLExt χ.sq (2 * j + sqShift χ) (2 * k) ((σseq n : ℂ) + (2 * t : ℂ) * I)‖ *
      (σseq n - 1) := by
    intro n
    have hδ_pos : 0 < σseq n - 1 := by linarith [hσ_gt1 n]
    have h341 := rayHeckeL_three_four_one χ j k (hσ_gt1 n) t
    rw [rayHeckeLExt_eq_of_re_gt_one hM _ 0 0 (by simpa using hσ_gt1 n),
      rayHeckeLExt_eq_of_re_gt_one hM χ j k (by simp [hσ_gt1 n]),
      rayHeckeLExt_eq_of_re_gt_one hM χ.sq (2 * j + sqShift χ) (2 * k) (by simp [hσ_gt1 n]),
      norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hcancel : ((σseq n - 1) * ‖rayHeckeL (RayChar.trivial M) 0 0 (σseq n : ℂ)‖) ^ 3 *
        (‖rayHeckeL χ j k ((σseq n : ℂ) + (t : ℂ) * I)‖ / (σseq n - 1)) ^ 4 *
        ‖rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k) ((σseq n : ℂ) + (2 * t : ℂ) * I)‖ * (σseq n - 1) =
        ‖rayHeckeL (RayChar.trivial M) 0 0 (σseq n : ℂ)‖ ^ 3 *
        ‖rayHeckeL χ j k ((σseq n : ℂ) + (t : ℂ) * I)‖ ^ 4 *
        ‖rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k) ((σseq n : ℂ) + (2 * t : ℂ) * I)‖ := by
      field_simp [hδ_pos.ne']
    rw [hcancel]
    exact h341
  have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hprod_tend (Eventually.of_forall hprod_ge1)
  linarith

end HeathBrown2001

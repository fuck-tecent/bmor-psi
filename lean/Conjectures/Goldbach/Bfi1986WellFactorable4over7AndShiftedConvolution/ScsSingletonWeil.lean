import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WeightedTrace

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Singleton-`h` Weil–Peterson spectral large sieve (`ScsSingletonWeil`).

Refines `Dyadic2kLitHighModulusGhClosure`'s `R13Mass.norm_sq_fixedModePoincareLp_le`
by preserving the divisibility filter `N ∣ q` on `EisensteinDenominator N`, and
connects directly to `R15Spec.cost`, `R15Spec.ordinaryCost`, and
`Bfi47Spec.Weighted.weightedExceptionalCost` on the singleton `S = {h}`!

Averaged over any finite set `A_set` of positive levels `a` (with fixed odd padding `m₀ ≥ 1`):
- Regular (`|t_j| ~ T`): `∑_{a ∈ A_set} ordinaryCost (a*m₀) ε T {h} 1 ≤ C_δ * T^2 * (|A_set| + h^(1/2 + δ))`
- Exceptional (`Y ≥ 1`): `∑_{a ∈ A_set} weightedExceptionalCost (a*m₀) ε Y {h} 1 ≤ C_δ * (|A_set| + (Y*h)^(1/2 + δ))`
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators InnerProductSpace
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R13Mass
open Bfi47Spec.Exc Bfi47Spec.Weighted

/-! ### 1. Exact `N ∣ q`-filtered singleton Poincaré `L²` bound -/

set_option maxHeartbeats 1200000 in
/-- Exact `N ∣ q`-filtered version of `R13Mass.norm_sq_fixedModePoincareLp_le`. -/
theorem norm_sq_fixedModePoincareLp_le_dvd (N : ℕ) (m : ℤ) {n : ℕ} (hn : 0 < n)
    {F : ℝ → ℂ} (hF : Continuous F) {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ x ∉ Set.Icc a b, F x = 0) (hC : ∀ x, ‖F x‖ ≤ C) :
    let X := ⌊(n : ℝ) / a⌋₊
    ‖fixedModePoincareLp N m n hn hF ha hS‖ ^ 2 ≤
      (b - a) * C ^ 2 / a ^ 2 *
        (1 + (2 * Real.sqrt (b / a)) *
          ∑ q ∈ (Finset.Icc 1 X).filter (N ∣ ·), diagonalKloostermanNormDiv m q) := by
  let X := ⌊(n : ℝ) / a⌋₊
  let V := fixedModeProfile n F
  let M := (n : ℝ)
  let I := Set.Icc (a / M) (b / M)
  have hM : 0 < M := by dsimp only [M]; exact_mod_cast hn
  have hC₀ : 0 ≤ C := (norm_nonneg (F 0)).trans (hC 0)
  have hL : 0 < a / M := div_pos ha hM
  have hVs := fixedModeProfile_support hn hS
  have hVc := continuous_fixedModeProfile n hF
  let H (q : EisensteinDenominator N) (y : ℝ) : ℂ :=
    kloostermanSum q.val (m : ZMod q.val) (m : ZMod q.val) *
      ∫ x : ℝ, cuspPoincareKernel q.val m V y x * R13Mass.cuspPhase (-m) x
  let T : Finset (EisensteinDenominator N) :=
    (Finset.Icc 1 X).preimage Subtype.val Subtype.val_injective.injOn
  let Z := ∑ q ∈ (Finset.Icc 1 X).filter (N ∣ ·), diagonalKloostermanNormDiv m q
  have hZ : 0 ≤ Z := sum_nonneg fun q _ => diagonalKloostermanNormDiv_nonneg m q
  let B := 2 * Real.sqrt (b / a)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hQ (q : EisensteinDenominator N) : 0 < q.val := q.property.1
  have hFinite (y : ℝ) (hy : y ∈ I) : (∑' q, H q y) = ∑ q ∈ T, H q y := by
    apply tsum_eq_sum
    intro q hq
    have hX : X < q.val := by
      apply lt_of_not_ge
      intro h
      exact hq (Finset.mem_preimage.mpr (Finset.mem_Icc.mpr ⟨hQ q, h⟩))
    have hLarge : (n : ℝ) / a < q.val := (Nat.floor_lt (by positivity)).mp hX
    simp only [H, V, integral_fixedModePoincareRow_eq_zero hn ha hS hy.1 hLarge m, mul_zero]
  have hNorm (y : ℝ) (hy : y ∈ I) : ‖∑' q, H q y‖ ≤ (B * C / Real.sqrt M) * Z := by
    rw [hFinite y hy]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ T, (B * C / Real.sqrt M) * diagonalKloostermanNormDiv m q.val := by
        apply sum_le_sum
        intro q _
        have hRow := norm_integral_fixedModePoincareRow_le hn (hQ q) hF ha hab hS hC hy m
        simp only [H, norm_mul]
        refine (mul_le_mul_of_nonneg_left hRow (norm_nonneg _)).trans_eq ?_
        rw [diagonalKloostermanNormDiv, dite_eq_left (hQ q)]
        dsimp only [B, M]; ring
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hSub : T.image Subtype.val ⊆ (Finset.Icc 1 X).filter (N ∣ ·) := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hp, p.property.2⟩
        rw [← Finset.sum_image Subtype.val_injective.injOn]
        exact sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => diagonalKloostermanNormDiv_nonneg m q)
  let J (y : ℝ) := (y ^ 2)⁻¹ • (V y * conj (V y + ∑' q, H q y))
  have hJ0 (y : ℝ) (hy : y ∉ I) : J y = 0 := by simp only [J, V, hVs y hy, zero_mul, smul_zero]
  have hJ (y : ℝ) (hy : y ∈ I) : ‖J y‖ ≤ M * C ^ 2 / a ^ 2 * (1 + B * Z) := by
    have hy₀ : 0 < y := hL.trans_le hy.1
    have hY : (y ^ 2)⁻¹ ≤ (M / a) ^ 2 := by
      rw [← inv_pow, ← inv_div]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hL hy.1) _
    have hV (y : ℝ) : ‖V y‖ ≤ C / Real.sqrt M := norm_fixedModeProfile_le hC y
    simp only [J, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (y ^ 2)⁻¹), norm_mul, Complex.norm_conj]
    calc
      _ ≤ (M / a) ^ 2 * ((C / Real.sqrt M) * (C / Real.sqrt M + (B * C / Real.sqrt M) * Z)) := by
        exact mul_le_mul hY (mul_le_mul (hV y) ((norm_add_le _ _).trans (add_le_add (hV y) (hNorm y hy)))
          (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        have hSq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
        rw [show (C / Real.sqrt M) * (C / Real.sqrt M + (B * C / Real.sqrt M) * Z) =
          C ^ 2 / (Real.sqrt M ^ 2) * (1 + B * Z) by ring, hSq]
        field_simp [ha.ne', hM.ne']
  let P := fixedModePoincareLp N m n hn hF ha hS
  let hP := memLp_cuspPoincareSeries N m hVc hL hVs
  have hInn : ⟪P, P⟫_ℂ = ∫ z in R13Mass.gamma0FundamentalDomain N,
      R13Mass.cuspPoincareSeries N m V z * conj (R13Mass.cuspPoincareSeries N m V z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with z hz
    change P z = R13Mass.cuspPoincareSeries N m V z at hz
    rw [RCLike.inner_apply, hz]
  have hIn : ⟪P, P⟫_ℂ = ∫ y in Ioi (0 : ℝ), J y := by
    rw [hInn]
    simpa only [J, H, ite_true, Complex.star_def] using
      cuspPoincareSeries_pair_geometric N m m hVc hVc hL hL hVs hVs
  have hRestr : (∫ y in Ioi (0 : ℝ), J y) = ∫ y in I, J y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun y hy => hL.trans_le hy.1
    · exact fun y hy => hJ0 y hy.2
  have hI : (volume : Measure ℝ) I < ⊤ := isCompact_Icc.measure_lt_top
  have hN := norm_setIntegral_le_of_norm_le_const_ae hI
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun y hy => hJ y hy)
  have hLen : (volume : Measure ℝ).real I = (b - a) / M := by
    rw [measureReal_def]
    change (volume (Set.Icc (a / M) (b / M))).toReal = _
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right hab hM.le))]
    ring
  rw [← hRestr, ← hIn, inner_self_eq_norm_sq_to_K, norm_pow] at hN
  change ‖((‖P‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at hN
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg P), hLen] at hN
  exact hN.trans_eq (by dsimp only [B, Z, X]; field_simp [ha.ne', hM.ne'])

/-! ### 2. Exact bridge from `R15Spec.cost N ε (profile T d) {h} (fun _ => 1)` to `norm_sq_fixedModePoincareLp_le_dvd` -/

/-- Uniform pointwise bound `‖R15Spec.profile T d u‖ ≤ 1`. -/
theorem norm_r15Profile_le_one (T d u : ℝ) : ‖R15Spec.profile T d u‖ ≤ 1 := by
  unfold R15Spec.profile
  split_ifs with hu
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsp : ‖spectralPhase T (Real.log (u / d))‖ = 1 := by
      unfold spectralPhase
      rw [show (T : ℂ) * Complex.I * (Real.log (u / d) : ℂ) =
        ((T * Real.log (u / d) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hsp, mul_one]
    by_cases hs : Real.log (u / d) ∈ Set.Icc (-8 : ℝ) 8
    · have hhc := R15Spec.hat_close hs
      rw [abs_of_nonneg hhc.1]
      refine hhc.2.1.trans ?_
      unfold logHat
      have h1 : 1 - Real.log (u / d) ^ 2 / 64 ≤ 1 := by nlinarith [sq_nonneg (Real.log (u / d))]
      exact max_le zero_le_one h1
    · rw [R15Spec.hat_zero hs, abs_zero]; exact zero_le_one
  · rw [norm_zero]; exact zero_le_one

/-- Exact singleton bridge: `R15Spec.cost N ε (profile T d) {h} (fun _ => 1)` is bounded by
`2 * exp 40 * (1 + ∑_{q ≤ ⌊2π e^8 h / d⌋, N ∣ q} |S(ε h, ε h; q)| / q)`. -/
theorem cost_singleton_profile_le_dvd (N : ℕ) (ε : ℤ) (T : ℝ) {d : ℝ} (hd : 0 < d)
    {h : ℕ} (hh : 0 < h) :
    R15Spec.cost N ε (R15Spec.profile T d) {h} (fun _ => 1) ≤
      (2 * Real.exp 40) *
        (1 + ∑ q ∈ (Finset.Icc 1 ⌊(2 * Real.pi * Real.exp 8) * (h : ℝ) / d⌋₊).filter (N ∣ ·),
          diagonalKloostermanNormDiv (ε * (h : ℤ)) q) := by
  let G : ℝ → ℂ := fun t => (Real.sqrt t : ℂ) * R15Spec.profile T d (2 * Real.pi * t)
  let a : ℝ := d * Real.exp (-8) / (2 * Real.pi)
  let b : ℝ := d * Real.exp 8 / (2 * Real.pi)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) hd.le) (by positivity)
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul
      ((R15Spec.profile_smooth T hd).continuous.comp (continuous_const.mul continuous_id))
  have hG_supp : ∀ t ∉ Set.Icc a b, G t = 0 := by
    intro t ht
    have hnot : 2 * Real.pi * t ∉ Set.Icc (d * Real.exp (-8)) (d * Real.exp 8) := by
      intro hm
      apply ht
      refine ⟨(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith [hm.1]),
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith [hm.2])⟩
    simp only [G, R15Spec.profile_support T hd _ hnot, mul_zero]
  have hG_bd : ∀ t : ℝ, ‖G t‖ ≤ Real.sqrt b := by
    intro t
    by_cases ht : t ∈ Set.Icc a b
    · dsimp only [G]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul (Real.sqrt_le_sqrt ht.2) (norm_r15Profile_le_one T d _) (norm_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    · rw [hG_supp t ht, norm_zero]; exact Real.sqrt_nonneg _
  -- Match `fixedModeProfile h G` with `scaledPoincareProfile (2 * π * h) (profile T d)` for all `y > 0`!
  have hProf_eq : ∀ y : ℝ, 0 < y →
      fixedModeProfile h G y = R13Mass.scaledPoincareProfile (2 * Real.pi * (h : ℝ)) (R15Spec.profile T d) y := by
    intro y hy
    have hh' : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hsh : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hh').ne'
    unfold fixedModeProfile R13Mass.scaledPoincareProfile G
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, Real.sqrt_mul hh'.le,
      ← mul_assoc, inv_mul_cancel₀ hsh, one_mul]
    congr 2; ring
  have hSeed_eq : ∀ z : ℍ,
      R13Mass.cuspPoincareSeries N (ε * (h : ℤ)) (fixedModeProfile h G) z =
        R15Spec.seed N ε (R15Spec.profile T d) h z := by
    intro z
    unfold R15Spec.seed R13Mass.cuspPoincareSeries
    refine tsum_congr fun g => ?_
    unfold R13Mass.cuspPoincareSeed
    rw [hProf_eq _ (UpperHalfPlane.im_pos _)]
    unfold Petersson.cuspPoincareSeed Petersson.scaledPoincareProfile R13Mass.scaledPoincareProfile
    rfl
  -- Match `R15Spec.cost N ε (profile T d) {h} (fun _ => 1)` with `‖fixedModePoincareLp ...‖ ^ 2`!
  let P := fixedModePoincareLp N (ε * (h : ℤ)) h hh hG_cont ha hG_supp
  let hP := memLp_cuspPoincareSeries N (ε * (h : ℤ)) (continuous_fixedModeProfile h hG_cont)
    (div_pos ha (by exact_mod_cast hh)) (fixedModeProfile_support hh hG_supp)
  have hCost_eq : R15Spec.cost N ε (R15Spec.profile T d) {h} (fun _ => 1) = ‖P‖ ^ 2 := by
    unfold R15Spec.cost
    simp only [Finset.sum_singleton, one_mul]
    rw [← real_inner_self_eq_norm_sq P, L2.inner_def]
    change (∫ z, ‖R15Spec.seed N ε (R15Spec.profile T d) h z‖ ^ 2 ∂levelMeasure N) =
      ∫ z, RCLike.re ⟪P z, P z⟫_ℂ ∂cuspDomainMeasure N
    have hmeas : levelMeasure N = cuspDomainMeasure N := rfl
    rw [hmeas]
    refine integral_congr_ae ?_
    filter_upwards [hP.coeFn_toLp] with z hz
    change P z = R13Mass.cuspPoincareSeries N (ε * (h : ℤ)) (fixedModeProfile h G) z at hz
    rw [hz, hSeed_eq z, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
    change _ = (((‖R15Spec.seed N ε (R15Spec.profile T d) h z‖ : ℝ) : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hCost_eq]
  have hbd := norm_sq_fixedModePoincareLp_le_dvd N (ε * (h : ℤ)) hh hG_cont ha hab hG_supp hG_bd
  -- Match the floor cutoff `⌊h / a⌋₊ = ⌊(2π e^8) * h / d⌋₊` and simplify `(b - a) * b / a^2` and `2 √(b / a)`!
  have hcut : (h : ℝ) / a = (2 * Real.pi * Real.exp 8) * (h : ℝ) / d := by
    dsimp only [a]
    rw [Real.exp_neg]
    field_simp [hd.ne', Real.pi_ne_zero, (Real.exp_pos 8).ne']
  rw [hcut] at hbd
  have hba_eq : b / a = Real.exp 16 := by
    dsimp only [a, b]
    rw [div_div_div_cancel_right₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0),
      mul_div_mul_left _ _ hd.ne', ← Real.exp_sub]
    norm_num
  have hsqrt_ba : Real.sqrt (b / a) = Real.exp 8 := by
    rw [hba_eq, show (16 : ℝ) = 8 + 8 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 8).le]
  have hcoef_le : (b - a) * (Real.sqrt b) ^ 2 / a ^ 2 ≤ Real.exp 32 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ b)]
    have h1 : (b - a) * b / a ^ 2 ≤ b * b / a ^ 2 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)) (by positivity)
    have h2 : b * b / a ^ 2 = (b / a) ^ 2 := by ring
    rw [h2, hba_eq, ← Real.exp_nat_mul] at h1
    norm_num at h1
    exact h1
  set Z := ∑ q ∈ (Finset.Icc 1 ⌊(2 * Real.pi * Real.exp 8) * (h : ℝ) / d⌋₊).filter (N ∣ ·),
    diagonalKloostermanNormDiv (ε * (h : ℤ)) q
  have hZ_nn : 0 ≤ Z := sum_nonneg fun q _ => diagonalKloostermanNormDiv_nonneg _ q
  refine hbd.trans ?_
  rw [hsqrt_ba]
  have hbr : 1 + 2 * Real.exp 8 * Z ≤ (2 * Real.exp 8) * (1 + Z) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    nlinarith only [h1, hZ_nn]
  calc (b - a) * (Real.sqrt b) ^ 2 / a ^ 2 * (1 + 2 * Real.exp 8 * Z)
      ≤ Real.exp 32 * ((2 * Real.exp 8) * (1 + Z)) :=
        mul_le_mul hcoef_le hbr (by positivity) (Real.exp_pos 32).le
    _ = (2 * Real.exp 40) * (1 + Z) := by
        rw [show (40 : ℝ) = 32 + 8 by norm_num, Real.exp_add]; ring

/-! ### 3. Averaged over `a ∈ A_set` via Weil bound for `S(h, h; q)` -/

/-- Averaging the `a * m₀ ∣ q` diagonal Kloosterman sum over any finite set `A_set` of positive
integers (`m₀ ≥ 1`): bounded purely by `C_J * X^(1/2 + 2/J) * h^(1/J)` with NO factor of `|A_set|`! -/
theorem sum_dvd_diagonalKloostermanNormDiv_le (J : ℕ) (hJ : 0 < J) {m₀ h : ℕ} (hm₀ : 0 < m₀) (hh : 0 < h)
    {ε : ℤ} (hε : |ε| = 1) (A_set : Finset ℕ) (hA : ∀ a ∈ A_set, 0 < a) (X : ℕ) :
    (∑ a ∈ A_set, ∑ q ∈ (Finset.Icc 1 X).filter (a * m₀ ∣ ·), diagonalKloostermanNormDiv (ε * (h : ℤ)) q) ≤
      2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 * (X : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ (1 / (J : ℝ)) := by
  let C : ℝ := (J : ℝ) ^ (2 ^ J : ℕ)
  let δ : ℝ := 1 / (J : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hm_abs : (ε * (h : ℤ)).natAbs = h := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : (ε.natAbs : ℤ) = 1 := by rw [Int.natCast_natAbs, hε]
    have h2 : ε.natAbs = 1 := by exact_mod_cast h1
    rw [h2, one_mul]
  -- Swap sums: `∑ a ∈ A_set, ∑ q ≤ X, 1_{a*m₀ ∣ q} f(q) = ∑ q ≤ X, #{a ∈ A_set : a*m₀ ∣ q} * f(q)`!
  have hswap :
      (∑ a ∈ A_set, ∑ q ∈ (Finset.Icc 1 X).filter (a * m₀ ∣ ·), diagonalKloostermanNormDiv (ε * (h : ℤ)) q) =
      ∑ q ∈ Finset.Icc 1 X,
        ((A_set.filter (fun a => a * m₀ ∣ q)).card : ℝ) * diagonalKloostermanNormDiv (ε * (h : ℤ)) q := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hcard_le (q : ℕ) (hq : q ∈ Finset.Icc 1 X) :
      ((A_set.filter (fun a => a * m₀ ∣ q)).card : ℝ) ≤ C * (X : ℝ) ^ δ := by
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqX : (q : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hcard_div : (A_set.filter (fun a => a * m₀ ∣ q)).card ≤ q.divisors.card := by
      have hinj : Set.InjOn (fun a => a * m₀) ↑(A_set.filter (fun a => a * m₀ ∣ q)) :=
        fun a₁ _ a₂ _ heq => Nat.eq_of_mul_eq_mul_right hm₀ heq
      have hsub : (A_set.filter (fun a => a * m₀ ∣ q)).image (fun a => a * m₀) ⊆ q.divisors := by
        intro d hd
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, hq0.ne'⟩
      calc (A_set.filter (fun a => a * m₀ ∣ q)).card
          = ((A_set.filter (fun a => a * m₀ ∣ q)).image (fun a => a * m₀)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ q.divisors.card := Finset.card_le_card hsub
    exact (by exact_mod_cast hcard_div : ((A_set.filter (fun a => a * m₀ ∣ q)).card : ℝ) ≤ (q.divisors.card : ℝ)).trans
      ((card_divisors_le_rpow J q hJ hq0.ne').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqX hδ) hC))
  have hZ := sum_norm_diagonal_kloosterman_div_le J h X hJ hh (ε * (h : ℤ)) hm_abs
  calc ∑ q ∈ Finset.Icc 1 X,
        ((A_set.filter (fun a => a * m₀ ∣ q)).card : ℝ) * diagonalKloostermanNormDiv (ε * (h : ℤ)) q
      ≤ ∑ q ∈ Finset.Icc 1 X, (C * (X : ℝ) ^ δ) * diagonalKloostermanNormDiv (ε * (h : ℤ)) q :=
        Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_right (hcard_le q hq) (diagonalKloostermanNormDiv_nonneg _ q)
    _ = (C * (X : ℝ) ^ δ) * ∑ q ∈ Finset.Icc 1 X, diagonalKloostermanNormDiv (ε * (h : ℤ)) q :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C * (X : ℝ) ^ δ) * (2 * C ^ 2 * ((X : ℝ) ^ δ * Real.sqrt (X : ℝ)) * (h : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = 2 * C ^ 3 * ((X : ℝ) ^ δ * (X : ℝ) ^ δ * Real.sqrt (X : ℝ)) * (h : ℝ) ^ δ := by ring
    _ = 2 * C ^ 3 * (X : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ δ := by
        congr 2
        by_cases hX0 : X = 0
        · subst hX0
          have h1 : (2 : ℝ)⁻¹ + 2 / (J : ℝ) ≠ 0 := by positivity
          have h2 : δ ≠ 0 := by dsimp only [δ]; positivity
          simp [Real.zero_rpow h1, Real.zero_rpow h2]
        · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX0
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
          congr 1; dsimp only [δ]; ring

/-! ### 4. Main singleton-`h` spectral large sieve bounds (Regular & Exceptional) -/

/-- Averaged Regular (`ordinaryCost`) singleton-`h` Weil–Peterson spectral large sieve:
`∑_{a ∈ A_set} ordinaryCost (a * m₀) ε T {h} 1 ≤ C_reg * T^2 * (|A_set| + h^(1/2 + δ))`! -/
theorem sum_ordinaryCost_singleton_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ (T m₀ h : ℕ), 1 ≤ T → 0 < m₀ → 0 < h →
        ∀ (ε : ℤ), |ε| = 1 →
        ∀ (A_set : Finset ℕ), (∀ a ∈ A_set, 0 < a) →
          (∑ a ∈ A_set, R15Spec.ordinaryCost (a * m₀) ε T {h} (fun _ => 1)) ≤
            C_reg * (T : ℝ) ^ 2 * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ)) := by
  let J : ℕ := Nat.ceil (3 / δ) + 1
  have hJ : 0 < J := Nat.succ_pos _
  have h3J : 3 / (J : ℝ) ≤ δ := by
    have h1 : 3 / δ ≤ (J : ℝ) := (Nat.le_ceil (3 / δ)).trans (by exact_mod_cast Nat.le_succ _)
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    rw [div_le_iff₀ hJpos]
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith only [h2]
  let d_min : ℝ := min lowCenter R15Spec.small
  have hdmin_pos : 0 < d_min := lt_min lowCenter_pos R15Spec.small_pos
  let K_cut : ℝ := 2 * Real.pi * Real.exp 8 / d_min
  have hKcut_pos : 0 < K_cut := by dsimp only [K_cut]; positivity
  let C_weil : ℝ := 2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 * (max 1 K_cut) ^ (1 / 2 + 2 / (J : ℝ))
  let C_reg : ℝ := (4 * testLoss * 257) * (2 * Real.exp 40) * max 1 C_weil
  have hCreg_pos : 0 < C_reg := by
    have := testLoss_pos
    dsimp only [C_reg, C_weil]; positivity
  refine ⟨C_reg, hCreg_pos, ?_⟩
  intro T m₀ h hT hm₀ hh ε hε A_set hA
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  -- Pull `4 * testLoss * T` and `∑ l ∈ range (256 * T + 1)` outside `∑ a ∈ A_set`!
  have hrew :
      (∑ a ∈ A_set, R15Spec.ordinaryCost (a * m₀) ε T {h} (fun _ => 1)) =
      (4 * testLoss * (T : ℝ)) *
        ∑ l ∈ Finset.range (256 * T + 1),
          ∑ a ∈ A_set, R15Spec.cost (a * m₀) ε (R15Spec.probe l) {h} (fun _ => 1) := by
    unfold R15Spec.ordinaryCost
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hrew]
  -- Bound each probe `l` uniformly by `(2 * exp 40) * max 1 C_weil * (|A_set| + h^(1/2 + δ))`!
  have hprobe_bd : ∀ l ∈ Finset.range (256 * T + 1),
      (∑ a ∈ A_set, R15Spec.cost (a * m₀) ε (R15Spec.probe l) {h} (fun _ => 1)) ≤
        (2 * Real.exp 40) * max 1 C_weil * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ)) := by
    intro l _
    let d_l : ℝ := if l < 64 then lowCenter else R15Spec.small
    have hdl_pos : 0 < d_l := by dsimp only [d_l]; split_ifs; exact lowCenter_pos; exact R15Spec.small_pos
    have hdl_ge : d_min ≤ d_l := by dsimp only [d_l, d_min]; split_ifs; exact min_le_left _ _; exact min_le_right _ _
    let X_l : ℕ := ⌊(2 * Real.pi * Real.exp 8) * (h : ℝ) / d_l⌋₊
    have hXl_le : (X_l : ℝ) ≤ max 1 K_cut * (h : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      have h1 : (2 * Real.pi * Real.exp 8) * (h : ℝ) / d_l ≤ K_cut * (h : ℝ) := by
        dsimp only [K_cut]
        rw [show (2 * Real.pi * Real.exp 8) * (h : ℝ) / d_l =
          ((2 * Real.pi * Real.exp 8) / d_l) * (h : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hdmin_pos hdl_ge) hh_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh_pos.le)
    have hper_a : ∀ a ∈ A_set,
        R15Spec.cost (a * m₀) ε (R15Spec.probe l) {h} (fun _ => 1) ≤
          (2 * Real.exp 40) *
            (1 + ∑ q ∈ (Finset.Icc 1 X_l).filter (a * m₀ ∣ ·),
              diagonalKloostermanNormDiv (ε * (h : ℤ)) q) := fun a _ =>
      cost_singleton_profile_le_dvd (a * m₀) ε (testSpeed l) hdl_pos hh
    have hsum_a := (Finset.sum_le_sum hper_a).trans_eq (by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one])
    have hweil := sum_dvd_diagonalKloostermanNormDiv_le J hJ hm₀ hh hε A_set hA X_l
    have hweil_h :
        2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 * (X_l : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ (1 / (J : ℝ)) ≤
          C_weil * (h : ℝ) ^ (1 / 2 + δ) := by
      have hXr : (X_l : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) ≤ (max 1 K_cut) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) := by
        calc (X_l : ℝ) ^ (1 / 2 + 2 / (J : ℝ))
            ≤ (max 1 K_cut * (h : ℝ)) ^ (1 / 2 + 2 / (J : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hXl_le (by positivity)
          _ = _ := Real.mul_rpow (by positivity) hh_pos.le
      calc 2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 * (X_l : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ (1 / (J : ℝ))
          ≤ 2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 *
              ((max 1 K_cut) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ (1 / 2 + 2 / (J : ℝ))) * (h : ℝ) ^ (1 / (J : ℝ)) := by
            gcongr
        _ = C_weil * ((h : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ (1 / (J : ℝ))) := by
            dsimp only [C_weil]; ring
        _ = C_weil * (h : ℝ) ^ (1 / 2 + 3 / (J : ℝ)) := by
            rw [← Real.rpow_add hh_pos]; congr 2; ring
        _ ≤ C_weil * (h : ℝ) ^ (1 / 2 + δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh1 (by linarith only [h3J])) (by dsimp only [C_weil]; positivity)
    refine hsum_a.trans ?_
    have hbr : (A_set.card : ℝ) + ∑ a ∈ A_set, ∑ q ∈ (Finset.Icc 1 X_l).filter (a * m₀ ∣ ·),
          diagonalKloostermanNormDiv (ε * (h : ℤ)) q ≤
        max 1 C_weil * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ)) := by
      have h1 : (A_set.card : ℝ) ≤ max 1 C_weil * (A_set.card : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)
      have h2 : ∑ a ∈ A_set, ∑ q ∈ (Finset.Icc 1 X_l).filter (a * m₀ ∣ ·),
            diagonalKloostermanNormDiv (ε * (h : ℤ)) q ≤
          max 1 C_weil * (h : ℝ) ^ (1 / 2 + δ) :=
        (hweil.trans hweil_h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      linarith only [h1, h2]
    exact (mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq (by ring)
  have hsum_l :
      (∑ l ∈ Finset.range (256 * T + 1),
        ∑ a ∈ A_set, R15Spec.cost (a * m₀) ε (R15Spec.probe l) {h} (fun _ => 1)) ≤
      (257 * (T : ℝ)) * ((2 * Real.exp 40) * max 1 C_weil * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ))) := by
    calc _ ≤ ∑ _l ∈ Finset.range (256 * T + 1),
            ((2 * Real.exp 40) * max 1 C_weil * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ))) :=
          Finset.sum_le_sum hprobe_bd
      _ = ((256 * T + 1 : ℕ) : ℝ) *
            ((2 * Real.exp 40) * max 1 C_weil * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (257 * (T : ℝ)) *
            ((2 * Real.exp 40) * max 1 C_weil * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; linarith only [hT1]
  have htl := testLoss_pos
  calc (4 * testLoss * (T : ℝ)) *
        ∑ l ∈ Finset.range (256 * T + 1),
          ∑ a ∈ A_set, R15Spec.cost (a * m₀) ε (R15Spec.probe l) {h} (fun _ => 1)
      ≤ (4 * testLoss * (T : ℝ)) *
          ((257 * (T : ℝ)) * ((2 * Real.exp 40) * max 1 C_weil * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ)))) :=
        mul_le_mul_of_nonneg_left hsum_l (by positivity)
    _ = C_reg * (T : ℝ) ^ 2 * ((A_set.card : ℝ) + (h : ℝ) ^ (1 / 2 + δ)) := by
        dsimp only [C_reg]; ring

/-- Averaged Exceptional (`weightedExceptionalCost`) singleton-`h` Weil–Peterson spectral large sieve:
`∑_{a ∈ A_set} weightedExceptionalCost (a * m₀) ε Y {h} 1 ≤ C_exc * (|A_set| + (Y * h)^(1/2 + δ))`! -/
theorem sum_weightedExceptionalCost_singleton_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_exc : ℝ, 0 < C_exc ∧
      ∀ (Y : ℝ), 1 ≤ Y →
        ∀ (m₀ h : ℕ), 0 < m₀ → 0 < h →
        ∀ (ε : ℤ), |ε| = 1 →
        ∀ (A_set : Finset ℕ), (∀ a ∈ A_set, 0 < a) →
          (∑ a ∈ A_set, weightedExceptionalCost (a * m₀) ε Y {h} (fun _ => 1)) ≤
            C_exc * ((A_set.card : ℝ) + (Y * (h : ℝ)) ^ (1 / 2 + δ)) := by
  let J : ℕ := Nat.ceil (3 / δ) + 1
  have hJ : 0 < J := Nat.succ_pos _
  have h3J : 3 / (J : ℝ) ≤ δ := by
    have h1 : 3 / δ ≤ (J : ℝ) := (Nat.le_ceil (3 / δ)).trans (by exact_mod_cast Nat.le_succ _)
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    rw [div_le_iff₀ hJpos]
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith only [h2]
  let K_cut : ℝ := 2 * Real.pi * Real.exp 8 / R15Spec.small
  have hKcut_pos : 0 < K_cut := by have := R15Spec.small_pos; dsimp only [K_cut]; positivity
  let C_weil : ℝ := 2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 * (max 1 K_cut) ^ (1 / 2 + 2 / (J : ℝ))
  let C_exc : ℝ := (exceptionalMinimum ^ 2)⁻¹ * (2 * Real.exp 40) * max 1 C_weil
  have hCexc_pos : 0 < C_exc := by
    have := exceptionalMinimum_pos
    dsimp only [C_exc, C_weil]; positivity
  refine ⟨C_exc, hCexc_pos, ?_⟩
  intro Y hY m₀ h hm₀ hh ε hε A_set hA
  have hYpos : 0 < Y := by linarith only [hY]
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hYh1 : 1 ≤ Y * (h : ℝ) := one_le_mul_of_one_le_of_one_le hY hh1
  have hYh_pos : 0 < Y * (h : ℝ) := mul_pos hYpos hh_pos
  have hd_pos : 0 < R15Spec.small / Y := div_pos R15Spec.small_pos hYpos
  let X_y : ℕ := ⌊(2 * Real.pi * Real.exp 8) * (h : ℝ) / (R15Spec.small / Y)⌋₊
  have hXy_le : (X_y : ℝ) ≤ max 1 K_cut * (Y * (h : ℝ)) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    have h1 : (2 * Real.pi * Real.exp 8) * (h : ℝ) / (R15Spec.small / Y) = K_cut * (Y * (h : ℝ)) := by
      dsimp only [K_cut]; field_simp [R15Spec.small_pos.ne', hYpos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hYh_pos.le
  unfold weightedExceptionalCost
  rw [← Finset.mul_sum]
  have hper_a : ∀ a ∈ A_set,
      R15Spec.cost (a * m₀) ε (R15Spec.profile 0 (R15Spec.small / Y)) {h} (fun _ => 1) ≤
        (2 * Real.exp 40) *
          (1 + ∑ q ∈ (Finset.Icc 1 X_y).filter (a * m₀ ∣ ·),
            diagonalKloostermanNormDiv (ε * (h : ℤ)) q) := fun a _ =>
    cost_singleton_profile_le_dvd (a * m₀) ε 0 hd_pos hh
  have hsum_a := (Finset.sum_le_sum hper_a).trans_eq (by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one])
  have hweil := sum_dvd_diagonalKloostermanNormDiv_le J hJ hm₀ hh hε A_set hA X_y
  have hweil_Yh :
      2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 * (X_y : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ (1 / (J : ℝ)) ≤
        C_weil * (Y * (h : ℝ)) ^ (1 / 2 + δ) := by
    have hXr : (X_y : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) ≤
        (max 1 K_cut) ^ (1 / 2 + 2 / (J : ℝ)) * (Y * (h : ℝ)) ^ (1 / 2 + 2 / (J : ℝ)) := by
      calc (X_y : ℝ) ^ (1 / 2 + 2 / (J : ℝ))
          ≤ (max 1 K_cut * (Y * (h : ℝ))) ^ (1 / 2 + 2 / (J : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hXy_le (by positivity)
        _ = _ := Real.mul_rpow (by positivity) hYh_pos.le
    have hh_le_Yh : (h : ℝ) ^ (1 / (J : ℝ)) ≤ (Y * (h : ℝ)) ^ (1 / (J : ℝ)) :=
      Real.rpow_le_rpow hh_pos.le (le_mul_of_one_le_left hh_pos.le hY) (by positivity)
    calc 2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 * (X_y : ℝ) ^ (1 / 2 + 2 / (J : ℝ)) * (h : ℝ) ^ (1 / (J : ℝ))
        ≤ 2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 3 *
            ((max 1 K_cut) ^ (1 / 2 + 2 / (J : ℝ)) * (Y * (h : ℝ)) ^ (1 / 2 + 2 / (J : ℝ))) *
            (Y * (h : ℝ)) ^ (1 / (J : ℝ)) := by
          gcongr
      _ = C_weil * ((Y * (h : ℝ)) ^ (1 / 2 + 2 / (J : ℝ)) * (Y * (h : ℝ)) ^ (1 / (J : ℝ))) := by
          dsimp only [C_weil]; ring
      _ = C_weil * (Y * (h : ℝ)) ^ (1 / 2 + 3 / (J : ℝ)) := by
          rw [← Real.rpow_add hYh_pos]; congr 2; ring
      _ ≤ C_weil * (Y * (h : ℝ)) ^ (1 / 2 + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hYh1 (by linarith only [h3J]))
            (by dsimp only [C_weil]; positivity)
  have hbr : (A_set.card : ℝ) + ∑ a ∈ A_set, ∑ q ∈ (Finset.Icc 1 X_y).filter (a * m₀ ∣ ·),
        diagonalKloostermanNormDiv (ε * (h : ℤ)) q ≤
      max 1 C_weil * ((A_set.card : ℝ) + (Y * (h : ℝ)) ^ (1 / 2 + δ)) := by
    have h1 : (A_set.card : ℝ) ≤ max 1 C_weil * (A_set.card : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)
    have h2 : ∑ a ∈ A_set, ∑ q ∈ (Finset.Icc 1 X_y).filter (a * m₀ ∣ ·),
          diagonalKloostermanNormDiv (ε * (h : ℤ)) q ≤
        max 1 C_weil * (Y * (h : ℝ)) ^ (1 / 2 + δ) :=
      (hweil.trans hweil_Yh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    linarith only [h1, h2]
  have hem := exceptionalMinimum_pos
  calc (exceptionalMinimum ^ 2)⁻¹ *
        ∑ a ∈ A_set, R15Spec.cost (a * m₀) ε (R15Spec.profile 0 (R15Spec.small / Y)) {h} (fun _ => 1)
      ≤ (exceptionalMinimum ^ 2)⁻¹ *
          ((2 * Real.exp 40) * (max 1 C_weil * ((A_set.card : ℝ) + (Y * (h : ℝ)) ^ (1 / 2 + δ)))) :=
        mul_le_mul_of_nonneg_left (hsum_a.trans (mul_le_mul_of_nonneg_left hbr (by positivity))) (by positivity)
    _ = C_exc * ((A_set.card : ℝ) + (Y * (h : ℝ)) ^ (1 / 2 + δ)) := by
        dsimp only [C_exc]; ring

end Bfi47Scs

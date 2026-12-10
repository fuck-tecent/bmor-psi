import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Objects

/-!
Helper file 1 for GRHBounds: unconditional bounds for zeta and Dirichlet L-functions obtained from
Abel summation (`L(s) = s ∫_1^∞ S(t) t^(-s-1) dt`) and the identity theorem.
-/

namespace GouB2

open MeasureTheory Set Filter

noncomputable section

/-- The tail Mellin integral `∫_{t>1} B(t) t^(-(s+1)) dt`. -/
def tailJ (B : ℝ → ℂ) (s : ℂ) : ℂ := ∫ t in Set.Ioi (1 : ℝ), B t * (t : ℂ) ^ (-(s + 1))

theorem tailJ_ae_bound {B : ℝ → ℂ} {K : ℝ} (hB : ∀ t : ℝ, 1 < t → ‖B t‖ ≤ K) (s : ℂ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ‖B t * (t : ℂ) ^ (-(s + 1))‖ ≤ K * t ^ (-(s.re + 1)) := by
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  exact mul_le_mul_of_nonneg_right (hB t ht) (Real.rpow_nonneg ht0.le _)

theorem tailJ_norm_le {B : ℝ → ℂ} {K : ℝ} (hB : ∀ t : ℝ, 1 < t → ‖B t‖ ≤ K) {s : ℂ}
    (hs : 0 < s.re) : ‖tailJ B s‖ ≤ K / s.re := by
  have ha : -(s.re + 1) < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => K * t ^ (-(s.re + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul K
  have hle : ‖tailJ B s‖ ≤ ∫ t in Set.Ioi (1 : ℝ), K * t ^ (-(s.re + 1)) :=
    norm_integral_le_of_norm_le hint (tailJ_ae_bound hB s)
  have hval : ∫ t in Set.Ioi (1 : ℝ), K * t ^ (-(s.re + 1)) = K / s.re := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow,
      show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq, mul_one_div]
  rw [hval] at hle
  exact hle

theorem tailJ_integrableOn {B : ℝ → ℂ} {K : ℝ} (hBm : Measurable B)
    (hB : ∀ t : ℝ, 1 < t → ‖B t‖ ≤ K) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => B t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have ha : -(s.re + 1) < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => K * t ^ (-(s.re + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul K
  exact Integrable.mono' hint
    (hBm.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable (tailJ_ae_bound hB s)

theorem tailJ_eq_mellin (B : ℝ → ℂ) (z : ℂ) :
    tailJ B z = mellin (Set.indicator (Set.Ioi (1 : ℝ)) B) (-z) := by
  unfold tailJ mellin
  have h1 : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • Set.indicator (Set.Ioi (1 : ℝ)) B t =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun t : ℝ => B t * (t : ℂ) ^ (-(z + 1))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm,
        show -z - 1 = -(z + 1) by ring]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [h1]
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))]

theorem tailJ_differentiableAt {B : ℝ → ℂ} {K : ℝ} (hBm : Measurable B)
    (hB : ∀ t : ℝ, 1 < t → ‖B t‖ ≤ K) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (tailJ B) s := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hB 2 (by norm_num))
  have hfb : ∀ t, ‖Set.indicator (Set.Ioi (1 : ℝ)) B t‖ ≤ K := by
    intro t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht]
      exact hB t ht
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact hK
  have hfm : Measurable (Set.indicator (Set.Ioi (1 : ℝ)) B) := hBm.indicator measurableSet_Ioi
  have hfc : LocallyIntegrableOn (Set.indicator (Set.Ioi (1 : ℝ)) B) (Set.Ioi 0) :=
    ((memLp_top_of_bound hfm.aestronglyMeasurable K
      (Filter.Eventually.of_forall hfb)).locallyIntegrable le_top).locallyIntegrableOn _
  have htop : (Set.indicator (Set.Ioi (1 : ℝ)) B) =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) :=
    Asymptotics.IsBigO.of_bound K (Filter.Eventually.of_forall fun t => by simpa using hfb t)
  have hbot : (Set.indicator (Set.Ioi (1 : ℝ)) B) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    have hmem : Set.Iio (1 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hmem] with t ht
    have hnot : t ∉ Set.Ioi (1 : ℝ) := fun h => lt_asymm (Set.mem_Ioi.mp h) (Set.mem_Iio.mp ht)
    rw [Set.indicator_of_notMem hnot, norm_zero, zero_mul]
  have hd : DifferentiableAt ℂ (mellin (Set.indicator (Set.Ioi (1 : ℝ)) B)) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hfc htop (by simpa using hs) hbot (by simp)
  have heq : tailJ B = fun z => mellin (Set.indicator (Set.Ioi (1 : ℝ)) B) (-z) :=
    funext (tailJ_eq_mellin B)
  rw [heq]
  exact hd.comp s differentiableAt_id.neg

/-- Identity theorem on the right half-plane. -/
theorem eq_of_eq_on_re_gt_one {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s : ℂ | 0 < s.re}) (hg : DifferentiableOn ℂ g {s : ℂ | 0 < s.re})
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : ∀ s : ℂ, 0 < s.re → f s = g s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hev : f =ᶠ[nhds (2 : ℂ)] g := by
    have hmem : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem hmem h
  have hEq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hU) hpc h2 hev
  exact fun s hs => hEq hs

/-! ### Character sums and the L-function -/

theorem char_sum_range_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, χ (k : ZMod q)‖ ≤ q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n q with hn | hn
    · calc ‖∑ k ∈ Finset.range n, χ (k : ZMod q)‖
          ≤ ∑ k ∈ Finset.range n, ‖χ (k : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
        _ = n := by simp
        _ ≤ q := by exact_mod_cast hn.le
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + q := ⟨n - q, by omega⟩
      have hzero : ∑ k ∈ Finset.range q, χ ((m + k : ℕ) : ZMod q) = 0 := by
        have h1 : ∑ k ∈ Finset.range q, χ ((m + k : ℕ) : ZMod q) =
            ∑ a : ZMod q, χ ((m : ZMod q) + a) := by
          refine Finset.sum_nbij' (fun k => (k : ZMod q)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
          · intro k _
            exact Finset.mem_univ _
          · intro a _
            exact Finset.mem_range.mpr (ZMod.val_lt a)
          · intro k hk
            exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
          · intro a _
            exact ZMod.natCast_zmod_val a
          · intro k _
            rw [Nat.cast_add]
        rw [h1, Fintype.sum_equiv (Equiv.addLeft (m : ZMod q))
          (fun a => χ ((m : ZMod q) + a)) (fun a => χ a) (fun a => rfl)]
        exact MulChar.sum_eq_zero_of_ne_one hχ
      rw [Finset.sum_range_add, hzero, add_zero]
      exact ih m (by have := NeZero.pos q; omega)

theorem char_sum_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ 2 * q := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) =
      ∑ k ∈ Finset.range (n + 1), χ (k : ZMod q) - χ ((0 : ℕ) : ZMod q) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (n + 1)]
      ring
  rw [h]
  have h1 := char_sum_range_le χ hχ (n + 1)
  have h2 : ‖χ ((0 : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  calc ‖∑ k ∈ Finset.range (n + 1), χ (k : ZMod q) - χ ((0 : ℕ) : ZMod q)‖
      ≤ ‖∑ k ∈ Finset.range (n + 1), χ (k : ZMod q)‖ + ‖χ ((0 : ℕ) : ZMod q)‖ := norm_sub_le _ _
    _ ≤ q + 1 := add_le_add h1 h2
    _ ≤ 2 * q := by linarith

/-- Partial sums of a character, as a function of a real variable. -/
def chiSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)

theorem measurable_chiSum {q : ℕ} (χ : DirichletCharacter ℂ q) : Measurable (chiSum χ) :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q))).comp
    Nat.measurable_floor

theorem LFunction_eq_tail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : DirichletCharacter.LFunction χ s = s * tailJ (chiSum χ) s := by
  have hb : ∀ t : ℝ, 1 < t → ‖chiSum χ t‖ ≤ 2 * q := fun t _ => char_sum_Icc_le χ hχ _
  refine eq_of_eq_on_re_gt_one (f := DirichletCharacter.LFunction χ)
    (g := fun s => s * tailJ (chiSum χ) s) ?_ ?_ ?_ s hs
  · exact (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  · intro z hz
    exact (differentiableAt_id.mul
      (tailJ_differentiableAt (measurable_chiSum χ) hb hz)).differentiableWithinAt
  · intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => χ (n : ZMod q)) k) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (0 : ℝ) :=
      Asymptotics.IsBigO.of_bound (2 * q) (Filter.Eventually.of_forall fun n => by
        simpa using char_sum_Icc_le χ hχ n)
    exact LSeries_eq_mul_integral _ le_rfl (lt_trans zero_lt_one hz)
      (χ.LSeriesSummable_of_one_lt_re hz) hO

theorem LFunction_poly_bound_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 / 4 ≤ s.re) : ‖DirichletCharacter.LFunction χ s‖ ≤ 8 * (q : ℝ) * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hb : ∀ t : ℝ, 1 < t → ‖chiSum χ t‖ ≤ 2 * q := fun t _ => char_sum_Icc_le χ hχ _
  rw [LFunction_eq_tail χ hχ hs0, norm_mul]
  have h1 := tailJ_norm_le hb hs0
  have h2 : 2 * (q : ℝ) / s.re ≤ 8 * q := by
    rw [div_le_iff₀ hs0]
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  calc ‖s‖ * ‖tailJ (chiSum χ) s‖ ≤ ‖s‖ * (8 * q) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
    _ = 8 * q * ‖s‖ := by ring

/-! ### Zeta -/

/-- `t - ⌊t⌋₊`. -/
def fracN (t : ℝ) : ℂ := (t : ℂ) - (⌊t⌋₊ : ℂ)

theorem measurable_fracN : Measurable fracN :=
  Complex.measurable_ofReal.sub
    ((measurable_from_nat (f := fun n : ℕ => (n : ℂ))).comp Nat.measurable_floor)

theorem norm_fracN_le (t : ℝ) (ht : 1 < t) : ‖fracN t‖ ≤ 1 := by
  have h0 : (0 : ℝ) ≤ t := by linarith
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one t
  have h3 : fracN t = ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) := by simp [fracN]
  rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- `(s - 1) ζ(s)`, entire. -/
def Z1 : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

theorem Z1_of_ne_one {s : ℂ} (hs : s ≠ 1) : Z1 s = (s - 1) * riemannZeta s := by
  unfold Z1 DirichletCharacter.LFunctionTrivChar₁
  rw [Function.update_of_ne hs]
  simp [DirichletCharacter.LFunctionTrivChar]

theorem differentiable_Z1 : Differentiable ℂ Z1 :=
  DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem Z1_one_ne_zero : Z1 1 ≠ 0 := DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1

theorem zeta_eq_tail {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (1 / (s - 1) - tailJ fracN s) := by
  have hs0 : 0 < s.re := by linarith
  have hneg : (-s).re < -1 := by simpa using hs
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => by simp)
  have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hO
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [h]
  congr 1
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hneg zero_lt_one
  have hI2 := tailJ_integrableOn measurable_fracN norm_fracN_le hs0
  have hcongr : ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
      ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (-s) - fracN t * (t : ℂ) ^ (-(s + 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one ht).ne'
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [show -s = 1 + -(s + 1) by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      mul_one]
    rw [hpow]
    unfold fracN
    ring
  rw [hcongr, integral_sub hI1 hI2, integral_Ioi_cpow_of_lt hneg zero_lt_one]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  unfold tailJ
  congr 1
  rw [show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]

theorem Z1_eq_tail {s : ℂ} (hs : 0 < s.re) : Z1 s = s - s * (s - 1) * tailJ fracN s := by
  refine eq_of_eq_on_re_gt_one (f := Z1) (g := fun s => s - s * (s - 1) * tailJ fracN s)
    ?_ ?_ ?_ s hs
  · exact differentiable_Z1.differentiableOn
  · intro z hz
    have hJ := tailJ_differentiableAt measurable_fracN norm_fracN_le hz
    exact (differentiableAt_id.sub ((differentiableAt_id.mul
      (differentiableAt_id.sub_const 1)).mul hJ)).differentiableWithinAt
  · intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp at hz
    have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    show Z1 z = z - z * (z - 1) * tailJ fracN z
    rw [Z1_of_ne_one hz1, zeta_eq_tail hz]
    have h3 : (z - 1) * (z * (1 / (z - 1) - tailJ fracN z)) =
        z * ((z - 1) * (1 / (z - 1))) - z * (z - 1) * tailJ fracN z := by ring
    rw [h3, mul_one_div_cancel h1, mul_one]

theorem zeta_poly_bound_aux {s : ℂ} (hs : 1 / 4 ≤ s.re) (h1 : 1 / 4 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 8 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hne : s - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  have hs1 : s ≠ 1 := sub_ne_zero.mp hne
  have hpos : 0 < ‖s - 1‖ := norm_pos_iff.mpr hne
  have hz : riemannZeta s = Z1 s / (s - 1) := by
    rw [Z1_of_ne_one hs1, mul_div_cancel_left₀ _ hne]
  have hJ : ‖tailJ fracN s‖ ≤ 4 := by
    refine (tailJ_norm_le norm_fracN_le hs0).trans ?_
    rw [div_le_iff₀ hs0]
    linarith
  rw [hz, Z1_eq_tail hs0, norm_div, div_le_iff₀ hpos]
  have ha : ‖s‖ ≤ ‖s‖ * (4 * ‖s - 1‖) := by nlinarith [norm_nonneg s]
  have hb : ‖s‖ * ‖s - 1‖ * ‖tailJ fracN s‖ ≤ ‖s‖ * ‖s - 1‖ * 4 :=
    mul_le_mul_of_nonneg_left hJ (by positivity)
  calc ‖s - s * (s - 1) * tailJ fracN s‖ ≤ ‖s‖ + ‖s * (s - 1) * tailJ fracN s‖ := norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖tailJ fracN s‖ := by rw [norm_mul, norm_mul]
    _ ≤ 8 * ‖s‖ * ‖s - 1‖ := by linarith

/-! ### The region of absolute convergence -/

theorem LFunction_sub_one_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 2 ≤ s.re) : ‖DirichletCharacter.LFunction χ s - 1‖ ≤ 2 / 3 := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n) :=
    χ.LSeriesSummable_of_one_lt_re hs1
  have h2 := hsum.sum_add_tsum_nat_add 2
  have e0 : LSeries.term (fun n : ℕ => χ (n : ZMod q)) s 0 = 0 := LSeries.term_zero _ _
  have e1 : LSeries.term (fun n : ℕ => χ (n : ZMod q)) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp
  rw [Finset.sum_range_succ, Finset.sum_range_one, e0, e1] at h2
  have hL : DirichletCharacter.LFunction χ s - 1 =
      ∑' i : ℕ, LSeries.term (fun n : ℕ => χ (n : ZMod q)) s (i + 2) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs1, LSeries, ← h2]
    ring
  have hterm : ∀ i : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) s (i + 2)‖ ≤
      1 / ((i + 2 : ℕ) : ℝ) ^ 2 := by
    intro i
    rw [LSeries.norm_term_eq, ite_eq_right (by omega)]
    have hn1 : (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 2)
    have hpow : ((i + 2 : ℕ) : ℝ) ^ 2 ≤ ((i + 2 : ℕ) : ℝ) ^ s.re := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hs
    have hpos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) ^ 2 := by positivity
    calc ‖χ ((i + 2 : ℕ) : ZMod q)‖ / ((i + 2 : ℕ) : ℝ) ^ s.re
        ≤ 1 / ((i + 2 : ℕ) : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
      _ ≤ 1 / ((i + 2 : ℕ) : ℝ) ^ 2 := one_div_le_one_div_of_le hpos hpow
  have hz2 := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hz2
  have hz : ∑' i : ℕ, (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 6 - 1 := by
    have e : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 + 1 / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    linarith
  have hsumn : Summable (fun i : ℕ => ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) s (i + 2)‖) :=
    ((summable_nat_add_iff 2).mpr hsum).norm
  have hsumz : Summable (fun i : ℕ => (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
  have hle : ‖∑' i : ℕ, LSeries.term (fun n : ℕ => χ (n : ZMod q)) s (i + 2)‖ ≤
      ∑' i : ℕ, (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2 :=
    (norm_tsum_le_tsum_norm hsumn).trans (hasSum_le hterm hsumn.hasSum hsumz.hasSum)
  rw [hL]
  refine hle.trans ?_
  rw [hz]
  have hp2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  linarith

theorem LFunction_norm_le_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 2 ≤ s.re) : ‖DirichletCharacter.LFunction χ s‖ ≤ 2 := by
  have h := LFunction_sub_one_norm_le χ hs
  have h2 := norm_le_insert' (DirichletCharacter.LFunction χ s) 1
  rw [norm_one] at h2
  linarith

theorem LFunction_norm_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 2 ≤ s.re) : 1 / 3 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have h := LFunction_sub_one_norm_le χ hs
  have h2 := norm_le_insert' (1 : ℂ) (DirichletCharacter.LFunction χ s)
  rw [norm_one, norm_sub_rev] at h2
  linarith

theorem zeta_norm_le_two {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 2 := by
  have h := LFunction_norm_le_two (1 : DirichletCharacter ℂ 1) hs
  rwa [DirichletCharacter.LFunction_modOne_eq] at h

theorem zeta_norm_ge {s : ℂ} (hs : 2 ≤ s.re) : 1 / 3 ≤ ‖riemannZeta s‖ := by
  have h := LFunction_norm_ge (1 : DirichletCharacter ℂ 1) hs
  rwa [DirichletCharacter.LFunction_modOne_eq] at h

end

end GouB2

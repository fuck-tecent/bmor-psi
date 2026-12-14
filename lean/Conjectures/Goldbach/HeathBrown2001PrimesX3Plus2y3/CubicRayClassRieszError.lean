import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassRieszMellin

/-!
# Module 66b: Uniform Riesz-2 Error Bound via Rectangular Contour Shift

Applies Cauchy's rectangle theorem to `rayPrimeReg` on the zero-free region
to bound `||rayRiesz2 chi j k X - delta_triv * (X - 1)^3 / 6|| <= C_M * X^3 / (log X)^38`
uniformly for `|j|, |k| <= (log X)^5`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators MeasureTheory
open scoped Classical Real FourierTransform Pointwise

noncomputable section

/-! ### 3. Rectangular Contour Shift & Uniform Riesz-2 Error Bound -/

/-- Super-polynomial decay helper: for any `c > 0`, eventually
    `(log X)^50 * exp(-c * log X / (24 * log(log X))) <= 1`. -/
private lemma superpoly_decay_log {c : ℝ} (hc : 0 < c) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (Real.log X) ^ 50 * Real.exp (-(c * Real.log X / (24 * Real.log (Real.log X)))) ≤ 1 := by
  have htend : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
    simpa using h1
  have hlt : ∀ᶠ u : ℝ in atTop, (Real.log u) ^ 2 / u < c / 1200 :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨U₀, hU₀⟩ := hlt.exists_forall_of_atTop
  refine ⟨max 16 (Real.exp (max U₀ 4)), le_max_left _ _, fun X hX => ?_⟩
  have hlogX_ge : max U₀ 4 ≤ Real.log X := by
    rw [← Real.log_exp (max U₀ 4)]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hX)
  set u : ℝ := Real.log X
  have hu4 : 4 ≤ u := le_trans (le_max_right _ _) hlogX_ge
  have huU : U₀ ≤ u := le_trans (le_max_left _ _) hlogX_ge
  have hdiv : (Real.log u) ^ 2 / u < c / 1200 := hU₀ u huU
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have h50 : 50 * Real.log u ≤ c * u / (24 * Real.log u) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : (Real.log u) ^ 2 < (c / 1200) * u := (div_lt_iff₀ (by linarith : 0 < u)).mp hdiv
    nlinarith
  have hpow_eq : u ^ 50 = Real.exp (50 * Real.log u) := by
    rw [show (50 : ℝ) * Real.log u = ((50 : ℕ) : ℝ) * Real.log u by norm_num,
      ← Real.log_pow, Real.exp_log (pow_pos (by linarith) 50)]
  rw [hpow_eq, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- Uniform bound `‖rayPrimeDirichlet χ j k (c + t*I)‖ ≤ C₀ / (c - 1)` for `1 < c ≤ 2`. -/
private lemma norm_rayPrimeDirichlet_le_inv_sub_one :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (M : ℕ) (χ : RayChar M) (j k : ℤ) (c t : ℝ),
      1 < c → c ≤ 2 → ‖rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I)‖ ≤ C₀ / (c - 1) := by
  obtain ⟨c1, C1, hc1_pos, _, hC1_pos, hreg1⟩ := rayPrimeReg_holo_and_bound (M := 1) le_rfl
  refine ⟨1 + C1 * (Real.log 4) ^ 2, by positivity, fun M χ j k c t hc hc2 => ?_⟩
  have hdom : Summable (fun n : ℕ => (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c)) :=
    summable_primeIdealNormCount_log_rpow hc
  have hterm : ∀ n : ℕ,
      ‖rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c) := by
    intro n
    by_cases hn1 : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp [rayPrimeCoeff_zero, primeIdealNormCount_zero]
      · simp [rayPrimeCoeff_one, primeIdealNormCount_one]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1_le
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
      rw [hre, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      gcongr; exact norm_rayPrimeCoeff_le χ j k n
  have hsn : Summable (fun n : ℕ =>
      ‖rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
  -- Compare the majorant with `rayPrimeDirichlet (RayChar.trivial 1) 0 0 c`
  have htriv_eq : ∀ n : ℕ,
      rayPrimeCoeff (RayChar.trivial 1) 0 0 n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (c : ℂ) =
      (((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c) : ℝ) : ℂ) := by
    intro n
    by_cases hn1 : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp [rayPrimeCoeff_zero, primeIdealNormCount_zero]
      · simp [rayPrimeCoeff_one, primeIdealNormCount_one]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hrc : rayPrimeCoeff (RayChar.trivial 1) 0 0 n = (primeIdealNormCount n : ℂ) := by
        unfold rayPrimeCoeff primeIdealNormCount
        have h1 : ∀ p ∈ primeIdealNormFinset n, rayGrossenchar (RayChar.trivial 1) 0 0 p = 1 := by
          intro p hp
          simp only [primeIdealNormFinset, Finset.mem_filter] at hp
          have hp0 : p ≠ 0 := hp.2.ne_zero
          simp [rayGrossenchar, RayChar.trivial, thetaOf, deltaOf, grossencharReal, hp0]
          intro h; norm_num at h
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hnc : ((n : ℂ) ^ (c : ℂ)) = (((n : ℝ) ^ c : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
      rw [hrc, hnc, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.rpow_neg hn_pos.le]
      push_cast; ring
  have hsum_eq : (∑' n : ℕ, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c)) =
      (rayPrimeDirichlet (RayChar.trivial 1) 0 0 (c : ℂ)).re := by
    unfold rayPrimeDirichlet
    simp_rw [htriv_eq]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hreg_eq := rayPrimeReg_eq_on_re_gt_one (M := 1) le_rfl (RayChar.trivial 1) 0 0
    (s := (c : ℂ)) (by simpa using hc)
  have hnot_nt : ¬ ((RayChar.trivial 1).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
    simp [RayChar.isNontrivial, RayChar.trivial]
  simp only [hnot_nt, ↓reduceIte] at hreg_eq
  have htriv_re_le : (rayPrimeDirichlet (RayChar.trivial 1) 0 0 (c : ℂ)).re ≤
      1 / (c - 1) + C1 * (Real.log 4) ^ 2 := by
    have hsplit : rayPrimeDirichlet (RayChar.trivial 1) 0 0 (c : ℂ) =
        1 / ((c : ℂ) - 1) + rayPrimeReg (RayChar.trivial 1) 0 0 (c : ℂ) := by
      rw [hreg_eq]; ring
    rw [hsplit, Complex.add_re]
    have h1re : (1 / ((c : ℂ) - 1)).re = 1 / (c - 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [h1re]
    have hreg_bnd := (hreg1 (RayChar.trivial 1) 0 0 (c : ℂ) (by
      simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_add, Int.cast_zero]
      have hpos : 0 < c1 / Real.log 4 := div_pos hc1_pos (Real.log_pos (by norm_num))
      linarith) (by simpa using hc2)).2
    have hre_le : (rayPrimeReg (RayChar.trivial 1) 0 0 (c : ℂ)).re ≤
        ‖rayPrimeReg (RayChar.trivial 1) 0 0 (c : ℂ)‖ := Complex.re_le_norm _
    simp only [Complex.ofReal_im, abs_zero, zero_add, Int.cast_zero] at hreg_bnd
    linarith
  have hcm1_le1 : c - 1 ≤ 1 := by linarith
  have hinv_ge1 : (1 : ℝ) ≤ 1 / (c - 1) := (one_le_div (by linarith)).mpr hcm1_le1
  calc ‖rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I)‖
      ≤ ∑' n : ℕ, ‖rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) /
          (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-c) :=
        hsn.tsum_le_tsum hterm hdom
    _ = (rayPrimeDirichlet (RayChar.trivial 1) 0 0 (c : ℂ)).re := hsum_eq
    _ ≤ 1 / (c - 1) + C1 * (Real.log 4) ^ 2 := htriv_re_le
    _ ≤ 1 / (c - 1) + C1 * (Real.log 4) ^ 2 * (1 / (c - 1)) := by
        nlinarith [mul_nonneg hC1_pos.le (sq_nonneg (Real.log 4))]
    _ = (1 + C1 * (Real.log 4) ^ 2) / (c - 1) := by ring

/-- Tail integral bound for `1 / |t|^3` on `{|t| ≥ T}`: `∫_{|t| ≥ T} 1 / |t|^3 dt = 1 / T^2`. -/
private lemma integral_inv_abs_cube_tail {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) {t : ℝ | T ≤ |t|} ∧
    ∫ t in {t : ℝ | T ≤ |t|}, (1 : ℝ) / |t| ^ 3 ≤ 1 / T ^ 2 := by
  have hIoi_int : IntegrableOn (fun t : ℝ => t ^ (-(3 : ℝ))) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hIoi_eq : ∫ t in Set.Ioi T, t ^ (-(3 : ℝ)) = 1 / (2 * T ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT]
    have hpow : T ^ (-(3 : ℝ) + 1) = (T ^ 2)⁻¹ := by
      have h1 : -(3 : ℝ) + 1 = -(2 : ℝ) := by norm_num
      rw [h1, Real.rpow_neg hT.le, Real.rpow_two]
    rw [hpow]; field_simp [hT.ne']; ring
  have hIci_int : IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (Set.Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hIoi_int.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    have ht_pos : 0 < t := lt_trans hT ht
    rw [abs_of_pos ht_pos, Real.rpow_neg ht_pos.le, one_div]
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
  have hIic_int : IntegrableOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (Set.Iic (-T)) := by
    have hcomp := hIci_int.comp_neg
    have hneg_set : -Set.Ici T = Set.Iic (-T) := by
      ext t; simp only [Set.mem_neg, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
    rw [hneg_set] at hcomp
    refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Iic
    simp [abs_neg]
  have hset : {t : ℝ | T ≤ |t|} = Set.Iic (-T) ∪ Set.Ici T := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor
    · rintro (h | h); right; exact h; left; linarith
    · rintro (h | h); right; linarith; left; exact h
  rw [hset]
  refine ⟨hIic_int.union hIci_int, ?_⟩
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ici T) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; linarith
  rw [setIntegral_union hdisj measurableSet_Ici hIic_int hIci_int]
  have hIci_val : ∫ t in Set.Ici T, (1 : ℝ) / |t| ^ 3 = 1 / (2 * T ^ 2) := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcongr : Set.EqOn (fun t : ℝ => (1 : ℝ) / |t| ^ 3) (fun t : ℝ => t ^ (-(3 : ℝ))) (Set.Ioi T) := by
      intro t ht
      dsimp only
      have ht_pos : 0 < t := lt_trans hT ht
      rw [abs_of_pos ht_pos, Real.rpow_neg ht_pos.le, one_div]
      have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hIoi_eq]
  have hIic_val : ∫ t in Set.Iic (-T), (1 : ℝ) / |t| ^ 3 = 1 / (2 * T ^ 2) := by
    have h := integral_comp_neg_Iic (-T) (fun x : ℝ => (1 : ℝ) / |x| ^ 3)
    simp only [abs_neg, neg_neg] at h
    rw [h, ← integral_Ici_eq_integral_Ioi, hIci_val]
  rw [hIic_val, hIci_val]
  have hsum : 1 / (2 * T ^ 2) + 1 / (2 * T ^ 2) = 1 / T ^ 2 := by ring
  linarith

set_option maxHeartbeats 400000 in
/-- Express `rayRiesz2 - mainTerm` as a vertical integral of `rayPrimeReg`. -/
private lemma rayRiesz2_sub_main_eq_integral {M : ℕ} (hM : 1 ≤ M)
    {c_M C_M C₀ : ℝ} (hcM_pos : 0 < c_M)
    (hreg : ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
      1 - c_M / Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) ≤ s.re → s.re ≤ 2 →
        DifferentiableAt ℂ (rayPrimeReg χ j k) s ∧
          ‖rayPrimeReg χ j k s‖ ≤ C_M * (Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)) ^ 2)
    (hdir : ∀ (M' : ℕ) (χ : RayChar M') (j k : ℤ) (c t : ℝ),
      1 < c → c ≤ 2 → ‖rayPrimeDirichlet χ j k ((c : ℂ) + (t : ℂ) * I)‖ ≤ C₀ / (c - 1))
    (χ : RayChar M) (j k : ℤ) {c X : ℝ} (hc_gt1 : 1 < c) (hc_le2 : c ≤ 2) (hX1 : 1 ≤ X) :
    rayRiesz2 χ j k X -
      (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (((X - 1) ^ 3 / 6 : ℝ) : ℂ)) =
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I) *
        ((X : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 2) /
          (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1) * (((c : ℂ) + (t : ℂ) * I) + 2))) := by
  have hc_pos : 0 < c := by linarith
  have hX_pos : 0 < X := by linarith
  rw [rayRiesz2_eq_integral χ j k hc_gt1 hX1]
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · simp only [hnt, ↓reduceIte, sub_zero]
    apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [rayPrimeReg_eq_on_re_gt_one hM χ j k (by simp [hc_gt1])]
    simp only [hnt, ↓reduceIte]
    congr 1; congr 1; ring
  · simp only [hnt, ↓reduceIte]
    have hjk : j = 0 ∧ k = 0 := by
      by_contra h; exact hnt (Or.inr fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    rcases hjk with ⟨rfl, rfl⟩
    rw [← riesz2_pole1_integral hc_gt1 hX1, ← mul_sub]
    apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
    have hf_dom : ∀ t : ℝ, ‖rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I) *
        ((X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)))‖ ≤
        (C₀ / (c - 1) * (X ^ (c + 2) / c)) * (1 / (c ^ 2 + t ^ 2)) := by
      intro t
      rw [norm_mul, norm_div, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
      rw [hre]
      have hd1 := hdir M χ 0 0 c t hc_gt1 hc_le2
      have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
        have hsq : ‖(c : ℂ) + 1 + (t : ℂ) * I‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        calc Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : c ≤ ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + 2 + (t : ℂ) * I)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
        have h2re : ((2 : ℂ)).re = 2 := by norm_num
        rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
      have hprod : (c ^ 2 + t ^ 2) * c ≤
          ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        have h12 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
          calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ :=
                mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
        exact mul_le_mul h12 hn2 hc_pos.le (by positivity)
      have hdiv_le : X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ *
          ‖(c : ℂ) + 2 + (t : ℂ) * I‖) ≤ X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hprod
      have hC0_nn : 0 ≤ C₀ / (c - 1) := le_trans (norm_nonneg _) hd1
      calc ‖rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)‖ *
            (X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ *
              ‖(c : ℂ) + 2 + (t : ℂ) * I‖))
          ≤ (C₀ / (c - 1)) * (X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c)) :=
            mul_le_mul hd1 hdiv_le (by positivity) hC0_nn
        _ = (C₀ / (c - 1) * (X ^ (c + 2) / c)) * (1 / (c ^ 2 + t ^ 2)) := by
            field_simp [(show c - 1 ≠ 0 by linarith), hc_pos.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
    have hti : Continuous (fun t : ℝ => (t : ℂ) * I) :=
      Complex.continuous_ofReal.mul continuous_const
    have hct : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) :=
      continuous_const.add hti
    have hct1 : Continuous (fun t : ℝ => (c : ℂ) + 1 + (t : ℂ) * I) :=
      continuous_const.add hti
    have hct2 : Continuous (fun t : ℝ => (c : ℂ) + 2 + (t : ℂ) * I) :=
      continuous_const.add hti
    have hcpow_c : Continuous (fun t : ℝ => (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2)) :=
      Continuous.const_cpow (hct.add continuous_const) (Or.inl (by exact_mod_cast hX_pos.ne'))
    have hcont_dir : Continuous (fun t : ℝ => rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)) := by
      have hreg_cont : Continuous (fun t : ℝ => rayPrimeReg χ 0 0 ((c : ℂ) + (t : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun t => by
          have hdiff := (hreg χ 0 0 ((c : ℂ) + (t : ℂ) * I) (by
            simp only [Int.cast_zero, abs_zero, zero_add, Complex.add_re, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
              sub_zero, add_zero, Complex.add_im, Complex.mul_im]
            have hpos : 0 < c_M / Real.log (|t| + 4) :=
              div_pos hcM_pos (Real.log_pos (by linarith [abs_nonneg t]))
            linarith) (by simp [hc_le2])).1
          exact ContinuousAt.comp (f := fun x : ℝ => (c : ℂ) + (x : ℂ) * I)
            (g := rayPrimeReg χ 0 0) hdiff.continuousAt hct.continuousAt
      have heq_dir : (fun t : ℝ => rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)) =
          (fun t : ℝ => rayPrimeReg χ 0 0 ((c : ℂ) + (t : ℂ) * I) + 1 / (((c : ℂ) + (t : ℂ) * I) - 1)) := by
        ext t
        have := rayPrimeReg_eq_on_re_gt_one hM χ 0 0 (s := (c : ℂ) + (t : ℂ) * I) (by simp [hc_gt1])
        simp only [hnt, ↓reduceIte] at this; rw [this]; ring
      rw [heq_dir]
      have hinv_cont : Continuous (fun t : ℝ => (1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1)) := by
        simp_rw [one_div]
        refine Continuous.inv₀ (hct.sub continuous_const) fun t => ?_
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact hreg_cont.add hinv_cont
    have hdenom1_cont : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)) :=
      (hct.mul hct1).mul hct2
    have hquot1_cont : Continuous (fun t : ℝ =>
        (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) := by
      refine hcpow_c.div hdenom1_cont fun t => mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hint1 : Integrable (fun t : ℝ => rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I) *
        ((X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)))) :=
      ((integrable_inv_cube_shift hc_pos).const_mul _).mono'
        (hcont_dir.mul hquot1_cont).aestronglyMeasurable (Filter.Eventually.of_forall hf_dom)
    have hdenom2_cont : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I)) :=
      (((hct.sub continuous_const).mul hct).mul hct1).mul hct2
    have hcont2 : Continuous (fun t : ℝ => (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
        (((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) := by
      refine hcpow_c.div hdenom2_cont fun t => mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hint2 : Integrable (fun t : ℝ => (X : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) /
        (((c : ℂ) + (t : ℂ) * I - 1) * ((c : ℂ) + (t : ℂ) * I) *
          ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I))) := by
      refine ((integrable_inv_cube_shift hc_pos).const_mul (X ^ (c + 2) / ((c - 1) * c))).mono'
        hcont2.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
      rw [hre]
      have hcm1 : c - 1 ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I - 1)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero] at this
        rw [abs_of_nonneg (by linarith)] at this; exact this
      have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
        have hsq : ‖(c : ℂ) + 1 + (t : ℂ) * I‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        calc Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : c ≤ ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + 2 + (t : ℂ) * I)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
        have h2re : ((2 : ℂ)).re = 2 := by norm_num
        rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
      have hprod : (c - 1) * (c ^ 2 + t ^ 2) * c ≤
          ‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖(c : ℂ) + (t : ℂ) * I‖ *
            ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖ := by
        have h12 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ := by
          calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖ :=
                mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
        have h123 : (c - 1) * (c ^ 2 + t ^ 2) ≤
            ‖(c : ℂ) + (t : ℂ) * I - 1‖ * (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * I‖) :=
          mul_le_mul hcm1 h12 (by positivity) (norm_nonneg _)
        have h1234 := mul_le_mul h123 hn2 hc_pos.le (by positivity)
        linarith
      calc X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I - 1‖ * ‖(c : ℂ) + (t : ℂ) * I‖ *
            ‖(c : ℂ) + 1 + (t : ℂ) * I‖ * ‖(c : ℂ) + 2 + (t : ℂ) * I‖)
          ≤ X ^ (c + 2) / ((c - 1) * (c ^ 2 + t ^ 2) * c) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hprod
        _ = X ^ (c + 2) / ((c - 1) * c) * (1 / (c ^ 2 + t ^ 2)) := by
            field_simp [(show c - 1 ≠ 0 by linarith), hc_pos.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [rayPrimeReg_eq_on_re_gt_one hM χ 0 0 (by simp [hc_gt1])]
    simp only [hnt, ↓reduceIte]
    have hd_eq : ((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1) * (((c : ℂ) + (t : ℂ) * I) + 2) =
        ((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + 1 + (t : ℂ) * I) * ((c : ℂ) + 2 + (t : ℂ) * I) := by ring
    rw [hd_eq]
    rw [sub_mul (rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)), div_mul_div_comm, one_mul]
    congr 2; ring

set_option maxHeartbeats 800000 in
/-- **Uniform Second Riesz Mean Error Bound**:
    For fixed `M >= 1`, uniformly over all `chi : RayChar M` and `|j|, |k| <= (log X)^5`,
    `||rayRiesz2 chi j k X - delta_triv * (X - 1)^3 / 6|| <= C_R * X^3 / (log X)^38`. -/
theorem rayRiesz2_uniform_error {M : ℕ} (hM : 1 ≤ M) :
    ∃ (C_R X₀ : ℝ), 0 < C_R ∧ 16 ≤ X₀ ∧
      ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
        X₀ ≤ X → (|j| : ℝ) ≤ (Real.log X) ^ 5 → (|k| : ℝ) ≤ (Real.log X) ^ 5 →
        ‖rayRiesz2 χ j k X -
          (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (((X - 1) ^ 3 / 6 : ℝ) : ℂ))‖ ≤
          C_R * X ^ 3 / (Real.log X) ^ 38 := by
  obtain ⟨c_M, C_M, hcM_pos, hcM_le64, hCM_pos, hreg⟩ := rayPrimeReg_holo_and_bound hM
  obtain ⟨C₀, hC0_pos, hdir⟩ := norm_rayPrimeDirichlet_le_inv_sub_one
  obtain ⟨X_dec, hXdec_ge16, hdec⟩ := superpoly_decay_log hcM_pos
  -- Choose `X₀` large enough so `log X ≥ 4`, `2*(log X)^5 + (log X)^20 + 4 ≤ (log X)^24`,
  -- and `superpoly_decay_log` applies.
  set X₀ : ℝ := max X_dec (Real.exp 4)
  have hX0_ge16 : 16 ≤ X₀ := le_trans hXdec_ge16 (le_max_left _ _)
  -- Explicit constant `C_R` combining tail, horizontal, and left-vertical bounds
  set C_R : ℝ := Real.exp 1 * (C₀ + 1) + 4 * Real.exp 1 * C_M * 576 + 16 * C_M * 576 + 1
  refine ⟨C_R, X₀, by positivity, hX0_ge16, fun χ j k X hX hj hk => ?_⟩
  have hX16 : 16 ≤ X := le_trans hX0_ge16 hX
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) (le_trans (le_max_right _ _) hX)
  set L : ℝ := Real.log X
  have hL_ge4 : 4 ≤ L := hlogX_ge4
  have hL_pos : 0 < L := by linarith
  set c : ℝ := 1 + 1 / L
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hL_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    have h1 : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL_pos.le
    linarith
  have hc_pos : 0 < c := by linarith
  set T : ℝ := L ^ 20
  have hT_pos : 0 < T := by positivity
  have hT_ge4 : 4 ≤ T := by
    calc (4 : ℝ) ≤ L := hL_ge4
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  set H_T : ℝ := (|j| : ℝ) + (|k| : ℝ) + T + 4
  have hHT_ge4 : 4 ≤ H_T := by
    dsimp only [H_T]
    have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
    have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
    linarith
  have hHT_le : H_T ≤ L ^ 24 := by
    dsimp only [H_T, T]
    have h5 : L ^ 5 ≤ L ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : (4 : ℝ) ≤ L ^ 20 := hT_ge4
    have h4L20 : 4 * L ^ 20 ≤ L ^ 24 := by
      have : (4 : ℝ) ≤ L ^ 4 := by
        calc (4 : ℝ) ≤ L := hL_ge4
          _ = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 4 * L ^ 20 ≤ L ^ 4 * L ^ 20 := by gcongr
        _ = L ^ 24 := by ring
    linarith
  have hlogHT_ge1 : 1 ≤ Real.log H_T := by
    have hexp : Real.exp 1 ≤ H_T := (Real.exp_one_lt_d9.le).trans (by linarith)
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  have hlogHT_le : Real.log H_T ≤ 24 * Real.log L := by
    calc Real.log H_T ≤ Real.log (L ^ 24) := Real.log_le_log (by linarith) hHT_le
      _ = 24 * Real.log L := by rw [Real.log_pow]; ring
  set σ₁ : ℝ := 1 - c_M / Real.log H_T
  have hσ1_ge34 : (3 : ℝ) / 4 ≤ σ₁ := by
    have hdiv : c_M / Real.log H_T ≤ 1 / 64 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    dsimp only [σ₁]; linarith
  have hσ1_lt_c : σ₁ < c := by
    have hpos : 0 < c_M / Real.log H_T := by positivity
    dsimp only [σ₁, c]; linarith [div_pos one_pos hL_pos]
  -- Define the integrand `f(s) = rayPrimeReg χ j k s * X^(s + 2) / (s * (s + 1) * (s + 2))`
  let f : ℂ → ℂ := fun s =>
    rayPrimeReg χ j k s * ((X : ℂ) ^ (s + 2) / (s * (s + 1) * (s + 2)))
  -- Step A: Express `rayRiesz2 - mainTerm` as `(1 / (2*π)) * ∫ t : ℝ, f (c + t*I)`
  have hmain_int : rayRiesz2 χ j k X -
      (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (((X - 1) ^ 3 / 6 : ℝ) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I) :=
    rayRiesz2_sub_main_eq_integral hM hcM_pos hreg hdir χ j k hc_gt1 hc_le2 hX1
  rw [hmain_int]
  -- Step B: Split `∫ t : ℝ, f (c + t*I)` into `|t| < T` (interval `[-T, T]`) and `|t| ≥ T` (tail)
  have hXc_eq : X ^ (c + 2) = Real.exp 1 * X ^ 3 := by
    have hexp : X ^ (c + 2) = X ^ (1 / L) * X ^ (3 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; congr 1; dsimp only [c]; ring
    rw [hexp, Real.rpow_def_of_pos hX_pos, mul_one_div_cancel hL_pos.ne',
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hf_right_bnd : ∀ t : ℝ, ‖rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)‖ ≤ (C₀ + 1) * L := by
    intro t
    rw [rayPrimeReg_eq_on_re_gt_one hM χ j k (by simp [hc_gt1])]
    have hcm1 : c - 1 = 1 / L := by dsimp only [c]; ring
    split_ifs with hnt
    · have hd := hdir M χ j k c t hc_gt1 hc_le2
      rw [hcm1, div_div_eq_mul_div, div_one] at hd; linarith
    · have hjk : j = 0 ∧ k = 0 := by
        by_contra h; exact hnt (Or.inr fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
      rcases hjk with ⟨rfl, rfl⟩
      have hd := hdir M χ 0 0 c t hc_gt1 hc_le2
      rw [hcm1, div_div_eq_mul_div, div_one] at hd
      have hpole : ‖(1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1)‖ ≤ L := by
        rw [norm_div, norm_one]
        have hge : 1 / L ≤ ‖((c : ℂ) + (t : ℂ) * I) - 1‖ := by
          have := Complex.abs_re_le_norm (((c : ℂ) + (t : ℂ) * I) - 1)
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_zero, add_zero] at this
          rw [hcm1, abs_of_pos (by positivity)] at this; exact this
        calc 1 / ‖((c : ℂ) + (t : ℂ) * I) - 1‖ ≤ 1 / (1 / L) :=
              one_div_le_one_div_of_le (by positivity) hge
          _ = L := one_div_one_div L
      calc ‖rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I) - 1 / (((c : ℂ) + (t : ℂ) * I) - 1)‖
          ≤ ‖rayPrimeDirichlet χ 0 0 ((c : ℂ) + (t : ℂ) * I)‖ +
            ‖(1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1)‖ := norm_sub_le _ _
        _ ≤ C₀ * L + L := add_le_add hd hpole
        _ = (C₀ + 1) * L := by ring
  have hf_int_R : Integrable (fun t : ℝ => f ((c : ℂ) + (t : ℂ) * I)) := by
    have hti : Continuous (fun t : ℝ => (t : ℂ) * I) :=
      Complex.continuous_ofReal.mul continuous_const
    have hct : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) :=
      continuous_const.add hti
    have hreg_cont : Continuous (fun t : ℝ => rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t => by
        have hdiff := (hreg χ j k ((c : ℂ) + (t : ℂ) * I) (by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_add, Complex.add_im,
            Complex.mul_im]
          have hpos : 0 < c_M / Real.log (|(j : ℝ)| + |(k : ℝ)| + |t| + 4) := by
            refine div_pos hcM_pos (Real.log_pos ?_)
            linarith [abs_nonneg (j : ℝ), abs_nonneg (k : ℝ), abs_nonneg t]
          linarith) (by simp [hc_le2])).1
        exact ContinuousAt.comp (f := fun x : ℝ => (c : ℂ) + (x : ℂ) * I)
          (g := rayPrimeReg χ j k) hdiff.continuousAt hct.continuousAt
    have hcpow_c : Continuous (fun t : ℝ => (X : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 2)) :=
      Continuous.const_cpow (hct.add continuous_const) (Or.inl (by exact_mod_cast hX_pos.ne'))
    have hdenom_c : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1) * (((c : ℂ) + (t : ℂ) * I) + 2)) :=
      (hct.mul (hct.add continuous_const)).mul (hct.add continuous_const)
    have hquot_c : Continuous (fun t : ℝ =>
        (X : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 2) /
          (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1) * (((c : ℂ) + (t : ℂ) * I) + 2))) := by
      refine hcpow_c.div hdenom_c fun t => mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hcont : Continuous (fun t : ℝ => f ((c : ℂ) + (t : ℂ) * I)) := hreg_cont.mul hquot_c
    refine ((integrable_inv_cube_shift hc_pos).const_mul (((C₀ + 1) * L) * (X ^ (c + 2) / c))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [f]
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
    rw [hre]
    have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      have hsq : ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by
      have hsq : ‖(c : ℂ) + (t : ℂ) * I + 1‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      calc Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn2 : c ≤ ‖(c : ℂ) + (t : ℂ) * I + 2‖ := by
      have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I + 2)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
      have h2re : ((2 : ℂ)).re = 2 := by norm_num
      rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
    have hprod : (c ^ 2 + t ^ 2) * c ≤
        ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ * ‖(c : ℂ) + (t : ℂ) * I + 2‖ := by
      have h12 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by
        calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ :=
              mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
      exact mul_le_mul h12 hn2 hc_pos.le (by positivity)
    have hdiv_le : X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ *
        ‖(c : ℂ) + (t : ℂ) * I + 2‖) ≤ X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hprod
    calc ‖rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)‖ *
          (X ^ (c + 2) / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ *
            ‖(c : ℂ) + (t : ℂ) * I + 2‖))
        ≤ ((C₀ + 1) * L) * (X ^ (c + 2) / ((c ^ 2 + t ^ 2) * c)) :=
          mul_le_mul (hf_right_bnd t) hdiv_le (by positivity) (by positivity)
      _ = ((C₀ + 1) * L) * (X ^ (c + 2) / c) * (1 / (c ^ 2 + t ^ 2)) := by
          field_simp [hc_pos.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
  -- Split integral into `Set.Ioc (-T) T` and its complement `{|t| ≥ T}` (a.e.)
  have hsplit_int : ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) +
      (∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I)) := by
    have h1 := MeasureTheory.integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hf_int_R
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hcompl_ae : (Set.Ioc (-T) T)ᶜ =ᵐ[volume] {t : ℝ | T ≤ |t|} := by
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ -T := by rw [ae_iff]; simp
      have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ T := by rw [ae_iff]; simp
      filter_upwards [hne1, hne2] with t hne1 hne2
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and, not_le, le_abs]
      constructor
      · intro h
        by_cases hgt : -T < t
        · left; exact (h hgt).le
        · right; linarith
      · rintro (h | h) hgt
        · exact lt_of_le_of_ne h hne2.symm
        · exfalso; exact hne1 (by linarith)
    rw [← MeasureTheory.setIntegral_congr_set hcompl_ae]
    exact h1.symm
  -- Bound the tail `{|t| ≥ T}`
  have htail_bnd : ‖∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp 1 * (C₀ + 1) * X ^ 3 / L ^ 39 := by
    obtain ⟨htail_int, htail_val⟩ := integral_inv_abs_cube_tail hT_pos
    have hdom_tail : ∀ t ∈ {t : ℝ | T ≤ |t|},
        ‖f ((c : ℂ) + (t : ℂ) * I)‖ ≤ (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / |t| ^ 3) := by
      intro t ht
      have ht_ge : T ≤ |t| := ht
      have ht_pos : 0 < |t| := lt_of_lt_of_le hT_pos ht_ge
      dsimp only [f]
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
      rw [hre, hXc_eq]
      have h0 : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
      have h1 : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I + 1)
      have h2 : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I + 2‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I + 2)
      have hprod : |t| ^ 3 ≤
          ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ * ‖(c : ℂ) + (t : ℂ) * I + 2‖ := by
        have h12 : |t| * |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ :=
          mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)
        calc |t| ^ 3 = (|t| * |t|) * |t| := by ring
          _ ≤ (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖) *
              ‖(c : ℂ) + (t : ℂ) * I + 2‖ := mul_le_mul h12 h2 (abs_nonneg _) (by positivity)
      have hdiv_le : Real.exp 1 * X ^ 3 / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ *
          ‖(c : ℂ) + (t : ℂ) * I + 2‖) ≤ Real.exp 1 * X ^ 3 / |t| ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      calc ‖rayPrimeReg χ j k ((c : ℂ) + (t : ℂ) * I)‖ *
            (Real.exp 1 * X ^ 3 / (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ *
              ‖(c : ℂ) + (t : ℂ) * I + 2‖))
          ≤ ((C₀ + 1) * L) * (Real.exp 1 * X ^ 3 / |t| ^ 3) :=
            mul_le_mul (hf_right_bnd t) hdiv_le (by positivity) (by positivity)
        _ = (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / |t| ^ 3) := by ring
    have hle1 : ‖∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
        ∫ t in {t : ℝ | T ≤ |t|}, (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / |t| ^ 3) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on hf_int_R.integrableOn.norm
        (htail_int.const_mul _) (measurableSet_le measurable_const measurable_abs) hdom_tail
    rw [integral_const_mul] at hle1
    calc ‖∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I)‖
        ≤ (Real.exp 1 * (C₀ + 1) * L * X ^ 3) * (1 / T ^ 2) :=
          hle1.trans (mul_le_mul_of_nonneg_left htail_val (by positivity))
      _ = Real.exp 1 * (C₀ + 1) * X ^ 3 / L ^ 39 := by dsimp only [T]; field_simp [hL_pos.ne']
  -- Step C: Apply Cauchy's rectangle theorem on `[σ₁, c] × [-T, T]`
  have hf_rect_diff : DifferentiableOn ℂ f
      (Set.uIcc ((σ₁ : ℂ) + (-T : ℂ) * I).re ((c : ℂ) + (T : ℂ) * I).re ×ℂ
       Set.uIcc ((σ₁ : ℂ) + (-T : ℂ) * I).im ((c : ℂ) + (T : ℂ) * I).im) := by
    intro s hs
    have hre_mem : s.re ∈ Set.Icc σ₁ c := by
      have h1 := hs.1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
        Complex.neg_im, neg_zero, sub_self] at h1
      rwa [Set.uIcc_of_le hσ1_lt_c.le] at h1
    have him_mem : s.im ∈ Set.Icc (-T) T := by
      have h2 := hs.2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.neg_re,
        Complex.neg_im, neg_zero] at h2
      rwa [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2
    have hsim_le : |s.im| ≤ T := abs_le.mpr him_mem
    have hHs_le : (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4 ≤ H_T := by dsimp only [H_T]; linarith
    have hlogHs_le : Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) ≤ Real.log H_T :=
      Real.log_le_log (by
        have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
        have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
        linarith [abs_nonneg s.im]) hHs_le
    have hs_zfr : 1 - c_M / Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) ≤ s.re := by
      have hdiv : c_M / Real.log H_T ≤ c_M / Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) :=
        div_le_div_of_nonneg_left hcM_pos.le (Real.log_pos (by
          have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
          have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
          linarith [abs_nonneg s.im])) hlogHs_le
      have h1 : σ₁ ≤ s.re := hre_mem.1
      dsimp only [σ₁] at h1; linarith
    have hreg_da := (hreg χ j k s hs_zfr (hre_mem.2.trans hc_le2)).1
    have hs_re_pos : (0 : ℝ) < s.re := by linarith [hre_mem.1]
    have hden_ne : s * (s + 1) * (s + 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h; rw [h, Complex.zero_re] at hs_re_pos; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hf_da : DifferentiableAt ℂ f s :=
      hreg_da.mul ((DifferentiableAt.const_cpow (differentiableAt_id.add (differentiableAt_const _))
        (Or.inl (by exact_mod_cast hX_pos.ne'))).div
        ((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _))).mul
          (differentiableAt_id.add (differentiableAt_const _))) hden_ne)
    exact hf_da.differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((σ₁ : ℂ) + (-T : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) hf_rect_diff
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
    Complex.add_im, Complex.mul_im, Complex.neg_im, zero_add, Complex.ofReal_neg,
    neg_zero, sub_self, smul_eq_mul] at hcauchy
  have hrect_eq : (∫ y in (-T)..T, f ((c : ℂ) + (y : ℂ) * I)) =
      (∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)) +
      I * (∫ x in σ₁..c, f ((x : ℂ) + (-T : ℂ) * I)) -
      I * (∫ x in σ₁..c, f ((x : ℂ) + (T : ℂ) * I)) := by
    have hmul := congrArg (fun z => (-I) * z) hcauchy
    have hnegII : (-I : ℂ) * I = 1 := by simp
    simp only [mul_zero] at hmul
    rw [mul_sub, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, hnegII, one_mul] at hmul
    linear_combination hmul
  -- Bound the two horizontal segments `x ∈ [σ₁, c], y = ±T`
  have hhoriz_bnd : ∀ y : ℝ, |y| = T →
      ‖∫ x in σ₁..c, f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 2 * Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 58 := by
    intro y hy
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 58)
      (fun x hx => ?_)).trans ?_
    · have hx_mem : x ∈ Set.Icc σ₁ c := by
        rw [Set.uIoc_of_le hσ1_lt_c.le] at hx; exact ⟨hx.1.le, hx.2⟩
      set s : ℂ := (x : ℂ) + (y : ℂ) * I
      have hs_re : s.re = x := by simp [s]
      have hs_im : s.im = y := by simp [s]
      have hHs : (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4 = H_T := by rw [hs_im, hy]
      have hreg_b := (hreg χ j k s (by rw [hs_re, hHs]; exact hx_mem.1)
        (by rw [hs_re]; exact hx_mem.2.trans hc_le2)).2
      rw [hHs] at hreg_b
      have hlog_sq : (Real.log H_T) ^ 2 ≤ 576 * L ^ 2 := by
        have hlogL_le : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
        have h1 : Real.log H_T ≤ 24 * L := hlogHT_le.trans (by linarith)
        nlinarith [hlogHT_ge1]
      dsimp only [f]
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hs2_re : (s + 2).re = x + 2 := by simp [hs_re]
      rw [hs2_re]
      have hX_le : X ^ (x + 2) ≤ Real.exp 1 * X ^ 3 := by
        rw [← hXc_eq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hx_mem.2])
      have h0 : T ≤ ‖s‖ := by rw [← hy, ← hs_im]; exact Complex.abs_im_le_norm s
      have h1 : T ≤ ‖s + 1‖ := by
        have := Complex.abs_im_le_norm (s + 1); simpa [hs_im, hy] using this
      have h2 : T ≤ ‖s + 2‖ := by
        have := Complex.abs_im_le_norm (s + 2); simpa [hs_im, hy] using this
      have hprod : T ^ 3 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
        have h12 : T * T ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h0 h1 hT_pos.le (norm_nonneg _)
        calc T ^ 3 = (T * T) * T := by ring
          _ ≤ (‖s‖ * ‖s + 1‖) * ‖s + 2‖ := mul_le_mul h12 h2 hT_pos.le (by positivity)
      have hdiv_le : X ^ (x + 2) / (‖s‖ * ‖s + 1‖ * ‖s + 2‖) ≤ Real.exp 1 * X ^ 3 / T ^ 3 :=
        div_le_div₀ (by positivity) hX_le (by positivity) hprod
      calc ‖rayPrimeReg χ j k s‖ * (X ^ (x + 2) / (‖s‖ * ‖s + 1‖ * ‖s + 2‖))
          ≤ (C_M * (576 * L ^ 2)) * (Real.exp 1 * X ^ 3 / T ^ 3) :=
            mul_le_mul (hreg_b.trans (mul_le_mul_of_nonneg_left hlog_sq hCM_pos.le))
              hdiv_le (by positivity) (by positivity)
        _ = Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 58 := by
            dsimp only [T]; field_simp [hL_pos.ne']
    · have hlen : |c - σ₁| ≤ 2 := by
        rw [abs_of_pos (by linarith)]; linarith
      calc (Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 58) * |c - σ₁|
          ≤ (Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 58) * 2 :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 2 * Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 58 := by ring
  -- Bound the left vertical segment `x = σ₁, y ∈ [-T, T]`
  have hleft_bnd : ‖∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
      16 * C_M * 576 * X ^ 3 / L ^ 48 := by
    have hX_sig : X ^ (σ₁ + 2) ≤ X ^ 3 / L ^ 50 := by
      have hrew : X ^ (σ₁ + 2) = X ^ 3 * Real.exp (-(c_M * L / Real.log H_T)) := by
        have h1 : X ^ (σ₁ + 2) = X ^ (3 : ℝ) * X ^ (-(c_M / Real.log H_T)) := by
          rw [← Real.rpow_add hX_pos]; congr 1; dsimp only [σ₁]; ring
        rw [h1, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.rpow_def_of_pos hX_pos]
        congr 2; ring
      rw [hrew]
      have hexp_le : Real.exp (-(c_M * L / Real.log H_T)) ≤
          Real.exp (-(c_M * L / (24 * Real.log L))) := by
        apply Real.exp_le_exp.mpr
        have h1 : c_M * L / (24 * Real.log L) ≤ c_M * L / Real.log H_T :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hlogHT_le
        linarith
      have hdec_X := hdec X (le_trans (le_max_left _ _) hX)
      have hdec_le : Real.exp (-(c_M * L / (24 * Real.log L))) ≤ 1 / L ^ 50 := by
        rw [le_div_iff₀ (by positivity), mul_comm]; exact hdec_X
      calc X ^ 3 * Real.exp (-(c_M * L / Real.log H_T))
          ≤ X ^ 3 * (1 / L ^ 50) := mul_le_mul_of_nonneg_left (hexp_le.trans hdec_le) (by positivity)
        _ = X ^ 3 / L ^ 50 := by ring
    have hdom_left : ∀ y ∈ Set.Ioc (-T) T,
        ‖f ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        (C_M * 576 * L ^ 2 * (X ^ 3 / L ^ 50) / σ₁) * (1 / (σ₁ ^ 2 + y ^ 2)) := by
      intro y hy
      set s : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
      have hs_re : s.re = σ₁ := by simp [s]
      have hs_im : s.im = y := by simp [s]
      have hys_le : |y| ≤ T := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have hHs_le : (|j| : ℝ) + (|k| : ℝ) + |s.im| + 4 ≤ H_T := by rw [hs_im]; dsimp only [H_T]; linarith
      have hlogHs_le : Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) ≤ Real.log H_T :=
        Real.log_le_log (by
          have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
          have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
          linarith [abs_nonneg s.im]) hHs_le
      have hreg_b := (hreg χ j k s (by
        rw [hs_re]
        have hdiv : c_M / Real.log H_T ≤ c_M / Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) :=
          div_le_div_of_nonneg_left hcM_pos.le (Real.log_pos (by
            have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
            have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
            linarith [abs_nonneg s.im])) hlogHs_le
        dsimp only [σ₁]; linarith) (by rw [hs_re]; linarith)).2
      have hlog_sq : (Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)) ^ 2 ≤ 576 * L ^ 2 := by
        have hlogL_le : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
        have h1 : Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) ≤ 24 * L :=
          hlogHs_le.trans (hlogHT_le.trans (by linarith))
        have hnn : 0 ≤ Real.log ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4) :=
          Real.log_nonneg (by
            have h1' : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
            have h2' : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
            linarith [abs_nonneg s.im])
        nlinarith
      dsimp only [f]
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hs2_re : (s + 2).re = σ₁ + 2 := by simp [hs_re]
      rw [hs2_re]
      have hn0 : Real.sqrt (σ₁ ^ 2 + y ^ 2) ≤ ‖s‖ := by
        have hsq : ‖s‖ ^ 2 = σ₁ ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [s, sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn1 : Real.sqrt (σ₁ ^ 2 + y ^ 2) ≤ ‖s + 1‖ := by
        have hsq : ‖s + 1‖ ^ 2 = (σ₁ + 1) ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [s, sq]
        calc Real.sqrt (σ₁ ^ 2 + y ^ 2) ≤ Real.sqrt ((σ₁ + 1) ^ 2 + y ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = ‖s + 1‖ := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : σ₁ ≤ ‖s + 2‖ := by
        have := Complex.abs_re_le_norm (s + 2)
        simp only [Complex.add_re, hs_re] at this
        have h2re : ((2 : ℂ)).re = 2 := by norm_num
        rw [h2re, abs_of_nonneg (by linarith)] at this; linarith
      have hprod : (σ₁ ^ 2 + y ^ 2) * σ₁ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
        have h12 : σ₁ ^ 2 + y ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
          calc σ₁ ^ 2 + y ^ 2 = Real.sqrt (σ₁ ^ 2 + y ^ 2) * Real.sqrt (σ₁ ^ 2 + y ^ 2) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hn0 hn1 (Real.sqrt_nonneg _) (norm_nonneg _)
        exact mul_le_mul h12 hn2 (by linarith) (by positivity)
      have hdiv_le : X ^ (σ₁ + 2) / (‖s‖ * ‖s + 1‖ * ‖s + 2‖) ≤ (X ^ 3 / L ^ 50) / ((σ₁ ^ 2 + y ^ 2) * σ₁) :=
        div_le_div₀ (by positivity) hX_sig (by positivity) hprod
      calc ‖rayPrimeReg χ j k s‖ * (X ^ (σ₁ + 2) / (‖s‖ * ‖s + 1‖ * ‖s + 2‖))
          ≤ (C_M * (576 * L ^ 2)) * ((X ^ 3 / L ^ 50) / ((σ₁ ^ 2 + y ^ 2) * σ₁)) :=
            mul_le_mul (hreg_b.trans (mul_le_mul_of_nonneg_left hlog_sq hCM_pos.le))
              hdiv_le (by positivity) (by positivity)
        _ = (C_M * 576 * L ^ 2 * (X ^ 3 / L ^ 50) / σ₁) * (1 / (σ₁ ^ 2 + y ^ 2)) := by
            field_simp [show σ₁ ≠ 0 by linarith, show σ₁ ^ 2 + y ^ 2 ≠ 0 by positivity]
    have hcont_left : ContinuousOn (fun y : ℝ => f ((σ₁ : ℂ) + (y : ℂ) * I)) (Set.Icc (-T) T) := by
      intro y hy
      have hmaps : Set.MapsTo (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) (Set.Icc (-T) T)
          (Set.uIcc ((σ₁ : ℂ) + (-T : ℂ) * I).re ((c : ℂ) + (T : ℂ) * I).re ×ℂ
           Set.uIcc ((σ₁ : ℂ) + (-T : ℂ) * I).im ((c : ℂ) + (T : ℂ) * I).im) := by
        intro z hz; refine ⟨?_, ?_⟩
        · simp only [Set.mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, add_zero,
            Complex.neg_re, Complex.neg_im, neg_zero, sub_self]
          rw [Set.uIcc_of_le hσ1_lt_c.le]; exact ⟨le_rfl, hσ1_lt_c.le⟩
        · simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
            Complex.neg_re, Complex.neg_im, neg_zero]
          rw [Set.uIcc_of_le (by linarith)]; exact hz
      have hline_cont : ContinuousOn (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) (Set.Icc (-T) T) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      exact (hf_rect_diff.continuousOn.comp hline_cont hmaps) y hy
    have hbase_int : ∫ y in Set.Ioc (-T) T, (1 : ℝ) / (σ₁ ^ 2 + y ^ 2) ≤ Real.pi / σ₁ := by
      have hint_all := integrable_inv_cube_shift (by linarith : 0 < σ₁)
      have hle_all : ∫ y in Set.Ioc (-T) T, (1 : ℝ) / (σ₁ ^ 2 + y ^ 2) ≤
          ∫ y : ℝ, (1 : ℝ) / (σ₁ ^ 2 + y ^ 2) :=
        MeasureTheory.setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun y => by positivity)
      have heval : ∫ y : ℝ, (1 : ℝ) / (σ₁ ^ 2 + y ^ 2) = Real.pi / σ₁ := by
        have h1 : (fun y : ℝ => (1 : ℝ) / (σ₁ ^ 2 + y ^ 2)) =
            (fun y : ℝ => (σ₁ ^ 2)⁻¹ * (1 + (σ₁⁻¹ * y) ^ 2)⁻¹) := by
          ext y; have hne : σ₁ ≠ 0 := by linarith
          field_simp [hne]
        have hsub := MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) σ₁⁻¹
        rw [inv_inv, abs_of_pos (by linarith : 0 < σ₁), smul_eq_mul, integral_univ_inv_one_add_sq] at hsub
        rw [h1, integral_const_mul, hsub]
        field_simp [show σ₁ ≠ 0 by linarith]
      linarith
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hle1 : ‖∫ y in Set.Ioc (-T) T, f ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ y in Set.Ioc (-T) T, (C_M * 576 * L ^ 2 * (X ^ 3 / L ^ 50) / σ₁) * (1 / (σ₁ ^ 2 + y ^ 2)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on
        ((hcont_left.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).norm)
        (((integrable_inv_cube_shift (by linarith : 0 < σ₁)).integrableOn).const_mul _)
        measurableSet_Ioc hdom_left
    rw [integral_const_mul] at hle1
    have hpi_le4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hsig_inv : Real.pi / σ₁ ^ 2 ≤ 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc ‖∫ y in Set.Ioc (-T) T, f ((σ₁ : ℂ) + (y : ℂ) * I)‖
        ≤ (C_M * 576 * L ^ 2 * (X ^ 3 / L ^ 50) / σ₁) * (Real.pi / σ₁) :=
          hle1.trans (mul_le_mul_of_nonneg_left hbase_int (by positivity))
      _ = (Real.pi / σ₁ ^ 2) * (C_M * 576 * X ^ 3 / L ^ 48) := by
          field_simp [hL_pos.ne', show σ₁ ≠ 0 by linarith]
      _ ≤ 16 * (C_M * 576 * X ^ 3 / L ^ 48) :=
          mul_le_mul_of_nonneg_right hsig_inv (by positivity)
      _ = 16 * C_M * 576 * X ^ 3 / L ^ 48 := by ring
  -- Step D: Combine all 4 pieces!
  have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1_div_2pi : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hpi_ge1 (by positivity)
  have htot : ‖∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)‖ ≤ C_R * X ^ 3 / L ^ 38 := by
    rw [hsplit_int, hrect_eq]
    have h1 := norm_add_le
      ((∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)) +
        I * (∫ x in σ₁..c, f ((x : ℂ) + (-T : ℂ) * I)) -
        I * (∫ x in σ₁..c, f ((x : ℂ) + (T : ℂ) * I)))
      (∫ t in {t : ℝ | T ≤ |t|}, f ((c : ℂ) + (t : ℂ) * I))
    have h2 := norm_sub_le
      ((∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)) +
        I * (∫ x in σ₁..c, f ((x : ℂ) + (-T : ℂ) * I)))
      (I * (∫ x in σ₁..c, f ((x : ℂ) + (T : ℂ) * I)))
    have h3 := norm_add_le
      (∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I))
      (I * (∫ x in σ₁..c, f ((x : ℂ) + (-T : ℂ) * I)))
    have hbot := hhoriz_bnd (-T) (by rw [abs_neg, abs_of_pos hT_pos])
    rw [Complex.ofReal_neg] at hbot
    have htop := hhoriz_bnd T (abs_of_pos hT_pos)
    rw [norm_mul, Complex.norm_I, one_mul] at h2 h3
    have hL39 : L ^ 38 ≤ L ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hL48 : L ^ 38 ≤ L ^ 48 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hL58 : L ^ 38 ≤ L ^ 58 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb_tail : Real.exp 1 * (C₀ + 1) * X ^ 3 / L ^ 39 ≤ Real.exp 1 * (C₀ + 1) * X ^ 3 / L ^ 38 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL39
    have hb_hor : 2 * Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 58 ≤ 2 * Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 38 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL58
    have hb_left : 16 * C_M * 576 * X ^ 3 / L ^ 48 ≤ 16 * C_M * 576 * X ^ 3 / L ^ 38 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL48
    have hCR_le : Real.exp 1 * (C₀ + 1) + 4 * Real.exp 1 * C_M * 576 + 16 * C_M * 576 ≤ C_R := by
      dsimp only [C_R]; linarith
    have hCR_sum : (Real.exp 1 * (C₀ + 1) + 4 * Real.exp 1 * C_M * 576 + 16 * C_M * 576) * X ^ 3 / L ^ 38 ≤
        C_R * X ^ 3 / L ^ 38 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCR_le (by positivity)) (by positivity)
    have hsum_eq : 16 * C_M * 576 * X ^ 3 / L ^ 38 +
        2 * Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 38 +
        2 * Real.exp 1 * C_M * 576 * X ^ 3 / L ^ 38 +
        Real.exp 1 * (C₀ + 1) * X ^ 3 / L ^ 38 =
        (Real.exp 1 * (C₀ + 1) + 4 * Real.exp 1 * C_M * 576 + 16 * C_M * 576) * X ^ 3 / L ^ 38 := by ring
    linarith
  rw [norm_mul]
  calc ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ * ‖∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)‖
      ≤ 1 * (C_R * X ^ 3 / L ^ 38) := mul_le_mul h1_div_2pi htot (norm_nonneg _) zero_le_one
    _ = C_R * X ^ 3 / L ^ 38 := one_mul _


end

end HeathBrown2001

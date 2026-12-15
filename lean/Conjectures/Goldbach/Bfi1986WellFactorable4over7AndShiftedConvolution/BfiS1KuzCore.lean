import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzPrep

/-!
Layer 2D Part 2A (`BfiS1KuzCore`):
The three Kuznetsov bilinear trace engines for BFI `4/7 - ε` (`S_1 - M_1`), built directly on
`BfiS1KuzPrep`, `watt_smooth_sieve_discrete`, `watt_prod_sieve_discrete_gen`,
and `bilDiff_sieve_pairs_level` (at `scale ∈ {1, 2}` via `hecke_right_shift_bound`):
1. `r7_bilinear_geom_band_decomp`: shared spectral unfolding splitting `P.μd 0` from `P.μc 0 + ∑_{j ≥ 1}`,
2. `bfi_kuz_single_level_bound`: single-level Deshouillers–Iwaniec Kuznetsov engine (Case 2B & fallback),
3. `bfi_kuz_level_avg_bound`: level-averaged smooth-left Kuznetsov engine (Case 2A),
4. `bfi_kuz_bilateral_avg_bound`: bilateral exceptional-averaged Kuznetsov engine (Case 1).
-/

namespace Bfi47

open Finset MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-! ### 1. Shared analytic, Cauchy–Schwarz, conjugate, and spectral band-decomposition helpers -/

theorem integrable_finset_sum_E {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun i => ∑ k ∈ s, f k i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun i => ∑ k ∈ insert a s, f k i) = fun i => f a i + ∑ k ∈ s, f k i :=
      funext fun i => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem integral_finset_sum_E {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    (∫ i, ∑ k ∈ s, f k i ∂μ) = ∑ k ∈ s, ∫ i, f k i ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun i => ∑ k ∈ insert a s, f k i) = fun i => f a i + ∑ k ∈ s, f k i :=
      funext fun i => Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_finset_sum_E s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

theorem one_add_log_le_rpow {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + η⁻¹) * x ^ η := by
  have hxpos : 0 < x := by linarith
  have hxη_ge1 : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have hlog : Real.log x ≤ η⁻¹ * x ^ η := by
    have h1 : Real.log (x ^ η) ≤ x ^ η - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow hxpos] at h1
    have h2 : η * Real.log x ≤ x ^ η := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hη.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at h3
  nlinarith

theorem nat_log2_add_two_le_rpow {η x : ℝ} {n : ℕ} (hη : 0 < η) (hx : 1 ≤ x)
    (hn : (n : ℝ) ≤ x) :
    ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 4 * (1 + η⁻¹) * x ^ η := by
  have hlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log x := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp only [Nat.log_zero_right, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg hx)
    · have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
      have h2 : (2 : ℝ) ^ Nat.log 2 n ≤ x := h1.trans hn
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at h3
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have h1 := one_add_log_le_rpow hη hx
  have hxη : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  push_cast
  nlinarith [Real.log_nonneg hx]

theorem scale_comparison {X_ref X₀ Y : ℝ}
    (hXref : 0 < X_ref) (hlo : X_ref / 4 ≤ X₀) (hhi : X₀ ≤ X_ref) (hY : 1 ≤ Y) :
    (1 + |Real.log X₀|) ≤ 3 * (1 + |Real.log X_ref|) ∧
    (1 + X₀) ^ 4 ≤ (1 + X_ref) ^ 4 ∧
    (max 1 (max 1 ((4 * Real.pi / X₀) ^ 2) / Y)) ^ ((1 : ℝ) / 4) ≤
      2 * (max 1 (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y)) ^ ((1 : ℝ) / 4) := by
  have hX₀ : 0 < X₀ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hdiv_lo : (1 / 4 : ℝ) ≤ X₀ / X_ref := (le_div_iff₀ hXref).mpr (by linarith)
    have hdiv_hi : X₀ / X_ref ≤ 1 := (div_le_one hXref).mpr hhi
    have hlog_abs : |Real.log (X₀ / X_ref)| ≤ 2 := by
      rw [abs_le]
      have hlog_hi : Real.log (X₀ / X_ref) ≤ 0 := Real.log_nonpos (by positivity) hdiv_hi
      have hlog_lo : -2 ≤ Real.log (X₀ / X_ref) := by
        have he2 : Real.exp (-2) ≤ 1 / 4 := by
          rw [Real.exp_neg, show (1 / 4 : ℝ) = 4⁻¹ by norm_num, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
          rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
        have := Real.log_le_log (Real.exp_pos (-2)) (he2.trans hdiv_lo)
        rwa [Real.log_exp] at this
      exact ⟨hlog_lo, by linarith⟩
    have hlog_eq : Real.log X₀ = Real.log X_ref + Real.log (X₀ / X_ref) := by
      rw [Real.log_div hX₀.ne' hXref.ne']; ring
    have htri : |Real.log X₀| ≤ |Real.log X_ref| + |Real.log (X₀ / X_ref)| := by
      rw [hlog_eq]; exact abs_add_le _ _
    linarith [abs_nonneg (Real.log X_ref)]
  · exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  · have hZ_le : max 1 ((4 * Real.pi / X₀) ^ 2) ≤ 16 * max 1 ((4 * Real.pi / X_ref) ^ 2) := by
      apply max_le
      · linarith [le_max_left (1 : ℝ) ((4 * Real.pi / X_ref) ^ 2)]
      · have h1 : 4 * Real.pi / X₀ ≤ 4 * (4 * Real.pi / X_ref) := by
          have hpi : 0 < 4 * Real.pi := by positivity
          have : 4 * Real.pi / (X_ref / 4) = 4 * (4 * Real.pi / X_ref) := by field_simp [hXref.ne']
          rw [← this]
          exact div_le_div_of_nonneg_left hpi.le (by positivity) hlo
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        calc (4 * Real.pi / X₀) ^ 2 ≤ (4 * (4 * Real.pi / X_ref)) ^ 2 := h2
          _ = 16 * (4 * Real.pi / X_ref) ^ 2 := by ring
          _ ≤ 16 * max 1 ((4 * Real.pi / X_ref) ^ 2) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have hm_le : max 1 (max 1 ((4 * Real.pi / X₀) ^ 2) / Y) ≤
        16 * max 1 (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y) := by
      apply max_le
      · linarith [le_max_left (1 : ℝ) (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y)]
      · calc max 1 ((4 * Real.pi / X₀) ^ 2) / Y
            ≤ (16 * max 1 ((4 * Real.pi / X_ref) ^ 2)) / Y := div_le_div_of_nonneg_right hZ_le (by linarith)
          _ = 16 * (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y) := by ring
          _ ≤ 16 * max 1 (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (max 1 (max 1 ((4 * Real.pi / X₀) ^ 2) / Y)) ^ ((1 : ℝ) / 4)
        ≤ (16 * max 1 (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hm_le (by norm_num)
      _ = (16 : ℝ) ^ ((1 : ℝ) / 4) * (max 1 (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y)) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = 2 * (max 1 (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y)) ^ ((1 : ℝ) / 4) := by rw [h16]

/-- Elementary `L²` Cauchy–Schwarz on an arbitrary measure space `(Ω, μ)`. -/
theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hg_nn : ∀ i, 0 ≤ g i)
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun i => f i ^ 2) μ) (hg2 : Integrable (fun i => g i ^ 2) μ) :
    Integrable (fun i => f i * g i) μ ∧
    (∫ i, f i * g i ∂μ) ≤ Real.sqrt (∫ i, f i ^ 2 ∂μ) * Real.sqrt (∫ i, g i ^ 2 ∂μ) := by
  have hint : Integrable (fun i => f i * g i) μ := by
    have hdom : Integrable (fun i => (f i ^ 2 + g i ^ 2) / 2) μ := (hf2.add hg2).div_const 2
    refine hdom.mono' (hf_m.mul hg_m) (Eventually.of_forall fun i => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn i) (hg_nn i))]
    nlinarith [sq_nonneg (f i - g i)]
  refine ⟨hint, ?_⟩
  set A : ℝ := ∫ i, f i ^ 2 ∂μ
  set B : ℝ := ∫ i, g i ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun i => sq_nonneg (f i)
  have hB_nn : 0 ≤ B := integral_nonneg fun i => sq_nonneg (g i)
  have hquad (t : ℝ) (ht : 0 < t) : (∫ i, f i * g i ∂μ) ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    have hrhs_int : Integrable (fun i => (t / 2) * f i ^ 2 + (1 / (2 * t)) * g i ^ 2) μ :=
      (hf2.const_mul _).add (hg2.const_mul _)
    have hle : (∫ i, f i * g i ∂μ) ≤ ∫ i, ((t / 2) * f i ^ 2 + (1 / (2 * t)) * g i ^ 2) ∂μ :=
      integral_mono hint hrhs_int fun i => by
        have hsq : 0 ≤ (t * f i - g i) ^ 2 := sq_nonneg _
        have hdiv : 0 ≤ (t * f i - g i) ^ 2 / (2 * t) := div_nonneg hsq (by positivity)
        have hid : (t * f i - g i) ^ 2 / (2 * t) = (t / 2) * f i ^ 2 + (1 / (2 * t)) * g i ^ 2 - f i * g i := by
          field_simp [ht.ne']; ring
        linarith
    refine hle.trans_eq ?_
    rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hgt; push Not at hgt
    have hB_pos : 0 < B + 1 := by linarith
    have ht : 0 < (B + 1) / (∫ i, f i * g i ∂μ) := div_pos hB_pos hgt
    have hq := hquad ((B + 1) / (∫ i, f i * g i ∂μ)) ht
    rw [hA0, mul_zero, zero_add] at hq
    have hsimp : 1 / (2 * ((B + 1) / (∫ i, f i * g i ∂μ))) * B = (B / (2 * (B + 1))) * (∫ i, f i * g i ∂μ) := by
      field_simp [hgt.ne', hB_pos.ne']
    rw [hsimp] at hq
    have hfrac : B / (2 * (B + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hgt; push Not at hgt
      have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have ht : 0 < (∫ i, f i * g i ∂μ) / A := div_pos hgt hA_pos
      have hq := hquad ((∫ i, f i * g i ∂μ) / A) ht
      rw [hB0, mul_zero, add_zero] at hq
      have hsimp : (∫ i, f i * g i ∂μ) / A / 2 * A = (∫ i, f i * g i ∂μ) / 2 := by
        field_simp [hA_pos.ne']
      rw [hsimp] at hq
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have ht : 0 < Real.sqrt B / Real.sqrt A := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
      have hq := hquad (Real.sqrt B / Real.sqrt A) ht
      refine hq.trans_eq ?_
      have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_nn
      have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_nn
      have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      field_simp [hsA, hsB]
      nlinarith [hsqA, hsqB]

/-- Discrete Cauchy–Schwarz for `∑ q ∈ s, √(a q) * √(b q)`. -/
theorem sum_sqrt_mul_sqrt_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ q ∈ s, 0 ≤ a q) (hb : ∀ q ∈ s, 0 ≤ b q) :
    (∑ q ∈ s, Real.sqrt (a q) * Real.sqrt (b q)) ≤
      Real.sqrt (∑ q ∈ s, a q) * Real.sqrt (∑ q ∈ s, b q) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun q => Real.sqrt (a q)) (fun q => Real.sqrt (b q))
  have ha_sq : (∑ q ∈ s, Real.sqrt (a q) ^ 2) = ∑ q ∈ s, a q :=
    Finset.sum_congr rfl fun q hq => Real.sq_sqrt (ha q hq)
  have hb_sq : (∑ q ∈ s, Real.sqrt (b q) ^ 2) = ∑ q ∈ s, b q :=
    Finset.sum_congr rfl fun q hq => Real.sq_sqrt (hb q hq)
  rw [ha_sq, hb_sq] at hcs
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun q _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    Real.sqrt_mul (Finset.sum_nonneg ha)] at h1
  exact h1

/-- Conjugation preserves `ContDiff` and preserves the norm of every `iteratedDeriv`. -/
theorem star_contDiff_and_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (star ∘ f) ∧ ∀ k : ℕ, ∀ x : ℝ, ‖iteratedDeriv k (star ∘ f) x‖ = ‖iteratedDeriv k f x‖ := by
  have hfun : star ∘ f = fun x => Complex.conjCLE (f x) := by funext x; rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact Complex.conjCLE.contDiff.comp hf
  · have hcomm : ∀ (g : ℝ → ℂ) (k : ℕ) (x : ℝ),
        iteratedDeriv k (star ∘ g) x = star (iteratedDeriv k g x) := by
      intro g k
      induction k generalizing g with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hd_eq : deriv (star ∘ g) = star ∘ deriv g := by
          funext y
          by_cases hd : DifferentiableAt ℝ g y
          · have h1 : HasDerivAt (fun t => Complex.conjCLE (g t)) (Complex.conjCLE (deriv g y)) y :=
              Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt
            exact h1.deriv
          · have hnd : ¬DifferentiableAt ℝ (star ∘ g) y := by
              intro hdg
              apply hd
              have h2 : g = fun t => Complex.conjCLE ((star ∘ g) t) := by
                funext t; simp
              rw [h2]
              exact Complex.conjCLE.differentiableAt.comp y hdg
            rw [deriv_zero_of_not_differentiableAt hnd, Function.comp_apply,
              deriv_zero_of_not_differentiableAt hd, star_zero]
        rw [hd_eq, ih (deriv g) x]
    intro k x
    rw [hcomm f k x, norm_star]

/-- Exact complex-conjugate identity for `bilDiffCoeff`. -/
theorem star_bilDiffCoeff (χ W₁ W₂ : ℝ → ℂ) (B N₀ α β : ℝ) (scale u v n : ℕ) :
    star (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n) =
      bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B N₀ (-α) (-β) scale u v n := by
  unfold bilDiffCoeff
  rw [star_mul']
  refine congrArg₂ (· * ·) rfl ?_
  rw [Complex.star_def, map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  split_ifs
  · rw [map_mul, map_mul, ← Complex.exp_conj]
    simp only [Function.comp_apply, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    congr 1; congr 1; push_cast; ring
  · rw [map_zero]

/-- Right-side `2^v`-shifted `L²` packet sieve via `hecke_right_shift_bound` + `r7_band_packet_sieve_right`. -/
theorem r7_band_packet_sieve_right_shift {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ} {L : ℕ}
    (P : R7Resolution r s ε A L) (hr : Odd r) (hs : Odd s) (j : ℕ)
    {N_max : ℕ} (hNmax : 1 ≤ N_max) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N_max) (c : ℕ → ℂ) (v : ℕ) :
    let _ := P.mΩ
    MemLp (packet P.B' S c v) 2 (P.μd j + P.μc j) ∧
    (∫ i, ‖packet P.B' S c v i‖ ^ 2 ∂(P.μd j + P.μc j)) ≤
      4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
        bfiDiConst * ((Nat.log 2 (2 * N_max) + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) *
        (1 + (2 * (N_max : ℝ)) / ((r * s : ℕ) : ℝ)) ^ 2 * coeffSq S c := by
  let _ := P.mΩ
  have hrs_odd : Odd (r * s) := hr.mul hs
  have hB'_ray : onRay P.B' P.t := fun i n hn k => ((P.modeR i).out_quarter hrs_odd).2 n hn k
  have ht_bd : ∀ i, |P.t i| ≤ r7Radius (1 / 4) := fun i => ((P.modeR i).out_quarter hrs_odd).1
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp (hS hn)).1
  set S2 : Finset ℕ := S.image (fun n => 2 * n)
  let c2 : ℕ → ℂ := fun n' => c (n' / 2)
  have hS2_sub : S2 ⊆ Finset.Icc 1 (2 * N_max) := by
    intro n' hn'
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'
    have hI := Finset.mem_Icc.mp (hS hn)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hp1_eq : packet P.B' S c 1 = packet P.B' S2 c2 0 := by
    funext i; unfold packet S2 c2
    rw [pow_one, pow_zero, Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hcsq2 : coeffSq S2 c2 = coeffSq S c := by
    unfold coeffSq S2 c2
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  obtain ⟨hmem0, hbd0⟩ := r7_band_packet_sieve_right P j hNmax hS c
  obtain ⟨hmem1', hbd1'⟩ := r7_band_packet_sieve_right P j (by omega : 1 ≤ 2 * N_max) hS2_sub c2
  rw [← hp1_eq] at hmem1' hbd1'
  rw [hcsq2] at hbd1'
  have hmeas_v : AEStronglyMeasurable (packet P.B' S c v) (P.μd j + P.μc j) := by
    set Sv : Finset ℕ := S.image (fun n => 2 ^ v * n)
    have hSv_sub : Sv ⊆ Finset.Icc 1 (2 ^ v * N_max) := by
      intro n' hn'; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'
      have hI := Finset.mem_Icc.mp (hS hn)
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by positivity) hI.1, Nat.mul_le_mul_left _ hI.2⟩
    have hpv_eq : packet P.B' S c v = packet P.B' Sv (fun n' => c (n' / 2 ^ v)) 0 := by
      funext i; unfold packet Sv
      rw [pow_zero, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
      refine Finset.sum_congr rfl fun n _ => by dsimp only; rw [one_mul, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hpv_eq]
    exact (r7_band_packet_sieve_right P j (Nat.mul_pos (by positivity) hNmax) hSv_sub _).1.aestronglyMeasurable
  set Kv : ℝ := ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4)
  have hpt_sq (i : P.Ω) :
      ‖packet P.B' S c v i‖ ^ 2 ≤ (2 * Kv ^ 2) * (‖packet P.B' S c 0 i‖ ^ 2 + ‖packet P.B' S c 1 i‖ ^ 2) := by
    have h1 := hecke_right_shift_bound hB'_ray ht_bd hS_pos c v i
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖packet P.B' S c 0 i‖ + ‖packet P.B' S c 1 i‖) ^ 2 ≤
        2 * (‖packet P.B' S c 0 i‖ ^ 2 + ‖packet P.B' S c 1 i‖ ^ 2) := by
      nlinarith [sq_nonneg (‖packet P.B' S c 0 i‖ - ‖packet P.B' S c 1 i‖)]
    calc ‖packet P.B' S c v i‖ ^ 2
        ≤ (Kv * (‖packet P.B' S c 0 i‖ + ‖packet P.B' S c 1 i‖)) ^ 2 := h2
      _ = Kv ^ 2 * (‖packet P.B' S c 0 i‖ + ‖packet P.B' S c 1 i‖) ^ 2 := by ring
      _ ≤ Kv ^ 2 * (2 * (‖packet P.B' S c 0 i‖ ^ 2 + ‖packet P.B' S c 1 i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (2 * Kv ^ 2) * (‖packet P.B' S c 0 i‖ ^ 2 + ‖packet P.B' S c 1 i‖ ^ 2) := by ring
  have hint0 : Integrable (fun i => ‖packet P.B' S c 0 i‖ ^ 2) (P.μd j + P.μc j) :=
    (memLp_two_iff_integrable_sq_norm hmem0.aestronglyMeasurable).mp hmem0
  have hint1 : Integrable (fun i => ‖packet P.B' S c 1 i‖ ^ 2) (P.μd j + P.μc j) :=
    (memLp_two_iff_integrable_sq_norm hmem1'.aestronglyMeasurable).mp hmem1'
  have hint_dom : Integrable (fun i => (2 * Kv ^ 2) * (‖packet P.B' S c 0 i‖ ^ 2 + ‖packet P.B' S c 1 i‖ ^ 2))
      (P.μd j + P.μc j) := (hint0.add hint1).const_mul _
  have hint_v : Integrable (fun i => ‖packet P.B' S c v i‖ ^ 2) (P.μd j + P.μc j) :=
    hint_dom.mono' (hmeas_v.norm.pow 2) (Eventually.of_forall fun i => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq i)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas_v).mpr hint_v, ?_⟩
  have hlog_le : ((Nat.log 2 N_max + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 (2 * N_max) + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2
  have hfac_le : (1 + (N_max : ℝ) / ((r * s : ℕ) : ℝ)) ^ 2 ≤
      (1 + (2 * (N_max : ℝ)) / ((r * s : ℕ) : ℝ)) ^ 2 := by
    have h1 : (N_max : ℝ) ≤ 2 * (N_max : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N_max]
    gcongr
  have hbd0' : (∫ i, ‖packet P.B' S c 0 i‖ ^ 2 ∂(P.μd j + P.μc j)) ≤
      bfiDiConst * ((Nat.log 2 (2 * N_max) + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) *
        (1 + (2 * (N_max : ℝ)) / ((r * s : ℕ) : ℝ)) ^ 2 * coeffSq S c := by
    have hdi := bfiDiConst_pos.le
    have hcsq := coeffSq_nonneg S c
    refine hbd0.trans ?_
    gcongr
  have hKv_sq : Kv ^ 2 = ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) := by
    unfold Kv
    rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hcast2 : ((2 * N_max : ℕ) : ℝ) = 2 * (N_max : ℝ) := by push_cast; ring
  rw [hcast2] at hbd1'
  calc
    (∫ i, ‖packet P.B' S c v i‖ ^ 2 ∂(P.μd j + P.μc j))
        ≤ ∫ i, (2 * Kv ^ 2) * (‖packet P.B' S c 0 i‖ ^ 2 + ‖packet P.B' S c 1 i‖ ^ 2) ∂(P.μd j + P.μc j) :=
          integral_mono hint_v hint_dom hpt_sq
    _ = (2 * Kv ^ 2) * ((∫ i, ‖packet P.B' S c 0 i‖ ^ 2 ∂(P.μd j + P.μc j)) +
          (∫ i, ‖packet P.B' S c 1 i‖ ^ 2 ∂(P.μd j + P.μc j))) := by
          rw [integral_const_mul, integral_add hint0 hint1]
    _ ≤ (2 * Kv ^ 2) * (2 * (bfiDiConst * ((Nat.log 2 (2 * N_max) + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) *
          (1 + (2 * (N_max : ℝ)) / ((r * s : ℕ) : ℝ)) ^ 2 * coeffSq S c)) := by
          have := add_le_add hbd0' hbd1'
          refine mul_le_mul_of_nonneg_left (this.trans_eq (by ring)) (by positivity)
    _ = 4 * Kv ^ 2 * bfiDiConst * ((Nat.log 2 (2 * N_max) + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * j) *
          (1 + (2 * (N_max : ℝ)) / ((r * s : ℕ) : ℝ)) ^ 2 * coeffSq S c := by ring
    _ = _ := by rw [hKv_sq]; ring

set_option maxHeartbeats 600000 in
/-- Master shared spectral band decomposition for `∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n * geom ... m (2^v * n)`:
isolates the `P.μd 0` integral (the ONLY band where `P.a i` can be positive!) and bounds ALL of
`P.μc 0` and `j ≥ 1` uniformly via `r7_band_packet_sieve_left` + `r7_band_packet_sieve_right_shift`. -/
theorem r7_bilinear_geom_band_decomp {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A C_phi : ℝ}
    (P : R7Resolution r s ε A 1) (hr : Odd r) (hs : Odd s)
    (hA_nn : 0 ≤ A) (hCphi1 : 1 ≤ C_phi)
    (hCphi : ∀ (om v : ℝ) (k : ℕ), k ≤ 4 → ‖iteratedDeriv k (phiTest om) v‖ ≤ C_phi * (1 + |om|) ^ 4)
    (hma : let _ := P.mΩ; Measurable P.a)
    (ha_le : ∀ i, P.a i ≤ 1 / 4)
    (ha_c0 : let _ := P.mΩ; ∀ j, ∀ᵐ i ∂P.μc j, P.a i = 0)
    (ha_dpos : let _ := P.mΩ; ∀ j, j ≠ 0 → ∀ᵐ i ∂P.μd j, P.a i = 0)
    {X₀ : ℝ} (hX₀ : 0 < X₀) (om : ℝ)
    {M_max N_max : ℕ} (hMmax : 1 ≤ M_max) (hNmax : 1 ≤ N_max)
    {S_m S_n : Finset ℕ} (hSm : S_m ⊆ Finset.Icc 1 M_max) (hSn : S_n ⊆ Finset.Icc 1 N_max)
    (a b : ℕ → ℂ) (v : ℕ) :
    let _ := P.mΩ
    let Z_X : ℝ := max 1 ((4 * Real.pi / X₀) ^ 2)
    let K_env : ℝ := r7KernelConstant * C_phi * A * (1 + |om|) ^ 4 * (1 + |Real.log X₀|) * (1 + X₀) ^ 4
    Integrable (fun i => Z_X ^ (P.a i) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖)) (P.μd 0) ∧
    ‖∑ m ∈ S_m, ∑ n ∈ S_n,
        a m * b n * geom r s ε (fun w => phiTest om (Real.log (w / X₀))) m (2 ^ v * n)‖ ≤
      K_env * (∫ i, Z_X ^ (P.a i) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) ∂P.μd 0) +
      K_env * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((Nat.log 2 M_max + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * N_max) + 2 : ℕ) : ℝ) *
        (1 + (M_max : ℝ) / ((r * s : ℕ) : ℝ)) * (1 + (2 * (N_max : ℝ)) / ((r * s : ℕ) : ℝ)) *
        Real.sqrt (coeffSq S_m a) * Real.sqrt (coeffSq S_n b)) := by
  intro _ Z_X K_env
  have hZ1 : 1 ≤ Z_X := le_max_left _ _
  have hZpos : 0 < Z_X := lt_of_lt_of_le zero_lt_one hZ1
  have hr7c_nn : 0 ≤ r7KernelConstant := (by norm_num : (0 : ℝ) ≤ 1024).trans r7_kernel_constant
  have hKenv_nn : 0 ≤ K_env := by unfold K_env; positivity
  let G : P.Ω → ℂ := fun i => r7SpectralIntegral X₀ (phiTest om) (P.K i)
  obtain ⟨hG_meas, hform⟩ := P.formula X₀ hX₀ (phiTest om) (phiTest_contDiff om) (phiTest_support om)
  have hG_bd (j : ℕ) : ∀ᵐ i ∂(P.μd j + P.μc j),
      ‖G i‖ ≤ (K_env / ((2 : ℝ) ^ j) ^ 6) * Z_X ^ (P.a i) := by
    filter_upwards [P.kernel j X₀ hX₀] with i hk
    dsimp only [G]; unfold r7SpectralIntegral
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have hd := r7_kernel_decay hX₀.le (A := C_phi * (1 + |om|) ^ 4) (by positivity) (by positivity)
        (phiTest_contDiff om) (phiTest_support om) (fun u _ k hk4 => hCphi om u k hk4) hk
      refine hd.trans_eq ?_
      unfold K_env Z_X; rw [pow_one]; ring
    · intro u hu
      have h0 : phiTest om u = 0 := not_ne_iff.mp fun hne => hu (phiTest_support om hne)
      rw [h0, zero_mul]
  have hband_cs (j : ℕ) (I J : Finset ℕ) (M' N' : ℕ) (hM' : 1 ≤ M') (hN' : 1 ≤ N')
      (hI : I ⊆ Finset.Icc 1 M') (hJ : J ⊆ Finset.Icc 1 N') (cL cR : ℕ → ℂ) :
      Integrable (fun i => ‖packet P.B I cL 0 i‖ * ‖packet P.B' J cR v i‖) (P.μd j + P.μc j) ∧
      (∫ i, ‖packet P.B I cL 0 i‖ * ‖packet P.B' J cR v i‖ ∂(P.μd j + P.μc j)) ≤
        (2 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((Nat.log 2 M' + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * N') + 2 : ℕ) : ℝ) *
          (1 + (M' : ℝ) / ((r * s : ℕ) : ℝ)) * (1 + (2 * (N' : ℝ)) / ((r * s : ℕ) : ℝ)) *
          Real.sqrt (coeffSq I cL) * Real.sqrt (coeffSq J cR)) * (2 : ℝ) ^ (5 * j) := by
    obtain ⟨hL_mem, hL_bd⟩ := r7_band_packet_sieve_left P j hM' hI cL
    obtain ⟨hR_mem, hR_bd⟩ := r7_band_packet_sieve_right_shift P hr hs j hN' hJ cR v
    have hL2 : Integrable (fun i => ‖packet P.B I cL 0 i‖ ^ 2) (P.μd j + P.μc j) :=
      (memLp_two_iff_integrable_sq_norm hL_mem.aestronglyMeasurable).mp hL_mem
    have hR2 : Integrable (fun i => ‖packet P.B' J cR v i‖ ^ 2) (P.μd j + P.μc j) :=
      (memLp_two_iff_integrable_sq_norm hR_mem.aestronglyMeasurable).mp hR_mem
    obtain ⟨hint, hcs⟩ := integral_mul_le_sqrt_mul_sqrt (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hL_mem.aestronglyMeasurable.norm hR_mem.aestronglyMeasurable.norm hL2 hR2
    refine ⟨hint, hcs.trans ?_⟩
    have hmul := mul_le_mul (Real.sqrt_le_sqrt hL_bd) (Real.sqrt_le_sqrt hR_bd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine hmul.trans_eq ?_
    have hdi := bfiDiConst_pos.le
    have hcsL := coeffSq_nonneg I cL
    have hcsR := coeffSq_nonneg J cR
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (v : ℝ) + 1),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + (M' : ℝ) / ((r * s : ℕ) : ℝ)),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + 2 * (N' : ℝ) / ((r * s : ℕ) : ℝ))]
    have h2v : Real.sqrt (((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2)) = ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2v]
    have hsq_di : Real.sqrt bfiDiConst * Real.sqrt bfiDiConst = bfiDiConst := Real.mul_self_sqrt hdi
    have hsq_5j : Real.sqrt ((2 : ℝ) ^ (5 * j)) * Real.sqrt ((2 : ℝ) ^ (5 * j)) = (2 : ℝ) ^ (5 * j) :=
      Real.mul_self_sqrt (by positivity)
    calc (Real.sqrt bfiDiConst * Real.sqrt ((Nat.log 2 M' + 2 : ℕ) : ℝ) *
            Real.sqrt ((2 : ℝ) ^ (5 * j)) * (1 + (M' : ℝ) / ((r * s : ℕ) : ℝ)) * Real.sqrt (coeffSq I cL)) *
          (2 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * Real.sqrt bfiDiConst *
            Real.sqrt ((Nat.log 2 (2 * N') + 2 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ (5 * j)) *
            (1 + 2 * (N' : ℝ) / ((r * s : ℕ) : ℝ)) * Real.sqrt (coeffSq J cR))
        = 2 * (Real.sqrt bfiDiConst * Real.sqrt bfiDiConst) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 M' + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * N') + 2 : ℕ) : ℝ) *
            (1 + (M' : ℝ) / ((r * s : ℕ) : ℝ)) * (1 + 2 * (N' : ℝ) / ((r * s : ℕ) : ℝ)) *
            Real.sqrt (coeffSq I cL) * Real.sqrt (coeffSq J cR) *
            (Real.sqrt ((2 : ℝ) ^ (5 * j)) * Real.sqrt ((2 : ℝ) ^ (5 * j))) := by ring
      _ = _ := by rw [hsq_di, hsq_5j]
  have hpaired_int_band (j : ℕ) (I J : Finset ℕ) (M' N' : ℕ) (hM' : 1 ≤ M') (hN' : 1 ≤ N')
      (hI : I ⊆ Finset.Icc 1 M') (hJ : J ⊆ Finset.Icc 1 N') (cL cR : ℕ → ℂ) :
      Integrable (paired P.B P.B' I J cL cR v 0 0 G) (P.μd j + P.μc j) ∧
      (∫ i, ‖paired P.B P.B' I J cL cR v 0 0 G i‖ ∂(P.μd j + P.μc j)) ≤
        (K_env * Z_X ^ ((1 : ℝ) / 4) *
          (2 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 M' + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * N') + 2 : ℕ) : ℝ) *
            (1 + (M' : ℝ) / ((r * s : ℕ) : ℝ)) * (1 + (2 * (N' : ℝ)) / ((r * s : ℕ) : ℝ)) *
            Real.sqrt (coeffSq I cL) * Real.sqrt (coeffSq J cR))) * (1 / 2 : ℝ) ^ j := by
    obtain ⟨hcs_int, hcs_bd⟩ := hband_cs j I J M' N' hM' hN' hI hJ cL cR
    obtain ⟨hL_mem, _⟩ := r7_band_packet_sieve_left P j hM' hI cL
    obtain ⟨hR_mem, _⟩ := r7_band_packet_sieve_right_shift P hr hs j hN' hJ cR v
    have hmeas_p : AEStronglyMeasurable (paired P.B P.B' I J cL cR v 0 0 G) (P.μd j + P.μc j) := by
      have heq : paired P.B P.B' I J cL cR v 0 0 G =
          fun i => G i * (packet P.B I cL 0 i * star (packet P.B' J cR v i)) := by
        funext i; simp [paired]
      rw [heq]
      exact (hG_meas j).mul (hL_mem.aestronglyMeasurable.mul hR_mem.aestronglyMeasurable.star)
    have hae_le : ∀ᵐ i ∂(P.μd j + P.μc j),
        ‖paired P.B P.B' I J cL cR v 0 0 G i‖ ≤
          (K_env * Z_X ^ ((1 : ℝ) / 4) / ((2 : ℝ) ^ j) ^ 6) *
            (‖packet P.B I cL 0 i‖ * ‖packet P.B' J cR v i‖) := by
      filter_upwards [hG_bd j] with i hGi
      have hpeq : ‖paired P.B P.B' I J cL cR v 0 0 G i‖ =
          ‖G i‖ * (‖packet P.B I cL 0 i‖ * ‖packet P.B' J cR v i‖) := by
        simp [paired]
      rw [hpeq]
      have hZa : Z_X ^ (P.a i) ≤ Z_X ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hZ1 (ha_le i)
      have hG2 : ‖G i‖ ≤ K_env * Z_X ^ ((1 : ℝ) / 4) / ((2 : ℝ) ^ j) ^ 6 :=
        hGi.trans (by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hZa hKenv_nn) (by positivity))
      exact mul_le_mul_of_nonneg_right hG2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hint_j : Integrable (paired P.B P.B' I J cL cR v 0 0 G) (P.μd j + P.μc j) :=
      (hcs_int.const_mul _).mono' hmeas_p hae_le
    refine ⟨hint_j, ?_⟩
    have hpow6 : (2 : ℝ) ^ (5 * j) / ((2 : ℝ) ^ j) ^ 6 = (1 / 2 : ℝ) ^ j := by
      rw [← pow_mul, one_div, inv_pow, div_eq_mul_inv]
      have h6 : (2 : ℝ) ^ (j * 6) = (2 : ℝ) ^ (5 * j) * (2 : ℝ) ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [h6]; field_simp [show (2 : ℝ) ^ (5 * j) ≠ 0 by positivity, show (2 : ℝ) ^ j ≠ 0 by positivity]
    calc (∫ i, ‖paired P.B P.B' I J cL cR v 0 0 G i‖ ∂(P.μd j + P.μc j))
        ≤ ∫ i, (K_env * Z_X ^ ((1 : ℝ) / 4) / ((2 : ℝ) ^ j) ^ 6) *
            (‖packet P.B I cL 0 i‖ * ‖packet P.B' J cR v i‖) ∂(P.μd j + P.μc j) :=
          integral_mono_ae hint_j.norm (hcs_int.const_mul _) hae_le
      _ = (K_env * Z_X ^ ((1 : ℝ) / 4) / ((2 : ℝ) ^ j) ^ 6) *
            (∫ i, ‖packet P.B I cL 0 i‖ * ‖packet P.B' J cR v i‖ ∂(P.μd j + P.μc j)) :=
          integral_const_mul _ _
      _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left hcs_bd (by positivity)).trans_eq ?_
          rw [← hpow6]; ring
  have hpaired_int_sum (I J : Finset ℕ) (M' N' : ℕ) (hM' : 1 ≤ M') (hN' : 1 ≤ N')
      (hI : I ⊆ Finset.Icc 1 M') (hJ : J ⊆ Finset.Icc 1 N') (cL cR : ℕ → ℂ) :
      Integrable (paired P.B P.B' I J cL cR v 0 0 G) (Measure.sum (fun j => P.μd j + P.μc j)) :=
    (integral_norm_dyadic fun j => hpaired_int_band j I J M' N' hM' hN' hI hJ cL cR).1
  have hcsq_star : coeffSq S_n (star ∘ b) = coeffSq S_n b := by
    unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by simp
  -- Integrability of `Z_X ^ (P.a i) * ‖pL‖ * ‖pR‖` on `P.μd 0`.
  have hint_d0 : Integrable
      (fun i => Z_X ^ (P.a i) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖)) (P.μd 0) := by
    obtain ⟨hcs0_int, _⟩ := hband_cs 0 S_m S_n M_max N_max hMmax hNmax hSm hSn a (star ∘ b)
    have hcs0_d : Integrable (fun i => ‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) (P.μd 0) :=
      hcs0_int.mono_measure (Measure.le_add_right le_rfl)
    have hmeas_Za : AEStronglyMeasurable (fun i => Z_X ^ (P.a i)) (P.μd 0) :=
      (measurable_const.pow hma).aestronglyMeasurable
    exact (hcs0_d.const_mul (Z_X ^ ((1 : ℝ) / 4))).mono'
      (hmeas_Za.mul hcs0_d.aestronglyMeasurable) (Eventually.of_forall fun i => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hZpos.le _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hZ1 (ha_le i))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine ⟨hint_d0, ?_⟩
  -- Unfold the geometric sum to `∫ paired ∂Measure.sum`, then split `j = 0` (`μd 0` + `μc 0`) and `j ≥ 1`.
  have hatom_int : ∀ m ∈ S_m, ∀ n ∈ S_n,
      Integrable (atom P.B P.B' G m (2 ^ v * n)) (Measure.sum (fun j => P.μd j + P.μc j)) := by
    intro m hm n hn
    rw [← pair_atom]
    exact hpaired_int_sum {m} {n} M_max N_max hMmax hNmax
      (Finset.singleton_subset_iff.mpr (hSm hm)) (Finset.singleton_subset_iff.mpr (hSn hn)) _ _
  have hsum_eq :
      (∑ m ∈ S_m, ∑ n ∈ S_n,
        a m * b n * geom r s ε (fun w => phiTest om (Real.log (w / X₀))) m (2 ^ v * n)) =
      ∫ i, paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i ∂Measure.sum (fun j => P.μd j + P.μc j) := by
    rw [integrate_paired a (star ∘ b) v hatom_int]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hm_pos : 0 < m := (Finset.mem_Icc.mp (hSm hm)).1
    have hn_pos : 0 < 2 ^ v * n := Nat.mul_pos (by positivity) (Finset.mem_Icc.mp (hSn hn)).1
    rw [Function.comp_apply, star_star, ← hform m (2 ^ v * n) hm_pos hn_pos]
  have hp_sum_int := hpaired_int_sum S_m S_n M_max N_max hMmax hNmax hSm hSn a (star ∘ b)
  set B_ne : ℝ := 2 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
    Real.sqrt ((Nat.log 2 M_max + 2 : ℕ) : ℝ) * Real.sqrt ((Nat.log 2 (2 * N_max) + 2 : ℕ) : ℝ) *
    (1 + (M_max : ℝ) / ((r * s : ℕ) : ℝ)) * (1 + (2 * (N_max : ℝ)) / ((r * s : ℕ) : ℝ)) *
    Real.sqrt (coeffSq S_m a) * Real.sqrt (coeffSq S_n b)
  have hBne_nn : 0 ≤ B_ne := by have := bfiDiConst_pos.le; unfold B_ne; positivity
  -- Band `j = 0`: split `μd 0 + μc 0`.
  have hband0 :
      (∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂(P.μd 0 + P.μc 0)) ≤
        K_env * (∫ i, Z_X ^ (P.a i) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) ∂P.μd 0) +
        K_env * B_ne := by
    have hp0_int := (hpaired_int_band 0 S_m S_n M_max N_max hMmax hNmax hSm hSn a (star ∘ b)).1
    rw [integral_add_measure (hp0_int.norm.mono_measure (Measure.le_add_right le_rfl))
      (hp0_int.norm.mono_measure (Measure.le_add_left le_rfl))]
    have hd0_le :
        (∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂P.μd 0) ≤
          K_env * (∫ i, Z_X ^ (P.a i) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) ∂P.μd 0) := by
      have hae_d0 : ∀ᵐ i ∂P.μd 0,
          ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ≤
            K_env * (Z_X ^ (P.a i) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖)) := by
        filter_upwards [ae_mono (Measure.le_add_right le_rfl) (hG_bd 0)] with i hGi
        simp only [pow_zero, one_pow, div_one] at hGi
        have hpeq : ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ =
            ‖G i‖ * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) := by
          simp [paired]
        rw [hpeq, ← mul_assoc K_env]
        exact mul_le_mul_of_nonneg_right hGi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact (integral_mono_ae (hp0_int.norm.mono_measure (Measure.le_add_right le_rfl))
        (hint_d0.const_mul K_env) hae_d0).trans_eq (integral_const_mul _ _)
    have hc0_le :
        (∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂P.μc 0) ≤ K_env * B_ne := by
      obtain ⟨hcs0_int, hcs0_bd⟩ := hband_cs 0 S_m S_n M_max N_max hMmax hNmax hSm hSn a (star ∘ b)
      rw [hcsq_star, mul_zero, pow_zero, mul_one] at hcs0_bd
      have hae_c0 : ∀ᵐ i ∂P.μc 0,
          ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ≤
            K_env * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) := by
        filter_upwards [ae_mono (Measure.le_add_left le_rfl) (hG_bd 0), ha_c0 0] with i hGi ha0
        simp only [pow_zero, one_pow, div_one, ha0, Real.rpow_zero, mul_one] at hGi
        have hpeq : ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ =
            ‖G i‖ * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) := by
          simp [paired]
        rw [hpeq]
        exact mul_le_mul_of_nonneg_right hGi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hcs0_c := hcs0_int.mono_measure (Measure.le_add_left le_rfl)
      calc (∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂P.μc 0)
          ≤ ∫ i, K_env * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) ∂P.μc 0 :=
            integral_mono_ae (hp0_int.norm.mono_measure (Measure.le_add_left le_rfl))
              (hcs0_c.const_mul K_env) hae_c0
        _ = K_env * (∫ i, ‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖ ∂P.μc 0) :=
            integral_const_mul _ _
        _ ≤ K_env * (∫ i, ‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖ ∂(P.μd 0 + P.μc 0)) := by
            refine mul_le_mul_of_nonneg_left ?_ hKenv_nn
            exact integral_mono_measure (Measure.le_add_left le_rfl)
              (Eventually.of_forall fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hcs0_int
        _ ≤ K_env * B_ne := mul_le_mul_of_nonneg_left hcs0_bd hKenv_nn
    exact add_le_add hd0_le hc0_le
  -- Bands `j ≥ 1`: `P.a i = 0` a.e. on BOTH `P.μd j` and `P.μc j`, giving `(1 / 2) ^ j`!
  have hband_pos (j : ℕ) (hj : j ≠ 0) :
      (∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂(P.μd j + P.μc j)) ≤
        (K_env * B_ne) * (1 / 2 : ℝ) ^ j := by
    have hpj_int := (hpaired_int_band j S_m S_n M_max N_max hMmax hNmax hSm hSn a (star ∘ b)).1
    obtain ⟨hcsj_int, hcsj_bd⟩ := hband_cs j S_m S_n M_max N_max hMmax hNmax hSm hSn a (star ∘ b)
    rw [hcsq_star] at hcsj_bd
    have ha0_j : ∀ᵐ i ∂(P.μd j + P.μc j), P.a i = 0 :=
      ae_add_measure_iff.mpr ⟨ha_dpos j hj, ha_c0 j⟩
    have hae_j : ∀ᵐ i ∂(P.μd j + P.μc j),
        ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ≤
          (K_env / ((2 : ℝ) ^ j) ^ 6) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) := by
      filter_upwards [hG_bd j, ha0_j] with i hGi ha0
      rw [ha0, Real.rpow_zero, mul_one] at hGi
      have hpeq : ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ =
          ‖G i‖ * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) := by
        simp [paired]
      rw [hpeq]
      exact mul_le_mul_of_nonneg_right hGi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hpow6 : (2 : ℝ) ^ (5 * j) / ((2 : ℝ) ^ j) ^ 6 = (1 / 2 : ℝ) ^ j := by
      rw [← pow_mul, one_div, inv_pow, div_eq_mul_inv]
      have h6 : (2 : ℝ) ^ (j * 6) = (2 : ℝ) ^ (5 * j) * (2 : ℝ) ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [h6]; field_simp [show (2 : ℝ) ^ (5 * j) ≠ 0 by positivity, show (2 : ℝ) ^ j ≠ 0 by positivity]
    calc (∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂(P.μd j + P.μc j))
        ≤ ∫ i, (K_env / ((2 : ℝ) ^ j) ^ 6) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖)
            ∂(P.μd j + P.μc j) :=
          integral_mono_ae hpj_int.norm (hcsj_int.const_mul _) hae_j
      _ = (K_env / ((2 : ℝ) ^ j) ^ 6) * (∫ i, ‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖
            ∂(P.μd j + P.μc j)) := integral_const_mul _ _
      _ ≤ (K_env / ((2 : ℝ) ^ j) ^ 6) * (B_ne * (2 : ℝ) ^ (5 * j)) :=
          mul_le_mul_of_nonneg_left hcsj_bd (by positivity)
      _ = (K_env * B_ne) * ((2 : ℝ) ^ (5 * j) / ((2 : ℝ) ^ j) ^ 6) := by ring
      _ = (K_env * B_ne) * (1 / 2 : ℝ) ^ j := by rw [hpow6]
  -- Sum over `j : ℕ`: `0`-th term + `∑' j ≥ 1, (1 / 2)^(j+1) = 1`!
  have hs_norm : Summable (fun j => ∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂(P.μd j + P.μc j)) := by
    have hdom := hasSum_geometric_two.summable.mul_left (K_env * Z_X ^ ((1 : ℝ) / 4) * B_ne)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_) hdom
    have h := (hpaired_int_band j S_m S_n M_max N_max hMmax hNmax hSm hSn a (star ∘ b)).2
    rwa [hcsq_star] at h
  have htsum_pos :
      (∑' j : ℕ, ∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂(P.μd (j + 1) + P.μc (j + 1))) ≤
        K_env * B_ne := by
    have hgeom1 : HasSum (fun j : ℕ => (K_env * B_ne) * (1 / 2 : ℝ) ^ (j + 1)) (K_env * B_ne) := by
      have h0 := hasSum_geometric_two.mul_left ((K_env * B_ne) * (1 / 2 : ℝ))
      convert h0 using 1
      · funext j; rw [pow_succ]; ring
      · ring
    have hs_shift : Summable (fun j : ℕ => ∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖
        ∂(P.μd (j + 1) + P.μc (j + 1))) :=
      (summable_nat_add_iff 1).mpr hs_norm
    exact (hs_shift.tsum_le_tsum (fun j => hband_pos (j + 1) (Nat.succ_ne_zero j)) hgeom1.summable).trans_eq
      hgeom1.tsum_eq
  rw [hsum_eq]
  calc ‖∫ i, paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i ∂Measure.sum (fun j => P.μd j + P.μc j)‖
      ≤ ∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂Measure.sum (fun j => P.μd j + P.μc j) :=
        norm_integral_le_integral_norm _
    _ = ∑' j : ℕ, ∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂(P.μd j + P.μc j) :=
        integral_sum_measure hp_sum_int.norm
    _ = (∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂(P.μd 0 + P.μc 0)) +
        ∑' j : ℕ, ∫ i, ‖paired P.B P.B' S_m S_n a (star ∘ b) v 0 0 G i‖ ∂(P.μd (j + 1) + P.μc (j + 1)) :=
        hs_norm.tsum_eq_zero_add
    _ ≤ (K_env * (∫ i, Z_X ^ (P.a i) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) ∂P.μd 0) +
          K_env * B_ne) + K_env * B_ne := add_le_add hband0 htsum_pos
    _ = K_env * (∫ i, Z_X ^ (P.a i) * (‖packet P.B S_m a 0 i‖ * ‖packet P.B' S_n (star ∘ b) v i‖) ∂P.μd 0) +
        K_env * (2 * B_ne) := by ring
    _ = _ := by unfold B_ne; ring

/-! ### 2. Engine 1: Single-level Deshouillers–Iwaniec Kuznetsov bound (Case 2B & fallback) -/

set_option maxHeartbeats 1200000 in
/-- Engine 1 (`bfi_kuz_single_level_bound`): single-level Kuznetsov bound for `geomDisp`
with arbitrary coefficients `a, b` and arbitrary `2^v` shift on the right. -/
theorem bfi_kuz_single_level_bound :
    ∃ C_sl : ℝ, 0 < C_sl ∧
      ∀ (r s : ℕ), Odd r → Odd s → r.Coprime s →
      ∀ (ε : ℤ), |ε| = 1 →
      ∀ (v : ℕ) (C M₀ N₀ ξ : ℝ), 1 ≤ C → 1 ≤ M₀ → 1 ≤ N₀ →
      ∀ (S_m S_n : Finset ℕ),
        (∀ m ∈ S_m, M₀ / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M₀) →
        (∀ n ∈ S_n, N₀ / 4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * N₀) →
      ∀ (a b : ℕ → ℂ),
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X₀ : ℝ := 4 * Real.pi * Real.sqrt (M₀ * N_tot) / ((s : ℝ) * C * Real.sqrt (r : ℝ))
        let Z_X : ℝ := max 1 ((4 * Real.pi / X₀) ^ 2)
        ‖∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n * geomDisp r s ε C ξ m (2 ^ v * n)‖ ≤
          C_sl * (1 + |ξ|) ^ 4 * (1 + |Real.log X₀|) * (1 + X₀) ^ 4 *
            Z_X ^ ((1 : ℝ) / 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
            Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            (1 + 4 * M₀ / ((r * s : ℕ) : ℝ)) * (1 + 8 * N₀ / ((r * s : ℕ) : ℝ)) *
            Real.sqrt (coeffSq S_m a) * Real.sqrt (coeffSq S_n b) := by
  obtain ⟨A, hA_nn, hres⟩ := weighted_resolution_bfi
  obtain ⟨C_phi, hCphi1, hCphi⟩ := exists_phiTest_C4_bound
  obtain ⟨C_dl, hCdl_pos, hCdl⟩ := exists_dispLogS_fourier_decay 6
  have hr7c_pos : 0 < r7KernelConstant := lt_of_lt_of_le (by norm_num) r7_kernel_constant
  refine ⟨max 1 (6 * Real.pi * C_dl * r7KernelConstant * C_phi * (A + 1) * bfiDiConst),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r s hr hs hcop ε hε v C M₀ N₀ ξ hC hM₀ hN₀ S_m S_n hSm hSn a b N_tot X₀ Z_X
  have : NeZero (r * s) := ⟨(Nat.mul_pos hr.pos hs.pos).ne'⟩
  obtain ⟨P, hma, ha_le, _ha_nn, ha_c0, ha_dpos, _, _, _, _, _⟩ := hres r s hr hs hcop ε hε
  let _ := P.mΩ
  have hNtot1 : 1 ≤ N_tot := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN₀
  have hX₀_pos : 0 < X₀ := by
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
    have hsp : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs.pos
    unfold X₀; positivity
  have hZ1 : 1 ≤ Z_X := le_max_left _ _
  have hMmax1 : 1 ≤ ⌊4 * M₀⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hNmax1 : 1 ≤ ⌊4 * N₀⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hSm_sub : S_m ⊆ Finset.Icc 1 ⌊4 * M₀⌋₊ := fun m hm => by
    have h := hSm m hm
    refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h.2⟩
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; simp at h; linarith
  have hSn_sub : S_n ⊆ Finset.Icc 1 ⌊4 * N₀⌋₊ := fun n hn => by
    have h := hSn n hn
    refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h.2⟩
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; simp at h; linarith
  have hn_tot_rng (n : ℕ) (hn : n ∈ S_n) :
      N_tot / 4 ≤ ((2 ^ v * n : ℕ) : ℝ) ∧ ((2 ^ v * n : ℕ) : ℝ) ≤ 4 * N_tot := by
    have h := hSn n hn
    have hp : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
    push_cast; unfold N_tot
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.1 hp.le
    · rw [show 4 * ((2 : ℝ) ^ v * N₀) = (2 : ℝ) ^ v * (4 * N₀) by ring]
      exact mul_le_mul_of_nonneg_left h.2 hp.le
  -- Separate `geomDisp` via `bfi_kuz_geom_eq_integral` and pull finite `(m, n)` sums inside `∫ t`.
  have hterm_int (m : ℕ) (hm : m ∈ S_m) (n : ℕ) (hn : n ∈ S_n) :
      Integrable (fun t : ℝ => a m * b n *
        (𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
          geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n))) :=
    (bfi_kuz_geom_integrable (ε := ε) (ξ := ξ) hr.pos hs.pos hC hM₀ hNtot1
      (hSm m hm).1 (hSm m hm).2 (hn_tot_rng n hn).1 (hn_tot_rng n hn).2).const_mul _
  have hint_tot :
      Integrable (fun t : ℝ => ∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n *
        (𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
          geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n))) :=
    integrable_finset_sum_E S_m fun m hm => integrable_finset_sum_E S_n fun n hn => hterm_int m hm n hn
  have hsum_int :
      (∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n * geomDisp r s ε C ξ m (2 ^ v * n)) =
      ∫ t : ℝ, ∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n *
        (𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
          geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n)) := by
    rw [integral_finset_sum_E S_m fun m hm => integrable_finset_sum_E S_n fun n hn => hterm_int m hm n hn]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finset_sum_E S_n fun n hn => hterm_int m hm n hn]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, ← bfi_kuz_geom_eq_integral (ε := ε) (ξ := ξ) hr.pos hs.pos hC hM₀ hNtot1
      (hSm m hm).1 (hSm m hm).2 (hn_tot_rng n hn).1 (hn_tot_rng n hn).2]
  -- Pointwise bound in `t` via `r7_bilinear_geom_band_decomp` + single-level `L²` CS on `P.μd 0`.
  set B_rest : ℝ := ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
    Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
    Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
    (1 + 4 * M₀ / ((r * s : ℕ) : ℝ)) * (1 + 8 * N₀ / ((r * s : ℕ) : ℝ)) *
    Real.sqrt (coeffSq S_m a) * Real.sqrt (coeffSq S_n b)
  set B_core : ℝ := (1 + |ξ|) ^ 4 * (1 + |Real.log X₀|) * (1 + X₀) ^ 4 * Z_X ^ ((1 : ℝ) / 4) * B_rest
  have hBrest_nn : 0 ≤ B_rest := by unfold B_rest; positivity
  have hBcore_nn : 0 ≤ B_core := by
    unfold B_core
    exact mul_nonneg (by positivity) hBrest_nn
  have hpt_t (t : ℝ) :
      ‖∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n *
        (𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
          geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n))‖ ≤
        (6 * C_dl * r7KernelConstant * C_phi * A * bfiDiConst * B_core) * (1 + t ^ 2)⁻¹ := by
    let a_t (m : ℕ) : ℂ := a m * crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀))
    let b_t (n : ℕ) : ℂ := b n * crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot))
    have hcsq_at : coeffSq S_m a_t = coeffSq S_m a := by
      unfold coeffSq a_t; refine Finset.sum_congr rfl fun m _ => by rw [norm_mul, crossCuspExp_norm, mul_one]
    have hcsq_bt : coeffSq S_n b_t = coeffSq S_n b := by
      unfold coeffSq b_t; refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, crossCuspExp_norm, mul_one]
    have hrew :
        (∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n))) =
        𝓕 (dispLogS : ℝ → ℂ) t *
          (∑ m ∈ S_m, ∑ n ∈ S_n, a_t m * b_t n *
            geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [a_t, b_t]; ring
    rw [hrew, norm_mul]
    obtain ⟨hint_d0, hdec⟩ := r7_bilinear_geom_band_decomp P hr hs hA_nn hCphi1 hCphi hma ha_le ha_c0 ha_dpos
      hX₀_pos (t + ξ) hMmax1 hNmax1 hSm_sub hSn_sub a_t b_t v
    rw [hcsq_at, hcsq_bt] at hdec
    -- Bound the `P.μd 0` integral by `Z_X^(1/4)` times the single-level `L²` CS bound!
    obtain ⟨hL0_mem, hL0_bd⟩ := r7_band_packet_sieve_left P 0 hMmax1 hSm_sub a_t
    obtain ⟨hR0_mem, hR0_bd⟩ := r7_band_packet_sieve_right_shift P hr hs 0 hNmax1 hSn_sub (star ∘ b_t) v
    have hcsq_star : coeffSq S_n (star ∘ b_t) = coeffSq S_n b := by
      rw [← hcsq_bt]; unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by simp
    rw [hcsq_at, mul_zero, pow_zero, mul_one] at hL0_bd
    rw [hcsq_star, mul_zero, pow_zero, mul_one] at hR0_bd
    have hL0_sq : Integrable (fun i => ‖packet P.B S_m a_t 0 i‖ ^ 2) (P.μd 0 + P.μc 0) :=
      (memLp_two_iff_integrable_sq_norm hL0_mem.aestronglyMeasurable).mp hL0_mem
    have hR0_sq : Integrable (fun i => ‖packet P.B' S_n (star ∘ b_t) v i‖ ^ 2) (P.μd 0 + P.μc 0) :=
      (memLp_two_iff_integrable_sq_norm hR0_mem.aestronglyMeasurable).mp hR0_mem
    obtain ⟨hcs0_int, hcs0_le⟩ := integral_mul_le_sqrt_mul_sqrt (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      hL0_mem.aestronglyMeasurable.norm hR0_mem.aestronglyMeasurable.norm hL0_sq hR0_sq
    set R0 : ℝ := 2 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
      Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
      Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
      (1 + (⌊4 * M₀⌋₊ : ℝ) / ((r * s : ℕ) : ℝ)) *
      (1 + (2 * (⌊4 * N₀⌋₊ : ℝ)) / ((r * s : ℕ) : ℝ)) *
      Real.sqrt (coeffSq S_m a) * Real.sqrt (coeffSq S_n b)
    have hcs0_R0 : (∫ i, ‖packet P.B S_m a_t 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖ ∂(P.μd 0 + P.μc 0)) ≤ R0 := by
      refine hcs0_le.trans ?_
      have hmul := mul_le_mul (Real.sqrt_le_sqrt hL0_bd) (Real.sqrt_le_sqrt hR0_bd)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hdi := bfiDiConst_pos.le
      have hcsL := coeffSq_nonneg S_m a
      have hcsR := coeffSq_nonneg S_n b
      have hR0_nn' : 0 ≤ R0 := by unfold R0; positivity
      refine hmul.trans_eq ?_
      rw [← Real.sqrt_mul (by positivity)]
      refine (Real.sqrt_eq_iff_eq_sq (by positivity) hR0_nn').mpr ?_
      have h2vsq : (((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4)) ^ 2 = ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      unfold R0
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        h2vsq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt hcsL, Real.sq_sqrt hcsR]
      ring
    have hd0_bound :
        (∫ i, Z_X ^ (P.a i) * (‖packet P.B S_m a_t 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖) ∂P.μd 0) ≤
          Z_X ^ ((1 : ℝ) / 4) * R0 := by
      have hcs0_d := hcs0_int.mono_measure (Measure.le_add_right le_rfl)
      calc (∫ i, Z_X ^ (P.a i) * (‖packet P.B S_m a_t 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖) ∂P.μd 0)
          ≤ ∫ i, Z_X ^ ((1 : ℝ) / 4) * (‖packet P.B S_m a_t 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖) ∂P.μd 0 :=
            integral_mono hint_d0 (hcs0_d.const_mul _) fun i =>
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hZ1 (ha_le i))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = Z_X ^ ((1 : ℝ) / 4) * (∫ i, ‖packet P.B S_m a_t 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖ ∂P.μd 0) :=
            integral_const_mul _ _
        _ ≤ Z_X ^ ((1 : ℝ) / 4) * (∫ i, ‖packet P.B S_m a_t 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖ ∂(P.μd 0 + P.μc 0)) :=
            mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.le_add_right le_rfl)
              (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hcs0_int) (by positivity)
        _ ≤ Z_X ^ ((1 : ℝ) / 4) * R0 := mul_le_mul_of_nonneg_left hcs0_R0 (by positivity)
    have hZ4_ge1 : (1 : ℝ) ≤ Z_X ^ ((1 : ℝ) / 4) := Real.one_le_rpow hZ1 (by norm_num)
    have hflM : (⌊4 * M₀⌋₊ : ℝ) ≤ 4 * M₀ := Nat.floor_le (by linarith)
    have hflN : 2 * (⌊4 * N₀⌋₊ : ℝ) ≤ 8 * N₀ := by linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 4 * N₀)]
    have hR0_le : R0 ≤ 2 * bfiDiConst * B_rest := by
      have hdi := bfiDiConst_pos.le
      unfold R0 B_rest
      have h1 : 2 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
          Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          (1 + (⌊4 * M₀⌋₊ : ℝ) / ((r * s : ℕ) : ℝ)) *
          (1 + (2 * (⌊4 * N₀⌋₊ : ℝ)) / ((r * s : ℕ) : ℝ)) *
          Real.sqrt (coeffSq S_m a) * Real.sqrt (coeffSq S_n b) ≤
          2 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
          Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          (1 + 4 * M₀ / ((r * s : ℕ) : ℝ)) * (1 + 8 * N₀ / ((r * s : ℕ) : ℝ)) *
          Real.sqrt (coeffSq S_m a) * Real.sqrt (coeffSq S_n b) := by gcongr
      refine h1.trans_eq ?_
      simp only [mul_assoc]
    have hinner :
        ‖∑ m ∈ S_m, ∑ n ∈ S_n, a_t m * b_t n *
            geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n)‖ ≤
          6 * r7KernelConstant * C_phi * A * bfiDiConst * (1 + |t|) ^ 4 * B_core := by
      have htri : (1 + |t + ξ|) ^ 4 ≤ (1 + |t|) ^ 4 * (1 + |ξ|) ^ 4 := by
        have h1 : 1 + |t + ξ| ≤ (1 + |t|) * (1 + |ξ|) := by
          have := abs_add_le t ξ; nlinarith only [this, abs_nonneg t, abs_nonneg ξ]
        exact (pow_le_pow_left₀ (by positivity) h1 4).trans_eq (mul_pow _ _ _)
      have hR0_nn : 0 ≤ R0 := by have := bfiDiConst_pos.le; unfold R0; positivity
      have h2R0 : Z_X ^ ((1 : ℝ) / 4) * R0 + 2 * R0 ≤ 3 * Z_X ^ ((1 : ℝ) / 4) * R0 := by
        nlinarith only [hZ4_ge1, hR0_nn]
      have h2R0_eq : 4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
          Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          (1 + (⌊4 * M₀⌋₊ : ℝ) / ((r * s : ℕ) : ℝ)) *
          (1 + (2 * (⌊4 * N₀⌋₊ : ℝ)) / ((r * s : ℕ) : ℝ)) *
          Real.sqrt (coeffSq S_m a) * Real.sqrt (coeffSq S_n b) = 2 * R0 := by
        unfold R0
        simp only [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
      have harith :
          ∀ (S I R0v Br K0 pt px ptx pl pX pZ bC : ℝ),
            0 ≤ K0 → 0 ≤ pt → 0 ≤ px → 0 ≤ ptx → 0 ≤ pl → 0 ≤ pX → 0 ≤ pZ →
            0 ≤ R0v → 0 ≤ bC →
            S ≤ (K0 * ptx * pl * pX) * I + (K0 * ptx * pl * pX) * (2 * R0v) →
            I ≤ pZ * R0v →
            ptx ≤ pt * px →
            pZ * R0v + 2 * R0v ≤ 3 * pZ * R0v →
            R0v ≤ 2 * bC * Br →
            S ≤ 6 * K0 * bC * pt * (px * pl * pX * pZ * Br) := by
        intro S I R0v Br K0 pt px ptx pl pX pZ bC
          hK0 hpt hpx hptx hpl hpX hpZ hR0v hbC hS hI hptx_le h2r hRr
        have hK_nn' : 0 ≤ K0 * ptx * pl * pX :=
          mul_nonneg (mul_nonneg (mul_nonneg hK0 hptx) hpl) hpX
        have hS1 : S ≤ (K0 * ptx * pl * pX) * (pZ * R0v + 2 * R0v) := by
          have h1 := add_le_add (mul_le_mul_of_nonneg_left hI hK_nn') (le_refl ((K0 * ptx * pl * pX) * (2 * R0v)))
          rw [mul_add]
          exact hS.trans h1
        have hK_le : K0 * ptx * pl * pX ≤ K0 * (pt * px) * pl * pX :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hptx_le hK0) hpl) hpX
        have hS2 : S ≤ (K0 * (pt * px) * pl * pX) * (3 * pZ * R0v) :=
          hS1.trans (mul_le_mul hK_le h2r
            (add_nonneg (mul_nonneg hpZ hR0v) (mul_nonneg (by norm_num) hR0v))
            (mul_nonneg (mul_nonneg (mul_nonneg hK0 (mul_nonneg hpt hpx)) hpl) hpX))
        have hS3 : S ≤ ((K0 * (pt * px) * pl * pX) * (3 * pZ)) * (2 * bC * Br) := by
          have h2' : (K0 * (pt * px) * pl * pX) * (3 * pZ * R0v) =
              ((K0 * (pt * px) * pl * pX) * (3 * pZ)) * R0v := by ring
          rw [h2'] at hS2
          exact hS2.trans (mul_le_mul_of_nonneg_left hRr
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK0 (mul_nonneg hpt hpx)) hpl) hpX)
              (mul_nonneg (by norm_num) hpZ)))
        exact hS3.trans_eq (by ring)
      rw [h2R0_eq] at hdec
      have hres_inner := harith _ _ R0 B_rest (r7KernelConstant * C_phi * A)
        ((1 + |t|) ^ 4) ((1 + |ξ|) ^ 4) ((1 + |t + ξ|) ^ 4)
        (1 + |Real.log X₀|) ((1 + X₀) ^ 4) (Z_X ^ ((1 : ℝ) / 4)) bfiDiConst
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) hR0_nn bfiDiConst_pos.le hdec hd0_bound htri h2R0 hR0_le
      refine hres_inner.trans_eq ?_
      change 6 * (r7KernelConstant * C_phi * A) * bfiDiConst * (1 + |t|) ^ 4 * B_core =
        6 * r7KernelConstant * C_phi * A * bfiDiConst * (1 + |t|) ^ 4 * B_core
      simp only [mul_assoc]
    have hF_t : ‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (1 + |t|) ^ 4 ≤ C_dl * (1 + t ^ 2)⁻¹ := by
      have h1 := hCdl t
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by have := sq_abs t; nlinarith only [this, abs_nonneg t]
      have hpos6 : (0 : ℝ) < (1 + |t|) ^ 6 := by positivity
      have hpos2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
      calc ‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (1 + |t|) ^ 4
          ≤ (C_dl / (1 + |t|) ^ 6) * (1 + |t|) ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C_dl / (1 + |t|) ^ 2 := by
            rw [show (1 + |t|) ^ 6 = (1 + |t|) ^ 2 * (1 + |t|) ^ 4 by ring]
            field_simp [show (1 + |t|) ^ 2 ≠ 0 by positivity, show (1 + |t|) ^ 4 ≠ 0 by positivity]
        _ ≤ C_dl / (1 + t ^ 2) := div_le_div_of_nonneg_left hCdl_pos.le hpos2 hsq
        _ = C_dl * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
    have hcoef_nn : 0 ≤ 6 * r7KernelConstant * C_phi * A * bfiDiConst * B_core := by
      have hdi := bfiDiConst_pos.le
      exact mul_nonneg (by positivity) hBcore_nn
    refine (mul_le_mul_of_nonneg_left hinner (norm_nonneg _)).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hF_t hcoef_nn).trans_eq ?_)
    · ring
    · ring
  -- Integrate `hpt_t` over `t ∈ ℝ` using `integral_univ_inv_one_add_sq = π`!
  rw [hsum_int]
  calc ‖∫ t : ℝ, ∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n))‖
      ≤ ∫ t : ℝ, ‖∑ m ∈ S_m, ∑ n ∈ S_n, a m * b n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom r s ε (fun w => phiTest (t + ξ) (Real.log (w / X₀))) m (2 ^ v * n))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (6 * C_dl * r7KernelConstant * C_phi * A * bfiDiConst * B_core) * (1 + t ^ 2)⁻¹ :=
        integral_mono hint_tot.norm (integrable_inv_one_add_sq.const_mul _) hpt_t
    _ = (6 * C_dl * r7KernelConstant * C_phi * A * bfiDiConst * B_core) * Real.pi := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ (max 1 (6 * Real.pi * C_dl * r7KernelConstant * C_phi * (A + 1) * bfiDiConst)) * B_core := by
        have h1 : 6 * Real.pi * C_dl * r7KernelConstant * C_phi * A * bfiDiConst ≤
            max 1 (6 * Real.pi * C_dl * r7KernelConstant * C_phi * (A + 1) * bfiDiConst) := by
          refine le_trans ?_ (le_max_right _ _)
          have hdi := bfiDiConst_pos.le
          have hA1 : A ≤ A + 1 := by linarith
          gcongr
        have heq : (6 * C_dl * r7KernelConstant * C_phi * A * bfiDiConst * B_core) * Real.pi =
            (6 * Real.pi * C_dl * r7KernelConstant * C_phi * A * bfiDiConst) * B_core := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right h1 hBcore_nn
    _ = _ := by unfold B_core B_rest; simp only [mul_assoc]
end
end Bfi47

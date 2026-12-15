import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsExcKernel

/-!
# Exceptional Spectral Channel, Prime-Averaging + Watt Sieve, & Master `scsCanonBilin` Bounds (`ScsExcSpectral`)

Exports:
1. `prodCoeff_symm`, `coeffSq_prodCoeff_rpow_le`, `scs_any_weightedSide`, `norm_integral_exc_cs`,
   `scs_di_exc_fallback_Icc`,
2. `scs_exc_channel_no_prime_le` (no-prime-avg exceptional bound via `ScsSingletonWeil` + `ScsDiLargeSieve`),
3. `scs_exc_watt_b1_le`, `scs_exc_watt_b2_le` (2D Watt product large sieve exceptional bounds on Branches 1 & 2),
4. `scs_canon_bilin_prime_split` (exact prime-averaging decomposition of `scsCanonBilin`),
5. Master unified bounds (taking `le_min` of No-Prime-Avg and Prime-Avg+Watt!):
   - `scs_canon_bilin_low_osc_le` (`|ε| = 1`, `0 < X ≤ exp (-8)`),
   - `scs_canon_bilin_high_osc_le` (`ε = -1`, `0 < X ≤ 2 * exp (-8)`, `1 ≤ B_ψ ≤ |lam|`).
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter MeasureTheory Set Real Complex
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Weighted Bfi47Spec.Watt

/-! ### 1. Core Bridges: `prodCoeff` Symmetry & `L²`, `WeightedSide`, Weighted CS, & DI Fallback -/

/-- Symmetry of `prodCoeff 1 Φ W F M` under swapping `(Φ, F) ↔ (W, M)`. -/
theorem prodCoeff_symm {Φ W : ℝ → ℂ} {F M : ℝ} (hF : 1 ≤ F) (hM : 1 ≤ M)
    (hΦ_supp : ∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0)
    (hW_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) (n : ℕ) :
    prodCoeff 1 Φ W F M n = prodCoeff 1 W Φ M F n := by
  by_cases hn0 : n = 0
  · subst hn0
    unfold prodCoeff
    have h1 : ∀ f ∈ Finset.Icc 1 ⌊2 * F⌋₊,
        (if 1 * f ∣ 0 then Φ (f : ℝ) * W (((0 / (1 * f) : ℕ) : ℝ)) else 0) = 0 := fun f _ => by
      split_ifs
      · rw [Nat.zero_div, Nat.cast_zero, hW_supp 0 (fun h => by linarith [h.1]), mul_zero]
      · rfl
    have h2 : ∀ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        (if 1 * m ∣ 0 then W (m : ℝ) * Φ (((0 / (1 * m) : ℕ) : ℝ)) else 0) = 0 := fun m _ => by
      split_ifs
      · rw [Nat.zero_div, Nat.cast_zero, hΦ_supp 0 (fun h => by linarith [h.1]), mul_zero]
      · rfl
    rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  classical
  unfold prodCoeff
  simp only [one_mul]
  let S1 := (Finset.Icc 1 ⌊2 * F⌋₊).filter (fun f => f ∣ n ∧ (f : ℝ) ∈ Set.Icc (F / 2) (2 * F) ∧ ((n / f : ℕ) : ℝ) ∈ Set.Icc (M / 2) (2 * M))
  let S2 := (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun m => m ∣ n ∧ (m : ℝ) ∈ Set.Icc (M / 2) (2 * M) ∧ ((n / m : ℕ) : ℝ) ∈ Set.Icc (F / 2) (2 * F))
  have hl : (∑ f ∈ Finset.Icc 1 ⌊2 * F⌋₊, if f ∣ n then Φ (f : ℝ) * W (((n / f : ℕ) : ℝ)) else 0) =
      ∑ f ∈ S1, Φ (f : ℝ) * W (((n / f : ℕ) : ℝ)) := by
    have hsub1 : S1 ⊆ Finset.Icc 1 ⌊2 * F⌋₊ := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub1]
    · refine Finset.sum_congr rfl fun f hf => ?_
      have hd := (Finset.mem_filter.mp hf).2.1
      rw [ite_eq_left_iff.mpr fun h => (h hd).elim]
    · intro f hf hnot
      split_ifs with hd
      · by_cases h1 : (f : ℝ) ∈ Set.Icc (F / 2) (2 * F)
        · by_cases h2 : ((n / f : ℕ) : ℝ) ∈ Set.Icc (M / 2) (2 * M)
          · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hf, hd, h1, h2⟩))
          · rw [hW_supp _ h2, mul_zero]
        · rw [hΦ_supp _ h1, zero_mul]
      · rfl
  have hr : (∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, if m ∣ n then W (m : ℝ) * Φ (((n / m : ℕ) : ℝ)) else 0) =
      ∑ m ∈ S2, W (m : ℝ) * Φ (((n / m : ℕ) : ℝ)) := by
    have hsub2 : S2 ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub2]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hd := (Finset.mem_filter.mp hm).2.1
      rw [ite_eq_left_iff.mpr fun h => (h hd).elim]
    · intro m hm hnot
      split_ifs with hd
      · by_cases h1 : (m : ℝ) ∈ Set.Icc (M / 2) (2 * M)
        · by_cases h2 : ((n / m : ℕ) : ℝ) ∈ Set.Icc (F / 2) (2 * F)
          · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hd, h1, h2⟩))
          · rw [hΦ_supp _ h2, mul_zero]
        · rw [hW_supp _ h1, zero_mul]
      · rfl
  rw [hl, hr]
  refine Finset.sum_bij (fun f _ => n / f) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfI, hd, h1, h2⟩ := Finset.mem_filter.mp hf
    have hf_pos : 0 < f := (Finset.mem_Icc.mp hfI).1
    have hmul : f * (n / f) = n := Nat.mul_div_cancel' hd
    have hnf_pos : 0 < n / f := by
      by_contra h0; have h0' : n / f = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at hmul; exact hn0 hmul.symm
    have hnf_dvd : n / f ∣ n := ⟨f, by rw [mul_comm]; exact hmul.symm⟩
    have hdiv_inv : n / (n / f) = f := by
      calc n / (n / f) = (f * (n / f)) / (n / f) := by rw [hmul]
        _ = f := Nat.mul_div_cancel f hnf_pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnf_pos, Nat.le_floor h2.2⟩, hnf_dvd, h2, ?_⟩
    rw [hdiv_inv]; exact h1
  · intro f₁ hf₁ f₂ hf₂ heq
    have hd₁ := (Finset.mem_filter.mp hf₁).2.1
    have hd₂ := (Finset.mem_filter.mp hf₂).2.1
    have h1 := Nat.mul_div_cancel' hd₁
    have h2 := Nat.mul_div_cancel' hd₂
    have hpos : 0 < n / f₁ := by
      by_contra h0; have h0' : n / f₁ = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at h1; exact hn0 h1.symm
    have hmul : f₁ * (n / f₁) = f₂ * (n / f₁) := calc
      f₁ * (n / f₁) = n := h1
      _ = f₂ * (n / f₂) := h2.symm
      _ = f₂ * (n / f₁) := by rw [heq]
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · intro m hm
    obtain ⟨hmI, hd, h1, h2⟩ := Finset.mem_filter.mp hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hmI).1
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hd
    have hnm_pos : 0 < n / m := by
      by_contra h0; have h0' : n / m = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at hmul; exact hn0 hmul.symm
    have hnm_dvd : n / m ∣ n := ⟨m, by rw [mul_comm]; exact hmul.symm⟩
    have hdiv_inv : n / (n / m) = m := by
      calc n / (n / m) = (m * (n / m)) / (n / m) := by rw [hmul]
        _ = m := Nat.mul_div_cancel m hnm_pos
    refine ⟨n / m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnm_pos, Nat.le_floor h2.2⟩, hnm_dvd, h2, ?_⟩, hdiv_inv⟩
    rw [hdiv_inv]; exact h1
  · intro f hf
    have hd := (Finset.mem_filter.mp hf).2.1
    have hmul : f * (n / f) = n := Nat.mul_div_cancel' hd
    have hnf_pos : 0 < n / f := by
      by_contra h0; have h0' : n / f = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at hmul; exact hn0 hmul.symm
    have hdiv_inv : n / (n / f) = f := by
      calc n / (n / f) = (f * (n / f)) / (n / f) := by rw [hmul]
        _ = f := Nat.mul_div_cancel f hnf_pos
    rw [hdiv_inv, mul_comm]

/-- Divisor-averaged `L²` bound on `prodCoeff 1 Φ W F M` via `coeffSq_prodCoeff_le` + `nat_divisors_card_le_rpow`. -/
theorem coeffSq_prodCoeff_rpow_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_cs : ℝ, 0 < C_cs ∧
      ∀ {F M KΦ KW : ℝ} {Φ W : ℝ → ℂ},
        1 ≤ F → 1 ≤ M → 0 ≤ KΦ → 0 ≤ KW →
        (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) → (∀ x, ‖Φ x‖ ≤ KΦ) →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) → (∀ x, ‖W x‖ ≤ KW) →
        coeffSq (Finset.Icc 1 ⌊4 * F * M⌋₊) (prodCoeff 1 Φ W F M) ≤
          C_cs * (F * M) ^ δ * KΦ ^ 2 * KW ^ 2 * F * M := by
  obtain ⟨C_τ, hCτ_pos, hτ⟩ := nat_divisors_card_le_rpow hδ
  refine ⟨4 * (C_τ * (4 : ℝ) ^ δ + 1), by positivity, fun {F M KΦ KW Φ W} hF hM hKΦ hKW hΦs hΦb hWs hWb => ?_⟩
  set τ_div : ℕ := ⌈C_τ * (4 * F * M) ^ δ⌉₊
  have hτ_bd : ∀ m : ℕ, 0 < m → m ≤ ⌊4 * F * M⌋₊ → m.divisors.card ≤ τ_div := fun m hm hle => by
    have hm_le : (m : ℝ) ≤ 4 * F * M := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    have h1 : (m.divisors.card : ℝ) ≤ C_τ * (m : ℝ) ^ δ := hτ m hm
    have h2 : C_τ * (m : ℝ) ^ δ ≤ C_τ * (4 * F * M) ^ δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le hδ.le) hCτ_pos.le
    have h3 : (m.divisors.card : ℝ) ≤ (τ_div : ℝ) := (h1.trans h2).trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hcs := coeffSq_prodCoeff_le (d_s := 1) (τ_div := τ_div) le_rfl hF hM hKΦ hKW hΦs hΦb hWs hWb hτ_bd
  simp only [Nat.cast_one, mul_one] at hcs
  have hτ_le : (τ_div : ℝ) ≤ (C_τ * (4 : ℝ) ^ δ + 1) * (F * M) ^ δ := by
    have h1 : (τ_div : ℝ) < C_τ * (4 * F * M) ^ δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hFM1 : 1 ≤ (F * M) ^ δ := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hF hM) hδ.le
    have h4 : (4 * F * M) ^ δ = (4 : ℝ) ^ δ * (F * M) ^ δ := by
      rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    rw [h4] at h1
    nlinarith
  refine hcs.trans ?_
  calc 4 * (τ_div : ℝ) * KΦ ^ 2 * KW ^ 2 * F * M
      ≤ 4 * ((C_τ * (4 : ℝ) ^ δ + 1) * (F * M) ^ δ) * KΦ ^ 2 * KW ^ 2 * F * M := by gcongr
    _ = 4 * (C_τ * (4 : ℝ) ^ δ + 1) * (F * M) ^ δ * KΦ ^ 2 * KW ^ 2 * F * M := by ring

/-- Every `ScsAnyRes r s ε A` satisfies `WeightedSide (r * s) ε (fun j => P.μ_exc j + 0) P.B' P.a`. -/
theorem scs_any_weightedSide {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ} (P : ScsAnyRes r s ε A) :
    let _ := P.mΩ
    WeightedSide (r * s) ε (fun j => P.μ_exc j + 0) P.B' P.a := by
  dsimp only
  let _ : MeasurableSpace P.Ω := P.mΩ
  intro Y hY j S hS c
  simp only [add_zero]
  have hhol_nn : 0 ≤ ∑ k ∈ weightSet j, R15Spec.holCost (r * s) k S (fun n => conj (c n)) :=
    (integral_nonneg fun _ => sq_nonneg _).trans (P.hol_bound_R j hS c).2
  have hord_nn : 0 ≤ R15Spec.ordinaryCost (r * s) ε (2 ^ (2 * j)) S (fun n => conj (c n)) +
      R15Spec.ordinaryCost (r * s) (-ε) (2 ^ (2 * j)) S c :=
    (integral_nonneg fun _ => sq_nonneg _).trans (P.reg_bound_R j hS c).2
  have hexc_nn : 0 ≤ weightedExceptionalCost (r * s) ε Y S (fun n => conj (c n)) :=
    weightedExceptionalCost_nonneg (r * s) ε Y S (fun n => conj (c n))
  rcases eq_or_ne j 0 with rfl | hj
  · obtain ⟨hint, hbd⟩ := P.exc_bound_R hY hS c
    refine ⟨hint, hbd.trans ?_⟩
    unfold weightedPrice; linarith
  · rw [P.exc_zero j (Nat.one_le_iff_ne_zero.mpr hj)]
    refine ⟨integrable_zero_measure, ?_⟩
    rw [integral_zero_measure]; unfold weightedPrice; linarith

/-- Zero-measurability weighted Cauchy–Schwarz on `μ_exc 0`: splits `(Y_L * Y_R) ^ a i` into `Y_L ^ a i` and `Y_R ^ a i`. -/
theorem norm_integral_exc_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K L R : Ω → ℂ} {a : Ω → ℝ} {K_fac Y_L Y_R : ℝ}
    (hK_nn : 0 ≤ K_fac) (hYL : 1 ≤ Y_L) (hYR : 1 ≤ Y_R)
    (hK_ae : ∀ᵐ i ∂μ, ‖K i‖ ≤ K_fac * (Y_L * Y_R) ^ a i)
    (hF_int : Integrable (fun i => K i * (conj (L i) * R i)) μ)
    (hL_int : Integrable (fun i => Y_L ^ (2 * a i) * ‖L i‖ ^ 2) μ)
    (hR_int : Integrable (fun i => Y_R ^ (2 * a i) * ‖R i‖ ^ 2) μ) :
    ‖∫ i, K i * (conj (L i) * R i) ∂μ‖ ≤
      K_fac * Real.sqrt (∫ i, Y_L ^ (2 * a i) * ‖L i‖ ^ 2 ∂μ) *
        Real.sqrt (∫ i, Y_R ^ (2 * a i) * ‖R i‖ ^ 2 ∂μ) := by
  have hYL_pos : 0 < Y_L := by linarith
  have hYR_pos : 0 < Y_R := by linarith
  set IL : ℝ := ∫ i, Y_L ^ (2 * a i) * ‖L i‖ ^ 2 ∂μ
  set IR : ℝ := ∫ i, Y_R ^ (2 * a i) * ‖R i‖ ^ 2 ∂μ
  have hIL_nn : 0 ≤ IL := integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg hYL_pos.le _) (sq_nonneg _)
  have hIR_nn : 0 ≤ IR := integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg hYR_pos.le _) (sq_nonneg _)
  have hscale : ∀ t : ℝ, 0 < t →
      ‖∫ i, K i * (conj (L i) * R i) ∂μ‖ ≤ K_fac * ((t / 2) * IL + (1 / (2 * t)) * IR) := fun t ht => by
    have hpt : ∀ᵐ i ∂μ, ‖K i * (conj (L i) * R i)‖ ≤
        K_fac * ((t / 2) * (Y_L ^ (2 * a i) * ‖L i‖ ^ 2) + (1 / (2 * t)) * (Y_R ^ (2 * a i) * ‖R i‖ ^ 2)) := by
      filter_upwards [hK_ae] with i hKi
      rw [norm_mul, norm_mul, Complex.norm_conj]
      set u : ℝ := Y_L ^ a i * ‖L i‖
      set v : ℝ := Y_R ^ a i * ‖R i‖
      have hu2 : u ^ 2 = Y_L ^ (2 * a i) * ‖L i‖ ^ 2 := by
        dsimp only [u]; rw [mul_pow, ← Real.rpow_natCast (Y_L ^ a i) 2, ← Real.rpow_mul hYL_pos.le]
        congr 2; push_cast; ring
      have hv2 : v ^ 2 = Y_R ^ (2 * a i) * ‖R i‖ ^ 2 := by
        dsimp only [v]; rw [mul_pow, ← Real.rpow_natCast (Y_R ^ a i) 2, ← Real.rpow_mul hYR_pos.le]
        congr 2; push_cast; ring
      have huv : u * v ≤ (t / 2) * u ^ 2 + (1 / (2 * t)) * v ^ 2 := by
        have hsq : 0 ≤ (t * u - v) ^ 2 := sq_nonneg _
        have h1 : 2 * t * (u * v) ≤ t ^ 2 * u ^ 2 + v ^ 2 := by nlinarith
        have h2 : u * v ≤ (t ^ 2 * u ^ 2 + v ^ 2) / (2 * t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        exact h2.trans_eq (by field_simp [ht.ne'])
      have hprod : (Y_L * Y_R) ^ a i * (‖L i‖ * ‖R i‖) = u * v := by
        dsimp only [u, v]; rw [Real.mul_rpow hYL_pos.le hYR_pos.le]; ring
      calc ‖K i‖ * (‖L i‖ * ‖R i‖)
          ≤ (K_fac * (Y_L * Y_R) ^ a i) * (‖L i‖ * ‖R i‖) := mul_le_mul_of_nonneg_right hKi (by positivity)
        _ = K_fac * (u * v) := by rw [mul_assoc, hprod]
        _ ≤ K_fac * ((t / 2) * u ^ 2 + (1 / (2 * t)) * v ^ 2) := mul_le_mul_of_nonneg_left huv hK_nn
        _ = _ := by rw [hu2, hv2]
    have hdom_int : Integrable (fun i => K_fac * ((t / 2) * (Y_L ^ (2 * a i) * ‖L i‖ ^ 2) +
        (1 / (2 * t)) * (Y_R ^ (2 * a i) * ‖R i‖ ^ 2))) μ :=
      ((hL_int.const_mul (t / 2)).add (hR_int.const_mul (1 / (2 * t)))).const_mul K_fac
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hF_int.norm hdom_int hpt).trans_eq ?_
    rw [integral_const_mul, integral_add (hL_int.const_mul _) (hR_int.const_mul _),
      integral_const_mul, integral_const_mul]
  by_cases hIL0 : IL = 0
  · rw [hIL0, Real.sqrt_zero, mul_zero, zero_mul]
    by_contra hgt; push Not at hgt
    have ht_pos : 0 < K_fac * IR + 1 := by positivity
    set t : ℝ := (K_fac * IR + 1) / ‖∫ i, K i * (conj (L i) * R i) ∂μ‖
    have h1 := hscale t (div_pos ht_pos hgt)
    rw [hIL0, mul_zero, zero_add] at h1
    have h2 : K_fac * ((1 / (2 * t)) * IR) ≤ (1 / 2) * ‖∫ i, K i * (conj (L i) * R i) ∂μ‖ := by
      have ht_eq : K_fac * ((1 / (2 * t)) * IR) = (K_fac * IR / (2 * (K_fac * IR + 1))) * ‖∫ i, K i * (conj (L i) * R i) ∂μ‖ := by
        dsimp only [t]; field_simp [hgt.ne', ht_pos.ne']
      rw [ht_eq]
      have hrat : K_fac * IR / (2 * (K_fac * IR + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
    linarith
  · by_cases hIR0 : IR = 0
    · rw [hIR0, Real.sqrt_zero, mul_zero]
      by_contra hgt; push Not at hgt
      have hIL_pos : 0 < IL := lt_of_le_of_ne hIL_nn (Ne.symm hIL0)
      set t : ℝ := ‖∫ i, K i * (conj (L i) * R i) ∂μ‖ / (2 * (K_fac * IL + 1))
      have h1 := hscale t (div_pos hgt (by positivity))
      rw [hIR0, mul_zero, add_zero] at h1
      have h2 : K_fac * ((t / 2) * IL) ≤ (1 / 2) * ‖∫ i, K i * (conj (L i) * R i) ∂μ‖ := by
        have ht_eq : K_fac * ((t / 2) * IL) = (K_fac * IL / (4 * (K_fac * IL + 1))) * ‖∫ i, K i * (conj (L i) * R i) ∂μ‖ := by
          dsimp only [t]; field_simp [(show (0 : ℝ) < K_fac * IL + 1 by positivity).ne']; ring
        rw [ht_eq]
        have hrat : K_fac * IL / (4 * (K_fac * IL + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_nonneg hK_nn hIL_nn]
        exact mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
      linarith
    · have hIL_pos : 0 < IL := lt_of_le_of_ne hIL_nn (Ne.symm hIL0)
      have hIR_pos : 0 < IR := lt_of_le_of_ne hIR_nn (Ne.symm hIR0)
      have h1 := hscale (Real.sqrt (IR / IL)) (Real.sqrt_pos.mpr (div_pos hIR_pos hIL_pos))
      refine h1.trans_eq ?_
      rw [Real.sqrt_div hIR_pos.le]
      have hsL : Real.sqrt IL ≠ 0 := (Real.sqrt_pos.mpr hIL_pos).ne'
      have hsR : Real.sqrt IR ≠ 0 := (Real.sqrt_pos.mpr hIR_pos).ne'
      field_simp [hsL, hsR]
      rw [Real.sq_sqrt hIL_pos.le, Real.sq_sqrt hIR_pos.le]; ring

private theorem scs_int_sum_R {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun i => ∑ k ∈ s, f k i) μ ∧
    (∫ i, (∑ k ∈ s, f k i) ∂μ) = ∑ k ∈ s, ∫ i, f k i ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, heq2⟩ := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have hrew : (fun i => ∑ k ∈ insert a s, f k i) = fun i => f a i + ∑ k ∈ s, f k i :=
      funext fun i => Finset.sum_insert ha
    rw [hrew]
    exact ⟨h1.add h2, by rw [integral_add h1 h2, heq2, Finset.sum_insert ha]⟩

/-- Full-interval `[1, N]` dyadic exceptional fallback bound on `P.μ_exc 0` at `Y = 1`. -/
theorem scs_di_exc_fallback_Icc :
    ∃ C_di_e : ℝ, 0 < C_di_e ∧
      ∀ {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ} (P : ScsAnyRes r s ε A),
        ε ≠ 0 → ∀ (N : ℕ), 1 ≤ N → ∀ c : ℕ → ℂ,
          let _ := P.mΩ
          (∫ i, (1 : ℝ) ^ (2 * P.a i) * ‖packet P.B' (Finset.Icc 1 N) c 0 i‖ ^ 2 ∂P.μ_exc 0) ≤
            C_di_e * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) c := by
  obtain ⟨C_e, hCe_pos, hCe⟩ := scs_di_exceptional_fallback_any_le
  refine ⟨C_e, hCe_pos, fun {r s} _ {ε A} P hε N hN c => ?_⟩
  let _ : MeasurableSpace P.Ω := P.mΩ
  set L : ℕ := Nat.log 2 N + 1
  have hS_pos : ∀ n ∈ Finset.Icc 1 N, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hpk_eq : ∀ i : P.Ω, packet P.B' (Finset.Icc 1 N) c 0 i =
      ∑ k ∈ Finset.range L, packet P.B' (scsDyadBlock N k) c 0 i := fun i => by
    unfold BilateralLocal.packet
    rw [← Finset.sum_biUnion (scsDyadBlock_pairwiseDisjoint N), scsDyadBlock_biUnion N]
  have hpt : ∀ i : P.Ω, (1 : ℝ) ^ (2 * P.a i) * ‖packet P.B' (Finset.Icc 1 N) c 0 i‖ ^ 2 ≤
      (L : ℝ) * ∑ k ∈ Finset.range L, (1 : ℝ) ^ (2 * P.a i) * ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 := fun i => by
    simp only [Real.one_rpow, one_mul]
    rw [hpk_eq i]
    have htri := norm_sum_le (Finset.range L) (fun k => packet P.B' (scsDyadBlock N k) c 0 i)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range L) (f := fun k => ‖packet P.B' (scsDyadBlock N k) c 0 i‖)
    rw [Finset.card_range] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hint_k : ∀ k ∈ Finset.range L,
      Integrable (fun i => (1 : ℝ) ^ (2 * P.a i) * ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2) (P.μ_exc 0) := fun k _ =>
    (P.exc_bound_R le_rfl (fun n hn => hS_pos n (Finset.mem_filter.mp hn).1) c).1
  have hint_sum : Integrable (fun i => ∑ k ∈ Finset.range L,
      (1 : ℝ) ^ (2 * P.a i) * ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2) (P.μ_exc 0) :=
    (scs_int_sum_R (Finset.range L) hint_k).1
  have hint_lhs : Integrable (fun i => (1 : ℝ) ^ (2 * P.a i) * ‖packet P.B' (Finset.Icc 1 N) c 0 i‖ ^ 2) (P.μ_exc 0) :=
    (P.exc_bound_R le_rfl hS_pos c).1
  refine (integral_mono hint_lhs (hint_sum.const_mul (L : ℝ)) hpt).trans ?_
  rw [integral_const_mul, (scs_int_sum_R (Finset.range L) hint_k).2]
  have hper_k : ∀ k ∈ Finset.range L,
      (∫ i, (1 : ℝ) ^ (2 * P.a i) * ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 ∂P.μ_exc 0) ≤
        C_e * (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (scsDyadBlock N k) c := fun k hk => by
    have hk_le : k ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k_le : (2 ^ k : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk_le).trans (Nat.pow_log_le_self 2 (by omega))
    have h1 := hCe P hε 1 le_rfl (2 ^ k) (Nat.one_le_pow k 2 (by norm_num)) (scsDyadBlock_subset_Icc N k) c
    have hcs_nn : 0 ≤ coeffSq (scsDyadBlock N k) c := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hN_pos : (0 : ℝ) < ((r * s : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos (r * s))
    have hdiv : 1 * ((2 ^ k : ℕ) : ℝ) / ((r * s : ℕ) : ℝ) ≤ (N : ℝ) / ((r * s : ℕ) : ℝ) := by
      rw [one_mul]; exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2k_le) hN_pos.le
    exact h1.trans (by gcongr)
  calc (L : ℝ) * ∑ k ∈ Finset.range L, ∫ i, (1 : ℝ) ^ (2 * P.a i) * ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 ∂P.μ_exc 0
      ≤ (L : ℝ) * ∑ k ∈ Finset.range L, (C_e * (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (scsDyadBlock N k) c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_k) (Nat.cast_nonneg L)
    _ = C_e * (L : ℝ) * (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * (∑ k ∈ Finset.range L, coeffSq (scsDyadBlock N k) c) := by
        rw [← Finset.mul_sum]; ring
    _ = C_e * (L : ℝ) * (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) c := by
        congr 1; exact sum_coeffSq_scsDyadBlock N c

/-! ### 2. Exceptional Channel Bounds (No-Prime-Avg AND 2D Watt on Branches 1 & 2) -/

/-- No-Prime-Avg exceptional channel bound (`Y_L = Y_tot, Y_R = 1`) via `ScsSingletonWeil` + `scs_di_exc_fallback_Icc`. -/
theorem scs_exc_channel_no_prime_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_np : ℝ, 0 < C_np ∧
      ∀ {A_set : Finset ℕ} {m₀ s_cusp h₁ N A_lo : ℕ} {ε : ℤ} {X M_wa K_fac A_res : ℝ}
        {φ : ℝ → ℂ} {W_a cR : ℕ → ℂ},
        |ε| = 1 → (hm₀ : 0 < m₀) → (hs : 0 < s_cusp) → 0 < h₁ → 1 ≤ N → (hAlo : 1 ≤ A_lo) →
        0 < X → 0 ≤ M_wa → 0 ≤ K_fac →
        (hAlo_a : ∀ a ∈ A_set, A_lo ≤ a) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 →
        ∀ (P : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a ha; omega) hm₀.ne') hs.ne'⟩
          ScsAnyRes (a * m₀) s_cusp ε A_res),
        (∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a ha; omega) hm₀.ne') hs.ne'⟩
          let Pa := P a ha
          let _ := Pa.mΩ
          ∀ᵐ i ∂Pa.μ_exc 0, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤
            K_fac * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i) →
        ‖∑ a ∈ A_set.attach,
          haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
          let Pa := P a.1 a.2
          let _ := Pa.mΩ
          W_a a.1 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_exc 0‖ ≤
          C_np * M_wa * K_fac * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            Real.sqrt ((A_set.card : ℝ) + (max 1 ((4 * Real.pi / X) ^ 2) * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
            Real.sqrt ((A_set.card : ℝ) * (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by
  obtain ⟨C_exc, hCexc_pos, hexcL⟩ := sum_weightedExceptionalCost_singleton_le hδ
  obtain ⟨C_di_e, hCdie_pos, hdiR⟩ := scs_di_exc_fallback_Icc
  refine ⟨Real.sqrt C_exc * Real.sqrt C_di_e, by positivity, ?_⟩
  intro A_set m₀ s_cusp h₁ N A_lo ε X M_wa K_fac A_res φ W_a cR
    hε hm₀ hs hh₁ hN hAlo hX hMwa hKfac hAlo_a hWa hφ hsupp P hK_ae
  set Y_tot : ℝ := max 1 ((4 * Real.pi / X) ^ 2)
  have hYtot_ge1 : 1 ≤ Y_tot := le_max_left _ _
  have hSL : ∀ m ∈ ({h₁} : Finset ℕ), 0 < m := fun m hm => by rw [Finset.mem_singleton.mp hm]; exact hh₁
  have hSR : ∀ n ∈ Finset.Icc 1 N, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hε_ne : ε ≠ 0 := by intro h0; rw [h0, abs_zero] at hε; norm_num at hε
  let IL : {a // a ∈ A_set} → ℝ := fun a =>
    haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ := Pa.mΩ
    ∫ i, Y_tot ^ (2 * Pa.a i) * ‖packet Pa.B {h₁} (fun _ => 1) 0 i‖ ^ 2 ∂Pa.μ_exc 0
  let IR : {a // a ∈ A_set} → ℝ := fun a =>
    haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ := Pa.mΩ
    ∫ i, (1 : ℝ) ^ (2 * Pa.a i) * ‖packet Pa.B' (Finset.Icc 1 N) cR 0 i‖ ^ 2 ∂Pa.μ_exc 0
  have hIL_nn : ∀ a, 0 ≤ IL a := fun a => by
    dsimp only [IL]
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2; let _ := Pa.mΩ
    exact integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have hIR_nn : ∀ a, 0 ≤ IR a := fun a => by
    dsimp only [IR]
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2; let _ := Pa.mΩ
    exact integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg zero_le_one _) (sq_nonneg _)
  have hstep1 : ‖∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        W_a a.1 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_exc 0‖ ≤
      M_wa * K_fac * ∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ : MeasurableSpace Pa.Ω := Pa.mΩ
    have hint_tot := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
    have hle_m : Pa.μ_exc 0 ≤ Measure.sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) :=
      (Measure.le_add_left le_rfl).trans (Measure.le_sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) 0)
    have hK_a : ∀ᵐ i ∂Pa.μ_exc 0, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤ K_fac * (Y_tot * 1) ^ Pa.a i := by
      simpa only [mul_one] using hK_ae a.1 a.2
    have hcs := norm_integral_exc_cs hKfac hYtot_ge1 le_rfl hK_a (hint_tot.mono_measure hle_m)
      (Pa.exc_bound_L hYtot_ge1 hSL (fun _ => 1)).1 (Pa.exc_bound_R le_rfl hSR cR).1
    rw [norm_mul]
    calc ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_exc 0‖
        ≤ M_wa * (K_fac * Real.sqrt (IL a) * Real.sqrt (IR a)) := mul_le_mul (hWa a.1 a.2) hcs (norm_nonneg _) hMwa
      _ = M_wa * K_fac * (Real.sqrt (IL a) * Real.sqrt (IR a)) := by ring
  have hfin_cs : (∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a)) ≤
      Real.sqrt (∑ a ∈ A_set.attach, IL a) * Real.sqrt (∑ a ∈ A_set.attach, IR a) := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq A_set.attach (fun a => Real.sqrt (IL a)) (fun a => Real.sqrt (IR a))
    simp only [Real.sq_sqrt (hIL_nn _), Real.sq_sqrt (hIR_nn _)] at hsq
    calc (∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a)) *
          (∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a))
        = (∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a)) ^ 2 := (sq _).symm
      _ ≤ (∑ a ∈ A_set.attach, IL a) * (∑ a ∈ A_set.attach, IR a) := hsq
      _ = (Real.sqrt (∑ a ∈ A_set.attach, IL a) * Real.sqrt (∑ a ∈ A_set.attach, IR a)) *
          (Real.sqrt (∑ a ∈ A_set.attach, IL a) * Real.sqrt (∑ a ∈ A_set.attach, IR a)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (Finset.sum_nonneg fun a _ => hIL_nn a),
          Real.mul_self_sqrt (Finset.sum_nonneg fun a _ => hIR_nn a)]
  have hsum_IL : (∑ a ∈ A_set.attach, IL a) ≤ C_exc * ((A_set.card : ℝ) + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
    have hper : ∀ a ∈ A_set.attach, IL a ≤ weightedExceptionalCost (a.1 * (m₀ * s_cusp)) 1 Y_tot {h₁} (fun _ => 1) := fun a _ => by
      dsimp only [IL]
      have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      have h1 := (Pa.exc_bound_L hYtot_ge1 hSL (fun _ => 1)).2
      simp only [map_one] at h1
      exact h1.trans_eq (by rw [mul_assoc])
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_attach A_set (fun a => weightedExceptionalCost (a * (m₀ * s_cusp)) 1 Y_tot {h₁} (fun _ => 1))]
    exact hexcL Y_tot hYtot_ge1 (m₀ * s_cusp) h₁ (Nat.mul_pos hm₀ hs) hh₁ 1 (by norm_num) A_set
      (fun a ha => by have := hAlo_a a ha; omega)
  have hsum_IR : (∑ a ∈ A_set.attach, IR a) ≤
      C_di_e * ((Nat.log 2 N + 1 : ℕ) : ℝ) *
        ((A_set.card : ℝ) * (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by
    have hlev_pos : (0 : ℝ) < ((A_lo * m₀ * s_cusp : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) hm₀) hs
    have hcs_nn : 0 ≤ coeffSq (Finset.Icc 1 N) cR := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hper : ∀ a ∈ A_set.attach, IR a ≤
        C_di_e * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR := fun a _ => by
      dsimp only [IR]
      have ha_lo := hAlo_a a.1 a.2
      have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      have h1 := hdiR Pa hε_ne N hN cR
      have hlev_le : ((A_lo * m₀ * s_cusp : ℕ) : ℝ) ≤ ((a.1 * m₀ * s_cusp : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right s_cusp (Nat.mul_le_mul_right m₀ ha_lo)
      have hdiv : (N : ℝ) / ((a.1 * m₀ * s_cusp : ℕ) : ℝ) ≤ (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) hlev_pos hlev_le
      exact h1.trans (by gcongr)
    calc (∑ a ∈ A_set.attach, IR a) ≤ ∑ _a ∈ A_set.attach,
            (C_di_e * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) :=
          Finset.sum_le_sum hper
      _ = _ := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
  have hsqL : Real.sqrt (∑ a ∈ A_set.attach, IL a) ≤
      Real.sqrt C_exc * Real.sqrt ((A_set.card : ℝ) + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
    refine (Real.sqrt_le_sqrt hsum_IL).trans_eq ?_
    rw [Real.sqrt_mul hCexc_pos.le]
  have hsqR : Real.sqrt (∑ a ∈ A_set.attach, IR a) ≤
      Real.sqrt C_di_e * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
        Real.sqrt ((A_set.card : ℝ) * (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by
    refine (Real.sqrt_le_sqrt hsum_IR).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCdie_pos.le]
  refine hstep1.trans ?_
  calc M_wa * K_fac * ∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a)
      ≤ M_wa * K_fac * (Real.sqrt (∑ a ∈ A_set.attach, IL a) * Real.sqrt (∑ a ∈ A_set.attach, IR a)) :=
        mul_le_mul_of_nonneg_left hfin_cs (by positivity)
    _ ≤ M_wa * K_fac * ((Real.sqrt C_exc * Real.sqrt ((A_set.card : ℝ) + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
          (Real.sqrt C_di_e * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            Real.sqrt ((A_set.card : ℝ) * (1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR))) := by
        gcongr
    _ = _ := by ring

private structure ScsSidePack where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μd : ℕ → @Measure Ω mΩ
  B : Ω → ℕ → ℂ
  a : Ω → ℝ

private def scsSidePackIR (Y_R : ℝ) (S_R : Finset ℕ) (cR : ℕ → ℂ) (pk : ScsSidePack) : ℝ :=
  let _ := pk.mΩ
  ∫ i, Y_R ^ (2 * pk.a i) * ‖∑ n ∈ S_R, cR n * pk.B i n‖ ^ 2 ∂(pk.μd 0)

set_option maxHeartbeats 800000 in
/-- 2D Watt exceptional channel bound for **Branch 1** (`r = a * (p * m₀), s = 1, h_L = p * h₁`)
and **Branch 2** (`r = a * m₀, s = p, h_L = h₁`) unified via `isB1 : Bool`! -/
theorem scs_exc_watt_2d_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_w2 : ℝ, 0 < C_w2 ∧
      ∀ {A_set P_set : Finset ℕ} {m₀ h₁ A_lo P₀ : ℕ} {ε : ℤ} {X M_w K_fac F M KΦ KW A_res : ℝ}
        {Φ W φ : ℝ → ℂ} {W_ap : ℕ → ℕ → ℂ} (isB1 : Bool),
        |ε| = 1 → (hm₀ : 0 < m₀) → 0 < h₁ → (hAlo : 1 ≤ A_lo) → (hP₀ : 2 ≤ P₀) →
        0 < X → 0 ≤ M_w → 0 ≤ K_fac → 1 ≤ F → 1 ≤ M → 0 ≤ KΦ → 0 ≤ KW →
        (hA_rng : ∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ 2 * A_lo) →
        (hP_rng : ∀ p ∈ P_set, P₀ ≤ p ∧ p ≤ 2 * P₀) →
        (∀ a ∈ A_set, ∀ p ∈ P_set, ‖W_ap a p‖ ≤ M_w) →
        let Q_lev : ℝ := ((A_lo * m₀ : ℕ) : ℝ) * (P₀ : ℝ)
        4 * F ≤ Q_lev → F * M ≤ Q_lev → F ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 →
        let AP := (A_set ×ˢ P_set).filter (fun ap => (ap.1 * m₀).Coprime ap.2)
        ∀ (P_res : ∀ (ap : ℕ × ℕ) (hap : ap ∈ AP),
          let r_ap := if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀
          let s_ap := if isB1 then 1 else ap.2
          haveI : NeZero (r_ap * s_ap) := ⟨by
            have ha := (hA_rng ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1).1
            have hp := (hP_rng ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2).1
            dsimp only [r_ap, s_ap]
            cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hm₀.ne') (by omega)
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) hm₀.ne')) one_ne_zero⟩
          ScsAnyRes r_ap s_ap ε A_res),
        (∀ (ap : ℕ × ℕ) (hap : ap ∈ AP),
          let r_ap := if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀
          let s_ap := if isB1 then 1 else ap.2
          haveI : NeZero (r_ap * s_ap) := ⟨by
            have ha := (hA_rng ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1).1
            have hp := (hP_rng ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2).1
            dsimp only [r_ap, s_ap]
            cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hm₀.ne') (by omega)
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) hm₀.ne')) one_ne_zero⟩
          let Pa := P_res ap hap
          let _ := Pa.mΩ
          ∀ᵐ i ∂Pa.μ_exc 0, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤
            K_fac * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i) →
        let Y_tot : ℝ := max 1 ((4 * Real.pi / X) ^ 2)
        let Y_R : ℝ := min Y_tot (Q_lev / F)
        let Y_L : ℝ := Y_tot / Y_R
        let h_eff : ℝ := if isB1 then (2 * (P₀ : ℝ)) * (h₁ : ℝ) else (h₁ : ℝ)
        ‖∑ ap ∈ AP.attach,
          let r_ap := if isB1 then ap.1.1 * (ap.1.2 * m₀) else ap.1.1 * m₀
          let s_ap := if isB1 then 1 else ap.1.2
          let h_ap := if isB1 then ap.1.2 * h₁ else h₁
          haveI : NeZero (r_ap * s_ap) := ⟨by
            have ha := (hA_rng ap.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp ap.2).1).1).1
            have hp := (hP_rng ap.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp ap.2).1).2).1
            dsimp only [r_ap, s_ap]
            cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hm₀.ne') (by omega)
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) hm₀.ne')) one_ne_zero⟩
          let Pa := P_res ap.1 ap.2
          let _ := Pa.mΩ
          W_ap ap.1.1 ap.1.2 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) *
              packet Pa.B' (Finset.Icc 1 ⌊4 * F * M⌋₊) (prodCoeff 1 Φ W F M) 0 i) ∂Pa.μ_exc 0‖ ≤
          C_w2 * M_w * K_fac * KΦ * KW * Q_lev ^ (2 * δ) *
            Real.sqrt ((P_set.card : ℝ) * ((A_set.card : ℝ) + (Y_L * h_eff) ^ (1 / 2 + δ))) *
            Real.sqrt (Q_lev * F * M) := by
  obtain ⟨C_exc, hCexc_pos, hexcL⟩ := sum_weightedExceptionalCost_singleton_le hδ
  obtain ⟨C_w, hCw_pos, hwatt⟩ := watt_prod_sieve_discrete_gen hδ
  refine ⟨Real.sqrt C_exc * Real.sqrt C_w, by positivity, ?_⟩
  intro A_set P_set m₀ h₁ A_lo P₀ ε X M_w K_fac F M KΦ KW A_res Φ W φ W_ap isB1
    hε hm₀ hh₁ hAlo hP₀ hX hMw hKfac hF hM hKΦ hKW hA_rng hP_rng hWap Q_lev h4F hFM hcube
    hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hφ hsupp AP P_res hK_ae Y_tot Y_R Y_L h_eff
  have hYtot_ge1 : 1 ≤ Y_tot := le_max_left _ _
  have hQF_ge4 : 4 ≤ Q_lev / F := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hYR_ge1 : 1 ≤ Y_R := le_min hYtot_ge1 (by linarith)
  have hYR_le : Y_R ≤ Y_tot := min_le_left _ _
  have hFYR_le : 1 * F * Y_R ≤ Q_lev := by
    rw [one_mul]; exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith))
  have hYL_ge1 : 1 ≤ Y_L := (one_le_div (by linarith)).mpr hYR_le
  have hYLR_eq : Y_L * Y_R = Y_tot := div_mul_cancel₀ _ (by linarith)
  set S_R : Finset ℕ := Finset.Icc 1 ⌊4 * F * M⌋₊
  set cR : ℕ → ℂ := prodCoeff 1 Φ W F M
  have hSR : ∀ n ∈ S_R, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hnz : ∀ ap ∈ AP,
      NeZero ((if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀) * (if isB1 then 1 else ap.2)) := fun ap hap =>
    ⟨by
      have ha := (hA_rng ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1).1
      have hp := (hP_rng ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2).1
      cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hm₀.ne') (by omega)
      · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) hm₀.ne')) one_ne_zero⟩
  let IL : {ap // ap ∈ AP} → ℝ := fun ap =>
    haveI := hnz ap.1 ap.2
    let Pa := P_res ap.1 ap.2
    let _ := Pa.mΩ
    let h_ap := if isB1 then ap.1.2 * h₁ else h₁
    ∫ i, Y_L ^ (2 * Pa.a i) * ‖packet Pa.B {h_ap} (fun _ => 1) 0 i‖ ^ 2 ∂Pa.μ_exc 0
  let IR : {ap // ap ∈ AP} → ℝ := fun ap =>
    haveI := hnz ap.1 ap.2
    let Pa := P_res ap.1 ap.2
    let _ := Pa.mΩ
    ∫ i, Y_R ^ (2 * Pa.a i) * ‖packet Pa.B' S_R cR 0 i‖ ^ 2 ∂Pa.μ_exc 0
  have hIL_nn : ∀ ap, 0 ≤ IL ap := fun ap => by
    dsimp only [IL]
    have := hnz ap.1 ap.2
    let Pa := P_res ap.1 ap.2; let _ := Pa.mΩ
    exact integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have hIR_nn : ∀ ap, 0 ≤ IR ap := fun ap => by
    dsimp only [IR]
    have := hnz ap.1 ap.2
    let Pa := P_res ap.1 ap.2; let _ := Pa.mΩ
    exact integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have hstep1 : ‖∑ ap ∈ AP.attach,
        haveI := hnz ap.1 ap.2
        let Pa := P_res ap.1 ap.2
        let _ := Pa.mΩ
        let h_ap := if isB1 then ap.1.2 * h₁ else h₁
        W_ap ap.1.1 ap.1.2 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_exc 0‖ ≤
      M_w * K_fac * ∑ ap ∈ AP.attach, Real.sqrt (IL ap) * Real.sqrt (IR ap) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ap _ => ?_
    have := hnz ap.1 ap.2
    let Pa := P_res ap.1 ap.2
    let _ : MeasurableSpace Pa.Ω := Pa.mΩ
    have ha_mem : ap.1.1 ∈ A_set := (Finset.mem_product.mp (Finset.mem_filter.mp ap.2).1).1
    have hp_mem : ap.1.2 ∈ P_set := (Finset.mem_product.mp (Finset.mem_filter.mp ap.2).1).2
    have hp_pos : 0 < ap.1.2 := by have := (hP_rng ap.1.2 hp_mem).1; omega
    set h_ap : ℕ := if isB1 then ap.1.2 * h₁ else h₁
    have hSL : ∀ m ∈ ({h_ap} : Finset ℕ), 0 < m := fun m hm => by
      rw [Finset.mem_singleton.mp hm]; dsimp only [h_ap]; split_ifs
      · exact Nat.mul_pos hp_pos hh₁
      · exact hh₁
    have hint_tot := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
    have hle_m : Pa.μ_exc 0 ≤ Measure.sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) :=
      (Measure.le_add_left le_rfl).trans (Measure.le_sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) 0)
    have hK_a : ∀ᵐ i ∂Pa.μ_exc 0, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤ K_fac * (Y_L * Y_R) ^ Pa.a i := by
      rw [hYLR_eq]; exact hK_ae ap.1 ap.2
    have hcs := norm_integral_exc_cs hKfac hYL_ge1 hYR_ge1 hK_a (hint_tot.mono_measure hle_m)
      (Pa.exc_bound_L hYL_ge1 hSL (fun _ => 1)).1 (Pa.exc_bound_R hYR_ge1 hSR cR).1
    rw [norm_mul]
    calc ‖W_ap ap.1.1 ap.1.2‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_exc 0‖
        ≤ M_w * (K_fac * Real.sqrt (IL ap) * Real.sqrt (IR ap)) :=
          mul_le_mul (hWap ap.1.1 ha_mem ap.1.2 hp_mem) hcs (norm_nonneg _) hMw
      _ = M_w * K_fac * (Real.sqrt (IL ap) * Real.sqrt (IR ap)) := by ring
  have hfin_cs : (∑ ap ∈ AP.attach, Real.sqrt (IL ap) * Real.sqrt (IR ap)) ≤
      Real.sqrt (∑ ap ∈ AP.attach, IL ap) * Real.sqrt (∑ ap ∈ AP.attach, IR ap) := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq AP.attach (fun ap => Real.sqrt (IL ap)) (fun ap => Real.sqrt (IR ap))
    simp only [Real.sq_sqrt (hIL_nn _), Real.sq_sqrt (hIR_nn _)] at hsq
    calc (∑ ap ∈ AP.attach, Real.sqrt (IL ap) * Real.sqrt (IR ap)) *
          (∑ ap ∈ AP.attach, Real.sqrt (IL ap) * Real.sqrt (IR ap))
        = (∑ ap ∈ AP.attach, Real.sqrt (IL ap) * Real.sqrt (IR ap)) ^ 2 := (sq _).symm
      _ ≤ (∑ ap ∈ AP.attach, IL ap) * (∑ ap ∈ AP.attach, IR ap) := hsq
      _ = (Real.sqrt (∑ ap ∈ AP.attach, IL ap) * Real.sqrt (∑ ap ∈ AP.attach, IR ap)) *
          (Real.sqrt (∑ ap ∈ AP.attach, IL ap) * Real.sqrt (∑ ap ∈ AP.attach, IR ap)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (Finset.sum_nonneg fun ap _ => hIL_nn ap),
          Real.mul_self_sqrt (Finset.sum_nonneg fun ap _ => hIR_nn ap)]
  -- Bound `∑ IL ap` by summing over `p ∈ P_set` first, then applying `sum_weightedExceptionalCost_singleton_le` in `a`!
  have hsum_IL : (∑ ap ∈ AP.attach, IL ap) ≤
      C_exc * ((P_set.card : ℝ) * ((A_set.card : ℝ) + (Y_L * h_eff) ^ (1 / 2 + δ))) := by
    have hper : ∀ ap ∈ AP.attach, IL ap ≤
        weightedExceptionalCost (ap.1.1 * (m₀ * ap.1.2)) 1 Y_L {if isB1 then ap.1.2 * h₁ else h₁} (fun _ => 1) := fun ap _ => by
      dsimp only [IL]
      have := hnz ap.1 ap.2
      let Pa := P_res ap.1 ap.2
      have hp_pos : 0 < ap.1.2 := by have := (hP_rng ap.1.2 (Finset.mem_product.mp (Finset.mem_filter.mp ap.2).1).2).1; omega
      have hSL : ∀ m ∈ ({if isB1 then ap.1.2 * h₁ else h₁} : Finset ℕ), 0 < m := fun m hm => by
        rw [Finset.mem_singleton.mp hm]; split_ifs
        · exact Nat.mul_pos hp_pos hh₁
        · exact hh₁
      have h1 := (Pa.exc_bound_L hYL_ge1 hSL (fun _ => 1)).2
      simp only [map_one] at h1
      have hlev : (if isB1 then ap.1.1 * (ap.1.2 * m₀) else ap.1.1 * m₀) * (if isB1 then 1 else ap.1.2) =
          ap.1.1 * (m₀ * ap.1.2) := by cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
      exact h1.trans_eq (by rw [hlev])
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_attach AP (fun ap => weightedExceptionalCost (ap.1 * (m₀ * ap.2)) 1 Y_L {if isB1 then ap.2 * h₁ else h₁} (fun _ => 1))]
    have hsub : AP ⊆ A_set ×ˢ P_set := Finset.filter_subset _ _
    have hnn : ∀ ap ∈ A_set ×ˢ P_set, 0 ≤ weightedExceptionalCost (ap.1 * (m₀ * ap.2)) 1 Y_L {if isB1 then ap.2 * h₁ else h₁} (fun _ => 1) := fun _ _ => by
      unfold weightedExceptionalCost R15Spec.cost
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ap hap _ => hnn ap hap).trans ?_
    rw [Finset.sum_product_right]
    have hper_p : ∀ p ∈ P_set,
        (∑ a ∈ A_set, weightedExceptionalCost (a * (m₀ * p)) 1 Y_L {if isB1 then p * h₁ else h₁} (fun _ => 1)) ≤
          C_exc * ((A_set.card : ℝ) + (Y_L * h_eff) ^ (1 / 2 + δ)) := fun p hp => by
      have hp_lo := (hP_rng p hp).1
      have hp_hi := (hP_rng p hp).2
      have hp_pos : 0 < p := by omega
      have hh_pos : 0 < (if isB1 then p * h₁ else h₁) := by
        split_ifs
        · exact Nat.mul_pos hp_pos hh₁
        · exact hh₁
      have h1 := hexcL Y_L hYL_ge1 (m₀ * p) (if isB1 then p * h₁ else h₁) (Nat.mul_pos hm₀ hp_pos) hh_pos 1 (by norm_num)
        A_set (fun a ha => by have := (hA_rng a ha).1; omega)
      have hh_le : (((if isB1 then p * h₁ else h₁ : ℕ) : ℝ)) ≤ h_eff := by
        dsimp only [h_eff]; cases isB1
        · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
        · simp only [↓reduceIte, Nat.cast_mul]
          have hp_leR : (p : ℝ) ≤ 2 * (P₀ : ℝ) := by exact_mod_cast hp_hi
          exact mul_le_mul_of_nonneg_right hp_leR (Nat.cast_nonneg h₁)
      have hpow : (Y_L * ((if isB1 then p * h₁ else h₁ : ℕ) : ℝ)) ^ (1 / 2 + δ) ≤ (Y_L * h_eff) ^ (1 / 2 + δ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hh_le (by linarith)) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) hCexc_pos.le)
    calc _ ≤ ∑ _p ∈ P_set, (C_exc * ((A_set.card : ℝ) + (Y_L * h_eff) ^ (1 / 2 + δ))) := Finset.sum_le_sum hper_p
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Bound `∑ IR ap` via `watt_prod_sieve_discrete_gen` on `Qset := AP.image (fun ap => (ap.1 * m₀, ap.2))`!
  have hsum_IR : (∑ ap ∈ AP.attach, IR ap) ≤ C_w * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q_lev * F * M := by
    classical
    let Qset : Finset (ℕ × ℕ) := AP.image (fun ap => (ap.1 * m₀, ap.2))
    have hinj : Set.InjOn (fun ap : ℕ × ℕ => (ap.1 * m₀, ap.2)) (AP : Set (ℕ × ℕ)) := fun x _ y _ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm₀ h1) h2
    have hQset : ∀ q ∈ Qset, A_lo * m₀ ≤ q.1 ∧ q.1 ≤ 2 * (A_lo * m₀) ∧ P₀ ≤ q.2 ∧ q.2 ≤ 2 * P₀ ∧ 1 ∣ q.1 * q.2 := fun q hq => by
      obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp hq
      have ha := hA_rng ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1
      have hp := hP_rng ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2
      refine ⟨Nat.mul_le_mul_right m₀ ha.1, ?_, hp.1, hp.2, one_dvd _⟩
      calc ap.1 * m₀ ≤ (2 * A_lo) * m₀ := Nat.mul_le_mul_right m₀ ha.2
        _ = 2 * (A_lo * m₀) := by ring
    let dec_ap (q : ℕ × ℕ) : Option {ap // ap ∈ AP} :=
      if h : (q.1 / m₀, q.2) ∈ AP ∧ q.1 % m₀ = 0 then some ⟨(q.1 / m₀, q.2), h.1⟩ else none
    let pack (q : ℕ × ℕ) : ScsSidePack := match dec_ap q with
      | some ap =>
          haveI := hnz ap.1 ap.2
          let Pa := P_res ap.1 ap.2
          ⟨Pa.Ω, Pa.mΩ, Pa.μ_exc, Pa.B', Pa.a⟩
      | none => ⟨PUnit, ⊤, fun _ => 0, fun _ _ => 0, fun _ => 0⟩
    let Ωq (q : ℕ × ℕ) : Type := (pack q).Ω
    let mΩq (q : ℕ × ℕ) : MeasurableSpace (Ωq q) := (pack q).mΩ
    let μdq (q : ℕ × ℕ) (j : ℕ) : Measure (Ωq q) := (pack q).μd j
    let μcq (q : ℕ × ℕ) (_j : ℕ) : Measure (Ωq q) := 0
    let Bq (q : ℕ × ℕ) : Ωq q → ℕ → ℂ := (pack q).B
    let aq (q : ℕ × ℕ) : Ωq q → ℝ := (pack q).a
    have hdec_img : ∀ (ap : {x // x ∈ AP}), dec_ap (ap.1.1 * m₀, ap.1.2) = some ap := fun ap => by
      dsimp only [dec_ap]
      have hdiv : ap.1.1 * m₀ / m₀ = ap.1.1 := Nat.mul_div_cancel ap.1.1 hm₀
      have hmod : ap.1.1 * m₀ % m₀ = 0 := Nat.mul_mod_left ap.1.1 m₀
      have hcond : (ap.1.1 * m₀ / m₀, ap.1.2) ∈ AP ∧ ap.1.1 * m₀ % m₀ = 0 := ⟨by rw [hdiv]; exact ap.2, hmod⟩
      rw [dite_eq_left hcond]
      congr 1; exact Subtype.ext (by simp [hdiv])
    have hpack_img : ∀ (ap : {x // x ∈ AP}),
        pack (ap.1.1 * m₀, ap.1.2) =
          (haveI := hnz ap.1 ap.2; let Pa := P_res ap.1 ap.2; ⟨Pa.Ω, Pa.mΩ, Pa.μ_exc, Pa.B', Pa.a⟩) := fun ap => by
      dsimp only [pack]; rw [hdec_img ap]
    have hWside : ∀ q ∈ Qset, WeightedSide (q.1 * q.2) ε (fun j => μdq q j + μcq q j) (Bq q) (aq q) := fun q hq => by
      obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp hq
      have hlev : (if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀) * (if isB1 then 1 else ap.2) =
          (ap.1 * m₀) * ap.2 := by cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
      have := hnz ap hap
      have hws := scs_any_weightedSide (P_res ap hap)
      have hpk := hpack_img ⟨ap, hap⟩
      have hhelper : ∀ (pk : ScsSidePack),
          pk = ⟨(P_res ap hap).Ω, (P_res ap hap).mΩ, (P_res ap hap).μ_exc, (P_res ap hap).B', (P_res ap hap).a⟩ →
          @WeightedSide pk.Ω pk.mΩ ((ap.1 * m₀) * ap.2) ε (fun j => pk.μd j + 0) pk.B pk.a := fun pk hpeq => by
        subst hpeq
        intro Y hY j S hS c
        simpa only [hlev] using hws Y hY j S hS c
      exact hhelper (pack (ap.1 * m₀, ap.2)) hpk
    let _ : ∀ q, MeasurableSpace (Ωq q) := mΩq
    have hw := hwatt (A_lo * m₀) P₀ 1 F M Y_R KΦ KW Φ W ε (Nat.mul_pos hAlo hm₀) (by omega) le_rfl hε
      hF hM (by simpa only [Nat.cast_one, mul_one] using h4F)
      (by simpa only [Nat.cast_one, one_mul] using hFM)
      (by simpa only [Nat.cast_one, one_mul] using hcube)
      hYR_ge1 (by simpa only [Nat.cast_one, one_mul] using hFYR_le)
      hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd Qset hQset Ωq μdq μcq Bq aq hWside
    simp only [Nat.cast_one, mul_one, div_one] at hw
    have hsum_eq : (∑ ap ∈ AP.attach, IR ap) =
        ∑ q ∈ Qset, ∫ i, Y_R ^ (2 * aq q i) * ‖∑ n ∈ S_R, cR n * Bq q i n‖ ^ 2 ∂(μdq q 0) := by
      refine Finset.sum_bij (fun ap _ => (ap.1.1 * m₀, ap.1.2))
        (fun ap _ => Finset.mem_image.mpr ⟨ap.1, ap.2, rfl⟩)
        (fun ap₁ _ ap₂ _ h => Subtype.ext (hinj ap₁.2 ap₂.2 h))
        (fun q hq => by
          obtain ⟨ap, hap, rfl⟩ := Finset.mem_image.mp hq
          exact ⟨⟨ap, hap⟩, Finset.mem_attach _ _, rfl⟩)
        (fun ap _ => ?_)
      have h1 : (∫ i, Y_R ^ (2 * aq (ap.1.1 * m₀, ap.1.2) i) *
          ‖∑ n ∈ S_R, cR n * Bq (ap.1.1 * m₀, ap.1.2) i n‖ ^ 2 ∂(μdq (ap.1.1 * m₀, ap.1.2) 0)) =
          scsSidePackIR Y_R S_R cR (pack (ap.1.1 * m₀, ap.1.2)) := rfl
      rw [h1, hpack_img ap]
      dsimp only [IR, scsSidePackIR]
      have : NeZero ((if isB1 then ap.1.1 * (ap.1.2 * m₀) else ap.1.1 * m₀) * (if isB1 then 1 else ap.1.2)) := hnz ap.1 ap.2
      let Pa := P_res ap.1 ap.2
      let _ := Pa.mΩ
      refine integral_congr_ae (Eventually.of_forall fun i => ?_)
      dsimp only
      have hpk_eq : ‖BilateralLocal.packet Pa.B' S_R cR 0 i‖ = ‖∑ n ∈ S_R, cR n * Pa.B' i n‖ := by
        congr 1; unfold BilateralLocal.packet
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [pow_zero, one_mul]
      dsimp only [Pa] at hpk_eq
      rw [hpk_eq]
    rw [hsum_eq]; exact hw
  have hQ_pos : 0 < Q_lev := by dsimp only [Q_lev]; positivity
  have hsqL : Real.sqrt (∑ ap ∈ AP.attach, IL ap) ≤
      Real.sqrt C_exc * Real.sqrt ((P_set.card : ℝ) * ((A_set.card : ℝ) + (Y_L * h_eff) ^ (1 / 2 + δ))) := by
    refine (Real.sqrt_le_sqrt hsum_IL).trans_eq ?_; rw [Real.sqrt_mul hCexc_pos.le]
  have hsqR : Real.sqrt (∑ ap ∈ AP.attach, IR ap) ≤
      Real.sqrt C_w * KΦ * KW * Q_lev ^ (2 * δ) * Real.sqrt (Q_lev * F * M) := by
    refine (Real.sqrt_le_sqrt hsum_IR).trans_eq ?_
    have hrew : C_w * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q_lev * F * M =
        (C_w * (KΦ * KW * Q_lev ^ (2 * δ)) ^ 2) * (Q_lev * F * M) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (Q_lev ^ (2 * δ)) 2, ← Real.rpow_mul hQ_pos.le]
      have : (2 * δ) * ((2 : ℕ) : ℝ) = 4 * δ := by push_cast; ring
      rw [this]; ring
    rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul hCw_pos.le, Real.sqrt_sq (by positivity)]; ring
  refine hstep1.trans ?_
  calc M_w * K_fac * ∑ ap ∈ AP.attach, Real.sqrt (IL ap) * Real.sqrt (IR ap)
      ≤ M_w * K_fac * (Real.sqrt (∑ ap ∈ AP.attach, IL ap) * Real.sqrt (∑ ap ∈ AP.attach, IR ap)) :=
        mul_le_mul_of_nonneg_left hfin_cs (by positivity)
    _ ≤ M_w * K_fac * ((Real.sqrt C_exc * Real.sqrt ((P_set.card : ℝ) * ((A_set.card : ℝ) + (Y_L * h_eff) ^ (1 / 2 + δ)))) *
          (Real.sqrt C_w * KΦ * KW * Q_lev ^ (2 * δ) * Real.sqrt (Q_lev * F * M))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsqL hsqR (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (mul_nonneg hMw hKfac)
    _ = _ := by ring

/-! ### 3. Exact Prime-Splitting Decomposition of `scsCanonBilin` -/

/-- Exact prime-averaging decomposition of `scsCanonBilin` into Branch 1 (`p * (a * m₀), 1, p * h₁`)
and Branch 2 (`a * m₀, p, h₁`). -/
theorem scs_canon_bilin_prime_split {A_set P_set : Finset ℕ} {m₀ h₁ : ℕ} {ε : ℤ} {X F M : ℝ}
    {Φ W φ : ℝ → ℂ} {W_a : ℕ → ℂ}
    (hm₀ : 0 < m₀) (hh₁ : 0 < h₁) (hX : 0 < X)
    (hA_pos : ∀ a ∈ A_set, 0 < a) (hP_prime : ∀ p ∈ P_set, Nat.Prime p)
    (hsupp : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8)
    (hSa_pos : ∀ a ∈ A_set, 0 < (P_set.filter (fun p => (a * m₀).Coprime p)).card) :
    let S_a : ℕ → Finset ℕ := fun a => P_set.filter (fun p => (a * m₀).Coprime p)
    let W_b1 : ℕ → ℕ → ℂ := fun a p => (Real.sqrt (p : ℝ) : ℂ) * W_a a / ((S_a a).card : ℂ)
    let W_b2 : ℕ → ℕ → ℂ := fun a _ => W_a a / ((S_a a).card : ℂ)
    scsCanonBilin A_set m₀ 1 h₁ ε X Φ W F M W_a φ =
      (∑ p ∈ P_set, scsCanonBilin (A_set.filter (fun a => (a * m₀).Coprime p)) (p * m₀) 1 (p * h₁) ε X Φ W F M (fun a => W_b1 a p) φ) +
      (∑ p ∈ P_set, scsCanonBilin (A_set.filter (fun a => (a * m₀).Coprime p)) m₀ p h₁ ε X Φ W F M (fun a => W_b2 a p) φ) := by
  intro S_a W_b1 W_b2
  let Φ_w : ℝ → ℂ := fun w => φ (Real.log (w / X))
  unfold scsCanonBilin
  -- Step 1: Expand each `a ∈ A_set` as the average over `p ∈ S_a a` and apply `geom_prime_split`!
  have hper_a : ∀ a ∈ A_set,
      W_a a * ∑ n ∈ Finset.Icc 1 ⌊4 * F * M⌋₊, prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * m₀) 1 ε Φ_w h₁ n =
      (∑ p ∈ S_a a, W_b1 a p * ∑ n ∈ Finset.Icc 1 ⌊4 * F * M⌋₊, prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * (p * m₀)) 1 ε Φ_w (p * h₁) n) +
      (∑ p ∈ S_a a, W_b2 a p * ∑ n ∈ Finset.Icc 1 ⌊4 * F * M⌋₊, prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * m₀) p ε Φ_w h₁ n) := fun a ha => by
    have hcard_ne : ((S_a a).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hSa_pos a ha).ne'
    have havg : W_a a * ∑ n ∈ Finset.Icc 1 ⌊4 * F * M⌋₊, prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * m₀) 1 ε Φ_w h₁ n =
        ∑ p ∈ S_a a, (W_a a / ((S_a a).card : ℂ)) *
          ∑ n ∈ Finset.Icc 1 ⌊4 * F * M⌋₊, prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * m₀) 1 ε Φ_w h₁ n := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hcard_ne]
    rw [havg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpP, hcop⟩ := Finset.mem_filter.mp hp
    have hsum_sp : (∑ n ∈ Finset.Icc 1 ⌊4 * F * M⌋₊, prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * m₀) 1 ε Φ_w h₁ n) =
        (Real.sqrt (p : ℝ) : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊4 * F * M⌋₊, prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * (p * m₀)) 1 ε Φ_w (p * h₁) n) +
        (∑ n ∈ Finset.Icc 1 ⌊4 * F * M⌋₊, prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * m₀) p ε Φ_w h₁ n) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hsp := geom_prime_split (ε := ε) (hP_prime p hpP) hcop (Nat.mul_pos (hA_pos a ha) hm₀) hh₁ hn_pos hX hsupp
      have hcomm : p * (a * m₀) = a * (p * m₀) := by ring
      rw [hcomm] at hsp
      change prodCoeff 1 Φ W F M n * BilateralLocal.geom (a * m₀) 1 ε Φ_w h₁ n = _
      rw [hsp]; ring
    rw [hsum_sp]; dsimp only [W_b1, W_b2]; ring
  rw [Finset.sum_congr rfl hper_a, Finset.sum_add_distrib]
  -- Step 2: Swap `∑ a ∈ A_set, ∑ p ∈ S_a a` to `∑ p ∈ P_set, ∑ a ∈ A_set.filter (Coprime · p)`!
  have hswap : ∀ f : ℕ → ℕ → ℂ,
      (∑ a ∈ A_set, ∑ p ∈ S_a a, f a p) =
      ∑ p ∈ P_set, ∑ a ∈ A_set.filter (fun a => (a * m₀).Coprime p), f a p := fun f => by
    simp only [S_a, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap, hswap]

/-! ### 4. Unified Master Bounds on `scsCanonBilin` (`le_min` of No-Prime-Avg and Prime-Avg+Watt!) -/

set_option maxHeartbeats 600000 in
/-- Choosing the dyadic prime scale `P₀` automatically from `(Q₀, F, M, δ)` so that
ALL Watt hypotheses and `|S_a| ≥ |P_set| / 2` hold unconditionally! -/
theorem scs_choose_prime_scale {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    ∃ C_p : ℝ, 1 ≤ C_p ∧
      ∀ {A_lo m₀ : ℕ} {F M : ℝ},
        1 ≤ A_lo → 0 < m₀ → 1 ≤ F → F ≤ M →
        let Q₀ : ℝ := ((A_lo * m₀ : ℕ) : ℝ)
        let P_need : ℝ := max 1 (max (4 * F / Q₀) (max (F * M / Q₀) ((F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) / Q₀)))
        let T_aux : ℝ := max 16 (Q₀ * F * M)
        ∃ P₀ : ℕ, 2 ≤ P₀ ∧
          P_need ≤ (P₀ : ℝ) ∧
          (P₀ : ℝ) ≤ C_p * P_need * T_aux ^ δ ∧
          let P_set := (Finset.Icc P₀ (2 * P₀)).filter Nat.Prime
          (2 : ℝ) * (Nat.log 2 (2 * A_lo * m₀) : ℝ) ≤ (P_set.card : ℝ) ∧
          Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ) ≤ C_p * T_aux ^ δ := by
  let C_0 : ℝ := max 1000000 (1000000 / δ ^ 4)
  have hC0_ge1 : 1000000 ≤ C_0 := le_max_left _ _
  have hC0_d : 1000000 / δ ^ 4 ≤ C_0 := le_max_right _ _
  have hC0_pos : 0 < C_0 := by linarith
  refine ⟨100 * C_0, by linarith, ?_⟩
  intro A_lo m₀ F M hAlo hm₀ hF hFM Q₀ P_need T_aux
  have hM : 1 ≤ M := hF.trans hFM
  have hQ0_ge1 : 1 ≤ Q₀ := by dsimp only [Q₀]; exact_mod_cast Nat.mul_pos hAlo hm₀
  have hQ0_pos : 0 < Q₀ := by linarith
  have hPneed_ge1 : 1 ≤ P_need := le_max_left _ _
  have hT_ge16 : 16 ≤ T_aux := le_max_left _ _
  have hT_pos : 0 < T_aux := by linarith
  have hT_geQFM : Q₀ * F * M ≤ T_aux := le_max_right _ _
  have hTd_ge1 : 1 ≤ T_aux ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hTd4_ge1 : 1 ≤ T_aux ^ (δ / 4) := Real.one_le_rpow (by linarith) (by positivity)
  have hTd2_ge1 : 1 ≤ T_aux ^ (δ / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have hFM_le_T : F * M ≤ T_aux := by
    have h1 : F * M ≤ Q₀ * (F * M) := le_mul_of_one_le_left (by positivity) hQ0_ge1
    linarith [hT_geQFM, show Q₀ * (F * M) = Q₀ * F * M by ring]
  have hF_le_T : F ≤ T_aux := (le_mul_of_one_le_right (by linarith) hM).trans hFM_le_T
  have hPneed_le : P_need ≤ 4 * T_aux ^ 2 := by
    have h1 : (1 : ℝ) ≤ 4 * T_aux ^ 2 := by nlinarith only [hT_ge16]
    have h2 : 4 * F / Q₀ ≤ 4 * T_aux ^ 2 := by
      calc 4 * F / Q₀ ≤ 4 * F := div_le_self (by positivity) hQ0_ge1
        _ ≤ 4 * T_aux := by linarith
        _ ≤ 4 * T_aux ^ 2 := by nlinarith only [hT_ge16]
    have h3 : F * M / Q₀ ≤ 4 * T_aux ^ 2 := by
      calc F * M / Q₀ ≤ F * M := div_le_self (by positivity) hQ0_ge1
        _ ≤ T_aux := hFM_le_T
        _ ≤ 4 * T_aux ^ 2 := by nlinarith only [hT_ge16]
    have h4 : (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) / Q₀ ≤ 4 * T_aux ^ 2 := by
      have hcube : F ^ 3 * M ≤ (F * M) ^ 2 := by
        have hF2 : F ^ 2 ≤ F * M := by nlinarith only [hF, hFM]
        have hFM_nn : 0 ≤ F * M := by positivity
        calc F ^ 3 * M = F ^ 2 * (F * M) := by ring
          _ ≤ (F * M) * (F * M) := mul_le_mul_of_nonneg_right hF2 hFM_nn
          _ = (F * M) ^ 2 := (sq _).symm
      have hpow : (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) ≤ T_aux ^ 2 := by
        have h2d_pos : 0 < 2 - δ := by linarith
        have h1' : (F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) ≤ ((F * M) ^ 2) ^ ((1 : ℝ) / (2 - δ)) :=
          Real.rpow_le_rpow (by positivity) hcube (by positivity)
        have h2' : ((F * M) ^ 2) ^ ((1 : ℝ) / (2 - δ)) ≤ T_aux ^ 2 := by
          have hexp : (1 : ℝ) / (2 - δ) ≤ 1 := (div_le_one h2d_pos).mpr (by linarith)
          have hFM1 : 1 ≤ F * M := one_le_mul_of_one_le_of_one_le hF hM
          have hFM2 : 1 ≤ (F * M) ^ 2 := by nlinarith only [hFM1]
          calc ((F * M) ^ 2) ^ ((1 : ℝ) / (2 - δ)) ≤ ((F * M) ^ 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hFM2 hexp
            _ = (F * M) ^ 2 := Real.rpow_one _
            _ ≤ T_aux ^ 2 := pow_le_pow_left₀ (by positivity) hFM_le_T 2
        exact h1'.trans h2'
      exact (div_le_self (by positivity) hQ0_ge1).trans (by nlinarith only [hpow, hT_ge16])
    exact max_le h1 (max_le h2 (max_le h3 h4))
  set P : ℕ := ⌈C_0 * P_need * T_aux ^ δ⌉₊
  have hP_ge_R : C_0 * P_need * T_aux ^ δ ≤ (P : ℝ) := Nat.le_ceil _
  have hP_ge256 : 256 ≤ P := by
    have h1 : (256 : ℝ) ≤ C_0 * P_need := by nlinarith only [hC0_ge1, hPneed_ge1]
    have h2 : C_0 * P_need ≤ C_0 * P_need * T_aux ^ δ := le_mul_of_one_le_right (by positivity) hTd_ge1
    exact_mod_cast (h1.trans (h2.trans hP_ge_R))
  have hP_le_R : (P : ℝ) ≤ 2 * C_0 * P_need * T_aux ^ δ := by
    have hlt : (P : ℝ) < C_0 * P_need * T_aux ^ δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ C_0 * P_need := by nlinarith only [hC0_ge1, hPneed_ge1]
    have h2 : C_0 * P_need ≤ C_0 * P_need * T_aux ^ δ := le_mul_of_one_le_right (by positivity) hTd_ge1
    linarith only [hlt, h1, h2]
  have hlog_T : ∀ (u α : ℝ), 1 ≤ u → 0 < α → Real.log u ≤ (1 / α) * u ^ α := fun u α hu hα => by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < u ^ α by positivity)
    rw [Real.log_rpow (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / α by positivity)
    have hcan : (1 / α) * (α * Real.log u) = Real.log u := by field_simp [hα.ne']
    linarith [show 0 < 1 / α by positivity]
  have h2P_le : 2 * (P : ℝ) ≤ 16 * C_0 * T_aux ^ 3 := by
    have hTd_le : T_aux ^ δ ≤ T_aux := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one T_aux)
    calc 2 * (P : ℝ) ≤ 2 * (2 * C_0 * P_need * T_aux ^ δ) := by linarith
      _ ≤ 2 * (2 * C_0 * (4 * T_aux ^ 2) * T_aux) := by gcongr
      _ = 16 * C_0 * T_aux ^ 3 := by ring
  have hC0_14_d : 12 / δ ≤ C_0 ^ ((1 : ℝ) / 4) := by
    have h4 : (12 / δ) ^ (4 : ℕ) ≤ C_0 := by
      rw [div_pow]
      have h12 : (12 : ℝ) ^ 4 ≤ 1000000 := by norm_num
      exact (div_le_div_of_nonneg_right h12 (by positivity)).trans hC0_d
    calc 12 / δ = ((12 / δ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ C_0 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  have hC0_12_ge : 1000 ≤ C_0 ^ ((1 : ℝ) / 2) := by
    calc (1000 : ℝ) = ((1000 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ C_0 ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) (by norm_num; exact hC0_ge1) (by norm_num)
  have hC0_14_sq : (C_0 ^ ((1 : ℝ) / 4)) ^ 2 = C_0 ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (C_0 ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hC0_pos.le]; congr 1; norm_num
  have hC0_12_sq : (C_0 ^ ((1 : ℝ) / 2)) ^ 2 = C_0 := by
    rw [← Real.rpow_natCast (C_0 ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hC0_pos.le]; norm_num
  have hlog2P_pos : 0 < Real.log (2 * (P : ℝ)) := by
    have h256 : (256 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge256
    exact Real.log_pos (by linarith only [h256])
  have hlog2P_le : Real.log (2 * (P : ℝ)) ≤ 9 * C_0 ^ ((1 : ℝ) / 4) * T_aux ^ (δ / 4) := by
    have h1 := Real.log_le_log (by positivity) h2P_le
    rw [Real.log_mul (by positivity) (pow_ne_zero 3 hT_pos.ne'), Real.log_pow] at h1
    have h3c : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3c] at h1
    have hlogC : Real.log (16 * C_0) ≤ 8 * C_0 ^ ((1 : ℝ) / 4) := by
      have ha := hlog_T (16 * C_0) (1 / 4) (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hC0_pos.le] at ha
      have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h16] at ha; linarith only [ha]
    have hlogT : 3 * Real.log T_aux ≤ (12 / δ) * T_aux ^ (δ / 4) := by
      have hb := hlog_T T_aux (δ / 4) (by linarith) (by positivity)
      have h4 : 1 / (δ / 4) = 4 / δ := by ring
      rw [h4] at hb
      calc 3 * Real.log T_aux ≤ 3 * ((4 / δ) * T_aux ^ (δ / 4)) := by linarith only [hb]
        _ = (12 / δ) * T_aux ^ (δ / 4) := by ring
    have hC14_pos : 0 < C_0 ^ ((1 : ℝ) / 4) := by positivity
    have hTd4_pos : 0 < T_aux ^ (δ / 4) := by positivity
    nlinarith only [h1, hlogC, hlogT, hC0_14_d, hTd4_ge1, hC14_pos, hTd4_pos]
  obtain ⟨P₀, hP₀_ge2, hP₀_lo, hP₀_hi, hcard_lo⟩ := exists_dyadic_prime_set hP_ge256
  refine ⟨P₀, hP₀_ge2, ?_, ?_, ?_, ?_⟩
  · -- `P_need ≤ P₀`:
    have h1 : 4 * Real.log (2 * (P : ℝ)) ≤ C_0 * T_aux ^ δ := by
      have hC14_le : C_0 ^ ((1 : ℝ) / 4) ≤ C_0 ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hC0_ge1]) (by norm_num)
      have hTd4_le : T_aux ^ (δ / 4) ≤ T_aux ^ δ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge16]) (by linarith only [hδ])
      have h36 : 36 * C_0 ^ ((1 : ℝ) / 4) ≤ C_0 := by
        nlinarith only [hC14_le, hC0_12_ge, hC0_12_sq]
      calc 4 * Real.log (2 * (P : ℝ)) ≤ 4 * (9 * C_0 ^ ((1 : ℝ) / 4) * T_aux ^ (δ / 4)) := by linarith only [hlog2P_le]
        _ = (36 * C_0 ^ ((1 : ℝ) / 4)) * T_aux ^ (δ / 4) := by ring
        _ ≤ C_0 * T_aux ^ δ := mul_le_mul h36 hTd4_le (by positivity) hC0_pos.le
    have h2 : P_need ≤ (P : ℝ) / (4 * Real.log (2 * (P : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      calc P_need * (4 * Real.log (2 * (P : ℝ))) ≤ P_need * (C_0 * T_aux ^ δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C_0 * P_need * T_aux ^ δ := by ring
        _ ≤ (P : ℝ) := hP_ge_R
    exact h2.trans hP₀_lo
  · -- `P₀ ≤ 100 * C_0 * P_need * T_aux ^ δ`:
    have hP0R : (P₀ : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hP₀_hi
    have hnn : 0 ≤ C_0 * P_need * T_aux ^ δ := by positivity
    linarith only [hP0R, hP_le_R, hnn]
  · -- `2 * Nat.log 2 (2 * A_lo * m₀) ≤ P_set.card`:
    have hsq := pow_le_pow_left₀ hlog2P_pos.le hlog2P_le 2
    have hsq_eq : (9 * C_0 ^ ((1 : ℝ) / 4) * T_aux ^ (δ / 4)) ^ 2 = 81 * C_0 ^ ((1 : ℝ) / 2) * T_aux ^ (δ / 2) := by
      rw [mul_pow, mul_pow, hC0_14_sq, ← Real.rpow_natCast (T_aux ^ (δ / 4)) 2, ← Real.rpow_mul hT_pos.le]
      have : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
      rw [this]; ring
    rw [hsq_eq] at hsq
    have hden_le : 6 * (Real.log (2 * (P : ℝ))) ^ 2 ≤ 486 * C_0 ^ ((1 : ℝ) / 2) * T_aux ^ (δ / 2) := by linarith only [hsq]
    have hcard1 : (C_0 ^ ((1 : ℝ) / 2) / 486) * T_aux ^ (δ / 2) ≤ (P : ℝ) / (6 * (Real.log (2 * (P : ℝ))) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hTd_split : T_aux ^ (δ / 2) * T_aux ^ (δ / 2) = T_aux ^ δ := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      calc (C_0 ^ ((1 : ℝ) / 2) / 486) * T_aux ^ (δ / 2) * (6 * (Real.log (2 * (P : ℝ))) ^ 2)
          ≤ (C_0 ^ ((1 : ℝ) / 2) / 486) * T_aux ^ (δ / 2) * (486 * C_0 ^ ((1 : ℝ) / 2) * T_aux ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (C_0 ^ ((1 : ℝ) / 2)) ^ 2 * (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) := by ring
        _ = C_0 * T_aux ^ δ := by rw [hC0_12_sq, hTd_split]
        _ ≤ C_0 * P_need * T_aux ^ δ := by
            have : C_0 ≤ C_0 * P_need := le_mul_of_one_le_right hC0_pos.le hPneed_ge1
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (P : ℝ) := hP_ge_R
    have hlog_Q : (2 : ℝ) * (Nat.log 2 (2 * A_lo * m₀) : ℝ) ≤ (16 / δ) * T_aux ^ (δ / 2) := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1; linarith only [h1]
      have h2Q : (2 : ℝ) ^ (Nat.log 2 (2 * A_lo * m₀)) ≤ 2 * T_aux := by
        have h1 : 2 ^ Nat.log 2 (2 * A_lo * m₀) ≤ 2 * A_lo * m₀ := Nat.pow_log_le_self 2 (by positivity)
        have h2 : ((2 * A_lo * m₀ : ℕ) : ℝ) = 2 * Q₀ := by dsimp only [Q₀]; push_cast; ring
        have h3 : (2 : ℝ) ^ Nat.log 2 (2 * A_lo * m₀) ≤ 2 * Q₀ := by rw [← h2]; exact_mod_cast h1
        have hQ_le : Q₀ ≤ T_aux := (le_mul_of_one_le_right hQ0_pos.le (one_le_mul_of_one_le_of_one_le hF hM)).trans
          (by rw [← mul_assoc]; exact hT_geQFM)
        linarith only [h3, hQ_le]
      have hlog1 : (Nat.log 2 (2 * A_lo * m₀) : ℝ) * Real.log 2 ≤ Real.log (2 * T_aux) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2Q
      have hlog2T : Real.log (2 * T_aux) ≤ (4 / δ) * T_aux ^ (δ / 2) := by
        rw [Real.log_mul (by norm_num) hT_pos.ne']
        have h1 := hlog_T T_aux (δ / 2) (by linarith only [hT_ge16]) (by positivity)
        have h2 : 1 / (δ / 2) = 2 / δ := by ring
        rw [h2] at h1
        have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        have h1d : (1 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith only [hδ10]
        have h4d : 4 / δ = 2 / δ + 2 / δ := by ring
        nlinarith only [h1, hlog2_le, h1d, hTd2_ge1, h4d]
      have h16d : 16 / δ * T_aux ^ (δ / 2) = 4 * ((4 / δ) * T_aux ^ (δ / 2)) := by ring
      have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 (2 * A_lo * m₀) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hlog2_ge, hlog1, hlog2T, h16d, hlog_nn]
    have hC_big : 16 / δ ≤ C_0 ^ ((1 : ℝ) / 2) / 486 := by
      have hsq1 : (486 * (16 / δ)) ^ (2 : ℕ) ≤ C_0 := by
        have h1 : (486 * (16 / δ)) ^ (2 : ℕ) = (486 * 16) ^ 2 / δ ^ 2 := by rw [mul_pow, div_pow]; ring
        have h2 : (486 * 16 : ℝ) ^ 2 * δ ^ 2 ≤ 1000000 := by nlinarith only [hδ, hδ10]
        rw [h1]
        have h3 : (486 * 16 : ℝ) ^ 2 / δ ^ 2 ≤ 1000000 / δ ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (486 * 16 : ℝ) ^ 2 * δ ^ 4 = ((486 * 16 : ℝ) ^ 2 * δ ^ 2) * δ ^ 2 := by ring
          nlinarith only [h2, this, sq_nonneg δ]
        exact h3.trans hC0_d
      have hle : 486 * (16 / δ) ≤ C_0 ^ ((1 : ℝ) / 2) := by
        calc 486 * (16 / δ) = ((486 * (16 / δ)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ C_0 ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq1 (by norm_num)
      linarith only [hle]
    exact (hlog_Q.trans (mul_le_mul_of_nonneg_right hC_big (by positivity))).trans (hcard1.trans hcard_lo)
  · -- `√P₀ / √P_set.card ≤ 100 * C_0 * T_aux ^ δ`:
    have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hP0_le : (P₀ : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hP₀_hi
    have hrat : (P₀ : ℝ) / (((Finset.Icc P₀ (2 * P₀)).filter Nat.Prime).card : ℝ) ≤ 12 * (Real.log (2 * (P : ℝ))) ^ 2 := by
      calc (P₀ : ℝ) / (((Finset.Icc P₀ (2 * P₀)).filter Nat.Prime).card : ℝ)
          ≤ (2 * (P : ℝ)) / ((P : ℝ) / (6 * (Real.log (2 * (P : ℝ))) ^ 2)) :=
            div_le_div₀ (by positivity) hP0_le (by positivity) hcard_lo
        _ = 12 * (Real.log (2 * (P : ℝ))) ^ 2 := by field_simp [hP_pos.ne']; norm_num
    have hsq_rat : Real.sqrt (P₀ : ℝ) / Real.sqrt (((Finset.Icc P₀ (2 * P₀)).filter Nat.Prime).card : ℝ) ≤
        4 * Real.log (2 * (P : ℝ)) := by
      rw [← Real.sqrt_div hP0_pos.le]
      refine (Real.sqrt_le_sqrt hrat).trans ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hlog2P_pos.le]
      have h12 : Real.sqrt 12 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith only [h12, hlog2P_pos]
    have hC14_le : C_0 ^ ((1 : ℝ) / 4) ≤ C_0 := by
      calc C_0 ^ ((1 : ℝ) / 4) ≤ C_0 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hC0_ge1]) (by norm_num)
        _ = C_0 := Real.rpow_one C_0
    have hTd4_le : T_aux ^ (δ / 4) ≤ T_aux ^ δ := Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge16]) (by linarith only [hδ])
    calc Real.sqrt (P₀ : ℝ) / Real.sqrt (((Finset.Icc P₀ (2 * P₀)).filter Nat.Prime).card : ℝ)
        ≤ 4 * Real.log (2 * (P : ℝ)) := hsq_rat
      _ ≤ 4 * (9 * C_0 ^ ((1 : ℝ) / 4) * T_aux ^ (δ / 4)) := by linarith only [hlog2P_le]
      _ = 36 * C_0 ^ ((1 : ℝ) / 4) * T_aux ^ (δ / 4) := by ring
      _ ≤ 36 * C_0 * T_aux ^ δ := by gcongr
      _ ≤ 100 * C_0 * T_aux ^ δ := by nlinarith only [hC0_pos, hTd_ge1]

/-- Elementary log-to-rpow helper for `Nat.log 2 ⌊4 * F * M⌋₊ + 1`. -/
theorem scs_log_N_le_rpow {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {F M : ℝ} (hF : 1 ≤ F) (hM : 1 ≤ M) :
    ((Nat.log 2 ⌊4 * F * M⌋₊ + 1 : ℕ) : ℝ) ≤ (10 / δ) * (F * M) ^ δ := by
  have hFM1 : 1 ≤ F * M := one_le_mul_of_one_le_of_one_le hF hM
  have hFM_pos : 0 < F * M := by linarith
  have hN_pos : 0 < ⌊4 * F * M⌋₊ := Nat.floor_pos.mpr (by linarith)
  have h2N : (2 : ℝ) ^ Nat.log 2 ⌊4 * F * M⌋₊ ≤ 4 * F * M :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hN_pos.ne' : (2 : ℝ) ^ Nat.log 2 ⌊4 * F * M⌋₊ ≤ (⌊4 * F * M⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1; linarith
  have hlog1 : (Nat.log 2 ⌊4 * F * M⌋₊ : ℝ) * Real.log 2 ≤ Real.log (4 * F * M) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2N
  have hlog4FM : Real.log (4 * F * M) ≤ 3 + (1 / δ) * (F * M) ^ δ := by
    rw [mul_assoc, Real.log_mul (by norm_num) hFM_pos.ne']
    have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (F * M) ^ δ by positivity)
    rw [Real.log_rpow hFM_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / δ by positivity)
    have hcan : (1 / δ) * (δ * Real.log (F * M)) = Real.log (F * M) := by field_simp [hδ.ne']
    linarith [show 0 < 1 / δ by positivity]
  have hFMd : 1 ≤ (F * M) ^ δ := Real.one_le_rpow hFM1 hδ.le
  have h1d : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
  have h10 : 10 / δ = 10 * (1 / δ) := by ring
  push_cast
  have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 ⌊4 * F * M⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog2_ge, hlog1, hlog4FM, hFMd, h1d, h10, hlog_nn]

end Bfi47Scs



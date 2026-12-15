import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiRoughSieve

/-!
Path A (`BfiRoughSw`): Unconditional `P₀`-rough `HasLogSW` and Type I bounds for Layer 1:
- `hasLogSW_monotone_rough_single`: `HasLogSW` for `P₀`-rough dyadic `1` and `log` via Bonferroni,
- `exists_hasLogSW_moebius_rough_single`: `HasLogSW` for `P₀`-rough dyadic `μ_Z` via exact
  `(1_{IsSmooth P₀} * μ)(n) = 1_{IsRough P₀}(n) * μ(n)` + `uncond_sw_moebius_char` + Rankin's trick,
- `typeI_rough_sum_bound`: unconditional `P₀`-rough Type I clearance for BFI `4/7 - ε`.
ZERO GRH and ZERO Mertens are used anywhere.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-! ### 1. `HasLogSW` for `P₀`-rough monotone `1, log` -/

/-- Unconditional `HasLogSW` for a `P₀`-rough monotone factor `1_{[A, B]}(k) 1_{IsRough P₀}(k) χ₂(k) w(k)`
(`w ∈ {1, log}`, `H ≥ X^(1/10)`, `2 ≤ P₀ ≤ (log X)^B_P`). -/
theorem hasLogSW_monotone_rough_single (B_v B_L B_P : ℝ)
    (_hBv : 0 < B_v) (hBL : 0 < B_L) (hBP : 0 < B_P) :
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (X v H A B P₀ : ℕ) (χ₂ : DirichletCharacter ℂ (2 ^ v)) (w : ℕ → ℝ),
        X₀ ≤ (X : ℝ) →
        ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ B_v →
        (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (H : ℝ) →
        1 ≤ A → A ≤ B → B ≤ 2 * H → B ≤ X →
        2 ≤ P₀ → (P₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ B_P →
        (∀ k, 0 ≤ w k) → Monotone w → w B ≤ 1 + Real.log (X : ℝ) →
        HasLogSW H ((Real.log (X : ℝ)) ^ B_L)
          (fun k => if k ∈ Finset.Icc A B ∧ IsRough P₀ k then χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) := by
  let E_b : ℝ := 8 * B_L + 4
  obtain ⟨X_b, hXb20, hBonf⟩ := exists_bonf_param B_P E_b (1 / 100) hBP (by positivity) (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop,
      X_b ≤ x ∧
      800 * (Real.log x) ^ (B_v + 9 * B_L) * (1 + Real.log x) ≤ (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 20) ∧
      8 * (1 + Real.log x) ≤ (Real.log x) ^ (4 : ℝ) ∧
      4 * (1 + Real.log x) * (Real.log x) ^ (8 * B_L) ≤ x ^ ((1 : ℝ) / 20) := by
    have h1 : ∀ᶠ x : ℝ in atTop, X_b ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop,
        800 * (Real.log x) ^ (B_v + 9 * B_L) * (1 + Real.log x) ≤ (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 20) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (B_v + 9 * B_L + 1) (show (0 : ℝ) < 1 / 20 by norm_num)).bound
        (show (0 : ℝ) < 1 / 3200 by norm_num)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hlogx : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
      have h1l : 1 + Real.log x ≤ 2 * Real.log x := by linarith
      have hpow : (Real.log x) ^ (B_v + 9 * B_L) * (2 * Real.log x) = 2 * (Real.log x) ^ (B_v + 9 * B_L + 1) := by
        rw [Real.rpow_add (by linarith) (B_v + 9 * B_L) 1, Real.rpow_one]; ring
      calc 800 * (Real.log x) ^ (B_v + 9 * B_L) * (1 + Real.log x)
          ≤ 800 * ((Real.log x) ^ (B_v + 9 * B_L) * (2 * Real.log x)) := by
            have := mul_le_mul_of_nonneg_left h1l (show (0 : ℝ) ≤ 800 * (Real.log x) ^ (B_v + 9 * B_L) by positivity)
            linarith only [this]
        _ = 1600 * (Real.log x) ^ (B_v + 9 * B_L + 1) := by rw [hpow]; ring
        _ ≤ 1600 * ((1 / 3200 : ℝ) * x ^ ((1 : ℝ) / 20)) := mul_le_mul_of_nonneg_left hx (by norm_num)
        _ = (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 20) := by ring
    have h3 : ∀ᶠ x : ℝ in atTop, 8 * (1 + Real.log x) ≤ (Real.log x) ^ (4 : ℝ) := by
      filter_upwards [eventually_ge_atTop (Real.exp 20)] with x hx20
      have hlogx : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have h4 : (Real.log x) ^ (4 : ℝ) = (Real.log x) ^ 4 := by exact_mod_cast Real.rpow_natCast (Real.log x) 4
      rw [h4]; nlinarith [sq_nonneg (Real.log x - 20)]
    have h4 : ∀ᶠ x : ℝ in atTop,
        4 * (1 + Real.log x) * (Real.log x) ^ (8 * B_L) ≤ x ^ ((1 : ℝ) / 20) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (8 * B_L + 1) (show (0 : ℝ) < 1 / 20 by norm_num)).bound
        (show (0 : ℝ) < 1 / 8 by norm_num)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hlogx : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
      have h1l : 1 + Real.log x ≤ 2 * Real.log x := by linarith
      have hpow : (2 * Real.log x) * (Real.log x) ^ (8 * B_L) = 2 * (Real.log x) ^ (8 * B_L + 1) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
      calc 4 * (1 + Real.log x) * (Real.log x) ^ (8 * B_L)
          ≤ 4 * ((2 * Real.log x) * (Real.log x) ^ (8 * B_L)) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1l (by norm_num : (0 : ℝ) ≤ 4))
              (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) (8 * B_L))
            linarith only [this]
        _ = 8 * (Real.log x) ^ (8 * B_L + 1) := by rw [hpow]; ring
        _ ≤ 8 * ((1 / 8 : ℝ) * x ^ ((1 : ℝ) / 20)) := mul_le_mul_of_nonneg_left hx (by norm_num)
        _ = x ^ ((1 : ℝ) / 20) := by ring
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4 using ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 20), le_max_right _ _, ?_⟩
  intro X v H A B P₀ χ₂ w hXX₀ hv_le hH_lo hA1 hAB hB2H hBX hP2 hPle hw_nn hw_mono hwB
  obtain ⟨hXXb, hdom1, hdom2, hdom3⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hXX₀)
  have hXe20 : Real.exp 20 ≤ (X : ℝ) := (le_max_right _ _).trans hXX₀
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hXe20
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
  have hlogX_ge20 : 20 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hXe20
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  obtain ⟨R, _, hcard_b, _, htail_b⟩ := hBonf X P₀ hXXb hP2 hPle
  let L : ℝ := (Real.log (X : ℝ)) ^ B_L
  have hL1 : 1 ≤ L := Real.one_le_rpow (by linarith) hBL.le
  have hL_pos : 0 < L := by linarith
  intro L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  let A' := max L₁ A
  let B' := min R₁ B
  by_cases hA'B' : A' ≤ B'
  · have hA'1 : 1 ≤ A' := le_trans hA1 (le_max_right L₁ A)
    have hB'_le : B' ≤ B := min_le_right _ _
    have hB'_2H : B' ≤ 2 * H := hB'_le.trans hB2H
    have hfilt :
        ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
          (if k ∈ Finset.Icc A B ∧ IsRough P₀ k then χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) *
            χ (k : ZMod q) =
        ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
          ((if IsRough P₀ k then (1 : ℝ) else 0) : ℂ) * (χ₂ (k : ZMod (2 ^ v)) * χ (k : ZMod q) * (w k : ℂ)) := by
      have h1 :
          ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
            (if k ∈ Finset.Icc A B ∧ IsRough P₀ k then χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) *
              χ (k : ZMod q) =
          ∑ k ∈ ((Finset.Icc L₁ R₁).filter (fun k => c ∣ k)).filter (fun k => k ∈ Finset.Icc A B),
            ((if IsRough P₀ k then (1 : ℝ) else 0) : ℂ) * (χ₂ (k : ZMod (2 ^ v)) * χ (k : ZMod q) * (w k : ℂ)) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkI : k ∈ Finset.Icc A B
        · by_cases hkr : IsRough P₀ k
          · rw [ite_eq_left hkI, ite_eq_left hkr, ite_eq_left ⟨hkI, hkr⟩]; push_cast; ring
          · rw [ite_eq_left hkI, ite_eq_right hkr, ite_eq_right (fun h => hkr h.2)]; simp
        · rw [ite_eq_right hkI, ite_eq_right (fun h => hkI h.1), zero_mul]
      rw [h1]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, A', B', max_le_iff, le_min_iff]; omega
    rw [hfilt]
    let F_k : ℕ → ℂ := fun k => χ₂ (k : ZMod (2 ^ v)) * χ (k : ZMod q) * (w k : ℂ)
    let Err : ℕ → ℝ := fun k => bonfUpper P₀ R k - (if IsRough P₀ k then 1 else 0)
    have hdecomp :
        ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k), ((if IsRough P₀ k then (1 : ℝ) else 0) : ℂ) * F_k k =
        (∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
          ∑ k ∈ (Finset.Icc A' B').filter (fun k => Nat.lcm c (sqfProd s) ∣ k), F_k k) -
        ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k), (Err k : ℂ) * F_k k := by
      have hpt : ∀ k, ((if IsRough P₀ k then (1 : ℝ) else 0) : ℂ) * F_k k =
          (bonfUpper P₀ R k : ℂ) * F_k k - (Err k : ℂ) * F_k k := by
        intro k; dsimp only [Err]; split_ifs <;> push_cast <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      congr 1
      unfold bonfUpper
      simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      have hfilt2 :
          ∑ k ∈ (Finset.Icc A' B').filter (fun k => Nat.lcm c (sqfProd s) ∣ k),
            (((-1 : ℝ) ^ s.card : ℝ) : ℂ) * F_k k =
          ∑ k ∈ ((Finset.Icc A' B').filter (fun k => c ∣ k)).filter (fun k => sqfProd s ∣ k),
            (((-1 : ℝ) ^ s.card : ℝ) : ℂ) * F_k k := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_filter, Nat.lcm_dvd_iff]; tauto
      rw [hfilt2]; conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hd : sqfProd s ∣ k
      · rw [ite_eq_left hd, ite_eq_left hd]; push_cast; ring
      · rw [ite_eq_right hd, ite_eq_right hd]; push_cast; ring
    rw [hdecomp]
    refine (norm_sub_le _ _).trans ?_
    have hX_split : (X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 20) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hPart1 :
        ‖∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
          ∑ k ∈ (Finset.Icc A' B').filter (fun k => Nat.lcm c (sqfProd s) ∣ k), F_k k‖ ≤
        ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
      have hper_s : ∀ s ∈ smoothSqf P₀ (2 * R),
          ‖(((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
            ∑ k ∈ (Finset.Icc A' B').filter (fun k => Nat.lcm c (sqfProd s) ∣ k), F_k k‖ ≤
          4 * (((2 ^ v : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (X : ℝ)) := by
        intro s hs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        let c' := Nat.lcm c (sqfProd s)
        have hsq_pos : 1 ≤ sqfProd s := sqfProd_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
        have hc'_pos : 1 ≤ c' := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        let M₁ := (A' + c' - 1) / c'
        let M₂ := B' / c'
        by_cases hM : M₁ ≤ M₂
        · have hM₁_ge1 : 1 ≤ M₁ := Nat.div_pos (by omega) hc'_pos
          have hreidx :
              ∑ k ∈ (Finset.Icc A' B').filter (fun k => c' ∣ k), F_k k =
              (χ₂ (c' : ZMod (2 ^ v)) * χ (c' : ZMod q)) *
                ∑ m ∈ Finset.Icc M₁ M₂, (χ₂ (m : ZMod (2 ^ v)) * χ (m : ZMod q)) * ((w (c' * m) : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k / c') ?_ ?_ ?_ ?_
            · intro k hk
              obtain ⟨hI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
              rw [Nat.mul_div_cancel_left m hc'_pos]
              refine Finset.mem_Icc.mpr ⟨?_,
                (Nat.le_div_iff_mul_le hc'_pos).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hI).2)⟩
              dsimp only [M₁]; rw [Nat.div_le_iff_le_mul_add_pred hc'_pos, Nat.add_sub_assoc hc'_pos]
              linarith [mul_comm c' m, (Finset.mem_Icc.mp hI).1]
            · intro k₁ hk₁ k₂ hk₂ h
              rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2, h]
            · intro m hm
              obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
              refine ⟨c' * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨m, rfl⟩⟩,
                Nat.mul_div_cancel_left m hc'_pos⟩
              · have h1 := (Nat.div_le_iff_le_mul_add_pred hc'_pos).mp hm1
                rw [Nat.add_sub_assoc hc'_pos] at h1; linarith [mul_comm c' m]
              · have := (Nat.le_div_iff_mul_le hc'_pos).mp hm2; linarith
            · intro k hk
              have hk_eq : c' * (k / c') = k := Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
              dsimp only [F_k]
              conv_lhs => rw [← hk_eq]
              rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]; ring
          rw [hreidx, norm_mul]
          have hfac : ‖χ₂ (c' : ZMod (2 ^ v)) * χ (c' : ZMod q)‖ ≤ 1 := by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (χ₂.norm_le_one _)).trans (χ.norm_le_one _)
          refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ?_
          have hcop2q : Nat.Coprime (2 ^ v) q :=
            Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
              (fun h2 => (Nat.not_even_iff_odd.mpr hqodd) (even_iff_two_dvd.mpr h2)))
          have habel := norm_sum_Icc_mul_monotone_le
            (P := ((2 ^ v * q : ℕ) : ℝ)) (by positivity) hM₁_ge1 hM
            (f := fun m => χ₂ (m : ZMod (2 ^ v)) * χ (m : ZMod q))
            (fun N => norm_sum_Icc_mul_dirichletChar_le (Nat.one_le_pow v 2 (by decide)) hq1 hcop2q χ₂ hχ)
            (w := fun m => w (c' * m)) (fun m => hw_nn _)
            (fun m₁ m₂ hle => hw_mono (Nat.mul_le_mul_left c' hle))
          have hwM2 : w (c' * M₂) ≤ 1 + Real.log (X : ℝ) :=
            (hw_mono ((Nat.mul_div_le B' c').trans hB'_le)).trans hwB
          refine habel.trans ?_
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left hwM2 (by positivity)
        · have hempty : (Finset.Icc A' B').filter (fun k => c' ∣ k) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
            rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
            have hm1 : M₁ ≤ m := by
              dsimp only [M₁]; rw [Nat.div_le_iff_le_mul_add_pred hc'_pos, Nat.add_sub_assoc hc'_pos]
              linarith [mul_comm c' m]
            have hm2 : m ≤ M₂ := (Nat.le_div_iff_mul_le hc'_pos).mpr (by rw [mul_comm]; exact h2)
            omega
          rw [hempty, Finset.sum_empty, norm_zero]; positivity
      have hL9 : L ^ 9 = (Real.log (X : ℝ)) ^ (9 * B_L) := by
        dsimp only [L]; rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
      have hL_pow : 4 * (((2 ^ v : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (X : ℝ)) * ((c : ℝ) * L ^ 4) ≤
          (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 20) := by
        have h1 : 4 * (((2 ^ v : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (X : ℝ)) * ((c : ℝ) * L ^ 4) ≤
            4 * ((96 * (Real.log (X : ℝ)) ^ B_v) * L) * (1 + Real.log (X : ℝ)) * (L ^ 4 * L ^ 4) := by gcongr
        have h2 : 4 * ((96 * (Real.log (X : ℝ)) ^ B_v) * L) * (1 + Real.log (X : ℝ)) * (L ^ 4 * L ^ 4) =
            384 * ((Real.log (X : ℝ)) ^ B_v * L ^ 9) * (1 + Real.log (X : ℝ)) := by ring
        have h3 : (Real.log (X : ℝ)) ^ B_v * L ^ 9 = (Real.log (X : ℝ)) ^ (B_v + 9 * B_L) := by
          rw [hL9, ← Real.rpow_add hlogX_pos]
        rw [h3] at h2
        have h4 : 384 * (Real.log (X : ℝ)) ^ (B_v + 9 * B_L) * (1 + Real.log (X : ℝ)) ≤
            800 * (Real.log (X : ℝ)) ^ (B_v + 9 * B_L) * (1 + Real.log (X : ℝ)) := by gcongr; norm_num
        linarith only [h1, h2, h4, hdom1]
      calc ‖∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
              ∑ k ∈ (Finset.Icc A' B').filter (fun k => Nat.lcm c (sqfProd s) ∣ k), F_k k‖
          ≤ ∑ s ∈ smoothSqf P₀ (2 * R), ‖(((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
              ∑ k ∈ (Finset.Icc A' B').filter (fun k => Nat.lcm c (sqfProd s) ∣ k), F_k k‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ smoothSqf P₀ (2 * R), (4 * (((2 ^ v : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (X : ℝ))) :=
            Finset.sum_le_sum hper_s
        _ = ((smoothSqf P₀ (2 * R)).card : ℝ) * (4 * (((2 ^ v : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (X : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100) * (4 * (((2 ^ v : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_b (by positivity)
        _ ≤ ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
            rw [div_div, le_div_iff₀ (by positivity)]
            calc (X : ℝ) ^ ((1 : ℝ) / 100) * (4 * (((2 ^ v : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (X : ℝ))) *
                  ((c : ℝ) * (2 * L ^ 4))
                = 2 * ((X : ℝ) ^ ((1 : ℝ) / 100) *
                    (4 * (((2 ^ v : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log (X : ℝ)) * ((c : ℝ) * L ^ 4))) := by ring
              _ ≤ 2 * ((X : ℝ) ^ ((1 : ℝ) / 100) * ((1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 20))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_pow (by positivity)) (by norm_num)
              _ = (X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 20) := by ring
              _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := hX_split
              _ ≤ (H : ℝ) := hH_lo
    have hPart2 :
        ‖∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k), (Err k : ℂ) * F_k k‖ ≤
        ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
      have hErr_bd : ∀ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
          ‖(Err k : ℂ) * F_k k‖ ≤
            (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R), (if sqfProd s ∣ k then (1 : ℝ) else 0) := by
        intro k hk
        have hk1 : 1 ≤ k := hA'1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hkB : k ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2.trans hB'_le
        obtain ⟨hE0, hEhi⟩ := bonfUpper_sub_rough_bounds P₀ R k hk1
        have hFk : ‖F_k k‖ ≤ 1 + Real.log (X : ℝ) := by
          dsimp only [F_k]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn k)]
          exact (mul_le_of_le_one_left (hw_nn k) ((mul_le_of_le_one_left (norm_nonneg _) (χ₂.norm_le_one _)).trans (χ.norm_le_one _))).trans
            ((hw_mono hkB).trans hwB)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE0, mul_comm]
        exact mul_le_mul hFk hEhi (by positivity) (by positivity)
      have hcard_s : ∀ s ∈ smoothSqfEq P₀ (2 * R),
          (((Finset.Icc A' B').filter (fun k => c ∣ k ∧ sqfProd s ∣ k)).card : ℝ) ≤
            (2 * (H : ℝ) / (c : ℝ)) * ((c : ℝ) / (sqfProd s : ℝ)) + 1 := by
        intro s hs
        have hsq_pos : 1 ≤ sqfProd s := sqfProd_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
        let c' := Nat.lcm c (sqfProd s)
        have hc'_pos : 1 ≤ c' := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        have hsub : (Finset.Icc A' B').filter (fun k => c ∣ k ∧ sqfProd s ∣ k) ⊆
            (Finset.Icc 1 B').filter (fun k => c' ∣ k) := by
          intro k hk
          obtain ⟨hI, hc_d, hs_d⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hA'1.trans (Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2⟩,
            Nat.lcm_dvd hc_d hs_d⟩
        have hcnt : ((Finset.Icc 1 B').filter (fun k => c' ∣ k)).card ≤ B' / c' := by
          have hbij : ((Finset.Icc 1 B').filter (fun k => c' ∣ k)).card = (Finset.Icc 1 (B' / c')).card := by
            refine Finset.card_bij (fun k _ => k / c') ?_ ?_ ?_
            · intro k hk
              obtain ⟨hI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
              rw [Nat.mul_div_cancel_left m hc'_pos]
              have hm1 : 1 ≤ m := by
                by_contra h0
                have hm0 : m = 0 := by omega
                subst hm0; simp at hI
              exact Finset.mem_Icc.mpr ⟨hm1, (Nat.le_div_iff_mul_le hc'_pos).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hI).2)⟩
            · intro k₁ hk₁ k₂ hk₂ h
              rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2, h]
            · intro m hm
              obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
              exact ⟨c' * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                ⟨Nat.mul_pos hc'_pos hm1, (Nat.le_div_iff_mul_le hc'_pos).mp hm2 |> fun h => by linarith⟩, ⟨m, rfl⟩⟩,
                Nat.mul_div_cancel_left m hc'_pos⟩
          rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
        have hc'_ge : (sqfProd s : ℝ) ≤ (c' : ℝ) := by exact_mod_cast Nat.le_of_dvd hc'_pos (Nat.dvd_lcm_right c (sqfProd s))
        calc (((Finset.Icc A' B').filter (fun k => c ∣ k ∧ sqfProd s ∣ k)).card : ℝ)
            ≤ ((B' / c' : ℕ) : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans hcnt
          _ ≤ (B' : ℝ) / (c' : ℝ) := Nat.cast_div_le
          _ ≤ (2 * (H : ℝ)) / (sqfProd s : ℝ) :=
              div_le_div₀ (by positivity) (by exact_mod_cast hB'_2H) (by positivity) hc'_ge
          _ = (2 * (H : ℝ) / (c : ℝ)) * ((c : ℝ) / (sqfProd s : ℝ)) := by field_simp [hc_pos.ne']
          _ ≤ (2 * (H : ℝ) / (c : ℝ)) * ((c : ℝ) / (sqfProd s : ℝ)) + 1 := by linarith
      have hswap :
          ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
            ∑ s ∈ smoothSqfEq P₀ (2 * R), (if sqfProd s ∣ k then (1 : ℝ) else 0) =
          ∑ s ∈ smoothSqfEq P₀ (2 * R),
            (((Finset.Icc A' B').filter (fun k => c ∣ k ∧ sqfProd s ∣ k)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext k; simp only [Finset.mem_filter]; tauto
      have hEq_sub : smoothSqfEq P₀ (2 * R) ⊆ smoothSqf P₀ (2 * R) := fun s hs => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs; exact Finset.mem_filter.mpr ⟨h1, h2.le⟩
      have hcard_eq : ((smoothSqfEq P₀ (2 * R)).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
        (by exact_mod_cast Finset.card_le_card hEq_sub : _ ≤ ((smoothSqf P₀ (2 * R)).card : ℝ)).trans hcard_b
      have hsum_tail :
          (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
            (((Finset.Icc A' B').filter (fun k => c ∣ k ∧ sqfProd s ∣ k)).card : ℝ) ≤
          (1 + Real.log (X : ℝ)) * (2 * (H : ℝ) * (1 / (Real.log (X : ℝ)) ^ E_b) + (X : ℝ) ^ ((1 : ℝ) / 100)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ s ∈ smoothSqfEq P₀ (2 * R), (((Finset.Icc A' B').filter (fun k => c ∣ k ∧ sqfProd s ∣ k)).card : ℝ)
            ≤ ∑ s ∈ smoothSqfEq P₀ (2 * R), ((2 * (H : ℝ) / (c : ℝ)) * ((c : ℝ) / (sqfProd s : ℝ)) + 1) :=
              Finset.sum_le_sum hcard_s
          _ = 2 * (H : ℝ) * (∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ)) +
                ((smoothSqfEq P₀ (2 * R)).card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun s _ => by field_simp [hc_pos.ne']
          _ ≤ 2 * (H : ℝ) * (1 / (Real.log (X : ℝ)) ^ E_b) + (X : ℝ) ^ ((1 : ℝ) / 100) := by gcongr
      have hL8 : L ^ 8 = (Real.log (X : ℝ)) ^ (8 * B_L) := by
        dsimp only [L]; rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
      have hterm_a : (1 + Real.log (X : ℝ)) * (2 * (H : ℝ) * (1 / (Real.log (X : ℝ)) ^ E_b)) ≤
          ((H : ℝ) / (c : ℝ)) / (4 * L ^ 4) := by
        have hE_split : (Real.log (X : ℝ)) ^ E_b = L ^ 8 * (Real.log (X : ℝ)) ^ (4 : ℝ) := by
          dsimp only [E_b]; rw [Real.rpow_add hlogX_pos, ← hL8]
        have hL8_ge : (c : ℝ) * L ^ 4 ≤ L ^ 8 := by
          calc (c : ℝ) * L ^ 4 ≤ L ^ 4 * L ^ 4 := mul_le_mul_of_nonneg_right hcL (by positivity)
            _ = L ^ 8 := by ring
        rw [div_div, le_div_iff₀ (by positivity)]
        calc (1 + Real.log (X : ℝ)) * (2 * (H : ℝ) * (1 / (Real.log (X : ℝ)) ^ E_b)) * ((c : ℝ) * (4 * L ^ 4))
            = (8 * (1 + Real.log (X : ℝ))) * ((c : ℝ) * L ^ 4) * (H : ℝ) / (L ^ 8 * (Real.log (X : ℝ)) ^ (4 : ℝ)) := by
              rw [hE_split]; ring
          _ ≤ ((Real.log (X : ℝ)) ^ (4 : ℝ)) * L ^ 8 * (H : ℝ) / (L ^ 8 * (Real.log (X : ℝ)) ^ (4 : ℝ)) := by gcongr
          _ = (H : ℝ) := by
              field_simp [show L ^ 8 ≠ 0 by positivity, show (Real.log (X : ℝ)) ^ (4 : ℝ) ≠ 0 by positivity]
      have hterm_b : (1 + Real.log (X : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 100) ≤ ((H : ℝ) / (c : ℝ)) / (4 * L ^ 4) := by
        rw [div_div, le_div_iff₀ (by positivity)]
        have hL8_ge : (c : ℝ) * L ^ 4 ≤ (Real.log (X : ℝ)) ^ (8 * B_L) := by
          rw [← hL8]; calc (c : ℝ) * L ^ 4 ≤ L ^ 4 * L ^ 4 := mul_le_mul_of_nonneg_right hcL (by positivity)
            _ = L ^ 8 := by ring
        calc (1 + Real.log (X : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 100) * ((c : ℝ) * (4 * L ^ 4))
            = (X : ℝ) ^ ((1 : ℝ) / 100) * (4 * (1 + Real.log (X : ℝ)) * ((c : ℝ) * L ^ 4)) := by ring
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100) * (4 * (1 + Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ (8 * B_L)) := by gcongr
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_left hdom3 (by positivity)
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := hX_split
          _ ≤ (H : ℝ) := hH_lo
      calc ‖∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k), (Err k : ℂ) * F_k k‖
          ≤ ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k), ‖(Err k : ℂ) * F_k k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
              (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R), (if sqfProd s ∣ k then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hErr_bd
        _ = (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
              (((Finset.Icc A' B').filter (fun k => c ∣ k ∧ sqfProd s ∣ k)).card : ℝ) := by
            rw [← Finset.mul_sum, hswap]
        _ ≤ (1 + Real.log (X : ℝ)) * (2 * (H : ℝ) * (1 / (Real.log (X : ℝ)) ^ E_b) + (X : ℝ) ^ ((1 : ℝ) / 100)) :=
            hsum_tail
        _ = (1 + Real.log (X : ℝ)) * (2 * (H : ℝ) * (1 / (Real.log (X : ℝ)) ^ E_b)) +
              (1 + Real.log (X : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 100) := by ring
        _ ≤ ((H : ℝ) / (c : ℝ)) / (4 * L ^ 4) + ((H : ℝ) / (c : ℝ)) / (4 * L ^ 4) := by linarith only [hterm_a, hterm_b]
        _ = ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by ring
    linarith only [hPart1, hPart2, show ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) + ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) =
      ((H : ℝ) / (c : ℝ)) / L ^ 4 by ring]
  · have hzero :
        ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
          (if k ∈ Finset.Icc A B ∧ IsRough P₀ k then χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) *
            χ (k : ZMod q) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hnot : ¬ (k ∈ Finset.Icc A B ∧ IsRough P₀ k) := by
        intro h; have h2 := Finset.mem_Icc.mp h.1
        simp only [A', B', max_le_iff, le_min_iff] at hA'B'; omega
      rw [ite_eq_right hnot, zero_mul]
    rw [hzero, norm_zero]; positivity

/-! ### 2. `HasLogSW` for `P₀`-rough truncated Möbius `μ_Z` -/

private theorem moebius_mul_char_factor_rough {v q c : ℕ} (hq1 : 1 ≤ q) (hc1 : 1 ≤ c)
    (χ₂ : DirichletCharacter ℂ (2 ^ v)) (χ : DirichletCharacter ℂ q) :
    ∃ ψ : DirichletCharacter ℂ (2 ^ v * q * c),
      ∀ m : ℕ,
        χ₂ ((c * m : ℕ) : ZMod (2 ^ v)) * ((moebius (c * m) : ℤ) : ℂ) * χ ((c * m : ℕ) : ZMod q) =
          (χ₂ (c : ZMod (2 ^ v)) * ((moebius c : ℤ) : ℂ) * χ (c : ZMod q)) *
            (ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ)) := by
  have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have hd1 : 2 ^ v ∣ 2 ^ v * q * c := ⟨q * c, by ring⟩
  have hd2 : q ∣ 2 ^ v * q * c := ⟨2 ^ v * c, by ring⟩
  have hd3 : c ∣ 2 ^ v * q * c := ⟨2 ^ v * q, by ring⟩
  have : NeZero (2 ^ v) := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero c := ⟨by omega⟩
  have : NeZero (2 ^ v * q * c) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)⟩
  let ψ : DirichletCharacter ℂ (2 ^ v * q * c) :=
    DirichletCharacter.changeLevel hd1 χ₂ *
    DirichletCharacter.changeLevel hd2 χ *
    DirichletCharacter.changeLevel hd3 (1 : DirichletCharacter ℂ c)
  refine ⟨ψ, fun m => ?_⟩
  by_cases hcop : Nat.Coprime m (2 ^ v * q * c)
  · have hcop1 : Nat.Coprime m (2 ^ v) := hcop.coprime_dvd_right hd1
    have hcop2 : Nat.Coprime m q := hcop.coprime_dvd_right hd2
    have hcop3 : Nat.Coprime m c := hcop.coprime_dvd_right hd3
    have hcl : ∀ (d : ℕ) [NeZero d] (hd : d ∣ 2 ^ v * q * c) (ξ : DirichletCharacter ℂ d),
        DirichletCharacter.changeLevel hd ξ (m : ZMod (2 ^ v * q * c)) = ξ (m : ZMod d) := by
      intro d _ hd ξ
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime m (2 ^ v * q * c)).mpr hcop
      rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd, hu, ZMod.cast_natCast hd]
    have hψm : ψ (m : ZMod (2 ^ v * q * c)) = χ₂ (m : ZMod (2 ^ v)) * χ (m : ZMod q) := by
      dsimp only [ψ]
      simp only [MulChar.mul_apply, hcl (2 ^ v) hd1 χ₂, hcl q hd2 χ, hcl c hd3 1]
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime m c).mpr hcop3), mul_one]
    have hμ : ((moebius (c * m) : ℤ) : ℂ) = ((moebius c : ℤ) : ℂ) * ((moebius m : ℤ) : ℂ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop3.symm]
      push_cast; rfl
    rw [hψm, hμ, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]; ring
  · have hψ0 : ψ (m : ZMod (2 ^ v * q * c)) = 0 :=
      MulChar.map_nonunit ψ (fun hu => hcop ((ZMod.isUnit_iff_coprime m (2 ^ v * q * c)).mp hu))
    rw [hψ0, zero_mul, mul_zero]
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hcop
    by_cases h1 : Nat.Coprime m (2 ^ v)
    · by_cases h2 : Nat.Coprime m q
      · have h3 : ¬ Nat.Coprime m c := fun h3 => hcop ⟨⟨h1, h2⟩, h3⟩
        have hμ0 : moebius (c * m) = 0 := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · simp
          · have hg : 1 < Nat.gcd m c := by
              have hpos := Nat.gcd_pos_of_pos_left c hmpos
              have hne : Nat.gcd m c ≠ 1 := h3; omega
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg.ne'
            have hp2 : p * p ∣ c * m := mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_right m c)) (dvd_trans hpg (Nat.gcd_dvd_left m c))
            exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun hsq => hp.not_isUnit (hsq p hp2))
        simp [hμ0]
      · have hχ0 : χ ((c * m : ℕ) : ZMod q) = 0 := by
          rw [Nat.cast_mul, map_mul, MulChar.map_nonunit χ (fun hu => h2 ((ZMod.isUnit_iff_coprime m q).mp hu)), mul_zero]
        rw [hχ0, mul_zero]
    · have hχ₂0 : χ₂ ((c * m : ℕ) : ZMod (2 ^ v)) = 0 := by
        rw [Nat.cast_mul, map_mul, MulChar.map_nonunit χ₂ (fun hu => h1 ((ZMod.isUnit_iff_coprime m (2 ^ v)).mp hu)), mul_zero]
      rw [hχ₂0, zero_mul, zero_mul]

set_option maxHeartbeats 800000 in
/-- Unconditional `HasLogSW` for `P₀`-rough dyadic truncated Möbius `μ_Z`
(`H ≥ X^(1/10)`, `4 ≤ P₀ ≤ (log X)^B_P`, ZERO GRH, ZERO Mertens!). -/
theorem exists_hasLogSW_moebius_rough_single (B_v B_L B_P : ℝ)
    (hBv : 0 < B_v) (hBL : 0 < B_L) (hBP : 0 < B_P) :
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (X v H A B P₀ : ℕ) (χ₂ : DirichletCharacter ℂ (2 ^ v)),
        X₀ ≤ (X : ℝ) →
        ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ B_v →
        (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (H : ℝ) →
        1 ≤ A → A ≤ B → B ≤ 2 * H → B ≤ X →
        4 ≤ P₀ → (P₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ B_P →
        HasLogSW H ((Real.log (X : ℝ)) ^ B_L)
          (fun k => if k ∈ Finset.Icc A B ∧ IsRough P₀ k then
            χ₂ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) := by
  let E_sw : ℝ := B_P + 8 * B_L + 4
  let Q_sw : ℝ := B_v + 5 * B_L + 2
  obtain ⟨C_sw, hCsw, hSW⟩ := uncond_sw_moebius_char E_sw Q_sw (by positivity) (by positivity)
  let C_rk : ℝ := 3 * B_P + 12 * B_L + 10
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp 20 ≤ x ∧
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 20) ∧
      96 * (Real.log x) ^ (B_v + 5 * B_L) ≤ ((1 / 20 : ℝ) * Real.log x) ^ Q_sw ∧
      16 * C_sw * (20 : ℝ) ^ E_sw ≤ (Real.log x) ^ (4 : ℝ) ∧
      8 * (Real.log x) ^ (8 * B_L) ≤ x ^ ((1 : ℝ) / 40) ∧
      (4 : ℝ) ≤ Real.log (Real.log x) ∧
      (160 * B_P * Real.log (Real.log x)) * (C_rk * Real.log (Real.log x) + 10) ≤ Real.log x := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp 20 ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ ((1 : ℝ) / 20) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually_ge_atTop 2
    have h3 : ∀ᶠ x : ℝ in atTop, 96 * (Real.log x) ^ (B_v + 5 * B_L) ≤ ((1 / 20 : ℝ) * Real.log x) ^ Q_sw := by
      have ht : Tendsto (fun x : ℝ => (Real.log x) ^ (2 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp Real.tendsto_log_atTop
      filter_upwards [ht.eventually_ge_atTop (96 * (20 : ℝ) ^ Q_sw), eventually_ge_atTop (Real.exp 2)] with x hx hxe
      have hlog : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
      rw [Real.mul_rpow (by norm_num) hlog.le]
      have hinv : ((1 / 20 : ℝ) ^ Q_sw) * (20 : ℝ) ^ Q_sw = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hpow : (Real.log x) ^ Q_sw = (Real.log x) ^ (B_v + 5 * B_L) * (Real.log x) ^ (2 : ℝ) := by
        rw [← Real.rpow_add hlog]
      rw [hpow]
      have hmul : 96 ≤ (1 / 20 : ℝ) ^ Q_sw * (Real.log x) ^ (2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ (1 / 20 : ℝ) ^ Q_sw by positivity)
        linarith [show (1 / 20 : ℝ) ^ Q_sw * (96 * (20 : ℝ) ^ Q_sw) = 96 by linear_combination 96 * hinv]
      nlinarith [mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hlog.le (B_v + 5 * B_L))]
    have h4 : ∀ᶠ x : ℝ in atTop, 16 * C_sw * (20 : ℝ) ^ E_sw ≤ (Real.log x) ^ (4 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4)).comp Real.tendsto_log_atTop).eventually_ge_atTop _
    have h5 : ∀ᶠ x : ℝ in atTop, 8 * (Real.log x) ^ (8 * B_L) ≤ x ^ ((1 : ℝ) / 40) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (8 * B_L) (show (0 : ℝ) < 1 / 40 by norm_num)).bound
        (show (0 : ℝ) < 1 / 8 by norm_num)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _), Real.norm_of_nonneg (by positivity)] at hx
      linarith only [hx]
    have hll : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have h6 : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ Real.log (Real.log x) := hll.eventually_ge_atTop 4
    have h7 : ∀ᶠ x : ℝ in atTop,
        (160 * B_P * Real.log (Real.log x)) * (C_rk * Real.log (Real.log x) + 10) ≤ Real.log x := by
      have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto Real.tendsto_log_atTop
      have hbd := ho.bound (show 0 < 1 / (160 * B_P * (C_rk + 10)) by positivity)
      filter_upwards [hbd, h6, eventually_ge_atTop (Real.exp 20)] with x hx hll4 hx20
      have hlogx : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have hll_pos : 0 < Real.log (Real.log x) := by linarith
      simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hll_pos.le _),
        Real.rpow_one, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log x)] at hx
      have hsq : (Real.log (Real.log x)) ^ (2 : ℝ) = (Real.log (Real.log x)) ^ 2 := by
        exact_mod_cast Real.rpow_natCast (Real.log (Real.log x)) 2
      rw [hsq] at hx
      have hpoly : (160 * B_P * Real.log (Real.log x)) * (C_rk * Real.log (Real.log x) + 10) ≤
          (160 * B_P * (C_rk + 10)) * (Real.log (Real.log x)) ^ 2 := by
        have h1' : C_rk * Real.log (Real.log x) + 10 ≤ (C_rk + 10) * Real.log (Real.log x) := by nlinarith
        have h2' := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ 160 * B_P * Real.log (Real.log x) by positivity)
        linarith only [h2', show (160 * B_P * Real.log (Real.log x)) * ((C_rk + 10) * Real.log (Real.log x)) =
          (160 * B_P * (C_rk + 10)) * (Real.log (Real.log x)) ^ 2 by ring]
      have hm := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ 160 * B_P * (C_rk + 10) by positivity)
      have hs : (160 * B_P * (C_rk + 10)) * (1 / (160 * B_P * (C_rk + 10)) * Real.log x) = Real.log x := by
        have hden : 160 * B_P * (C_rk + 10) ≠ 0 := by positivity
        rw [one_div, ← mul_assoc, mul_inv_cancel₀ hden, one_mul]
      linarith only [hpoly, hm, hs]
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7 using
      ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 20), le_max_right _ _, ?_⟩
  intro X v H A B P₀ χ₂ hXX₀ hv_le hH_lo hA1 hAB hB2H hBX hP4 hPle
  obtain ⟨hXe20, hX20_ge2, hQ_dom, hCsw_dom, h8L_le, hll4, hrk_dom⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hXX₀)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hXe20
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
  have hlogX_ge20 : 20 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hXe20
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  let L : ℝ := (Real.log (X : ℝ)) ^ B_L
  have hL1 : 1 ≤ L := Real.one_le_rpow (by linarith) hBL.le
  have hL_pos : 0 < L := by linarith
  have hL4 : L ^ 4 = (Real.log (X : ℝ)) ^ (4 * B_L) := by
    dsimp only [L]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
  have hL8 : L ^ 8 = (Real.log (X : ℝ)) ^ (8 * B_L) := by
    dsimp only [L]; rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
  intro L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  let A' := max L₁ A
  let B' := min R₁ (min B (Nat.sqrt X))
  by_cases hA'B' : A' ≤ B'
  · have hA'1 : 1 ≤ A' := le_trans hA1 (le_max_right L₁ A)
    have hB'_2H : B' ≤ 2 * H := (min_le_right _ _).trans ((min_le_left _ _).trans hB2H)
    have hfilt :
        ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
          (if k ∈ Finset.Icc A B ∧ IsRough P₀ k then
            χ₂ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) *
            χ (k : ZMod q) =
        ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
          (((if IsRough P₀ k then (1 : ℤ) else 0) * (moebius k : ℤ) : ℤ) : ℂ) *
            (χ₂ (k : ZMod (2 ^ v)) * χ (k : ZMod q)) := by
      have h1 :
          ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
            (if k ∈ Finset.Icc A B ∧ IsRough P₀ k then
              χ₂ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) *
              χ (k : ZMod q) =
          ∑ k ∈ ((Finset.Icc L₁ R₁).filter (fun k => c ∣ k)).filter (fun k => k ∈ Finset.Icc A B ∧ k ≤ Nat.sqrt X),
            (((if IsRough P₀ k then (1 : ℤ) else 0) * (moebius k : ℤ) : ℤ) : ℂ) *
              (χ₂ (k : ZMod (2 ^ v)) * χ (k : ZMod q)) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkI : k ∈ Finset.Icc A B
        · by_cases hksq : k ≤ Nat.sqrt X
          · have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k = (moebius k : ℝ) := by
              change (if k ≤ Nat.sqrt X then (moebius k : ℝ) else 0) = _; rw [ite_eq_left hksq]
            by_cases hkr : IsRough P₀ k
            · rw [ite_eq_left ⟨hkI, hksq⟩, ite_eq_left hkr, ite_eq_left ⟨hkI, hkr⟩, htm]; push_cast; ring
            · rw [ite_eq_left ⟨hkI, hksq⟩, ite_eq_right hkr, ite_eq_right (fun h => hkr h.2)]; simp
          · rw [ite_eq_right (fun h => hksq h.2)]
            by_cases hkr : IsRough P₀ k
            · have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k = 0 := by
                change (if k ≤ Nat.sqrt X then (moebius k : ℝ) else 0) = 0; rw [ite_eq_right hksq]
              rw [ite_eq_left ⟨hkI, hkr⟩, htm]; simp
            · rw [ite_eq_right (fun h => hkr h.2)]; simp
        · rw [ite_eq_right (fun h => hkI h.1), ite_eq_right (fun h => hkI h.1), zero_mul]
      rw [h1]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, A', B', max_le_iff, le_min_iff]; omega
    rw [hfilt]
    -- Apply exact convolution identity `(1_{IsSmooth P₀} * μ)(k) = 1_{IsRough P₀}(k) * μ(k)` and swap sums!
    have hexp :
        ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
          (((if IsRough P₀ k then (1 : ℤ) else 0) * (moebius k : ℤ) : ℤ) : ℂ) *
            (χ₂ (k : ZMod (2 ^ v)) * χ (k : ZMod q)) =
        ∑ u ∈ (Finset.Icc 1 B').filter (IsSmooth P₀),
          (χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)) *
            ∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => (c / Nat.gcd c u) ∣ m),
              χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q) := by
      have hstep1 :
          ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
            (((if IsRough P₀ k then (1 : ℤ) else 0) * (moebius k : ℤ) : ℤ) : ℂ) *
              (χ₂ (k : ZMod (2 ^ v)) * χ (k : ZMod q)) =
          ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
            ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1 ∈ (Finset.Icc 1 B').filter (IsSmooth P₀)),
              (χ₂ (p.1 : ZMod (2 ^ v)) * χ (p.1 : ZMod q)) *
                (χ₂ (p.2 : ZMod (2 ^ v)) * ((moebius p.2 : ℤ) : ℂ) * χ (p.2 : ZMod q)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := hA'1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hkB : k ≤ B' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        rw [← isSmooth_conv_moebius_eq P₀ k hk1, Int.cast_sum, Finset.sum_mul]
        have hcongr : ∀ p ∈ k.divisorsAntidiagonal,
            (((if IsSmooth P₀ p.1 then (1 : ℤ) else 0) * (moebius p.2 : ℤ) : ℤ) : ℂ) *
              (χ₂ (k : ZMod (2 ^ v)) * χ (k : ZMod q)) =
            (if p.1 ∈ (Finset.Icc 1 B').filter (IsSmooth P₀) then
              (χ₂ (p.1 : ZMod (2 ^ v)) * χ (p.1 : ZMod q)) *
                (χ₂ (p.2 : ZMod (2 ^ v)) * ((moebius p.2 : ℤ) : ℂ) * χ (p.2 : ZMod q))
             else 0) := by
          intro p hp
          have hmul : p.1 * p.2 = k := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hp1_pos : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega
          have hp2_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
          have hp1_le : p.1 ≤ B' := (Nat.le_mul_of_pos_right p.1 hp2_pos).trans (hmul.le.trans hkB)
          have hmem_iff : p.1 ∈ (Finset.Icc 1 B').filter (IsSmooth P₀) ↔ IsSmooth P₀ p.1 := by
            simp only [Finset.mem_filter, Finset.mem_Icc, hp1_pos, hp1_le, true_and]
          by_cases hsm : IsSmooth P₀ p.1
          · rw [ite_eq_left hsm, ite_eq_left (hmem_iff.mpr hsm), ← hmul, Nat.cast_mul, Nat.cast_mul,
              map_mul, map_mul]; push_cast; ring
          · rw [ite_eq_right hsm, ite_eq_right (fun h => hsm (hmem_iff.mp h))]; simp
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      rw [hstep1]
      have hstep2 :
          ∑ u ∈ (Finset.Icc 1 B').filter (IsSmooth P₀),
            (χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)) *
              ∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => (c / Nat.gcd c u) ∣ m),
                χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q) =
          ∑ u ∈ (Finset.Icc 1 B').filter (IsSmooth P₀),
            ∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => (c / Nat.gcd c u) ∣ m),
              (χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)) *
                (χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q)) :=
        Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      rw [hstep2,
        ← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ × ℕ =>
          (χ₂ (x.2.1 : ZMod (2 ^ v)) * χ (x.2.1 : ZMod q)) *
            (χ₂ (x.2.2 : ZMod (2 ^ v)) * ((moebius x.2.2 : ℤ) : ℂ) * χ (x.2.2 : ZMod q))),
        ← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ =>
          (χ₂ (x.1 : ZMod (2 ^ v)) * χ (x.1 : ZMod q)) *
            (χ₂ (x.2 : ZMod (2 ^ v)) * ((moebius x.2 : ℤ) : ℂ) * χ (x.2 : ZMod q)))]
      refine Finset.sum_bij (fun x _ => (⟨x.2.1, x.2.2⟩ : (u : ℕ) × ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨k, ⟨u, m⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
        obtain ⟨⟨⟨hAk, hkB⟩, hck⟩, ⟨hum, hk0⟩, ⟨hu1, huB⟩, husm⟩ := hx
        have hlo : (A' + u - 1) / u ≤ m := by
          rw [Nat.div_le_iff_le_mul_add_pred hu1, Nat.add_sub_assoc hu1]; linarith [mul_comm u m]
        have hhi : m ≤ B' / u := (Nat.le_div_iff_mul_le hu1).mpr (by linarith [mul_comm u m])
        have hdvd : (c / Nat.gcd c u) ∣ m := by
          have hgpos : 0 < Nat.gcd c u := Nat.gcd_pos_of_pos_left u hc1
          have hcm : Nat.gcd c u * (c / Nat.gcd c u) ∣ Nat.gcd c u * ((u / Nat.gcd c u) * m) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left c u), ← mul_assoc,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right c u), hum]; exact hck
          exact (Nat.coprime_div_gcd_div_gcd hgpos).dvd_of_dvd_mul_left
            ((mul_dvd_mul_iff_left hgpos.ne').mp hcm)
        exact ⟨⟨⟨hu1, huB⟩, husm⟩, ⟨hlo, hhi⟩, hdvd⟩
      · rintro ⟨k₁, ⟨u₁, m₁⟩⟩ hx₁ ⟨k₂, ⟨u₂, m₂⟩⟩ hx₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; obtain ⟨rfl, rfl⟩ := heq
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
        have hk : k₁ = k₂ := hx₁.2.1.1.symm.trans hx₂.2.1.1; subst hk; rfl
      · rintro ⟨u, m⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hy
        obtain ⟨⟨⟨hu1, huB⟩, husm⟩, ⟨hlo, hhi⟩, hdvd⟩ := hy
        have hAum : A' ≤ u * m := by
          have h1 := (Nat.div_le_iff_le_mul_add_pred hu1).mp hlo
          rw [Nat.add_sub_assoc hu1] at h1; linarith [mul_comm u m]
        have humB : u * m ≤ B' := by have := (Nat.le_div_iff_mul_le hu1).mp hhi; linarith [mul_comm u m]
        have hcum : c ∣ u * m := by
          have h1 : Nat.gcd c u * (c / Nat.gcd c u) ∣ u * m := mul_dvd_mul (Nat.gcd_dvd_right c u) hdvd
          rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left c u)] at h1
        refine ⟨⟨u * m, (u, m)⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
        exact ⟨⟨⟨hAum, humB⟩, hcum⟩, ⟨trivial, by omega⟩, ⟨hu1, huB⟩, husm⟩
    rw [hexp]
    let U_cut : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 40)⌋₊
    let Sm := (Finset.Icc 1 B').filter (IsSmooth P₀)
    rw [← Finset.sum_filter_add_sum_filter_not Sm (fun u => u ≤ U_cut)]
    refine (norm_add_le _ _).trans ?_
    -- Part 1: Small `u ≤ U_cut` via `uncond_sw_moebius_char` + telescoping `sum_isSmooth_inv_le`!
    have hSmallU :
        ‖∑ u ∈ Sm.filter (fun u => u ≤ U_cut),
          (χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)) *
            ∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => (c / Nat.gcd c u) ∣ m),
              χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q)‖ ≤
        ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
      have hper_u : ∀ u ∈ Sm.filter (fun u => u ≤ U_cut),
          ‖(χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)) *
            ∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => (c / Nat.gcd c u) ∣ m),
              χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q)‖ ≤
          (4 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) *
            ((Nat.gcd c u : ℝ) / (u : ℝ)) + 2 * (X : ℝ) ^ ((1 : ℝ) / 20) := by
        intro u hu
        have huI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        have hu1 : 1 ≤ u := huI.1
        rw [norm_mul]
        have hfac : ‖χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (χ₂.norm_le_one _)).trans (χ.norm_le_one _)
        refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ?_
        let g := Nat.gcd c u
        let c' := c / g
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left u hc1
        have hc'_pos : 1 ≤ c' := Nat.div_pos (Nat.le_of_dvd hc1 (Nat.gcd_dvd_left c u)) hg_pos
        let L_u := (A' + u - 1) / u
        let R_u := B' / u
        let M₁ := (L_u + c' - 1) / c'
        let M₂ := R_u / c'
        by_cases hM : M₁ ≤ M₂
        · have hLu1 : 1 ≤ L_u := Nat.div_pos (by omega) hu1
          have hM₁_ge1 : 1 ≤ M₁ := Nat.div_pos (by omega) hc'_pos
          obtain ⟨ψ, hψ⟩ := moebius_mul_char_factor_rough (by omega : 1 ≤ q) hc'_pos χ₂ χ
          have hreidx :
              ∑ m ∈ (Finset.Icc L_u R_u).filter (fun m => c' ∣ m),
                χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q) =
              (χ₂ (c' : ZMod (2 ^ v)) * ((moebius c' : ℤ) : ℂ) * χ (c' : ZMod q)) *
                ∑ t ∈ Finset.Icc M₁ M₂, ψ (t : ZMod (2 ^ v * q * c')) * ((moebius t : ℤ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun m _ => m / c') ?_ ?_ ?_ ?_
            · intro m hm
              obtain ⟨hI, ⟨t, rfl⟩⟩ := Finset.mem_filter.mp hm
              rw [Nat.mul_div_cancel_left t hc'_pos]
              refine Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hc'_pos).mpr (by linarith [mul_comm c' t, (Finset.mem_Icc.mp hI).2])⟩
              dsimp only [M₁]; rw [Nat.div_le_iff_le_mul_add_pred hc'_pos, Nat.add_sub_assoc hc'_pos]
              linarith [mul_comm c' t, (Finset.mem_Icc.mp hI).1]
            · intro m₁ hm₁ m₂ hm₂ h
              rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, h]
            · intro t ht
              obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
              refine ⟨c' * t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨t, rfl⟩⟩, Nat.mul_div_cancel_left t hc'_pos⟩
              · have h1 := (Nat.div_le_iff_le_mul_add_pred hc'_pos).mp ht1
                rw [Nat.add_sub_assoc hc'_pos] at h1; linarith [mul_comm c' t]
              · have := (Nat.le_div_iff_mul_le hc'_pos).mp ht2; linarith
            · intro m hm
              have hm_eq : c' * (m / c') = m := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
              have := hψ (m / c'); rwa [hm_eq] at this
          rw [hreidx, norm_mul]
          have hfac2 : ‖χ₂ (c' : ZMod (2 ^ v)) * ((moebius c' : ℤ) : ℂ) * χ (c' : ZMod q)‖ ≤ 1 := by
            rw [norm_mul, norm_mul, Complex.norm_intCast]
            have hmu1 : |(moebius c' : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c')
            exact (mul_le_of_le_one_left (norm_nonneg _)
              ((mul_le_of_le_one_left (abs_nonneg _) (χ₂.norm_le_one _)).trans hmu1)).trans (χ.norm_le_one _)
          refine (mul_le_of_le_one_left (norm_nonneg _) hfac2).trans ?_
          have hsplit : ∑ t ∈ Finset.Icc M₁ M₂, ψ (t : ZMod (2 ^ v * q * c')) * ((moebius t : ℤ) : ℂ) =
              (∑ t ∈ Finset.Icc 1 M₂, ψ (t : ZMod (2 ^ v * q * c')) * ((moebius t : ℤ) : ℂ)) -
              (∑ t ∈ Finset.Icc 1 (M₁ - 1), ψ (t : ZMod (2 ^ v * q * c')) * ((moebius t : ℤ) : ℂ)) := by
            have hpart : Finset.Icc 1 M₂ = Finset.Icc 1 (M₁ - 1) ∪ Finset.Icc M₁ M₂ := by
              ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj : Disjoint (Finset.Icc 1 (M₁ - 1)) (Finset.Icc M₁ M₂) := by
              rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            rw [hpart, Finset.sum_union hdisj]; ring
          have hM₂_le : (M₂ : ℝ) ≤ (2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) / (u : ℝ)) := by
            have hmul_cg : (g : ℝ) * (c' : ℝ) = (c : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left c u)
            have hc'_posR : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'_pos
            have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
            have hdiv : M₂ ≤ B' / (u * c') := by dsimp only [M₂, R_u]; rw [Nat.div_div_eq_div_mul]
            calc (M₂ : ℝ) ≤ ((B' / (u * c') : ℕ) : ℝ) := by exact_mod_cast hdiv
              _ ≤ (B' : ℝ) / ((u * c' : ℕ) : ℝ) := Nat.cast_div_le
              _ ≤ (2 * (H : ℝ)) / ((u : ℝ) * (c' : ℝ)) := by rw [Nat.cast_mul]; gcongr; exact_mod_cast hB'_2H
              _ = (2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) / (u : ℝ)) := by
                  field_simp [hc_pos.ne', hu_posR.ne', hc'_posR.ne']; linarith [show (2 * (H : ℝ)) * (c : ℝ) = (2 * (H : ℝ)) * ((g : ℝ) * (c' : ℝ)) by rw [hmul_cg]]
          have hpref : ∀ M : ℕ, (M : ℝ) ≤ (2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) / (u : ℝ)) →
              ‖∑ t ∈ Finset.Icc 1 M, ψ (t : ZMod (2 ^ v * q * c')) * ((moebius t : ℤ) : ℂ)‖ ≤
              (2 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) *
                ((g : ℝ) / (u : ℝ)) + (X : ℝ) ^ ((1 : ℝ) / 20) := by
            intro M hM_le
            by_cases hMbig : (X : ℝ) ^ ((1 : ℝ) / 20) ≤ (M : ℝ)
            · have hM2 : (2 : ℝ) ≤ (M : ℝ) := hX20_ge2.trans hMbig
              have hlogM : (1 / 20 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M : ℝ) := by
                calc (1 / 20 : ℝ) * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ ((1 : ℝ) / 20)) := (Real.log_rpow hXpos _).symm
                  _ ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hMbig
              have hc'_le_L4 : (c' : ℝ) ≤ L ^ 4 :=
                (by exact_mod_cast Nat.div_le_self c g : (c' : ℝ) ≤ (c : ℝ)).trans hcL
              have hmod_le : ((2 ^ v * q * c' : ℕ) : ℝ) ≤ (Real.log (M : ℝ)) ^ Q_sw := by
                have h1 : ((2 ^ v * q * c' : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ (B_v + 5 * B_L) := by
                  rw [Nat.cast_mul, Nat.cast_mul]
                  have hL5 : L * L ^ 4 = (Real.log (X : ℝ)) ^ (5 * B_L) := by
                    rw [hL4]; dsimp only [L]; rw [← Real.rpow_add hlogX_pos]; congr 1; ring
                  calc ((2 ^ v : ℕ) : ℝ) * (q : ℝ) * (c' : ℝ)
                      ≤ (96 * (Real.log (X : ℝ)) ^ B_v) * L * L ^ 4 := by gcongr
                    _ = 96 * ((Real.log (X : ℝ)) ^ B_v * (L * L ^ 4)) := by ring
                    _ = 96 * (Real.log (X : ℝ)) ^ (B_v + 5 * B_L) := by rw [hL5, ← Real.rpow_add hlogX_pos]
                exact h1.trans (hQ_dom.trans (Real.rpow_le_rpow (by positivity) hlogM (by positivity)))
              have hsw := hSW (M : ℝ) (2 ^ v * q * c') ψ hM2
                (Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow v 2 (by decide)) (by omega)) hc'_pos) hmod_le
              rw [Nat.floor_natCast] at hsw
              have hpow_lb : ((1 / 20 : ℝ) * Real.log (X : ℝ)) ^ E_sw ≤ (Real.log (M : ℝ)) ^ E_sw :=
                Real.rpow_le_rpow (by positivity) hlogM (by positivity)
              have hinv20 : ((1 / 20 : ℝ) ^ E_sw)⁻¹ = (20 : ℝ) ^ E_sw := by
                rw [← Real.inv_rpow (by norm_num)]; norm_num
              have hbound : C_sw * (M : ℝ) / (Real.log (M : ℝ)) ^ E_sw ≤
                  (2 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) * ((g : ℝ) / (u : ℝ)) := by
                calc C_sw * (M : ℝ) / (Real.log (M : ℝ)) ^ E_sw
                    ≤ C_sw * ((2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) / (u : ℝ))) / ((1 / 20 : ℝ) * Real.log (X : ℝ)) ^ E_sw :=
                      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hM_le hCsw.le) (by positivity) hpow_lb
                  _ = (2 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) * ((g : ℝ) / (u : ℝ)) := by
                      rw [Real.mul_rpow (by norm_num) hlogX_pos.le, div_mul_eq_div_div, div_eq_mul_inv (C_sw * _), hinv20]; ring
              linarith only [hsw, hbound, show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 20) by positivity]
            · have htriv : ‖∑ t ∈ Finset.Icc 1 M, ψ (t : ZMod (2 ^ v * q * c')) * ((moebius t : ℤ) : ℂ)‖ ≤ (M : ℝ) := by
                calc _ ≤ ∑ t ∈ Finset.Icc 1 M, ‖ψ (t : ZMod (2 ^ v * q * c')) * ((moebius t : ℤ) : ℂ)‖ := norm_sum_le _ _
                  _ ≤ ∑ _t ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
                      rw [norm_mul, Complex.norm_intCast]
                      have hmu : |(moebius t : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t)
                      exact (mul_le_of_le_one_left (abs_nonneg _) (ψ.norm_le_one _)).trans hmu
                  _ = (M : ℝ) := by simp [Nat.card_Icc]
              linarith only [htriv, not_le.mp hMbig,
                show (0 : ℝ) ≤ (2 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) *
                  ((g : ℝ) / (u : ℝ)) by positivity]
          rw [hsplit]
          have h1 := hpref M₂ hM₂_le
          have h2 := hpref (M₁ - 1) ((by exact_mod_cast (by omega : M₁ - 1 ≤ M₂) : ((M₁ - 1 : ℕ) : ℝ) ≤ (M₂ : ℝ)).trans hM₂_le)
          dsimp only [g] at h1 h2
          refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        · have hempty : (Finset.Icc L_u R_u).filter (fun m => c' ∣ m) = ∅ := by
            ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
            rintro ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩
            have ht1 : M₁ ≤ t := by
              dsimp only [M₁]; rw [Nat.div_le_iff_le_mul_add_pred hc'_pos, Nat.add_sub_assoc hc'_pos]
              linarith [mul_comm c' t]
            have ht2 : t ≤ M₂ := (Nat.le_div_iff_mul_le hc'_pos).mpr (by linarith [mul_comm c' t])
            omega
          rw [hempty, Finset.sum_empty, norm_zero]; positivity
      have hsum_gcd : ∑ u ∈ Sm.filter (fun u => u ≤ U_cut), ((Nat.gcd c u : ℝ) / (u : ℝ)) ≤ (c : ℝ) * (P₀ : ℝ) := by
        have hsub1 : Sm.filter (fun u => u ≤ U_cut) ⊆ Sm := Finset.filter_subset _ _
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity).trans ?_
        have hle_div : ∀ u ∈ Sm, (Nat.gcd c u : ℝ) / (u : ℝ) ≤
            ∑ g ∈ c.divisors, if g ∣ u then (g : ℝ) / (u : ℝ) else 0 := by
          intro u _
          have hmem : Nat.gcd c u ∈ c.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left c u, by omega⟩
          have hsingle := Finset.single_le_sum (f := fun g => if g ∣ u then (g : ℝ) / (u : ℝ) else 0)
            (fun g _ => by split_ifs <;> positivity) hmem
          rwa [ite_eq_left (Nat.gcd_dvd_right c u)] at hsingle
        calc ∑ u ∈ Sm, (Nat.gcd c u : ℝ) / (u : ℝ)
            ≤ ∑ u ∈ Sm, ∑ g ∈ c.divisors, if g ∣ u then (g : ℝ) / (u : ℝ) else 0 := Finset.sum_le_sum hle_div
          _ = ∑ g ∈ c.divisors, ∑ u ∈ Sm.filter (fun u => g ∣ u), (g : ℝ) / (u : ℝ) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => (Finset.sum_filter _ _).symm
          _ ≤ ∑ g ∈ c.divisors, (P₀ : ℝ) := by
              refine Finset.sum_le_sum fun g hg => ?_
              have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
              have hreidx_g : ∑ u ∈ Sm.filter (fun u => g ∣ u), (g : ℝ) / (u : ℝ) ≤
                  ∑ u' ∈ Sm, (1 : ℝ) / (u' : ℝ) := by
                have hinj : Set.InjOn (fun u => u / g) ↑(Sm.filter (fun u => g ∣ u)) := by
                  intro u₁ hu₁ u₂ hu₂ h; dsimp only at h
                  rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2, h]
                have hterm_eq : ∀ u ∈ Sm.filter (fun u => g ∣ u), (g : ℝ) / (u : ℝ) = (1 : ℝ) / ((u / g : ℕ) : ℝ) := by
                  intro u hu
                  have hdvd := (Finset.mem_filter.mp hu).2
                  have hu1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
                  have hdiv1 : 1 ≤ u / g := Nat.div_pos (Nat.le_of_dvd hu1 hdvd) hg1
                  have hmul : (g : ℝ) * ((u / g : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
                  rw [← hmul]; field_simp [show (g : ℝ) ≠ 0 by positivity, show ((u / g : ℕ) : ℝ) ≠ 0 by positivity]
                rw [Finset.sum_congr rfl hterm_eq,
                  ← Finset.sum_image (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ)) hinj]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro u' hu'
                rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
                obtain ⟨huSm, hgu⟩ := Finset.mem_filter.mp hu
                obtain ⟨huI, hu1, husm⟩ := Finset.mem_filter.mp huSm
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu1 hgu) hg1,
                  (Nat.div_le_self u g).trans (Finset.mem_Icc.mp huI).2⟩,
                  Nat.div_pos (Nat.le_of_dvd hu1 hgu) hg1, fun p hp hpd => husm p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hgu))⟩
              exact hreidx_g.trans (sum_isSmooth_inv_le P₀ B' (by omega))
          _ = (c.divisors.card : ℝ) * (P₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (c : ℝ) * (P₀ : ℝ) := by
              have hc_le : c.divisors.card ≤ c :=
                (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
                  ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hc1 (Nat.dvd_of_mem_divisors hd)⟩)).trans
                  (by rw [Nat.card_Icc, Nat.add_sub_cancel])
              gcongr
      have hcard_u : ((Sm.filter (fun u => u ≤ U_cut)).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 40) := by
        have hsub : Sm.filter (fun u => u ≤ U_cut) ⊆ Finset.Icc 1 U_cut := fun u hu => by
          obtain ⟨huSm, hule⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp huSm).1).1, hule⟩
        have hc_le : (Sm.filter (fun u => u ≤ U_cut)).card ≤ U_cut :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
        exact (by exact_mod_cast hc_le : _ ≤ (U_cut : ℝ)).trans (Nat.floor_le (by positivity))
      have hterm1 : (4 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) * ((c : ℝ) * (P₀ : ℝ)) ≤
          ((H : ℝ) / (c : ℝ)) / (4 * L ^ 4) := by
        have hE_split : (Real.log (X : ℝ)) ^ E_sw = (Real.log (X : ℝ)) ^ B_P * L ^ 8 * (Real.log (X : ℝ)) ^ (4 : ℝ) := by
          dsimp only [E_sw]; rw [Real.rpow_add hlogX_pos, Real.rpow_add hlogX_pos, ← hL8]
        have hcL4 : (c : ℝ) * L ^ 4 ≤ L ^ 8 := by
          calc (c : ℝ) * L ^ 4 ≤ L ^ 4 * L ^ 4 := mul_le_mul_of_nonneg_right hcL (by positivity)
            _ = L ^ 8 := by ring
        rw [le_div_iff₀ (by positivity)]
        calc (4 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) * ((c : ℝ) * (P₀ : ℝ)) * (4 * L ^ 4)
            = ((16 * C_sw * (20 : ℝ) ^ E_sw) * (P₀ : ℝ) * ((c : ℝ) * L ^ 4)) /
                ((Real.log (X : ℝ)) ^ B_P * L ^ 8 * (Real.log (X : ℝ)) ^ (4 : ℝ)) * ((H : ℝ) / (c : ℝ)) := by
              rw [hE_split]; ring
          _ ≤ (((Real.log (X : ℝ)) ^ (4 : ℝ)) * (Real.log (X : ℝ)) ^ B_P * L ^ 8) /
                ((Real.log (X : ℝ)) ^ B_P * L ^ 8 * (Real.log (X : ℝ)) ^ (4 : ℝ)) * ((H : ℝ) / (c : ℝ)) := by gcongr
          _ = (H : ℝ) / (c : ℝ) := by
              field_simp [show (Real.log (X : ℝ)) ^ B_P ≠ 0 by positivity,
                show L ^ 8 ≠ 0 by positivity, show (Real.log (X : ℝ)) ^ (4 : ℝ) ≠ 0 by positivity]
      have hterm2 : (X : ℝ) ^ ((1 : ℝ) / 40) * (2 * (X : ℝ) ^ ((1 : ℝ) / 20)) ≤ ((H : ℝ) / (c : ℝ)) / (4 * L ^ 4) := by
        rw [div_div, le_div_iff₀ (by positivity)]
        have hcL8 : (c : ℝ) * (4 * L ^ 4) ≤ 4 * (Real.log (X : ℝ)) ^ (8 * B_L) := by
          rw [← hL8]; calc (c : ℝ) * (4 * L ^ 4) ≤ L ^ 4 * (4 * L ^ 4) := mul_le_mul_of_nonneg_right hcL (by positivity)
            _ = 4 * L ^ 8 := by ring
        calc (X : ℝ) ^ ((1 : ℝ) / 40) * (2 * (X : ℝ) ^ ((1 : ℝ) / 20)) * ((c : ℝ) * (4 * L ^ 4))
            = (X : ℝ) ^ ((1 : ℝ) / 40) * (X : ℝ) ^ ((1 : ℝ) / 20) * (2 * ((c : ℝ) * (4 * L ^ 4))) := by ring
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 40) * (X : ℝ) ^ ((1 : ℝ) / 20) * (8 * (Real.log (X : ℝ)) ^ (8 * B_L)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hcL8]) (by positivity)
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 40) * (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ ((1 : ℝ) / 40) :=
              mul_le_mul_of_nonneg_left h8L_le (by positivity)
          _ = (X : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
          _ ≤ (H : ℝ) := hH_lo
      calc ‖∑ u ∈ Sm.filter (fun u => u ≤ U_cut), _‖
          ≤ ∑ u ∈ Sm.filter (fun u => u ≤ U_cut), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Sm.filter (fun u => u ≤ U_cut),
              ((4 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) *
                ((Nat.gcd c u : ℝ) / (u : ℝ)) + 2 * (X : ℝ) ^ ((1 : ℝ) / 20)) := Finset.sum_le_sum hper_u
        _ = (4 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) *
              (∑ u ∈ Sm.filter (fun u => u ≤ U_cut), (Nat.gcd c u : ℝ) / (u : ℝ)) +
            ((Sm.filter (fun u => u ≤ U_cut)).card : ℝ) * (2 * (X : ℝ) ^ ((1 : ℝ) / 20)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * C_sw * (20 : ℝ) ^ E_sw * ((H : ℝ) / (c : ℝ)) / (Real.log (X : ℝ)) ^ E_sw) * ((c : ℝ) * (P₀ : ℝ)) +
            (X : ℝ) ^ ((1 : ℝ) / 40) * (2 * (X : ℝ) ^ ((1 : ℝ) / 20)) := by gcongr
        _ ≤ ((H : ℝ) / (c : ℝ)) / (4 * L ^ 4) + ((H : ℝ) / (c : ℝ)) / (4 * L ^ 4) := by linarith only [hterm1, hterm2]
        _ = ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by ring
    -- Part 2: Large `u > U_cut` via elementary Rankin's trick at `σ = 1 / (4 * log P₀)`!
    have hLargeU :
        ‖∑ u ∈ Sm.filter (fun u => ¬ u ≤ U_cut),
          (χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)) *
            ∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => (c / Nat.gcd c u) ∣ m),
              χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q)‖ ≤
        ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
      let σ : ℝ := 1 / (4 * Real.log (P₀ : ℝ))
      have hlogP_pos : 0 < Real.log (P₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P₀))
      have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
      have hper_u : ∀ u ∈ Sm.filter (fun u => ¬ u ≤ U_cut),
          ‖(χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)) *
            ∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => (c / Nat.gcd c u) ∣ m),
              χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q)‖ ≤
          (2 * (H : ℝ) / (c : ℝ)) * (X : ℝ) ^ (-(σ / 40)) * ((Nat.gcd c u : ℝ) * (u : ℝ) ^ (-(1 - σ))) := by
        intro u hu
        have huI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        have hu1 : 1 ≤ u := huI.1
        have hu_gt : (X : ℝ) ^ ((1 : ℝ) / 40) < (u : ℝ) :=
          Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hu).2)
        rw [norm_mul]
        have hfac : ‖χ₂ (u : ZMod (2 ^ v)) * χ (u : ZMod q)‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (χ₂.norm_le_one _)).trans (χ.norm_le_one _)
        refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ?_
        let g := Nat.gcd c u
        let c' := c / g
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left u hc1
        have hc'_pos : 1 ≤ c' := Nat.div_pos (Nat.le_of_dvd hc1 (Nat.gcd_dvd_left c u)) hg_pos
        have hLu1 : 1 ≤ (A' + u - 1) / u := Nat.div_pos (by omega) hu1
        have hcnt : (((Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => c' ∣ m)).card : ℝ) ≤
            (2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) / (u : ℝ)) := by
          have hsub : (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => c' ∣ m) ⊆
              (Finset.Icc 1 (B' / u)).filter (fun m => c' ∣ m) := fun m hm => by
            obtain ⟨hI, hd⟩ := Finset.mem_filter.mp hm
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLu1.trans (Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2⟩, hd⟩
          have hbij : ((Finset.Icc 1 (B' / u)).filter (fun m => c' ∣ m)).card = (Finset.Icc 1 ((B' / u) / c')).card := by
            refine Finset.card_bij (fun m _ => m / c') ?_ ?_ ?_
            · intro m hm
              obtain ⟨hI, ⟨t, rfl⟩⟩ := Finset.mem_filter.mp hm
              rw [Nat.mul_div_cancel_left t hc'_pos]
              have ht1 : 1 ≤ t := by
                by_contra h0
                have ht0 : t = 0 := by omega
                subst ht0; simp at hI
              exact Finset.mem_Icc.mpr ⟨ht1, (Nat.le_div_iff_mul_le hc'_pos).mpr (by linarith [mul_comm c' t, (Finset.mem_Icc.mp hI).2])⟩
            · intro m₁ hm₁ m₂ hm₂ h
              rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, h]
            · intro t ht
              obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
              exact ⟨c' * t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                ⟨Nat.mul_pos hc'_pos ht1, (Nat.le_div_iff_mul_le hc'_pos).mp ht2 |> fun h => by linarith⟩, ⟨t, rfl⟩⟩,
                Nat.mul_div_cancel_left t hc'_pos⟩
          have hcard_le : ((Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => c' ∣ m)).card ≤ B' / (u * c') := by
            calc _ ≤ ((Finset.Icc 1 (B' / u)).filter (fun m => c' ∣ m)).card := Finset.card_le_card hsub
              _ = (B' / u) / c' := by rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
              _ = B' / (u * c') := Nat.div_div_eq_div_mul B' u c'
          have hmul_cg : (g : ℝ) * (c' : ℝ) = (c : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left c u)
          have hc'_posR : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'_pos
          have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
          calc (((Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => c' ∣ m)).card : ℝ)
              ≤ ((B' / (u * c') : ℕ) : ℝ) := by exact_mod_cast hcard_le
            _ ≤ (B' : ℝ) / ((u * c' : ℕ) : ℝ) := Nat.cast_div_le
            _ ≤ (2 * (H : ℝ)) / ((u : ℝ) * (c' : ℝ)) := by rw [Nat.cast_mul]; gcongr; exact_mod_cast hB'_2H
            _ = (2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) / (u : ℝ)) := by
                field_simp [hc_pos.ne', hu_posR.ne', hc'_posR.ne']
                linarith [show (2 * (H : ℝ)) * (c : ℝ) = (2 * (H : ℝ)) * ((g : ℝ) * (c' : ℝ)) by rw [hmul_cg]]
        have htriv : ‖∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => c' ∣ m),
              χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q)‖ ≤
            (((Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => c' ∣ m)).card : ℝ) := by
          calc _ ≤ ∑ m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => c' ∣ m),
                ‖χ₂ (m : ZMod (2 ^ v)) * ((moebius m : ℤ) : ℂ) * χ (m : ZMod q)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ (Finset.Icc ((A' + u - 1) / u) (B' / u)).filter (fun m => c' ∣ m), (1 : ℝ) :=
                Finset.sum_le_sum fun m _ => by
                  rw [norm_mul, norm_mul, Complex.norm_intCast]
                  have hmu : |(moebius m : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
                  exact (mul_le_of_le_one_left (norm_nonneg _)
                    ((mul_le_of_le_one_left (abs_nonneg _) (χ₂.norm_le_one _)).trans hmu)).trans (χ.norm_le_one _)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hu_rk : (1 : ℝ) / (u : ℝ) ≤ (X : ℝ) ^ (-(σ / 40)) * (u : ℝ) ^ (-(1 - σ)) := by
          have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
          have hpow_u : (1 : ℝ) / (u : ℝ) = (u : ℝ) ^ (-σ) * (u : ℝ) ^ (-(1 - σ)) := by
            rw [← Real.rpow_add hu_posR, show -σ + -(1 - σ) = -(1 : ℝ) by ring, Real.rpow_neg_one, one_div]
          have hX_sig : (u : ℝ) ^ (-σ) ≤ (X : ℝ) ^ (-(σ / 40)) := by
            have h1 : ((X : ℝ) ^ ((1 : ℝ) / 40)) ^ (-σ) = (X : ℝ) ^ (-(σ / 40)) := by
              rw [← Real.rpow_mul hXpos.le]; congr 1; ring
            rw [← h1, Real.rpow_neg hu_posR.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hu_gt.le hσ_pos.le)
          rw [hpow_u]; exact mul_le_mul_of_nonneg_right hX_sig (by positivity)
        calc _ ≤ (2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) / (u : ℝ)) := htriv.trans hcnt
          _ = (2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) * ((1 : ℝ) / (u : ℝ))) := by ring
          _ ≤ (2 * (H : ℝ) / (c : ℝ)) * ((g : ℝ) * ((X : ℝ) ^ (-(σ / 40)) * (u : ℝ) ^ (-(1 - σ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_rk (Nat.cast_nonneg g)) (by positivity)
          _ = (2 * (H : ℝ) / (c : ℝ)) * (X : ℝ) ^ (-(σ / 40)) * ((g : ℝ) * (u : ℝ) ^ (-(1 - σ))) := by ring
      have hsum_rk : ∑ u ∈ Sm.filter (fun u => ¬ u ≤ U_cut), (Nat.gcd c u : ℝ) * (u : ℝ) ^ (-(1 - σ)) ≤
          (c : ℝ) ^ 2 * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
        have hle_div : ∀ u ∈ Sm, (Nat.gcd c u : ℝ) * (u : ℝ) ^ (-(1 - σ)) ≤
            ∑ g ∈ c.divisors, if g ∣ u then (g : ℝ) * (u : ℝ) ^ (-(1 - σ)) else 0 := by
          intro u _
          have hmem : Nat.gcd c u ∈ c.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left c u, by omega⟩
          have hsingle := Finset.single_le_sum (f := fun g => if g ∣ u then (g : ℝ) * (u : ℝ) ^ (-(1 - σ)) else 0)
            (fun g _ => by split_ifs <;> positivity) hmem
          rwa [ite_eq_left (Nat.gcd_dvd_right c u)] at hsingle
        have hσ_le1 : σ ≤ 1 := by
          have hlogP1 : 1 ≤ Real.log (P₀ : ℝ) := by
            have h4 : Real.exp 1 ≤ (P₀ : ℝ) := by
              have : (4 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP4
              linarith [Real.exp_one_lt_d9]
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h4
          dsimp only [σ]; rw [div_le_one (by positivity)]; linarith
        calc ∑ u ∈ Sm, (Nat.gcd c u : ℝ) * (u : ℝ) ^ (-(1 - σ))
            ≤ ∑ u ∈ Sm, ∑ g ∈ c.divisors, if g ∣ u then (g : ℝ) * (u : ℝ) ^ (-(1 - σ)) else 0 := Finset.sum_le_sum hle_div
          _ = ∑ g ∈ c.divisors, ∑ u ∈ Sm.filter (fun u => g ∣ u), (g : ℝ) * (u : ℝ) ^ (-(1 - σ)) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => (Finset.sum_filter _ _).symm
          _ ≤ ∑ g ∈ c.divisors, (c : ℝ) * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3) := by
              refine Finset.sum_le_sum fun g hg => ?_
              have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
              have hgc : (g : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.le_of_dvd hc1 (Nat.dvd_of_mem_divisors hg)
              have hg_sig : (g : ℝ) ^ σ ≤ (c : ℝ) := by
                have h1 : (g : ℝ) ^ σ ≤ (g : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hg1) hσ_le1
                rw [Real.rpow_one] at h1; exact h1.trans hgc
              have hpt_g : ∀ u ∈ Sm.filter (fun u => g ∣ u),
                  (g : ℝ) * (u : ℝ) ^ (-(1 - σ)) ≤ (c : ℝ) * ((u / g : ℕ) : ℝ) ^ (-(1 - σ)) := by
                intro u hu
                have hdvd := (Finset.mem_filter.mp hu).2
                have hmul : (g : ℝ) * ((u / g : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
                rw [← hmul, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
                have hg_eq : (g : ℝ) * (g : ℝ) ^ (-(1 - σ)) = (g : ℝ) ^ σ := by
                  conv_lhs => lhs; rw [← Real.rpow_one (g : ℝ)]
                  rw [← Real.rpow_add (by exact_mod_cast hg1)]; congr 1; ring
                rw [hg_eq]; exact mul_le_mul_of_nonneg_right hg_sig (by positivity)
              have hinj : Set.InjOn (fun u => u / g) ↑(Sm.filter (fun u => g ∣ u)) := by
                intro u₁ hu₁ u₂ hu₂ h; dsimp only at h
                rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2, h]
              have hreidx_g : ∑ u ∈ Sm.filter (fun u => g ∣ u), ((u / g : ℕ) : ℝ) ^ (-(1 - σ)) ≤
                  ∑ u' ∈ Sm, (u' : ℝ) ^ (-(1 - σ)) := by
                rw [← Finset.sum_image (f := fun u' : ℕ => (u' : ℝ) ^ (-(1 - σ))) hinj]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro u' hu'
                rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
                obtain ⟨huSm, hgu⟩ := Finset.mem_filter.mp hu
                obtain ⟨huI, hu1, husm⟩ := Finset.mem_filter.mp huSm
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu1 hgu) hg1,
                  (Nat.div_le_self u g).trans (Finset.mem_Icc.mp huI).2⟩,
                  Nat.div_pos (Nat.le_of_dvd hu1 hgu) hg1, fun p hp hpd => husm p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hgu))⟩
              calc ∑ u ∈ Sm.filter (fun u => g ∣ u), (g : ℝ) * (u : ℝ) ^ (-(1 - σ))
                  ≤ ∑ u ∈ Sm.filter (fun u => g ∣ u), (c : ℝ) * ((u / g : ℕ) : ℝ) ^ (-(1 - σ)) :=
                    Finset.sum_le_sum hpt_g
                _ = (c : ℝ) * ∑ u ∈ Sm.filter (fun u => g ∣ u), ((u / g : ℕ) : ℝ) ^ (-(1 - σ)) := by rw [← Finset.mul_sum]
                _ ≤ (c : ℝ) * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3) :=
                    mul_le_mul_of_nonneg_left (hreidx_g.trans (sum_isSmooth_rpow_neg_le P₀ B' hP4)) (Nat.cast_nonneg c)
          _ = (c.divisors.card : ℝ) * ((c : ℝ) * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (c : ℝ) * ((c : ℝ) * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3)) := by
              have hc_le : c.divisors.card ≤ c :=
                (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
                  ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hc1 (Nat.dvd_of_mem_divisors hd)⟩)).trans
                  (by rw [Nat.card_Icc, Nat.add_sub_cancel])
              gcongr
          _ = (c : ℝ) ^ 2 * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3) := by ring
      have hdecay : (X : ℝ) ^ (-(σ / 40)) * ((c : ℝ) ^ 2 * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3)) ≤ 1 / (4 * L ^ 4) := by
        have hlogP_le : Real.log (P₀ : ℝ) ≤ B_P * Real.log (Real.log (X : ℝ)) := by
          calc Real.log (P₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ B_P) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < P₀)) hPle
            _ = B_P * Real.log (Real.log (X : ℝ)) := Real.log_rpow hlogX_pos B_P
        have hX_exp : (X : ℝ) ^ (-(σ / 40)) = Real.exp (-(Real.log (X : ℝ) / (160 * Real.log (P₀ : ℝ)))) := by
          rw [Real.rpow_def_of_pos hXpos]; congr 1; dsimp only [σ]; ring
        have hcrk_le : C_rk * Real.log (Real.log (X : ℝ)) + 10 ≤ Real.log (X : ℝ) / (160 * Real.log (P₀ : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 160 * Real.log (P₀ : ℝ) ≤ 160 * B_P * Real.log (Real.log (X : ℝ)) := by linarith only [hlogP_le]
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ C_rk * Real.log (Real.log (X : ℝ)) + 10 by positivity)
          linarith only [h2, hrk_dom]
        have hX_tiny : (X : ℝ) ^ (-(σ / 40)) ≤ Real.exp (-10) * (Real.log (X : ℝ)) ^ (-C_rk) := by
          rw [hX_exp, Real.rpow_def_of_pos hlogX_pos, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_; linarith only [hcrk_le]
        have h12e3 : 12 * Real.exp 3 ≤ Real.exp 10 := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have he7 : (12 : ℝ) ≤ Real.exp 7 := by
            calc (12 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
              _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he2 7
              _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
          have hadd : Real.exp 10 = Real.exp 7 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
          rw [hadd]; exact mul_le_mul_of_nonneg_right he7 (Real.exp_pos 3).le
        have hc2L4 : (c : ℝ) ^ 2 * L ^ 4 ≤ (Real.log (X : ℝ)) ^ (12 * B_L) := by
          have hc2 : (c : ℝ) ^ 2 ≤ L ^ 8 := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg c) hcL 2; linarith only [this, show (L ^ 4) ^ 2 = L ^ 8 by ring]
          have hL12 : L ^ 12 = (Real.log (X : ℝ)) ^ (12 * B_L) := by
            dsimp only [L]; rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
          rw [← hL12]
          calc (c : ℝ) ^ 2 * L ^ 4 ≤ L ^ 8 * L ^ 4 := mul_le_mul_of_nonneg_right hc2 (by positivity)
            _ = L ^ 12 := by ring
        have hP3 : (P₀ : ℝ) ^ 3 ≤ (Real.log (X : ℝ)) ^ (3 * B_P) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg P₀) hPle 3
          rw [← Real.rpow_natCast ((Real.log (X : ℝ)) ^ B_P) 3, ← Real.rpow_mul hlogX_pos.le,
            show B_P * ((3 : ℕ) : ℝ) = 3 * B_P by push_cast; ring] at h1
          exact h1
        rw [le_div_iff₀ (by positivity)]
        calc (X : ℝ) ^ (-(σ / 40)) * ((c : ℝ) ^ 2 * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3)) * (4 * L ^ 4)
            = (X : ℝ) ^ (-(σ / 40)) * (12 * Real.exp 3) * ((c : ℝ) ^ 2 * L ^ 4) * (P₀ : ℝ) ^ 3 := by ring
          _ ≤ (Real.exp (-10) * (Real.log (X : ℝ)) ^ (-C_rk)) * Real.exp 10 *
                (Real.log (X : ℝ)) ^ (12 * B_L) * (Real.log (X : ℝ)) ^ (3 * B_P) := by gcongr
          _ = (Real.exp (-10) * Real.exp 10) *
                ((Real.log (X : ℝ)) ^ (-C_rk) * (Real.log (X : ℝ)) ^ (12 * B_L) * (Real.log (X : ℝ)) ^ (3 * B_P)) := by ring
          _ = (Real.log (X : ℝ)) ^ (-(10 : ℝ)) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
                ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]
              congr 1; dsimp only [C_rk]; ring
          _ ≤ 1 := by
              rw [Real.rpow_neg hlogX_pos.le]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
      calc ‖∑ u ∈ Sm.filter (fun u => ¬ u ≤ U_cut), _‖
          ≤ ∑ u ∈ Sm.filter (fun u => ¬ u ≤ U_cut), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Sm.filter (fun u => ¬ u ≤ U_cut),
              (2 * (H : ℝ) / (c : ℝ)) * (X : ℝ) ^ (-(σ / 40)) * ((Nat.gcd c u : ℝ) * (u : ℝ) ^ (-(1 - σ))) :=
            Finset.sum_le_sum hper_u
        _ = (2 * (H : ℝ) / (c : ℝ)) *
              ((X : ℝ) ^ (-(σ / 40)) * ∑ u ∈ Sm.filter (fun u => ¬ u ≤ U_cut), (Nat.gcd c u : ℝ) * (u : ℝ) ^ (-(1 - σ))) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (2 * (H : ℝ) / (c : ℝ)) * ((X : ℝ) ^ (-(σ / 40)) * ((c : ℝ) ^ 2 * (3 * Real.exp 3 * (P₀ : ℝ) ^ 3))) := by gcongr
        _ ≤ (2 * (H : ℝ) / (c : ℝ)) * (1 / (4 * L ^ 4)) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ = ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by ring
    linarith only [hSmallU, hLargeU, show ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) + ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) =
      ((H : ℝ) / (c : ℝ)) / L ^ 4 by ring]
  · have hzero :
        ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
          (if k ∈ Finset.Icc A B ∧ IsRough P₀ k then
            χ₂ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) *
            χ (k : ZMod q) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      by_cases hkr : k ∈ Finset.Icc A B ∧ IsRough P₀ k
      · have hkAB := Finset.mem_Icc.mp hkr.1
        have hgt : Nat.sqrt X < k := by simp only [A', B', max_le_iff, le_min_iff] at hA'B'; omega
        have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k = 0 := by
          change (if k ≤ Nat.sqrt X then (moebius k : ℝ) else 0) = 0; rw [ite_eq_right (by omega)]
        rw [ite_eq_left hkr, htm]; simp
      · rw [ite_eq_right hkr, zero_mul]
    rw [hzero, norm_zero]; positivity


end
end Bfi47

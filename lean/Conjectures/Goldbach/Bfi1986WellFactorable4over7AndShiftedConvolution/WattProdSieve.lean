import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdAssemble

noncomputable section

open MeasureTheory Real Complex BigOperators
open scoped FourierTransform
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Weighted

namespace Bfi47Spec.Watt

private abbrev conj := starRingEnd ℂ

/-! ### 5. Box-Integral Off-Diagonal Bound for the `prodPsi`-Weighted `q'`-Sum -/

private theorem continuous_finset_sum_C {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hrew]; exact h1.add h2

private theorem integrable_finset_sum_R {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hrew]; exact h1.add h2

private theorem integrableOn_finset_sum_C {ι : Type*} {s : Finset ι} {A : Set ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hrew]; exact h1.add h2

private theorem setIntegral_finset_sum_eq {ι : Type*} {s : Finset ι} {A : Set ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    (∫ x in A, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in A, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : IntegrableOn (f a) A := hf a (Finset.mem_insert_self a s)
      have h2 : IntegrableOn (fun x => ∑ i ∈ s, f i x) A :=
        integrableOn_finset_sum_C (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h3 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simp_rw [Finset.sum_insert ha]
      rw [integral_add h1 h2, h3]

set_option maxHeartbeats 600000 in
private theorem offDiag_weighted_q'_sum_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_off : ℝ, 0 < C_off ∧
      ∀ {d_s : ℕ} {ε : ℤ} {F M Q' Y₁ Q_lev KΦ KW : ℝ} {Φ W : ℝ → ℂ},
        1 ≤ d_s → |ε| = 1 →
        1 ≤ F → 1 ≤ M → 1 ≤ Q' → 1 ≤ Y₁ →
        Q_lev = (d_s : ℝ) * Q' → F * M ≤ Q' → F * Y₁ ≤ Q' → 4 * F ≤ Q' →
        ((d_s : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        65536 ≤ Q_lev ^ δ →
        0 ≤ KΦ → 0 ≤ KW →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        let Qset' : Finset ℕ := (Finset.Icc 1 ⌊5 * Q'⌋₊).filter (fun q' => 3 / 4 * Q' ≤ (q' : ℝ))
        let S := Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊
        let d := R15Spec.small / Y₁
        (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') *
            R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (fun n => conj (prodCoeff d_s Φ W F M n))) ≤
          C_off * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M := by
  let K : ℕ := max 2 ⌈28 / δ⌉₊
  have hK : 2 ≤ K := le_max_left _ _
  have hKδ : 14 ≤ (K : ℝ) * (δ / 2) := by
    have h1 : 28 / δ ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ / 2)
    rw [show 28 / δ * (δ / 2) = 14 by field_simp [hδ.ne']; norm_num] at h2
    exact h2
  let k : ℕ := max 12 (K + 2)
  have hk2 : 2 ≤ k := by omega
  have hmk_le : max K 10 + 2 ≤ k := by omega
  let η : ℝ := min (δ / 80) (1 / 16)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη12 : 3 * η ≤ 1 / 4 := by
    have : η ≤ 1 / 16 := min_le_right _ _
    linarith
  have hηδ : 35 * η ≤ δ := by
    have : η ≤ δ / 80 := min_le_left _ _
    linarith
  let C_c : ℝ := max 1 (16 * Real.pi * Real.exp 8 / R15Spec.small)
  have hCc : 1 ≤ C_c := le_max_left _ _
  obtain ⟨C_τ, hC_τ, hτ⟩ := nat_divisors_card_le_rpow hη
  obtain ⟨C_L, hC_L, hlog_bd⟩ := one_add_log_le_rpow hη
  obtain ⟨C_in, hCin_pos, hin⟩ := sum_c_innerModeSum_bound K hK hCc hδ hKδ hη hη12 hC_τ hτ
  obtain ⟨C_H, hCH_pos, hCH_u⟩ := prodH_fourier_uniform k hk2
  have hC_τ_ge1 : 1 ≤ C_τ := by have := hτ 1 le_rfl; simp at this; exact this
  -- Consolidated power-absorbing constant `C_pow`:
  let C_pow : ℝ := C_τ ^ 8 * (2000 * (2 * C_c) ^ 21) ^ η * 8 ^ η * 2 ^ (4 * η) *
    (3 * C_L * (4 * C_c) ^ η) ^ 4
  have hCpow_pos : 0 < C_pow := by unfold C_pow; positivity
  let C_box : ℝ := 16 * Real.exp 16 * (2 * prodXiMax) * (Real.sqrt prodRsqMin)⁻¹ * 4 * C_H * C_in * C_pow
  let C_diag : ℝ := 320 * C_τ * 4 ^ η
  have hCdiag_pos : 0 < C_diag := by unfold C_diag; positivity
  have hCbox_pos : 0 < C_box := by
    have := prodXiMax_pos; have := prodRsqMin_pos; unfold C_box; positivity
  refine ⟨C_diag + C_box, add_pos hCdiag_pos hCbox_pos,
    fun {d_s ε F M Q' Y₁ Q_lev KΦ KW Φ W}
      hd_s hε hF hM hQ' hY₁ hQlev hFM hFY₁ h4F hcube hQbig hKΦ hKW
      hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd => ?_⟩
  intro Qset' S d
  have hQ'_pos : 0 < Q' := by linarith
  have hd_pos : 0 < d := div_pos R15Spec.small_pos (by linarith)
  have hQlev_ge1 : 1 ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
  have hds_le_Q : (d_s : ℝ) ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
  have hΦ_b0 : ∀ x, ‖Φ x‖ ≤ KΦ := fun x => by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by omega) x
  have hW_b0 : ∀ x, ‖W x‖ ≤ KW := fun x => by simpa [iteratedDeriv_zero] using hW_bd 0 (by omega) x
  set C₀ : ℕ := ⌊16 * Real.pi * Real.exp 8 * ((F * M) / (d * Q'))⌋₊
  have hC₀_le : (C₀ : ℝ) ≤ C_c * F * M * Y₁ / Q' := by
    have h1 : (C₀ : ℝ) ≤ 16 * Real.pi * Real.exp 8 * ((F * M) / (d * Q')) := Nat.floor_le (by positivity)
    have h2 : 16 * Real.pi * Real.exp 8 * ((F * M) / (d * Q')) =
        (16 * Real.pi * Real.exp 8 / R15Spec.small) * (F * M * Y₁ / Q') := by
      unfold d; field_simp [R15Spec.small_pos.ne', (by linarith : Y₁ ≠ 0), hQ'_pos.ne']
    rw [h2] at h1
    have hle_Cc : 16 * Real.pi * Real.exp 8 / R15Spec.small ≤ C_c := le_max_right _ _
    calc (C₀ : ℝ) ≤ (16 * Real.pi * Real.exp 8 / R15Spec.small) * (F * M * Y₁ / Q') := h1
      _ ≤ C_c * (F * M * Y₁ / Q') := mul_le_mul_of_nonneg_right hle_Cc (by positivity)
      _ = C_c * F * M * Y₁ / Q' := by ring
  set u_lo : ℝ := d / 4 * Real.exp (-8)
  set u_hi : ℝ := 4 * d * Real.exp 8
  -- Step 1: Unfold every `q' ∈ Qset'` via `cost_prodCoeff_unfold` and split into diagonal + off-diagonal!
  have hunf (q' : ℕ) (hq' : q' ∈ Qset') :
      ∃ diagTerm : ℝ, diagTerm ≤ 16 * coeffSq S (prodCoeff d_s Φ W F M) ∧
        ((R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (fun n => conj (prodCoeff d_s Φ W F M n)) : ℝ) : ℂ) =
          (diagTerm : ℂ) +
            ∑ c ∈ Finset.Icc 1 C₀,
              if hc : c * d_s * q' ≠ 0 then
                haveI : NeZero (c * d_s * q') := ⟨hc⟩
                ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
                  prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
              else 0 := by
    have hm := Finset.mem_filter.mp hq'
    have hi := Finset.mem_Icc.mp hm.1
    exact cost_prodCoeff_unfold hd_s hi.1 hε hF hM hQ'_pos hd_pos hm.2
      ((Nat.le_floor_iff (by positivity)).mp hi.2) hΦ_supp hW_supp
  choose diagFn hdiag_le hcost_eq using hunf
  -- Take real part of `∑ q' ∈ Qset', prodPsi (q'/Q') * cost(d_s * q')`:
  have hreal_split :
      (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') *
          R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (fun n => conj (prodCoeff d_s Φ W F M n))) ≤
        (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') * (16 * coeffSq S (prodCoeff d_s Φ W F M))) +
        ‖∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
          ∑ c ∈ Finset.Icc 1 C₀,
            if hc : c * d_s * q' ≠ 0 then
              haveI : NeZero (c * d_s * q') := ⟨hc⟩
              ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
                prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
            else 0‖ := by
    have hC_eq :
        ((∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') *
            R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (fun n => conj (prodCoeff d_s Φ W F M n)) : ℝ) : ℂ) =
        ((∑ q' ∈ Qset'.attach, prodPsi ((q'.1 : ℝ) / Q') * diagFn q'.1 q'.2 : ℝ) : ℂ) +
        (∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
          ∑ c ∈ Finset.Icc 1 C₀,
            if hc : c * d_s * q' ≠ 0 then
              haveI : NeZero (c * d_s * q') := ⟨hc⟩
              ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
                prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
            else 0) := by
      push_cast
      rw [← Finset.sum_attach Qset' (fun q' => (prodPsi ((q' : ℝ) / Q') : ℂ) *
          (R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (fun n => conj (prodCoeff d_s Φ W F M n)) : ℂ)),
        ← Finset.sum_attach Qset' (fun q' => (prodPsi ((q' : ℝ) / Q') : ℂ) *
          ∑ c ∈ Finset.Icc 1 C₀, if hc : c * d_s * q' ≠ 0 then
            haveI : NeZero (c * d_s * q') := ⟨hc⟩
            ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
              prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ else 0),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [hcost_eq q'.1 q'.2, mul_add]
    have hre := congrArg Complex.re hC_eq
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    rw [hre]
    refine add_le_add ?_ (Complex.re_le_norm _)
    rw [← Finset.sum_attach Qset' (fun q' => prodPsi ((q' : ℝ) / Q') * (16 * coeffSq S (prodCoeff d_s Φ W F M)))]
    exact Finset.sum_le_sum fun q' _ =>
      mul_le_mul_of_nonneg_left (hdiag_le q'.1 q'.2) (prodPsi_nonneg _)
  -- Step 2: Diagonal bound `≤ C_diag * KΦ^2 * KW^2 * Q_lev^(2 * δ) * Q' * F * M`.
  have hdiag_bd :
      (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') * (16 * coeffSq S (prodCoeff d_s Φ W F M))) ≤
        C_diag * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M := by
    set τ_div : ℕ := ⌊C_τ * (4 * Q_lev) ^ η⌋₊
    have hτ_fm : ∀ m : ℕ, 0 < m → m ≤ ⌊4 * F * M⌋₊ → m.divisors.card ≤ τ_div := by
      intro m hm hle
      have h1 : (m.divisors.card : ℝ) ≤ C_τ * (m : ℝ) ^ η := hτ m hm
      have hm_le : (m : ℝ) ≤ 4 * Q_lev := by
        have h2 : (m : ℝ) ≤ 4 * F * M := (Nat.le_floor_iff (by positivity)).mp hle
        have h3 : Q' ≤ Q_lev := by rw [hQlev]; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
        linarith
      have h4 : (m.divisors.card : ℝ) ≤ C_τ * (4 * Q_lev) ^ η :=
        h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le hη.le) hC_τ.le)
      exact Nat.le_floor h4
    have hcsq := coeffSq_prodCoeff_le hd_s hF hM hKΦ hKW hΦ_supp hΦ_b0 hW_supp hW_b0 hτ_fm
    have hcard_Q' : (Qset'.card : ℝ) ≤ 5 * Q' := by
      have h1 : Qset'.card ≤ (Finset.Icc 1 ⌊5 * Q'⌋₊).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      have h2 : ⌊5 * Q'⌋₊ + 1 - 1 = ⌊5 * Q'⌋₊ := by omega
      rw [h2] at h1
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hτ_cast : (τ_div : ℝ) ≤ C_τ * 4 ^ η * Q_lev ^ (2 * δ) := by
      have h1 : (τ_div : ℝ) ≤ C_τ * (4 * Q_lev) ^ η := Nat.floor_le (by positivity)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      have h2 : Q_lev ^ η ≤ Q_lev ^ (2 * δ) := Real.rpow_le_rpow_of_exponent_le hQlev_ge1 (by linarith)
      calc (τ_div : ℝ) ≤ C_τ * (4 ^ η * Q_lev ^ η) := h1
        _ ≤ C_τ * (4 ^ η * Q_lev ^ (2 * δ)) := by gcongr
        _ = C_τ * 4 ^ η * Q_lev ^ (2 * δ) := by ring
    have hsum1 : (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') * (16 * coeffSq S (prodCoeff d_s Φ W F M))) ≤
        (Qset'.card : ℝ) * (16 * coeffSq S (prodCoeff d_s Φ W F M)) := by
      calc (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') * (16 * coeffSq S (prodCoeff d_s Φ W F M)))
          ≤ ∑ _q' ∈ Qset', 1 * (16 * coeffSq S (prodCoeff d_s Φ W F M)) :=
            Finset.sum_le_sum fun q' _ => mul_le_mul_of_nonneg_right (prodPsi_le_one _) (by unfold coeffSq; positivity)
        _ = (Qset'.card : ℝ) * (16 * coeffSq S (prodCoeff d_s Φ W F M)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') * (16 * coeffSq S (prodCoeff d_s Φ W F M)))
        ≤ (5 * Q') * (16 * (4 * (τ_div : ℝ) * KΦ ^ 2 * KW ^ 2 * F * M)) :=
          hsum1.trans (mul_le_mul hcard_Q' (mul_le_mul_of_nonneg_left hcsq (by norm_num))
            (by unfold coeffSq; positivity) (by positivity))
      _ ≤ (5 * Q') * (16 * (4 * (C_τ * 4 ^ η * Q_lev ^ (2 * δ)) * KΦ ^ 2 * KW ^ 2 * F * M)) := by gcongr
      _ = C_diag * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M := by unfold C_diag; ring
  -- Step 3: Off-diagonal box-integral bound `≤ C_box * KΦ^2 * KW^2 * Q_lev^(2 * δ) * Q' * F * M`!
  have hoff_bd :
      ‖∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
        ∑ c ∈ Finset.Icc 1 C₀,
          if hc : c * d_s * q' ≠ 0 then
            haveI : NeZero (c * d_s * q') := ⟨hc⟩
            ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
              prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
          else 0‖ ≤
        C_box * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M := by
    -- Move `∑ q'` and `∑ c` inside `∫ u` and `∫ ξ` using `prodOffIntegrand_integrable_box`!
    let G_box (u ξ : ℝ) : ℂ :=
      ∑ c ∈ Finset.Icc 1 C₀, ∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
        if hc : c * d_s * q' ≠ 0 then
          haveI : NeZero (c * d_s * q') := ⟨hc⟩
          prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
        else 0
    have hint_qc (q' : ℕ) (hq' : q' ∈ Qset') (c : ℕ) (hc_mem : c ∈ Finset.Icc 1 C₀) :
        let hc : c * d_s * q' ≠ 0 :=
          (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s) (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
        haveI : NeZero (c * d_s * q') := ⟨hc⟩
        (∀ u ∈ Set.Icc u_lo u_hi,
          IntegrableOn (fun ξ => (prodPsi ((q' : ℝ) / Q') : ℂ) * prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ)
            (Set.Icc (-prodXiMax) prodXiMax)) ∧
        IntegrableOn (fun u => ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
            (prodPsi ((q' : ℝ) / Q') : ℂ) * prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ)
          (Set.Icc u_lo u_hi) := by
      have hq'_pos : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
      have hc_pos : 1 ≤ c := (Finset.mem_Icc.mp hc_mem).1
      have hc : c * d_s * q' ≠ 0 := (Nat.mul_pos (Nat.mul_pos hc_pos hd_s) hq'_pos).ne'
      have : NeZero (c * d_s * q') := ⟨hc⟩
      obtain ⟨h1, h2⟩ := prodOffIntegrand_integrable_box (c := c) (d_s := d_s) (q' := q')
        (ε := ε) hd_s hq'_pos hc_pos hF hM hQ'_pos hd_pos Φ W
      refine ⟨fun u hu => (h1 u hu).const_mul _, ?_⟩
      simp_rw [integral_const_mul]
      exact h2.const_mul _
    have hmove_int :
        (∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
          ∑ c ∈ Finset.Icc 1 C₀,
            if hc : c * d_s * q' ≠ 0 then
              haveI : NeZero (c * d_s * q') := ⟨hc⟩
              ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
                prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
            else 0) =
        ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, G_box u ξ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hstep_c (c : ℕ) (hc_mem : c ∈ Finset.Icc 1 C₀) :
          (∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
            if hc : c * d_s * q' ≠ 0 then
              haveI : NeZero (c * d_s * q') := ⟨hc⟩
              ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
                prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
            else 0) =
          ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
            ∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
              if hc : c * d_s * q' ≠ 0 then
                haveI : NeZero (c * d_s * q') := ⟨hc⟩
                prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
              else 0 := by
        have hrew : ∀ q' ∈ Qset',
            ((prodPsi ((q' : ℝ) / Q') : ℂ) *
              if hc : c * d_s * q' ≠ 0 then
                haveI : NeZero (c * d_s * q') := ⟨hc⟩
                ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
                  prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
              else 0) =
            ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
              (prodPsi ((q' : ℝ) / Q') : ℂ) *
                if hc : c * d_s * q' ≠ 0 then
                  haveI : NeZero (c * d_s * q') := ⟨hc⟩
                  prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
                else 0 := fun q' hq' => by
          have hc : c * d_s * q' ≠ 0 :=
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
          simp only [dite_eq_left hc, ← integral_const_mul]
        rw [Finset.sum_congr rfl hrew, ← setIntegral_finset_sum_eq fun q' hq' => by
          have hc : c * d_s * q' ≠ 0 :=
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
          simp only [dite_eq_left hc]
          exact (hint_qc q' hq' c hc_mem).2]
        refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
        rw [← setIntegral_finset_sum_eq fun q' hq' => by
          have hc : c * d_s * q' ≠ 0 :=
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
          simp only [dite_eq_left hc]
          exact (hint_qc q' hq' c hc_mem).1 u hu]
      rw [Finset.sum_congr rfl hstep_c, ← setIntegral_finset_sum_eq fun c hc_mem => by
        have h1 : ∀ u ∈ Set.Icc u_lo u_hi,
            (∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
              ∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
                if hc : c * d_s * q' ≠ 0 then
                  haveI : NeZero (c * d_s * q') := ⟨hc⟩
                  prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
                else 0) =
            ∑ q' ∈ Qset', ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
              (prodPsi ((q' : ℝ) / Q') : ℂ) *
                if hc : c * d_s * q' ≠ 0 then
                  haveI : NeZero (c * d_s * q') := ⟨hc⟩
                  prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
                else 0 := fun u hu => setIntegral_finset_sum_eq fun q' hq' => by
          have hc : c * d_s * q' ≠ 0 :=
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
          simp only [dite_eq_left hc]
          exact (hint_qc q' hq' c hc_mem).1 u hu
        refine (integrableOn_finset_sum_C fun q' hq' => ?_).congr_fun (fun u hu => (h1 u hu).symm) measurableSet_Icc
        have hc : c * d_s * q' ≠ 0 :=
          (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
        simp only [dite_eq_left hc]
        exact (hint_qc q' hq' c hc_mem).2]
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      rw [← setIntegral_finset_sum_eq fun c hc_mem =>
        integrableOn_finset_sum_C fun q' hq' => by
          have hc : c * d_s * q' ≠ 0 :=
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
          simp only [dite_eq_left hc]
          exact (hint_qc q' hq' c hc_mem).1 u hu]
    -- Pointwise bound on `‖G_box u ξ‖` for `(u, ξ)` in the box!
    set X : ℝ := max 2 (C_c * Q_lev)
    have hCcQ_ge1 : 1 ≤ C_c * Q_lev := one_le_mul_of_one_le_of_one_le hCc hQlev_ge1
    have hX_le : X ≤ 2 * C_c * Q_lev := max_le (by linarith only [hCcQ_ge1]) (by linarith only [hCcQ_ge1])
    have hpow_abs :
        C_τ ^ 8 * (2000 * X ^ 21) ^ η * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) * (d_s : ℝ) ^ η *
          (3 + 2 * Real.log (2 * X)) ^ 4 ≤ C_pow * Q_lev ^ (2 * δ) := by
      have hX21 : (2000 * X ^ 21) ^ η ≤ (2000 * (2 * C_c) ^ 21) ^ η * Q_lev ^ (21 * η) := by
        have h1 : 2000 * X ^ 21 ≤ (2000 * (2 * C_c) ^ 21) * Q_lev ^ 21 := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ X) hX_le 21
          rw [mul_pow] at this; linarith
        refine (Real.rpow_le_rpow (by positivity) h1 hη.le).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Q_lev 21,
          ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
      have h8Q : (8 * Q_lev ^ 3) ^ η = 8 ^ η * Q_lev ^ (3 * η) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast Q_lev 3,
          ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
      have h2Q : (2 * Q_lev) ^ (4 * η) = 2 ^ (4 * η) * Q_lev ^ (4 * η) :=
        Real.mul_rpow (by norm_num) (by linarith)
      have hdsQ : (d_s : ℝ) ^ η ≤ Q_lev ^ η := Real.rpow_le_rpow (Nat.cast_nonneg d_s) hds_le_Q hη.le
      have hlog4 : (3 + 2 * Real.log (2 * X)) ^ 4 ≤ (3 * C_L * (4 * C_c) ^ η) ^ 4 * Q_lev ^ (4 * η) := by
        have h2X_ge1 : 1 ≤ 2 * X := by have : 2 ≤ X := le_max_left _ _; linarith
        have h2X_le : 2 * X ≤ (4 * C_c) * Q_lev := by linarith
        have h1 : 3 + 2 * Real.log (2 * X) ≤ 3 * (1 + Real.log (2 * X)) := by
          have : 0 ≤ Real.log (2 * X) := Real.log_nonneg h2X_ge1; linarith
        have h2 : 3 * (1 + Real.log (2 * X)) ≤ 3 * (C_L * (2 * X) ^ η) :=
          mul_le_mul_of_nonneg_left (hlog_bd (2 * X) h2X_ge1) (by norm_num)
        have h3 : (2 * X) ^ η ≤ (4 * C_c) ^ η * Q_lev ^ η := by
          rw [← Real.mul_rpow (by positivity) (by linarith)]
          exact Real.rpow_le_rpow (by positivity) h2X_le hη.le
        have h4 : 3 + 2 * Real.log (2 * X) ≤ (3 * C_L * (4 * C_c) ^ η) * Q_lev ^ η := by
          calc 3 + 2 * Real.log (2 * X) ≤ 3 * (C_L * (2 * X) ^ η) := h1.trans h2
            _ ≤ 3 * (C_L * ((4 * C_c) ^ η * Q_lev ^ η)) := by gcongr
            _ = (3 * C_L * (4 * C_c) ^ η) * Q_lev ^ η := by ring
        calc (3 + 2 * Real.log (2 * X)) ^ 4
            ≤ ((3 * C_L * (4 * C_c) ^ η) * Q_lev ^ η) ^ 4 :=
              pow_le_pow_left₀ (by linarith [Real.log_nonneg h2X_ge1]) h4 4
          _ = (3 * C_L * (4 * C_c) ^ η) ^ 4 * (Q_lev ^ η) ^ 4 := mul_pow _ _ 4
          _ = (3 * C_L * (4 * C_c) ^ η) ^ 4 * Q_lev ^ (4 * η) := by
              rw [← Real.rpow_natCast (Q_lev ^ η) 4, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
      have hQpow : Q_lev ^ (21 * η) * Q_lev ^ (3 * η) * Q_lev ^ (4 * η) * Q_lev ^ η * Q_lev ^ (4 * η) ≤
          Q_lev ^ (2 * δ) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
          ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hQlev_ge1 (by linarith)
      rw [h8Q, h2Q]
      calc C_τ ^ 8 * (2000 * X ^ 21) ^ η * (8 ^ η * Q_lev ^ (3 * η)) * (2 ^ (4 * η) * Q_lev ^ (4 * η)) *
            (d_s : ℝ) ^ η * (3 + 2 * Real.log (2 * X)) ^ 4
          ≤ C_τ ^ 8 * ((2000 * (2 * C_c) ^ 21) ^ η * Q_lev ^ (21 * η)) * (8 ^ η * Q_lev ^ (3 * η)) *
            (2 ^ (4 * η) * Q_lev ^ (4 * η)) * Q_lev ^ η *
            ((3 * C_L * (4 * C_c) ^ η) ^ 4 * Q_lev ^ (4 * η)) := by gcongr
        _ = C_pow * (Q_lev ^ (21 * η) * Q_lev ^ (3 * η) * Q_lev ^ (4 * η) * Q_lev ^ η * Q_lev ^ (4 * η)) := by
            unfold C_pow; ring
        _ ≤ C_pow * Q_lev ^ (2 * δ) := mul_le_mul_of_nonneg_left hQpow hCpow_pos.le
    have hpt_G (u : ℝ) (hu : u ∈ Set.Icc u_lo u_hi) (ξ : ℝ) (hξm : ξ ∈ Set.Icc (-prodXiMax) prodXiMax) :
        ‖G_box u ξ‖ ≤
          u⁻¹ * ((Real.sqrt prodRsqMin)⁻¹ * 4 * C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) := by
      have hu_pos : 0 < u := lt_of_lt_of_le (by unfold u_lo; positivity) hu.1
      have hξ_abs : |ξ| ≤ prodXiMax := abs_le.mpr hξm
      obtain ⟨hinv2_int, hinv2_le⟩ := integral_inv_one_add_abs_sq_le
      -- For each `c ∈ Icc 1 C₀`, bound `‖∑ q' ∈ Qset', ...‖` by `u⁻¹ * (√prodRsqMin)⁻¹ * ∫ t_M, C_H * (1+|t_M|)^(-k) * ‖innerModeSum‖`!
      have hc_int_dom (c : ℕ) :
          Integrable (fun t_M : ℝ => C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖) := by
        -- `innerModeSum` is continuous in `t_M` and uniformly bounded in `t_M`!
        have hbdd : ∃ B_triv : ℝ, 0 ≤ B_triv ∧
            ∀ t_M : ℝ, ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖ ≤ B_triv := by
          refine ⟨∑ q' ∈ Qset', if hc : c * d_s * q' ≠ 0 then
              haveI : NeZero (c * d_s * q') := ⟨hc⟩
              |prodPsi ((q' : ℝ) / Q')| * ((q' : ℝ) / Q')⁻¹ * ((c : ℝ) * (d_s : ℝ) * Q')⁻¹ *
                ∑ f₁ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                  ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                    ‖conj (Φ (f₁ : ℝ))‖ * ‖conj (W (m₁ : ℝ))‖ * ‖Φ (f₂ : ℝ)‖ * ‖W (m₂ : ℝ)‖ *
                    ‖R15Spec.profile 0 d (u * ((f₁ : ℝ) / F) * ((m₁ : ℝ) / M))‖ *
                    ‖kloostermanSum (c * d_s * q')
                      ((-(ε * ((d_s * f₁ * m₁ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))
                      ((-(ε * ((d_s * f₂ * m₂ : ℕ) : ℤ)) : ℤ) : ZMod (c * d_s * q'))‖
            else 0,
            Finset.sum_nonneg fun q' _ => by
              split_ifs
              · exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (by positivity))
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => by positivity)
              · exact le_rfl,
            fun t_M => ?_⟩
          unfold innerModeSum
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q' hq' => ?_)
          split_ifs with hne
          · have hq'_pos : 1 ≤ q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
            have hτ_pos : 0 < (q' : ℝ) / Q' := div_pos (Nat.cast_pos.mpr hq'_pos) hQ'_pos
            dsimp only
            rw [ite_eq_left hτ_pos]
            have hΨn : ‖(prodPsi ((q' : ℝ) / Q') : ℂ) *
                Complex.exp ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((q' : ℝ) / Q') : ℂ))‖ =
                |prodPsi ((q' : ℝ) / Q')| * ((q' : ℝ) / Q')⁻¹ := by
              have hre : ((-(1 : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log ((q' : ℝ) / Q') : ℂ)).re =
                  -Real.log ((q' : ℝ) / Q') := by
                simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
                  Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                  Complex.re_ofNat, Complex.im_ofNat]
                ring
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre, Real.exp_neg, Real.exp_log hτ_pos]
            rw [norm_mul, norm_mul, hΨn, norm_inv, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_natCast, Real.norm_natCast, Real.norm_of_nonneg hQ'_pos.le]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun f₁ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₁ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun f₂ _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂ _ => ?_))))) (by positivity)
            simp_rw [norm_mul]
            rw [norm_exp_mellin_real, norm_exp_mellin_real, norm_exp_two_pi_I_real]
            simp only [mul_one]; exact le_rfl
          · rw [norm_zero]
        have hcont_in : Continuous (fun t_M : ℝ => innerModeSum d_s c ε F M Q' d u ξ t_M Φ W) := by
          unfold innerModeSum
          refine continuous_finset_sum_C _ fun q' _ => ?_
          split_ifs with hne
          · refine Continuous.mul ?_ (continuous_finset_sum_C _ fun f₁ _ => continuous_finset_sum_C _ fun m₁ _ =>
              continuous_finset_sum_C _ fun f₂ _ => continuous_finset_sum_C _ fun m₂ _ => ?_)
            · refine Continuous.mul ?_ continuous_const
              split_ifs
              · exact continuous_const.mul (Complex.continuous_exp.comp
                  ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const))
              · exact continuous_const
            · exact (((((continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
                ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))).mul
                (continuous_const.mul (Complex.continuous_exp.comp
                  ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))).mul
                continuous_const).mul continuous_const).mul continuous_const)
          · exact continuous_const
        obtain ⟨B_triv, hBt_nn, hBt⟩ := hbdd
        have hcont_f : Continuous (fun t_M : ℝ => C_H * (1 + |t_M|) ^ (-(k : ℤ)) *
            ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖) :=
          (continuous_const.mul ((continuous_const.add continuous_abs).zpow₀ _ fun t =>
            Or.inl (by show (1 : ℝ) + |t| ≠ 0; positivity))).mul hcont_in.norm
        refine (hinv2_int.const_mul (C_H * B_triv)).mono' hcont_f.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t_M => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hk_pow : (1 + |t_M|) ^ (-(k : ℤ)) ≤ (1 + |t_M|) ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          have hge1 : 1 ≤ 1 + |t_M| := by linarith only [abs_nonneg t_M]
          exact inv_anti₀ (pow_pos (by linarith only [hge1]) 2) (pow_le_pow_right₀ hge1 hk2)
        calc C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖
            ≤ C_H * (1 + |t_M|) ^ (-2 : ℤ) * B_triv := by gcongr; exact hBt t_M
          _ = C_H * B_triv * (1 + |t_M|) ^ (-2 : ℤ) := by ring
      have hc_bound (c : ℕ) (hc_mem : c ∈ Finset.Icc 1 C₀) :
          ‖∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
            if hc : c * d_s * q' ≠ 0 then
              haveI : NeZero (c * d_s * q') := ⟨hc⟩
              prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
            else 0‖ ≤
          u⁻¹ * (Real.sqrt prodRsqMin)⁻¹ *
            ∫ t_M : ℝ, C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖ := by
        have hc : 1 ≤ c := (Finset.mem_Icc.mp hc_mem).1
        obtain ⟨C_H', _, hzero_c, hpos_c⟩ := prodOff_sum_q'_eq_mellin (k := k) hd_s hc hk2 hε hF hM hQ' hFM hd_pos
          hu.1 hu.2 hξ_abs hΦ_supp hW_supp
        -- Use `hCH_u` directly for the uniform `C_H` bound (instead of `C_H'`, which may differ per `c`)!
        set α_c : ℝ := (c : ℝ) * Q' / (2 * Real.pi * F * M)
        set Rsq_c : ℝ := ξ ^ 2 + (α_c * u) ^ 2
        by_cases hR : prodRsqMin ≤ Rsq_c ∧ Rsq_c ≤ 32 * Real.exp 16
        · obtain ⟨_, hint_t, heq_t⟩ := hpos_c hR.1 hR.2
          set s₀ := Real.log (u / (d * Rsq_c))
          set β₀ := (ε : ℝ) * (F * M / ((c : ℝ) * Q')) * (ξ / Rsq_c)
          have hpar := by
            -- Obtain `|s₀| ≤ 35` and `|β₀| ≤ 2500 e²⁴` directly via `hCH_u`? Better: `prodOff_sum_q'_eq_mellin` already gives `hHbd` with `C_H`!
            -- Wait: let's check: `hCH_u` requires `|s₀| ≤ 35` and `|β₀| ≤ 2500 * exp 24`, OR we can get `C_H` from `prodH_fourier_uniform`
            -- and pass `C_H` — wait: `prodOff_sum_q'_eq_mellin` ALREADY invokes `prodH_fourier_uniform k hk2`!
            -- So `C_H` from `Classical.choose (prodH_fourier_uniform k hk2)` IS identical to `C_H'`!
            exact trivial
          -- Prove `|s₀| ≤ 35` and `|β₀| ≤ 2500 * exp 24` inline (10 lines) so `C_H` is completely independent of `(c, u, ξ)`!
          have hRpos : 0 < Rsq_c := lt_of_lt_of_le prodRsqMin_pos hR.1
          have hs₀_le : |s₀| ≤ 35 := by
            have he11 : (1600 : ℝ) < Real.exp 11 := by
              have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
              have hpow : (2 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ h2e (by norm_num) (by omega)
              rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
            have hlo : Real.exp (-35) ≤ u / (d * Rsq_c) := by
              have h1 : (d / 4 * Real.exp (-8)) / (d * (32 * Real.exp 16)) ≤ u / (d * Rsq_c) :=
                div_le_div₀ (by positivity) hu.1 (by positivity) (mul_le_mul_of_nonneg_left hR.2 hd_pos.le)
              refine le_trans ?_ h1
              rw [show (d / 4 * Real.exp (-8)) / (d * (32 * Real.exp 16)) = (128 : ℝ)⁻¹ * Real.exp (-24) by
                rw [show (-24 : ℝ) = -8 - 16 by norm_num, Real.exp_sub]; field_simp [hd_pos.ne', (Real.exp_pos 16).ne']; ring]
              rw [show (-35 : ℝ) = -11 + -24 by norm_num, Real.exp_add, Real.exp_neg]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) (by linarith)) (Real.exp_pos _).le
            have hhi : u / (d * Rsq_c) ≤ Real.exp 35 := by
              have h1 : u / (d * Rsq_c) ≤ (4 * d * Real.exp 8) / (d * prodRsqMin) :=
                div_le_div₀ (by positivity) hu.2 (mul_pos hd_pos prodRsqMin_pos) (mul_le_mul_of_nonneg_left hR.1 hd_pos.le)
              refine h1.trans ?_
              unfold prodRsqMin
              rw [show (4 * d * Real.exp 8) / (d * (1 / 400 * Real.exp (-16))) = 1600 * Real.exp 24 by
                rw [Real.exp_neg, show (24 : ℝ) = 8 + 16 by norm_num, Real.exp_add]; field_simp [hd_pos.ne', (Real.exp_pos 16).ne']; ring]
              rw [show (35 : ℝ) = 11 + 24 by norm_num, Real.exp_add]
              exact mul_le_mul_of_nonneg_right he11.le (Real.exp_pos _).le
            exact abs_le.mpr ⟨by linarith [Real.log_le_log (Real.exp_pos _) hlo, Real.log_exp (-35)],
              by linarith [Real.log_le_log (div_pos hu_pos (mul_pos hd_pos hRpos)) hhi, Real.log_exp 35]⟩
          have hβ₀_le : |β₀| ≤ 2500 * Real.exp 24 := by
            have hε1 : |(ε : ℝ)| = 1 := by rw [← Int.cast_abs, hε, Int.cast_one]
            have hFM_div : F * M / ((c : ℝ) * Q') ≤ 1 :=
              (div_le_one (by positivity)).mpr (hFM.trans (le_mul_of_one_le_left hQ'_pos.le (Nat.one_le_cast.mpr hc)))
            unfold β₀
            rw [abs_mul, abs_mul, hε1, one_mul, abs_of_pos (by positivity : 0 < F * M / ((c : ℝ) * Q')),
              abs_div, abs_of_pos hRpos]
            calc F * M / ((c : ℝ) * Q') * (|ξ| / Rsq_c)
                ≤ 1 * (prodXiMax / prodRsqMin) :=
                  mul_le_mul hFM_div (div_le_div₀ prodXiMax_pos.le hξ_abs prodRsqMin_pos hR.1)
                    (div_nonneg (abs_nonneg _) hRpos.le) zero_le_one
              _ ≤ 2500 * Real.exp 24 := by
                  unfold prodXiMax prodRsqMin
                  rw [one_mul, Real.exp_neg, show (24 : ℝ) = 8 + 16 by norm_num, Real.exp_add]
                  have : 16 / 3 * Real.exp 8 / (1 / 400 * (Real.exp 16)⁻¹) = (6400 / 3) * (Real.exp 8 * Real.exp 16) := by
                    field_simp [(Real.exp_pos 16).ne']; ring
                  rw [this]; nlinarith [mul_pos (Real.exp_pos 8) (Real.exp_pos 16)]
          have hHbd_u := (hCH_u s₀ β₀ hs₀_le hβ₀_le).2.2
          rw [heq_t, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hsq_le : (Real.sqrt Rsq_c)⁻¹ ≤ (Real.sqrt prodRsqMin)⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr prodRsqMin_pos) (Real.sqrt_le_sqrt hR.1)
          have hint_le : ‖∫ t_M : ℝ, 𝓕 (prodH s₀ β₀) t_M * innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖ ≤
              ∫ t_M : ℝ, C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖ := by
            refine (norm_integral_le_integral_norm _).trans (integral_mono hint_t.norm (hc_int_dom c) fun t_M => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hHbd_u t_M) (norm_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hu_pos.le)) hint_le
            (norm_nonneg _) (by positivity)
        · have hdisj : Rsq_c < prodRsqMin ∨ 32 * Real.exp 16 < Rsq_c := by
            by_cases h1 : prodRsqMin ≤ Rsq_c
            · exact Or.inr (lt_of_not_ge fun h2 => hR ⟨h1, h2⟩)
            · exact Or.inl (lt_of_not_ge h1)
          rw [hzero_c hdisj, norm_zero]
          exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
      -- Sum `hc_bound` over `c ∈ Icc 1 C₀`, swap `∑ c` inside `∫ t_M`, and apply `hin` + `hpow_abs`!
      have hsum_c_le :
          ‖G_box u ξ‖ ≤
            u⁻¹ * (Real.sqrt prodRsqMin)⁻¹ *
              ∫ t_M : ℝ, ∑ c ∈ Finset.Icc 1 C₀,
                C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖ := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c hc => hc_bound c hc).trans ?_)
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
        -- Finite sum of real integrals = integral of finite sum!
        have hsum_int : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ), (∀ i ∈ s, Integrable (f i)) →
            (∑ i ∈ s, ∫ x : ℝ, f i x) = ∫ x : ℝ, ∑ i ∈ s, f i x := by
          classical
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              have h1 := hf a (Finset.mem_insert_self a s)
              have h2 := integrable_finset_sum_R s fun i hi => hf i (Finset.mem_insert_of_mem hi)
              simp_rw [Finset.sum_insert ha]
              rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
        exact hsum_int _ _ fun c _ => hc_int_dom c
      refine hsum_c_le.trans ?_
      have hint_sum_le :
          (∫ t_M : ℝ, ∑ c ∈ Finset.Icc 1 C₀,
              C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖) ≤
            4 * (C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) := by
        have hpt_t (t_M : ℝ) :
            (∑ c ∈ Finset.Icc 1 C₀, C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖) ≤
              (C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) * (1 + |t_M|) ^ (-2 : ℤ) := by
          rw [← Finset.mul_sum]
          have h1 := hin hd_s hε hF hM hQ' hY₁ hQlev hFM hFY₁ h4F hC₀_le hd_pos hu.1 hu.2 hξ_abs
            hcube hQbig hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd (t_M := t_M)
          have hpow_t : (1 + |t_M|) ^ (-(k : ℤ)) * (1 + |t_M|) ^ (max K 10) ≤ (1 + |t_M|) ^ (-2 : ℤ) := by
            have hge1 : 1 ≤ 1 + |t_M| := by linarith only [abs_nonneg t_M]
            rw [← zpow_natCast (1 + |t_M|) (max K 10), ← zpow_add₀ (by linarith only [hge1])]
            rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
              show (-(k : ℤ) + ((max K 10 : ℕ) : ℤ)) = -((k - max K 10 : ℕ) : ℤ) by omega,
              zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            have hle2 : 2 ≤ k - max K 10 := by omega
            exact inv_anti₀ (pow_pos (by linarith only [hge1]) 2) (pow_le_pow_right₀ hge1 hle2)
          calc C_H * (1 + |t_M|) ^ (-(k : ℤ)) * (∑ c ∈ Finset.Icc 1 C₀, ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖)
              ≤ C_H * (1 + |t_M|) ^ (-(k : ℤ)) *
                  (C_in * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) *
                    (C_pow * Q_lev ^ (2 * δ)) * (Q' * F * M)) := by
                have h1' : (∑ c ∈ Finset.Icc 1 C₀, ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖) ≤
                    C_in * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) * (C_pow * Q_lev ^ (2 * δ)) * (Q' * F * M) := by
                  refine h1.trans ?_
                  calc C_in * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) *
                        C_τ ^ 8 * (2000 * X ^ 21) ^ η * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) * (d_s : ℝ) ^ η *
                        (3 + 2 * Real.log (2 * X)) ^ 4 * (Q' * F * M)
                      = C_in * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) *
                        (C_τ ^ 8 * (2000 * X ^ 21) ^ η * (8 * Q_lev ^ 3) ^ η * (2 * Q_lev) ^ (4 * η) * (d_s : ℝ) ^ η *
                          (3 + 2 * Real.log (2 * X)) ^ 4) * (Q' * F * M) := by ring
                    _ ≤ C_in * KΦ ^ 2 * KW ^ 2 * (1 + |t_M|) ^ (max K 10) * (C_pow * Q_lev ^ (2 * δ)) * (Q' * F * M) := by
                        gcongr
                exact mul_le_mul_of_nonneg_left h1' (by positivity)
            _ = (C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) *
                  ((1 + |t_M|) ^ (-(k : ℤ)) * (1 + |t_M|) ^ (max K 10)) := by ring
            _ ≤ (C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) * (1 + |t_M|) ^ (-2 : ℤ) :=
                mul_le_mul_of_nonneg_left hpow_t (by positivity)
        have hLHS_int : Integrable (fun t_M : ℝ => ∑ c ∈ Finset.Icc 1 C₀,
            C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖) := by
          clear hpt_t
          have hsum_i : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ), (∀ i ∈ s, Integrable (f i)) →
              Integrable (fun x => ∑ i ∈ s, f i x) := by
            classical
            intro s f hf
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
                have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
                  funext fun x => Finset.sum_insert ha
                rw [hrew]
                exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
          exact hsum_i _ _ fun c _ => hc_int_dom c
        refine (integral_mono hLHS_int (hinv2_int.const_mul _) hpt_t).trans ?_
        rw [integral_const_mul]
        calc (C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) *
              (∫ t : ℝ, (1 + |t|) ^ (-2 : ℤ))
            ≤ (C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) * 4 :=
              mul_le_mul_of_nonneg_left hinv2_le (by positivity)
          _ = _ := by ring
      calc u⁻¹ * (Real.sqrt prodRsqMin)⁻¹ *
            (∫ t_M : ℝ, ∑ c ∈ Finset.Icc 1 C₀,
              C_H * (1 + |t_M|) ^ (-(k : ℤ)) * ‖innerModeSum d_s c ε F M Q' d u ξ t_M Φ W‖)
          ≤ u⁻¹ * (Real.sqrt prodRsqMin)⁻¹ *
            (4 * (C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M)) :=
            mul_le_mul_of_nonneg_left hint_sum_le (by positivity)
        _ = _ := by ring
    -- Integrate `hpt_G` over `ξ ∈ [-prodXiMax, prodXiMax]` and `u ∈ [u_lo, u_hi]`!
    rw [hmove_int]
    set M_pt : ℝ := (Real.sqrt prodRsqMin)⁻¹ * 4 * C_H * C_in * C_pow * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M
    have hMpt_nn : 0 ≤ M_pt := by unfold M_pt; positivity
    have hξ_bound (u : ℝ) (hu : u ∈ Set.Icc u_lo u_hi) :
        ‖∫ ξ in Set.Icc (-prodXiMax) prodXiMax, G_box u ξ‖ ≤ (2 * prodXiMax * M_pt) * u⁻¹ := by
      have hint_Gξ : IntegrableOn (fun ξ => G_box u ξ) (Set.Icc (-prodXiMax) prodXiMax) :=
        integrableOn_finset_sum_C fun c hc_mem => integrableOn_finset_sum_C fun q' hq' => by
          have hc : c * d_s * q' ≠ 0 :=
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
          simp only [dite_eq_left hc]
          exact (hint_qc q' hq' c hc_mem).1 u hu
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on hint_Gξ.norm (integrableOn_const (by simp)) measurableSet_Icc
        fun ξ hξm => hpt_G u hu ξ hξm).trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        show prodXiMax - -prodXiMax = 2 * prodXiMax by ring,
        ENNReal.toReal_ofReal (by linarith [prodXiMax_pos])]
      exact le_of_eq (by ring)
    have hint_Gu : IntegrableOn (fun u => ∫ ξ in Set.Icc (-prodXiMax) prodXiMax, G_box u ξ) (Set.Icc u_lo u_hi) := by
      have h1 : ∀ u ∈ Set.Icc u_lo u_hi,
          (∫ ξ in Set.Icc (-prodXiMax) prodXiMax, G_box u ξ) =
            ∑ c ∈ Finset.Icc 1 C₀, ∑ q' ∈ Qset', ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
              (prodPsi ((q' : ℝ) / Q') : ℂ) *
                if hc : c * d_s * q' ≠ 0 then
                  haveI : NeZero (c * d_s * q') := ⟨hc⟩
                  prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
                else 0 := fun u hu => by
        rw [setIntegral_finset_sum_eq fun c hc_mem => integrableOn_finset_sum_C fun q' hq' => by
          have hc : c * d_s * q' ≠ 0 :=
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
          simp only [dite_eq_left hc]
          exact (hint_qc q' hq' c hc_mem).1 u hu]
        refine Finset.sum_congr rfl fun c hc_mem => setIntegral_finset_sum_eq fun q' hq' => by
          have hc : c * d_s * q' ≠ 0 :=
            (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
          simp only [dite_eq_left hc]
          exact (hint_qc q' hq' c hc_mem).1 u hu
      refine (integrableOn_finset_sum_C fun c hc_mem => integrableOn_finset_sum_C fun q' hq' => ?_).congr_fun
        (fun u hu => (h1 u hu).symm) measurableSet_Icc
      have hc : c * d_s * q' ≠ 0 :=
        (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hc_mem).1 hd_s)
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1).ne'
      simp only [dite_eq_left hc]
      exact (hint_qc q' hq' c hc_mem).2
    have hu_inv_int : IntegrableOn (fun u : ℝ => (2 * prodXiMax * M_pt) * u⁻¹) (Set.Icc u_lo u_hi) := by
      have hu_lo_pos : 0 < u_lo := by unfold u_lo; positivity
      exact (continuousOn_const.mul (continuousOn_id.inv₀ fun u (hu : u ∈ Set.Icc u_lo u_hi) =>
        (lt_of_lt_of_le hu_lo_pos hu.1).ne')).integrableOn_compact (μ := volume) isCompact_Icc
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hint_Gu.norm hu_inv_int measurableSet_Icc hξ_bound).trans ?_
    rw [integral_const_mul]
    have hMpt_nn : 0 ≤ 2 * prodXiMax * M_pt := by
      have := prodXiMax_pos; have := prodRsqMin_pos; unfold M_pt; positivity
    calc (2 * prodXiMax * M_pt) * (∫ u in Set.Icc u_lo u_hi, u⁻¹)
        ≤ (2 * prodXiMax * M_pt) * (16 * Real.exp 16) :=
          mul_le_mul_of_nonneg_left (integral_u_inv_Icc_le hd_pos) hMpt_nn
      _ = C_box * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M := by unfold C_box M_pt; ring
  calc (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') *
          R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (fun n => conj (prodCoeff d_s Φ W F M n)))
      ≤ (∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') * (16 * coeffSq S (prodCoeff d_s Φ W F M))) +
        ‖∑ q' ∈ Qset', (prodPsi ((q' : ℝ) / Q') : ℂ) *
          ∑ c ∈ Finset.Icc 1 C₀,
            if hc : c * d_s * q' ≠ 0 then
              haveI : NeZero (c * d_s * q') := ⟨hc⟩
              ∫ u in Set.Icc u_lo u_hi, ∫ ξ in Set.Icc (-prodXiMax) prodXiMax,
                prodOffIntegrand d_s q' c ε F M Q' d Φ W u ξ
            else 0‖ := hreal_split
    _ ≤ C_diag * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M +
        C_box * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M := add_le_add hdiag_bd hoff_bd
    _ = (C_diag + C_box) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M := by ring

/-! ### 6. Main Exported Theorems: `watt_prod_sieve_discrete_gen` and `watt_prod_sieve_discrete` -/

/-- General discrete-spectrum Watt smooth product exceptional large sieve (without `Odd` hypotheses). -/
theorem watt_prod_sieve_discrete_gen {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ d_s : ℕ) (F M Y₁ KΦ KW : ℝ) (Φ W : ℝ → ℂ) (ε : ℤ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ d_s → |ε| = 1 →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ F → 1 ≤ M →
        4 * (d_s : ℝ) * F ≤ Q_lev →
        (d_s : ℝ) * F * M ≤ Q_lev →
        ((d_s : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        1 ≤ Y₁ → (d_s : ℝ) * F * Y₁ ≤ Q_lev →
        0 ≤ KΦ → 0 ≤ KW →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀ ∧ d_s ∣ q.1 * q.2) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μd μc : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ),
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) ε (fun j => μd q j + μc q j) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊,
              prodCoeff d_s Φ W F M n * B q i n‖ ^ 2 ∂(μd q 0)) ≤
          C * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * (Q_lev / (d_s : ℝ)) * F * M := by
  obtain ⟨C_off, hCoff_pos, hoff⟩ := offDiag_weighted_q'_sum_bound hδ
  obtain ⟨C_τ, hC_τ, hτ⟩ := nat_divisors_card_le_rpow hδ
  have hex_pos : 0 < (exceptionalMinimum ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos exceptionalMinimum_pos)
  let C_triv_exc : ℝ := (exceptionalMinimum ^ 2)⁻¹ * ((2 + 32 * Real.pi * Real.exp 8 / R15Spec.small) * 20)
  let C_small : ℝ := (nonExcConst + C_triv_exc * (65536 : ℝ) ^ (1 / δ)) *
    (16 * C_τ ^ 2 * 4 ^ (2 * δ))
  let C_large : ℝ :=
    nonExcConst * (16 * C_τ ^ 2 * 4 ^ (2 * δ)) + (exceptionalMinimum ^ 2)⁻¹ * C_τ * 4 ^ δ * C_off
  have hne_pos : 0 < nonExcConst := nonExcConst_pos
  have hCtriv_pos : 0 < C_triv_exc := by
    have := R15Spec.small_pos; unfold C_triv_exc; positivity
  have hClarge_pos : 0 < C_large := by unfold C_large; positivity
  refine ⟨max C_small C_large, lt_of_lt_of_le hClarge_pos (le_max_right _ _), ?_⟩
  intro R₀ S₀ d_s F M Y₁ KΦ KW Φ W ε hR₀ hS₀ hd_s hε Q_lev hF hM h4F_Q hFM_Q hcube hY₁ hFY₁_Q
    hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd Qset hQset Ω _ μd μc B a hWside
  set S : Finset ℕ := Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊
  set c_p : ℕ → ℂ := prodCoeff d_s Φ W F M
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hQlev_ge1 : 1 ≤ Q_lev := by
    unfold Q_lev; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hR₀, Nat.one_le_cast (α := ℝ) |>.mpr hS₀]
  have hds_pos : (0 : ℝ) < (d_s : ℝ) := Nat.cast_pos.mpr hd_s
  set Q' : ℝ := Q_lev / (d_s : ℝ)
  have hQlev_eq : Q_lev = (d_s : ℝ) * Q' := by unfold Q'; field_simp [hds_pos.ne']
  have h4F : 4 * F ≤ Q' := by unfold Q'; rw [le_div_iff₀ hds_pos]; linarith
  have hQ' : 1 ≤ Q' := by linarith
  have hQ'_pos : 0 < Q' := by linarith
  have hFM : F * M ≤ Q' := by unfold Q'; rw [le_div_iff₀ hds_pos]; linarith
  have hFY₁ : F * Y₁ ≤ Q' := by unfold Q'; rw [le_div_iff₀ hds_pos]; linarith
  have hΦ_b0 : ∀ x, ‖Φ x‖ ≤ KΦ := fun x => by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by omega) x
  have hW_b0 : ∀ x, ‖W x‖ ≤ KW := fun x => by simpa [iteratedDeriv_zero] using hW_bd 0 (by omega) x
  -- Step 1: Bound the discrete integral sum by `∑ q ∈ Qset, weightedPrice`.
  have hwp_sum :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) * ‖∑ n ∈ S, c_p n * B q i n‖ ^ 2 ∂(μd q 0)) ≤
      ∑ q ∈ Qset,
        (nonExcConst * coeffSq S c_p +
          weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n))) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hqm := hQset q hq
    have hq_pos : 0 < q.1 * q.2 := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (hR₀.trans hqm.1))
      (lt_of_lt_of_le Nat.zero_lt_one (hS₀.trans hqm.2.2.1))
    have : NeZero (q.1 * q.2) := ⟨hq_pos.ne'⟩
    have h1 := hWside q hq Y₁ hY₁ 0 S hS_pos c_p
    have hpkt : (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) S c_p 0 i‖ ^ 2) =
        fun i => Y₁ ^ (2 * a q i) * ‖∑ n ∈ S, c_p n * B q i n‖ ^ 2 := by
      funext i; simp only [packet, pow_zero, one_mul]
    unfold WeightedBound at h1
    rw [hpkt] at h1
    have hmono : (∫ i, Y₁ ^ (2 * a q i) * ‖∑ n ∈ S, c_p n * B q i n‖ ^ 2 ∂(μd q 0)) ≤
        ∫ i, Y₁ ^ (2 * a q i) * ‖∑ n ∈ S, c_p n * B q i n‖ ^ 2 ∂(μd q 0 + μc q 0) :=
      integral_mono_measure (Measure.le_add_right le_rfl)
        (Filter.Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) h1.1
    refine (hmono.trans h1.2).trans ?_
    have hlev : (d_s : ℝ) * F * M ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
      have hq_ge : Q_lev ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
        unfold Q_lev; push_cast
        exact mul_le_mul (Nat.cast_le.mpr hqm.1) (Nat.cast_le.mpr hqm.2.2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have hne := nonExc_prodCoeff_le (N := q.1 * q.2) hd_s hε hF hM hlev hΦ_supp hW_supp
    unfold weightedPrice
    have : (∑ k ∈ weightSet 0, R15Spec.holCost (q.1 * q.2) k S (fun n => conj (c_p n))) +
        R15Spec.ordinaryCost (q.1 * q.2) ε (2 ^ (2 * 0)) S (fun n => conj (c_p n)) +
        weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n)) +
        R15Spec.ordinaryCost (q.1 * q.2) (-ε) (2 ^ (2 * 0)) S c_p =
        ((∑ k ∈ weightSet 0, R15Spec.holCost (q.1 * q.2) k S (fun n => conj (c_p n))) +
          R15Spec.ordinaryCost (q.1 * q.2) ε 1 S (fun n => conj (c_p n)) +
          R15Spec.ordinaryCost (q.1 * q.2) (-ε) 1 S c_p) +
        weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n)) := by
      simp only [mul_zero, pow_zero]; ring
    rw [this]; linarith
  -- Common divisor bound `τ_div` for both `coeffSq` and `card_Qset_le`:
  set τ_div : ℕ := ⌊C_τ * (4 * Q_lev) ^ δ⌋₊
  have hτ_le_all : ∀ m : ℕ, 0 < m → m ≤ 4 * R₀ * S₀ → m.divisors.card ≤ τ_div := by
    intro m hm hle
    have h1 := hτ m hm
    have hmR : (m : ℝ) ≤ 4 * Q_lev := by
      unfold Q_lev
      have h : m ≤ 4 * (R₀ * S₀) := by rwa [mul_assoc] at hle
      exact_mod_cast h
    exact Nat.le_floor (h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hmR hδ.le) hC_τ.le))
  have hτ_fm : ∀ m : ℕ, 0 < m → m ≤ ⌊4 * F * M⌋₊ → m.divisors.card ≤ τ_div := by
    intro m hm hle
    refine hτ_le_all m hm ?_
    have h1 : (m : ℝ) ≤ 4 * F * M := (Nat.le_floor_iff (by positivity)).mp hle
    have h2 : 4 * F * M ≤ 4 * Q_lev := by nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
    have h3 : (m : ℝ) ≤ ((4 * R₀ * S₀ : ℕ) : ℝ) := by unfold Q_lev at h2; push_cast; linarith
    exact_mod_cast h3
  have hcsq := coeffSq_prodCoeff_le hd_s hF hM hKΦ hKW hΦ_supp hΦ_b0 hW_supp hW_b0 hτ_fm
  have hQcard := card_Qset_le hR₀ hS₀ hd_s Qset hQset hτ_le_all
  have hτ_cast : (τ_div : ℝ) ≤ C_τ * 4 ^ δ * Q_lev ^ δ := by
    have h1 : (τ_div : ℝ) ≤ C_τ * (4 * Q_lev) ^ δ := Nat.floor_le (by positivity)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1; linarith
  have hnonExc_sum :
      (∑ _q ∈ Qset, coeffSq S c_p) ≤
        16 * C_τ ^ 2 * 4 ^ (2 * δ) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hQδ_le : Q_lev ^ (2 * δ) ≤ Q_lev ^ (4 * δ) := Real.rpow_le_rpow_of_exponent_le hQlev_ge1 (by linarith)
    calc (Qset.card : ℝ) * coeffSq S c_p
        ≤ (4 * (τ_div : ℝ) * Q') * (4 * (τ_div : ℝ) * KΦ ^ 2 * KW ^ 2 * F * M) :=
          mul_le_mul hQcard hcsq (by unfold coeffSq; positivity) (by positivity)
      _ = 16 * (τ_div : ℝ) ^ 2 * KΦ ^ 2 * KW ^ 2 * Q' * F * M := by ring
      _ ≤ 16 * (C_τ * 4 ^ δ * Q_lev ^ δ) ^ 2 * KΦ ^ 2 * KW ^ 2 * Q' * F * M := by gcongr
      _ = 16 * C_τ ^ 2 * (4 ^ δ) ^ 2 * KΦ ^ 2 * KW ^ 2 * (Q_lev ^ δ) ^ 2 * Q' * F * M := by ring
      _ = 16 * C_τ ^ 2 * 4 ^ (2 * δ) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M := by
          rw [← Real.rpow_natCast (4 ^ δ) 2, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (Q_lev ^ δ) 2, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
      _ ≤ 16 * C_τ ^ 2 * 4 ^ (2 * δ) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M := by gcongr
  -- Step 2: Case split `Q_lev ^ δ < 65536` vs `65536 ≤ Q_lev ^ δ`!
  refine hwp_sum.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hQbig : 65536 ≤ Q_lev ^ δ
  · -- Large `Q_lev`: map `q ↦ q' = (q.1 * q.2) / d_s ∈ Qset'` with fiber size `≤ τ_div`, then apply `hoff`!
    set Qset' : Finset ℕ := (Finset.Icc 1 ⌊5 * Q'⌋₊).filter (fun q' => 3 / 4 * Q' ≤ (q' : ℝ))
    set d : ℝ := R15Spec.small / Y₁
    have hfib_sum :
        (∑ q ∈ Qset, weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n))) ≤
          (exceptionalMinimum ^ 2)⁻¹ * (τ_div : ℝ) *
            ∑ q' ∈ Qset', prodPsi ((q' : ℝ) / Q') *
              R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (fun n => conj (c_p n)) := by
      have hcost_nn : ∀ (N : ℕ), 0 ≤ R15Spec.cost N ε (R15Spec.profile 0 d) S (fun n => conj (c_p n)) := fun N => by
        unfold R15Spec.cost; exact integral_nonneg fun _ => sq_nonneg _
      have hwe_eq :
          (∑ q ∈ Qset, weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n))) =
          (exceptionalMinimum ^ 2)⁻¹ *
            ∑ q ∈ Qset, R15Spec.cost (q.1 * q.2) ε (R15Spec.profile 0 d) S (fun n => conj (c_p n)) := by
        rw [Finset.mul_sum]; rfl
      rw [hwe_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hex_pos.le
      have hmaps : ∀ q ∈ Qset, (q.1 * q.2) / d_s ∈ Qset' := by
        intro q hq
        have hqm := hQset q hq
        have hq_lo : Q_lev ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
          unfold Q_lev; push_cast
          exact mul_le_mul (Nat.cast_le.mpr hqm.1) (Nat.cast_le.mpr hqm.2.2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hq_hi : ((q.1 * q.2 : ℕ) : ℝ) ≤ 4 * Q_lev := by
          unfold Q_lev; push_cast
          have h1 : (q.1 : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hqm.2.1
          have h2 : (q.2 : ℝ) ≤ 2 * (S₀ : ℝ) := by exact_mod_cast hqm.2.2.2.1
          exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
        have hmul : (d_s : ℝ) * (((q.1 * q.2) / d_s : ℕ) : ℝ) = ((q.1 * q.2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hqm.2.2.2.2
        have hq'_lo : Q' ≤ (((q.1 * q.2) / d_s : ℕ) : ℝ) := by
          unfold Q'; rw [div_le_iff₀ hds_pos]; linarith
        have hq'_hi : (((q.1 * q.2) / d_s : ℕ) : ℝ) ≤ 4 * Q' := by
          unfold Q'; rw [show 4 * (Q_lev / (d_s : ℝ)) = 4 * Q_lev / (d_s : ℝ) by ring,
            le_div_iff₀ hds_pos]; linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_floor (by linarith)⟩, by linarith⟩
        have hposR : (0 : ℝ) < (((q.1 * q.2) / d_s : ℕ) : ℝ) := by linarith
        exact Nat.cast_pos.mp hposR
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_le_sum fun q' hq' => ?_
      have hfib_eq :
          (∑ q ∈ Qset.filter (fun q => (q.1 * q.2) / d_s = q'),
              R15Spec.cost (q.1 * q.2) ε (R15Spec.profile 0 d) S (fun n => conj (c_p n))) =
            ((Qset.filter (fun q => (q.1 * q.2) / d_s = q')).card : ℝ) *
              R15Spec.cost (d_s * q') ε (R15Spec.profile 0 d) S (fun n => conj (c_p n)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun q hqf => ?_
        have hfm := Finset.mem_filter.mp hqf
        have hdvd := (hQset q hfm.1).2.2.2.2
        rw [← hfm.2, Nat.mul_div_cancel' hdvd]
      rw [hfib_eq]
      by_cases hne : (Qset.filter (fun q => (q.1 * q.2) / d_s = q')).Nonempty
      · rcases hne with ⟨q₀, hq₀⟩
        have hq₀m := Finset.mem_filter.mp hq₀
        have hq₀_prop := hQset q₀ hq₀m.1
        have hds_q'_eq : d_s * q' = q₀.1 * q₀.2 := by rw [← hq₀m.2, Nat.mul_div_cancel' hq₀_prop.2.2.2.2]
        have hq'_in14 : (q' : ℝ) / Q' ∈ Set.Icc (1 : ℝ) 4 := by
          have hq_lo : Q_lev ≤ ((q₀.1 * q₀.2 : ℕ) : ℝ) := by
            unfold Q_lev; push_cast
            exact mul_le_mul (Nat.cast_le.mpr hq₀_prop.1) (Nat.cast_le.mpr hq₀_prop.2.2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hq_hi : ((q₀.1 * q₀.2 : ℕ) : ℝ) ≤ 4 * Q_lev := by
            unfold Q_lev; push_cast
            have h1 : (q₀.1 : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hq₀_prop.2.1
            have h2 : (q₀.2 : ℝ) ≤ 2 * (S₀ : ℝ) := by exact_mod_cast hq₀_prop.2.2.2.1
            exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
          have hmul : (d_s : ℝ) * (q' : ℝ) = ((q₀.1 * q₀.2 : ℕ) : ℝ) := by exact_mod_cast hds_q'_eq
          refine ⟨(one_le_div hQ'_pos).mpr ?_, (div_le_iff₀ hQ'_pos).mpr ?_⟩
          · unfold Q'; rw [div_le_iff₀ hds_pos]; linarith
          · unfold Q'; rw [show 4 * (Q_lev / (d_s : ℝ)) = 4 * Q_lev / (d_s : ℝ) by ring,
              le_div_iff₀ hds_pos]; linarith
        rw [prodPsi_eq_one hq'_in14, one_mul]
        have hcard_le : (Qset.filter (fun q => (q.1 * q.2) / d_s = q')).card ≤ τ_div := by
          have hinj : (Qset.filter (fun q => (q.1 * q.2) / d_s = q')).card ≤ (d_s * q').divisors.card := by
            refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
            · intro q hqf
              have hm := Finset.mem_filter.mp hqf
              have hp := hQset q hm.1
              have heq : q.1 * q.2 = d_s * q' := by rw [← hm.2, Nat.mul_div_cancel' hp.2.2.2.2]
              have hq12_pos : 0 < d_s * q' := by rw [hds_q'_eq]; exact Nat.mul_pos (by omega) (by omega)
              exact Nat.mem_divisors.mpr ⟨⟨q.2, heq.symm⟩, hq12_pos.ne'⟩
            · intro q₁ h₁ q₂ h₂ hfst
              have hm1 := Finset.mem_filter.mp h₁
              have hm2 := Finset.mem_filter.mp h₂
              have hp1 := hQset q₁ hm1.1
              have hp2 := hQset q₂ hm2.1
              have he1 : q₁.1 * q₁.2 = d_s * q' := by rw [← hm1.2, Nat.mul_div_cancel' hp1.2.2.2.2]
              have he2 : q₂.1 * q₂.2 = d_s * q' := by rw [← hm2.2, Nat.mul_div_cancel' hp2.2.2.2.2]
              have hq1_pos : 0 < q₁.1 := by omega
              have hsnd : q₁.2 = q₂.2 := Nat.eq_of_mul_eq_mul_left hq1_pos (by rw [he1, ← he2, hfst])
              exact Prod.ext hfst hsnd
          have hds_q'_pos : 0 < d_s * q' := by rw [hds_q'_eq]; exact Nat.mul_pos (by omega) (by omega)
          have hds_q'_le : d_s * q' ≤ 4 * R₀ * S₀ := by
            rw [hds_q'_eq]
            calc q₀.1 * q₀.2 ≤ (2 * R₀) * (2 * S₀) := Nat.mul_le_mul hq₀_prop.2.1 hq₀_prop.2.2.2.1
              _ = 4 * R₀ * S₀ := by ring
          exact hinj.trans (hτ_le_all (d_s * q') hds_q'_pos hds_q'_le)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (hcost_nn _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg τ_div) (mul_nonneg (prodPsi_nonneg _) (hcost_nn _))
    have hoff_app := hoff hd_s hε hF hM hQ' hY₁ hQlev_eq hFM hFY₁ h4F hcube hQbig
      hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd
    have hexc_le :
        (∑ q ∈ Qset, weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n))) ≤
          ((exceptionalMinimum ^ 2)⁻¹ * C_τ * 4 ^ δ * C_off) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M := by
      have hQ3_le : Q_lev ^ (3 * δ) ≤ Q_lev ^ (4 * δ) := Real.rpow_le_rpow_of_exponent_le hQlev_ge1 (by linarith)
      calc (∑ q ∈ Qset, weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n)))
          ≤ (exceptionalMinimum ^ 2)⁻¹ * (τ_div : ℝ) *
              (C_off * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) :=
            hfib_sum.trans (mul_le_mul_of_nonneg_left hoff_app (by positivity))
        _ ≤ (exceptionalMinimum ^ 2)⁻¹ * (C_τ * 4 ^ δ * Q_lev ^ δ) *
              (C_off * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (2 * δ) * Q' * F * M) := by gcongr
        _ = ((exceptionalMinimum ^ 2)⁻¹ * C_τ * 4 ^ δ * C_off) * KΦ ^ 2 * KW ^ 2 *
              (Q_lev ^ δ * Q_lev ^ (2 * δ)) * Q' * F * M := by ring
        _ = ((exceptionalMinimum ^ 2)⁻¹ * C_τ * 4 ^ δ * C_off) * KΦ ^ 2 * KW ^ 2 *
              Q_lev ^ (3 * δ) * Q' * F * M := by
            rw [← Real.rpow_add (by linarith), show δ + 2 * δ = 3 * δ by ring]
        _ ≤ ((exceptionalMinimum ^ 2)⁻¹ * C_τ * 4 ^ δ * C_off) * KΦ ^ 2 * KW ^ 2 *
              Q_lev ^ (4 * δ) * Q' * F * M := by gcongr
    calc nonExcConst * (∑ _q ∈ Qset, coeffSq S c_p) +
            ∑ q ∈ Qset, weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n))
        ≤ nonExcConst * (16 * C_τ ^ 2 * 4 ^ (2 * δ) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M) +
            ((exceptionalMinimum ^ 2)⁻¹ * C_τ * 4 ^ δ * C_off) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M := by
          exact add_le_add (mul_le_mul_of_nonneg_left hnonExc_sum nonExcConst_pos.le) hexc_le
      _ = C_large * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M := by unfold C_large; ring
      _ ≤ max C_small C_large * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M := by
          gcongr; exact le_max_right _ _
  · -- Small `Q_lev` (`Q_lev ^ δ < 65536`): `Y₁ ≤ Q_lev ≤ 65536 ^ (1 / δ)`, use `weightedExceptionalCost_trivial_le`!
    have hY₁_bd : Y₁ ≤ (65536 : ℝ) ^ (1 / δ) := by
      have hQδ_lt : Q_lev ^ δ ≤ 65536 := le_of_not_ge hQbig
      have hQ_le : Q_lev ≤ (65536 : ℝ) ^ (1 / δ) := by
        calc Q_lev = (Q_lev ^ δ) ^ (1 / δ) := by
              rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hδ.ne', Real.rpow_one]
          _ ≤ (65536 : ℝ) ^ (1 / δ) := Real.rpow_le_rpow (by positivity) hQδ_lt (by positivity)
      have hY_Q : Y₁ ≤ Q_lev := by nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hd_s]
      exact hY_Q.trans hQ_le
    have hexc_triv :
        (∑ q ∈ Qset, weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n))) ≤
          C_triv_exc * (65536 : ℝ) ^ (1 / δ) * (∑ _q ∈ Qset, coeffSq S c_p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqm := hQset q hq
      have hq_pos : 0 < q.1 * q.2 := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (hR₀.trans hqm.1))
        (lt_of_lt_of_le Nat.zero_lt_one (hS₀.trans hqm.2.2.1))
      have : NeZero (q.1 * q.2) := ⟨hq_pos.ne'⟩
      have hlev : (d_s : ℝ) * F * M ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
        have hq_ge : Q_lev ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
          unfold Q_lev; push_cast
          exact mul_le_mul (Nat.cast_le.mpr hqm.1) (Nat.cast_le.mpr hqm.2.2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      have ht := weightedExceptionalCost_trivial_le (N := q.1 * q.2) hd_s hε hF hM hY₁ hlev hΦ_supp hW_supp
      refine ht.trans ?_
      have hcsq_nn : 0 ≤ coeffSq S c_p := by unfold coeffSq; positivity
      have h1 : C_triv_exc * Y₁ * coeffSq S c_p ≤ C_triv_exc * (65536 : ℝ) ^ (1 / δ) * coeffSq S c_p := by
        gcongr
      exact h1
    calc nonExcConst * (∑ _q ∈ Qset, coeffSq S c_p) +
            ∑ q ∈ Qset, weightedExceptionalCost (q.1 * q.2) ε Y₁ S (fun n => conj (c_p n))
        ≤ (nonExcConst + C_triv_exc * (65536 : ℝ) ^ (1 / δ)) *
            (∑ _q ∈ Qset, coeffSq S c_p) := by
          have : nonExcConst * (∑ _q ∈ Qset, coeffSq S c_p) +
              C_triv_exc * (65536 : ℝ) ^ (1 / δ) * (∑ _q ∈ Qset, coeffSq S c_p) =
              (nonExcConst + C_triv_exc * (65536 : ℝ) ^ (1 / δ)) * (∑ _q ∈ Qset, coeffSq S c_p) := by ring
          rw [← this]
          exact add_le_add le_rfl hexc_triv
      _ ≤ (nonExcConst + C_triv_exc * (65536 : ℝ) ^ (1 / δ)) *
            (16 * C_τ ^ 2 * 4 ^ (2 * δ) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M) := by
          gcongr
      _ = C_small * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M := by unfold C_small; ring
      _ ≤ max C_small C_large * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * Q' * F * M := by
          gcongr; exact le_max_left _ _

/-- Exact Slot 3 contract theorem: discrete-spectrum Watt smooth product exceptional large sieve. -/
theorem watt_prod_sieve_discrete {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ d_s : ℕ) (F M Y₁ KΦ KW : ℝ) (Φ W : ℝ → ℂ) (ε : ℤ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ d_s → Odd d_s → |ε| = 1 →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ F → 1 ≤ M → M ≤ Q_lev →
        4 * (d_s : ℝ) * F ≤ Q_lev →
        (d_s : ℝ) * F * M ≤ Q_lev →
        ((d_s : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        1 ≤ Y₁ → (d_s : ℝ) * F * Y₁ ≤ Q_lev →
        0 ≤ KΦ → 0 ≤ KW →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀ ∧
            Odd (q.1 * q.2) ∧ d_s ∣ q.1 * q.2) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μd μc : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ),
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) ε (fun j => μd q j + μc q j) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_s : ℝ) * F * M⌋₊,
              prodCoeff d_s Φ W F M n * B q i n‖ ^ 2 ∂(μd q 0)) ≤
          C * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ) * (Q_lev / (d_s : ℝ)) * F * M := by
  obtain ⟨C, hC, hgen⟩ := watt_prod_sieve_discrete_gen hδ
  refine ⟨C, hC, ?_⟩
  intro R₀ S₀ d_s F M Y₁ KΦ KW Φ W ε hR₀ hS₀ hd_s _hOdd_d hε _Q_lev hF hM _hMQ h4F hFM hcube hY₁ hFY₁
    hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd Qset hQset Ω _ μd μc B a hWside
  exact hgen R₀ S₀ d_s F M Y₁ KΦ KW Φ W ε hR₀ hS₀ hd_s hε hF hM h4F hFM hcube hY₁ hFY₁
    hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd Qset
    (fun q hq => ⟨(hQset q hq).1, (hQset q hq).2.1, (hQset q hq).2.2.1, (hQset q hq).2.2.2.1, (hQset q hq).2.2.2.2.2⟩)
    Ω μd μc B a hWside

end Bfi47Spec.Watt
end

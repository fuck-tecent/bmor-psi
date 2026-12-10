import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.VLower
import Conjectures.Goldbach.KcTargetThm18ExceptionalSet.SupIntervals

/-!
# Theorem 1.8 Exceptional-Set Deduction (`ExceptionalSet`)

Deduces Karalis-Cleveland Theorem 1.8 (`KcThm18.thm18_exceptional_set_of_grh`) from:
- `KcThm18.cor106_ii_abs_sum` (L¹-over-multipliers Vaughan/Type-I/Type-II bound),
- `KcThm16.Sieve.prime_pair_interval_sieve` (per-`a` boundary-strip trimming for arbitrary
  intervals `[x, y] ⊆ [0, N]`, including short intervals with `u₂ < u₁`),
- `Conjectures.Goldbach.GrhProgressionError` (explicit lower bound `|P i| ≥ L^(2·7^i B) / (8·7^i B log L)`).
-/

noncomputable section

namespace KcThm18

open Finset Filter Topology ArithmeticFunction KcThm16 KcThm16.MinRed KcThm16.TypeI
open scoped BigOperators ArithmeticFunction.Moebius Classical

/-! ### Section 1: Lower bound on `|(P i)|` and `|Fam|` -/

/-- Lower bound on the cardinality of each marked prime block `P i` via `GrhProgressionError`. -/
lemma markSet_card_lower (hGRH : KcThm16.GRHHyp) :
    ∃ N_pi : ℕ, ∀ N : ℕ, N_pi ≤ N →
      let L := Real.log (N : ℝ)
      ∀ (B θ₂ : ℝ) (k : ℕ), 2 ≤ B → 0 < θ₂ → θ₂ < 1 / 2 → 1 ≤ k →
        (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ L ^ θ₂ →
        let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
          L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B))
        ∀ i : Fin k,
          L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) / (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B * Real.log L) ≤
            ((P i).card : ℝ) := by
  obtain ⟨C_grh, hC_grh, hprog⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  -- Find Y₀ such that for all y ≥ Y₀, (2*C_grh + 2) * y * (4 * log y)^2 ≤ y^2 / 4 and y ≥ 16
  have hlog_ev : ∀ᶠ y : ℝ in atTop,
      (16 : ℝ) ≤ y ∧
      (2 * C_grh + 2) * (4 * Real.log y) ^ 2 ≤ (1 / 4 : ℝ) * y ∧
      Real.log y ≤ Real.sqrt y := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).bound
      (show (0 : ℝ) < (1 / 4 : ℝ) / (16 * (2 * C_grh + 2)) by positivity)
    have h2 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one
    filter_upwards [eventually_ge_atTop (16 : ℝ), h1, h2] with y hy h1' h2'
    have hy0 : 0 < y := by linarith
    have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_ofNat, Real.rpow_one,
      abs_of_nonneg (sq_nonneg _), abs_of_pos hy0] at h1'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg hlogy0, abs_of_pos (Real.rpow_pos_of_pos hy0 _), ← Real.sqrt_eq_rpow] at h2'
    refine ⟨hy, ?_, by linarith⟩
    have hpos : 0 < 16 * (2 * C_grh + 2) := by positivity
    have hm := mul_le_mul_of_nonneg_left h1' hpos.le
    calc (2 * C_grh + 2) * (4 * Real.log y) ^ 2 = (16 * (2 * C_grh + 2)) * (Real.log y) ^ 2 := by ring
      _ ≤ (16 * (2 * C_grh + 2)) * ((1 / 4 : ℝ) / (16 * (2 * C_grh + 2)) * y) := hm
      _ = (1 / 4 : ℝ) * y := by field_simp [hpos.ne']
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hlog_ev
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevN : ∀ᶠ N : ℕ in atTop,
      16 ≤ N ∧ max 16 (Real.sqrt (max Y₀ 16)) ≤ Real.log (N : ℝ) :=
    (eventually_ge_atTop 16).and (hL_tend.eventually_ge_atTop _)
  obtain ⟨N_pi, hN_pi⟩ := eventually_atTop.mp hevN
  refine ⟨N_pi, fun N hN => ?_⟩
  obtain ⟨hN16, hLge⟩ := hN_pi N hN
  dsimp only
  set L := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hLge
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL0 : 0 < Real.log L := Real.log_pos (by linarith)
  intro B θ₂ k hB hθ₂0 hθ₂half hk hlam_hi i
  set P := fun j : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((j : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧
    (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((j : ℕ) : ℝ) * B))
  set c_i : ℝ := (7 : ℝ) ^ ((i : ℕ) : ℝ) * B with hci_def
  have h7_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ ((i : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact one_le_pow₀ (by norm_num)
  have hci_ge2 : 2 ≤ c_i := by rw [hci_def]; nlinarith
  have hci_pos : 0 < c_i := by linarith
  have hci_le : c_i * Real.log L ≤ L ^ θ₂ := by
    have hpow : (7 : ℝ) ^ ((i : ℕ) : ℝ) ≤ (7 : ℝ) ^ (k - 1) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : c_i ≤ (7 : ℝ) ^ (k - 1) * B := by
      rw [hci_def]; exact mul_le_mul_of_nonneg_right hpow (by linarith)
    exact (mul_le_mul_of_nonneg_right h1 hlogL0.le).trans hlam_hi
  set y : ℝ := L ^ c_i with hy_def
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hL0 c_i
  have hy_ge_L2 : L ^ 2 ≤ y := by
    rw [hy_def, ← Real.rpow_natCast L 2]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hy_ge_Y0 : max Y₀ 16 ≤ y := by
    have hsq : max Y₀ 16 ≤ L ^ 2 := by
      have h1 : Real.sqrt (max Y₀ 16) ≤ L := (le_max_right _ _).trans hLge
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    exact hsq.trans hy_ge_L2
  obtain ⟨hy16, herr_grh, hlogy_sqrt⟩ := hY₀ y ((le_max_left Y₀ 16).trans hy_ge_Y0)
  have hy2_eq : y ^ 2 = L ^ (2 * c_i) := by
    rw [hy_def, ← Real.rpow_natCast (L ^ c_i) 2, ← Real.rpow_mul hL0.le]
    congr 1; push_cast; ring
  have hy2_le_N : y ^ 2 ≤ (N : ℝ) := by
    have hLθ : L ^ θ₂ ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hθ₂half.le
    have h2sqrt : 2 * Real.sqrt L ≤ L := by
      have h4 : (4 : ℝ) ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hL0.le]; nlinarith
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
      nlinarith
    have h2ci : 2 * (c_i * Real.log L) ≤ L := by linarith
    rw [hy2_eq, Real.rpow_def_of_pos hL0]
    calc Real.exp (Real.log L * (2 * c_i)) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) := Real.exp_log hNpos
  set X₁ : ℕ := ⌊y⌋₊
  set X₂ : ℕ := ⌊y ^ 2⌋₊
  have hX₁_ge2 : 2 ≤ X₁ := Nat.le_floor (by push_cast; linarith)
  have hX₁_le_y : (X₁ : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hX₂_le_y2 : (X₂ : ℝ) ≤ y ^ 2 := Nat.floor_le (sq_nonneg y)
  have hX₂_gt : y ^ 2 - 1 < (X₂ : ℝ) := by linarith [Nat.lt_floor_add_one (y ^ 2)]
  have hX₁_le_X₂ : X₁ ≤ X₂ := Nat.floor_mono (by nlinarith)
  have hX₂_ge2 : 2 ≤ X₂ := hX₁_ge2.trans hX₁_le_X₂
  have hX₂_le_N : X₂ ≤ N := Nat.floor_le_of_le hy2_le_N
  -- Apply GrhProgressionError at q = 1, a = 0 to X₁ and X₂
  have hpsi_bd : ∀ X : ℕ, 2 ≤ X → (X : ℝ) ≤ y ^ 2 →
      |∑ p ∈ Finset.range (X + 1), Λ p - (X : ℝ)| ≤ C_grh * y * (4 * Real.log y) ^ 2 := by
    intro X hX2 hXy2
    have hp := hprog 1 0 X one_pos (Nat.coprime_one_right 0) hX2
    have hfilt : (Finset.range (X + 1)).filter (fun m => m % 1 = 0 % 1) = Finset.range (X + 1) :=
      Finset.filter_true_of_mem fun _ _ => by omega
    rw [hfilt, Nat.totient_one, Nat.cast_one, div_one, mul_one] at hp
    have hsq : Real.sqrt (X : ℝ) ≤ y := by
      calc Real.sqrt (X : ℝ) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hXy2
        _ = y := Real.sqrt_sq hy_pos.le
    have hlogX : Real.log (2 * (X : ℝ)) ≤ 4 * Real.log y := by
      have h2X : 2 * (X : ℝ) ≤ y ^ 4 := by
        calc 2 * (X : ℝ) ≤ 2 * y ^ 2 := by linarith only [hXy2]
          _ ≤ y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hy16]) (sq_nonneg y)
          _ = y ^ 4 := by ring
      have hXpos : (0 : ℝ) < 2 * (X : ℝ) := by exact_mod_cast (show 0 < 2 * X by omega)
      calc Real.log (2 * (X : ℝ)) ≤ Real.log (y ^ 4) := Real.log_le_log hXpos h2X
        _ = 4 * Real.log y := by rw [Real.log_pow]; push_cast; ring
    have hlogX_nn : 0 ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
    refine hp.trans ?_
    gcongr
  have hIoc_eq : Finset.Icc (X₁ + 1) X₂ = Finset.range (X₂ + 1) \ Finset.range (X₁ + 1) := by
    ext p; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]; omega
  have hpsi_Icc : y ^ 2 - y - 1 - 2 * C_grh * y * (4 * Real.log y) ^ 2 ≤
      ∑ p ∈ Finset.Icc (X₁ + 1) X₂, Λ p := by
    rw [hIoc_eq, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega))]
    have h1 := (abs_le.mp (hpsi_bd X₂ hX₂_ge2 hX₂_le_y2)).1
    have h2 := (abs_le.mp (hpsi_bd X₁ hX₁_ge2 (by nlinarith))).2
    linarith
  have hpp := vonMangoldt_sub_primes_Icc_le (X₁ + 1) X₂ (fun _ => (1 : ℝ)) 1
    (fun _ => ⟨zero_le_one, le_rfl⟩) hX₂_ge2
  simp only [mul_one] at hpp
  have hpp_bd : 2 * Real.sqrt (X₂ : ℝ) * (Real.log (X₂ : ℝ)) ^ 2 ≤ 2 * y * (4 * Real.log y) ^ 2 := by
    have hsq : Real.sqrt (X₂ : ℝ) ≤ y :=
      (Real.sqrt_le_sqrt hX₂_le_y2).trans_eq (Real.sqrt_sq hy_pos.le)
    have hlog : Real.log (X₂ : ℝ) ≤ 4 * Real.log y := by
      have hX2pos : (0 : ℝ) < (X₂ : ℝ) := by exact_mod_cast (show 0 < X₂ by omega)
      have hX2_y4 : (X₂ : ℝ) ≤ y ^ 4 := by
        calc (X₂ : ℝ) ≤ y ^ 2 := hX₂_le_y2
          _ ≤ y ^ 2 * y ^ 2 := le_mul_of_one_le_left (sq_nonneg y) (by nlinarith only [hy16])
          _ = y ^ 4 := by ring
      calc Real.log (X₂ : ℝ) ≤ Real.log (y ^ 4) := Real.log_le_log hX2pos hX2_y4
        _ = 4 * Real.log y := by rw [Real.log_pow]; push_cast; ring
    have hlog_nn : 0 ≤ Real.log (X₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X₂ by omega))
    gcongr
  have htheta_all : (1 / 2 : ℝ) * y ^ 2 ≤
      ∑ p ∈ (Finset.Icc (X₁ + 1) X₂).filter Nat.Prime, Real.log (p : ℝ) := by
    have h1 := (abs_le.mp hpp).2
    have h2 : (2 * C_grh + 2) * y * (4 * Real.log y) ^ 2 ≤ (1 / 4 : ℝ) * y ^ 2 := by
      calc (2 * C_grh + 2) * y * (4 * Real.log y) ^ 2
          = y * ((2 * C_grh + 2) * (4 * Real.log y) ^ 2) := by ring
        _ ≤ y * ((1 / 4 : ℝ) * y) := mul_le_mul_of_nonneg_left herr_grh hy_pos.le
        _ = (1 / 4 : ℝ) * y ^ 2 := by ring
    have h3 : y + 1 ≤ (1 / 4 : ℝ) * y ^ 2 := by nlinarith only [hy16]
    linarith only [hpsi_Icc, h1, hpp_bd, h2, h3]
  -- Compare (Icc (X₁ + 1) X₂).filter Nat.Prime with P i (they differ only on primes dividing N)
  have hy2_eq' : y ^ 2 = L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) := by
    rw [hy2_eq, hci_def]; congr 1; ring
  set S_pr := (Finset.Icc (X₁ + 1) X₂).filter Nat.Prime
  have hPi_sub : P i ⊆ S_pr := by
    intro ℓ hℓ
    obtain ⟨_, hpr, _, hlo, hhi⟩ := Finset.mem_filter.mp hℓ
    rw [← hy_def] at hlo; rw [← hy2_eq'] at hhi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpr⟩
    · have : X₁ < ℓ := Nat.floor_lt hy_pos.le |>.mpr hlo
      omega
    · exact Nat.le_floor hhi
  have hdiff_sub : S_pr \ P i ⊆ N.primeFactors := by
    intro ℓ hℓ
    obtain ⟨hS, hnot⟩ := Finset.mem_sdiff.mp hℓ
    obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hS
    have hI' := Finset.mem_Icc.mp hI
    have hlo : y < (ℓ : ℝ) := by
      have : (X₁ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hI'.1
      linarith [Nat.lt_floor_add_one y]
    have hhi : (ℓ : ℝ) ≤ y ^ 2 := (by exact_mod_cast hI'.2 : (ℓ : ℝ) ≤ (X₂ : ℝ)).trans hX₂_le_y2
    have hℓ1 : 1 ≤ ℓ := hpr.one_le
    have hℓN : ℓ ≤ N := hI'.2.trans hX₂_le_N
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, by omega⟩
    by_contra hndvd
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ1, hℓN⟩, hpr, hndvd,
      hy_def ▸ hlo, hy2_eq' ▸ hhi⟩)
  have hlog_pi_le : ∀ ℓ ∈ S_pr, Real.log (ℓ : ℝ) ≤ 2 * (c_i * Real.log L) := by
    intro ℓ hℓ
    obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hℓ
    have hℓ_le : (ℓ : ℝ) ≤ y ^ 2 := (by exact_mod_cast (Finset.mem_Icc.mp hI).2 : (ℓ : ℝ) ≤ (X₂ : ℝ)).trans hX₂_le_y2
    calc Real.log (ℓ : ℝ) ≤ Real.log (y ^ 2) := Real.log_le_log (by exact_mod_cast hpr.pos) hℓ_le
      _ = 2 * Real.log y := by rw [Real.log_pow]; push_cast; ring
      _ = 2 * (c_i * Real.log L) := by rw [hy_def, Real.log_rpow hL0]
  have hdiff_sum : ∑ ℓ ∈ S_pr \ P i, Real.log (ℓ : ℝ) ≤ (1 / 4 : ℝ) * y ^ 2 := by
    have hpf : (N.primeFactors.card : ℝ) ≤ 2 * L := KcThm16.primeFactors_card_le_two_log (by omega)
    have hcard_diff : ((S_pr \ P i).card : ℝ) ≤ 2 * L :=
      (by exact_mod_cast Finset.card_le_card hdiff_sub : ((S_pr \ P i).card : ℝ) ≤ _).trans hpf
    have hlogy_eq : c_i * Real.log L = Real.log y := by rw [hy_def, Real.log_rpow hL0]
    have hL_le_sqrt : L ≤ Real.sqrt y := by
      rw [Real.le_sqrt hL0.le hy_pos.le]; exact hy_ge_L2
    have h4Ly : 4 * L * Real.log y ≤ (1 / 4 : ℝ) * y ^ 2 := by
      have h1 : L * Real.log y ≤ Real.sqrt y * Real.sqrt y :=
        mul_le_mul hL_le_sqrt hlogy_sqrt (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hy_pos.le] at h1
      nlinarith only [h1, hy16]
    calc ∑ ℓ ∈ S_pr \ P i, Real.log (ℓ : ℝ)
        ≤ ∑ _ℓ ∈ S_pr \ P i, (2 * Real.log y) := Finset.sum_le_sum fun ℓ hℓ => by
          rw [← hlogy_eq]; exact hlog_pi_le ℓ (Finset.sdiff_subset hℓ)
      _ = ((S_pr \ P i).card : ℝ) * (2 * Real.log y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * (2 * Real.log y) := mul_le_mul_of_nonneg_right hcard_diff (mul_nonneg zero_le_two (Real.log_nonneg (by linarith)))
      _ = 4 * L * Real.log y := by ring
      _ ≤ (1 / 4 : ℝ) * y ^ 2 := h4Ly
  have hPi_theta : (1 / 4 : ℝ) * y ^ 2 ≤ ∑ ℓ ∈ P i, Real.log (ℓ : ℝ) := by
    have hsplit := Finset.sum_sdiff hPi_sub (f := fun ℓ : ℕ => Real.log (ℓ : ℝ))
    linarith only [hsplit, htheta_all, hdiff_sum]
  have hPi_upper : ∑ ℓ ∈ P i, Real.log (ℓ : ℝ) ≤ ((P i).card : ℝ) * (2 * (c_i * Real.log L)) := by
    calc ∑ ℓ ∈ P i, Real.log (ℓ : ℝ)
        ≤ ∑ _ℓ ∈ P i, (2 * (c_i * Real.log L)) := Finset.sum_le_sum fun ℓ hℓ => hlog_pi_le ℓ (hPi_sub hℓ)
      _ = ((P i).card : ℝ) * (2 * (c_i * Real.log L)) := by rw [Finset.sum_const, nsmul_eq_mul]
  change L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) / (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B * Real.log L) ≤ ((P i).card : ℝ)
  rw [← hy2_eq', div_le_iff₀ (show (0 : ℝ) < 8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B * Real.log L by positivity)]
  have heq : ((P i).card : ℝ) * (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B * Real.log L) =
      4 * (((P i).card : ℝ) * (2 * (c_i * Real.log L))) := by
    rw [hci_def]; ring
  linarith only [hPi_theta, hPi_upper, heq]

/-- Product-of-blocks lower bound `∏ i, (P i).card ≤ Fam.card` when the blocks are pairwise disjoint
and every product lies in `[1, N]`. -/
lemma card_prod_markSet_le_fam {N k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcThm16.markSet N k lam i) (KcThm16.markSet N k lam j))
    (hprod_le : ∀ f : Fin k → ℕ, (∀ i, f i ∈ KcThm16.markSet N k lam i) → ∏ i : Fin k, f i ≤ N) :
    ∏ i : Fin k, (KcThm16.markSet N k lam i).card ≤
      ((Finset.Icc 1 N).filter (KcThm16.InA N k lam)).card := by
  have hpi_card : (Fintype.piFinset (KcThm16.markSet N k lam)).card =
      ∏ i : Fin k, (KcThm16.markSet N k lam i).card :=
    Fintype.card_piFinset _
  rw [← hpi_card]
  refine Finset.card_le_card_of_injOn (fun f : Fin k → ℕ => ∏ i : Fin k, f i) ?_ ?_
  · intro f hf
    have hf' : ∀ i : Fin k, f i ∈ KcThm16.markSet N k lam i := Fintype.mem_piFinset.mp hf
    have hpos : 1 ≤ ∏ i : Fin k, f i :=
      Finset.one_le_prod fun i _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hf' i)).1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hprod_le f hf'⟩,
      (MinRed.inA_iff_prod hdisj _).mpr ⟨f, hf', rfl⟩⟩
  · intro f hf g hg heq
    dsimp only at heq
    have hf' : ∀ i : Fin k, f i ∈ KcThm16.markSet N k lam i := Fintype.mem_piFinset.mp hf
    have hg' : ∀ i : Fin k, g i ∈ KcThm16.markSet N k lam i := Fintype.mem_piFinset.mp hg
    funext i
    have hfi_pr : (f i).Prime := (Finset.mem_filter.mp (hf' i)).2.1
    have hdvd : f i ∣ ∏ j : Fin k, g j := by
      rw [← heq]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    have hpdvd_ex : ∃ j ∈ (Finset.univ : Finset (Fin k)), f i ∣ g j := by
      have hgen : ∀ (s : Finset (Fin k)), f i ∣ ∏ j ∈ s, g j → ∃ j ∈ s, f i ∣ g j := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          intro h1
          simp only [Finset.prod_empty] at h1
          exact absurd (Nat.dvd_one.mp h1) hfi_pr.ne_one
        | cons x s hx ih =>
          intro h2
          rw [Finset.prod_cons] at h2
          rcases hfi_pr.dvd_mul.mp h2 with hpx | hps
          · exact ⟨x, Finset.mem_cons_self x s, hpx⟩
          · obtain ⟨j, hj, hpj⟩ := ih hps
            exact ⟨j, Finset.mem_cons.mpr (Or.inr hj), hpj⟩
      exact hgen Finset.univ hdvd
    obtain ⟨j, _, hfj⟩ := hpdvd_ex
    have hgj_pr : (g j).Prime := (Finset.mem_filter.mp (hg' j)).2.1
    have hfg : f i = g j := (Nat.prime_dvd_prime_iff_eq hfi_pr hgj_pr).mp hfj
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i j hne) (hf' i) (hfg ▸ hg' j)
    subst hij; exact hfg

/-! ### Section 2: Per-multiplier trimming & snapping for arbitrary `[x, y] ⊆ [0, N]` -/

set_option maxHeartbeats 800000 in
/-- Per-multiplier boundary trimming and integer snapping for ANY `[x, y] ⊆ [0, N]` (no lower bound
on `y - x`). Covers both `u₁ ≤ u₂` (reduces to interior integer interval `[u₁, u₂]`) and `u₂ < u₁`
(bounds the full error directly by `(3 * C_s + 4) * Sa N a * (η * N / a)`). -/
lemma per_a_trim_bound {N a : ℕ} {C_s η x y : ℝ}
    (hN16 : 16 ≤ N) (hEven : Even N)
    (ha1 : 1 ≤ a) (_ha_odd : Odd a) (_ha_sq : Squarefree a) (ha_cop : Nat.Coprime a N)
    (_ha_N14 : (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4))
    (hC_s : 0 < C_s)
    (hsieve : ∀ u v : ℕ, u ≤ v → v ≤ N / a → (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((v - u : ℕ) : ℝ) →
      (((Finset.Icc u v).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)).card : ℝ) ≤
        C_s * KcThm16.Sa N a * ((v - u : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hηN4 : 4 ≤ η * (N : ℝ))
    (hη_over_a : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ η * (N : ℝ) / (a : ℝ))
    (hL2_over_a : 4 * (Real.log (N : ℝ)) ^ 2 ≤ η * (N : ℝ) / (a : ℝ))
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyN : y ≤ (N : ℝ)) :
    let x' : ℝ := max x (η * (N : ℝ))
    let y' : ℝ := min y ((1 - η) * (N : ℝ))
    let u₁ : ℕ := ⌈x'⌉₊
    let u₂ : ℕ := ⌊y'⌋₊
    let R_full : ℝ := ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
      a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
    let R_int : ℝ := ∑ p ∈ (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
    (u₁ ≤ u₂ →
      |R_full - KcThm16.Sa N a * (y - x) / (a : ℝ)| ≤
        |R_int - KcThm16.Sa N a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)| +
          (3 * C_s + 3) * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ))) ∧
    (u₂ < u₁ →
      |R_full - KcThm16.Sa N a * (y - x) / (a : ℝ)| ≤
        (3 * C_s + 4) * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ))) := by
  dsimp only
  set L := Real.log (N : ℝ)
  set x' : ℝ := max x (η * (N : ℝ))
  set y' : ℝ := min y ((1 - η) * (N : ℝ))
  set u₁ : ℕ := ⌈x'⌉₊
  set u₂ : ℕ := ⌊y'⌋₊
  set S_full := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
    a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
  set S_int := (Finset.Icc u₁ u₂).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hSa_ge_half : (1 / 2 : ℝ) ≤ KcThm16.Sa N a := by
    unfold KcThm16.Sa
    have h1 : (1 / 2 : ℝ) ≤ KcThm16.Sval N := KcThm16.Sval_ge_half N
    have h2 : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine Finset.one_le_prod₀ fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := fun h2 => by
        subst h2
        have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp hEven)
        rw [ha_cop.gcd_eq_one] at this; omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      rw [one_le_div (by linarith)]; linarith
    nlinarith
  have hSa_nn : 0 ≤ KcThm16.Sa N a := by linarith
  have hterm_nn : ∀ p ∈ S_full, 0 ≤ Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le))
      (Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le))
  have hterm_le : ∀ p ∈ S_full, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤ L ^ 2 := fun p hp => by
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have h := (Finset.mem_filter.mp hp).2
    have h1 : Real.log (p : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast h.1.pos) (by exact_mod_cast hI.2)
    have hqN : (N - p) / a ≤ N := (Nat.div_le_self (N - p) a).trans (Nat.sub_le N p)
    have h2 : Real.log (((N - p) / a : ℕ) : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast h.2.2.2.2.pos) (by exact_mod_cast hqN)
    rw [sq]
    exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast h.2.2.2.2.one_le)) hLpos.le
  -- Sieve bound on bottom and top boundary strips Q_b ∪ Q_t
  set M_η : ℕ := ⌊η * (N : ℝ)⌋₊
  set u_b : ℕ := (N - M_η) / a
  set v_b : ℕ := N / a
  set u_t : ℕ := 0
  set v_t : ℕ := M_η / a
  have hMη_le : (M_η : ℝ) ≤ η * (N : ℝ) := Nat.floor_le (by positivity)
  have hMη_gt : η * (N : ℝ) - 1 < (M_η : ℝ) := by linarith [Nat.lt_floor_add_one (η * (N : ℝ))]
  have hMη_leN : M_η ≤ N := by
    have : (M_η : ℝ) ≤ (N : ℝ) := hMη_le.trans (by nlinarith)
    exact_mod_cast this
  set Q_b := (Finset.Icc u_b v_b).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)
  set Q_t := (Finset.Icc u_t v_t).filter (fun q : ℕ => q.Prime ∧ a * q < N ∧ (N - a * q).Prime)
  have hN12_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast hN16
  have hvb_sub_ub : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((v_b - u_b : ℕ) : ℝ) ∧
      ((v_b - u_b : ℕ) : ℝ) ≤ 2 * (η * (N : ℝ) / (a : ℝ)) := by
    have hub_le : u_b ≤ v_b := Nat.div_le_div_right (Nat.sub_le N M_η)
    rw [Nat.cast_sub hub_le]
    have hv_hi : (v_b : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self N a
    have hv_lo : (N : ℝ) / (a : ℝ) - 1 < (v_b : ℝ) := by
      have h1 : (N : ℝ) < (a : ℝ) * ((v_b : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ N ha1
      have h2 : (N : ℝ) / (a : ℝ) < (v_b : ℝ) + 1 := (div_lt_iff₀ ha_pos).mpr (by linarith only [h1])
      linarith only [h2]
    have hu_hi : (u_b : ℝ) ≤ ((N - M_η : ℕ) : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self (N - M_η) a
    have hu_lo : ((N - M_η : ℕ) : ℝ) / (a : ℝ) - 1 < (u_b : ℝ) := by
      have h1 : ((N - M_η : ℕ) : ℝ) < (a : ℝ) * ((u_b : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ (N - M_η) ha1
      have h2 : ((N - M_η : ℕ) : ℝ) / (a : ℝ) < (u_b : ℝ) + 1 :=
        (div_lt_iff₀ ha_pos).mpr (by linarith only [h1])
      linarith only [h2]
    have hdiff_eq : (N : ℝ) / (a : ℝ) - ((N - M_η : ℕ) : ℝ) / (a : ℝ) = (M_η : ℝ) / (a : ℝ) := by
      rw [← sub_div, Nat.cast_sub hMη_leN]; ring
    have h1_a : (1 : ℝ) / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast ha1
    have hM_over_a_lo : η * (N : ℝ) / (a : ℝ) - 1 ≤ (M_η : ℝ) / (a : ℝ) := by
      have h1 : (η * (N : ℝ) - 1) / (a : ℝ) ≤ (M_η : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_right hMη_gt.le ha_pos.le
      rw [sub_div] at h1; linarith
    have hM_over_a_hi : (M_η : ℝ) / (a : ℝ) ≤ η * (N : ℝ) / (a : ℝ) :=
      div_le_div_of_nonneg_right hMη_le ha_pos.le
    constructor <;> linarith
  have hvt_sub_ut : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((v_t - u_t : ℕ) : ℝ) ∧
      ((v_t - u_t : ℕ) : ℝ) ≤ η * (N : ℝ) / (a : ℝ) := by
    simp only [u_t, Nat.sub_zero]
    have hvt_hi : (v_t : ℝ) ≤ (M_η : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self M_η a
    have hvt_lo : (M_η : ℝ) / (a : ℝ) - 1 < (v_t : ℝ) := by
      have h1 : (M_η : ℝ) < (a : ℝ) * ((v_t : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ M_η ha1
      have h2 : (M_η : ℝ) / (a : ℝ) < (v_t : ℝ) + 1 := (div_lt_iff₀ ha_pos).mpr (by linarith only [h1])
      linarith only [h2]
    have h1_a : (1 : ℝ) / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; exact_mod_cast ha1
    have hM_over_a_lo : η * (N : ℝ) / (a : ℝ) - 1 ≤ (M_η : ℝ) / (a : ℝ) := by
      have h1 : (η * (N : ℝ) - 1) / (a : ℝ) ≤ (M_η : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_right hMη_gt.le ha_pos.le
      rw [sub_div] at h1; linarith
    have hM_over_a_hi : (M_η : ℝ) / (a : ℝ) ≤ η * (N : ℝ) / (a : ℝ) :=
      div_le_div_of_nonneg_right hMη_le ha_pos.le
    constructor <;> linarith
  have hQb := hsieve u_b v_b (Nat.div_le_div_right (Nat.sub_le N M_η)) le_rfl hvb_sub_ub.1
  have hQt := hsieve u_t v_t (Nat.zero_le _) (Nat.div_le_div_right hMη_leN) hvt_sub_ut.1
  have hQ_sum : ((Q_b.card : ℝ) + (Q_t.card : ℝ)) * L ^ 2 ≤
      3 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
    have h1 : (Q_b.card : ℝ) * L ^ 2 ≤ 2 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hQb (sq_nonneg L)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hLpos).ne'] at this
      calc (Q_b.card : ℝ) * L ^ 2 ≤ C_s * KcThm16.Sa N a * ((v_b - u_b : ℕ) : ℝ) := this
        _ ≤ C_s * KcThm16.Sa N a * (2 * (η * (N : ℝ) / (a : ℝ))) :=
            mul_le_mul_of_nonneg_left hvb_sub_ub.2 (mul_nonneg hC_s.le hSa_nn)
        _ = 2 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by ring
    have h2 : (Q_t.card : ℝ) * L ^ 2 ≤ C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hQt (sq_nonneg L)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hLpos).ne'] at this
      exact this.trans (mul_le_mul_of_nonneg_left hvt_sub_ut.2 (mul_nonneg hC_s.le hSa_nn))
    linarith
  -- Helper: any subset T ⊆ S_full whose elements lie in bottom or top strip has sum ≤ 3*C_s*Sa*(η*N/a)
  have hstrip_sum : ∀ T : Finset ℕ, T ⊆ S_full →
      (∀ p ∈ T, (p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ)) →
      ∑ p ∈ T, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤
        3 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
    intro T hTsub hTstrip
    have hmaps : ∀ p ∈ T, (N - p) / a ∈ Q_b ∪ Q_t := by
      intro p hp
      have hpF := hTsub hp
      have ⟨hpI, hpr, _, _, hdvd, hqpr⟩ := Finset.mem_filter.mp hpF
      have hp_ltN : p < N := by
        have hpN := (Finset.mem_Icc.mp hpI).2
        rcases eq_or_lt_of_le hpN with rfl | hlt
        · exfalso
          have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (even_iff_two_dvd.mp hEven)
          omega
        · exact hlt
      have haq_lt : a * ((N - p) / a) < N := by rw [Nat.mul_div_cancel' hdvd]; have := hpr.pos; omega
      have hN_sub : N - a * ((N - p) / a) = p := by rw [Nat.mul_div_cancel' hdvd]; omega
      have hq_pred : ((N - p) / a).Prime ∧ a * ((N - p) / a) < N ∧ (N - a * ((N - p) / a)).Prime := by
        rw [hN_sub]; exact ⟨hqpr, haq_lt, hpr⟩
      rcases hTstrip p hp with hlo | hhi
      · have hp_le_M : p ≤ M_η := Nat.le_floor hlo.le
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (Nat.sub_le N p)⟩, hq_pred⟩)
      · have hNp_le_M : N - p ≤ M_η := Nat.le_floor (by rw [Nat.cast_sub hp_ltN.le]; linarith)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hNp_le_M⟩, hq_pred⟩)
    have hinj : Set.InjOn (fun p => (N - p) / a) (T : Set ℕ) := by
      intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp (hTsub hp1)).2
      have h2 := (Finset.mem_filter.mp (hTsub hp2)).2
      have h1N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTsub hp1)).1).2
      have h2N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTsub hp2)).1).2
      have hsub_eq : N - p1 = N - p2 := by
        dsimp only at heq
        rw [← Nat.mul_div_cancel' h1.2.2.2.1, ← Nat.mul_div_cancel' h2.2.2.2.1, heq]
      omega
    have hcard_T : (T.card : ℝ) ≤ (Q_b.card : ℝ) + (Q_t.card : ℝ) := by
      have h1 : T.card ≤ (Q_b ∪ Q_t).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card fun q hq => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hmaps p hp
      exact_mod_cast h1.trans (Finset.card_union_le Q_b Q_t)
    calc ∑ p ∈ T, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
        ≤ ∑ _p ∈ T, L ^ 2 := Finset.sum_le_sum fun p hp => hterm_le p (hTsub hp)
      _ = (T.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Q_b.card : ℝ) + (Q_t.card : ℝ)) * L ^ 2 := mul_le_mul_of_nonneg_right hcard_T (sq_nonneg L)
      _ ≤ 3 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := hQ_sum
  have hx'_diff : x' - x ≤ η * (N : ℝ) := by
    rw [sub_le_iff_le_add]; exact max_le (by linarith [mul_nonneg hη0.le hNpos.le]) (by linarith)
  have hy'_diff : y - y' ≤ η * (N : ℝ) := by
    rw [sub_le_iff_le_add]
    have h1 : y - η * (N : ℝ) ≤ y' := le_min (by linarith [mul_nonneg hη0.le hNpos.le]) (by linarith)
    linarith
  have hx'_nn : 0 ≤ x' := le_trans hx0 (le_max_left _ _)
  have hu₁_ge : x' ≤ (u₁ : ℝ) := Nat.le_ceil x'
  have hu₁_lt : (u₁ : ℝ) < x' + 1 := Nat.ceil_lt_add_one hx'_nn
  constructor
  · -- Case A: u₁ ≤ u₂
    intro hu12
    have hy'_nn : 0 ≤ y' := by
      by_contra hlt; push Not at hlt
      have hu20 : u₂ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have hu1pos : 1 ≤ u₁ := Nat.ceil_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right x (η * (N : ℝ))))
      omega
    have hu₂_le : (u₂ : ℝ) ≤ y' := Nat.floor_le hy'_nn
    have hu₂_gt : y' - 1 < (u₂ : ℝ) := by linarith [Nat.lt_floor_add_one y']
    have hsub_int : S_int ⊆ S_full := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      have hpx : x ≤ (p : ℝ) := (le_max_left _ _).trans (hu₁_ge.trans (by exact_mod_cast hp.1.1))
      have hpy : (p : ℝ) ≤ y := ((by exact_mod_cast hp.1.2 : (p : ℝ) ≤ (u₂ : ℝ)).trans hu₂_le).trans (min_le_left _ _)
      have hpN : p ≤ N := by exact_mod_cast (hpy.trans hyN)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.1.one_le, hpN⟩, hp.2.1, hpx, hpy, hp.2.2.1, hp.2.2.2⟩
    have hbdry_diff : |∑ p ∈ S_full, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) -
        ∑ p ∈ S_int, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)| ≤
        3 * C_s * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
      rw [← Finset.sum_sdiff_eq_sub hsub_int,
        abs_of_nonneg (Finset.sum_nonneg fun p hp => hterm_nn p (Finset.sdiff_subset hp))]
      refine hstrip_sum (S_full \ S_int) Finset.sdiff_subset fun p hp => ?_
      obtain ⟨hpF, hpNot⟩ := Finset.mem_sdiff.mp hp
      have ⟨_, hpr, hpx, hpy, hdvd, hqpr⟩ := Finset.mem_filter.mp hpF
      have hnot_u : p < u₁ ∨ u₂ < p := by
        by_contra h; push Not at h
        exact hpNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2⟩, hpr, hdvd, hqpr⟩)
      rcases hnot_u with hlo | hhi
      · left; by_contra hge; push Not at hge
        have : u₁ ≤ p := Nat.ceil_le.mpr (max_le hpx hge); omega
      · right; by_contra hle; push Not at hle
        have : p ≤ u₂ := Nat.le_floor (le_min hpy hle); omega
    have hlen_diff : |((u₂ - u₁ : ℕ) : ℝ) - (y - x)| ≤ 3 * (η * (N : ℝ)) := by
      rw [Nat.cast_sub hu12, abs_le]
      have hx_le : x ≤ x' := le_max_left _ _
      have hy_le : y' ≤ y := min_le_left _ _
      constructor <;> linarith
    have hmt_diff : |KcThm16.Sa N a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ) - KcThm16.Sa N a * (y - x) / (a : ℝ)| ≤
        3 * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
      have heq : KcThm16.Sa N a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ) - KcThm16.Sa N a * (y - x) / (a : ℝ) =
          (KcThm16.Sa N a / (a : ℝ)) * (((u₂ - u₁ : ℕ) : ℝ) - (y - x)) := by ring
      rw [heq, abs_mul, abs_of_nonneg (div_nonneg hSa_nn ha_pos.le)]
      calc (KcThm16.Sa N a / (a : ℝ)) * |((u₂ - u₁ : ℕ) : ℝ) - (y - x)|
          ≤ (KcThm16.Sa N a / (a : ℝ)) * (3 * (η * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hlen_diff (div_nonneg hSa_nn ha_pos.le)
        _ = 3 * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by ring
    set A1 := ∑ p ∈ S_full, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
    set A2 := ∑ p ∈ S_int, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
    set M1 := KcThm16.Sa N a * (y - x) / (a : ℝ)
    set M2 := KcThm16.Sa N a * ((u₂ - u₁ : ℕ) : ℝ) / (a : ℝ)
    have htri : |A1 - M1| ≤ |A1 - A2| + |A2 - M2| + |M2 - M1| := by
      have heq : A1 - M1 = (A1 - A2) + (A2 - M2) + (M2 - M1) := by ring
      rw [heq]
      linarith [abs_add_le ((A1 - A2) + (A2 - M2)) (M2 - M1), abs_add_le (A1 - A2) (A2 - M2)]
    linarith
  · -- Case B: u₂ < u₁
    intro hu21
    have hy'_sub_x' : y' - x' < 2 := by
      have hu21R : (u₂ : ℝ) + 1 ≤ (u₁ : ℝ) := by exact_mod_cast (show u₂ + 1 ≤ u₁ by omega)
      have hy'lt : y' < (u₂ : ℝ) + 1 := by
        rcases lt_or_ge y' 0 with hneg | hnn
        · have : (0 : ℝ) ≤ (u₂ : ℝ) := Nat.cast_nonneg _; linarith
        · exact Nat.lt_floor_add_one y'
      linarith
    have hy_sub_x : y - x ≤ 3 * (η * (N : ℝ)) := by linarith
    have hmt_le : KcThm16.Sa N a * (y - x) / (a : ℝ) ≤ 3 * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
      have h1 : KcThm16.Sa N a * (y - x) / (a : ℝ) = (KcThm16.Sa N a / (a : ℝ)) * (y - x) := by ring
      rw [h1]
      calc (KcThm16.Sa N a / (a : ℝ)) * (y - x)
          ≤ (KcThm16.Sa N a / (a : ℝ)) * (3 * (η * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hy_sub_x (div_nonneg hSa_nn ha_pos.le)
        _ = 3 * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by ring
    -- Split S_full into boundary strip T_strip and interior T_mid (card ≤ 2 since y' - x' < 2)
    set T_strip : Finset ℕ := S_full.filter (fun p : ℕ => (p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ))
    set T_mid : Finset ℕ := S_full.filter (fun p : ℕ => ¬ ((p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ)))
    have hT_mid_card : (T_mid.card : ℝ) ≤ 2 := by
      by_cases hne : T_mid.Nonempty
      · let p₀ := T_mid.min' hne
        have hp₀ := Finset.mem_filter.mp (T_mid.min'_mem hne)
        have hsub : T_mid ⊆ Finset.Icc p₀ (p₀ + 1) := by
          intro p hp
          have hpF := Finset.mem_filter.mp hp
          have hp_ge : p₀ ≤ p := T_mid.min'_le p hp
          have hp0_ge_x' : x' ≤ (p₀ : ℝ) := max_le (Finset.mem_filter.mp hp₀.1).2.2.1 (not_lt.mp fun h => hp₀.2 (Or.inl h))
          have hp_le_y' : (p : ℝ) ≤ y' := le_min (Finset.mem_filter.mp hpF.1).2.2.2.1 (not_lt.mp fun h => hpF.2 (Or.inr h))
          have hlt2 : (p : ℝ) - (p₀ : ℝ) < 2 := by linarith
          have hp_le : p ≤ p₀ + 1 := by
            by_contra hgt; push Not at hgt
            have : (p₀ : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast (show p₀ + 2 ≤ p by omega)
            linarith
          exact Finset.mem_Icc.mpr ⟨hp_ge, hp_le⟩
        have hcard : T_mid.card ≤ 2 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; norm_num
    have hT_mid_sum : ∑ p ∈ T_mid, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤
        KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
      calc ∑ p ∈ T_mid, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
          ≤ ∑ _p ∈ T_mid, L ^ 2 := Finset.sum_le_sum fun p hp => hterm_le p (Finset.mem_filter.mp hp).1
        _ = (T_mid.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hT_mid_card (sq_nonneg L)
        _ = (1 / 2 : ℝ) * (4 * L ^ 2) := by ring
        _ ≤ KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) :=
            mul_le_mul hSa_ge_half hL2_over_a (by positivity) hSa_nn
    have hRfull_le : ∑ p ∈ S_full, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤
        (3 * C_s + 1) * KcThm16.Sa N a * (η * (N : ℝ) / (a : ℝ)) := by
      have hsp := (Finset.sum_filter_add_sum_filter_not S_full
        (fun p => (p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ))
        (fun p => Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ))).symm
      have hst := hstrip_sum T_strip (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2)
      linarith
    have hRfull_nn : 0 ≤ ∑ p ∈ S_full, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) :=
      Finset.sum_nonneg hterm_nn
    have hmt_nn : 0 ≤ KcThm16.Sa N a * (y - x) / (a : ℝ) :=
      div_nonneg (mul_nonneg hSa_nn (sub_nonneg.mpr hxy)) ha_pos.le
    rw [abs_le]
    constructor <;> linarith

/-! ### Section 3: Main Theorem 1.8 assembly -/

set_option maxHeartbeats 2400000 in
/-- **Karalis-Cleveland Theorem 1.8** under `GRHHyp` (matching the exact statement of
`Conjectures.Goldbach.KcTargetThm18ExceptionalSet`). -/
theorem thm18_exceptional_set_of_grh (hGRH : KcThm16.GRHHyp) :
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ (D γ : ℝ), 0 ≤ D → 0 < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
      ∃ B : ℝ, 2 ≤ B ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ);
      let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
        L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B));
      let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
      let S := 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
      let R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
        a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ);
      let Sa := fun a : ℕ => S * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2);
      ∃ E : Finset ℕ, E ⊆ (Finset.Icc 1 N).filter inA ∧
        (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C₁ * L ^ (-γ / 2) ∧
        (E.card : ℝ) ≤ C₂ * (Real.log L) ^ k * L ^ (-γ / 2) * (((Finset.Icc 1 N).filter inA).card : ℝ) ∧
        ∀ a ∈ (Finset.Icc 1 N).filter inA, a ∉ E → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
          |R a x y - Sa a * (y - x) / (a : ℝ)| ≤ L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) := by
  intro _hZF D γ hD0 hγ0 k hk_gt
  have hk_ge7 : 7 ≤ k := by
    have : (6 : ℝ) < (k : ℝ) := by linarith
    have : 6 < k := by exact_mod_cast this
    omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  -- Identical parameter choices to IntervalDeduction.lean
  set g : ℝ := ((k : ℝ) - 6 - 4 * (D + γ)) / 4
  have hg0 : 0 < g := by dsimp only [g]; linarith
  set C : ℝ := min (1 / 100 : ℝ) (g / 32)
  have hC0 : 0 < C := lt_min (by norm_num) (by positivity)
  have hC100 : C ≤ 1 / 100 := min_le_left _ _
  have hCg : C ≤ g / 32 := min_le_right _ _
  set ζ : ℝ := 1 - C
  have hζ1 : ζ < 1 := by dsimp only [ζ]; linarith
  set E_exp : ℝ := 5 + 2 * (D + γ) + g / 2
  have hE0 : 0 < E_exp := by dsimp only [E_exp]; linarith
  set s_p : ℝ := min (1 / 4 : ℝ) (g / (2 * (k : ℝ)))
  have hs0 : 0 < s_p := lt_min (by norm_num) (by positivity)
  have hs14 : s_p ≤ 1 / 4 := min_le_left _ _
  have hsk : s_p * (k : ℝ) ≤ g / 2 := by
    have h1 : s_p ≤ g / (2 * (k : ℝ)) := min_le_right _ _
    calc s_p * (k : ℝ) ≤ g / (2 * (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_right h1 hk_pos.le
      _ = g / 2 := by field_simp [hk_pos.ne']
  set ι : ℝ := 1 - s_p
  set θ₂ : ℝ := s_p / 4
  set ϱ : ℝ := 1 - s_p / 2
  set γ₀ : ℝ := D + γ + 1
  have hθ₂0 : 0 < θ₂ := by dsimp only [θ₂]; linarith
  have hθ₂half : θ₂ < 1 / 2 := by dsimp only [θ₂]; linarith
  have hθζ : θ₂ < ζ := by dsimp only [θ₂, ζ]; linarith
  have hι0 : 0 < ι := by dsimp only [ι]; linarith
  have hθιϱ : θ₂ + ι < ϱ := by dsimp only [θ₂, ι, ϱ]; linarith
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp only [θ₂, ϱ]; linarith
  have hECζ : 0 < E_exp + 4 * C - 2 * ζ := by dsimp only [E_exp, ζ]; linarith
  have hγ₀1 : 1 ≤ γ₀ := by dsimp only [γ₀]; linarith
  have hk_cond1 : 2 * (E_exp + 4 * C - 2 * ζ) < ι * (k : ℝ) := by
    have h1 : 2 * (E_exp + 4 * C - 2 * ζ) = 6 + 4 * (D + γ) + g + 12 * C := by dsimp only [E_exp, ζ]; ring
    have h2 : (k : ℝ) = 6 + 4 * (D + γ) + 4 * g := by dsimp only [g]; ring
    have h3 : ι * (k : ℝ) = (k : ℝ) - s_p * (k : ℝ) := by dsimp only [ι]; ring
    linarith
  have hk_cond2 : (E_exp + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    have h1 : ϱ < E_exp + 4 * C - 2 * ζ := by dsimp only [ϱ, E_exp, ζ]; linarith
    linarith
  obtain ⟨B, K_abs, hB2, hK_abs, N₁, hcor_abs⟩ :=
    cor106_ii_abs_sum hGRH hθ₂0 hθ₂half hθζ hζ1 hι0 hθιϱ hϱ1 hC0 hE0 hECζ hγ₀1 hk1 hk_cond1 hk_cond2
  obtain ⟨C_s, hC_s, N₃, _, hsieve⟩ := KcThm16.Sieve.prime_pair_interval_sieve
  obtain ⟨N_pi, hpi_lower⟩ := markSet_card_lower hGRH
  set C₁ : ℝ := 4
  set C₂ : ℝ := 4 * ∏ i : Fin k, (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)
  have hC₂_pos : 0 < C₂ := by
    dsimp only [C₂]
    exact mul_pos (by norm_num) (Finset.prod_pos fun i _ => by positivity)
  set ε_save : ℝ := C + g / 4
  have hε_pos : 0 < ε_save := by positivity
  set K_Λ : ℝ := 2 * (k : ℝ) * (7 : ℝ) ^ k * B + 3
  have hK_Λ_pos : 0 < K_Λ := by positivity
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- Collect eventually-large N conditions
  have hev1 : ∀ᶠ N : ℕ in atTop,
      max (max N₁ N₃) (max N_pi 16) ≤ N ∧
      Real.exp 20 ≤ Real.log (N : ℝ) ∧
      (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ ∧
      (3 * C_s + 4) * Real.log (N : ℝ) ^ (-γ₀) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ (-D - γ / 2) ∧
      K_abs * K_Λ * (Real.log (Real.log (N : ℝ))) ^ 3 * Real.log (N : ℝ) ^ (-ε_save) ≤ 1 := by
    have hlam_ev : ∀ᶠ N : ℕ in atTop,
        (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ θ₂ := by
      have ho := (isLittleO_log_rpow_atTop hθ₂0).bound
        (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * B) by positivity)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨h1, hL1⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
        abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1
      have hpos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * B := by positivity
      calc (7 : ℝ) ^ (k - 1) * B * Real.log (Real.log (N : ℝ))
          ≤ (7 : ℝ) ^ (k - 1) * B * (1 / ((7 : ℝ) ^ (k - 1) * B) * Real.log (N : ℝ) ^ θ₂) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = Real.log (N : ℝ) ^ θ₂ := by field_simp [hpos.ne']
    have htrim_ev : ∀ᶠ N : ℕ in atTop,
        (3 * C_s + 4) * Real.log (N : ℝ) ^ (-γ₀) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ (-D - γ / 2) := by
      have ht : Tendsto (fun N : ℕ => (3 * C_s + 4) * Real.log (N : ℝ) ^ (-(γ / 2 + 1))) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < γ / 2 + 1)).comp hL_tend).const_mul (3 * C_s + 4)
      filter_upwards [hL_tend.eventually_gt_atTop 1, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hL1 hlt
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      have hpow : Real.log (N : ℝ) ^ (-γ₀) = Real.log (N : ℝ) ^ (-(γ / 2 + 1)) * Real.log (N : ℝ) ^ (-D - γ / 2) := by
        rw [← Real.rpow_add hLpos]; congr 1; dsimp only [γ₀]; ring
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hLpos.le _)
    have hcor_ev : ∀ᶠ N : ℕ in atTop,
        K_abs * K_Λ * (Real.log (Real.log (N : ℝ))) ^ 3 * Real.log (N : ℝ) ^ (-ε_save) ≤ 1 := by
      have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hε_pos).bound
        (show (0 : ℝ) < 1 / (K_abs * K_Λ) by positivity)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨h1, hL1⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_ofNat,
        abs_of_nonneg (pow_nonneg (Real.log_nonneg hL1) 3),
        abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at h1
      have hLe_pos : 0 < Real.log (N : ℝ) ^ ε_save := Real.rpow_pos_of_pos hLpos _
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_iff₀ hLe_pos, one_mul]
      have hpos : 0 < K_abs * K_Λ := by positivity
      calc K_abs * K_Λ * Real.log (Real.log (N : ℝ)) ^ 3
          ≤ K_abs * K_Λ * (1 / (K_abs * K_Λ) * Real.log (N : ℝ) ^ ε_save) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = Real.log (N : ℝ) ^ ε_save := by field_simp [hpos.ne']
    filter_upwards [eventually_ge_atTop _, hL_tend.eventually_ge_atTop (Real.exp 20),
      hlam_ev, htrim_ev, hcor_ev] with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hev2 : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ (-γ₀) ≤ 1 / 4 ∧
      (4 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ∧
      Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) ∧
      4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) ∧
      4 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) ∧
      Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) := by
    have hη_ev : ∀ᶠ N : ℕ in atTop,
        Real.log (N : ℝ) ^ (-γ₀) ≤ 1 / 4 ∧ (4 : ℝ) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) := by
      have ho := (isLittleO_log_rpow_rpow_atTop γ₀ one_pos).bound (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [eventually_ge_atTop 4, hL_tend.eventually_ge_atTop 4,
        tendsto_natCast_atTop_atTop.eventually ho] with N hN hL4 h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
        abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos hNpos] at h1
      have hLg4 : 4 ≤ Real.log (N : ℝ) ^ γ₀ := by
        calc (4 : ℝ) ≤ Real.log (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hL4
          _ ≤ Real.log (N : ℝ) ^ γ₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hγ₀1
      constructor
      · rw [Real.rpow_neg hLpos.le, one_div]; exact inv_anti₀ (by norm_num) hLg4
      · rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]; linarith
    have hexp_ev : ∀ᶠ N : ℕ in atTop,
        Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) ∧
        Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) := by
      have ho := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually_ge_atTop
        (max 12 (2 * (k : ℝ)))
      filter_upwards [eventually_ge_atTop 4, ho] with N hN h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hm1 : 12 * Real.log (N : ℝ) ^ θ₂ ≤ Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h1) (Real.rpow_nonneg hLpos.le θ₂)
        dsimp only [Function.comp] at hmul
        rwa [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
      have hm2 : 2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂ ≤ Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h1) (Real.rpow_nonneg hLpos.le θ₂)
        dsimp only [Function.comp] at hmul
        rwa [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
      constructor
      · rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
      · exact (Real.exp_le_exp.mpr hm2).trans_eq (Real.exp_log hNpos)
    have hbdry_ev : ∀ᶠ N : ℕ in atTop,
        4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) ∧
        4 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have ho1 := (isLittleO_log_rpow_rpow_atTop γ₀ (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1 / 4)
      have ho2 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [eventually_ge_atTop 4, hexp_ev, tendsto_natCast_atTop_atTop.eventually ho1,
        tendsto_natCast_atTop_atTop.eventually ho2] with N hN ⟨hexp, _⟩ h1 h2
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _),
        abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_ofNat, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h2
      constructor
      · calc 4 * Real.log (N : ℝ) ^ γ₀ * Real.exp (3 * Real.log (N : ℝ) ^ θ₂)
            ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
          _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hNpos]; norm_num
      · linarith
    filter_upwards [hη_ev, hexp_ev, hbdry_ev] with N ⟨h1, h2⟩ ⟨h3, h6⟩ ⟨h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨B, hB2, C₁, C₂, by positivity, hC₂_pos, N₀, ?_⟩
  intro N hN hEven
  obtain ⟨⟨hNmax, hL20, hlam_hi, htrim_small, hcor_small⟩,
    ⟨hη14, hηN4, ha_N14, hbdry_N12, hL2_N12, hprod_N⟩⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
    L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B))
  set inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)
  set S := KcThm16.Sval N
  set R := fun (a : ℕ) (x y : ℝ) => ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧
    a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  set Sa := fun a : ℕ => KcThm16.Sa N a
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNmax
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNmax
  have hNpi : N_pi ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNmax
  have hN16 : 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNmax
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hL20
  have hL_ge1 : 1 ≤ L := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at this; linarith
  -- Match markSet / InA with P / inA
  let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
  have hmark_eq : ∀ i : Fin k, KcThm16.markSet N k lam i = P i := by
    intro i
    have h1 : Real.exp (lam ((i : ℕ) + 1)) = L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) := by
      dsimp only [lam]; rw [Nat.add_sub_cancel, Real.rpow_def_of_pos hLpos, Real.rpow_natCast]; congr 1; ring
    have h2 : Real.exp (2 * lam ((i : ℕ) + 1)) = L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) := by
      dsimp only [lam]; rw [Nat.add_sub_cancel, Real.rpow_def_of_pos hLpos, Real.rpow_natCast]; congr 1; ring
    ext ℓ; simp only [KcThm16.markSet, P, Finset.mem_filter, h1, h2]
  have hinA_eq : KcThm16.InA N k lam = inA := by funext a; simp only [KcThm16.InA, inA, hmark_eq]
  set Fam := (Finset.Icc 1 N).filter inA
  have hFam_eq : (Finset.Icc 1 N).filter (KcThm16.InA N k lam) = Fam := by
    ext a; simp only [Fam, Finset.mem_filter, hinA_eq]
  have hFam : KcThm16.Family N k lam B θ₂ := by
    refine ⟨?_, hlam_hi, ?_⟩
    · dsimp only [lam]; simp only [Nat.sub_self, pow_zero, one_mul]; exact le_rfl
    · intro i hi1 hik; dsimp only [lam]
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hsub, pow_succ']; linarith
  obtain ⟨ha_props, _, _, _, _⟩ := family_basic_bounds hk1 hB2 hθ₂0 hθ₂half (by omega) hL20 hFam
  -- Define exceptional set E
  let isExc : ℕ → Prop := fun a => ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ (N : ℝ) ∧
    L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) < |R a x y - Sa a * (y - x) / (a : ℝ)|
  set E := Fam.filter isExc
  have hE_sub : E ⊆ Fam := Finset.filter_subset _ _
  have hGood : ∀ a ∈ Fam, a ∉ E → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
      |R a x y - Sa a * (y - x) / (a : ℝ)| ≤ L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) := by
    intro a ha hnot x y hx0 hxy hyN
    by_contra hlt; push Not at hlt
    exact hnot (Finset.mem_filter.mpr ⟨ha, x, y, hx0, hxy, hyN, hlt⟩)
  -- Pick worst-case interval (x a, y a) for each a ∈ E and trim to [u₁' a, u₂' a]
  set η : ℝ := L ^ (-γ₀)
  have hη0 : 0 < η := Real.rpow_pos_of_pos hLpos _
  set u_dummy : ℕ := ⌈η * (N : ℝ)⌉₊
  have hu_dummy_bounds : η * (N : ℝ) ≤ (u_dummy : ℝ) ∧ (u_dummy : ℝ) ≤ (1 - η) * (N : ℝ) := by
    refine ⟨Nat.le_ceil _, ?_⟩
    have h1 : (u_dummy : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 4 * (η * (N : ℝ)) ≤ (N : ℝ) := by nlinarith
    linarith
  let wx : ℕ → ℝ := fun a => if h : isExc a then Classical.choose h else 0
  let wy : ℕ → ℝ := fun a => if h : isExc a then Classical.choose (Classical.choose_spec h) else 0
  let u₁' : ℕ → ℕ := fun a => if a ∈ E then ⌈max (wx a) (η * (N : ℝ))⌉₊ else u_dummy
  let u₂' : ℕ → ℕ := fun a => if a ∈ E then ⌊min (wy a) ((1 - η) * (N : ℝ))⌋₊ else u_dummy
  have hE_interior : ∀ a ∈ E,
      (η * (N : ℝ) ≤ (u₁' a : ℝ) ∧ u₁' a ≤ u₂' a ∧ (u₂' a : ℝ) ≤ (1 - η) * (N : ℝ)) ∧
      (1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ) / (a : ℝ) ≤
        |(∑ p ∈ (Finset.Icc (u₁' a) (u₂' a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
          Sa a * ((u₂' a - u₁' a : ℕ) : ℝ) / (a : ℝ)| := by
    intro a haE
    have haFam : a ∈ Fam := hE_sub haE
    have haInA : a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam) := hFam_eq.symm ▸ haFam
    have ⟨ha1, ha_exp, ha_cop, _⟩ := ha_props a haInA
    have ha_sq : Squarefree a := (Finset.mem_filter.mp haFam).2.1
    have ha_odd : Odd a := by
      rw [Nat.odd_iff]; by_contra h0
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega) : 2 ∣ a) (even_iff_two_dvd.mp hEven)
      rw [ha_cop.gcd_eq_one] at this; omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have ha_N14' : (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := ha_exp.trans ha_N14
    have hη_over_a : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ η * (N : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      dsimp only [η]; rw [Real.rpow_neg hLpos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have hNsplit : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc 4 * (N : ℝ) ^ ((1 : ℝ) / 2) * (a : ℝ) * L ^ γ₀
          = (4 * L ^ γ₀ * (a : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
        _ ≤ (4 * L ^ γ₀ * Real.exp (3 * L ^ θ₂)) * (N : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hbdry_N12 (by positivity)
        _ = (N : ℝ) := hNsplit
    have hL2_over_a : 4 * L ^ 2 ≤ η * (N : ℝ) / (a : ℝ) := by
      have hN12_nn : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      linarith
    have hexc : isExc a := (Finset.mem_filter.mp haE).2
    have hspec := Classical.choose_spec (Classical.choose_spec hexc)
    have hwx_eq : wx a = Classical.choose hexc := dite_eq_left hexc
    have hwy_eq : wy a = Classical.choose (Classical.choose_spec hexc) := dite_eq_left hexc
    obtain ⟨hx0, hxy, hyN, hgt⟩ := hspec
    rw [← hwy_eq] at hxy hyN hgt
    rw [← hwx_eq] at hx0 hxy hgt
    have htrim := per_a_trim_bound hN16 hEven ha1 ha_odd ha_sq ha_cop ha_N14' hC_s
      (fun u v huv hvN hlen => hsieve N hN3 hEven a ha1 ha_odd ha_sq ha_cop ha_N14' u v huv hvN hlen)
      hη0 hη14 hηN4 hη_over_a hL2_over_a hx0 hxy hyN
    dsimp only at htrim
    have hSa_ge_half : (1 / 2 : ℝ) ≤ Sa a := by
      dsimp only [Sa]; unfold KcThm16.Sa
      have h1 : (1 / 2 : ℝ) ≤ KcThm16.Sval N := KcThm16.Sval_ge_half N
      have h2 : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        refine Finset.one_le_prod₀ fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hne2 : p ≠ 2 := fun h2 => by
          subst h2; have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp hEven)
          rw [ha_cop.gcd_eq_one] at this; omega
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
        rw [one_le_div (by linarith)]; linarith
      nlinarith
    have hSa_nn : 0 ≤ Sa a := by linarith
    have htrim_half : (3 * C_s + 4) * Sa a * (η * (N : ℝ) / (a : ℝ)) ≤
        (1 / 2 : ℝ) * L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) := by
      have hrew1 : (3 * C_s + 4) * Sa a * (η * (N : ℝ) / (a : ℝ)) =
          ((3 * C_s + 4) * η) * (Sa a * (N : ℝ) / (a : ℝ)) := by ring
      have hrew2 : (1 / 2 : ℝ) * L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) =
          ((1 / 2 : ℝ) * L ^ (-D - γ / 2)) * (Sa a * (N : ℝ) / (a : ℝ)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right htrim_small (by positivity)
    have hu1'_eq : u₁' a = ⌈max (wx a) (η * (N : ℝ))⌉₊ := ite_eq_left haE
    have hu2'_eq : u₂' a = ⌊min (wy a) ((1 - η) * (N : ℝ))⌋₊ := ite_eq_left haE
    have hhalf_eq : (1 / 2 : ℝ) * L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) =
        (1 / 2 : ℝ) * (L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ)) := by ring
    have hu12 : u₁' a ≤ u₂' a := by
      rw [hu1'_eq, hu2'_eq]
      by_contra hlt; push Not at hlt
      have hB : |R a (wx a) (wy a) - Sa a * (wy a - wx a) / (a : ℝ)| ≤
          (3 * C_s + 4) * Sa a * (η * (N : ℝ) / (a : ℝ)) := by
        have hB0 := htrim.2 hlt
        convert hB0 using 2
      have hpos_rhs : 0 < L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) := by positivity
      linarith only [hB, hgt, htrim_half, hhalf_eq, hpos_rhs]
    have hA : |R a (wx a) (wy a) - Sa a * (wy a - wx a) / (a : ℝ)| ≤
        |(∑ p ∈ (Finset.Icc (u₁' a) (u₂' a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
            Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
          Sa a * ((u₂' a - u₁' a : ℕ) : ℝ) / (a : ℝ)| +
        (3 * C_s + 3) * Sa a * (η * (N : ℝ) / (a : ℝ)) := by
      have hA0 := htrim.1 (hu1'_eq ▸ hu2'_eq ▸ hu12)
      rw [hu1'_eq, hu2'_eq]
      convert hA0 using 2
    have htrim_half3 : (3 * C_s + 3) * Sa a * (η * (N : ℝ) / (a : ℝ)) ≤
        (1 / 2 : ℝ) * L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) := by
      have : 0 ≤ Sa a * (η * (N : ℝ) / (a : ℝ)) := by positivity
      linarith
    have hu1_lo : η * (N : ℝ) ≤ (u₁' a : ℝ) := by
      rw [hu1'_eq]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    have hu2_hi : (u₂' a : ℝ) ≤ (1 - η) * (N : ℝ) := by
      rw [hu2'_eq]
      have hy'nn : 0 ≤ min (wy a) ((1 - η) * (N : ℝ)) :=
        le_min (hx0.trans hxy) (by nlinarith)
      exact (Nat.floor_le hy'nn).trans (min_le_right _ _)
    refine ⟨⟨hu1_lo, hu12, hu2_hi⟩, ?_⟩
    have hhalf_ge : (1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ) / (a : ℝ) ≤
        (1 / 2 : ℝ) * L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) := by
      have hrew1 : (1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ) / (a : ℝ) =
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ) / (a : ℝ)) := by ring
      have hrew2 : (1 / 2 : ℝ) * L ^ (-D - γ / 2) * Sa a * (N : ℝ) / (a : ℝ) =
          Sa a * ((1 / 2 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ) / (a : ℝ)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right hSa_ge_half (by positivity)
    linarith only [hA, hgt, htrim_half3, hhalf_eq, hhalf_ge]
  -- Apply cor106_ii_abs_sum to (u₁', u₂') and deduce ∑_{a ∈ E} 1/a ≤ 4 * L^(-γ/2)
  have hu'_all : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
      η * (N : ℝ) ≤ (u₁' a : ℝ) ∧ u₁' a ≤ u₂' a ∧ (u₂' a : ℝ) ≤ (1 - η) * (N : ℝ) := by
    intro a ha
    by_cases haE : a ∈ E
    · exact (hE_interior a haE).1
    · dsimp only [u₁', u₂']; rw [ite_eq_right haE, ite_eq_right haE]
      exact ⟨hu_dummy_bounds.1, le_rfl, hu_dummy_bounds.2⟩
  have hcor := hcor_abs N hN1 hEven lam hFam u₁' u₂' hu'_all
  dsimp only at hcor
  have hΛ_le : (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 ≤ K_Λ * Real.log L := by
    have hfirst : 0 < lam 1 := by
      simp only [lam, Nat.sub_self, pow_zero, one_mul]; exact mul_pos (by linarith) (by linarith)
    have hlast : lam k ≤ (7 : ℝ) ^ k * B * Real.log L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (Nat.sub_le k 1)) (by linarith)) (by linarith)
    have hsum_lam : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by
      calc _ ≤ ∑ _i : Fin k, ((7 : ℝ) ^ k * B * Real.log L) := Finset.sum_le_sum fun i _ => by
            have hle : (i : ℕ) + 1 ≤ k := i.isLt
            have hm := KcThm16.lam_mono hfirst hFam.2.2 (k - ((i : ℕ) + 1)) ((i : ℕ) + 1) (by omega) (by omega)
            rw [Nat.add_sub_of_le hle] at hm; exact hm.trans hlast
        _ = (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hdiv : (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 ≤ 2 * (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by
      rw [div_le_iff₀ hlog2_pos]
      have hnn : 0 ≤ (k : ℝ) * (7 : ℝ) ^ k * B * Real.log L := by positivity
      nlinarith only [hsum_lam, hlog2_gt_half, hnn]
    dsimp only [K_Λ]; nlinarith only [hdiv, hlogL_ge1]
  have hRHS_le : K_abs * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
      L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2 ≤ (N : ℝ) * L ^ (-D - γ) := by
    have hpow_split : L ^ (5 / 2 - C - E_exp / 2) = L ^ (-D - γ) * L ^ (-ε_save) := by
      rw [← Real.rpow_add hLpos]; congr 1; dsimp only [E_exp, ε_save]; ring
    calc _ ≤ K_abs * (K_Λ * Real.log L) * (N : ℝ) * L ^ (5 / 2 - C - E_exp / 2) * (Real.log L) ^ 2 := by gcongr
      _ = (K_abs * K_Λ * (Real.log L) ^ 3 * L ^ (-ε_save)) * ((N : ℝ) * L ^ (-D - γ)) := by rw [hpow_split]; ring
      _ ≤ 1 * ((N : ℝ) * L ^ (-D - γ)) := mul_le_mul_of_nonneg_right hcor_small (by positivity)
      _ = (N : ℝ) * L ^ (-D - γ) := one_mul _
  have hE_sum_inv : ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤ C₁ * L ^ (-γ / 2) := by
    have h1 : ((1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ)) * (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤
        (N : ℝ) * L ^ (-D - γ) := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ E, ((1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ)) * ((1 : ℝ) / (a : ℝ))
          = ∑ a ∈ E, (1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ) / (a : ℝ) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ a ∈ E, |(∑ p ∈ (Finset.Icc (u₁' a) (u₂' a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
              Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
            Sa a * ((u₂' a - u₁' a : ℕ) : ℝ) / (a : ℝ)| :=
            Finset.sum_le_sum fun a ha => (hE_interior a ha).2
        _ ≤ ∑ a ∈ Fam, |(∑ p ∈ (Finset.Icc (u₁' a) (u₂' a)).filter (fun p => p.Prime ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
              Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) -
            Sa a * ((u₂' a - u₁' a : ℕ) : ℝ) / (a : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ => abs_nonneg _
        _ ≤ (N : ℝ) * L ^ (-D - γ) := (hFam_eq ▸ hcor).trans hRHS_le
    have hfac_pos : 0 < (1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ) := by positivity
    have hpow_div : L ^ (-D - γ) = L ^ (-D - γ / 2) * L ^ (-γ / 2) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have h2 : ((1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ)) * (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤
        ((1 / 4 : ℝ) * L ^ (-D - γ / 2) * (N : ℝ)) * (C₁ * L ^ (-γ / 2)) := by
      rw [hpow_div] at h1; dsimp only [C₁]; linarith
    exact le_of_mul_le_mul_left h2 hfac_pos
  -- Bound E.card from ∑_{a ∈ E} 1/a and markSet_card_lower
  set U_prod : ℝ := ∏ i : Fin k, L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)
  have hU_pos : 0 < U_prod := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hLpos _
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcThm16.markSet N k lam i) (KcThm16.markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hFam (by linarith) (by omega) hij
  have ha_le_U : ∀ a ∈ E, (a : ℝ) ≤ U_prod := by
    intro a haE
    have haInA : KcThm16.InA N k lam a := hinA_eq ▸ (Finset.mem_filter.mp (hE_sub haE)).2
    obtain ⟨f, hf, rfl⟩ := (MinRed.inA_iff_prod hdisj a).mp haInA
    rw [Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
    have hfi : f i ∈ P i := hmark_eq i ▸ hf i
    exact (Finset.mem_filter.mp hfi).2.2.2.2
  have hE_card_U : (E.card : ℝ) ≤ C₁ * L ^ (-γ / 2) * U_prod := by
    have h1 : (E.card : ℝ) / U_prod ≤ ∑ a ∈ E, (1 : ℝ) / (a : ℝ) := by
      calc (E.card : ℝ) / U_prod = ∑ _a ∈ E, (1 : ℝ) / U_prod := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ a ∈ E, (1 : ℝ) / (a : ℝ) := Finset.sum_le_sum fun a haE => by
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hE_sub haE)).1).1
            exact one_div_le_one_div_of_le (by exact_mod_cast ha1) (ha_le_U a haE)
    exact (div_le_iff₀ hU_pos).mp (h1.trans hE_sum_inv)
  have hU_le_Fam : U_prod ≤ (∏ i : Fin k, (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)) *
      (Real.log L) ^ k * (Fam.card : ℝ) := by
    have hprod_le_N : ∀ f : Fin k → ℕ, (∀ i, f i ∈ KcThm16.markSet N k lam i) → ∏ i : Fin k, f i ≤ N := by
      intro f hf
      have hR : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin k, (f i : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
              Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
                (MinRed.mem_markSet.mp (hf i)).2.2.2.2
          _ = Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
              refine Real.exp_le_exp.mpr ?_
              calc ∑ i : Fin k, 2 * lam ((i : ℕ) + 1)
                  ≤ ∑ _i : Fin k, (2 * L ^ θ₂) := Finset.sum_le_sum fun i _ => by
                    have := (MinRed.lam_mono hFam (by linarith) (by omega) ((i : ℕ) + 1) k (by omega) i.isLt le_rfl).trans hFam.2.1
                    linarith
                _ = 2 * (k : ℝ) * L ^ θ₂ := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ (N : ℝ) := hprod_N
      exact_mod_cast hR
    have hcard_prod : (∏ i : Fin k, ((P i).card : ℝ)) ≤ (Fam.card : ℝ) := by
      have h1 := card_prod_markSet_le_fam hdisj hprod_le_N
      rw [hFam_eq] at h1
      have h2 : (∏ i : Fin k, ((KcThm16.markSet N k lam i).card : ℝ)) ≤ (Fam.card : ℝ) := by
        rw [← Nat.cast_prod]; exact_mod_cast h1
      simpa only [hmark_eq] using h2
    have hpi := hpi_lower N hNpi B θ₂ k hB2 hθ₂0 hθ₂half hk1 hlam_hi
    dsimp only at hpi
    have hprod_lb : U_prod / ((∏ i : Fin k, (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)) * (Real.log L) ^ k) ≤
        ∏ i : Fin k, ((P i).card : ℝ) := by
      have hden_eq : (∏ i : Fin k, (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B * Real.log L)) =
          (∏ i : Fin k, (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)) * (Real.log L) ^ k := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← hden_eq, ← Finset.prod_div_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hpi i)
    have hden_pos : 0 < (∏ i : Fin k, (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)) * (Real.log L) ^ k :=
      mul_pos (Finset.prod_pos fun _ _ => by positivity) (pow_pos (by linarith) k)
    exact (div_le_iff₀ hden_pos).mp (hprod_lb.trans hcard_prod) |>.trans_eq (by ring)
  have hE_card : (E.card : ℝ) ≤ C₂ * (Real.log L) ^ k * L ^ (-γ / 2) * (Fam.card : ℝ) := by
    calc (E.card : ℝ) ≤ C₁ * L ^ (-γ / 2) * U_prod := hE_card_U
      _ ≤ C₁ * L ^ (-γ / 2) * ((∏ i : Fin k, (8 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)) *
            (Real.log L) ^ k * (Fam.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hU_le_Fam (by positivity)
      _ = C₂ * (Real.log L) ^ k * L ^ (-γ / 2) * (Fam.card : ℝ) := by dsimp only [C₁, C₂]; ring
  exact ⟨E, hE_sub, hE_sum_inv, hE_card, hGood⟩

end KcThm18

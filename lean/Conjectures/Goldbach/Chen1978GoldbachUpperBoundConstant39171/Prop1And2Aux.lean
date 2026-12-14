import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop1Core

/-!
# Wu (2004) §3 Auxiliary: `H`/`h` Limit API, `FactorSpec.insertAlpha`, and Fine-Grid Helpers

Imports `Prop1Core` (multiplicity bound and Proposition 1) and proves:
3. Complete `H_kN` / `h_kN` / `H_k` / `h_k` / `H_lim` / `h_lim` API and Lemma 3.2.
4. `FactorSpec.insertAlpha`.
5. Shared prime-sum, integral-substitution, integral-shift, and fine-grid helpers for
   Proposition 2, Corollary 1, and `sum_siftBand_fixed_lower`.
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace Chen1978

/-! ### 3. Complete `H_kN`, `h_kN`, `H_k`, `h_k`, `H_lim`, `h_lim` API and Lemma 3.2 -/

private def H_set (k N₀ : ℕ) (s : ℝ) : Set ℝ :=
  { r : ℝ | ∃ N : ℕ, N₀ ≤ N ∧ Even N ∧ ∃ spec : FactorSpec k N,
    0 < Theta N spec.Vs ∧ r = A_sieve s - Phi N spec.Vs s / Theta N spec.Vs }

private def h_set (k N₀ : ℕ) (s : ℝ) : Set ℝ :=
  { r : ℝ | ∃ N : ℕ, N₀ ≤ N ∧ Even N ∧ ∃ spec : FactorSpec k N,
    0 < Theta N spec.Vs ∧ r = Phi N spec.Vs s / Theta N spec.Vs - a_sieve s }

private lemma H_set_nonempty (k N₀ : ℕ) (s : ℝ) : (H_set k N₀ s).Nonempty := by
  refine ⟨A_sieve s - Phi (2 * (N₀ + 2)) [] s / Theta (2 * (N₀ + 2)) [],
    2 * (N₀ + 2), by omega, ⟨N₀ + 2, by omega⟩, FactorSpec.empty k _,
    Theta_empty_pos (by omega), rfl⟩

private lemma h_set_nonempty (k N₀ : ℕ) (s : ℝ) : (h_set k N₀ s).Nonempty := by
  refine ⟨Phi (2 * (N₀ + 2)) [] s / Theta (2 * (N₀ + 2)) [] - a_sieve s,
    2 * (N₀ + 2), by omega, ⟨N₀ + 2, by omega⟩, FactorSpec.empty k _,
    Theta_empty_pos (by omega), rfl⟩

private lemma h_set_bddBelow (k N₀ : ℕ) (s : ℝ) : BddBelow (h_set k N₀ s) := by
  refine ⟨-a_sieve s, ?_⟩
  rintro r ⟨N, _, _, spec, hΘ, rfl⟩
  have hdiv : 0 ≤ Phi N spec.Vs s / Theta N spec.Vs := div_nonneg (Phi_nonneg N spec.Vs s) hΘ.le
  linarith

private lemma Phi_div_Theta_trivial_le {k N : ℕ} {s : ℝ} (hEven : Even N)
    (spec : FactorSpec k N) (hΘ : 0 < Theta N spec.Vs) :
    4 ≤ N ∧ Phi N spec.Vs s / Theta N spec.Vs ≤
      (N : ℝ) ^ 2 * Real.log (N : ℝ) / (2 * ChenCore.li2 (N : ℝ)) := by
  have hNgt2 : 2 < N := by
    by_contra hle
    have hli0 : ChenCore.li2 (N : ℝ) = 0 := by
      unfold ChenCore.li2
      have : (N : ℝ) ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
      simp [this]
    have hΘ0 : Theta N spec.Vs = 0 := by unfold Theta; simp [hli0]
    linarith
  have hN4 : 4 ≤ N := by rcases hEven with ⟨m, rfl⟩; omega
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2R : (2 : ℝ) < (N : ℝ) := by exact_mod_cast hNgt2
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hli_pos : 0 < ChenCore.li2 (N : ℝ) := by
    rw [PrimeBV.li2_eq_integral hN2R.le]
    refine intervalIntegral.integral_pos hN2R (PrimeBV.continuousOn_inv_log (by norm_num))
      (fun u hu => inv_nonneg.mpr (Real.log_nonneg (by linarith [hu.1])))
      ⟨3, ⟨by norm_num, by exact_mod_cast (by omega : 3 ≤ N)⟩,
        inv_pos.mpr (Real.log_pos (by norm_num))⟩
  set S_w : ℝ := ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d
  have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun d _ => sigmaWeight_nonneg N spec.Vs d
  have hPhi_ub : Phi N spec.Vs s ≤ (N : ℝ) * S_w := by
    unfold Phi; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have hcnt : siftCount N d ((dBar N d) ^ (1 / s)) ≤ (N : ℝ) := by
      unfold siftCount BuchstabSwitching.sieveCount
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc2 : (candSet N).card ≤ (ChenCore.candPrimes N 1 0).card := Finset.card_image_le
      have hc3 : (ChenCore.candPrimes N 1 0).card ≤ N :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans (hc2.trans hc3))
    have := mul_le_mul_of_nonneg_left hcnt (sigmaWeight_nonneg N spec.Vs d)
    linarith
  have hTheta_lb : (2 * ChenCore.li2 (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ))) * S_w ≤
      Theta N spec.Vs := by
    rw [Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have htot_leN : (d.totient : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.totient_le d).trans hdN
      have hdBar_gt1 : 1 < dBar N d := by
        have hW : Wlevel k N ≤ dBar N d := dBar_ge_W hN2 spec hw
        have hW1 : 1 < Wlevel k N := by
          unfold Wlevel; exact Real.one_lt_rpow (by linarith) (pow_pos δ₀_pos _)
        exact lt_of_lt_of_le hW1 hW
      have hdBar_leN : dBar N d ≤ (N : ℝ) := by
        unfold dBar
        exact (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
      have hlog_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
      have hlog_le : Real.log (dBar N d) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by linarith) hdBar_leN
      have hsf : (1 / 2 : ℝ) ≤ ChenCore.singularFactor N d := ChenCore.singularFactor_ge_half N d
      have hT : 2 * ChenCore.li2 (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) ≤ ThetaTerm N d := by
        unfold ThetaTerm
        calc 2 * ChenCore.li2 (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ))
            = (4 * ChenCore.li2 (N : ℝ) * (1 / 2 : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) := by ring
          _ ≤ (4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d) /
                ((d.totient : ℝ) * Real.log (dBar N d)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hsf (by positivity))
                (mul_pos htot_pos hlog_pos)
                (mul_le_mul htot_leN hlog_le hlog_pos.le hNpos.le)
      have := mul_le_mul_of_nonneg_left hT (sigmaWeight_nonneg N spec.Vs d)
      linarith
  have hSw_pos : 0 < S_w := by
    by_contra hle
    have hSw0 : S_w = 0 := le_antisymm (le_of_not_gt hle) hSw_nn
    have hall0 : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun d _ => sigmaWeight_nonneg N spec.Vs d).mp hSw0
    have hΘ0 : Theta N spec.Vs = 0 := by
      rw [Theta_eq_sum_ThetaTerm]
      exact Finset.sum_eq_zero fun d hd => by simp [hall0 d hd]
    linarith
  refine ⟨hN4, ?_⟩
  rw [div_le_iff₀ hΘ]
  have hmul := mul_le_mul_of_nonneg_left hTheta_lb (by positivity :
    0 ≤ (N : ℝ) ^ 2 * Real.log (N : ℝ) / (2 * ChenCore.li2 (N : ℝ)))
  have hid : (N : ℝ) ^ 2 * Real.log (N : ℝ) / (2 * ChenCore.li2 (N : ℝ)) *
      (2 * ChenCore.li2 (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) * S_w) = (N : ℝ) * S_w := by
    field_simp [hli_pos.ne', hNpos.ne', hlogN.ne']
  linarith

private lemma H_set_bddBelow (k N₀ : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    BddBelow (H_set k N₀ s) := by
  obtain ⟨N₁, hN₁4, hN₁⟩ := prop1_upper k hs1 hs10 zero_lt_one
  set M_fin : ℝ := (Finset.Icc 4 N₁).sup' ⟨4, Finset.mem_Icc.mpr ⟨le_rfl, hN₁4⟩⟩
    (fun N => (N : ℝ) ^ 2 * Real.log (N : ℝ) / (2 * ChenCore.li2 (N : ℝ)))
  refine ⟨min (-1) (A_sieve s - M_fin), ?_⟩
  rintro r ⟨N, _, hEven, spec, hΘ, rfl⟩
  by_cases hbig : N₁ ≤ N
  · have h1 := hN₁ N hbig hEven spec
    have h2 : Phi N spec.Vs s / Theta N spec.Vs ≤ A_sieve s + 1 := (div_le_iff₀ hΘ).mpr h1
    exact (min_le_left _ _).trans (by linarith)
  · obtain ⟨hN4, htriv⟩ := Phi_div_Theta_trivial_le (s := s) hEven spec hΘ
    have hmem : N ∈ Finset.Icc 4 N₁ := Finset.mem_Icc.mpr ⟨hN4, by omega⟩
    have hleM : (N : ℝ) ^ 2 * Real.log (N : ℝ) / (2 * ChenCore.li2 (N : ℝ)) ≤ M_fin :=
      Finset.le_sup' (f := fun n : ℕ => (n : ℝ) ^ 2 * Real.log (n : ℝ) / (2 * ChenCore.li2 (n : ℝ))) hmem
    exact (min_le_right _ _).trans (by linarith)

/-- Lemma 3.2 (upper): `Phi N spec.Vs s ≤ (A_sieve s - H_kN k N₀ s) * Theta N spec.Vs`. -/
theorem Phi_le_of_H_kN {k N₀ N : ℕ} {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10)
    (hN : N₀ ≤ N) (hEven : Even N) (spec : FactorSpec k N) (hΘ : 0 < Theta N spec.Vs) :
    Phi N spec.Vs s ≤ (A_sieve s - H_kN k N₀ s) * Theta N spec.Vs := by
  have hmem : A_sieve s - Phi N spec.Vs s / Theta N spec.Vs ∈ H_set k N₀ s :=
    ⟨N, hN, hEven, spec, hΘ, rfl⟩
  have hle : H_kN k N₀ s ≤ A_sieve s - Phi N spec.Vs s / Theta N spec.Vs :=
    csInf_le (H_set_bddBelow k N₀ hs1 hs10) hmem
  have hdiv : Phi N spec.Vs s / Theta N spec.Vs ≤ A_sieve s - H_kN k N₀ s := by linarith
  exact (div_le_iff₀ hΘ).mp hdiv

/-- Lemma 3.2 (lower): `(a_sieve s + h_kN k N₀ s) * Theta N spec.Vs ≤ Phi N spec.Vs s`. -/
theorem Phi_ge_of_h_kN {k N₀ N : ℕ} {s : ℝ}
    (hN : N₀ ≤ N) (hEven : Even N) (spec : FactorSpec k N) (hΘ : 0 < Theta N spec.Vs) :
    (a_sieve s + h_kN k N₀ s) * Theta N spec.Vs ≤ Phi N spec.Vs s := by
  have hmem : Phi N spec.Vs s / Theta N spec.Vs - a_sieve s ∈ h_set k N₀ s :=
    ⟨N, hN, hEven, spec, hΘ, rfl⟩
  have hle : h_kN k N₀ s ≤ Phi N spec.Vs s / Theta N spec.Vs - a_sieve s :=
    csInf_le (h_set_bddBelow k N₀ s) hmem
  have hdiv : a_sieve s + h_kN k N₀ s ≤ Phi N spec.Vs s / Theta N spec.Vs := by linarith
  exact (le_div_iff₀ hΘ).mp hdiv

lemma H_kN_le_A (k N₀ : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    H_kN k N₀ s ≤ A_sieve s := by
  set N := 2 * (N₀ + 2)
  have hΘ : 0 < Theta N [] := Theta_empty_pos (by omega)
  have hmem : A_sieve s - Phi N [] s / Theta N [] ∈ H_set k N₀ s :=
    ⟨N, by omega, ⟨N₀ + 2, by omega⟩, FactorSpec.empty k N, hΘ, rfl⟩
  have hle : H_kN k N₀ s ≤ A_sieve s - Phi N [] s / Theta N [] :=
    csInf_le (H_set_bddBelow k N₀ hs1 hs10) hmem
  have hdiv : 0 ≤ Phi N [] s / Theta N [] := div_nonneg (Phi_nonneg N [] s) hΘ.le
  linarith

lemma A_sub_H_kN_nonneg (k N₀ : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    0 ≤ A_sieve s - H_kN k N₀ s := by
  linarith [H_kN_le_A k N₀ hs1 hs10]

lemma a_add_h_kN_nonneg (k N₀ : ℕ) (s : ℝ) : 0 ≤ a_sieve s + h_kN k N₀ s := by
  have h : -a_sieve s ≤ h_kN k N₀ s := le_csInf (h_set_nonempty k N₀ s) fun r hr => by
    rcases hr with ⟨N, _, _, spec, hΘ, rfl⟩
    have := div_nonneg (Phi_nonneg N spec.Vs s) hΘ.le
    linarith
  linarith

lemma h_kN_le_A_sub_a (k N₀ : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    h_kN k N₀ s ≤ A_sieve s - a_sieve s := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := (h_kN k N₀ s - (A_sieve s - a_sieve s)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N₁, _, hN₁⟩ := prop1_upper k hs1 hs10 hε
  set N := 2 * (max N₀ N₁ + 2)
  have hΘ : 0 < Theta N [] := Theta_empty_pos (by omega)
  have hEven : Even N := ⟨max N₀ N₁ + 2, by omega⟩
  have hmem : Phi N [] s / Theta N [] - a_sieve s ∈ h_set k N₀ s :=
    ⟨N, by omega, hEven, FactorSpec.empty k N, hΘ, rfl⟩
  have hle : h_kN k N₀ s ≤ Phi N [] s / Theta N [] - a_sieve s :=
    csInf_le (h_set_bddBelow k N₀ s) hmem
  have hub : Phi N [] s / Theta N [] ≤ A_sieve s + ε :=
    (div_le_iff₀ hΘ).mpr (hN₁ N (by omega) hEven (FactorSpec.empty k N))
  dsimp [ε] at hub
  linarith

lemma H_kN_mono_N0 (k : ℕ) {N₀ N₁ : ℕ} (h01 : N₀ ≤ N₁) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    H_kN k N₀ s ≤ H_kN k N₁ s := by
  refine csInf_le_csInf (H_set_bddBelow k N₀ hs1 hs10) (H_set_nonempty k N₁ s) ?_
  rintro r ⟨N, hN, hEven, spec, hΘ, rfl⟩
  exact ⟨N, h01.trans hN, hEven, spec, hΘ, rfl⟩

lemma h_kN_mono_N0 (k : ℕ) {N₀ N₁ : ℕ} (h01 : N₀ ≤ N₁) (s : ℝ) :
    h_kN k N₀ s ≤ h_kN k N₁ s := by
  refine csInf_le_csInf (h_set_bddBelow k N₀ s) (h_set_nonempty k N₁ s) ?_
  rintro r ⟨N, hN, hEven, spec, hΘ, rfl⟩
  exact ⟨N, h01.trans hN, hEven, spec, hΘ, rfl⟩

lemma H_kN_anti_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (N₀ : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    H_kN k₂ N₀ s ≤ H_kN k₁ N₀ s := by
  refine csInf_le_csInf (H_set_bddBelow k₂ N₀ hs1 hs10) (H_set_nonempty k₁ N₀ s) ?_
  rintro r ⟨N, hN, hEven, spec, hΘ, rfl⟩
  have hN4 : 4 ≤ N := (Phi_div_Theta_trivial_le (s := s) hEven spec hΘ).1
  exact ⟨N, hN, hEven, spec.lift_le (by omega) hk, hΘ, rfl⟩

lemma h_kN_anti_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (N₀ : ℕ) (s : ℝ) :
    h_kN k₂ N₀ s ≤ h_kN k₁ N₀ s := by
  refine csInf_le_csInf (h_set_bddBelow k₂ N₀ s) (h_set_nonempty k₁ N₀ s) ?_
  rintro r ⟨N, hN, hEven, spec, hΘ, rfl⟩
  have hN4 : 4 ≤ N := (Phi_div_Theta_trivial_le (s := s) hEven spec hΘ).1
  exact ⟨N, hN, hEven, spec.lift_le (by omega) hk, hΘ, rfl⟩

/-- `s ↦ A_sieve s - H_kN k N₀ s` is monotone increasing on `[1, 10]`. -/
theorem A_sub_H_kN_monotoneOn (k N₀ : ℕ) :
    MonotoneOn (fun s => A_sieve s - H_kN k N₀ s) (Set.Icc 1 10) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hle : H_kN k N₀ s₂ - A_sieve s₂ + A_sieve s₁ ≤ H_kN k N₀ s₁ := by
    refine le_csInf (H_set_nonempty k N₀ s₁) ?_
    rintro r₁ ⟨N, hN, hEven, spec, hΘ, rfl⟩
    have hN4 : 4 ≤ N := (Phi_div_Theta_trivial_le (s := s₁) hEven spec hΘ).1
    have hPhi_le : Phi N spec.Vs s₁ ≤ Phi N spec.Vs s₂ :=
      Phi_monotone_s (by omega) spec (by linarith [hs₁.1]) h12
    have hmem2 : A_sieve s₂ - Phi N spec.Vs s₂ / Theta N spec.Vs ∈ H_set k N₀ s₂ :=
      ⟨N, hN, hEven, spec, hΘ, rfl⟩
    have hinf2 : H_kN k N₀ s₂ ≤ A_sieve s₂ - Phi N spec.Vs s₂ / Theta N spec.Vs :=
      csInf_le (H_set_bddBelow k N₀ hs₂.1 hs₂.2) hmem2
    have hdiv : Phi N spec.Vs s₁ / Theta N spec.Vs ≤ Phi N spec.Vs s₂ / Theta N spec.Vs :=
      div_le_div_of_nonneg_right hPhi_le hΘ.le
    linarith
  linarith

/-- `s ↦ a_sieve s + h_kN k N₀ s` is monotone increasing on `[1, 10]`. -/
theorem a_add_h_kN_monotoneOn (k N₀ : ℕ) :
    MonotoneOn (fun s => a_sieve s + h_kN k N₀ s) (Set.Icc 1 10) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hle : a_sieve s₁ + h_kN k N₀ s₁ - a_sieve s₂ ≤ h_kN k N₀ s₂ := by
    refine le_csInf (h_set_nonempty k N₀ s₂) ?_
    rintro r₂ ⟨N, hN, hEven, spec, hΘ, rfl⟩
    have hN4 : 4 ≤ N := (Phi_div_Theta_trivial_le (s := s₂) hEven spec hΘ).1
    have hPhi_le : Phi N spec.Vs s₁ ≤ Phi N spec.Vs s₂ :=
      Phi_monotone_s (by omega) spec (by linarith [hs₁.1]) h12
    have hmem1 : Phi N spec.Vs s₁ / Theta N spec.Vs - a_sieve s₁ ∈ h_set k N₀ s₁ :=
      ⟨N, hN, hEven, spec, hΘ, rfl⟩
    have hinf1 : h_kN k N₀ s₁ ≤ Phi N spec.Vs s₁ / Theta N spec.Vs - a_sieve s₁ :=
      csInf_le (h_set_bddBelow k N₀ s₁) hmem1
    have hdiv : Phi N spec.Vs s₁ / Theta N spec.Vs ≤ Phi N spec.Vs s₂ / Theta N spec.Vs :=
      div_le_div_of_nonneg_right hPhi_le hΘ.le
    linarith
  linarith

lemma H_kN_bddAbove_range (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    BddAbove (Set.range fun N₀ : ℕ => H_kN k N₀ s) :=
  ⟨A_sieve s, by rintro _ ⟨N₀, rfl⟩; exact H_kN_le_A k N₀ hs1 hs10⟩

lemma h_kN_bddAbove_range (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    BddAbove (Set.range fun N₀ : ℕ => h_kN k N₀ s) :=
  ⟨A_sieve s - a_sieve s, by rintro _ ⟨N₀, rfl⟩; exact h_kN_le_A_sub_a k N₀ hs1 hs10⟩

lemma H_kN_le_H_k (k N₀ : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    H_kN k N₀ s ≤ H_k k s :=
  le_csSup (H_kN_bddAbove_range k hs1 hs10) ⟨N₀, rfl⟩

lemma h_kN_le_h_k (k N₀ : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    h_kN k N₀ s ≤ h_k k s :=
  le_csSup (h_kN_bddAbove_range k hs1 hs10) ⟨N₀, rfl⟩

theorem H_k_nonneg (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) : 0 ≤ H_k k s := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := -H_k k s / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N₀, _, hN₀⟩ := prop1_upper k hs1 hs10 hε
  have hlb : -ε ≤ H_kN k N₀ s := le_csInf (H_set_nonempty k N₀ s) fun r hr => by
    rcases hr with ⟨N, hN, hEven, spec, hΘ, rfl⟩
    have hub : Phi N spec.Vs s / Theta N spec.Vs ≤ A_sieve s + ε :=
      (div_le_iff₀ hΘ).mpr (hN₀ N hN hEven spec)
    linarith
  have hle : H_kN k N₀ s ≤ H_k k s := H_kN_le_H_k k N₀ hs1 hs10
  dsimp [ε] at hlb
  linarith

theorem h_k_nonneg (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) : 0 ≤ h_k k s := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := -h_k k s / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N₀, _, hN₀⟩ := prop1_lower k hs1 hs10 hε
  have hlb : -ε ≤ h_kN k N₀ s := le_csInf (h_set_nonempty k N₀ s) fun r hr => by
    rcases hr with ⟨N, hN, hEven, spec, hΘ, rfl⟩
    have hlb' : a_sieve s - ε ≤ Phi N spec.Vs s / Theta N spec.Vs :=
      (le_div_iff₀ hΘ).mpr (hN₀ N hN hEven spec)
    linarith
  have hle : h_kN k N₀ s ≤ h_k k s := h_kN_le_h_k k N₀ hs1 hs10
  dsimp [ε] at hlb
  linarith

lemma H_k_le_A (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) : H_k k s ≤ A_sieve s :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨N₀, rfl⟩; exact H_kN_le_A k N₀ hs1 hs10)

lemma h_k_le_A_sub_a (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    h_k k s ≤ A_sieve s - a_sieve s :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨N₀, rfl⟩; exact h_kN_le_A_sub_a k N₀ hs1 hs10)

lemma H_k_anti_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    H_k k₂ s ≤ H_k k₁ s :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨N₀, rfl⟩
    exact (H_kN_anti_k hk N₀ hs1 hs10).trans (H_kN_le_H_k k₁ N₀ hs1 hs10))

lemma h_k_anti_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    h_k k₂ s ≤ h_k k₁ s :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨N₀, rfl⟩
    exact (h_kN_anti_k hk N₀ s).trans (h_kN_le_h_k k₁ N₀ hs1 hs10))

lemma H_k_bddBelow_range {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    BddBelow (Set.range fun k : ℕ => H_k k s) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact H_k_nonneg k hs1 hs10⟩

lemma h_k_bddBelow_range {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    BddBelow (Set.range fun k : ℕ => h_k k s) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact h_k_nonneg k hs1 hs10⟩

theorem H_lim_nonneg {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) : 0 ≤ H_lim s :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact H_k_nonneg k hs1 hs10)

theorem h_lim_nonneg {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) : 0 ≤ h_lim s :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact h_k_nonneg k hs1 hs10)

theorem H_lim_le_H_k (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) : H_lim s ≤ H_k k s :=
  csInf_le (H_k_bddBelow_range hs1 hs10) ⟨k, rfl⟩

theorem h_lim_le_h_k (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) : h_lim s ≤ h_k k s :=
  csInf_le (h_k_bddBelow_range hs1 hs10) ⟨k, rfl⟩

theorem H_lim_le_A {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) : H_lim s ≤ A_sieve s :=
  (H_lim_le_H_k 0 hs1 hs10).trans (H_k_le_A 0 hs1 hs10)

theorem h_lim_le_A_sub_a {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    h_lim s ≤ A_sieve s - a_sieve s :=
  (h_lim_le_h_k 0 hs1 hs10).trans (h_k_le_A_sub_a 0 hs1 hs10)

theorem H_k_le_of_H_kN_eventually {k : ℕ} {s B : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10)
    {N_min : ℕ} (h : ∀ N₀ : ℕ, N_min ≤ N₀ → H_kN k N₀ s ≤ B) :
    H_k k s ≤ B := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨N₀, rfl⟩
  exact (H_kN_mono_N0 k (le_max_left N₀ N_min) hs1 hs10).trans (h (max N₀ N_min) (le_max_right _ _))

theorem h_k_le_of_h_kN_eventually {k : ℕ} {s B : ℝ} (_hs1 : 1 ≤ s) (_hs10 : s ≤ 10)
    {N_min : ℕ} (h : ∀ N₀ : ℕ, N_min ≤ N₀ → h_kN k N₀ s ≤ B) :
    h_k k s ≤ B := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨N₀, rfl⟩
  exact (h_kN_mono_N0 k (le_max_left N₀ N_min) s).trans (h (max N₀ N_min) (le_max_right _ _))

theorem exists_N0_H_kN_ge (k : ℕ) {s ε : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N₁ : ℕ, N₀ ≤ N₁ → H_k k s - ε ≤ H_kN k N₁ s := by
  have hlt : H_k k s - ε < H_k k s := by linarith
  obtain ⟨r, ⟨N₀, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  exact ⟨N₀, fun N₁ hN => hr.le.trans (H_kN_mono_N0 k hN hs1 hs10)⟩

theorem exists_N0_h_kN_ge (k : ℕ) {s ε : ℝ} (_hs1 : 1 ≤ s) (_hs10 : s ≤ 10) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N₁ : ℕ, N₀ ≤ N₁ → h_k k s - ε ≤ h_kN k N₁ s := by
  have hlt : h_k k s - ε < h_k k s := by linarith
  obtain ⟨r, ⟨N₀, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  exact ⟨N₀, fun N₁ hN => hr.le.trans (h_kN_mono_N0 k hN s)⟩

theorem exists_k_H_k_le {s ε : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → H_k k' s ≤ H_lim s + ε := by
  have hlt : H_lim s < H_lim s + ε := by linarith
  obtain ⟨r, ⟨k, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  exact ⟨k, fun k' hk => (H_k_anti_k hk hs1 hs10).trans hr.le⟩

theorem exists_k_h_k_le {s ε : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → h_k k' s ≤ h_lim s + ε := by
  have hlt : h_lim s < h_lim s + ε := by linarith
  obtain ⟨r, ⟨k, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  exact ⟨k, fun k' hk => (h_k_anti_k hk hs1 hs10).trans hr.le⟩

lemma tendsto_H_kN_atTop (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    Tendsto (fun N₀ : ℕ => H_kN k N₀ s) atTop (𝓝 (H_k k s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_N0_H_kN_ge k hs1 hs10 (ε := ε / 2) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle := H_kN_le_H_k k n hs1 hs10
  have hge := hN₀ n hn
  constructor <;> linarith

lemma tendsto_h_kN_atTop (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) :
    Tendsto (fun N₀ : ℕ => h_kN k N₀ s) atTop (𝓝 (h_k k s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_N0_h_kN_ge k hs1 hs10 (ε := ε / 2) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle := h_kN_le_h_k k n hs1 hs10
  have hge := hN₀ n hn
  constructor <;> linarith

lemma A_sub_H_k_monotoneOn (k : ℕ) :
    MonotoneOn (fun s => A_sieve s - H_k k s) (Set.Icc 1 10) := by
  intro s₁ hs₁ s₂ hs₂ h12
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (tendsto_H_kN_atTop k hs₁.1 hs₁.2))
    (tendsto_const_nhds.sub (tendsto_H_kN_atTop k hs₂.1 hs₂.2))
    (Eventually.of_forall fun N₀ => A_sub_H_kN_monotoneOn k N₀ hs₁ hs₂ h12)

lemma a_add_h_k_monotoneOn (k : ℕ) :
    MonotoneOn (fun s => a_sieve s + h_k k s) (Set.Icc 1 10) := by
  intro s₁ hs₁ s₂ hs₂ h12
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (tendsto_h_kN_atTop k hs₁.1 hs₁.2))
    (tendsto_const_nhds.add (tendsto_h_kN_atTop k hs₂.1 hs₂.2))
    (Eventually.of_forall fun N₀ => a_add_h_kN_monotoneOn k N₀ hs₁ hs₂ h12)

lemma A_sub_H_lim_monotoneOn :
    MonotoneOn (fun s => A_sieve s - H_lim s) (Set.Icc 1 10) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hle : H_lim s₂ - A_sieve s₂ + A_sieve s₁ ≤ H_lim s₁ :=
    le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨k, rfl⟩
      have h1 := H_lim_le_H_k k hs₂.1 hs₂.2
      have h2 := A_sub_H_k_monotoneOn k hs₁ hs₂ h12
      linarith)
  linarith

lemma a_add_h_lim_monotoneOn :
    MonotoneOn (fun s => a_sieve s + h_lim s) (Set.Icc 1 10) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hle : a_sieve s₁ + h_lim s₁ - a_sieve s₂ ≤ h_lim s₂ :=
    le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨k, rfl⟩
      have h1 := h_lim_le_h_k k hs₁.1 hs₁.2
      have h2 := a_add_h_k_monotoneOn k hs₁ hs₂ h12
      linarith)
  linarith

/-! ### 4. `FactorSpec.insertAlpha` -/

/-- Insert `α` into a descending list `l` while preserving descending order. -/
noncomputable def insertDesc (α : ℝ) : List ℝ → List ℝ
  | [] => [α]
  | v :: vs => if α ≤ v then v :: insertDesc α vs else α :: v :: vs

lemma insertDesc_perm (α : ℝ) (l : List ℝ) : (insertDesc α l).Perm (α :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons v vs ih =>
    simp only [insertDesc]
    split_ifs
    · exact (List.Perm.cons v ih).trans (List.Perm.swap α v vs)
    · exact List.Perm.refl _

lemma insertDesc_pairwise (α : ℝ) {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc α l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons v vs ih =>
    rcases List.pairwise_cons.mp hl with ⟨hv_all, hvs⟩
    simp only [insertDesc]
    split_ifs with hle
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih hvs⟩
      rcases List.mem_cons.mp ((insertDesc_perm α vs).subset hx) with rfl | hxs
      · exact hle
      · exact hv_all x hxs
    · push Not at hle
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hl⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hle.le
      · exact (hv_all x hxs).trans hle.le

private lemma list_prod_ge_one {l : List ℝ} (hl : ∀ x ∈ l, 1 ≤ x) : 1 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    have ha := hl a List.mem_cons_self
    have ht := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    nlinarith

private lemma list_take_prod_le_prod {l : List ℝ} (hl : ∀ x ∈ l, 1 ≤ x) (n : ℕ) :
    (l.take n).prod ≤ l.prod := by
  have hsplit : (l.take n).prod * (l.drop n).prod = l.prod := by
    rw [← List.prod_append, List.take_append_drop]
  have h1 : 1 ≤ (l.drop n).prod := list_prod_ge_one fun x hx => hl x (List.mem_of_mem_drop hx)
  have h0 : 0 ≤ (l.take n).prod :=
    List.prod_nonneg fun x hx => zero_le_one.trans (hl x (List.mem_of_mem_take hx))
  nlinarith

private lemma prefix_sq_congr {l₁ l₂ : List ℝ} (h : l₁ = l₂) {Q : ℝ}
    (H : ∀ (j : ℕ) (hj : j < l₂.length), (l₂.take j).prod * (l₂[j]) ^ 2 ≤ Q) :
    ∀ (j : ℕ) (hj : j < l₁.length), (l₁.take j).prod * (l₁[j]) ^ 2 ≤ Q := by
  subst h; exact H

private lemma insertDesc_prefix_sq_le {α Q : ℝ} (_hα : 1 ≤ α) {l : List ℝ}
    (hl1 : ∀ x ∈ l, 1 ≤ x)
    (hsort : l.Pairwise (· ≥ ·))
    (hpref : ∀ (j : ℕ) (hj : j < l.length), (l.take j).prod * (l[j]) ^ 2 ≤ Q)
    (hsq : l.prod * α ^ 2 ≤ Q) :
    ∀ (j : ℕ) (hj : j < (insertDesc α l).length),
      ((insertDesc α l).take j).prod * ((insertDesc α l)[j]) ^ 2 ≤ Q := by
  induction l generalizing Q with
  | nil =>
    intro j hj
    simp only [insertDesc, List.length_singleton] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hsq
  | cons v vs ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hv_all, hvs_sort⟩
    have hv1 : 1 ≤ v := hl1 v List.mem_cons_self
    have hvs1 : ∀ x ∈ vs, 1 ≤ x := fun x hx => hl1 x (List.mem_cons_of_mem v hx)
    by_cases hle : α ≤ v
    · refine prefix_sq_congr (l₂ := v :: insertDesc α vs) (by simp [insertDesc, hle]) fun j hj => ?_
      cases j with
      | zero =>
        have h0 := hpref 0 (by simp)
        simpa using h0
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simp only [List.take_succ_cons, List.prod_cons, List.getElem_cons_succ, mul_assoc]
        have hpref_vs : ∀ (m : ℕ) (hm : m < vs.length), (vs.take m).prod * (vs[m]) ^ 2 ≤ Q / v :=
          fun m hm => (le_div_iff₀ (by linarith)).mpr (by
            have h := hpref (m + 1) (by simpa using Nat.add_lt_add_right hm 1)
            simp only [List.take_succ_cons, List.prod_cons, List.getElem_cons_succ] at h
            linarith)
        have hsq_vs : vs.prod * α ^ 2 ≤ Q / v := (le_div_iff₀ (by linarith)).mpr (by
          simp only [List.prod_cons] at hsq; linarith)
        have hrec := ih hvs1 hvs_sort hpref_vs hsq_vs j' hj
        have hmul := mul_le_mul_of_nonneg_left hrec (by linarith : 0 ≤ v)
        rw [mul_div_cancel₀ _ (by linarith : v ≠ 0)] at hmul
        linarith
    · push Not at hle
      refine prefix_sq_congr (l₂ := α :: v :: vs) (by simp [insertDesc, not_le.mpr hle]) fun j hj => ?_
      cases j with
      | zero =>
        simp only [List.take_zero, List.prod_nil, one_mul, List.getElem_cons_zero]
        have hprod1 : 1 ≤ (v :: vs).prod := list_prod_ge_one hl1
        nlinarith [sq_nonneg α]
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simp only [List.take_succ_cons, List.prod_cons, List.getElem_cons_succ]
        set x := (v :: vs)[j']
        have hx_mem : x ∈ v :: vs := List.getElem_mem hj
        have hx1 : 1 ≤ x := hl1 x hx_mem
        have hx_le_α : x ≤ α := by
          rcases List.mem_cons.mp hx_mem with hxv | hxs
          · rw [hxv]; exact hle.le
          · exact (hv_all x hxs).trans hle.le
        have htake_eq : ((v :: vs).take (j' + 1)).prod = ((v :: vs).take j').prod * x := by
          rw [List.take_succ_eq_append_getElem hj, List.prod_append, List.prod_singleton]
        have htake_le : ((v :: vs).take j').prod * x ≤ (v :: vs).prod := by
          rw [← htake_eq]
          exact list_take_prod_le_prod hl1 (j' + 1)
        have hprod_nn : 0 ≤ (v :: vs).prod := zero_le_one.trans (list_prod_ge_one hl1)
        calc α * ((v :: vs).take j').prod * x ^ 2
            = (((v :: vs).take j').prod * x) * (α * x) := by ring
          _ ≤ (v :: vs).prod * (α * α) :=
              mul_le_mul htake_le (mul_le_mul_of_nonneg_left hx_le_α (by linarith))
                (mul_nonneg (by linarith) (by linarith)) hprod_nn
          _ = (v :: vs).prod * α ^ 2 := by ring
          _ ≤ Q := hsq

/-- Insert a new cutoff `α` into `spec : FactorSpec k N` under the weak product bound
`spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N`, producing a `FactorSpec (k + 1) N`
whose list of cutoffs is a permutation of `α :: spec.Vs`. -/
noncomputable def FactorSpec.insertOne {k N : ℕ} (spec : FactorSpec k N) (α : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N) :
    FactorSpec (k + 1) N where
  Vs := insertDesc α spec.Vs
  len_le := by
    rw [(insertDesc_perm α spec.Vs).length_eq, List.length_cons]
    exact Nat.add_le_add_right spec.len_le 1
  sorted_ge := insertDesc_pairwise α spec.sorted_ge
  ge_W := fun V hV => by
    rcases List.mem_cons.mp ((insertDesc_perm α spec.Vs).subset hV) with rfl | hVs
    · exact hα_W
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hδ0 : 0 ≤ δ₀ := δ₀_pos.le
      have hδ1 : δ₀ ≤ 1 := by unfold δ₀; norm_num
      have hexp : δ₀ ^ (1 + (k + 1)) ≤ δ₀ ^ (1 + k) :=
        pow_le_pow_of_le_one hδ0 hδ1 (by omega)
      exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp).trans (spec.ge_W V hVs)
  prod_mul_W_le := fun _ => by
    rw [(insertDesc_perm α spec.Vs).prod_eq, List.prod_cons, mul_comm α spec.Vs.prod]
    exact hα_prod

lemma FactorSpec.insertOne_perm {k N : ℕ} (spec : FactorSpec k N) (α : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N) :
    (spec.insertOne α hN hα_W hα_prod).Vs.Perm (α :: spec.Vs) :=
  insertDesc_perm α spec.Vs

lemma FactorSpec.insertOne_sigmaWeight {k N : ℕ} (spec : FactorSpec k N) (α : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N) (d : ℕ) :
    sigmaWeight N (spec.insertOne α hN hα_W hα_prod).Vs d = sigmaWeight N (α :: spec.Vs) d :=
  sigmaWeight_perm (spec.insertOne_perm α hN hα_W hα_prod) d

/-- Insert a new cutoff `α` into `spec : FactorSpec k N`, producing a `FactorSpec (k + 1) N`
whose list of cutoffs is a permutation of `α :: spec.Vs`. -/
noncomputable def FactorSpec.insertAlpha {k N : ℕ} (spec : FactorSpec k N) (α : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) :
    FactorSpec (k + 1) N :=
  spec.insertOne α hN hα_W <| by
    have hprod_nn : 0 ≤ spec.Vs.prod :=
      List.prod_nonneg fun x hx => (Wlevel_pos k (by omega)).le.trans (spec.ge_W x hx)
    have hα_nn : 0 ≤ α := (Wlevel_pos (k + 1) (by omega)).le.trans hα_W
    calc spec.Vs.prod * α * Wlevel (k + 1) N
        ≤ spec.Vs.prod * α * α := mul_le_mul_of_nonneg_left hα_W (mul_nonneg hprod_nn hα_nn)
      _ = spec.Vs.prod * α ^ 2 := by ring
      _ ≤ Qlevel N := hα_sq

lemma FactorSpec.insertAlpha_perm {k N : ℕ} (spec : FactorSpec k N) (α : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) :
    (spec.insertAlpha α hN hα_W hα_sq).Vs.Perm (α :: spec.Vs) :=
  insertDesc_perm α spec.Vs

lemma FactorSpec.insertAlpha_sigmaWeight {k N : ℕ} (spec : FactorSpec k N) (α : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) (d : ℕ) :
    sigmaWeight N (spec.insertAlpha α hN hα_W hα_sq).Vs d = sigmaWeight N (α :: spec.Vs) d :=
  sigmaWeight_perm (spec.insertAlpha_perm α hN hα_W hα_sq) d


/-! ### 5. Shared Prime-Sum, Integral-Shift, and Fine-Grid Helpers for §3 -/

lemma intervalIntegrable_monotone_mul_continuousOn {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => f t * g t) MeasureTheory.volume a b := by
  have hf_int : IntervalIntegrable f MeasureTheory.volume a b := by
    refine MonotoneOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  refine hf_int.mul_continuousOn ?_
  rwa [Set.uIcc_of_le hab]

lemma intervalIntegrable_monotone_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc a b)) :
    IntervalIntegrable (fun t => f t / t) MeasureTheory.volume a b := by
  have h1 := intervalIntegrable_monotone_mul_continuousOn hab hf
    (continuousOn_id.inv₀ fun t ht => (lt_of_lt_of_le ha ht.1).ne')
  exact h1.congr fun t _ => (div_eq_mul_inv (f t) t).symm

lemma intervalIntegrable_antitone_mul_continuousOn {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => f t * g t) MeasureTheory.volume a b := by
  have hf_int : IntervalIntegrable f MeasureTheory.volume a b := by
    refine AntitoneOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  refine hf_int.mul_continuousOn ?_
  rwa [Set.uIcc_of_le hab]

/-- Uniform 1D prime-sum asymptotic for a product of a nonnegative bounded antitone function
and a nonnegative bounded monotone function, using `g(t) φ(t) = Mg φ(t) - (Mg - g(t)) φ(t)`. -/
theorem prime_weighted_sum_asymp_anti_mul_mono {α a b Mg Mφ ε : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ g φ : ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      AntitoneOn g (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 ≤ g t ∧ g t ≤ Mg) →
      MonotoneOn φ (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 ≤ φ t ∧ φ t ≤ Mφ) →
      |(∑ p ∈ siftBand N d (Y ^ a) (Y ^ b),
          g (Real.log (p : ℝ) / Real.log Y) * φ (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) -
        ∫ t in a..b, g t * φ t / t| ≤ ε := by
  obtain ⟨N₀, hN₀4, hmono⟩ := prime_weighted_sum_asymp_monotone hα ha hab hb
    (mul_nonneg hMg hMφ) (half_pos hε)
  refine ⟨N₀, hN₀4, fun N d Y g φ hN hd1 hdN hYlo hYhi hg hgbd hφ hφbd => ?_⟩
  set f₁ : ℝ → ℝ := fun t => Mg * φ t
  set f₂ : ℝ → ℝ := fun t => (Mg - g t) * φ t
  have hf₁_mono : MonotoneOn f₁ (Set.Icc a b) := fun x hx y hy hxy =>
    mul_le_mul_of_nonneg_left (hφ hx hy hxy) hMg
  have hf₂_mono : MonotoneOn f₂ (Set.Icc a b) := fun x hx y hy hxy => by
    have hgx := hgbd x hx
    have hgy := hgbd y hy
    have hφx := hφbd x hx
    exact mul_le_mul (by linarith [hg hx hy hxy]) (hφ hx hy hxy) hφx.1 (by linarith)
  have hf₁_bd : ∀ t ∈ Set.Icc a b, |f₁ t| ≤ Mg * Mφ := fun t ht => by
    rw [abs_of_nonneg (mul_nonneg hMg (hφbd t ht).1)]
    exact mul_le_mul_of_nonneg_left (hφbd t ht).2 hMg
  have hf₂_bd : ∀ t ∈ Set.Icc a b, |f₂ t| ≤ Mg * Mφ := fun t ht => by
    have hgt := hgbd t ht
    have hφt := hφbd t ht
    rw [abs_of_nonneg (mul_nonneg (by linarith) hφt.1)]
    exact mul_le_mul (by linarith) hφt.2 hφt.1 hMg
  have h1 := hmono N d Y f₁ hN hd1 hdN hYlo hYhi hf₁_mono hf₁_bd
  have h2 := hmono N d Y f₂ hN hd1 hdN hYlo hYhi hf₂_mono hf₂_bd
  have hsum_eq : (∑ p ∈ siftBand N d (Y ^ a) (Y ^ b),
        g (Real.log (p : ℝ) / Real.log Y) * φ (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) =
      (∑ p ∈ siftBand N d (Y ^ a) (Y ^ b), f₁ (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) -
      (∑ p ∈ siftBand N d (Y ^ a) (Y ^ b), f₂ (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by dsimp [f₁, f₂]; ring
  have hint_eq : (∫ t in a..b, g t * φ t / t) =
      (∫ t in a..b, f₁ t / t) - ∫ t in a..b, f₂ t / t := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_monotone_div ha hab.le hf₁_mono)
      (intervalIntegrable_monotone_div ha hab.le hf₂_mono)]
    refine intervalIntegral.integral_congr fun t _ => by dsimp [f₁, f₂]; ring
  rw [hsum_eq, hint_eq]
  change |(_ - _) - (_ - _)| ≤ ε
  have hrew : ∀ x₁ x₂ y₁ y₂ : ℝ, (x₁ - x₂) - (y₁ - y₂) = (x₁ - y₁) + (-(x₂ - y₂)) := fun _ _ _ _ => by ring
  rw [hrew]
  have htri := abs_add_le
    ((∑ p ∈ siftBand N d (Y ^ a) (Y ^ b), f₁ (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) -
      ∫ t in a..b, f₁ t / t)
    (-((∑ p ∈ siftBand N d (Y ^ a) (Y ^ b), f₂ (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) -
      ∫ t in a..b, f₂ t / t))
  rw [abs_neg] at htri
  unfold siftBand at htri ⊢
  linarith

/-- Change of variable `u = 1 / (t + 1)` (valid for ANY `f : ℝ → ℝ`, no continuity needed). -/
lemma integral_inv_sub_one_eq {s s' : ℝ} (hs : 2 ≤ s) (hss' : s < s') (f : ℝ → ℝ) :
    ∫ u in (1 / s')..(1 / s), f (1 / u - 1) / (u * (1 - u)) =
      ∫ t in (s - 1)..(s' - 1), f t / t := by
  have hle_u : 1 / s' ≤ 1 / s := one_div_le_one_div_of_le (by linarith) hss'.le
  have hle_t : s - 1 ≤ s' - 1 := by linarith
  rw [intervalIntegral.integral_of_le hle_u, intervalIntegral.integral_of_le hle_t,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  set φ : ℝ → ℝ := fun t => (t + 1)⁻¹
  have himg : φ '' Set.Ioo (s - 1) (s' - 1) = Set.Ioo (1 / s') (1 / s) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [one_div, one_div]
      exact ⟨inv_strictAnti₀ (by linarith) (by linarith), inv_strictAnti₀ (by linarith) (by linarith)⟩
    · rintro ⟨hu1, hu2⟩
      have hs'_pos : 0 < s' := by linarith
      have hu_pos : 0 < u := lt_trans (div_pos zero_lt_one hs'_pos) hu1
      refine ⟨u⁻¹ - 1, ⟨?_, ?_⟩, by simp⟩
      · have : s < u⁻¹ := by
          rw [lt_inv_comm₀ (by linarith) hu_pos]; simpa [one_div] using hu2
        linarith
      · have : u⁻¹ < s' := by
          rw [inv_lt_comm₀ hu_pos (by linarith)]; simpa [one_div] using hu1
        linarith
  rw [← himg]
  have hderiv : ∀ t ∈ Set.Ioo (s - 1) (s' - 1),
      HasDerivWithinAt φ (-(1 : ℝ) / (t + 1) ^ 2) (Set.Ioo (s - 1) (s' - 1)) t := fun t ht => by
    have hne : t + 1 ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt φ (-(1 : ℝ) / (t + 1) ^ 2) t :=
      ((hasDerivAt_id t).add_const (1 : ℝ)).inv hne
    exact h1.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo (s - 1) (s' - 1)) := fun t₁ _ t₂ _ heq => by
    dsimp [φ] at heq
    have := inv_inj.mp heq
    linarith
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht_pos : 0 < t := by linarith [ht.1]
  have ht1_pos : 0 < t + 1 := by linarith [ht.1]
  simp only [smul_eq_mul, φ]
  rw [show |-(1 : ℝ) / (t + 1) ^ 2| = 1 / (t + 1) ^ 2 by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]]
  have harg : 1 / (t + 1)⁻¹ - 1 = t := by rw [one_div, inv_inv]; ring
  rw [harg]
  field_simp [ht_pos.ne', ht1_pos.ne']
  ring

/-- Change of variable `t = 1 - u` for the fixed-level integral. -/
lemma integral_one_sub_eq {s s' : ℝ} (_hs : 2 ≤ s) (_hss' : s < s') (f : ℝ → ℝ) :
    ∫ u in (1 / s')..(1 / s), f (s' * (1 - u)) / (u * (1 - u)) =
      ∫ t in (1 - 1 / s)..(1 - 1 / s'), f (s' * t) / (t * (1 - t)) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => f (s' * t) / (t * (1 - t))) (1 : ℝ) (a := 1 / s') (b := 1 / s)
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h1 : 1 - (1 - u) = u := by ring
  rw [h1, mul_comm (1 - u) u]

/-- Shift stability (upward shift `t + δ`) for `∫ t in a..b, f t / t`. -/
lemma integral_shift_add_div_le {a b δ M : ℝ} (ha : 1 ≤ a) (_hab : a < b) (hb : b ≤ 9)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδab : δ ≤ (b - a) / 2)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc 1 10))
    (hbd : ∀ t ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f t ∧ f t ≤ M) :
    (∫ t in a..b, f (t + δ) / t) ≤ (∫ t in a..b, f t / t) + 10 * M * δ := by
  have hM_nn : 0 ≤ M := (hbd 1 ⟨le_rfl, by norm_num⟩).1.trans (hbd 1 ⟨le_rfl, by norm_num⟩).2
  have hcomp : ∫ t in a..b, f (t + δ) / t = ∫ u in (a + δ)..(b + δ), f u / (u - δ) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun u : ℝ => f u / (u - δ)) δ (a := a) (b := b)
    simpa [add_sub_cancel_right] using h
  rw [hcomp]
  have hint_fn : ∀ c d : ℝ, a + δ ≤ c → c ≤ d → d ≤ b + δ →
      IntervalIntegrable (fun u : ℝ => f u / (u - δ)) MeasureTheory.volume c d := fun c d hc hcd hd => by
    have hsub : Set.Icc c d ⊆ Set.Icc 1 10 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcont : ContinuousOn (fun u : ℝ => (u - δ)⁻¹) (Set.Icc c d) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun u hu => by
        change u - δ ≠ 0; linarith [hu.1]
    exact (intervalIntegrable_monotone_mul_continuousOn hcd (hf.mono hsub) hcont).congr
      fun u _ => (div_eq_mul_inv (f u) (u - δ)).symm
  have hsplit : (∫ u in (a + δ)..(b + δ), f u / (u - δ)) =
      (∫ u in (a + δ)..b, f u / (u - δ)) + ∫ u in b..(b + δ), f u / (u - δ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_fn (a + δ) b le_rfl (by linarith) (by linarith))
      (hint_fn b (b + δ) (by linarith) (by linarith) le_rfl)).symm
  have hint_base : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun u : ℝ => f u / u) MeasureTheory.volume c d := fun c d hc hcd hd =>
    intervalIntegrable_monotone_div (by linarith) hcd
      (hf.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hpart1 : ∫ u in (a + δ)..b, f u / (u - δ) ≤ (∫ u in (a + δ)..b, f u / u) + 8 * M * δ := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : a + δ ≤ b)
      (hint_fn (a + δ) b le_rfl (by linarith) (by linarith))
      ((hint_base (a + δ) b (by linarith) (by linarith) le_rfl).add intervalIntegrable_const)
      (fun u hu => by
        have hfu := hbd u ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h1 : 1 / (u - δ) - 1 / u ≤ δ := by
          have hu1 : 1 ≤ u - δ := by linarith [hu.1]
          have hu2 : 1 ≤ u := by linarith [hu.1]
          rw [show 1 / (u - δ) - 1 / u = δ / ((u - δ) * u) by
            field_simp [show u - δ ≠ 0 by linarith, show u ≠ 0 by linarith]; ring]
          exact div_le_self hδ0.le (by nlinarith)
        have h2 : f u / (u - δ) - f u / u = f u * (1 / (u - δ) - 1 / u) := by ring
        have h3 : f u * (1 / (u - δ) - 1 / u) ≤ M * δ :=
          mul_le_mul hfu.2 h1 (by
            have : 1 / u ≤ 1 / (u - δ) := one_div_le_one_div_of_le (by linarith [hu.1]) (by linarith)
            linarith) hM_nn
        change f u / (u - δ) ≤ f u / u + M * δ
        linarith)
    rw [intervalIntegral.integral_add (hint_base (a + δ) b (by linarith) (by linarith) le_rfl)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : b - (a + δ) ≤ 8 := by linarith
    have hmul : (b - (a + δ)) * (M * δ) ≤ 8 * (M * δ) :=
      mul_le_mul_of_nonneg_right hlen (mul_nonneg hM_nn hδ0.le)
    linarith
  have hpart1_ext : ∫ u in (a + δ)..b, f u / u ≤ ∫ u in a..b, f u / u := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hint_base a (a + δ) le_rfl (by linarith) (by linarith))
      (hint_base (a + δ) b (by linarith) (by linarith) le_rfl)).symm
    have hnn : 0 ≤ ∫ u in a..(a + δ), f u / u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu =>
        div_nonneg (hbd u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1 (by linarith [hu.1])
    linarith
  have hpart2 : ∫ u in b..(b + δ), f u / (u - δ) ≤ M * δ := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : b ≤ b + δ)
      (hint_fn b (b + δ) (by linarith) (by linarith) le_rfl) intervalIntegrable_const
      (fun u hu => by
        have hfu := hbd u ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact (div_le_self hfu.1 (by linarith [hu.1])).trans hfu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hMδ_nn : 0 ≤ M * δ := mul_nonneg hM_nn hδ0.le
  linarith

/-- Shift stability (downward shift `max 1 (t - δ)`) for `∫ t in a..b, f t / t`. -/
lemma integral_shift_sub_max_div_ge {a b δ M : ℝ} (ha : 1 ≤ a) (_hab : a < b) (hb : b ≤ 9)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδab : δ ≤ (b - a) / 2)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc 1 10))
    (hbd : ∀ t ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f t ∧ f t ≤ M) :
    (∫ t in a..b, f t / t) - 10 * M * δ ≤ ∫ t in a..b, f (max 1 (t - δ)) / t := by
  have hM_nn : 0 ≤ M := (hbd 1 ⟨le_rfl, by norm_num⟩).1.trans (hbd 1 ⟨le_rfl, by norm_num⟩).2
  have hmono_max : MonotoneOn (fun t : ℝ => f (max 1 (t - δ))) (Set.Icc a b) := fun x hx y hy hxy =>
    hf ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hx.2])⟩
      ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hy.2])⟩
      (max_le_max_left 1 (by linarith))
  have hint_max : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun t : ℝ => f (max 1 (t - δ)) / t) MeasureTheory.volume c d :=
    fun c d hc hcd hd => intervalIntegrable_monotone_div (by linarith) hcd
      (hmono_max.mono fun t ht => ⟨hc.trans ht.1, ht.2.trans hd⟩)
  have hint_base : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun u : ℝ => f u / u) MeasureTheory.volume c d := fun c d hc hcd hd =>
    intervalIntegrable_monotone_div (by linarith) hcd
      (hf.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hsplit_lhs : (∫ t in a..b, f (max 1 (t - δ)) / t) =
      (∫ t in a..(a + δ), f (max 1 (t - δ)) / t) + ∫ t in (a + δ)..b, f (max 1 (t - δ)) / t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_max a (a + δ) le_rfl (by linarith) (by linarith))
      (hint_max (a + δ) b (by linarith) (by linarith) le_rfl)).symm
  have hfirst_nn : 0 ≤ ∫ t in a..(a + δ), f (max 1 (t - δ)) / t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht =>
      div_nonneg (hbd (max 1 (t - δ)) ⟨le_max_left _ _, max_le (by norm_num) (by linarith [ht.2])⟩).1
        (by linarith [ht.1])
  have hsecond_eq : ∫ t in (a + δ)..b, f (max 1 (t - δ)) / t =
      ∫ u in a..(b - δ), f u / (u + δ) := by
    have hcongr : ∫ t in (a + δ)..b, f (max 1 (t - δ)) / t =
        ∫ t in (a + δ)..b, f (t - δ) / t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (by linarith : a + δ ≤ b)] at ht
        rw [max_eq_right (by linarith [ht.1])]
    rw [hcongr]
    have h := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => f u / (u + δ)) δ (a := a + δ) (b := b)
    simpa [add_sub_cancel_right, sub_add_cancel] using h
  have hint_shift : IntervalIntegrable (fun u : ℝ => f u / (u + δ)) MeasureTheory.volume a (b - δ) := by
    have hsub : Set.Icc a (b - δ) ⊆ Set.Icc 1 10 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcont : ContinuousOn (fun u : ℝ => (u + δ)⁻¹) (Set.Icc a (b - δ)) :=
      (continuousOn_id.add continuousOn_const).inv₀ fun u hu => by
        change u + δ ≠ 0; linarith [hu.1]
    exact (intervalIntegrable_monotone_mul_continuousOn (by linarith) (hf.mono hsub) hcont).congr
      fun u _ => (div_eq_mul_inv (f u) (u + δ)).symm
  have hpart1 : (∫ u in a..(b - δ), f u / u) - 8 * M * δ ≤ ∫ u in a..(b - δ), f u / (u + δ) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : a ≤ b - δ)
      ((hint_base a (b - δ) le_rfl (by linarith) (by linarith)).sub intervalIntegrable_const)
      hint_shift
      (fun u hu => by
        have hfu := hbd u ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h1 : 1 / u - 1 / (u + δ) ≤ δ := by
          have hu1 : 1 ≤ u := by linarith [hu.1]
          rw [show 1 / u - 1 / (u + δ) = δ / (u * (u + δ)) by
            field_simp [show u ≠ 0 by linarith, show u + δ ≠ 0 by linarith]; ring]
          exact div_le_self hδ0.le (by nlinarith)
        have h2 : f u / u - f u / (u + δ) = f u * (1 / u - 1 / (u + δ)) := by ring
        have h3 : f u * (1 / u - 1 / (u + δ)) ≤ M * δ :=
          mul_le_mul hfu.2 h1 (by
            have : 1 / (u + δ) ≤ 1 / u := one_div_le_one_div_of_le (by linarith [hu.1]) (by linarith)
            linarith) hM_nn
        change f u / u - M * δ ≤ f u / (u + δ)
        linarith)
    rw [intervalIntegral.integral_sub (hint_base a (b - δ) le_rfl (by linarith) (by linarith))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : (b - δ) - a ≤ 8 := by linarith
    have hmul : ((b - δ) - a) * (M * δ) ≤ 8 * (M * δ) :=
      mul_le_mul_of_nonneg_right hlen (mul_nonneg hM_nn hδ0.le)
    linarith
  have htail : ∫ u in (b - δ)..b, f u / u ≤ M * δ := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : b - δ ≤ b)
      (hint_base (b - δ) b (by linarith) (by linarith) le_rfl) intervalIntegrable_const
      (fun u hu => by
        have hfu := hbd u ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact (div_le_self hfu.1 (by linarith [hu.1])).trans hfu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hsplit_base : (∫ u in a..b, f u / u) =
      (∫ u in a..(b - δ), f u / u) + ∫ u in (b - δ)..b, f u / u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_base a (b - δ) le_rfl (by linarith) (by linarith))
      (hint_base (b - δ) b (by linarith) (by linarith) le_rfl)).symm
  have hMδ_nn : 0 ≤ M * δ := mul_nonneg hM_nn hδ0.le
  linarith

/-- Shift stability for the fixed-level integral `∫ t in (1 - 1/s)..(1 - 1/s'), g (s' * t) / (t * (1 - t))`. -/
lemma integral_shift_fixed_ge {s s' δ M : ℝ}
    (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 5) (hge2 : 2 ≤ s' - s' / s)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδab : δ / s' ≤ ((1 - 1 / s') - (1 - 1 / s)) / 2)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc 1 10))
    (hbd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ g x ∧ g x ≤ M) :
    (∫ t in (1 - 1 / s)..(1 - 1 / s'), g (s' * t) / (t * (1 - t))) - 10 * M * δ ≤
      ∫ t in (1 - 1 / s)..(1 - 1 / s'), g (s' * t - δ) / (t * (1 - t)) := by
  have hM_nn : 0 ≤ M := (hbd 1 ⟨le_rfl, by norm_num⟩).1.trans (hbd 1 ⟨le_rfl, by norm_num⟩).2
  set a : ℝ := 1 - 1 / s
  set b : ℝ := 1 - 1 / s'
  set δ' : ℝ := δ / s'
  have ha_ge : (1 / 2 : ℝ) ≤ a := by
    dsimp [a]; have : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs; linarith
  have hb_le : b ≤ 4 / 5 := by
    dsimp [b]; have : 1 / 5 ≤ 1 / s' := one_div_le_one_div_of_le (by linarith) hs'; linarith
  have hab : a < b := by
    dsimp [a, b]; have : 1 / s' < 1 / s := one_div_lt_one_div_of_lt (by linarith) hss'; linarith
  have hδ'_pos : 0 < δ' := div_pos hδ0 (by linarith)
  have hs'a : s' * a = s' - s' / s := by dsimp [a]; ring
  have hs'b : s' * b = s' - 1 := by dsimp [b]; field_simp [(show s' ≠ 0 by linarith)]
  have hs'δ' : s' * δ' = δ := mul_div_cancel₀ δ (by linarith)
  have hs'_pos : 0 < s' := by linarith
  have hs'u_mem : ∀ u : ℝ, a ≤ u → u ≤ b → s' * u ∈ Set.Icc (1 : ℝ) 10 := fun u hu1 hu2 => by
    have h1 : s' * a ≤ s' * u := mul_le_mul_of_nonneg_left hu1 hs'_pos.le
    have h2 : s' * u ≤ s' * b := mul_le_mul_of_nonneg_left hu2 hs'_pos.le
    exact ⟨by linarith only [h1, hs'a, hge2], by linarith only [h2, hs'b, hs']⟩
  have hs'u_sub_mem : ∀ u : ℝ, a ≤ u → u ≤ b → s' * u - δ ∈ Set.Icc (1 : ℝ) 10 := fun u hu1 hu2 => by
    have h1 : s' * a ≤ s' * u := mul_le_mul_of_nonneg_left hu1 hs'_pos.le
    have h2 : s' * u ≤ s' * b := mul_le_mul_of_nonneg_left hu2 hs'_pos.le
    exact ⟨by linarith only [h1, hs'a, hge2, hδ1], by linarith only [h2, hs'b, hs', hδ0]⟩
  have hint_gshift : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun t : ℝ => g (s' * t - δ) / (t * (1 - t))) MeasureTheory.volume c d :=
    fun c d hc hcd hd => by
      have hmono : MonotoneOn (fun t : ℝ => g (s' * t - δ)) (Set.Icc c d) := fun x hx y hy hxy =>
        hg (hs'u_sub_mem x (hc.trans hx.1) (hx.2.trans hd))
          (hs'u_sub_mem y (hc.trans hy.1) (hy.2.trans hd))
          (by linarith [mul_le_mul_of_nonneg_left hxy hs'_pos.le])
      have hcont : ContinuousOn (fun t : ℝ => (t * (1 - t))⁻¹) (Set.Icc c d) :=
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).inv₀ fun t ht => by
          change t * (1 - t) ≠ 0
          exact mul_ne_zero (by linarith [ht.1]) (by linarith [ht.2])
      exact (intervalIntegrable_monotone_mul_continuousOn hcd hmono hcont).congr
        fun t _ => (div_eq_mul_inv _ _).symm
  have hint_g : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun t : ℝ => g (s' * t) / (t * (1 - t))) MeasureTheory.volume c d :=
    fun c d hc hcd hd => by
      have hmono : MonotoneOn (fun t : ℝ => g (s' * t)) (Set.Icc c d) := fun x hx y hy hxy =>
        hg (hs'u_mem x (hc.trans hx.1) (hx.2.trans hd))
          (hs'u_mem y (hc.trans hy.1) (hy.2.trans hd))
          (mul_le_mul_of_nonneg_left hxy hs'_pos.le)
      have hcont : ContinuousOn (fun t : ℝ => (t * (1 - t))⁻¹) (Set.Icc c d) :=
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).inv₀ fun t ht => by
          change t * (1 - t) ≠ 0
          exact mul_ne_zero (by linarith [ht.1]) (by linarith [ht.2])
      exact (intervalIntegrable_monotone_mul_continuousOn hcd hmono hcont).congr
        fun t _ => (div_eq_mul_inv _ _).symm
  have hsplit_rhs : (∫ t in a..b, g (s' * t - δ) / (t * (1 - t))) =
      (∫ t in a..(a + δ'), g (s' * t - δ) / (t * (1 - t))) +
      ∫ t in (a + δ')..b, g (s' * t - δ) / (t * (1 - t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_gshift a (a + δ') le_rfl (by linarith) (by linarith))
      (hint_gshift (a + δ') b (by linarith) (by linarith) le_rfl)).symm
  have hfirst_nn : 0 ≤ ∫ t in a..(a + δ'), g (s' * t - δ) / (t * (1 - t)) :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht =>
      div_nonneg (hbd (s' * t - δ) (hs'u_sub_mem t ht.1 (by linarith [ht.2]))).1
        (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2]))
  have hcomp : ∫ t in (a + δ')..b, g (s' * t - δ) / (t * (1 - t)) =
      ∫ u in a..(b - δ'), g (s' * u) / ((u + δ') * (1 - (u + δ'))) := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => g (s' * u) / ((u + δ') * (1 - (u + δ')))) δ' (a := a + δ') (b := b)
    rw [add_sub_cancel_right] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [sub_add_cancel, show s' * (t - δ') = s' * t - δ by rw [mul_sub, hs'δ']]
  have hint_comp : IntervalIntegrable (fun u : ℝ => g (s' * u) / ((u + δ') * (1 - (u + δ'))))
      MeasureTheory.volume a (b - δ') := by
    have hmono : MonotoneOn (fun u : ℝ => g (s' * u)) (Set.Icc a (b - δ')) := fun x hx y hy hxy =>
      hg (hs'u_mem x hx.1 (by linarith [hx.2]))
        (hs'u_mem y hy.1 (by linarith [hy.2]))
        (mul_le_mul_of_nonneg_left hxy hs'_pos.le)
    have hcont : ContinuousOn (fun u : ℝ => ((u + δ') * (1 - (u + δ')))⁻¹) (Set.Icc a (b - δ')) :=
      ((continuousOn_id.add continuousOn_const).mul
        (continuousOn_const.sub (continuousOn_id.add continuousOn_const))).inv₀ fun u hu => by
          change (u + δ') * (1 - (u + δ')) ≠ 0
          exact mul_ne_zero (by linarith [hu.1]) (by linarith [hu.2])
    exact (intervalIntegrable_monotone_mul_continuousOn (by linarith) hmono hcont).congr
      fun u _ => (div_eq_mul_inv _ _).symm
  have hpart1 : ∫ u in a..(b - δ'), g (s' * u) / (u * (1 - u)) ≤
      ∫ u in a..(b - δ'), g (s' * u) / ((u + δ') * (1 - (u + δ'))) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hint_g a (b - δ') le_rfl (by linarith) (by linarith)) hint_comp
      (fun u hu => by
        have hgu := hbd (s' * u) (hs'u_mem u hu.1 (by linarith [hu.2]))
        refine div_le_div_of_nonneg_left hgu.1 (mul_pos (by linarith [hu.1]) (by linarith [hu.2])) ?_
        have h1 : (u + δ') * (1 - (u + δ')) - u * (1 - u) = δ' * (1 - 2 * u - δ') := by ring
        have h2 : 1 - 2 * u - δ' ≤ 0 := by linarith only [ha_ge, hu.1, hδ'_pos]
        have h3 : δ' * (1 - 2 * u - δ') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ'_pos.le h2
        linarith only [h1, h3])
  have htail : ∫ u in (b - δ')..b, g (s' * u) / (u * (1 - u)) ≤ 10 * M * δ := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : b - δ' ≤ b)
      (hint_g (b - δ') b (by linarith) (by linarith) le_rfl) intervalIntegrable_const
      (fun u hu => by
        have hgu := hbd (s' * u) (hs'u_mem u (by linarith [hu.1]) hu.2)
        have hden : (1 / 10 : ℝ) ≤ u * (1 - u) := by
          have hu_lo : (1 / 2 : ℝ) ≤ u := by linarith only [ha_ge, hab, hδab, hu.1]
          have hu_hi : (1 / 5 : ℝ) ≤ 1 - u := by linarith only [hb_le, hu.2]
          nlinarith only [hu_lo, hu_hi]
        calc g (s' * u) / (u * (1 - u))
            ≤ M / (1 / 10) := div_le_div₀ hM_nn hgu.2 (by norm_num) hden
          _ = 10 * M := by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hδ'_le : δ' ≤ δ := div_le_self hδ0.le (by linarith)
    have h1 : (b - (b - δ')) * (10 * M) = 10 * M * δ' := by ring
    have h2 : 10 * M * δ' ≤ 10 * M * δ := mul_le_mul_of_nonneg_left hδ'_le (by linarith)
    linarith only [hmono, h1, h2]
  have hsplit_base : (∫ t in a..b, g (s' * t) / (t * (1 - t))) =
      (∫ u in a..(b - δ'), g (s' * u) / (u * (1 - u))) +
      ∫ u in (b - δ')..b, g (s' * u) / (u * (1 - u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g a (b - δ') le_rfl (by linarith) (by linarith))
      (hint_g (b - δ') b (by linarith) (by linarith) le_rfl)).symm
  linarith

/-- Exact `ThetaTerm` identity when multiplying `d` by an odd prime `p ∤ N * d`. -/
lemma ThetaTerm_mul_prime_eq {N d p : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d)
    (hp : p.Prime) (hp2 : 2 < p) (hpnd : ¬ p ∣ N * d) (hdBar : 1 < dBar N (d * p)) :
    ThetaTerm N (d * p) =
      ThetaTerm N d / (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log (dBar N d))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hdp_eq : dBar N (d * p) = dBar N d / (p : ℝ) := by
    unfold dBar; rw [Nat.cast_mul, div_div]
  have hdBar_d_gt1 : 1 < dBar N d := by
    have : dBar N (d * p) < dBar N d := by
      rw [hdp_eq]; exact div_lt_self (by unfold dBar; exact div_pos (Qlevel_pos (by omega)) hd_pos) (by linarith)
    linarith
  have hlog_d_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_d_gt1
  have hlog_dp : Real.log (dBar N (d * p)) =
      Real.log (dBar N d) * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) := by
    rw [hdp_eq, Real.log_div (by linarith) hp_pos.ne']
    field_simp [hlog_d_pos.ne']
  have hlog_dp_pos : 0 < Real.log (dBar N (d * p)) := Real.log_pos hdBar
  have hfac_pos : 0 < 1 - Real.log (p : ℝ) / Real.log (dBar N d) := by
    rw [hlog_dp] at hlog_dp_pos
    exact pos_of_mul_pos_right hlog_dp_pos hlog_d_pos.le
  have hcop_dp : Nat.Coprime d p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hpnd (dvd_mul_of_dvd_right h N)).symm
  have htot : ((d * p).totient : ℝ) = (d.totient : ℝ) * ((p : ℝ) - 1) := by
    rw [Nat.totient_mul hcop_dp, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hsf : ChenCore.singularFactor N (d * p) =
      ChenCore.singularFactor N d * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    unfold ChenCore.singularFactor
    have hpf : (N * (d * p)).primeFactors.filter (2 < ·) =
        insert p ((N * d).primeFactors.filter (2 < ·)) := by
      rw [← mul_assoc, Nat.primeFactors_mul (Nat.mul_ne_zero (by omega) (by omega)) hp.ne_zero,
        hp.primeFactors, Finset.filter_union]
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (h | ⟨hq, _⟩)
        · exact Or.inr h
        · subst hq; exact Or.inl rfl
      · rintro (rfl | h)
        · exact Or.inr ⟨rfl, hp2⟩
        · exact Or.inl h
    have hp_not : p ∉ (N * d).primeFactors.filter (2 < ·) := by
      simp only [Finset.mem_filter, Nat.mem_primeFactors, not_and]
      intro h _; exact hpnd h.2.1
    rw [hpf, Finset.prod_insert hp_not]; ring
  unfold ThetaTerm
  rw [hsf, htot, hlog_dp]
  have hdtot_ne : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
  field_simp [hdtot_ne, hlog_d_pos.ne', hfac_pos.ne',
    show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]

/-- `ThetaTerm` upper bound when `p ∣ d` and `p^2 ≤ dBar N d`. -/
lemma ThetaTerm_mul_prime_dvd_le {N d p : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d)
    (hp : p.Prime) (hp2 : 2 < p) (hpd : p ∣ d) (hdBar : 1 < dBar N d)
    (hp_sq : (p : ℝ) ^ 2 ≤ dBar N d) :
    ThetaTerm N (d * p) ≤ (2 / ((p : ℝ) - 1)) * ThetaTerm N d := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hlog_d_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar
  have hdp_eq : dBar N (d * p) = dBar N d / (p : ℝ) := by
    unfold dBar; rw [Nat.cast_mul, div_div]
  have hlog_dp_ge : (1 / 2 : ℝ) * Real.log (dBar N d) ≤ Real.log (dBar N (d * p)) := by
    have hsq := Real.log_le_log (by positivity : 0 < (p : ℝ) ^ 2) hp_sq
    rw [Real.log_pow] at hsq
    rw [hdp_eq, Real.log_div (by linarith) hp_pos.ne']
    push_cast at hsq; linarith
  have hsf_eq : ChenCore.singularFactor N (d * p) = ChenCore.singularFactor N d := by
    unfold ChenCore.singularFactor
    congr 2
    have hpf : (N * (d * p)).primeFactors = (N * d).primeFactors := by
      rw [← mul_assoc, Nat.primeFactors_mul (Nat.mul_ne_zero (by omega) (by omega)) hp.ne_zero,
        hp.primeFactors]
      ext q; simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_primeFactors]
      constructor
      · rintro (h | hq)
        · exact h
        · subst hq; exact ⟨hp, dvd_mul_of_dvd_right hpd N, Nat.mul_ne_zero (by omega) (by omega)⟩
      · intro h; exact Or.inl h
    rw [hpf]
  have htot_ge : (d.totient : ℝ) * ((p : ℝ) - 1) ≤ ((d * p).totient : ℝ) := by
    have h1 := ExceptionalModuli.totient_mul_ge d p
    rw [Nat.totient_prime hp] at h1
    have h1R : ((d.totient * (p - 1) : ℕ) : ℝ) ≤ ((d * p).totient : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at h1R
    exact h1R
  have hdtot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  unfold ThetaTerm
  rw [hsf_eq]
  have hnum_nn : 0 ≤ 4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d :=
    mul_nonneg (mul_nonneg (by norm_num) (PrimeBV.li2_nonneg _)) (ChenCore.singularFactor_pos N d).le
  calc 4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d /
        (((d * p).totient : ℝ) * Real.log (dBar N (d * p)))
      ≤ 4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d /
        (((d.totient : ℝ) * ((p : ℝ) - 1)) * ((1 / 2 : ℝ) * Real.log (dBar N d))) :=
        div_le_div_of_nonneg_left hnum_nn
          (mul_pos (mul_pos hdtot_pos (by linarith)) (by positivity))
          (mul_le_mul htot_ge hlog_dp_ge (by positivity) (by positivity))
    _ = (2 / ((p : ℝ) - 1)) *
          (4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d /
            ((d.totient : ℝ) * Real.log (dBar N d))) := by
        field_simp [hdtot_pos.ne', hlog_d_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]

/-- Trivial divisor bound: `siftCount N m z ≤ N / m` for every `m ≥ 1`. -/
lemma siftCount_le_N_div {N m : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m) (z : ℝ) :
    siftCount N m z ≤ (N : ℝ) / (m : ℝ) := by
  unfold siftCount BuchstabSwitching.sieveCount
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : ((candSet N).filter (fun n => m ∣ n)).filter
        (fun n => ∀ p ∈ ChenCore.siftPrimes N m z, ¬ p ∣ n) ⊆
      (Finset.Icc 1 N).filter (fun n => m ∣ n) := fun n hn => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1)
    rcases Finset.mem_image.mp h1.1 with ⟨p, hp, rfl⟩
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.2⟩
  have hcard : ((Finset.Icc 1 N).filter (fun n => m ∣ n)).card ≤ N / m := by
    have hle := Finset.card_le_card_of_injOn (fun n => n / m)
      (s := (Finset.Icc 1 N).filter (fun n => m ∣ n)) (t := Finset.Icc 1 (N / m))
      (fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hI, hmn⟩
        rcases Finset.mem_Icc.mp hI with ⟨hn1, hnN⟩
        have hq1 : 1 ≤ n / m := by
          rcases hmn with ⟨q, rfl⟩
          rw [Nat.mul_div_cancel_left _ (by omega : 0 < m)]
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hn1
          omega
        exact Finset.mem_Icc.mpr ⟨hq1, Nat.div_le_div_right hnN⟩)
      (fun n₁ hn₁ n₂ hn₂ heq => by
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
        dsimp only at heq; rw [← h1, ← h2, heq])
    simpa [Nat.card_Icc] using hle
  have hc_le : ((((candSet N).filter (fun n => m ∣ n)).filter
        (fun n => ∀ p ∈ ChenCore.siftPrimes N m z, ¬ p ∣ n)).card : ℝ) ≤ ((N / m : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans hcard
  exact hc_le.trans Nat.cast_div_le

/-- Pointwise lower bound `N / (d * (log N)^2) ≤ ThetaTerm N d` for `d` in the support of `sigmaWeight`. -/
lemma ThetaTerm_ge_N_div {k N d : ℕ} (hN : 4 ≤ N) (spec : FactorSpec k N)
    (hd : d ∈ Finset.Icc 1 N) (hw : sigmaWeight N spec.Vs d ≠ 0) :
    (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ ThetaTerm N d := by
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hli_lb : (1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤ ChenCore.li2 (N : ℝ) := by
    rw [PrimeBV.li2_eq_integral hNge2]
    have hi : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) MeasureTheory.volume 2 (N : ℝ) :=
      (PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc hNge2
    have hmono : ∫ _u in (2 : ℝ)..(N : ℝ), (Real.log (N : ℝ))⁻¹ ≤
        ∫ u in (2 : ℝ)..(N : ℝ), (Real.log u)⁻¹ :=
      intervalIntegral.integral_mono_on hNge2 intervalIntegrable_const hi fun u hu =>
        inv_anti₀ (Real.log_pos (by linarith [hu.1])) (Real.log_le_log (by linarith [hu.1]) hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hmono
    have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact (div_le_div_of_nonneg_right (by linarith) hlogN.le).trans hmono
  have hsf : (1 / 2 : ℝ) ≤ ChenCore.singularFactor N d := ChenCore.singularFactor_ge_half N d
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  have htot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
  have hdBar_gt1 : 1 < dBar N d := by
    have hW : Wlevel k N ≤ dBar N d := dBar_ge_W hN2 spec hw
    have hW1 : 1 < Wlevel k N := by
      unfold Wlevel; exact Real.one_lt_rpow (by linarith) (pow_pos δ₀_pos _)
    exact lt_of_lt_of_le hW1 hW
  have hlog_dBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hlog_dBar_le : Real.log (dBar N d) ≤ Real.log (N : ℝ) := by
    refine Real.log_le_log (by linarith) ?_
    unfold dBar
    exact (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
  have hli_nn : 0 ≤ ChenCore.li2 (N : ℝ) := PrimeBV.li2_nonneg _
  have hsf_nn : 0 ≤ ChenCore.singularFactor N d := (ChenCore.singularFactor_pos N d).le
  unfold ThetaTerm
  calc (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)
      = (4 * ((1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ)) * (1 / 2 : ℝ)) /
          ((d : ℝ) * Real.log (N : ℝ)) := by field_simp [hdpos.ne', hlogN.ne']; ring
    _ ≤ (4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d) /
          ((d.totient : ℝ) * Real.log (dBar N d)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_left hli_lb (by norm_num)) hsf (by norm_num) (by positivity))
          (mul_pos htot_pos hlog_dBar_pos)
          (mul_le_mul htot_le hlog_dBar_le hlog_dBar_pos.le hdpos.le)

lemma log_Δgrid_le {N : ℕ} (hN : 2 ≤ N) :
    Real.log (Δgrid N) ≤ 1 / (Real.log (N : ℝ)) ^ 4 := by
  have h := Real.log_le_sub_one_of_pos (Δgrid_pos hN)
  unfold Δgrid at h ⊢; linarith

lemma Δgrid_pow_sub_one_le {N m : ℕ} (hN : 2 ≤ N)
    (hlog : 2 * (m : ℝ) ≤ (Real.log (N : ℝ)) ^ 4) :
    (Δgrid N) ^ m - 1 ≤ 2 * (m : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set y : ℝ := (m : ℝ) / (Real.log (N : ℝ)) ^ 4
  have hy_nn : 0 ≤ y := by dsimp [y]; positivity
  have hy_half : y ≤ 1 / 2 := by
    dsimp [y]; rw [div_le_iff₀ (by positivity)]; linarith
  have hΔ_le_exp : Δgrid N ≤ Real.exp (1 / (Real.log (N : ℝ)) ^ 4) := by
    unfold Δgrid; linarith [Real.add_one_le_exp (1 / (Real.log (N : ℝ)) ^ 4)]
  have hpow_le : (Δgrid N) ^ m ≤ Real.exp y := by
    calc (Δgrid N) ^ m
        ≤ (Real.exp (1 / (Real.log (N : ℝ)) ^ 4)) ^ m := pow_le_pow_left₀ (Δgrid_pos hN).le hΔ_le_exp m
      _ = Real.exp y := by rw [← Real.exp_nat_mul]; dsimp [y]; congr 1; ring
  have hexp_le : Real.exp y ≤ 1 + 2 * y := by
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h2 : Real.exp y ≤ (1 - y)⁻¹ := by
      rw [← inv_inv (Real.exp y), ← Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    have h3 : (1 - y)⁻¹ ≤ 1 + 2 * y := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    exact h2.trans h3
  dsimp [y] at hpow_le hexp_le
  rw [mul_div_assoc'] at hexp_le
  linarith

/-- Unfolding `Phi` after `FactorSpec.insertAlpha`. -/
lemma Phi_insertAlpha_unfold {k N : ℕ} (spec : FactorSpec k N) (α s_val : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) :
    Phi N (spec.insertAlpha α hN hα_W hα_sq).Vs s_val =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ primeBand N (α / Δgrid N) α,
          siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_val)) := by
  have hN1 : 1 ≤ N := by omega
  have hα1 : 1 ≤ α := (Wlevel_ge_one (k + 1) hN1).trans hα_W
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hprod_le : α * spec.Vs.prod ≤ (N : ℝ) := by
    have hα_sq' : α ≤ α ^ 2 := by nlinarith
    have h1 : α * spec.Vs.prod ≤ spec.Vs.prod * α ^ 2 := by
      rw [mul_comm α spec.Vs.prod]
      exact mul_le_mul_of_nonneg_left hα_sq' (List.prod_pos hVpos).le
    exact (h1.trans hα_sq).trans (Qlevel_le_self hN1)
  unfold Phi
  have hperm : ∑ d ∈ Finset.Icc 1 N,
        sigmaWeight N (spec.insertAlpha α hN hα_W hα_sq).Vs d * siftCount N d ((dBar N d) ^ (1 / s_val)) =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N (α :: spec.Vs) d * siftCount N d ((dBar N d) ^ (1 / s_val)) :=
    Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN hα_W hα_sq d]
  rw [hperm, sum_sigmaWeight_cons hN (by linarith) hVpos hprod_le, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by rw [mul_comm p d]

/-- Unfolding `Theta` after `FactorSpec.insertAlpha`. -/
lemma Theta_insertAlpha_unfold {k N : ℕ} (spec : FactorSpec k N) (α : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) :
    Theta N (spec.insertAlpha α hN hα_W hα_sq).Vs =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ primeBand N (α / Δgrid N) α, ThetaTerm N (d * p) := by
  have hN1 : 1 ≤ N := by omega
  have hα1 : 1 ≤ α := (Wlevel_ge_one (k + 1) hN1).trans hα_W
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hprod_le : α * spec.Vs.prod ≤ (N : ℝ) := by
    have hα_sq' : α ≤ α ^ 2 := by nlinarith
    have h1 : α * spec.Vs.prod ≤ spec.Vs.prod * α ^ 2 := by
      rw [mul_comm α spec.Vs.prod]
      exact mul_le_mul_of_nonneg_left hα_sq' (List.prod_pos hVpos).le
    exact (h1.trans hα_sq).trans (Qlevel_le_self hN1)
  rw [Theta_eq_sum_ThetaTerm]
  have hperm : ∑ d ∈ Finset.Icc 1 N,
        sigmaWeight N (spec.insertAlpha α hN hα_W hα_sq).Vs d * ThetaTerm N d =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N (α :: spec.Vs) d * ThetaTerm N d :=
    Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN hα_W hα_sq d]
  rw [hperm, sum_sigmaWeight_cons hN (by linarith) hVpos hprod_le, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by rw [mul_comm p d]

end Chen1978

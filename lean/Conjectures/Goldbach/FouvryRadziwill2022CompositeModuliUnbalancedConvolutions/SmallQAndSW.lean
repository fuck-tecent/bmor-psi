import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.SmallQAndSWHelpers

open Finset BigOperators

namespace FouvryRadziwillComp

/-! ### Section 1: Uniform Sup Bound on Admissible `β` -/

theorem beta_norm_le_log (N : ℝ) (β : ℕ → ℂ) (hN : 2 ≤ N) (hβ : IsAdmissibleBeta N β) :
    ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ Real.log (2 * N) := by
  intro n hn
  have hlog1 : (1 : ℝ) ≤ Real.log (2 * N) := one_le_log_of_four_le (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * N) := by linarith
  rcases hβ with ⟨N₁, N₂, _, _, _, hval⟩ | ⟨N₁, N₂, _, _, _, hval⟩
  · rw [hval n]
    split_ifs with hmem
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have hfl : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
        have hn_gt : ⌊N⌋₊ < n := (Finset.mem_Ioc.mp hn).1
        exact_mod_cast (show 0 < n by omega)
      have hn_le : (n : ℝ) ≤ 2 * N := by
        have h1 : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
        exact h1.trans (Nat.floor_le (by linarith))
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn_pos hn_le)
    · rw [norm_zero]
      exact hlog0
  · rw [hval n]
    split_ifs with hmem
    · simpa only [norm_one] using hlog1
    · rw [norm_zero]
      exact hlog0

/-! ### Section 2: Mean-Square Siegel-Walfisz Bound `calEStar_admissible_bound` -/

private lemma calEStar_range1_vonMangoldt :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N Q : ℝ) (β : ℕ → ℂ),
      2 ≤ N → 1 ≤ Q → IsIntervalVonMangoldt N β →
      ∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N),
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            ‖eStar β N δ δ' v‖ ^ 2 ≤
        C * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
  obtain ⟨C_vm, hC_vm, hvm⟩ := norm_eStar_vonMangoldt_le
  refine ⟨32 * C_vm ^ 2, by positivity, ?_⟩
  intro N Q β hN hQ hβ
  have hL1 : (1 : ℝ) ≤ Real.log (4 * Q * N) := one_le_log_of_four_le (by nlinarith)
  have hL_nn : 0 ≤ Real.log (4 * Q * N) := by linarith
  have hids := rpow_three_halves_identities hN
  have hL4_le_L9 : (Real.log (4 * Q * N)) ^ (4 : ℕ) ≤ (Real.log (4 * Q * N)) ^ (9 : ℕ) :=
    pow_le_pow_right₀ hL1 (by norm_num)
  have hinner_δ : ∀ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N),
      ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          ‖eStar β N δ δ' v‖ ^ 2 ≤
        32 * C_vm ^ 2 * Q * N * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by
    intro δ hδ_mem
    obtain ⟨hδI, _⟩ := Finset.mem_filter.mp hδ_mem
    have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp hδI).1
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
    have hterm_v : ∀ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
          (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          ‖eStar β N δ δ' v‖ ^ 2 ≤
          (δ : ℝ) * (16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ)) := by
      intro v hv_mem
      obtain ⟨hvI, _, hdv⟩ := Finset.mem_filter.mp hv_mem
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
      have hdvR : (δ : ℝ) * (v : ℝ) ≤ 2 * Q := by
        have h1 : ((δ * v : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hdv
        push_cast at h1
        exact h1.trans (Nat.floor_le (by linarith))
      have hlog_le : Real.log (4 * (δ : ℝ) * (v : ℝ) * N) ≤ 2 * Real.log (4 * Q * N) := by
        have harg : 4 * (δ : ℝ) * (v : ℝ) * N ≤ (4 * Q * N) ^ 2 := by
          have h1 : 4 * (δ : ℝ) * (v : ℝ) * N = 4 * ((δ : ℝ) * (v : ℝ)) * N := by ring
          have h2 : 4 * ((δ : ℝ) * (v : ℝ)) * N ≤ 8 * Q * N := by nlinarith
          have hQN : (2 : ℝ) ≤ Q * N := by nlinarith
          have h3 : 8 * (Q * N) ≤ (4 * (Q * N)) ^ 2 := by nlinarith
          linarith
        have h1 := Real.log_le_log (by positivity) harg
        rw [Real.log_pow] at h1
        simpa using h1
      have hlog_nn : 0 ≤ Real.log (4 * (δ : ℝ) * (v : ℝ) * N) := by
        refine Real.log_nonneg ?_
        have h1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ1
        have h2 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
        have h12 : (1 : ℝ) ≤ (δ : ℝ) * (v : ℝ) := by nlinarith
        have h3 : 4 * (δ : ℝ) * (v : ℝ) * N = 4 * ((δ : ℝ) * (v : ℝ)) * N := by ring
        nlinarith
      have hterm_δ' : ∀ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          ‖eStar β N δ δ' v‖ ^ 2 ≤ 16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by
        intro δ' hδ'_mem
        have hcop : Nat.Coprime δ' δ := (Finset.mem_filter.mp hδ'_mem).2
        have h1 := hvm N β δ δ' v hN hβ hδ1 hv1 hcop
        have h2 : ‖eStar β N δ δ' v‖ ≤
            4 * C_vm * Real.sqrt N * (Real.log (4 * Q * N)) ^ 2 := by
          calc
            ‖eStar β N δ δ' v‖
              ≤ C_vm * Real.sqrt N * (Real.log (4 * (δ : ℝ) * (v : ℝ) * N)) ^ 2 := h1
            _ ≤ C_vm * Real.sqrt N * (2 * Real.log (4 * Q * N)) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity)
            _ = 4 * C_vm * Real.sqrt N * (Real.log (4 * Q * N)) ^ 2 := by ring
        calc
          ‖eStar β N δ δ' v‖ ^ 2
            ≤ (4 * C_vm * Real.sqrt N * (Real.log (4 * Q * N)) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h2 2
          _ = 16 * C_vm ^ 2 * (Real.sqrt N) ^ 2 * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by ring
          _ = 16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by
              rw [Real.sq_sqrt (by linarith)]
      have hcard_le : (((Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ)).card : ℝ) ≤
          (δ : ℝ) := by
        rw [card_range_filter_coprime]
        exact_mod_cast Nat.totient_le δ
      calc
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ), ‖eStar β N δ δ' v‖ ^ 2
          ≤ ∑ _δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
              (16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ)) :=
            Finset.sum_le_sum hterm_δ'
        _ = (((Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ)).card : ℝ) *
              (16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (δ : ℝ) * (16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
    calc
      ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ), ‖eStar β N δ δ' v‖ ^ 2
        ≤ ∑ _v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
            ((δ : ℝ) * (16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ))) :=
          Finset.sum_le_sum hterm_v
      _ = (((Finset.Icc 1 ⌊2 * Q⌋₊).filter
              (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊)).card : ℝ) *
            ((δ : ℝ) * (16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Q / (δ : ℝ)) *
            ((δ : ℝ) * (16 * C_vm ^ 2 * N * (Real.log (4 * Q * N)) ^ (4 : ℕ))) :=
          mul_le_mul_of_nonneg_right (vset_card_le hQ hδ1) (by positivity)
      _ = 32 * C_vm ^ 2 * Q * N * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by
          field_simp [hδ_pos.ne']
          ring
  have hcard_δ : (((Finset.Icc 1 ⌊2 * Q⌋₊).filter
        (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N)).card : ℝ) ≤ Real.sqrt N := by
    have hsub : (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N) ⊆
        Finset.Icc 1 ⌊Real.sqrt N⌋₊ := by
      intro δ hδ_mem
      obtain ⟨hδI, hδsq⟩ := Finset.mem_filter.mp hδ_mem
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hδI).1,
        (Nat.le_floor_iff (Real.sqrt_nonneg N)).mpr hδsq⟩
    have hc : ((Finset.Icc 1 ⌊2 * Q⌋₊).filter
        (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N)).card ≤ ⌊Real.sqrt N⌋₊ := by
      calc
        _ ≤ (Finset.Icc 1 ⌊Real.sqrt N⌋₊).card := Finset.card_le_card hsub
        _ = ⌊Real.sqrt N⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (by exact_mod_cast hc : _ ≤ (⌊Real.sqrt N⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg N))
  calc
    ∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N),
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ), ‖eStar β N δ δ' v‖ ^ 2
      ≤ ∑ _δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N),
          (32 * C_vm ^ 2 * Q * N * (Real.log (4 * Q * N)) ^ (4 : ℕ)) :=
        Finset.sum_le_sum hinner_δ
    _ = (((Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N)).card : ℝ) *
          (32 * C_vm ^ 2 * Q * N * (Real.log (4 * Q * N)) ^ (4 : ℕ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt N * (32 * C_vm ^ 2 * Q * N * (Real.log (4 * Q * N)) ^ (4 : ℕ)) :=
        mul_le_mul_of_nonneg_right hcard_δ (by positivity)
    _ = 32 * C_vm ^ 2 * Q * (Real.sqrt N * N) * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by ring
    _ = 32 * C_vm ^ 2 * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by rw [hids.1]
    _ ≤ 32 * C_vm ^ 2 * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) :=
        mul_le_mul_of_nonneg_left hL4_le_L9 (by positivity)

private lemma calEStar_range1_one :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N Q : ℝ) (β : ℕ → ℂ),
      2 ≤ N → 1 ≤ Q → IsIntervalOne N β →
      ∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N),
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            ‖eStar β N δ δ' v‖ ^ 2 ≤
        C * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
  obtain ⟨C₂, hC₂, hsum2⟩ := FouvryRadziwill.sum_tau_pow_le 2
  obtain ⟨C₂', hC₂', hdiv2⟩ := FouvryRadziwill.sum_tau_pow_div_le 2
  refine ⟨4 * C₂ + 4 * C₂ * C₂', by positivity, ?_⟩
  intro N Q β hN hQ hβ
  have hL1 : (1 : ℝ) ≤ Real.log (4 * Q * N) := one_le_log_of_four_le (by nlinarith)
  have hL_nn : 0 ≤ Real.log (4 * Q * N) := by linarith
  have hids := rpow_three_halves_identities hN
  have hL4_le_L9 : (Real.log (4 * Q * N)) ^ (4 : ℕ) ≤ (Real.log (4 * Q * N)) ^ (9 : ℕ) :=
    pow_le_pow_right₀ hL1 (by norm_num)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt N := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [this]
    exact Real.sqrt_le_sqrt (by linarith)
  let D₁ := (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N)
  have hD₁_sub : D₁ ⊆ Finset.Icc 1 ⌊Real.sqrt N⌋₊ := by
    intro δ hδ_mem
    obtain ⟨hδI, hδsq⟩ := Finset.mem_filter.mp hδ_mem
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hδI).1,
      (Nat.le_floor_iff (Real.sqrt_nonneg N)).mpr hδsq⟩
  have hinner_δ : ∀ δ ∈ D₁,
      ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          ‖eStar β N δ δ' v‖ ^ 2 ≤
        4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) +
        4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) *
          (FouvryRadziwill.tau δ ^ 2 / (δ : ℝ)) := by
    intro δ hδ_mem
    obtain ⟨hδI, _⟩ := Finset.mem_filter.mp hδ_mem
    have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp hδI).1
    have hδ_le_2Q : (δ : ℝ) ≤ 2 * Q :=
      (by exact_mod_cast (Finset.mem_Icc.mp hδI).2 : (δ : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
    have htot_ge1 : (1 : ℝ) ≤ (Nat.totient δ : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have htot_nn : (0 : ℝ) ≤ (Nat.totient δ : ℝ) := by linarith
    have htot_le : (Nat.totient δ : ℝ) ≤ (δ : ℝ) := by exact_mod_cast Nat.totient_le δ
    have h2Q_div_ge1 : 1 ≤ 2 * Q / (δ : ℝ) := (one_le_div hδ_pos).mpr hδ_le_2Q
    have hterm_v : ∀ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
          (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          ‖eStar β N δ δ' v‖ ^ 2 ≤
          (2 * (δ : ℝ) + 2 * FouvryRadziwill.tau δ ^ 2) * FouvryRadziwill.tau v ^ 2 := by
      intro v hv_mem
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv_mem).1).1
      have hterm_δ' : ∀ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          ‖eStar β N δ δ' v‖ ^ 2 ≤
            2 * FouvryRadziwill.tau v ^ 2 +
            2 * (FouvryRadziwill.tau δ ^ 2 * FouvryRadziwill.tau v ^ 2) /
              (Nat.totient δ : ℝ) ^ 2 := by
        intro δ' hδ'_mem
        have hcop : Nat.Coprime δ' δ := (Finset.mem_filter.mp hδ'_mem).2
        have h1 := norm_eStar_one_le hN hβ hδ1 hv1 hcop
        have hmul : FouvryRadziwill.tau (δ * v) ≤
            FouvryRadziwill.tau δ * FouvryRadziwill.tau v :=
          FouvryRadziwill.tau_mul_le δ v hδ1 hv1
        have h2 : ‖eStar β N δ δ' v‖ ≤
            FouvryRadziwill.tau v +
            FouvryRadziwill.tau δ * FouvryRadziwill.tau v / (Nat.totient δ : ℝ) :=
          h1.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right hmul htot_nn))
        have hsq : ‖eStar β N δ δ' v‖ ^ 2 ≤
            (FouvryRadziwill.tau v +
              FouvryRadziwill.tau δ * FouvryRadziwill.tau v / (Nat.totient δ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        have hab : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
          nlinarith [sq_nonneg (x - y)]
        calc
          ‖eStar β N δ δ' v‖ ^ 2
            ≤ 2 * FouvryRadziwill.tau v ^ 2 +
              2 * (FouvryRadziwill.tau δ * FouvryRadziwill.tau v / (Nat.totient δ : ℝ)) ^ 2 :=
              hsq.trans (hab _ _)
          _ = 2 * FouvryRadziwill.tau v ^ 2 +
              2 * (FouvryRadziwill.tau δ ^ 2 * FouvryRadziwill.tau v ^ 2) /
                (Nat.totient δ : ℝ) ^ 2 := by ring
      calc
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ), ‖eStar β N δ δ' v‖ ^ 2
          ≤ ∑ _δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
              (2 * FouvryRadziwill.tau v ^ 2 +
               2 * (FouvryRadziwill.tau δ ^ 2 * FouvryRadziwill.tau v ^ 2) /
                 (Nat.totient δ : ℝ) ^ 2) := Finset.sum_le_sum hterm_δ'
        _ = (Nat.totient δ : ℝ) *
              (2 * FouvryRadziwill.tau v ^ 2 +
               2 * (FouvryRadziwill.tau δ ^ 2 * FouvryRadziwill.tau v ^ 2) /
                 (Nat.totient δ : ℝ) ^ 2) := by
            rw [Finset.sum_const, card_range_filter_coprime, nsmul_eq_mul]
        _ = 2 * (Nat.totient δ : ℝ) * FouvryRadziwill.tau v ^ 2 +
              2 * (FouvryRadziwill.tau δ ^ 2 * FouvryRadziwill.tau v ^ 2) /
                (Nat.totient δ : ℝ) := by
            have hne : (Nat.totient δ : ℝ) ≠ 0 := by linarith
            field_simp [hne]
        _ ≤ 2 * (δ : ℝ) * FouvryRadziwill.tau v ^ 2 +
              2 * (FouvryRadziwill.tau δ ^ 2 * FouvryRadziwill.tau v ^ 2) / 1 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htot_le (by norm_num)) (sq_nonneg _)
            · exact div_le_div_of_nonneg_left (by positivity) zero_lt_one htot_ge1
        _ = (2 * (δ : ℝ) + 2 * FouvryRadziwill.tau δ ^ 2) * FouvryRadziwill.tau v ^ 2 := by ring
    have hv_sum : ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
          (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
        FouvryRadziwill.tau v ^ 2 ≤
        C₂ * (2 * Q / (δ : ℝ)) * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by
      have hlog_v : Real.log (2 * (2 * Q / (δ : ℝ))) ≤ Real.log (4 * Q * N) := by
        refine Real.log_le_log (by positivity) ?_
        have h1 : 2 * Q / (δ : ℝ) ≤ 2 * Q := div_le_self (by linarith) (by exact_mod_cast hδ1)
        nlinarith
      have hlog_v_nn : 0 ≤ Real.log (2 * (2 * Q / (δ : ℝ))) := Real.log_nonneg (by linarith)
      calc
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
            FouvryRadziwill.tau v ^ 2
          ≤ ∑ v ∈ Finset.Icc 1 ⌊2 * Q / (δ : ℝ)⌋₊, FouvryRadziwill.tau v ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (vset_subset_Icc_div hQ hδ1)
              fun _ _ _ => sq_nonneg _
        _ ≤ C₂ * (2 * Q / (δ : ℝ)) * (Real.log (2 * (2 * Q / (δ : ℝ)))) ^ (2 ^ 2) :=
            hsum2 (2 * Q / (δ : ℝ)) h2Q_div_ge1
        _ ≤ C₂ * (2 * Q / (δ : ℝ)) * (Real.log (4 * Q * N)) ^ (4 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_v_nn hlog_v 4) (by positivity)
    calc
      ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ), ‖eStar β N δ δ' v‖ ^ 2
        ≤ ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
            ((2 * (δ : ℝ) + 2 * FouvryRadziwill.tau δ ^ 2) * FouvryRadziwill.tau v ^ 2) :=
          Finset.sum_le_sum hterm_v
      _ = (2 * (δ : ℝ) + 2 * FouvryRadziwill.tau δ ^ 2) *
            ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
              FouvryRadziwill.tau v ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (2 * (δ : ℝ) + 2 * FouvryRadziwill.tau δ ^ 2) *
            (C₂ * (2 * Q / (δ : ℝ)) * (Real.log (4 * Q * N)) ^ (4 : ℕ)) :=
          mul_le_mul_of_nonneg_left hv_sum (by positivity)
      _ = 4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) +
          4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) *
            (FouvryRadziwill.tau δ ^ 2 / (δ : ℝ)) := by
          field_simp [hδ_pos.ne']
          ring
  have hcard_D₁ : (D₁.card : ℝ) ≤ Real.sqrt N := by
    have hc : D₁.card ≤ ⌊Real.sqrt N⌋₊ := by
      calc
        D₁.card ≤ (Finset.Icc 1 ⌊Real.sqrt N⌋₊).card := Finset.card_le_card hD₁_sub
        _ = ⌊Real.sqrt N⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (by exact_mod_cast hc : _ ≤ (⌊Real.sqrt N⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg N))
  have hsum_tau2_div : ∑ δ ∈ D₁, FouvryRadziwill.tau δ ^ 2 / (δ : ℝ) ≤
      C₂' * (Real.log (4 * Q * N)) ^ (5 : ℕ) := by
    have hlog_sq : Real.log (2 * Real.sqrt N) ≤ Real.log (4 * Q * N) := by
      refine Real.log_le_log (by positivity) ?_
      have hsq_le : Real.sqrt N ≤ N := by
        calc
          Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = N := Real.sqrt_sq (by linarith)
      nlinarith
    have hlog_sq_nn : 0 ≤ Real.log (2 * Real.sqrt N) := Real.log_nonneg (by linarith)
    calc
      ∑ δ ∈ D₁, FouvryRadziwill.tau δ ^ 2 / (δ : ℝ)
        ≤ ∑ δ ∈ Finset.Icc 1 ⌊Real.sqrt N⌋₊, FouvryRadziwill.tau δ ^ 2 / (δ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hD₁_sub fun _ _ _ => by positivity
      _ ≤ C₂' * (Real.log (2 * Real.sqrt N)) ^ (2 ^ 2 + 1) := hdiv2 (Real.sqrt N) hsqrt_ge1
      _ ≤ C₂' * (Real.log (4 * Q * N)) ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_sq_nn hlog_sq 5) hC₂'.le
  have hpart1 : ∑ _δ ∈ D₁, (4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ)) ≤
      4 * C₂ * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (D₁.card : ℝ) * (4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ))
        ≤ Real.sqrt N * (4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ)) :=
          mul_le_mul_of_nonneg_right hcard_D₁ (by positivity)
      _ ≤ N ^ ((3 : ℝ) / 2) * (4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ)) :=
          mul_le_mul_of_nonneg_right hids.2.2.2.1 (by positivity)
      _ = 4 * C₂ * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by ring
      _ ≤ 4 * C₂ * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) :=
          mul_le_mul_of_nonneg_left hL4_le_L9 (by positivity)
  have hpart2 : ∑ δ ∈ D₁,
        (4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) *
          (FouvryRadziwill.tau δ ^ 2 / (δ : ℝ))) ≤
      4 * C₂ * C₂' * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
    rw [← Finset.mul_sum]
    calc
      4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) *
          ∑ δ ∈ D₁, FouvryRadziwill.tau δ ^ 2 / (δ : ℝ)
        ≤ 4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) *
            (C₂' * (Real.log (4 * Q * N)) ^ (5 : ℕ)) :=
          mul_le_mul_of_nonneg_left hsum_tau2_div (by positivity)
      _ = 4 * C₂ * C₂' * Q * 1 *
            ((Real.log (4 * Q * N)) ^ (4 : ℕ) * (Real.log (4 * Q * N)) ^ (5 : ℕ)) := by ring
      _ = 4 * C₂ * C₂' * Q * 1 * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by rw [← pow_add]
      _ ≤ 4 * C₂ * C₂' * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
          gcongr
          exact hids.2.2.1
  calc
    ∑ δ ∈ D₁,
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ), ‖eStar β N δ δ' v‖ ^ 2
      ≤ ∑ δ ∈ D₁,
          (4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) +
           4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) *
             (FouvryRadziwill.tau δ ^ 2 / (δ : ℝ))) := Finset.sum_le_sum hinner_δ
    _ = (∑ _δ ∈ D₁, (4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ))) +
        (∑ δ ∈ D₁, (4 * C₂ * Q * (Real.log (4 * Q * N)) ^ (4 : ℕ) *
          (FouvryRadziwill.tau δ ^ 2 / (δ : ℝ)))) := Finset.sum_add_distrib
    _ ≤ 4 * C₂ * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) +
        4 * C₂ * C₂' * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
        exact add_le_add hpart1 hpart2
    _ = (4 * C₂ + 4 * C₂ * C₂') * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
        ring

private noncomputable def apTerm (β : ℕ → ℂ) (N : ℝ) (δ δ' v : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v), β n

private lemma calEStar_large_delta_split {N Q : ℝ} {β : ℕ → ℂ} {δ : ℕ}
    (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hδ : 1 ≤ δ)
    (hβ_sup : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ Real.log (2 * N)) :
    ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        ‖eStar β N δ δ' v‖ ^ 2 ≤
    (∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        2 * ‖apTerm β N δ δ' v‖ ^ 2) +
    16 * Q * N ^ 2 * (Real.log (2 * N)) ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) := by
  set L := Real.log (2 * N)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hIoc_card : ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) ≤ 2 * N :=
    FouvryRadziwill.dyadic2_card_le (by linarith)
  have htot_pos : (0 : ℝ) < (Nat.totient δ : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  let T₂ : ℕ → ℂ := fun v =>
    ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => Nat.Coprime n (δ * v)), β n
  have hT₂_norm : ∀ v, ‖T₂ v‖ ≤ 2 * N * L := fun v => by
    calc
      ‖T₂ v‖ ≤ ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => Nat.Coprime n (δ * v)),
          ‖β n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => Nat.Coprime n (δ * v)), L :=
          Finset.sum_le_sum fun n hn => hβ_sup n (Finset.mem_filter.mp hn).1
      _ = (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => Nat.Coprime n (δ * v))).card : ℝ) * L := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hL_nn
      _ ≤ 2 * N * L := mul_le_mul_of_nonneg_right hIoc_card hL_nn
  have hstep1 : ∀ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
        (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        ‖eStar β N δ δ' v‖ ^ 2 ≤
      (∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        2 * ‖apTerm β N δ δ' v‖ ^ 2) +
      8 * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / (δ : ℝ)) := by
    intro v _
    have hterm : ∀ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        ‖eStar β N δ δ' v‖ ^ 2 ≤
          2 * ‖apTerm β N δ δ' v‖ ^ 2 + 2 * (1 / (Nat.totient δ : ℝ)) ^ 2 * (2 * N * L) ^ 2 := by
      intro δ' _
      have h1 : ‖eStar β N δ δ' v‖ ^ 2 ≤
          2 * ‖apTerm β N δ δ' v‖ ^ 2 +
          2 * ‖(((1 / (Nat.totient δ : ℝ)) : ℝ) : ℂ) * T₂ v‖ ^ 2 := by
        unfold eStar apTerm
        exact norm_sub_sq_le _ _
      have h2 : ‖(((1 / (Nat.totient δ : ℝ)) : ℝ) : ℂ) * T₂ v‖ ≤
          (1 / (Nat.totient δ : ℝ)) * (2 * N * L) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr htot_pos)]
        exact mul_le_mul_of_nonneg_left (hT₂_norm v) (by positivity)
      have h3 : ‖(((1 / (Nat.totient δ : ℝ)) : ℝ) : ℂ) * T₂ v‖ ^ 2 ≤
          (1 / (Nat.totient δ : ℝ)) ^ 2 * (2 * N * L) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    calc
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ), ‖eStar β N δ δ' v‖ ^ 2
        ≤ ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            (2 * ‖apTerm β N δ δ' v‖ ^ 2 + 2 * (1 / (Nat.totient δ : ℝ)) ^ 2 * (2 * N * L) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) +
          (Nat.totient δ : ℝ) * (2 * (1 / (Nat.totient δ : ℝ)) ^ 2 * (2 * N * L) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, card_range_filter_coprime, nsmul_eq_mul]
      _ = (∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) +
          8 * N ^ 2 * L ^ 2 * (1 / (Nat.totient δ : ℝ)) := by
          congr 1
          field_simp [htot_pos.ne']
          ring
      _ ≤ (∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) +
          8 * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / (δ : ℝ)) := by
          exact add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_left (div_totient_le_tau_div hδ) (by positivity))
  have htau_nn : 0 ≤ FouvryRadziwill.tau δ := FouvryRadziwill.tau_nonneg δ
  calc
    ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ), ‖eStar β N δ δ' v‖ ^ 2
      ≤ ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ((∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
              2 * ‖apTerm β N δ δ' v‖ ^ 2) +
            8 * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / (δ : ℝ))) :=
        Finset.sum_le_sum hstep1
    _ = (∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) +
        (((Finset.Icc 1 ⌊2 * Q⌋₊).filter
            (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊)).card : ℝ) *
          (8 * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / (δ : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) +
        (2 * Q / (δ : ℝ)) * (8 * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / (δ : ℝ))) := by
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_right (vset_card_le hQ hδ) (by positivity))
    _ = (∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) +
        16 * Q * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) := by
        congr 1
        ring

private lemma calEStar_range2_T1_delta {N Q : ℝ} {β : ℕ → ℂ} {δ : ℕ}
    (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hδ : 1 ≤ δ) (hδ_le : (δ : ℝ) ≤ 2 * N)
    (hβ_sup : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ Real.log (2 * N)) :
    ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        2 * ‖apTerm β N δ δ' v‖ ^ 2 ≤
      64 * Q * N ^ 2 * (Real.log (2 * N)) ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) := by
  set L := Real.log (2 * N)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hfl_le : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
  have hT₁_b : ∀ v δ', ‖apTerm β N δ δ' v‖ ≤ (4 * N / (δ : ℝ)) * L := by
    intro v δ'
    have hsub : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
          (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v) ⊆
        (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => n % δ = δ' % δ) := by
      intro n hn
      obtain ⟨hnI, hm, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hnI, hm⟩
    have hcard_b : (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
          (fun n => n % δ = δ' % δ)).card : ℝ) ≤ 4 * N / (δ : ℝ) := by
      have hc1 := card_Ioc_mod_le hfl_le hδ (b := δ')
      have hdiff_le : (⌊2 * N⌋₊ : ℝ) - (⌊N⌋₊ : ℝ) ≤ 2 * N := by
        have h1 := Nat.floor_le (show 0 ≤ 2 * N by linarith)
        have h2 : (0 : ℝ) ≤ (⌊N⌋₊ : ℝ) := Nat.cast_nonneg _
        linarith
      have hone_le : (1 : ℝ) ≤ 2 * N / (δ : ℝ) := (one_le_div hδ_pos).mpr hδ_le
      calc
        (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n => n % δ = δ' % δ)).card : ℝ)
          ≤ ((⌊2 * N⌋₊ : ℝ) - (⌊N⌋₊ : ℝ)) / (δ : ℝ) + 1 := hc1
        _ ≤ 2 * N / (δ : ℝ) + 2 * N / (δ : ℝ) := by
            exact add_le_add (div_le_div_of_nonneg_right hdiff_le hδ_pos.le) hone_le
        _ = 4 * N / (δ : ℝ) := by ring
    calc
      ‖apTerm β N δ δ' v‖
        ≤ ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v), ‖β n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v), L :=
          Finset.sum_le_sum fun n hn => hβ_sup n (Finset.mem_filter.mp hn).1
      _ = (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v)).card : ℝ) * L := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n => n % δ = δ' % δ)).card : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hL_nn
      _ ≤ (4 * N / (δ : ℝ)) * L := mul_le_mul_of_nonneg_right hcard_b hL_nn
  have hsum_δ' : ∀ v, ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
      2 * ‖apTerm β N δ δ' v‖ ^ 2 ≤ 32 * N ^ 2 * L ^ 2 / (δ : ℝ) := by
    intro v
    have htot_le : (Nat.totient δ : ℝ) ≤ (δ : ℝ) := by exact_mod_cast Nat.totient_le δ
    calc
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          2 * ‖apTerm β N δ δ' v‖ ^ 2
        ≤ ∑ _δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            (2 * ((4 * N / (δ : ℝ)) * L) ^ 2) :=
          Finset.sum_le_sum fun δ' _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hT₁_b v δ') 2)
              (by norm_num)
      _ = (Nat.totient δ : ℝ) * (2 * ((4 * N / (δ : ℝ)) * L) ^ 2) := by
          rw [Finset.sum_const, card_range_filter_coprime, nsmul_eq_mul]
      _ ≤ (δ : ℝ) * (2 * ((4 * N / (δ : ℝ)) * L) ^ 2) :=
          mul_le_mul_of_nonneg_right htot_le (by positivity)
      _ = 32 * N ^ 2 * L ^ 2 / (δ : ℝ) := by
          field_simp [hδ_pos.ne']
          ring
  have htau1 : (1 : ℝ) ≤ FouvryRadziwill.tau δ := FouvryRadziwill.tau_pos hδ
  calc
    ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          2 * ‖apTerm β N δ δ' v‖ ^ 2
      ≤ ∑ _v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          (32 * N ^ 2 * L ^ 2 / (δ : ℝ)) := Finset.sum_le_sum fun v _ => hsum_δ' v
    _ = (((Finset.Icc 1 ⌊2 * Q⌋₊).filter
            (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊)).card : ℝ) *
          (32 * N ^ 2 * L ^ 2 / (δ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q / (δ : ℝ)) * (32 * N ^ 2 * L ^ 2 / (δ : ℝ)) :=
        mul_le_mul_of_nonneg_right (vset_card_le hQ hδ) (by positivity)
    _ = 64 * Q * N ^ 2 * L ^ 2 * (1 / ((δ : ℝ) ^ 2)) := by ring
    _ ≤ 64 * Q * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) := by gcongr

private lemma calEStar_range3_T1_delta {N Q : ℝ} {β : ℕ → ℂ} {δ : ℕ}
    (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hδ : 1 ≤ δ) (hδ_gt : 2 * N < (δ : ℝ))
    (hβ_sup : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ Real.log (2 * N)) :
    ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        2 * ‖apTerm β N δ δ' v‖ ^ 2 ≤
      8 * Q * N * (Real.log (2 * N)) ^ 2 * (1 / (δ : ℝ)) := by
  set L := Real.log (2 * N)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hIoc_card : ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) ≤ 2 * N :=
    FouvryRadziwill.dyadic2_card_le (by linarith)
  have hsum_δ' : ∀ v,
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        2 * ‖apTerm β N δ δ' v‖ ^ 2 ≤ 4 * N * L ^ 2 := by
    intro v
    have hterm_pt : ∀ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        2 * ‖apTerm β N δ δ' v‖ ^ 2 ≤
          if δ' ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ then 2 * L ^ 2 else 0 := by
      intro δ' hδ'_mem
      have hδ'_lt : δ' < δ := Finset.mem_range.mp (Finset.mem_filter.mp hδ'_mem).1
      have hfilt_eq : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n => n % δ = δ' % δ ∧ Nat.Coprime n v) =
          if δ' ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧ Nat.Coprime δ' v then {δ'} else ∅ := by
        ext n
        split_ifs with hc
        · simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hnI, hmod, _⟩
            have hn_lt : n < δ := by
              have h1 : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by
                exact_mod_cast (Finset.mem_Ioc.mp hnI).2
              have h2 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
              exact_mod_cast (show (n : ℝ) < (δ : ℝ) by linarith)
            rw [Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hδ'_lt] at hmod
            exact hmod
          · rintro rfl
            exact ⟨hc.1, rfl, hc.2⟩
        · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hnI, hmod, hcop⟩
          have hn_lt : n < δ := by
            have h1 : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by
              exact_mod_cast (Finset.mem_Ioc.mp hnI).2
            have h2 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
            exact_mod_cast (show (n : ℝ) < (δ : ℝ) by linarith)
          rw [Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hδ'_lt] at hmod
          subst hmod
          exact hc ⟨hnI, hcop⟩
      unfold apTerm
      rw [hfilt_eq]
      split_ifs with h1 h2
      · rw [Finset.sum_singleton]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hβ_sup δ' h1.1) 2) (by norm_num)
      · exact absurd h1.1 h2
      · rw [Finset.sum_empty, norm_zero]
        have hz : (2 : ℝ) * (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [hz]
        positivity
      · rw [Finset.sum_empty, norm_zero]
        norm_num
    have hsub_rng : ((Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ)).filter
          (fun δ' => δ' ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) ⊆ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ := by
      intro δ' h
      exact (Finset.mem_filter.mp h).2
    calc
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          2 * ‖apTerm β N δ δ' v‖ ^ 2
        ≤ ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            (if δ' ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ then 2 * L ^ 2 else 0) :=
          Finset.sum_le_sum hterm_pt
      _ = ∑ _δ' ∈ ((Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ)).filter
            (fun δ' => δ' ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊), (2 * L ^ 2) :=
          (Finset.sum_filter _ _).symm
      _ ≤ ∑ _δ' ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, (2 * L ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by positivity
      _ = ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) * (2 * L ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * N) * (2 * L ^ 2) := mul_le_mul_of_nonneg_right hIoc_card (by positivity)
      _ = 4 * N * L ^ 2 := by ring
  calc
    ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
        ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
          2 * ‖apTerm β N δ δ' v‖ ^ 2
      ≤ ∑ _v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          (4 * N * L ^ 2) := Finset.sum_le_sum fun v _ => hsum_δ' v
    _ = (((Finset.Icc 1 ⌊2 * Q⌋₊).filter
            (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊)).card : ℝ) *
          (4 * N * L ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q / (δ : ℝ)) * (4 * N * L ^ 2) :=
        mul_le_mul_of_nonneg_right (vset_card_le hQ hδ) (by positivity)
    _ = 8 * Q * N * L ^ 2 * (1 / (δ : ℝ)) := by ring

private lemma calEStar_large_delta :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N Q : ℝ) (β : ℕ → ℂ),
      2 ≤ N → 1 ≤ Q → IsAdmissibleBeta N β →
      ∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => Real.sqrt N < (δ : ℝ)),
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            ‖eStar β N δ δ' v‖ ^ 2 ≤
        C * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
  obtain ⟨C_t, hC_t, htail⟩ := FouvryRadziwill.sum_tau_pow_div_sq_tail 1
  obtain ⟨C_0, hC_0, hdiv0⟩ := FouvryRadziwill.sum_tau_pow_div_le 0
  refine ⟨80 * C_t + 8 * C_0, by positivity, ?_⟩
  intro N Q β hN hQ hβ
  set L := Real.log (2 * N)
  have hL_le : L ≤ Real.log (4 * Q * N) := Real.log_le_log (by linarith) (by nlinarith)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLQN1 : (1 : ℝ) ≤ Real.log (4 * Q * N) := one_le_log_of_four_le (by nlinarith)
  have hLQN_nn : 0 ≤ Real.log (4 * Q * N) := by linarith
  have hids := rpow_three_halves_identities hN
  have hβ_sup : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ L := beta_norm_le_log N β hN hβ
  let D_hi := (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => Real.sqrt N < (δ : ℝ))
  let D₂ := D_hi.filter (fun δ : ℕ => (δ : ℝ) ≤ 2 * N)
  let D₃ := D_hi.filter (fun δ : ℕ => ¬ ((δ : ℝ) ≤ 2 * N))
  have hL2 : L ^ 2 ≤ (Real.log (4 * Q * N)) ^ 2 := pow_le_pow_left₀ hL_nn hL_le 2
  have hL5_le_L9 : (Real.log (4 * Q * N)) ^ (5 : ℕ) ≤ (Real.log (4 * Q * N)) ^ (9 : ℕ) :=
    pow_le_pow_right₀ hLQN1 (by norm_num)
  have hL4_le_L9 : (Real.log (4 * Q * N)) ^ (4 : ℕ) ≤ (Real.log (4 * Q * N)) ^ (9 : ℕ) :=
    pow_le_pow_right₀ hLQN1 (by norm_num)
  have htail_sq : Q * N ^ 2 * L ^ 2 *
        (∑ δ ∈ D_hi, FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) ≤
      C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
    calc
      Q * N ^ 2 * L ^ 2 * ∑ δ ∈ D_hi, FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)
        ≤ Q * N ^ 2 * L ^ 2 * (C_t * (Real.log (4 * Q * N)) ^ (3 : ℕ) / Real.sqrt N) :=
          mul_le_mul_of_nonneg_left (sum_tau_div_sq_tail_sqrt hN hQ hC_t htail) (by positivity)
      _ = C_t * Q * (N ^ 2 / Real.sqrt N) * (L ^ 2 * (Real.log (4 * Q * N)) ^ (3 : ℕ)) := by ring
      _ = C_t * Q * N ^ ((3 : ℝ) / 2) * (L ^ 2 * (Real.log (4 * Q * N)) ^ (3 : ℕ)) := by
          rw [hids.2.1]
      _ ≤ C_t * Q * N ^ ((3 : ℝ) / 2) *
            ((Real.log (4 * Q * N)) ^ 2 * (Real.log (4 * Q * N)) ^ (3 : ℕ)) := by gcongr
      _ = C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (5 : ℕ) := by rw [← pow_add]
      _ ≤ C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) :=
          mul_le_mul_of_nonneg_left hL5_le_L9 (by positivity)
  have hT₂_sum : ∑ δ ∈ D_hi,
        16 * Q * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) ≤
      16 * C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left htail_sq (show (0 : ℝ) ≤ 16 by norm_num)
    linarith
  have hT₁_D₂ : ∑ δ ∈ D₂,
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2 ≤
      64 * C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
    calc
      ∑ δ ∈ D₂,
          ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
            ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
              2 * ‖apTerm β N δ δ' v‖ ^ 2
        ≤ ∑ δ ∈ D₂, 64 * Q * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun δ hδ => ?_
          obtain ⟨hδ_hi, hδ_le⟩ := Finset.mem_filter.mp hδ
          have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ_hi).1).1
          exact calEStar_range2_T1_delta hN hQ hδ1 hδ_le hβ_sup
      _ ≤ ∑ δ ∈ D_hi, 64 * Q * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            have := FouvryRadziwill.tau_nonneg ‹_›
            positivity
      _ = 64 * (Q * N ^ 2 * L ^ 2 * ∑ δ ∈ D_hi, FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 64 * (C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ)) :=
          mul_le_mul_of_nonneg_left htail_sq (by norm_num)
      _ = 64 * C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by ring
  have hT₁_D₃ : ∑ δ ∈ D₃,
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2 ≤
      8 * C_0 * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
    have hD₃_sub : D₃ ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hharm : ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ) ≤
        C_0 * (Real.log (4 * Q * N)) ^ (2 : ℕ) := by
      have h1 := hdiv0 (2 * Q) (by linarith)
      have hlog_le : Real.log (2 * (2 * Q)) ≤ Real.log (4 * Q * N) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlog_nn : 0 ≤ Real.log (2 * (2 * Q)) := Real.log_nonneg (by linarith)
      calc
        ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ)
          = ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, FouvryRadziwill.tau δ ^ 0 / (δ : ℝ) :=
            Finset.sum_congr rfl fun δ _ => by rw [pow_zero]
        _ ≤ C_0 * (Real.log (2 * (2 * Q))) ^ (2 ^ 0 + 1) := h1
        _ ≤ C_0 * (Real.log (4 * Q * N)) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) hC_0.le
    calc
      ∑ δ ∈ D₃,
          ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
            ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
              2 * ‖apTerm β N δ δ' v‖ ^ 2
        ≤ ∑ δ ∈ D₃, 8 * Q * N * L ^ 2 * (1 / (δ : ℝ)) := by
          refine Finset.sum_le_sum fun δ hδ => ?_
          obtain ⟨hδ_hi, hδ_not⟩ := Finset.mem_filter.mp hδ
          have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ_hi).1).1
          exact calEStar_range3_T1_delta hN hQ hδ1 (lt_of_not_ge hδ_not) hβ_sup
      _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, 8 * Q * N * L ^ 2 * (1 / (δ : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hD₃_sub fun _ _ _ => by positivity
      _ = 8 * Q * N * L ^ 2 * ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 8 * Q * N * L ^ 2 * (C_0 * (Real.log (4 * Q * N)) ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 8 * C_0 * Q * N * (L ^ 2 * (Real.log (4 * Q * N)) ^ (2 : ℕ)) := by ring
      _ ≤ 8 * C_0 * Q * N ^ ((3 : ℝ) / 2) *
            ((Real.log (4 * Q * N)) ^ 2 * (Real.log (4 * Q * N)) ^ (2 : ℕ)) := by
          gcongr
          exact hids.2.2.2.2
      _ = 8 * C_0 * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (4 : ℕ) := by rw [← pow_add]
      _ ≤ 8 * C_0 * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) :=
          mul_le_mul_of_nonneg_left hL4_le_L9 (by positivity)
  have hT₁_split :
      (∑ δ ∈ D_hi,
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) =
      (∑ δ ∈ D₂,
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) +
      (∑ δ ∈ D₃,
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            2 * ‖apTerm β N δ δ' v‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not D_hi (fun δ : ℕ => (δ : ℝ) ≤ 2 * N) _).symm
  calc
    ∑ δ ∈ D_hi,
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            ‖eStar β N δ δ' v‖ ^ 2
      ≤ ∑ δ ∈ D_hi,
          ((∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
              ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
                2 * ‖apTerm β N δ δ' v‖ ^ 2) +
            16 * Q * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun δ hδ => ?_
          have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ).1).1
          exact calEStar_large_delta_split hN hQ hδ1 hβ_sup
    _ = (∑ δ ∈ D_hi,
          ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
            ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
              2 * ‖apTerm β N δ δ' v‖ ^ 2) +
        (∑ δ ∈ D_hi,
          16 * Q * N ^ 2 * L ^ 2 * (FouvryRadziwill.tau δ / ((δ : ℝ) ^ 2))) :=
        Finset.sum_add_distrib
    _ ≤ (64 * C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) +
         8 * C_0 * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ)) +
        16 * C_t * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
        rw [hT₁_split]
        exact add_le_add (add_le_add hT₁_D₂ hT₁_D₃) hT₂_sum
    _ = (80 * C_t + 8 * C_0) * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
        ring

theorem calEStar_admissible_bound :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (N Q : ℝ) (β : ℕ → ℂ),
      2 ≤ N → 1 ≤ Q → IsAdmissibleBeta N β →
      calEStar β N Q ≤ C * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ κ := by
  obtain ⟨C₁, hC₁, hR1_vm⟩ := calEStar_range1_vonMangoldt
  obtain ⟨C₂, hC₂, hR1_one⟩ := calEStar_range1_one
  obtain ⟨C₃, hC₃, hR_hi⟩ := calEStar_large_delta
  refine ⟨max C₁ C₂ + C₃, 9, by positivity, ?_⟩
  intro N Q β hN hQ hβ
  have hsplit : calEStar β N Q =
      (∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N),
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            ‖eStar β N δ δ' v‖ ^ 2) +
      (∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => Real.sqrt N < (δ : ℝ)),
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            ‖eStar β N δ δ' v‖ ^ 2) := by
    unfold calEStar
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊2 * Q⌋₊)
      (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N)
      (fun δ => ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
        (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            ‖eStar β N δ δ' v‖ ^ 2)).symm
    convert h using 2
    congr 1
    ext δ
    simp only [Finset.mem_filter, not_le]
  have hlo :
      ∑ δ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => (δ : ℝ) ≤ Real.sqrt N),
        ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
          ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
            ‖eStar β N δ δ' v‖ ^ 2 ≤
        max C₁ C₂ * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
    have hL_nn : 0 ≤ Real.log (4 * Q * N) := Real.log_nonneg (by nlinarith)
    rcases hβ with hvm | hone
    · exact (hR1_vm N Q β hN hQ hvm).trans (by gcongr; exact le_max_left C₁ C₂)
    · exact (hR1_one N Q β hN hQ hone).trans (by gcongr; exact le_max_right C₁ C₂)
  have hhi := hR_hi N Q β hN hQ hβ
  rw [hsplit]
  calc
    _ ≤ max C₁ C₂ * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) +
        C₃ * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by
      exact add_le_add hlo hhi
    _ = (max C₁ C₂ + C₃) * Q * N ^ ((3 : ℝ) / 2) * (Real.log (4 * Q * N)) ^ (9 : ℕ) := by ring

/-! ### Section 3: Small-`Q` Direct Bound `deltaComp_small_Q_bound` -/

theorem deltaComp_small_Q_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q : ℝ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q ≤ N ^ ((1 : ℝ) / 2) →
      1 ≤ a.natAbs →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      IsAdmissibleBeta N β →
      deltaComp α β M N Q a ≤ C * M * Q * Real.sqrt N * (Real.log (4 * x)) ^ κ := by
  obtain ⟨C_k, hC_k, hsum_k⟩ := FouvryRadziwill.sum_tau_pow_le k
  obtain ⟨C_1, hC_1, hsum_1⟩ := FouvryRadziwill.sum_tau_pow_le 1
  obtain ⟨C_vm, hC_vm, hvm⟩ := norm_eStar_vonMangoldt_le
  let _ := hk
  refine ⟨2 * C_k * max (8 * C_vm) (4 * C_1), 2 ^ k + 2, by positivity, ?_⟩
  intro M N x Q a α β hN hNM hx_lo _ hQ hQ_le _ hα hβ
  have hM2 : 2 ≤ M := hN.trans hNM
  have hN1 : 1 ≤ N := by linarith
  have hM_le_x : M ≤ x := by nlinarith
  have hN_le_x : N ≤ x := hNM.trans hM_le_x
  have hQ_le_N : Q ≤ N := by
    refine hQ_le.trans ?_
    conv_rhs => rw [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hQ_le_x : Q ≤ x := hQ_le_N.trans hN_le_x
  have hx2 : 2 ≤ x := hN.trans hN_le_x
  have hlog4x_ge1 : (1 : ℝ) ≤ Real.log (4 * x) := one_le_log_of_four_le (by linarith)
  have hlog4x_nn : 0 ≤ Real.log (4 * x) := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt N := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [this]
    exact Real.sqrt_le_sqrt (by linarith)
  have hα_sum : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤
      2 * C_k * M * (Real.log (4 * x)) ^ (2 ^ k) := by
    have hlogM : Real.log (2 * (2 * M)) ≤ Real.log (4 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogM_nn : 0 ≤ Real.log (2 * (2 * M)) := Real.log_nonneg (by linarith)
    calc
      ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖
        ≤ ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, FouvryRadziwill.tau m ^ k :=
          Finset.sum_le_sum fun m hm => hα m hm
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, FouvryRadziwill.tau m ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (FouvryRadziwill.dyadic2_subset_Icc (by linarith))
            fun _ _ _ => pow_nonneg (FouvryRadziwill.tau_nonneg _) k
      _ ≤ C_k * (2 * M) * (Real.log (2 * (2 * M))) ^ (2 ^ k) := hsum_k (2 * M) (by linarith)
      _ ≤ C_k * (2 * M) * (Real.log (4 * x)) ^ (2 ^ k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogM_nn hlogM (2 ^ k)) (by positivity)
      _ = 2 * C_k * M * (Real.log (4 * x)) ^ (2 ^ k) := by ring
  have hcomp_sub : compSet Q a ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro q hq
    obtain ⟨hqI, hq1, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hq1, (Finset.mem_Icc.mp hqI).2⟩
  have hcomp_card : ((compSet Q a).card : ℝ) ≤ 2 * Q := by
    have hc : (compSet Q a).card ≤ ⌊2 * Q⌋₊ := by
      calc
        (compSet Q a).card ≤ (Finset.Icc 1 ⌊2 * Q⌋₊).card := Finset.card_le_card hcomp_sub
        _ = ⌊2 * Q⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (by exact_mod_cast hc : _ ≤ (⌊2 * Q⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hq_bound : deltaComp α β M N Q a ≤
      (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
        (max (8 * C_vm) (4 * C_1) * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ)) := by
    unfold deltaComp
    rcases hβ with hvm_β | hone_β
    · have hterm : ∀ q ∈ compSet Q a,
          ‖errCompUnres α β M N q a‖ ≤
            (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
              (4 * C_vm * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ)) := by
        intro q hq_mem
        obtain ⟨hqI, hq1, hqa⟩ := Finset.mem_filter.mp hq_mem
        have hq_le : (q : ℝ) ≤ 2 * Q :=
          (by exact_mod_cast (Finset.mem_Icc.mp hqI).2 : (q : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ)).trans
            (Nat.floor_le (by linarith))
        refine errCompUnres_norm_le_sum_eStar α β M N _ q a hq1 hqa (by positivity) fun r hrc => ?_
        have h1 := hvm N β q r 1 hN hvm_β hq1 (by norm_num) hrc
        have harg : 4 * (q : ℝ) * ((1 : ℕ) : ℝ) * N ≤ (4 * x) ^ 2 := by
          have hqM : (q : ℝ) ≤ 2 * M := hq_le.trans (by linarith [hQ_le_N.trans hNM])
          have h16x : 4 * (q : ℝ) * 1 * N ≤ 16 * x := by nlinarith
          have h16x2 : 16 * x ≤ (4 * x) ^ 2 := by nlinarith
          simpa using h16x.trans h16x2
        have hlog_le : Real.log (4 * (q : ℝ) * ((1 : ℕ) : ℝ) * N) ≤ 2 * Real.log (4 * x) := by
          have h := Real.log_le_log (by positivity) harg
          rw [Real.log_pow] at h
          simpa using h
        have hlog_nn : 0 ≤ Real.log (4 * (q : ℝ) * ((1 : ℕ) : ℝ) * N) := by
          refine Real.log_nonneg ?_
          have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          push_cast
          nlinarith
        calc
          ‖eStar β N q r 1‖
            ≤ C_vm * Real.sqrt N * (Real.log (4 * (q : ℝ) * ((1 : ℕ) : ℝ) * N)) ^ 2 := h1
          _ ≤ C_vm * Real.sqrt N * (2 * Real.log (4 * x)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity)
          _ = 4 * C_vm * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ) := by ring
      calc
        ∑ q ∈ compSet Q a, ‖errCompUnres α β M N q a‖
          ≤ ∑ _q ∈ compSet Q a,
              ((∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
                (4 * C_vm * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ))) :=
            Finset.sum_le_sum hterm
        _ = ((compSet Q a).card : ℝ) *
              ((∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
                (4 * C_vm * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Q) *
              ((∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
                (4 * C_vm * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ))) :=
            mul_le_mul_of_nonneg_right hcomp_card
              (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
        _ = (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
              (8 * C_vm * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ)) := by ring
        _ ≤ (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
              (max (8 * C_vm) (4 * C_1) * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            gcongr
            exact le_max_left _ _
    · have hterm : ∀ q ∈ compSet Q a,
          ‖errCompUnres α β M N q a‖ ≤
            (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) * (2 * FouvryRadziwill.tau q) := by
        intro q hq_mem
        obtain ⟨_, hq1, hqa⟩ := Finset.mem_filter.mp hq_mem
        refine errCompUnres_norm_le_sum_eStar α β M N _ q a hq1 hqa
          (mul_nonneg (by norm_num) (FouvryRadziwill.tau_nonneg q)) fun r hrc => ?_
        have h1 := norm_eStar_one_le (v := 1) hN hone_β hq1 (by norm_num) hrc
        have htau1 : FouvryRadziwill.tau 1 = 1 := by simp [FouvryRadziwill.tau]
        have htot_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by omega)
        have htau_ge1 : (1 : ℝ) ≤ FouvryRadziwill.tau q := FouvryRadziwill.tau_pos hq1
        have hdiv_le : FouvryRadziwill.tau (q * 1) / (Nat.totient q : ℝ) ≤
            FouvryRadziwill.tau q := by
          rw [mul_one]
          exact div_le_self (FouvryRadziwill.tau_nonneg q) htot_ge1
        rw [htau1] at h1
        linarith
      have htau_sum : ∑ q ∈ compSet Q a, (2 * FouvryRadziwill.tau q) ≤
          4 * C_1 * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ) := by
        have hlogQ : Real.log (2 * (2 * Q)) ≤ Real.log (4 * x) :=
          Real.log_le_log (by linarith) (by linarith)
        have hlogQ_nn : 0 ≤ Real.log (2 * (2 * Q)) := Real.log_nonneg (by linarith)
        calc
          ∑ q ∈ compSet Q a, (2 * FouvryRadziwill.tau q)
            = 2 * ∑ q ∈ compSet Q a, FouvryRadziwill.tau q ^ 1 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by rw [pow_one]
          _ ≤ 2 * ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, FouvryRadziwill.tau q ^ 1 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hcomp_sub fun _ _ _ =>
                  pow_nonneg (FouvryRadziwill.tau_nonneg _) 1)
                (by norm_num)
          _ ≤ 2 * (C_1 * (2 * Q) * (Real.log (2 * (2 * Q))) ^ (2 ^ 1)) :=
              mul_le_mul_of_nonneg_left (hsum_1 (2 * Q) (by linarith)) (by norm_num)
          _ = 4 * C_1 * Q * 1 * (Real.log (2 * (2 * Q))) ^ (2 : ℕ) := by ring
          _ ≤ 4 * C_1 * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ) := by gcongr
      calc
        ∑ q ∈ compSet Q a, ‖errCompUnres α β M N q a‖
          ≤ ∑ q ∈ compSet Q a,
              ((∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) * (2 * FouvryRadziwill.tau q)) :=
            Finset.sum_le_sum hterm
        _ = (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
              ∑ q ∈ compSet Q a, (2 * FouvryRadziwill.tau q) := by rw [← Finset.mul_sum]
        _ ≤ (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
              (4 * C_1 * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left htau_sum (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        _ ≤ (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
              (max (8 * C_vm) (4 * C_1) * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            gcongr
            exact le_max_right _ _
  calc
    deltaComp α β M N Q a
      ≤ (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖) *
          (max (8 * C_vm) (4 * C_1) * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ)) := hq_bound
    _ ≤ (2 * C_k * M * (Real.log (4 * x)) ^ (2 ^ k)) *
          (max (8 * C_vm) (4 * C_1) * Q * Real.sqrt N * (Real.log (4 * x)) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_right hα_sum (by positivity)
    _ = (2 * C_k * max (8 * C_vm) (4 * C_1)) * M * Q * Real.sqrt N *
          ((Real.log (4 * x)) ^ (2 ^ k) * (Real.log (4 * x)) ^ (2 : ℕ)) := by ring
    _ = (2 * C_k * max (8 * C_vm) (4 * C_1)) * M * Q * Real.sqrt N *
          (Real.log (4 * x)) ^ (2 ^ k + 2) := by rw [← pow_add]

end FouvryRadziwillComp

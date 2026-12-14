import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs

open Finset BigOperators

namespace BettinChandee

private lemma sumCb_inner_eq_filtered (b m : ℕ) (N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ)
    (hsupp : IsSquarefreeSupport b ϑ β) :
    (∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
      β n * ν a *
        eC ((((ϑ * (a : ℤ) * (invVal m (b * n) : ℤ) : ℤ) : ℝ) / ((b * n : ℕ) : ℝ)) +
          lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n : ℕ) : ℝ)))) =
    ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
      ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam) := by
  rw [Finset.sum_comm]
  have hsub : (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)) ⊆
      (dyadic N).filter (fun n => Nat.Coprime m n) := by
    intro n hn
    obtain ⟨hnd, hcop⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnd, ?_⟩
    exact ((hcop.coprime_mul_right_right).coprime_mul_right_right).symm
  symm
  refine Finset.sum_subset hsub ?_
  intro n hn hnot
  have hbeta0 : β n = 0 := by
    by_contra hne
    obtain ⟨_, hcb, hcϑ⟩ := hsupp n hne
    obtain ⟨hnd, hcm⟩ := Finset.mem_filter.mp hn
    apply hnot
    refine Finset.mem_filter.mpr ⟨hnd, ?_⟩
    exact (hcm.symm.mul_right hcb).mul_right hcϑ
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hbeta0, zero_mul, zero_mul]

private lemma sum_range_sq_eq_amp_term (b m : ℕ) (N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) (hm : 1 ≤ m) :
    let Lm := Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs))
    let Nm := (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs))
    let G : ℕ → ℂ := fun r =>
      ∑ ℓ ∈ Lm, ∑ n ∈ Nm.filter (fun n => (ℓ * n) % m = r),
        ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam)
    ((∑ r ∈ Finset.range m, ‖G r‖ ^ 2 : ℝ) : ℂ) =
      ∑ ℓ₁ ∈ Lm, ∑ ℓ₂ ∈ Lm, ∑ n₁ ∈ Nm,
        ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
          ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m]),
        ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
          β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam) := by
  intro Lm Nm G
  push_cast
  have h1 : ∀ r ∈ Finset.range m,
      ((‖G r‖ : ℂ) ^ 2) =
        ∑ ℓ₁ ∈ Lm, ∑ ℓ₂ ∈ Lm,
          ∑ n₁ ∈ Nm.filter (fun n => (ℓ₁ * n) % m = r),
          ∑ n₂ ∈ Nm.filter (fun n => (ℓ₂ * n) % m = r),
          ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
            β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam) := by
    intro r _
    rw [← Complex.mul_conj']
    dsimp only [G]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [map_mul]
    have hph := eC_phaseBC_mul_conj b m n₁ n₂ a₁ a₂ ϑ lam
    calc
      β n₁ * ν a₁ * eC (phaseBC b m n₁ a₁ ϑ lam) *
        (starRingEnd ℂ (β n₂) * starRingEnd ℂ (ν a₂) * starRingEnd ℂ (eC (phaseBC b m n₂ a₂ ϑ lam)))
        = β n₁ * ν a₁ * (starRingEnd ℂ (β n₂) * starRingEnd ℂ (ν a₂)) *
            (eC (phaseBC b m n₁ a₁ ϑ lam) * starRingEnd ℂ (eC (phaseBC b m n₂ a₂ ϑ lam))) := by ring
      _ = β n₁ * ν a₁ * (starRingEnd ℂ (β n₂) * starRingEnd ℂ (ν a₂)) *
            eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam) := by rw [hph]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ r ∈ Finset.range m,
      (∑ ℓ₁ ∈ Lm, ∑ ℓ₂ ∈ Lm,
        ∑ n₁ ∈ Nm.filter (fun n => (ℓ₁ * n) % m = r),
        ∑ n₂ ∈ Nm.filter (fun n => (ℓ₂ * n) % m = r),
        ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
          β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)) =
      ∑ ℓ₁ ∈ Lm, ∑ ℓ₂ ∈ Lm, ∑ n₁ ∈ Nm, ∑ n₂ ∈ Nm,
        if (ℓ₁ * n₁) % m = r ∧ (ℓ₂ * n₂) % m = r then
          ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
            β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)
        else 0 := by
    intro r _
    refine Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun ℓ₂ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    by_cases h1r : (ℓ₁ * n₁) % m = r
    · rw [ite_eq_left_iff.mpr (fun h => absurd h1r h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      simp [h1r]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1r)]
      symm
      refine Finset.sum_eq_zero fun n₂ _ => ?_
      simp [h1r]
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.sum_comm]
  have hfilt : (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m]) =
      Nm.filter (fun n₂ => ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m]) := by
    ext n₂
    simp only [Nm, Finset.mem_filter]
    tauto
  rw [hfilt]
  rw [Finset.sum_filter (s := Nm)]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  have hmod_lt : (ℓ₁ * n₁) % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  by_cases hmod : ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m]
  · rw [ite_eq_left_iff.mpr (fun h => absurd hmod h)]
    have hsingle : ∀ r ∈ Finset.range m,
        (if (ℓ₁ * n₁) % m = r ∧ (ℓ₂ * n₂) % m = r then
          ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
            β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)
        else 0) =
        if r = (ℓ₁ * n₁) % m then
          ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
            β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)
        else 0 := by
      intro r _
      have heq_mod : (ℓ₁ * n₁) % m = (ℓ₂ * n₂) % m := hmod
      by_cases hr : r = (ℓ₁ * n₁) % m
      · subst hr; simp [heq_mod]
      · simp [hr, Ne.symm hr]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range m) ((ℓ₁ * n₁) % m)]
    simp [hmod_lt]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hmod)]
    refine Finset.sum_eq_zero fun r _ => ?_
    refine ite_eq_right_iff.mpr fun ⟨h1r, h2r⟩ => ?_
    exfalso
    exact hmod (by show (ℓ₁ * n₁) % m = (ℓ₂ * n₂) % m; rw [h1r, h2r])

private lemma sum_range_G_eq_card_mul (b m : ℕ) (N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) (hm : 1 ≤ m) :
    let Lm := Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs))
    let Nm := (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs))
    let G : ℕ → ℂ := fun r =>
      ∑ ℓ ∈ Lm, ∑ n ∈ Nm.filter (fun n => (ℓ * n) % m = r),
        ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam)
    ∑ r ∈ Finset.range m, G r =
      (Lm.card : ℂ) * ∑ n ∈ Nm, ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam) := by
  intro Lm Nm G
  dsimp [G]
  rw [Finset.sum_comm]
  have hinner : ∀ ℓ ∈ Lm,
      ∑ r ∈ Finset.range m, ∑ n ∈ Nm.filter (fun n => (ℓ * n) % m = r),
        ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam) =
      ∑ n ∈ Nm, ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam) := by
    intro ℓ _
    have h1 : ∀ r ∈ Finset.range m,
        ∑ n ∈ Nm.filter (fun n => (ℓ * n) % m = r),
          ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam) =
        ∑ n ∈ Nm, if (ℓ * n) % m = r then
          ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam) else 0 := fun r _ =>
      Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hlt : (ℓ * n) % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hswap : ∀ r ∈ Finset.range m,
        (if (ℓ * n) % m = r then ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam) else 0) =
        if r = (ℓ * n) % m then ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam) else 0 := by
      intro r _; by_cases h : r = (ℓ * n) % m <;> simp [h, eq_comm]
    rw [Finset.sum_congr rfl hswap, Finset.sum_ite_eq' (Finset.range m) ((ℓ * n) % m)]
    simp [hlt]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

private lemma card_primeDyadic_coprime_lower {b m L : ℕ} {M : ℝ} {ϑ : ℤ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hm : m ∈ dyadic M) (hϑ : ϑ ≠ 0) (hL_ge : 10 ≤ L)
    (hpi_L : (L : ℝ) / (6 * Real.log (2 * (L : ℝ))) ≤ ((primeDyadic L).card : ℝ))
    (hL_large : 24 * Real.log (2 * (L : ℝ)) * Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) ≤ (L : ℝ)) :
    (L : ℝ) / (12 * Real.log (2 * (L : ℝ))) ≤
      (((primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs))).card : ℝ) := by
  have hm_pos : 1 ≤ m := dyadic_pos hm
  have hm_le : (m : ℝ) ≤ M := dyadic_le (by linarith) hm
  have hϑ_pos : 1 ≤ ϑ.natAbs := Int.natAbs_pos.mpr hϑ
  have hprod_pos : 1 ≤ m * b * ϑ.natAbs := Nat.mul_pos (Nat.mul_pos hm_pos hb) hϑ_pos
  have hbad_sub : (primeDyadic L).filter (fun ℓ => ¬ Nat.Coprime ℓ (m * b * ϑ.natAbs)) ⊆
      (m * b * ϑ.natAbs).primeFactors := by
    intro ℓ hℓ
    obtain ⟨hℓp, hnc⟩ := Finset.mem_filter.mp hℓ
    have hp : ℓ.Prime := (Finset.mem_filter.mp hℓp).2
    have hdvd : ℓ ∣ m * b * ϑ.natAbs := hp.dvd_iff_not_coprime.mpr hnc
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := primeDyadic L) (p := fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs))
  have hbad_le : ((primeDyadic L).filter (fun ℓ => ¬ Nat.Coprime ℓ (m * b * ϑ.natAbs))).card ≤
      (m * b * ϑ.natAbs).primeFactors.card := Finset.card_le_card hbad_sub
  have hpf_le : ((m * b * ϑ.natAbs).primeFactors.card : ℝ) ≤
      Real.log ((m * b * ϑ.natAbs : ℕ) : ℝ) / Real.log 2 :=
    primeFactors_card_le_log2 hprod_pos
  have hprod_le : ((m * b * ϑ.natAbs : ℕ) : ℝ) ≤ M * (b : ℝ) * (ϑ.natAbs : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm_le (by positivity)) (by positivity)
  have hlog_le : Real.log ((m * b * ϑ.natAbs : ℕ) : ℝ) ≤
      Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hprod_pos) hprod_le
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog_nonneg : 0 ≤ Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ ((m * b * ϑ.natAbs : ℕ) : ℝ) := by exact_mod_cast hprod_pos
    linarith only [h1, hprod_le]
  have hbad_R : (((primeDyadic L).filter (fun ℓ => ¬ Nat.Coprime ℓ (m * b * ϑ.natAbs))).card : ℝ) ≤
      2 * Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) := by
    have h1 : (((primeDyadic L).filter (fun ℓ => ¬ Nat.Coprime ℓ (m * b * ϑ.natAbs))).card : ℝ) ≤
        ((m * b * ϑ.natAbs).primeFactors.card : ℝ) := by exact_mod_cast hbad_le
    have h2 : Real.log ((m * b * ϑ.natAbs : ℕ) : ℝ) / Real.log 2 ≤
        Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) / (1 / 2 : ℝ) :=
      div_le_div₀ hlog_nonneg hlog_le (by norm_num) hlog2_gt.le
    have h3 : Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) / (1 / 2 : ℝ) =
        2 * Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) := by ring
    linarith only [h1, hpf_le, h2, h3]
  have hlog2L_pos : 0 < Real.log (2 * (L : ℝ)) := by
    apply Real.log_pos
    have : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    linarith only [this]
  have hbad_half : 2 * Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) ≤
      (L : ℝ) / (12 * Real.log (2 * (L : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hL_large]
  have hsplit_R : (((primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs))).card : ℝ) +
      (((primeDyadic L).filter (fun ℓ => ¬ Nat.Coprime ℓ (m * b * ϑ.natAbs))).card : ℝ) =
      ((primeDyadic L).card : ℝ) := by exact_mod_cast hsplit
  have hhalf : (L : ℝ) / (6 * Real.log (2 * (L : ℝ))) =
      (L : ℝ) / (12 * Real.log (2 * (L : ℝ))) + (L : ℝ) / (12 * Real.log (2 * (L : ℝ))) := by ring
  linarith only [hsplit_R, hpi_L, hbad_R, hbad_half, hhalf]

theorem sumCb_le_sumAmpD :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ (b L : ℕ) (M N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ),
      1 ≤ b → 1 ≤ M → ϑ ≠ 0 → L₀ ≤ L →
      24 * Real.log (2 * (L : ℝ)) * Real.log (M * (b : ℝ) * (ϑ.natAbs : ℝ)) ≤ (L : ℝ) →
      IsSquarefreeSupport b ϑ β →
      sumCb b M N A ϑ lam β ν ≤
        (144 * (Real.log (2 * (L : ℝ))) ^ 2 * M / (L : ℝ) ^ 2) *
          ‖sumAmpD b M N A (primeDyadic L) ϑ lam β ν‖ := by
  obtain ⟨L₀, hL₀_ge, hpi⟩ := dyadic_prime_count_lower
  refine ⟨L₀, hL₀_ge, ?_⟩
  intro b L M N A ϑ lam β ν hb hM hϑ hL hL_large hsupp
  have hL_ge10 : 10 ≤ L := le_trans hL₀_ge hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge10
    linarith only [this]
  have hlog2L_pos : 0 < Real.log (2 * (L : ℝ)) := by
    apply Real.log_pos
    have : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge10
    linarith only [this]
  let ampTerm : ℕ → ℝ := fun m =>
    let Lm := (primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs))
    let Nm := (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs))
    ∑ r ∈ Finset.range m,
      ‖∑ ℓ ∈ Lm, ∑ n ∈ Nm.filter (fun n => (ℓ * n) % m = r),
        ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam)‖ ^ 2
  have hamp_eq : ((∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b), ampTerm m : ℝ) : ℂ) =
      sumAmpD b M N A (primeDyadic L) ϑ lam β ν := by
    unfold sumAmpD
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    exact sum_range_sq_eq_amp_term b m N A (primeDyadic L) ϑ lam β ν
      (dyadic_pos (Finset.mem_filter.mp hm).1)
  have hamp_nn : 0 ≤ ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b), ampTerm m :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm_amp : ‖sumAmpD b M N A (primeDyadic L) ϑ lam β ν‖ =
      ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b), ampTerm m := by
    rw [← hamp_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hamp_nn]
  have hterm_le : ∀ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b),
      ((L : ℝ) / (12 * Real.log (2 * (L : ℝ)))) ^ 2 *
        ‖∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
          β n * ν a *
            eC ((((ϑ * (a : ℤ) * (invVal m (b * n) : ℤ) : ℤ) : ℝ) / ((b * n : ℕ) : ℝ)) +
              lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n : ℕ) : ℝ)))‖ ^ 2 ≤
      M * ampTerm m := by
    intro m hm
    have hm_dy : m ∈ dyadic M := (Finset.mem_filter.mp hm).1
    have hm_pos : 1 ≤ m := dyadic_pos hm_dy
    have hm_le : (m : ℝ) ≤ M := dyadic_le (by linarith) hm_dy
    rw [sumCb_inner_eq_filtered b m N A ϑ lam β ν hsupp]
    set Lm := (primeDyadic L).filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs))
    set Nm := (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs))
    set S := ∑ n ∈ Nm, ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam)
    set G : ℕ → ℂ := fun r =>
      ∑ ℓ ∈ Lm, ∑ n ∈ Nm.filter (fun n => (ℓ * n) % m = r),
        ∑ a ∈ dyadic A, β n * ν a * eC (phaseBC b m n a ϑ lam)
    have hcard_lo : (L : ℝ) / (12 * Real.log (2 * (L : ℝ))) ≤ (Lm.card : ℝ) :=
      card_primeDyadic_coprime_lower hb hM hm_dy hϑ hL_ge10 (hpi L hL) hL_large
    have hG_sum : ∑ r ∈ Finset.range m, G r = (Lm.card : ℂ) * S :=
      sum_range_G_eq_card_mul b m N A (primeDyadic L) ϑ lam β ν hm_pos
    have hcs : ‖∑ r ∈ Finset.range m, G r‖ ^ 2 ≤ (m : ℝ) * ∑ r ∈ Finset.range m, ‖G r‖ ^ 2 := by
      have h1 : ‖∑ r ∈ Finset.range m, G r‖ ≤ ∑ r ∈ Finset.range m, (1 : ℝ) * ‖G r‖ := by
        simpa only [one_mul] using norm_sum_le (Finset.range m) G
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1 : ℝ)) (fun r => ‖G r‖)
      have hones : ∑ _r ∈ Finset.range m, (1 : ℝ) ^ 2 = (m : ℝ) := by simp
      rw [hones] at h2
      have hsq : ‖∑ r ∈ Finset.range m, G r‖ ^ 2 ≤ (∑ r ∈ Finset.range m, (1 : ℝ) * ‖G r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact hsq.trans h2
    have hcard_sq : ((L : ℝ) / (12 * Real.log (2 * (L : ℝ)))) ^ 2 ≤ (Lm.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcard_lo 2
    have hnorm_prod : ‖(Lm.card : ℂ) * S‖ ^ 2 = (Lm.card : ℝ) ^ 2 * ‖S‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    have hamp_m_nn : 0 ≤ ampTerm m := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      ((L : ℝ) / (12 * Real.log (2 * (L : ℝ)))) ^ 2 * ‖S‖ ^ 2
        ≤ (Lm.card : ℝ) ^ 2 * ‖S‖ ^ 2 := mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg _)
      _ = ‖∑ r ∈ Finset.range m, G r‖ ^ 2 := by rw [hG_sum, hnorm_prod]
      _ ≤ (m : ℝ) * ampTerm m := hcs
      _ ≤ M * ampTerm m := mul_le_mul_of_nonneg_right hm_le hamp_m_nn
  have hsum_le : ((L : ℝ) / (12 * Real.log (2 * (L : ℝ)))) ^ 2 * sumCb b M N A ϑ lam β ν ≤
      M * ‖sumAmpD b M N A (primeDyadic L) ϑ lam β ν‖ := by
    rw [hnorm_amp, Finset.mul_sum, sumCb, Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hcoef_pos : 0 < ((L : ℝ) / (12 * Real.log (2 * (L : ℝ)))) ^ 2 := by positivity
  have hdiv : sumCb b M N A ϑ lam β ν ≤
      M * ‖sumAmpD b M N A (primeDyadic L) ϑ lam β ν‖ /
        ((L : ℝ) / (12 * Real.log (2 * (L : ℝ)))) ^ 2 :=
    (le_div_iff₀ hcoef_pos).mpr (by linarith only [hsum_le])
  have halg : M * ‖sumAmpD b M N A (primeDyadic L) ϑ lam β ν‖ /
      ((L : ℝ) / (12 * Real.log (2 * (L : ℝ)))) ^ 2 =
      (144 * (Real.log (2 * (L : ℝ))) ^ 2 * M / (L : ℝ) ^ 2) *
        ‖sumAmpD b M N A (primeDyadic L) ϑ lam β ν‖ := by
    field_simp [hL_pos.ne', hlog2L_pos.ne']
    ring
  linarith only [hdiv, halg]

end BettinChandee

import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagSetup

open Finset BigOperators

namespace BettinChandee

/-! Part 1: Reduction to `p₁ = p₂ = q₁ = q₂ = 1` and Unified Case Decomposition -/

lemma mem_innerSet_iff_ustar
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ} :
    (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ↔
      ℓ₁ ∈ Lset ∧ ℓ₂ ∈ Lset ∧ d ∈ dRange (dMax L M N / (q₁ * p₂)) ∧
      p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁ ∧ p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂ ∧
      Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁' * n₂') ∧
      Nat.Coprime ℓ₁ ℓ₂ ∧
      validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d := by
  classical
  unfold innerSet
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

lemma not_coprime_mul_pair_cases
    {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ}
    (h1 : ℓ₁ ∈ Lset) (h2 : ℓ₂ ∈ Lset) (h1' : ℓ₁' ∈ Lset) (h2' : ℓ₂' ∈ Lset)
    (hc12 : Nat.Coprime ℓ₁ ℓ₂) (hc12' : Nat.Coprime ℓ₁' ℓ₂')
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂')) :
    (ℓ₁ = ℓ₂' ∧ ℓ₁.Prime) ∨ (ℓ₁' = ℓ₂ ∧ ℓ₁'.Prime) := by
  have h12' : ¬ Nat.Coprime ℓ₁ ℓ₂' ∨ ¬ Nat.Coprime ℓ₁' ℓ₂ := by
    by_contra h
    push Not at h
    exact hnc ((hc12.mul_right h.1).mul_left (h.2.mul_right hc12'))
  rcases h12' with hna | hnb
  · left
    have heq : ℓ₁ = ℓ₂' := (isAmpSet_eq_or_coprime hA h1 h2').resolve_right hna
    refine ⟨heq, ?_⟩
    rcases (hA.2 ℓ₁ h1).2.2 with h1_eq | hp
    · exfalso; rw [← heq] at hna; rw [h1_eq] at hna; exact hna (Nat.coprime_one_left _)
    · exact hp
  · right
    have heq : ℓ₁' = ℓ₂ := (isAmpSet_eq_or_coprime hA h1' h2).resolve_right hnb
    refine ⟨heq, ?_⟩
    rcases (hA.2 ℓ₁' h1').2.2 with h1'_eq | hp
    · exfalso; rw [← heq] at hnb; rw [h1'_eq] at hnb; exact hnb (Nat.coprime_one_left _)
    · exact hp

private lemma uStar_forces_ones
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c : ℕ} {u u' : ℕ × ℕ × ℤ}
    (hA : IsAmpSet L Lset)
    (hu : u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hu' : u' ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hnc : ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1)) :
    p₁ = 1 ∧ p₂ = 1 ∧ q₁ = 1 ∧ q₂ = 1 := by
  rcases u with ⟨ℓ₁, ℓ₂, d⟩
  rcases u' with ⟨ℓ₁', ℓ₂', d'⟩
  obtain ⟨h1, h2, _, hp1, hq1, hp2, hq2, _, hc12, _⟩ := mem_innerSet_iff_ustar.mp hu
  obtain ⟨h1', h2', _, hp1', hq1', hp2', hq2', _, hc12', _⟩ := mem_innerSet_iff_ustar.mp hu'
  have hcases := not_coprime_mul_pair_cases hA h1 h2 h1' h2' hc12 hc12' hnc
  have hcop11' : Nat.Coprime ℓ₁ ℓ₁' := by
    rcases hcases with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact hc12'.symm
    · rw [heq]; exact hc12
  have hcop22' : Nat.Coprime ℓ₂ ℓ₂' := by
    rcases hcases with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [← heq]; exact hc12.symm
    · rw [← heq]; exact hc12'
  refine ⟨Nat.dvd_one.mp (hcop11'.gcd_eq_one ▸ Nat.dvd_gcd hp1 hp1'),
    Nat.dvd_one.mp (hcop22'.gcd_eq_one ▸ Nat.dvd_gcd hp2 hp2'),
    Nat.dvd_one.mp (hcop11'.gcd_eq_one ▸ Nat.dvd_gcd hq1 hq1'),
    Nat.dvd_one.mp (hcop22'.gcd_eq_one ▸ Nat.dvd_gcd hq2 hq2')⟩

lemma sumUStar_eq_zero_of_not_ones
    (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ)
    (hA : IsAmpSet L Lset)
    (hnot : ¬ (p₁ = 1 ∧ p₂ = 1 ∧ q₁ = 1 ∧ q₂ = 1)) :
    sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ = 0 := by
  classical
  unfold sumUStar sumTbPred
  refine Finset.sum_eq_zero fun n₁' _ => Finset.sum_eq_zero fun n₂' _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a₂ _ =>
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun u' hu' =>
    Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₁' _ => ?_
  split_ifs with hnc
  · exact absurd (uStar_forces_ones hA hu hu' hnc) hnot
  · rfl

def uCaseG (ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) : ℕ :=
  if ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ then ℓ₁ * ℓ₁'
  else if ℓ₁ = ℓ₂' then ℓ₁
  else ℓ₁'

def uCaseP1 (ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) : ℕ :=
  if ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ then 1
  else if ℓ₁ = ℓ₂' then ℓ₁'
  else ℓ₁

def uCaseP2 (ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) : ℕ :=
  if ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂ then 1
  else if ℓ₁ = ℓ₂' then ℓ₂
  else ℓ₂'

def deltaU (ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) (d d' : ℤ) (a₁ a₁' a₂ : ℕ) : ℤ :=
  let P₁ : ℤ := (uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ)
  let P₂ : ℤ := (uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ)
  (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ)) * P₂ -
    (d * (a₁ : ℤ) * (ℓ₂' : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)) * P₁

private lemma isAmpSet_squarefree {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {ℓ : ℕ} (hℓ : ℓ ∈ Lset) : Squarefree ℓ := by
  rcases (hA.2 ℓ hℓ).2.2 with rfl | hp
  · exact squarefree_one
  · exact hp.squarefree

lemma uCase_props
    {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ}
    (h1 : ℓ₁ ∈ Lset) (h2 : ℓ₂ ∈ Lset) (h1' : ℓ₁' ∈ Lset) (h2' : ℓ₂' ∈ Lset)
    (hc12 : Nat.Coprime ℓ₁ ℓ₂) (hc12' : Nat.Coprime ℓ₁' ℓ₂')
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂')) :
    let g := uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let P₂ := uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    1 ≤ g ∧ 1 ≤ P₁ ∧ 1 ≤ P₂ ∧
    ℓ₁ * ℓ₁' = g * P₁ ∧ ℓ₂ * ℓ₂' = g * P₂ ∧
    g ∣ ℓ₁ * ℓ₂ ∧ g ∣ ℓ₁' * ℓ₂' ∧
    P₁ ∣ ℓ₁ * ℓ₁' ∧ P₂ ∣ ℓ₂ * ℓ₂' ∧
    Nat.Coprime P₁ P₂ ∧ Nat.Coprime P₁ g ∧ Nat.Coprime P₂ g ∧
    Squarefree P₁ ∧
    P₁ ≤ 2 * L ∧ P₂ ≤ 2 * L ∧
    (g : ℝ) * Real.sqrt (P₁ : ℝ) ≤ 4 * (L : ℝ) ^ 2 ∧
    ℓ₁ ≠ ℓ₁' ∧ ℓ₂ ≠ ℓ₂' := by
  dsimp only
  have hpos1 : 1 ≤ ℓ₁ := isAmpSet_pos hA h1
  have hpos2 : 1 ≤ ℓ₂ := isAmpSet_pos hA h2
  have hpos1' : 1 ≤ ℓ₁' := isAmpSet_pos hA h1'
  have hpos2' : 1 ≤ ℓ₂' := isAmpSet_pos hA h2'
  have hle1 : ℓ₁ ≤ 2 * L := (hA.2 ℓ₁ h1).2.1
  have hle2 : ℓ₂ ≤ 2 * L := (hA.2 ℓ₂ h2).2.1
  have hle1' : ℓ₁' ≤ 2 * L := (hA.2 ℓ₁' h1').2.1
  have hle2' : ℓ₂' ≤ 2 * L := (hA.2 ℓ₂' h2').2.1
  have hLpos : 1 ≤ L := hA.1
  have hcases := not_coprime_mul_pair_cases hA h1 h2 h1' h2' hc12 hc12' hnc
  have hne11' : ℓ₁ ≠ ℓ₁' := by
    intro heq
    rcases hcases with ⟨h12', hp1⟩ | ⟨h1'2, hp1'⟩
    · have hc : Nat.Coprime ℓ₁ ℓ₁ := by rw [← heq, ← h12'] at hc12'; exact hc12'
      exact hp1.ne_one ((Nat.coprime_self ℓ₁).mp hc)
    · have hc : Nat.Coprime ℓ₁' ℓ₁' := by rw [heq, ← h1'2] at hc12; exact hc12
      exact hp1'.ne_one ((Nat.coprime_self ℓ₁').mp hc)
  have hne22' : ℓ₂ ≠ ℓ₂' := by
    intro heq
    rcases hcases with ⟨h12', hp1⟩ | ⟨h1'2, hp1'⟩
    · have hc : Nat.Coprime ℓ₁ ℓ₁ := by rw [heq, ← h12'] at hc12; exact hc12
      exact hp1.ne_one ((Nat.coprime_self ℓ₁).mp hc)
    · have hc : Nat.Coprime ℓ₁' ℓ₁' := by rw [← heq, ← h1'2] at hc12'; exact hc12'
      exact hp1'.ne_one ((Nat.coprime_self ℓ₁').mp hc)
  have hsqrt_le : ∀ n : ℕ, Real.sqrt (n : ℝ) ≤ (n : ℝ) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.sqrt_le_left (by linarith only [hn1])]
      nlinarith only [hn1]
  by_cases hC : ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂
  · rcases hC with ⟨h12', h1'2⟩
    have hg : uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' = ℓ₁ * ℓ₁' := ite_eq_left_iff.mpr (fun h => absurd ⟨h12', h1'2⟩ h)
    have hP1 : uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' = 1 := ite_eq_left_iff.mpr (fun h => absurd ⟨h12', h1'2⟩ h)
    have hP2 : uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂' = 1 := ite_eq_left_iff.mpr (fun h => absurd ⟨h12', h1'2⟩ h)
    rw [hg, hP1, hP2]
    refine ⟨Nat.mul_pos hpos1 hpos1', le_rfl, le_rfl, (mul_one _).symm, ?_, ?_, ?_,
      one_dvd _, one_dvd _, Nat.coprime_one_left _, Nat.coprime_one_left _,
      Nat.coprime_one_left _, squarefree_one, by omega, by omega, ?_, hne11', hne22'⟩
    · rw [← h1'2, ← h12', mul_one, mul_comm]
    · rw [← h1'2]
    · rw [← h12', mul_comm]
    · rw [Nat.cast_one, Real.sqrt_one, mul_one]
      have hmul : ℓ₁ * ℓ₁' ≤ 4 * L ^ 2 := by
        calc ℓ₁ * ℓ₁' ≤ (2 * L) * (2 * L) := Nat.mul_le_mul hle1 hle1'
          _ = 4 * L ^ 2 := by ring
      exact_mod_cast hmul
  · by_cases hA_case : ℓ₁ = ℓ₂'
    · have hne : ℓ₁' ≠ ℓ₂ := fun h => hC ⟨hA_case, h⟩
      have hg : uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' = ℓ₁ := by
        unfold uCaseG
        rw [ite_eq_right_iff.mpr (fun h => absurd h hC), ite_eq_left_iff.mpr (fun h => absurd hA_case h)]
      have hP1 : uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' = ℓ₁' := by
        unfold uCaseP1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hC), ite_eq_left_iff.mpr (fun h => absurd hA_case h)]
      have hP2 : uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂' = ℓ₂ := by
        unfold uCaseP2
        rw [ite_eq_right_iff.mpr (fun h => absurd h hC), ite_eq_left_iff.mpr (fun h => absurd hA_case h)]
      rw [hg, hP1, hP2]
      have hc1'2 : Nat.Coprime ℓ₁' ℓ₂ := (isAmpSet_eq_or_coprime hA h1' h2).resolve_left hne
      have hc1'1 : Nat.Coprime ℓ₁' ℓ₁ := hA_case.symm ▸ hc12'
      refine ⟨hpos1, hpos1', hpos2, rfl, ?_, dvd_mul_right ℓ₁ ℓ₂, ?_,
        dvd_mul_left ℓ₁' ℓ₁, dvd_mul_right ℓ₂ ℓ₂', hc1'2, hc1'1, hc12.symm,
        isAmpSet_squarefree hA h1', hle1', hle2, ?_, hne11', hne22'⟩
      · rw [← hA_case, mul_comm]
      · rw [hA_case]; exact dvd_mul_left ℓ₂' ℓ₁'
      · calc (ℓ₁ : ℝ) * Real.sqrt (ℓ₁' : ℝ)
            ≤ (ℓ₁ : ℝ) * (ℓ₁' : ℝ) := mul_le_mul_of_nonneg_left (hsqrt_le ℓ₁') (Nat.cast_nonneg _)
          _ ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) :=
              mul_le_mul (by exact_mod_cast hle1) (by exact_mod_cast hle1') (Nat.cast_nonneg _) (by positivity)
          _ = 4 * (L : ℝ) ^ 2 := by ring
    · have hB_case : ℓ₁' = ℓ₂ := by
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hA_case
        · exact h
      have hg : uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' = ℓ₁' := by
        unfold uCaseG
        rw [ite_eq_right_iff.mpr (fun h => absurd h hC), ite_eq_right_iff.mpr (fun h => absurd h hA_case)]
      have hP1 : uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' = ℓ₁ := by
        unfold uCaseP1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hC), ite_eq_right_iff.mpr (fun h => absurd h hA_case)]
      have hP2 : uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂' = ℓ₂' := by
        unfold uCaseP2
        rw [ite_eq_right_iff.mpr (fun h => absurd h hC), ite_eq_right_iff.mpr (fun h => absurd h hA_case)]
      rw [hg, hP1, hP2]
      have hc12'b : Nat.Coprime ℓ₁ ℓ₂' := (isAmpSet_eq_or_coprime hA h1 h2').resolve_left hA_case
      have hc11' : Nat.Coprime ℓ₁ ℓ₁' := hB_case.symm ▸ hc12
      refine ⟨hpos1', hpos1, hpos2', mul_comm ℓ₁ ℓ₁', ?_, ?_, dvd_mul_right ℓ₁' ℓ₂',
        dvd_mul_right ℓ₁ ℓ₁', dvd_mul_left ℓ₂' ℓ₂, hc12'b, hc11', hc12'.symm,
        isAmpSet_squarefree hA h1, hle1, hle2', ?_, hne11', hne22'⟩
      · rw [hB_case]
      · rw [hB_case]; exact dvd_mul_left ℓ₂ ℓ₁
      · calc (ℓ₁' : ℝ) * Real.sqrt (ℓ₁ : ℝ)
            ≤ (ℓ₁' : ℝ) * (ℓ₁ : ℝ) := mul_le_mul_of_nonneg_left (hsqrt_le ℓ₁) (Nat.cast_nonneg _)
          _ ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) :=
              mul_le_mul (by exact_mod_cast hle1') (by exact_mod_cast hle1) (Nat.cast_nonneg _) (by positivity)
          _ = 4 * (L : ℝ) ^ 2 := by ring

lemma deltaVal_eq_uCaseG_mul_deltaU
    {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {d d' : ℤ}
    (h1 : ℓ₁ ∈ Lset) (h2 : ℓ₂ ∈ Lset) (h1' : ℓ₁' ∈ Lset) (h2' : ℓ₂' ∈ Lset)
    (hc12 : Nat.Coprime ℓ₁ ℓ₂) (hc12' : Nat.Coprime ℓ₁' ℓ₂')
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂')) :
    deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ =
      (uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ) * deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ := by
  have hp := uCase_props hA h1 h2 h1' h2' hc12 hc12' hnc
  have he1 : ((ℓ₁ : ℤ) * (ℓ₁' : ℤ)) = (uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ) * (uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ) := by
    exact_mod_cast hp.2.2.2.1
  have he2 : ((ℓ₂ : ℤ) * (ℓ₂' : ℤ)) = (uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ) * (uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ) := by
    exact_mod_cast hp.2.2.2.2.1
  unfold deltaVal deltaU
  simp only [Nat.div_one, Nat.cast_one, mul_one]
  calc (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ)) * (ℓ₂ : ℤ) * (ℓ₂' : ℤ) -
        (d * (a₁ : ℤ) * (ℓ₂' : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)) * (ℓ₁ : ℤ) * (ℓ₁' : ℤ)
      = (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ)) * ((ℓ₂ : ℤ) * (ℓ₂' : ℤ)) -
        (d * (a₁ : ℤ) * (ℓ₂' : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)) * ((ℓ₁ : ℤ) * (ℓ₁' : ℤ)) := by ring
    _ = (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ)) *
          ((uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ) * (uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ)) -
        (d * (a₁ : ℤ) * (ℓ₂' : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)) *
          ((uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ) * (uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℤ)) := by rw [he1, he2]
    _ = _ := by ring

lemma coprime_md_of_innerSet_one
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hn₂ : n₂' ∈ n2Set b N 1 1 n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c) :
    Nat.Coprime (mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d) (ℓ₁ * n₁' * (ℓ₂ * n₂')) ∧
    Nat.Coprime d.natAbs (ℓ₁ * n₁' * (ℓ₂ * n₂')) := by
  obtain ⟨_, _, _, _, _, _, _, hcop_all, hcop12, hv⟩ := mem_innerSet_iff_ustar.mp hu
  have hmd : ((mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d : ℕ) : ℤ) * d =
      ((ℓ₁ * n₁' : ℕ) : ℤ) - ((ℓ₂ * n₂' : ℕ) : ℤ) := by
    have h := validM_mul_eq hv
    unfold mNum at h
    simpa only [Nat.div_one, mul_one] using h
  have hcop_l1_n2 : Nat.Coprime ℓ₁ n₂' :=
    (hcop_all.coprime_mul_left_right).coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)
  have hcop_l2_n1 : Nat.Coprime ℓ₂ n₁' :=
    ((hcop_all.coprime_mul_right_right).coprime_mul_left_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_n1_n2 : Nat.Coprime n₁' n₂' :=
    ((Finset.mem_filter.mp hn₂).2.coprime_mul_left_right).symm
  have hcop_XY : Nat.Coprime (ℓ₁ * n₁') (ℓ₂ * n₂') :=
    (hcop12.mul_right hcop_l1_n2).mul_left (hcop_l2_n1.symm.mul_right hcop_n1_n2)
  have haux : ∀ k : ℕ, (k : ℤ) ∣ ((ℓ₁ * n₁' : ℕ) : ℤ) - ((ℓ₂ * n₂' : ℕ) : ℤ) →
      Nat.Coprime k (ℓ₁ * n₁' * (ℓ₂ * n₂')) := by
    intro k hk
    refine Nat.coprime_of_dvd fun p hp hpk hpXY => ?_
    have hpdiff : (p : ℤ) ∣ ((ℓ₁ * n₁' : ℕ) : ℤ) - ((ℓ₂ * n₂' : ℕ) : ℤ) :=
      (Int.natCast_dvd_natCast.mpr hpk).trans hk
    rcases hp.dvd_mul.mp hpXY with hpX | hpY
    · have hpY : p ∣ ℓ₂ * n₂' := Int.natCast_dvd_natCast.mp
        (by simpa using dvd_sub (Int.natCast_dvd_natCast.mpr hpX) hpdiff)
      exact hp.not_dvd_one (hcop_XY.gcd_eq_one ▸ Nat.dvd_gcd hpX hpY)
    · have hpX : p ∣ ℓ₁ * n₁' := Int.natCast_dvd_natCast.mp
        (by simpa using dvd_add hpdiff (Int.natCast_dvd_natCast.mpr hpY))
      exact hp.not_dvd_one (hcop_XY.gcd_eq_one ▸ Nat.dvd_gcd hpX hpY)
  refine ⟨haux _ ⟨d, hmd.symm⟩, haux _ ?_⟩
  exact (Int.natAbs_dvd.mpr dvd_rfl).trans ⟨((mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d : ℕ) : ℤ), by linarith only [hmd]⟩

/-! Part 2: Zero-Delta Part (`deltaVal = 0`) -/

noncomputable def sumUStarZero (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (lam : ℝ) (ν : ℕ → ℂ) : ℂ :=
  sumTbPred b η L M N A Lset ϑ lam ν 1 1 1 1
    (fun u u' a₁ a₁' a₂ =>
      ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
      deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)

noncomputable def sumUStarNonzero (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (lam : ℝ) (ν : ℕ → ℂ) : ℂ :=
  sumTbPred b η L M N A Lset ϑ lam ν 1 1 1 1
    (fun u u' a₁ a₁' a₂ =>
      ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
      deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)

lemma sumUStar_one_eq_add (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (lam : ℝ) (ν : ℕ → ℂ) :
    sumUStar b η L M N A Lset ϑ lam ν 1 1 1 1 =
      sumUStarZero b η L M N A Lset ϑ lam ν + sumUStarNonzero b η L M N A Lset ϑ lam ν := by
  classical
  unfold sumUStar sumUStarZero sumUStarNonzero sumTbPred
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
    Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
  by_cases h1 : ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1)
  · by_cases h2 : deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0 <;> simp [h1, h2]
  · simp [h1]

private lemma norm_tbTerm_le_ustar (b n₁' n₂' : ℕ) (u u' : ℕ × ℕ × ℤ)
    (a₁ a₁' a₂ : ℕ) (ϑ : ℤ) (lam : ℝ) (ν : ℕ → ℂ) :
    ‖tbTerm b 1 1 1 1 n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν‖ ≤ (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 := by
  unfold tbTerm
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_eC, mul_one]
  nlinarith only [sq_nonneg (‖ν a₁‖ - ‖ν a₁'‖)]

private lemma deltaVal_swap_ustar (ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) (d d' : ℤ) (a₁ a₁' a₂ : ℕ) :
    deltaVal 1 1 ℓ₁' ℓ₂' ℓ₁ ℓ₂ d' d a₁' a₁ a₂ = - deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ := by
  unfold deltaVal; ring

private lemma sum_ite_one_le_indicator_ustar {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] (Q : Prop) [Decidable Q]
    (himp : ∀ x ∈ s, P x → Q)
    (huniq : ∀ x ∈ s, ∀ y ∈ s, P x → P y → x = y) :
    (∑ x ∈ s, if P x then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hex : ∃ x ∈ s, P x
  · obtain ⟨x₀, hx₀, hPx₀⟩ := hex
    rw [ite_eq_left_iff.mpr (fun h => absurd (himp x₀ hx₀ hPx₀) h)]
    have heq : (∑ x ∈ s, if P x then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single x₀]
      · exact ite_eq_left_iff.mpr (fun h => absurd hPx₀ h)
      · intro y hy hne
        exact ite_eq_right_iff.mpr (fun hPy => absurd (huniq y hy x₀ hx₀ hPy hPx₀) hne)
      · intro hnot; exact absurd hx₀ hnot
    exact le_of_eq heq
  · push Not at hex
    have hzero : (∑ x ∈ s, if P x then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => ite_eq_right_iff.mpr (fun hPx => absurd hPx (hex x hx))
    rw [hzero]
    split_ifs <;> norm_num

private lemma a1'_unique_ustar
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₁'' a₂ : ℕ} {d d' : ℤ}
    (hA : IsAmpSet L Lset)
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c)
    (hu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c)
    (hd1 : deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
    (hd2 : deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁'' a₂ = 0) :
    a₁' = a₁'' := by
  obtain ⟨hl1, hl2, _, _, _, _, _, _, _, _⟩ := mem_innerSet_iff_ustar.mp hu
  obtain ⟨hl1', _, _, _, _, _, _, _, _, hv'⟩ := mem_innerSet_iff_ustar.mp hu'
  have hd'_ne : d' ≠ 0 := hv'.1
  have hl1_ne : (ℓ₁ : ℤ) ≠ 0 := by have := isAmpSet_pos hA hl1; omega
  have hl1'_ne : (ℓ₁' : ℤ) ≠ 0 := by have := isAmpSet_pos hA hl1'; omega
  have hl2_ne : (ℓ₂ : ℤ) ≠ 0 := by have := isAmpSet_pos hA hl2; omega
  have hdiff : d' * ((a₁' : ℤ) - (a₁'' : ℤ)) * (ℓ₂ : ℤ) * (ℓ₁ : ℤ) * (ℓ₁' : ℤ) = 0 := by
    unfold deltaVal at hd1 hd2
    simp only [Nat.div_one, Nat.cast_one, mul_one] at hd1 hd2
    linarith only [hd1, hd2]
  have hsub : (a₁' : ℤ) - (a₁'' : ℤ) = 0 := by
    rcases mul_eq_zero.mp hdiff with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h hd'_ne
          · exact h
        · exact absurd h hl2_ne
      · exact absurd h hl1_ne
    · exact absurd h hl1'_ne
  omega

private lemma c_unique_ustar
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂' c₁ c₂ ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hc₁ : c₁ ∈ cSet b 1 1) (hc₂ : c₂ ∈ cSet b 1 1)
    (hu₁ : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c₁)
    (hu₂ : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c₂) :
    c₁ = c₂ := by
  have hlt₁ : c₁ < b * 1 * 1 := Finset.mem_range.mp (Finset.mem_filter.mp hc₁).1
  have hlt₂ : c₂ < b * 1 * 1 := Finset.mem_range.mp (Finset.mem_filter.mp hc₂).1
  have hm₁ := (mem_innerSet_iff_ustar.mp hu₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hm₂ := (mem_innerSet_iff_ustar.mp hu₂).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmod : c₁ ≡ c₂ [MOD b * 1 * 1] := hm₁.symm.trans hm₂
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  exact hmod

private lemma dvd_a2_of_deltaVal_zero_ustar
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {d d' : ℤ}
    (hA : IsAmpSet L Lset)
    (hn₂ : n₂' ∈ n2Set b N 1 1 n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c)
    (hu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c)
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (hdelta : deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0) :
    (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) ∨
    (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) ∨
    (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂) := by
  obtain ⟨hl1, hl2, _, _, _, _, _, _, hc12, _⟩ := mem_innerSet_iff_ustar.mp hu
  obtain ⟨hl1', hl2', _, _, _, _, _, _, hc12', _⟩ := mem_innerSet_iff_ustar.mp hu'
  have hcases := not_coprime_mul_pair_cases hA hl1 hl2 hl1' hl2' hc12 hc12' hnc
  by_cases hC : ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂
  · exact Or.inl hC
  · have hdel' : (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ)) * (ℓ₂ : ℤ) * (ℓ₂' : ℤ) -
        (d * (a₁ : ℤ) * (ℓ₂' : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)) * (ℓ₁ : ℤ) * (ℓ₁' : ℤ) = 0 := by
      unfold deltaVal at hdelta
      simpa only [Nat.div_one, Nat.cast_one, mul_one] using hdelta
    by_cases hA_case : ℓ₁ = ℓ₂'
    · right; left
      refine ⟨hA_case, ?_⟩
      have hne : ℓ₁' ≠ ℓ₂ := fun h => hC ⟨hA_case, h⟩
      have hl1_ne : (ℓ₁ : ℤ) ≠ 0 := by have := isAmpSet_pos hA hl1; omega
      have hcancel : (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ)) * (ℓ₂ : ℤ) -
          (d * (a₁ : ℤ) * (ℓ₁ : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)) * (ℓ₁' : ℤ) = 0 := by
        apply mul_left_cancel₀ hl1_ne
        rw [mul_zero]
        rw [← hA_case] at hdel'
        linarith only [hdel']
      have hdivZ : (ℓ₁' : ℤ) ∣ (a₂ : ℤ) * d' * (ℓ₁ : ℤ) * (ℓ₂ : ℤ) := by
        refine ⟨(a₂ : ℤ) * d * (ℓ₂ : ℤ) - (d * (a₁ : ℤ) * (ℓ₁ : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)), ?_⟩
        linarith only [hcancel]
      have hdivN : ℓ₁' ∣ a₂ * (d'.natAbs * ℓ₁ * ℓ₂) := by
        have hna := Int.natAbs_dvd_natAbs.mpr hdivZ
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hna
        convert hna using 1; ring
      have hc_d' : Nat.Coprime ℓ₁' d'.natAbs :=
        ((coprime_md_of_innerSet_one hn₂ hu').2.coprime_dvd_right
          ((dvd_mul_right ℓ₁' n₁').trans (dvd_mul_right _ _))).symm
      have hc_l1 : Nat.Coprime ℓ₁' ℓ₁ := hA_case.symm ▸ hc12'
      have hc_l2 : Nat.Coprime ℓ₁' ℓ₂ := (isAmpSet_eq_or_coprime hA hl1' hl2).resolve_left hne
      exact ((hc_d'.mul_right hc_l1).mul_right hc_l2).dvd_of_dvd_mul_right hdivN
    · right; right
      have hB_case : ℓ₁' = ℓ₂ := by
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hA_case
        · exact h
      refine ⟨hB_case, ?_⟩
      have hl2_ne : (ℓ₂ : ℤ) ≠ 0 := by have := isAmpSet_pos hA hl2; omega
      have hcancel : (a₂ : ℤ) * (d * (ℓ₂ : ℤ) - d' * (ℓ₁ : ℤ)) * (ℓ₂' : ℤ) -
          (d * (a₁ : ℤ) * (ℓ₂' : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)) * (ℓ₁ : ℤ) = 0 := by
        apply mul_left_cancel₀ hl2_ne
        rw [mul_zero]
        rw [hB_case] at hdel'
        linarith only [hdel']
      have hdivZ : (ℓ₁ : ℤ) ∣ (a₂ : ℤ) * d * (ℓ₂ : ℤ) * (ℓ₂' : ℤ) := by
        refine ⟨(a₂ : ℤ) * d' * (ℓ₂' : ℤ) + (d * (a₁ : ℤ) * (ℓ₂' : ℤ) - d' * (a₁' : ℤ) * (ℓ₂ : ℤ)), ?_⟩
        linarith only [hcancel]
      have hdivN : ℓ₁ ∣ a₂ * (d.natAbs * ℓ₂ * ℓ₂') := by
        have hna := Int.natAbs_dvd_natAbs.mpr hdivZ
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hna
        convert hna using 1; ring
      have hc_d : Nat.Coprime ℓ₁ d.natAbs :=
        ((coprime_md_of_innerSet_one hn₂ hu).2.coprime_dvd_right
          ((dvd_mul_right ℓ₁ n₁').trans (dvd_mul_right _ _))).symm
      have hc_l2' : Nat.Coprime ℓ₁ ℓ₂' := (isAmpSet_eq_or_coprime hA hl1 hl2').resolve_left hA_case
      exact ((hc_d.mul_right hc12).mul_right hc_l2').dvd_of_dvd_mul_right hdivN

private lemma mNum_one_ne_zero_of_validM
    {b η : ℕ} {M : ℝ} {n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hv : validM b η M 1 1 1 1 n₁' n₂' c ℓ₁ ℓ₂ d) :
    mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ ≠ 0 := by
  have hm := validM_mul_eq hv
  have hm_pos : 1 ≤ mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d := dyadic_pos hv.2.2.2.1
  have hne1 : ((mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d : ℕ) : ℤ) ≠ 0 := by omega
  rw [← hm]
  exact mul_ne_zero hne1 hv.1

private lemma mNum_one_natAbs_le
    {b L : ℕ} {N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂' ℓ₁ ℓ₂ : ℕ}
    (hN : 1 ≤ N) (hA : IsAmpSet L Lset)
    (hn₁ : n₁' ∈ n1Set b N ϑ 1 1) (hn₂ : n₂' ∈ n2Set b N 1 1 n₁')
    (hℓ₁ : ℓ₁ ∈ Lset) (hℓ₂ : ℓ₂ ∈ Lset) :
    ((mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂).natAbs : ℝ) ≤ 2 * (L : ℝ) * N := by
  have hn1_le : (n₁' : ℝ) ≤ N := by
    have h := dyadic_le (by positivity) (Finset.mem_filter.mp hn₁).1
    simpa only [mul_one, Nat.cast_one, div_one] using h
  have hn2_le : (n₂' : ℝ) ≤ N := by
    have h := dyadic_le (by positivity) (Finset.mem_filter.mp hn₂).1
    simpa only [mul_one, Nat.cast_one, div_one] using h
  have hl1_le : (ℓ₁ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₁ hℓ₁).2.1
  have hl2_le : (ℓ₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (hA.2 ℓ₂ hℓ₂).2.1
  have h1 : ((ℓ₁ * n₁' : ℕ) : ℝ) ≤ 2 * (L : ℝ) * N := by
    push_cast; exact mul_le_mul hl1_le hn1_le (Nat.cast_nonneg _) (by positivity)
  have h2 : ((ℓ₂ * n₂' : ℕ) : ℝ) ≤ 2 * (L : ℝ) * N := by
    push_cast; exact mul_le_mul hl2_le hn2_le (Nat.cast_nonneg _) (by positivity)
  have hna : (mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂).natAbs ≤ max (ℓ₁ * n₁') (ℓ₂ * n₂') := by
    unfold mNum; simp only [Nat.div_one, mul_one]; omega
  exact (by exact_mod_cast hna : ((mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂).natAbs : ℝ) ≤
    max ((ℓ₁ * n₁' : ℕ) : ℝ) ((ℓ₂ * n₂' : ℕ) : ℝ)).trans (max_le h1 h2)

private lemma sum_signed_divisors_le_ustar (s : Finset ℤ) (k : ℤ)
    {C_div δ B : ℝ} (hC : 0 ≤ C_div) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((n.divisors).card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    (hkB : (k.natAbs : ℝ) ≤ B) :
    (∑ d ∈ s, if k ≠ 0 ∧ d ∣ k then (1 : ℝ) else 0) ≤ 2 * C_div * B ^ δ := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
    positivity
  · have hpos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
    have hsub : s.filter (fun d => k ≠ 0 ∧ d ∣ k) ⊆
        (k.natAbs.divisors).image (fun n : ℕ => (n : ℤ)) ∪
        (k.natAbs.divisors).image (fun n : ℕ => -(n : ℤ)) := by
      intro d hd
      have hdk : d ∣ k := (Finset.mem_filter.mp hd).2.2
      have hmem : d.natAbs ∈ k.natAbs.divisors :=
        Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hdk, Int.natAbs_ne_zero.mpr hk0⟩
      by_cases hnn : 0 ≤ d
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d.natAbs, hmem, Int.natAbs_of_nonneg hnn⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d.natAbs, hmem, by omega⟩)
    have hcard : (s.filter (fun d => k ≠ 0 ∧ d ∣ k)).card ≤ 2 * k.natAbs.divisors.card := by
      calc (s.filter (fun d => k ≠ 0 ∧ d ∣ k)).card
          ≤ ((k.natAbs.divisors).image (fun n : ℕ => (n : ℤ)) ∪
              (k.natAbs.divisors).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_le_card hsub
        _ ≤ ((k.natAbs.divisors).image (fun n : ℕ => (n : ℤ))).card +
              ((k.natAbs.divisors).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_union_le _ _
        _ ≤ k.natAbs.divisors.card + k.natAbs.divisors.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * k.natAbs.divisors.card := by omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcardR : ((s.filter (fun d => k ≠ 0 ∧ d ∣ k)).card : ℝ) ≤
        2 * (k.natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
    have hbound := hdiv k.natAbs hpos
    have hrpow : (k.natAbs : ℝ) ^ δ ≤ B ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hkB hδ
    have hstep : 2 * (C_div * (k.natAbs : ℝ) ^ δ) ≤ 2 * C_div * B ^ δ := by nlinarith only [hC, hrpow]
    linarith only [hcardR, hbound, hstep]

private lemma sumUStarZero_inner_count
    {b η L : ℕ} {M N A ε C_d : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂' a₁ a₂ : ℕ}
    (hε : 0 < ε) (hC_pos : 0 < C_d)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((n.divisors).card : ℝ) ≤ C_d * (n : ℝ) ^ (ε / 3))
    (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hA : IsAmpSet L Lset)
    (hn₁ : n₁' ∈ n1Set b N ϑ 1 1) (hn₂ : n₂' ∈ n2Set b N 1 1 n₁')
    (ha₂ : a₂ ∈ dyadic A) :
    let DR := dRange (dMax L M N / (1 * 1))
    ∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
      ∑ d ∈ DR, ∑ d' ∈ DR, ∑ c ∈ cSet b 1 1, ∑ a₁' ∈ dyadic A,
        (if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
            (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
            ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
            deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
         then (1 : ℝ) else 0) ≤
      48 * C_d ^ 3 * (2 * (L : ℝ) * N * A) ^ ε * (L : ℝ) ^ 2 := by
  classical
  dsimp only
  set DR := dRange (dMax L M N / (1 * 1))
  set B : ℝ := 2 * (L : ℝ) * N * A
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have h2LN_le_B : 2 * (L : ℝ) * N ≤ B := by
    dsimp [B]
    have hnn : 0 ≤ 2 * (L : ℝ) * N := by positivity
    nlinarith only [hA_ge1, hnn]
  have ha2_pos : 1 ≤ a₂ := dyadic_pos ha₂
  have ha2_le_B : (a₂ : ℝ) ≤ B := by
    have h1 : (a₂ : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₂
    have h2 : 1 ≤ 2 * (L : ℝ) * N := by nlinarith only [hL1, hN]
    dsimp [B]; nlinarith only [h1, h2, hA_ge1]
  have hCd1 : 1 ≤ C_d := by simpa using hdiv 1 le_rfl
  have hK_le : ∀ ℓ₁ ∈ Lset, ∀ ℓ₂ ∈ Lset, ∀ ℓ₁' ∈ Lset, ∀ ℓ₂' ∈ Lset,
      (∑ d ∈ DR, ∑ d' ∈ DR, ∑ c ∈ cSet b 1 1, ∑ a₁' ∈ dyadic A,
        if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
            (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
            ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
            deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
        then (1 : ℝ) else 0) ≤
      (if ((ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) ∨ (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) ∨ (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂))
        then (1 : ℝ) else 0) * (4 * C_d ^ 2 * B ^ (2 * ε / 3)) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ ℓ₁' hℓ₁' ℓ₂' hℓ₂'
    set Q_ℓ : Prop := (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) ∨ (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) ∨ (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂)
    have hca : ∀ d d',
        (∑ c ∈ cSet b 1 1, ∑ a₁' ∈ dyadic A,
          if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
              (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
              ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
              deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
          then (1 : ℝ) else 0) ≤
        (if Q_ℓ then (1 : ℝ) else 0) *
          (if (mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂) then (1 : ℝ) else 0) *
          (if (mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂') then (1 : ℝ) else 0) := by
      intro d d'
      have ha1' : ∀ c ∈ cSet b 1 1,
          (∑ a₁' ∈ dyadic A,
            if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
                (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
                ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
                deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
            then (1 : ℝ) else 0) ≤
          if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
              (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧ Q_ℓ)
          then 1 else 0 := by
        intro c _
        refine sum_ite_one_le_indicator_ustar _ _ _ ?_ ?_
        · intro a₁' _ hP
          exact ⟨hP.1, hP.2.1, dvd_a2_of_deltaVal_zero_ustar hA hn₂ hP.1 hP.2.1 hP.2.2.1 hP.2.2.2⟩
        · intro x _ y _ hx hy
          exact a1'_unique_ustar hA hx.1 hx.2.1 hx.2.2.2 hy.2.2.2
      have hc_le :
          (∑ c ∈ cSet b 1 1,
            if ((ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
                (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧ Q_ℓ)
            then (1 : ℝ) else 0) ≤
          if (Q_ℓ ∧ (mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂) ∧
              (mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂'))
          then 1 else 0 := by
        refine sum_ite_one_le_indicator_ustar _ _ _ ?_ ?_
        · intro c _ hQ
          have hv := (mem_innerSet_iff_ustar.mp hQ.1).2.2.2.2.2.2.2.2.2
          have hv' := (mem_innerSet_iff_ustar.mp hQ.2.1).2.2.2.2.2.2.2.2.2
          exact ⟨hQ.2.2, ⟨mNum_one_ne_zero_of_validM hv, hv.2.1⟩,
            ⟨mNum_one_ne_zero_of_validM hv', hv'.2.1⟩⟩
        · intro c₁ hc₁ c₂ hc₂ h1 h2
          exact c_unique_ustar hc₁ hc₂ h1.1 h2.1
      refine ((Finset.sum_le_sum ha1').trans hc_le).trans (le_of_eq ?_)
      by_cases h1 : Q_ℓ <;>
        by_cases h2 : (mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂) <;>
        by_cases h3 : (mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂') <;>
        simp [h1, h2, h3]
    have hd1 := sum_signed_divisors_le_ustar DR (mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂)
      hC_pos.le (by linarith only [hε]) hB_pos.le hdiv
      ((mNum_one_natAbs_le hN hA hn₁ hn₂ hℓ₁ hℓ₂).trans h2LN_le_B)
    have hd2 := sum_signed_divisors_le_ustar DR (mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂')
      hC_pos.le (by linarith only [hε]) hB_pos.le hdiv
      ((mNum_one_natAbs_le hN hA hn₁ hn₂ hℓ₁' hℓ₂').trans h2LN_le_B)
    have hpow2 : B ^ (ε / 3) * B ^ (ε / 3) = B ^ (2 * ε / 3) := by
      rw [← Real.rpow_add hB_pos]; congr 1; ring
    calc
      _ ≤ ∑ d ∈ DR, ∑ d' ∈ DR,
            (if Q_ℓ then (1 : ℝ) else 0) *
            (if (mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂) then (1 : ℝ) else 0) *
            (if (mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂') then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ => hca d d'
      _ = (if Q_ℓ then (1 : ℝ) else 0) *
            ((∑ d ∈ DR, if (mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ ≠ 0 ∧ d ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂) then (1 : ℝ) else 0) *
             (∑ d' ∈ DR, if (mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' ≠ 0 ∧ d' ∣ mNum 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂') then (1 : ℝ) else 0)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ (if Q_ℓ then (1 : ℝ) else 0) * ((2 * C_d * B ^ (ε / 3)) * (2 * C_d * B ^ (ε / 3))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hd1 hd2
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity))
            (by split_ifs <;> norm_num)
      _ = (if Q_ℓ then (1 : ℝ) else 0) * (4 * C_d ^ 2 * B ^ (2 * ε / 3)) := by
          rw [show (2 * C_d * B ^ (ε / 3)) * (2 * C_d * B ^ (ε / 3)) =
            4 * C_d ^ 2 * (B ^ (ε / 3) * B ^ (ε / 3)) by ring, hpow2]
  have hcardL : (Lset.card : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast isAmpSet_card_le hA
  have hdiv_a2 : ((Lset.filter (fun ℓ => ℓ ∣ a₂)).card : ℝ) ≤ C_d * B ^ (ε / 3) := by
    have hsub : Lset.filter (fun ℓ => ℓ ∣ a₂) ⊆ a₂.divisors := fun ℓ hℓ =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hℓ).2, by omega⟩
    have hc : ((Lset.filter (fun ℓ => ℓ ∣ a₂)).card : ℝ) ≤ (a₂.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hc.trans ((hdiv a₂ ha2_pos).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ha2_le_B (by linarith only [hε])) hC_pos.le))
  have hcnt_ell :
      (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
        if ((ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) ∨ (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) ∨ (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂))
        then (1 : ℝ) else 0) ≤
      12 * C_d * B ^ (ε / 3) * (L : ℝ) ^ 2 := by
    have hsplit_or :
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          if ((ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) ∨ (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) ∨ (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂))
          then (1 : ℝ) else 0) ≤
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          if (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) then (1 : ℝ) else 0) +
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          if (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) then (1 : ℝ) else 0) +
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          if (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂) then (1 : ℝ) else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
      split_ifs <;> first | (norm_num; done) | tauto
    have hcaseC :
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          if (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) then (1 : ℝ) else 0) ≤ 4 * (L : ℝ) ^ 2 := by
      have h1 : ∀ ℓ₁ ∈ Lset, ∀ ℓ₂ ∈ Lset,
          (∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, if (ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) then (1 : ℝ) else 0) ≤ 1 := by
        intro ℓ₁ _ ℓ₂ _
        calc _ ≤ ∑ ℓ₁' ∈ Lset, if ℓ₁' = ℓ₂ then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun ℓ₁' _ => ?_
              refine sum_ite_one_le_indicator_ustar _ _ _ (fun _ _ h => h.2) (fun x _ y _ hx hy => hx.1.symm.trans hy.1)
          _ ≤ if True then (1 : ℝ) else 0 :=
              sum_ite_one_le_indicator_ustar _ _ _ (fun _ _ _ => trivial) (fun x _ y _ hx hy => hx.trans hy.symm)
          _ = 1 := by simp
      calc _ ≤ ∑ _ℓ₁ ∈ Lset, ∑ _ℓ₂ ∈ Lset, (1 : ℝ) :=
            Finset.sum_le_sum fun ℓ₁ h1' => Finset.sum_le_sum fun ℓ₂ h2' => h1 ℓ₁ h1' ℓ₂ h2'
        _ = (Lset.card : ℝ) * (Lset.card : ℝ) := by simp
        _ ≤ (2 * (L : ℝ)) * (2 * (L : ℝ)) := mul_le_mul hcardL hcardL (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (L : ℝ) ^ 2 := by ring
    have hcaseA :
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          if (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) then (1 : ℝ) else 0) ≤ 4 * C_d * B ^ (ε / 3) * (L : ℝ) ^ 2 := by
      have h1 : ∀ ℓ₁ ∈ Lset, ∀ ℓ₂ ∈ Lset, ∀ ℓ₁' ∈ Lset,
          (∑ ℓ₂' ∈ Lset, if (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) then (1 : ℝ) else 0) ≤
            if ℓ₁' ∣ a₂ then (1 : ℝ) else 0 := fun ℓ₁ _ _ _ ℓ₁' _ =>
        sum_ite_one_le_indicator_ustar _ _ _ (fun _ _ h => h.2) (fun x _ y _ hx hy => hx.1.symm.trans hy.1)
      calc _ ≤ ∑ _ℓ₁ ∈ Lset, ∑ _ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, if ℓ₁' ∣ a₂ then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun ℓ₁ h1' => Finset.sum_le_sum fun ℓ₂ h2' =>
              Finset.sum_le_sum fun ℓ₁' h1'' => h1 ℓ₁ h1' ℓ₂ h2' ℓ₁' h1''
        _ = (Lset.card : ℝ) * (Lset.card : ℝ) * ((Lset.filter (fun ℓ => ℓ ∣ a₂)).card : ℝ) := by
            simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
        _ ≤ ((2 * (L : ℝ)) * (2 * (L : ℝ))) * (C_d * B ^ (ε / 3)) :=
            mul_le_mul (mul_le_mul hcardL hcardL (Nat.cast_nonneg _) (by positivity))
              hdiv_a2 (Nat.cast_nonneg _) (by positivity)
        _ = 4 * C_d * B ^ (ε / 3) * (L : ℝ) ^ 2 := by ring
    have hcaseB :
        (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          if (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂) then (1 : ℝ) else 0) ≤ 4 * C_d * B ^ (ε / 3) * (L : ℝ) ^ 2 := by
      have h1 : ∀ ℓ₁ ∈ Lset, ∀ ℓ₂ ∈ Lset,
          (∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset, if (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂) then (1 : ℝ) else 0) ≤
            (Lset.card : ℝ) * (if ℓ₁ ∣ a₂ then (1 : ℝ) else 0) := by
        intro ℓ₁ _ ℓ₂ _
        rw [Finset.sum_comm]
        calc _ ≤ ∑ _ℓ₂' ∈ Lset, if ℓ₁ ∣ a₂ then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun _ _ =>
                sum_ite_one_le_indicator_ustar _ _ _ (fun _ _ h => h.2) (fun x _ y _ hx hy => hx.1.trans hy.1.symm)
          _ = (Lset.card : ℝ) * (if ℓ₁ ∣ a₂ then (1 : ℝ) else 0) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ ∑ ℓ₁ ∈ Lset, ∑ _ℓ₂ ∈ Lset, (Lset.card : ℝ) * (if ℓ₁ ∣ a₂ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun ℓ₁ h1' => Finset.sum_le_sum fun ℓ₂ h2' => h1 ℓ₁ h1' ℓ₂ h2'
        _ = (Lset.card : ℝ) * (Lset.card : ℝ) * ((Lset.filter (fun ℓ => ℓ ∣ a₂)).card : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_filter, mul_one]; ring
        _ ≤ ((2 * (L : ℝ)) * (2 * (L : ℝ))) * (C_d * B ^ (ε / 3)) :=
            mul_le_mul (mul_le_mul hcardL hcardL (Nat.cast_nonneg _) (by positivity))
              hdiv_a2 (Nat.cast_nonneg _) (by positivity)
        _ = 4 * C_d * B ^ (ε / 3) * (L : ℝ) ^ 2 := by ring
    have hB_ge1 : 1 ≤ B := by
      dsimp [B]; have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hN) hA_ge1
      linarith only [this]
    have hBrpow_ge1 : 1 ≤ B ^ (ε / 3) := Real.one_le_rpow hB_ge1 (by linarith only [hε])
    have hCdB_ge1 : 1 ≤ C_d * B ^ (ε / 3) := one_le_mul_of_one_le_of_one_le hCd1 hBrpow_ge1
    have hcaseC' : 4 * (L : ℝ) ^ 2 ≤ 4 * C_d * B ^ (ε / 3) * (L : ℝ) ^ 2 := by
      have hnn : 0 ≤ 4 * (L : ℝ) ^ 2 := by positivity
      nlinarith only [hCdB_ge1, hnn]
    linarith only [hsplit_or, hcaseC, hcaseC', hcaseA, hcaseB]
  have hpow3 : B ^ (ε / 3) * B ^ (2 * ε / 3) = B ^ ε := by
    rw [← Real.rpow_add hB_pos]; congr 1; ring
  calc
    _ ≤ ∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          (if ((ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) ∨ (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) ∨ (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂))
            then (1 : ℝ) else 0) * (4 * C_d ^ 2 * B ^ (2 * ε / 3)) :=
        Finset.sum_le_sum fun ℓ₁ h1 => Finset.sum_le_sum fun ℓ₂ h2 =>
          Finset.sum_le_sum fun ℓ₁' h1' => Finset.sum_le_sum fun ℓ₂' h2' =>
            hK_le ℓ₁ h1 ℓ₂ h2 ℓ₁' h1' ℓ₂' h2'
    _ = (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
          if ((ℓ₁ = ℓ₂' ∧ ℓ₁' = ℓ₂) ∨ (ℓ₁ = ℓ₂' ∧ ℓ₁' ∣ a₂) ∨ (ℓ₁' = ℓ₂ ∧ ℓ₁ ∣ a₂))
          then (1 : ℝ) else 0) * (4 * C_d ^ 2 * B ^ (2 * ε / 3)) := by
        simp_rw [← Finset.sum_mul]
    _ ≤ (12 * C_d * B ^ (ε / 3) * (L : ℝ) ^ 2) * (4 * C_d ^ 2 * B ^ (2 * ε / 3)) :=
        mul_le_mul_of_nonneg_right hcnt_ell (by positivity)
    _ = 48 * C_d ^ 3 * (B ^ (ε / 3) * B ^ (2 * ε / 3)) * (L : ℝ) ^ 2 := by ring
    _ = 48 * C_d ^ 3 * B ^ ε * (L : ℝ) ^ 2 := by rw [hpow3]

lemma sumUStarZero_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ) (ν : ℕ → ℂ),
      1 ≤ b → 1 ≤ η → 1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 →
      IsAmpSet L Lset →
      ‖sumUStarZero b η L M N A Lset ϑ lam ν‖ ≤
        C * ((2 * (L : ℝ) * N * A) ^ ε) * (l2Norm (dyadic A) ν) ^ 2 *
          (A * (L : ℝ) ^ 2 * N ^ 2) := by
  classical
  obtain ⟨C_d, hC_pos, hdiv⟩ := divisor_bound (ε / 3) (by linarith only [hε])
  refine ⟨48 * C_d ^ 3, by positivity, ?_⟩
  intro b η L M N A Lset ϑ lam ν _hb _hη _hM hN hA_ge1 _hϑ hA
  have htri :
      ‖sumUStarZero b η L M N A Lset ϑ lam ν‖ ≤
      ∑ n₁' ∈ n1Set b N ϑ 1 1,
      ∑ n₂' ∈ n2Set b N 1 1 n₁',
      ∑ c ∈ cSet b 1 1,
      ∑ a₂ ∈ dyadic A,
      ∑ u ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c,
      ∑ u' ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c,
      ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
            deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
        then ‖ν a₁‖ ^ 2 else 0 := by
    unfold sumUStarZero sumTbPred
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁' _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂' _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_)
    set S := innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c
    have hsym :
        (∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁'‖ ^ 2 else 0) =
        ∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
      have hiff :
          (¬ Nat.Coprime (u'.1 * u.1) (u'.2.1 * u.2.1) ∧
            deltaVal 1 1 u'.1 u'.2.1 u.1 u.2.1 u'.2.2 u.2.2 a₁' a₁ a₂ = 0) ↔
          (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
            deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0) := by
        rw [mul_comm u'.1 u.1, mul_comm u'.2.1 u.2.1, deltaVal_swap_ustar]
        simp
      simp [hiff]
    have hfin :
        (∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 else 0) =
        ∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0 := by
      have hsplit :
          (∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 else 0) =
          ((∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
              if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                  deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
              then ‖ν a₁‖ ^ 2 else 0) +
           (∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
              if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                  deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
              then ‖ν a₁'‖ ^ 2 else 0)) / 2 := by
        simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hsplit, hsym]; ring
    calc
      _ ≤ ∑ u ∈ S, ∑ u' ∈ S, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then (‖ν a₁‖ ^ 2 + ‖ν a₁'‖ ^ 2) / 2 else 0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁' _ => ?_)
        split_ifs
        · exact norm_tbTerm_le_ustar b n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν
        · rw [norm_zero]
      _ = _ := hfin
  set M0 : ℝ := 48 * C_d ^ 3 * (2 * (L : ℝ) * N * A) ^ ε * (l2Norm (dyadic A) ν) ^ 2 * (A * (L : ℝ) ^ 2)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hA.1
  have hM0_nn : 0 ≤ M0 := by dsimp [M0]; positivity
  have hinner : ∀ n₁' ∈ n1Set b N ϑ 1 1, ∀ n₂' ∈ n2Set b N 1 1 n₁',
      (∑ c ∈ cSet b 1 1, ∑ a₂ ∈ dyadic A,
        ∑ u ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c,
        ∑ u' ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c,
        ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
          if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
              deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
          then ‖ν a₁‖ ^ 2 else 0) ≤ M0 := by
    intro n₁' hn₁ n₂' hn₂
    set DR := dRange (dMax L M N / (1 * 1))
    set U0 := Lset ×ˢ Lset ×ˢ DR
    set S : ℕ → Finset (ℕ × ℕ × ℤ) := fun c => innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c
    have hS_sub : ∀ c, S c ⊆ U0 := fun c u hu => by
      rcases u with ⟨ℓ₁, ℓ₂, d⟩
      obtain ⟨h1, h2, h3, _⟩ := mem_innerSet_iff_ustar.mp hu
      exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩
    have hS_eq : ∀ (c : ℕ) (f : (ℕ × ℕ × ℤ) → ℝ),
        ∑ u ∈ S c, f u = ∑ u ∈ U0, if u ∈ S c then f u else 0 := fun c f => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp only [Finset.mem_filter]; exact ⟨fun hu => ⟨hS_sub c hu, hu⟩, And.right⟩
    have hrew :
        (∑ c ∈ cSet b 1 1, ∑ a₂ ∈ dyadic A,
          ∑ u ∈ S c, ∑ u' ∈ S c, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁‖ ^ 2 else 0) =
        ∑ a₂ ∈ dyadic A, ∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2 *
          (∑ ℓ₁ ∈ Lset, ∑ ℓ₂ ∈ Lset, ∑ ℓ₁' ∈ Lset, ∑ ℓ₂' ∈ Lset,
            ∑ d ∈ DR, ∑ d' ∈ DR, ∑ c ∈ cSet b 1 1, ∑ a₁' ∈ dyadic A,
              if ((ℓ₁, ℓ₂, d) ∈ S c ∧ (ℓ₁', ℓ₂', d') ∈ S c ∧
                  ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂') ∧
                  deltaVal 1 1 ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ = 0)
              then (1 : ℝ) else 0) := by
      have h1 : ∀ c a₂,
          (∑ u ∈ S c, ∑ u' ∈ S c, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
            if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁‖ ^ 2 else 0) =
          ∑ a₁ ∈ dyadic A, ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁' ∈ dyadic A,
            if (u ∈ S c ∧ u' ∈ S c ∧ ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁‖ ^ 2 else 0 := by
        intro c a₂
        rw [hS_eq c]
        have heq1 :
            (∑ u ∈ U0, if u ∈ S c then
                ∑ u' ∈ S c, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
                  if (¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                      deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
                  then ‖ν a₁‖ ^ 2 else 0
              else 0) =
            ∑ u ∈ U0, ∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
              if (u ∈ S c ∧ u' ∈ S c ∧ ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                  deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
              then ‖ν a₁‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ S c
          · rw [ite_eq_left_iff.mpr (fun h => absurd hu h), hS_eq c]
            refine Finset.sum_congr rfl fun u' _ => ?_
            by_cases hu' : u' ∈ S c
            · rw [ite_eq_left_iff.mpr (fun h => absurd hu' h)]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [hu, hu']
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hu')]
              exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hu']).symm
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hu)]
            exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hu]).symm
        rw [heq1]
        have hswap_a1 : ∀ u ∈ U0,
            (∑ u' ∈ U0, ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
              if (u ∈ S c ∧ u' ∈ S c ∧ ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                  deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
              then ‖ν a₁‖ ^ 2 else 0) =
            ∑ a₁ ∈ dyadic A, ∑ u' ∈ U0, ∑ a₁' ∈ dyadic A,
              if (u ∈ S c ∧ u' ∈ S c ∧ ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                  deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
              then ‖ν a₁‖ ^ 2 else 0 := fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap_a1, Finset.sum_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      have hmove :
          (∑ u ∈ U0, ∑ c ∈ cSet b 1 1, ∑ u' ∈ U0, ∑ a₁' ∈ dyadic A,
            if (u ∈ S c ∧ u' ∈ S c ∧ ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁‖ ^ 2 else 0) =
          ∑ u ∈ U0, ∑ u' ∈ U0, ∑ c ∈ cSet b 1 1, ∑ a₁' ∈ dyadic A,
            if (u ∈ S c ∧ u' ∈ S c ∧ ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧
                deltaVal 1 1 u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)
            then ‖ν a₁‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hmove]
      dsimp only [U0]
      simp_rw [Finset.sum_product]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ₁' _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ₂' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁' _ => ?_
      split_ifs <;> ring
    rw [hrew]
    set K0 : ℝ := 48 * C_d ^ 3 * (2 * (L : ℝ) * N * A) ^ ε * (L : ℝ) ^ 2
    have hK0_nn : 0 ≤ K0 := by dsimp [K0]; positivity
    calc
      _ ≤ ∑ _a₂ ∈ dyadic A, ∑ a₁ ∈ dyadic A, ‖ν a₁‖ ^ 2 * K0 :=
          Finset.sum_le_sum fun a₂ ha₂ => Finset.sum_le_sum fun a₁ _ =>
            mul_le_mul_of_nonneg_left
              (sumUStarZero_inner_count hε hC_pos hdiv hN hA_ge1 hA hn₁ hn₂ ha₂) (sq_nonneg _)
      _ = ((dyadic A).card : ℝ) * ((l2Norm (dyadic A) ν) ^ 2 * K0) := by
          simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, l2Norm_sq]; ring
      _ ≤ A * ((l2Norm (dyadic A) ν) ^ 2 * K0) :=
          mul_le_mul_of_nonneg_right (dyadic_card_le (by linarith only [hA_ge1]))
            (mul_nonneg (sq_nonneg _) hK0_nn)
      _ = M0 := by dsimp [M0, K0]; ring
  have hcard_n1 : ((n1Set b N ϑ 1 1).card : ℝ) ≤ N := by
    have hsub : (n1Set b N ϑ 1 1).card ≤ (dyadic (N / ((1 * 1 : ℕ) : ℝ))).card :=
      Finset.card_filter_le _ _
    have h1 : ((n1Set b N ϑ 1 1).card : ℝ) ≤ ((dyadic (N / ((1 * 1 : ℕ) : ℝ))).card : ℝ) := by
      exact_mod_cast hsub
    simpa only [mul_one, Nat.cast_one, div_one] using h1.trans (dyadic_card_le (by positivity))
  have hcard_n2 : ∀ n₁' : ℕ, ((n2Set b N 1 1 n₁').card : ℝ) ≤ N := fun n₁' => by
    have hsub : (n2Set b N 1 1 n₁').card ≤ (dyadic (N / ((1 * 1 : ℕ) : ℝ))).card :=
      Finset.card_filter_le _ _
    have h1 : ((n2Set b N 1 1 n₁').card : ℝ) ≤ ((dyadic (N / ((1 * 1 : ℕ) : ℝ))).card : ℝ) := by
      exact_mod_cast hsub
    simpa only [mul_one, Nat.cast_one, div_one] using h1.trans (dyadic_card_le (by positivity))
  calc
    ‖sumUStarZero b η L M N A Lset ϑ lam ν‖
      ≤ ∑ n₁' ∈ n1Set b N ϑ 1 1, ∑ _n₂' ∈ n2Set b N 1 1 n₁', M0 :=
        htri.trans (Finset.sum_le_sum fun n₁' hn₁ => Finset.sum_le_sum fun n₂' hn₂ =>
          hinner n₁' hn₁ n₂' hn₂)
    _ = ∑ n₁' ∈ n1Set b N ϑ 1 1, ((n2Set b N 1 1 n₁').card : ℝ) * M0 :=
        Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _n₁' ∈ n1Set b N ϑ 1 1, N * M0 :=
        Finset.sum_le_sum fun n₁' _ => mul_le_mul_of_nonneg_right (hcard_n2 n₁') hM0_nn
    _ = ((n1Set b N ϑ 1 1).card : ℝ) * (N * M0) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (N * M0) := mul_le_mul_of_nonneg_right hcard_n1 (mul_nonneg (by linarith only [hN]) hM0_nn)
    _ = 48 * C_d ^ 3 * ((2 * (L : ℝ) * N * A) ^ ε) * (l2Norm (dyadic A) ν) ^ 2 *
          (A * (L : ℝ) ^ 2 * N ^ 2) := by dsimp [M0]; ring

/-! Part 3: Phase Reciprocity, Congruence Reduction, and Total Variation -/

private lemma invVal_mul_right_modEq {a c q : ℕ} (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) (hc : Nat.Coprime c q) :
    invVal a q ≡ c * invVal (a * c) q [MOD q] := by
  have h1 : a * invVal a q ≡ 1 [MOD q] := invVal_mul_modEq hq ha
  have h2 : a * (c * invVal (a * c) q) ≡ 1 [MOD q] := by
    rw [← mul_assoc]
    exact invVal_mul_modEq hq (ha.mul_left hc)
  exact Nat.ModEq.cancel_left_of_coprime ha.symm (h1.trans h2.symm)

private lemma invVal_modEq_of_dvd {a n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hdvd : n ∣ m)
    (ha : Nat.Coprime a m) :
    invVal a m ≡ invVal a n [MOD n] := by
  have h1 : a * invVal a m ≡ 1 [MOD n] := (invVal_mul_modEq hm ha).of_dvd hdvd
  have h2 : a * invVal a n ≡ 1 [MOD n] := invVal_mul_modEq hn (ha.coprime_dvd_right hdvd)
  exact Nat.ModEq.cancel_left_of_coprime (ha.coprime_dvd_right hdvd).symm (h1.trans h2.symm)

lemma invVal_coprime {a q : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    Nat.Coprime (invVal a q) q := by
  have h1 : a * invVal a q ≡ 1 [MOD q] := invVal_mul_modEq hq ha
  have h2 : Nat.Coprime (a * invVal a q) q := by
    rw [Nat.Coprime, h1.gcd_eq, Nat.gcd_one_left]
  exact h2.coprime_dvd_left (dvd_mul_left _ _)

noncomputable def n2ValidSet (b η L : ℕ) (M N : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (n₁' c : ℕ) (u u' : ℕ × ℕ × ℤ) : Finset ℕ :=
  by
    classical
    exact (n2Set b N 1 1 n₁').filter (fun n₂' =>
      u ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c ∧
      u' ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' n₂' c)

noncomputable def mReal (ℓ₁ ℓ₂ n₁' : ℕ) (d : ℤ) (x : ℕ) : ℝ :=
  (((ℓ₁ : ℝ) * (n₁' : ℝ)) - (ℓ₂ : ℝ) * (x : ℝ)) / (d : ℝ)

lemma mNat_cast_eq_mReal
    {b η : ℕ} {M : ℝ} {n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hv : validM b η M 1 1 1 1 n₁' n₂' c ℓ₁ ℓ₂ d) :
    (mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d : ℝ) = mReal ℓ₁ ℓ₂ n₁' d n₂' := by
  have hmd : ((mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d : ℕ) : ℤ) * d =
      ((ℓ₁ * n₁' : ℕ) : ℤ) - ((ℓ₂ * n₂' : ℕ) : ℤ) := by
    have h := validM_mul_eq hv
    unfold mNum at h
    simpa only [Nat.div_one, mul_one] using h
  have hmdR : (mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d : ℝ) * (d : ℝ) =
      (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (n₂' : ℝ) := by
    exact_mod_cast hmd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hv.1
  unfold mReal
  exact eq_div_of_mul_eq hd0 hmdR

noncomputable def phiU (b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ)
    (d d' ϑ : ℤ) (lam : ℝ) (x : ℕ) : ℝ :=
  -((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ))) /
    ((b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) * (x : ℝ)) +
  lam * ((ϑ : ℝ) * (a₁ : ℝ)) / (mReal ℓ₁ ℓ₂ n₁' d x * ((b : ℝ) * (n₁' : ℝ))) -
  lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (mReal ℓ₁ ℓ₂ n₁' d x * ((b : ℝ) * (x : ℝ))) -
  lam * ((ϑ : ℝ) * (a₁' : ℝ)) / (mReal ℓ₁' ℓ₂' n₁' d' x * ((b : ℝ) * (n₁' : ℝ))) +
  lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (mReal ℓ₁' ℓ₂' n₁' d' x * ((b : ℝ) * (x : ℝ)))

lemma phase_diff_ustar_eq
    {b η L : ℕ} {M N lam : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hA : IsAmpSet L Lset)
    (hn₁ : n₁' ∈ n1Set b N ϑ 1 1)
    (hc : c ∈ cSet b 1 1)
    (hn₂ : n₂' ∈ n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d'))
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂')) :
    let m := mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d
    let m' := mNat 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' d'
    let g := uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let P₂ := uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let γ_U := P₁ * n₁'
    let M_rec := ϑ * (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ))
    let α_U := ϑ * deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ * (invVal (b * g * P₂) γ_U : ℤ)
    eC (phaseDiff b m (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
        phaseDiff b m' (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam) =
      eC (((ϑ * ((a₁ : ℤ) - (a₁' : ℤ)) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
      eC (((M_rec * (invVal (γ_U * n₂') (b * g) : ℤ) : ℤ) : ℝ) / ((b * g : ℕ) : ℝ)) *
      eC (((α_U * (invVal n₂' γ_U : ℤ) : ℤ) : ℝ) / (γ_U : ℝ)) *
      eC (phiU b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam n₂') := by
  dsimp only
  obtain ⟨hn₂_set, hu, hu'⟩ := Finset.mem_filter.mp hn₂
  obtain ⟨hℓ1, hℓ2, _, _, _, _, _, hcop_u, hc12, hv⟩ := mem_innerSet_iff_ustar.mp hu
  obtain ⟨hℓ1', hℓ2', _, _, _, _, _, hcop_u', hc12', hv'⟩ := mem_innerSet_iff_ustar.mp hu'
  obtain ⟨hn₁_dy, _, hn₁_cop⟩ := Finset.mem_filter.mp hn₁
  obtain ⟨hn₂_dy, hn₂_cop⟩ := Finset.mem_filter.mp hn₂_set
  have hc_cop : Nat.Coprime c (b * 1 * 1) := (Finset.mem_filter.mp hc).2
  have hn₁_pos : 1 ≤ n₁' := dyadic_pos hn₁_dy
  have hn₂_pos : 1 ≤ n₂' := dyadic_pos hn₂_dy
  have hup := uCase_props hA hℓ1 hℓ2 hℓ1' hℓ2' hc12 hc12' hnc
  set g := uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set P₂ := uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set γ_U := P₁ * n₁'
  set M_rec : ℤ := ϑ * (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ))
  set α_U : ℤ := ϑ * deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ * (invVal (b * g * P₂) γ_U : ℤ)
  have hg_pos : 1 ≤ g := hup.1
  have hP1_pos : 1 ≤ P₁ := hup.2.1
  have hP2_pos : 1 ≤ P₂ := hup.2.2.1
  have hl11'_eq : ℓ₁ * ℓ₁' = g * P₁ := hup.2.2.2.1
  have hl22'_eq : ℓ₂ * ℓ₂' = g * P₂ := hup.2.2.2.2.1
  have hg_dvd_u : g ∣ ℓ₁ * ℓ₂ := hup.2.2.2.2.2.1
  have hP1_dvd : P₁ ∣ ℓ₁ * ℓ₁' := hup.2.2.2.2.2.2.2.1
  have hP2_dvd : P₂ ∣ ℓ₂ * ℓ₂' := hup.2.2.2.2.2.2.2.2.1
  have hcop_P1P2 : Nat.Coprime P₁ P₂ := hup.2.2.2.2.2.2.2.2.2.1
  have hcop_P1g : Nat.Coprime P₁ g := hup.2.2.2.2.2.2.2.2.2.2.1
  have hcop_b_n1 : Nat.Coprime b n₁' :=
    (hn₁_cop.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).symm
  have hcop_b_n2 : Nat.Coprime b n₂' :=
    (hn₂_cop.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).symm
  have hcop_n1_n2 : Nat.Coprime n₁' n₂' := (hn₂_cop.coprime_mul_left_right).symm
  have hcop_l12_b : Nat.Coprime (ℓ₁ * ℓ₂) b :=
    hcop_u.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
  have hcop_l12_n1 : Nat.Coprime (ℓ₁ * ℓ₂) n₁' := hcop_u.coprime_mul_right_right.coprime_mul_left_right
  have hcop_l12_n2 : Nat.Coprime (ℓ₁ * ℓ₂) n₂' := hcop_u.coprime_mul_left_right
  have hcop_l12'_b : Nat.Coprime (ℓ₁' * ℓ₂') b :=
    hcop_u'.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
  have hcop_l12'_n1 : Nat.Coprime (ℓ₁' * ℓ₂') n₁' := hcop_u'.coprime_mul_right_right.coprime_mul_left_right
  have hcop_l12'_n2 : Nat.Coprime (ℓ₁' * ℓ₂') n₂' := hcop_u'.coprime_mul_left_right
  have hcop_l1_n2 : Nat.Coprime ℓ₁ n₂' := hcop_l12_n2.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)
  have hcop_l2_n1 : Nat.Coprime ℓ₂ n₁' := hcop_l12_n1.coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_l1'_n2 : Nat.Coprime ℓ₁' n₂' := hcop_l12'_n2.coprime_dvd_left (dvd_mul_right ℓ₁' ℓ₂')
  have hcop_l2'_n1 : Nat.Coprime ℓ₂' n₁' := hcop_l12'_n1.coprime_dvd_left (dvd_mul_left ℓ₂' ℓ₁')
  have hcop_XY : Nat.Coprime ((ℓ₁ / 1) * 1 * n₁') ((ℓ₂ / 1) * 1 * n₂') := by
    simp only [Nat.div_one, mul_one]
    exact (hc12.mul_right hcop_l1_n2).mul_left (hcop_l2_n1.symm.mul_right hcop_n1_n2)
  have hcop_XY' : Nat.Coprime ((ℓ₁' / 1) * 1 * n₁') ((ℓ₂' / 1) * 1 * n₂') := by
    simp only [Nat.div_one, mul_one]
    exact (hc12'.mul_right hcop_l1'_n2).mul_left (hcop_l2'_n1.symm.mul_right hcop_n1_n2)
  have hs1 := eC_phaseBC_split (a₁ := a₁) (a₂ := a₂) (ϑ := ϑ) (lam := lam)
    hb le_rfl le_rfl le_rfl le_rfl hn₁_pos hn₂_pos
    (by simpa using hcop_b_n1) (by simpa using hcop_b_n2) hc_cop hcop_XY hv
  have hs2 := eC_phaseBC_split (a₁ := a₁') (a₂ := a₂) (ϑ := ϑ) (lam := lam)
    hb le_rfl le_rfl le_rfl le_rfl hn₁_pos hn₂_pos
    (by simpa using hcop_b_n1) (by simpa using hcop_b_n2) hc_cop hcop_XY' hv'
  dsimp only at hs1 hs2
  simp only [Nat.div_one, mul_one, one_mul] at hs1 hs2
  set m := mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d
  set m' := mNat 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' d'
  have hsub_eC :
      eC (phaseDiff b m (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
          phaseDiff b m' (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam) =
      eC ((((ϑ * (a₁ : ℤ) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) -
          (((ϑ * (a₁' : ℤ) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ))) *
      eC (((-(ϑ * d * (a₁ : ℤ) * (invVal (b * ℓ₂ * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ)) +
          (((ϑ * d' * (a₁' : ℤ) * (invVal (b * ℓ₂' * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ))) *
      eC (((-(ϑ * d * (a₂ : ℤ) * (invVal (b * ℓ₁ * n₁') n₂' : ℤ) : ℤ) : ℝ) / (n₂' : ℝ)) +
          (((ϑ * d' * (a₂ : ℤ) * (invVal (b * ℓ₁' * n₁') n₂' : ℤ) : ℤ) : ℝ) / (n₂' : ℝ))) *
      eC (lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((m : ℝ) * ((b * n₁' : ℕ) : ℝ)) -
          lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m : ℝ) * ((b * n₂' : ℕ) : ℝ)) -
          lam * ((ϑ : ℝ) * (a₁' : ℝ)) / ((m' : ℝ) * ((b * n₁' : ℕ) : ℝ)) +
          lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m' : ℝ) * ((b * n₂' : ℕ) : ℝ))) := by
    rw [eC_sub, eC_neg]
    have h1' : eC (phaseDiff b m (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam) =
        eC ((((ϑ * (a₁ : ℤ) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) -
            (((ϑ * (a₂ : ℤ) * (invVal (c * n₂') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) -
            (((ϑ * d * (a₁ : ℤ) * (invVal (b * ℓ₂ * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ)) -
            (((ϑ * d * (a₂ : ℤ) * (invVal (b * ℓ₁ * n₁') n₂' : ℤ) : ℤ) : ℝ) / (n₂' : ℝ))) *
        eC (lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((m : ℝ) * ((b * n₁' : ℕ) : ℝ)) -
            lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m : ℝ) * ((b * n₂' : ℕ) : ℝ))) := by
      simpa only [one_mul] using hs1
    have h2' : eC (phaseDiff b m' (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam) =
        eC ((((ϑ * (a₁' : ℤ) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) -
            (((ϑ * (a₂ : ℤ) * (invVal (c * n₂') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) -
            (((ϑ * d' * (a₁' : ℤ) * (invVal (b * ℓ₂' * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ)) -
            (((ϑ * d' * (a₂ : ℤ) * (invVal (b * ℓ₁' * n₁') n₂' : ℤ) : ℤ) : ℝ) / (n₂' : ℝ))) *
        eC (lam * ((ϑ : ℝ) * (a₁' : ℝ)) / ((m' : ℝ) * ((b * n₁' : ℕ) : ℝ)) -
            lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m' : ℝ) * ((b * n₂' : ℕ) : ℝ))) := by
      simpa only [one_mul] using hs2
    rw [h1', h2', mul_inv, ← eC_neg, ← eC_neg]
    simp only [← eC_add]
    apply congrArg eC
    push_cast
    ring
  rw [hsub_eC]
  have hpart_b :
      eC ((((ϑ * (a₁ : ℤ) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) -
          (((ϑ * (a₁' : ℤ) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ))) =
      eC (((ϑ * ((a₁ : ℤ) - (a₁' : ℤ)) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) := by
    apply congrArg eC; push_cast; ring
  have hcop_P1_b : Nat.Coprime P₁ b :=
    ((hcop_l12_b.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)).mul_left
      (hcop_l12'_b.coprime_dvd_left (dvd_mul_right ℓ₁' ℓ₂'))).coprime_dvd_left hP1_dvd
  have hcop_P1_n1 : Nat.Coprime P₁ n₁' :=
    ((hcop_l12_n1.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)).mul_left
      (hcop_l12'_n1.coprime_dvd_left (dvd_mul_right ℓ₁' ℓ₂'))).coprime_dvd_left hP1_dvd
  have hcop_P1_n2 : Nat.Coprime P₁ n₂' :=
    (hcop_l1_n2.mul_left hcop_l1'_n2).coprime_dvd_left hP1_dvd
  have hcop_g_b : Nat.Coprime g b := hcop_l12_b.coprime_dvd_left hg_dvd_u
  have hcop_g_n1 : Nat.Coprime g n₁' := hcop_l12_n1.coprime_dvd_left hg_dvd_u
  have hcop_g_n2 : Nat.Coprime g n₂' := hcop_l12_n2.coprime_dvd_left hg_dvd_u
  have hcop_P2_n1 : Nat.Coprime P₂ n₁' :=
    (hcop_l2_n1.mul_left hcop_l2'_n1).coprime_dvd_left hP2_dvd
  have hcop_bl2n2_n1 : Nat.Coprime (b * ℓ₂ * n₂') n₁' :=
    (hcop_b_n1.mul_left hcop_l2_n1).mul_left hcop_n1_n2.symm
  have hcop_bl2'n2_n1 : Nat.Coprime (b * ℓ₂' * n₂') n₁' :=
    (hcop_b_n1.mul_left hcop_l2'_n1).mul_left hcop_n1_n2.symm
  have hcop_bl1n1_n2 : Nat.Coprime (b * ℓ₁ * n₁') n₂' :=
    (hcop_b_n2.mul_left hcop_l1_n2).mul_left hcop_n1_n2
  have hcop_bl1'n1_n2 : Nat.Coprime (b * ℓ₁' * n₁') n₂' :=
    (hcop_b_n2.mul_left hcop_l1'_n2).mul_left hcop_n1_n2
  have hcop_bgP2_γ : Nat.Coprime (b * g * P₂) γ_U := by
    have hc1 : Nat.Coprime b γ_U := hcop_P1_b.symm.mul_right hcop_b_n1
    have hc2 : Nat.Coprime g γ_U := hcop_P1g.symm.mul_right hcop_g_n1
    have hc3 : Nat.Coprime P₂ γ_U := hcop_P1P2.symm.mul_right hcop_P2_n1
    exact (hc1.mul_left hc2).mul_left hc3
  have hcop_n2_γ : Nat.Coprime n₂' γ_U := hcop_P1_n2.symm.mul_right hcop_n1_n2.symm
  have hcop_γ_bg : Nat.Coprime γ_U (b * g) :=
    (hcop_P1_b.mul_left hcop_b_n1.symm).mul_right (hcop_P1g.mul_left hcop_g_n1.symm)
  have hcop_n2_bg : Nat.Coprime n₂' (b * g) := hcop_b_n2.symm.mul_right hcop_g_n2.symm
  have hγ_pos : 1 ≤ γ_U := Nat.mul_pos hP1_pos hn₁_pos
  have hbg_pos : 1 ≤ b * g := Nat.mul_pos hb hg_pos
  -- Combine the 1/n₂' terms into a single invVal mod n₂', then apply reciprocity_three
  have hinv_n2_1 : invVal (b * ℓ₁ * n₁') n₂' ≡ ℓ₁' * invVal (γ_U * (b * g)) n₂' [MOD n₂'] := by
    have h := invVal_mul_right_modEq hn₂_pos hcop_bl1n1_n2 hcop_l1'_n2
    have heq : (b * ℓ₁ * n₁') * ℓ₁' = γ_U * (b * g) := by
      dsimp only [γ_U]
      calc (b * ℓ₁ * n₁') * ℓ₁' = b * (ℓ₁ * ℓ₁') * n₁' := by ring
        _ = b * (g * P₁) * n₁' := by rw [hl11'_eq]
        _ = (P₁ * n₁') * (b * g) := by ring
    rwa [heq] at h
  have hinv_n2_2 : invVal (b * ℓ₁' * n₁') n₂' ≡ ℓ₁ * invVal (γ_U * (b * g)) n₂' [MOD n₂'] := by
    have h := invVal_mul_right_modEq hn₂_pos hcop_bl1'n1_n2 hcop_l1_n2
    have heq : (b * ℓ₁' * n₁') * ℓ₁ = γ_U * (b * g) := by
      dsimp only [γ_U]
      calc (b * ℓ₁' * n₁') * ℓ₁ = b * (ℓ₁ * ℓ₁') * n₁' := by ring
        _ = b * (g * P₁) * n₁' := by rw [hl11'_eq]
        _ = (P₁ * n₁') * (b * g) := by ring
    rwa [heq] at h
  have hcomb_n2 :
      eC (((-(ϑ * d * (a₂ : ℤ) * (invVal (b * ℓ₁ * n₁') n₂' : ℤ) : ℤ) : ℝ) / (n₂' : ℝ)) +
          (((ϑ * d' * (a₂ : ℤ) * (invVal (b * ℓ₁' * n₁') n₂' : ℤ) : ℤ) : ℝ) / (n₂' : ℝ))) =
      eC ((((-M_rec) * (invVal (γ_U * (b * g)) n₂' : ℤ) : ℤ) : ℝ) / (n₂' : ℝ)) := by
    obtain ⟨z1, hz1⟩ := Nat.modEq_iff_dvd.mp hinv_n2_1.symm
    obtain ⟨z2, hz2⟩ := Nat.modEq_iff_dvd.mp hinv_n2_2.symm
    apply eC_eq_of_int_sub (k := -(ϑ * d * (a₂ : ℤ) * z1) + ϑ * d' * (a₂ : ℤ) * z2)
    have hn2_0 : (n₂' : ℝ) ≠ 0 := by positivity
    have hz1R : (invVal (b * ℓ₁ * n₁') n₂' : ℝ) - (ℓ₁' : ℝ) * (invVal (γ_U * (b * g)) n₂' : ℝ) =
        (n₂' : ℝ) * (z1 : ℝ) := by exact_mod_cast hz1
    have hz2R : (invVal (b * ℓ₁' * n₁') n₂' : ℝ) - (ℓ₁ : ℝ) * (invVal (γ_U * (b * g)) n₂' : ℝ) =
        (n₂' : ℝ) * (z2 : ℝ) := by exact_mod_cast hz2
    dsimp only [M_rec]
    push_cast
    field_simp [hn2_0]
    linear_combination -(ϑ : ℝ) * (d : ℝ) * (a₂ : ℝ) * hz1R + (ϑ : ℝ) * (d' : ℝ) * (a₂ : ℝ) * hz2R
  obtain ⟨k_rec, hk_rec⟩ := reciprocity_three hγ_pos hn₂_pos hbg_pos hcop_n2_γ.symm hcop_γ_bg hcop_n2_bg
  have hrec_eC :
      eC ((((-M_rec) * (invVal (γ_U * (b * g)) n₂' : ℤ) : ℤ) : ℝ) / (n₂' : ℝ)) =
      eC (((M_rec * (invVal (n₂' * (b * g)) γ_U : ℤ) : ℤ) : ℝ) / (γ_U : ℝ)) *
      eC (((M_rec * (invVal (γ_U * n₂') (b * g) : ℤ) : ℤ) : ℝ) / ((b * g : ℕ) : ℝ)) *
      eC (-((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ))) /
          ((b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) * (n₂' : ℝ))) := by
    rw [← eC_add, ← eC_add]
    apply eC_eq_of_int_sub (k := -M_rec * k_rec)
    have hden_eq : (γ_U : ℝ) * (n₂' : ℝ) * ((b * g : ℕ) : ℝ) =
        (b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) * (n₂' : ℝ) := by
      have hcast : ((ℓ₁ * ℓ₁' : ℕ) : ℝ) = ((g * P₁ : ℕ) : ℝ) := by exact_mod_cast hl11'_eq
      dsimp only [γ_U]; push_cast at hcast ⊢
      linear_combination -(b : ℝ) * (n₁' : ℝ) * (n₂' : ℝ) * hcast
    have hmul : -(M_rec : ℝ) *
        ((invVal (γ_U * (b * g)) n₂' : ℝ) / (n₂' : ℝ) +
         (invVal (n₂' * (b * g)) γ_U : ℝ) / (γ_U : ℝ) +
         (invVal (γ_U * n₂') (b * g) : ℝ) / ((b * g : ℕ) : ℝ) -
         1 / ((γ_U : ℝ) * (n₂' : ℝ) * ((b * g : ℕ) : ℝ))) = -(M_rec : ℝ) * (k_rec : ℝ) := by
      rw [hk_rec]
    rw [hden_eq] at hmul
    dsimp only [M_rec] at hmul ⊢
    push_cast at hmul ⊢
    ring_nf at hmul ⊢
    linarith only [hmul]
  -- Combine the 1/n₁' terms and the 1/γ_U reciprocity term into eC(α_U * invVal n₂' γ_U / γ_U)
  have hinv_n1_1 : invVal (b * ℓ₂ * n₂') n₁' ≡ ℓ₂' * invVal (b * g * P₂ * n₂') γ_U [MOD n₁'] := by
    have h1 := invVal_mul_right_modEq hn₁_pos hcop_bl2n2_n1 hcop_l2'_n1
    have heq : (b * ℓ₂ * n₂') * ℓ₂' = b * g * P₂ * n₂' := by
      calc (b * ℓ₂ * n₂') * ℓ₂' = b * (ℓ₂ * ℓ₂') * n₂' := by ring
        _ = b * (g * P₂) * n₂' := by rw [hl22'_eq]
        _ = b * g * P₂ * n₂' := by ring
    rw [heq] at h1
    have h2 := invVal_modEq_of_dvd hn₁_pos hγ_pos (dvd_mul_left n₁' P₁) (hcop_bgP2_γ.mul_left hcop_n2_γ)
    exact h1.trans (h2.symm.mul_left ℓ₂')
  have hinv_n1_2 : invVal (b * ℓ₂' * n₂') n₁' ≡ ℓ₂ * invVal (b * g * P₂ * n₂') γ_U [MOD n₁'] := by
    have h1 := invVal_mul_right_modEq hn₁_pos hcop_bl2'n2_n1 hcop_l2_n1
    have heq : (b * ℓ₂' * n₂') * ℓ₂ = b * g * P₂ * n₂' := by
      calc (b * ℓ₂' * n₂') * ℓ₂ = b * (ℓ₂ * ℓ₂') * n₂' := by ring
        _ = b * (g * P₂) * n₂' := by rw [hl22'_eq]
        _ = b * g * P₂ * n₂' := by ring
    rw [heq] at h1
    have h2 := invVal_modEq_of_dvd hn₁_pos hγ_pos (dvd_mul_left n₁' P₁) (hcop_bgP2_γ.mul_left hcop_n2_γ)
    exact h1.trans (h2.symm.mul_left ℓ₂)
  have hinv_γ_rec : invVal (n₂' * (b * g)) γ_U ≡ P₂ * invVal (b * g * P₂ * n₂') γ_U [MOD γ_U] := by
    have hcop_n2bg_γ : Nat.Coprime (n₂' * (b * g)) γ_U :=
      hcop_n2_γ.mul_left ((hcop_P1_b.symm.mul_right hcop_b_n1).mul_left (hcop_P1g.symm.mul_right hcop_g_n1))
    have h := invVal_mul_right_modEq hγ_pos hcop_n2bg_γ (hcop_P1P2.symm.mul_right hcop_P2_n1)
    have heq : (n₂' * (b * g)) * P₂ = b * g * P₂ * n₂' := by ring
    rwa [heq] at h
  have hinv_split : invVal (b * g * P₂ * n₂') γ_U ≡ invVal (b * g * P₂) γ_U * invVal n₂' γ_U [MOD γ_U] :=
    invVal_mul_mod hγ_pos hcop_bgP2_γ hcop_n2_γ
  have hcomb_γ :
      eC (((-(ϑ * d * (a₁ : ℤ) * (invVal (b * ℓ₂ * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ)) +
          (((ϑ * d' * (a₁' : ℤ) * (invVal (b * ℓ₂' * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ))) *
      eC (((M_rec * (invVal (n₂' * (b * g)) γ_U : ℤ) : ℤ) : ℝ) / (γ_U : ℝ)) =
      eC (((α_U * (invVal n₂' γ_U : ℤ) : ℤ) : ℝ) / (γ_U : ℝ)) := by
    rw [← eC_add]
    obtain ⟨w1, hw1⟩ := Nat.modEq_iff_dvd.mp hinv_n1_1.symm
    obtain ⟨w2, hw2⟩ := Nat.modEq_iff_dvd.mp hinv_n1_2.symm
    obtain ⟨w3, hw3⟩ := Nat.modEq_iff_dvd.mp hinv_γ_rec.symm
    obtain ⟨w4, hw4⟩ := Nat.modEq_iff_dvd.mp hinv_split.symm
    apply eC_eq_of_int_sub (k :=
      -(ϑ * d * (a₁ : ℤ) * w1) + ϑ * d' * (a₁' : ℤ) * w2 + M_rec * w3 +
      ϑ * deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ * w4)
    have hn1_0 : (n₁' : ℝ) ≠ 0 := by positivity
    have hP1_0 : (P₁ : ℝ) ≠ 0 := by positivity
    have hγ_0 : (γ_U : ℝ) ≠ 0 := by positivity
    have hγ_cast : (γ_U : ℝ) = (P₁ : ℝ) * (n₁' : ℝ) := by dsimp only [γ_U]; push_cast; ring
    have hw1R : (invVal (b * ℓ₂ * n₂') n₁' : ℝ) - (ℓ₂' : ℝ) * (invVal (b * g * P₂ * n₂') γ_U : ℝ) =
        (n₁' : ℝ) * (w1 : ℝ) := by exact_mod_cast hw1
    have hw2R : (invVal (b * ℓ₂' * n₂') n₁' : ℝ) - (ℓ₂ : ℝ) * (invVal (b * g * P₂ * n₂') γ_U : ℝ) =
        (n₁' : ℝ) * (w2 : ℝ) := by exact_mod_cast hw2
    have hw3R : (invVal (n₂' * (b * g)) γ_U : ℝ) - (P₂ : ℝ) * (invVal (b * g * P₂ * n₂') γ_U : ℝ) =
        (γ_U : ℝ) * (w3 : ℝ) := by exact_mod_cast hw3
    have hw4R : (invVal (b * g * P₂ * n₂') γ_U : ℝ) -
        (invVal (b * g * P₂) γ_U : ℝ) * (invVal n₂' γ_U : ℝ) =
        (γ_U : ℝ) * (w4 : ℝ) := by exact_mod_cast hw4
    rw [hγ_cast] at hw3R hw4R ⊢
    dsimp only [α_U, M_rec, deltaU]
    push_cast
    field_simp [hn1_0, hP1_0]
    linear_combination
      -(ϑ : ℝ) * (d : ℝ) * (a₁ : ℝ) * (P₁ : ℝ) * hw1R +
      (ϑ : ℝ) * (d' : ℝ) * (a₁' : ℝ) * (P₁ : ℝ) * hw2R +
      (ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)) * hw3R +
      (ϑ : ℝ) * ((a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)) * (P₂ : ℝ) -
        ((d : ℝ) * (a₁ : ℝ) * (ℓ₂' : ℝ) - (d' : ℝ) * (a₁' : ℝ) * (ℓ₂ : ℝ)) * (P₁ : ℝ)) * hw4R
  have hphi_eq :
      eC (-((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ))) /
          ((b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) * (n₂' : ℝ))) *
      eC (lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((m : ℝ) * ((b * n₁' : ℕ) : ℝ)) -
          lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m : ℝ) * ((b * n₂' : ℕ) : ℝ)) -
          lam * ((ϑ : ℝ) * (a₁' : ℝ)) / ((m' : ℝ) * ((b * n₁' : ℕ) : ℝ)) +
          lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m' : ℝ) * ((b * n₂' : ℕ) : ℝ))) =
      eC (phiU b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam n₂') := by
    rw [← eC_add]
    apply congrArg eC
    unfold phiU
    rw [mNat_cast_eq_mReal hv, mNat_cast_eq_mReal hv']
    push_cast
    ring
  rw [hpart_b, hcomb_n2, hrec_eC]
  calc
    eC (((ϑ * ((a₁ : ℤ) - (a₁' : ℤ)) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
      eC (((-(ϑ * d * (a₁ : ℤ) * (invVal (b * ℓ₂ * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ)) +
          (((ϑ * d' * (a₁' : ℤ) * (invVal (b * ℓ₂' * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ))) *
      (eC (((M_rec * (invVal (n₂' * (b * g)) γ_U : ℤ) : ℤ) : ℝ) / (γ_U : ℝ)) *
       eC (((M_rec * (invVal (γ_U * n₂') (b * g) : ℤ) : ℤ) : ℝ) / ((b * g : ℕ) : ℝ)) *
       eC (-((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ))) /
           ((b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) * (n₂' : ℝ)))) *
      eC (lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((m : ℝ) * ((b * n₁' : ℕ) : ℝ)) -
          lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m : ℝ) * ((b * n₂' : ℕ) : ℝ)) -
          lam * ((ϑ : ℝ) * (a₁' : ℝ)) / ((m' : ℝ) * ((b * n₁' : ℕ) : ℝ)) +
          lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m' : ℝ) * ((b * n₂' : ℕ) : ℝ)))
      = eC (((ϑ * ((a₁ : ℤ) - (a₁' : ℤ)) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
        eC (((M_rec * (invVal (γ_U * n₂') (b * g) : ℤ) : ℤ) : ℝ) / ((b * g : ℕ) : ℝ)) *
        (eC (((-(ϑ * d * (a₁ : ℤ) * (invVal (b * ℓ₂ * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ)) +
            (((ϑ * d' * (a₁' : ℤ) * (invVal (b * ℓ₂' * n₂') n₁' : ℤ) : ℤ) : ℝ) / (n₁' : ℝ))) *
         eC (((M_rec * (invVal (n₂' * (b * g)) γ_U : ℤ) : ℤ) : ℝ) / (γ_U : ℝ))) *
        (eC (-((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ))) /
            ((b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) * (n₂' : ℝ))) *
         eC (lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((m : ℝ) * ((b * n₁' : ℕ) : ℝ)) -
             lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m : ℝ) * ((b * n₂' : ℕ) : ℝ)) -
             lam * ((ϑ : ℝ) * (a₁' : ℝ)) / ((m' : ℝ) * ((b * n₁' : ℕ) : ℝ)) +
             lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((m' : ℝ) * ((b * n₂' : ℕ) : ℝ)))) := by ring
    _ = _ := by rw [hcomb_γ, hphi_eq]

noncomputable def n2IntervalSet (M N : ℝ) (n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) (d d' : ℤ) : Finset ℕ :=
  (dyadic N).filter (fun x =>
    M / 2 < mReal ℓ₁ ℓ₂ n₁' d x ∧ mReal ℓ₁ ℓ₂ n₁' d x ≤ M ∧
    M / 2 < mReal ℓ₁' ℓ₂' n₁' d' x ∧ mReal ℓ₁' ℓ₂' n₁' d' x ≤ M)

private lemma mReal_convex_Ioc {M : ℝ} {n₁' ℓ₁ ℓ₂ lo hi x : ℕ} {d : ℤ}
    (hd : d ≠ 0) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h1 : M / 2 < mReal ℓ₁ ℓ₂ n₁' d lo ∧ mReal ℓ₁ ℓ₂ n₁' d lo ≤ M)
    (h2 : M / 2 < mReal ℓ₁ ℓ₂ n₁' d hi ∧ mReal ℓ₁ ℓ₂ n₁' d hi ≤ M) :
    M / 2 < mReal ℓ₁ ℓ₂ n₁' d x ∧ mReal ℓ₁ ℓ₂ n₁' d x ≤ M := by
  have hloR : (lo : ℝ) ≤ (x : ℝ) := by exact_mod_cast hlo
  have hhiR : (x : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  have hl2_nn : (0 : ℝ) ≤ (ℓ₂ : ℝ) := Nat.cast_nonneg _
  unfold mReal at h1 h2 ⊢
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · have hdR : (d : ℝ) < 0 := by exact_mod_cast hdneg
    have hnum1 : (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (x : ℝ) ≤
        (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (lo : ℝ) := by nlinarith only [hloR, hl2_nn]
    have hnum2 : (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (hi : ℝ) ≤
        (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (x : ℝ) := by nlinarith only [hhiR, hl2_nn]
    have hm1 : ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (lo : ℝ)) / (d : ℝ) ≤
        ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (x : ℝ)) / (d : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hnum1 (inv_nonpos.mpr hdR.le)
    have hm2 : ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (x : ℝ)) / (d : ℝ) ≤
        ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (hi : ℝ)) / (d : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hnum2 (inv_nonpos.mpr hdR.le)
    exact ⟨lt_of_lt_of_le h1.1 hm1, hm2.trans h2.2⟩
  · have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hnum1 : (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (x : ℝ) ≤
        (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (lo : ℝ) := by nlinarith only [hloR, hl2_nn]
    have hnum2 : (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (hi : ℝ) ≤
        (ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (x : ℝ) := by nlinarith only [hhiR, hl2_nn]
    have hm1 : ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (hi : ℝ)) / (d : ℝ) ≤
        ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (x : ℝ)) / (d : ℝ) :=
      div_le_div_of_nonneg_right hnum2 hdR.le
    have hm2 : ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (x : ℝ)) / (d : ℝ) ≤
        ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (lo : ℝ)) / (d : ℝ) :=
      div_le_div_of_nonneg_right hnum1 hdR.le
    exact ⟨lt_of_lt_of_le h2.1 hm1, hm2.trans h1.2⟩

lemma n2IntervalSet_convex {M N : ℝ} {n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} {d d' : ℤ}
    (hN : 0 ≤ N) (hd : d ≠ 0) (hd' : d' ≠ 0)
    (hS : (n2IntervalSet M N n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d').Nonempty) :
    let S := n2IntervalSet M N n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d'
    let lo := S.min' hS
    let hi := S.max' hS
    S = Finset.Icc lo hi ∧ lo ≤ hi ∧ lo ∈ dyadic N ∧ hi ∈ dyadic N ∧
      ((hi + 1 - lo : ℕ) : ℝ) ≤ N := by
  set S := n2IntervalSet M N n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d'
  set lo := S.min' hS
  set hi := S.max' hS
  have hlo_mem : lo ∈ S := S.min'_mem hS
  have hhi_mem : hi ∈ S := S.max'_mem hS
  have hle : lo ≤ hi := S.min'_le hi hhi_mem
  obtain ⟨hlo_dy, hlo_u1, hlo_u2, hlo_u1', hlo_u2'⟩ := Finset.mem_filter.mp hlo_mem
  obtain ⟨hhi_dy, hhi_u1, hhi_u2, hhi_u1', hhi_u2'⟩ := Finset.mem_filter.mp hhi_mem
  have hSeq : S = Finset.Icc lo hi := by
    ext x
    simp only [Finset.mem_Icc]
    constructor
    · intro hx; exact ⟨S.min'_le x hx, S.le_max' x hx⟩
    · rintro ⟨hx1, hx2⟩
      have hx_dy : x ∈ dyadic N := by
        have h1 := Finset.mem_Ioc.mp hlo_dy
        have h2 := Finset.mem_Ioc.mp hhi_dy
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hu := mReal_convex_Ioc hd hx1 hx2 ⟨hlo_u1, hlo_u2⟩ ⟨hhi_u1, hhi_u2⟩
      have hu' := mReal_convex_Ioc hd' hx1 hx2 ⟨hlo_u1', hlo_u2'⟩ ⟨hhi_u1', hhi_u2'⟩
      exact Finset.mem_filter.mpr ⟨hx_dy, hu.1, hu.2, hu'.1, hu'.2⟩
  have hlen : ((hi + 1 - lo : ℕ) : ℝ) ≤ N := by
    have hcard : hi + 1 - lo = S.card := by rw [hSeq, Nat.card_Icc]
    have hsub : S.card ≤ (dyadic N).card := Finset.card_filter_le _ _
    exact (by exact_mod_cast (hcard ▸ hsub) : ((hi + 1 - lo : ℕ) : ℝ) ≤ ((dyadic N).card : ℝ)).trans
      (dyadic_card_le hN)
  exact ⟨hSeq, hle, hlo_dy, hhi_dy, hlen⟩

lemma validM_iff_dvd_diff
    {b η : ℕ} {M : ℝ} {n₁' n₂'₀ n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hM : 1 ≤ M)
    (hc_cop : Nat.Coprime c (b * 1 * 1))
    (hcop_l2_b : Nat.Coprime ℓ₂ b)
    (hcop_md0 : Nat.Coprime (mNat 1 1 1 1 n₁' n₂'₀ ℓ₁ ℓ₂ d) (ℓ₁ * n₁' * (ℓ₂ * n₂'₀)) ∧
                Nat.Coprime d.natAbs (ℓ₁ * n₁' * (ℓ₂ * n₂'₀)))
    (hv0 : validM b η M 1 1 1 1 n₁' n₂'₀ c ℓ₁ ℓ₂ d)
    (hreal : M / 2 < mReal ℓ₁ ℓ₂ n₁' d n₂' ∧ mReal ℓ₁ ℓ₂ n₁' d n₂' ≤ M) :
    validM b η M 1 1 1 1 n₁' n₂' c ℓ₁ ℓ₂ d ↔
      ((d.natAbs * b * η : ℕ) : ℤ) ∣ (n₂' : ℤ) - (n₂'₀ : ℤ) := by
  set m₀ := mNat 1 1 1 1 n₁' n₂'₀ ℓ₁ ℓ₂ d
  have hm0_mul : (m₀ : ℤ) * d = ((ℓ₁ * n₁' : ℕ) : ℤ) - ((ℓ₂ * n₂'₀ : ℕ) : ℤ) := by
    have h := validM_mul_eq hv0; unfold mNum at h; simpa only [Nat.div_one, mul_one] using h
  have hm0_η : η ∣ m₀ := hv0.2.2.2.2.1
  have hm0_c : m₀ ≡ c [MOD b] := by
    have h : m₀ ≡ c [MOD b * 1 * 1] := hv0.2.2.2.2.2
    simpa only [mul_one] using h
  have hcop_m0_b : Nat.Coprime m₀ b := by
    rw [Nat.Coprime, hm0_c.gcd_eq]
    simpa only [mul_one] using hc_cop
  have hcop_b_η : Nat.Coprime b η := (hcop_m0_b.coprime_dvd_left hm0_η).symm
  have hcop_l2_d : Nat.Coprime ℓ₂ d.natAbs :=
    (hcop_md0.2.coprime_dvd_right ((dvd_mul_right ℓ₂ n₂'₀).trans (dvd_mul_left _ _))).symm
  have hcop_l2_η : Nat.Coprime ℓ₂ η :=
    ((hcop_md0.1.coprime_dvd_left hm0_η).coprime_dvd_right
      ((dvd_mul_right ℓ₂ n₂'₀).trans (dvd_mul_left _ _))).symm
  have hcop_l2_dbη : Nat.Coprime ℓ₂ (d.natAbs * b * η) :=
    (hcop_l2_d.mul_right hcop_l2_b).mul_right hcop_l2_η
  have hd_ne : d ≠ 0 := hv0.1
  constructor
  · intro hv
    set m := mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d
    have hm_mul : (m : ℤ) * d = ((ℓ₁ * n₁' : ℕ) : ℤ) - ((ℓ₂ * n₂' : ℕ) : ℤ) := by
      have h := validM_mul_eq hv; unfold mNum at h; simpa only [Nat.div_one, mul_one] using h
    have hdiff_eq : ((m₀ : ℤ) - (m : ℤ)) * d = (ℓ₂ : ℤ) * ((n₂' : ℤ) - (n₂'₀ : ℤ)) := by
      push_cast at hm0_mul hm_mul; linarith only [hm0_mul, hm_mul]
    have hη_dvd : (η : ℤ) ∣ (m₀ : ℤ) - (m : ℤ) :=
      dvd_sub (Int.natCast_dvd_natCast.mpr hm0_η) (Int.natCast_dvd_natCast.mpr hv.2.2.2.2.1)
    have hm_c : m ≡ c [MOD b] := by
      have h : m ≡ c [MOD b * 1 * 1] := hv.2.2.2.2.2
      simpa only [mul_one] using h
    have hb_dvd : (b : ℤ) ∣ (m₀ : ℤ) - (m : ℤ) := by
      have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hm_c.trans hm0_c.symm))
      exact this
    have hbη_dvd : ((b * η : ℕ) : ℤ) ∣ (m₀ : ℤ) - (m : ℤ) := by
      rw [Int.natCast_dvd] at hb_dvd hη_dvd ⊢
      exact hcop_b_η.mul_dvd_of_dvd_of_dvd hb_dvd hη_dvd
    have hdbη_dvd : ((d.natAbs * b * η : ℕ) : ℤ) ∣ (ℓ₂ : ℤ) * ((n₂' : ℤ) - (n₂'₀ : ℤ)) := by
      rw [← hdiff_eq]
      have hd_dvd : (d.natAbs : ℤ) ∣ d := Int.natAbs_dvd.mpr dvd_rfl
      have hprod := mul_dvd_mul hd_dvd hbη_dvd
      convert hprod using 1
      · push_cast; ring
      · ring
    rw [Int.natCast_dvd] at hdbη_dvd ⊢
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hdbη_dvd
    exact hcop_l2_dbη.symm.dvd_of_dvd_mul_left hdbη_dvd
  · intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hd_abs_dvd : d ∣ (d.natAbs : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    obtain ⟨s, hs⟩ := hd_abs_dvd
    set q : ℤ := (m₀ : ℤ) - (ℓ₂ : ℤ) * s * ((b * η : ℕ) : ℤ) * t
    have hnum_eq : mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ = d * q := by
      unfold mNum
      simp only [Nat.div_one, mul_one]
      have hsub : ((ℓ₁ * n₁' : ℕ) : ℤ) - ((ℓ₂ * n₂' : ℕ) : ℤ) =
          (m₀ : ℤ) * d - (ℓ₂ : ℤ) * ((n₂' : ℤ) - (n₂'₀ : ℤ)) := by
        push_cast at hm0_mul ⊢; linarith only [hm0_mul]
      rw [hsub, ht]
      dsimp only [q]
      have hcast : ((d.natAbs * b * η : ℕ) : ℤ) = d * s * ((b * η : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hs]; ring
      rw [hcast]; ring
    have hdiv_q : mNum 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ / d = q := by
      rw [hnum_eq, Int.mul_ediv_cancel_left _ hd_ne]
    have hq_real : (q : ℝ) = mReal ℓ₁ ℓ₂ n₁' d n₂' := by
      have h1 : ((ℓ₁ : ℝ) * (n₁' : ℝ) - (ℓ₂ : ℝ) * (n₂' : ℝ)) = (d : ℝ) * (q : ℝ) := by
        have hZ : ((ℓ₁ * n₁' : ℕ) : ℤ) - ((ℓ₂ * n₂' : ℕ) : ℤ) = d * q := by
          unfold mNum at hnum_eq; simpa only [Nat.div_one, mul_one] using hnum_eq
        exact_mod_cast hZ
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd_ne
      unfold mReal
      rw [h1, mul_div_cancel_left₀ _ hd0]
    have hq_posR : (0 : ℝ) < (q : ℝ) := by
      rw [hq_real]; linarith only [hreal.1, hM]
    have hq_pos : 0 < q := by exact_mod_cast hq_posR
    have hq_nat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
    have hq_dy : q.toNat ∈ dyadic M := by
      rw [mem_dyadic_iff (by linarith only [hM])]
      have hR : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast hq_nat
      rw [hR, hq_real]; exact hreal
    have hq_mod : (q.toNat : ℤ) ≡ (m₀ : ℤ) [ZMOD ((b * η : ℕ) : ℤ)] := by
      rw [hq_nat, Int.modEq_iff_dvd]
      refine ⟨(ℓ₂ : ℤ) * s * t, ?_⟩
      dsimp only [q]; ring
    have hq_η : η ∣ q.toNat := by
      have h1 : (q.toNat : ℤ) ≡ (m₀ : ℤ) [ZMOD (η : ℤ)] :=
        hq_mod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left η b))
      have h2 : (m₀ : ℤ) ≡ 0 [ZMOD (η : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hm0_η)
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp (h1.trans h2))
    have hq_c : q.toNat ≡ c [MOD b * 1 * 1] := by
      simp only [mul_one]
      have h1 : (q.toNat : ℤ) ≡ (m₀ : ℤ) [ZMOD (b : ℤ)] :=
        hq_mod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right b η))
      exact (Int.natCast_modEq_iff.mp h1).trans hm0_c
    refine ⟨hd_ne, ⟨q, hnum_eq⟩, ?_, ?_, ?_, ?_⟩
    · rwa [hdiv_q]
    · rwa [hdiv_q]
    · rwa [hdiv_q]
    · rwa [hdiv_q]

lemma crt_mod_g_exists {k₀ g r : ℕ} (hg : 1 ≤ g) (hr : r < g)
    (hcop : Nat.Coprime k₀ g) (n₂'₀ : ℕ) :
    ∃ v : ℤ, ∀ x : ℕ,
      ((x : ℤ) ≡ v [ZMOD ((k₀ * g : ℕ) : ℤ)]) ↔
        ((x : ℤ) ≡ (n₂'₀ : ℤ) [ZMOD (k₀ : ℤ)] ∧ x % g = r) := by
  set v : ℤ := (n₂'₀ : ℤ) + (k₀ : ℤ) * ((invVal k₀ g : ℤ) * ((r : ℤ) - (n₂'₀ : ℤ)))
  refine ⟨v, fun x => ?_⟩
  have hcrt : ((x : ℤ) ≡ v [ZMOD ((k₀ * g : ℕ) : ℤ)]) ↔
      ((x : ℤ) ≡ v [ZMOD (k₀ : ℤ)] ∧ (x : ℤ) ≡ v [ZMOD (g : ℤ)]) := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd,
      Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
    exact ⟨fun h => ⟨(dvd_mul_right k₀ g).trans h, (dvd_mul_left g k₀).trans h⟩,
      fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
  have hv_k0 : v ≡ (n₂'₀ : ℤ) [ZMOD (k₀ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-((invVal k₀ g : ℤ) * ((r : ℤ) - (n₂'₀ : ℤ))), ?_⟩
    dsimp only [v]; ring
  have hk0_inv : (k₀ : ℤ) * (invVal k₀ g : ℤ) ≡ 1 [ZMOD (g : ℤ)] := by
    exact_mod_cast invVal_mul_modEq hg hcop
  have hv_g : v ≡ (r : ℤ) [ZMOD (g : ℤ)] := by
    have h1 := hk0_inv.mul_right ((r : ℤ) - (n₂'₀ : ℤ))
    have h2 := h1.add_left (n₂'₀ : ℤ)
    convert h2 using 1
    · dsimp only [v]; ring
    · ring
  rw [hcrt]
  refine and_congr ?_ ?_
  · exact ⟨fun h => h.trans hv_k0, fun h => h.trans hv_k0.symm⟩
  · constructor
    · intro h
      have hxr : x ≡ r [MOD g] := Int.natCast_modEq_iff.mp (h.trans hv_g)
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hr] at hxr
    · intro hmod
      have hxr : (x : ℤ) ≡ (r : ℤ) [ZMOD (g : ℤ)] := by
        apply Int.natCast_modEq_iff.mpr
        rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hr]
      exact hxr.trans hv_g.symm

lemma coprime_lcm_of_coprime {a b g : ℕ}
    (ha : Nat.Coprime a g) (hb : Nat.Coprime b g) :
    Nat.Coprime (Nat.lcm a b) g := by
  refine Nat.coprime_of_dvd fun p hp hpl hpg => ?_
  have hpmul : p ∣ a * b := hpl.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
  rcases hp.dvd_mul.mp hpmul with hpa | hpb
  · exact hp.not_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd hpa hpg)
  · exact hp.not_dvd_one (hb.gcd_eq_one ▸ Nat.dvd_gcd hpb hpg)


end BettinChandee

import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompPhaseTransform

open Finset BigOperators

namespace FouvryRadziwillComp

abbrev CompBC2Bound (ε C_bc : ℝ) : Prop :=
  ∀ (A M N : ℝ) (ϑ : ℤ) (ν α β : ℕ → ℂ),
    1 ≤ A → 1 ≤ M → 1 ≤ N → ϑ ≠ 0 →
    ‖∑ u ∈ BettinChandee.dyadic A,
      ∑ m ∈ BettinChandee.dyadic M,
        ∑ n ∈ (BettinChandee.dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
          ν u * α m * β n *
            BettinChandee.eC
              ((((ϑ * (u : ℤ) * (BettinChandee.invVal m n : ℤ) : ℤ) : ℝ)) / (n : ℝ))‖ ≤
      C_bc * ((((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)) ^ ε) *
        Real.sqrt (∑ u ∈ BettinChandee.dyadic A, ‖ν u‖ ^ 2) *
        Real.sqrt (∑ m ∈ BettinChandee.dyadic M, ‖α m‖ ^ 2) *
        Real.sqrt (∑ n ∈ BettinChandee.dyadic N, ‖β n‖ ^ 2) *
        Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
        (((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
         ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8)))

noncomputable def compBCBracket (H : ℕ) (N Q : ℝ) : ℝ :=
  (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
  (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))

lemma compBCBracket_nonneg {H : ℕ} {N Q : ℝ} (hN : 0 ≤ N) (hQ : 0 ≤ Q) :
    0 ≤ compBCBracket H N Q := by
  unfold compBCBracket
  positivity

lemma comp_bettin_chandee_part2 (ε : ℝ) (hε : 0 < ε) :
    ∃ C_bc : ℝ, 0 < C_bc ∧ CompBC2Bound ε C_bc := by
  obtain ⟨C_bc, hC_bc, hB⟩ := Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.2 ε hε
  refine ⟨C_bc, hC_bc, fun A M N ϑ ν α β hA hM hN hϑ => ?_⟩
  have h := hB A M N ϑ ν α β hA hM hN hϑ
  have heq :
      (∑ u ∈ BettinChandee.dyadic A,
        ∑ m ∈ BettinChandee.dyadic M,
          ∑ n ∈ (BettinChandee.dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
            ν u * α m * β n *
              BettinChandee.eC
                ((((ϑ * (u : ℤ) * (BettinChandee.invVal m n : ℤ) : ℤ) : ℝ)) / (n : ℝ))) =
      (letI := Classical.propDecidable;
        ∑ a ∈ Finset.Ioc ⌊A / 2⌋₊ ⌊A⌋₊,
          ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊M⌋₊,
            ∑ n ∈ (Finset.Ioc ⌊N / 2⌋₊ ⌊N⌋₊).filter (fun n : ℕ => Nat.Coprime m n),
              (let inv_m : ℤ := (ZMod.val ((m : ZMod n)⁻¹) : ℕ);
               ν a * α m * β n *
                 Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                   (((ϑ * (a : ℤ) * inv_m : ℤ) : ℂ) / (n : ℂ))))) := by
    unfold BettinChandee.dyadic BettinChandee.eC BettinChandee.invVal
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun n _ => ?_
    dsimp only; congr 2; congr 1; push_cast; rfl
  rw [heq]; exact h

def compHLo (j : ℕ) : ℕ :=
  if j = 0 then 1 else 2 ^ (j - 1) + 1

def compHHi (H j : ℕ) : ℕ :=
  min H (2 ^ j)

def compHBlock (H j : ℕ) : Finset ℤ :=
  (Finset.Icc (-(compHHi H j : ℤ)) (compHHi H j : ℤ)).filter (fun h : ℤ => compHLo j ≤ h.natAbs)

lemma compHLo_pos (j : ℕ) : 1 ≤ compHLo j := by
  unfold compHLo; split_ifs
  · exact le_rfl
  · exact Nat.succ_le_succ (Nat.zero_le _)

lemma compHBlock_disjoint (H : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 H + 2)) : Set ℕ) (compHBlock H) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (compHBlock H j₁) (compHBlock H j₂)
  rw [Finset.disjoint_left]
  intro h hh₁ hh₂
  have h1 := Finset.mem_filter.mp hh₁
  have h2 := Finset.mem_filter.mp hh₂
  have h1I := Finset.mem_Icc.mp h1.1
  have h2I := Finset.mem_Icc.mp h2.1
  have habs1 : h.natAbs ≤ 2 ^ j₁ := (by omega : h.natAbs ≤ compHHi H j₁).trans (min_le_right _ _)
  have habs2 : h.natAbs ≤ 2 ^ j₂ := (by omega : h.natAbs ≤ compHHi H j₂).trans (min_le_right _ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ j₁ ≤ 2 ^ (j₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlo2 : compHLo j₂ = 2 ^ (j₂ - 1) + 1 := by
      unfold compHLo; exact ite_eq_right_iff.mpr fun _ => by omega
    have := h2.2; omega
  · have hpow : 2 ^ j₂ ≤ 2 ^ (j₁ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlo1 : compHLo j₁ = 2 ^ (j₁ - 1) + 1 := by
      unfold compHLo; exact ite_eq_right_iff.mpr fun _ => by omega
    have := h1.2; omega

lemma comp_signed_Icc_eq_biUnion_hBlock {H : ℕ} (hH : 1 ≤ H) :
    (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0) =
      (Finset.range (Nat.log 2 H + 2)).biUnion (compHBlock H) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, compHBlock]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hne⟩
    have habs_pos : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hne
    have habs_le : h.natAbs ≤ H := by omega
    by_cases h1 : h.natAbs = 1
    · have hh0 : compHHi H 0 = 1 := by unfold compHHi; omega
      refine ⟨0, by omega, ⟨by omega, by omega⟩, by unfold compHLo; simp; omega⟩
    · set k : ℕ := Nat.log 2 (h.natAbs - 1)
      have h2k_le : 2 ^ k ≤ h.natAbs - 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt_2k1 : h.natAbs - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
      have hk_le : k ≤ Nat.log 2 H := Nat.log_mono_right (by omega)
      have hle_hi : h.natAbs ≤ compHHi H (k + 1) := by unfold compHHi; exact le_min habs_le (by omega)
      refine ⟨k + 1, by omega, ⟨by omega, by omega⟩, ?_⟩
      unfold compHLo; rw [ite_eq_right_iff.mpr fun _ => by omega]; simp only [Nat.add_sub_cancel]; omega
  · rintro ⟨j, _, ⟨hlo, hhi⟩, habs⟩
    have hhi_le : compHHi H j ≤ H := min_le_left _ _
    have h1 : 1 ≤ h.natAbs := (compHLo_pos j).trans habs
    refine ⟨⟨by omega, by omega⟩, fun h0 => by subst h0; simp at h1⟩

lemma compHBlock_empty_of_gt {H j : ℕ} (hgt : compHHi H j < compHLo j) : compHBlock H j = ∅ := by
  ext h; simp only [compHBlock, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
  rintro ⟨⟨h1, h2⟩, h3⟩; omega

lemma comp_two_pow_le_two_mul_of_mem_range_log {H j : ℕ} (hH : 1 ≤ H)
    (hj : j ∈ Finset.range (Nat.log 2 H + 2)) : 2 ^ j ≤ 2 * H := by
  have h1 : 2 ^ j ≤ 2 ^ (Nat.log 2 H + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have h2 : 2 ^ (Nat.log 2 H) ≤ H := Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ'] at h1; omega

lemma comp_dyadic_two_pow (j : ℕ) :
    BettinChandee.dyadic ((2 ^ j : ℕ) : ℝ) =
      Finset.Ioc (if j = 0 then 0 else 2 ^ (j - 1)) (2 ^ j) := by
  unfold BettinChandee.dyadic; rw [Nat.floor_natCast]; congr 1
  by_cases hj : j = 0
  · subst hj; simp only [ite_true, pow_zero, Nat.cast_one]; rw [Nat.floor_eq_zero]; norm_num
  · rw [ite_eq_right_iff.mpr fun h => absurd h hj]
    have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiv : ((2 ^ j : ℕ) : ℝ) / 2 = ((2 ^ (j - 1) : ℕ) : ℝ) := by rw [hpow]; push_cast; ring
    rw [hdiv, Nat.floor_natCast]

lemma comp_hIcc_subset_dyadic {H j H' : ℕ} (hH' : H' ∈ Finset.Icc (compHLo j) (compHHi H j)) :
    Finset.Icc (compHLo j) H' ⊆ BettinChandee.dyadic ((2 ^ j : ℕ) : ℝ) := by
  rw [comp_dyadic_two_pow]; intro u hu
  have huI := Finset.mem_Icc.mp hu
  have hH'le : H' ≤ 2 ^ j := (Finset.mem_Icc.mp hH').2.trans (min_le_right _ _)
  refine Finset.mem_Ioc.mpr ⟨?_, huI.2.trans hH'le⟩
  unfold compHLo at huI; split_ifs at huI ⊢ <;> omega

noncomputable def compKMin (Q : ℝ) (S : ℕ) : ℕ :=
  (⌊Q⌋₊ - 1) / S + 1

noncomputable def compKMax (Q : ℝ) (S : ℕ) : ℕ :=
  ⌊2 * Q⌋₊ / S

noncomputable def compKLo (Q : ℝ) (S j : ℕ) : ℕ :=
  max (compKMin Q S) (if j = 0 then 1 else 2 ^ (j - 1) + 1)

noncomputable def compKHi (Q : ℝ) (S j : ℕ) : ℕ :=
  min (compKMax Q S) (2 ^ j)

lemma compKMin_pos (Q : ℝ) (S : ℕ) : 1 ≤ compKMin Q S :=
  Nat.succ_le_succ (Nat.zero_le _)

lemma mem_Icc_compKMin_compKMax_iff {Q : ℝ} {S k : ℕ} (hQ : 1 ≤ Q) (hS : 1 ≤ S) :
    k ∈ Finset.Icc (compKMin Q S) (compKMax Q S) ↔ ⌊Q⌋₊ ≤ S * k ∧ S * k ≤ ⌊2 * Q⌋₊ := by
  have hflQ1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
  have hSpos : 0 < S := by omega
  simp only [Finset.mem_Icc, compKMin, compKMax]
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : (⌊Q⌋₊ - 1) / S < k := by omega
    have hlt2 : ⌊Q⌋₊ - 1 < k * S := (Nat.div_lt_iff_lt_mul hSpos).mp hlt
    have hle2 : k * S ≤ ⌊2 * Q⌋₊ := (Nat.le_div_iff_mul_le hSpos).mp h2
    rw [mul_comm] at hlt2 hle2
    exact ⟨by omega, hle2⟩
  · rintro ⟨h1, h2⟩
    have hlt : ⌊Q⌋₊ - 1 < k * S := by rw [mul_comm]; omega
    have hlt2 : (⌊Q⌋₊ - 1) / S < k := (Nat.div_lt_iff_lt_mul hSpos).mpr hlt
    have hle2 : k ≤ ⌊2 * Q⌋₊ / S := (Nat.le_div_iff_mul_le hSpos).mpr (by rwa [mul_comm])
    exact ⟨by omega, hle2⟩

lemma compKMin_compKMax_bounds {Q : ℝ} {S : ℕ} (hQ : 1 ≤ Q) (hS : 1 ≤ S) (hSQ : (S : ℝ) < Q) :
    1 ≤ compKMin Q S ∧ compKMin Q S ≤ compKMax Q S ∧ compKMax Q S ≤ 4 * compKMin Q S ∧
    Q / (2 * (S : ℝ)) ≤ (compKMin Q S : ℝ) ∧ (compKMax Q S : ℝ) ≤ 2 * Q / (S : ℝ) := by
  have hflQ1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
  have hS_le_flQ : S ≤ ⌊Q⌋₊ := Nat.le_floor hSQ.le
  have hSpos : 0 < S := by omega
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
  have hflQ_ge : Q / 2 ≤ (⌊Q⌋₊ : ℝ) := by
    have h1 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
    have h2 : (1 : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hflQ1
    linarith
  have hSkMin : ⌊Q⌋₊ ≤ S * compKMin Q S := by
    have h := (mem_Icc_compKMin_compKMax_iff hQ hS (k := compKMin Q S))
    have hlt : ⌊Q⌋₊ - 1 < S * compKMin Q S := by
      unfold compKMin
      have := Nat.lt_mul_div_succ (⌊Q⌋₊ - 1) hSpos
      omega
    omega
  have hKMin_ge : Q / (2 * (S : ℝ)) ≤ (compKMin Q S : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (⌊Q⌋₊ : ℝ) ≤ (S : ℝ) * (compKMin Q S : ℝ) := by exact_mod_cast hSkMin
    linarith
  have hKMax_le : (compKMax Q S : ℝ) ≤ 2 * Q / (S : ℝ) := by
    rw [le_div_iff₀ hS_posR]
    have h1 : compKMax Q S * S ≤ ⌊2 * Q⌋₊ := by
      unfold compKMax; rw [mul_comm]; exact Nat.mul_div_le ⌊2 * Q⌋₊ S
    have h2 : ((compKMax Q S : ℝ) * (S : ℝ)) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith))
  have hKMax_le_4 : compKMax Q S ≤ 4 * compKMin Q S := by
    have hR : (compKMax Q S : ℝ) ≤ 4 * (compKMin Q S : ℝ) := by
      calc (compKMax Q S : ℝ) ≤ 2 * Q / (S : ℝ) := hKMax_le
        _ = 4 * (Q / (2 * (S : ℝ))) := by field_simp [hS_posR.ne']; ring
        _ ≤ 4 * (compKMin Q S : ℝ) := by linarith
    exact_mod_cast hR
  have hKMin_le_KMax : compKMin Q S ≤ compKMax Q S := by
    have h2flQ : 2 * ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := by
      refine Nat.le_floor ?_
      have h1 : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le (by linarith)
      push_cast; linarith
    have h1 : ⌊Q⌋₊ + S ≤ ⌊2 * Q⌋₊ := by omega
    unfold compKMin compKMax
    have h2 : (⌊Q⌋₊ - 1) / S ≤ ⌊Q⌋₊ / S := Nat.div_le_div_right (Nat.sub_le _ _)
    have h3 : ⌊Q⌋₊ / S + 1 = (⌊Q⌋₊ + S) / S := (Nat.add_div_right ⌊Q⌋₊ hSpos).symm
    have h4 : (⌊Q⌋₊ + S) / S ≤ ⌊2 * Q⌋₊ / S := Nat.div_le_div_right h1
    omega
  exact ⟨compKMin_pos Q S, hKMin_le_KMax, hKMax_le_4, hKMin_ge, hKMax_le⟩

lemma compKBlock_disjoint (Q : ℝ) (S j₀ : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc j₀ (j₀ + 3)) : Set ℕ)
      (fun j => Finset.Icc (compKLo Q S j) (compKHi Q S j)) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (Finset.Icc (compKLo Q S j₁) (compKHi Q S j₁))
    (Finset.Icc (compKLo Q S j₂) (compKHi Q S j₂))
  rw [Finset.disjoint_left]; intro k hk₁ hk₂
  have h1 := Finset.mem_Icc.mp hk₁; have h2 := Finset.mem_Icc.mp hk₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hhi : k ≤ 2 ^ j₁ := h1.2.trans (min_le_right _ _)
    have hlo : 2 ^ (j₂ - 1) + 1 ≤ k := by
      have hj2 : j₂ ≠ 0 := by omega
      have h := (le_max_right (compKMin Q S) (if j₂ = 0 then 1 else 2 ^ (j₂ - 1) + 1)).trans h2.1
      rw [ite_eq_right_iff.mpr fun hm => absurd hm hj2] at h; exact h
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : j₁ ≤ j₂ - 1)
    omega
  · have hhi : k ≤ 2 ^ j₂ := h2.2.trans (min_le_right _ _)
    have hlo : 2 ^ (j₁ - 1) + 1 ≤ k := by
      have hj1 : j₁ ≠ 0 := by omega
      have h := (le_max_right (compKMin Q S) (if j₁ = 0 then 1 else 2 ^ (j₁ - 1) + 1)).trans h1.1
      rw [ite_eq_right_iff.mpr fun hm => absurd hm hj1] at h; exact h
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : j₂ ≤ j₁ - 1)
    omega

lemma compKIcc_eq_biUnion {Q : ℝ} {S : ℕ} (hQ : 1 ≤ Q) (hS : 1 ≤ S) (hSQ : (S : ℝ) < Q) :
    Finset.Icc (compKMin Q S) (compKMax Q S) =
      (Finset.Icc (Nat.log 2 (compKMin Q S)) (Nat.log 2 (compKMin Q S) + 3)).biUnion
        (fun j => Finset.Icc (compKLo Q S j) (compKHi Q S j)) := by
  obtain ⟨hK1_pos, _, hK2_le4, _, _⟩ := compKMin_compKMax_bounds hQ hS hSQ
  set K₁ := compKMin Q S
  set K₂ := compKMax Q S
  set j₀ := Nat.log 2 K₁
  have h2j₀_le : 2 ^ j₀ ≤ K₁ := Nat.pow_log_le_self 2 (by omega)
  have hK1_lt : K₁ < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K₁
  have hK2_lt : K₂ < 2 ^ (j₀ + 3) := by
    have hpow : 2 ^ (j₀ + 3) = 4 * 2 ^ (j₀ + 1) := by ring
    omega
  ext k; simp only [Finset.mem_Icc, Finset.mem_biUnion]
  constructor
  · rintro ⟨hklo, hkhi⟩
    by_cases hk1 : k = 1
    · subst hk1
      have hK1_eq : K₁ = 1 := by omega
      have hj₀_eq : j₀ = 0 := by dsimp [j₀]; rw [hK1_eq]; simp
      refine ⟨0, ⟨by omega, by omega⟩, ?_, ?_⟩
      · unfold compKLo; simp [K₁, hK1_eq]
      · unfold compKHi; exact le_min hkhi (by norm_num)
    · set m : ℕ := Nat.log 2 (k - 1)
      have h2m_le : 2 ^ m ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
      have hk_le : k ≤ 2 ^ (m + 1) := by
        have hlt : k - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (k - 1)
        omega
      have hj_ge : j₀ ≤ m + 1 := by
        by_contra hlt; push Not at hlt
        have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt
        omega
      have hj_le : m + 1 ≤ j₀ + 3 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : j₀ + 3 ≤ m)
        omega
      refine ⟨m + 1, ⟨hj_ge, hj_le⟩, ?_, le_min hkhi hk_le⟩
      unfold compKLo
      rw [ite_eq_right_iff.mpr fun hm => by omega]
      simp only [Nat.add_sub_cancel]
      exact max_le hklo (by omega)
  · rintro ⟨j, _, hlo, hhi⟩
    exact ⟨(le_max_left _ _).trans hlo, hhi.trans (min_le_left _ _)⟩

lemma comp_dyadic_mul_two_pow {s j : ℕ} (hj : 1 ≤ j) :
    BettinChandee.dyadic ((s * 2 ^ j : ℕ) : ℝ) = Finset.Ioc (s * 2 ^ (j - 1)) (s * 2 ^ j) := by
  unfold BettinChandee.dyadic; rw [Nat.floor_natCast]; congr 1
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hdiv : ((s * 2 ^ j : ℕ) : ℝ) / 2 = ((s * 2 ^ (j - 1) : ℕ) : ℝ) := by rw [hpow]; push_cast; ring
  rw [hdiv, Nat.floor_natCast]

lemma compKBlock_props {Q : ℝ} {S : ℕ} (hQ : 1 ≤ Q) (hS : 1 ≤ S) (hSQ : (S : ℝ) < Q)
    {j : ℕ} (hj : j ∈ Finset.Icc (Nat.log 2 (compKMin Q S)) (Nat.log 2 (compKMin Q S) + 3)) :
    Q / (4 * (S : ℝ)) ≤ ((2 ^ j : ℕ) : ℝ) ∧ ((2 ^ j : ℕ) : ℝ) ≤ 16 * Q / (S : ℝ) ∧
    Q / (2 * (S : ℝ)) ≤ (compKLo Q S j : ℝ) ∧ 1 ≤ compKLo Q S j ∧
    compKHi Q S j ≤ 2 * compKLo Q S j ∧
    ∀ s : ℕ, 1 ≤ s → ∀ K' ∈ Finset.Icc (compKLo Q S j) (compKHi Q S j),
      (Finset.Icc (compKLo Q S j) K').image (fun k => s * k) ⊆
        BettinChandee.dyadic ((s * 2 ^ j : ℕ) : ℝ) := by
  obtain ⟨hK1_pos, hK1_le_K2, _, hK1_ge, hK2_le⟩ := compKMin_compKMax_bounds hQ hS hSQ
  set K₁ := compKMin Q S
  set K₂ := compKMax Q S
  set j₀ := Nat.log 2 K₁
  have hjI := Finset.mem_Icc.mp hj
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have h2j₀_ge : Q / (4 * (S : ℝ)) ≤ ((2 ^ j₀ : ℕ) : ℝ) := by
    have hlt : K₁ < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K₁
    have h1 : (K₁ : ℝ) ≤ 2 * ((2 ^ j₀ : ℕ) : ℝ) := by
      have : K₁ ≤ 2 * 2 ^ j₀ := by rw [pow_succ'] at hlt; omega
      exact_mod_cast this
    have h2 : Q / (4 * (S : ℝ)) = (Q / (2 * (S : ℝ))) / 2 := by field_simp [hS_posR.ne']; ring
    linarith
  have h2j_ge : Q / (4 * (S : ℝ)) ≤ ((2 ^ j : ℕ) : ℝ) :=
    h2j₀_ge.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hjI.1)
  have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ 16 * Q / (S : ℝ) := by
    have h1 : 2 ^ j ≤ 2 ^ (j₀ + 3) := Nat.pow_le_pow_right (by norm_num) hjI.2
    have h2 : 2 ^ j₀ ≤ K₁ := Nat.pow_log_le_self 2 (by omega)
    have h3 : 2 ^ j ≤ 8 * K₂ := by
      have : 2 ^ (j₀ + 3) = 8 * 2 ^ j₀ := by ring
      omega
    have h4 : ((2 ^ j : ℕ) : ℝ) ≤ 8 * (K₂ : ℝ) := by exact_mod_cast h3
    calc ((2 ^ j : ℕ) : ℝ) ≤ 8 * (K₂ : ℝ) := h4
      _ ≤ 8 * (2 * Q / (S : ℝ)) := by linarith
      _ = 16 * Q / (S : ℝ) := by ring
  have hkLo_ge : Q / (2 * (S : ℝ)) ≤ (compKLo Q S j : ℝ) :=
    hK1_ge.trans (by exact_mod_cast le_max_left K₁ _)
  have hkLo_pos : 1 ≤ compKLo Q S j := hK1_pos.trans (le_max_left K₁ _)
  have hkHi_le : compKHi Q S j ≤ 2 * compKLo Q S j := by
    have h1 : compKHi Q S j ≤ 2 ^ j := min_le_right _ _
    by_cases hj0 : j = 0
    · subst hj0; simp only [pow_zero] at h1; omega
    · have h2 : 2 ^ (j - 1) + 1 ≤ compKLo Q S j := by
        unfold compKLo
        rw [ite_eq_right_iff.mpr fun hm => absurd hm hj0]
        exact le_max_right _ _
      have h3 : 2 ^ j = 2 * 2 ^ (j - 1) := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      omega
  refine ⟨h2j_ge, h2j_le, hkLo_ge, hkLo_pos, hkHi_le, fun s hs K' hK' m hm => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
  have hkI := Finset.mem_Icc.mp hk
  have hK'le : K' ≤ 2 ^ j := (Finset.mem_Icc.mp hK').2.trans (min_le_right _ _)
  by_cases hj0 : j = 0
  · subst hj0
    have hk_eq : k = 1 := by omega
    subst hk_eq
    simp only [pow_zero, mul_one]
    unfold BettinChandee.dyadic
    rw [Nat.floor_natCast]
    refine Finset.mem_Ioc.mpr ⟨?_, le_rfl⟩
    rw [Nat.floor_lt (by positivity)]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    linarith
  · rw [comp_dyadic_mul_two_pow (by omega : 1 ≤ j)]
    have hk_lo : 2 ^ (j - 1) + 1 ≤ k := by
      have h := (le_max_right K₁ (if j = 0 then 1 else 2 ^ (j - 1) + 1)).trans hkI.1
      rw [ite_eq_right_iff.mpr fun hm => absurd hm hj0] at h; exact h
    exact Finset.mem_Ioc.mpr
      ⟨Nat.mul_lt_mul_of_pos_left (by omega : 2 ^ (j - 1) < k) (by omega),
       Nat.mul_le_mul_left s (hkI.2.trans hK'le)⟩

lemma comp_sum_dyadic_pow2_eq {α : Type*} [AddCommMonoid α] {j H₁ H' : ℕ}
    (hsub : Finset.Icc H₁ H' ⊆ BettinChandee.dyadic ((2 ^ j : ℕ) : ℝ))
    (G : ℕ → α) (hzero : ∀ u, u ∉ Finset.Icc H₁ H' → G u = 0) :
    ∑ u ∈ BettinChandee.dyadic ((2 ^ j : ℕ) : ℝ), G u = ∑ u ∈ Finset.Icc H₁ H', G u :=
  (Finset.sum_subset hsub fun u _ hu => hzero u hu).symm

lemma comp_sum_dyadic_mul_eq {α : Type*} [AddCommMonoid α] {s j K₁ K' : ℕ}
    (hs : 1 ≤ s)
    (hsub : (Finset.Icc K₁ K').image (fun q => s * q) ⊆ BettinChandee.dyadic ((s * 2 ^ j : ℕ) : ℝ))
    (G : ℕ → α) (hzero : ∀ m, ¬ (s ∣ m ∧ m / s ∈ Finset.Icc K₁ K') → G m = 0) :
    ∑ m ∈ BettinChandee.dyadic ((s * 2 ^ j : ℕ) : ℝ), G m = ∑ q ∈ Finset.Icc K₁ K', G (s * q) := by
  have hstep1 : ∑ m ∈ BettinChandee.dyadic ((s * 2 ^ j : ℕ) : ℝ), G m =
      ∑ m ∈ (Finset.Icc K₁ K').image (fun q => s * q), G m := by
    refine (Finset.sum_subset hsub fun m _ hm => hzero m ?_).symm
    rintro ⟨hdvd, hmem⟩
    exact hm (Finset.mem_image.mpr ⟨m / s, hmem, Nat.mul_div_cancel' hdvd⟩)
  rw [hstep1, Finset.sum_image]
  intro q₁ _ q₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) heq

abbrev compValidDelta (n₁ n₂ δ δ₁ δ₂ : ℕ) : Prop :=
  FouvryRadziwill.IsSmoothOver δ δ₁ ∧
  FouvryRadziwill.IsSmoothOver δ δ₂ ∧
  Nat.Coprime δ₁ δ₂ ∧
  n₁ % δ = n₂ % δ ∧
  Nat.Coprime n₁ (δ * δ₁) ∧
  Nat.Coprime n₂ (δ * δ₂)

lemma comp_coprime_of_isSmoothOver {a b m : ℕ}
    (hsm : FouvryRadziwill.IsSmoothOver b m) (hcop : Nat.Coprime a b) :
    Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpdvd.trans (Nat.gcd_dvd_left a m)
  have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_right a m)
  have hpb : p ∣ b := hsm p hp hpm
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

lemma comp_coprime_d1k1_d2k2 {δ δ₁ δ₂ k₁ k₂ : ℕ}
    (hs1 : FouvryRadziwill.IsSmoothOver δ δ₁) (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂)
    (hc_d12 : Nat.Coprime δ₁ δ₂) (hc_k1d : Nat.Coprime k₁ δ)
    (hc_k2d : Nat.Coprime k₂ δ) (hc_k12 : Nat.Coprime k₁ k₂) :
    Nat.Coprime (δ₁ * k₁) (δ₂ * k₂) := by
  have hc_k1_d2 : Nat.Coprime k₁ δ₂ := comp_coprime_of_isSmoothOver hs2 hc_k1d
  have hc_d1_k2 : Nat.Coprime δ₁ k₂ := (comp_coprime_of_isSmoothOver hs1 hc_k2d).symm
  exact (hc_d12.mul_left hc_k1_d2).mul_right (hc_d1_k2.mul_left hc_k12)

lemma comp_coprime_bc_iff {n₁ n₂ δ δ₁ δ₂ k₁ k₂ : ℕ}
    (hn1 : 1 ≤ n₁) (hn2 : 1 ≤ n₂)
    (hδ : 1 ≤ δ) (hδ1 : 1 ≤ δ₁) (hδ2 : 1 ≤ δ₂) (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
    (hv : compValidDelta n₁ n₂ δ δ₁ δ₂)
    (hc_k1d : Nat.Coprime k₁ δ) (hc_k2d : Nat.Coprime k₂ δ)
    (hc_n1k1 : Nat.Coprime n₁ k₁) (hc_n2k2 : Nat.Coprime n₂ k₂) :
    Nat.Coprime
      ((δ * δ₁ * δ₂) * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
        FouvryRadziwill.nRed2 n₁ n₂ * k₁)
      (FouvryRadziwill.nPrime1 n₁ n₂ * k₂) ↔
      Nat.Coprime k₁ k₂ := by
  constructor
  · intro hcop
    exact (hcop.coprime_dvd_left (dvd_mul_left k₁ _)).coprime_dvd_right (dvd_mul_left k₂ _)
  · intro hc_k12
    obtain ⟨hs1, hs2, hc_d12, _, hc_n1dd1, hc_n2dd2⟩ := hv
    have hc12 := comp_coprime_d1k1_d2k2 hs1 hs2 hc_d12 hc_k1d hc_k2d hc_k12
    obtain ⟨hgd, hsm1, hsm2, hpr1, hpr2⟩ :=
      q_decomp_unique hδ hδ1 hδ2 hk1 hk2 hs1 hs2 hc12 hc_k1d hc_k2d
    have hq1_pos : 1 ≤ δ * δ₁ * k₁ := Nat.mul_pos (Nat.mul_pos hδ hδ1) hk1
    have hq2_pos : 1 ≤ δ * δ₂ * k₂ := Nat.mul_pos (Nat.mul_pos hδ hδ2) hk2
    have hcn1 : Nat.Coprime n₁ (δ * δ₁ * k₁) := hc_n1dd1.mul_right hc_n1k1
    have hcn2 : Nat.Coprime n₂ (δ * δ₂ * k₂) := hc_n2dd2.mul_right hc_n2k2
    have hbig := (comp_coprime_pairs hq1_pos hq2_pos hn1 hn2 hcn1 hcn2).2.2.2.2.2.2.2.2.2.2.1
    have hγ_eq : qGamma (δ * δ₁ * k₁) (δ * δ₂ * k₂) = δ * δ₁ * δ₂ := by
      unfold qGamma; rw [hgd, hsm1, hsm2]
    rwa [hγ_eq, hpr1, hpr2] at hbig

lemma compWErr1Phase_eq_split {M t : ℝ} {a h : ℤ} {n₁ n₂ δ δ₁ δ₂ k₁ k₂ r₁ r₂ : ℕ}
    (hn1 : 1 ≤ n₁) (hδ : 1 ≤ δ) (hδ1 : 1 ≤ δ₁) (hδ2 : 1 ≤ δ₂) (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
    (hs1 : FouvryRadziwill.IsSmoothOver δ δ₁) (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂)
    (hc_d12 : Nat.Coprime δ₁ δ₂) (hc_k1d : Nat.Coprime k₁ δ)
    (hc_k2d : Nat.Coprime k₂ δ) (hc_k12 : Nat.Coprime k₁ k₂)
    (hr1 : k₁ % ((δ * δ₁ * δ₂) * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂) = r₁)
    (hr2 : k₂ % ((δ * δ₁ * δ₂) * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂) = r₂) :
    let γ := δ * δ₁ * δ₂
    let d := FouvryRadziwill.nGcd n₁ n₂
    let d₁ := FouvryRadziwill.nSmooth n₁ n₂
    let ν₁' := FouvryRadziwill.nPrime1 n₁ n₂
    let ν₂ := FouvryRadziwill.nRed2 n₁ n₂
    let lam := crtGammaSol δ δ₁ δ₂ n₁ n₂
    let θ : ℝ := ((a : ℝ) / ((d * d₁ * ν₁' : ℕ) : ℝ) - t * M) / (γ : ℝ)
    compWErr1Phase M a h t (δ * δ₁ * k₁) (δ * δ₂ * k₂) n₁ n₂ =
      (BettinChandee.eC ((((a * lam * h *
          (BettinChandee.invVal (r₁ * r₂) γ : ℤ) : ℤ) : ℝ)) / ((γ : ℕ) : ℝ)) *
       BettinChandee.eC (-(((a * h : ℤ) *
          (BettinChandee.invVal (ν₁' * r₁ * r₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
          ((γ * d * d₁ : ℕ) : ℝ)) *
       BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
          (BettinChandee.invVal (γ * d * d₁ * ν₂ * k₁) (ν₁' * k₂) : ℤ) : ℤ) : ℝ)) /
          ((ν₁' * k₂ : ℕ) : ℝ))) *
      BettinChandee.eC (θ * (h : ℝ) / ((k₁ : ℝ) * (k₂ : ℝ))) := by
  dsimp only
  set γ := δ * δ₁ * δ₂
  set d := FouvryRadziwill.nGcd n₁ n₂
  set d₁ := FouvryRadziwill.nSmooth n₁ n₂
  set ν₁' := FouvryRadziwill.nPrime1 n₁ n₂
  set ν₂ := FouvryRadziwill.nRed2 n₁ n₂
  set lam := crtGammaSol δ δ₁ δ₂ n₁ n₂
  have hc12 := comp_coprime_d1k1_d2k2 hs1 hs2 hc_d12 hc_k1d hc_k2d hc_k12
  obtain ⟨hgd, hsm1, hsm2, hpr1, hpr2⟩ :=
    q_decomp_unique hδ hδ1 hδ2 hk1 hk2 hs1 hs2 hc12 hc_k1d hc_k2d
  have hγ_eq : qGamma (δ * δ₁ * k₁) (δ * δ₂ * k₂) = γ := by
    unfold qGamma; rw [hgd, hsm1, hsm2]
  have hmod1 : k₁ ≡ r₁ [MOD γ * d * d₁] := by
    rw [← hr1]; exact (Nat.mod_modEq k₁ (γ * d * d₁)).symm
  have hmod2 : k₂ ≡ r₂ [MOD γ * d * d₁] := by
    rw [← hr2]; exact (Nat.mod_modEq k₂ (γ * d * d₁)).symm
  have hγ_dvd : γ ∣ γ * d * d₁ := ⟨d * d₁, by ring⟩
  have hinv_g : BettinChandee.invVal (k₁ * k₂) γ = BettinChandee.invVal (r₁ * r₂) γ :=
    BettinChandee.invVal_eq_of_modEq ((hmod1.of_dvd hγ_dvd).mul (hmod2.of_dvd hγ_dvd))
  have hinv_gdd1 : BettinChandee.invVal (ν₁' * k₁ * k₂) (γ * d * d₁) =
      BettinChandee.invVal (ν₁' * r₁ * r₂) (γ * d * d₁) :=
    BettinChandee.invVal_eq_of_modEq ((hmod1.mul_left ν₁').mul hmod2)
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos hδ hδ1) hδ2
  have hγ0 : (γ : ℝ) ≠ 0 := by positivity
  have hd0 : ((d * d₁ * ν₁' : ℕ) : ℝ) ≠ 0 := by
    rw [show d * d₁ * ν₁' = n₁ from (FouvryRadziwill.n1_eq_decomp hn1).symm]; positivity
  have hk10 : (k₁ : ℝ) ≠ 0 := by positivity
  have hk20 : (k₂ : ℝ) ≠ 0 := by positivity
  have h12 :
      BettinChandee.eC (((a * h : ℤ) : ℝ) / ((γ * d * d₁ * ν₁' * k₁ * k₂ : ℕ) : ℝ)) *
      BettinChandee.eC (-(t * (h : ℝ) * M / ((γ * k₁ * k₂ : ℕ) : ℝ))) =
        BettinChandee.eC
          ((((a : ℝ) / ((d * d₁ * ν₁' : ℕ) : ℝ) - t * M) / (γ : ℝ)) *
            (h : ℝ) / ((k₁ : ℝ) * (k₂ : ℝ))) := by
    rw [← BettinChandee.eC_add]; congr 1
    have hc1 : ((γ * d * d₁ * ν₁' * k₁ * k₂ : ℕ) : ℝ) =
        (γ : ℝ) * ((d * d₁ * ν₁' : ℕ) : ℝ) * (k₁ : ℝ) * (k₂ : ℝ) := by push_cast; ring
    have hc2 : ((γ * k₁ * k₂ : ℕ) : ℝ) = (γ : ℝ) * (k₁ : ℝ) * (k₂ : ℝ) := by push_cast; ring
    rw [hc1, hc2]; push_cast; field_simp [hγ0, hd0, hk10, hk20]; ring
  unfold compWErr1Phase
  dsimp only
  rw [hgd, hsm1, hsm2, hpr1, hpr2, hγ_eq]
  change BettinChandee.eC (((a * h : ℤ) : ℝ) / ((γ * d * d₁ * ν₁' * k₁ * k₂ : ℕ) : ℝ)) *
    BettinChandee.eC (-(t * (h : ℝ) * M / ((γ * k₁ * k₂ : ℕ) : ℝ))) *
    BettinChandee.eC ((((a * lam * h *
        (BettinChandee.invVal (k₁ * k₂) γ : ℤ) : ℤ) : ℝ)) / ((γ : ℕ) : ℝ)) *
    BettinChandee.eC (-(((a * h : ℤ) *
        (BettinChandee.invVal (ν₁' * k₁ * k₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
        ((γ * d * d₁ : ℕ) : ℝ)) *
    BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
        (BettinChandee.invVal (γ * d * d₁ * ν₂ * k₁) (ν₁' * k₂) : ℤ) : ℤ) : ℝ)) /
        ((ν₁' * k₂ : ℕ) : ℝ)) = _
  rw [h12, hinv_g, hinv_gdd1]; ring

lemma comp_abs_theta_le {M N x t : ℝ} {a : ℤ} {n₁ n₂ γ : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hγ : 1 ≤ γ) (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) :
    |((a : ℝ) /
        ((FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
          FouvryRadziwill.nPrime1 n₁ n₂ : ℕ) : ℝ) - t * M) / (γ : ℝ)| ≤
      3 * M / (γ : ℝ) := by
  have hn1_pos : 1 ≤ n₁ := FouvryRadziwill.dyadic2_pos (by linarith) hn1
  have hn1_gt : N < (n₁ : ℝ) := FouvryRadziwill.dyadic2_gt (by linarith) hn1
  rw [show FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
      FouvryRadziwill.nPrime1 n₁ n₂ = n₁ from (FouvryRadziwill.n1_eq_decomp hn1_pos).symm]
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have ha_abs : |(a : ℝ)| ≤ M * N / 3 := by
    have h1 : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    linarith
  have hdiv : |(a : ℝ) / (n₁ : ℝ)| ≤ M / 3 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n₁ : ℝ))]
    calc |(a : ℝ)| / (n₁ : ℝ) ≤ (M * N / 3) / (n₁ : ℝ) :=
          div_le_div_of_nonneg_right ha_abs (by linarith)
      _ ≤ (M * N / 3) / N := div_le_div_of_nonneg_left (by positivity) hN_pos hn1_gt.le
      _ = M / 3 := by field_simp [hN_pos.ne']
  have htm : |t * M| ≤ (5 / 2) * M := by rw [abs_of_pos (by positivity)]; nlinarith
  have hnum : |(a : ℝ) / (n₁ : ℝ) - t * M| ≤ 3 * M := (abs_sub _ _).trans (by linarith)
  rw [abs_div, abs_of_pos hγ_pos]
  exact div_le_div_of_nonneg_right hnum hγ_pos.le

lemma comp_natAbs_theta_bc_bounds {N D : ℝ} {a : ℤ} {n₁ n₂ : ℕ}
    (hN2 : 2 ≤ N) (hDN : D < N) (ha1 : 1 ≤ a.natAbs)
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D) :
    let ϑ₀ : ℤ := a * (((FouvryRadziwill.nSmooth n₁ n₂ * FouvryRadziwill.nPrime1 n₁ n₂ : ℕ) : ℤ) -
      (FouvryRadziwill.nRed2 n₁ n₂ : ℤ))
    ϑ₀ ≠ 0 ∧ (ϑ₀.natAbs : ℝ) ≤ (a.natAbs : ℝ) * (2 * N / (FouvryRadziwill.nGcd n₁ n₂ : ℝ)) := by
  dsimp only
  have hn1_pos : 1 ≤ n₁ := FouvryRadziwill.dyadic2_pos (by linarith) hn1
  have hn2_pos : 1 ≤ n₂ := FouvryRadziwill.dyadic2_pos (by linarith) hn2
  have hn1_gt : N < (n₁ : ℝ) := FouvryRadziwill.dyadic2_gt (by linarith) hn1
  have hn1_le : (n₁ : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith) hn1
  have hn2_le : (n₂ : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith) hn2
  have hd_lt : FouvryRadziwill.nGcd n₁ n₂ < n₁ := by
    exact_mod_cast (lt_of_le_of_lt hd_le (lt_trans hDN hn1_gt))
  refine ⟨mul_ne_zero (Int.natAbs_pos.mp (by omega))
    (FouvryRadziwill.decomp_diff_ne_zero hn1_pos hn2_pos hd_lt), ?_⟩
  rw [Int.natAbs_mul, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  set u : ℕ := FouvryRadziwill.nSmooth n₁ n₂ * FouvryRadziwill.nPrime1 n₁ n₂
  set v : ℕ := FouvryRadziwill.nRed2 n₁ n₂
  have hd_pos : (0 : ℝ) < (FouvryRadziwill.nGcd n₁ n₂ : ℝ) := by
    exact_mod_cast FouvryRadziwill.nGcd_pos (n₂ := n₂) hn1_pos
  have hu_le : (u : ℝ) ≤ 2 * N / (FouvryRadziwill.nGcd n₁ n₂ : ℝ) := by
    have hmul : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) * (u : ℝ) = (n₁ : ℝ) := by
      exact_mod_cast (show FouvryRadziwill.nGcd n₁ n₂ * u = n₁ by
        dsimp [u]; rw [← mul_assoc]; exact (FouvryRadziwill.n1_eq_decomp hn1_pos).symm)
    rw [le_div_iff₀ hd_pos]; linarith
  have hv_le : (v : ℝ) ≤ 2 * N / (FouvryRadziwill.nGcd n₁ n₂ : ℝ) := by
    have hmul : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) * (v : ℝ) = (n₂ : ℝ) := by
      exact_mod_cast (show FouvryRadziwill.nGcd n₁ n₂ * v = n₂ from
        FouvryRadziwill.n2_eq_decomp.symm)
    rw [le_div_iff₀ hd_pos]; linarith
  have hnat : (((u : ℤ) - (v : ℤ)).natAbs) ≤ max u v := by
    by_cases h : v ≤ u
    · have : ((u : ℤ) - (v : ℤ)).natAbs = u - v := by omega
      omega
    · have : ((u : ℤ) - (v : ℤ)).natAbs = v - u := by omega
      omega
  calc ((((u : ℤ) - (v : ℤ)).natAbs : ℕ) : ℝ) ≤ ((max u v : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = max (u : ℝ) (v : ℝ) := by exact_mod_cast Nat.cast_max u v
    _ ≤ 2 * N / (FouvryRadziwill.nGcd n₁ n₂ : ℝ) := max_le hu_le hv_le

noncomputable def compQTerm (M Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c : ℕ → ℂ)
    (n₁ n₂ q₁ q₂ : ℕ) : ℂ :=
  if q₁ ∈ compSet Q a ∧ q₂ ∈ compSet Q a ∧
     (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D ∧
     Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂
  then
    (c q₁ * starRingEnd ℂ (c q₂)) /
      (((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) : ℂ) *
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
      compWErr1Phase M a h t q₁ q₂ n₁ n₂
  else 0

noncomputable def compKTerm (M Q : ℝ) (a h : ℤ) (t : ℝ) (c : ℕ → ℂ)
    (n₁ n₂ δ δ₁ δ₂ k₁ k₂ : ℕ) : ℂ :=
  if δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
     Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
     Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂
  then
    (c (δ * δ₁ * k₁) * starRingEnd ℂ (c (δ * δ₂ * k₂))) /
      (((δ * δ₁ * δ₂ * k₁ * k₂ : ℕ) : ℝ) : ℂ) *
    compWErr1Phase M a h t (δ * δ₁ * k₁) (δ * δ₂ * k₂) n₁ n₂
  else 0

noncomputable def compCoreF (Q : ℝ) (a : ℤ) (c : ℕ → ℂ) (n₁ n₂ δ δ₁ δ₂ r₁ r₂ : ℕ)
    (h : ℤ) (k₁ k₂ : ℕ) : ℂ :=
  let γ := δ * δ₁ * δ₂
  let d := FouvryRadziwill.nGcd n₁ n₂
  let d₁ := FouvryRadziwill.nSmooth n₁ n₂
  let ν₁' := FouvryRadziwill.nPrime1 n₁ n₂
  let ν₂ := FouvryRadziwill.nRed2 n₁ n₂
  let lam := crtGammaSol δ δ₁ δ₂ n₁ n₂
  if δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
     k₁ % (γ * d * d₁) = r₁ ∧ k₂ % (γ * d * d₁) = r₂ ∧
     Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
     Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂
  then
    (c (δ * δ₁ * k₁) * starRingEnd ℂ (c (δ * δ₂ * k₂))) /
      (((γ * k₁ * k₂ : ℕ) : ℝ) : ℂ) *
    BettinChandee.eC ((((a * lam * h *
        (BettinChandee.invVal (r₁ * r₂) γ : ℤ) : ℤ) : ℝ)) / ((γ : ℕ) : ℝ)) *
    BettinChandee.eC (-(((a * h : ℤ) *
        (BettinChandee.invVal (ν₁' * r₁ * r₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
        ((γ * d * d₁ : ℕ) : ℝ)) *
    BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
        (BettinChandee.invVal (γ * d * d₁ * ν₂ * k₁) (ν₁' * k₂) : ℤ) : ℤ) : ℝ)) /
        ((ν₁' * k₂ : ℕ) : ℝ))
  else 0

noncomputable def compBcNu (a sgn : ℤ) (n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' : ℕ) (u : ℕ) : ℂ :=
  let γ := δ * δ₁ * δ₂
  let d := FouvryRadziwill.nGcd n₁ n₂
  let d₁ := FouvryRadziwill.nSmooth n₁ n₂
  let ν₁' := FouvryRadziwill.nPrime1 n₁ n₂
  let lam := crtGammaSol δ δ₁ δ₂ n₁ n₂
  if u ∈ Finset.Icc (compHLo j_h) H' then
    BettinChandee.eC ((((a * lam * (sgn * (u : ℤ)) *
      (BettinChandee.invVal (r₁ * r₂) γ : ℤ) : ℤ) : ℝ)) / ((γ : ℕ) : ℝ)) *
    BettinChandee.eC (-(((a * (sgn * (u : ℤ)) : ℤ) *
      (BettinChandee.invVal (ν₁' * r₁ * r₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
      ((γ * d * d₁ : ℕ) : ℝ))
  else 0

noncomputable def compBcWt1 (Q : ℝ) (a : ℤ) (c : ℕ → ℂ) (n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' : ℕ)
    (m : ℕ) : ℂ :=
  let γ := δ * δ₁ * δ₂
  let s₁ := γ * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
    FouvryRadziwill.nRed2 n₁ n₂
  let modm := γ * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂
  if s₁ ∣ m ∧ m / s₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) K' ∧
     δ * δ₁ * (m / s₁) ∈ compSet Q a ∧ m / s₁ % modm = r₁ ∧
     Nat.Coprime (m / s₁) δ ∧ Nat.Coprime n₁ (m / s₁)
  then c (δ * δ₁ * (m / s₁)) / ((γ * (m / s₁) : ℕ) : ℂ)
  else 0

noncomputable def compBcWt2 (Q : ℝ) (a : ℤ) (c : ℕ → ℂ) (n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' : ℕ)
    (n : ℕ) : ℂ :=
  let γ := δ * δ₁ * δ₂
  let s₂ := FouvryRadziwill.nPrime1 n₁ n₂
  let modm := γ * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂
  if s₂ ∣ n ∧ n / s₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) L' ∧
     δ * δ₂ * (n / s₂) ∈ compSet Q a ∧ n / s₂ % modm = r₂ ∧
     Nat.Coprime (n / s₂) δ ∧ Nat.Coprime n₂ (n / s₂)
  then starRingEnd ℂ (c (δ * δ₂ * (n / s₂))) / ((n / s₂ : ℕ) : ℂ)
  else 0

lemma compWErr1Core_eq_sum_n_q (M N Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ) :
    compWErr1Core M N Q D H a t c β =
      ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
            (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compQTerm M Q D H a t c n₁ n₂ q₁ q₂ := by
  let term : ℕ → ℕ → ℕ → ℕ → ℂ := fun q₁ q₂ n₁ n₂ =>
    if (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D then
      β n₁ * starRingEnd ℂ (β n₂) * compQTerm M Q D H a t c n₁ n₂ q₁ q₂
    else 0
  have hlhs :
      compWErr1Core M N Q D H a t c β =
        ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, term q₁ q₂ n₁ n₂ := by
    unfold compWErr1Core
    refine Finset.sum_congr rfl fun q₁ hq1 => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₂ hq2 => ?_
    by_cases hqd : (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D
    · rw [ite_eq_left_iff.mpr fun h => absurd hqd h, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      by_cases hcn1 : Nat.Coprime n₁ q₁
      · rw [ite_eq_left_iff.mpr fun h => absurd hcn1 h, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        dsimp only [term]
        by_cases hcn2 : Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D
        · have hcn2' : Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D := hcn2
          rw [ite_eq_left_iff.mpr fun h => absurd hcn2' h,
            ite_eq_left_iff.mpr fun h => absurd ⟨hcn2.2.2.1, hcn2.2.2.2⟩ h]
          have hqt : compQTerm M Q D H a t c n₁ n₂ q₁ q₂ =
              (c q₁ * starRingEnd ℂ (c q₂)) /
                (((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) : ℂ) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                compWErr1Phase M a h t q₁ q₂ n₁ n₂ := by
            dsimp only [compQTerm]
            exact ite_eq_left_iff.mpr fun hx =>
              absurd ⟨hq1, hq2, hqd.1, hqd.2.1, hqd.2.2, hcn1, hcn2.1, hcn2.2.1⟩ hx
          rw [hqt]; ring
        · have hcn2' : ¬ (Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D) := hcn2
          rw [ite_eq_right_iff.mpr fun h => absurd h hcn2']
          by_cases hd : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧
              (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D
          · rw [ite_eq_left_iff.mpr fun h => absurd hd h]
            have h0 : compQTerm M Q D H a t c n₁ n₂ q₁ q₂ = 0 := by
              dsimp only [compQTerm]
              exact ite_eq_right_iff.mpr fun hx =>
                absurd ⟨hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2, hd.1, hd.2⟩ hcn2
            simp [h0]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hd]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hcn1]; symm
        refine Finset.sum_eq_zero fun n₂ _ => ?_; dsimp only [term]
        split_ifs
        · have h0 : compQTerm M Q D H a t c n₁ n₂ q₁ q₂ = 0 := by
            dsimp only [compQTerm]
            exact ite_eq_right_iff.mpr fun hx => absurd hx.2.2.2.2.2.1 hcn1
          simp [h0]
        · rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h hqd]; symm
      refine Finset.sum_eq_zero fun n₁ _ => Finset.sum_eq_zero fun n₂ _ => ?_; dsimp only [term]
      split_ifs
      · have h0 : compQTerm M Q D H a t c n₁ n₂ q₁ q₂ = 0 := by
          dsimp only [compQTerm]
          exact ite_eq_right_iff.mpr fun hx => absurd ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩ hqd
        simp [h0]
      · rfl
  have hrhs :
      (∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
            (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compQTerm M Q D H a t c n₁ n₂ q₁ q₂) =
        ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, term q₁ q₂ n₁ n₂ := by
    refine Finset.sum_congr rfl fun n₁ _ => ?_; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases hd : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D
    · rw [ite_eq_left_iff.mpr fun h => absurd hd h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
        dsimp only [term]; rw [ite_eq_left_iff.mpr fun h => absurd hd h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hd]; symm
      refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
      dsimp only [term]; exact ite_eq_right_iff.mpr fun h => absurd h hd
  rw [hlhs, hrhs]
  calc ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, term q₁ q₂ n₁ n₂
      = ∑ q₁ ∈ compSet Q a, ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ q₂ ∈ compSet Q a, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, term q₁ q₂ n₁ n₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ q₁ ∈ compSet Q a,
          ∑ q₂ ∈ compSet Q a, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, term q₁ q₂ n₁ n₂ :=
        Finset.sum_comm
    _ = ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ q₁ ∈ compSet Q a,
          ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ q₂ ∈ compSet Q a, term q₁ q₂ n₁ n₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma comp_sum_q_fixed_delta {M Q D : ℝ} {H : ℕ} {a : ℤ} {t : ℝ} {c : ℕ → ℂ}
    {n₁ n₂ δ δ₁ δ₂ : ℕ} (hQ : 1 ≤ Q) (hD : 1 ≤ D)
    (hδ : δ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ1 : δ₁ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ2 : δ₂ ∈ Finset.Icc 1 ⌊D⌋₊) :
    (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
      if qGcd q₁ q₂ = δ ∧ qSmooth1 q₁ q₂ = δ₁ ∧ qSmooth2 q₁ q₂ = δ₂ then
        compQTerm M Q D H a t c n₁ n₂ q₁ q₂
      else 0) =
    if compValidDelta n₁ n₂ δ δ₁ δ₂ then
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
          ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)),
            compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂
    else 0 := by
  have hδI := Finset.mem_Icc.mp hδ
  have hδ1I := Finset.mem_Icc.mp hδ1
  have hδ2I := Finset.mem_Icc.mp hδ2
  have hδ_pos : 1 ≤ δ := hδI.1
  have hδ1_pos : 1 ≤ δ₁ := hδ1I.1
  have hδ2_pos : 1 ≤ δ₂ := hδ2I.1
  have hδ_leD : (δ : ℝ) ≤ D :=
    (by exact_mod_cast hδI.2 : (δ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hδ1_leD : (δ₁ : ℝ) ≤ D :=
    (by exact_mod_cast hδ1I.2 : (δ₁ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hδ2_leD : (δ₂ : ℝ) ≤ D :=
    (by exact_mod_cast hδ2I.2 : (δ₂ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  set S₁ := δ * δ₁
  set S₂ := δ * δ₂
  have hS1_pos : 1 ≤ S₁ := Nat.mul_pos hδ_pos hδ1_pos
  have hS2_pos : 1 ≤ S₂ := Nat.mul_pos hδ_pos hδ2_pos
  by_cases hv : compValidDelta n₁ n₂ δ δ₁ δ₂
  · rw [ite_eq_left_iff.mpr fun h => absurd hv h]
    let F : ℕ → ℕ → ℂ := fun q₁ q₂ =>
      if qGcd q₁ q₂ = δ ∧ qSmooth1 q₁ q₂ = δ₁ ∧ qSmooth2 q₁ q₂ = δ₂ then
        compQTerm M Q D H a t c n₁ n₂ q₁ q₂
      else 0
    have hF_ext : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, F q₁ q₂ =
        ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, F q₁ q₂ := by
      have hsub : compSet Q a ⊆ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ := Finset.filter_subset _ _
      refine (Finset.sum_subset hsub fun q₁ _ hq1 => Finset.sum_eq_zero fun q₂ _ => ?_).trans
        (Finset.sum_congr rfl fun q₁ _ =>
          Finset.sum_subset hsub fun q₂ _ hq2 => ?_)
      · dsimp only [F, compQTerm]; split_ifs with h1 h2
        · exact absurd h2.1 hq1
        · rfl
        · rfl
      · dsimp only [F, compQTerm]; split_ifs with h1 h2
        · exact absurd h2.2.1 hq2
        · rfl
        · rfl
    have himg1_sub : (Finset.Icc (compKMin Q S₁) (compKMax Q S₁)).image (fun k₁ => S₁ * k₁) ⊆
        Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ := by
      intro q₁ hq₁; obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hq₁
      exact Finset.mem_Icc.mpr ((mem_Icc_compKMin_compKMax_iff hQ hS1_pos).mp hk₁)
    have himg2_sub : (Finset.Icc (compKMin Q S₂) (compKMax Q S₂)).image (fun k₂ => S₂ * k₂) ⊆
        Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ := by
      intro q₂ hq₂; obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hq₂
      exact Finset.mem_Icc.mpr ((mem_Icc_compKMin_compKMax_iff hQ hS2_pos).mp hk₂)
    have hstep1 :
        ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, F q₁ q₂ =
        ∑ k₁ ∈ Finset.Icc (compKMin Q S₁) (compKMax Q S₁),
          ∑ k₂ ∈ Finset.Icc (compKMin Q S₂) (compKMax Q S₂), F (S₁ * k₁) (S₂ * k₂) := by
      have h1 :
          ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, (∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, F q₁ q₂) =
          ∑ q₁ ∈ (Finset.Icc (compKMin Q S₁) (compKMax Q S₁)).image (fun k₁ => S₁ * k₁),
            (∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, F q₁ q₂) := by
        refine (Finset.sum_subset himg1_sub fun q₁ hq₁I hq₁not =>
          Finset.sum_eq_zero fun q₂ _ => ?_).symm
        dsimp only [F, compQTerm]; split_ifs with h1 h2
        · exfalso
          have hq1_pos : 1 ≤ q₁ := (Finset.mem_filter.mp h2.1).2.1
          have hq2_pos : 1 ≤ q₂ := (Finset.mem_filter.mp h2.2.1).2.1
          have hq1_eq : q₁ = S₁ * qPrime1 q₁ q₂ := by
            have := q1_eq_decomp hq1_pos hq2_pos; rw [h1.1, h1.2.1] at this; exact this
          have hk1_mem : qPrime1 q₁ q₂ ∈ Finset.Icc (compKMin Q S₁) (compKMax Q S₁) := by
            rw [mem_Icc_compKMin_compKMax_iff hQ hS1_pos, ← hq1_eq]
            exact Finset.mem_Icc.mp hq₁I
          exact hq₁not (Finset.mem_image.mpr ⟨qPrime1 q₁ q₂, hk1_mem, hq1_eq.symm⟩)
        · rfl
        · rfl
      rw [h1, Finset.sum_image (fun a _ b _ heq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < S₁) heq)]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      have h2 :
          ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, F (S₁ * k₁) q₂ =
          ∑ q₂ ∈ (Finset.Icc (compKMin Q S₂) (compKMax Q S₂)).image (fun k₂ => S₂ * k₂),
            F (S₁ * k₁) q₂ := by
        refine (Finset.sum_subset himg2_sub fun q₂ hq₂I hq₂not => ?_).symm
        dsimp only [F, compQTerm]; split_ifs with h1 h2
        · exfalso
          have hq1_pos : 1 ≤ S₁ * k₁ := (Finset.mem_filter.mp h2.1).2.1
          have hq2_pos : 1 ≤ q₂ := (Finset.mem_filter.mp h2.2.1).2.1
          have hq2_eq : q₂ = S₂ * qPrime2 (S₁ * k₁) q₂ := by
            have := q2_eq_decomp hq1_pos hq2_pos; rw [h1.1, h1.2.2] at this; exact this
          have hk2_mem : qPrime2 (S₁ * k₁) q₂ ∈ Finset.Icc (compKMin Q S₂) (compKMax Q S₂) := by
            rw [mem_Icc_compKMin_compKMax_iff hQ hS2_pos, ← hq2_eq]
            exact Finset.mem_Icc.mp hq₂I
          exact hq₂not (Finset.mem_image.mpr ⟨qPrime2 (S₁ * k₁) q₂, hk2_mem, hq2_eq.symm⟩)
        · rfl
        · rfl
      rw [h2, Finset.sum_image (fun a _ b _ heq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < S₂) heq)]
    have hpt : ∀ k₁ ∈ Finset.Icc (compKMin Q S₁) (compKMax Q S₁),
        ∀ k₂ ∈ Finset.Icc (compKMin Q S₂) (compKMax Q S₂),
          F (S₁ * k₁) (S₂ * k₂) =
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂ := by
      intro k₁ hk₁ k₂ hk₂
      have hk1_pos : 1 ≤ k₁ := (compKMin_pos Q S₁).trans (Finset.mem_Icc.mp hk₁).1
      have hk2_pos : 1 ≤ k₂ := (compKMin_pos Q S₂).trans (Finset.mem_Icc.mp hk₂).1
      have hq1_pos : 1 ≤ S₁ * k₁ := Nat.mul_pos hS1_pos hk1_pos
      have hq2_pos : 1 ≤ S₂ * k₂ := Nat.mul_pos hS2_pos hk2_pos
      dsimp only [F, compQTerm, compKTerm]
      by_cases hcond :
          S₁ * k₁ ∈ compSet Q a ∧ S₂ * k₂ ∈ compSet Q a ∧
          Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
          Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂
      · obtain ⟨hc1, hc2, hck1d, hck2d, hck12, hcn1k1, hcn2k2⟩ := hcond
        obtain ⟨hs1, hs2, hcd12, hmod, hcn1dd1, hcn2dd2⟩ := hv
        have hc12 := comp_coprime_d1k1_d2k2 hs1 hs2 hcd12 hck1d hck2d hck12
        obtain ⟨hgd, hsm1, hsm2, hpr1, hpr2⟩ :=
          q_decomp_unique hδ_pos hδ1_pos hδ2_pos hk1_pos hk2_pos hs1 hs2 hc12 hck1d hck2d
        have hγ_eq : qGamma (S₁ * k₁) (S₂ * k₂) = δ * δ₁ * δ₂ := by
          unfold qGamma; rw [hgd, hsm1, hsm2]
        have hL1 : qGcd (S₁ * k₁) (S₂ * k₂) = δ ∧
            qSmooth1 (S₁ * k₁) (S₂ * k₂) = δ₁ ∧ qSmooth2 (S₁ * k₁) (S₂ * k₂) = δ₂ :=
          ⟨hgd, hsm1, hsm2⟩
        have hL2 : S₁ * k₁ ∈ compSet Q a ∧ S₂ * k₂ ∈ compSet Q a ∧
            (qGcd (S₁ * k₁) (S₂ * k₂) : ℝ) ≤ D ∧
            (qSmooth1 (S₁ * k₁) (S₂ * k₂) : ℝ) ≤ D ∧
            (qSmooth2 (S₁ * k₁) (S₂ * k₂) : ℝ) ≤ D ∧
            Nat.Coprime n₁ (S₁ * k₁) ∧ Nat.Coprime n₂ (S₂ * k₂) ∧
            n₁ % qGcd (S₁ * k₁) (S₂ * k₂) = n₂ % qGcd (S₁ * k₁) (S₂ * k₂) := by
          rw [hgd, hsm1, hsm2]
          exact ⟨hc1, hc2, hδ_leD, hδ1_leD, hδ2_leD, hcn1dd1.mul_right hcn1k1,
            hcn2dd2.mul_right hcn2k2, hmod⟩
        rw [ite_eq_left_iff.mpr fun hx => absurd hL1 hx,
          ite_eq_left_iff.mpr fun hx => absurd hL2 hx, hγ_eq, hpr1, hpr2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [ite_eq_left_iff.mpr fun hx => absurd ⟨hc1, hc2, hck1d, hck2d, hck12, hcn1k1, hcn2k2⟩ hx]
      · have hrhs0 :
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              (if δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
                  Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
                  Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂
               then (c (δ * δ₁ * k₁) * starRingEnd ℂ (c (δ * δ₂ * k₂))) /
                   (((δ * δ₁ * δ₂ * k₁ * k₂ : ℕ) : ℝ) : ℂ) *
                 compWErr1Phase M a h t (δ * δ₁ * k₁) (δ * δ₂ * k₂) n₁ n₂
               else 0) = 0 :=
          Finset.sum_eq_zero fun h _ => ite_eq_right_iff.mpr fun hx => absurd hx hcond
        rw [hrhs0]
        split_ifs with hL1 hL2
        · exfalso
          have hpr1 : qPrime1 (S₁ * k₁) (S₂ * k₂) = k₁ := by
            have h1 := q1_eq_decomp hq1_pos hq2_pos
            rw [hL1.1, hL1.2.1] at h1
            exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < S₁) h1).symm
          have hpr2 : qPrime2 (S₁ * k₁) (S₂ * k₂) = k₂ := by
            have h2 := q2_eq_decomp hq1_pos hq2_pos
            rw [hL1.1, hL1.2.2] at h2
            exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < S₂) h2).symm
          have hγ_eq : qGamma (S₁ * k₁) (S₂ * k₂) = δ * δ₁ * δ₂ := by
            unfold qGamma; rw [hL1.1, hL1.2.1, hL1.2.2]
          obtain ⟨_, hck12, hck1g, hck2g, _⟩ := q_decomp_coprime hq1_pos hq2_pos
          rw [hpr1, hpr2] at hck12
          rw [hpr1, hγ_eq] at hck1g
          rw [hpr2, hγ_eq] at hck2g
          have hck1d : Nat.Coprime k₁ δ := hck1g.coprime_dvd_right ⟨δ₁ * δ₂, by ring⟩
          have hck2d : Nat.Coprime k₂ δ := hck2g.coprime_dvd_right ⟨δ₁ * δ₂, by ring⟩
          have hcn1k1 : Nat.Coprime n₁ k₁ := hL2.2.2.2.2.2.1.coprime_dvd_right (dvd_mul_left k₁ S₁)
          have hcn2k2 : Nat.Coprime n₂ k₂ := hL2.2.2.2.2.2.2.1.coprime_dvd_right (dvd_mul_left k₂ S₂)
          exact hcond ⟨hL2.1, hL2.2.1, hck1d, hck2d, hck12, hcn1k1, hcn2k2⟩
        · rfl
        · rfl
    rw [show (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          if qGcd q₁ q₂ = δ ∧ qSmooth1 q₁ q₂ = δ₁ ∧ qSmooth2 q₁ q₂ = δ₂ then
            compQTerm M Q D H a t c n₁ n₂ q₁ q₂
          else 0) = ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, F q₁ q₂ from rfl]
    rw [hF_ext, hstep1]
    have hsum_eq :
        ∑ k₁ ∈ Finset.Icc (compKMin Q S₁) (compKMax Q S₁),
          ∑ k₂ ∈ Finset.Icc (compKMin Q S₂) (compKMax Q S₂), F (S₁ * k₁) (S₂ * k₂) =
        ∑ k₁ ∈ Finset.Icc (compKMin Q S₁) (compKMax Q S₁),
          ∑ k₂ ∈ Finset.Icc (compKMin Q S₂) (compKMax Q S₂),
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂ :=
      Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => hpt k₁ hk₁ k₂ hk₂
    rw [hsum_eq]
    calc ∑ k₁ ∈ Finset.Icc (compKMin Q S₁) (compKMax Q S₁),
          ∑ k₂ ∈ Finset.Icc (compKMin Q S₂) (compKMax Q S₂),
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂
        = ∑ k₁ ∈ Finset.Icc (compKMin Q S₁) (compKMax Q S₁),
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              ∑ k₂ ∈ Finset.Icc (compKMin Q S₂) (compKMax Q S₂),
                compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · rw [ite_eq_right_iff.mpr fun h => absurd h hv]
    refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
    dsimp only [compQTerm]
    split_ifs with h1 h2
    · exfalso
      have hq1_pos : 1 ≤ q₁ := (Finset.mem_filter.mp h2.1).2.1
      have hq2_pos : 1 ≤ q₂ := (Finset.mem_filter.mp h2.2.1).2.1
      have hsm := qSmooth_isSmooth hq1_pos hq2_pos
      have hcop := q_decomp_coprime hq1_pos hq2_pos
      have hq1_eq := q1_eq_decomp hq1_pos hq2_pos
      have hq2_eq := q2_eq_decomp hq1_pos hq2_pos
      rw [h1.1, h1.2.1, h1.2.2] at hsm
      have hcop12 : Nat.Coprime δ₁ δ₂ := by
        have h := hcop.1; rwa [h1.2.1, h1.2.2] at h
      rw [h1.1, h1.2.1] at hq1_eq
      rw [h1.1, h1.2.2] at hq2_eq
      have hcn1dd1 : Nat.Coprime n₁ (δ * δ₁) := h2.2.2.2.2.2.1.coprime_dvd_right ⟨qPrime1 q₁ q₂, hq1_eq⟩
      have hcn2dd2 : Nat.Coprime n₂ (δ * δ₂) := h2.2.2.2.2.2.2.1.coprime_dvd_right ⟨qPrime2 q₁ q₂, hq2_eq⟩
      have hmod : n₁ % δ = n₂ % δ := by rw [← h1.1]; exact h2.2.2.2.2.2.2.2
      exact hv ⟨hsm.1, hsm.2, hcop12, hmod, hcn1dd1, hcn2dd2⟩
    · rfl
    · rfl

lemma comp_sum_q_eq_sum_delta_k {M Q D : ℝ} {H : ℕ} {a : ℤ} {t : ℝ} {c : ℕ → ℂ}
    {n₁ n₂ : ℕ} (hQ : 1 ≤ Q) (hD : 1 ≤ D) :
    (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compQTerm M Q D H a t c n₁ n₂ q₁ q₂) =
      ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊,
        ∑ δ₁ ∈ Finset.Icc 1 ⌊D⌋₊,
          ∑ δ₂ ∈ Finset.Icc 1 ⌊D⌋₊,
            if compValidDelta n₁ n₂ δ δ₁ δ₂ then
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
                  ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)),
                    compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂
            else 0 := by
  let G : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun δ δ₁ δ₂ q₁ q₂ =>
    if qGcd q₁ q₂ = δ ∧ qSmooth1 q₁ q₂ = δ₁ ∧ qSmooth2 q₁ q₂ = δ₂ then
      compQTerm M Q D H a t c n₁ n₂ q₁ q₂
    else 0
  have hpt : ∀ q₁ q₂,
      compQTerm M Q D H a t c n₁ n₂ q₁ q₂ =
        ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₂ ∈ Finset.Icc 1 ⌊D⌋₊,
          G δ δ₁ δ₂ q₁ q₂ := by
    intro q₁ q₂
    by_cases hcond :
        q₁ ∈ compSet Q a ∧ q₂ ∈ compSet Q a ∧
        (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D ∧
        Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂
    · have hq1_pos : 1 ≤ q₁ := (Finset.mem_filter.mp hcond.1).2.1
      have hq2_pos : 1 ≤ q₂ := (Finset.mem_filter.mp hcond.2.1).2.1
      obtain ⟨hδ_pos, hδ1_pos, hδ2_pos, _, _, _⟩ := q_decomp_pos hq1_pos hq2_pos
      have hδ_mem : qGcd q₁ q₂ ∈ Finset.Icc 1 ⌊D⌋₊ :=
        Finset.mem_Icc.mpr ⟨hδ_pos, Nat.le_floor hcond.2.2.1⟩
      have hδ1_mem : qSmooth1 q₁ q₂ ∈ Finset.Icc 1 ⌊D⌋₊ :=
        Finset.mem_Icc.mpr ⟨hδ1_pos, Nat.le_floor hcond.2.2.2.1⟩
      have hδ2_mem : qSmooth2 q₁ q₂ ∈ Finset.Icc 1 ⌊D⌋₊ :=
        Finset.mem_Icc.mpr ⟨hδ2_pos, Nat.le_floor hcond.2.2.2.2.1⟩
      symm
      rw [Finset.sum_eq_single (qGcd q₁ q₂)]
      · rw [Finset.sum_eq_single (qSmooth1 q₁ q₂)]
        · rw [Finset.sum_eq_single (qSmooth2 q₁ q₂)]
          · dsimp only [G]; rw [ite_eq_left_iff.mpr fun hx => absurd ⟨rfl, rfl, rfl⟩ hx]
          · intro δ₂ _ hne; dsimp only [G]
            exact ite_eq_right_iff.mpr fun hx => absurd hx.2.2.symm hne
          · intro hnot; exact absurd hδ2_mem hnot
        · intro δ₁ _ hne; refine Finset.sum_eq_zero fun δ₂ _ => ?_; dsimp only [G]
          exact ite_eq_right_iff.mpr fun hx => absurd hx.2.1.symm hne
        · intro hnot; exact absurd hδ1_mem hnot
      · intro δ _ hne; refine Finset.sum_eq_zero fun δ₁ _ => Finset.sum_eq_zero fun δ₂ _ => ?_
        dsimp only [G]; exact ite_eq_right_iff.mpr fun hx => absurd hx.1.symm hne
      · intro hnot; exact absurd hδ_mem hnot
    · have h0 : compQTerm M Q D H a t c n₁ n₂ q₁ q₂ = 0 := by
        dsimp only [compQTerm]; exact ite_eq_right_iff.mpr fun hx => absurd hx hcond
      rw [h0]; symm
      refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun δ₁ _ =>
        Finset.sum_eq_zero fun δ₂ _ => ?_
      dsimp only [G]; split_ifs <;> simp [h0]
  have hswap :
      (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compQTerm M Q D H a t c n₁ n₂ q₁ q₂) =
      ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₂ ∈ Finset.Icc 1 ⌊D⌋₊,
        ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, G δ δ₁ δ₂ q₁ q₂ := by
    calc _ = ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
            ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₂ ∈ Finset.Icc 1 ⌊D⌋₊,
              G δ δ₁ δ₂ q₁ q₂ :=
          Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => hpt q₁ q₂
      _ = ∑ q₁ ∈ compSet Q a, ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ δ₂ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ q₂ ∈ compSet Q a, G δ δ₁ δ₂ q₁ q₂ :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun δ hδ => Finset.sum_congr rfl fun δ₁ hδ1 =>
    Finset.sum_congr rfl fun δ₂ hδ2 => ?_
  exact comp_sum_q_fixed_delta hQ hD hδ hδ1 hδ2

end FouvryRadziwillComp

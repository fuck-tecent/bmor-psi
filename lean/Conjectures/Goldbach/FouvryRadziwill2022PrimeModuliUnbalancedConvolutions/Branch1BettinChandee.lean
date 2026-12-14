import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform

open Finset BigOperators

namespace FouvryRadziwill

private abbrev BC2Bound (ε C_bc : ℝ) : Prop :=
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

private noncomputable def bcBracket (H : ℕ) (N Q : ℝ) : ℝ :=
  (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
  (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))

private lemma bcBracket_nonneg {H : ℕ} {N Q : ℝ} (hN : 0 ≤ N) (hQ : 0 ≤ Q) :
    0 ≤ bcBracket H N Q := by
  unfold bcBracket
  positivity

private lemma bettin_chandee_part2 (ε : ℝ) (hε : 0 < ε) :
    ∃ C_bc : ℝ, 0 < C_bc ∧ BC2Bound ε C_bc := by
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

private def hLo (j : ℕ) : ℕ :=
  if j = 0 then 1 else 2 ^ (j - 1) + 1

private def hHi (H j : ℕ) : ℕ :=
  min H (2 ^ j)

private def hBlock (H j : ℕ) : Finset ℤ :=
  (Finset.Icc (-(hHi H j : ℤ)) (hHi H j : ℤ)).filter (fun h : ℤ => hLo j ≤ h.natAbs)

private lemma hLo_pos (j : ℕ) : 1 ≤ hLo j := by
  unfold hLo; split_ifs
  · exact le_rfl
  · exact Nat.succ_le_succ (Nat.zero_le _)

private lemma hBlock_disjoint (H : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 H + 2)) : Set ℕ) (hBlock H) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (hBlock H j₁) (hBlock H j₂)
  rw [Finset.disjoint_left]
  intro h hh₁ hh₂
  have h1 := Finset.mem_filter.mp hh₁
  have h2 := Finset.mem_filter.mp hh₂
  have h1I := Finset.mem_Icc.mp h1.1
  have h2I := Finset.mem_Icc.mp h2.1
  have habs1 : h.natAbs ≤ 2 ^ j₁ := (by omega : h.natAbs ≤ hHi H j₁).trans (min_le_right _ _)
  have habs2 : h.natAbs ≤ 2 ^ j₂ := (by omega : h.natAbs ≤ hHi H j₂).trans (min_le_right _ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ j₁ ≤ 2 ^ (j₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlo2 : hLo j₂ = 2 ^ (j₂ - 1) + 1 := by unfold hLo; exact ite_eq_right_iff.mpr fun _ => by omega
    have := h2.2; omega
  · have hpow : 2 ^ j₂ ≤ 2 ^ (j₁ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlo1 : hLo j₁ = 2 ^ (j₁ - 1) + 1 := by unfold hLo; exact ite_eq_right_iff.mpr fun _ => by omega
    have := h1.2; omega

private lemma signed_Icc_eq_biUnion_hBlock {H : ℕ} (hH : 1 ≤ H) :
    (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0) =
      (Finset.range (Nat.log 2 H + 2)).biUnion (hBlock H) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, hBlock]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hne⟩
    have habs_pos : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hne
    have habs_le : h.natAbs ≤ H := by omega
    by_cases h1 : h.natAbs = 1
    · have hh0 : hHi H 0 = 1 := by unfold hHi; omega
      refine ⟨0, by omega, ⟨by omega, by omega⟩, by unfold hLo; simp; omega⟩
    · set k : ℕ := Nat.log 2 (h.natAbs - 1)
      have h2k_le : 2 ^ k ≤ h.natAbs - 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt_2k1 : h.natAbs - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
      have hk_le : k ≤ Nat.log 2 H := Nat.log_mono_right (by omega)
      have hle_hi : h.natAbs ≤ hHi H (k + 1) := by unfold hHi; exact le_min habs_le (by omega)
      refine ⟨k + 1, by omega, ⟨by omega, by omega⟩, ?_⟩
      unfold hLo; rw [ite_eq_right_iff.mpr fun _ => by omega]; simp only [Nat.add_sub_cancel]; omega
  · rintro ⟨j, _, ⟨hlo, hhi⟩, habs⟩
    have hhi_le : hHi H j ≤ H := min_le_left _ _
    have h1 : 1 ≤ h.natAbs := (hLo_pos j).trans habs
    refine ⟨⟨by omega, by omega⟩, fun h0 => by subst h0; simp at h1⟩

private lemma hBlock_empty_of_gt {H j : ℕ} (hgt : hHi H j < hLo j) : hBlock H j = ∅ := by
  ext h; simp only [hBlock, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
  rintro ⟨⟨h1, h2⟩, h3⟩; omega

private lemma two_pow_le_two_mul_of_mem_range_log {H j : ℕ} (hH : 1 ≤ H)
    (hj : j ∈ Finset.range (Nat.log 2 H + 2)) : 2 ^ j ≤ 2 * H := by
  have h1 : 2 ^ j ≤ 2 ^ (Nat.log 2 H + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have h2 : 2 ^ (Nat.log 2 H) ≤ H := Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ'] at h1; omega

private lemma dyadic_two_pow (j : ℕ) :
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

private lemma hIcc_subset_dyadic {H j H' : ℕ} (hH' : H' ∈ Finset.Icc (hLo j) (hHi H j)) :
    Finset.Icc (hLo j) H' ⊆ BettinChandee.dyadic ((2 ^ j : ℕ) : ℝ) := by
  rw [dyadic_two_pow]; intro u hu
  have huI := Finset.mem_Icc.mp hu
  have hH'le : H' ≤ 2 ^ j := (Finset.mem_Icc.mp hH').2.trans (min_le_right _ _)
  refine Finset.mem_Ioc.mpr ⟨?_, huI.2.trans hH'le⟩
  unfold hLo at huI; split_ifs at huI ⊢ <;> omega

private noncomputable def qLo (Q : ℝ) (j : ℕ) : ℕ := max ⌊Q⌋₊ (2 ^ (j - 1) + 1)

private noncomputable def qHi (Q : ℝ) (j : ℕ) : ℕ := min ⌊2 * Q⌋₊ (2 ^ j)

private lemma qBlock_disjoint (Q : ℝ) (j₀ : ℕ) (hj₀ : 1 ≤ j₀) :
    Set.PairwiseDisjoint (↑(Finset.Icc j₀ (j₀ + 2)) : Set ℕ)
      (fun j => Finset.Icc (qLo Q j) (qHi Q j)) := by
  intro j₁ hj₁ j₂ hj₂ hne
  have hj₁_ge : 1 ≤ j₁ := hj₀.trans (Finset.mem_Icc.mp hj₁).1
  have hj₂_ge : 1 ≤ j₂ := hj₀.trans (Finset.mem_Icc.mp hj₂).1
  change Disjoint (Finset.Icc (qLo Q j₁) (qHi Q j₁)) (Finset.Icc (qLo Q j₂) (qHi Q j₂))
  rw [Finset.disjoint_left]; intro q hq₁ hq₂
  have h1 := Finset.mem_Icc.mp hq₁; have h2 := Finset.mem_Icc.mp hq₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h1.2.trans (min_le_right _ _); have := (le_max_right _ _).trans h2.1
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : j₁ ≤ j₂ - 1); omega
  · have := h2.2.trans (min_le_right _ _); have := (le_max_right _ _).trans h1.1
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : j₂ ≤ j₁ - 1); omega

private lemma qIcc_eq_biUnion {Q : ℝ} (hQ : 2 ≤ Q) :
    Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ =
      (Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2)).biUnion
        (fun j => Finset.Icc (qLo Q j) (qHi Q j)) := by
  set j₀ : ℕ := Nat.log 2 ⌊Q⌋₊
  have hflQ_ge2 : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast)
  have h2j₀_le : 2 ^ j₀ ≤ ⌊Q⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hflQ_lt : ⌊Q⌋₊ < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊Q⌋₊
  have hfl2Q_lt : ⌊2 * Q⌋₊ < 2 ^ (j₀ + 2) := by
    have h1 : ⌊Q⌋₊ + 1 ≤ 2 ^ (j₀ + 1) := by omega
    have h2 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
    have h3 : (⌊Q⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (j₀ + 1) := by exact_mod_cast h1
    have h4 : 2 * Q < ((2 ^ (j₀ + 2) : ℕ) : ℝ) := by
      push_cast; have : (2 : ℝ) ^ (j₀ + 2) = 2 * (2 : ℝ) ^ (j₀ + 1) := by rw [pow_succ']
      linarith
    exact (Nat.floor_lt (by linarith)).mpr h4
  ext q; simp only [Finset.mem_Icc, Finset.mem_biUnion]
  constructor
  · rintro ⟨hqlo, hqhi⟩
    have hq2 : 2 ≤ q := hflQ_ge2.trans hqlo
    set k : ℕ := Nat.log 2 (q - 1)
    have h2k_le : 2 ^ k ≤ q - 1 := Nat.pow_log_le_self 2 (by omega)
    have hq_le : q ≤ 2 ^ (k + 1) := by
      have hlt : q - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q - 1); omega
    have hj_ge : j₀ ≤ k + 1 := by
      by_contra hlt; push Not at hlt
      have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt; omega
    have hj_le : k + 1 ≤ j₀ + 2 := by
      by_contra hgt; push Not at hgt
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : j₀ + 2 ≤ k); omega
    refine ⟨k + 1, ⟨hj_ge, hj_le⟩, ?_, le_min hqhi hq_le⟩
    unfold qLo; simp only [Nat.add_sub_cancel]; exact max_le hqlo (by omega)
  · rintro ⟨j, _, hlo, hhi⟩
    exact ⟨(le_max_left _ _).trans hlo, hhi.trans (min_le_left _ _)⟩

private lemma qBlock_props {Q : ℝ} (hQ : 2 ≤ Q) {j : ℕ}
    (hj : j ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2)) :
    1 ≤ j ∧ Q / 2 ≤ ((2 ^ j : ℕ) : ℝ) ∧ ((2 ^ j : ℕ) : ℝ) ≤ 4 * Q ∧
    Q / 2 ≤ (qLo Q j : ℝ) ∧ 1 ≤ qLo Q j ∧ qHi Q j ≤ 2 * qLo Q j ∧
    ∀ K' ∈ Finset.Icc (qLo Q j) (qHi Q j),
      Finset.Icc (qLo Q j) K' ⊆ Finset.Ioc (2 ^ (j - 1)) (2 ^ j) := by
  set j₀ : ℕ := Nat.log 2 ⌊Q⌋₊
  have hjI := Finset.mem_Icc.mp hj
  have hflQ_ge2 : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast)
  have hj₀_ge1 : 1 ≤ j₀ := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ ⌊Q⌋₊)
  have hj1 : 1 ≤ j := hj₀_ge1.trans hjI.1
  have hflQ_gt : Q / 2 ≤ (⌊Q⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Q]
  have h2j₀_ge : Q / 2 ≤ ((2 ^ j₀ : ℕ) : ℝ) := by
    have hlt : ⌊Q⌋₊ < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊Q⌋₊
    have h1 : ⌊Q⌋₊ + 1 ≤ 2 ^ (j₀ + 1) := by omega
    have h3 : (⌊Q⌋₊ : ℝ) + 1 ≤ 2 * ((2 ^ j₀ : ℕ) : ℝ) := by rw [pow_succ'] at h1; exact_mod_cast h1
    linarith [Nat.lt_floor_add_one Q]
  have h2j_ge : Q / 2 ≤ ((2 ^ j : ℕ) : ℝ) :=
    h2j₀_ge.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hjI.1)
  have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ 4 * Q := by
    have h1 : 2 ^ j ≤ 2 ^ (j₀ + 2) := Nat.pow_le_pow_right (by norm_num) hjI.2
    have h2 : 2 ^ j₀ ≤ ⌊Q⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h3 : 2 ^ j ≤ 4 * ⌊Q⌋₊ := by
      have : 2 ^ (j₀ + 2) = 4 * 2 ^ j₀ := by ring
      omega
    have h4 : ((2 ^ j : ℕ) : ℝ) ≤ 4 * (⌊Q⌋₊ : ℝ) := by exact_mod_cast h3
    linarith [Nat.floor_le (by linarith : 0 ≤ Q)]
  have hqLo_ge : Q / 2 ≤ (qLo Q j : ℝ) :=
    hflQ_gt.trans (by exact_mod_cast le_max_left ⌊Q⌋₊ (2 ^ (j - 1) + 1))
  have hqLo_pos : 1 ≤ qLo Q j := by have : 2 ≤ qLo Q j := hflQ_ge2.trans (le_max_left _ _); omega
  have hqHi_le : qHi Q j ≤ 2 * qLo Q j := by
    have h1 : qHi Q j ≤ 2 ^ j := min_le_right _ _
    have h2 : 2 ^ (j - 1) + 1 ≤ qLo Q j := le_max_right _ _
    have h3 : 2 ^ j = 2 * 2 ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  refine ⟨hj1, h2j_ge, h2j_le, hqLo_ge, hqLo_pos, hqHi_le, fun K' hK' q hq => ?_⟩
  have hqI := Finset.mem_Icc.mp hq
  have hK'le : K' ≤ 2 ^ j := (Finset.mem_Icc.mp hK').2.trans (min_le_right _ _)
  have hq_lo : 2 ^ (j - 1) + 1 ≤ q := (le_max_right _ _).trans hqI.1
  exact Finset.mem_Ioc.mpr ⟨by omega, hqI.2.trans hK'le⟩

private lemma dyadic_mul_two_pow {s j : ℕ} (hj : 1 ≤ j) :
    BettinChandee.dyadic ((s * 2 ^ j : ℕ) : ℝ) = Finset.Ioc (s * 2 ^ (j - 1)) (s * 2 ^ j) := by
  unfold BettinChandee.dyadic; rw [Nat.floor_natCast]; congr 1
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hdiv : ((s * 2 ^ j : ℕ) : ℝ) / 2 = ((s * 2 ^ (j - 1) : ℕ) : ℝ) := by rw [hpow]; push_cast; ring
  rw [hdiv, Nat.floor_natCast]

private lemma sum_dyadic_pow2_eq {α : Type*} [AddCommMonoid α] {j H₁ H' : ℕ}
    (hsub : Finset.Icc H₁ H' ⊆ BettinChandee.dyadic ((2 ^ j : ℕ) : ℝ))
    (G : ℕ → α) (hzero : ∀ u, u ∉ Finset.Icc H₁ H' → G u = 0) :
    ∑ u ∈ BettinChandee.dyadic ((2 ^ j : ℕ) : ℝ), G u = ∑ u ∈ Finset.Icc H₁ H', G u :=
  (Finset.sum_subset hsub fun u _ hu => hzero u hu).symm

private lemma sum_dyadic_mul_eq {α : Type*} [AddCommMonoid α] {s j K₁ K' : ℕ}
    (hs : 1 ≤ s) (hj : 1 ≤ j) (hsub : Finset.Icc K₁ K' ⊆ Finset.Ioc (2 ^ (j - 1)) (2 ^ j))
    (G : ℕ → α) (hzero : ∀ m, ¬ (s ∣ m ∧ m / s ∈ Finset.Icc K₁ K') → G m = 0) :
    ∑ m ∈ BettinChandee.dyadic ((s * 2 ^ j : ℕ) : ℝ), G m = ∑ q ∈ Finset.Icc K₁ K', G (s * q) := by
  rw [dyadic_mul_two_pow hj]
  have himg_sub : (Finset.Icc K₁ K').image (fun q => s * q) ⊆
      Finset.Ioc (s * 2 ^ (j - 1)) (s * 2 ^ j) := by
    intro m hm; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    have hqI := Finset.mem_Ioc.mp (hsub hq)
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_lt_mul_of_pos_left hqI.1 (by omega), Nat.mul_le_mul_left s hqI.2⟩
  have hstep1 : ∑ m ∈ Finset.Ioc (s * 2 ^ (j - 1)) (s * 2 ^ j), G m =
      ∑ m ∈ (Finset.Icc K₁ K').image (fun q => s * q), G m := by
    refine (Finset.sum_subset himg_sub fun m _ hm => hzero m ?_).symm
    rintro ⟨hdvd, hmem⟩; exact hm (Finset.mem_image.mpr ⟨m / s, hmem, Nat.mul_div_cancel' hdvd⟩)
  rw [hstep1, Finset.sum_image]
  intro q₁ _ q₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) heq

private lemma coprime_bc_iff_ne {n₁ n₂ q₁ q₂ : ℕ}
    (hn1 : 1 ≤ n₁) (hq1 : q₁.Prime) (hq2 : q₂.Prime)
    (hc11 : Nat.Coprime n₁ q₁) (hc12 : Nat.Coprime n₁ q₂) (hc22 : Nat.Coprime n₂ q₂) :
    Nat.Coprime (nGcd n₁ n₂ * nSmooth n₁ n₂ * nRed2 n₁ n₂ * q₁) (nPrime1 n₁ n₂ * q₂) ↔
      q₁ ≠ q₂ := by
  set d := nGcd n₁ n₂; set d₁ := nSmooth n₁ n₂; set ν₁' := nPrime1 n₁ n₂; set ν₂ := nRed2 n₁ n₂
  have hn1_eq : n₁ = d * d₁ * ν₁' := n1_eq_decomp hn1
  have hn2_eq : n₂ = d * ν₂ := n2_eq_decomp
  constructor
  · intro hcop heq; subst heq
    have hq : Nat.Coprime q₁ q₁ := hcop.coprime_mul_left_right.symm.coprime_mul_left_right
    exact hq1.ne_one (by simpa [Nat.Coprime, Nat.gcd_self] using hq)
  · intro hne
    have hc11' : Nat.Coprime (d * d₁ * ν₁') q₁ := by rwa [← hn1_eq]
    have hc12' : Nat.Coprime (d * d₁ * ν₁') q₂ := by rwa [← hn1_eq]
    have hc22' : Nat.Coprime (d * ν₂) q₂ := by rwa [← hn2_eq]
    have h_s1_nu1 : Nat.Coprime (d * d₁ * ν₂) ν₁' :=
      ((nPrime1_coprime_nGcd hn1).symm.mul_left (nPrime1_coprime_nSmooth hn1).symm).mul_left
        (nPrime1_coprime_nRed2 hn1).symm
    have h_s1_q2 : Nat.Coprime (d * d₁ * ν₂) q₂ :=
      hc12'.symm.coprime_mul_right_right.symm.mul_left hc22'.symm.coprime_mul_left_right.symm
    exact (h_s1_nu1.mul_left hc11'.symm.coprime_mul_left_right).mul_right
      (h_s1_q2.mul_left ((Nat.coprime_primes hq1 hq2).mpr hne))

private lemma wErr1Phase_eq_split {M t : ℝ} {a h : ℤ} {q₁ q₂ n₁ n₂ r₁ r₂ : ℕ}
    (hn1 : 1 ≤ n₁) (hq1 : 1 ≤ q₁) (hq2 : 1 ≤ q₂)
    (hr1 : q₁ % (nGcd n₁ n₂ * nSmooth n₁ n₂) = r₁)
    (hr2 : q₂ % (nGcd n₁ n₂ * nSmooth n₁ n₂) = r₂) :
    let d := nGcd n₁ n₂; let d₁ := nSmooth n₁ n₂; let ν₁' := nPrime1 n₁ n₂; let ν₂ := nRed2 n₁ n₂
    let θ : ℝ := (a : ℝ) / ((d * d₁ * ν₁' : ℕ) : ℝ) - t * M
    wErr1Phase M a h t q₁ q₂ n₁ n₂ =
      (BettinChandee.eC (-(((a * h : ℤ) *
          (BettinChandee.invVal (ν₁' * r₁ * r₂) (d * d₁) : ℤ) : ℤ) : ℝ) / ((d * d₁ : ℕ) : ℝ)) *
       BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
          (BettinChandee.invVal (d * d₁ * ν₂ * q₁) (ν₁' * q₂) : ℤ) : ℤ) : ℝ)) /
          ((ν₁' * q₂ : ℕ) : ℝ))) *
      BettinChandee.eC (θ * (h : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
  dsimp only
  set d := nGcd n₁ n₂; set d₁ := nSmooth n₁ n₂; set ν₁' := nPrime1 n₁ n₂; set ν₂ := nRed2 n₁ n₂
  have hmod1 : q₁ ≡ r₁ [MOD d * d₁] := by rw [← hr1]; exact (Nat.mod_modEq q₁ (d * d₁)).symm
  have hmod2 : q₂ ≡ r₂ [MOD d * d₁] := by rw [← hr2]; exact (Nat.mod_modEq q₂ (d * d₁)).symm
  have hinv : BettinChandee.invVal (ν₁' * q₁ * q₂) (d * d₁) =
      BettinChandee.invVal (ν₁' * r₁ * r₂) (d * d₁) :=
    BettinChandee.invVal_eq_of_modEq ((hmod1.mul_left ν₁').mul hmod2)
  have hd0 : ((d * d₁ * ν₁' : ℕ) : ℝ) ≠ 0 := by
    rw [show d * d₁ * ν₁' = n₁ from (n1_eq_decomp hn1).symm]; positivity
  have hq10 : (q₁ : ℝ) ≠ 0 := by positivity
  have hq20 : (q₂ : ℝ) ≠ 0 := by positivity
  have h12 :
      BettinChandee.eC (((a * h : ℤ) : ℝ) / ((d * d₁ * ν₁' * q₁ * q₂ : ℕ) : ℝ)) *
      BettinChandee.eC (-(t * (h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ))) =
        BettinChandee.eC
          (((a : ℝ) / ((d * d₁ * ν₁' : ℕ) : ℝ) - t * M) * (h : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
    rw [← BettinChandee.eC_add]; congr 1
    have hc1 : ((d * d₁ * ν₁' * q₁ * q₂ : ℕ) : ℝ) = ((d * d₁ * ν₁' : ℕ) : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) := by
      push_cast; ring
    have hc2 : ((q₁ * q₂ : ℕ) : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by push_cast; ring
    rw [hc1, hc2]; push_cast; field_simp [hd0, hq10, hq20]; ring
  unfold wErr1Phase
  change BettinChandee.eC (((a * h : ℤ) : ℝ) / ((d * d₁ * ν₁' * q₁ * q₂ : ℕ) : ℝ)) *
    BettinChandee.eC (-(t * (h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ))) *
    BettinChandee.eC (-(((a * h : ℤ) *
        (BettinChandee.invVal (ν₁' * q₁ * q₂) (d * d₁) : ℤ) : ℤ) : ℝ) / ((d * d₁ : ℕ) : ℝ)) *
    BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
        (BettinChandee.invVal (d * d₁ * ν₂ * q₁) (ν₁' * q₂) : ℤ) : ℤ) : ℝ)) /
        ((ν₁' * q₂ : ℕ) : ℝ)) = _
  rw [h12, hinv]; ring

private lemma abs_theta_le {M N x t : ℝ} {a : ℤ} {n₁ n₂ : ℕ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) :
    |(a : ℝ) / ((nGcd n₁ n₂ * nSmooth n₁ n₂ * nPrime1 n₁ n₂ : ℕ) : ℝ) - t * M| ≤ 3 * M := by
  have hn1_pos : 1 ≤ n₁ := dyadic2_pos (by linarith) hn1
  have hn1_gt : N < (n₁ : ℝ) := dyadic2_gt (by linarith) hn1
  rw [show nGcd n₁ n₂ * nSmooth n₁ n₂ * nPrime1 n₁ n₂ = n₁ from (n1_eq_decomp hn1_pos).symm]
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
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
  exact (abs_sub _ _).trans (by linarith)

private lemma natAbs_theta_bc_bounds {N D : ℝ} {a : ℤ} {n₁ n₂ : ℕ}
    (hN2 : 2 ≤ N) (hDN : D < N) (ha1 : 1 ≤ a.natAbs)
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (nGcd n₁ n₂ : ℝ) ≤ D) :
    let ϑ₀ : ℤ := a * (((nSmooth n₁ n₂ * nPrime1 n₁ n₂ : ℕ) : ℤ) - (nRed2 n₁ n₂ : ℤ))
    ϑ₀ ≠ 0 ∧ (ϑ₀.natAbs : ℝ) ≤ (a.natAbs : ℝ) * (2 * N / (nGcd n₁ n₂ : ℝ)) := by
  dsimp only
  have hn1_pos : 1 ≤ n₁ := dyadic2_pos (by linarith) hn1
  have hn2_pos : 1 ≤ n₂ := dyadic2_pos (by linarith) hn2
  have hn1_gt : N < (n₁ : ℝ) := dyadic2_gt (by linarith) hn1
  have hn1_le : (n₁ : ℝ) ≤ 2 * N := dyadic2_le (by linarith) hn1
  have hn2_le : (n₂ : ℝ) ≤ 2 * N := dyadic2_le (by linarith) hn2
  have hd_lt : nGcd n₁ n₂ < n₁ := by
    exact_mod_cast (lt_of_le_of_lt hd_le (lt_trans hDN hn1_gt))
  refine ⟨mul_ne_zero (Int.natAbs_pos.mp (by omega)) (decomp_diff_ne_zero hn1_pos hn2_pos hd_lt), ?_⟩
  rw [Int.natAbs_mul, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  set u : ℕ := nSmooth n₁ n₂ * nPrime1 n₁ n₂; set v : ℕ := nRed2 n₁ n₂
  have hd_pos : (0 : ℝ) < (nGcd n₁ n₂ : ℝ) := by exact_mod_cast nGcd_pos (n₂ := n₂) hn1_pos
  have hu_le : (u : ℝ) ≤ 2 * N / (nGcd n₁ n₂ : ℝ) := by
    have hmul : (nGcd n₁ n₂ : ℝ) * (u : ℝ) = (n₁ : ℝ) := by
      exact_mod_cast (show nGcd n₁ n₂ * u = n₁ by dsimp [u]; rw [← mul_assoc]; exact (n1_eq_decomp hn1_pos).symm)
    rw [le_div_iff₀ hd_pos]; linarith
  have hv_le : (v : ℝ) ≤ 2 * N / (nGcd n₁ n₂ : ℝ) := by
    have hmul : (nGcd n₁ n₂ : ℝ) * (v : ℝ) = (n₂ : ℝ) := by
      exact_mod_cast (show nGcd n₁ n₂ * v = n₂ from n2_eq_decomp.symm)
    rw [le_div_iff₀ hd_pos]; linarith
  have hnat : (((u : ℤ) - (v : ℤ)).natAbs) ≤ max u v := by
    by_cases h : v ≤ u
    · have : ((u : ℤ) - (v : ℤ)).natAbs = u - v := by omega
      omega
    · have : ((u : ℤ) - (v : ℤ)).natAbs = v - u := by omega
      omega
  calc ((((u : ℤ) - (v : ℤ)).natAbs : ℕ) : ℝ) ≤ ((max u v : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = max (u : ℝ) (v : ℝ) := by exact_mod_cast Nat.cast_max u v
    _ ≤ 2 * N / (nGcd n₁ n₂ : ℝ) := max_le hu_le hv_le

private noncomputable def coreTerm (M Q : ℝ) (a h : ℤ) (t : ℝ) (c : ℕ → ℂ)
    (n₁ n₂ q₁ q₂ : ℕ) : ℂ :=
  if q₁ ∈ primeSet Q a ∧ q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂ ∧
     Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂
  then (c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂
  else 0

private noncomputable def coreF (Q : ℝ) (a : ℤ) (c : ℕ → ℂ) (n₁ n₂ r₁ r₂ : ℕ)
    (h : ℤ) (q₁ q₂ : ℕ) : ℂ :=
  let d := nGcd n₁ n₂; let d₁ := nSmooth n₁ n₂; let ν₁' := nPrime1 n₁ n₂; let ν₂ := nRed2 n₁ n₂
  if q₁ ∈ primeSet Q a ∧ q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂ ∧
     q₁ % (d * d₁) = r₁ ∧ q₂ % (d * d₁) = r₂ ∧
     Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂
  then
    (c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ) *
    BettinChandee.eC (-(((a * h : ℤ) *
        (BettinChandee.invVal (ν₁' * r₁ * r₂) (d * d₁) : ℤ) : ℤ) : ℝ) / ((d * d₁ : ℕ) : ℝ)) *
    BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
        (BettinChandee.invVal (d * d₁ * ν₂ * q₁) (ν₁' * q₂) : ℤ) : ℤ) : ℝ)) /
        ((ν₁' * q₂ : ℕ) : ℝ))
  else 0

private noncomputable def bcNu (a sgn : ℤ) (n₁ n₂ r₁ r₂ j_h H' : ℕ) (u : ℕ) : ℂ :=
  let d := nGcd n₁ n₂; let d₁ := nSmooth n₁ n₂; let ν₁' := nPrime1 n₁ n₂
  if u ∈ Finset.Icc (hLo j_h) H' then
    BettinChandee.eC (-(((a * (sgn * (u : ℤ)) : ℤ) *
      (BettinChandee.invVal (ν₁' * r₁ * r₂) (d * d₁) : ℤ) : ℤ) : ℝ) / ((d * d₁ : ℕ) : ℝ))
  else 0

private noncomputable def bcWt (Q : ℝ) (a : ℤ) (w : ℕ → ℂ) (n₁ n₂ s r j K' : ℕ) (m : ℕ) : ℂ :=
  let dd1 := nGcd n₁ n₂ * nSmooth n₁ n₂
  if s ∣ m ∧ m / s ∈ Finset.Icc (qLo Q j) K' ∧ m / s ∈ primeSet Q a ∧
     m / s % dd1 = r ∧ Nat.Coprime n₁ (m / s) ∧ Nat.Coprime n₂ (m / s)
  then w (m / s) / ((m / s : ℕ) : ℂ)
  else 0

private lemma subbox_sum_eq_bc
    {Q : ℝ} {H : ℕ} {a sgn : ℤ} {c : ℕ → ℂ} {n₁ n₂ r₁ r₂ j_h j₁ j₂ H' K' L' : ℕ}
    (hQ2 : 2 ≤ Q) (hn1_pos : 1 ≤ n₁) (hn2_pos : 1 ≤ n₂)
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hH' : H' ∈ Finset.Icc (hLo j_h) (hHi H j_h))
    (hK' : K' ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁))
    (hL' : L' ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂)) :
    let d := nGcd n₁ n₂; let d₁ := nSmooth n₁ n₂; let ν₁' := nPrime1 n₁ n₂; let ν₂ := nRed2 n₁ n₂
    let s₁ := d * d₁ * ν₂; let s₂ := ν₁'
    let ϑ : ℤ := sgn * (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)))
    ∑ u ∈ Finset.Icc (hLo j_h) H', ∑ q₁ ∈ Finset.Icc (qLo Q j₁) K', ∑ q₂ ∈ Finset.Icc (qLo Q j₂) L',
      coreF Q a c n₁ n₂ r₁ r₂ (sgn * (u : ℤ)) q₁ q₂ =
    ∑ u ∈ BettinChandee.dyadic ((2 ^ j_h : ℕ) : ℝ),
      ∑ m ∈ BettinChandee.dyadic ((s₁ * 2 ^ j₁ : ℕ) : ℝ),
        ∑ n ∈ (BettinChandee.dyadic ((s₂ * 2 ^ j₂ : ℕ) : ℝ)).filter (fun n : ℕ => Nat.Coprime m n),
          bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u *
          bcWt Q a c n₁ n₂ s₁ r₁ j₁ K' m *
          bcWt Q a (fun p => starRingEnd ℂ (c p)) n₁ n₂ s₂ r₂ j₂ L' n *
          BettinChandee.eC
            ((((ϑ * (u : ℤ) * (BettinChandee.invVal m n : ℤ) : ℤ) : ℝ)) / (n : ℝ)) := by
  dsimp only
  set d := nGcd n₁ n₂; set d₁ := nSmooth n₁ n₂; set ν₁' := nPrime1 n₁ n₂; set ν₂ := nRed2 n₁ n₂
  set s₁ := d * d₁ * ν₂; set s₂ := ν₁'
  set ϑ : ℤ := sgn * (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)))
  have hs1_pos : 1 ≤ s₁ :=
    Nat.mul_pos (Nat.mul_pos (nGcd_pos hn1_pos) (nSmooth_pos hn1_pos)) (nRed2_pos hn2_pos)
  have hs2_pos : 1 ≤ s₂ := nPrime1_pos hn1_pos
  obtain ⟨hj1_ge1, _, _, _, _, _, hK_sub⟩ := qBlock_props hQ2 hj₁
  obtain ⟨hj2_ge1, _, _, _, _, _, hL_sub⟩ := qBlock_props hQ2 hj₂
  symm
  rw [sum_dyadic_pow2_eq (hIcc_subset_dyadic hH')]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [sum_dyadic_mul_eq hs1_pos hj1_ge1 (hK_sub K' hK')]
    · refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [Finset.sum_filter, sum_dyadic_mul_eq hs2_pos hj2_ge1 (hL_sub L' hL')]
      · refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
        have hdiv1 : s₁ * q₁ / s₁ = q₁ := Nat.mul_div_cancel_left q₁ (by omega)
        have hdiv2 : s₂ * q₂ / s₂ = q₂ := Nat.mul_div_cancel_left q₂ (by omega)
        dsimp only [bcNu, bcWt, coreF]
        rw [ite_eq_left_iff.mpr fun h => absurd hu h, hdiv1, hdiv2]
        by_cases hcond :
            q₁ ∈ primeSet Q a ∧ q₂ ∈ primeSet Q a ∧
            q₁ % (d * d₁) = r₁ ∧ q₂ % (d * d₁) = r₂ ∧
            Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂
        · obtain ⟨hp1, hp2, hr1, hr2, hc11, hc21, hc12, hc22⟩ := hcond
          have hcop_iff := coprime_bc_iff_ne hn1_pos (Finset.mem_filter.mp hp1).2.1
            (Finset.mem_filter.mp hp2).2.1 hc11 hc12 hc22
          have hcond1 : s₁ ∣ s₁ * q₁ ∧ q₁ ∈ Finset.Icc (qLo Q j₁) K' ∧ q₁ ∈ primeSet Q a ∧
              q₁ % (d * d₁) = r₁ ∧ Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ :=
            ⟨dvd_mul_right _ _, hq₁, hp1, hr1, hc11, hc21⟩
          have hcond2 : s₂ ∣ s₂ * q₂ ∧ q₂ ∈ Finset.Icc (qLo Q j₂) L' ∧ q₂ ∈ primeSet Q a ∧
              q₂ % (d * d₁) = r₂ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂ :=
            ⟨dvd_mul_right _ _, hq₂, hp2, hr2, hc12, hc22⟩
          rw [ite_eq_left_iff.mpr fun h => absurd hcond1 h,
            ite_eq_left_iff.mpr fun h => absurd hcond2 h]
          by_cases hne : q₁ ≠ q₂
          · rw [ite_eq_left_iff.mpr fun h => absurd (hcop_iff.mpr hne) h,
              ite_eq_left_iff.mpr fun h =>
                absurd ⟨hp1, hp2, hne, hr1, hr2, hc11, hc21, hc12, hc22⟩ h]
            have hZ : ϑ * (u : ℤ) = a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * (sgn * (u : ℤ)) := by
              dsimp [ϑ]; ring
            have harg_eq :
                (((ϑ * (u : ℤ) * (BettinChandee.invVal (s₁ * q₁) (s₂ * q₂) : ℤ) : ℤ) : ℝ) /
                  ((s₂ * q₂ : ℕ) : ℝ)) =
                (((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * (sgn * (u : ℤ)) *
                  (BettinChandee.invVal (d * d₁ * ν₂ * q₁) (ν₁' * q₂) : ℤ) : ℤ) : ℝ) /
                  ((ν₁' * q₂ : ℕ) : ℝ)) := by congr 1; rw [hZ]
            rw [harg_eq, show (((q₁ * q₂ : ℕ) : ℝ) : ℂ) = ((q₁ : ℕ) : ℂ) * ((q₂ : ℕ) : ℂ) by
              push_cast; ring]
            ring
          · rw [ite_eq_right_iff.mpr fun h => absurd (hcop_iff.mp h) hne,
              ite_eq_right_iff.mpr fun h => absurd h.2.2.1 hne]
        · have hfalse : ¬ (q₁ ∈ primeSet Q a ∧ q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂ ∧
              q₁ % (d * d₁) = r₁ ∧ q₂ % (d * d₁) = r₂ ∧
              Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂) := by
            rintro ⟨a1, a2, _, a4, a5, a6, a7, a8, a9⟩; exact hcond ⟨a1, a2, a4, a5, a6, a7, a8, a9⟩
          rw [ite_eq_right_iff.mpr fun h => absurd h hfalse]
          by_cases h1 : s₁ ∣ s₁ * q₁ ∧ q₁ ∈ Finset.Icc (qLo Q j₁) K' ∧ q₁ ∈ primeSet Q a ∧
              q₁ % (d * d₁) = r₁ ∧ Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁
          · have h2 : ¬ (s₂ ∣ s₂ * q₂ ∧ q₂ ∈ Finset.Icc (qLo Q j₂) L' ∧ q₂ ∈ primeSet Q a ∧
                q₂ % (d * d₁) = r₂ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂) := fun h2 =>
              hcond ⟨h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1,
                h1.2.2.2.2.1, h1.2.2.2.2.2, h2.2.2.2.2.1, h2.2.2.2.2.2⟩
            rw [ite_eq_right_iff.mpr fun h => absurd h h2]; simp
          · rw [ite_eq_right_iff.mpr fun h => absurd h h1]; simp
      · intro n hn
        have h0 : bcWt Q a (fun p => starRingEnd ℂ (c p)) n₁ n₂ s₂ r₂ j₂ L' n = 0 := by
          dsimp only [bcWt]; exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hn
        simp [h0]
    · intro m hm
      have h0 : bcWt Q a c n₁ n₂ s₁ r₁ j₁ K' m = 0 := by
        dsimp only [bcWt]; exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hm
      refine Finset.sum_eq_zero fun n _ => by simp [h0]
  · intro u hu
    have h0 : bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u = 0 := by
      dsimp only [bcNu]; exact ite_eq_right_iff.mpr fun h => absurd h hu
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => by simp [h0]

private lemma bcWt_l2_le {Q : ℝ} {a : ℤ} {w : ℕ → ℂ} {n₁ n₂ s r j K' : ℕ}
    (hQ2 : 2 ≤ Q) (hs : 1 ≤ s) (hw : ∀ p : ℕ, ‖w p‖ ≤ 1)
    (hj : j ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hK' : K' ∈ Finset.Icc (qLo Q j) (qHi Q j)) :
    Real.sqrt (∑ m ∈ BettinChandee.dyadic ((s * 2 ^ j : ℕ) : ℝ),
        ‖bcWt Q a w n₁ n₂ s r j K' m‖ ^ 2) ≤ Real.sqrt (8 / Q) := by
  have hQ_pos : 0 < Q := by linarith
  obtain ⟨hj_ge1, _, _, _, _, _, hK_sub⟩ := qBlock_props hQ2 hj
  have hcard_Q : ((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card : ℝ) ≤ 2 * Q := by
    have hflQ_ge2 : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast)
    have hcQ : (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card ≤ ⌊2 * Q⌋₊ := by rw [Nat.card_Icc]; omega
    exact (by exact_mod_cast hcQ : ((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith))
  refine Real.sqrt_le_sqrt ?_
  rw [sum_dyadic_mul_eq hs hj_ge1 (hK_sub K' hK')]
  · have hterm : ∀ q ∈ Finset.Icc (qLo Q j) K', ‖bcWt Q a w n₁ n₂ s r j K' (s * q)‖ ^ 2 ≤ 4 / Q ^ 2 := by
      intro q _; dsimp only [bcWt]; rw [Nat.mul_div_cancel_left q (by omega)]
      split_ifs with hcond
      · have hq_ge : Q / 2 ≤ (q : ℝ) := by
          have h1 : (⌊Q⌋₊ : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hcond.2.2.1).1).1
          linarith [Nat.lt_floor_add_one Q]
        have hnorm : ‖w q / ((q : ℕ) : ℂ)‖ ≤ 2 / Q := by
          rw [norm_div, Complex.norm_natCast]
          calc ‖w q‖ / (q : ℝ) ≤ 1 / (q : ℝ) := div_le_div_of_nonneg_right (hw q) (by linarith)
            _ ≤ 1 / (Q / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hq_ge
            _ = 2 / Q := by field_simp
        calc ‖w q / ((q : ℕ) : ℂ)‖ ^ 2 ≤ (2 / Q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = 4 / Q ^ 2 := by ring
      · rw [norm_zero, zero_pow (by norm_num)]; positivity
    have hsubQ : Finset.Icc (qLo Q j) K' ⊆ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ := by
      intro q hq; have hqI := Finset.mem_Icc.mp hq
      have hK'le : K' ≤ ⌊2 * Q⌋₊ := (Finset.mem_Icc.mp hK').2.trans (min_le_left _ _)
      exact Finset.mem_Icc.mpr ⟨(le_max_left _ _).trans hqI.1, hqI.2.trans hK'le⟩
    calc ∑ q ∈ Finset.Icc (qLo Q j) K', ‖bcWt Q a w n₁ n₂ s r j K' (s * q)‖ ^ 2
        ≤ ∑ _q ∈ Finset.Icc (qLo Q j) K', (4 / Q ^ 2) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (qLo Q j) K').card : ℝ) * (4 / Q ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card : ℝ) * (4 / Q ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubQ) (by positivity)
      _ ≤ (2 * Q) * (4 / Q ^ 2) := mul_le_mul_of_nonneg_right hcard_Q (by positivity)
      _ = 8 / Q := by field_simp; ring
  · intro m hm; dsimp only [bcWt]
    rw [ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hm, norm_zero, zero_pow (by norm_num)]

private lemma subbox_l2_prod_bound
    {Q : ℝ} {H : ℕ} {a sgn : ℤ} {c : ℕ → ℂ} {n₁ n₂ r₁ r₂ j_h j₁ j₂ H' K' L' : ℕ}
    (hQ2 : 2 ≤ Q) (hn1_pos : 1 ≤ n₁) (hn2_pos : 1 ≤ n₂) (hc : ∀ p : ℕ, ‖c p‖ ≤ 1)
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hH' : H' ∈ Finset.Icc (hLo j_h) (hHi H j_h))
    (hK' : K' ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁))
    (hL' : L' ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂)) :
    let s₁ := nGcd n₁ n₂ * nSmooth n₁ n₂ * nRed2 n₁ n₂; let s₂ := nPrime1 n₁ n₂
    Real.sqrt (∑ u ∈ BettinChandee.dyadic ((2 ^ j_h : ℕ) : ℝ),
        ‖bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u‖ ^ 2) *
    Real.sqrt (∑ m ∈ BettinChandee.dyadic ((s₁ * 2 ^ j₁ : ℕ) : ℝ),
        ‖bcWt Q a c n₁ n₂ s₁ r₁ j₁ K' m‖ ^ 2) *
    Real.sqrt (∑ n ∈ BettinChandee.dyadic ((s₂ * 2 ^ j₂ : ℕ) : ℝ),
        ‖bcWt Q a (fun p => starRingEnd ℂ (c p)) n₁ n₂ s₂ r₂ j₂ L' n‖ ^ 2) ≤
      (8 / Q) * Real.sqrt (H : ℝ) := by
  dsimp only
  set s₁ := nGcd n₁ n₂ * nSmooth n₁ n₂ * nRed2 n₁ n₂; set s₂ := nPrime1 n₁ n₂
  have hQ_pos : 0 < Q := by linarith
  have hs1_pos : 1 ≤ s₁ :=
    Nat.mul_pos (Nat.mul_pos (nGcd_pos hn1_pos) (nSmooth_pos hn1_pos)) (nRed2_pos hn2_pos)
  have hl2_ν :
      Real.sqrt (∑ u ∈ BettinChandee.dyadic ((2 ^ j_h : ℕ) : ℝ),
          ‖bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u‖ ^ 2) ≤ Real.sqrt (H : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    rw [sum_dyadic_pow2_eq (hIcc_subset_dyadic hH')]
    · have hle : ∑ u ∈ Finset.Icc (hLo j_h) H', ‖bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u‖ ^ 2 ≤
          ∑ _u ∈ Finset.Icc (hLo j_h) H', (1 : ℝ) :=
        Finset.sum_le_sum fun u hu => by
          dsimp only [bcNu]; rw [ite_eq_left_iff.mpr fun h => absurd hu h, BettinChandee.norm_eC]
          norm_num
      have hsubH : Finset.Icc (hLo j_h) H' ⊆ Finset.Icc 1 H := fun u hu => by
        have huI := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr ⟨(hLo_pos j_h).trans huI.1,
          huI.2.trans ((Finset.mem_Icc.mp hH').2.trans (min_le_left _ _))⟩
      calc ∑ u ∈ Finset.Icc (hLo j_h) H', ‖bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u‖ ^ 2
          ≤ ((Finset.Icc (hLo j_h) H').card : ℝ) := by simpa using hle
        _ ≤ ((Finset.Icc 1 H).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubH
        _ = (H : ℝ) := by simp
    · intro u hu; dsimp only [bcNu]
      rw [ite_eq_right_iff.mpr fun h => absurd h hu, norm_zero, zero_pow (by norm_num)]
  have hs2_pos : 1 ≤ s₂ := nPrime1_pos hn1_pos
  have hl2_α := bcWt_l2_le (a := a) (n₁ := n₁) (n₂ := n₂) (r := r₁) hQ2 hs1_pos hc hj₁ hK'
  have hl2_β := bcWt_l2_le (a := a) (n₁ := n₁) (n₂ := n₂) (r := r₂) hQ2 hs2_pos
    (fun p => by rw [Complex.norm_conj]; exact hc p) hj₂ hL'
  have h1 := mul_le_mul (mul_le_mul hl2_ν hl2_α (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    hl2_β (Real.sqrt_nonneg _) (by positivity)
  have hsq : Real.sqrt (8 / Q) * Real.sqrt (8 / Q) = 8 / Q := Real.mul_self_sqrt (by positivity)
  linarith [show Real.sqrt (H : ℝ) * Real.sqrt (8 / Q) * Real.sqrt (8 / Q) =
      (8 / Q) * Real.sqrt (H : ℝ) by rw [mul_assoc, hsq]; ring]

private lemma rpow_le_self_of_ge_one {u p : ℝ} (hu : 1 ≤ u) (hp : p ≤ 1) : u ^ p ≤ u :=
  (Real.rpow_le_rpow_of_exponent_le hu hp).trans (le_of_eq (Real.rpow_one u))

private lemma subbox_param_bounds
    {ε_bc M N x Q D : ℝ} {H : ℕ} {a sgn : ℤ} {n₁ n₂ j_h j₁ j₂ : ℕ}
    (hε_bc : 0 < ε_bc) (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hNQ : N ≤ Q) (hQx : Q ≤ x) (hD1 : 1 ≤ D) (hDN : D < N)
    (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ x ^ (2 : ℕ))
    (ha1 : 1 ≤ a.natAbs) (ha_hi : (a.natAbs : ℝ) ≤ x / 12)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (nGcd n₁ n₂ : ℝ) ≤ D) (hd1_le : (nSmooth n₁ n₂ : ℝ) ≤ D)
    (hjh : j_h ∈ Finset.range (Nat.log 2 H + 2))
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2)) :
    let d := nGcd n₁ n₂; let d₁ := nSmooth n₁ n₂; let ν₁' := nPrime1 n₁ n₂; let ν₂ := nRed2 n₁ n₂
    let A_bc : ℝ := ((2 ^ j_h : ℕ) : ℝ)
    let M_bc : ℝ := ((d * d₁ * ν₂ * 2 ^ j₁ : ℕ) : ℝ)
    let N_bc : ℝ := ((ν₁' * 2 ^ j₂ : ℕ) : ℝ)
    let ϑ : ℤ := sgn * (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)))
    1 ≤ A_bc ∧ 1 ≤ M_bc ∧ 1 ≤ N_bc ∧ ϑ ≠ 0 ∧
    ((((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc ≤
      (2080 : ℝ) ^ ε_bc * x ^ (9 * ε_bc)) ∧
    (Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc)) ≤
      3 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) ∧
    (((A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20)) * ((M_bc + N_bc) ^ ((1 : ℝ) / 4)) +
     ((A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8)) * ((A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8)) ≤
      4096 * D * bcBracket H N Q) := by
  dsimp only
  have hQ2 : 2 ≤ Q := hN2.trans hNQ
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hD_pos : 0 < D := by linarith
  have hNx : N ≤ x := hNQ.trans hQx
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hDx : D ≤ x := hDN.le.trans hNx
  have hn1_pos : 1 ≤ n₁ := dyadic2_pos (by linarith) hn1
  have hn2_pos : 1 ≤ n₂ := dyadic2_pos (by linarith) hn2
  have hn1_gt : N < (n₁ : ℝ) := dyadic2_gt (by linarith) hn1
  have hn2_gt : N < (n₂ : ℝ) := dyadic2_gt (by linarith) hn2
  have hn1_le : (n₁ : ℝ) ≤ 2 * N := dyadic2_le (by linarith) hn1
  have hn2_le : (n₂ : ℝ) ≤ 2 * N := dyadic2_le (by linarith) hn2
  set d := nGcd n₁ n₂; set d₁ := nSmooth n₁ n₂; set ν₁' := nPrime1 n₁ n₂; set ν₂ := nRed2 n₁ n₂
  set s₁ : ℕ := d * d₁ * ν₂; set s₂ : ℕ := ν₁'
  have hd_pos : 1 ≤ d := nGcd_pos hn1_pos
  have hd1_pos : 1 ≤ d₁ := nSmooth_pos hn1_pos
  have hs1_pos : 1 ≤ s₁ := Nat.mul_pos (Nat.mul_pos hd_pos hd1_pos) (nRed2_pos hn2_pos)
  have hs2_pos : 1 ≤ s₂ := nPrime1_pos hn1_pos
  obtain ⟨_, hKd_lo, hKd_hi, _, _, _, _⟩ := qBlock_props hQ2 hj₁
  obtain ⟨_, hLd_lo, hLd_hi, _, _, _, _⟩ := qBlock_props hQ2 hj₂
  have h2jh_le : ((2 ^ j_h : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by
    exact_mod_cast two_pow_le_two_mul_of_mem_range_log hH1 hjh
  set A_bc : ℝ := ((2 ^ j_h : ℕ) : ℝ)
  set M_bc : ℝ := ((s₁ * 2 ^ j₁ : ℕ) : ℝ)
  set N_bc : ℝ := ((s₂ * 2 ^ j₂ : ℕ) : ℝ)
  set ϑ₀ : ℤ := a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ))
  set ϑ : ℤ := sgn * ϑ₀
  have hA1 : 1 ≤ A_bc := by dsimp only [A_bc]; exact_mod_cast Nat.one_le_pow j_h 2 (by norm_num)
  have hM1 : 1 ≤ M_bc := by
    dsimp only [M_bc]; exact_mod_cast Nat.mul_pos hs1_pos (Nat.one_le_pow j₁ 2 (by norm_num))
  have hN1 : 1 ≤ N_bc := by
    dsimp only [N_bc]; exact_mod_cast Nat.mul_pos hs2_pos (Nat.one_le_pow j₂ 2 (by norm_num))
  obtain ⟨hϑ0_ne, hϑ0_abs⟩ := natAbs_theta_bc_bounds hN2 hDN ha1 hn1 hn2 hd_le
  have hsgn_abs : sgn.natAbs = 1 := by rcases hsgn with rfl | rfl <;> rfl
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> omega
  have hϑ_ne : ϑ ≠ 0 := mul_ne_zero hsgn_ne hϑ0_ne
  have hϑ_abs_eq : ϑ.natAbs = ϑ₀.natAbs := by dsimp [ϑ]; rw [Int.natAbs_mul, hsgn_abs, one_mul]
  have hs1_le : (s₁ : ℝ) ≤ 2 * D * N := by
    have heq : s₁ = d₁ * n₂ := by rw [show n₂ = d * ν₂ from n2_eq_decomp]; dsimp [s₁]; ring
    rw [heq, Nat.cast_mul]
    linarith [mul_le_mul hd1_le hn2_le (Nat.cast_nonneg _) hD_pos.le]
  have hs2_le : (s₂ : ℝ) ≤ 2 * N := by
    have hle : s₂ ≤ n₁ := by
      calc s₂ = 1 * s₂ := (one_mul s₂).symm
        _ ≤ d * d₁ * s₂ := Nat.mul_le_mul_right s₂ (Nat.mul_pos hd_pos hd1_pos)
        _ = n₁ := (n1_eq_decomp hn1_pos).symm
    exact (by exact_mod_cast hle : (s₂ : ℝ) ≤ (n₁ : ℝ)).trans hn1_le
  have hM_bc_le : M_bc ≤ 8 * D * N * Q := by
    rw [show M_bc = (s₁ : ℝ) * ((2 ^ j₁ : ℕ) : ℝ) by dsimp [M_bc]; push_cast; rfl]
    linarith [mul_le_mul hs1_le hKd_hi (Nat.cast_nonneg _) (by positivity)]
  have hN_bc_le : N_bc ≤ 8 * N * Q := by
    rw [show N_bc = (s₂ : ℝ) * ((2 ^ j₂ : ℕ) : ℝ) by dsimp [N_bc]; push_cast; rfl]
    linarith [mul_le_mul hs2_le hLd_hi (Nat.cast_nonneg _) (by positivity)]
  have hMN_sum_le : M_bc + N_bc ≤ 16 * D * N * Q := by
    have h1 : 8 * N * Q ≤ 8 * D * N * Q := by
      linarith [mul_le_mul_of_nonneg_right hD1 (by positivity : 0 ≤ 8 * N * Q)]
    linarith
  have hs12_eq : (d : ℝ) * ((s₁ * s₂ : ℕ) : ℝ) = (n₁ : ℝ) * (n₂ : ℝ) := by
    have hnat : d * (s₁ * s₂) = n₁ * n₂ := by
      have h1 : n₁ = d * d₁ * ν₁' := n1_eq_decomp hn1_pos
      have h2 : n₂ = d * ν₂ := n2_eq_decomp
      dsimp [s₁, s₂]; rw [h1, h2]; ring
    exact_mod_cast hnat
  have hs12_le : ((s₁ * s₂ : ℕ) : ℝ) ≤ 4 * N ^ 2 := by
    have h1 : ((s₁ * s₂ : ℕ) : ℝ) ≤ (d : ℝ) * ((s₁ * s₂ : ℕ) : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd_pos)
    rw [hs12_eq] at h1
    linarith [mul_le_mul hn1_le hn2_le (Nat.cast_nonneg _) (by linarith)]
  have hs12_ge : N ^ 2 / (d : ℝ) ≤ ((s₁ * s₂ : ℕ) : ℝ) := by
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [div_le_iff₀ hdR_pos, mul_comm, hs12_eq]
    linarith [mul_le_mul hn1_gt.le hn2_gt.le hN_pos.le (by linarith)]
  have hMN_eq : M_bc * N_bc = ((s₁ * s₂ : ℕ) : ℝ) * (((2 ^ j₁ : ℕ) : ℝ) * ((2 ^ j₂ : ℕ) : ℝ)) := by
    dsimp [M_bc, N_bc]; push_cast; ring
  have hMN_prod_le : M_bc * N_bc ≤ 64 * N ^ 2 * Q ^ 2 := by
    rw [hMN_eq]
    have hKL : ((2 ^ j₁ : ℕ) : ℝ) * ((2 ^ j₂ : ℕ) : ℝ) ≤ 16 * Q ^ 2 := by
      linarith [mul_le_mul hKd_hi hLd_hi (Nat.cast_nonneg _) (by positivity)]
    linarith [mul_le_mul hs12_le hKL (by positivity) (by positivity)]
  have hMN_prod_ge : N ^ 2 * Q ^ 2 / (4 * (d : ℝ)) ≤ M_bc * N_bc := by
    rw [hMN_eq]
    have hKL : Q ^ 2 / 4 ≤ ((2 ^ j₁ : ℕ) : ℝ) * ((2 ^ j₂ : ℕ) : ℝ) := by
      linarith [mul_le_mul hKd_lo hLd_lo (by positivity) (by positivity)]
    have h2 := mul_le_mul hs12_ge hKL (by positivity) (by positivity)
    linarith [show N ^ 2 / (d : ℝ) * (Q ^ 2 / 4) = N ^ 2 * Q ^ 2 / (4 * (d : ℝ)) by ring]
  have hAMN_le : A_bc * M_bc * N_bc ≤ 128 * (H : ℝ) * N ^ 2 * Q ^ 2 := by
    rw [mul_assoc]; linarith [mul_le_mul h2jh_le hMN_prod_le (by positivity) (by positivity)]
  have hϑ_le_x2 : (Int.natAbs ϑ : ℝ) ≤ 2 * x ^ (2 : ℕ) := by
    rw [hϑ_abs_eq]
    have h1 : 2 * N / (d : ℝ) ≤ 2 * N := div_le_self (by linarith) (by exact_mod_cast hd_pos)
    have h2 : (a.natAbs : ℝ) * (2 * N / (d : ℝ)) ≤ x * (2 * x) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hx_pos.le
    linarith only [hϑ0_abs, h2, show x * (2 * x) = 2 * x ^ (2 : ℕ) by ring]
  have hbase_le : ((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc) ≤
      2080 * x ^ (9 : ℕ) := by
    have h1 : A_bc * M_bc * N_bc ≤ 128 * x ^ (6 : ℕ) := by
      have hN2Q2 : N ^ 2 * Q ^ 2 ≤ x ^ (4 : ℕ) := by
        have hmul := mul_le_mul (pow_le_pow_left₀ hN_pos.le hNx 2)
          (pow_le_pow_left₀ hQ_pos.le hQx 2) (sq_nonneg Q) (sq_nonneg x)
        linarith only [hmul, show x ^ (4 : ℕ) = x ^ (2 : ℕ) * x ^ (2 : ℕ) by ring]
      have hH6 := mul_le_mul hHx hN2Q2 (by positivity) (by positivity)
      linarith only [hAMN_le, hH6, show x ^ (2 : ℕ) * x ^ (4 : ℕ) = x ^ (6 : ℕ) by ring]
    have h2 : 2 * x ^ (2 : ℕ) ≤ 2 * x ^ (6 : ℕ) := by
      linarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num : 2 ≤ 6)]
    have h3 : M_bc + N_bc ≤ 16 * x ^ (3 : ℕ) := by
      have hDNQ := mul_le_mul (mul_le_mul hDx hNx hN_pos.le hx_pos.le) hQx hQ_pos.le (by positivity)
      linarith only [hMN_sum_le, hDNQ, show (x * x) * x = x ^ (3 : ℕ) by ring]
    have hprod := mul_le_mul (by linarith : (Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc ≤ 130 * x ^ (6 : ℕ))
      h3 (by positivity) (by positivity)
    linarith only [hprod, show (130 * x ^ (6 : ℕ)) * (16 * x ^ (3 : ℕ)) = 2080 * x ^ (9 : ℕ) by ring]
  have hfac_eps :
      (((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc ≤
        (2080 : ℝ) ^ ε_bc * x ^ (9 * ε_bc) := by
    calc _ ≤ (2080 * x ^ (9 : ℕ)) ^ ε_bc := Real.rpow_le_rpow (by positivity) hbase_le hε_bc.le
      _ = (2080 : ℝ) ^ ε_bc * (x ^ (9 : ℕ)) ^ ε_bc := Real.mul_rpow (by norm_num) (by positivity)
      _ = (2080 : ℝ) ^ ε_bc * x ^ (9 * ε_bc) := by
          rw [← Real.rpow_natCast x 9, ← Real.rpow_mul hx_pos.le]; norm_num
  have hfac_sqrt :
      Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc)) ≤
        3 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) := by
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hnum : (Int.natAbs ϑ : ℝ) * A_bc ≤ (a.natAbs : ℝ) * (2 * N / (d : ℝ)) * (2 * (H : ℝ)) := by
      rw [hϑ_abs_eq]; exact mul_le_mul hϑ0_abs h2jh_le (by positivity) (by positivity)
    have hrat : ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc) ≤ 6 * ((H : ℝ) * M / Q ^ 2) := by
      have ha_mn : (a.natAbs : ℝ) ≤ M * N / 3 := by linarith
      calc ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc)
          ≤ ((a.natAbs : ℝ) * (2 * N / (d : ℝ)) * (2 * (H : ℝ))) / (N ^ 2 * Q ^ 2 / (4 * (d : ℝ))) :=
            div_le_div₀ (by positivity) hnum (by positivity) hMN_prod_ge
        _ = 16 * (a.natAbs : ℝ) * (H : ℝ) / (N * Q ^ 2) := by
            field_simp [hdR_pos.ne', hN_pos.ne', hQ_pos.ne']; ring
        _ ≤ 16 * (M * N / 3) * (H : ℝ) / (N * Q ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_mn (by norm_num))
                (Nat.cast_nonneg H)) (by positivity)
        _ = (16 / 3) * ((H : ℝ) * M / Q ^ 2) := by field_simp [hN_pos.ne', hQ_pos.ne']
        _ ≤ 6 * ((H : ℝ) * M / Q ^ 2) := by linarith [show 0 ≤ (H : ℝ) * M / Q ^ 2 by positivity]
    calc Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc))
        ≤ Real.sqrt (9 * (1 + (H : ℝ) * M / Q ^ 2)) :=
          Real.sqrt_le_sqrt (by linarith [show 0 ≤ (H : ℝ) * M / Q ^ 2 by positivity])
      _ = Real.sqrt 9 * Real.sqrt (1 + (H : ℝ) * M / Q ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = 3 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
  have hbracket :
      ((A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20)) * ((M_bc + N_bc) ^ ((1 : ℝ) / 4)) +
      ((A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8)) * ((A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8)) ≤
        4096 * D * bcBracket H N Q := by
    unfold bcBracket
    have hterm1 :
        ((A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20)) * ((M_bc + N_bc) ^ ((1 : ℝ) / 4)) ≤
          4096 * D * ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4))) := by
      have ha : (A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20) ≤
          128 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20) := by
        calc _ ≤ (128 * ((H : ℝ) * N ^ 2 * Q ^ 2)) ^ ((7 : ℝ) / 20) :=
              Real.rpow_le_rpow (by positivity) (by linarith [hAMN_le]) (by norm_num)
          _ = (128 : ℝ) ^ ((7 : ℝ) / 20) * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 128 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_right (rpow_le_self_of_ge_one (by norm_num) (by norm_num)) (by positivity)
      have hb : (M_bc + N_bc) ^ ((1 : ℝ) / 4) ≤ 32 * D * (N * Q) ^ ((1 : ℝ) / 4) := by
        calc _ ≤ ((16 * D) * (N * Q)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) (by linarith [hMN_sum_le]) (by norm_num)
          _ = ((16 : ℝ) ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 4)) * (N * Q) ^ ((1 : ℝ) / 4) := by
              rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hD_pos.le]
          _ ≤ (32 * D) * (N * Q) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul ((rpow_le_self_of_ge_one (by norm_num) (by norm_num)).trans (by norm_num))
                  (rpow_le_self_of_ge_one hD1 (by norm_num)) (by positivity) (by norm_num)) (by positivity)
      have hm := mul_le_mul ha hb (by positivity) (by positivity)
      linarith [show (128 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) *
          (32 * D * (N * Q) ^ ((1 : ℝ) / 4)) =
        4096 * D * ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4))) by ring]
    have hterm2 :
        ((A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8)) * ((A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8)) ≤
          4096 * D * ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))) := by
      have ha : (A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8) ≤
          128 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8) := by
        calc _ ≤ (128 * ((H : ℝ) * N ^ 2 * Q ^ 2)) ^ ((3 : ℝ) / 8) :=
              Real.rpow_le_rpow (by positivity) (by linarith [hAMN_le]) (by norm_num)
          _ = (128 : ℝ) ^ ((3 : ℝ) / 8) * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 128 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8) :=
              mul_le_mul_of_nonneg_right (rpow_le_self_of_ge_one (by norm_num) (by norm_num)) (by positivity)
      have hANAM : A_bc * N_bc + A_bc * M_bc ≤ (32 * D) * ((H : ℝ) * N * Q) := by
        rw [show A_bc * N_bc + A_bc * M_bc = A_bc * (M_bc + N_bc) by ring]
        linarith [mul_le_mul h2jh_le hMN_sum_le (by positivity) (by positivity)]
      have hb : (A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8) ≤
          32 * D * ((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8) := by
        calc _ ≤ ((32 * D) * ((H : ℝ) * N * Q)) ^ ((1 : ℝ) / 8) :=
              Real.rpow_le_rpow (by positivity) hANAM (by norm_num)
          _ = ((32 : ℝ) ^ ((1 : ℝ) / 8) * D ^ ((1 : ℝ) / 8)) * ((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8) := by
              rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hD_pos.le]
          _ ≤ (32 * D) * ((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (rpow_le_self_of_ge_one (by norm_num) (by norm_num))
                  (rpow_le_self_of_ge_one hD1 (by norm_num)) (by positivity) (by norm_num)) (by positivity)
      have hm := mul_le_mul ha hb (by positivity) (by positivity)
      linarith [show (128 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) *
          (32 * D * ((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)) =
        4096 * D * ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))) by ring]
    linarith
  exact ⟨hA1, hM1, hN1, hϑ_ne, hfac_eps, hfac_sqrt, hbracket⟩

private lemma subbox_bc_bound
    {ε_bc C_bc : ℝ} (hε_bc : 0 < ε_bc) (hC_bc : 0 < C_bc) (hBC : BC2Bound ε_bc C_bc)
    {M N x Q D : ℝ} {H : ℕ} {a : ℤ} {c : ℕ → ℂ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hNQ : N ≤ Q) (hQx : Q ≤ x) (hD1 : 1 ≤ D) (hDN : D < N)
    (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ x ^ (2 : ℕ))
    (ha1 : 1 ≤ a.natAbs) (ha_hi : (a.natAbs : ℝ) ≤ x / 12)
    (hc : ∀ p : ℕ, ‖c p‖ ≤ 1)
    {n₁ n₂ r₁ r₂ j_h j₁ j₂ H' K' L' : ℕ} {sgn : ℤ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (nGcd n₁ n₂ : ℝ) ≤ D) (hd1_le : (nSmooth n₁ n₂ : ℝ) ≤ D)
    (hjh : j_h ∈ Finset.range (Nat.log 2 H + 2))
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hH' : H' ∈ Finset.Icc (hLo j_h) (hHi H j_h))
    (hK' : K' ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁))
    (hL' : L' ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂)) :
    ‖∑ u ∈ Finset.Icc (hLo j_h) H', ∑ q₁ ∈ Finset.Icc (qLo Q j₁) K',
      ∑ q₂ ∈ Finset.Icc (qLo Q j₂) L', coreF Q a c n₁ n₂ r₁ r₂ (sgn * (u : ℤ)) q₁ q₂‖ ≤
      C_bc * (2080 : ℝ) ^ ε_bc * (x ^ (9 * ε_bc)) * ((8 / Q) * Real.sqrt (H : ℝ)) *
        (3 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) * (4096 * D * bcBracket H N Q) := by
  have hQ2 : 2 ≤ Q := hN2.trans hNQ
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hD_pos : 0 < D := by linarith
  have hx_pos : 0 < x := by linarith
  have hn1_pos : 1 ≤ n₁ := dyadic2_pos (by linarith) hn1
  have hn2_pos : 1 ≤ n₂ := dyadic2_pos (by linarith) hn2
  have hsum_eq := subbox_sum_eq_bc (H := H) (a := a) (sgn := sgn) (c := c)
    (r₁ := r₁) (r₂ := r₂) hQ2 hn1_pos hn2_pos hj₁ hj₂ hH' hK' hL'
  have hl2_prod := subbox_l2_prod_bound (H := H) (a := a) (sgn := sgn)
    (r₁ := r₁) (r₂ := r₂) hQ2 hn1_pos hn2_pos hc hj₁ hj₂ hH' hK' hL'
  obtain ⟨hA1, hM1, hN1, hϑ_ne, hfac_eps, hfac_sqrt, hbracket⟩ :=
    subbox_param_bounds hε_bc hN2 hNM hx_hi hNQ hQx hD1 hDN hH1 hHx ha1 ha_hi
      hsgn hn1 hn2 hd_le hd1_le hjh hj₁ hj₂
  rw [hsum_eq]
  set s₁ := nGcd n₁ n₂ * nSmooth n₁ n₂ * nRed2 n₁ n₂; set s₂ := nPrime1 n₁ n₂
  set A_bc : ℝ := ((2 ^ j_h : ℕ) : ℝ)
  set M_bc : ℝ := ((s₁ * 2 ^ j₁ : ℕ) : ℝ)
  set N_bc : ℝ := ((s₂ * 2 ^ j₂ : ℕ) : ℝ)
  set ϑ : ℤ := sgn * (a * (((nSmooth n₁ n₂ * nPrime1 n₁ n₂ : ℕ) : ℤ) - (nRed2 n₁ n₂ : ℤ)))
  have hbc := hBC A_bc M_bc N_bc ϑ
    (bcNu a sgn n₁ n₂ r₁ r₂ j_h H') (bcWt Q a c n₁ n₂ s₁ r₁ j₁ K')
    (bcWt Q a (fun p => starRingEnd ℂ (c p)) n₁ n₂ s₂ r₂ j₂ L') hA1 hM1 hN1 hϑ_ne
  have hstep1 :
      C_bc * ((((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc) *
        Real.sqrt (∑ u ∈ BettinChandee.dyadic A_bc, ‖bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u‖ ^ 2) *
        Real.sqrt (∑ m ∈ BettinChandee.dyadic M_bc, ‖bcWt Q a c n₁ n₂ s₁ r₁ j₁ K' m‖ ^ 2) *
        Real.sqrt (∑ n ∈ BettinChandee.dyadic N_bc,
          ‖bcWt Q a (fun p => starRingEnd ℂ (c p)) n₁ n₂ s₂ r₂ j₂ L' n‖ ^ 2) ≤
      C_bc * (2080 : ℝ) ^ ε_bc * x ^ (9 * ε_bc) * ((8 / Q) * Real.sqrt (H : ℝ)) := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hfac_eps hC_bc.le) hl2_prod
      (by positivity) (by positivity)
    linarith [show C_bc * ((((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc) *
          Real.sqrt (∑ u ∈ BettinChandee.dyadic A_bc, ‖bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u‖ ^ 2) *
          Real.sqrt (∑ m ∈ BettinChandee.dyadic M_bc, ‖bcWt Q a c n₁ n₂ s₁ r₁ j₁ K' m‖ ^ 2) *
          Real.sqrt (∑ n ∈ BettinChandee.dyadic N_bc,
            ‖bcWt Q a (fun p => starRingEnd ℂ (c p)) n₁ n₂ s₂ r₂ j₂ L' n‖ ^ 2) =
        (C_bc * ((((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc)) *
          (Real.sqrt (∑ u ∈ BettinChandee.dyadic A_bc, ‖bcNu a sgn n₁ n₂ r₁ r₂ j_h H' u‖ ^ 2) *
           Real.sqrt (∑ m ∈ BettinChandee.dyadic M_bc, ‖bcWt Q a c n₁ n₂ s₁ r₁ j₁ K' m‖ ^ 2) *
           Real.sqrt (∑ n ∈ BettinChandee.dyadic N_bc,
             ‖bcWt Q a (fun p => starRingEnd ℂ (c p)) n₁ n₂ s₂ r₂ j₂ L' n‖ ^ 2)) by ring]
  exact hbc.trans (mul_le_mul
    (mul_le_mul hstep1 hfac_sqrt (Real.sqrt_nonneg _) (by positivity))
    hbracket (by positivity) (by positivity))

private lemma fixed_n_block_bound
    {ε_bc C_bc : ℝ} (hε_bc : 0 < ε_bc) (hC_bc : 0 < C_bc) (hBC : BC2Bound ε_bc C_bc)
    {M N x Q D t : ℝ} {H : ℕ} {a : ℤ} {c : ℕ → ℂ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hNQ : N ≤ Q) (hQx : Q ≤ x) (hD1 : 1 ≤ D) (hDN : D < N)
    (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ x ^ (2 : ℕ))
    (ha1 : 1 ≤ a.natAbs) (ha_hi : (a.natAbs : ℝ) ≤ x / 12)
    (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hc : ∀ p : ℕ, ‖c p‖ ≤ 1)
    {n₁ n₂ r₁ r₂ j_h j₁ j₂ : ℕ}
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (nGcd n₁ n₂ : ℝ) ≤ D) (hd1_le : (nSmooth n₁ n₂ : ℝ) ≤ D)
    (hjh : j_h ∈ Finset.range (Nat.log 2 H + 2))
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 ⌊Q⌋₊) (Nat.log 2 ⌊Q⌋₊ + 2)) :
    let θ : ℝ := (a : ℝ) / ((nGcd n₁ n₂ * nSmooth n₁ n₂ * nPrime1 n₁ n₂ : ℕ) : ℝ) - t * M
    ‖∑ h ∈ hBlock H j_h, ∑ q₁ ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁),
      ∑ q₂ ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂),
        coreF Q a c n₁ n₂ r₁ r₂ h q₁ q₂ *
          BettinChandee.eC (θ * (h : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)))‖ ≤
      (128 * (96 : ℝ) ^ 3 * C_bc * (2080 : ℝ) ^ ε_bc * 8 * 3 * 4096) *
        D * (x ^ (9 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (1 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q := by
  dsimp only
  set θ : ℝ := (a : ℝ) / ((nGcd n₁ n₂ * nSmooth n₁ n₂ * nPrime1 n₁ n₂ : ℕ) : ℝ) - t * M
  have hQ2 : 2 ≤ Q := hN2.trans hNQ
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hD_pos : 0 < D := by linarith
  have hx_pos : 0 < x := by linarith
  have hbr_nn : 0 ≤ bcBracket H N Q := bcBracket_nonneg hN_pos.le hQ_pos.le
  have hRHS_nn :
      0 ≤ (128 * (96 : ℝ) ^ 3 * C_bc * (2080 : ℝ) ^ ε_bc * 8 * 3 * 4096) *
        D * (x ^ (9 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (1 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q := by positivity
  by_cases hH_ne : hLo j_h ≤ hHi H j_h
  · by_cases hK_ne : qLo Q j₁ ≤ qHi Q j₁
    · by_cases hL_ne : qLo Q j₂ ≤ qHi Q j₂
      · obtain ⟨_, _, _, hqLo1_ge, hqLo1_pos, hqHi1_le, _⟩ := qBlock_props hQ2 hj₁
        obtain ⟨_, _, _, hqLo2_ge, hqLo2_pos, hqHi2_le, _⟩ := qBlock_props hQ2 hj₂
        set B_bc : ℝ :=
          C_bc * (2080 : ℝ) ^ ε_bc * (x ^ (9 * ε_bc)) * ((8 / Q) * Real.sqrt (H : ℝ)) *
            (3 * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) * (4096 * D * bcBracket H N Q)
        have hB_nn : 0 ≤ B_bc := by positivity
        have hpos : ∀ H' ∈ Finset.Icc (hLo j_h) (hHi H j_h),
            ∀ K' ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁), ∀ L' ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂),
              ‖∑ u ∈ Finset.Icc (hLo j_h) H', ∑ q₁ ∈ Finset.Icc (qLo Q j₁) K',
                ∑ q₂ ∈ Finset.Icc (qLo Q j₂) L', coreF Q a c n₁ n₂ r₁ r₂ (u : ℤ) q₁ q₂‖ ≤ B_bc :=
          fun H' hH' K' hK' L' hL' => by
            simpa only [one_mul] using subbox_bc_bound (r₁ := r₁) (r₂ := r₂) hε_bc hC_bc hBC
              hN2 hNM hx_hi hNQ hQx hD1 hDN hH1 hHx ha1 ha_hi hc (Or.inl rfl)
              hn1 hn2 hd_le hd1_le hjh hj₁ hj₂ hH' hK' hL'
        have hneg : ∀ H' ∈ Finset.Icc (hLo j_h) (hHi H j_h),
            ∀ K' ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁), ∀ L' ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂),
              ‖∑ u ∈ Finset.Icc (hLo j_h) H', ∑ q₁ ∈ Finset.Icc (qLo Q j₁) K',
                ∑ q₂ ∈ Finset.Icc (qLo Q j₂) L', coreF Q a c n₁ n₂ r₁ r₂ (-(u : ℤ)) q₁ q₂‖ ≤ B_bc :=
          fun H' hH' K' hK' L' hL' => by
            simpa only [neg_one_mul] using subbox_bc_bound (r₁ := r₁) (r₂ := r₂) hε_bc hC_bc hBC
              hN2 hNM hx_hi hNQ hQx hD1 hDN hH1 hHx ha1 ha_hi hc (Or.inr rfl)
              hn1 hn2 hd_le hd1_le hjh hj₁ hj₂ hH' hK' hL'
        have habel := abel_3d_eC_dyadic_signed
          (hLo_pos j_h) hH_ne hqLo1_pos hK_ne hqHi1_le hqLo2_pos hL_ne hqHi2_le
          θ (coreF Q a c n₁ n₂ r₁ r₂) hB_nn hpos hneg
        have hθ_le : |θ| ≤ 3 * M := abs_theta_le hN2 hNM hx_hi ha_hi ht_lo ht_hi hn1
        have hH2_le : (hHi H j_h : ℝ) ≤ (H : ℝ) := by exact_mod_cast min_le_left H (2 ^ j_h)
        have htv :
            1 + 2 * Real.pi * |θ| * (hHi H j_h : ℝ) / ((qLo Q j₁ : ℝ) * (qLo Q j₂ : ℝ)) ≤
              96 * (1 + (H : ℝ) * M / Q ^ 2) := by
          have hnum : 2 * Real.pi * |θ| * (hHi H j_h : ℝ) ≤ 24 * M * (H : ℝ) := by
            have h1 : 2 * Real.pi * |θ| ≤ 2 * 4 * (3 * M) :=
              mul_le_mul (by linarith [Real.pi_lt_four]) hθ_le (abs_nonneg _) (by positivity)
            linarith [mul_le_mul h1 hH2_le (Nat.cast_nonneg _) (by positivity)]
          have hden : Q ^ 2 / 4 ≤ (qLo Q j₁ : ℝ) * (qLo Q j₂ : ℝ) := by
            linarith [mul_le_mul hqLo1_ge hqLo2_ge (by positivity) (by positivity)]
          have hrat :
              2 * Real.pi * |θ| * (hHi H j_h : ℝ) / ((qLo Q j₁ : ℝ) * (qLo Q j₂ : ℝ)) ≤
                96 * ((H : ℝ) * M / Q ^ 2) := by
            calc _ ≤ (24 * M * (H : ℝ)) / (Q ^ 2 / 4) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hden
              _ = 96 * ((H : ℝ) * M / Q ^ 2) := by field_simp [hQ_pos.ne']; ring
          linarith [show 0 ≤ (H : ℝ) * M / Q ^ 2 by positivity]
        have htv3 :
            (1 + 2 * Real.pi * |θ| * (hHi H j_h : ℝ) / ((qLo Q j₁ : ℝ) * (qLo Q j₂ : ℝ))) ^ 3 ≤
              (96 : ℝ) ^ 3 * (1 + (H : ℝ) * M / Q ^ 2) ^ 3 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htv 3
        have hcomb :
            (1 + (H : ℝ) * M / Q ^ 2) ^ (3 : ℕ) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) =
              (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) := by
          have hu : 0 < 1 + (H : ℝ) * M / Q ^ 2 := by positivity
          rw [← Real.rpow_natCast (1 + (H : ℝ) * M / Q ^ 2) 3, ← Real.rpow_add hu]; norm_num
        calc _ ≤ 128 * (1 + 2 * Real.pi * |θ| * (hHi H j_h : ℝ) /
                ((qLo Q j₁ : ℝ) * (qLo Q j₂ : ℝ))) ^ 3 * B_bc := habel
          _ ≤ 128 * ((96 : ℝ) ^ 3 * (1 + (H : ℝ) * M / Q ^ 2) ^ 3) * B_bc :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htv3 (by norm_num)) hB_nn
          _ = (128 * (96 : ℝ) ^ 3 * C_bc * (2080 : ℝ) ^ ε_bc * 8 * 3 * 4096) *
                D * (x ^ (9 * ε_bc)) *
                ((1 + (H : ℝ) * M / Q ^ 2) ^ (3 : ℕ) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) *
                (1 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q := by dsimp [B_bc]; ring
          _ = _ := by rw [hcomb]
      · have hemp : Finset.Icc (qLo Q j₂) (qHi Q j₂) = ∅ := Finset.Icc_eq_empty hL_ne
        simp_rw [hemp, Finset.sum_empty, Finset.sum_const_zero, norm_zero]; exact hRHS_nn
    · have hemp : Finset.Icc (qLo Q j₁) (qHi Q j₁) = ∅ := Finset.Icc_eq_empty hK_ne
      simp_rw [hemp, Finset.sum_empty, Finset.sum_const_zero, norm_zero]; exact hRHS_nn
  · have hemp : hBlock H j_h = ∅ := hBlock_empty_of_gt (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]; exact hRHS_nn

private lemma fixed_n_inner_bound
    {ε_bc C_bc : ℝ} (hε_bc : 0 < ε_bc) (hC_bc : 0 < C_bc) (hBC : BC2Bound ε_bc C_bc)
    {M N x Q D t : ℝ} {H : ℕ} {a : ℤ} {c : ℕ → ℂ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hNQ : N ≤ Q) (hQx : Q ≤ x) (hD1 : 1 ≤ D) (hDN : D < N)
    (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ x ^ (2 : ℕ))
    (ha1 : 1 ≤ a.natAbs) (ha_hi : (a.natAbs : ℝ) ≤ x / 12)
    (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hc : ∀ p : ℕ, ‖c p‖ ≤ 1)
    {n₁ n₂ : ℕ}
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (nGcd n₁ n₂ : ℝ) ≤ D) (hd1_le : (nSmooth n₁ n₂ : ℝ) ≤ D) :
    ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
      ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
        coreTerm M Q a h t c n₁ n₂ q₁ q₂‖ ≤
      (9 * 128 * (96 : ℝ) ^ 3 * C_bc * (2080 : ℝ) ^ ε_bc * 8 * 3 * 4096) *
        (D ^ (5 : ℕ)) * ((Nat.log 2 H + 2 : ℕ) : ℝ) *
        (x ^ (9 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (1 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q := by
  have hQ2 : 2 ≤ Q := hN2.trans hNQ
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hD_pos : 0 < D := by linarith
  have hx_pos : 0 < x := by linarith
  have hbr_nn : 0 ≤ bcBracket H N Q := bcBracket_nonneg hN_pos.le hQ_pos.le
  have hn1_pos : 1 ≤ n₁ := dyadic2_pos (by linarith) hn1
  set d := nGcd n₁ n₂; set d₁ := nSmooth n₁ n₂; set m : ℕ := d * d₁
  have hm_pos : 0 < m := Nat.mul_pos (nGcd_pos hn1_pos) (nSmooth_pos hn1_pos)
  set θ : ℝ := (a : ℝ) / ((d * d₁ * nPrime1 n₁ n₂ : ℕ) : ℝ) - t * M
  set j₀ : ℕ := Nat.log 2 ⌊Q⌋₊
  have hj₀_ge1 : 1 ≤ j₀ :=
    Nat.le_log_of_pow_le (by norm_num) (by have : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast); omega)
  let G : ℕ → ℕ → ℤ → ℕ → ℕ → ℂ := fun r₁ r₂ h q₁ q₂ =>
    coreF Q a c n₁ n₂ r₁ r₂ h q₁ q₂ * BettinChandee.eC (θ * (h : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)))
  have hpt : ∀ h q₁ q₂,
      coreTerm M Q a h t c n₁ n₂ q₁ q₂ =
        ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m, G r₁ r₂ h q₁ q₂ := by
    intro h q₁ q₂
    rw [Finset.sum_eq_single (q₁ % m)]
    · rw [Finset.sum_eq_single (q₂ % m)]
      · dsimp only [G, coreTerm, coreF]
        by_cases hcnd :
            q₁ ∈ primeSet Q a ∧ q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂ ∧
            Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂
        · obtain ⟨hp1, hp2, hne, hc11, hc21, hc12, hc22⟩ := hcnd
          rw [ite_eq_left_iff.mpr fun hx => absurd ⟨hp1, hp2, hne, hc11, hc21, hc12, hc22⟩ hx,
            ite_eq_left_iff.mpr fun hx => absurd ⟨hp1, hp2, hne, rfl, rfl, hc11, hc21, hc12, hc22⟩ hx]
          have hph := wErr1Phase_eq_split (M := M) (t := t) (a := a) (h := h)
            (n₁ := n₁) (n₂ := n₂) (r₁ := q₁ % m) (r₂ := q₂ % m)
            hn1_pos (Finset.mem_filter.mp hp1).2.1.one_le (Finset.mem_filter.mp hp2).2.1.one_le rfl rfl
          rw [hph]; ring
        · have hf2 : ¬ (q₁ ∈ primeSet Q a ∧ q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂ ∧
              q₁ % m = q₁ % m ∧ q₂ % m = q₂ % m ∧
              Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂) := by
            rintro ⟨a1, a2, a3, _, _, a6, a7, a8, a9⟩; exact hcnd ⟨a1, a2, a3, a6, a7, a8, a9⟩
          rw [ite_eq_right_iff.mpr fun hx => absurd hx hcnd,
            ite_eq_right_iff.mpr fun hx => absurd hx hf2, zero_mul]
      · intro r₂ _ hr2; dsimp only [G, coreF]
        have hnot2 : ¬ (q₁ ∈ primeSet Q a ∧ q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂ ∧
            q₁ % (d * d₁) = q₁ % m ∧ q₂ % (d * d₁) = r₂ ∧
            Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂) :=
          fun hx => hr2 hx.2.2.2.2.1.symm
        rw [ite_eq_right_iff.mpr fun hx => absurd hx hnot2, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt q₂ hm_pos)) hnot
    · intro r₁ _ hr1; refine Finset.sum_eq_zero fun r₂ _ => ?_; dsimp only [G, coreF]
      have hnot1 : ¬ (q₁ ∈ primeSet Q a ∧ q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂ ∧
          q₁ % (d * d₁) = r₁ ∧ q₂ % (d * d₁) = r₂ ∧
          Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₂) :=
        fun hx => hr1 hx.2.2.2.1.symm
      rw [ite_eq_right_iff.mpr fun hx => absurd hx hnot1, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt q₁ hm_pos)) hnot
  have hres_split :
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
          coreTerm M Q a h t c n₁ n₂ q₁ q₂ =
      ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m,
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, G r₁ r₂ h q₁ q₂ := by
    calc _ = ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
            ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m, G r₁ r₂ h q₁ q₂ :=
          Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun q₁ _ =>
            Finset.sum_congr rfl fun q₂ _ => hpt h q₁ q₂
      _ = ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m,
              ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, G r₁ r₂ h q₁ q₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m,
              ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, G r₁ r₂ h q₁ q₂ :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  set B_blk : ℝ :=
    (128 * (96 : ℝ) ^ 3 * C_bc * (2080 : ℝ) ^ ε_bc * 8 * 3 * 4096) *
      D * (x ^ (9 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (1 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q
  have hB_blk_nn : 0 ≤ B_blk := by positivity
  have hpair : ∀ r₁ ∈ Finset.range m, ∀ r₂ ∈ Finset.range m,
      ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, G r₁ r₂ h q₁ q₂‖ ≤
        9 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk := by
    intro r₁ _ r₂ _
    have hdyad :
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, G r₁ r₂ h q₁ q₂ =
        ∑ j_h ∈ Finset.range (Nat.log 2 H + 2), ∑ j₁ ∈ Finset.Icc j₀ (j₀ + 2),
          ∑ j₂ ∈ Finset.Icc j₀ (j₀ + 2), ∑ h ∈ hBlock H j_h,
            ∑ q₁ ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁),
              ∑ q₂ ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂), G r₁ r₂ h q₁ q₂ := by
      rw [signed_Icc_eq_biUnion_hBlock hH1, Finset.sum_biUnion (hBlock_disjoint H)]
      refine Finset.sum_congr rfl fun j_h _ => ?_
      have hinner1 :
          ∑ h ∈ hBlock H j_h, ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
            ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, G r₁ r₂ h q₁ q₂ =
          ∑ h ∈ hBlock H j_h, ∑ j₁ ∈ Finset.Icc j₀ (j₀ + 2), ∑ j₂ ∈ Finset.Icc j₀ (j₀ + 2),
            ∑ q₁ ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁),
              ∑ q₂ ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂), G r₁ r₂ h q₁ q₂ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [qIcc_eq_biUnion hQ2, Finset.sum_biUnion (qBlock_disjoint Q j₀ hj₀_ge1)]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        have hq2_sp :
            ∑ q₁ ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁),
              ∑ q₂ ∈ (Finset.Icc j₀ (j₀ + 2)).biUnion (fun j => Finset.Icc (qLo Q j) (qHi Q j)),
                G r₁ r₂ h q₁ q₂ =
            ∑ q₁ ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁), ∑ j₂ ∈ Finset.Icc j₀ (j₀ + 2),
              ∑ q₂ ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂), G r₁ r₂ h q₁ q₂ :=
          Finset.sum_congr rfl fun q₁ _ => Finset.sum_biUnion (qBlock_disjoint Q j₀ hj₀_ge1)
        rw [hq2_sp, Finset.sum_comm]
      rw [hinner1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hdyad]
    calc _ ≤ ∑ j_h ∈ Finset.range (Nat.log 2 H + 2), ∑ j₁ ∈ Finset.Icc j₀ (j₀ + 2),
          ∑ j₂ ∈ Finset.Icc j₀ (j₀ + 2),
            ‖∑ h ∈ hBlock H j_h, ∑ q₁ ∈ Finset.Icc (qLo Q j₁) (qHi Q j₁),
              ∑ q₂ ∈ Finset.Icc (qLo Q j₂) (qHi Q j₂), G r₁ r₂ h q₁ q₂‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ _j_h ∈ Finset.range (Nat.log 2 H + 2), ∑ _j₁ ∈ Finset.Icc j₀ (j₀ + 2),
          ∑ _j₂ ∈ Finset.Icc j₀ (j₀ + 2), B_blk :=
          Finset.sum_le_sum fun j_h hjh => Finset.sum_le_sum fun j₁ hj₁ =>
            Finset.sum_le_sum fun j₂ hj₂ =>
              fixed_n_block_bound hε_bc hC_bc hBC hN2 hNM hx_hi hNQ hQx hD1 hDN
                hH1 hHx ha1 ha_hi ht_lo ht_hi hc hn1 hn2 hd_le hd1_le hjh hj₁ hj₂
      _ = 9 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk := by
          have hcard3 : (Finset.Icc j₀ (j₀ + 2)).card = 3 := by rw [Nat.card_Icc]; omega
          simp only [Finset.sum_const, Finset.card_range, hcard3, nsmul_eq_mul]; push_cast; ring
  have hm_le : (m : ℝ) ≤ D ^ (2 : ℕ) := by
    rw [show (m : ℝ) = (d : ℝ) * (d₁ : ℝ) by dsimp [m]; push_cast; rfl, sq]
    exact mul_le_mul hd_le hd1_le (Nat.cast_nonneg _) hD_pos.le
  have hm2_le : ((m : ℝ) * (m : ℝ)) ≤ D ^ (4 : ℕ) := by
    linarith [mul_le_mul hm_le hm_le (Nat.cast_nonneg _) (by positivity),
      show D ^ (2 : ℕ) * D ^ (2 : ℕ) = D ^ (4 : ℕ) by ring]
  rw [hres_split]
  calc _ ≤ ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m,
          ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, G r₁ r₂ h q₁ q₂‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _r₁ ∈ Finset.range m, ∑ _r₂ ∈ Finset.range m,
          (9 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk) :=
        Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hpair r₁ hr₁ r₂ hr₂
    _ = ((m : ℝ) * (m : ℝ)) * (9 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ D ^ (4 : ℕ) * (9 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk) :=
        mul_le_mul_of_nonneg_right hm2_le (by positivity)
    _ = _ := by dsimp [B_blk]; ring

private lemma wErr1Core_eq_sum_n (M N Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ) :
    wErr1Core M N Q D H a t c β =
      ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
            (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
              coreTerm M Q a h t c n₁ n₂ q₁ q₂ := by
  let term : ℕ → ℕ → ℕ → ℕ → ℂ := fun q₁ q₂ n₁ n₂ =>
    if (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D then
      β n₁ * starRingEnd ℂ (β n₂) *
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        coreTerm M Q a h t c n₁ n₂ q₁ q₂
    else 0
  have hq1_sub : primeSet Q a = (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun p => p ∈ primeSet Q a) := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun hp => ⟨(Finset.mem_filter.mp hp).1, hp⟩, fun hp => hp.2⟩
  have hlhs :
      wErr1Core M N Q D H a t c β =
        ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
          ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, term q₁ q₂ n₁ n₂ := by
    unfold wErr1Core
    rw [Finset.sum_congr hq1_sub (fun _ _ => rfl), Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    by_cases hp1 : q₁ ∈ primeSet Q a
    · rw [ite_eq_left_iff.mpr fun h => absurd hp1 h]
      have hq2_sub : (primeSet Q a).filter (fun q₂ => q₁ ≠ q₂) =
          (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q₂ => q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂) := by
        ext q₂; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(Finset.mem_filter.mp h1).1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      rw [hq2_sub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      by_cases hp2 : q₂ ∈ primeSet Q a ∧ q₁ ≠ q₂
      · rw [ite_eq_left_iff.mpr fun h => absurd hp2 h, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        by_cases hc1 : Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂
        · rw [ite_eq_left_iff.mpr fun h => absurd hc1 h, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          dsimp only [term]
          by_cases hc2 : Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D
          · have hc2' : Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
                (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D := hc2
            rw [ite_eq_left_iff.mpr fun h => absurd hc2' h,
              ite_eq_left_iff.mpr fun h => absurd ⟨hc2.2.2.1, hc2.2.2.2⟩ h]
            have hct : ∀ h, coreTerm M Q a h t c n₁ n₂ q₁ q₂ =
                (c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ) *
                wErr1Phase M a h t q₁ q₂ n₁ n₂ := fun h => by
              dsimp only [coreTerm]
              exact ite_eq_left_iff.mpr fun hx =>
                absurd ⟨hp1, hp2.1, hp2.2, hc1.1, hc2.1, hc1.2, hc2.2.1⟩ hx
            simp_rw [hct, ← Finset.mul_sum]; ring
          · have hc2' : ¬ (Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
                (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D) := hc2
            rw [ite_eq_right_iff.mpr fun h => absurd h hc2']
            by_cases hd : (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D
            · rw [ite_eq_left_iff.mpr fun h => absurd hd h]
              have h0 : ∀ h, coreTerm M Q a h t c n₁ n₂ q₁ q₂ = 0 := fun h => by
                dsimp only [coreTerm]
                exact ite_eq_right_iff.mpr fun hx =>
                  absurd ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.2, hd.1, hd.2⟩ hc2
              simp [h0]
            · rw [ite_eq_right_iff.mpr fun h => absurd h hd]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hc1]; symm
          refine Finset.sum_eq_zero fun n₂ _ => ?_; dsimp only [term]
          split_ifs
          · have h0 : ∀ h, coreTerm M Q a h t c n₁ n₂ q₁ q₂ = 0 := fun h => by
              dsimp only [coreTerm]
              exact ite_eq_right_iff.mpr fun hx => absurd ⟨hx.2.2.2.1, hx.2.2.2.2.2.1⟩ hc1
            simp [h0]
          · rfl
      · rw [ite_eq_right_iff.mpr fun h => absurd h hp2]; symm
        refine Finset.sum_eq_zero fun n₁ _ => Finset.sum_eq_zero fun n₂ _ => ?_; dsimp only [term]
        split_ifs
        · have h0 : ∀ h, coreTerm M Q a h t c n₁ n₂ q₁ q₂ = 0 := fun h => by
            dsimp only [coreTerm]
            exact ite_eq_right_iff.mpr fun hx => absurd ⟨hx.2.1, hx.2.2.1⟩ hp2
          simp [h0]
        · rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h hp1]; symm
      refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun n₁ _ =>
        Finset.sum_eq_zero fun n₂ _ => ?_; dsimp only [term]
      split_ifs
      · have h0 : ∀ h, coreTerm M Q a h t c n₁ n₂ q₁ q₂ = 0 := fun h => by
          dsimp only [coreTerm]; exact ite_eq_right_iff.mpr fun hx => absurd hx.1 hp1
        simp [h0]
      · rfl
  have hrhs :
      (∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
            (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
              coreTerm M Q a h t c n₁ n₂ q₁ q₂) =
        ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, term q₁ q₂ n₁ n₂ := by
    refine Finset.sum_congr rfl fun n₁ _ => ?_; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases hd : (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D
    · rw [ite_eq_left_iff.mpr fun h => absurd hd h]
      have hswap :
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
              coreTerm M Q a h t c n₁ n₂ q₁ q₂ =
          ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              coreTerm M Q a h t c n₁ n₂ q₁ q₂ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
        dsimp only [term]; rw [ite_eq_left_iff.mpr fun h => absurd hd h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hd]; symm
      refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
      dsimp only [term]; exact ite_eq_right_iff.mpr fun h => absurd h hd
  rw [hlhs, hrhs]
  calc ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
        ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, term q₁ q₂ n₁ n₂
      = ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, term q₁ q₂ n₁ n₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
          ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, term q₁ q₂ n₁ n₂ :=
        Finset.sum_comm
    _ = ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
          ∑ n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, term q₁ q₂ n₁ n₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma log2_add_two_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_log : ℝ, 0 < C_log ∧
      ∀ (x : ℝ) (H : ℕ), 2 ≤ x → 1 ≤ H → (H : ℝ) ≤ x ^ (2 : ℕ) →
        ((Nat.log 2 H + 2 : ℕ) : ℝ) ≤ C_log * x ^ δ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / (Real.log 2 * δ) + 2, by positivity, fun x H hx hH hHx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have h2log : (2 : ℝ) ^ (Nat.log 2 H) ≤ x ^ (2 : ℕ) := by
    have h1 : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at h1; linarith
  have hlog_le : (Nat.log 2 H : ℝ) * Real.log 2 ≤ 2 * Real.log x := by
    have h1 := Real.log_le_log (by positivity) h2log
    rw [Real.log_pow, Real.log_pow] at h1; simpa using h1
  have hlogx_le : Real.log x ≤ (1 / δ) * x ^ δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
    rw [Real.log_rpow hx_pos] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
  have hnatlog_le : (Nat.log 2 H : ℝ) ≤ (2 / (Real.log 2 * δ)) * x ^ δ := by
    have h1 : (Nat.log 2 H : ℝ) ≤ 2 * Real.log x / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    have h2 : 2 * Real.log x / Real.log 2 ≤ 2 * ((1 / δ) * x ^ δ) / Real.log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogx_le (by norm_num)) hlog2_pos.le
    have h3 : 2 * ((1 / δ) * x ^ δ) / Real.log 2 = (2 / (Real.log 2 * δ)) * x ^ δ := by
      field_simp [hlog2_pos.ne', hδ.ne']
    linarith
  have h1le : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  push_cast; linarith

private lemma divisor_pow_pair_bound (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (N x : ℝ) (n₁ n₂ : ℕ), 2 ≤ N → N ≤ x →
        n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ → n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ →
        ((n₁.divisors.card : ℝ) ^ k) * ((n₂.divisors.card : ℝ) ^ k) ≤ C_d * x ^ (η / 4) := by
  set ε_div : ℝ := η / (8 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C₀, hC₀, hdiv⟩ := BettinChandee.divisor_bound ε_div (by positivity)
  refine ⟨C₀ ^ (2 * k) * (2 : ℝ) ^ (η / 4), by positivity, fun N x n₁ n₂ hN2 hNx hn1 hn2 => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hsingle : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (n.divisors.card : ℝ) ^ k ≤ C₀ ^ k * (2 : ℝ) ^ (η / 8) * x ^ (η / 8) := by
    intro n hn
    have h1 : (n.divisors.card : ℝ) ^ k ≤ (C₀ * (n : ℝ) ^ ε_div) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv n (dyadic2_pos (by linarith) hn)) k
    have hpow : ((n : ℝ) ^ ε_div) ^ k = (n : ℝ) ^ (η / 8) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ε_div) k, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1; dsimp [ε_div]; field_simp [hk_pos.ne']
    have h2 : (n : ℝ) ^ (η / 8) ≤ (2 * x) ^ (η / 8) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) ((dyadic2_le (by linarith) hn).trans (by linarith)) (by linarith)
    rw [mul_pow, hpow] at h1; rw [Real.mul_rpow (by norm_num) hx_pos.le] at h2
    calc (n.divisors.card : ℝ) ^ k ≤ C₀ ^ k * (n : ℝ) ^ (η / 8) := h1
      _ ≤ C₀ ^ k * ((2 : ℝ) ^ (η / 8) * x ^ (η / 8)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C₀ ^ k * (2 : ℝ) ^ (η / 8) * x ^ (η / 8) := by ring
  have hC : C₀ ^ k * C₀ ^ k = C₀ ^ (2 * k) := by rw [← pow_add, two_mul]
  have h2pow : (2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (η / 8) = (2 : ℝ) ^ (η / 4) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hxpow : x ^ (η / 8) * x ^ (η / 8) = x ^ (η / 4) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  calc ((n₁.divisors.card : ℝ) ^ k) * ((n₂.divisors.card : ℝ) ^ k)
      ≤ (C₀ ^ k * (2 : ℝ) ^ (η / 8) * x ^ (η / 8)) * (C₀ ^ k * (2 : ℝ) ^ (η / 8) * x ^ (η / 8)) :=
        mul_le_mul (hsingle n₁ hn1) (hsingle n₂ hn2) (by positivity) (by positivity)
    _ = (C₀ ^ k * C₀ ^ k) * ((2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (η / 8)) * (x ^ (η / 8) * x ^ (η / 8)) := by ring
    _ = C₀ ^ (2 * k) * (2 : ℝ) ^ (η / 4) * x ^ (η / 4) := by rw [hC, h2pow, hxpow]

theorem wErr1Core_bettin_chandee_bound (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ (C : ℝ) (E_D : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      N ≤ Q → Q ≤ x →
      1 ≤ D → D < N →
      1 ≤ H → (H : ℝ) ≤ x ^ (2 : ℕ) →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      1 / 2 ≤ t → t ≤ 5 / 2 →
      (∀ p : ℕ, ‖c p‖ ≤ 1) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ‖wErr1Core M N Q D H a t c β‖ ≤
        C * (D ^ E_D) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
         (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))) := by
  set ε_bc : ℝ := η / 20
  have hε_bc : 0 < ε_bc := by positivity
  obtain ⟨C_bc, hC_bc, hBC⟩ := bettin_chandee_part2 ε_bc hε_bc
  obtain ⟨C_log, hC_log, hLog⟩ := log2_add_two_le_rpow hε_bc
  obtain ⟨C_d, hC_d, hDiv⟩ := divisor_pow_pair_bound k η hk hη
  set C₀ : ℝ := 9 * 128 * (96 : ℝ) ^ 3 * C_bc * (2080 : ℝ) ^ ε_bc * 8 * 3 * 4096
  refine ⟨4 * C_d * C_log * C₀, 5, by positivity, ?_⟩
  intro M N x Q D H a t c β hN2 hNM _hx_lo hx_hi hNQ hQx hD1 hDN hH1 hHx ha1 ha_hi
    ht_lo ht_hi hc hβ
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hD_pos : 0 < D := by linarith
  have hNx : N ≤ x := hNQ.trans hQx
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hbr_nn : 0 ≤ bcBracket H N Q := bcBracket_nonneg hN_pos.le hQ_pos.le
  set B_in : ℝ :=
    C₀ * (D ^ (5 : ℕ)) * ((Nat.log 2 H + 2 : ℕ) : ℝ) *
      (x ^ (9 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (1 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q
  have hB_in_nn : 0 ≤ B_in := by positivity
  have hterm : ∀ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      ∀ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
          (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
        ‖β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
              coreTerm M Q a h t c n₁ n₂ q₁ q₂‖ ≤ (C_d * x ^ (η / 4)) * B_in := by
    intro n₁ hn1 n₂ hn2f
    obtain ⟨hn2, hd_le, hd1_le⟩ := Finset.mem_filter.mp hn2f
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hβprod : ‖β n₁‖ * ‖β n₂‖ ≤ C_d * x ^ (η / 4) :=
      (mul_le_mul (hβ n₁ hn1) (hβ n₂ hn2) (norm_nonneg _) (by positivity)).trans
        (hDiv N x n₁ n₂ hN2 hNx hn1 hn2)
    exact mul_le_mul hβprod (fixed_n_inner_bound hε_bc hC_bc hBC hN2 hNM hx_hi hNQ hQx hD1 hDN
      hH1 hHx ha1 ha_hi ht_lo ht_hi hc hn1 hn2 hd_le hd1_le) (norm_nonneg _) (by positivity)
  have hcard_n : ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) ≤ 2 * N := dyadic2_card_le (by linarith)
  have hlog_bound : ((Nat.log 2 H + 2 : ℕ) : ℝ) ≤ C_log * x ^ ε_bc := hLog x H hx2 hH1 hHx
  have hx_exp : x ^ (η / 4) * (x ^ ε_bc * x ^ (9 * ε_bc)) ≤ x ^ η := by
    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_; dsimp [ε_bc]; linarith
  change ‖wErr1Core M N Q D H a t c β‖ ≤
    (4 * C_d * C_log * C₀) * (D ^ (5 : ℕ)) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (N ^ 2 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q
  rw [wErr1Core_eq_sum_n]
  calc _ ≤ ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
            ‖β n₁ * starRingEnd ℂ (β n₂) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ q₂ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
                  coreTerm M Q a h t c n₁ n₂ q₁ q₂‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ _n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
            ((C_d * x ^ (η / 4)) * B_in) :=
        Finset.sum_le_sum fun n₁ hn1 => Finset.sum_le_sum fun n₂ hn2 => hterm n₁ hn1 n₂ hn2
    _ ≤ ∑ _n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ _n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ((C_d * x ^ (η / 4)) * B_in) :=
        Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) * ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) *
          ((C_d * x ^ (η / 4)) * B_in) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * N) * (2 * N) * ((C_d * x ^ (η / 4)) * B_in) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcard_n hcard_n (Nat.cast_nonneg _) (by linarith)) (by positivity)
    _ ≤ (2 * N) * (2 * N) * ((C_d * x ^ (η / 4)) *
          (C₀ * (D ^ (5 : ℕ)) * (C_log * x ^ ε_bc) *
            (x ^ (9 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
            (1 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        dsimp [B_in]; gcongr
    _ = (4 * C_d * C_log * C₀) * (D ^ (5 : ℕ)) * (x ^ (η / 4) * (x ^ ε_bc * x ^ (9 * ε_bc))) *
          (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
          (N ^ 2 / Q) * Real.sqrt (H : ℝ) * bcBracket H N Q := by ring
    _ ≤ _ := by gcongr

end FouvryRadziwill

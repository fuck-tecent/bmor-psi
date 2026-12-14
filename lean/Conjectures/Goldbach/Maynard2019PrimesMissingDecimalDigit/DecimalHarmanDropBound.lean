import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropCertU6Safe
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound1
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound2a
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound2c
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBoundU6

/-!
# Region 6 Dropped-Mass Bound (`droppedD6_le`) and Eventual Grand Total

Proves:
1. `droppedD6_le`: upper bound on `droppedD6 (maynardDecimalCutoffs X hX)` matching
   `DropCert.totalU6Safe` with 3- and 4-variable symmetry factors.
2. `eventually_harmanDroppedModelSum_le`: combining `droppedD1_le`..`droppedD9_le` with
   `DropCert.cert_grand_total_safe` and `eventually_dropEnv` yields
   `harmanDroppedModelSum (maynardDecimalCutoffs X hX) ≤ (999 / 1000) * X / log X`
   for all sufficiently large `X`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section Region6AndGrandTotal

private lemma sum_range_104_eq_sumPow2_13 (f : ℕ → ℕ) :
    ∑ ia ∈ Finset.range 104, f ia =
      DropCert.sumPow2 f 3 0 + DropCert.sumPow2 f 3 8 + DropCert.sumPow2 f 3 16 +
      DropCert.sumPow2 f 3 24 + DropCert.sumPow2 f 3 32 + DropCert.sumPow2 f 3 40 +
      DropCert.sumPow2 f 3 48 + DropCert.sumPow2 f 3 56 + DropCert.sumPow2 f 3 64 +
      DropCert.sumPow2 f 3 72 + DropCert.sumPow2 f 3 80 + DropCert.sumPow2 f 3 88 +
      DropCert.sumPow2 f 3 96 := by
  have hblk : ∀ s : ℕ, DropCert.sumPow2 f 3 s = ∑ k ∈ Finset.Ico s (s + 8), f k := fun s => by
    have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [← h8]; exact DropCert.sumPow2_eq_finset_sum f 3 s
  rw [hblk 0, hblk 8, hblk 16, hblk 24, hblk 32, hblk 40, hblk 48, hblk 56, hblk 64,
    hblk 72, hblk 80, hblk 88, hblk 96]
  have h0 : (0 : ℕ) + 8 = 8 := rfl
  have h1 : (8 : ℕ) + 8 = 16 := rfl
  have h2 : (16 : ℕ) + 8 = 24 := rfl
  have h3 : (24 : ℕ) + 8 = 32 := rfl
  have h4 : (32 : ℕ) + 8 = 40 := rfl
  have h5 : (40 : ℕ) + 8 = 48 := rfl
  have h6 : (48 : ℕ) + 8 = 56 := rfl
  have h7 : (56 : ℕ) + 8 = 64 := rfl
  have h8 : (64 : ℕ) + 8 = 72 := rfl
  have h9 : (72 : ℕ) + 8 = 80 := rfl
  have h10 : (80 : ℕ) + 8 = 88 := rfl
  have h11 : (88 : ℕ) + 8 = 96 := rfl
  have h12 : (96 : ℕ) + 8 = 104 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  rw [Finset.sum_Ico_consecutive f (by omega : 0 ≤ 8) (by omega : 8 ≤ 16),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 16) (by omega : 16 ≤ 24),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 24) (by omega : 24 ≤ 32),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 32) (by omega : 32 ≤ 40),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 40) (by omega : 40 ≤ 48),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 48) (by omega : 48 ≤ 56),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 56) (by omega : 56 ≤ 64),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 64) (by omega : 64 ≤ 72),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 72) (by omega : 72 ≤ 80),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 80) (by omega : 80 ≤ 88),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 88) (by omega : 88 ≤ 96),
    Finset.sum_Ico_consecutive f (by omega : 0 ≤ 96) (by omega : 96 ≤ 104),
    Nat.Ico_zero_eq_range]

private lemma sum_le_triple_cell_sum {α : Type*} [DecidableEq α] (N : ℕ) (S : Finset α)
    (f : α → ℝ) (cell : ℕ → ℕ → ℕ → Finset α)
    (hf : ∀ w, 0 ≤ f w)
    (hsub : ∀ ia ib ic, cell ia ib ic ⊆ S)
    (hcov : ∀ w ∈ S, ∃ ia < N, ∃ ib ≤ ia, ∃ ic ≤ ib, w ∈ cell ia ib ic) :
    ∑ w ∈ S, f w ≤
      ∑ ia ∈ Finset.range N, ∑ ib ∈ Finset.range (ia + 1), ∑ ic ∈ Finset.range (ib + 1),
        ∑ w ∈ cell ia ib ic, f w := by
  have hpt : ∀ w ∈ S,
      f w ≤ ∑ ia ∈ Finset.range N, ∑ ib ∈ Finset.range (ia + 1), ∑ ic ∈ Finset.range (ib + 1),
        if w ∈ cell ia ib ic then f w else 0 := by
    intro w hw
    rcases hcov w hw with ⟨ia, hia, ib, hib, ic, hic, hmem⟩
    have hnn : ∀ a b c, 0 ≤ (if w ∈ cell a b c then f w else 0) := fun a b c => by
      split_ifs
      · exact hf w
      · exact le_rfl
    calc f w = if w ∈ cell ia ib ic then f w else 0 := by rw [if_pos hmem]
      _ ≤ ∑ ic' ∈ Finset.range (ib + 1), if w ∈ cell ia ib ic' then f w else 0 :=
          Finset.single_le_sum (fun ic' _ => hnn ia ib ic') (Finset.mem_range.mpr (by omega))
      _ ≤ ∑ ib' ∈ Finset.range (ia + 1), ∑ ic' ∈ Finset.range (ib' + 1),
            if w ∈ cell ia ib' ic' then f w else 0 :=
          Finset.single_le_sum (fun ib' _ => Finset.sum_nonneg fun ic' _ => hnn ia ib' ic')
            (Finset.mem_range.mpr (by omega))
      _ ≤ ∑ ia' ∈ Finset.range N, ∑ ib' ∈ Finset.range (ia' + 1), ∑ ic' ∈ Finset.range (ib' + 1),
            if w ∈ cell ia' ib' ic' then f w else 0 :=
          Finset.single_le_sum (fun ia' _ => Finset.sum_nonneg fun ib' _ =>
            Finset.sum_nonneg fun ic' _ => hnn ia' ib' ic') (Finset.mem_range.mpr hia)
  calc ∑ w ∈ S, f w
      ≤ ∑ w ∈ S, ∑ ia ∈ Finset.range N, ∑ ib ∈ Finset.range (ia + 1),
          ∑ ic ∈ Finset.range (ib + 1), if w ∈ cell ia ib ic then f w else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ ia ∈ Finset.range N, ∑ ib ∈ Finset.range (ia + 1), ∑ ic ∈ Finset.range (ib + 1),
          ∑ w ∈ S, if w ∈ cell ia ib ic then f w else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ia _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ib _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ ia ∈ Finset.range N, ∑ ib ∈ Finset.range (ia + 1), ∑ ic ∈ Finset.range (ib + 1),
          ∑ w ∈ cell ia ib ic, f w := by
        refine Finset.sum_congr rfl fun ia _ => Finset.sum_congr rfl fun ib _ =>
          Finset.sum_congr rfl fun ic _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub ia ib ic h, h⟩⟩

set_option maxHeartbeats 800000 in
/-- Region 6 (`droppedD6`) bound matching `DropCert.totalU6Safe`. -/
theorem droppedD6_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η) :
    droppedD6 (maynardDecimalCutoffs X hX) ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((96700000 : ℝ) / (DropCert.V : ℝ)) +
      23 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hη : 0 < η := env.hη
  have hCX : C.X = X := rfl
  have hnn : ∀ w : ℕ × ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
    fun w => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
  have hreg6_info : ∀ w ∈ reg6 C,
      w.1.Prime ∧ w.2.1.Prime ∧ w.2.2.1.Prime ∧ w.2.2.2.Prime ∧
      natPowX X DropCert.GAP ≤ w.2.2.2 ∧
      w.2.2.2 < w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧ w.2.1 < w.1 ∧
      w.1 < natPowX X DropCert.TH1 ∧
      w.1 * w.2.1 < natPowX X DropCert.TH1 ∧
      w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X ∧
      noTypeII4 C w.1 w.2.1 w.2.2.1 w.2.2.2 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨⟨⟨p, q⟩, r⟩, s⟩, hmem, rfl⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hpqr, hs⟩
    rcases Finset.mem_sigma.mp hpqr with ⟨hpq, hr⟩
    rcases Finset.mem_filter.mp hpq with ⟨hpq_pair, _, hpq_lt⟩
    rcases mem_pairSet.mp hpq_pair with ⟨hp, hq⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_ico, hq_pr⟩
    rcases Finset.mem_filter.mp hr with ⟨hr_ico, hr_pr⟩
    rcases Finset.mem_filter.mp hs with ⟨hs_ico_f, hno4, hltX⟩
    rcases Finset.mem_filter.mp hs_ico_f with ⟨hs_ico, hs_pr⟩
    have hz1 : C.z₁ = natPowX X DropCert.GAP := maynardDecimalCutoffs_z1 X hX
    have hz2 : C.z₂ = natPowX X DropCert.TH1 := maynardDecimalCutoffs_z2 X hX
    rw [hz1] at hp_ico hq_ico hr_ico hs_ico
    rw [hz2] at hp_ico hpq_lt
    exact ⟨hp_pr, hq_pr, hr_pr, hs_pr, (Finset.mem_Ico.mp hs_ico).1,
      (Finset.mem_Ico.mp hs_ico).2, (Finset.mem_Ico.mp hr_ico).2, (Finset.mem_Ico.mp hq_ico).2,
      (Finset.mem_Ico.mp hp_ico).2, hpq_lt, hltX, hno4⟩
  let S_main := (reg6 C).filter (fun w => natPowX X DropCert.GAP < w.2.2.2 ∧ noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2)
  let S_seq := (reg6 C).filter (fun w => w.2.2.2 = natPowX X DropCert.GAP)
  let S_hit := (reg6 C).filter (fun w => ¬ noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2)
  have hsplit_top : droppedD6 C ≤
      (∑ w ∈ S_main, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
      (∑ w ∈ S_hit, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
    unfold droppedD6; rw [hCX]
    have hsub : reg6 C ⊆ (S_main ∪ S_seq) ∪ S_hit := by
      intro w hw
      have hi := hreg6_info w hw
      simp only [S_main, S_seq, S_hit, Finset.mem_union, Finset.mem_filter]
      by_cases hneh : noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2
      · by_cases hs : w.2.2.2 = natPowX X DropCert.GAP
        · exact Or.inl (Or.inr ⟨hw, hs⟩)
        · exact Or.inl (Or.inl ⟨hw, by omega, hneh⟩)
      · exact Or.inr ⟨hw, hneh⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w) ?_
    have hun1 := Finset.sum_union_inter (s₁ := S_main ∪ S_seq) (s₂ := S_hit)
      (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
    have hun2 := Finset.sum_union_inter (s₁ := S_main) (s₂ := S_seq)
      (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
    have hi1 : 0 ≤ ∑ w ∈ (S_main ∪ S_seq) ∩ S_hit, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
      Finset.sum_nonneg fun w _ => hnn w
    have hi2 : 0 ≤ ∑ w ∈ S_main ∩ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
      Finset.sum_nonneg fun w _ => hnn w
    linarith
  have htail_seq : ∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    have hbij : ∑ w ∈ S_seq, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 =
        ∑ y ∈ S_seq.image (fun w => (w.1, w.2.1, w.2.2.1)),
          siftSum oneWeight X (y.1 * y.2.1 * y.2.2 * natPowX X DropCert.GAP) (natPowX X DropCert.GAP) := by
      symm; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      · intro a ha b hb hab
        rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl⟩
        have ha4 := (Finset.mem_filter.mp ha).2; have hb4 := (Finset.mem_filter.mp hb).2
        dsimp only at ha4 hb4; rw [ha4, hb4]
    rw [hbij]
    refine tail_3var_point_le env (le_refl _) ?_ (fun _ => natPowX X DropCert.GAP)
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hi := hreg6_info w (Finset.mem_filter.mp hw).1
    have hltX := hi.2.2.2.2.2.2.2.2.2.2.1
    have hpX : w.1 ≤ X := le_trans (Nat.le_mul_of_pos_right w.1
      (Nat.mul_pos (Nat.mul_pos hi.2.1.one_le hi.2.2.1.one_le) (Nat.mul_pos hi.2.2.2.1.one_le hi.2.2.2.1.one_le)))
      (by linarith [show w.1 * (w.2.1 * w.2.2.1 * (w.2.2.2 * w.2.2.2)) =
        w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 by ring])
    have hqX : w.2.1 ≤ X := le_trans (le_of_lt hi.2.2.2.2.2.2.2.1) hpX
    have hrX : w.2.2.1 ≤ X := le_trans (le_of_lt hi.2.2.2.2.2.2.1) hqX
    exact ⟨hi.1.one_le, hpX, hi.2.1.one_le, hqX, hi.2.2.1.one_le, hrX⟩
  have htail_hit : ∑ w ∈ S_hit, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      22 * (η * (X : ℝ) / Real.log (X : ℝ)) :=
    sum_not_noExactHit4_le hX env fun w hw => by
      have hi := hreg6_info w hw
      have hltX := hi.2.2.2.2.2.2.2.2.2.2.1
      have hpX : w.1 ≤ X := le_trans (Nat.le_mul_of_pos_right w.1
        (Nat.mul_pos (Nat.mul_pos hi.2.1.one_le hi.2.2.1.one_le) (Nat.mul_pos hi.2.2.2.1.one_le hi.2.2.2.1.one_le)))
        (by linarith [show w.1 * (w.2.1 * w.2.2.1 * (w.2.2.2 * w.2.2.2)) =
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 by ring])
      have hqX : w.2.1 ≤ X := le_trans (le_of_lt hi.2.2.2.2.2.2.2.1) hpX
      have hrX : w.2.2.1 ≤ X := le_trans (le_of_lt hi.2.2.2.2.2.2.1) hqX
      have hsX : w.2.2.2 ≤ X := le_trans (le_of_lt hi.2.2.2.2.2.1) hrX
      exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hpX, hqX, hrX, hsX⟩
  -- Every `w ∈ S_main` has `p, q, r ∈ primeIoc (natPowX X (u6Pt 0)) (natPowX X (u6Pt 104))`
  have hmain_pqr : ∀ w ∈ S_main,
      w.1 ∈ primeIoc (natPowX X (DropCert.u6Pt 0)) (natPowX X (DropCert.u6Pt 104)) ∧
      w.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt 0)) (natPowX X (DropCert.u6Pt 104)) ∧
      w.2.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt 0)) (natPowX X (DropCert.u6Pt 104)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw6, hs_gt, _⟩
    have hi := hreg6_info w hw6
    have hp_le : w.1 ≤ natPowX X (DropCert.TH1 - DropCert.GAP) := by
      have hq_gt : natPowX X DropCert.GAP < w.2.1 := lt_trans hs_gt (lt_trans hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1)
      exact le_natPowX_sub_of_mul_lt_natPowX hX1 (by unfold DropCert.GAP DropCert.TH1; omega) hq_gt
        (by rw [mul_comm]; exact hi.2.2.2.2.2.2.2.2.2.1)
    rw [u6Pt_zero, show (104 : ℕ) = DropCert.u6M from rfl, u6Pt_end]
    refine ⟨mem_primeIoc.mpr ⟨lt_trans hs_gt (lt_trans hi.2.2.2.2.2.1 (lt_trans hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1)),
      hp_le, hi.1⟩,
      mem_primeIoc.mpr ⟨lt_trans hs_gt (lt_trans hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1),
      le_trans hi.2.2.2.2.2.2.2.1.le hp_le, hi.2.1⟩,
      mem_primeIoc.mpr ⟨lt_trans hs_gt hi.2.2.2.2.2.1,
      le_trans hi.2.2.2.2.2.2.1.le (le_trans hi.2.2.2.2.2.2.2.1.le hp_le), hi.2.2.1⟩⟩
  -- For any `x ∈ primeIoc (natPowX X (u6Pt 0)) (natPowX X (u6Pt 104))`, there is a unique index `i < 104`
  have hcover_idx : ∀ x, x ∈ primeIoc (natPowX X (DropCert.u6Pt 0)) (natPowX X (DropCert.u6Pt 104)) →
      ∃ i < 104, x ∈ primeIoc (natPowX X (DropCert.u6Pt i)) (natPowX X (DropCert.u6Pt (i + 1))) := by
    intro x hx
    rcases mem_primeIoc.mp hx with ⟨hlo, hhi, hpr⟩
    have haux : ∀ n : ℕ, natPowX X (DropCert.u6Pt 0) < x → x ≤ natPowX X (DropCert.u6Pt n) →
        ∃ i < n, natPowX X (DropCert.u6Pt i) < x ∧ x ≤ natPowX X (DropCert.u6Pt (i + 1)) := by
      intro n
      induction n with
      | zero => intro h1 h2; omega
      | succ m ih =>
        intro h1 h2
        by_cases hm : x ≤ natPowX X (DropCert.u6Pt m)
        · rcases ih h1 hm with ⟨i, hi, h1', h2'⟩
          exact ⟨i, by omega, h1', h2'⟩
        · exact ⟨m, Nat.lt_succ_self m, by omega, h2⟩
    rcases haux 104 hlo hhi with ⟨i, hi, h1, h2⟩
    exact ⟨i, hi, mem_primeIoc.mpr ⟨h1, h2, hpr⟩⟩
  -- Partition `S_main` into cells `(ia, ib, ic)` with `ic ≤ ib ≤ ia < 104`
  let cellSet : ℕ → ℕ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun ia ib ic =>
    S_main.filter (fun w =>
      w.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ia)) (natPowX X (DropCert.u6Pt (ia + 1))) ∧
      w.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ib)) (natPowX X (DropCert.u6Pt (ib + 1))) ∧
      w.2.2.1 ∈ primeIoc (natPowX X (DropCert.u6Pt ic)) (natPowX X (DropCert.u6Pt (ic + 1))))
  have hpart_main : ∑ w ∈ S_main, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      ∑ ia ∈ Finset.range 104, ∑ ib ∈ Finset.range (ia + 1), ∑ ic ∈ Finset.range (ib + 1),
        ∑ w ∈ cellSet ia ib ic, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 := by
    refine sum_le_triple_cell_sum 104 S_main
      (fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
      cellSet hnn (fun ia ib ic => Finset.filter_subset _ _) (fun w hw => ?_)
    have hpqr := hmain_pqr w hw
    have hi := hreg6_info w (Finset.mem_filter.mp hw).1
    rcases hcover_idx w.1 hpqr.1 with ⟨ia, hia, hpa⟩
    rcases hcover_idx w.2.1 hpqr.2.1 with ⟨ib, hib, hqb⟩
    rcases hcover_idx w.2.2.1 hpqr.2.2 with ⟨ic, hic, hrc⟩
    have hib_le : ib ≤ ia := by
      by_contra hgt
      have h1 : DropCert.u6Pt (ia + 1) ≤ DropCert.u6Pt ib := u6Pt_mono (by omega)
      have h2 := natPowX_mono hX1 h1
      have h3 := (mem_primeIoc.mp hpa).2.1
      have h4 := (mem_primeIoc.mp hqb).1
      have h5 := hi.2.2.2.2.2.2.2.1
      omega
    have hic_le : ic ≤ ib := by
      by_contra hgt
      have h1 : DropCert.u6Pt (ib + 1) ≤ DropCert.u6Pt ic := u6Pt_mono (by omega)
      have h2 := natPowX_mono hX1 h1
      have h3 := (mem_primeIoc.mp hqb).2.1
      have h4 := (mem_primeIoc.mp hrc).1
      have h5 := hi.2.2.2.2.2.2.1
      omega
    exact ⟨ia, hia, ib, hib_le, ic, hic_le, Finset.mem_filter.mpr ⟨hw, hpa, hqb, hrc⟩⟩
  -- Bound each cell `(ia, ib, ic)` by `cellU6Safe`
  have hcell_bd : ∀ ia ∈ Finset.range 104,
      ∑ ib ∈ Finset.range (ia + 1), ∑ ic ∈ Finset.range (ib + 1),
        ∑ w ∈ cellSet ia ib ic, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.cellU6Safe ia : ℝ) / (DropCert.V : ℝ)) := by
    intro ia hia_mem
    have hia : ia < 104 := Finset.mem_range.mp hia_mem
    let a0 := DropCert.u6Pt ia
    let a1 := DropCert.u6Pt (ia + 1)
    let la := DropCert.logUbN a0 a1
    have hsumNat_eq : ∀ (f : ℕ → ℕ) (n : ℕ), DropCert.sumNat f n = ∑ k ∈ Finset.range n, f k := by
      intro f n; induction n with
      | zero => simp [DropCert.sumNat]
      | succ m ih => rw [DropCert.sumNat, Finset.sum_range_succ, ih]
    unfold DropCert.cellU6Safe
    dsimp only
    rw [hsumNat_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun ib hib_mem => ?_
    have hib : ib ≤ ia := Nat.lt_succ_iff.mp (Finset.mem_range.mp hib_mem)
    let b0 := DropCert.u6Pt ib
    let b1 := DropCert.u6Pt (ib + 1)
    by_cases hab_lt : a0 + b0 < DropCert.TH1
    · rw [if_pos hab_lt]
      let lab := DropCert.mulV la (DropCert.logUbN b0 b1)
      rw [hsumNat_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun ic hic_mem => ?_
      have hic : ic ≤ ib := Nat.lt_succ_iff.mp (Finset.mem_range.mp hic_mem)
      let c0 := DropCert.u6Pt ic
      let c1 := DropCert.u6Pt (ic + 1)
      have hScell_info : ∀ w ∈ cellSet ia ib ic,
          w.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) ∧
          w.2.1 ∈ primeIoc (natPowX X b0) (natPowX X b1) ∧
          w.2.2.1 ∈ primeIoc (natPowX X c0) (natPowX X c1) ∧
          w.2.2.2.Prime ∧ w.2.2.2 < w.2.2.1 ∧ w.2.2.1 < w.2.1 ∧ w.2.1 < w.1 ∧
          w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 < X ∧
          noTypeII4 C w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
          noExactHit4 C w.1 w.2.1 w.2.2.1 w.2.2.2 := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwm, hpa, hqb, hrc⟩
        rcases Finset.mem_filter.mp hwm with ⟨hw6, _, hneh⟩
        have hi := hreg6_info w hw6
        exact ⟨hpa, hqb, hrc, hi.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
          hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2, hneh⟩
      by_cases hbox : (DropCert.inT2Box (a0 + c0) (a1 + c1) || DropCert.inT2Box (b0 + c0) (b1 + c1) ||
          DropCert.inT2Box (a0 + b0 + c0) (a1 + b1 + c1)) = true
      · rw [if_pos hbox, Nat.cast_zero, zero_div, mul_zero]
        have hemp : cellSet ia ib ic = ∅ := by
          ext w; simp only [Finset.notMem_empty, iff_false]
          intro hw
          have hi := hScell_info w hw
          have hpb := mem_primeIoc_natPowX_bounds hi.1
          have hqb := mem_primeIoc_natPowX_bounds hi.2.1
          have hrb := mem_primeIoc_natPowX_bounds hi.2.2.1
          have hno4 := hi.2.2.2.2.2.2.2.2.1
          simp only [Bool.or_eq_true] at hbox
          have ha1_le : a1 ≤ DropCert.TH1 - DropCert.GAP := u6Pt_le_TH1_sub_GAP (by omega)
          have hb1_le : b1 ≤ DropCert.TH1 - DropCert.GAP := u6Pt_le_TH1_sub_GAP (by omega)
          have hc1_le : c1 ≤ DropCert.TH1 - DropCert.GAP := u6Pt_le_TH1_sub_GAP (by omega)
          rcases hbox with (hac | hbc) | habc
          · have hpr0 : (X : ℝ) ^ (((a0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.1 * w.2.2.1 : ℕ) : ℝ) := by
              have hm := mul_lt_mul'' hpb.1 hrb.1 (by positivity) (by positivity)
              rw [← Real.rpow_add hX_pos] at hm
              have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                  ((a0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
              rw [heq] at hm; exact_mod_cast hm
            have hpr1 : ((w.1 * w.2.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
              have hm := mul_le_mul hpb.2 hrb.2 (by positivity) (by positivity)
              rw [← Real.rpow_add hX_pos] at hm
              have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
                  ((a1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
              rw [heq] at hm; exact_mod_cast hm
            exact hno4.2.1 (inT2Box_elim hX env (by unfold DropCert.TH1 DropCert.GAP DropCert.C at *; omega) hac hpr0 hpr1)
          · have hqr0 : (X : ℝ) ^ (((b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.2.1 * w.2.2.1 : ℕ) : ℝ) := by
              have hm := mul_lt_mul'' hqb.1 hrb.1 (by positivity) (by positivity)
              rw [← Real.rpow_add hX_pos] at hm
              have heq : (b0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                  ((b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
              rw [heq] at hm; exact_mod_cast hm
            have hqr1 : ((w.2.1 * w.2.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
              have hm := mul_le_mul hqb.2 hrb.2 (by positivity) (by positivity)
              rw [← Real.rpow_add hX_pos] at hm
              have heq : (b1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
                  ((b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
              rw [heq] at hm; exact_mod_cast hm
            exact hno4.2.2.2.1 (inT2Box_elim hX env (by unfold DropCert.TH1 DropCert.GAP DropCert.C at *; omega) hbc hqr0 hqr1)
          · have hpqr0 : (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) := by
              have hm := mul_lt_mul'' (mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity)) hrb.1 (by positivity) (by positivity)
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
              have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                  ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
              rw [heq] at hm; exact_mod_cast hm
            have hpqr1 : ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
              have hm := mul_le_mul (mul_le_mul hpb.2 hqb.2 (by positivity) (by positivity)) hrb.2 (by positivity) (by positivity)
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
              have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
                  ((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
              rw [heq] at hm; exact_mod_cast hm
            exact hno4.2.2.2.2.2.2.1 (inT2Box_elim hX env (by unfold DropCert.TH1 DropCert.GAP DropCert.C at *; omega) habc hpqr0 hpqr1)
        rw [hemp, Finset.sum_empty]
      · rw [if_neg hbox]
        let dlo := DropCert.GAP
        let dhi := min c1 ((DropCert.C - a0 - b0 - c0 + 1) / 2)
        have hcell_s_bds : ∀ w ∈ cellSet ia ib ic, natPowX X dlo < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X dhi := by
          intro w hw
          have hi := hScell_info w hw
          have hwm := (Finset.mem_filter.mp hw).1
          have hs_lo : natPowX X dlo < w.2.2.2 := (Finset.mem_filter.mp hwm).2.1
          have hs_c1 : w.2.2.2 ≤ natPowX X c1 := le_trans hi.2.2.2.2.1.le (mem_primeIoc.mp hi.2.2.1).2.1
          have hs_half : w.2.2.2 ≤ natPowX X ((DropCert.C - a0 - b0 - c0 + 1) / 2) := by
            by_contra hgt
            have hpb := mem_primeIoc_natPowX_bounds hi.1
            have hqb := mem_primeIoc_natPowX_bounds hi.2.1
            have hrb := mem_primeIoc_natPowX_bounds hi.2.2.1
            have hpqr0 : (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) := by
              have hm := mul_lt_mul'' (mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity)) hrb.1 (by positivity) (by positivity)
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
              have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                  ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
              rw [heq] at hm; exact_mod_cast hm
            have hs_gt : (X : ℝ) ^ ((((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) < (w.2.2.2 : ℝ) :=
              rpow_lt_of_natPowX_lt (by omega)
            have hm := mul_lt_mul'' (mul_lt_mul'' hpqr0 hs_gt (by positivity) (by positivity)) hs_gt (by positivity) (by positivity)
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
            have hexp : (1 : ℝ) ≤ ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) := by
              have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
              rw [← add_div, ← add_div, one_le_div hC_pos]
              have hnat : DropCert.C ≤ (a0 + b0 + c0) + (DropCert.C - a0 - b0 - c0 + 1) / 2 +
                  (DropCert.C - a0 - b0 - c0 + 1) / 2 := by omega
              have hr' : (DropCert.C : ℝ) ≤ (((a0 + b0 + c0) + (DropCert.C - a0 - b0 - c0 + 1) / 2 +
                  (DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
              simp only [Nat.cast_add] at hr' ⊢; linarith
            have hX_le : (X : ℝ) ≤ (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                (((DropCert.C - a0 - b0 - c0 + 1) / 2 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
              conv_lhs => rw [← Real.rpow_one (X : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp
            have hlt_r : ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) * (w.2.2.2 : ℝ) * (w.2.2.2 : ℝ) < (X : ℝ) := by
              have h1 : ((w.1 * w.2.1 * w.2.2.1 * w.2.2.2 * w.2.2.2 : ℕ) : ℝ) < (X : ℝ) :=
                Nat.cast_lt.mpr hi.2.2.2.2.2.2.2.1
              push_cast at h1 ⊢; exact h1
            exact (lt_irrefl (X : ℝ)) (lt_of_le_of_lt hX_le (lt_trans hm hlt_r))
          refine ⟨hs_lo, ?_⟩
          dsimp only [dhi]
          by_cases hm : c1 ≤ (DropCert.C - a0 - b0 - c0 + 1) / 2
          · rw [Nat.min_eq_left hm]; exact hs_c1
          · rw [Nat.min_eq_right (by omega)]; exact hs_half
        by_cases hd_lt : dlo < dhi
        · rw [if_pos hd_lt]
          have hfilt_id : cellSet ia ib ic =
              (cellSet ia ib ic).filter (fun w => natPowX X dlo < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X dhi) := by
            ext w; simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨h, hcell_s_bds w h⟩, fun h => h.1⟩
          rw [hfilt_id]
          let e0 := DropCert.TH1 - (a0 + b0 + c0)
          let e1 := DropCert.TH2 - (a1 + b1 + c1)
          by_cases he : e0 < e1
          · rw [if_pos he]
            let A1 := (cellSet ia ib ic).filter (fun w => natPowX X dlo < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X (min dhi e0))
            let A2 := (cellSet ia ib ic).filter (fun w => natPowX X (max dlo e1) < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X dhi)
            have hsub : (cellSet ia ib ic).filter (fun w => natPowX X dlo < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X dhi) ⊆ A1 ∪ A2 := by
              intro w hw
              rcases Finset.mem_filter.mp hw with ⟨hwS, h1, h2⟩
              have hi := hScell_info w hwS
              have hpb := mem_primeIoc_natPowX_bounds hi.1
              have hqb := mem_primeIoc_natPowX_bounds hi.2.1
              have hrb := mem_primeIoc_natPowX_bounds hi.2.2.1
              have hpqr0 : (X : ℝ) ^ (((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) := by
                have hm := mul_lt_mul'' (mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity)) hrb.1 (by positivity) (by positivity)
                rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
                have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) + (c0 : ℝ) / (DropCert.C : ℝ) =
                    ((a0 + b0 + c0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                rw [heq] at hm; exact_mod_cast hm
              have hpqr1 : ((w.1 * w.2.1 * w.2.2.1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
                have hm := mul_le_mul (mul_le_mul hpb.2 hqb.2 (by positivity) (by positivity)) hrb.2 (by positivity) (by positivity)
                rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
                have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) + (c1 : ℝ) / (DropCert.C : ℝ) =
                    ((a1 + b1 + c1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                rw [heq] at hm; exact_mod_cast hm
              have hno4 := hi.2.2.2.2.2.2.2.2.1
              have hneh := hi.2.2.2.2.2.2.2.2.2
              have hnot := not_mem_exclPair_of_not_inTypeII hX hpqr0.le hpqr1
                hno4.2.2.2.2.2.2.2.2.2.2 hneh.2.2.2.2.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                (e0, e1) (by unfold DropCert.exclPair; simp [e0, e1]) he
              rw [Finset.mem_union]
              by_cases hle : w.2.2.2 ≤ natPowX X e0
              · left; refine Finset.mem_filter.mpr ⟨hwS, h1, ?_⟩
                by_cases hm : dhi ≤ e0
                · rw [Nat.min_eq_left hm]; exact h2
                · rw [Nat.min_eq_right (by omega)]; exact hle
              · right
                have hgt : natPowX X e1 < w.2.2.2 := by
                  by_contra hle2; exact hnot ⟨Nat.lt_of_not_ge hle, Nat.le_of_not_lt hle2⟩
                refine Finset.mem_filter.mpr ⟨hwS, ?_, h2⟩
                by_cases hm : dlo ≤ e1
                · rw [Nat.max_eq_right hm]; exact hgt
                · rw [Nat.max_eq_left (by omega)]; exact h1
            have hsp : ∑ w ∈ (cellSet ia ib ic).filter (fun w => natPowX X dlo < w.2.2.2 ∧ w.2.2.2 ≤ natPowX X dhi),
                  siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
                (∑ w ∈ A1, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) +
                (∑ w ∈ A2, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2) := by
              refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn w) ?_
              have hun := Finset.sum_union_inter (s₁ := A1) (s₂ := A2)
                (f := fun w => siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2)
              have hinter : 0 ≤ ∑ w ∈ A1 ∩ A2, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 :=
                Finset.sum_nonneg fun w _ => hnn w
              linarith only [hun, hinter]
            have hb1 := u6_split2_bound (q0 := dlo) (q1 := min dhi e0) hX env hic hib hia
              (le_refl _) (le_trans (min_le_left dhi e0) (min_le_left _ _))
              (cellSet ia ib ic) hScell_info
            have hb2 := u6_split2_bound (q0 := max dlo e1) (q1 := dhi) hX env hic hib hia
              (le_max_left dlo e1) (min_le_left _ _)
              (cellSet ia ib ic) hScell_info
            have hadd := add_le_add hb1 hb2
            have hrew : ∀ u v : ℕ,
                (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((u : ℝ) / (DropCert.V : ℝ)) +
                (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((v : ℝ) / (DropCert.V : ℝ)) =
                (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (((u + v : ℕ) : ℝ) / (DropCert.V : ℝ)) := by
              intro u v; push_cast; ring
            rw [hrew] at hadd
            exact le_trans hsp hadd
          · rw [if_neg he]
            exact u6_split2_bound (q0 := dlo) (q1 := dhi) hX env hic hib hia
              (le_refl _) (min_le_left _ _) (cellSet ia ib ic) hScell_info
        · rw [if_neg hd_lt, Nat.cast_zero, zero_div, mul_zero]
          have hemp : cellSet ia ib ic = ∅ := by
            ext w; simp only [Finset.notMem_empty, iff_false]
            intro hw
            have hb := hcell_s_bds w hw
            have := natPowX_mono hX1 (by omega : dhi ≤ dlo); omega
          rw [hemp, Finset.sum_empty]
    · rw [if_neg hab_lt, Nat.cast_zero, zero_div, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun ic _ => ?_)
      have hemp : cellSet ia ib ic = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw
        rcases Finset.mem_filter.mp hw with ⟨hwm, hpa, hqb, _⟩
        have hi := hreg6_info w (Finset.mem_filter.mp hwm).1
        have hpb := mem_primeIoc_natPowX_bounds hpa
        have hqb' := mem_primeIoc_natPowX_bounds hqb
        have hm := mul_lt_mul'' hpb.1 hqb'.1 (by positivity) (by positivity)
        rw [← Real.rpow_add hX_pos] at hm
        have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
        have hexp : (DropCert.TH1 : ℝ) / (DropCert.C : ℝ) ≤ (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) := by
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hC_pos.le
          have hnat : DropCert.TH1 ≤ a0 + b0 := by omega
          have hr' : (DropCert.TH1 : ℝ) ≤ ((a0 + b0 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          push_cast at hr'; exact hr'
        have hr1 : (natPowX X DropCert.TH1 : ℝ) ≤ (X : ℝ) ^ ((DropCert.TH1 : ℝ) / (DropCert.C : ℝ)) :=
          natPowX_le_rpow X DropCert.TH1
        have hr2 : (X : ℝ) ^ ((DropCert.TH1 : ℝ) / (DropCert.C : ℝ)) ≤
            (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp
        have hlt_r : (w.1 : ℝ) * (w.2.1 : ℝ) < (natPowX X DropCert.TH1 : ℝ) := by
          have h1 : ((w.1 * w.2.1 : ℕ) : ℝ) < (natPowX X DropCert.TH1 : ℝ) :=
            Nat.cast_lt.mpr hi.2.2.2.2.2.2.2.2.2.1
          push_cast at h1; exact h1
        exact (lt_irrefl (natPowX X DropCert.TH1 : ℝ)) (lt_of_le_of_lt (le_trans hr1 hr2) (lt_trans hm hlt_r))
      rw [hemp, Finset.sum_empty]
  have hsum_cells := Finset.sum_le_sum hcell_bd
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum] at hsum_cells
  have htot_le : ∑ ia ∈ Finset.range 104, DropCert.cellU6Safe ia ≤ 96700000 := by
    rw [sum_range_104_eq_sumPow2_13 DropCert.cellU6Safe]
    have h0 := DropCert.cert_U6S_0; have h1 := DropCert.cert_U6S_1
    have h2 := DropCert.cert_U6S_2; have h3 := DropCert.cert_U6S_3
    have h4 := DropCert.cert_U6S_4; have h5 := DropCert.cert_U6S_5
    have h6 := DropCert.cert_U6S_6; have h7 := DropCert.cert_U6S_7
    have h8a := DropCert.cert_U6S_8a; have h8b := DropCert.cert_U6S_8b
    have h9a := DropCert.cert_U6S_9a; have h9b := DropCert.cert_U6S_9b
    have h10a := DropCert.cert_U6S_10a; have h10b := DropCert.cert_U6S_10b
    have h11a := DropCert.cert_U6S_11a; have h11b := DropCert.cert_U6S_11b
    have h12 := DropCert.cert_U6S_12
    have s8 : DropCert.sumPow2 DropCert.cellU6Safe 3 64 =
        DropCert.sumPow2 DropCert.cellU6Safe 2 64 + DropCert.sumPow2 DropCert.cellU6Safe 2 68 := by
      rw [DropCert.sumPow2]; congr 2
    have s9 : DropCert.sumPow2 DropCert.cellU6Safe 3 72 =
        DropCert.sumPow2 DropCert.cellU6Safe 2 72 + DropCert.sumPow2 DropCert.cellU6Safe 2 76 := by
      rw [DropCert.sumPow2]; congr 2
    have s10 : DropCert.sumPow2 DropCert.cellU6Safe 3 80 =
        DropCert.sumPow2 DropCert.cellU6Safe 2 80 + DropCert.sumPow2 DropCert.cellU6Safe 2 84 := by
      rw [DropCert.sumPow2]; congr 2
    have s11 : DropCert.sumPow2 DropCert.cellU6Safe 3 88 =
        DropCert.sumPow2 DropCert.cellU6Safe 2 88 + DropCert.sumPow2 DropCert.cellU6Safe 2 92 := by
      rw [DropCert.sumPow2]; congr 2
    omega
  have htot_real : ((∑ ia ∈ Finset.range 104, DropCert.cellU6Safe ia : ℕ) : ℝ) / (DropCert.V : ℝ) ≤
      (96700000 : ℝ) / (DropCert.V : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hV_pos.le
    exact_mod_cast htot_le
  have hsum_cells' : ∑ ia ∈ Finset.range 104, ∑ ib ∈ Finset.range (ia + 1), ∑ ic ∈ Finset.range (ib + 1),
        ∑ w ∈ cellSet ia ib ic, siftSum oneWeight X (w.1 * w.2.1 * w.2.2.1 * w.2.2.2) w.2.2.2 ≤
      (1 + η) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((96700000 : ℝ) / (DropCert.V : ℝ)) :=
    le_trans hsum_cells (mul_le_mul_of_nonneg_left htot_real (by positivity))
  linarith only [hsplit_top, hpart_main, hsum_cells', htail_hit, htail_seq]

/-- Eventual global dropped-mass bound:
`harmanDroppedModelSum (maynardDecimalCutoffs X hX) ≤ (999 / 1000) * X / log X`
for all sufficiently large `X`. -/
theorem eventually_harmanDroppedModelSum_le :
    ∀ᶠ X : ℕ in atTop, ∃ hX : 2 ^ 40 ≤ X,
      harmanDroppedModelSum (maynardDecimalCutoffs X hX) ≤
        (999 / 1000 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
  have henv := eventually_dropEnv (η := (1 : ℝ) / 1000000000) (by norm_num) (by norm_num)
  have hbig : ∀ᶠ X : ℕ in atTop, 2 ^ 40 ≤ X := Filter.eventually_ge_atTop (2 ^ 40)
  filter_upwards [henv, hbig] with X env hX
  refine ⟨hX, ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have h1 := droppedD1_le hX env
  have h2 := droppedD2_le hX env
  have h34 := droppedD34_le hX env
  have h5 := droppedD5_le hX env
  have h6 := droppedD6_le hX env
  have h7 := droppedD7_le hX env
  have h8 := droppedD8_le hX env
  have h9 := droppedD9_le hX env
  have hpow3 : ((1 : ℝ) + 1 / 1000000000) ^ 3 ≤ ((1 : ℝ) + 1 / 1000000000) ^ 5 := by norm_num
  have hpow4 : ((1 : ℝ) + 1 / 1000000000) ^ 4 ≤ ((1 : ℝ) + 1 / 1000000000) ^ 5 := by norm_num
  have hscale_pos : 0 ≤ (X : ℝ) / Real.log (X : ℝ) := by positivity
  have hup3 : ∀ u : ℕ,
      ((1 : ℝ) + 1 / 1000000000) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) * ((u : ℝ) / (DropCert.V : ℝ)) ≤
      ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((u : ℝ) / (DropCert.V : ℝ)) :=
    fun u => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow3 hscale_pos) (by positivity)
  have hup4 : ∀ u : ℕ,
      ((1 : ℝ) + 1 / 1000000000) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) * ((u : ℝ) / (DropCert.V : ℝ)) ≤
      ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((u : ℝ) / (DropCert.V : ℝ)) :=
    fun u => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow4 hscale_pos) (by positivity)
  have htot_nat : DropCert.totalU1 + DropCert.totalU2 + DropCert.totalU7 + DropCert.totalU8 +
      DropCert.totalU34 + DropCert.totalU5 + DropCert.totalU9 + 96700000 ≤ 996961000 := by
    have h1 := DropCert.cert_U1; have h2 := DropCert.cert_U2
    have h7 := DropCert.cert_U7; have h8 := DropCert.cert_U8
    have h34 := DropCert.cert_U34; have h5 := DropCert.cert_U5
    have h9 := DropCert.cert_U9
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h7) h8) h34) h5) h9) _) (by norm_num)
  have htot_real : ((DropCert.totalU1 : ℝ) + (DropCert.totalU2 : ℝ) + (DropCert.totalU7 : ℝ) +
      (DropCert.totalU8 : ℝ) + (DropCert.totalU34 : ℝ) + (DropCert.totalU5 : ℝ) +
      (DropCert.totalU9 : ℝ) + (96700000 : ℝ)) / (DropCert.V : ℝ) ≤
      (996961000 : ℝ) / 1000000000 := by
    have hVeq : (DropCert.V : ℝ) = 1000000000 := by unfold DropCert.V; norm_num
    rw [hVeq]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hr : ((DropCert.totalU1 + DropCert.totalU2 + DropCert.totalU7 + DropCert.totalU8 +
        DropCert.totalU34 + DropCert.totalU5 + DropCert.totalU9 + 96700000 : ℕ) : ℝ) ≤
        ((996961000 : ℕ) : ℝ) := Nat.cast_le.mpr htot_nat
    simp only [Nat.cast_add] at hr
    simpa only [Nat.cast_ofNat] using hr
  have hcomb : harmanDroppedModelSum (maynardDecimalCutoffs X hX) ≤
      (((1 : ℝ) + 1 / 1000000000) ^ 5 * ((996961000 : ℝ) / 1000000000) +
        1457 * ((1 : ℝ) / 1000000000)) * ((X : ℝ) / Real.log (X : ℝ)) := by
    unfold harmanDroppedModelSum
    have hsum1 : droppedD1 (maynardDecimalCutoffs X hX) + droppedD2 (maynardDecimalCutoffs X hX) +
        droppedD34 (maynardDecimalCutoffs X hX) + droppedD5 (maynardDecimalCutoffs X hX) +
        droppedD6 (maynardDecimalCutoffs X hX) + droppedD7 (maynardDecimalCutoffs X hX) +
        droppedD8 (maynardDecimalCutoffs X hX) + droppedD9 (maynardDecimalCutoffs X hX) ≤
        ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
          (((DropCert.totalU1 : ℝ) + (DropCert.totalU2 : ℝ) + (DropCert.totalU7 : ℝ) +
            (DropCert.totalU8 : ℝ) + (DropCert.totalU34 : ℝ) + (DropCert.totalU5 : ℝ) +
            (DropCert.totalU9 : ℝ) + (96700000 : ℝ)) / (DropCert.V : ℝ)) +
        1457 * ((1 : ℝ) / 1000000000 * (X : ℝ) / Real.log (X : ℝ)) := by
      have h1' := le_trans h1 (add_le_add (hup3 DropCert.totalU1) le_rfl)
      have h2' := le_trans h2 (add_le_add (hup3 DropCert.totalU2) le_rfl)
      have h7' := le_trans h7 (add_le_add (hup3 DropCert.totalU7) le_rfl)
      have h8' := le_trans h8 (add_le_add (hup3 DropCert.totalU8) le_rfl)
      have h34' := le_trans h34 (add_le_add (hup4 DropCert.totalU34) le_rfl)
      generalize (DropCert.totalU1 : ℝ) = u1 at h1' ⊢
      generalize (DropCert.totalU2 : ℝ) = u2 at h2' ⊢
      generalize (DropCert.totalU7 : ℝ) = u7 at h7' ⊢
      generalize (DropCert.totalU8 : ℝ) = u8 at h8' ⊢
      generalize (DropCert.totalU34 : ℝ) = u34 at h34' ⊢
      generalize (DropCert.totalU5 : ℝ) = u5 at h5 ⊢
      generalize (DropCert.totalU9 : ℝ) = u9 at h9 ⊢
      have hdist : ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
            ((u1 + u2 + u7 + u8 + u34 + u5 + u9 + (96700000 : ℝ)) / (DropCert.V : ℝ)) =
          ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (u1 / (DropCert.V : ℝ)) +
          ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (u2 / (DropCert.V : ℝ)) +
          ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (u7 / (DropCert.V : ℝ)) +
          ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (u8 / (DropCert.V : ℝ)) +
          ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (u34 / (DropCert.V : ℝ)) +
          ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (u5 / (DropCert.V : ℝ)) +
          ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * (u9 / (DropCert.V : ℝ)) +
          ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) * ((96700000 : ℝ) / (DropCert.V : ℝ)) := by ring
      rw [hdist]
      linarith only [h1', h2', h34', h5, h6, h7', h8', h9]
    have hsum2 := mul_le_mul_of_nonneg_left htot_real
      (by positivity : 0 ≤ ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)))
    have hrew : ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((X : ℝ) / Real.log (X : ℝ)) *
          ((996961000 : ℝ) / 1000000000) +
        1457 * ((1 : ℝ) / 1000000000 * (X : ℝ) / Real.log (X : ℝ)) =
      (((1 : ℝ) + 1 / 1000000000) ^ 5 * ((996961000 : ℝ) / 1000000000) +
        1457 * ((1 : ℝ) / 1000000000)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    exact (le_trans hsum1 (add_le_add hsum2 le_rfl)).trans_eq hrew
  have hconst : ((1 : ℝ) + 1 / 1000000000) ^ 5 * ((996961000 : ℝ) / 1000000000) +
      1457 * ((1 : ℝ) / 1000000000) ≤ 999 / 1000 := by norm_num
  exact le_trans hcomb (mul_le_mul_of_nonneg_right hconst hscale_pos)

end Region6AndGrandTotal

end Maynard2019PrimesMissingDecimalDigit

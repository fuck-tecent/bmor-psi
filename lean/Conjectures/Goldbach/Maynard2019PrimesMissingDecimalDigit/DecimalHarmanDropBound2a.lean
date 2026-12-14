import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropBound2Core

/-!
# Dropped-Region Model Upper Bounds (Part 2a: U34)

Proves upper bound on `droppedD34` at `maynardDecimalCutoffs X` from `DropEnv X η`,
matching `DropCert.totalU34`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section Region34

set_option maxHeartbeats 800000 in
/-- Region 3+4 (`droppedD34`) bound matching `DropCert.totalU34`. -/
theorem droppedD34_le {X : ℕ} (hX : 2 ^ 40 ≤ X) {η : ℝ} (env : DropEnv X η) :
    droppedD34 (maynardDecimalCutoffs X hX) ≤
      (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
        ((DropCert.totalU34 : ℝ) / (DropCert.V : ℝ)) +
      111 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
  let C := maynardDecimalCutoffs X hX
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by have := env.hη; positivity) env.hlogX
  have hV_pos : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hCX : C.X = X := rfl
  have hnn : ∀ y : ℕ × ℕ × ℕ, 0 ≤ siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 :=
    fun y => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
  -- Step 1: Extract prime & bound facts for every `y ∈ reg34 C`
  have hreg34_info : ∀ y ∈ reg34 C, (y.1, y.2.1) ∈ reg2 C ∧
      y.2.2.Prime ∧ y.2.1 ≤ y.2.2 ∧ y.1 * y.2.1 * y.2.2 * y.2.2 ≤ X ∧
      noTypeII3 C y.1 y.2.1 y.2.2 ∧ y.1 ≤ X ∧ y.2.1 ≤ X ∧ y.2.2 ≤ X := by
    intro y hy
    unfold reg34 at hy
    rcases Finset.mem_image.mp hy with ⟨⟨⟨p, q⟩, r⟩, hmem, hmk⟩
    rcases Finset.mem_sigma.mp hmem with ⟨hpq, hr⟩
    rcases Finset.mem_filter.mp hr with ⟨hr_ico, hno⟩
    rcases Finset.mem_filter.mp hr_ico with ⟨hr_Ico, hr_pr⟩
    rcases Finset.mem_Ico.mp hr_Ico with ⟨hqr, hr_lt⟩
    dsimp only at hr_lt; rw [hCX] at hr_lt
    have hr_sq : r * r ≤ X / (p * q) := by
      have : r ≤ Nat.sqrt (X / (p * q)) := by omega
      exact le_trans (Nat.mul_le_mul this this) (Nat.sqrt_le _)
    have hpq_le : p * q * r * r ≤ X := by
      have h1 : p * q * (r * r) ≤ p * q * (X / (p * q)) := Nat.mul_le_mul_left (p * q) hr_sq
      have h2 := Nat.mul_div_le X (p * q)
      linarith [show p * q * r * r = p * q * (r * r) by ring]
    rcases Finset.mem_filter.mp hpq with ⟨hpair, hlt, _, _, _⟩
    have hp_pr := (Finset.mem_filter.mp (mem_pairSet.mp hpair).1).2
    have hq_pr := (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).2
    have hpX : p ≤ X := le_trans (Nat.le_mul_of_pos_right p (Nat.mul_pos hq_pr.one_le hq_pr.one_le))
      (by linarith [show p * (q * q) = p * q * q by ring])
    have hqX : q ≤ X := le_trans (Nat.le_mul_of_pos_left q hp_pr.one_le)
      (le_trans (Nat.le_mul_of_pos_right (p * q) hq_pr.one_le) hlt.le)
    have hrX : r ≤ X := le_trans (Nat.le_mul_of_pos_left r (Nat.mul_pos hp_pr.one_le hq_pr.one_le))
      (le_trans (Nat.le_mul_of_pos_right (p * q * r) hr_pr.one_le) hpq_le)
    rcases y with ⟨y1, y2, y3⟩
    simp only [Prod.mk.injEq] at hmk
    rcases hmk with ⟨rfl, rfl, rfl⟩
    exact ⟨hpq, hr_pr, hqr, hpq_le, hno, hpX, hqX, hrX⟩
  -- Step 2: Peel off exact-hit (`¬ noExactHit3`) and `p * q * r * r = X`
  let S_main := (reg34 C).filter (fun y => noExactHit3 C y.1 y.2.1 y.2.2 ∧ y.1 * y.2.1 * y.2.2 * y.2.2 < X)
  let S_hit := (reg34 C).filter (fun y => ¬ noExactHit3 C y.1 y.2.1 y.2.2)
  let S_eqX := (reg34 C).filter (fun y => y.1 * y.2.1 * y.2.2 * y.2.2 = X)
  have hsplit_top : droppedD34 C ≤
      (∑ y ∈ S_main, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) +
      (∑ y ∈ S_hit, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) +
      (∑ y ∈ S_eqX, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) := by
    unfold droppedD34; rw [hCX]
    have hsub : reg34 C ⊆ S_main ∪ (S_hit ∪ S_eqX) := by
      intro y hy
      simp only [S_main, S_hit, S_eqX, Finset.mem_union, Finset.mem_filter]
      have hle := (hreg34_info y hy).2.2.2.1
      by_cases hh : noExactHit3 C y.1 y.2.1 y.2.2
      · by_cases hlt : y.1 * y.2.1 * y.2.2 * y.2.2 < X
        · exact Or.inl ⟨hy, hh, hlt⟩
        · exact Or.inr (Or.inr ⟨hy, by omega⟩)
      · exact Or.inr (Or.inl ⟨hy, hh⟩)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hnn y
    have h2 : ∑ y ∈ S_main ∪ (S_hit ∪ S_eqX), siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
        (∑ y ∈ S_main, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) +
        (∑ y ∈ S_hit ∪ S_eqX, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) := by
      have hun := Finset.sum_union_inter (s₁ := S_main) (s₂ := S_hit ∪ S_eqX)
        (f := fun y => siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2)
      linarith [Finset.sum_nonneg (s := S_main ∩ (S_hit ∪ S_eqX)) (fun y _ => hnn y)]
    have h3 : ∑ y ∈ S_hit ∪ S_eqX, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
        (∑ y ∈ S_hit, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) +
        (∑ y ∈ S_eqX, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) := by
      have hun := Finset.sum_union_inter (s₁ := S_hit) (s₂ := S_eqX)
        (f := fun y => siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2)
      linarith [Finset.sum_nonneg (s := S_hit ∩ S_eqX) (fun y _ => hnn y)]
    linarith
  have htail_hit : ∑ y ∈ S_hit, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
      14 * (η * (X : ℝ) / Real.log (X : ℝ)) := by
    refine sum_not_noExactHit3_le hX env fun y hy => ?_
    have hi := hreg34_info y hy
    have hpair := (Finset.mem_filter.mp hi.1).1
    exact ⟨(Finset.mem_filter.mp (mem_pairSet.mp hpair).1).2,
           (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).2,
           hi.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2⟩
  have htail_eqX : ∑ y ∈ S_eqX, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
      η * (X : ℝ) / Real.log (X : ℝ) := by
    -- Every `y ∈ S_eqX` has `y.1, y.2.1, y.2.2 ∈ X.primeFactors` and `siftSum ≤ 1 ≤ X / natPowX X GAP`
    have h1 : ∑ y ∈ S_eqX, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
        ((X : ℝ) / (natPowX X DropCert.GAP : ℝ)) * (S_eqX.card : ℝ) := by
      have : ((X : ℝ) / (natPowX X DropCert.GAP : ℝ)) * (S_eqX.card : ℝ) =
          ∑ _y ∈ S_eqX, ((X : ℝ) / (natPowX X DropCert.GAP : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [this]
      refine Finset.sum_le_sum fun y hy => ?_
      have hi := hreg34_info y (Finset.mem_filter.mp hy).1
      have hpair := (Finset.mem_filter.mp hi.1).1
      have hp_pr := (Finset.mem_filter.mp (mem_pairSet.mp hpair).1).2
      have hq_pr := (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).2
      have hq_ge := (Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).1).1
      rw [maynardDecimalCutoffs_z1] at hq_ge
      have hgap_pos := natPowX_GAP_pos env.hX
      have hd_ge : natPowX X DropCert.GAP ≤ y.1 * y.2.1 * y.2.2 :=
        le_trans hq_ge (le_trans (Nat.le_mul_of_pos_left y.2.1 hp_pr.one_le)
          (Nat.le_mul_of_pos_right _ hi.2.1.one_le))
      exact le_trans (siftSum_oneWeight_le_div (Nat.mul_pos (Nat.mul_pos hp_pr.one_le hq_pr.one_le) hi.2.1.one_le))
        (div_le_div_of_nonneg_left hX_pos.le (by exact_mod_cast hgap_pos) (by exact_mod_cast hd_ge))
    have hsub : S_eqX ⊆ X.primeFactors ×ˢ (X.primeFactors ×ˢ X.primeFactors) := by
      intro y hy
      have hi := hreg34_info y (Finset.mem_filter.mp hy).1
      have heq := (Finset.mem_filter.mp hy).2
      have hpair := (Finset.mem_filter.mp hi.1).1
      have hp_pr := (Finset.mem_filter.mp (mem_pairSet.mp hpair).1).2
      have hq_pr := (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).2
      have hX0 : X ≠ 0 := by omega
      exact Finset.mem_product.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, ⟨y.2.1 * y.2.2 * y.2.2, by linarith⟩, hX0⟩,
         Finset.mem_product.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hq_pr, ⟨y.1 * y.2.2 * y.2.2, by linarith⟩, hX0⟩,
           Nat.mem_primeFactors.mpr ⟨hi.2.1, ⟨y.1 * y.2.1 * y.2.2, by rw [mul_comm]; exact heq.symm⟩, hX0⟩⟩⟩
    have hcard : (S_eqX.card : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 3 := by
      have hnat : S_eqX.card ≤ X.primeFactors.card * (X.primeFactors.card * X.primeFactors.card) := by
        simpa [Finset.card_product] using Finset.card_le_card hsub
      have hr : (S_eqX.card : ℝ) ≤ (X.primeFactors.card : ℝ) ^ 3 := by
        have : (S_eqX.card : ℝ) ≤ (X.primeFactors.card : ℝ) * ((X.primeFactors.card : ℝ) * (X.primeFactors.card : ℝ)) := by
          exact_mod_cast hnat
        linarith [show (X.primeFactors.card : ℝ) ^ 3 = (X.primeFactors.card : ℝ) * ((X.primeFactors.card : ℝ) * (X.primeFactors.card : ℝ)) by ring]
      exact le_trans hr (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_primeFactors_le_two_log env.hX hX1 (le_refl X)) 3)
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hcard (by positivity)) env.hz1_tail)
  -- Step 3: Bound `S_main` by partitioning `p` into 96 intervals, `q` into 32 intervals, `r` into `subIvs` + midpoint
  have hp_range : ∀ y ∈ S_main, y.1 ∈ primeIoc (natPowX X (DropCert.Z6 / 3)) (natPowX X DropCert.TH1) := by
    intro y hy
    have hpq := (hreg34_info y (Finset.mem_filter.mp hy).1).1
    rcases Finset.mem_filter.mp hpq with ⟨hpair, _, _, _, hz6⟩
    rcases Finset.mem_filter.mp (mem_pairSet.mp hpair).1 with ⟨hp_ico, hp_pr⟩
    rcases Finset.mem_Ico.mp hp_ico with ⟨_, hp_lt⟩
    have hq_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).1).2
    rw [maynardDecimalCutoffs_z2] at hp_lt
    rw [maynardDecimalCutoffs_z6] at hz6
    have hp_gt : natPowX X (DropCert.Z6 / 3) < y.1 := by
      by_contra hle
      have h1 : (y.1 : ℝ) ≤ (X : ℝ) ^ (((DropCert.Z6 / 3 : ℕ) : ℝ) / (DropCert.C : ℝ)) :=
        le_rpow_of_le_natPowX (by omega)
      have hcub : (y.1 : ℝ) * (y.1 : ℝ) * (y.1 : ℝ) ≤ (X : ℝ) ^ ((DropCert.Z6 : ℝ) / (DropCert.C : ℝ)) := by
        have hm := mul_le_mul (mul_le_mul h1 h1 (by positivity) (by positivity)) h1 (by positivity) (by positivity)
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
        have hexp : ((DropCert.Z6 / 3 : ℕ) : ℝ) / (DropCert.C : ℝ) +
            ((DropCert.Z6 / 3 : ℕ) : ℝ) / (DropCert.C : ℝ) +
            ((DropCert.Z6 / 3 : ℕ) : ℝ) / (DropCert.C : ℝ) ≤ (DropCert.Z6 : ℝ) / (DropCert.C : ℝ) := by
          unfold DropCert.Z6 DropCert.C; norm_num
        exact le_trans hm (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp)
      have hnat : y.1 * y.1 * y.1 ≤ natPowX X DropCert.Z6 := by
        unfold natPowX; exact Nat.le_floor (by exact_mod_cast hcub)
      nlinarith
    exact mem_primeIoc.mpr ⟨hp_gt, by omega, hp_pr⟩
  let fP : ℕ → ℝ := fun p =>
    ∑ y ∈ S_main.filter (fun y => y.1 = p), siftSum oneWeight X (p * y.2.1 * y.2.2) y.2.2
  have hgroupP : ∑ y ∈ S_main, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 =
      ∑ p ∈ primeIoc (natPowX X (DropCert.Z6 / 3)) (natPowX X DropCert.TH1), fP p := by
    rw [← Finset.sum_fiberwise_of_maps_to hp_range]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y hy => by
      rw [(Finset.mem_filter.mp hy).2]
  have hfP_nn : ∀ p, 0 ≤ fP p := fun p => Finset.sum_nonneg fun y _ =>
    siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
  have hpartP := sum_primeIoc_partition (X := X) (n := 96)
    (pt := DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 96)
    (fun i _ => gridPt_mono (by unfold DropCert.Z6 DropCert.TH1; norm_num) (Nat.le_succ i)) fP hfP_nn
  rw [gridPt_zero (by norm_num), gridPt_self] at hpartP
  -- Bound each cell `ia ∈ range 96`
  have hcell : ∀ ia ∈ Finset.range 96,
      ∑ p ∈ primeIoc (natPowX X (DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 96 ia))
          (natPowX X (DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 96 (ia + 1))), fP p ≤
        (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.cellU34 ia : ℝ) / (DropCert.V : ℝ)) +
        η * (X : ℝ) / Real.log (X : ℝ) := by
    intro ia _
    let a0 := DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 96 ia
    let a1 := DropCert.gridPt (DropCert.Z6 / 3) DropCert.TH1 96 (ia + 1)
    let blo := max DropCert.GAP (max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2))
    let bhi := min a1 (min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2))
    have ha0_ge : DropCert.Z6 / 3 ≤ a0 := gridPt_ge_lo (by unfold DropCert.Z6 DropCert.TH1; norm_num)
    have ha1_le : a1 ≤ DropCert.TH1 := gridPt_le_hi (by unfold DropCert.Z6 DropCert.TH1; norm_num)
    by_cases ha_lt : a0 < a1
    · -- For any `y ∈ S_main` with `p ∈ primeIoc (natPowX X a0) (natPowX X a1)`, `natPowX X blo ≤ q ≤ natPowX X bhi`
      have hq_bounds : ∀ y ∈ S_main, y.1 ∈ primeIoc (natPowX X a0) (natPowX X a1) →
          natPowX X blo ≤ y.2.1 ∧ y.2.1 ≤ natPowX X bhi := by
        intro y hy hpa
        have hi := hreg34_info y (Finset.mem_filter.mp hy).1
        rcases Finset.mem_filter.mp hi.1 with ⟨hpair, hlt, hz3, hz5, hz6⟩
        rcases mem_primeIoc.mp hpa with ⟨hpa_lo, hpa_hi, hp_pr⟩
        have hq_ico := (Finset.mem_filter.mp (mem_pairSet.mp hpair).2).1
        rcases Finset.mem_Ico.mp hq_ico with ⟨hq_ge, hq_lt⟩
        rw [maynardDecimalCutoffs_z1] at hq_ge
        rw [maynardDecimalCutoffs_z3] at hz3
        rw [maynardDecimalCutoffs_z5] at hz5
        rw [maynardDecimalCutoffs_z6] at hz6
        have hq_th2 : natPowX X (DropCert.TH2 - a1) ≤ y.2.1 := by
          have hsum : DropCert.TH2 - a1 + a1 = DropCert.TH2 := by
            simp only [DropCert.TH1, DropCert.TH2] at ha1_le ⊢; omega
          exact natPowX_le_of_mul_ge_natPowX hX1 hpa_hi hp_pr.pos (by rw [hsum]; exact hz3)
        have hq_z6 : natPowX X ((DropCert.Z6 - a1) / 2) ≤ y.2.1 := by
          have hle : 2 * ((DropCert.Z6 - a1) / 2) + a1 ≤ DropCert.Z6 := by
            simp only [DropCert.Z6, DropCert.TH1] at ha1_le ⊢; omega
          exact natPowX_le_of_mul_sq_ge_natPowX hX1 hpa_hi (le_trans (natPowX_mono hX1 hle) hz6)
        have hq_z5 : y.2.1 ≤ natPowX X (DropCert.Z5 - a0) :=
          le_natPowX_sub_of_mul_lt_natPowX hX1 (by simp only [DropCert.Z5, DropCert.TH1] at ha1_le ⊢; omega) hpa_lo hz5
        have hq_half : y.2.1 ≤ natPowX X ((DropCert.C - a0 + 1) / 2) :=
          le_natPowX_half_of_mul_sq_lt hX1 (by simp only [DropCert.C, DropCert.TH1] at ha1_le ⊢; omega) hpa_lo hlt
        constructor
        · dsimp only [blo]
          by_cases h1 : DropCert.GAP ≤ max (DropCert.TH2 - a1) ((DropCert.Z6 - a1) / 2)
          · rw [Nat.max_eq_right h1]
            by_cases h2 : DropCert.TH2 - a1 ≤ (DropCert.Z6 - a1) / 2
            · rw [Nat.max_eq_right h2]; exact hq_z6
            · rw [Nat.max_eq_left (by omega)]; exact hq_th2
          · rw [Nat.max_eq_left (by omega)]; exact hq_ge
        · dsimp only [bhi]
          by_cases h1 : a1 ≤ min (DropCert.Z5 - a0) ((DropCert.C - a0 + 1) / 2)
          · rw [Nat.min_eq_left h1]; omega
          · rw [Nat.min_eq_right (by omega)]
            by_cases h2 : DropCert.Z5 - a0 ≤ (DropCert.C - a0 + 1) / 2
            · rw [Nat.min_eq_left h2]; exact hq_z5
            · rw [Nat.min_eq_right (by omega)]; exact hq_half
      -- Split `q = natPowX X blo` vs `natPowX X blo < q`
      let S_cell := S_main.filter (fun y => y.1 ∈ primeIoc (natPowX X a0) (natPowX X a1))
      have hcell_eq : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), fP p =
          ∑ y ∈ S_cell, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 := by
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (fun y hy => (Finset.mem_filter.mp hy).2)]
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp [fP]
        have hfeq : S_cell.filter (fun y => y.1 = p) = S_main.filter (fun y => y.1 = p) := by
          ext y; simp only [S_cell, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hm, _⟩, rfl⟩; exact ⟨hm, rfl⟩
          · rintro ⟨hm, rfl⟩; exact ⟨⟨hm, hp⟩, rfl⟩
        rw [hfeq]
        refine Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      let S_qgt := S_cell.filter (fun y => natPowX X blo < y.2.1)
      let S_qeq := S_cell.filter (fun y => y.2.1 = natPowX X blo)
      have hsplit_q : ∑ y ∈ S_cell, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
          (∑ y ∈ S_qgt, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) +
          (∑ y ∈ S_qeq, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2) := by
        have hsub : S_cell ⊆ S_qgt ∪ S_qeq := by
          intro y hy
          simp only [S_qgt, S_qeq, Finset.mem_union, Finset.mem_filter]
          have hqb := (hq_bounds y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).1
          by_cases heq : y.2.1 = natPowX X blo
          · exact Or.inr ⟨hy, heq⟩
          · exact Or.inl ⟨hy, by omega⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hnn y) ?_
        have hun := Finset.sum_union_inter (s₁ := S_qgt) (s₂ := S_qeq)
          (f := fun y => siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2)
        linarith [Finset.sum_nonneg (s := S_qgt ∩ S_qeq) (fun y _ => hnn y)]
      have htail_q : ∑ y ∈ S_qeq, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
          η * (X : ℝ) / Real.log (X : ℝ) := by
        have hbij : ∑ y ∈ S_qeq, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 =
            ∑ x ∈ S_qeq.image (fun y => (y.1, y.2.2)),
              siftSum oneWeight X (x.1 * x.2 * natPowX X blo) x.2 := by
          symm; rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun y hy => ?_
            have heq := (Finset.mem_filter.mp hy).2; rw [heq]; congr 1; ring
          · intro a ha b hb hab
            rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
            simp only [Prod.mk.injEq] at hab
            have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2
            dsimp only at ha2 hb2; rcases hab with ⟨rfl, rfl⟩; rw [ha2, hb2]
        rw [hbij]
        refine tail_2var_point_le env (natPowX_mono hX1 (le_max_left _ _)) ?_ Prod.snd
        intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hi := hreg34_info y (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
        have hp_pr := (Finset.mem_filter.mp (mem_pairSet.mp (Finset.mem_filter.mp hi.1).1).1).2
        exact ⟨hp_pr.one_le, hi.2.2.2.2.2.1, hi.2.1.one_le, hi.2.2.2.2.2.2.2⟩
      have hcellU34_eq : DropCert.cellU34 ia =
          if blo < bhi then
            DropCert.sumPow2 (fun ib =>
              let b0 := DropCert.gridPt blo bhi 32 ib
              let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
              let clo := b0
              let chi := (DropCert.C - a0 - b0 + 1) / 2
              if b0 < b1 ∧ clo < chi then
                let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                let excls := DropCert.exclPair 0 0 ++ DropCert.exclPair a0 a1 ++
                  DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1)
                let ivs := DropCert.subIvs [(clo, chi)] excls
                DropCert.sumList (fun iv =>
                  let m := (iv.1 + iv.2) / 2
                  DropCert.mulV lab (DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
                  DropCert.mulV lab (DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2))) ivs
              else 0) 5 0
          else 0 := rfl
      rw [hcell_eq, hcellU34_eq]
      by_cases hb_lt : blo < bhi
      · simp only [hb_lt, ↓reduceIte]
        rw [DropCert.sumPow2_zero_eq_range]
        have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
        rw [h32]
        -- Group `S_qgt` by `(p, q)` and peel `r`, then `q`, then `p`
        have hmain : ∑ y ∈ S_qgt, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
            (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
              (((∑ ib ∈ Finset.range 32,
                let b0 := DropCert.gridPt blo bhi 32 ib
                let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                let clo := b0
                let chi := (DropCert.C - a0 - b0 + 1) / 2
                if b0 < b1 ∧ clo < chi then
                  let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                  let excls := DropCert.exclPair 0 0 ++ DropCert.exclPair a0 a1 ++
                    DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1)
                  let ivs := DropCert.subIvs [(clo, chi)] excls
                  DropCert.sumList (fun iv =>
                    let m := (iv.1 + iv.2) / 2
                    DropCert.mulV lab (DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
                    DropCert.mulV lab (DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2))) ivs
                else 0) : ℕ) : ℝ) / (DropCert.V : ℝ) := by
          -- Partition `S_qgt` by `q ∈ primeIoc (natPowX X b0) (natPowX X b1)` for `ib ∈ range 32`
          let fQ : ℕ → ℝ := fun q =>
            ∑ y ∈ S_qgt.filter (fun y => y.2.1 = q), siftSum oneWeight X (y.1 * q * y.2.2) y.2.2
          have hq_mem : ∀ y ∈ S_qgt, y.2.1 ∈ primeIoc (natPowX X blo) (natPowX X bhi) := by
            intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyc, hqgt⟩
            rcases Finset.mem_filter.mp hyc with ⟨hym, hpa⟩
            have hqb := hq_bounds y hym hpa
            have hq_pr := (Finset.mem_filter.mp (mem_pairSet.mp (Finset.mem_filter.mp (hreg34_info y (Finset.mem_filter.mp hym).1).1).1).2).2
            exact mem_primeIoc.mpr ⟨hqgt, hqb.2, hq_pr⟩
          have hgrpQ : ∑ y ∈ S_qgt, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 =
              ∑ q ∈ primeIoc (natPowX X blo) (natPowX X bhi), fQ q := by
            rw [← Finset.sum_fiberwise_of_maps_to hq_mem]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun y hy => by
              rw [(Finset.mem_filter.mp hy).2]
          rw [hgrpQ]
          have hpartQ := sum_primeIoc_partition (X := X) (n := 32) (pt := DropCert.gridPt blo bhi 32)
            (fun i _ => gridPt_mono hb_lt.le (Nat.le_succ i)) fQ (fun q => Finset.sum_nonneg fun y _ =>
              siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
          rw [gridPt_zero (by norm_num), gridPt_self] at hpartQ
          have hqcell : ∀ ib ∈ Finset.range 32,
              ∑ q ∈ primeIoc (natPowX X (DropCert.gridPt blo bhi 32 ib))
                  (natPowX X (DropCert.gridPt blo bhi 32 (ib + 1))), fQ q ≤
                (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
                  (((let b0 := DropCert.gridPt blo bhi 32 ib
                     let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                     let clo := b0
                     let chi := (DropCert.C - a0 - b0 + 1) / 2
                     if b0 < b1 ∧ clo < chi then
                       let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                       let excls := DropCert.exclPair 0 0 ++ DropCert.exclPair a0 a1 ++
                         DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1)
                       let ivs := DropCert.subIvs [(clo, chi)] excls
                       DropCert.sumList (fun iv =>
                         let m := (iv.1 + iv.2) / 2
                         DropCert.mulV lab (DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
                         DropCert.mulV lab (DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2))) ivs
                     else 0) : ℕ) : ℝ) / (DropCert.V : ℝ) := by
            intro ib _
            let b0 := DropCert.gridPt blo bhi 32 ib
            let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
            let clo := b0
            let chi := (DropCert.C - a0 - b0 + 1) / 2
            have hb0_gap : DropCert.GAP ≤ b0 := le_trans (le_max_left _ _) (gridPt_ge_lo hb_lt.le)
            have hb1_C : b1 ≤ DropCert.C := le_trans (gridPt_le_hi hb_lt.le)
              (le_trans (min_le_left _ _) (by simp only [DropCert.TH1, DropCert.C] at ha1_le ⊢; omega))
            -- Rewrite the sum over `q` as a double sum over `p` then `q` then `r`
            by_cases hcond : b0 < b1 ∧ clo < chi
            · have hif : (let b0 := DropCert.gridPt blo bhi 32 ib
                     let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                     let clo := b0
                     let chi := (DropCert.C - a0 - b0 + 1) / 2
                     if b0 < b1 ∧ clo < chi then
                       let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                       let excls := DropCert.exclPair 0 0 ++ DropCert.exclPair a0 a1 ++
                         DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1)
                       let ivs := DropCert.subIvs [(clo, chi)] excls
                       DropCert.sumList (fun iv =>
                         let m := (iv.1 + iv.2) / 2
                         DropCert.mulV lab (DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
                         DropCert.mulV lab (DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2))) ivs
                     else 0) =
                    DropCert.sumList (fun iv =>
                      let m := (iv.1 + iv.2) / 2
                      DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
                        (DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
                      DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
                        (DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2)))
                      (DropCert.subIvs [(clo, chi)] (DropCert.exclPair 0 0 ++ DropCert.exclPair a0 a1 ++
                        DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1))) := if_pos hcond
              rw [hif]
              let excls := DropCert.exclPair 0 0 ++ DropCert.exclPair a0 a1 ++
                DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1)
              let ivs := DropCert.subIvs [(clo, chi)] excls
              let B_r : ℕ := DropCert.sumList (fun iv =>
                let m := (iv.1 + iv.2) / 2
                DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m) +
                DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2)) ivs
              -- Inner bound for fixed `p ∈ primeIoc a0 a1` and `q ∈ primeIoc b0 b1`
              have hinner_r : ∀ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
                  ∀ q ∈ primeIoc (natPowX X b0) (natPowX X b1),
                  ∑ y ∈ (S_qgt.filter (fun y => y.1 = p ∧ y.2.1 = q)),
                      siftSum oneWeight X (p * q * y.2.2) y.2.2 ≤
                    (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                      ((B_r : ℝ) / (DropCert.V : ℝ)) := by
                intro p hp q hq
                have hpb := mem_primeIoc_natPowX_bounds hp
                have hqb := mem_primeIoc_natPowX_bounds hq
                have hpq0 : (X : ℝ) ^ (((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ)) < ((p * q : ℕ) : ℝ) := by
                  have hm := mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity)
                  rw [← Real.rpow_add hX_pos] at hm
                  have heq : (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) =
                      ((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                  rw [heq] at hm; exact_mod_cast hm
                have hpq1 : ((p * q : ℕ) : ℝ) ≤ (X : ℝ) ^ (((a1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ)) := by
                  have hm := mul_le_mul hpb.2 hqb.2 (by positivity) (by positivity)
                  rw [← Real.rpow_add hX_pos] at hm
                  have heq : (a1 : ℝ) / (DropCert.C : ℝ) + (b1 : ℝ) / (DropCert.C : ℝ) =
                      ((a1 + b1 : ℕ) : ℝ) / (DropCert.C : ℝ) := by push_cast; ring
                  rw [heq] at hm; exact_mod_cast hm
                -- Map `(p, q, r)` to `r`
                let Sr := (S_qgt.filter (fun y => y.1 = p ∧ y.2.1 = q)).image (fun y => y.2.2)
                have hbij_r : ∑ y ∈ S_qgt.filter (fun y => y.1 = p ∧ y.2.1 = q),
                      siftSum oneWeight X (p * q * y.2.2) y.2.2 =
                    ∑ r ∈ Sr, siftSum oneWeight X (p * q * r) r := by
                  symm; rw [Finset.sum_image]
                  · intro a ha b hb hab
                    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
                    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
                    dsimp only at ha' hb' hab
                    exact Prod.ext (ha'.1.trans hb'.1.symm) (Prod.ext (ha'.2.trans hb'.2.symm) hab)
                rw [hbij_r]
                have hcov_r : ∀ r ∈ Sr, ∃ iv ∈ ivs, natPowX X iv.1 < r ∧ r ≤ natPowX X iv.2 := by
                  intro r hr
                  rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
                  rcases Finset.mem_filter.mp hy with ⟨hyg, rfl, rfl⟩
                  have hym := (Finset.mem_filter.mp (Finset.mem_filter.mp hyg).1).1
                  rcases Finset.mem_filter.mp hym with ⟨hy34, hneh, hltX⟩
                  have hi := hreg34_info y hy34
                  have hclo_lt : natPowX X clo < y.2.2 := lt_of_lt_of_le (mem_primeIoc.mp hq).1 hi.2.2.1
                  have hchi_le : y.2.2 ≤ natPowX X chi := by
                    by_contra hgt
                    have hr_gt : (X : ℝ) ^ ((chi : ℝ) / (DropCert.C : ℝ)) < (y.2.2 : ℝ) :=
                      rpow_lt_of_natPowX_lt (by omega)
                    have hm := mul_lt_mul'' (mul_lt_mul'' hpq0 hr_gt (by positivity) (by positivity)) hr_gt
                      (by positivity) (by positivity)
                    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
                    have hexp : (1 : ℝ) ≤ ((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                        (chi : ℝ) / (DropCert.C : ℝ) + (chi : ℝ) / (DropCert.C : ℝ) := by
                      have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
                      rw [← add_div, ← add_div, one_le_div hC_pos]
                      have hnat : DropCert.C ≤ a0 + b0 + chi + chi := by dsimp [chi]; omega
                      have hr' : (DropCert.C : ℝ) ≤ ((a0 + b0 + chi + chi : ℕ) : ℝ) := by exact_mod_cast hnat
                      have hab_cast : ((a0 + b0 : ℕ) : ℝ) = (a0 : ℝ) + (b0 : ℝ) := by push_cast; ring
                      push_cast at hr'; linarith
                    have hX_le : (X : ℝ) ≤ (X : ℝ) ^ (((a0 + b0 : ℕ) : ℝ) / (DropCert.C : ℝ) +
                        (chi : ℝ) / (DropCert.C : ℝ) + (chi : ℝ) / (DropCert.C : ℝ)) := by
                      conv_lhs => rw [← Real.rpow_one (X : ℝ)]
                      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp
                    have hlt_r : ((y.1 * y.2.1 : ℕ) : ℝ) * (y.2.2 : ℝ) * (y.2.2 : ℝ) < (X : ℝ) := by
                      push_cast; exact_mod_cast hltX
                    linarith
                  refine subIvs_natPowX_cover hX1 ⟨(clo, chi), List.mem_cons_self, hclo_lt, hchi_le⟩ ?_
                  intro e he hlt_e
                  simp only [excls, List.mem_append] at he
                  have hno3 := hi.2.2.2.2.1
                  rcases he with ((h0 | ha) | hb) | hab
                  · exact not_mem_exclPair_of_not_inTypeII hX (d := 1) (u0 := 0) (u1 := 0)
                      (by simp) (by simp) (by simpa using hno3.2.2.1)
                      (by simpa using hneh.2.2.1) (by simpa using hneh.2.2.2.2.2.2.2.2.2.1) e h0 hlt_e
                  · exact not_mem_exclPair_of_not_inTypeII hX hpb.1.le hpb.2
                      hno3.2.2.2.2.1 hneh.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.1 e ha hlt_e
                  · exact not_mem_exclPair_of_not_inTypeII hX hqb.1.le hqb.2
                      hno3.2.2.2.2.2.1 hneh.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.1 e hb hlt_e
                  · exact not_mem_exclPair_of_not_inTypeII hX hpq0.le hpq1
                      hno3.2.2.2.2.2.2 hneh.2.2.2.2.2.2.1 hneh.2.2.2.2.2.2.2.2.2.2.2.2.2 e hab hlt_e
                have hiv_bds := subIvs_bounds (lo_min := clo) (hi_max := chi)
                  (ivs := [(clo, chi)]) (es := excls) (fun iv hiv => by
                    simp only [List.mem_singleton] at hiv; subst hiv; exact ⟨le_refl _, le_refl _⟩)
                have hstep_iv : ∀ iv ∈ ivs,
                    ∑ r ∈ Sr.filter (fun r => natPowX X iv.1 < r ∧ r ≤ natPowX X iv.2),
                        siftSum oneWeight X (p * q * r) r ≤
                      (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                        ((((let m := (iv.1 + iv.2) / 2
                            DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m) +
                            DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2)) : ℕ) : ℝ) /
                          (DropCert.V : ℝ)) := by
                  intro iv hiv
                  have hb := hiv_bds iv hiv
                  let m := (iv.1 + iv.2) / 2
                  have hiv1_gap : DropCert.GAP ≤ iv.1 := le_trans hb0_gap hb.1
                  have hiv2_C : iv.2 ≤ DropCert.C := le_trans hb.2 (by dsimp [chi]; omega)
                  have hhalf_bound : ∀ u v : ℕ, DropCert.GAP ≤ u → v ≤ DropCert.C →
                      ∑ r ∈ Sr.filter (fun r => natPowX X u < r ∧ r ≤ natPowX X v),
                          siftSum oneWeight X (p * q * r) r ≤
                        (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                          ((DropCert.lastFacN u v (a0 + b0 + u) (a1 + b1 + v) : ℝ) / (DropCert.V : ℝ)) := by
                    intro u v hu hv
                    by_cases huv : u < v
                    · have hsub_uv : Sr.filter (fun r => natPowX X u < r ∧ r ≤ natPowX X v) ⊆
                          (primeIoc (natPowX X u) (natPowX X v)).filter (fun r => (p * q) * r * r < X) := by
                        intro r hr
                        rcases Finset.mem_filter.mp hr with ⟨hrS, hlo, hhi⟩
                        rcases Finset.mem_image.mp hrS with ⟨y, hy, rfl⟩
                        rcases Finset.mem_filter.mp hy with ⟨hyg, rfl, rfl⟩
                        have hym := (Finset.mem_filter.mp (Finset.mem_filter.mp hyg).1).1
                        rcases Finset.mem_filter.mp hym with ⟨hy34, _, hltX⟩
                        exact Finset.mem_filter.mpr ⟨mem_primeIoc.mpr ⟨hlo, hhi, (hreg34_info y hy34).2.1⟩, hltX⟩
                      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_uv fun r _ _ =>
                        siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
                        (env.hlastFac (p * q) (a0 + b0) (a1 + b1) u v hu huv hv hpq0 hpq1)
                    · have hemp : Sr.filter (fun r => natPowX X u < r ∧ r ≤ natPowX X v) = ∅ := by
                        ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                        rintro ⟨_, h1, h2⟩
                        have := natPowX_mono hX1 (by omega : v ≤ u); omega
                      rw [hemp, Finset.sum_empty]; have := env.hη; positivity
                  by_cases hiv_lt : iv.1 < iv.2
                  · have hsub_sp : Sr.filter (fun r => natPowX X iv.1 < r ∧ r ≤ natPowX X iv.2) ⊆
                        Sr.filter (fun r => natPowX X iv.1 < r ∧ r ≤ natPowX X m) ∪
                        Sr.filter (fun r => natPowX X m < r ∧ r ≤ natPowX X iv.2) := by
                      intro r hr
                      simp only [Finset.mem_union, Finset.mem_filter] at hr ⊢
                      by_cases hrm : r ≤ natPowX X m
                      · exact Or.inl ⟨hr.1, hr.2.1, hrm⟩
                      · exact Or.inr ⟨hr.1, by omega, hr.2.2⟩
                    have hrnn : ∀ r : ℕ, 0 ≤ siftSum oneWeight X (p * q * r) r :=
                      fun r => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _
                    have hle1 : ∑ r ∈ Sr.filter (fun r => natPowX X iv.1 < r ∧ r ≤ natPowX X iv.2),
                          siftSum oneWeight X (p * q * r) r ≤
                        (∑ r ∈ Sr.filter (fun r => natPowX X iv.1 < r ∧ r ≤ natPowX X m),
                          siftSum oneWeight X (p * q * r) r) +
                        (∑ r ∈ Sr.filter (fun r => natPowX X m < r ∧ r ≤ natPowX X iv.2),
                          siftSum oneWeight X (p * q * r) r) := by
                      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_sp fun r _ _ => hrnn r) ?_
                      let s1 := Sr.filter (fun r => natPowX X iv.1 < r ∧ r ≤ natPowX X m)
                      let s2 := Sr.filter (fun r => natPowX X m < r ∧ r ≤ natPowX X iv.2)
                      have hun := Finset.sum_union_inter (s₁ := s1) (s₂ := s2)
                        (f := fun r => siftSum oneWeight X (p * q * r) r)
                      have hinter : 0 ≤ ∑ r ∈ s1 ∩ s2, siftSum oneWeight X (p * q * r) r :=
                        Finset.sum_nonneg fun r _ => hrnn r
                      dsimp only [s1, s2] at hun hinter
                      linarith
                    have h1 := hhalf_bound iv.1 m hiv1_gap (by omega)
                    have h2 := hhalf_bound m iv.2 (by omega) hiv2_C
                    have hadd_eq :
                        (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                          ((((DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m) +
                             DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2)) : ℕ) : ℝ) /
                            (DropCert.V : ℝ)) =
                        (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                          ((DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m) : ℝ) / (DropCert.V : ℝ)) +
                        (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                          ((DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2) : ℝ) / (DropCert.V : ℝ)) := by
                      push_cast; ring
                    linarith
                  · have hemp : Sr.filter (fun r => natPowX X iv.1 < r ∧ r ≤ natPowX X iv.2) = ∅ := by
                      ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                      rintro ⟨_, h1, h2⟩
                      have := natPowX_mono hX1 (by omega : iv.2 ≤ iv.1); omega
                    rw [hemp, Finset.sum_empty]; have := env.hη; positivity
                have hsum_iv := sum_le_sumList_natPowX_cover (X := X) (S := Sr)
                  (f := fun r => siftSum oneWeight X (p * q * r) r)
                  (fun r => siftSum_nonneg (fun _ => by unfold oneWeight; norm_num) X _ _)
                  hcov_r hstep_iv (fun _ _ => by have := env.hη; positivity)
                have hcast_iv : (ivs.map (fun iv =>
                    (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                      ((((let m := (iv.1 + iv.2) / 2
                          DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m) +
                          DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2)) : ℕ) : ℝ) /
                        (DropCert.V : ℝ)))).sum =
                    (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                      ((B_r : ℝ) / (DropCert.V : ℝ)) := by
                  have hgen : ∀ (l : List (ℕ × ℕ)) (c : ℝ) (g : ℕ × ℕ → ℕ),
                      (l.map (fun iv => c * ((g iv : ℝ) / (DropCert.V : ℝ)))).sum =
                        c * ((DropCert.sumList g l : ℝ) / (DropCert.V : ℝ)) := by
                    intro l c g
                    induction l with
                    | nil => simp [DropCert.sumList]
                    | cons hd tl ih =>
                      simp only [List.map_cons, List.sum_cons, DropCert.sumList, Nat.cast_add]
                      rw [ih]; ring
                  exact hgen ivs _ _
                linarith
              -- Peel `p ∈ primeIoc a0 a1`, then `q ∈ primeIoc b0 b1` via `hprime_inv`
              have hdirect : ∑ q ∈ primeIoc (natPowX X b0) (natPowX X b1), fQ q ≤
                  (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
                    ((DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)) B_r : ℝ) /
                      (DropCert.V : ℝ)) := by
                have h1 : ∀ q ∈ primeIoc (natPowX X b0) (natPowX X b1),
                    fQ q ≤ (1 + η) ^ 3 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) *
                      (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * ((B_r : ℝ) / (DropCert.V : ℝ))) := by
                  intro q hq
                  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeIoc.mp hq).2.2.pos
                  have hgrpP_q : fQ q = ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
                      ∑ y ∈ S_qgt.filter (fun y => y.1 = p ∧ y.2.1 = q),
                        siftSum oneWeight X (p * q * y.2.2) y.2.2 := by
                    dsimp [fQ]
                    rw [← Finset.sum_fiberwise_of_maps_to (fun y hy =>
                      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2)]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    have hfeq : (S_qgt.filter (fun y => y.2.1 = q)).filter (fun y => y.1 = p) =
                        S_qgt.filter (fun y => y.1 = p ∧ y.2.1 = q) := by
                      ext y; simp only [Finset.mem_filter]; tauto
                    rw [hfeq]
                    refine Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2.1]
                  rw [hgrpP_q]
                  have hs1 : ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1),
                        ∑ y ∈ S_qgt.filter (fun y => y.1 = p ∧ y.2.1 = q),
                          siftSum oneWeight X (p * q * y.2.2) y.2.2 ≤
                      ((1 + η) ^ 2 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) * ((B_r : ℝ) / (DropCert.V : ℝ))) *
                        ∑ p ∈ primeIoc (natPowX X a0) (natPowX X a1), (1 : ℝ) / (p : ℝ) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_le_sum fun p hp => ?_
                    have h := hinner_r p hp q hq
                    have heq : (1 + η) ^ 2 * ((X : ℝ) / (((p * q : ℕ) : ℝ) * Real.log (X : ℝ))) *
                          ((B_r : ℝ) / (DropCert.V : ℝ)) =
                        ((1 + η) ^ 2 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) * ((B_r : ℝ) / (DropCert.V : ℝ))) *
                          ((1 : ℝ) / (p : ℝ)) := by push_cast; field_simp
                    linarith
                  have hp_inv := env.hprime_inv a0 a1
                    (le_trans (by unfold DropCert.GAP DropCert.Z6; norm_num) ha0_ge) ha_lt
                    (le_trans ha1_le (by unfold DropCert.TH1 DropCert.C; norm_num))
                  have hs2 := mul_le_mul_of_nonneg_left hp_inv
                    (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 2 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) * ((B_r : ℝ) / (DropCert.V : ℝ)))
                  have heq : ((1 + η) ^ 2 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) * ((B_r : ℝ) / (DropCert.V : ℝ))) *
                        ((1 + η) * ((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ))) =
                      (1 + η) ^ 3 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) *
                        (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * ((B_r : ℝ) / (DropCert.V : ℝ))) := by ring
                  linarith
                have hs3 : ∑ q ∈ primeIoc (natPowX X b0) (natPowX X b1), fQ q ≤
                    ((1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
                      (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * ((B_r : ℝ) / (DropCert.V : ℝ)))) *
                      ∑ q ∈ primeIoc (natPowX X b0) (natPowX X b1), (1 : ℝ) / (q : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun q hq => ?_
                  have h := h1 q hq
                  have heq : (1 + η) ^ 3 * ((X : ℝ) / ((q : ℝ) * Real.log (X : ℝ))) *
                        (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * ((B_r : ℝ) / (DropCert.V : ℝ))) =
                      ((1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
                        (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * ((B_r : ℝ) / (DropCert.V : ℝ)))) *
                        ((1 : ℝ) / (q : ℝ)) := by ring
                  linarith
                have hq_inv := env.hprime_inv b0 b1 hb0_gap hcond.1 hb1_C
                have hs4 := mul_le_mul_of_nonneg_left hq_inv
                  (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
                    (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * ((B_r : ℝ) / (DropCert.V : ℝ))))
                have hlab := mulV_ge (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                have hlab_B := mulV_ge (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)) B_r
                have hprod_le : (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
                      ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) * ((B_r : ℝ) / (DropCert.V : ℝ)) ≤
                    (DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)) B_r : ℝ) /
                      (DropCert.V : ℝ) :=
                  le_trans (mul_le_mul_of_nonneg_right hlab (by positivity)) hlab_B
                have hs5 := mul_le_mul_of_nonneg_left hprod_le
                  (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)))
                have heq : ((1 + η) ^ 3 * ((X : ℝ) / Real.log (X : ℝ)) *
                      (((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) * ((B_r : ℝ) / (DropCert.V : ℝ)))) *
                      ((1 + η) * ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) =
                    (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
                      ((((DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ)) *
                        ((DropCert.logUbN b0 b1 : ℝ) / (DropCert.V : ℝ))) * ((B_r : ℝ) / (DropCert.V : ℝ))) := by ring
                linarith
              have hsubadd : DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)) B_r ≤
                  DropCert.sumList (fun iv =>
                    let m := (iv.1 + iv.2) / 2
                    DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
                      (DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
                    DropCert.mulV (DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1))
                      (DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2))) ivs := by
                refine le_trans (mulV_sumList_le _ _ ivs) ?_
                have hmono : ∀ (l : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℕ),
                    (∀ x ∈ l, f x ≤ g x) → DropCert.sumList f l ≤ DropCert.sumList g l := by
                  intro l f g hfg
                  induction l with
                  | nil => simp [DropCert.sumList]
                  | cons hd tl ih =>
                    unfold DropCert.sumList
                    exact Nat.add_le_add (hfg hd List.mem_cons_self)
                      (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
                refine hmono ivs _ _ fun iv _ => ?_
                unfold DropCert.mulV; rw [mul_add]; exact cdiv_V_add_le _ _
              have hm := mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsubadd) hV_pos.le)
                (by have := env.hη; positivity : 0 ≤ (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)))
              simpa only [← mul_div_assoc] using le_trans hdirect hm
            · -- `¬ (b0 < b1 ∧ clo < chi)`: either `b0 ≥ b1` (empty `q`-interval) or `clo ≥ chi` (empty `r`-range)
              have hif : (let b0 := DropCert.gridPt blo bhi 32 ib
                     let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                     let clo := b0
                     let chi := (DropCert.C - a0 - b0 + 1) / 2
                     if b0 < b1 ∧ clo < chi then
                       let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                       let excls := DropCert.exclPair 0 0 ++ DropCert.exclPair a0 a1 ++
                         DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1)
                       let ivs := DropCert.subIvs [(clo, chi)] excls
                       DropCert.sumList (fun iv =>
                         let m := (iv.1 + iv.2) / 2
                         DropCert.mulV lab (DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
                         DropCert.mulV lab (DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2))) ivs
                     else 0) = 0 := if_neg hcond
              rw [hif, Nat.cast_zero, mul_zero, zero_div]
              by_cases hblt : b0 < b1
              · have hcle : chi ≤ clo := by omega
                have hzero : ∀ q ∈ primeIoc (natPowX X b0) (natPowX X b1), fQ q = 0 := by
                  intro q hq
                  dsimp [fQ]
                  have hemp : S_qgt.filter (fun y => y.2.1 = q) = ∅ := by
                    ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                    rintro ⟨hyg, rfl⟩
                    have hyc := (Finset.mem_filter.mp hyg).1
                    have hpa := (Finset.mem_filter.mp hyc).2
                    have hym := (Finset.mem_filter.mp hyc).1
                    have hltX := (Finset.mem_filter.mp hym).2.2
                    have hi := hreg34_info y (Finset.mem_filter.mp hym).1
                    have hpb := mem_primeIoc_natPowX_bounds hpa
                    have hqb := mem_primeIoc_natPowX_bounds hq
                    have hclo_lt : natPowX X clo < y.2.2 := lt_of_lt_of_le (mem_primeIoc.mp hq).1 hi.2.2.1
                    have hr_gt : (X : ℝ) ^ ((clo : ℝ) / (DropCert.C : ℝ)) < (y.2.2 : ℝ) :=
                      rpow_lt_of_natPowX_lt hclo_lt
                    have hm := mul_lt_mul'' (mul_lt_mul'' (mul_lt_mul'' hpb.1 hqb.1 (by positivity) (by positivity))
                      hr_gt (by positivity) (by positivity)) hr_gt (by positivity) (by positivity)
                    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos] at hm
                    have hexp : (1 : ℝ) ≤ (a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) +
                        (clo : ℝ) / (DropCert.C : ℝ) + (clo : ℝ) / (DropCert.C : ℝ) := by
                      have hC_pos : (0 : ℝ) < (DropCert.C : ℝ) := by unfold DropCert.C; norm_num
                      rw [← add_div, ← add_div, ← add_div, one_le_div hC_pos]
                      have hnat : DropCert.C ≤ a0 + b0 + clo + clo := by dsimp [chi] at hcle; omega
                      have hr' : (DropCert.C : ℝ) ≤ ((a0 + b0 + clo + clo : ℕ) : ℝ) := by exact_mod_cast hnat
                      push_cast at hr'; linarith
                    have hX_le : (X : ℝ) ≤ (X : ℝ) ^ ((a0 : ℝ) / (DropCert.C : ℝ) + (b0 : ℝ) / (DropCert.C : ℝ) +
                        (clo : ℝ) / (DropCert.C : ℝ) + (clo : ℝ) / (DropCert.C : ℝ)) := by
                      conv_lhs => rw [← Real.rpow_one (X : ℝ)]
                      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp
                    have hlt_r : (y.1 : ℝ) * (y.2.1 : ℝ) * (y.2.2 : ℝ) * (y.2.2 : ℝ) < (X : ℝ) := by
                      have h1 : ((y.1 * y.2.1 * y.2.2 * y.2.2 : ℕ) : ℝ) < (X : ℝ) := Nat.cast_lt.mpr hltX
                      push_cast at h1; exact h1
                    exact (lt_irrefl (X : ℝ)) (lt_of_le_of_lt hX_le (lt_trans hm hlt_r))
                  rw [hemp, Finset.sum_empty]
                rw [Finset.sum_eq_zero hzero]
              · rw [primeIoc_empty_of_ge (natPowX_mono hX1 (by omega)), Finset.sum_empty]
          have hqsum := Finset.sum_le_sum hqcell
          rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum] at hqsum
          linarith
        have hmain' : ∑ y ∈ S_qgt, siftSum oneWeight X (y.1 * y.2.1 * y.2.2) y.2.2 ≤
            (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) *
              ((((∑ ib ∈ Finset.range 32,
                let b0 := DropCert.gridPt blo bhi 32 ib
                let b1 := DropCert.gridPt blo bhi 32 (ib + 1)
                let clo := b0
                let chi := (DropCert.C - a0 - b0 + 1) / 2
                if b0 < b1 ∧ clo < chi then
                  let lab := DropCert.mulV (DropCert.logUbN a0 a1) (DropCert.logUbN b0 b1)
                  let excls := DropCert.exclPair 0 0 ++ DropCert.exclPair a0 a1 ++
                    DropCert.exclPair b0 b1 ++ DropCert.exclPair (a0 + b0) (a1 + b1)
                  let ivs := DropCert.subIvs [(clo, chi)] excls
                  DropCert.sumList (fun iv =>
                    let m := (iv.1 + iv.2) / 2
                    DropCert.mulV lab (DropCert.lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
                    DropCert.mulV lab (DropCert.lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2))) ivs
                else 0) : ℕ) : ℝ) / (DropCert.V : ℝ)) := by
          simpa only [← mul_div_assoc] using hmain
        exact le_trans hsplit_q (add_le_add hmain' htail_q)
      · simp only [hb_lt, ↓reduceIte, Nat.cast_zero, zero_div, mul_zero, zero_add]
        have hemp : S_qgt = ∅ := by
          ext y; simp only [S_qgt, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hyc, hqgt⟩
          have hqb := hq_bounds y (Finset.mem_filter.mp hyc).1 (Finset.mem_filter.mp hyc).2
          have := natPowX_mono hX1 (by omega : bhi ≤ blo); omega
        rw [hemp, Finset.sum_empty, zero_add] at hsplit_q
        exact le_trans hsplit_q htail_q
    · rw [primeIoc_empty_of_ge (natPowX_mono hX1 (by omega)), Finset.sum_empty]
      have := env.hη; positivity
  have hsumP := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsumP
  have htot : ∑ ia ∈ Finset.range 96, DropCert.cellU34 ia = DropCert.totalU34 := by
    unfold DropCert.totalU34
    simp only [DropCert.sumPow2_eq_finset_sum]
    have h5 : (2 : ℕ) ^ 5 = 32 := by norm_num
    rw [h5]
    have h32a : 0 + 32 = 32 := rfl
    have h64a : 32 + 32 = 64 := rfl
    have h96a : 64 + 32 = 96 := rfl
    rw [h32a, h64a, h96a]
    rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 32) (by omega : 32 ≤ 64),
        Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 64) (by omega : 64 ≤ 96),
        Nat.Ico_zero_eq_range]
  have hcastP : ∑ ia ∈ Finset.range 96,
      (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.cellU34 ia : ℝ) / (DropCert.V : ℝ)) =
      (1 + η) ^ 4 * ((X : ℝ) / Real.log (X : ℝ)) * ((DropCert.totalU34 : ℝ) / (DropCert.V : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, htot]
  push_cast at hsumP
  linarith

end Region34

end Maynard2019PrimesMissingDecimalDigit

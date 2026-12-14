import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1MinorantMain

/-!
`Part1MinorantLoss`: Componentwise `q`-free main-term boundary and truncation loss bounds
for `wGapSmooth`, `wStep1T2`, `wT2Lo*`, `wT2Hi*`, and `wUnf`.
-/

namespace MaynardPascadi.Part1MinorantLoss

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part1Fund
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Harman
open MaynardPascadi.Part1ModClean
open MaynardPascadi.Part1MinorantChar
open MaynardPascadi.Part1MinorantAp
open MaynardPascadi.Part1MinorantDef
open MaynardPascadi.Part1MinorantMain

noncomputable section

/-! ### 1. Component-by-component main-term loss bounds -/

/-- `wGapSmooth` total sum over `Icc 1 (hNmax x)` is bounded by `3×` the sharp Selberg sum
matching `step1_gap1B_selberg_sum_le` and `gap_leaves_selberg_sum_le`! -/
lemma sum_wGapSmooth_le {x δ : ℝ} (hp : HarmanParamsOk x δ)
    {P_all : Finset ℕ} (hP_sub : P_all ⊆ Finset.Icc (hYlo x δ + 1) (hYhi x δ)) :
    (∑ n ∈ Finset.Icc 1 (hNmax x), wGapSmooth x δ P_all n) ≤
      3 * ∑ p ∈ P_all, ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / p) + 3), selbergWeight (hRsel x) m := by
  have hYlo_pos : (0 : ℝ) < (hYlo x δ : ℝ) := by
    have : 1 ≤ hYlo x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega
    exact_mod_cast this
  have hpart : P_all = (Finset.range (hJgap x)).biUnion (fun j => gapPbox x δ P_all j) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, gapPbox, Finset.mem_filter]
    constructor
    · intro hp_mem
      have hpI := Finset.mem_Icc.mp (hP_sub hp_mem)
      have hp_cov : p ∈ Finset.Icc (⌊(hYlo x δ : ℝ)⌋₊ + 1) (⌊gPt (hYlo x δ : ℝ) (1 / 10) (hJgap x)⌋₊) := by
        rw [Nat.floor_natCast]
        exact Finset.mem_Icc.mpr ⟨hpI.1, hpI.2.trans (hJgap_covers hp)⟩
      rw [← gGrid_biUnion_eq hYlo_pos.le (by norm_num)] at hp_cov
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp_cov
      exact ⟨j, Finset.mem_range.mp hj, hp_mem, Finset.mem_Icc.mp hpj⟩
    · rintro ⟨_, _, hp_mem, _⟩; exact hp_mem
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (hJgap x)) : Set ℕ) (fun j => gapPbox x δ P_all j) := by
    intro j₁ hj1 j₂ hj2 hne
    exact (gGrid_pairwiseDisjoint hYlo_pos.le (by norm_num) (hJgap x) hj1 hj2 hne).mono
      (fun p hp_m => Finset.mem_Icc.mpr (Finset.mem_filter.mp hp_m).2)
      (fun p hp_m => Finset.mem_Icc.mpr (Finset.mem_filter.mp hp_m).2)
  unfold wGapSmooth
  rw [Finset.sum_comm]
  conv_rhs => rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp_box => ?_
  obtain ⟨hp_all, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hp_box
  have hpI := Finset.mem_Icc.mp (hP_sub hp_all)
  have hp_pos : 1 ≤ p := by omega
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  -- Rewrite `n = p * m` (`m ∈ Icc 1 (hNmax x / p)`):
  have hbm : (∑ n ∈ Finset.Icc 1 (hNmax x),
        if p ∣ n then selbergWeight (hRsel x) (n / p) * smoothCover (gapJset x δ j) (n / p) else 0) =
      ∑ m ∈ Finset.Icc 1 (hNmax x / p), selbergWeight (hRsel x) m * smoothCover (gapJset x δ j) m := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hpn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hnI
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpn) hp_pos, Nat.div_le_div_right hnM⟩
    · intro n₁ h1 n₂ h2 heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
    · intro m hm
      obtain ⟨hm1, hmU⟩ := Finset.mem_Icc.mp hm
      refine ⟨p * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp_pos hm1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp_pos).mp hmU⟩, dvd_mul_right p m⟩,
        Nat.mul_div_cancel_left m hp_pos⟩
    · intro _ _; rfl
  rw [hbm]
  -- Every `m` with `smoothCover (gapJset x δ j) m ≠ 0` satisfies `m ≤ 3 * (hNhi x / p) + 3`:
  have hsupp_m : ∀ m ∈ Finset.Icc 1 (hNmax x / p), 3 * (hNhi x / p) + 3 < m →
      smoothCover (gapJset x δ j) m = 0 := fun m _ hm_gt => by
    set j_hi := Nat.log 2 (max 1 ⌊(hNhi x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) j⌋₊)
    refine smoothCover_eq_zero_of_gt (j_hi := j_hi) (fun k hk => (Finset.mem_Icc.mp hk).2) ?_
    have hpow_le : (2 : ℝ) ^ j_hi ≤ (max 1 ⌊(hNhi x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) j⌋₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by positivity : max 1 ⌊(hNhi x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) j⌋₊ ≠ 0)
    have hp_le_pt : (p : ℝ) ≤ (11 / 10 : ℝ) * gPt (hYlo x δ : ℝ) (1 / 10) j := by
      have h1 : (p : ℝ) ≤ gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) :=
        (by exact_mod_cast hp_hi : (p : ℝ) ≤ (gHi (hYlo x δ : ℝ) (1 / 10) j : ℝ)).trans
          (Nat.floor_le (gPt_pos hYlo_pos (by norm_num) _).le)
      have h2 : gPt (hYlo x δ : ℝ) (1 / 10) (j + 1) = (11 / 10 : ℝ) * gPt (hYlo x δ : ℝ) (1 / 10) j := by
        unfold gPt; rw [pow_succ]; ring
      linarith only [h1, h2]
    have hratio : (hNhi x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) j ≤ (11 / 10 : ℝ) * ((hNhi x : ℝ) / (p : ℝ)) := by
      rw [div_le_iff₀ (gPt_pos hYlo_pos (by norm_num) j)]
      have h1 : (hNhi x : ℝ) = ((hNhi x : ℝ) / (p : ℝ)) * (p : ℝ) := (div_mul_cancel₀ _ hp_posR.ne').symm
      calc (hNhi x : ℝ) = ((hNhi x : ℝ) / (p : ℝ)) * (p : ℝ) := h1
        _ ≤ ((hNhi x : ℝ) / (p : ℝ)) * ((11 / 10 : ℝ) * gPt (hYlo x δ : ℝ) (1 / 10) j) :=
            mul_le_mul_of_nonneg_left hp_le_pt (by positivity)
        _ = (11 / 10 : ℝ) * ((hNhi x : ℝ) / (p : ℝ)) * gPt (hYlo x δ : ℝ) (1 / 10) j := by ring
    have hdiv_lt : (hNhi x : ℝ) / (p : ℝ) < ((hNhi x / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp_posR]
      have h1 : hNhi x < (hNhi x / p + 1) * p := by
        have := Nat.lt_div_mul_add hp_pos (a := hNhi x); linarith
      have hcast : (hNhi x : ℝ) < (((hNhi x / p + 1) * p : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at hcast; linarith only [hcast]
    have hmax_le : (max 1 ⌊(hNhi x : ℝ) / gPt (hYlo x δ : ℝ) (1 / 10) j⌋₊ : ℝ) ≤
        max 1 ((11 / 10 : ℝ) * (((hNhi x / p : ℕ) : ℝ) + 1)) := by
      exact max_le_max_left 1 ((Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (gPt_pos hYlo_pos (by norm_num) j).le)).trans (hratio.trans (by linarith only [hdiv_lt])))
    have hm_gtR : 3 * ((hNhi x / p : ℕ) : ℝ) + 3 < (m : ℝ) := by exact_mod_cast hm_gt
    have h52 : (5 / 2 : ℝ) * (2 : ℝ) ^ j_hi ≤ 3 * ((hNhi x / p : ℕ) : ℝ) + 3 := by
      have h1 : (5 / 2 : ℝ) * max 1 ((11 / 10 : ℝ) * (((hNhi x / p : ℕ) : ℝ) + 1)) ≤ 3 * ((hNhi x / p : ℕ) : ℝ) + 3 := by
        rcases max_cases (1 : ℝ) ((11 / 10 : ℝ) * (((hNhi x / p : ℕ) : ℝ) + 1)) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; have : (0 : ℝ) ≤ ((hNhi x / p : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
        · rw [heq]; have : (0 : ℝ) ≤ ((hNhi x / p : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
      exact (mul_le_mul_of_nonneg_left (hpow_le.trans hmax_le) (by norm_num)).trans h1
    linarith only [h52, hm_gtR]
  have hsub_le : (∑ m ∈ Finset.Icc 1 (hNmax x / p), selbergWeight (hRsel x) m * smoothCover (gapJset x δ j) m) ≤
      ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / p) + 3), 3 * selbergWeight (hRsel x) m := by
    have hfilt : (∑ m ∈ Finset.Icc 1 (hNmax x / p), selbergWeight (hRsel x) m * smoothCover (gapJset x δ j) m) =
        ∑ m ∈ (Finset.Icc 1 (hNmax x / p)).filter (fun m => m ≤ 3 * (hNhi x / p) + 3),
          selbergWeight (hRsel x) m * smoothCover (gapJset x δ j) m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases hle : m ≤ 3 * (hNhi x / p) + 3
      · rw [ite_eq_left hle]
      · rw [ite_eq_right hle, hsupp_m m hm (by omega), mul_zero]
    rw [hfilt]
    have hsub : (Finset.Icc 1 (hNmax x / p)).filter (fun m => m ≤ 3 * (hNhi x / p) + 3) ⊆
        Finset.Icc 1 (3 * (hNhi x / p) + 3) := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩
    calc _ ≤ ∑ m ∈ (Finset.Icc 1 (hNmax x / p)).filter (fun m => m ≤ 3 * (hNhi x / p) + 3),
              3 * selbergWeight (hRsel x) m := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            calc selbergWeight (hRsel x) m * smoothCover (gapJset x δ j) m
                ≤ selbergWeight (hRsel x) m * 3 := mul_le_mul_of_nonneg_left (smoothCover_le_three _ hm1) (selbergWeight_nonneg _ _)
              _ = 3 * selbergWeight (hRsel x) m := mul_comm _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by norm_num) (selbergWeight_nonneg _ _)
  exact hsub_le.trans_eq (Finset.mul_sum _ _ _).symm

/-- Unified `(1 + η)` geometric-box boundary loss for a fixed integer `d ∈ (gPt B η j, gPt B η (j + 1)]`:
missed `m`'s in the strict-interior (`+`) interval. -/
lemma box_endpoint_overhang_even {B η : ℝ} {Nlo Nhi d j : ℕ}
    (hB : 0 < B) (hη : 0 < η) (hNlo_le : Nlo ≤ Nhi)
    (hd_gt : gPt B η j < (d : ℝ)) (hd_le : (d : ℝ) ≤ gPt B η (j + 1)) :
    (((Finset.Icc (Nlo / d + 1) (Nhi / d)).filter
      (fun m => m ≤ ⌊(Nlo : ℝ) / gPt B η j⌋₊ ∨ ⌊(Nhi : ℝ) / gPt B η (j + 1)⌋₊ < m)).card : ℝ) ≤
      2 * η * ((Nhi : ℝ) / (d : ℝ)) + 2 := by
  have hd_posR : (0 : ℝ) < (d : ℝ) := lt_trans (gPt_pos hB hη.le j) hd_gt
  have hd_pos : 0 < d := by exact_mod_cast hd_posR
  have hpt_step : gPt B η (j + 1) = (1 + η) * gPt B η j := by unfold gPt; rw [pow_succ]; ring
  set S1 := Finset.Icc (Nlo / d + 1) ⌊(Nlo : ℝ) / gPt B η j⌋₊
  set S2 := Finset.Icc (⌊(Nhi : ℝ) / gPt B η (j + 1)⌋₊ + 1) (Nhi / d)
  have hsub : (Finset.Icc (Nlo / d + 1) (Nhi / d)).filter
      (fun m => m ≤ ⌊(Nlo : ℝ) / gPt B η j⌋₊ ∨ ⌊(Nhi : ℝ) / gPt B η (j + 1)⌋₊ < m) ⊆ S1 ∪ S2 := by
    intro m hm
    obtain ⟨hmI, h1 | h2⟩ := Finset.mem_filter.mp hm
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hmI).2⟩)
  have hS1 : (S1.card : ℝ) ≤ η * ((Nhi : ℝ) / (d : ℝ)) + 1 := by
    by_cases hle : Nlo / d ≤ ⌊(Nlo : ℝ) / gPt B η j⌋₊
    · have hc : S1.card = ⌊(Nlo : ℝ) / gPt B η j⌋₊ - Nlo / d := by dsimp only [S1]; rw [Nat.card_Icc]; omega
      rw [hc, Nat.cast_sub hle]
      have h1 : (⌊(Nlo : ℝ) / gPt B η j⌋₊ : ℝ) ≤ (Nlo : ℝ) / gPt B η j :=
        Nat.floor_le (div_nonneg (Nat.cast_nonneg Nlo) (gPt_pos hB hη.le j).le)
      have h2 : (Nlo : ℝ) / (d : ℝ) - 1 < ((Nlo / d : ℕ) : ℝ) := by
        have hlt : (Nlo : ℝ) / (d : ℝ) < ((Nlo / d : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hd_posR]
          have hltN : Nlo < (Nlo / d + 1) * d := by have := Nat.lt_div_mul_add hd_pos (a := Nlo); linarith
          have hcast : (Nlo : ℝ) < (((Nlo / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hltN
          push_cast at hcast; linarith only [hcast]
        linarith only [hlt]
      have hdiff : (Nlo : ℝ) / gPt B η j - (Nlo : ℝ) / (d : ℝ) ≤ η * ((Nlo : ℝ) / (d : ℝ)) := by
        have hrat : (1 : ℝ) / gPt B η j ≤ (1 + η) / (d : ℝ) := by
          rw [div_le_div_iff₀ (gPt_pos hB hη.le j) hd_posR, one_mul]; linarith only [hd_le, hpt_step]
        have := mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg Nlo)
        have hL : (Nlo : ℝ) * (1 / gPt B η j) = (Nlo : ℝ) / gPt B η j := by ring
        have hR : (Nlo : ℝ) * ((1 + η) / (d : ℝ)) = (1 + η) * ((Nlo : ℝ) / (d : ℝ)) := by ring
        linarith only [this, hL, hR]
      have hN : (Nlo : ℝ) / (d : ℝ) ≤ (Nhi : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hNlo_le) hd_posR.le
      nlinarith only [h1, h2, hdiff, hN, hη]
    · have hc : S1.card = 0 := by dsimp only [S1]; rw [Nat.card_Icc]; omega
      rw [hc, Nat.cast_zero]; positivity
  have hS2 : (S2.card : ℝ) ≤ η * ((Nhi : ℝ) / (d : ℝ)) + 1 := by
    by_cases hle : ⌊(Nhi : ℝ) / gPt B η (j + 1)⌋₊ ≤ Nhi / d
    · have hc : S2.card = Nhi / d - ⌊(Nhi : ℝ) / gPt B η (j + 1)⌋₊ := by dsimp only [S2]; rw [Nat.card_Icc]; omega
      rw [hc, Nat.cast_sub hle]
      have h1 : ((Nhi / d : ℕ) : ℝ) ≤ (Nhi : ℝ) / (d : ℝ) := Nat.cast_div_le
      have h2 : (Nhi : ℝ) / gPt B η (j + 1) - 1 < (⌊(Nhi : ℝ) / gPt B η (j + 1)⌋₊ : ℝ) := by
        linarith only [Nat.lt_floor_add_one ((Nhi : ℝ) / gPt B η (j + 1))]
      have hdiff : (Nhi : ℝ) / (d : ℝ) - (Nhi : ℝ) / gPt B η (j + 1) ≤ η * ((Nhi : ℝ) / (d : ℝ)) := by
        have h1' : (Nhi : ℝ) / gPt B η (j + 1) ≥ (Nhi : ℝ) / ((1 + η) * (d : ℝ)) := by
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg Nhi) (gPt_pos hB hη.le (j + 1)) ?_
          rw [hpt_step]; exact mul_le_mul_of_nonneg_left hd_gt.le (by linarith)
        have h2' : (Nhi : ℝ) / (d : ℝ) - (Nhi : ℝ) / ((1 + η) * (d : ℝ)) =
            (η / (1 + η)) * ((Nhi : ℝ) / (d : ℝ)) := by field_simp [hd_posR.ne', (by linarith : (1 : ℝ) + η ≠ 0)]; ring
        have h3' : η / (1 + η) ≤ η := div_le_self hη.le (by linarith)
        have h4' := mul_le_mul_of_nonneg_right h3' (by positivity : 0 ≤ (Nhi : ℝ) / (d : ℝ))
        linarith only [h1', h2', h4']
      linarith only [h1, h2, hdiff]
    · have hc : S2.card = 0 := by dsimp only [S2]; rw [Nat.card_Icc]; omega
      rw [hc, Nat.cast_zero]; positivity
  calc (((Finset.Icc (Nlo / d + 1) (Nhi / d)).filter _).card : ℝ)
      ≤ ((S1 ∪ S2).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast Finset.card_union_le S1 S2
    _ ≤ 2 * η * ((Nhi : ℝ) / (d : ℝ)) + 2 := by linarith only [hS1, hS2]

/-- Unified `(1 + η)` geometric-box boundary loss for a fixed integer `d ∈ (gPt B η j, gPt B η (j + 1)]`:
extra `m`'s in the outer-covering (`-`) interval outside `(Nlo / d, Nhi / d]`. -/
lemma box_endpoint_overhang_odd {B η : ℝ} {Nlo Nhi d j : ℕ}
    (hB : 0 < B) (hη : 0 < η) (hNlo_le : Nlo ≤ Nhi)
    (hd_gt : gPt B η j < (d : ℝ)) (hd_le : (d : ℝ) ≤ gPt B η (j + 1)) :
    (((Finset.Icc ⌊(Nlo : ℝ) / gPt B η (j + 1)⌋₊ ⌊(Nhi : ℝ) / gPt B η j⌋₊).filter
      (fun m => m ≤ Nlo / d ∨ Nhi / d < m)).card : ℝ) ≤
      2 * η * ((Nhi : ℝ) / (d : ℝ)) + 4 := by
  have hd_posR : (0 : ℝ) < (d : ℝ) := lt_trans (gPt_pos hB hη.le j) hd_gt
  have hd_pos : 0 < d := by exact_mod_cast hd_posR
  have hpt_step : gPt B η (j + 1) = (1 + η) * gPt B η j := by unfold gPt; rw [pow_succ]; ring
  set S1 := Finset.Icc ⌊(Nlo : ℝ) / gPt B η (j + 1)⌋₊ (Nlo / d)
  set S2 := Finset.Icc (Nhi / d + 1) ⌊(Nhi : ℝ) / gPt B η j⌋₊
  have hsub : (Finset.Icc ⌊(Nlo : ℝ) / gPt B η (j + 1)⌋₊ ⌊(Nhi : ℝ) / gPt B η j⌋₊).filter
      (fun m => m ≤ Nlo / d ∨ Nhi / d < m) ⊆ S1 ∪ S2 := by
    intro m hm
    obtain ⟨hmI, h1 | h2⟩ := Finset.mem_filter.mp hm
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hmI).2⟩)
  have hS1 : (S1.card : ℝ) ≤ η * ((Nhi : ℝ) / (d : ℝ)) + 2 := by
    by_cases hle : ⌊(Nlo : ℝ) / gPt B η (j + 1)⌋₊ ≤ Nlo / d
    · have hc : S1.card = Nlo / d + 1 - ⌊(Nlo : ℝ) / gPt B η (j + 1)⌋₊ := by dsimp only [S1]; rw [Nat.card_Icc]
      have hle' : ⌊(Nlo : ℝ) / gPt B η (j + 1)⌋₊ ≤ Nlo / d + 1 := by omega
      rw [hc, Nat.cast_sub hle', Nat.cast_add, Nat.cast_one]
      have h1 : ((Nlo / d : ℕ) : ℝ) ≤ (Nlo : ℝ) / (d : ℝ) := Nat.cast_div_le
      have h2 : (Nlo : ℝ) / gPt B η (j + 1) - 1 < (⌊(Nlo : ℝ) / gPt B η (j + 1)⌋₊ : ℝ) := by
        linarith only [Nat.lt_floor_add_one ((Nlo : ℝ) / gPt B η (j + 1))]
      have hdiff : (Nlo : ℝ) / (d : ℝ) - (Nlo : ℝ) / gPt B η (j + 1) ≤ η * ((Nlo : ℝ) / (d : ℝ)) := by
        have h1' : (Nlo : ℝ) / gPt B η (j + 1) ≥ (Nlo : ℝ) / ((1 + η) * (d : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg Nlo) (gPt_pos hB hη.le (j + 1))
            (by rw [hpt_step]; exact mul_le_mul_of_nonneg_left hd_gt.le (by linarith))
        have h2' : (Nlo : ℝ) / (d : ℝ) - (Nlo : ℝ) / ((1 + η) * (d : ℝ)) =
            (η / (1 + η)) * ((Nlo : ℝ) / (d : ℝ)) := by field_simp [hd_posR.ne', (by linarith : (1 : ℝ) + η ≠ 0)]; ring
        have h3' := mul_le_mul_of_nonneg_right (div_le_self hη.le (by linarith : (1 : ℝ) ≤ 1 + η)) (by positivity : 0 ≤ (Nlo : ℝ) / (d : ℝ))
        linarith only [h1', h2', h3']
      have hN : (Nlo : ℝ) / (d : ℝ) ≤ (Nhi : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hNlo_le) hd_posR.le
      nlinarith only [h1, h2, hdiff, hN, hη]
    · have hc : S1.card = 0 := by dsimp only [S1]; rw [Nat.card_Icc]; omega
      rw [hc, Nat.cast_zero]; positivity
  have hS2 : (S2.card : ℝ) ≤ η * ((Nhi : ℝ) / (d : ℝ)) + 2 := by
    by_cases hle : Nhi / d ≤ ⌊(Nhi : ℝ) / gPt B η j⌋₊
    · have hc : S2.card = ⌊(Nhi : ℝ) / gPt B η j⌋₊ - Nhi / d := by dsimp only [S2]; rw [Nat.card_Icc]; omega
      rw [hc, Nat.cast_sub hle]
      have h1 : (⌊(Nhi : ℝ) / gPt B η j⌋₊ : ℝ) ≤ (Nhi : ℝ) / gPt B η j :=
        Nat.floor_le (div_nonneg (Nat.cast_nonneg Nhi) (gPt_pos hB hη.le j).le)
      have h2 : (Nhi : ℝ) / (d : ℝ) - 1 < ((Nhi / d : ℕ) : ℝ) := by
        have hlt : (Nhi : ℝ) / (d : ℝ) < ((Nhi / d : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hd_posR]
          have hltN : Nhi < (Nhi / d + 1) * d := by have := Nat.lt_div_mul_add hd_pos (a := Nhi); linarith
          have hcast : (Nhi : ℝ) < (((Nhi / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hltN
          push_cast at hcast; linarith only [hcast]
        linarith only [hlt]
      have hdiff : (Nhi : ℝ) / gPt B η j - (Nhi : ℝ) / (d : ℝ) ≤ η * ((Nhi : ℝ) / (d : ℝ)) := by
        have hrat : (1 : ℝ) / gPt B η j ≤ (1 + η) / (d : ℝ) := by
          rw [div_le_div_iff₀ (gPt_pos hB hη.le j) hd_posR, one_mul]; linarith only [hd_le, hpt_step]
        have := mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg Nhi)
        have hL : (Nhi : ℝ) * (1 / gPt B η j) = (Nhi : ℝ) / gPt B η j := by ring
        have hR : (Nhi : ℝ) * ((1 + η) / (d : ℝ)) = (1 + η) * ((Nhi : ℝ) / (d : ℝ)) := by ring
        linarith only [this, hL, hR]
      linarith only [h1, h2, hdiff]
    · have hc : S2.card = 0 := by dsimp only [S2]; rw [Nat.card_Icc]; omega
      rw [hc, Nat.cast_zero]; positivity
  calc (((Finset.Icc ⌊(Nlo : ℝ) / gPt B η (j + 1)⌋₊ ⌊(Nhi : ℝ) / gPt B η j⌋₊).filter _).card : ℝ)
      ≤ ((S1 ∪ S2).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast Finset.card_union_le S1 S2
    _ ≤ 2 * η * ((Nhi : ℝ) / (d : ℝ)) + 4 := by linarith only [hS1, hS2]

/-- Narrow-interval prime-sieve boundary factor: for `P1 = gLo (hZ0 x) (hEta x) i` and
`P2 ≤ gHi (hZ0 x) (hEta x) i`, `((P2 - P1 : ℕ) : ℝ) / (P1 : ℝ) ≤ 2 * hEta x + 2 / (hZ0 x : ℝ)`. -/
lemma narrow_prime_ratio_le {x δ : ℝ} (hp : HarmanParamsOk x δ) (i : ℕ)
    {P2 : ℕ} (hP2 : P2 ≤ gHi (hZ0 x : ℝ) (hEta x) i) :
    let P1 := gLo (hZ0 x : ℝ) (hEta x) i
    ((P2 - P1 : ℕ) : ℝ) / (P1 : ℝ) ≤ 2 * hEta x + 2 / (hZ0 x : ℝ) := by
  dsimp only
  set P1 := gLo (hZ0 x : ℝ) (hEta x) i
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hη : 0 < hEta x := by unfold hEta; positivity
  have hZ0pos : (0 : ℝ) < (hZ0 x : ℝ) := by have := hp.hZ0_ge; exact_mod_cast (show 1 ≤ hZ0 x by omega)
  have hpt_ge_z0 : (hZ0 x : ℝ) ≤ gPt (hZ0 x : ℝ) (hEta x) i := by
    simpa [gPt] using gPt_mono hZ0pos.le hη.le (Nat.zero_le i)
  have hP1_ge_half : gPt (hZ0 x : ℝ) (hEta x) i / 2 ≤ (P1 : ℝ) := by
    have h2 : (2 : ℝ) ≤ gPt (hZ0 x : ℝ) (hEta x) i := by
      have : (10000 : ℝ) ≤ (hZ0 x : ℝ) := by exact_mod_cast hp.hZ0_ge
      linarith only [this, hpt_ge_z0]
    dsimp only [P1, gLo]; linarith only [Nat.lt_floor_add_one (gPt (hZ0 x : ℝ) (hEta x) i), h2]
  have hP1_pos : (0 : ℝ) < (P1 : ℝ) := lt_of_lt_of_le (div_pos (gPt_pos hZ0pos hη.le i) (by norm_num)) hP1_ge_half
  by_cases hle : P1 ≤ P2
  · rw [Nat.cast_sub hle]
    have hP2_le : (P2 : ℝ) ≤ (1 + hEta x) * gPt (hZ0 x : ℝ) (hEta x) i := by
      have h1 : (P2 : ℝ) ≤ gPt (hZ0 x : ℝ) (hEta x) (i + 1) :=
        (by exact_mod_cast hP2 : (P2 : ℝ) ≤ _).trans (Nat.floor_le (gPt_pos hZ0pos hη.le _).le)
      have h2 : gPt (hZ0 x : ℝ) (hEta x) (i + 1) = (1 + hEta x) * gPt (hZ0 x : ℝ) (hEta x) i := by
        unfold gPt; rw [pow_succ]; ring
      linarith only [h1, h2]
    have hP1_gt : gPt (hZ0 x : ℝ) (hEta x) i - 1 < (P1 : ℝ) := by
      dsimp only [P1, gLo]; linarith only [Nat.lt_floor_add_one (gPt (hZ0 x : ℝ) (hEta x) i)]
    have hnum : (P2 : ℝ) - (P1 : ℝ) ≤ hEta x * gPt (hZ0 x : ℝ) (hEta x) i + 1 := by linarith only [hP2_le, hP1_gt]
    calc ((P2 : ℝ) - (P1 : ℝ)) / (P1 : ℝ)
        ≤ (hEta x * gPt (hZ0 x : ℝ) (hEta x) i + 1) / (gPt (hZ0 x : ℝ) (hEta x) i / 2) :=
          div_le_div₀ (add_nonneg (mul_nonneg hη.le (gPt_pos hZ0pos hη.le i).le) zero_le_one) hnum
            (div_pos (gPt_pos hZ0pos hη.le i) (by norm_num)) hP1_ge_half
      _ = 2 * hEta x + 2 / gPt (hZ0 x : ℝ) (hEta x) i := by
          field_simp [(gPt_pos hZ0pos hη.le i).ne']
      _ ≤ 2 * hEta x + 2 / (hZ0 x : ℝ) := by
          exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hZ0pos hpt_ge_z0)
  · have : P2 - P1 = 0 := by omega
    rw [this, Nat.cast_zero, zero_div]; positivity

/-- Step-1 Type II boundary loss bound: `≤ (1 / 1000) * x / Real.log x`! -/
lemma sum_wStep1T2_loss_le {x δ : ℝ} (hp : HarmanParamsOk x δ) :
    (∑ n ∈ Finset.Icc 1 (hNmax x), wStep1T2 x δ n) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
        ∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime,
          if p ∣ n then roughInd (p - 1) (n / p) else 0) ≤
      (1 / 1000 : ℝ) * x / Real.log x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hη : 0 < hEta x := by unfold hEta; positivity
  have hYapos : (0 : ℝ) < (hYa x δ : ℝ) := by
    have : 1 ≤ hYa x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
    exact_mod_cast this
  have hpart : (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime =
      (Finset.range (hJgrid x)).biUnion (step1T2Nset x δ) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, step1T2Nset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpr⟩
      have hcov := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hYa x δ by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega))
        (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega : 1 ≤ hYlo x δ)
        (by have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
      have hmem : p ∈ Finset.Icc (⌊(hYa x δ : ℝ)⌋₊ + 1) (⌊gPt (hYa x δ : ℝ) (hEta x) (hJgrid x)⌋₊) := by
        rw [Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hcov⟩
      rw [← gGrid_biUnion_eq hYapos.le hη.le] at hmem
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨j, Finset.mem_range.mp hj, ⟨(Finset.mem_Icc.mp hpj).1, le_min hhi (Finset.mem_Icc.mp hpj).2⟩, hpr⟩
    · rintro ⟨j, _, ⟨h1, h2⟩, hpr⟩
      have h0 : hYa x δ ≤ gLo (hYa x δ : ℝ) (hEta x) j := by
        simpa [gLo, gPt] using gLo_mono hYapos.le hη.le (Nat.zero_le j)
      exact ⟨⟨by omega, h2.trans (min_le_left _ _)⟩, hpr⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ) (step1T2Nset x δ) := fun j₁ hj1 j₂ hj2 hne =>
    (gGrid_pairwiseDisjoint hYapos.le hη.le (hJgrid x) hj1 hj2 hne).mono
      (fun p hm => by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1; exact Finset.mem_Icc.mpr ⟨h1, h2.trans (min_le_right _ _)⟩)
      (fun p hm => by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1; exact Finset.mem_Icc.mpr ⟨h1, h2.trans (min_le_right _ _)⟩)
  -- Evaluate LHS as `∑ j, ∑ p ∈ step1T2Nset j, (extra m's in step1T2Mset j)`:
  have hL : (∑ n ∈ Finset.Icc 1 (hNmax x), wStep1T2 x δ n) =
      ∑ j ∈ Finset.range (hJgrid x), ∑ p ∈ step1T2Nset x δ j,
        ∑ m ∈ step1T2Mset x δ j, if m * p ∈ Finset.Icc 1 (hNmax x) then (1 : ℝ) else 0 := by
    unfold wStep1T2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have hsw : (∑ m ∈ step1T2Mset x δ j, ∑ n ∈ Finset.Icc 1 (hNmax x), ∑ p ∈ step1T2Nset x δ j,
          if m * p = n then (1 : ℝ) else 0) =
        ∑ p ∈ step1T2Nset x δ j, ∑ m ∈ step1T2Mset x δ j, ∑ n ∈ Finset.Icc 1 (hNmax x),
          if m * p = n then (1 : ℝ) else 0 := by
      calc _ = ∑ m ∈ step1T2Mset x δ j, ∑ p ∈ step1T2Nset x δ j, ∑ n ∈ Finset.Icc 1 (hNmax x),
                if m * p = n then (1 : ℝ) else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m * p ∈ Finset.Icc 1 (hNmax x)
    · rw [ite_eq_left hm, Finset.sum_eq_single (m * p)]
      · simp
      · intro n _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot; exact absurd hm hnot
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun n hn => ite_eq_right fun h => hm (by rwa [h])
  have hR : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
        ∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime,
          if p ∣ n then roughInd (p - 1) (n / p) else 0) =
      ∑ j ∈ Finset.range (hJgrid x), ∑ p ∈ step1T2Nset x δ j,
        (((Finset.Icc (hNlo x / p + 1) (hNhi x / p)).filter Nat.Prime).card : ℝ) := by
    rw [Finset.sum_comm, hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun p hp_box => ?_
    have hp_all : p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime := by
      rw [hpart]; exact Finset.mem_biUnion.mpr ⟨j, hj, hp_box⟩
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp_all).2
    have hrew : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), if p ∣ n then roughInd (p - 1) (n / p) else 0) =
        ∑ n ∈ (Finset.Icc (hNlo x + 1) (hNhi x)).filter (fun n => p ∣ n ∧ (n / p).Prime), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hpn : p ∣ n
      · rw [ite_eq_left hpn, roughInd_step1T2_eq_prime hp hn hp_all hpn]
        exact if_congr (by simp [hpn]) rfl rfl
      · rw [ite_eq_right hpn, ite_eq_right (fun h => hpn h.1)]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
    refine Finset.card_bij (fun n _ => n / p) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hpn, hm_pr⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
      have h1 : hNlo x / p < n / p := by
        have hlt : hNlo x < (n / p) * p := by rw [Nat.div_mul_cancel hpn]; omega
        exact (Nat.div_lt_iff_lt_mul hp_pr.pos).mpr hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hnhi⟩, hm_pr⟩
    · intro n₁ h1 n₂ h2 heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2.1, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2.1, heq]
    · intro m hm
      obtain ⟨hmI, hm_pr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hmI
      have hgt : hNlo x < p * m := by
        have := (Nat.div_lt_iff_lt_mul hp_pr.pos).mp (show hNlo x / p < m by omega); linarith
      have hle : p * m ≤ hNhi x := by
        have := (Nat.le_div_iff_mul_le hp_pr.pos).mp hmhi; linarith
      exact ⟨p * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, dvd_mul_right p m,
        by rwa [Nat.mul_div_cancel_left m hp_pr.pos]⟩, Nat.mul_div_cancel_left m hp_pr.pos⟩
  rw [hL, hR, ← Finset.sum_sub_distrib]
  have hper_jp : ∀ j ∈ Finset.range (hJgrid x), ∀ p ∈ step1T2Nset x δ j,
      (∑ m ∈ step1T2Mset x δ j, if m * p ∈ Finset.Icc 1 (hNmax x) then (1 : ℝ) else 0) -
        (((Finset.Icc (hNlo x / p + 1) (hNhi x / p)).filter Nat.Prime).card : ℝ) ≤
      2 * hEta x * ((hNhi x : ℝ) / (p : ℝ)) + 4 := fun j hj p hp_box => by
    obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp_box
    obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp hpI
    have hp_gt : gPt (hYa x δ : ℝ) (hEta x) j < (p : ℝ) := by
      have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_lo
      unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYa x δ : ℝ) (hEta x) j), h1]
    have hp_le : (p : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
      (by exact_mod_cast (hp_hi.trans (min_le_right _ _)) : (p : ℝ) ≤ _).trans
        (Nat.floor_le (gPt_pos hYapos hη.le _).le)
    have h1 : (∑ m ∈ step1T2Mset x δ j, if m * p ∈ Finset.Icc 1 (hNmax x) then (1 : ℝ) else 0) ≤
        ((step1T2Mset x δ j).card : ℝ) := by
      calc _ ≤ ∑ _m ∈ step1T2Mset x δ j, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub_in : (Finset.Icc (hNlo x / p + 1) (hNhi x / p)).filter Nat.Prime ⊆ step1T2Mset x δ j := by
      intro m hm
      obtain ⟨hmI, hm_pr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hmI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hm_pr⟩
      · refine Nat.floor_le_of_le ((div_le_iff₀ (gPt_pos hYapos hη.le _)).mpr ?_)
        have hgt : hNlo x < m * p := (Nat.div_lt_iff_lt_mul hp_pr.pos).mp (by omega)
        have hcast : (hNlo x : ℝ) ≤ (m : ℝ) * (p : ℝ) := by exact_mod_cast hgt.le
        exact hcast.trans (mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg m))
      · refine Nat.le_floor ((le_div_iff₀ (gPt_pos hYapos hη.le j)).mpr ?_)
        have hle : m * p ≤ hNhi x := (Nat.le_div_iff_mul_le hp_pr.pos).mp hmhi
        have hcast : (m : ℝ) * (p : ℝ) ≤ (hNhi x : ℝ) := by exact_mod_cast hle
        exact (mul_le_mul_of_nonneg_left hp_gt.le (Nat.cast_nonneg m)).trans hcast
    have hdiff_sub : step1T2Mset x δ j \ (Finset.Icc (hNlo x / p + 1) (hNhi x / p)).filter Nat.Prime ⊆
        (Finset.Icc ⌊(hNlo x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) (j + 1)⌋₊
          ⌊(hNhi x : ℝ) / gPt (hYa x δ : ℝ) (hEta x) j⌋₊).filter (fun m => m ≤ hNlo x / p ∨ hNhi x / p < m) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hmI, hm_pr⟩ := Finset.mem_filter.mp hm1
      refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
      by_contra hnot; push Not at hnot
      exact hm2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnot.2⟩, hm_pr⟩)
    have hcard_eq : ((step1T2Mset x δ j).card : ℝ) -
        (((Finset.Icc (hNlo x / p + 1) (hNhi x / p)).filter Nat.Prime).card : ℝ) =
        ((step1T2Mset x δ j \ (Finset.Icc (hNlo x / p + 1) (hNhi x / p)).filter Nat.Prime).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub_in, Nat.cast_sub (Finset.card_le_card hsub_in)]
    have hov := box_endpoint_overhang_odd hYapos hη hp.hNlo_lt_Nhi.le hp_gt hp_le
    have h2 : ((step1T2Mset x δ j \ (Finset.Icc (hNlo x / p + 1) (hNhi x / p)).filter Nat.Prime).card : ℝ) ≤
        2 * hEta x * ((hNhi x : ℝ) / (p : ℝ)) + 4 :=
      (Nat.cast_le.mpr (Finset.card_le_card hdiff_sub)).trans hov
    linarith only [h1, hcard_eq, h2]
  have hsum_le : (∑ j ∈ Finset.range (hJgrid x),
        ((∑ p ∈ step1T2Nset x δ j, ∑ m ∈ step1T2Mset x δ j, if m * p ∈ Finset.Icc 1 (hNmax x) then (1 : ℝ) else 0) -
         ∑ p ∈ step1T2Nset x δ j, (((Finset.Icc (hNlo x / p + 1) (hNhi x / p)).filter Nat.Prime).card : ℝ))) ≤
      ∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime, (2 * hEta x * ((hNhi x : ℝ) / (p : ℝ)) + 4) := by
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (hper_jp j hj)
  refine hsum_le.trans ?_
  have hYlo1 : 1 ≤ hYlo x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; omega
  have hsub_Ylo : (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime ⊆ Finset.Icc 1 (hYlo x δ) := fun p hp_m => by
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp_m).1; exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
  have hinv_sum : (∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime, (1 / (p : ℝ))) ≤
      Real.log x + 1 := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (hYlo x δ), (1 / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ylo fun _ _ _ => by positivity
      _ ≤ Real.log (hYlo x δ : ℝ) + 1 := sum_inv_Icc_le_log_add_one hYlo1
      _ ≤ Real.log x + 1 := add_le_add (Real.log_le_log (by exact_mod_cast hYlo1)
          ((Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]) (by linarith [hp.hδ0])).trans_eq (Real.rpow_one x)))) le_rfl
  have hcard_le : (((Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime).card : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    have hc : ((Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime).card ≤ hYlo x δ :=
      (Finset.card_le_card hsub_Ylo).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hc : _ ≤ (hYlo x δ : ℝ)).trans
      ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]) (by linarith [hp.hδ0])))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hrew : (∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime, 2 * hEta x * ((hNhi x : ℝ) / (p : ℝ))) =
      2 * hEta x * (hNhi x : ℝ) * ∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime, (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  have hT1 : 2 * hEta x * (hNhi x : ℝ) * (Real.log x + 1) ≤ (1 / 2000 : ℝ) * x / Real.log x := by
    have hNhi_le : (hNhi x : ℝ) ≤ x := Nat.floor_le hxpos.le
    unfold hEta
    have h1 : 2 * (1 / (Real.log x) ^ 3) * (hNhi x : ℝ) * (Real.log x + 1) ≤ 4 * x / (Real.log x) ^ 2 := by
      have hL1 : Real.log x + 1 ≤ 2 * Real.log x := by linarith
      calc 2 * (1 / (Real.log x) ^ 3) * (hNhi x : ℝ) * (Real.log x + 1)
          ≤ 2 * (1 / (Real.log x) ^ 3) * x * (2 * Real.log x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNhi_le (by positivity)) hL1 (by positivity) (by positivity)
        _ = 4 * x / (Real.log x) ^ 2 := by field_simp [(by linarith : Real.log x ≠ 0)]; ring
    have h2 : 4 * x / (Real.log x) ^ 2 ≤ (1 / 2000 : ℝ) * x / Real.log x := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hxL : 0 < x * Real.log x := by positivity
      nlinarith only [hlogx, hxL]
    exact h1.trans h2
  have hT2 : 4 * x ^ ((1 : ℝ) / 2) ≤ (1 / 2000 : ℝ) * x / Real.log x := by
    rw [le_div_iff₀ (by linarith)]
    have hsq : Real.log x ≤ x ^ ((1 : ℝ) / 4) := by
      have h1 : (Real.log x) ^ 6 ≤ x ^ ((1 : ℝ) / 10) := hp.hZ0_gt_log6.trans hp.hZ0_le
      have h2 : Real.log x ≤ (Real.log x) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
      exact (h2.trans h1).trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]) (by norm_num))
    have hx14 : (8000 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      calc (8000 : ℝ) ≤ Real.log x := by linarith
        _ ≤ x ^ ((1 : ℝ) / 4) := hsq
    calc 4 * x ^ ((1 : ℝ) / 2) * Real.log x ≤ 4 * x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (4 * x ^ ((1 : ℝ) / 4)) * (x ^ ((1 : ℝ) / 2) * 1) := by ring
      _ ≤ (1 / 2000 : ℝ) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 2) := by
          have : 4 * x ^ ((1 : ℝ) / 4) ≤ (1 / 2000 : ℝ) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) := by
            nlinarith only [hx14, (by positivity : (0 : ℝ) < x ^ ((1 : ℝ) / 4))]
          nlinarith only [this, (by positivity : (0 : ℝ) < x ^ ((1 : ℝ) / 2))]
      _ = (1 / 2000 : ℝ) * x := by
          rw [mul_assoc (1 / 2000 : ℝ), ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
  have h1 := mul_le_mul_of_nonneg_left hinv_sum (by positivity : 0 ≤ 2 * hEta x * (hNhi x : ℝ))
  have h2 := mul_le_mul_of_nonneg_right hcard_le (by norm_num : (0 : ℝ) ≤ 4)
  have hsplit : (1 / 2000 : ℝ) * x / Real.log x + (1 / 2000 : ℝ) * x / Real.log x = (1 / 1000 : ℝ) * x / Real.log x := by ring
  linarith only [h1, h2, hT1, hT2, hsplit]

/-- Unified boundary-loss bound for BOTH `Leaves_T2_lo` (`A_lo = hYa`, `A_hi = hYlo`) AND
`Leaves_T2_hi` (`A_lo = hYhi`, `A_hi = hYb`), even (`+`) interior boxes! -/
lemma sum_leaf_t2_even_loss_le {x δ : ℝ} (hp : HarmanParamsOk x δ)
    {A_lo A_hi : ℕ} (hAlo1 : 1 ≤ A_lo) (hA_lt : A_lo < A_hi) (hAhi_le : A_hi ≤ hYb x δ)
    (m_box : ℕ → ℕ → Finset ℕ)
    (hm_box : ∀ i j m, gLo (A_lo : ℝ) (hEta x) j < A_hi → (m ∈ m_box i j ↔
      ⌊(hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) j⌋₊ + 1 ≤ m ∧
      m ≤ ⌊(hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1)⌋₊ ∧
      (∀ p ∈ m.primeFactors, min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i) < p))) :
    let L_ev := (hLeaves x δ).filter (fun S => Even S.card ∧ A_lo < subsetProd S ∧ subsetProd S ≤ A_hi)
    let S_box := fun i j => (hLeaves x δ).filter (fun S =>
      Odd (subsetParent S).card ∧
      (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
        S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
      A_lo < subsetProd S ∧ subsetProd S ≤ A_hi ∧
      gLo (A_lo : ℝ) (hEta x) j < subsetProd S ∧
        subsetProd S ≤ min A_hi (gHi (A_lo : ℝ) (hEta x) j))
    (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
      ∑ S ∈ L_ev, if h : S.Nonempty then
        if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0 else 0) -
    (∑ n ∈ Finset.Icc 1 (hNmax x), ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
      ∑ d ∈ (S_box i j).image subsetProd, ∑ m ∈ m_box i j, if d * m = n then (1 : ℝ) else 0) ≤
      (1 / 1000 : ℝ) * x / Real.log x := by
  dsimp only
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]
  have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hη : 0 < hEta x := by unfold hEta; positivity
  have hZ0pos : (0 : ℝ) < (hZ0 x : ℝ) := by have := hp.hZ0_ge; exact_mod_cast (show 1 ≤ hZ0 x by omega)
  have hAlopos : (0 : ℝ) < (A_lo : ℝ) := Nat.cast_pos.mpr hAlo1
  set L_ev := (hLeaves x δ).filter (fun S => Even S.card ∧ A_lo < subsetProd S ∧ subsetProd S ≤ A_hi)
  set S_box : ℕ → ℕ → Finset (Finset ℕ) := fun i j => (hLeaves x δ).filter (fun S =>
    Odd (subsetParent S).card ∧
    (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
      S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
    A_lo < subsetProd S ∧ subsetProd S ≤ A_hi ∧
    gLo (A_lo : ℝ) (hEta x) j < subsetProd S ∧
      subsetProd S ≤ min A_hi (gHi (A_lo : ℝ) (hEta x) j))
  have hpart : L_ev = (Finset.range (hJgrid x)).biUnion fun i =>
      (Finset.range (hJgrid x)).biUnion fun j => S_box i j := by
    ext S; simp only [Finset.mem_biUnion, Finset.mem_range, L_ev, S_box, Finset.mem_filter]
    constructor
    · rintro ⟨hSL, hev, hlo, hhi⟩
      have hLeaf := (Finset.mem_filter.mp hSL).2
      have hSP := Finset.mem_powerset.mp (Finset.mem_filter.mp hSL).1
      have hne : S.Nonempty := hLeaf.1
      have hminI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hSP (Finset.min'_mem S hne))).1
      have hcovP := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hZ0 x by have := hp.hZ0_ge; omega))
        (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega : 1 ≤ hYa x δ)
        (by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
      have hcovA := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr hAlo1) (by omega : 1 ≤ A_hi)
        (by have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
      have hmP : S.min' hne ∈ (Finset.range (hJgrid x)).biUnion (fun i => Finset.Icc (gLo (hZ0 x : ℝ) (hEta x) i + 1) (gHi (hZ0 x : ℝ) (hEta x) i)) := by
        rw [gGrid_biUnion_eq hZ0pos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨hminI.1, hminI.2.trans hcovP⟩
      have hmA : subsetProd S ∈ (Finset.range (hJgrid x)).biUnion (fun j => Finset.Icc (gLo (A_lo : ℝ) (hEta x) j + 1) (gHi (A_lo : ℝ) (hEta x) j)) := by
        rw [gGrid_biUnion_eq hAlopos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hcovA⟩
      obtain ⟨i, hi, hPi⟩ := Finset.mem_biUnion.mp hmP
      obtain ⟨j, hj, hAj⟩ := Finset.mem_biUnion.mp hmA
      refine ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, hSL, (odd_parent_iff_even hne).mpr hev,
        fun h' => by rw [show S.min' h' = S.min' hne from rfl]; have := Finset.mem_Icc.mp hPi; exact ⟨by omega, le_min hminI.2 this.2⟩,
        hlo, hhi, by have := Finset.mem_Icc.mp hAj; omega, le_min hhi (Finset.mem_Icc.mp hAj).2⟩
    · rintro ⟨_, _, _, _, hSL, hpar, _, hlo, hhi, _, _⟩
      exact ⟨hSL, (odd_parent_iff_even (Finset.mem_filter.mp hSL).2.1).mp hpar, hlo, hhi⟩
  have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
      (fun i => (Finset.range (hJgrid x)).biUnion fun j => S_box i j) := by
    intro i₁ hi1 i₂ hi2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
    obtain ⟨_, _, hS1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, hS2⟩ := Finset.mem_biUnion.mp h2
    have hneS := (Finset.mem_filter.mp (Finset.mem_filter.mp hS1).1).2.1
    have h1m := (Finset.mem_filter.mp hS1).2.2.1 hneS; have h2m := (Finset.mem_filter.mp hS2).2.2.1 hneS
    exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hZ0pos.le hη.le (hJgrid x) hi1 hi2 hne)
      (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
      (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
  have hdisj_j : ∀ i, Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ) (fun j => S_box i j) :=
    fun i j₁ hj1 j₂ hj2 hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      have h1m := (Finset.mem_filter.mp h1).2.2.2.2.2; have h2m := (Finset.mem_filter.mp h2).2.2.2.2.2
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hAlopos.le hη.le (hJgrid x) hj1 hj2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
  -- Rewrite BOTH sums over `(i, j, S ∈ S_box i j)`!
  have hL_rew : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
        ∑ S ∈ L_ev, if h : S.Nonempty then
          if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0 else 0) =
      ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ S ∈ S_box i j,
        if h : S.Nonempty then
          (((Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
            (fun m => ∀ p ∈ m.primeFactors, S.min' h - 1 < p)).card : ℝ)
        else 0 := by
    rw [Finset.sum_comm, hpart, Finset.sum_biUnion hdisj_i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_biUnion (hdisj_j i)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S hS => ?_
    have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
    have hd_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    simp_rw [dite_eq_left hne]
    have hrew : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), if subsetProd S ∣ n then roughInd (S.min' hne - 1) (n / subsetProd S) else 0) =
        ∑ n ∈ (Finset.Icc (hNlo x + 1) (hNhi x)).filter (fun n => subsetProd S ∣ n ∧ ∀ p ∈ (n / subsetProd S).primeFactors, S.min' hne - 1 < p), (1 : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hdvd : subsetProd S ∣ n
      · rw [ite_eq_left hdvd]; unfold roughInd; exact if_congr (by simp [hdvd]) rfl rfl
      · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd h.1)]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
    refine Finset.card_bij (fun n _ => n / subsetProd S) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hdvd, hrough⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
      have h1 : hNlo x / subsetProd S < n / subsetProd S :=
        (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [Nat.div_mul_cancel hdvd]; omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hnhi⟩, hrough⟩
    · intro n₁ h1 n₂ h2 heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2.1, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2.1, heq]
    · intro m hm
      obtain ⟨hmI, hrough⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hmI
      have hgt : hNlo x < subsetProd S * m := by
        have := (Nat.div_lt_iff_lt_mul hd_pos).mp (show hNlo x / subsetProd S < m by omega); linarith
      have hle : subsetProd S * m ≤ hNhi x := by
        have := (Nat.le_div_iff_mul_le hd_pos).mp hmhi; linarith
      exact ⟨subsetProd S * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, dvd_mul_right _ m,
        by rwa [Nat.mul_div_cancel_left m hd_pos]⟩, Nat.mul_div_cancel_left m hd_pos⟩
  have hR_rew : (∑ n ∈ Finset.Icc 1 (hNmax x), ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
        ∑ d ∈ (S_box i j).image subsetProd, ∑ m ∈ m_box i j, if d * m = n then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ S ∈ S_box i j,
        ((m_box i j).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_image (by exact (subsetProd_injOn_hPa x δ).mono (fun S hS => (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1))]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_comm]
    obtain ⟨hSL, _, _, _, hhiS, hA1, hA2⟩ := Finset.mem_filter.mp hS
    have hhd_gt : gPt (A_lo : ℝ) (hEta x) j < (subsetProd S : ℝ) := by
      have h1 : (gLo (A_lo : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by exact_mod_cast hA1
      unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (A_lo : ℝ) (hEta x) j), h1]
    have hhd_le : (subsetProd S : ℝ) ≤ gPt (A_lo : ℝ) (hEta x) (j + 1) :=
      (by exact_mod_cast (hA2.trans (min_le_right _ _)) : (subsetProd S : ℝ) ≤ _).trans
        (Nat.floor_le (gPt_pos hAlopos hη.le _).le)
    have h1 : ∀ m ∈ m_box i j, (∑ n ∈ Finset.Icc 1 (hNmax x), if subsetProd S * m = n then (1 : ℝ) else 0) = 1 := fun m hm => by
      have hj_lt : gLo (A_lo : ℝ) (hEta x) j < A_hi := lt_of_lt_of_le hA1 hhiS
      have hm_props := (hm_box i j m hj_lt).mp hm
      have hdm_in : subsetProd S * m ∈ Finset.Icc 1 (hNmax x) := by
        refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hSL).1) (by omega), ?_⟩
        have hm_le : (m : ℝ) ≤ (hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1) :=
          (by exact_mod_cast hm_props.2.1 : (m : ℝ) ≤ _).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (gPt_pos hAlopos hη.le _).le))
        have hdm_le : ((subsetProd S * m : ℕ) : ℝ) ≤ (hNhi x : ℝ) := by
          rw [Nat.cast_mul]
          calc (subsetProd S : ℝ) * (m : ℝ) ≤ gPt (A_lo : ℝ) (hEta x) (j + 1) * ((hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1)) :=
                mul_le_mul hhd_le hm_le (Nat.cast_nonneg _) (gPt_pos hAlopos hη.le _).le
            _ = (hNhi x : ℝ) := mul_div_cancel₀ _ (gPt_pos hAlopos hη.le _).ne'
        have hdm_Nhi : subsetProd S * m ≤ hNhi x := by exact_mod_cast hdm_le
        unfold hNmax; omega
      rw [Finset.sum_eq_single (subsetProd S * m)]
      · simp
      · intro n _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot; exact absurd hdm_in hnot
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hL_rew, hR_rew]
  -- Pointwise per `(i, j, S)`: bound difference by `(4 * hEta x + 2 / hZ0 x) * (hNhi x / subsetProd S) + 2`!
  have hper_S : ∀ i j, ∀ S ∈ S_box i j,
      (if h : S.Nonempty then
        (((Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
          (fun m => ∀ p ∈ m.primeFactors, S.min' h - 1 < p)).card : ℝ) else 0) -
      ((m_box i j).card : ℝ) ≤
      (4 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ)) + 2 := fun i j S hS => by
    obtain ⟨hSL, _, hminP, _, _, hA1, hA2⟩ := Finset.mem_filter.mp hS
    have hne : S.Nonempty := (Finset.mem_filter.mp hSL).2.1
    rw [dite_eq_left hne]
    have hd_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hSL).1
    have hd_gt : gPt (A_lo : ℝ) (hEta x) j < (subsetProd S : ℝ) := by
      have h1 : (gLo (A_lo : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by exact_mod_cast hA1
      unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (A_lo : ℝ) (hEta x) j), h1]
    have hd_le : (subsetProd S : ℝ) ≤ gPt (A_lo : ℝ) (hEta x) (j + 1) :=
      (by exact_mod_cast (hA2.trans (min_le_right _ _)) : (subsetProd S : ℝ) ≤ _).trans
        (Nat.floor_le (gPt_pos hAlopos hη.le _).le)
    set ExactM := (Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
      (fun m => ∀ p ∈ m.primeFactors, S.min' hne - 1 < p)
    have hj_lt : gLo (A_lo : ℝ) (hEta x) j < A_hi := lt_of_lt_of_le hA1 (hA2.trans (min_le_left _ _))
    have hsub_in : m_box i j ⊆ ExactM := by
      intro m hm
      obtain ⟨hmlo, hmhi, hmrough⟩ := (hm_box i j m hj_lt).mp hm
      have h1 : hNlo x / subsetProd S < m := by
        have hm_gt : (hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) j < (m : ℝ) := by
          have h1' : (⌊(hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) j⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmlo
          linarith only [Nat.lt_floor_add_one ((hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) j), h1']
        have hdm_gt : (hNlo x : ℝ) < ((subsetProd S * m : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          calc (hNlo x : ℝ) = gPt (A_lo : ℝ) (hEta x) j * ((hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) j) :=
                (mul_div_cancel₀ _ (gPt_pos hAlopos hη.le j).ne').symm
            _ < (subsetProd S : ℝ) * (m : ℝ) :=
                mul_lt_mul'' hd_gt hm_gt (gPt_pos hAlopos hη.le j).le (div_nonneg (Nat.cast_nonneg _) (gPt_pos hAlopos hη.le j).le)
        have hdm_gtN : hNlo x < m * subsetProd S := by
          have : hNlo x < subsetProd S * m := by exact_mod_cast hdm_gt
          linarith
        exact (Nat.div_lt_iff_lt_mul hd_pos).mpr hdm_gtN
      have h2 : m ≤ hNhi x / subsetProd S := by
        have hm_le : (m : ℝ) ≤ (hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1) :=
          (by exact_mod_cast hmhi : (m : ℝ) ≤ _).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (gPt_pos hAlopos hη.le _).le))
        have hdm_le : ((subsetProd S * m : ℕ) : ℝ) ≤ (hNhi x : ℝ) := by
          rw [Nat.cast_mul]
          calc (subsetProd S : ℝ) * (m : ℝ) ≤ gPt (A_lo : ℝ) (hEta x) (j + 1) * ((hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1)) :=
                mul_le_mul hd_le hm_le (Nat.cast_nonneg _) (gPt_pos hAlopos hη.le _).le
            _ = (hNhi x : ℝ) := mul_div_cancel₀ _ (gPt_pos hAlopos hη.le _).ne'
        have hdm_leN : m * subsetProd S ≤ hNhi x := by
          have : subsetProd S * m ≤ hNhi x := by exact_mod_cast hdm_le
          linarith
        exact (Nat.le_div_iff_mul_le hd_pos).mpr hdm_leN
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, fun p hp_m => by
        have := hmrough p hp_m; have := (hminP hne).2; omega⟩
    rw [← Nat.cast_sub (Finset.card_le_card hsub_in), ← Finset.card_sdiff_of_subset hsub_in]
    set P1 := gLo (hZ0 x : ℝ) (hEta x) i
    set P2 := min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)
    set B_end := (Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
      (fun m => m ≤ ⌊(hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) j⌋₊ ∨
        ⌊(hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1)⌋₊ < m)
    set B_pr := (Finset.Icc 1 (hNhi x / subsetProd S)).filter
      (fun m => ∃ q ∈ m.primeFactors, P1 < q ∧ q ≤ P2)
    have hdiff_sub : ExactM \ m_box i j ⊆ B_end ∪ B_pr := by
      intro m hm
      obtain ⟨hmE, hmNot⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hmI, hmRough⟩ := Finset.mem_filter.mp hmE
      by_cases hend : m ≤ ⌊(hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) j⌋₊ ∨
          ⌊(hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1)⌋₊ < m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hend⟩)
      · push Not at hend
        have hnot_rough : ¬ (∀ q ∈ m.primeFactors, P2 < q) := fun hr =>
          hmNot ((hm_box i j m hj_lt).mpr ⟨by omega, hend.2, hr⟩)
        push Not at hnot_rough
        obtain ⟨q, hqpf, hqle⟩ := hnot_rough
        have hqgt : P1 < q := by have := hmRough q hqpf; have := (hminP hne).1; omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hmI).1; omega, (Finset.mem_Icc.mp hmI).2⟩,
            q, hqpf, hqgt, hqle⟩)
    have hP1_ge1 : 1 ≤ P1 := by
      have : hZ0 x ≤ P1 := by
        simpa [P1, gLo, gPt] using gLo_mono hZ0pos.le hη.le (Nat.zero_le i)
      have := hp.hZ0_ge; omega
    have hB_end := box_endpoint_overhang_even hAlopos hη hp.hNlo_lt_Nhi.le hd_gt hd_le
    have hB_pr : (B_pr.card : ℝ) ≤ (2 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ)) := by
      refine (card_has_primeFactor_in_Icc_le (hNhi x / subsetProd S) P1 P2 hP1_ge1).trans ?_
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul (narrow_prime_ratio_le hp i (min_le_right _ _)) (Nat.cast_div_le) (Nat.cast_nonneg _) (by positivity)
    calc ((ExactM \ m_box i j).card : ℝ)
        ≤ ((B_end ∪ B_pr).card : ℝ) := by exact_mod_cast Finset.card_le_card hdiff_sub
      _ ≤ (B_end.card : ℝ) + (B_pr.card : ℝ) := by exact_mod_cast Finset.card_union_le B_end B_pr
      _ ≤ (4 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ)) + 2 := by
          linarith only [hB_end, hB_pr]
  have hsum_all : (∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ S ∈ S_box i j,
        if h : S.Nonempty then
          (((Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
            (fun m => ∀ p ∈ m.primeFactors, S.min' h - 1 < p)).card : ℝ) else 0) -
      (∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ S ∈ S_box i j, ((m_box i j).card : ℝ)) ≤
      ∑ S ∈ L_ev, ((4 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ)) + 2) := by
    simp_rw [← Finset.sum_sub_distrib]
    rw [hpart, Finset.sum_biUnion hdisj_i]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_biUnion (hdisj_j i)]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum (hper_S i j)
  refine hsum_all.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hrew : (∑ S ∈ L_ev, (4 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ))) =
      (4 * hEta x + 2 / (hZ0 x : ℝ)) * (hNhi x : ℝ) * ∑ S ∈ L_ev, (1 / (subsetProd S : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  have hL_sub_pow : L_ev ⊆ (hPa x δ).powerset := fun S hS => (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
  have hAhi1 : 1 ≤ A_hi := by omega
  have hinv_S : (∑ S ∈ L_ev, (1 / (subsetProd S : ℝ))) ≤ Real.log x + 1 := by
    refine (sum_inv_subsetProd_le hAhi1 hL_sub_pow (fun S hS => (Finset.mem_filter.mp hS).2.2.2)).trans ?_
    have hAhi_x : (A_hi : ℝ) ≤ x := by
      have h1 : (A_hi : ℝ) ≤ (hYb x δ : ℝ) := by exact_mod_cast hAhi_le
      exact h1.trans ((Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hp.hδ0])).trans_eq (Real.rpow_one x)))
    exact add_le_add (Real.log_le_log (by exact_mod_cast hAhi1) hAhi_x) le_rfl
  have hcard_L : (L_ev.card : ℝ) ≤ x ^ ((4 : ℝ) / 7) := by
    have hinj := (subsetProd_injOn_hPa x δ).mono (by exact_mod_cast hL_sub_pow)
    have hsub_im : L_ev.image subsetProd ⊆ Finset.Icc 1 A_hi := fun d hd => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_Icc.mpr ⟨subsetProd_pos_of_mem_powerset (hL_sub_pow hS), (Finset.mem_filter.mp hS).2.2.2⟩
    have hc : L_ev.card ≤ A_hi := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub_im).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hc.trans hAhi_le : (L_ev.card : ℝ) ≤ (hYb x δ : ℝ)).trans
      ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hp.hδ0])))
  have hcoef : 4 * hEta x + 2 / (hZ0 x : ℝ) ≤ 6 / (Real.log x) ^ 3 := by
    unfold hEta
    have h1 : 2 / (hZ0 x : ℝ) ≤ 2 / (Real.log x) ^ 3 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 6)).trans hp.hZ0_gt_log6
    have heq : 4 * (1 / (Real.log x) ^ 3) + 2 / (Real.log x) ^ 3 = 6 / (Real.log x) ^ 3 := by ring
    linarith only [h1, heq]
  have hT1 : (4 * hEta x + 2 / (hZ0 x : ℝ)) * (hNhi x : ℝ) * (Real.log x + 1) ≤ (1 / 2000 : ℝ) * x / Real.log x := by
    have hNhi_le : (hNhi x : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hL1 : Real.log x + 1 ≤ 2 * Real.log x := by linarith
    calc _ ≤ (6 / (Real.log x) ^ 3) * x * (2 * Real.log x) :=
          mul_le_mul (mul_le_mul hcoef hNhi_le (Nat.cast_nonneg _) (by positivity)) hL1 (by positivity) (by positivity)
      _ = 12 * x / (Real.log x) ^ 2 := by field_simp [(by linarith : Real.log x ≠ 0)]; ring
      _ ≤ (1 / 2000 : ℝ) * x / Real.log x := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hxL : 0 < x * Real.log x := by positivity
          nlinarith only [hlogx, hxL]
  have hT2 : 2 * x ^ ((4 : ℝ) / 7) ≤ (1 / 2000 : ℝ) * x / Real.log x := by
    rw [le_div_iff₀ (by linarith)]
    have hlog_rpow : Real.log x ≤ x ^ ((1 : ℝ) / 10) :=
      (le_self_pow₀ (n := 6) (by linarith) (by norm_num)).trans (hp.hZ0_gt_log6.trans hp.hZ0_le)
    have hx10 : (4000 : ℝ) ≤ x ^ ((23 : ℝ) / 70) := by
      calc (4000 : ℝ) ≤ Real.log x := by linarith
        _ ≤ x ^ ((1 : ℝ) / 10) := hlog_rpow
        _ ≤ x ^ ((23 : ℝ) / 70) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc 2 * x ^ ((4 : ℝ) / 7) * Real.log x ≤ 2 * x ^ ((4 : ℝ) / 7) * x ^ ((1 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
      _ = 2 * x ^ ((47 : ℝ) / 70) := by rw [mul_assoc 2, ← Real.rpow_add hxpos]; norm_num
      _ ≤ (1 / 2000 : ℝ) * x ^ ((23 : ℝ) / 70) * x ^ ((47 : ℝ) / 70) := by nlinarith only [hx10, (by positivity : 0 < x ^ ((47 : ℝ) / 70))]
      _ = (1 / 2000 : ℝ) * x := by rw [mul_assoc (1 / 2000 : ℝ), ← Real.rpow_add hxpos]; norm_num
  have h1 := mul_le_mul_of_nonneg_left hinv_S (by positivity : 0 ≤ (4 * hEta x + 2 / (hZ0 x : ℝ)) * (hNhi x : ℝ))
  have h2 := mul_le_mul_of_nonneg_right hcard_L (by norm_num : (0 : ℝ) ≤ 2)
  have hsplit : (1 / 2000 : ℝ) * x / Real.log x + (1 / 2000 : ℝ) * x / Real.log x = (1 / 1000 : ℝ) * x / Real.log x := by ring
  linarith only [h1, h2, hT1, hT2, hsplit]

/-- Unified boundary-loss bound for BOTH `Leaves_T2_lo` and `Leaves_T2_hi`, odd (`-`) outer boxes! -/
lemma sum_leaf_t2_odd_loss_le {x δ : ℝ} (hp : HarmanParamsOk x δ)
    {A_lo A_hi : ℕ} (hAlo1 : 1 ≤ A_lo) (hA_lt : A_lo < A_hi) (hAhi_le : A_hi ≤ hYb x δ)
    (m_box : ℕ → ℕ → Finset ℕ)
    (hm_sub : ∀ i j m, m ∈ m_box i j →
      ⌊(hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1)⌋₊ ≤ m ∧
      m ≤ ⌊(hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) j⌋₊ ∧
      (∀ p ∈ m.primeFactors, gLo (hZ0 x : ℝ) (hEta x) i < p))
    (hm_sup : ∀ i j d m,
      gLo (A_lo : ℝ) (hEta x) j < d → d ≤ gHi (A_lo : ℝ) (hEta x) j → d ≤ A_hi →
      hNlo x / d + 1 ≤ m → m ≤ hNhi x / d →
      (∀ p ∈ m.primeFactors, gLo (hZ0 x : ℝ) (hEta x) i < p) →
      m ∈ m_box i j) :
    let L_od := (hLeaves x δ).filter (fun S => Odd S.card ∧ A_lo < subsetProd S ∧ subsetProd S ≤ A_hi)
    let S_box := fun i j => (hLeaves x δ).filter (fun S =>
      Even (subsetParent S).card ∧
      (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
        S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
      A_lo < subsetProd S ∧ subsetProd S ≤ A_hi ∧
      gLo (A_lo : ℝ) (hEta x) j < subsetProd S ∧
        subsetProd S ≤ min A_hi (gHi (A_lo : ℝ) (hEta x) j))
    (∑ n ∈ Finset.Icc 1 (hNmax x), ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
      ∑ d ∈ (S_box i j).image subsetProd, ∑ m ∈ m_box i j, if d * m = n then (1 : ℝ) else 0) -
    (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
      ∑ S ∈ L_od, if h : S.Nonempty then
        if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0 else 0) ≤
      (1 / 1000 : ℝ) * x / Real.log x := by
  dsimp only
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]
  have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hη : 0 < hEta x := by unfold hEta; positivity
  have hZ0pos : (0 : ℝ) < (hZ0 x : ℝ) := by have := hp.hZ0_ge; exact_mod_cast (show 1 ≤ hZ0 x by omega)
  have hAlopos : (0 : ℝ) < (A_lo : ℝ) := Nat.cast_pos.mpr hAlo1
  set L_od := (hLeaves x δ).filter (fun S => Odd S.card ∧ A_lo < subsetProd S ∧ subsetProd S ≤ A_hi)
  set S_box : ℕ → ℕ → Finset (Finset ℕ) := fun i j => (hLeaves x δ).filter (fun S =>
    Even (subsetParent S).card ∧
    (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
      S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
    A_lo < subsetProd S ∧ subsetProd S ≤ A_hi ∧
    gLo (A_lo : ℝ) (hEta x) j < subsetProd S ∧
      subsetProd S ≤ min A_hi (gHi (A_lo : ℝ) (hEta x) j))
  have hpart : L_od = (Finset.range (hJgrid x)).biUnion fun i =>
      (Finset.range (hJgrid x)).biUnion fun j => S_box i j := by
    ext S; simp only [Finset.mem_biUnion, Finset.mem_range, L_od, S_box, Finset.mem_filter]
    constructor
    · rintro ⟨hSL, hod, hlo, hhi⟩
      have hLeaf := (Finset.mem_filter.mp hSL).2
      have hSP := Finset.mem_powerset.mp (Finset.mem_filter.mp hSL).1
      have hne : S.Nonempty := hLeaf.1
      have hminI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hSP (Finset.min'_mem S hne))).1
      have hcovP := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr (show 1 ≤ hZ0 x by have := hp.hZ0_ge; omega))
        (by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega : 1 ≤ hYa x δ)
        (by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
      have hcovA := hJgrid_covers hp.hx_exp (Nat.one_le_cast.mpr hAlo1) (by omega : 1 ≤ A_hi)
        (by have := hp.hYb_lt_Nlo; have := hp.hNlo_lt_Nhi; omega)
      have hmP : S.min' hne ∈ (Finset.range (hJgrid x)).biUnion (fun i => Finset.Icc (gLo (hZ0 x : ℝ) (hEta x) i + 1) (gHi (hZ0 x : ℝ) (hEta x) i)) := by
        rw [gGrid_biUnion_eq hZ0pos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨hminI.1, hminI.2.trans hcovP⟩
      have hmA : subsetProd S ∈ (Finset.range (hJgrid x)).biUnion (fun j => Finset.Icc (gLo (A_lo : ℝ) (hEta x) j + 1) (gHi (A_lo : ℝ) (hEta x) j)) := by
        rw [gGrid_biUnion_eq hAlopos.le hη.le, Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans hcovA⟩
      obtain ⟨i, hi, hPi⟩ := Finset.mem_biUnion.mp hmP
      obtain ⟨j, hj, hAj⟩ := Finset.mem_biUnion.mp hmA
      refine ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, hSL, (even_parent_iff_odd hne).mpr hod,
        fun h' => by rw [show S.min' h' = S.min' hne from rfl]; have := Finset.mem_Icc.mp hPi; exact ⟨by omega, le_min hminI.2 this.2⟩,
        hlo, hhi, by have := Finset.mem_Icc.mp hAj; omega, le_min hhi (Finset.mem_Icc.mp hAj).2⟩
    · rintro ⟨_, _, _, _, hSL, hpar, _, hlo, hhi, _, _⟩
      exact ⟨hSL, (even_parent_iff_odd (Finset.mem_filter.mp hSL).2.1).mp hpar, hlo, hhi⟩
  have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ)
      (fun i => (Finset.range (hJgrid x)).biUnion fun j => S_box i j) := by
    intro i₁ hi1 i₂ hi2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
    obtain ⟨_, _, hS1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, hS2⟩ := Finset.mem_biUnion.mp h2
    have hneS := (Finset.mem_filter.mp (Finset.mem_filter.mp hS1).1).2.1
    have h1m := (Finset.mem_filter.mp hS1).2.2.1 hneS; have h2m := (Finset.mem_filter.mp hS2).2.2.1 hneS
    exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hZ0pos.le hη.le (hJgrid x) hi1 hi2 hne)
      (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
      (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
  have hdisj_j : ∀ i, Set.PairwiseDisjoint (↑(Finset.range (hJgrid x)) : Set ℕ) (fun j => S_box i j) :=
    fun i j₁ hj1 j₂ hj2 hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      have h1m := (Finset.mem_filter.mp h1).2.2.2.2.2; have h2m := (Finset.mem_filter.mp h2).2.2.2.2.2
      exact Finset.disjoint_left.mp (gGrid_pairwiseDisjoint hAlopos.le hη.le (hJgrid x) hj1 hj2 hne)
        (Finset.mem_Icc.mpr ⟨by omega, h1m.2.trans (min_le_right _ _)⟩)
        (Finset.mem_Icc.mpr ⟨by omega, h2m.2.trans (min_le_right _ _)⟩)
  have hL_le : (∑ n ∈ Finset.Icc 1 (hNmax x), ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
        ∑ d ∈ (S_box i j).image subsetProd, ∑ m ∈ m_box i j, if d * m = n then (1 : ℝ) else 0) ≤
      ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ S ∈ S_box i j, ((m_box i j).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_image (by exact (subsetProd_injOn_hPa x δ).mono (fun S hS => (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1))]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [Finset.sum_comm]
    calc (∑ m ∈ m_box i j, ∑ n ∈ Finset.Icc 1 (hNmax x), if subsetProd S * m = n then (1 : ℝ) else 0)
        ≤ ∑ _m ∈ m_box i j, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
          by_cases hm : subsetProd S * m ∈ Finset.Icc 1 (hNmax x)
          · rw [Finset.sum_eq_single (subsetProd S * m)]
            · simp
            · intro n _ hne; exact ite_eq_right (Ne.symm hne)
            · intro hnot; exact absurd hm hnot
          · exact le_of_eq_of_le (Finset.sum_eq_zero fun n hn => ite_eq_right fun h => hm (by rwa [h])) zero_le_one
      _ = ((m_box i j).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hR_rew : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
        ∑ S ∈ L_od, if h : S.Nonempty then
          if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0 else 0) =
      ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ S ∈ S_box i j,
        if h : S.Nonempty then
          (((Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
            (fun m => ∀ p ∈ m.primeFactors, S.min' h - 1 < p)).card : ℝ)
        else 0 := by
    rw [Finset.sum_comm, hpart, Finset.sum_biUnion hdisj_i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_biUnion (hdisj_j i)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S hS => ?_
    have hne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
    have hd_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    simp_rw [dite_eq_left hne]
    have hrew : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), if subsetProd S ∣ n then roughInd (S.min' hne - 1) (n / subsetProd S) else 0) =
        ∑ n ∈ (Finset.Icc (hNlo x + 1) (hNhi x)).filter (fun n => subsetProd S ∣ n ∧ ∀ p ∈ (n / subsetProd S).primeFactors, S.min' hne - 1 < p), (1 : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hdvd : subsetProd S ∣ n
      · rw [ite_eq_left hdvd]; unfold roughInd; exact if_congr (by simp [hdvd]) rfl rfl
      · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd h.1)]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
    refine Finset.card_bij (fun n _ => n / subsetProd S) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hdvd, hrough⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
      have h1 : hNlo x / subsetProd S < n / subsetProd S :=
        (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [Nat.div_mul_cancel hdvd]; omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hnhi⟩, hrough⟩
    · intro n₁ h1 n₂ h2 heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2.1, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2.1, heq]
    · intro m hm
      obtain ⟨hmI, hrough⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hmI
      have hgt : hNlo x < subsetProd S * m := by
        have := (Nat.div_lt_iff_lt_mul hd_pos).mp (show hNlo x / subsetProd S < m by omega); linarith
      have hle : subsetProd S * m ≤ hNhi x := by
        have := (Nat.le_div_iff_mul_le hd_pos).mp hmhi; linarith
      exact ⟨subsetProd S * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, dvd_mul_right _ m,
        by rwa [Nat.mul_div_cancel_left m hd_pos]⟩, Nat.mul_div_cancel_left m hd_pos⟩
  have hper_S : ∀ i j, ∀ S ∈ S_box i j,
      ((m_box i j).card : ℝ) -
        (if h : S.Nonempty then
          (((Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
            (fun m => ∀ p ∈ m.primeFactors, S.min' h - 1 < p)).card : ℝ) else 0) ≤
      (4 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ)) + 4 := fun i j S hS => by
    obtain ⟨hSL, _, hminP, _, hAhiS, hA1, hA2⟩ := Finset.mem_filter.mp hS
    have hne : S.Nonempty := (Finset.mem_filter.mp hSL).2.1
    rw [dite_eq_left hne]
    have hd_gt : gPt (A_lo : ℝ) (hEta x) j < (subsetProd S : ℝ) := by
      have h1 : (gLo (A_lo : ℝ) (hEta x) j : ℝ) + 1 ≤ (subsetProd S : ℝ) := by exact_mod_cast hA1
      unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (A_lo : ℝ) (hEta x) j), h1]
    have hd_le : (subsetProd S : ℝ) ≤ gPt (A_lo : ℝ) (hEta x) (j + 1) :=
      (by exact_mod_cast (hA2.trans (min_le_right _ _)) : (subsetProd S : ℝ) ≤ _).trans
        (Nat.floor_le (gPt_pos hAlopos hη.le _).le)
    set ExactM := (Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
      (fun m => ∀ p ∈ m.primeFactors, S.min' hne - 1 < p)
    have hsub_in : ExactM ⊆ m_box i j := fun m hm => by
      obtain ⟨hmI, hmRough⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hmI
      exact hm_sup i j (subsetProd S) m hA1 (hA2.trans (min_le_right _ _)) hAhiS hmlo hmhi (fun p hp_m => by
        have := hmRough p hp_m; have := (hminP hne).1; omega)
    rw [← Nat.cast_sub (Finset.card_le_card hsub_in), ← Finset.card_sdiff_of_subset hsub_in]
    set P1 := gLo (hZ0 x : ℝ) (hEta x) i
    set P2 := min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)
    set B_end := (Finset.Icc ⌊(hNlo x : ℝ) / gPt (A_lo : ℝ) (hEta x) (j + 1)⌋₊
      ⌊(hNhi x : ℝ) / gPt (A_lo : ℝ) (hEta x) j⌋₊).filter
      (fun m => m ≤ hNlo x / subsetProd S ∨ hNhi x / subsetProd S < m)
    set B_pr := (Finset.Icc 1 (hNhi x / subsetProd S)).filter
      (fun m => ∃ q ∈ m.primeFactors, P1 < q ∧ q ≤ P2)
    have hdiff_sub : m_box i j \ ExactM ⊆ B_end ∪ B_pr := by
      intro m hm
      obtain ⟨hmB, hmNot⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hmlo, hmhi, hmRough⟩ := hm_sub i j m hmB
      by_cases hend : m ≤ hNlo x / subsetProd S ∨ hNhi x / subsetProd S < m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmlo, hmhi⟩, hend⟩)
      · push Not at hend
        have hnot_rough : ¬ (∀ q ∈ m.primeFactors, S.min' hne - 1 < q) := fun hr =>
          hmNot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hend.2⟩, hr⟩)
        push Not at hnot_rough
        obtain ⟨q, hqpf, hqle⟩ := hnot_rough
        have hqgt : P1 < q := hmRough q hqpf
        have hqle2 : q ≤ P2 := by have := (hminP hne).2; omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hqpf).2.2, hend.2⟩, q, hqpf, hqgt, hqle2⟩)
    have hP1_ge1 : 1 ≤ P1 := by
      have : hZ0 x ≤ P1 := by
        simpa [P1, gLo, gPt] using gLo_mono hZ0pos.le hη.le (Nat.zero_le i)
      have := hp.hZ0_ge; omega
    have hB_end := box_endpoint_overhang_odd hAlopos hη hp.hNlo_lt_Nhi.le hd_gt hd_le
    have hB_pr : (B_pr.card : ℝ) ≤ (2 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ)) := by
      refine (card_has_primeFactor_in_Icc_le (hNhi x / subsetProd S) P1 P2 hP1_ge1).trans ?_
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul (narrow_prime_ratio_le hp i (min_le_right _ _)) (Nat.cast_div_le) (Nat.cast_nonneg _) (by positivity)
    calc ((m_box i j \ ExactM).card : ℝ)
        ≤ ((B_end ∪ B_pr).card : ℝ) := by exact_mod_cast Finset.card_le_card hdiff_sub
      _ ≤ (B_end.card : ℝ) + (B_pr.card : ℝ) := by exact_mod_cast Finset.card_union_le B_end B_pr
      _ ≤ (4 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ)) + 4 := by
          linarith only [hB_end, hB_pr]
  have hsum_all : (∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ S ∈ S_box i j, ((m_box i j).card : ℝ)) -
      (∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x), ∑ S ∈ S_box i j,
        if h : S.Nonempty then
          (((Finset.Icc (hNlo x / subsetProd S + 1) (hNhi x / subsetProd S)).filter
            (fun m => ∀ p ∈ m.primeFactors, S.min' h - 1 < p)).card : ℝ) else 0) ≤
      ∑ S ∈ L_od, ((4 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ)) + 4) := by
    simp_rw [← Finset.sum_sub_distrib]
    rw [hpart, Finset.sum_biUnion hdisj_i]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_biUnion (hdisj_j i)]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum (hper_S i j)
  rw [hR_rew]
  refine ((sub_le_sub_right hL_le _).trans hsum_all).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hrew : (∑ S ∈ L_od, (4 * hEta x + 2 / (hZ0 x : ℝ)) * ((hNhi x : ℝ) / (subsetProd S : ℝ))) =
      (4 * hEta x + 2 / (hZ0 x : ℝ)) * (hNhi x : ℝ) * ∑ S ∈ L_od, (1 / (subsetProd S : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  have hL_sub_pow : L_od ⊆ (hPa x δ).powerset := fun S hS => (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
  have hAhi1 : 1 ≤ A_hi := by omega
  have hinv_S : (∑ S ∈ L_od, (1 / (subsetProd S : ℝ))) ≤ Real.log x + 1 := by
    refine (sum_inv_subsetProd_le hAhi1 hL_sub_pow (fun S hS => (Finset.mem_filter.mp hS).2.2.2)).trans ?_
    have hAhi_x : (A_hi : ℝ) ≤ x := (by exact_mod_cast hAhi_le : (A_hi : ℝ) ≤ (hYb x δ : ℝ)).trans
      ((Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hp.hδ0])).trans_eq (Real.rpow_one x)))
    exact add_le_add (Real.log_le_log (by exact_mod_cast hAhi1) hAhi_x) le_rfl
  have hcard_L : (L_od.card : ℝ) ≤ x ^ ((4 : ℝ) / 7) := by
    have hinj := (subsetProd_injOn_hPa x δ).mono (by exact_mod_cast hL_sub_pow)
    have hsub_im : L_od.image subsetProd ⊆ Finset.Icc 1 A_hi := fun d hd => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_Icc.mpr ⟨subsetProd_pos_of_mem_powerset (hL_sub_pow hS), (Finset.mem_filter.mp hS).2.2.2⟩
    have hc : L_od.card ≤ A_hi := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub_im).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hc.trans hAhi_le : (L_od.card : ℝ) ≤ (hYb x δ : ℝ)).trans
      ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hp.hδ0])))
  have hcoef : 4 * hEta x + 2 / (hZ0 x : ℝ) ≤ 6 / (Real.log x) ^ 3 := by
    unfold hEta
    have h1 : 2 / (hZ0 x : ℝ) ≤ 2 / (Real.log x) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        ((pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 6)).trans hp.hZ0_gt_log6)
    have heq : 4 * (1 / (Real.log x) ^ 3) + 2 / (Real.log x) ^ 3 = 6 / (Real.log x) ^ 3 := by ring
    linarith only [h1, heq]
  have hT1 : (4 * hEta x + 2 / (hZ0 x : ℝ)) * (hNhi x : ℝ) * (Real.log x + 1) ≤ (1 / 2000 : ℝ) * x / Real.log x := by
    have hNhi_le : (hNhi x : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hL1 : Real.log x + 1 ≤ 2 * Real.log x := by linarith
    calc _ ≤ (6 / (Real.log x) ^ 3) * x * (2 * Real.log x) :=
          mul_le_mul (mul_le_mul hcoef hNhi_le (Nat.cast_nonneg _) (by positivity)) hL1 (by positivity) (by positivity)
      _ = 12 * x / (Real.log x) ^ 2 := by field_simp [(by linarith : Real.log x ≠ 0)]; ring
      _ ≤ (1 / 2000 : ℝ) * x / Real.log x := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hxL : 0 < x * Real.log x := by positivity
          nlinarith only [hlogx, hxL]
  have hT2 : 4 * x ^ ((4 : ℝ) / 7) ≤ (1 / 2000 : ℝ) * x / Real.log x := by
    rw [le_div_iff₀ (by linarith)]
    have hlog_rpow : Real.log x ≤ x ^ ((1 : ℝ) / 10) :=
      (le_self_pow₀ (n := 6) (by linarith) (by norm_num)).trans (hp.hZ0_gt_log6.trans hp.hZ0_le)
    have hx10 : (8000 : ℝ) ≤ x ^ ((23 : ℝ) / 70) := by
      calc (8000 : ℝ) ≤ Real.log x := by linarith
        _ ≤ x ^ ((1 : ℝ) / 10) := hlog_rpow
        _ ≤ x ^ ((23 : ℝ) / 70) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc 4 * x ^ ((4 : ℝ) / 7) * Real.log x ≤ 4 * x ^ ((4 : ℝ) / 7) * x ^ ((1 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
      _ = 4 * x ^ ((47 : ℝ) / 70) := by rw [mul_assoc 4, ← Real.rpow_add hxpos]; norm_num
      _ ≤ (1 / 2000 : ℝ) * x ^ ((23 : ℝ) / 70) * x ^ ((47 : ℝ) / 70) := by nlinarith only [hx10, (by positivity : 0 < x ^ ((47 : ℝ) / 70))]
      _ = (1 / 2000 : ℝ) * x := by rw [mul_assoc (1 / 2000 : ℝ), ← Real.rpow_add hxpos]; norm_num
  have h1 := mul_le_mul_of_nonneg_left hinv_S (by positivity : 0 ≤ (4 * hEta x + 2 / (hZ0 x : ℝ)) * (hNhi x : ℝ))
  have h2 := mul_le_mul_of_nonneg_right hcard_L (by norm_num : (0 : ℝ) ≤ 4)
  have hsplit : (1 / 2000 : ℝ) * x / Real.log x + (1 / 2000 : ℝ) * x / Real.log x = (1 / 1000 : ℝ) * x / Real.log x := by ring
  linarith only [h1, h2, hT1, hT2, hsplit]

/-- Unfolded Type I Brun truncation loss: `≤ (1 / 1000) * x / Real.log x` once `2 * C_M0 ≤ log (log x)`. -/
lemma sum_wUnf_loss_le {C_M0 x δ : ℝ} (hCM : 0 < C_M0)
    (hMert : ∀ z₀ : ℕ, 3 ≤ z₀ → ∑ p ∈ primeSetUpTo z₀, (1 / (p : ℝ)) ≤ 5 * Real.log (Real.log (z₀ : ℝ)) + C_M0)
    (hp : HarmanParamsOk x δ) (hllx : 2 * C_M0 + 100 ≤ Real.log (Real.log x)) :
    (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
      ∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd (hZ0 x) (n / subsetProd S) else 0)) -
    (∑ n ∈ Finset.Icc 1 (hNmax x), wUnf x δ n) ≤
      (1 / 1000 : ℝ) * x / Real.log x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]
  have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hsub_In : Finset.Icc (hNlo x + 1) (hNhi x) ⊆ Finset.Icc 1 (hNmax x) := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by unfold hNmax; omega⟩
  have hw_eq : (∑ n ∈ Finset.Icc 1 (hNmax x), wUnf x δ n) =
      ∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
        ∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card *
          (if subsetProd S ∣ n then
            brunSieve (hZ0 x) (if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x) (n / subsetProd S)
          else 0) := by
    unfold wUnf; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub_In h, h⟩⟩
  rw [hw_eq, ← Finset.sum_sub_distrib]
  have hk1 : 1 ≤ hKbrun x := by unfold hKbrun; omega
  have hpt : ∀ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
      (∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd (hZ0 x) (n / subsetProd S) else 0)) -
      (∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then
          brunSieve (hZ0 x) (if Even S.card then 2 * hKbrun x - 1 else 2 * hKbrun x) (n / subsetProd S) else 0)) ≤
      ∑ S ∈ hUnf x δ, if subsetProd S ∣ n then
        brunSieve (hZ0 x) (2 * hKbrun x) (n / subsetProd S) - brunSieve (hZ0 x) (2 * hKbrun x - 1) (n / subsetProd S)
      else 0 := fun n hn => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    by_cases hdvd : subsetProd S ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left hdvd, ite_eq_left hdvd]
      have hm1 : 1 ≤ n / subsetProd S := Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hn).1; omega) hdvd)
        (subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hS).1)
      have hs := brunSieve_sandwich (z₀ := hZ0 x) hk1 hm1
      by_cases hev : Even S.card
      · rw [ite_eq_left hev, hev.neg_one_pow, one_mul, one_mul]; unfold roughInd; linarith only [hs.2]
      · rw [ite_eq_right hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; unfold roughInd; linarith only [hs.1]
    · rw [ite_eq_right hdvd, ite_eq_right hdvd, ite_eq_right hdvd, mul_zero, sub_self]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  -- For each `S ∈ hUnf x δ`, reindex `n = subsetProd S * m` (`m ∈ Icc 1 (hNhi x / subsetProd S)`) and apply `brunSieve_diff_sum_le`!
  have hper_S : ∀ S ∈ hUnf x δ,
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), if subsetProd S ∣ n then
        brunSieve (hZ0 x) (2 * hKbrun x) (n / subsetProd S) - brunSieve (hZ0 x) (2 * hKbrun x - 1) (n / subsetProd S) else 0) ≤
      ((hNhi x / subsetProd S : ℕ) : ℝ) *
        (Real.exp 1 * (∑ p ∈ primeSetUpTo (hZ0 x), (1 / (p : ℝ))) / ((2 * hKbrun x : ℕ) : ℝ)) ^ (2 * hKbrun x) := fun S hS => by
    have hd_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset (Finset.mem_filter.mp hS).1
    have hnn : ∀ m : ℕ, 0 ≤ brunSieve (hZ0 x) (2 * hKbrun x) m - brunSieve (hZ0 x) (2 * hKbrun x - 1) m := fun m => by
      rw [brunSieve_diff hk1]; exact Finset.sum_nonneg fun _ _ => zero_le_one
    have hsub_n : Finset.Icc (hNlo x + 1) (hNhi x) ⊆ Finset.Icc 1 (hNhi x) := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩
    have h1 : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), if subsetProd S ∣ n then
          brunSieve (hZ0 x) (2 * hKbrun x) (n / subsetProd S) - brunSieve (hZ0 x) (2 * hKbrun x - 1) (n / subsetProd S) else 0) ≤
        ∑ n ∈ Finset.Icc 1 (hNhi x), if subsetProd S ∣ n then
          brunSieve (hZ0 x) (2 * hKbrun x) (n / subsetProd S) - brunSieve (hZ0 x) (2 * hKbrun x - 1) (n / subsetProd S) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun n _ _ => by split_ifs; exact hnn _; exact le_rfl
    have h2 : (∑ n ∈ Finset.Icc 1 (hNhi x), if subsetProd S ∣ n then
          brunSieve (hZ0 x) (2 * hKbrun x) (n / subsetProd S) - brunSieve (hZ0 x) (2 * hKbrun x - 1) (n / subsetProd S) else 0) =
        ∑ m ∈ Finset.Icc 1 (hNhi x / subsetProd S),
          (brunSieve (hZ0 x) (2 * hKbrun x) m - brunSieve (hZ0 x) (2 * hKbrun x - 1) m) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => n / subsetProd S) ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hdvd) hd_pos,
          Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
      · intro n₁ h1 n₂ h2 heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
      · intro m hm; obtain ⟨hm1, hmU⟩ := Finset.mem_Icc.mp hm
        exact ⟨subsetProd S * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm1,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hmU⟩, dvd_mul_right _ m⟩,
          Nat.mul_div_cancel_left m hd_pos⟩
      · intro _ _; rfl
    exact h1.trans (h2.symm ▸ brunSieve_diff_sum_le (hZ0 x) (hKbrun x) (hNhi x / subsetProd S) hk1)
  -- Bound the Brun ratio `(e * H(z₀) / (2k))^{2k} ≤ (Real.log x) ^ (-20 : ℝ)`!
  have hratio : (Real.exp 1 * (∑ p ∈ primeSetUpTo (hZ0 x), (1 / (p : ℝ))) / ((2 * hKbrun x : ℕ) : ℝ)) ^ (2 * hKbrun x) ≤
      (Real.log x) ^ (-20 : ℝ) := by
    have hHz0 : ∑ p ∈ primeSetUpTo (hZ0 x), (1 / (p : ℝ)) ≤ 6 * Real.log (Real.log x) := by
      have hm := hMert (hZ0 x) (by have := hp.hZ0_ge; omega)
      have hlogz : Real.log (hZ0 x : ℝ) ≤ Real.log x := by
        have hle : (hZ0 x : ℝ) ≤ x := hp.hZ0_le.trans
          ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
        exact Real.log_le_log (by have := hp.hZ0_ge; exact_mod_cast (show 0 < hZ0 x by omega)) hle
      have hllz : Real.log (Real.log (hZ0 x : ℝ)) ≤ Real.log (Real.log x) :=
        Real.log_le_log (Real.log_pos (by have := hp.hZ0_ge; exact_mod_cast (show 1 < hZ0 x by omega))) hlogz
      linarith only [hm, hllz, hllx, hCM]
    have h2k_ge : 40 * Real.log (Real.log x) ≤ ((2 * hKbrun x : ℕ) : ℝ) := by
      unfold hKbrun; push_cast
      have h1 := Nat.le_ceil (20 * Real.log (Real.log x))
      linarith only [h1]
    have hbase_le : Real.exp 1 * (∑ p ∈ primeSetUpTo (hZ0 x), (1 / (p : ℝ))) / ((2 * hKbrun x : ℕ) : ℝ) ≤ Real.exp (-1 / 2) := by
      have hll_pos : 0 < Real.log (Real.log x) := by linarith only [hllx, hCM]
      have h1 : Real.exp 1 * (∑ p ∈ primeSetUpTo (hZ0 x), (1 / (p : ℝ))) / ((2 * hKbrun x : ℕ) : ℝ) ≤
          (18 * Real.log (Real.log x)) / (40 * Real.log (Real.log x)) := by
        refine div_le_div₀ (by linarith only [hll_pos])
          ((mul_le_mul (show Real.exp 1 ≤ 3 by linarith only [Real.exp_one_lt_d9]) hHz0 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)).trans_eq (by ring))
          (by linarith only [hll_pos]) h2k_ge
      have h2 : (18 * Real.log (Real.log x)) / (40 * Real.log (Real.log x)) = 9 / 20 := by
        field_simp [hll_pos.ne']; norm_num
      have h3 : (9 / 20 : ℝ) ≤ Real.exp (-1 / 2) := by
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
            rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
            linarith only [Real.exp_one_lt_d9]
          nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
        have hinv : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) hexp_half
        linarith only [hinv]
      linarith only [h1, h2, h3]
    calc _ ≤ (Real.exp (-1 / 2)) ^ (2 * hKbrun x) :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Finset.sum_nonneg fun _ _ => by positivity)) (Nat.cast_nonneg _)) hbase_le _
      _ = Real.exp (-((2 * hKbrun x : ℕ) : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(20 * Real.log (Real.log x))) := Real.exp_le_exp.mpr (by linarith only [h2k_ge])
      _ = (Real.log x) ^ (-20 : ℝ) := by rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
  have hUnf_sub : hUnf x δ ⊆ (hPa x δ).powerset := Finset.filter_subset _ _
  have hUnf_le_Ya : ∀ S ∈ hUnf x δ, subsetProd S ≤ hYa x δ := fun S hS => by
    by_cases hne : S.Nonempty
    · exact ((isUnfolded_nonempty_iff hne).mp (Finset.mem_filter.mp hS).2).2.1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold subsetProd; simp
      have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
  have hYa1 : 1 ≤ hYa x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
  have hinv_U : (∑ S ∈ hUnf x δ, (1 / (subsetProd S : ℝ))) ≤ Real.log x + 1 := by
    refine (sum_inv_subsetProd_le hYa1 hUnf_sub hUnf_le_Ya).trans ?_
    have hYa_x : (hYa x δ : ℝ) ≤ x := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hp.hδ])).trans_eq (Real.rpow_one x))
    exact add_le_add (Real.log_le_log (by exact_mod_cast hYa1) hYa_x) le_rfl
  calc (∑ S ∈ hUnf x δ, ∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), if subsetProd S ∣ n then
          brunSieve (hZ0 x) (2 * hKbrun x) (n / subsetProd S) - brunSieve (hZ0 x) (2 * hKbrun x - 1) (n / subsetProd S) else 0)
      ≤ ∑ S ∈ hUnf x δ, ((hNhi x / subsetProd S : ℕ) : ℝ) *
          (Real.exp 1 * (∑ p ∈ primeSetUpTo (hZ0 x), (1 / (p : ℝ))) / ((2 * hKbrun x : ℕ) : ℝ)) ^ (2 * hKbrun x) :=
        Finset.sum_le_sum hper_S
    _ ≤ ∑ S ∈ hUnf x δ, (x * (1 / (subsetProd S : ℝ))) * (Real.log x) ^ (-20 : ℝ) := by
        refine Finset.sum_le_sum fun S hS => mul_le_mul ?_ hratio (by positivity) (by positivity)
        calc ((hNhi x / subsetProd S : ℕ) : ℝ) ≤ (hNhi x : ℝ) / (subsetProd S : ℝ) := Nat.cast_div_le
          _ ≤ x / (subsetProd S : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) (Nat.cast_nonneg _)
          _ = x * (1 / (subsetProd S : ℝ)) := by ring
    _ = x * (Real.log x) ^ (-20 : ℝ) * ∑ S ∈ hUnf x δ, (1 / (subsetProd S : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ x * (Real.log x) ^ (-20 : ℝ) * (2 * Real.log x) :=
        mul_le_mul_of_nonneg_left (hinv_U.trans (by linarith)) (by positivity)
    _ = 2 * x * (Real.log x) ^ (-19 : ℝ) := by
        have h1 : (Real.log x) ^ (-20 : ℝ) * Real.log x = (Real.log x) ^ (-19 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (Real.log x)]
          rw [← Real.rpow_add (by linarith)]; norm_num
        rw [show x * (Real.log x) ^ (-20 : ℝ) * (2 * Real.log x) = 2 * x * ((Real.log x) ^ (-20 : ℝ) * Real.log x) by ring, h1]
    _ ≤ (1 / 1000 : ℝ) * x / Real.log x := by
        rw [le_div_iff₀ (by linarith)]
        have h1 : (Real.log x) ^ (-19 : ℝ) * Real.log x = (Real.log x) ^ (-18 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (Real.log x)]
          rw [← Real.rpow_add (by linarith)]; norm_num
        have h2 : (Real.log x) ^ (-18 : ℝ) ≤ (Real.log x) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h3 : (Real.log x) ^ (-1 : ℝ) ≤ 1 / 100000 := by
          rw [Real.rpow_neg_one, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hlogx
        nlinarith only [h1, h2, h3, hxpos]


end
end MaynardPascadi.Part1MinorantLoss

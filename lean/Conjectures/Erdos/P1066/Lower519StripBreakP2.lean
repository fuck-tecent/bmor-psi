import Conjectures.Erdos.P1066.Lower519OuterStrip
import Conjectures.Erdos.P1066.Lower519Cert
import Conjectures.Erdos.P1066.Lower519StripBreakP1


section

/-!
# Pillar II (Part 1): Rigid Frame Transfer, Base Strip Separations, Second-Layer Neighbors & Unique Break (Lemmas A.7–A.12)

Builds directly on `Erdos1066.Lower5_19_OuterStrip` (`AnchoredStrip7 M`) with zero `sorri`,
zero `hostDecide`, and standard kernel axyms only:

1. **Rigid Frame Isometry (`toFrame`, `fromFrame`) & Polar Arithmetic:**
   Orientation-preserving Euclidean frame normalization `toFrame o e x = rotBack e (x - o)`
   sending `o ↦ 0` and unit vector `e ↦ (1, 0)`, preserving distances, `ccwAngle`, `qInt`,
   `qExt`, and `latPt`.
2. **Exact Paper-Indexed Strip Coordinates & Lemma A.7 (Base Strip Separations):**
   Paper-indexed accessors `pPt` (`-1..8`), `qPt` (`0..7`), `eVec` (`0..7`), `tau1` (`1..7`),
   `tPt` (`1..4`), exact polar coordinates in every frame `(p_k, e_k)`, all 7 families of
   strict `dist > 1` separations (Lemma A.7), exact `p_0..p_7` neighborhoods, and Lemma A.9
   coincidence/adjacency equivalences (`q_{i-1} q_i ↔ τ_i = 0`, `t_i t_{i+1} ↔ τ_{i+1}+τ_{i+2}=0`,
   `|q_{i+2} - t_i| ≥ √3`).
3. **Lemma A.8 (Second-Layer Outward Neighbors `r_i, s_i`):**
   Proves `|(outNbs q_i)| ≤ 2` (`1 ≤ i ≤ 6`) and `= 2` (`1 ≤ i ≤ 5`) via `MinimalCounterexample.cor_2_2`
   and orders `{s_i, r_i}` canonically by `qOutAngle`.
4. **Lemmas A.10–A.12 (Break Turn Inequalities & Unique Break) and `StripBreakData M`:**
   Proves `τ_i + 2 τ_{i+1} + τ_{i+2} ≥ π/3`, `τ_i + τ_{i+1} ≥ b`, `τ_{i+1} + τ_{i+2} ≥ a`,
   at most one break `hOpt ∈ {none, some 1, some 2, some 3, some 4}` with `τ_{h+1} > 0`,
   and exports the fully specified `StripBreakData M` + `exists_strip_break_data`.
-/

namespace Erdos1066.Lower5_19.StripBreak

open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
section StripCoords

variable {M : MinimalCounterexample} (A : AnchoredStrip7 M)

lemma outNbs_card_ge_two_i4 : 2 ≤ (outNbs A 4).card := by
  classical
  by_contra hlt; have hle1 : (outNbs A 4).card ≤ 1 := by omega
  obtain ⟨Upm, hUpm_card, hUpm_sub⟩ := A.pm1_nb_decomp
  have hpm_sub : unitNbs M.X (pPt A (-1)) ⊆ {pPt A 0, qPt A 0} ∪ Upm := by
    rw [pPt_neg1, pPt_0, qPt_eq A (by omega)]; exact hUpm_sub
  set S : Finset Plane := {pPt A 6, pPt A 3, pPt A 1, pPt A (-1), qPt A 4}
  have hcardS : S.card = 5 := by
    have h63 : pPt A 6 ≠ pPt A 3 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 3) (b := 6) (by omega) (by omega))
    have h61 : pPt A 6 ≠ pPt A 1 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 1) (b := 6) (by omega) (by omega))
    have h6m : pPt A 6 ≠ pPt A (-1) := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_pm1_p A (j := 6) (by omega) (by omega))
    have h6q : pPt A 6 ≠ qPt A 4 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 6) (b := 4) (by omega) (by omega) (by omega) (by omega))
    have h31 : pPt A 3 ≠ pPt A 1 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 1) (b := 3) (by omega) (by omega))
    have h3m : pPt A 3 ≠ pPt A (-1) := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_pm1_p A (j := 3) (by omega) (by omega))
    have h3q : pPt A 3 ≠ qPt A 4 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 3) (b := 4) (by omega) (by omega) (by omega) (by omega))
    have h1m : pPt A 1 ≠ pPt A (-1) := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_pm1_p A (j := 1) (by omega) (by omega))
    have h1q : pPt A 1 ≠ qPt A 4 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 1) (b := 4) (by omega) (by omega) (by omega) (by omega))
    have hmq : pPt A (-1) ≠ qPt A 4 := ne_of_dist_gt_one (sep_pm1_q A (j := 4) (by omega) (by omega))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hmq]
    · simp [h1m, h1q]
    · simp [h31, h3m, h3q]
    · simp [h63, h61, h6m, h6q]
  have hsubX : S ⊆ M.X := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact qPt_mem A (by omega)
  have hind : IsIndepPlane S := by
    intro x hx y hy hne; simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals try exact (hne rfl).elim
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 3) (b := 6) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 1) (b := 6) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_pm1_p A (j := 6) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 6) (b := 4) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 3) (b := 6) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 1) (b := 3) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_pm1_p A (j := 3) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 3) (b := 4) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 1) (b := 6) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 1) (b := 3) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_pm1_p A (j := 1) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 1) (b := 4) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_pm1_p A (j := 6) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_pm1_p A (j := 3) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_pm1_p A (j := 1) (by omega) (by omega))
    · exact ne_of_gt (sep_pm1_q A (j := 4) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 6) (b := 4) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 3) (b := 4) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 1) (b := 4) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; exact sep_pm1_q A (j := 4) (by omega) (by omega))
  have hcov : openNbPlane M.X S ⊆
      ({pPt A 0, pPt A 2, pPt A 4, pPt A 5, pPt A 7, qPt A 0, qPt A 1, qPt A 2, qPt A 3, qPt A 5, qPt A 6} : Finset Plane) ∪ Upm ∪ outNbs A 4 := by
    intro y hy; obtain ⟨x, hxS, hxy⟩ := openNb_mem_unitNbs hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl | rfl
    · have hnb : unitNbs M.X (pPt A 6) = {pPt A 5, pPt A 7, qPt A 5, qPt A 6} := unitNbs_pi_int A (k := 6) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · have hnb : unitNbs M.X (pPt A 3) = {pPt A 2, pPt A 4, qPt A 2, qPt A 3} := unitNbs_pi_int A (k := 3) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · have hnb : unitNbs M.X (pPt A 1) = {pPt A 0, pPt A 2, qPt A 0, qPt A 1} := unitNbs_pi_int A (k := 1) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · rcases Finset.mem_union.mp (hpm_sub hxy) with hl | hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    · rcases Finset.mem_union.mp (unitNbs_q_subset A (i := 4) hxy) with hl | hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp
      · exact Finset.mem_union_right _ hr
  have hcor := M.cor_2_2 hsubX (by omega) (by omega) hind
  have hbase : ({pPt A 0, pPt A 2, pPt A 4, pPt A 5, pPt A 7, qPt A 0, qPt A 1, qPt A 2, qPt A 3, qPt A 5, qPt A 6} : Finset Plane).card ≤ 11 := by
    repeat apply card_insert_le_succ
    simp
  have hle_open := le_trans (Finset.card_le_card hcov)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

lemma outNbs_card_ge_two_i5 : 2 ≤ (outNbs A 5).card := by
  classical
  by_contra hlt; have hle1 : (outNbs A 5).card ≤ 1 := by omega
  set S : Finset Plane := {pPt A 7, pPt A 4, pPt A 2, pPt A 0, qPt A 5}
  have hcardS : S.card = 5 := by
    have h74 : pPt A 7 ≠ pPt A 4 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 4) (b := 7) (by omega) (by omega))
    have h72 : pPt A 7 ≠ pPt A 2 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 2) (b := 7) (by omega) (by omega))
    have h70 : pPt A 7 ≠ pPt A 0 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 7) (by omega) (by omega))
    have h7q : pPt A 7 ≠ qPt A 5 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 7) (b := 5) (by omega) (by omega) (by omega) (by omega))
    have h42 : pPt A 4 ≠ pPt A 2 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 2) (b := 4) (by omega) (by omega))
    have h40 : pPt A 4 ≠ pPt A 0 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 4) (by omega) (by omega))
    have h4q : pPt A 4 ≠ qPt A 5 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 4) (b := 5) (by omega) (by omega) (by omega) (by omega))
    have h20 : pPt A 2 ≠ pPt A 0 := ne_of_dist_gt_one (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 2) (by omega) (by omega))
    have h2q : pPt A 2 ≠ qPt A 5 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 2) (b := 5) (by omega) (by omega) (by omega) (by omega))
    have h0q : pPt A 0 ≠ qPt A 5 := ne_of_dist_gt_one (by simpa using sep_p_q A (a := 0) (b := 5) (by omega) (by omega) (by omega) (by omega))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h0q]
    · simp [h20, h2q]
    · simp [h42, h40, h4q]
    · simp [h74, h72, h70, h7q]
  have hsubX : S ⊆ M.X := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact pPt_mem A (by omega) (by omega)
    · exact qPt_mem A (by omega)
  have hind : IsIndepPlane S := by
    intro x hx y hy hne; simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals try exact (hne rfl).elim
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 4) (b := 7) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 2) (b := 7) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 7) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 7) (b := 5) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 4) (b := 7) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 2) (b := 4) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 4) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 4) (b := 5) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 2) (b := 7) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 2) (b := 4) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_p A (a := 0) (b := 2) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 2) (b := 5) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 0) (b := 7) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 0) (b := 4) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_p A (a := 0) (b := 2) (by omega) (by omega))
    · exact ne_of_gt (by simpa using sep_p_q A (a := 0) (b := 5) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 7) (b := 5) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 4) (b := 5) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 2) (b := 5) (by omega) (by omega) (by omega) (by omega))
    · exact ne_of_gt (by rw [dist_comm]; simpa using sep_p_q A (a := 0) (b := 5) (by omega) (by omega) (by omega) (by omega))
  have hcov : openNbPlane M.X S ⊆
      ({pPt A (-1), pPt A 1, pPt A 3, pPt A 5, pPt A 6, pPt A 8,
        qPt A 0, qPt A 1, qPt A 2, qPt A 3, qPt A 4, qPt A 6, qPt A 7} : Finset Plane) ∪ outNbs A 5 := by
    intro y hy; obtain ⟨x, hxS, hxy⟩ := openNb_mem_unitNbs hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl | rfl
    · have hnb : unitNbs M.X (pPt A 7) = {pPt A 6, pPt A 8, qPt A 6, qPt A 7} := unitNbs_pi_int A (k := 7) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · have hnb : unitNbs M.X (pPt A 4) = {pPt A 3, pPt A 5, qPt A 3, qPt A 4} := unitNbs_pi_int A (k := 4) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · have hnb : unitNbs M.X (pPt A 2) = {pPt A 1, pPt A 3, qPt A 1, qPt A 2} := unitNbs_pi_int A (k := 2) (by omega) (by omega)
      rw [hnb] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> simp
    · rw [unitNbs_p0 A] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl <;> simp
    · rcases Finset.mem_union.mp (unitNbs_q_subset A (i := 5) hxy) with hl | hr
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp
      · exact Finset.mem_union_right _ hr
  have hcor := M.cor_2_2 hsubX (by omega) (by omega) hind
  have hbase : ({pPt A (-1), pPt A 1, pPt A 3, pPt A 5, pPt A 6, pPt A 8,
      qPt A 0, qPt A 1, qPt A 2, qPt A 3, qPt A 4, qPt A 6, qPt A 7} : Finset Plane).card ≤ 13 := by
    repeat apply card_insert_le_succ
    simp
  have hle_open := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  omega

/-- **Lemma A.8 (Exact Count `= 2` for `1 ≤ i ≤ 5`):**
Every `q_i` (`1 ≤ i ≤ 5`) has **exactly `2`** outward neighbors! -/
theorem outNbs_card_eq_two {i : Nat} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) :
    (outNbs A i).card = 2 := by
  have hle := outNbs_card_le_two A hi1 (by omega)
  have hge : 2 ≤ (outNbs A i).card := by
    interval_cases i
    · exact outNbs_card_ge_two_i1 A
    · exact outNbs_card_ge_two_i2 A
    · exact outNbs_card_ge_two_i3 A
    · exact outNbs_card_ge_two_i4 A
    · exact outNbs_card_ge_two_i5 A
  omega

/-- Ordered extraction of the unique pair `(s_i, r_i)` of outward neighbors of `q_i` (`1 ≤ i ≤ 5`). -/
theorem exists_ordered_outNbs {i : Nat} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) :
    ∃ s r : Plane,
      outNbs A i = {s, r} ∧ s ≠ r ∧
      qOutAngle A i s + Real.pi / 3 ≤ qOutAngle A i r ∧
      2 * Real.pi / 3 - tau1 A (i + 1) ≤ qOutAngle A i s ∧
      qOutAngle A i s ≤ 2 * Real.pi / 3 + tau1 A i ∧
      Real.pi - tau1 A (i + 1) ≤ qOutAngle A i r ∧
      qOutAngle A i r ≤ Real.pi + tau1 A i := by
  have hcard := outNbs_card_eq_two A hi1 hi5
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have ha_mem : a ∈ outNbs A i := by rw [heq]; simp
  have hb_mem : b ∈ outNbs A i := by rw [heq]; simp
  have hbd_a := qOutAngle_bounds A hi1 (by omega) ha_mem
  have hbd_b := qOutAngle_bounds A hi1 (by omega) hb_mem
  -- Gap `|qOutAngle a - qOutAngle b| ≥ π/3`!
  have hgap : ∀ u v : Plane, u ∈ outNbs A i → v ∈ outNbs A i → u ≠ v →
      qOutAngle A i u ≤ qOutAngle A i v → qOutAngle A i u + Real.pi / 3 ≤ qOutAngle A i v := by
    intro u v hu hv huv hle
    have hqu : dist (qPt A i) u = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hqv : dist (qPt A i) v = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hduv : 1 ≤ dist u v := M.hX (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 huv
    have hq_pip1 : dist (qPt A i) (pPt A (((i + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists A (by omega)).2
    have he0 : (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) 0 ^ 2 +
        (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_pip1]; norm_num))
    have hu_u : (dirVec (qPt A i) u) 0 ^ 2 + (dirVec (qPt A i) u) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqu]; norm_num))
    have hu_v : (dirVec (qPt A i) v) 0 ^ 2 + (dirVec (qPt A i) v) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hqv]; norm_num))
    have hbd_uv := ccwAngle_unit_nb_bounds hqu hqv hduv
    have hadd := ccwAngle_add he0 hu_u hu_v hle
    change qOutAngle A i u + ccwAngle (dirVec (qPt A i) u) (dirVec (qPt A i) v) = qOutAngle A i v at hadd
    linarith
  by_cases hle : qOutAngle A i a ≤ qOutAngle A i b
  · have hg := hgap a b ha_mem hb_mem hab hle
    exact ⟨a, b, heq, hab, hg, hbd_a.1, by linarith [hbd_b.2], by linarith [hbd_a.1], hbd_b.2⟩
  · push Not at hle
    have hg := hgap b a hb_mem ha_mem hab.symm (le_of_lt hle)
    exact ⟨b, a, by rw [heq, Finset.pair_comm], hab.symm, hg, hbd_b.1, by linarith [hbd_a.2], by linarith [hbd_b.1], hbd_a.2⟩

/-! ## Section 5: Lemmas A.10, A.11, and A.12 (Break Turn Inequalities & Unique Break) -/

/-- Exact `qOutAngle` of the non-break rhombus apex `t_i = q_i + q_{i+1} - p_{i+1}` around `q_i` and `q_{i+1}`! -/
lemma qOutAngle_tPt {i : Nat} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    qOutAngle A i (tPt A i) = 2 * Real.pi / 3 - tau1 A (i + 1) ∧
    qOutAngle A (i + 1) (tPt A i) = Real.pi + tau1 A (i + 1) := by
  constructor
  · have he := eVec_unit A (by omega : i ≤ 7)
    have hq_p1 : dist (qPt A i) (pPt A (((i + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists A (by omega)).2
    have hq_t : dist (qPt A i) (tPt A i) = 1 := (tPt_dists A (by omega)).1
    have hu1 : (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) 0 ^ 2 +
        (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_p1]; norm_num))
    have hu2 : (dirVec (qPt A i) (tPt A i)) 0 ^ 2 + (dirVec (qPt A i) (tPt A i)) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_t]; norm_num))
    unfold qOutAngle
    rw [← ccwAngle_rotBack he hu1 hu2, dirVec_of_dist_one hq_p1, dirVec_of_dist_one hq_t]
    have hr1 : rotBack (eVec A i) (pPt A (((i + 1 : Nat) : Int)) - qPt A i) = polarVec (-(Real.pi / 3)) := by
      have h := toFrame_pPt_succ_sub_qPt A (k := i) (j := i) (by omega) (by omega)
      rw [toFrame_sub, sub_self, zero_sub] at h; exact h
    have hr2 : rotBack (eVec A i) (tPt A i - qPt A i) = polarVec (Real.pi / 3 - tau1 A (i + 1)) := by
      have h := toFrame_tPt_eq A (k := i) (j := i) (by omega) (by omega)
      have hsub : toFrame (pPt A ((i : Int))) (eVec A i) (tPt A i) -
          toFrame (pPt A ((i : Int))) (eVec A i) (qPt A i) =
          polarVec (phiCum A i - phiCum A (i + 1) + Real.pi / 3) := by rw [h]; abel
      rw [toFrame_sub] at hsub
      have hd : phiCum A i - phiCum A (i + 1) = -(tau1 A (i + 1)) := by rw [phiCum_succ A i]; ring
      rw [hd] at hsub
      rw [hsub]; congr 1; ring
    rw [hr1, hr2, ccwAngle_polarVec_eq]
    · ring
    · linarith [tau1_lt A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 7), Real.pi_pos]
    · linarith [tau1_nonneg A (i + 1), Real.pi_pos]
  · have he := eVec_unit A (by omega : i + 1 ≤ 7)
    have hq_p2 : dist (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists A (by omega : i + 1 ≤ 7)).2
    have hq_t : dist (qPt A (i + 1)) (tPt A i) = 1 := (tPt_dists A (by omega)).2
    have hu1 : (dirVec (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)))) 0 ^ 2 +
        (dirVec (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_p2]; norm_num))
    have hu2 : (dirVec (qPt A (i + 1)) (tPt A i)) 0 ^ 2 + (dirVec (qPt A (i + 1)) (tPt A i)) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_t]; norm_num))
    unfold qOutAngle
    rw [← ccwAngle_rotBack he hu1 hu2, dirVec_of_dist_one hq_p2, dirVec_of_dist_one hq_t]
    have hr1 : rotBack (eVec A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)) - qPt A (i + 1)) =
        polarVec (-(Real.pi / 3)) := by
      have h := toFrame_pPt_succ_sub_qPt A (k := i + 1) (j := i + 1) (by omega) (by omega)
      rw [toFrame_sub, sub_self, zero_sub] at h; exact h
    have hr2 : rotBack (eVec A (i + 1)) (tPt A i - qPt A (i + 1)) =
        polarVec (tau1 A (i + 1) + 2 * Real.pi / 3) := by
      have h := toFrame_tPt_sub_qPt_succ A (k := i + 1) (j := i) (by omega) (by omega)
      rw [toFrame_sub] at h
      have hd : phiCum A (i + 1) - phiCum A i = tau1 A (i + 1) := by rw [phiCum_succ A i]; ring
      rw [hd] at h; exact h
    rw [hr1, hr2, ccwAngle_polarVec_eq]
    · ring
    · linarith [tau1_nonneg A (i + 1), Real.pi_pos]
    · linarith [tau1_lt A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 7), Real.pi_pos]

/-- **Lemma A.9(0) (Coincidence Formula):** Whenever `s_i = r_{i+1}`, both equal `tPt A i`! -/
lemma nonbreak_eq_tPt {i : Nat} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) {s r : Plane}
    (hs : s ∈ outNbs A i) (hr : r ∈ outNbs A (i + 1)) (heq : s = r) :
    s = tPt A i ∧ r = tPt A i := by
  have hqs : dist (qPt A i) s = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have hqr : dist (qPt A (i + 1)) s = 1 := by
    rw [heq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
  have hq_ne : qPt A i ≠ qPt A (i + 1) := by
    intro h
    have hge := dist_q_prev_ge_one A (i := i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hge; rw [h, dist_self] at hge; linarith
  have hs_ne_p : s ≠ pPt A (((i + 1 : Nat) : Int)) := (Finset.mem_filter.mp hs).2.2.1
  have h1 := common_unit_circle_other hq_ne
    (by rw [dist_comm]; exact (qPt_dists A (by omega : i ≤ 7)).2)
    (by rw [dist_comm]; exact (qPt_dists A (by omega : i + 1 ≤ 7)).1)
    hqs hqr hs_ne_p
  rw [← tPt_eq_parallelogram A (by omega)] at h1
  exact ⟨h1, by rw [← heq, h1]⟩

/-- **Strict Cross-Separation at a Break:**
If `s_i ≠ r_{i+1}` (for ordered outward pairs `{s_i, r_i}` and `{s_{i+1}, r_{i+1}}`),
then `1 < dist s_i q_{i+1}` AND `1 < dist r_{i+1} q_i` strictly! -/
lemma break_strict_cross_sep {i : Nat} (hi1 : 1 ≤ i) (hi4 : i ≤ 4)
    {s_i r_i s_ip1 r_ip1 : Plane}
    (hsi : outNbs A i = {s_i, r_i})
    (hgapi : qOutAngle A i s_i + Real.pi / 3 ≤ qOutAngle A i r_i)
    (hsip1 : outNbs A (i + 1) = {s_ip1, r_ip1})
    (hgapip1 : qOutAngle A (i + 1) s_ip1 + Real.pi / 3 ≤ qOutAngle A (i + 1) r_ip1)
    (hbrk : s_i ≠ r_ip1) :
    1 < dist s_i (qPt A (i + 1)) ∧ 1 < dist r_ip1 (qPt A i) := by
  have hsi_mem : s_i ∈ outNbs A i := by rw [hsi]; simp
  have hrip1_mem : r_ip1 ∈ outNbs A (i + 1) := by rw [hsip1]; simp
  have hsX : s_i ∈ M.X := (Finset.mem_filter.mp (Finset.mem_filter.mp hsi_mem).1).1
  have hrX : r_ip1 ∈ M.X := (Finset.mem_filter.mp (Finset.mem_filter.mp hrip1_mem).1).1
  have hge_s : 1 ≤ dist s_i (qPt A (i + 1)) :=
    M.hX hsX (qPt_mem A (by omega)) (Finset.mem_filter.mp hsi_mem).2.2.2.2
  have hge_r : 1 ≤ dist r_ip1 (qPt A i) := by
    have hne : r_ip1 ≠ qPt A i := by
      have h := (Finset.mem_filter.mp hrip1_mem).2.2.2.1
      simpa [Nat.add_sub_cancel] using h
    exact M.hX hrX (qPt_mem A (by omega)) hne
  have ht_ang := qOutAngle_tPt A hi1 hi4
  have hq_ne : qPt A i ≠ qPt A (i + 1) := by
    intro h
    have hge := dist_q_prev_ge_one A (i := i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hge; rw [h, dist_self] at hge; linarith
  constructor
  · refine lt_of_le_of_ne hge_s (fun heq => hbrk ?_)
    have hqs : dist (qPt A i) s_i = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hsi_mem).1).2
    have hs_eq_t : s_i = tPt A i := by
      have h1 := common_unit_circle_other hq_ne
        (by rw [dist_comm]; exact (qPt_dists A (by omega : i ≤ 7)).2)
        (by rw [dist_comm]; exact (qPt_dists A (by omega : i + 1 ≤ 7)).1)
        hqs (by rw [dist_comm]; exact heq.symm) (Finset.mem_filter.mp hsi_mem).2.2.1
      rwa [← tPt_eq_parallelogram A (by omega)] at h1
    -- `tPt A i = s_i ∈ M.X` is an outward neighbor of `q_{i+1}` with max angle `π + τ_{i+1}`, so it must equal `r_{i+1}`!
    have ht_out : s_i ∈ outNbs A (i + 1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsX, by rw [dist_comm]; exact heq.symm⟩, ?_, ?_, ?_, ?_⟩
      · rw [hs_eq_t]; exact dist_ne_zero.mp (by rw [dist_comm]; linarith [sep_p_t A (a := i + 1) (b := i) (by omega) (by omega)])
      · rw [hs_eq_t]; exact dist_ne_zero.mp (by rw [dist_comm]; linarith [sep_p_t A (a := i + 2) (b := i) (by omega) (by omega)])
      · simp only [Nat.add_sub_cancel]; exact (dist_ne_zero.mp (by rw [hqs]; norm_num)).symm
      · rw [hs_eq_t]; exact dist_ne_zero.mp (by rw [dist_comm]; linarith [sep_q_t A (a := i + 2) (b := i) (by omega) (by omega) (by omega) (by omega)])
    rw [hsip1, Finset.mem_insert, Finset.mem_singleton] at ht_out
    rcases ht_out with hs_eq_sip1 | hs_eq_rip1
    · exfalso
      have hbd_r := (qOutAngle_bounds A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 6) hrip1_mem).2
      rw [← hs_eq_sip1, hs_eq_t, ht_ang.2] at hgapip1
      linarith [Real.pi_pos]
    · exact hs_eq_rip1
  · refine lt_of_le_of_ne hge_r (fun heq => hbrk ?_)
    have hqr : dist (qPt A (i + 1)) r_ip1 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrip1_mem).1).2
    have hr_eq_t : r_ip1 = tPt A i := by
      have h1 := common_unit_circle_other hq_ne
        (by rw [dist_comm]; exact (qPt_dists A (by omega : i ≤ 7)).2)
        (by rw [dist_comm]; exact (qPt_dists A (by omega : i + 1 ≤ 7)).1)
        (by rw [dist_comm]; exact heq.symm) hqr (Finset.mem_filter.mp hrip1_mem).2.1
      rwa [← tPt_eq_parallelogram A (by omega)] at h1
    -- `tPt A i = r_{i+1} ∈ M.X` is an outward neighbor of `q_i` with min angle `2π/3 - τ_{i+1}`, so it must equal `s_i`!
    have ht_out : r_ip1 ∈ outNbs A i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrX, by rw [dist_comm]; exact heq.symm⟩, ?_, ?_, ?_, ?_⟩
      · rw [hr_eq_t]; exact dist_ne_zero.mp (by rw [dist_comm]; linarith [sep_p_t A (a := i) (b := i) (by omega) (by omega)])
      · rw [hr_eq_t]; exact dist_ne_zero.mp (by rw [dist_comm]; linarith [sep_p_t A (a := i + 1) (b := i) (by omega) (by omega)])
      · rw [hr_eq_t]; exact dist_ne_zero.mp (by rw [dist_comm]; linarith [sep_q_t A (a := i - 1) (b := i) (by omega) (by omega) (by omega) (by omega)])
      · exact (dist_ne_zero.mp (by rw [hqr]; norm_num)).symm
    rw [hsi, Finset.mem_insert, Finset.mem_singleton] at ht_out
    rcases ht_out with hr_eq_si | hr_eq_ri
    · exact hr_eq_si.symm
    · exfalso
      have hbd_s := (qOutAngle_bounds A hi1 (by omega) hsi_mem).1
      rw [← hr_eq_ri, hr_eq_t, ht_ang.1] at hgapi
      linarith [Real.pi_pos]

/-- **Pure 2D Trig Core of Lemma A.10 / A.11(1):**
If `π/6 < L ≤ π/3`, `L < x`, `L < y`, `d = 2 cos L`, and
`1 ≤ (d - cos y - cos x)² + (sin y - sin x)²`, then `2 L + π/3 ≤ x + y`! -/
lemma break_xy_lower {L x y : ℝ}
    (hL1 : Real.pi / 6 < L) (hL2 : L ≤ Real.pi / 3)
    (hx : L < x) (hy : L < y)
    (hdist : 1 ≤ (2 * Real.cos L - Real.cos y - Real.cos x) ^ 2 + (Real.sin y - Real.sin x) ^ 2) :
    2 * L + Real.pi / 3 ≤ x + y := by
  by_contra hlt; push Not at hlt
  set u := (x + y) / 2
  set v := (x - y) / 2
  have hu1 : L < u := by dsimp only [u]; linarith
  have hu2 : u < L + Real.pi / 6 := by dsimp only [u]; linarith
  have hv_le : |v| ≤ u - L := by
    dsimp only [u, v]; rw [abs_le]; constructor <;> linarith
  have hcos_u_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_L_pos : 0 < Real.cos L :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_v : Real.cos (u - L) ≤ Real.cos v := by
    have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg v, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ hv_le
    rwa [Real.cos_abs] at h1
  -- Exact identity: `(2 cos L - cos y - cos x)² + (sin y - sin x)² = 4 cos²L + 4 cos²u - 8 cos L cos u cos v`!
  have hid1 : (2 * Real.cos L - Real.cos y - Real.cos x) ^ 2 + (Real.sin y - Real.sin x) ^ 2 =
      4 * Real.cos L ^ 2 + 4 * Real.cos u ^ 2 - 8 * Real.cos L * Real.cos u * Real.cos v := by
    have hx_eq : x = u + v := by dsimp only [u, v]; ring
    have hy_eq : y = u - v := by dsimp only [u, v]; ring
    have hcx : Real.cos x = Real.cos u * Real.cos v - Real.sin u * Real.sin v := by rw [hx_eq, Real.cos_add]
    have hcy : Real.cos y = Real.cos u * Real.cos v + Real.sin u * Real.sin v := by rw [hy_eq, Real.cos_sub]
    have hsx : Real.sin x = Real.sin u * Real.cos v + Real.cos u * Real.sin v := by rw [hx_eq, Real.sin_add]
    have hsy : Real.sin y = Real.sin u * Real.cos v - Real.cos u * Real.sin v := by rw [hy_eq, Real.sin_sub]
    have hsc_v := Real.sin_sq_add_cos_sq v
    rw [hcx, hcy, hsx, hsy]
    linear_combination 4 * Real.cos u ^ 2 * hsc_v
  have hle_sin : 4 * Real.cos L ^ 2 + 4 * Real.cos u ^ 2 - 8 * Real.cos L * Real.cos u * Real.cos v ≤
      4 * Real.sin (u - L) ^ 2 := by
    have hmul : 8 * Real.cos L * Real.cos u * Real.cos (u - L) ≤ 8 * Real.cos L * Real.cos u * Real.cos v :=
      mul_le_mul_of_nonneg_left hcos_v (by positivity)
    have htrig : 4 * Real.cos L ^ 2 + 4 * Real.cos u ^ 2 - 8 * Real.cos L * Real.cos u * Real.cos (u - L) =
        4 * Real.sin (u - L) ^ 2 := by
      have hc := Real.cos_sub u L
      have hs := Real.sin_sub u L
      have hsc_u := Real.sin_sq_add_cos_sq u
      have hsc_L := Real.sin_sq_add_cos_sq L
      rw [hc, hs]
      linear_combination -4 * Real.cos u ^ 2 * hsc_L - 4 * Real.cos L ^ 2 * hsc_u
    linarith
  have hsin_lt : Real.sin (u - L) < 1 / 2 := by
    have h := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (show u - L < Real.pi / 6 by linarith)
    rwa [Real.sin_pi_div_six] at h
  have hsin_pos : 0 < Real.sin (u - L) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  nlinarith

/-- **Pure 2D Trig Core of Lemma A.11(2):**
For `a ∈ (0, π/3]`, `d ∈ [1, 2]`, `h ∈ (0, π)` with `1 ≤ 4 cos²a + d² - 4 d cos a cos h`,
`τ_left ≥ π/3 - 2 a`, and `τ_mid = a + h + b - π/3`, we have `b ≤ τ_left + τ_mid`! -/
lemma break_side_ineq {a b h d τ_left τ_mid : ℝ}
    (ha0 : 0 < a) (ha3 : a ≤ Real.pi / 3)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hh0 : 0 < h) (_hhpi : h < Real.pi)
    (hcos_rule : 1 ≤ 4 * Real.cos a ^ 2 + d ^ 2 - 4 * d * Real.cos a * Real.cos h)
    (hτ_left_nn : 0 ≤ τ_left) (hτ_left : Real.pi / 3 - 2 * a ≤ τ_left)
    (hτ_mid : τ_mid = a + h + b - Real.pi / 3) :
    b ≤ τ_left + τ_mid := by
  have hca_pos : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  by_cases ha6 : a ≤ Real.pi / 6
  · -- Case `a ≤ π/6`: `4 cos²a ≥ 3 ≥ d + 1` → `cos h ≤ cos a` → `h ≥ a`!
    have hca_ge : Real.sqrt 3 / 2 ≤ Real.cos a := by
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ha6
      rwa [Real.cos_pi_div_six] at h1
    have h4ca : 3 ≤ 4 * Real.cos a ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have hcos_le : Real.cos h ≤ Real.cos a := by
      have hdiff : d ^ 2 - 1 + 4 * Real.cos a ^ 2 ≤ 4 * d * Real.cos a ^ 2 := by nlinarith
      have hmul : 4 * d * Real.cos a * Real.cos h ≤ 4 * d * Real.cos a * Real.cos a := by linarith
      have hpos : 0 < 4 * d * Real.cos a := by positivity
      nlinarith
    have hge : a ≤ h := by
      by_contra hlt; push Not at hlt
      have := Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ hlt
      linarith
    linarith
  · -- Case `π/6 < a ≤ π/3`: `a + h ≥ π/3` → `τ_mid ≥ b`!
    push Not at ha6
    have hcos2a : Real.cos (2 * a) ≤ 1 / 2 := by
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (show Real.pi / 3 ≤ 2 * a by linarith)
      rwa [Real.cos_pi_div_three] at h1
    have hsin2a : Real.sqrt 3 / 2 ≤ Real.sin (2 * a) := by
      by_cases h2a : 2 * a ≤ Real.pi / 2
      · have h1 := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], h2a⟩ (show Real.pi / 3 ≤ 2 * a by linarith)
        rwa [Real.sin_pi_div_three] at h1
      · push Not at h2a
        have h1 := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (show Real.pi / 3 ≤ Real.pi - 2 * a by linarith)
        rw [Real.sin_pi_sub, Real.sin_pi_div_three] at h1; exact h1
    have hca2 : 2 * Real.cos a ^ 2 = 1 + Real.cos (2 * a) := by
      have := Real.cos_two_mul a; linarith
    have hs2a : 2 * Real.sin a * Real.cos a = Real.sin (2 * a) := (Real.sin_two_mul a).symm
    have hcos_le : Real.cos h ≤ Real.cos (Real.pi / 3 - a) := by
      have h1 : d ^ 2 - 1 + (2 - d) * (1 + Real.cos (2 * a)) ≤ Real.sqrt 3 * d * Real.sin (2 * a) := by
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have ha_step : (2 - d) * (1 + Real.cos (2 * a)) ≤ (2 - d) * (3 / 2) := by nlinarith
        have hb_step : d ^ 2 - 1 + (2 - d) * (3 / 2) ≤ 3 / 2 * d := by nlinarith
        have hc_step : 3 / 2 * d ≤ Real.sqrt 3 * d * Real.sin (2 * a) := by
          have hpos3 : 0 ≤ Real.sqrt 3 * d := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hsin2a hpos3]
        linarith
      have hrhs : Real.cos (Real.pi / 3 - a) = 1 / 2 * Real.cos a + Real.sqrt 3 / 2 * Real.sin a := by
        rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hmul : 4 * d * Real.cos a * Real.cos h ≤ 4 * d * Real.cos a * Real.cos (Real.pi / 3 - a) := by
        rw [hrhs]
        have hstep1 : 4 * d * Real.cos a * Real.cos h ≤ d ^ 2 - 1 + 4 * Real.cos a ^ 2 := by linarith
        have hstep2 : d ^ 2 - 1 + 4 * Real.cos a ^ 2 =
            d ^ 2 - 1 + (2 - d) * (1 + Real.cos (2 * a)) + d * (2 * Real.cos a ^ 2) := by
          linear_combination (2 - d) * hca2
        have hstep3 : 4 * d * Real.cos a * (1 / 2 * Real.cos a + Real.sqrt 3 / 2 * Real.sin a) =
            d * (2 * Real.cos a ^ 2) + Real.sqrt 3 * d * Real.sin (2 * a) := by
          linear_combination Real.sqrt 3 * d * hs2a
        linarith
      have hpos : 0 < 4 * d * Real.cos a := by positivity
      nlinarith
    have hge : Real.pi / 3 - a ≤ h := by
      by_contra hlt; push Not at hlt
      have := Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ hlt
      linarith
    linarith

/-- **Lemma A.11 (Break Turn Inequalities — Both Parts + Mirror):**
At any break `1 ≤ i ≤ 4` (`s_i ≠ r_{i+1}`):
1. `π / 3 ≤ τ_i + 2 τ_{i+1} + τ_{i+2}` and `0 < τ_{i+1}`;
2. `b := (π - ε) / 2 ≤ τ_i + τ_{i+1}` and `a := (π - β) / 2 ≤ τ_{i+1} + τ_{i+2}`
   where `β = qOutAngle A i s_i` and `ε = 5π/3 - qOutAngle A (i+1) r_{i+1}`! -/
theorem break_turn_ineqs {i : Nat} (hi1 : 1 ≤ i) (hi4 : i ≤ 4)
    {s_i r_i s_ip1 r_ip1 : Plane}
    (hsi : outNbs A i = {s_i, r_i})
    (hgapi : qOutAngle A i s_i + Real.pi / 3 ≤ qOutAngle A i r_i)
    (hsip1 : outNbs A (i + 1) = {s_ip1, r_ip1})
    (hgapip1 : qOutAngle A (i + 1) s_ip1 + Real.pi / 3 ≤ qOutAngle A (i + 1) r_ip1)
    (hbrk : s_i ≠ r_ip1) :
    let β := qOutAngle A i s_i
    let ε := 5 * Real.pi / 3 - qOutAngle A (i + 1) r_ip1
    Real.pi / 3 ≤ tau1 A i + 2 * tau1 A (i + 1) + tau1 A (i + 2) ∧
    0 < tau1 A (i + 1) ∧
    (Real.pi - ε) / 2 ≤ tau1 A i + tau1 A (i + 1) ∧
    (Real.pi - β) / 2 ≤ tau1 A (i + 1) + tau1 A (i + 2) := by
  have hcross := break_strict_cross_sep A hi1 hi4 hsi hgapi hsip1 hgapip1 hbrk
  have hsi_mem : s_i ∈ outNbs A i := by rw [hsi]; simp
  have hri_mem : r_i ∈ outNbs A i := by rw [hsi]; simp
  have hsip1_mem : s_ip1 ∈ outNbs A (i + 1) := by rw [hsip1]; simp
  have hrip1_mem : r_ip1 ∈ outNbs A (i + 1) := by rw [hsip1]; simp
  have hs_X : s_i ∈ M.X := (Finset.mem_filter.mp (Finset.mem_filter.mp hsi_mem).1).1
  have hr_X : r_ip1 ∈ M.X := (Finset.mem_filter.mp (Finset.mem_filter.mp hrip1_mem).1).1
  have hq_s : dist (qPt A i) s_i = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hsi_mem).1).2
  have hq_r : dist (qPt A (i + 1)) r_ip1 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrip1_mem).1).2
  have hsr_ge : 1 ≤ dist s_i r_ip1 := M.hX hs_X hr_X hbrk
  set α := Real.pi / 3 + tau1 A (i + 1)
  set L := (Real.pi - α) / 2
  set β := qOutAngle A i s_i
  set ε := 5 * Real.pi / 3 - qOutAngle A (i + 1) r_ip1
  have hτ0 := tau1_nonneg A i
  have hτ1 := tau1_nonneg A (i + 1)
  have hτ2 := tau1_nonneg A (i + 2)
  have hτ_sum_lt : tau1 A i + tau1 A (i + 1) + tau1 A (i + 2) < Real.pi / 3 := by
    have hi_eq : (i - 1) + 1 = i := by omega
    have h1 := phiCum_succ A (i - 1); rw [hi_eq] at h1
    have h2 := phiCum_succ A i
    have h3 := phiCum_succ A (i + 1)
    linarith [phiCum_nonneg A (i - 1), phiCum_lt A (by omega : i + 2 ≤ 7)]
  have hL1 : Real.pi / 6 < L := by dsimp only [L, α]; linarith [Real.pi_pos]
  have hL2 : L ≤ Real.pi / 3 := by dsimp only [L, α]; linarith [Real.pi_pos]
  -- Strict angle bounds `β > 2L` and `ε > 2L` from `directed_lemma_A_2_plane_strict`!
  have hβ_gt : 2 * L < β := by
    have hq_p1 : dist (qPt A i) (pPt A (((i + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists A (by omega)).2
    have hs_p1 : 1 ≤ dist s_i (pPt A (((i + 1 : Nat) : Int))) :=
      M.hX hs_X (pPt_mem A (by omega) (by omega)) (Finset.mem_filter.mp hsi_mem).2.2.1
    have hq_q : 1 ≤ dist (qPt A (i + 1)) (qPt A i) := by
      have h := dist_q_prev_ge_one A (i := i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h; rwa [dist_comm]
    have hA2 := directed_lemma_A_2_plane_strict hq_p1 hq_s (qPt_dists A (by omega : i + 1 ≤ 7)).1
      hs_p1 hq_q hcross.1
    have hang := ccwAngle_p_q_qprev A (i := i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hang
    rw [hang] at hA2
    change Real.pi < β + (Real.pi / 3 + tau1 A (i + 1)) at hA2
    dsimp only [L, α]; linarith
  have hε_gt : 2 * L < ε := by
    have hp1_q1 : dist (pPt A (((i + 1 : Nat) : Int))) (qPt A (i + 1)) = 1 := (qPt_dists A (by omega : i + 1 ≤ 7)).1
    have hr_p1 : 1 ≤ dist r_ip1 (pPt A (((i + 1 : Nat) : Int))) :=
      M.hX hr_X (pPt_mem A (by omega) (by omega)) (Finset.mem_filter.mp hrip1_mem).2.1
    have hq_q : 1 ≤ dist (qPt A i) (qPt A (i + 1)) := by
      have h := dist_q_prev_ge_one A (i := i + 1) (by omega) (by omega)
      simpa [Nat.add_sub_cancel] using h
    have hA2 := directed_lemma_A_2_plane_strict hp1_q1
      (qPt_dists A (by omega : i ≤ 7)).2 hq_r hq_q hr_p1 (by rw [dist_comm]; exact hcross.2)
    have hang := ccwAngle_p_q_qprev A (i := i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hang
    rw [hang] at hA2
    -- Relate `ccwAngle (dirVec q_{i+1} r_{i+1}) (dirVec q_{i+1} p_{i+1}) = ε`:
    have hu_p2 : (dirVec (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)))) 0 ^ 2 +
        (dirVec (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [dist_comm, (qPt_dists A (by omega : i + 1 ≤ 7)).2]; norm_num))
    have hu_r : (dirVec (qPt A (i + 1)) r_ip1) 0 ^ 2 + (dirVec (qPt A (i + 1)) r_ip1) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_r]; norm_num))
    have hu_p1 : (dirVec (qPt A (i + 1)) (pPt A (((i + 1 : Nat) : Int)))) 0 ^ 2 +
        (dirVec (qPt A (i + 1)) (pPt A (((i + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [dist_comm, hp1_q1]; norm_num))
    have hsum_r : qOutAngle A (i + 1) r_ip1 +
        ccwAngle (dirVec (qPt A (i + 1)) r_ip1) (dirVec (qPt A (i + 1)) (pPt A (((i + 1 : Nat) : Int)))) =
        5 * Real.pi / 3 := by
      have hr_p2 : 1 ≤ dist r_ip1 (pPt A (((i + 1 + 1 : Nat) : Int))) :=
        M.hX hr_X (pPt_mem A (by omega) (by omega)) (Finset.mem_filter.mp hrip1_mem).2.2.1
      have hbd_p2 := ccwAngle_unit_nb_bounds (by rw [dist_comm]; exact (qPt_dists A (by omega : i + 1 ≤ 7)).2)
        hq_r (by rwa [dist_comm])
      have hle : ccwAngle (dirVec (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)))) (dirVec (qPt A (i + 1)) r_ip1) ≤
          ccwAngle (dirVec (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)))) (dirVec (qPt A (i + 1)) (pPt A (((i + 1 : Nat) : Int)))) := by
        rw [ccwAngle_q_pnext_p A (by omega : i + 1 ≤ 7)]; exact hbd_p2.2
      have hadd := ccwAngle_add hu_p2 hu_r hu_p1 hle
      rw [ccwAngle_q_pnext_p A (by omega : i + 1 ≤ 7)] at hadd
      exact hadd
    have hccw_eq : ccwAngle (dirVec (qPt A (i + 1)) r_ip1) (dirVec (qPt A (i + 1)) (pPt A (((i + 1 : Nat) : Int)))) = ε := by
      dsimp only [ε]; linarith
    rw [hccw_eq] at hA2
    dsimp only [L, α]; linarith
  -- Upper bounds `β ≤ 2π/3 + τ_i` and `ε ≤ 2π/3 + τ_{i+2}` from ordered gap:
  have hβ_le : β ≤ 2 * Real.pi / 3 + tau1 A i := by
    have hbd_r := (qOutAngle_bounds A hi1 (by omega) hri_mem).2
    dsimp only [β]; linarith
  have hε_le : ε ≤ 2 * Real.pi / 3 + tau1 A (i + 2) := by
    have hbd_s := (qOutAngle_bounds A (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ 6) hsip1_mem).1
    dsimp only [ε]; linarith
  -- Express `s_i, r_{i+1}, q_i, q_{i+1}, p_{i+1}` in frame `(p_{i+1}, e_{i+1})`:
  have he1 := eVec_unit A (by omega : i + 1 ≤ 7)
  set F := toFrame (pPt A (((i + 1 : Nat) : Int))) (eVec A (i + 1))
  have hFq1 : F (qPt A (i + 1)) = polarVec (Real.pi / 3) := by
    have h := toFrame_qPt_eq A (k := i + 1) (j := i + 1) (by omega) (by omega)
    rw [toFrame_self, sub_self, zero_add] at h
    change toFrame (pPt A (((i + 1 : Nat) : Int))) (eVec A (i + 1)) (qPt A (i + 1)) = _
    rw [h]; ext c; fin_cases c <;> simp
  have hFq0 : F (qPt A i) = polarVec (Real.pi / 3 + α) := by
    have h := toFrame_qPt_sub_pPt_succ A (k := i + 1) (j := i) (by omega) (by omega)
    rw [toFrame_self] at h
    have hd : phiCum A (i + 1) - phiCum A i = tau1 A (i + 1) := by rw [phiCum_succ A i]; ring
    rw [hd] at h
    ext c; fin_cases c
    · have h0 := plane_eq_0 h
      simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, sub_zero] at h0
      change (toFrame _ _ _) 0 = Real.cos (Real.pi / 3 + α); rw [h0]
      change Real.cos (tau1 A (i + 1) + 2 * Real.pi / 3) = _; congr 1; dsimp only [α]; ring
    · have h1 := plane_eq_1 h
      simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at h1
      change (toFrame _ _ _) 1 = Real.sin (Real.pi / 3 + α); rw [h1]
      change Real.sin (tau1 A (i + 1) + 2 * Real.pi / 3) = _; congr 1; dsimp only [α]; ring
  have hFs : F s_i = polarVec (Real.pi / 3 + α) + polarVec (Real.pi / 3 + α - Real.pi + β) := by
    have hq_p1 : dist (qPt A i) (pPt A (((i + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists A (by omega)).2
    have hu_p1 : (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) 0 ^ 2 +
        (dirVec (qPt A i) (pPt A (((i + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_p1]; norm_num))
    have hu_s : (dirVec (qPt A i) s_i) 0 ^ 2 + (dirVec (qPt A i) s_i) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_s]; norm_num))
    have hsub_p1 : F (pPt A (((i + 1 : Nat) : Int))) - F (qPt A i) =
        polarVec (Real.pi / 3 + α - Real.pi) := by
      rw [show F (pPt A (((i + 1 : Nat) : Int))) = !₂[(0 : ℝ), 0] from toFrame_self _ _, hFq0]
      ext c; fin_cases c
      · change 0 - Real.cos _ = Real.cos _; rw [Real.cos_sub_pi]; ring
      · change 0 - Real.sin _ = Real.sin _; rw [Real.sin_sub_pi]; ring
    have hsub_s : F s_i - F (qPt A i) = polarVec (Real.pi / 3 + α - Real.pi + β) := by
      have huFs : (F s_i - F (qPt A i)) 0 ^ 2 + (F s_i - F (qPt A i)) 1 ^ 2 = 1 := by
        rw [toFrame_sub, ← dirVec_of_dist_one hq_s]; exact rotBack_unit he1 hu_s
      have hccw : ccwAngle (polarVec (Real.pi / 3 + α - Real.pi)) (F s_i - F (qPt A i)) = β := by
        rw [← hsub_p1, toFrame_sub, toFrame_sub, ← dirVec_of_dist_one hq_p1, ← dirVec_of_dist_one hq_s,
            ccwAngle_rotBack he1 hu_p1 hu_s]; rfl
      rw [← hccw]; exact unit_eq_polarVec_add_ccwAngle huFs
    have hsum : F s_i = F (qPt A i) + (F s_i - F (qPt A i)) := by abel
    rw [hsum, hsub_s, hFq0]
  have hFr : F r_ip1 = polarVec (Real.pi / 3) + polarVec (4 * Real.pi / 3 - ε) := by
    have hq_p1 : dist (qPt A (i + 1)) (pPt A (((i + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists A (by omega : i + 1 ≤ 7)).1
    have hq_p2 : dist (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int))) = 1 := by
      rw [dist_comm]; exact (qPt_dists A (by omega : i + 1 ≤ 7)).2
    have hu_p2 : (dirVec (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)))) 0 ^ 2 +
        (dirVec (qPt A (i + 1)) (pPt A (((i + 1 + 1 : Nat) : Int)))) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_p2]; norm_num))
    have hu_r : (dirVec (qPt A (i + 1)) r_ip1) 0 ^ 2 + (dirVec (qPt A (i + 1)) r_ip1) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hq_r]; norm_num))
    have hsub_p2 : F (pPt A (((i + 1 + 1 : Nat) : Int))) - F (qPt A (i + 1)) =
        polarVec (-(Real.pi / 3)) := by
      have h := toFrame_pPt_succ_sub_qPt A (k := i + 1) (j := i + 1) (by omega) (by omega)
      rw [sub_self, zero_sub] at h; exact h
    have hsub_r : F r_ip1 - F (qPt A (i + 1)) = polarVec (4 * Real.pi / 3 - ε) := by
      have huFr : (F r_ip1 - F (qPt A (i + 1))) 0 ^ 2 + (F r_ip1 - F (qPt A (i + 1))) 1 ^ 2 = 1 := by
        rw [toFrame_sub, ← dirVec_of_dist_one hq_r]; exact rotBack_unit he1 hu_r
      have hccw : ccwAngle (polarVec (-(Real.pi / 3))) (F r_ip1 - F (qPt A (i + 1))) =
          qOutAngle A (i + 1) r_ip1 := by
        rw [← hsub_p2, toFrame_sub, toFrame_sub, ← dirVec_of_dist_one hq_p2, ← dirVec_of_dist_one hq_r,
            ccwAngle_rotBack he1 hu_p2 hu_r]; rfl
      have h1 := unit_eq_polarVec_add_ccwAngle (α := -(Real.pi / 3)) huFr
      rw [hccw] at h1
      rw [h1]; congr 1; dsimp only [ε]; ring
    have hsum : F r_ip1 = F (qPt A (i + 1)) + (F r_ip1 - F (qPt A (i + 1))) := by abel
    rw [hsum, hsub_r, hFq1]
  set θ0 := α / 2 - Real.pi / 6
  set x := β - L
  set y := ε - L
  have hsr_rot_sq : (2 * Real.cos L - Real.cos y - Real.cos x) ^ 2 + (Real.sin y - Real.sin x) ^ 2 =
      dist s_i r_ip1 ^ 2 := by
    rw [← toFrame_dist (o := pPt A (((i + 1 : Nat) : Int))) (e := eVec A (i + 1)) he1,
        ← rotBack_dist (polarVec_unit θ0), dist_comm, plane_dist_sq]
    have hdiff_eq : rotBack (polarVec θ0) (F r_ip1) - rotBack (polarVec θ0) (F s_i) =
        !₂[2 * Real.cos L - Real.cos y - Real.cos x, Real.sin y - Real.sin x] := by
      rw [hFr, hFs, rotBack_add, rotBack_add, rotBack_polarVec, rotBack_polarVec,
          rotBack_polarVec, rotBack_polarVec]
      have ha1 : Real.pi / 3 - θ0 = L := by dsimp only [L, θ0]; ring
      have ha2 : Real.pi / 3 + α - θ0 = Real.pi - L := by dsimp only [L, θ0]; ring
      have ha3 : 4 * Real.pi / 3 - ε - θ0 = Real.pi - y := by dsimp only [L, θ0, y]; ring
      have ha4 : Real.pi / 3 + α - Real.pi + β - θ0 = x := by dsimp only [L, θ0, x]; ring
      rw [ha1, ha2, ha3, ha4]
      ext c; fin_cases c
      · change (Real.cos L + Real.cos (Real.pi - y)) - (Real.cos (Real.pi - L) + Real.cos x) =
          2 * Real.cos L - Real.cos y - Real.cos x
        rw [Real.cos_pi_sub, Real.cos_pi_sub]; ring
      · change (Real.sin L + Real.sin (Real.pi - y)) - (Real.sin (Real.pi - L) + Real.sin x) =
          Real.sin y - Real.sin x
        rw [Real.sin_pi_sub, Real.sin_pi_sub]; ring
    have h0 := plane_eq_0 hdiff_eq; have h1 := plane_eq_1 hdiff_eq
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    change _ = (rotBack (polarVec θ0) (F r_ip1) 0 - rotBack (polarVec θ0) (F s_i) 0) ^ 2 +
        (rotBack (polarVec θ0) (F r_ip1) 1 - rotBack (polarVec θ0) (F s_i) 1) ^ 2
    rw [h0, h1]
  have hxy : 2 * L + Real.pi / 3 ≤ x + y :=
    break_xy_lower hL1 hL2 (by dsimp only [x]; linarith) (by dsimp only [y]; linarith)
      (by rw [hsr_rot_sq]; nlinarith [dist_nonneg (x := s_i) (y := r_ip1)])
  -- Part 1: `τ_i + 2 τ_{i+1} + τ_{i+2} ≥ π/3` and `τ_{i+1} > 0`!
  have hpart1 : Real.pi / 3 ≤ tau1 A i + 2 * tau1 A (i + 1) + tau1 A (i + 2) := by
    dsimp only [x, y, L, α] at hxy; linarith
  have hτ1_pos : 0 < tau1 A (i + 1) := by linarith
  -- Part 2 (both sides simultaneously!): express `F s_i` and `F r_{i+1}` in polar form from `p_{i+1} = 0`!
  set a := (Real.pi - β) / 2
  set b := (Real.pi - ε) / 2
  set h := α - a - b
  have ha0 : 0 < a := by dsimp only [a]; linarith [Real.pi_pos]
  have hb0 : 0 < b := by dsimp only [b]; linarith [Real.pi_pos]
  have ha_lt : a < α / 2 := by dsimp only [L] at hβ_gt; dsimp only [a]; linarith
  have hb_lt : b < α / 2 := by dsimp only [L] at hε_gt; dsimp only [b]; linarith
  have hh0 : 0 < h := by dsimp only [h]; linarith
  have hh_lt : h < Real.pi := by dsimp only [h, α]; linarith [Real.pi_pos]
  have ha3 : a ≤ Real.pi / 3 := by dsimp only [a, α]; linarith [Real.pi_pos]
  have hb3 : b ≤ Real.pi / 3 := by dsimp only [b, α]; linarith [Real.pi_pos]
  -- Exact law of cosines in `△(p_{i+1}, s_i, r_{i+1})`: `|F s_i| = 2 cos a`, `|F r_{i+1}| = 2 cos b`, angle `h`!
  have hFs_polar : F s_i = (2 * Real.cos a) • polarVec (Real.pi / 3 + α - a) := by
    rw [hFs]
    set γ := Real.pi / 3 + α - a
    have h1 : Real.pi / 3 + α = γ + a := by dsimp only [γ]; ring
    have h2 : Real.pi / 3 + α - Real.pi + β = γ - a := by dsimp only [γ, a]; ring
    rw [h2, h1]
    ext c; fin_cases c
    · change Real.cos (γ + a) + Real.cos (γ - a) = 2 * Real.cos a * Real.cos γ
      rw [Real.cos_add γ a, Real.cos_sub γ a]; ring
    · change Real.sin (γ + a) + Real.sin (γ - a) = 2 * Real.cos a * Real.sin γ
      rw [Real.sin_add γ a, Real.sin_sub γ a]; ring
  have hFr_polar : F r_ip1 = (2 * Real.cos b) • polarVec (Real.pi / 3 + b) := by
    rw [hFr]
    set γ := Real.pi / 3 + b
    have h1 : Real.pi / 3 = γ - b := by dsimp only [γ]; ring
    have h2 : 4 * Real.pi / 3 - ε = γ + b := by dsimp only [γ, b]; ring
    rw [h2, h1]
    ext c; fin_cases c
    · change Real.cos (γ - b) + Real.cos (γ + b) = 2 * Real.cos b * Real.cos γ
      rw [Real.cos_sub γ b, Real.cos_add γ b]; ring
    · change Real.sin (γ - b) + Real.sin (γ + b) = 2 * Real.cos b * Real.sin γ
      rw [Real.sin_sub γ b, Real.sin_add γ b]; ring
  have hcos_rule : 1 ≤ 4 * Real.cos a ^ 2 + (2 * Real.cos b) ^ 2 -
      4 * (2 * Real.cos b) * Real.cos a * Real.cos h := by
    have hsq : 1 ≤ dist (F s_i) (F r_ip1) ^ 2 := by
      rw [toFrame_dist he1]; nlinarith [dist_nonneg (x := s_i) (y := r_ip1)]
    rw [plane_dist_sq, hFs_polar, hFr_polar] at hsq
    set γ1 := Real.pi / 3 + α - a
    set γ2 := Real.pi / 3 + b
    have hγ : γ1 - γ2 = h := by dsimp only [γ1, γ2, h]; ring
    have hc := Real.cos_sub γ1 γ2; rw [hγ] at hc
    have hs1 := Real.sin_sq_add_cos_sq γ1
    have hs2 := Real.sin_sq_add_cos_sq γ2
    simp only [PiLp.smul_apply, smul_eq_mul, polarVec, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hsq
    have hid : (2 * Real.cos a * Real.cos γ1 - 2 * Real.cos b * Real.cos γ2) ^ 2 +
        (2 * Real.cos a * Real.sin γ1 - 2 * Real.cos b * Real.sin γ2) ^ 2 =
        4 * Real.cos a ^ 2 + (2 * Real.cos b) ^ 2 - 4 * (2 * Real.cos b) * Real.cos a * Real.cos h := by
      linear_combination 4 * Real.cos a ^ 2 * hs1 + 4 * Real.cos b ^ 2 * hs2 +
        8 * Real.cos a * Real.cos b * hc
    linarith
  have h2cb_ge1 : 1 ≤ 2 * Real.cos b := by
    have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hb3
    rw [Real.cos_pi_div_three] at this; linarith
  have h2cb_le2 : 2 * Real.cos b ≤ 2 := by linarith [Real.cos_le_one b]
  have h2ca_ge1 : 1 ≤ 2 * Real.cos a := by
    have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ha3
    rw [Real.cos_pi_div_three] at this; linarith
  have h2ca_le2 : 2 * Real.cos a ≤ 2 := by linarith [Real.cos_le_one a]
  have hpart2_L : b ≤ tau1 A i + tau1 A (i + 1) :=
    break_side_ineq ha0 ha3 h2cb_ge1 h2cb_le2 hh0 hh_lt hcos_rule hτ0
      (by dsimp only [a]; linarith) (by dsimp only [h, α]; ring)
  have hpart2_R : a ≤ tau1 A (i + 1) + tau1 A (i + 2) := by
    have hcos_rule' : 1 ≤ 4 * Real.cos b ^ 2 + (2 * Real.cos a) ^ 2 -
        4 * (2 * Real.cos a) * Real.cos b * Real.cos h := by linarith
    have hmid_R : tau1 A (i + 1) = b + h + a - Real.pi / 3 := by dsimp only [h, α]; ring
    have hres := break_side_ineq hb0 hb3 h2ca_ge1 h2ca_le2 hh0 hh_lt hcos_rule' hτ2
      (by dsimp only [b]; linarith) hmid_R
    linarith
  exact ⟨hpart1, hτ1_pos, hpart2_L, hpart2_R⟩

/-- **Lemma A.12 (At Most One Break Among `{1, 2, 3, 4}`):**
For any ordered outward neighbor families `s_1..s_5, r_1..r_5`, at most one index `i ∈ {1, 2, 3, 4}`
satisfies `s_i ≠ r_{i+1}`! -/
theorem at_most_one_break (s r : Fin 5 → Plane)
    (hspec : ∀ k : Fin 5,
      outNbs A (k.val + 1) = {s k, r k} ∧
      qOutAngle A (k.val + 1) (s k) + Real.pi / 3 ≤ qOutAngle A (k.val + 1) (r k))
    {i j : Fin 4} (hij : i.val < j.val)
    (hi_brk : s ⟨i.val, by omega⟩ ≠ r ⟨i.val + 1, by omega⟩)
    (hj_brk : s ⟨j.val, by omega⟩ ≠ r ⟨j.val + 1, by omega⟩) : False := by
  have hi_ineq := break_turn_ineqs A (i := i.val + 1) (by omega) (by omega)
    (hspec ⟨i.val, by omega⟩).1 (hspec ⟨i.val, by omega⟩).2
    (hspec ⟨i.val + 1, by omega⟩).1 (hspec ⟨i.val + 1, by omega⟩).2 hi_brk
  have hj_ineq := break_turn_ineqs A (i := j.val + 1) (by omega) (by omega)
    (hspec ⟨j.val, by omega⟩).1 (hspec ⟨j.val, by omega⟩).2
    (hspec ⟨j.val + 1, by omega⟩).1 (hspec ⟨j.val + 1, by omega⟩).2 hj_brk
  have h7 : phiCum A 7 < Real.pi / 3 := phiCum_seven_lt A
  have hsum7 : phiCum A 7 = tau1 A 1 + tau1 A 2 + tau1 A 3 + tau1 A 4 + tau1 A 5 + tau1 A 6 + tau1 A 7 := by
    simp only [phiCum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hnn : ∀ k, 0 ≤ tau1 A k := tau1_nonneg A
  by_cases hadj : j.val = i.val + 1
  · -- Adjacent breaks `j = i + 1`: `b_i + a_{i+1} ≤ τ_{i+1} + τ_{i+2} + τ_{i+3} + τ_{i+4} < π/3`,
    -- while `b_i + a_{i+1} = (π/3 + (φ(r_{i+1}) - φ(s_{i+1}))) / 2 ≥ π/3`!
    have hgap := (hspec ⟨i.val + 1, by omega⟩).2
    have hbi := hi_ineq.2.2.1
    have haj := hj_ineq.2.2.2
    have hidx : (⟨j.val, by omega⟩ : Fin 5) = ⟨i.val + 1, by omega⟩ := Fin.ext hadj
    rw [hidx, hadj] at haj
    have h4_gen : ∀ k : Nat, k ≤ 2 →
        tau1 A (k + 1) + tau1 A (k + 1 + 1) + tau1 A (k + 1 + 1 + 1) + tau1 A (k + 1 + 1 + 2) ≤ phiCum A 7 := by
      intro k hk; rw [hsum7]
      interval_cases k
      · linarith [hnn 5, hnn 6, hnn 7]
      · linarith [hnn 1, hnn 6, hnn 7]
      · linarith [hnn 1, hnn 2, hnn 7]
    have h4 := h4_gen i.val (by omega)
    linarith
  · -- Non-adjacent breaks `j ≥ i + 2`: `(τ_i + 2 τ_{i+1} + τ_{i+2}) + (τ_j + 2 τ_{j+1} + τ_{j+2}) ≤ 2 φ_7 < 2π/3`!
    have h2_gen : ∀ k l : Nat, k ≤ 1 → l ≤ 3 → k + 2 ≤ l →
        tau1 A (k + 1) + 2 * tau1 A (k + 1 + 1) + tau1 A (k + 1 + 2) +
        (tau1 A (l + 1) + 2 * tau1 A (l + 1 + 1) + tau1 A (l + 1 + 2)) ≤ 2 * phiCum A 7 := by
      intro k l hk hl hkl; rw [hsum7]
      interval_cases k <;> interval_cases l <;>
        linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7]
    have h2 := h2_gen i.val j.val (by omega) (by omega) (by omega)
    linarith [hi_ineq.1, hj_ineq.1]

end StripCoords

/-! ## Section 6: Fully Specified `StripBreakData M` & `exists_strip_break_data` -/

/-- **Complete Verified Second-Layer Strip Specification (Proposition 2.3 / Lemmas A.7–A.12):**
Packages an `AnchoredStrip7 M` together with the exact ordered outward neighbors `r_1..r_5, s_1..s_5`,
the unique break index `hOpt ∈ {none, some 1, some 2, some 3, some 4}` matching `StripState.h` 1-to-1,
and the 7-bit flatness bitmask `zMask < 128` matching `StripState.z` 1-to-1. -/
structure StripBreakData (M : MinimalCounterexample) where
  A : AnchoredStrip7 M
  rFin : Fin 5 → Plane
  sFin : Fin 5 → Plane
  hOpt : Option Nat
  zMask : Nat
  zMask_lt : zMask < 128
  z0_iff : ∀ i : Nat, 1 ≤ i → i ≤ 7 → (z0 zMask i = true ↔ tau1 A i = 0)
  outNbs_eq : ∀ k : Fin 5, outNbs A (k.val + 1) = {sFin k, rFin k}
  s_ne_r : ∀ k : Fin 5, sFin k ≠ rFin k
  outAngle_gap : ∀ k : Fin 5,
    qOutAngle A (k.val + 1) (sFin k) + Real.pi / 3 ≤ qOutAngle A (k.val + 1) (rFin k)
  hOpt_valid : isValidHZ hOpt zMask = true
  break_iff : ∀ i : Fin 4,
    hOpt = some (i.val + 1) ↔ sFin ⟨i.val, by omega⟩ ≠ rFin ⟨i.val + 1, by omega⟩

namespace StripBreakData

variable {M : MinimalCounterexample} (B : StripBreakData M)

/-- Paper-indexed boundary vertex `p_k` (`k = -1..8`). -/
abbrev pPt (k : Int) : Plane := StripBreak.pPt B.A k
/-- Paper-indexed first-layer apex `q_j` (`j = 0..7`). -/
noncomputable abbrev qPt (j : Nat) : Plane := StripBreak.qPt B.A j
/-- Paper-indexed boundary unit edge `e_j` (`j = 0..7`). -/
noncomputable abbrev eVec (j : Nat) : Plane := StripBreak.eVec B.A j
/-- Paper-indexed clockwise turn `τ_i` (`i = 1..7`). -/
noncomputable abbrev tau1 (i : Nat) : ℝ := StripBreak.tau1 B.A i
/-- Paper-indexed second-layer rhombus apex `t_i` (`i = 1..4`). -/
noncomputable abbrev tPt (i : Nat) : Plane := StripBreak.tPt B.A i
/-- Paper-indexed outward neighbor `r_i` (`i = 1..5`). -/
def rPt (i : Nat) : Plane :=
  if h : 1 ≤ i ∧ i ≤ 5 then B.rFin ⟨i - 1, by omega⟩ else B.rFin 0
/-- Paper-indexed outward neighbor `s_i` (`i = 1..5`). -/
def sPt (i : Nat) : Plane :=
  if h : 1 ≤ i ∧ i ≤ 5 then B.sFin ⟨i - 1, by omega⟩ else B.sFin 0

lemma rPt_eq {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    B.rPt i = B.rFin ⟨i - 1, by omega⟩ := by unfold rPt; rw [dite_eq_left ⟨h1, h5⟩]

lemma sPt_eq {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    B.sPt i = B.sFin ⟨i - 1, by omega⟩ := by unfold sPt; rw [dite_eq_left ⟨h1, h5⟩]

lemma rPt_mem_outNbs {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) : B.rPt i ∈ outNbs B.A i := by
  rw [B.rPt_eq h1 h5]
  have h := B.outNbs_eq ⟨i - 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at h; rw [h]; simp

lemma sPt_mem_outNbs {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) : B.sPt i ∈ outNbs B.A i := by
  rw [B.sPt_eq h1 h5]
  have h := B.outNbs_eq ⟨i - 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at h; rw [h]; simp

lemma rPt_mem {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) : B.rPt i ∈ M.X :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (B.rPt_mem_outNbs h1 h5)).1).1

lemma sPt_mem {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) : B.sPt i ∈ M.X :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (B.sPt_mem_outNbs h1 h5)).1).1

lemma rPt_dist {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) : dist (B.qPt i) (B.rPt i) = 1 :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (B.rPt_mem_outNbs h1 h5)).1).2

lemma sPt_dist {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) : dist (B.qPt i) (B.sPt i) = 1 :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (B.sPt_mem_outNbs h1 h5)).1).2

lemma sPt_ne_rPt {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) : B.sPt i ≠ B.rPt i := by
  rw [B.sPt_eq h1 h5, B.rPt_eq h1 h5]; exact B.s_ne_r ⟨i - 1, by omega⟩

lemma break_iff_pt {i : Nat} (h1 : 1 ≤ i) (h4 : i ≤ 4) :
    B.hOpt = some i ↔ B.sPt i ≠ B.rPt (i + 1) := by
  have h := B.break_iff ⟨i - 1, by omega⟩
  have hL : (B.hOpt = some ((⟨i - 1, by omega⟩ : Fin 4).val + 1)) ↔ (B.hOpt = some i) := by
    have : (⟨i - 1, by omega⟩ : Fin 4).val + 1 = i := by dsimp only; omega
    rw [this]
  have hR : (B.sFin ⟨(⟨i - 1, by omega⟩ : Fin 4).val, by omega⟩ ≠
      B.rFin ⟨(⟨i - 1, by omega⟩ : Fin 4).val + 1, by omega⟩) ↔ (B.sPt i ≠ B.rPt (i + 1)) := by
    rw [B.sPt_eq h1 (by omega), B.rPt_eq (by omega) (by omega)]
    have hidx : (⟨(⟨i - 1, by omega⟩ : Fin 4).val + 1, by omega⟩ : Fin 5) = ⟨i + 1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
  exact hL.symm.trans (h.trans hR)

lemma nonbreak_eq_tPt {i : Nat} (h1 : 1 ≤ i) (h4 : i ≤ 4) (hnb : B.hOpt ≠ some i) :
    B.sPt i = B.tPt i ∧ B.rPt (i + 1) = B.tPt i := by
  have heq : B.sPt i = B.rPt (i + 1) := by
    by_contra hne; exact hnb ((B.break_iff_pt h1 h4).mpr hne)
  exact StripBreak.nonbreak_eq_tPt B.A h1 h4 (B.sPt_mem_outNbs h1 (by omega))
    (B.rPt_mem_outNbs (by omega) (by omega)) heq

lemma tPt_mem_of_nonbreak {i : Nat} (h1 : 1 ≤ i) (h4 : i ≤ 4) (hnb : B.hOpt ≠ some i) :
    B.tPt i ∈ M.X := by
  rw [← (B.nonbreak_eq_tPt h1 h4 hnb).1]; exact B.sPt_mem h1 (by omega)

lemma qOutAngle_s_bounds {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    2 * Real.pi / 3 - B.tau1 (i + 1) ≤ qOutAngle B.A i (B.sPt i) ∧
    qOutAngle B.A i (B.sPt i) ≤ 2 * Real.pi / 3 + B.tau1 i := by
  have h1' := (qOutAngle_bounds B.A h1 (by omega) (B.sPt_mem_outNbs h1 h5)).1
  have h2' := (qOutAngle_bounds B.A h1 (by omega) (B.rPt_mem_outNbs h1 h5)).2
  have hg := B.outAngle_gap ⟨i - 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at hg
  rw [B.sPt_eq h1 h5] at h1' ⊢
  rw [B.rPt_eq h1 h5] at h2'
  exact ⟨h1', by change _ ≤ 2 * Real.pi / 3 + StripBreak.tau1 B.A i; linarith⟩

lemma qOutAngle_r_bounds {i : Nat} (h1 : 1 ≤ i) (h5 : i ≤ 5) :
    Real.pi - B.tau1 (i + 1) ≤ qOutAngle B.A i (B.rPt i) ∧
    qOutAngle B.A i (B.rPt i) ≤ Real.pi + B.tau1 i := by
  have h1' := (qOutAngle_bounds B.A h1 (by omega) (B.sPt_mem_outNbs h1 h5)).1
  have h2' := (qOutAngle_bounds B.A h1 (by omega) (B.rPt_mem_outNbs h1 h5)).2
  have hg := B.outAngle_gap ⟨i - 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at hg
  rw [B.sPt_eq h1 h5] at h1'
  rw [B.rPt_eq h1 h5] at h2' ⊢
  exact ⟨by change Real.pi - StripBreak.tau1 B.A (i + 1) ≤ _; linarith, h2'⟩

lemma break_turn_sum {i : Nat} (h1 : 1 ≤ i) (h4 : i ≤ 4) (hbrk : B.hOpt = some i) :
    Real.pi / 3 ≤ B.tau1 i + 2 * B.tau1 (i + 1) + B.tau1 (i + 2) ∧ 0 < B.tau1 (i + 1) := by
  have hne := (B.break_iff_pt h1 h4).mp hbrk
  rw [B.sPt_eq h1 (by omega), B.rPt_eq (by omega) (by omega)] at hne
  have hne' : B.sFin ⟨i - 1, by omega⟩ ≠ B.rFin ⟨i - 1 + 1, by omega⟩ := by
    convert hne using 2; ext; dsimp only; omega
  have hs1 := B.outNbs_eq ⟨i - 1, by omega⟩
  have hg1 := B.outAngle_gap ⟨i - 1, by omega⟩
  have hs2 := B.outNbs_eq ⟨i - 1 + 1, by omega⟩
  have hg2 := B.outAngle_gap ⟨i - 1 + 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at hs1 hg1
  have hi_eq : (⟨i - 1 + 1, by omega⟩ : Fin 5).val + 1 = i + 1 := by dsimp only; omega
  rw [hi_eq] at hs2 hg2
  have hineq := break_turn_ineqs B.A h1 h4 hs1 hg1 hs2 hg2 hne'
  exact ⟨hineq.1, hineq.2.1⟩

lemma break_strict_cross {i : Nat} (h1 : 1 ≤ i) (h4 : i ≤ 4) (hbrk : B.hOpt = some i) :
    1 < dist (B.sPt i) (B.qPt (i + 1)) ∧ 1 < dist (B.rPt (i + 1)) (B.qPt i) := by
  have hne := (B.break_iff_pt h1 h4).mp hbrk
  rw [B.sPt_eq h1 (by omega), B.rPt_eq (by omega) (by omega)] at hne ⊢
  have hne' : B.sFin ⟨i - 1, by omega⟩ ≠ B.rFin ⟨i - 1 + 1, by omega⟩ := by
    convert hne using 2; ext; dsimp only; omega
  have hs1 := B.outNbs_eq ⟨i - 1, by omega⟩
  have hg1 := B.outAngle_gap ⟨i - 1, by omega⟩
  have hs2 := B.outNbs_eq ⟨i - 1 + 1, by omega⟩
  have hg2 := B.outAngle_gap ⟨i - 1 + 1, by omega⟩
  rw [show i - 1 + 1 = i by omega] at hs1 hg1
  have hi_eq : (⟨i - 1 + 1, by omega⟩ : Fin 5).val + 1 = i + 1 := by dsimp only; omega
  rw [hi_eq] at hs2 hg2
  have hres := break_strict_cross_sep B.A h1 h4 hs1 hg1 hs2 hg2 hne'
  refine ⟨hres.1, ?_⟩
  have hidx : (⟨i + 1 - 1, by omega⟩ : Fin 5) = ⟨i - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hidx]; exact hres.2

/-- Canonical base embedding of `p, q, t, r, s` vertex IDs into `Plane`. -/
noncomputable def baseEmb (u : VId) : Option Plane :=
  match u with
  | .p k => if -1 ≤ k ∧ k ≤ 8 then some (B.pPt k) else none
  | .q j => if j ≤ 7 then some (B.qPt j) else none
  | .t i => if isTDef B.hOpt i then some (B.tPt i) else none
  | .r i => if 1 ≤ i ∧ i ≤ 5 then some (B.rPt i) else none
  | .s i => if 1 ≤ i ∧ i ≤ 5 then some (B.sPt i) else none
  | _ => none

def baseSepPQT_rank : VId → Option (Nat × Int)
  | .p i => some (0, i)
  | .q i => some (1, Int.ofNat i)
  | .t i => some (2, Int.ofNat i)
  | _ => none

def baseSepPQT_ordered_pair (z : Nat) (at_ : Nat) (ai : Int) (bt : Nat) (bi : Int) : Bool :=
  if at_ == 0 && ai == -1 then decide (bi ≥ 1)
  else if at_ == 0 && bt == 0 then decide (bi - ai ≥ 2)
  else if at_ == 0 && bt == 1 then ai != bi && ai != bi + 1
  else if at_ == 0 && bt == 2 then true
  else if at_ == 1 && bt == 1 then
    decide (bi - ai ≥ 2) || (bi == ai + 1 && !z0 z bi.toNat)
  else if at_ == 1 && bt == 2 then ai != bi && ai != bi + 1
  else if at_ == 2 && bt == 2 then
    decide (bi - ai ≥ 2) || (bi == ai + 1 && !(z0 z bi.toNat && z0 z (bi.toNat + 1)))
  else false

lemma baseSepPQT_eq_ranked (z : Nat) (u v : VId) :
    StripState.baseSepPQT z u v =
      match baseSepPQT_rank u, baseSepPQT_rank v with
      | some (tu, iu), some (tv, iv) =>
        if tu > tv || (tu == tv && iu > iv) then baseSepPQT_ordered_pair z tv iv tu iu
        else baseSepPQT_ordered_pair z tu iu tv iv
      | _, _ => false := by
  unfold StripState.baseSepPQT baseSepPQT_ordered_pair
  change (match baseSepPQT_rank u, baseSepPQT_rank v with
    | some (tu, iu), some (tv, iv) =>
      let (at_, ai, bt, bi) :=
        if tu > tv || (tu == tv && iu > iv) then (tv, iv, tu, iu) else (tu, iu, tv, iv)
      if at_ == 0 && ai == -1 then decide (bi ≥ 1)
      else if at_ == 0 && bt == 0 then decide (bi - ai ≥ 2)
      else if at_ == 0 && bt == 1 then ai != bi && ai != bi + 1
      else if at_ == 0 && bt == 2 then true
      else if at_ == 1 && bt == 1 then
        decide (bi - ai ≥ 2) || (bi == ai + 1 && !z0 z bi.toNat)
      else if at_ == 1 && bt == 2 then ai != bi && ai != bi + 1
      else if at_ == 2 && bt == 2 then
        decide (bi - ai ≥ 2) || (bi == ai + 1 && !(z0 z bi.toNat && z0 z (bi.toNat + 1)))
      else false
    | _, _ => false) = _
  cases baseSepPQT_rank u with
  | none => cases baseSepPQT_rank v <;> rfl
  | some pu =>
    cases baseSepPQT_rank v with
    | none => rfl
    | some pv =>
      rcases pu with ⟨tu, iu⟩; rcases pv with ⟨tv, iv⟩
      dsimp only
      split_ifs <;> rfl

lemma baseSepPQT_comm (z : Nat) (a b : VId) :
    StripState.baseSepPQT z a b = StripState.baseSepPQT z b a := by
  rw [baseSepPQT_eq_ranked, baseSepPQT_eq_ranked]
  cases baseSepPQT_rank a with
  | none => cases baseSepPQT_rank b <;> rfl
  | some ra =>
    cases baseSepPQT_rank b with
    | none => rfl
    | some rb =>
      rcases ra with ⟨ta, ia⟩; rcases rb with ⟨tb, ib⟩
      dsimp only
      by_cases h1 : (decide (ta > tb) || (ta == tb && decide (ia > ib))) = true
      · by_cases h2 : (decide (tb > ta) || (tb == ta && decide (ib > ia))) = true
        · rw [ite_eq_left h1, ite_eq_left h2]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
          exfalso; omega
        · rw [ite_eq_left h1, ite_eq_right h2]
      · by_cases h2 : (decide (tb > ta) || (tb == ta && decide (ib > ia))) = true
        · rw [ite_eq_right h1, ite_eq_left h2]
        · rw [ite_eq_right h1, ite_eq_right h2]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_and] at h1 h2
          have ht : ta = tb := by omega
          have hi : ia = ib := by omega
          subst ht; subst hi; rfl

lemma baseSepPQT_ordered {u1 u2 : VId} {x1 x2 : Plane}
    (hs : StripState.baseSepPQT B.zMask u1 u2 = true)
    (h1 : B.baseEmb u1 = some x1) (h2 : B.baseEmb u2 = some x2)
    (hord : match u1, u2 with
      | .p i, .p j => i ≤ j
      | .p _, .q _ => True
      | .p _, .t _ => True
      | .q i, .q j => i ≤ j
      | .q _, .t _ => True
      | .t i, .t j => i ≤ j
      | _, _ => False) :
    1 < dist x1 x2 := by
  rw [baseSepPQT_eq_ranked] at hs
  cases u1 with
  | p i =>
    cases u2 with
    | p j =>
      simp only [baseEmb] at h1 h2; split_ifs at h1 h2 with hi hj
      · cases Option.some.inj h1; cases Option.some.inj h2
        simp only [baseSepPQT_rank, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
          beq_self_eq_true, true_and] at hs
        rw [ite_eq_right (by omega)] at hs
        unfold baseSepPQT_ordered_pair at hs
        by_cases him : i = -1
        · subst him
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hs
          have h := sep_pm1_p B.A (j := j.toNat) (by omega) (by omega)
          rwa [show ((j.toNat : Nat) : Int) = j by omega] at h
        · have hc1 : (0 == 0 && i == -1) = false := by simp [him]
          rw [hc1] at hs
          simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self,
            decide_eq_true_eq] at hs
          have h := sep_p_p B.A (a := i.toNat) (b := j.toNat) (by omega) (by omega)
          rwa [show ((i.toNat : Nat) : Int) = i by omega,
               show ((j.toNat : Nat) : Int) = j by omega] at h
    | q j =>
      simp only [baseEmb] at h1 h2; split_ifs at h1 h2 with hi hj
      · cases Option.some.inj h1; cases Option.some.inj h2
        simp only [baseSepPQT_rank] at hs
        have hc0 : (decide (0 > 1) || (0 == 1 && decide (i > Int.ofNat j))) = false := by simp
        rw [hc0] at hs
        simp only [Bool.false_eq_true, ↓reduceIte, baseSepPQT_ordered_pair] at hs
        by_cases him : i = -1
        · subst him
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq,
            Int.ofNat_eq_natCast] at hs
          exact sep_pm1_q B.A (by omega) hj
        · have hc1 : (0 == 0 && i == -1) = false := by simp [him]
          rw [hc1] at hs
          have hc2 : ((0 : Nat) == 0 && (1 : Nat) == 0) = false := rfl
          have hc3 : ((0 : Nat) == 0 && (1 : Nat) == 1) = true := rfl
          rw [hc2, hc3] at hs
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
            Int.ofNat_eq_natCast] at hs
          have h := sep_p_q B.A (a := i.toNat) (b := j) (by omega) hj (by omega) (by omega)
          rwa [show ((i.toNat : Nat) : Int) = i by omega] at h
    | t j =>
      simp only [baseEmb, isTDef, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      split_ifs at h1 h2 with hi hj
      · cases Option.some.inj h1; cases Option.some.inj h2
        by_cases him : i = -1
        · subst him; exact sep_pm1_t B.A hj.1.1 (by omega)
        · have h := sep_p_t B.A (a := i.toNat) (b := j) (by omega) (by omega)
          rwa [show ((i.toNat : Nat) : Int) = i by omega] at h
    | _ => exact hord.elim
  | q i =>
    cases u2 with
    | q j =>
      simp only [baseEmb] at h1 h2; split_ifs at h1 h2 with hi hj
      · cases Option.some.inj h1; cases Option.some.inj h2
        simp only [baseSepPQT_rank, Int.ofNat_eq_natCast] at hs
        have hc0 : (decide (1 > 1) || (1 == 1 && decide ((i : Int) > (j : Int)))) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by omega, Or.inr (by omega)⟩
        rw [hc0] at hs
        dsimp only [baseSepPQT_ordered_pair] at hs
        have hstep :
            (if ((1 : Nat) == 0 && (i : Int) == -1) = true then decide ((j : Int) ≥ 1)
             else if ((1 : Nat) == 0 && (1 : Nat) == 0) = true then decide ((j : Int) - (i : Int) ≥ 2)
             else if ((1 : Nat) == 0 && (1 : Nat) == 1) = true then (i : Int) != (j : Int) && (i : Int) != (j : Int) + 1
             else if ((1 : Nat) == 0 && (1 : Nat) == 2) = true then true
             else if ((1 : Nat) == 1 && (1 : Nat) == 1) = true then
               decide ((j : Int) - (i : Int) ≥ 2) || ((j : Int) == (i : Int) + 1 && !z0 B.zMask ((j : Int)).toNat)
             else if ((1 : Nat) == 1 && (1 : Nat) == 2) = true then (i : Int) != (j : Int) && (i : Int) != (j : Int) + 1
             else if ((1 : Nat) == 2 && (1 : Nat) == 2) = true then
               decide ((j : Int) - (i : Int) ≥ 2) || ((j : Int) == (i : Int) + 1 && !(z0 B.zMask ((j : Int)).toNat && z0 B.zMask (((j : Int)).toNat + 1)))
             else false) =
            (decide ((j : Int) - (i : Int) ≥ 2) || ((j : Int) == (i : Int) + 1 && !z0 B.zMask ((j : Int)).toNat)) := rfl
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [hstep] at hs
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          Bool.not_eq_true'] at hs
        rcases hs with hge2 | ⟨hsucc, hz0⟩
        · exact sep_q_q B.A (by omega) hj
        · have hj1 : 1 ≤ j := by omega
          have hne0 : B.tau1 j ≠ 0 := fun ht0 => by
            have := (B.z0_iff j hj1 hj).mpr ht0
            simp only [Int.toNat_natCast] at hz0
            rw [this] at hz0; cases hz0
          have hpos : 0 < B.tau1 j := lt_of_le_of_ne (tau1_nonneg B.A j) hne0.symm
          have h := dist_q_prev_gt_one_of_pos B.A hj1 hj hpos
          rwa [show j - 1 = i by omega] at h
    | t j =>
      simp only [baseEmb, isTDef, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      split_ifs at h1 h2 with hi hj
      · cases Option.some.inj h1; cases Option.some.inj h2
        simp only [baseSepPQT_rank, Int.ofNat_eq_natCast] at hs
        have hc0 : (decide (1 > 2) || (1 == 2 && decide ((i : Int) > (j : Int)))) = false := by simp
        rw [hc0] at hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        have hstep : baseSepPQT_ordered_pair B.zMask 1 (i : Int) 2 (j : Int) =
            ((i : Int) != (j : Int) && (i : Int) != (j : Int) + 1) := rfl
        rw [hstep] at hs
        simp only [Bool.and_eq_true, bne_iff_ne] at hs
        exact sep_q_t B.A hi (by omega) (by omega) (by omega)
    | _ => exact hord.elim
  | t i =>
    cases u2 with
    | t j =>
      simp only [baseEmb, isTDef, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      split_ifs at h1 h2 with hi hj
      · cases Option.some.inj h1; cases Option.some.inj h2
        simp only [baseSepPQT_rank, Int.ofNat_eq_natCast] at hs
        have hc0 : (decide (2 > 2) || (2 == 2 && decide ((i : Int) > (j : Int)))) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by omega, Or.inr (by omega)⟩
        rw [hc0] at hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        have hstep : baseSepPQT_ordered_pair B.zMask 2 (i : Int) 2 (j : Int) =
            (decide ((j : Int) - (i : Int) ≥ 2) ||
              ((j : Int) == (i : Int) + 1 && !(z0 B.zMask ((j : Int)).toNat && z0 B.zMask (((j : Int)).toNat + 1)))) := rfl
        rw [hstep] at hs
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          Bool.not_eq_true'] at hs
        rcases hs with hge2 | ⟨hsucc, hz0⟩
        · exact sep_t_t B.A (by omega) (by omega)
        · have hj_eq : j = i + 1 := by omega
          subst hj_eq
          have hne : ¬ (B.tau1 (i + 1) = 0 ∧ B.tau1 (i + 2) = 0) := by
            rintro ⟨h1', h2'⟩
            have hz1 := (B.z0_iff (i + 1) (by omega) (by omega)).mpr h1'
            have hz2 := (B.z0_iff (i + 2) (by omega) (by omega)).mpr h2'
            simp only [Int.toNat_natCast] at hz0
            rw [show i + 1 + 1 = i + 2 by omega, hz1, hz2] at hz0
            simp at hz0
          exact dist_t_succ_gt_one_of_ne B.A (by omega) hne
    | _ => exact hord.elim
  | _ => exact hord.elim

/-- **Soundness of `baseSepPQT B.zMask` (Lemmas A.7 & A.9):**
Whenever `baseSepPQT B.zMask u v = true` and `u, v` are valid base `p/q/t` vertices,
their Euclidean distance is strictly `> 1`! -/
theorem baseSepPQT_sound {u v : VId} {x y : Plane}
    (hsep : StripState.baseSepPQT B.zMask u v = true)
    (hx : B.baseEmb u = some x) (hy : B.baseEmb v = some y) :
    1 < dist x y := by
  cases u with
  | p i =>
    cases v with
    | p j =>
      by_cases h : i ≤ j
      · exact B.baseSepPQT_ordered hsep hx hy h
      · rw [dist_comm]; exact B.baseSepPQT_ordered (by rwa [baseSepPQT_comm]) hy hx (by omega)
    | q j => exact B.baseSepPQT_ordered hsep hx hy trivial
    | t j => exact B.baseSepPQT_ordered hsep hx hy trivial
    | _ => simp [StripState.baseSepPQT] at hsep
  | q i =>
    cases v with
    | p j => rw [dist_comm]; exact B.baseSepPQT_ordered (by rwa [baseSepPQT_comm]) hy hx trivial
    | q j =>
      by_cases h : i ≤ j
      · exact B.baseSepPQT_ordered hsep hx hy h
      · rw [dist_comm]; exact B.baseSepPQT_ordered (by rwa [baseSepPQT_comm]) hy hx (by omega)
    | t j => exact B.baseSepPQT_ordered hsep hx hy trivial
    | _ => simp [StripState.baseSepPQT] at hsep
  | t i =>
    cases v with
    | p j => rw [dist_comm]; exact B.baseSepPQT_ordered (by rwa [baseSepPQT_comm]) hy hx trivial
    | q j => rw [dist_comm]; exact B.baseSepPQT_ordered (by rwa [baseSepPQT_comm]) hy hx trivial
    | t j =>
      by_cases h : i ≤ j
      · exact B.baseSepPQT_ordered hsep hx hy h
      · rw [dist_comm]; exact B.baseSepPQT_ordered (by rwa [baseSepPQT_comm]) hy hx (by omega)
    | _ => simp [StripState.baseSepPQT] at hsep
  | _ => simp [StripState.baseSepPQT] at hsep

/-- Projection to `StripGeoContext M` (closing Gate 8A M-4). -/
noncomputable def toStripGeoContext : StripGeoContext M where
  strip := B.A
  rNb := B.rFin
  sNb := B.sFin
  h := match B.hOpt with
    | some 1 => .b1
    | some 2 => .b2
    | some 3 => .b3
    | some 4 => .b4
    | _ => .none
  z := fun i => z0 B.zMask (i.val + 1)
  z_spec := fun i => by
    have h := B.z0_iff (i.val + 1) (by omega) (by omega)
    rw [h]; unfold StripBreak.tau1; rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [Nat.add_sub_cancel]

end StripBreakData

/-- **Main Pillar II Part 1 Theorem (Proposition 2.3 Complete Construction):**
Every minimal `5/19`-counterexample `M` (after one horizontal reflection `M.reflect`) admits a
complete verified `StripBreakData M.reflect` satisfying Lemmas A.7–A.12! -/
theorem exists_strip_break_data (M : MinimalCounterexample) :
    Nonempty (StripBreakData M.reflect) := by
  classical
  obtain ⟨A⟩ := exists_anchored_strip_7 M
  have hex : ∀ k : Fin 5, ∃ p : Plane × Plane,
      outNbs A (k.val + 1) = {p.1, p.2} ∧ p.1 ≠ p.2 ∧
      qOutAngle A (k.val + 1) p.1 + Real.pi / 3 ≤ qOutAngle A (k.val + 1) p.2 := fun k => by
    obtain ⟨s, r, h1, h2, h3, _⟩ := exists_ordered_outNbs A (i := k.val + 1) (by omega) (by omega)
    exact ⟨(s, r), h1, h2, h3⟩
  let sFin : Fin 5 → Plane := fun k => (Classical.choose (hex k)).1
  let rFin : Fin 5 → Plane := fun k => (Classical.choose (hex k)).2
  have hspec : ∀ k : Fin 5,
      outNbs A (k.val + 1) = {sFin k, rFin k} ∧ sFin k ≠ rFin k ∧
      qOutAngle A (k.val + 1) (sFin k) + Real.pi / 3 ≤ qOutAngle A (k.val + 1) (rFin k) :=
    fun k => Classical.choose_spec (hex k)
  -- Build the 7-bit flatness mask `zMask = ∑_{r < 7} (if tau1 A (r + 1) = 0 then 2^r else 0)`:
  let zBit : Nat → Nat := fun r => if tau1 A (r + 1) = 0 then 1 else 0
  let zMask : Nat := ∑ r ∈ Finset.range 7, zBit r * 2 ^ r
  have hzMask_lt : zMask < 128 := by
    have hle : zMask ≤ ∑ r ∈ Finset.range 7, 2 ^ r :=
      Finset.sum_le_sum fun r _ => by
        dsimp only [zBit]; split_ifs <;> simp
    have hsum : ∑ r ∈ Finset.range 7, 2 ^ r = 127 := by decide
    omega
  have hz0_iff : ∀ i : Nat, 1 ≤ i → i ≤ 7 → (z0 zMask i = true ↔ tau1 A i = 0) := by
    intro i hi1 hi7
    have hdiv : (zMask / 2 ^ (i - 1)) % 2 = zBit (i - 1) := by
      have hexp : zMask = zBit 0 + 2 * zBit 1 + 4 * zBit 2 + 8 * zBit 3 +
          16 * zBit 4 + 32 * zBit 5 + 64 * zBit 6 := by
        simp only [zMask, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        ring
      have hb : ∀ r, zBit r ≤ 1 := fun r => by dsimp only [zBit]; split_ifs <;> omega
      rw [hexp]
      have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
      have h4 := hb 4; have h5 := hb 5; have h6 := hb 6
      interval_cases i <;> norm_num <;> omega
    unfold z0
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hi1, hi7, true_and, hdiv]
    dsimp only [zBit]
    have hi_eq : i - 1 + 1 = i := by omega
    rw [hi_eq]
    split_ifs with h <;> simp [h]
  -- Pick unique break `hOpt ∈ {none, some 1, some 2, some 3, some 4}`:
  let isBrk : Fin 4 → Prop := fun i => sFin ⟨i.val, by omega⟩ ≠ rFin ⟨i.val + 1, by omega⟩
  let hOpt : Option Nat :=
    if isBrk 0 then some 1
    else if isBrk 1 then some 2
    else if isBrk 2 then some 3
    else if isBrk 3 then some 4
    else none
  have huniq : ∀ i j : Fin 4, isBrk i → isBrk j → i = j := by
    intro i j hi hj
    by_contra hne
    have hspec' : ∀ k : Fin 5,
        outNbs A (k.val + 1) = {sFin k, rFin k} ∧
        qOutAngle A (k.val + 1) (sFin k) + Real.pi / 3 ≤ qOutAngle A (k.val + 1) (rFin k) :=
      fun k => ⟨(hspec k).1, (hspec k).2.2⟩
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact at_most_one_break A sFin rFin hspec' hlt hi hj
    · exact at_most_one_break A sFin rFin hspec' hgt hj hi
  have hbrk_iff : ∀ i : Fin 4, hOpt = some (i.val + 1) ↔ isBrk i := by
    intro i
    fin_cases i
    · dsimp only [hOpt]; split_ifs with h0 h1 h2 h3
      · simp [h0]
      · simp [h0]
      · simp [h0]
      · simp [h0]
      · simp [h0]
    · dsimp only [hOpt]; split_ifs with h0 h1 h2 h3
      · constructor
        · intro h; cases h
        · intro hb; exact absurd (huniq 0 1 h0 hb) (by decide)
      · simp [h1]
      · simp [h1]
      · simp [h1]
      · simp [h1]
    · dsimp only [hOpt]; split_ifs with h0 h1 h2 h3
      · constructor
        · intro h; cases h
        · intro hb; exact absurd (huniq 0 2 h0 hb) (by decide)
      · constructor
        · intro h; cases h
        · intro hb; exact absurd (huniq 1 2 h1 hb) (by decide)
      · simp [h2]
      · simp [h2]
      · simp [h2]
    · dsimp only [hOpt]; split_ifs with h0 h1 h2 h3
      · constructor
        · intro h; cases h
        · intro hb; exact absurd (huniq 0 3 h0 hb) (by decide)
      · constructor
        · intro h; cases h
        · intro hb; exact absurd (huniq 1 3 h1 hb) (by decide)
      · constructor
        · intro h; cases h
        · intro hb; exact absurd (huniq 2 3 h2 hb) (by decide)
      · simp [h3]
      · simp [h3]
  have hvalid : isValidHZ hOpt zMask = true := by
    unfold isValidHZ
    simp only [Bool.and_eq_true, decide_eq_true_eq, hzMask_lt, true_and]
    have hnz : ∀ (i : Fin 4), isBrk i → z0 zMask (i.val + 2) = false := by
      intro i hi
      have hineq := break_turn_ineqs A (i := i.val + 1) (by omega) (by omega)
        (hspec ⟨i.val, by omega⟩).1 (hspec ⟨i.val, by omega⟩).2.2
        (hspec ⟨i.val + 1, by omega⟩).1 (hspec ⟨i.val + 1, by omega⟩).2.2 hi
      have hpos : 0 < tau1 A (i.val + 2) := hineq.2.1
      cases hb : z0 zMask (i.val + 2)
      · rfl
      · exfalso
        have h0 := (hz0_iff (i.val + 2) (by omega) (by omega)).mp hb
        linarith
    dsimp only [hOpt]; split_ifs with h0 h1 h2 h3
    · have h := hnz 0 h0; simp at h; simp [h]
    · have h := hnz 1 h1; simp at h; simp [h]
    · have h := hnz 2 h2; simp at h; simp [h]
    · have h := hnz 3 h3; simp at h; simp [h]
    · rfl
  exact ⟨{
    A := A
    rFin := rFin
    sFin := sFin
    hOpt := hOpt
    zMask := zMask
    zMask_lt := hzMask_lt
    z0_iff := hz0_iff
    outNbs_eq := fun k => (hspec k).1
    s_ne_r := fun k => (hspec k).2.1
    outAngle_gap := fun k => (hspec k).2.2
    hOpt_valid := hvalid
    break_iff := hbrk_iff
  }⟩

end Erdos1066.Lower5_19.StripBreak



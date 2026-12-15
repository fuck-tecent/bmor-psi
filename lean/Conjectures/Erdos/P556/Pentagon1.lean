import Conjectures.Erdos.P556.Pentagon0
import Mathlib
-- Adapted from @Oceanswave, Open Math Agents, dd4c89f5 (Apache-2.0).
-- Reorganized for 4.36, using a graph cover. Credits and license in P556.

namespace Erdos556C5
open SimpleGraph Finset
open scoped SimpleGraph
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma two_color_k4_forces_split {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S Q : Finset V} (hSc : 7 ≤ S.card) (hcov : CoversOn R B S)
    (hQS : Q ⊆ S) (hQc : Q.card = 4) (hQ : IsCliqueOn R Q) :
    IsCliqueOn R (S \ Q) := by
  classical
  have hUc : 3 ≤ (S \ Q).card := by rw [Finset.card_sdiff_of_subset hQS]; omega
  have hdegB : ∀ u ∈ S \ Q, 3 ≤ (B.neighborFinset u ∩ Q).card := by
    intro u hu
    have huS : u ∈ S := Finset.sdiff_subset hu
    have huQ : u ∉ Q := (Finset.mem_sdiff.mp hu).2
    have hR1 : (R.neighborFinset u ∩ Q).card ≤ 1 := k4_ext_le_one hRfree hQc hQ huQ
    have hsub : Q \ (R.neighborFinset u ∩ Q) ⊆ B.neighborFinset u ∩ Q := by
      intro q hq
      have hq' := Finset.mem_sdiff.mp hq
      have huq : u ≠ q := fun h => huQ (h ▸ hq'.1)
      have hnotR : ¬ R.Adj u q := fun hadj =>
        hq'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R u q).mpr hadj, hq'.1⟩)
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset B u q).mpr ((hcov u huS q (hQS hq'.1) huq).resolve_left hnotR), hq'.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hQc] at h1
    omega
  intro x hx y hy hxy
  refine (hcov x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy) hxy).resolve_right ?_
  intro hBxy
  obtain ⟨z, hz, hzx, hzy⟩ := exists_third_mem hUc x y
  have hxB := hdegB x hx
  have hyB := hdegB y hy
  have hzB := hdegB z hz
  have hi_yz := card_inter_ge_of_subset (A := B.neighborFinset y ∩ Q) (B := B.neighborFinset z ∩ Q)
    Finset.inter_subset_right Finset.inter_subset_right
  have hi_xz := card_inter_ge_of_subset (A := B.neighborFinset x ∩ Q) (B := B.neighborFinset z ∩ Q)
    Finset.inter_subset_right Finset.inter_subset_right
  obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset y ∩ Q) ∩ (B.neighborFinset z ∩ Q)).card)
  obtain ⟨q2, hq2, hq21⟩ := exists_mem_ne (by omega : 2 ≤ ((B.neighborFinset x ∩ Q) ∩ (B.neighborFinset z ∩ Q)).card) q1
  have hq1_y := (Finset.mem_inter.mp hq1).1
  have hq1_z := (Finset.mem_inter.mp hq1).2
  have hq2_x := (Finset.mem_inter.mp hq2).1
  have hq2_z := (Finset.mem_inter.mp hq2).2
  have hq1Q : q1 ∈ Q := (Finset.mem_inter.mp hq1_y).2
  have hq2Q : q2 ∈ Q := (Finset.mem_inter.mp hq2_x).2
  have hyq1 : B.Adj y q1 := (SimpleGraph.mem_neighborFinset B y q1).mp (Finset.mem_inter.mp hq1_y).1
  have hzq1 : B.Adj z q1 := (SimpleGraph.mem_neighborFinset B z q1).mp (Finset.mem_inter.mp hq1_z).1
  have hxq2 : B.Adj x q2 := (SimpleGraph.mem_neighborFinset B x q2).mp (Finset.mem_inter.mp hq2_x).1
  have hzq2 : B.Adj z q2 := (SimpleGraph.mem_neighborFinset B z q2).mp (Finset.mem_inter.mp hq2_z).1
  have hxQ := (Finset.mem_sdiff.mp hx).2
  have hyQ := (Finset.mem_sdiff.mp hy).2
  have hzQ := (Finset.mem_sdiff.mp hz).2
  exact hBfree (five_cycle_of_vertices
    hxy (fun h => hxQ (h ▸ hq1Q)) hzx.symm (fun h => hxQ (h ▸ hq2Q))
    (fun h => hyQ (h ▸ hq1Q)) hzy.symm (fun h => hyQ (h ▸ hq2Q))
    (fun (h : q1 = z) => hzQ (h ▸ hq1Q)) hq21.symm (fun h => hzQ (h ▸ hq2Q))
    hBxy hyq1 hzq1.symm hzq2 hxq2.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma two_color_k7_structure {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S : Finset V} (hSc : S.card = 7) (hcov : CoversOn R B S) :
    (∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = 4 ∧ Y.card = 3 ∧ IsCliqueOn R X ∧ IsCliqueOn R Y ∧
      ∃ x0 ∈ X, ∀ x ∈ X.erase x0, ∀ y ∈ Y, B.Adj x y) ∨
    (∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = 4 ∧ Y.card = 3 ∧ IsCliqueOn B X ∧ IsCliqueOn B Y ∧
      ∃ x0 ∈ X, ∀ x ∈ X.erase x0, ∀ y ∈ Y, R.Adj x y) := by
  classical
  have hbuild : ∀ (G1 G2 : SimpleGraph V) [DecidableRel G1.Adj] [DecidableRel G2.Adj],
      ¬ cycleGraph 5 ⊑ G1 → ¬ cycleGraph 5 ⊑ G2 → CoversOn G1 G2 S →
      ∀ X ⊆ S, X.card = 4 → IsCliqueOn G1 X →
      ∃ Y : Finset V, Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧ Y.card = 3 ∧ IsCliqueOn G1 Y ∧
        ∃ x0 ∈ X, ∀ x ∈ X.erase x0, ∀ y ∈ Y, G2.Adj x y := by
    intro G1 G2 _ _ h1free h2free hc12 X hXS hXc hX
    let Y := S \ X
    have hYS : Y ⊆ S := Finset.sdiff_subset
    have hXY : Disjoint X Y := Finset.disjoint_sdiff
    have hXYu : X ∪ Y = S := Finset.union_sdiff_of_subset hXS
    have hYc : Y.card = 3 := by rw [Finset.card_sdiff_of_subset hXS, hSc, hXc]
    have hY : IsCliqueOn G1 Y := two_color_k4_forces_split h1free h2free (by omega) hc12 hXS hXc hX
    have hex_x0 : ∃ x0 ∈ X, ∀ x ∈ X.erase x0, ∀ y ∈ Y, ¬ G1.Adj x y := by
      by_cases hex : ∃ x0 ∈ X, ∃ y0 ∈ Y, G1.Adj x0 y0
      · rcases hex with ⟨x0, hx0, y0, hy0, he0⟩
        refine ⟨x0, hx0, fun x hx y hy he => ?_⟩
        have hxX := Finset.mem_of_mem_erase hx
        have hxx0 := Finset.ne_of_mem_erase hx
        have hx0Y : x0 ∉ Y := Finset.disjoint_left.mp hXY hx0
        have hxY : x ∉ Y := Finset.disjoint_left.mp hXY hxX
        have hy_eq : y0 = y :=
          k3_no_cross_edge h1free hYc hY hx0Y hxY (hX x0 hx0 x hxX hxx0.symm) hy0 hy he0 he
        subst y
        have hdeg : 2 ≤ (G1.neighborFinset y0 ∩ X).card := by
          have hsub : ({x0, x} : Finset V) ⊆ G1.neighborFinset y0 ∩ X := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G1 y0 z).mpr he0.symm, hx0⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G1 y0 z).mpr he.symm, hxX⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hxx0.symm] at this
          exact this
        have hle1 := k4_ext_le_one h1free hXc hX (Finset.disjoint_right.mp hXY hy0)
        omega
      · push Not at hex
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
        exact ⟨x0, hx0, fun x hx y hy => hex x (Finset.mem_of_mem_erase hx) y hy⟩
    obtain ⟨x0, hx0, hno1⟩ := hex_x0
    refine ⟨Y, hYS, hXY, hXYu, hYc, hY, x0, hx0, fun x hx y hy => ?_⟩
    have hxX := Finset.mem_of_mem_erase hx
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hXY hxX (h ▸ hy)
    exact (hc12 x (hXS hxX) y (hYS hy) hxy).resolve_left (hno1 x hx y hy)
  obtain ⟨Q, hQS, hQc, hQ⟩ := two_color_k7_has_k4 hRfree hBfree hSc hcov
  rcases hQ with hQR | hQB
  · obtain ⟨Y, hYS, hXY, hXYu, hYc, hY, x0, hx0, hB⟩ := hbuild R B hRfree hBfree hcov Q hQS hQc hQR
    exact Or.inl ⟨Q, Y, hQS, hYS, hXY, hXYu, hQc, hYc, hQR, hY, x0, hx0, hB⟩
  · have hcov' : CoversOn B R S := fun u hu v hv huv => (hcov u hu v hv huv).symm
    obtain ⟨Y, hYS, hXY, hXYu, hYc, hY, x0, hx0, hR⟩ := hbuild B R hBfree hRfree hcov' Q hQS hQc hQB
    exact Or.inr ⟨Q, Y, hQS, hYS, hXY, hXYu, hQc, hYc, hQB, hY, x0, hx0, hR⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma two_color_k8_structure {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S : Finset V} (hSc : S.card = 8) (hcov : CoversOn R B S) :
    (∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = 4 ∧ Y.card = 4 ∧ IsCliqueOn R X ∧ IsCliqueOn R Y ∧ crossSum R X Y ≤ 1) ∨
    (∃ X Y : Finset V, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X.card = 4 ∧ Y.card = 4 ∧ IsCliqueOn B X ∧ IsCliqueOn B Y ∧ crossSum B X Y ≤ 1) := by
  classical
  obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h7 : (S.erase w).card = 7 := by have := Finset.card_erase_add_one hwS; omega
  have hcov7 : CoversOn R B (S.erase w) := fun u hu v hv =>
    hcov u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  obtain ⟨Q, hQ7, hQc, hQ⟩ := two_color_k7_has_k4 hRfree hBfree h7 hcov7
  have hQS : Q ⊆ S := hQ7.trans (Finset.erase_subset w S)
  let Y := S \ Q
  have hYS : Y ⊆ S := Finset.sdiff_subset
  have hQY : Disjoint Q Y := Finset.disjoint_sdiff
  have hQYu : Q ∪ Y = S := Finset.union_sdiff_of_subset hQS
  have hYc : Y.card = 4 := by rw [Finset.card_sdiff_of_subset hQS, hSc, hQc]
  rcases hQ with hQR | hQB
  · have hYR := two_color_k4_forces_split hRfree hBfree (by omega) hcov hQS hQc hQR
    exact Or.inl ⟨Q, Y, hQS, hYS, hQY, hQYu, hQc, hYc, hQR, hYR,
      k4_disjoint_cross_le_one hRfree hQY hQc hYc hQR hYR⟩
  · have hcov' : CoversOn B R S := fun u hu v hv huv => (hcov u hu v hv huv).symm
    have hYB := two_color_k4_forces_split hBfree hRfree (by omega) hcov' hQS hQc hQB
    exact Or.inr ⟨Q, Y, hQS, hYS, hQY, hQYu, hQc, hYc, hQB, hYB,
      k4_disjoint_cross_le_one hBfree hQY hQc hYc hQB hYB⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k44_minus_one_no_both {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hBfree : ¬ cycleGraph 5 ⊑ B) {X Y : Finset V}
    (hXY : Disjoint X Y) (hXc : X.card = 4) (hYc : Y.card = 4)
    (hcov : CoversOn R B (X ∪ Y)) (hcross : crossSum R X Y ≤ 1)
    {w : V} (hwX : w ∉ X) (hwY : w ∉ Y)
    {x1 y1 : V} (hx1 : x1 ∈ X) (hy1 : y1 ∈ Y) (hwx1 : B.Adj w x1) (hwy1 : B.Adj w y1) :
    False := by
  classical
  have hB_xy : ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y → B.Adj x y := fun x hx y hy hnot =>
    (hcov x (Finset.mem_union_left Y hx) y (Finset.mem_union_right X hy)
      (fun h => Finset.disjoint_left.mp hXY hx (h ▸ hy))).resolve_left hnot
  have hex_x2 : ∃ x2 ∈ X.erase x1, (R.neighborFinset x2 ∩ Y).card = 0 := by
    by_contra hall
    push Not at hall
    have hsum : 3 ≤ crossSum R (X.erase x1) Y := by
      calc 3 = (X.erase x1).card := by rw [Finset.card_erase_of_mem hx1, hXc]
        _ = ∑ _x ∈ X.erase x1, 1 := by simp
        _ ≤ ∑ x ∈ X.erase x1, (R.neighborFinset x ∩ Y).card :=
          Finset.sum_le_sum fun x hx => by have := hall x hx; omega
    have hle := crossSum_mono_left R (Finset.erase_subset x1 X) (C := Y)
    omega
  have hex_y2 : ∃ y2 ∈ Y.erase y1, (R.neighborFinset y2 ∩ X).card = 0 := by
    by_contra hall
    push Not at hall
    have hsum : 3 ≤ crossSum R (Y.erase y1) X := by
      calc 3 = (Y.erase y1).card := by rw [Finset.card_erase_of_mem hy1, hYc]
        _ = ∑ _y ∈ Y.erase y1, 1 := by simp
        _ ≤ ∑ y ∈ Y.erase y1, (R.neighborFinset y ∩ X).card :=
          Finset.sum_le_sum fun y hy => by have := hall y hy; omega
    have hle := crossSum_mono_left R (Finset.erase_subset y1 Y) (C := X)
    rw [crossSum_comm R Y X] at hle
    omega
  obtain ⟨x2, hx2e, hx20⟩ := hex_x2
  obtain ⟨y2, hy2e, hy20⟩ := hex_y2
  have hx2 : x2 ∈ X := Finset.mem_of_mem_erase hx2e
  have h12x : x2 ≠ x1 := Finset.ne_of_mem_erase hx2e
  have hy2 : y2 ∈ Y := Finset.mem_of_mem_erase hy2e
  have h12y : y2 ≠ y1 := Finset.ne_of_mem_erase hy2e
  have hnotR_x2 : ∀ y ∈ Y, ¬ R.Adj x2 y := by
    intro y hy hadj
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hx20
    exact hx20 y (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R x2 y).mpr hadj, hy⟩)
  have hnotR_y2 : ∀ x ∈ X, ¬ R.Adj x y2 := by
    intro x hx hadj
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hy20
    exact hy20 x (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R y2 x).mpr hadj.symm, hx⟩)
  have hneXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hXY hx (h ▸ hy)
  exact hBfree (five_cycle_of_vertices
    (fun (h : w = x1) => hwX (h ▸ hx1)) (fun (h : w = y2) => hwY (h ▸ hy2))
    (fun (h : w = x2) => hwX (h ▸ hx2)) (fun (h : w = y1) => hwY (h ▸ hy1))
    (hneXY x1 hx1 y2 hy2) h12x.symm (hneXY x1 hx1 y1 hy1)
    (hneXY x2 hx2 y2 hy2).symm h12y (hneXY x2 hx2 y1 hy1)
    hwx1 (hB_xy x1 hx1 y2 hy2 (hnotR_y2 x1 hx1))
    (hB_xy x2 hx2 y2 hy2 (hnotR_x2 y2 hy2)).symm
    (hB_xy x2 hx2 y1 hy1 (hnotR_x2 y1 hy1)) hwy1.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma ramsey_c5_2color_9 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S : Finset V} (hSc : S.card = 9) (hcov : CoversOn R B S) : False := by
  classical
  obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h8 : (S.erase w).card = 8 := by have := Finset.card_erase_add_one hwS; omega
  have hcov8 : CoversOn R B (S.erase w) := fun u hu v hv =>
    hcov u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  have hkill : ∀ (G1 G2 : SimpleGraph V) [DecidableRel G1.Adj] [DecidableRel G2.Adj],
      ¬ cycleGraph 5 ⊑ G1 → ¬ cycleGraph 5 ⊑ G2 → CoversOn G1 G2 S →
      ∀ X Y : Finset V, X ⊆ S.erase w → Y ⊆ S.erase w → Disjoint X Y → X ∪ Y = S.erase w →
      X.card = 4 → Y.card = 4 → IsCliqueOn G1 X → IsCliqueOn G1 Y → crossSum G1 X Y ≤ 1 → False := by
    intro G1 G2 _ _ h1free h2free hc12 X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
    have hwX : w ∉ X := fun h => Finset.notMem_erase w S (hX8 h)
    have hwY : w ∉ Y := fun h => Finset.notMem_erase w S (hY8 h)
    have h1X := k4_ext_le_one h1free hXc hX hwX
    have h1Y := k4_ext_le_one h1free hYc hY hwY
    have hexX : ∃ x1 ∈ X, G2.Adj w x1 := by
      have hpos : 0 < (X \ (G1.neighborFinset w ∩ X)).card := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hpos
      have hx1' := Finset.mem_sdiff.mp hx1
      have hnot1 : ¬ G1.Adj w x1 := fun h =>
        hx1'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G1 w x1).mpr h, hx1'.1⟩)
      exact ⟨x1, hx1'.1, (hc12 w hwS x1 (Finset.mem_of_mem_erase (hX8 hx1'.1))
        (fun h => hwX (h ▸ hx1'.1))).resolve_left hnot1⟩
    have hexY : ∃ y1 ∈ Y, G2.Adj w y1 := by
      have hpos : 0 < (Y \ (G1.neighborFinset w ∩ Y)).card := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hpos
      have hy1' := Finset.mem_sdiff.mp hy1
      have hnot1 : ¬ G1.Adj w y1 := fun h =>
        hy1'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G1 w y1).mpr h, hy1'.1⟩)
      exact ⟨y1, hy1'.1, (hc12 w hwS y1 (Finset.mem_of_mem_erase (hY8 hy1'.1))
        (fun h => hwY (h ▸ hy1'.1))).resolve_left hnot1⟩
    obtain ⟨x1, hx1, hwx1⟩ := hexX
    obtain ⟨y1, hy1, hwy1⟩ := hexY
    have hcovXY : CoversOn G1 G2 (X ∪ Y) := by
      rw [hXYu]
      exact fun u hu v hv => hc12 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    exact k44_minus_one_no_both h2free hXY hXc hYc hcovXY hcross hwX hwY hx1 hy1 hwx1 hwy1
  rcases two_color_k8_structure hRfree hBfree h8 hcov8 with
    ⟨X, Y, hX8, hY8, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩ |
    ⟨X, Y, hX8, hY8, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩
  · exact hkill R B hRfree hBfree hcov X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
  · exact hkill B R hBfree hRfree (fun u hu v hv huv => (hcov u hu v hv huv).symm)
      X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k9_minus_le2_edges_ramsey {V : Type*} [Fintype V] [DecidableEq V]
    {G0 G1 G2 : SimpleGraph V} [DecidableRel G0.Adj] [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    (_h0free : ¬ cycleGraph 5 ⊑ G0) (h1free : ¬ cycleGraph 5 ⊑ G1) (h2free : ¬ cycleGraph 5 ⊑ G2)
    (hcov3 : ∀ u v : V, u ≠ v → G0.Adj u v ∨ G1.Adj u v ∨ G2.Adj u v)
    {S : Finset V} (hSc : S.card = 9) : 3 ≤ edgeCount G0 S := by
  classical
  by_contra hlt
  push Not at hlt
  have hcase1 : ∀ u ∈ S, edgeCount G0 (S.erase u) = 0 → False := by
    intro u huS he0
    have hind : IsIndepOn G0 (S.erase u) := (edgeCount_eq_zero_iff G0 (S.erase u)).mp he0
    have hcov8 : CoversOn G1 G2 (S.erase u) := fun a ha b hb hab =>
      (hcov3 a b hab).resolve_left (hind a ha b hb)
    have h8 : (S.erase u).card = 8 := by have := Finset.card_erase_add_one huS; omega
    have hdu0 : (G0.neighborFinset u ∩ S.erase u).card ≤ 2 := by
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u S)
      rw [Finset.insert_erase huS, he0] at h1
      omega
    have hkill : ∀ (Ga Gb : SimpleGraph V) [DecidableRel Ga.Adj] [DecidableRel Gb.Adj],
        ¬ cycleGraph 5 ⊑ Ga → ¬ cycleGraph 5 ⊑ Gb →
        (∀ a b : V, a ≠ b → G0.Adj a b ∨ Ga.Adj a b ∨ Gb.Adj a b) →
        ∀ X Y : Finset V, X ⊆ S.erase u → Y ⊆ S.erase u → Disjoint X Y → X ∪ Y = S.erase u →
        X.card = 4 → Y.card = 4 → IsCliqueOn Ga X → IsCliqueOn Ga Y → crossSum Ga X Y ≤ 1 → False := by
      intro Ga Gb _ _ hafree hbfree hc3 X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
      have huX : u ∉ X := fun h => Finset.notMem_erase u S (hX8 h)
      have huY : u ∉ Y := fun h => Finset.notMem_erase u S (hY8 h)
      have haX := k4_ext_le_one hafree hXc hX huX
      have haY := k4_ext_le_one hafree hYc hY huY
      have h0X : (G0.neighborFinset u ∩ X).card ≤ 2 :=
        (Finset.card_le_card (inter_mono_right hX8)).trans hdu0
      have h0Y : (G0.neighborFinset u ∩ Y).card ≤ 2 :=
        (Finset.card_le_card (inter_mono_right hY8)).trans hdu0
      have hexX : ∃ x1 ∈ X, Gb.Adj u x1 := by
        have hsub : (G0.neighborFinset u ∩ X) ∪ (Ga.neighborFinset u ∩ X) ⊆ X :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have hcu : ((G0.neighborFinset u ∩ X) ∪ (Ga.neighborFinset u ∩ X)).card ≤ 3 :=
          (Finset.card_union_le _ _).trans (by omega)
        have hpos : 0 < (X \ ((G0.neighborFinset u ∩ X) ∪ (Ga.neighborFinset u ∩ X))).card := by
          rw [Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hpos
        have hx1' := Finset.mem_sdiff.mp hx1
        have hnot0 : ¬ G0.Adj u x1 := fun h =>
          hx1'.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u x1).mpr h, hx1'.1⟩))
        have hnota : ¬ Ga.Adj u x1 := fun h =>
          hx1'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga u x1).mpr h, hx1'.1⟩))
        exact ⟨x1, hx1'.1, ((hc3 u x1 (fun h => huX (h ▸ hx1'.1))).resolve_left hnot0).resolve_left hnota⟩
      have hexY : ∃ y1 ∈ Y, Gb.Adj u y1 := by
        have hsub : (G0.neighborFinset u ∩ Y) ∪ (Ga.neighborFinset u ∩ Y) ⊆ Y :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have hcu : ((G0.neighborFinset u ∩ Y) ∪ (Ga.neighborFinset u ∩ Y)).card ≤ 3 :=
          (Finset.card_union_le _ _).trans (by omega)
        have hpos : 0 < (Y \ ((G0.neighborFinset u ∩ Y) ∪ (Ga.neighborFinset u ∩ Y))).card := by
          rw [Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hpos
        have hy1' := Finset.mem_sdiff.mp hy1
        have hnot0 : ¬ G0.Adj u y1 := fun h =>
          hy1'.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u y1).mpr h, hy1'.1⟩))
        have hnota : ¬ Ga.Adj u y1 := fun h =>
          hy1'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga u y1).mpr h, hy1'.1⟩))
        exact ⟨y1, hy1'.1, ((hc3 u y1 (fun h => huY (h ▸ hy1'.1))).resolve_left hnot0).resolve_left hnota⟩
      obtain ⟨x1, hx1, hux1⟩ := hexX
      obtain ⟨y1, hy1, huy1⟩ := hexY
      have hcovXY : CoversOn Ga Gb (X ∪ Y) := by
        rw [hXYu]; exact fun a ha b hb hab => (hc3 a b hab).resolve_left (hind a ha b hb)
      exact k44_minus_one_no_both hbfree hXY hXc hYc hcovXY hcross huX huY hx1 hy1 hux1 huy1
    rcases two_color_k8_structure h1free h2free h8 hcov8 with
      ⟨X, Y, hX8, hY8, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩ |
      ⟨X, Y, hX8, hY8, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩
    · exact hkill G1 G2 h1free h2free hcov3 X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
    · exact hkill G2 G1 h2free h1free (fun a b hab => by
        rcases hcov3 a b hab with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)) X Y hX8 hY8 hXY hXYu hXc hYc hX hY hcross
  by_cases hhit : ∃ u ∈ S, edgeCount G0 (S.erase u) = 0
  · rcases hhit with ⟨u, huS, he0⟩
    exact hcase1 u huS he0
  · push Not at hhit
    have he2 : edgeCount G0 S = 2 := by
      by_contra hne2
      obtain ⟨u, huS, hmax⟩ := S.exists_max_image (fun x => (G0.neighborFinset x ∩ S).card)
        (Finset.card_pos.mp (by omega : 0 < S.card))
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u S)
      rw [Finset.insert_erase huS] at h1
      have heq_nbr : G0.neighborFinset u ∩ S.erase u = G0.neighborFinset u ∩ S := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hux, _, hxS⟩; exact ⟨hux, hxS⟩
        · rintro ⟨hux, hxS⟩; exact ⟨hux, (G0.ne_of_adj hux).symm, hxS⟩
      rw [heq_nbr] at h1
      have hpos := hhit u huS
      by_cases h0 : edgeCount G0 S = 0
      · omega
      · have h1e : edgeCount G0 S = 1 := by omega
        have hdeg : 1 ≤ (G0.neighborFinset u ∩ S).card := by
          have h2 := two_mul_edgeCount G0 S
          unfold degSum at h2
          by_contra hd0
          push Not at hd0
          have hsum0 : ∑ x ∈ S, (G0.neighborFinset x ∩ S).card = 0 :=
            Finset.sum_eq_zero fun x hx => by have := hmax x hx; omega
          omega
        omega
    have hdeg_le1 : ∀ u ∈ S, (G0.neighborFinset u ∩ S).card ≤ 1 := by
      intro u huS
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u S)
      rw [Finset.insert_erase huS] at h1
      have heq_nbr : G0.neighborFinset u ∩ S.erase u = G0.neighborFinset u ∩ S := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hux, _, hxS⟩; exact ⟨hux, hxS⟩
        · rintro ⟨hux, hxS⟩; exact ⟨hux, (G0.ne_of_adj hux).symm, hxS⟩
      rw [heq_nbr] at h1
      have := hhit u huS
      omega
    have hex1 : ∃ u1 ∈ S, ∃ v1 ∈ S, G0.Adj u1 v1 := by
      by_contra hno; push Not at hno
      have := (edgeCount_eq_zero_iff G0 S).mpr hno; omega
    obtain ⟨u1, hu1S, v1, hv1S, he1⟩ := hex1
    have hu1v1 : u1 ≠ v1 := G0.ne_of_adj he1
    have he_rem : edgeCount G0 (S.erase u1) = 1 := by
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u1 S)
      rw [Finset.insert_erase hu1S] at h1
      have hge1 : 1 ≤ (G0.neighborFinset u1 ∩ S.erase u1).card :=
        Finset.card_pos.mpr ⟨v1, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G0 u1 v1).mpr he1, Finset.mem_erase.mpr ⟨hu1v1.symm, hv1S⟩⟩⟩
      have hle1 := (Finset.card_le_card (inter_mono_right (Finset.erase_subset u1 S))).trans (hdeg_le1 u1 hu1S)
      omega
    have hex2 : ∃ u2 ∈ S.erase u1, ∃ v2 ∈ S.erase u1, G0.Adj u2 v2 := by
      by_contra hno; push Not at hno
      have := (edgeCount_eq_zero_iff G0 (S.erase u1)).mpr hno; omega
    obtain ⟨u2, hu2e, v2, hv2e, he2'⟩ := hex2
    have hu2S : u2 ∈ S := Finset.mem_of_mem_erase hu2e
    have hv2S : v2 ∈ S := Finset.mem_of_mem_erase hv2e
    have hu12 : u1 ≠ u2 := (Finset.ne_of_mem_erase hu2e).symm
    have hu2v2 : u2 ≠ v2 := G0.ne_of_adj he2'
    have hv1_ne_u2 : v1 ≠ u2 := by
      rintro rfl
      have hsub : ({u1, v2} : Finset V) ⊆ G0.neighborFinset v1 ∩ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 v1 z).mpr he1.symm, hu1S⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 v1 z).mpr he2', hv2S⟩
      have h12 : u1 ≠ v2 := (Finset.ne_of_mem_erase hv2e).symm
      have := Finset.card_le_card hsub; rw [Finset.card_pair h12] at this
      have := hdeg_le1 v1 hv1S; omega
    have hv1_ne_v2 : v1 ≠ v2 := by
      rintro rfl
      have hsub : ({u1, u2} : Finset V) ⊆ G0.neighborFinset v1 ∩ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 v1 z).mpr he1.symm, hu1S⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 v1 z).mpr he2'.symm, hu2S⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hu12] at this
      have := hdeg_le1 v1 hv1S; omega
    let I := (S.erase u1).erase u2
    have hIc : I.card = 7 := by
      have h1 := Finset.card_erase_add_one hu1S
      have h2 : I.card + 1 = (S.erase u1).card := Finset.card_erase_add_one hu2e
      omega
    have hIe0 : edgeCount G0 I = 0 := by
      have h1 := edgeCount_insert G0 (Finset.notMem_erase u2 (S.erase u1))
      rw [Finset.insert_erase hu2e] at h1
      change edgeCount G0 (S.erase u1) = edgeCount G0 I + (G0.neighborFinset u2 ∩ I).card at h1
      have hge1 : 1 ≤ (G0.neighborFinset u2 ∩ I).card :=
        Finset.card_pos.mpr ⟨v2, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G0 u2 v2).mpr he2',
           Finset.mem_erase.mpr ⟨hu2v2.symm, hv2e⟩⟩⟩
      omega
    have hIind : IsIndepOn G0 I := (edgeCount_eq_zero_iff G0 I).mp hIe0
    have hcov7 : CoversOn G1 G2 I := fun a ha b hb hab =>
      (hcov3 a b hab).resolve_left (hIind a ha b hb)
    have hIS : I ⊆ S := (Finset.erase_subset u2 _).trans (Finset.erase_subset u1 S)
    have hu1_only : ∀ w ∈ S, G0.Adj u1 w → w = v1 := by
      intro w hw h0
      have h1 := hdeg_le1 u1 hu1S
      exact Finset.card_le_one.mp h1 w
        (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u1 w).mpr h0, hw⟩)
        v1 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u1 v1).mpr he1, hv1S⟩)
    have hu2_only : ∀ w ∈ S, G0.Adj u2 w → w = v2 := by
      intro w hw h0
      have h1 := hdeg_le1 u2 hu2S
      exact Finset.card_le_one.mp h1 w
        (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u2 w).mpr h0, hw⟩)
        v2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u2 v2).mpr he2', hv2S⟩)
    have hnot0_u12 : ¬ G0.Adj u1 u2 := fun h => hv1_ne_u2 (hu1_only u2 hu2S h).symm
    have hkill7 : ∀ (Ga Gb : SimpleGraph V) [DecidableRel Ga.Adj] [DecidableRel Gb.Adj],
        ¬ cycleGraph 5 ⊑ Ga → ¬ cycleGraph 5 ⊑ Gb →
        (∀ a b : V, a ≠ b → G0.Adj a b ∨ Ga.Adj a b ∨ Gb.Adj a b) →
        ∀ X Y : Finset V, X ⊆ I → Y ⊆ I → Disjoint X Y → X ∪ Y = I →
        X.card = 4 → Y.card = 3 → IsCliqueOn Ga X → IsCliqueOn Ga Y →
        ∀ x0 ∈ X, (∀ x ∈ X.erase x0, ∀ y ∈ Y, Gb.Adj x y) → False := by
      intro Ga Gb _ _ hafree hbfree hc3 X Y hXI hYI hXY hXYu hXc hYc hX hY x0 hx0 hK33
      let X' := X.erase x0
      have hX'c : X'.card = 3 := by have : X'.card + 1 = X.card := Finset.card_erase_add_one hx0; omega
      have hX'X : X' ⊆ X := Finset.erase_subset x0 X
      have hu1X : u1 ∉ X := fun h => Finset.notMem_erase u1 S (Finset.mem_of_mem_erase (hXI h))
      have hu2X : u2 ∉ X := fun h => Finset.notMem_erase u2 (S.erase u1) (hXI h)
      have hu1Y : u1 ∉ Y := fun h => Finset.notMem_erase u1 S (Finset.mem_of_mem_erase (hYI h))
      have hu2Y : u2 ∉ Y := fun h => Finset.notMem_erase u2 (S.erase u1) (hYI h)
      have hno_both_b : ∀ u : V, u ∉ X' → u ∉ Y →
          ∀ x ∈ X', ∀ y ∈ Y, ¬ (Gb.Adj u x ∧ Gb.Adj u y) := by
        intro u huX' huY' x hx y hy ⟨hux, huy⟩
        obtain ⟨x', hx', hxx'⟩ := exists_mem_ne (by omega : 2 ≤ X'.card) x
        obtain ⟨y', hy', hyy'⟩ := exists_mem_ne (by omega : 2 ≤ Y.card) y
        have hne : ∀ a ∈ X', ∀ b ∈ Y, a ≠ b := fun a ha b hb h =>
          Finset.disjoint_left.mp hXY (hX'X ha) (h ▸ hb)
        exact hbfree (five_cycle_of_vertices
          (fun (h : u = x) => huX' (h ▸ hx)) (fun (h : u = y') => huY' (h ▸ hy'))
          (fun (h : u = x') => huX' (h ▸ hx')) (fun (h : u = y) => huY' (h ▸ hy))
          (hne x hx y' hy') hxx'.symm (hne x hx y hy)
          (hne x' hx' y' hy').symm hyy' (hne x' hx' y hy)
          hux (hK33 x hx y' hy') (hK33 x' hx' y' hy').symm (hK33 x' hx' y hy) huy.symm)
      have hu_has_b : ∀ u : V, u ∈ S → u ∉ X →
          (G0.neighborFinset u ∩ X').card ≤ 1 → ∃ x ∈ X', Gb.Adj u x := by
        intro u huS' huX' h0le
        have hale : (Ga.neighborFinset u ∩ X').card ≤ 1 :=
          (Finset.card_le_card (inter_mono_right hX'X)).trans (k4_ext_le_one hafree hXc hX huX')
        have hsub : (G0.neighborFinset u ∩ X') ∪ (Ga.neighborFinset u ∩ X') ⊆ X' :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have hcu : ((G0.neighborFinset u ∩ X') ∪ (Ga.neighborFinset u ∩ X')).card ≤ 2 :=
          (Finset.card_union_le _ _).trans (by omega)
        have hpos : 0 < (X' \ ((G0.neighborFinset u ∩ X') ∪ (Ga.neighborFinset u ∩ X'))).card := by
          rw [Finset.card_sdiff_of_subset hsub]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hx' := Finset.mem_sdiff.mp hx
        have hnot0 : ¬ G0.Adj u x := fun h =>
          hx'.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 u x).mpr h, hx'.1⟩))
        have hnota : ¬ Ga.Adj u x := fun h =>
          hx'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga u x).mpr h, hx'.1⟩))
        exact ⟨x, hx'.1, ((hc3 u x (fun h => huX' (h ▸ hX'X hx'.1))).resolve_left hnot0).resolve_left hnota⟩
      have hu1_0X' : (G0.neighborFinset u1 ∩ X').card ≤ 1 :=
        (Finset.card_le_card (inter_mono_right (hX'X.trans (hXI.trans hIS)))).trans (hdeg_le1 u1 hu1S)
      have hu2_0X' : (G0.neighborFinset u2 ∩ X').card ≤ 1 :=
        (Finset.card_le_card (inter_mono_right (hX'X.trans (hXI.trans hIS)))).trans (hdeg_le1 u2 hu2S)
      obtain ⟨x1, hx1X', hbu1x1⟩ := hu_has_b u1 hu1S hu1X hu1_0X'
      obtain ⟨x2, hx2X', hbu2x2⟩ := hu_has_b u2 hu2S hu2X hu2_0X'
      have hu1_no_bY : ∀ y ∈ Y, ¬ Gb.Adj u1 y := fun y hy hby =>
        hno_both_b u1 (fun h => hu1X (hX'X h)) hu1Y x1 hx1X' y hy ⟨hbu1x1, hby⟩
      have hu2_no_bY : ∀ y ∈ Y, ¬ Gb.Adj u2 y := fun y hy hby =>
        hno_both_b u2 (fun h => hu2X (hX'X h)) hu2Y x2 hx2X' y hy ⟨hbu2x2, hby⟩
      have hu1_aY : ∀ y ∈ Y, y ≠ v1 → Ga.Adj u1 y := by
        intro y hy hyv1
        have hnot0 : ¬ G0.Adj u1 y := fun h0 => hyv1 (hu1_only y (hIS (hYI hy)) h0)
        exact ((hc3 u1 y (fun h => hu1Y (h ▸ hy))).resolve_left hnot0).resolve_right (hu1_no_bY y hy)
      have hu2_aY : ∀ y ∈ Y, y ≠ v2 → Ga.Adj u2 y := by
        intro y hy hyv2
        have hnot0 : ¬ G0.Adj u2 y := fun h0 => hyv2 (hu2_only y (hIS (hYI hy)) h0)
        exact ((hc3 u2 y (fun h => hu2Y (h ▸ hy))).resolve_left hnot0).resolve_right (hu2_no_bY y hy)
      rcases (hc3 u1 u2 hu12).resolve_left hnot0_u12 with hau12 | hbu12
      ·
        obtain ⟨ya, hyaY, hyav1⟩ := exists_mem_ne (by omega : 2 ≤ Y.card) v1
        obtain ⟨yb, hybY, hybv2, hybya⟩ := exists_third_mem (by omega : 3 ≤ Y.card) v2 ya
        exact hybya.symm (k3_no_cross_edge hafree hYc hY hu1Y hu2Y hau12 hyaY hybY
          (hu1_aY ya hyaY hyav1) (hu2_aY yb hybY hybv2))
      ·
        by_cases hdiff : ∃ xa ∈ X', ∃ xb ∈ X', xa ≠ xb ∧ Gb.Adj u1 xa ∧ Gb.Adj u2 xb
        · rcases hdiff with ⟨xa, hxaX', xb, hxbX', hxab, hbu1a, hbu2b⟩
          obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
          have hne : ∀ a ∈ X', ∀ b ∈ Y, a ≠ b := fun a ha b hb h =>
            Finset.disjoint_left.mp hXY (hX'X ha) (h ▸ hb)
          exact hbfree (five_cycle_of_vertices
            hu12 (fun h => hu1X (h ▸ hX'X hxbX')) (fun h => hu1Y (h ▸ hyY)) (fun h => hu1X (h ▸ hX'X hxaX'))
            (fun h => hu2X (h ▸ hX'X hxbX')) (fun h => hu2Y (h ▸ hyY)) (fun h => hu2X (h ▸ hX'X hxaX'))
            (hne xb hxbX' y hyY) hxab.symm (hne xa hxaX' y hyY).symm
            hbu12 hbu2b (hK33 xb hxbX' y hyY) (hK33 xa hxaX' y hyY).symm hbu1a.symm)
        ·
          push Not at hdiff
          have hu1_v1_in_X' : v1 ∈ X' := by
            by_contra hv1_not
            have hsub : X'.erase x1 ⊆ Ga.neighborFinset u1 ∩ X := by
              intro x hx
              have hxX' := Finset.mem_of_mem_erase hx
              have hxx1 := Finset.ne_of_mem_erase hx
              have hnot0 : ¬ G0.Adj u1 x := fun h0 => hv1_not ((hu1_only x (hIS (hXI (hX'X hxX'))) h0) ▸ hxX')
              have hnotb : ¬ Gb.Adj u1 x := fun hb => by
                have hx2_eq : x1 = x2 := by
                  by_contra hne; exact hdiff x1 hx1X' x2 hx2X' hne hbu1x1 hbu2x2
                subst x2
                exact hdiff x hxX' x1 hx1X' hxx1 hb hbu2x2
              exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset Ga u1 x).mpr
                  (((hc3 u1 x (fun h => hu1X (h ▸ hX'X hxX'))).resolve_left hnot0).resolve_right hnotb),
                 hX'X hxX'⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hx1X', hX'c] at h2
            have h1 := k4_ext_le_one hafree hXc hX hu1X
            omega
          have hu2_v2_in_X' : v2 ∈ X' := by
            by_contra hv2_not
            have hsub : X'.erase x1 ⊆ Ga.neighborFinset u2 ∩ X := by
              intro x hx
              have hxX' := Finset.mem_of_mem_erase hx
              have hxx1 := Finset.ne_of_mem_erase hx
              have hnot0 : ¬ G0.Adj u2 x := fun h0 => hv2_not ((hu2_only x (hIS (hXI (hX'X hxX'))) h0) ▸ hxX')
              have hnotb : ¬ Gb.Adj u2 x := fun hb => hdiff x1 hx1X' x hxX' hxx1.symm hbu1x1 hb
              exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset Ga u2 x).mpr
                  (((hc3 u2 x (fun h => hu2X (h ▸ hX'X hxX'))).resolve_left hnot0).resolve_right hnotb),
                 hX'X hxX'⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hx1X', hX'c] at h2
            have h1 := k4_ext_le_one hafree hXc hX hu2X
            omega
          have hv1_notY : v1 ∉ Y := Finset.disjoint_left.mp hXY (hX'X hu1_v1_in_X')
          have hv2_notY : v2 ∉ Y := Finset.disjoint_left.mp hXY (hX'X hu2_v2_in_X')
          have hQ4 : IsCliqueOn Ga (insert u1 Y) := by
            intro a ha b hb hab
            simp only [Finset.mem_insert] at ha hb
            rcases ha with rfl | haY <;> rcases hb with rfl | hbY
            · exact False.elim (hab rfl)
            · exact hu1_aY b hbY (fun h => hv1_notY (h ▸ hbY))
            · exact (hu1_aY a haY (fun h => hv1_notY (h ▸ haY))).symm
            · exact hY a haY b hbY hab
          have hQ4c : (insert u1 Y).card = 4 := by
            rw [Finset.card_insert_of_notMem hu1Y, hYc]
          have hu2_notQ : u2 ∉ insert u1 Y := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hu12.symm, hu2Y⟩
          have hsub : Y ⊆ Ga.neighborFinset u2 ∩ insert u1 Y := by
            intro y hy
            exact Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset Ga u2 y).mpr (hu2_aY y hy (fun h => hv2_notY (h ▸ hy))),
               Finset.mem_insert_of_mem hy⟩
          have h3 := Finset.card_le_card hsub
          have h1 := k4_ext_le_one hafree hQ4c hQ4 hu2_notQ
          omega
    rcases two_color_k7_structure h1free h2free hIc hcov7 with
      ⟨X, Y, hXI, hYI, hXY, hXYu, hXc, hYc, hX, hY, x0, hx0, hK33⟩ |
      ⟨X, Y, hXI, hYI, hXY, hXYu, hXc, hYc, hX, hY, x0, hx0, hK33⟩
    · exact hkill7 G1 G2 h1free h2free hcov3 X Y hXI hYI hXY hXYu hXc hYc hX hY x0 hx0 hK33
    · exact hkill7 G2 G1 h2free h1free (fun a b hab => by
        rcases hcov3 a b hab with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)) X Y hXI hYI hXY hXYu hXc hYc hX hY x0 hx0 hK33

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma alpha_le_seven_k17
    {G0 G1 G2 : SimpleGraph (Fin 17)} [DecidableRel G0.Adj] [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    (h0free : ¬ cycleGraph 5 ⊑ G0) (h1free : ¬ cycleGraph 5 ⊑ G1) (h2free : ¬ cycleGraph 5 ⊑ G2)
    (hcov3 : ∀ u v : Fin 17, u ≠ v → G0.Adj u v ∨ G1.Adj u v ∨ G2.Adj u v)
    {I : Finset (Fin 17)} (hIc : I.card = 8) : 1 ≤ edgeCount G0 I := by
  classical
  by_contra hlt
  have hIe0 : edgeCount G0 I = 0 := by omega
  have hIind : IsIndepOn G0 I := (edgeCount_eq_zero_iff G0 I).mp hIe0
  have hcov8 : CoversOn G1 G2 I := fun a ha b hb hab =>
    (hcov3 a b hab).resolve_left (hIind a ha b hb)
  have hkill : ∀ (Ga Gb : SimpleGraph (Fin 17)) [DecidableRel Ga.Adj] [DecidableRel Gb.Adj],
      ¬ cycleGraph 5 ⊑ Ga → ¬ cycleGraph 5 ⊑ Gb →
      (∀ a b : Fin 17, a ≠ b → G0.Adj a b ∨ Ga.Adj a b ∨ Gb.Adj a b) →
      ∀ X Y : Finset (Fin 17), X ⊆ I → Y ⊆ I → Disjoint X Y → X ∪ Y = I →
      X.card = 4 → Y.card = 4 → IsCliqueOn Ga X → IsCliqueOn Ga Y → crossSum Ga X Y ≤ 1 → False := by
    intro Ga Gb _ _ hafree hbfree hc3 X Y hXI hYI hXY hXYu hXc hYc hX hY hcross
    have hcovXY : CoversOn Ga Gb (X ∪ Y) := by
      rw [hXYu]; exact fun a ha b hb hab => (hc3 a b hab).resolve_left (hIind a ha b hb)
    let W := Finset.univ \ I
    have hWc : W.card = 9 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIc]
    have hw_notX : ∀ w ∈ W, w ∉ X := fun w hw h => (Finset.mem_sdiff.mp hw).2 (hXI h)
    have hw_notY : ∀ w ∈ W, w ∉ Y := fun w hw h => (Finset.mem_sdiff.mp hw).2 (hYI h)
    let WX := W.filter (fun w => (Gb.neighborFinset w ∩ X).card = 0)
    let WY := W.filter (fun w => (Gb.neighborFinset w ∩ Y).card = 0)
    have hW_cov : ∀ w ∈ W, w ∈ WX ∨ w ∈ WY := by
      intro w hw
      by_contra hnot
      push Not at hnot
      have hxpos : 0 < (Gb.neighborFinset w ∩ X).card := by
        have : (Gb.neighborFinset w ∩ X).card ≠ 0 := fun h => hnot.1 (Finset.mem_filter.mpr ⟨hw, h⟩)
        omega
      have hypos : 0 < (Gb.neighborFinset w ∩ Y).card := by
        have : (Gb.neighborFinset w ∩ Y).card ≠ 0 := fun h => hnot.2 (Finset.mem_filter.mpr ⟨hw, h⟩)
        omega
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hxpos
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp hypos
      exact k44_minus_one_no_both hbfree hXY hXc hYc hcovXY hcross
        (hw_notX w hw) (hw_notY w hw) (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy1).2
        ((SimpleGraph.mem_neighborFinset Gb w x1).mp (Finset.mem_inter.mp hx1).1)
        ((SimpleGraph.mem_neighborFinset Gb w y1).mp (Finset.mem_inter.mp hy1).1)
    have hdeg0_side : ∀ (Z : Finset (Fin 17)), Z ⊆ I → Z.card = 4 → IsCliqueOn Ga Z →
        ∀ w ∈ W, (Gb.neighborFinset w ∩ Z).card = 0 → 3 ≤ (G0.neighborFinset w ∩ Z).card := by
      intro Z hZI hZc hZ w hw hb0
      have hwZ : w ∉ Z := fun h => (Finset.mem_sdiff.mp hw).2 (hZI h)
      have ha1 := k4_ext_le_one hafree hZc hZ hwZ
      have hsub : Z \ (Ga.neighborFinset w ∩ Z) ⊆ G0.neighborFinset w ∩ Z := by
        intro z hz
        have hz' := Finset.mem_sdiff.mp hz
        have hnota : ¬ Ga.Adj w z := fun h =>
          hz'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga w z).mpr h, hz'.1⟩)
        have hnotb : ¬ Gb.Adj w z := by
          intro h
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hb0
          exact hb0 z (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Gb w z).mpr h, hz'.1⟩)
        have h0 : G0.Adj w z := by
          rcases hc3 w z (fun h => hwZ (h ▸ hz'.1)) with h | h | h
          · exact h
          · exact False.elim (hnota h)
          · exact False.elim (hnotb h)
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 w z).mpr h0, hz'.1⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hZc] at h1
      omega
    have hind_of_3 : ∀ (Z T : Finset (Fin 17)), Z ⊆ I → Z.card = 4 → T ⊆ W → 3 ≤ T.card →
        (∀ w ∈ T, 3 ≤ (G0.neighborFinset w ∩ Z).card) → IsIndepOn G0 T := by
      intro Z T hZI hZc hTW hTc h3 w1 hw1 w2 hw2 h0w12
      have h12 := G0.ne_of_adj h0w12
      obtain ⟨w3, hw3, h31, h32⟩ := exists_third_mem hTc w1 w2
      have h13 := card_inter_ge_of_subset (A := G0.neighborFinset w1 ∩ Z) (B := G0.neighborFinset w3 ∩ Z)
        Finset.inter_subset_right Finset.inter_subset_right
      have h23 := card_inter_ge_of_subset (A := G0.neighborFinset w2 ∩ Z) (B := G0.neighborFinset w3 ∩ Z)
        Finset.inter_subset_right Finset.inter_subset_right
      have d1 := h3 w1 hw1; have d2 := h3 w2 hw2; have d3 := h3 w3 hw3
      obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by omega : 0 < ((G0.neighborFinset w2 ∩ Z) ∩ (G0.neighborFinset w3 ∩ Z)).card)
      obtain ⟨z1, hz1, hz12⟩ := exists_mem_ne (by omega : 2 ≤ ((G0.neighborFinset w1 ∩ Z) ∩ (G0.neighborFinset w3 ∩ Z)).card) z2
      have hz1Z : z1 ∈ Z := (Finset.mem_inter.mp (Finset.mem_inter.mp hz1).1).2
      have hz2Z : z2 ∈ Z := (Finset.mem_inter.mp (Finset.mem_inter.mp hz2).1).2
      have hw1z1 := (SimpleGraph.mem_neighborFinset G0 w1 z1).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz1).1).1
      have hw3z1 := (SimpleGraph.mem_neighborFinset G0 w3 z1).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz1).2).1
      have hw2z2 := (SimpleGraph.mem_neighborFinset G0 w2 z2).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz2).1).1
      have hw3z2 := (SimpleGraph.mem_neighborFinset G0 w3 z2).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz2).2).1
      have hnotZ : ∀ w ∈ T, ∀ z ∈ Z, w ≠ z := fun w hw z hz h =>
        (Finset.mem_sdiff.mp (hTW hw)).2 (hZI (h ▸ hz))
      exact h0free (five_cycle_of_vertices
        h12 (hnotZ w1 hw1 z2 hz2Z) h31.symm (hnotZ w1 hw1 z1 hz1Z)
        (hnotZ w2 hw2 z2 hz2Z) h32.symm (hnotZ w2 hw2 z1 hz1Z)
        (hnotZ w3 hw3 z2 hz2Z).symm hz12.symm (hnotZ w3 hw3 z1 hz1Z)
        h0w12 hw2z2 hw3z2.symm hw3z1 hw1z1.symm)
    have hmain : ∀ (A B : Finset (Fin 17)), A ⊆ I → B ⊆ I → Disjoint A B → A ∪ B = I →
        A.card = 4 → B.card = 4 → IsCliqueOn Ga A → IsCliqueOn Ga B → crossSum Ga A B ≤ 1 →
        let WA := W.filter (fun w => (Gb.neighborFinset w ∩ A).card = 0)
        let WB := W.filter (fun w => (Gb.neighborFinset w ∩ B).card = 0)
        (∀ w ∈ W, w ∈ WA ∨ w ∈ WB) → WB.card ≤ WA.card → False := by
      intro A B hAI hBI hAB hABu hAc hBc hA hB hABc WA WB hcovW hle
      have hWAc : 5 ≤ WA.card := by
        have hsub : W ⊆ WA ∪ WB := fun w hw => Finset.mem_union.mpr (hcovW w hw)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le WA WB
        omega
      have hWA_W : WA ⊆ W := Finset.filter_subset _ W
      have hWB_W : WB ⊆ W := Finset.filter_subset _ W
      have hWA_deg0 : ∀ w ∈ WA, 3 ≤ (G0.neighborFinset w ∩ A).card := fun w hw =>
        hdeg0_side A hAI hAc hA w (hWA_W hw) (Finset.mem_filter.mp hw).2
      have hWB_deg0 : ∀ w ∈ WB, 3 ≤ (G0.neighborFinset w ∩ B).card := fun w hw =>
        hdeg0_side B hBI hBc hB w (hWB_W hw) (Finset.mem_filter.mp hw).2
      have hWA_ind : IsIndepOn G0 WA := hind_of_3 A WA hAI hAc hWA_W (by omega) hWA_deg0
      have hGb_sameB : ∀ w1 ∈ W, ∀ w2 ∈ W, Gb.Adj w1 w2 →
          ∀ b1 ∈ Gb.neighborFinset w1 ∩ B, ∀ b2 ∈ Gb.neighborFinset w2 ∩ B, b1 = b2 := by
        intro w1 hw1 w2 hw2 hbw12 b1 hb1 b2 hb2
        by_contra hb12
        have hb1B := (Finset.mem_inter.mp hb1).2
        have hb2B := (Finset.mem_inter.mp hb2).2
        have hbw1 := (SimpleGraph.mem_neighborFinset Gb w1 b1).mp (Finset.mem_inter.mp hb1).1
        have hbw2 := (SimpleGraph.mem_neighborFinset Gb w2 b2).mp (Finset.mem_inter.mp hb2).1
        have hex_a : ∃ a ∈ A, (Ga.neighborFinset a ∩ B).card = 0 := by
          by_contra hall
          push Not at hall
          have h4 : 4 ≤ crossSum Ga A B := by
            calc 4 = A.card := hAc.symm
              _ = ∑ _a ∈ A, 1 := by simp
              _ ≤ ∑ a ∈ A, (Ga.neighborFinset a ∩ B).card :=
                Finset.sum_le_sum fun a ha => by have := hall a ha; omega
          omega
        obtain ⟨a, haA, ha0⟩ := hex_a
        have hnotGa : ∀ b ∈ B, ¬ Ga.Adj a b := by
          intro b hb hadj
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at ha0
          exact ha0 b (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga a b).mpr hadj, hb⟩)
        have hba1 : Gb.Adj a b1 :=
          ((hc3 a b1 (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hb1B))).resolve_left
            (hIind a (hAI haA) b1 (hBI hb1B))).resolve_left (hnotGa b1 hb1B)
        have hba2 : Gb.Adj a b2 :=
          ((hc3 a b2 (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hb2B))).resolve_left
            (hIind a (hAI haA) b2 (hBI hb2B))).resolve_left (hnotGa b2 hb2B)
        have hnotI : ∀ w ∈ W, ∀ z ∈ I, w ≠ z := fun w hw z hz h => (Finset.mem_sdiff.mp hw).2 (h ▸ hz)
        exact hbfree (five_cycle_of_vertices
          (Gb.ne_of_adj hbw12) (hnotI w1 hw1 b2 (hBI hb2B)) (hnotI w1 hw1 a (hAI haA)) (hnotI w1 hw1 b1 (hBI hb1B))
          (hnotI w2 hw2 b2 (hBI hb2B)) (hnotI w2 hw2 a (hAI haA)) (hnotI w2 hw2 b1 (hBI hb1B))
          (fun (h : b2 = a) => Finset.disjoint_left.mp hAB haA (h ▸ hb2B)) (Ne.symm hb12)
          (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hb1B))
          hbw12 hbw2 hba2.symm hba1 hbw1.symm)
      by_cases hWB_le2 : WB.card ≤ 2
      ·
        let W' := WA \ WB
        have hW'c : 7 ≤ W'.card := by
          have hsub : W \ WB ⊆ W' := by
            intro w hw
            have hw' := Finset.mem_sdiff.mp hw
            exact Finset.mem_sdiff.mpr ⟨(hcovW w hw'.1).resolve_right hw'.2, hw'.2⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset hWB_W, hWc] at h1
          omega
        obtain ⟨S7, hS7W', hS7c⟩ := Finset.exists_subset_card_eq hW'c
        have hS7_WA : S7 ⊆ WA := hS7W'.trans Finset.sdiff_subset
        have hcov7 : CoversOn Ga Gb S7 := fun u hu v hv huv =>
          (hc3 u v huv).resolve_left (hWA_ind u (hS7_WA hu) v (hS7_WA hv))
        have hP4 : P4FreeOn Gb S7 := by
          intro w1 h1 w2 h2 w3 h3 w4 h4 d12 d13 d14 d23 d24 d34 e12 e23 e34
          have hne0 : ∀ w ∈ S7, 0 < (Gb.neighborFinset w ∩ B).card := by
            intro w hw
            have hwW' := hS7W' hw
            have hnotWB := (Finset.mem_sdiff.mp hwW').2
            have hwW := hWA_W (hS7_WA hw)
            have hne : (Gb.neighborFinset w ∩ B).card ≠ 0 := fun h =>
              hnotWB (Finset.mem_filter.mpr ⟨hwW, h⟩)
            omega
          obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (hne0 w1 h1)
          obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (hne0 w2 h2)
          obtain ⟨b3, hb3⟩ := Finset.card_pos.mp (hne0 w3 h3)
          obtain ⟨b4, hb4⟩ := Finset.card_pos.mp (hne0 w4 h4)
          have eq12 := hGb_sameB w1 (hWA_W (hS7_WA h1)) w2 (hWA_W (hS7_WA h2)) e12 b1 hb1 b2 hb2
          have eq23 := hGb_sameB w2 (hWA_W (hS7_WA h2)) w3 (hWA_W (hS7_WA h3)) e23 b2 hb2 b3 hb3
          have eq34 := hGb_sameB w3 (hWA_W (hS7_WA h3)) w4 (hWA_W (hS7_WA h4)) e34 b3 hb3 b4 hb4
          subst eq12; subst eq23; subst eq34
          have hb1B : b1 ∈ B := (Finset.mem_inter.mp hb1).2
          have hw1b := (SimpleGraph.mem_neighborFinset Gb w1 b1).mp (Finset.mem_inter.mp hb1).1
          have hw4b := (SimpleGraph.mem_neighborFinset Gb w4 b1).mp (Finset.mem_inter.mp hb4).1
          have hnotI : ∀ w ∈ S7, b1 ≠ w := fun w hw h =>
            (Finset.mem_sdiff.mp (hWA_W (hS7_WA hw))).2 (hBI (h ▸ hb1B))
          exact hbfree (five_cycle_of_vertices
            (hnotI w1 h1) (hnotI w2 h2) (hnotI w3 h3) (hnotI w4 h4)
            d12 d13 d14 d23 d24 d34 hw1b.symm e12 e23 e34 hw4b)
        exact hafree (ramsey_p4_c5_7 hS7c hcov7 hP4)
      ·
        have hWB_ge3 : 3 ≤ WB.card := by omega
        have hWB_ind : IsIndepOn G0 WB := hind_of_3 B WB hBI hBc hWB_W hWB_ge3 hWB_deg0
        have hno_cross_of_bridge : ∀ (u v w : Fin 17), u ∈ WA → v ∈ WB → w ∈ WA →
            w ≠ u → w ≠ v → 2 ≤ (G0.neighborFinset w ∩ B).card → ¬ G0.Adj u v := by
          intro u v w hu hv hw hwu hwv hdwB h0uv
          have huv := G0.ne_of_adj h0uv
          have hiA := card_inter_ge_of_subset (A := G0.neighborFinset u ∩ A) (B := G0.neighborFinset w ∩ A)
            Finset.inter_subset_right Finset.inter_subset_right
          have hiB := card_inter_ge_of_subset (A := G0.neighborFinset v ∩ B) (B := G0.neighborFinset w ∩ B)
            Finset.inter_subset_right Finset.inter_subset_right
          have duA := hWA_deg0 u hu; have dwA := hWA_deg0 w hw; have dvB := hWB_deg0 v hv
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((G0.neighborFinset u ∩ A) ∩ (G0.neighborFinset w ∩ A)).card)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((G0.neighborFinset v ∩ B) ∩ (G0.neighborFinset w ∩ B)).card)
          have haA : a ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
          have hbB : b ∈ B := (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).2
          have hua := (SimpleGraph.mem_neighborFinset G0 u a).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
          have hwa := (SimpleGraph.mem_neighborFinset G0 w a).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1
          have hvb := (SimpleGraph.mem_neighborFinset G0 v b).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
          have hwb := (SimpleGraph.mem_neighborFinset G0 w b).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).1
          have hnotI : ∀ z ∈ W, ∀ t ∈ I, z ≠ t := fun z hz t ht h => (Finset.mem_sdiff.mp hz).2 (h ▸ ht)
          exact h0free (five_cycle_of_vertices
            huv (hnotI u (hWA_W hu) b (hBI hbB)) hwu.symm (hnotI u (hWA_W hu) a (hAI haA))
            (hnotI v (hWB_W hv) b (hBI hbB)) hwv.symm (hnotI v (hWB_W hv) a (hAI haA))
            (hnotI w (hWA_W hw) b (hBI hbB)).symm (fun (h : b = a) => Finset.disjoint_left.mp hAB haA (h ▸ hbB))
            (hnotI w (hWA_W hw) a (hAI haA))
            h0uv hvb hwb.symm hwa hua.symm)
        have hW_ind : IsIndepOn G0 W := by
          intro u hu v hv h0uv
          have huv := G0.ne_of_adj h0uv
          have hcross0 : ∀ p q : Fin 17, p ∈ WA → p ∉ WB → q ∈ WB → q ∉ WA → ¬ G0.Adj p q := by
            intro p q hp hpn hq hqn h0pq
            by_cases hover : (WA ∩ WB).Nonempty
            · obtain ⟨w, hw⟩ := hover
              have hwA := (Finset.mem_inter.mp hw).1
              have hwB := (Finset.mem_inter.mp hw).2
              have hwp : w ≠ p := fun h => hpn (h ▸ hwB)
              have hwq : w ≠ q := fun h => hqn (h ▸ hwA)
              exact hno_cross_of_bridge p q w hp hq hwA hwp hwq (by have := hWB_deg0 w hwB; omega) h0pq
            ·
              rw [Finset.not_nonempty_iff_eq_empty] at hover
              have hex_Gb : ∃ w1 ∈ WA, ∃ w2 ∈ WA, Gb.Adj w1 w2 := by
                by_contra hno
                push Not at hno
                refine no_k5_of_c5_free hafree hWAc ?_
                intro a ha b hb hab
                exact ((hc3 a b hab).resolve_left (hWA_ind a ha b hb)).resolve_right (hno a ha b hb)
              obtain ⟨w1, hw1A, w2, hw2A, hbw12⟩ := hex_Gb
              have hw12 : w1 ≠ w2 := Gb.ne_of_adj hbw12
              have hdeg0_B_ge2 : ∀ w ∈ WA, (Gb.neighborFinset w ∩ B).card ≤ 1 →
                  2 ≤ (G0.neighborFinset w ∩ B).card := by
                intro w hw hb1
                have hwB : w ∉ B := fun h => (Finset.mem_sdiff.mp (hWA_W hw)).2 (hBI h)
                have ha1 := k4_ext_le_one hafree hBc hB hwB
                have hsub : (Ga.neighborFinset w ∩ B) ∪ (Gb.neighborFinset w ∩ B) ⊆ B :=
                  Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
                have hcu : ((Ga.neighborFinset w ∩ B) ∪ (Gb.neighborFinset w ∩ B)).card ≤ 2 :=
                  (Finset.card_union_le _ _).trans (by omega)
                have hinc : B \ ((Ga.neighborFinset w ∩ B) ∪ (Gb.neighborFinset w ∩ B)) ⊆
                    G0.neighborFinset w ∩ B := by
                  intro b hb
                  have hb' := Finset.mem_sdiff.mp hb
                  have hnota : ¬ Ga.Adj w b := fun h =>
                    hb'.2 (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Ga w b).mpr h, hb'.1⟩))
                  have hnotb : ¬ Gb.Adj w b := fun h =>
                    hb'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Gb w b).mpr h, hb'.1⟩))
                  have h0 : G0.Adj w b := by
                    rcases hc3 w b (fun h => hwB (h ▸ hb'.1)) with h | h | h
                    · exact h
                    · exact False.elim (hnota h)
                    · exact False.elim (hnotb h)
                  exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G0 w b).mpr h0, hb'.1⟩
                have h1 := Finset.card_le_card hinc
                rw [Finset.card_sdiff_of_subset hsub, hBc] at h1
                omega
              have hw1_notWB : w1 ∉ WB := fun h => by
                have : w1 ∈ WA ∩ WB := Finset.mem_inter.mpr ⟨hw1A, h⟩
                rw [hover] at this; exact Finset.notMem_empty w1 this
              have hw2_notWB : w2 ∉ WB := fun h => by
                have : w2 ∈ WA ∩ WB := Finset.mem_inter.mpr ⟨hw2A, h⟩
                rw [hover] at this; exact Finset.notMem_empty w2 this
              have hb1_pos : (Gb.neighborFinset w1 ∩ B).Nonempty := Finset.card_pos.mp (by
                have : (Gb.neighborFinset w1 ∩ B).card ≠ 0 := fun h => hw1_notWB (Finset.mem_filter.mpr ⟨hWA_W hw1A, h⟩)
                omega)
              have hb2_pos : (Gb.neighborFinset w2 ∩ B).Nonempty := Finset.card_pos.mp (by
                have : (Gb.neighborFinset w2 ∩ B).card ≠ 0 := fun h => hw2_notWB (Finset.mem_filter.mpr ⟨hWA_W hw2A, h⟩)
                omega)
              obtain ⟨b1, hb1⟩ := hb1_pos
              obtain ⟨b2, hb2⟩ := hb2_pos
              have hw1_b1 : (Gb.neighborFinset w1 ∩ B).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
                (hGb_sameB w1 (hWA_W hw1A) w2 (hWA_W hw2A) hbw12 x hx b2 hb2).trans
                  (hGb_sameB w1 (hWA_W hw1A) w2 (hWA_W hw2A) hbw12 y hy b2 hb2).symm
              have hw2_b1 : (Gb.neighborFinset w2 ∩ B).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
                (hGb_sameB w1 (hWA_W hw1A) w2 (hWA_W hw2A) hbw12 b1 hb1 x hx).symm.trans
                  (hGb_sameB w1 (hWA_W hw1A) w2 (hWA_W hw2A) hbw12 b1 hb1 y hy)
              by_cases hw1p : w1 = p
              · exact hno_cross_of_bridge p q w2 hp hq hw2A (hw1p ▸ hw12.symm)
                  (fun h => hqn (h ▸ hw2A)) (hdeg0_B_ge2 w2 hw2A hw2_b1) h0pq
              · exact hno_cross_of_bridge p q w1 hp hq hw1A hw1p
                  (fun h => hqn (h ▸ hw1A)) (hdeg0_B_ge2 w1 hw1A hw1_b1) h0pq
          rcases hcovW u hu with huA | huB <;> rcases hcovW v hv with hvA | hvB
          · exact hWA_ind u huA v hvA h0uv
          · by_cases huB' : u ∈ WB
            · exact hWB_ind u huB' v hvB h0uv
            · by_cases hvA' : v ∈ WA
              · exact hWA_ind u huA v hvA' h0uv
              · exact hcross0 u v huA huB' hvB hvA' h0uv
          · by_cases hvB' : v ∈ WB
            · exact hWB_ind u huB v hvB' h0uv
            · by_cases huA' : u ∈ WA
              · exact hWA_ind u huA' v hvA h0uv
              · exact hcross0 v u hvA hvB' huB huA' h0uv.symm
          · exact hWB_ind u huB v hvB h0uv
        have hcovW9 : CoversOn Ga Gb W := fun a ha b hb hab =>
          (hc3 a b hab).resolve_left (hW_ind a ha b hb)
        exact ramsey_c5_2color_9 hafree hbfree hWc hcovW9
    by_cases hle : WY.card ≤ WX.card
    · exact hmain X Y hXI hYI hXY hXYu hXc hYc hX hY hcross hW_cov hle
    · have hcross' : crossSum Ga Y X ≤ 1 := by rwa [crossSum_comm]
      exact hmain Y X hYI hXI hXY.symm (Finset.union_comm X Y ▸ hXYu) hYc hXc hY hX hcross'
        (fun w hw => (hW_cov w hw).symm) (show WX.card ≤ WY.card by omega)
  rcases two_color_k8_structure h1free h2free hIc hcov8 with
    ⟨X, Y, hXI, hYI, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩ |
    ⟨X, Y, hXI, hYI, hXY, hXYu, hXc, hYc, hX, hY, hcross⟩
  · exact hkill G1 G2 h1free h2free hcov3 X Y hXI hYI hXY hXYu hXc hYc hX hY hcross
  · exact hkill G2 G1 h2free h1free (fun a b hab => by
      rcases hcov3 a b hab with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)) X Y hXI hYI hXY hXYu hXc hYc hX hY hcross

def exC5 (m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else if m = 2 then 1
  else if m = 3 then 3
  else if m = 4 then 6
  else if m = 5 then 7
  else m * m / 4

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma ex_c5_no_k4_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hSc : S.card = 4) (hnoK4 : ¬ IsCliqueOn G S) :
    edgeCount G S ≤ 5 := by
  have hle := two_mul_edgeCount_le G S
  rw [hSc] at hle
  by_contra hgt
  have heq : 2 * edgeCount G S = S.card * (S.card - 1) := by rw [hSc]; omega
  exact hnoK4 (clique_of_two_mul_edgeCount_eq G heq)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma ex_c5_le_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) {S : Finset V} (hSc : S.card = 5) :
    edgeCount G S ≤ 7 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨u1, hu1S, hmin⟩ := S.exists_min_image (fun x => (G.neighborFinset x ∩ S).card)
    (Finset.card_pos.mp (by omega : 0 < S.card))
  have hsum : 16 ≤ degSum G S := by have := two_mul_edgeCount G S; omega
  have hd_le4 : ∀ x ∈ S, (G.neighborFinset x ∩ S).card ≤ 4 := by
    intro x hx
    have hsub : G.neighborFinset x ∩ S ⊆ S.erase x := fun y hy => by
      have hy' := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G x y).mp hy'.1)).symm, hy'.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx, hSc] at this
    exact this
  have hdu1_le4 := hd_le4 u1 hu1S
  have he_er : edgeCount G S = edgeCount G (S.erase u1) + (G.neighborFinset u1 ∩ S.erase u1).card := by
    have := edgeCount_insert G (Finset.notMem_erase u1 S)
    rwa [Finset.insert_erase hu1S] at this
  have hnbr_eq : G.neighborFinset u1 ∩ S.erase u1 = G.neighborFinset u1 ∩ S := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (G.ne_of_adj h1).symm, h2⟩
  rw [hnbr_eq] at he_er
  have hS4c : (S.erase u1).card = 4 := by have := Finset.card_erase_add_one hu1S; omega
  have hS4e_le : edgeCount G (S.erase u1) ≤ 6 := by
    have := two_mul_edgeCount_le G (S.erase u1); rw [hS4c] at this; omega
  by_cases hd4 : (G.neighborFinset u1 ∩ S).card = 4
  ·
    have hall4 : ∀ x ∈ S, (G.neighborFinset x ∩ S).card = 4 := fun x hx => by
      have := hmin x hx; have := hd_le4 x hx; omega
    have h2e : 2 * edgeCount G S = S.card * (S.card - 1) := by
      rw [two_mul_edgeCount]; unfold degSum
      rw [Finset.sum_congr rfl hall4, Finset.sum_const, smul_eq_mul, hSc]
    exact no_k5_of_c5_free hfree (by omega) (clique_of_two_mul_edgeCount_eq G h2e)
  · by_cases hd3 : (G.neighborFinset u1 ∩ S).card = 3
    ·
      have hnon : ((S.erase u1) \ (G.neighborFinset u1 ∩ S)).card = 1 := by
        have hsub : G.neighborFinset u1 ∩ S ⊆ S.erase u1 := by
          rw [← hnbr_eq]; exact Finset.inter_subset_right
        rw [Finset.card_sdiff_of_subset hsub, hS4c, hd3]
      obtain ⟨u2, hu2_eq⟩ := Finset.card_eq_one.mp hnon
      have hu2_mem : u2 ∈ (S.erase u1) \ (G.neighborFinset u1 ∩ S) := by rw [hu2_eq]; simp
      have hu2_er : u2 ∈ S.erase u1 := (Finset.mem_sdiff.mp hu2_mem).1
      have hu2S : u2 ∈ S := Finset.mem_of_mem_erase hu2_er
      have h12 : u1 ≠ u2 := (Finset.ne_of_mem_erase hu2_er).symm
      have hnot12 : ¬ G.Adj u1 u2 := fun h =>
        (Finset.mem_sdiff.mp hu2_mem).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u1 u2).mpr h, hu2S⟩)
      have hdu2_le3 : (G.neighborFinset u2 ∩ S).card ≤ 3 := by
        have hsub : G.neighborFinset u2 ∩ S ⊆ (S.erase u2).erase u1 := by
          intro x hx
          have hx' := Finset.mem_inter.mp hx
          have h2x := (SimpleGraph.mem_neighborFinset G u2 x).mp hx'.1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(G.ne_of_adj h2x).symm, hx'.2⟩⟩
          rintro rfl; exact hnot12 h2x.symm
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12, hu1S⟩)
        have h3 := Finset.card_erase_of_mem hu2S
        omega
      have hdu2_eq3 : (G.neighborFinset u2 ∩ S).card = 3 := by
        have := hmin u2 hu2S; omega
      let T := (S.erase u1).erase u2
      have hTc : T.card = 3 := by have : T.card + 1 = (S.erase u1).card := Finset.card_erase_add_one hu2_er; omega
      have hTS : T ⊆ S := (Finset.erase_subset u2 _).trans (Finset.erase_subset u1 S)
      have hu1_T : ∀ t ∈ T, G.Adj u1 t := by
        intro t ht
        have ht_er : t ∈ S.erase u1 := Finset.mem_of_mem_erase ht
        have htu2 : t ≠ u2 := Finset.ne_of_mem_erase ht
        by_contra hn
        have : t ∈ (S.erase u1) \ (G.neighborFinset u1 ∩ S) :=
          Finset.mem_sdiff.mpr ⟨ht_er, fun hm => hn ((SimpleGraph.mem_neighborFinset G u1 t).mp (Finset.mem_inter.mp hm).1)⟩
        rw [hu2_eq, Finset.mem_singleton] at this
        exact htu2 this
      have hu2_T : ∀ t ∈ T, G.Adj u2 t := by
        have hsub : G.neighborFinset u2 ∩ S ⊆ T := by
          intro t ht
          have ht' := Finset.mem_inter.mp ht
          have h2t := (SimpleGraph.mem_neighborFinset G u2 t).mp ht'.1
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj h2t).symm, Finset.mem_erase.mpr ⟨?_, ht'.2⟩⟩
          rintro rfl; exact hnot12 h2t.symm
        have heq : G.neighborFinset u2 ∩ S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro t ht
        rw [← heq] at ht
        exact (SimpleGraph.mem_neighborFinset G u2 t).mp (Finset.mem_inter.mp ht).1
      have hex_T : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b := by
        by_contra hno; push Not at hno
        have hTe0 : edgeCount G T = 0 := (edgeCount_eq_zero_iff G T).mpr hno
        have hstep1 := edgeCount_insert G (Finset.notMem_erase u2 (S.erase u1))
        rw [Finset.insert_erase hu2_er] at hstep1
        change edgeCount G (S.erase u1) = edgeCount G T + (G.neighborFinset u2 ∩ T).card at hstep1
        have h2c : (G.neighborFinset u2 ∩ T).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
        omega
      obtain ⟨a, haT, b, hbT, hab⟩ := hex_T
      obtain ⟨c, hcT, hca, hcb⟩ := exists_third_mem (by omega : 3 ≤ T.card) a b
      have hne1 : ∀ t ∈ T, u1 ≠ t := fun t ht => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
      have hne2 : ∀ t ∈ T, u2 ≠ t := fun t ht => (Finset.ne_of_mem_erase ht).symm
      exact hfree (five_cycle_of_vertices
        (hne1 a haT) (hne1 b hbT) h12 (hne1 c hcT)
        (G.ne_of_adj hab) (hne2 a haT).symm hca.symm
        (hne2 b hbT).symm hcb.symm (hne2 c hcT)
        (hu1_T a haT) hab (hu2_T b hbT).symm (hu2_T c hcT) (hu1_T c hcT).symm)
    ·
      have hd2 : (G.neighborFinset u1 ∩ S).card = 2 := by omega
      have h6 : edgeCount G (S.erase u1) = 6 := by omega
      have hK4 : IsCliqueOn G (S.erase u1) :=
        clique_of_two_mul_edgeCount_eq G (by rw [hS4c, h6])
      have hle1 := k4_ext_le_one hfree hS4c hK4 (Finset.notMem_erase u1 S)
      rw [hnbr_eq] at hle1
      omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma mantel_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) :
    4 * edgeCount G S ≤ S.card * S.card := by
  classical
  by_cases hemp : S = ∅
  · subst hemp; simp [edgeCount_empty]
  · obtain ⟨v, hvS, hmax⟩ := S.exists_max_image (fun x => (G.neighborFinset x ∩ S).card)
      (Finset.nonempty_iff_ne_empty.mpr hemp)
    let N := G.neighborFinset v ∩ S
    let M := S \ N
    have hNS : N ⊆ S := Finset.inter_subset_right
    have hMN : Disjoint M N := Finset.disjoint_sdiff.symm
    have hMNu : M ∪ N = S := by rw [Finset.union_comm]; exact Finset.union_sdiff_of_subset hNS
    have hNind : IsIndepOn G N := by
      intro a ha b hb hab
      have ha' := Finset.mem_inter.mp ha
      have hb' := Finset.mem_inter.mp hb
      exact htri v hvS a ha'.2 b hb'.2
        ⟨(SimpleGraph.mem_neighborFinset G v a).mp ha'.1, hab,
         ((SimpleGraph.mem_neighborFinset G v b).mp hb'.1).symm⟩
    have hNe0 : edgeCount G N = 0 := (edgeCount_eq_zero_iff G N).mpr hNind
    have hsplit : edgeCount G S = edgeCount G M + crossSum G M N := by
      have := edgeCount_union G hMN
      rw [hMNu, hNe0, add_zero] at this
      exact this
    have hsumM : 2 * edgeCount G M + crossSum G M N = ∑ u ∈ M, (G.neighborFinset u ∩ S).card := by
      rw [two_mul_edgeCount]; unfold degSum crossSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hMNu, inter_union_left_eq,
        Finset.card_union_of_disjoint (hMN.mono Finset.inter_subset_right Finset.inter_subset_right)]
    have hMle : ∑ u ∈ M, (G.neighborFinset u ∩ S).card ≤ M.card * N.card := by
      calc ∑ u ∈ M, (G.neighborFinset u ∩ S).card
          ≤ ∑ _u ∈ M, N.card := Finset.sum_le_sum fun u hu => hmax u (Finset.sdiff_subset hu)
        _ = M.card * N.card := by simp
    have he_le : edgeCount G S ≤ M.card * N.card := by omega
    have hMc : M.card + N.card = S.card := by
      rw [← hMNu, Finset.card_union_of_disjoint hMN]
    have h4 : 4 * (M.card * N.card) ≤ (M.card + N.card) * (M.card + N.card) := by
      zify
      nlinarith [sq_nonneg ((M.card : ℤ) - N.card)]
    rw [hMc] at h4
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma ex_c5_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) (S : Finset V) (hSle : S.card ≤ 10) :
    edgeCount G S ≤ exC5 S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    have hn_le : n ≤ 10 := by omega
    by_cases h4 : n ≤ 4
    · have hle := two_mul_edgeCount_le G S
      rw [hn] at hle
      interval_cases n <;> simp [exC5] <;> omega
    · by_cases h5 : n = 5
      · subst h5
        simpa [exC5] using ex_c5_le_five hfree hn
      · have hge6 : 6 ≤ n := by omega
        by_cases htri : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
        ·
          by_cases hk4 : ∃ Q ⊆ S, Q.card = 4 ∧ IsCliqueOn G Q
          · rcases hk4 with ⟨Q, hQS, hQc, hQ⟩
            let R := S \ Q
            have hRS : R ⊆ S := Finset.sdiff_subset
            have hRc : R.card = n - 4 := by rw [Finset.card_sdiff_of_subset hQS, hn, hQc]
            have hQR : Disjoint Q R := Finset.disjoint_sdiff
            have hQRu : Q ∪ R = S := Finset.union_sdiff_of_subset hQS
            have heQ : edgeCount G Q = 6 := by
              have := two_mul_edgeCount_of_clique G hQ; rw [hQc] at this; omega
            have hcross : crossSum G Q R ≤ R.card := by
              rw [crossSum_comm]
              calc ∑ w ∈ R, (G.neighborFinset w ∩ Q).card
                  ≤ ∑ _w ∈ R, 1 := Finset.sum_le_sum fun w hw =>
                    k4_ext_le_one hfree hQc hQ (Finset.mem_sdiff.mp hw).2
                _ = R.card := by simp
            have heR := ih R.card (by omega) R (by omega) rfl
            have hsplit := edgeCount_union G hQR
            rw [hQRu, heQ] at hsplit
            rw [hRc] at heR hcross
            interval_cases n <;> simp [exC5] at heR ⊢ <;> omega
          ·
            push Not at hk4
            rcases htri with ⟨a, haS, b, hbS, c, hcS, hab, hbc, hca⟩
            have hab_ne := G.ne_of_adj hab
            have hbc_ne := G.ne_of_adj hbc
            have hac_ne := (G.ne_of_adj hca).symm
            let T : Finset V := {a, b, c}
            have hTS : T ⊆ S := by
              intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hTc : T.card = 3 := by
              simp only [T]
              rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
            have hT : IsCliqueOn G T := by
              intro x hx y hy hxy
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
                first | exact False.elim (hxy rfl) | exact hab | exact hab.symm |
                  exact hbc | exact hbc.symm | exact hca | exact hca.symm
            have heT : edgeCount G T = 3 := by
              have := two_mul_edgeCount_of_clique G hT; rw [hTc] at this; omega
            let R := S \ T
            have hRS : R ⊆ S := Finset.sdiff_subset
            have hRc : R.card = n - 3 := by rw [Finset.card_sdiff_of_subset hTS, hn, hTc]
            have hTR : Disjoint T R := Finset.disjoint_sdiff
            have hTRu : T ∪ R = S := Finset.union_sdiff_of_subset hTS
            have hdegT_le2 : ∀ w ∈ R, (G.neighborFinset w ∩ T).card ≤ 2 := by
              intro w hw
              by_contra hgt; push Not at hgt
              have heq : G.neighborFinset w ∩ T = T :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              refine hk4 (insert w T) (Finset.insert_subset (hRS hw) hTS)
                (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2, hTc]) ?_
              intro x hx y hy hxy
              simp only [Finset.mem_insert] at hx hy
              rcases hx with hxw | hxT <;> rcases hy with hyw | hyT
              · exact False.elim (hxy (hxw.trans hyw.symm))
              · rw [hxw]; have : y ∈ G.neighborFinset w ∩ T := by rw [heq]; exact hyT
                exact (SimpleGraph.mem_neighborFinset G w y).mp (Finset.mem_inter.mp this).1
              · rw [hyw]; have : x ∈ G.neighborFinset w ∩ T := by rw [heq]; exact hxT
                exact ((SimpleGraph.mem_neighborFinset G w x).mp (Finset.mem_inter.mp this).1).symm
              · exact hT x hxT y hyT hxy
            let R2 := R.filter (fun w => (G.neighborFinset w ∩ T).card = 2)
            let R1 := R.filter (fun w => (G.neighborFinset w ∩ T).card = 1)
            let R0 := R.filter (fun w => (G.neighborFinset w ∩ T).card = 0)
            have hR2R : R2 ⊆ R := Finset.filter_subset _ R
            have hR1R : R1 ⊆ R := Finset.filter_subset _ R
            have hR0R : R0 ⊆ R := Finset.filter_subset _ R
            have hRpart : R2 ∪ (R1 ∪ R0) = R := by
              ext w; simp only [R2, R1, R0, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hw; have := hdegT_le2 w hw
                rcases (show (G.neighborFinset w ∩ T).card = 2 ∨ (G.neighborFinset w ∩ T).card = 1 ∨
                    (G.neighborFinset w ∩ T).card = 0 by omega) with h | h | h
                · exact Or.inl ⟨hw, h⟩
                · exact Or.inr (Or.inl ⟨hw, h⟩)
                · exact Or.inr (Or.inr ⟨hw, h⟩)
            have hd21 : Disjoint R2 R1 := by
              rw [Finset.disjoint_left]; intro w h2 h1
              have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
            have hd20 : Disjoint R2 R0 := by
              rw [Finset.disjoint_left]; intro w h2 h0
              have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h0).2; omega
            have hd10 : Disjoint R1 R0 := by
              rw [Finset.disjoint_left]; intro w h1 h0
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
            have hRsum : R2.card + R1.card + R0.card = n - 3 := by
              have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd21, hd20⟩)
              have h2 := Finset.card_union_of_disjoint hd10
              rw [hRpart, hRc] at h1; omega
            have hno_2_21 : ∀ u ∈ R2, ∀ v ∈ R2 ∪ R1, ¬ G.Adj u v := by
              intro u hu v hv huv
              have hdu : (G.neighborFinset u ∩ T).card = 2 := (Finset.mem_filter.mp hu).2
              have hdv : 1 ≤ (G.neighborFinset v ∩ T).card := by
                rw [Finset.mem_union] at hv
                rcases hv with h | h
                · have := (Finset.mem_filter.mp h).2; omega
                · have := (Finset.mem_filter.mp h).2; omega
              obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ T).card)
              obtain ⟨t1, ht1, h12⟩ := exists_mem_ne (by omega : 2 ≤ (G.neighborFinset u ∩ T).card) t2
              have hvR : v ∈ R := by rw [Finset.mem_union] at hv; rcases hv with h | h; exact hR2R h; exact hR1R h
              exact h12 (k3_no_cross_edge hfree hTc hT (Finset.mem_sdiff.mp (hR2R hu)).2
                (Finset.mem_sdiff.mp hvR).2 huv (Finset.mem_inter.mp ht1).2 (Finset.mem_inter.mp ht2).2
                ((SimpleGraph.mem_neighborFinset G u t1).mp (Finset.mem_inter.mp ht1).1)
                ((SimpleGraph.mem_neighborFinset G v t2).mp (Finset.mem_inter.mp ht2).1))
            have heR2 : edgeCount G R2 = 0 :=
              (edgeCount_eq_zero_iff G R2).mpr fun u hu v hv => hno_2_21 u hu v (Finset.mem_union_left R1 hv)
            have hc21 : crossSum G R2 R1 = 0 :=
              (crossSum_eq_zero_iff G R2 R1).mpr fun u hu v hv => hno_2_21 u hu v (Finset.mem_union_right R2 hv)
            have hcrossTR : crossSum G T R = 2 * R2.card + R1.card := by
              rw [crossSum_comm, ← hRpart,
                crossSum_union_left G (Finset.disjoint_union_right.mpr ⟨hd21, hd20⟩),
                crossSum_union_left G hd10]
              unfold crossSum
              have s2 : ∑ w ∈ R2, (G.neighborFinset w ∩ T).card = 2 * R2.card := by
                rw [Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2, Finset.sum_const, smul_eq_mul, mul_comm]
              have s1 : ∑ w ∈ R1, (G.neighborFinset w ∩ T).card = R1.card := by
                rw [Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2, Finset.sum_const, smul_eq_mul, mul_one]
              have s0 : ∑ w ∈ R0, (G.neighborFinset w ∩ T).card = 0 :=
                Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp hw).2
              omega
            have heS_split : edgeCount G S = 3 + 2 * R2.card + R1.card + crossSum G R2 R0 + edgeCount G (R1 ∪ R0) := by
              have h1 := edgeCount_union G hTR
              rw [hTRu, heT, hcrossTR] at h1
              have h2 := edgeCount_union G (Finset.disjoint_union_right.mpr ⟨hd21, hd20⟩)
              rw [hRpart, heR2, crossSum_union_right G hd10, hc21, zero_add] at h2
              omega
            have hR10c : (R1 ∪ R0).card = R1.card + R0.card := Finset.card_union_of_disjoint hd10
            have hR10S : R1 ∪ R0 ⊆ S := (Finset.union_subset hR1R hR0R).trans hRS
            have heR10 : edgeCount G (R1 ∪ R0) ≤ (if R1.card + R0.card = 4 then 5 else exC5 (R1.card + R0.card)) := by
              by_cases h4' : R1.card + R0.card = 4
              · rw [if_pos h4']
                exact ex_c5_no_k4_four (by omega) (hk4 (R1 ∪ R0) hR10S (by omega))
              · rw [if_neg h4']
                rw [← hR10c]
                exact ih (R1 ∪ R0).card (by omega) (R1 ∪ R0) (by omega) rfl
            have hR10_eq : R1.card + R0.card = n - 3 - R2.card := by omega
            have hR2_ub : R2.card ≤ 7 := by omega
            rw [hR10_eq] at heR10
            have hcross20 : crossSum G R2 R0 ≤ R0.card := by
              rw [crossSum_comm]
              calc ∑ v ∈ R0, (G.neighborFinset v ∩ R2).card
                  ≤ ∑ _v ∈ R0, 1 := Finset.sum_le_sum fun v hv => by
                    refine Finset.card_le_one.mpr fun u1 hu1 u2 hu2 => ?_
                    by_contra hu12
                    have hu1R2 := (Finset.mem_inter.mp hu1).2
                    have hu2R2 := (Finset.mem_inter.mp hu2).2
                    have hv1 := (SimpleGraph.mem_neighborFinset G v u1).mp (Finset.mem_inter.mp hu1).1
                    have hv2 := (SimpleGraph.mem_neighborFinset G v u2).mp (Finset.mem_inter.mp hu2).1
                    have hd1 : (G.neighborFinset u1 ∩ T).card = 2 := (Finset.mem_filter.mp hu1R2).2
                    have hd2 : (G.neighborFinset u2 ∩ T).card = 2 := (Finset.mem_filter.mp hu2R2).2
                    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u1 ∩ T).card)
                    obtain ⟨t2, ht2, ht21⟩ := exists_mem_ne (by omega : 2 ≤ (G.neighborFinset u2 ∩ T).card) t1
                    have ht1T := (Finset.mem_inter.mp ht1).2
                    have ht2T := (Finset.mem_inter.mp ht2).2
                    have hu1t1 := (SimpleGraph.mem_neighborFinset G u1 t1).mp (Finset.mem_inter.mp ht1).1
                    have hu2t2 := (SimpleGraph.mem_neighborFinset G u2 t2).mp (Finset.mem_inter.mp ht2).1
                    have ht12 : G.Adj t1 t2 := hT t1 ht1T t2 ht2T ht21.symm
                    have hne_20 : ∀ u ∈ R2, u ≠ v := fun u hu h => Finset.disjoint_left.mp hd20 hu (h ▸ hv)
                    have hne_RT : ∀ r ∈ R, ∀ t ∈ T, r ≠ t := fun r hr t ht h => (Finset.mem_sdiff.mp hr).2 (h ▸ ht)
                    exact hfree (five_cycle_of_vertices
                      (hne_RT u1 (hR2R hu1R2) t1 ht1T) (hne_RT u1 (hR2R hu1R2) t2 ht2T) hu12 (hne_20 u1 hu1R2)
                      ht21.symm (hne_RT u2 (hR2R hu2R2) t1 ht1T).symm (hne_RT v (hR0R hv) t1 ht1T).symm
                      (hne_RT u2 (hR2R hu2R2) t2 ht2T).symm (hne_RT v (hR0R hv) t2 ht2T).symm (hne_20 u2 hu2R2)
                      hu1t1 ht12 hu2t2.symm hv2.symm hv1)
                _ = R0.card := by simp
            interval_cases n <;> interval_cases h2c : R2.card <;>
              simp [exC5] at heR10 ⊢ <;> omega
        · push Not at htri
          have hm := mantel_le (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3)
          rw [hn] at hm
          interval_cases n <;> simp [exC5] <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma no_cross_common_nbr {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hfree : ¬ cycleGraph 5 ⊑ G)
    {A B0 C : Finset V} (hAB0 : Disjoint A B0) (hAC : Disjoint A C) (hB0C : Disjoint B0 C)
    (hcom : ∃ a ∈ A, ∀ z ∈ C, G.Adj z a)
    {u1 u2 : V} (hu1 : u1 ∈ B0) (hu2 : u2 ∈ B0) (hu12 : G.Adj u1 u2)
    {z1 z2 : V} (hz1 : z1 ∈ C) (hz2 : z2 ∈ C) (he1 : G.Adj u1 z1) (he2 : G.Adj u2 z2) :
    z1 = z2 := by
  rcases hcom with ⟨a, haA, haC⟩
  by_contra hz12
  have hne01 : ∀ u ∈ B0, ∀ z ∈ C, u ≠ z := fun u hu z hz h => Finset.disjoint_left.mp hB0C hu (h ▸ hz)
  have hne0A : ∀ u ∈ B0, u ≠ a := fun u hu h => Finset.disjoint_right.mp hAB0 hu (h ▸ haA)
  have hne1A : ∀ z ∈ C, z ≠ a := fun z hz h => Finset.disjoint_right.mp hAC hz (h ▸ haA)
  exact hfree (five_cycle_of_vertices
    (G.ne_of_adj hu12) (hne01 u1 hu1 z2 hz2) (hne0A u1 hu1) (hne01 u1 hu1 z1 hz1)
    (hne01 u2 hu2 z2 hz2) (hne0A u2 hu2) (hne01 u2 hu2 z1 hz1)
    (hne1A z2 hz2) (Ne.symm hz12) (hne1A z1 hz1).symm
    hu12 he2 (haC z2 hz2) (haC z1 hz1).symm he1.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k3_comp_cross_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ cycleGraph 5 ⊑ G)
    {A B0 C : Finset V} (hAB0 : Disjoint A B0) (hAC : Disjoint A C) (hB0C : Disjoint B0 C)
    (hcom : ∃ a ∈ A, ∀ z ∈ C, G.Adj z a)
    (hB0c : B0.card = 3) (hB0k : IsCliqueOn G B0) :
    crossSum G B0 C ≤ max 3 C.card := by
  classical
  by_cases h1 : ∀ u1 ∈ B0, ∀ u2 ∈ B0, ∀ z1 ∈ C, ∀ z2 ∈ C, G.Adj u1 z1 → G.Adj u2 z2 → z1 = z2
  · by_cases hex : ∃ z0 ∈ C, ∃ u0 ∈ B0, G.Adj u0 z0
    · rcases hex with ⟨z0, hz0, u0, hu0, he0⟩
      have hsub : ∀ u ∈ B0, G.neighborFinset u ∩ C ⊆ {z0} := by
        intro u hu z hz
        have hz' := Finset.mem_inter.mp hz
        rw [Finset.mem_singleton]
        exact h1 u hu u0 hu0 z hz'.2 z0 hz0 ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1) he0
      have hle : crossSum G B0 C ≤ B0.card := by
        unfold crossSum
        calc ∑ u ∈ B0, (G.neighborFinset u ∩ C).card
            ≤ ∑ _u ∈ B0, 1 := Finset.sum_le_sum fun u hu => by
              have := Finset.card_le_card (hsub u hu); simpa using this
          _ = B0.card := by simp
      omega
    · push Not at hex
      have h0 := (crossSum_eq_zero_iff G B0 C).mpr fun u hu z hz => hex z hz u hu
      omega
  · push Not at h1
    rcases h1 with ⟨u1, hu1, u2, hu2, z1, hz1, z2, hz2, he1, he2, hz12⟩
    have hu12 : u1 = u2 := by
      by_contra hne
      exact hz12 (no_cross_common_nbr hfree hAB0 hAC hB0C hcom hu1 hu2 (hB0k u1 hu1 u2 hu2 hne) hz1 hz2 he1 he2)
    subst u2
    have hother0 : ∀ u ∈ B0, u ≠ u1 → (G.neighborFinset u ∩ C).card = 0 := by
      intro u hu huu1
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hz' := Finset.mem_inter.mp hz
      have huz := (SimpleGraph.mem_neighborFinset G u z).mp hz'.1
      by_cases hzz1 : z = z1
      · subst z
        exact hz12 (no_cross_common_nbr hfree hAB0 hAC hB0C hcom hu hu1 (hB0k u hu u1 hu1 huu1) hz1 hz2 huz he2)
      · exact hzz1 (no_cross_common_nbr hfree hAB0 hAC hB0C hcom hu hu1 (hB0k u hu u1 hu1 huu1) hz'.2 hz1 huz he1)
    have hle : crossSum G B0 C ≤ C.card := by
      unfold crossSum
      rw [← Finset.add_sum_erase _ _ hu1]
      have hrest : ∑ u ∈ B0.erase u1, (G.neighborFinset u ∩ C).card = 0 :=
        Finset.sum_eq_zero fun u hu => hother0 u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
      rw [hrest, add_zero]
      exact Finset.card_le_card Finset.inter_subset_right
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b1_k2_w3_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ cycleGraph 5 ⊑ G)
    {B0 B1 : Finset V} (hB01 : Disjoint B0 B1) {u w : V} (huw_ne : u ≠ w)
    (hCB1 : ({u, w} : Finset V) ⊆ B1) (huw : G.Adj u w)
    (hB02 : B0.card = 2) {bs : V} (hbs0 : bs ∉ B0) (hbs1 : bs ∉ B1)
    (hba : ∀ x ∈ B0, G.Adj x bs) :
    crossSum G B0 {u, w} ≤ 2 := by
  classical
  have hCcard2 : ({u, w} : Finset V).card = 2 := Finset.card_pair huw_ne
  obtain ⟨x, y, hxy, hB0eq⟩ := Finset.card_eq_two.mp hB02
  have hx0 : x ∈ B0 := by rw [hB0eq]; simp
  have hy0 : y ∈ B0 := by rw [hB0eq]; simp
  have hno_xw_yu : ∀ p q : V, p ∈ B0 → q ∈ B0 → p ≠ q →
      ∀ c1 c2 : V, c1 ∈ ({u, w} : Finset V) → c2 ∈ ({u, w} : Finset V) → c1 ≠ c2 →
      G.Adj c1 c2 → ¬ (G.Adj p c1 ∧ G.Adj q c2) := by
    intro p q hp hq hpq c1 c2 hc1 hc2 hc12 hcc ⟨hpc1, hqc2⟩
    have hne01 : ∀ t ∈ B0, ∀ z ∈ ({u, w} : Finset V), t ≠ z := fun t ht z hz h =>
      Finset.disjoint_left.mp hB01 ht (h ▸ hCB1 hz)
    exact hfree (five_cycle_of_vertices
      (fun (h : p = bs) => hbs0 (h ▸ hp)) hpq (hne01 p hp c2 hc2) (hne01 p hp c1 hc1)
      (fun (h : bs = q) => hbs0 (h ▸ hq)) (fun (h : bs = c2) => hbs1 (h ▸ hCB1 hc2))
      (fun (h : bs = c1) => hbs1 (h ▸ hCB1 hc1))
      (hne01 q hq c2 hc2) (hne01 q hq c1 hc1) hc12.symm
      (hba p hp) (hba q hq).symm hqc2 hcc.symm hpc1.symm)
  unfold crossSum
  rw [hB0eq, Finset.sum_pair hxy]
  have hdx_le : (G.neighborFinset x ∩ {u, w}).card ≤ 2 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := {u, w}))
    rwa [hCcard2] at this
  have hdy_le : (G.neighborFinset y ∩ {u, w}).card ≤ 2 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := {u, w}))
    rwa [hCcard2] at this
  by_cases hdx2 : (G.neighborFinset x ∩ {u, w}).card = 2
  · have hxu : G.Adj x u := by
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by omega : ({u, w} : Finset V).card ≤ (G.neighborFinset x ∩ {u, w}).card)
      have : u ∈ G.neighborFinset x ∩ {u, w} := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G x u).mp (Finset.mem_inter.mp this).1
    have hxw : G.Adj x w := by
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by omega : ({u, w} : Finset V).card ≤ (G.neighborFinset x ∩ {u, w}).card)
      have : w ∈ G.neighborFinset x ∩ {u, w} := by rw [heq]; simp
      exact (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_inter.mp this).1
    have hdy0 : (G.neighborFinset y ∩ {u, w}).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; have hz' := Finset.mem_inter.mp hz
      have hyz := (SimpleGraph.mem_neighborFinset G y z).mp hz'.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz'.2 with hzu | hzw
      · rw [hzu] at hyz; exact hno_xw_yu x y hx0 hy0 hxy w u (by simp) (by simp) huw_ne.symm huw.symm ⟨hxw, hyz⟩
      · rw [hzw] at hyz; exact hno_xw_yu x y hx0 hy0 hxy u w (by simp) (by simp) huw_ne huw ⟨hxu, hyz⟩
    omega
  · by_cases hdy2 : (G.neighborFinset y ∩ {u, w}).card = 2
    · have hyu : G.Adj y u := by
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by omega : ({u, w} : Finset V).card ≤ (G.neighborFinset y ∩ {u, w}).card)
        have : u ∈ G.neighborFinset y ∩ {u, w} := by rw [heq]; simp
        exact (SimpleGraph.mem_neighborFinset G y u).mp (Finset.mem_inter.mp this).1
      have hyw : G.Adj y w := by
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by omega : ({u, w} : Finset V).card ≤ (G.neighborFinset y ∩ {u, w}).card)
        have : w ∈ G.neighborFinset y ∩ {u, w} := by rw [heq]; simp
        exact (SimpleGraph.mem_neighborFinset G y w).mp (Finset.mem_inter.mp this).1
      have hdx0 : (G.neighborFinset x ∩ {u, w}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz; have hz' := Finset.mem_inter.mp hz
        have hxz := (SimpleGraph.mem_neighborFinset G x z).mp hz'.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz'.2 with hzu | hzw
        · rw [hzu] at hxz; exact hno_xw_yu y x hy0 hx0 hxy.symm w u (by simp) (by simp) huw_ne.symm huw.symm ⟨hyw, hxz⟩
        · rw [hzw] at hxz; exact hno_xw_yu y x hy0 hx0 hxy.symm u w (by simp) (by simp) huw_ne huw ⟨hyu, hxz⟩
      omega
    · omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b1_star_w3_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ cycleGraph 5 ⊑ G)
    {B0 B1 C : Finset V} (hB01 : Disjoint B0 B1) (hCB1 : C ⊆ B1)
    {u : V} (huC : u ∈ C) (hs_ge2 : 2 ≤ (C.erase u).card) (hu_adj : ∀ w ∈ C.erase u, G.Adj u w)
    (hB02 : B0.card = 2) {bs : V} (hbs0 : bs ∉ B0) (hbs1 : bs ∉ B1)
    (hba : ∀ x ∈ B0, G.Adj x bs) :
    crossSum G B0 C ≤ 2 * (C.erase u).card := by
  classical
  let L := C.erase u
  have hLS : L ⊆ B1 := (Finset.erase_subset u C).trans hCB1
  have huB1 : u ∈ B1 := hCB1 huC
  have hCeq : insert u L = C := Finset.insert_erase huC
  have huL : u ∉ L := Finset.notMem_erase u C
  obtain ⟨x, y, hxy, hB0eq⟩ := Finset.card_eq_two.mp hB02
  have hx0 : x ∈ B0 := by rw [hB0eq]; simp
  have hy0 : y ∈ B0 := by rw [hB0eq]; simp
  have hno_u_l : ∀ p q : V, p ∈ B0 → q ∈ B0 → p ≠ q →
      ∀ l ∈ L, ¬ (G.Adj p u ∧ G.Adj q l) := by
    intro p q hp hq hpq l hl ⟨hpu, hql⟩
    have hne01 : ∀ t ∈ B0, ∀ z ∈ C, t ≠ z := fun t ht z hz h =>
      Finset.disjoint_left.mp hB01 ht (h ▸ hCB1 hz)
    have hul_ne : u ≠ l := (Finset.ne_of_mem_erase hl).symm
    exact hfree (five_cycle_of_vertices
      (fun (h : p = bs) => hbs0 (h ▸ hp)) hpq (hne01 p hp l (Finset.mem_of_mem_erase hl)) (hne01 p hp u huC)
      (fun (h : bs = q) => hbs0 (h ▸ hq)) (fun (h : bs = l) => hbs1 (h ▸ hLS hl))
      (fun (h : bs = u) => hbs1 (h ▸ huB1))
      (hne01 q hq l (Finset.mem_of_mem_erase hl)) (hne01 q hq u huC) hul_ne.symm
      (hba p hp) (hba q hq).symm hql (hu_adj l hl).symm hpu.symm)
  have hsplitC : crossSum G B0 C = crossSum G B0 {u} + crossSum G B0 L := by
    have hd : Disjoint ({u} : Finset V) L := Finset.disjoint_singleton_left.mpr huL
    have hu_eq : ({u} : Finset V) ∪ L = C := by rw [Finset.singleton_union]; exact hCeq
    rw [← hu_eq, crossSum_union_right G hd]
  have hL_deg_zero : ∀ p ∈ B0, (∀ l ∈ L, ¬ G.Adj p l) → (G.neighborFinset p ∩ L).card = 0 := by
    intro p _ hno; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl; have hl' := Finset.mem_inter.mp hl
    exact hno l hl'.2 ((SimpleGraph.mem_neighborFinset G p l).mp hl'.1)
  have hxu_c : (G.neighborFinset x ∩ {u}).card = if G.Adj x u then 1 else 0 := by
    by_cases h : G.Adj x u
    · rw [if_pos h]
      have : G.neighborFinset x ∩ {u} = {u} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        constructor; exact fun hz => hz.2; rintro rfl; exact ⟨h, rfl⟩
      rw [this, Finset.card_singleton]
    · rw [if_neg h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; have hz' := Finset.mem_inter.mp hz
      have hzu : z = u := Finset.mem_singleton.mp hz'.2
      subst z; exact h ((SimpleGraph.mem_neighborFinset G x u).mp hz'.1)
  have hyu_c : (G.neighborFinset y ∩ {u}).card = if G.Adj y u then 1 else 0 := by
    by_cases h : G.Adj y u
    · rw [if_pos h]
      have : G.neighborFinset y ∩ {u} = {u} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        constructor; exact fun hz => hz.2; rintro rfl; exact ⟨h, rfl⟩
      rw [this, Finset.card_singleton]
    · rw [if_neg h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; have hz' := Finset.mem_inter.mp hz
      have hzu : z = u := Finset.mem_singleton.mp hz'.2
      subst z; exact h ((SimpleGraph.mem_neighborFinset G y u).mp hz'.1)
  change crossSum G B0 C ≤ 2 * L.card
  rw [hsplitC]; unfold crossSum
  rw [hB0eq, Finset.sum_pair hxy, Finset.sum_pair hxy, hxu_c, hyu_c]
  have hdxL : (G.neighborFinset x ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
  have hdyL : (G.neighborFinset y ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
  have hLge2 : 2 ≤ L.card := hs_ge2
  by_cases hxu : G.Adj x u <;> by_cases hyu : G.Adj y u
  · have h1 := hL_deg_zero x hx0 fun l hl hxl => hno_u_l y x hy0 hx0 hxy.symm l hl ⟨hyu, hxl⟩
    have h2 := hL_deg_zero y hy0 fun l hl hyl => hno_u_l x y hx0 hy0 hxy l hl ⟨hxu, hyl⟩
    simp only [if_pos hxu, if_pos hyu]; omega
  · have h2 := hL_deg_zero y hy0 fun l hl hyl => hno_u_l x y hx0 hy0 hxy l hl ⟨hxu, hyl⟩
    simp only [if_pos hxu, if_neg hyu]; omega
  · have h1 := hL_deg_zero x hx0 fun l hl hxl => hno_u_l y x hy0 hx0 hxy.symm l hl ⟨hyu, hxl⟩
    simp only [if_neg hxu, if_pos hyu]; omega
  · simp only [if_neg hxu, if_neg hyu]; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma card_add2_min1 (a b c d : ℕ) :
    2 + (a + b + c + d) = a + (b + 1) + c + d + min 1 (b + 1 + c) := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma card_add2_min1_min2 (a b c d : ℕ) :
    2 + (a + b + c + d + min 1 (b + c)) = a + (b + 1) + c + d + min 2 (b + 1 + c) := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma card_add2_t3_min1 (a b c d : ℕ) :
    2 + (a + b + c + d) = a + b + (c + 1) + d + min 1 (b + (c + 1)) := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma card_add2_t3_min2 (a b c d : ℕ) :
    2 + (a + b + c + d + min 1 (b + c)) = a + b + (c + 1) + d + min 2 (b + (c + 1)) := by omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b1_profile_with_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {A B0 : Finset V} (hAB0 : Disjoint A B0)
    (B1 : Finset V) (hAB1 : Disjoint A B1) (hB01 : Disjoint B0 B1)
    (hP4 : P4FreeOn G B1)
    (huniqA : ∀ z ∈ B1, ∃ a ∈ A, G.Adj z a)
    (hsameA : ∀ z1 ∈ B1, ∀ z2 ∈ B1, G.Adj z1 z2 → ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj z1 a1 → G.Adj z2 a2 → a1 = a2) :
    ∃ (b1_0 b1_k2 b1_t3 b1_sl b1_sc : ℕ) (I0 I1 I2 : Finset V),
      b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = B1.card ∧
      2 * b1_sc ≤ b1_sl ∧ b1_sl ≤ B1.card * b1_sc ∧
      edgeCount G B1 = b1_k2 + 3 * b1_t3 + b1_sl ∧
      I0 ⊆ B1 ∧ I0.card = b1_0 + b1_k2 + b1_t3 + b1_sl ∧ edgeCount G I0 = 0 ∧
      I1 ⊆ B1 ∧ I1.card = b1_0 + b1_k2 + b1_t3 + b1_sl + min 1 (b1_k2 + b1_t3) ∧ edgeCount G I1 ≤ 1 ∧
      I2 ⊆ B1 ∧ I2.card = b1_0 + b1_k2 + b1_t3 + b1_sl + min 2 (b1_k2 + b1_t3) ∧ edgeCount G I2 ≤ 2 ∧
      crossSum G B0 B1 + 2 * B0.card * b1_t3 ≤ B0.card * B1.card ∧
      ((B0.card = 3 ∧ IsCliqueOn G B0) →
        crossSum G B0 B1 ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc) ∧
      ((B0.card = 2 ∧ ∃ bstar : V, bstar ∉ B0 ∧ bstar ∉ B1 ∧ ∀ u ∈ B0, G.Adj u bstar) →
        crossSum G B0 B1 ≤ 2 * (b1_0 + b1_k2 + b1_t3 + b1_sl)) := by
  classical
  induction hn : B1.card using Nat.strong_induction_on generalizing B1 with
  | ind n ih =>
    by_cases hemp : B1 = ∅
    · subst hemp
      refine ⟨0, 0, 0, 0, 0, ∅, ∅, ∅, by simp at hn; omega, by omega, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty],
        by simp [crossSum], fun _ => by simp [crossSum], fun _ => by simp [crossSum]⟩
    · obtain ⟨C, hCB1, hCne, hclosed, hCtype⟩ :=
        p4_free_exists_component hP4 (Finset.nonempty_iff_ne_empty.mpr hemp)
      let R := B1 \ C
      have hRB1 : R ⊆ B1 := Finset.sdiff_subset
      have hCR : Disjoint C R := Finset.disjoint_sdiff
      have hCRu : C ∪ R = B1 := Finset.union_sdiff_of_subset hCB1
      have hRc : R.card < n := by
        have h1 : R.card = B1.card - C.card := Finset.card_sdiff_of_subset hCB1
        have h2 := Finset.card_pos.mpr hCne
        have h3 := Finset.card_le_card hCB1
        omega
      have hnoCross : ∀ c ∈ C, ∀ r ∈ R, ¬ G.Adj c r := fun c hc r hr hcr =>
        (Finset.mem_sdiff.mp hr).2 (hclosed c hc r (hRB1 hr) hcr)
      have hcross_B0 : crossSum G B0 B1 = crossSum G B0 C + crossSum G B0 R := by
        rw [← hCRu, crossSum_union_right G hCR]
      have hedge_split : edgeCount G B1 = edgeCount G C + edgeCount G R := by
        rw [← hCRu, edgeCount_union G hCR, (crossSum_eq_zero_iff G C R).mpr hnoCross, add_zero]
      have hcard_split : C.card + R.card = n := by
        rw [← hn, ← hCRu, Finset.card_union_of_disjoint hCR]
      have hR_le_n : R.card ≤ n := by omega
      obtain ⟨r0, rk2, rt3, rsl, rsc, J0, J1, J2, hRsum, hrsl_lo, hrsl_hi, heR,
        hJ0R, hJ0c, hJ0e, hJ1R, hJ1c, hJ1e, hJ2R, hJ2c, hJ2e, hW1R, hW2R, hW3R⟩ :=
        ih R.card hRc R (hAB1.mono_right hRB1) (hB01.mono_right hRB1)
          (fun a1 h1 a2 h2 a3 h3 a4 h4 => hP4 a1 (hRB1 h1) a2 (hRB1 h2) a3 (hRB1 h3) a4 (hRB1 h4))
          (fun z hz => huniqA z (hRB1 hz))
          (fun z1 h1 z2 h2 => hsameA z1 (hRB1 h1) z2 (hRB1 h2)) rfl
      have hW3R_lift : (B0.card = 2 ∧ ∃ bstar : V, bstar ∉ B0 ∧ bstar ∉ B1 ∧ ∀ u ∈ B0, G.Adj u bstar) →
          crossSum G B0 R ≤ 2 * (r0 + rk2 + rt3 + rsl) := fun ⟨h2, bs, hbs0, hbs1, hba⟩ =>
        hW3R ⟨h2, bs, hbs0, fun h => hbs1 (hRB1 h), hba⟩
      rcases hCtype with ⟨hC1, hCe0⟩ | ⟨hC2, hCe1⟩ | ⟨hC3, hCe3⟩ | ⟨u, huC, hs_ge2, hu_adj, hindL, hCeL⟩
      ·
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hC1
        have huB1 : u ∈ B1 := hCB1 (Finset.mem_singleton_self u)
        have huR : u ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u)
        have huJ0 : u ∉ J0 := fun h => huR (hJ0R h)
        have huJ1 : u ∉ J1 := fun h => huR (hJ1R h)
        have huJ2 : u ∉ J2 := fun h => huR (hJ2R h)
        have hu_noR : ∀ T ⊆ R, (G.neighborFinset u ∩ T).card = 0 := by
          intro T hTR; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (Finset.mem_singleton_self u) z (hTR hz'.2)
            ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        have hCcross : crossSum G B0 {u} ≤ B0.card := by
          have := crossSum_le_mul G B0 {u}; simp at this; exact this
        refine ⟨r0 + 1, rk2, rt3, rsl, rsc, insert u J0, insert u J1, insert u J2,
          by simp at hcard_split; linarith only [hRsum, hcard_split],
          hrsl_lo, hrsl_hi.trans (Nat.mul_le_mul_right rsc hR_le_n),
          by linarith only [hedge_split, hCe0, heR],
          Finset.insert_subset huB1 (hJ0R.trans hRB1), by rw [Finset.card_insert_of_notMem huJ0, hJ0c]; ring,
          by rw [edgeCount_insert G huJ0, hJ0e, hu_noR J0 hJ0R],
          Finset.insert_subset huB1 (hJ1R.trans hRB1), by rw [Finset.card_insert_of_notMem huJ1, hJ1c]; ring,
          by rw [edgeCount_insert G huJ1, hu_noR J1 hJ1R]; linarith only [hJ1e],
          Finset.insert_subset huB1 (hJ2R.trans hRB1), by rw [Finset.card_insert_of_notMem huJ2, hJ2c]; ring,
          by rw [edgeCount_insert G huJ2, hu_noR J2 hJ2R]; linarith only [hJ2e],
          by simp at hcard_split; rw [← hcard_split, mul_add, mul_one]; linarith only [hcross_B0, hCcross, hW1R],
          fun hk3 => by have h2 := hW2R hk3; linarith only [hcross_B0, hCcross, h2, hk3.1],
          fun hb2 => by have h2 := hW3R_lift hb2; linarith only [hcross_B0, hCcross, h2, hb2.1]⟩
      ·
        obtain ⟨u, w, huw_ne, rfl⟩ := Finset.card_eq_two.mp hC2
        have hCcard2 : ({u, w} : Finset V).card = 2 := Finset.card_pair huw_ne
        have hcliqC : IsCliqueOn G {u, w} := clique_of_two_mul_edgeCount_eq G (by rw [hCcard2, hCe1])
        have huw : G.Adj u w := hcliqC u (by simp) w (by simp) huw_ne
        have huB1 : u ∈ B1 := hCB1 (by simp)
        have hwB1 : w ∈ B1 := hCB1 (by simp)
        obtain ⟨a, haA, hua⟩ := huniqA u huB1
        obtain ⟨a', ha'A, hwa'⟩ := huniqA w hwB1
        have ha_eq : a = a' := hsameA u huB1 w hwB1 huw a haA a' ha'A hua hwa'
        subst ha_eq
        have hcomC : ∃ a0 ∈ A, ∀ z ∈ ({u, w} : Finset V), G.Adj z a0 :=
          ⟨a, haA, fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hua; exact hwa'⟩
        have hdisj_sub : ∀ T ⊆ R, Disjoint ({u, w} : Finset V) T := fun T hTR => hCR.mono_right hTR
        have hu_not_J0 : u ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0R) (by simp)
        have hu_noR : (G.neighborFinset u ∩ J0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (by simp) z (hJ0R hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        have hCcross_W1 : crossSum G B0 {u, w} ≤ 2 * B0.card := by
          have := crossSum_le_mul G B0 {u, w}; rw [hCcard2] at this; omega
        have hCcross_W2 : (B0.card = 3 ∧ IsCliqueOn G B0) → crossSum G B0 {u, w} ≤ 3 := fun ⟨h3, hk⟩ => by
          have := k3_comp_cross_le hfree hAB0 (hAB1.mono_right hCB1) (hB01.mono_right hCB1) hcomC h3 hk
          rw [hCcard2] at this; omega
        have hCcross_W3 : (B0.card = 2 ∧ ∃ bstar : V, bstar ∉ B0 ∧ bstar ∉ B1 ∧ ∀ x ∈ B0, G.Adj x bstar) →
            crossSum G B0 {u, w} ≤ 2 := fun ⟨h2, _, hbs0, hbs1, hba⟩ =>
          b1_k2_w3_bound hfree hB01 huw_ne hCB1 huw h2 hbs0 hbs1 hba
        refine ⟨r0, rk2 + 1, rt3, rsl, rsc, insert u J0, {u, w} ∪ J0, {u, w} ∪ J1,
          by rw [hCcard2] at hcard_split; linarith only [hRsum, hcard_split],
          hrsl_lo, hrsl_hi.trans (Nat.mul_le_mul_right rsc hR_le_n),
          by linarith only [hedge_split, hCe1, heR],
          Finset.insert_subset huB1 (hJ0R.trans hRB1), by rw [Finset.card_insert_of_notMem hu_not_J0, hJ0c]; ring,
          by rw [edgeCount_insert G hu_not_J0, hJ0e, hu_noR],
          Finset.union_subset hCB1 (hJ0R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_sub J0 hJ0R), hCcard2, hJ0c]; exact card_add2_min1 r0 rk2 rt3 rsl,
          by rw [edgeCount_union G (hdisj_sub J0 hJ0R), hCe1, hJ0e,
              (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb => hnoCross a ha b (hJ0R hb)],
          Finset.union_subset hCB1 (hJ1R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_sub J1 hJ1R), hCcard2, hJ1c]; exact card_add2_min1_min2 r0 rk2 rt3 rsl,
          by rw [edgeCount_union G (hdisj_sub J1 hJ1R), hCe1,
              (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb => hnoCross a ha b (hJ1R hb)]; linarith only [hJ1e],
          by rw [hCcard2] at hcard_split; rw [← hcard_split, mul_add]; linarith only [hcross_B0, hCcross_W1, hW1R],
          fun hk3 => by have h1 := hCcross_W2 hk3; have h2 := hW2R hk3; linarith only [hcross_B0, h1, h2],
          fun hb2 => by have h1 := hCcross_W3 hb2; have h2 := hW3R_lift hb2; linarith only [hcross_B0, h1, h2]⟩
      ·
        obtain ⟨u, x, y, hux_ne, huy_ne, hxy_ne, rfl⟩ := Finset.card_eq_three.mp hC3
        have hCcard3 : ({u, x, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hux_ne, huy_ne]), Finset.card_pair hxy_ne]
        have hcliqC : IsCliqueOn G {u, x, y} := clique_of_two_mul_edgeCount_eq G (by rw [hCcard3, hCe3])
        have hux : G.Adj u x := hcliqC u (by simp) x (by simp) hux_ne
        have huy : G.Adj u y := hcliqC u (by simp) y (by simp) huy_ne
        have hxy : G.Adj x y := hcliqC x (by simp) y (by simp) hxy_ne
        have huB1 : u ∈ B1 := hCB1 (by simp)
        have hxB1 : x ∈ B1 := hCB1 (by simp)
        have hyB1 : y ∈ B1 := hCB1 (by simp)
        obtain ⟨a, haA, hua⟩ := huniqA u huB1
        obtain ⟨ax, haxA, hxax⟩ := huniqA x hxB1
        obtain ⟨ay, hayA, hyay⟩ := huniqA y hyB1
        have hax_eq : a = ax := hsameA u huB1 x hxB1 hux a haA ax haxA hua hxax
        have hay_eq : a = ay := hsameA u huB1 y hyB1 huy a haA ay hayA hua hyay
        subst hax_eq; subst hay_eq
        have ha_notC : a ∉ ({u, x, y} : Finset V) := fun h => Finset.disjoint_left.mp hAB1 haA (hCB1 h)
        have hQ4c : (insert a ({u, x, y} : Finset V)).card = 4 := by
          rw [Finset.card_insert_of_notMem ha_notC, hCcard3]
        have hQ4 : IsCliqueOn G (insert a ({u, x, y} : Finset V)) := by
          intro p hp q hq hpq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hpq rfl) | exact hua | exact hua.symm | exact hxax | exact hxax.symm |
              exact hyay | exact hyay.symm | exact hux | exact hux.symm | exact huy | exact huy.symm |
              exact hxy | exact hxy.symm
        have hCcross_le_B0 : crossSum G B0 {u, x, y} ≤ B0.card := by
          unfold crossSum
          calc ∑ v ∈ B0, (G.neighborFinset v ∩ {u, x, y}).card
              ≤ ∑ v ∈ B0, (G.neighborFinset v ∩ insert a {u, x, y}).card :=
                Finset.sum_le_sum fun v _ => Finset.card_le_card (inter_mono_right (Finset.subset_insert a _))
            _ ≤ ∑ _v ∈ B0, 1 := Finset.sum_le_sum fun v hv => by
                refine k4_ext_le_one hfree hQ4c hQ4 ?_
                intro hm
                rcases Finset.mem_insert.mp hm with rfl | hC
                · exact Finset.disjoint_right.mp hAB0 hv haA
                · exact Finset.disjoint_left.mp hB01 hv (hCB1 hC)
            _ = B0.card := by simp
        have hdisj_sub : ∀ T ⊆ R, Disjoint ({u, x, y} : Finset V) T := fun T hTR => hCR.mono_right hTR
        have hdisj_ux : ∀ T ⊆ R, Disjoint ({u, x} : Finset V) T := fun T hTR =>
          (hdisj_sub T hTR).mono_left (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp)
        have hux_sub : ({u, x} : Finset V) ⊆ B1 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have he_ux : edgeCount G {u, x} = 1 := by
          have h2 := two_mul_edgeCount_of_clique G (S := {u, x}) (by
            intro p hp q hq hpq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
              first | exact False.elim (hpq rfl) | exact hux | exact hux.symm)
          rw [Finset.card_pair hux_ne] at h2; omega
        have hu_not_J0 : u ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0R) (by simp)
        have hu_noR : (G.neighborFinset u ∩ J0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (by simp) z (hJ0R hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        refine ⟨r0, rk2, rt3 + 1, rsl, rsc, insert u J0, {u, x} ∪ J0, {u, x} ∪ J1,
          by rw [hCcard3] at hcard_split; linarith only [hRsum, hcard_split],
          hrsl_lo, hrsl_hi.trans (Nat.mul_le_mul_right rsc hR_le_n),
          by linarith only [hedge_split, hCe3, heR],
          Finset.insert_subset huB1 (hJ0R.trans hRB1), by rw [Finset.card_insert_of_notMem hu_not_J0, hJ0c]; ring,
          by rw [edgeCount_insert G hu_not_J0, hJ0e, hu_noR],
          Finset.union_subset hux_sub (hJ0R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_ux J0 hJ0R), Finset.card_pair hux_ne, hJ0c]; exact card_add2_t3_min1 r0 rk2 rt3 rsl,
          by rw [edgeCount_union G (hdisj_ux J0 hJ0R), he_ux, hJ0e,
              (crossSum_eq_zero_iff G _ _).mpr fun p hp q hq => hnoCross p (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
                rcases hp with rfl | rfl <;> simp) q (hJ0R hq)],
          Finset.union_subset hux_sub (hJ1R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_ux J1 hJ1R), Finset.card_pair hux_ne, hJ1c]; exact card_add2_t3_min2 r0 rk2 rt3 rsl,
          by rw [edgeCount_union G (hdisj_ux J1 hJ1R), he_ux,
              (crossSum_eq_zero_iff G _ _).mpr fun p hp q hq => hnoCross p (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
                rcases hp with rfl | rfl <;> simp) q (hJ1R hq)]; linarith only [hJ1e],
          by rw [hCcard3] at hcard_split; rw [← hcard_split, mul_add, mul_add, mul_one]; linarith only [hcross_B0, hCcross_le_B0, hW1R],
          fun hk3 => by have h2 := hW2R hk3; linarith only [hcross_B0, hCcross_le_B0, h2, hk3.1],
          fun hb2 => by have h2 := hW3R_lift hb2; linarith only [hcross_B0, hCcross_le_B0, h2, hb2.1]⟩
      ·
        let L := C.erase u
        change 2 ≤ L.card at hs_ge2
        change edgeCount G C = L.card at hCeL
        have hLS : L ⊆ B1 := (Finset.erase_subset u C).trans hCB1
        have huB1 : u ∈ B1 := hCB1 huC
        have hCeq : insert u L = C := Finset.insert_erase huC
        have huL : u ∉ L := Finset.notMem_erase u C
        have hCcard_L : C.card = L.card + 1 := by rw [← hCeq, Finset.card_insert_of_notMem huL]
        obtain ⟨a, haA, hua⟩ := huniqA u huB1
        have hcomC : ∃ a0 ∈ A, ∀ z ∈ C, G.Adj z a0 := by
          refine ⟨a, haA, fun z hz => ?_⟩
          by_cases hzu : z = u
          · subst z; exact hua
          · have hzL : z ∈ L := Finset.mem_erase.mpr ⟨hzu, hz⟩
            obtain ⟨az, hazA, hzaz⟩ := huniqA z (hLS hzL)
            have heq := hsameA u huB1 z (hLS hzL) (hu_adj z hzL) a haA az hazA hua hzaz
            rwa [heq]
        have hdisj_L : ∀ T ⊆ R, Disjoint L T := fun T hTR =>
          (hCR.mono_left (Finset.erase_subset u C)).mono_right hTR
        have heL0 : edgeCount G L = 0 := (edgeCount_eq_zero_iff G L).mpr hindL
        have hL_cross0 : ∀ T ⊆ R, crossSum G L T = 0 := fun T hTR =>
          (crossSum_eq_zero_iff G L T).mpr fun p hp q hq => hnoCross p (Finset.mem_of_mem_erase hp) q (hTR hq)
        have hCcross_W1 : crossSum G B0 C ≤ B0.card * C.card := crossSum_le_mul G B0 C
        have hCcross_W2 : (B0.card = 3 ∧ IsCliqueOn G B0) → crossSum G B0 C ≤ L.card + 1 := fun ⟨h3, hk⟩ => by
          have := k3_comp_cross_le hfree hAB0 (hAB1.mono_right hCB1) (hB01.mono_right hCB1) hcomC h3 hk
          rw [hCcard_L] at this; omega
        have hCcross_W3 : (B0.card = 2 ∧ ∃ bstar : V, bstar ∉ B0 ∧ bstar ∉ B1 ∧ ∀ x ∈ B0, G.Adj x bstar) →
            crossSum G B0 C ≤ 2 * L.card := fun ⟨h2, _, hbs0, hbs1, hba⟩ =>
          b1_star_w3_bound hfree hB01 hCB1 huC hs_ge2 hu_adj h2 hbs0 hbs1 hba
        refine ⟨r0, rk2, rt3, rsl + L.card, rsc + 1, L ∪ J0, L ∪ J1, L ∪ J2,
          by linarith only [hRsum, hcard_split, hCcard_L],
          by linarith only [hrsl_lo, hs_ge2],
          by
            have hL_le : L.card ≤ n := by linarith only [hcard_split, hCcard_L]
            have h1 : rsl ≤ n * rsc := hrsl_hi.trans (Nat.mul_le_mul_right rsc hR_le_n)
            have h2 : n * (rsc + 1) = n * rsc + n := Nat.mul_succ n rsc
            linarith only [h1, h2, hL_le],
          by linarith only [hedge_split, hCeL, heR],
          Finset.union_subset hLS (hJ0R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_L J0 hJ0R), hJ0c]; ring,
          by rw [edgeCount_union G (hdisj_L J0 hJ0R), heL0, hJ0e, hL_cross0 J0 hJ0R],
          Finset.union_subset hLS (hJ1R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_L J1 hJ1R), hJ1c]; ring,
          by rw [edgeCount_union G (hdisj_L J1 hJ1R), heL0, hL_cross0 J1 hJ1R]; linarith only [hJ1e],
          Finset.union_subset hLS (hJ2R.trans hRB1),
          by rw [Finset.card_union_of_disjoint (hdisj_L J2 hJ2R), hJ2c]; ring,
          by rw [edgeCount_union G (hdisj_L J2 hJ2R), heL0, hL_cross0 J2 hJ2R]; linarith only [hJ2e],
          by rw [← hcard_split, mul_add]; linarith only [hcross_B0, hCcross_W1, hW1R],
          fun hk3 => by have h1 := hCcross_W2 hk3; have h2 := hW2R hk3; linarith only [hcross_B0, h1, h2],
          fun hb2 => by have h1 := hCcross_W3 hb2; have h2 := hW3R_lift hb2; linarith only [hcross_B0, h1, h2]⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma disjoint_group_edge_bound {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A0 B2s T : Finset V} (hTB2s : T ⊆ B2s)
    (hdeg2 : ∀ b ∈ T, 2 ≤ (G.neighborFinset b ∩ A0).card)
    {J : Finset ι} (grp : ι → Finset V)
    (hne : ∀ j ∈ J, (grp j).Nonempty)
    (hdisj : (J : Set ι).PairwiseDisjoint grp)
    (hcov : J.biUnion grp = T)
    (hpair_disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ b1 ∈ grp i, ∀ b2 ∈ grp j,
      Disjoint (G.neighborFinset b1 ∩ A0) (G.neighborFinset b2 ∩ A0))
    {M : ℕ} (hM : ∀ j ∈ J, (grp j).card ≤ M) :
    2 * J.card ≤ A0.card ∧
      crossSum G B2s A0 + T.card * A0.card + 2 * J.card * M ≤
        B2s.card * A0.card + M * A0.card + 2 * T.card := by
  classical
  by_cases hJemp : J = ∅
  · subst hJemp
    have hTe : T = ∅ := by rw [← hcov]; simp
    subst hTe
    have hle : crossSum G B2s A0 ≤ B2s.card * A0.card := crossSum_le_mul G B2s A0
    simp only [Finset.card_empty, mul_zero, zero_mul, add_zero]
    omega
  · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hJemp
    obtain ⟨v0, _⟩ := hne j0 hj0
    let rep : ι → V := fun j =>
      if hj : j ∈ J then
        ((grp j).exists_max_image (fun x => (G.neighborFinset x ∩ A0).card) (hne j hj)).choose
      else v0
    have hrep : ∀ j ∈ J, rep j ∈ grp j ∧
        ∀ b' ∈ grp j, (G.neighborFinset b' ∩ A0).card ≤ (G.neighborFinset (rep j) ∩ A0).card := fun j hj => by
      have hspec := ((grp j).exists_max_image (fun x => (G.neighborFinset x ∩ A0).card) (hne j hj)).choose_spec
      have heq : rep j = ((grp j).exists_max_image (fun x => (G.neighborFinset x ∩ A0).card) (hne j hj)).choose :=
        dif_pos hj
      exact heq.symm ▸ hspec
    let d_rep : ι → ℕ := fun j => (G.neighborFinset (rep j) ∩ A0).card
    have hd_ge2 : ∀ j ∈ J, 2 ≤ d_rep j := fun j hj =>
      hdeg2 (rep j) (hcov ▸ Finset.mem_biUnion.mpr ⟨j, hj, (hrep j hj).1⟩)
    have hdisj_nbr : (J : Set ι).PairwiseDisjoint (fun j => G.neighborFinset (rep j) ∩ A0) := by
      intro i hi j hj hij
      exact hpair_disj i hi j hj hij (rep i) (hrep i hi).1 (rep j) (hrep j hj).1
    have hsum_d_le : ∑ j ∈ J, d_rep j ≤ A0.card := by
      have hsub : J.biUnion (fun j => G.neighborFinset (rep j) ∩ A0) ⊆ A0 := by
        intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨j, _, hja⟩
        exact (Finset.mem_inter.mp hja).2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj_nbr] at h1
      exact h1
    have h2k : 2 * J.card ≤ A0.card := by
      have h2 : 2 * J.card ≤ ∑ j ∈ J, d_rep j := by
        calc 2 * J.card = ∑ _j ∈ J, 2 := by simp [mul_comm]
          _ ≤ ∑ j ∈ J, d_rep j := Finset.sum_le_sum hd_ge2
      omega
    have hTcard : T.card = ∑ j ∈ J, (grp j).card := by
      rw [← hcov, Finset.card_biUnion hdisj]
    have hTcross : crossSum G T A0 = ∑ j ∈ J, crossSum G (grp j) A0 := by
      unfold crossSum
      rw [← hcov, Finset.sum_biUnion hdisj]
    have hstep : ∀ j ∈ J, crossSum G (grp j) A0 + 2 * M ≤ M * d_rep j + 2 * (grp j).card := by
      intro j hj
      have h1 : crossSum G (grp j) A0 ≤ (grp j).card * d_rep j := by
        unfold crossSum
        calc ∑ b ∈ grp j, (G.neighborFinset b ∩ A0).card
            ≤ ∑ _b ∈ grp j, d_rep j := Finset.sum_le_sum fun b hb => (hrep j hj).2 b hb
          _ = (grp j).card * d_rep j := by simp
      have h2 : (grp j).card ≤ M := hM j hj
      have h3 : 2 ≤ d_rep j := hd_ge2 j hj
      have h4 : (grp j).card * d_rep j + 2 * M ≤ M * d_rep j + 2 * (grp j).card := by
        zify; nlinarith
      omega
    have hTbound : crossSum G T A0 + 2 * J.card * M ≤ M * A0.card + 2 * T.card := by
      have hsum := Finset.sum_le_sum hstep
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      rw [← hTcross, ← hTcard] at hsum
      have hMA0 : M * ∑ j ∈ J, d_rep j ≤ M * A0.card := Nat.mul_le_mul_left M hsum_d_le
      have hcomm : J.card * (2 * M) = 2 * J.card * M := by ring
      omega
    have hsplit : crossSum G B2s A0 = crossSum G T A0 + crossSum G (B2s \ T) A0 := by
      have h := crossSum_union_left G (A := T) (B := B2s \ T) (C := A0) Finset.disjoint_sdiff
      rwa [Finset.union_sdiff_of_subset hTB2s] at h
    have hrest : crossSum G (B2s \ T) A0 ≤ (B2s.card - T.card) * A0.card := by
      have h := crossSum_le_mul G (B2s \ T) A0
      rwa [Finset.card_sdiff_of_subset hTB2s] at h
    have hTle : T.card ≤ B2s.card := Finset.card_le_card hTB2s
    have hmul : (B2s.card - T.card) * A0.card + T.card * A0.card = B2s.card * A0.card := by
      zify [hTle]; ring
    exact ⟨h2k, by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma quad_abdc {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {a, b, d, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma quad_cabd {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {c, a, b, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma quad_dabc {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {d, a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma quad_bacd {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, a, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma quad_acbd {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {a, c, b, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma quad_badc {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, a, d, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end Erdos556C5

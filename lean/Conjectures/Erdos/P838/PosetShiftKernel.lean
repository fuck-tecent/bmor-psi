import Conjectures.Erdos.P838.PosetTransport
import Conjectures.Erdos.P838.PosetCoupling

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset.DenseTest

variable {α : Type*} {s : Finset α} {π u v : α → ℝ} {m : ℕ}
variable (D : DenseTest s π u v m)

abbrev SlotGroup := ℕ × ℕ

def slotGroup (s : Finset α) (π u v : α → ℝ) (m : ℕ) (C : Finset α) (i : α) : SlotGroup :=
  (shiftRank C m (midrank s π u) (midrank s π v) i, endingRank s (reversal u v) i)

def groups (H : ℕ) : Finset SlotGroup := Finset.Icc 1 H ×ˢ Finset.Icc 1 H

theorem slotGroup_mem {H : ℕ}
    (hLabel : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H)
    (hRev : ∀ C ∈ chains s (reversal u v), C.card ≤ H)
    {C : Finset α} (hC : C ∈ chains s (labelOrder s π u v m)) {i : α} (hi : i ∈ C) :
    slotGroup s π u v m C i ∈ groups H := by
  have his := (mem_chains.mp hC).1 hi
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨shiftRank_pos i, (shiftRank_le_card hi).trans (hLabel C hC)⟩,
    Finset.mem_Icc.mpr ⟨endingRank_pos i, endingRank_le_height (reversal_strict u v) hRev his⟩⟩

def groupMass (g : SlotGroup) (i : α) : ℝ :=
  ∑ C ∈ chains s (labelOrder s π u v m), if i ∈ C ∧ slotGroup s π u v m C i = g then D.labelChain C * D.labelWeight i else 0

theorem groupMass_nonneg (g : SlotGroup) {i : α} (hi : i ∈ s) : 0 ≤ D.groupMass g i := by
  refine Finset.sum_nonneg fun C hc => ?_
  split_ifs
  · exact mul_nonneg (D.labelLaw.nonneg _ hc) (D.labelLaw.feasible.pos _ hi).le
  · exact le_rfl

theorem groupMass_le (g : SlotGroup) {i : α} (hi : i ∈ s) : D.groupMass g i ≤ π i := by
  rw [D.labelLaw.marginal_eq i hi]
  unfold groupMass marginal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun C hc => ?_
  by_cases h : i ∈ C <;> by_cases hg : slotGroup s π u v m C i = g
  all_goals simp [h, hg, mul_comm] <;> exact mul_nonneg (D.labelLaw.feasible.pos _ hi).le (D.labelLaw.nonneg _ hc)

theorem sum_groupMass {H : ℕ} (hLabel : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H)
    (hRev : ∀ C ∈ chains s (reversal u v), C.card ≤ H) {i : α} (hi : i ∈ s) :
    ∑ g ∈ groups H, D.groupMass g i = π i := by
  rw [D.labelLaw.marginal_eq i hi]
  unfold groupMass marginal
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  by_cases h : i ∈ C
  · have he := slotGroup_mem hLabel hRev hC h
    simp only [h, true_and, ite_true, Finset.sum_ite_eq, ite_eq_left he, mul_comm]
  · simp [h]

def groupSupport (g : SlotGroup) : Finset α := s.filter (fun i => 0 < D.groupMass g i)

theorem groupSupport_subset (g : SlotGroup) : D.groupSupport g ⊆ s := Finset.filter_subset _ _

theorem groupSupport_rank {g : SlotGroup} {i : α} (hi : i ∈ D.groupSupport g) :
    endingRank s (reversal u v) i = g.2 := by
  by_contra hn
  have hp := (Finset.mem_filter.mp hi).2
  have he : D.groupMass g i = 0 := by
    unfold groupMass
    apply Finset.sum_eq_zero
    intro C hC
    exact ite_eq_right (fun h => hn (congrArg Prod.snd h.2))
  rw [he] at hp
  exact (lt_irrefl 0) hp

theorem groupSupport_agree (hu : Set.InjOn u (s : Set α)) (hv : Set.InjOn v (s : Set α)) (g : SlotGroup)
    {i j : α} (hi : i ∈ D.groupSupport g) (hj : j ∈ D.groupSupport g) : u i < u j ↔ v i < v j := by
  have hi' := D.groupSupport_subset g hi
  have hj' := D.groupSupport_subset g hj
  have h := (D.groupSupport_rank hi).trans (D.groupSupport_rank hj).symm
  refine ⟨fun hlt => same_track_increasing hv hi' hj' hlt h, fun hlt => lt_of_not_ge ?_⟩
  intro hge
  rcases hge.eq_or_lt with he | hlt'
  · exact hlt.ne (congrArg v (hu hj' hi' he)).symm
  · exact lt_asymm hlt (same_track_increasing hv hj' hi' hlt' h.symm)

def shiftAmount (M R k : ℕ) : ℝ := (R : ℝ)^k / M

def retain (_D : DenseTest s π u v m) (R : ℕ) (d : ℝ) (i j : α) : Prop :=
  cellAt s π u v m i = cellAt s π u v m j ∧
  midrank s π u j - midrank s π u i ≤ (R : ℝ) * d / 4 ∧
  midrank s π v j - midrank s π v i ≤ (R : ℝ) * d / 4

def retainedMass (g : SlotGroup) (M R : ℕ) (i j : α) : ℝ :=
  let T := D.groupSupport g
  let d := shiftAmount M R g.1
  if i ∈ T ∧ j ∈ T ∧ D.retain R d i j then transport T (D.groupMass g) u d i j else 0

theorem retainedMass_nonneg (g : SlotGroup) (M R : ℕ) (i j : α) : 0 ≤ D.retainedMass g M R i j := by
  unfold retainedMass
  dsimp only
  split_ifs
  · exact transport_nonneg i j
  · exact le_rfl

theorem retainedMass_pos_props {g : SlotGroup} {M R : ℕ} {i j : α} (h : 0 < D.retainedMass g M R i j) :
    i ∈ D.groupSupport g ∧ j ∈ D.groupSupport g ∧ D.retain R (shiftAmount M R g.1) i j ∧
      0 < transport (D.groupSupport g) (D.groupMass g) u (shiftAmount M R g.1) i j := by
  unfold retainedMass at h
  dsimp only at h
  split_ifs at h with he
  · exact ⟨he.1, he.2.1, he.2.2, h⟩
  · exact (lt_irrefl 0 h).elim

theorem retainedMass_row_le (hu : Set.InjOn u (s : Set α)) (g : SlotGroup) (M R : ℕ) {i : α} (hi : i ∈ s) :
    ∑ j ∈ s, D.retainedMass g M R i j ≤ D.groupMass g i := by
  let T := D.groupSupport g
  have hT := D.groupSupport_subset g
  by_cases hit : i ∈ T
  · have he : (∑ j ∈ T, D.retainedMass g M R i j) = ∑ j ∈ s, D.retainedMass g M R i j := by
      refine Finset.sum_subset hT fun j hj hn => ?_
      unfold retainedMass
      exact ite_eq_right (fun h => hn h.2.1)
    rw [← he]
    refine (Finset.sum_le_sum fun j hj => ?_).trans (transport_row_le (d := shiftAmount M R g.1)
      (fun k hk => D.groupMass_nonneg g (hT hk)) (hu.mono hT) hit)
    unfold retainedMass
    dsimp only
    split_ifs
    · exact le_rfl
    · exact transport_nonneg i j
  · have he : ∑ j ∈ s, D.retainedMass g M R i j = 0 := by
      exact Finset.sum_eq_zero (fun j _ => ite_eq_right (fun h => hit h.1))
    rw [he]
    exact D.groupMass_nonneg g hi

theorem retainedMass_col_le (hu : Set.InjOn u (s : Set α)) (g : SlotGroup) (M R : ℕ) {j : α} (hj : j ∈ s) :
    ∑ i ∈ s, D.retainedMass g M R i j ≤ D.groupMass g j := by
  let T := D.groupSupport g
  have hT := D.groupSupport_subset g
  by_cases hjt : j ∈ T
  · have he : (∑ i ∈ T, D.retainedMass g M R i j) = ∑ i ∈ s, D.retainedMass g M R i j := by
      refine Finset.sum_subset hT fun i hi hn => ?_
      unfold retainedMass
      exact ite_eq_right (fun h => hn h.1)
    rw [← he]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (transport_col_le (d := shiftAmount M R g.1)
      (fun k hk => D.groupMass_nonneg g (hT hk)) (hu.mono hT) hjt)
    unfold retainedMass
    dsimp only
    split_ifs
    · exact le_rfl
    · exact transport_nonneg i j
  · have he : ∑ i ∈ s, D.retainedMass g M R i j = 0 := by
      exact Finset.sum_eq_zero (fun i _ => ite_eq_right (fun h => hjt h.2.1))
    rw [he]
    exact D.groupMass_nonneg g hj

theorem retainedMass_move_ge (hπ : IsLaw s π) (hu : Set.InjOn u (s : Set α))
    (hv : Set.InjOn v (s : Set α)) {δ : ℝ} (hδ : ∀ i ∈ s, π i ≤ δ)
    {g : SlotGroup} {M R : ℕ} {i j : α} (hp : 0 < D.retainedMass g M R i j) :
    shiftAmount M R g.1 - δ ≤ midrank s π u j - midrank s π u i ∧
    shiftAmount M R g.1 - δ ≤ midrank s π v j - midrank s π v i := by
  obtain ⟨hi, hj, hkeep, hpos⟩ := D.retainedMass_pos_props hp
  have hT := D.groupSupport_subset g
  have h₀ (k : α) (hk : k ∈ D.groupSupport g) := D.groupMass_nonneg g (hT hk)
  have h₁ (k : α) (hk : k ∈ D.groupSupport g) := D.groupMass_le g (hT hk)
  have hd : 0 ≤ shiftAmount M R g.1 := by unfold shiftAmount; positivity
  have h := transport_move_ge hπ hT h₀ h₁ (hu.mono hT) hδ hd hi hj hpos
  rw [transport_eq_of_order (fun _ hi _ hj => D.groupSupport_agree hu hv g hi hj) hi hj] at hpos
  exact ⟨h, transport_move_ge hπ hT h₀ h₁ (hv.mono hT) hδ hd hi hj hpos⟩

theorem group_loss_le (hπ : IsLaw s π) (hu : Set.InjOn u (s : Set α)) (hv : Set.InjOn v (s : Set α))
    (hm : 0 < m) {M R : ℕ} (hM : 0 < M) (hR : 0 < R) (g : SlotGroup) :
    (∑ i ∈ s, D.groupMass g i) - (∑ i ∈ s, ∑ j ∈ s, D.retainedMass g M R i j) ≤
      (1 + 2 * (m : ℝ)) * shiftAmount M R g.1 + 8 / (R : ℝ) := by
  let T := D.groupSupport g
  let d := shiftAmount M R g.1
  let A := D.groupMass g
  let V := transport T A u d
  let U := midrank s π u
  let W := midrank s π v
  let J := D.retainedMass g M R
  have hT := D.groupSupport_subset g
  have ha (i : α) (hi : i ∈ T) : 0 < A i := (Finset.mem_filter.mp hi).2
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hd : 0 < d := by dsimp [d, shiftAmount]; positivity
  have hmon (w : α → ℝ) (h : ∀ i ∈ T, ∀ j ∈ T, u i < u j ↔ w i < w j) (i : α) (hi : i ∈ T)
      (j : α) (hj : j ∈ T) (huij : u i ≤ u j) : midrank s π w i ≤ midrank s π w j := by
    rcases huij.eq_or_lt with he | hlt
    · rw [hu (hT hi) (hT hj) he]
    · exact (midrank_lt_of_lt hπ (hT hi) (hT hj) ((h i hi j hj).mp hlt)).le
  have hU := hmon u (fun _ _ _ _ => Iff.rfl)
  have hW := hmon v (fun _ hi _ hj => D.groupSupport_agree hu hv g hi hj)
  have hbounds (w : α → ℝ) (i : α) (hi : i ∈ T) : midrank s π w i ∈ Set.Ico (0 : ℝ) 1 :=
    let h := midrank_pos_lt_one hπ w (hT hi)
    ⟨h.1.le, h.2⟩
  have hUfast := transport_fast_move_le (fun i hi => (ha i hi).le) (hu.mono hT) hd.le hU
    (fun i hi => ⟨(hbounds u i hi).1, (hbounds u i hi).2.le⟩) (θ := (R : ℝ) * d / 4) (by positivity)
  have hWfast := transport_fast_move_le (fun i hi => (ha i hi).le) (hu.mono hT) hd.le hW
    (fun i hi => ⟨(hbounds v i hi).1, (hbounds v i hi).2.le⟩) (θ := (R : ℝ) * d / 4) (by positivity)
  have hUbin := transport_bin_change_le (fun i hi => (ha i hi).le) (hu.mono hT) hd.le hU (hbounds u) hm
  have hWbin := transport_bin_change_le (fun i hi => (ha i hi).le) (hu.mono hT) hd.le hW (hbounds v) hm
  have he₁ : (∑ i ∈ T, A i) = ∑ i ∈ s, A i := by
    refine Finset.sum_subset hT fun i hi hn => ?_
    exact le_antisymm (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩)) (D.groupMass_nonneg g hi)
  have he₂ : (∑ i ∈ T, ∑ j ∈ T, J i j) = ∑ i ∈ s, ∑ j ∈ s, J i j := by
    have hj (i : α) : (∑ j ∈ T, J i j) = ∑ j ∈ s, J i j := by
      refine Finset.sum_subset hT fun j hj hn => ?_
      unfold J retainedMass
      exact ite_eq_right (fun h => hn h.2.1)
    rw [Finset.sum_congr rfl (fun i _ => hj i)]
    refine Finset.sum_subset hT fun i hi hn => ?_
    exact Finset.sum_eq_zero (fun j _ => ite_eq_right (fun h => hn h.1))
  have hpoint (i j : α) (hi : i ∈ T) (hj : j ∈ T) :
      V i j - J i j ≤
        (if gridBin m (U i) ≠ gridBin m (U j) then V i j else 0) +
        (if gridBin m (W i) ≠ gridBin m (W j) then V i j else 0) +
        (if (R : ℝ) * d / 4 < U j - U i then V i j else 0) +
        (if (R : ℝ) * d / 4 < W j - W i then V i j else 0) := by
    have hn : 0 ≤ V i j := transport_nonneg i j
    have hdef : J i j = if D.retain R d i j then V i j else 0 := by
      unfold J retainedMass
      dsimp only
      split_ifs <;> tauto
    rw [hdef]
    have hkeep : D.retain R d i j ↔ (gridBin m (U i) = gridBin m (U j) ∧ gridBin m (W i) = gridBin m (W j)) ∧
        U j - U i ≤ (R : ℝ) * d / 4 ∧ W j - W i ≤ (R : ℝ) * d / 4 := by
      exact and_congr_left' (Prod.mk.injEq ..).to_iff
    by_cases h₁ : gridBin m (U i) = gridBin m (U j) <;>
      by_cases h₂ : gridBin m (W i) = gridBin m (W j) <;>
      by_cases h₃ : U j - U i ≤ (R : ℝ) * d / 4 <;>
      by_cases h₄ : W j - W i ≤ (R : ℝ) * d / 4
    all_goals
      simp [hkeep, h₁, h₂, h₃, h₄, not_le.mp, not_lt.mpr] <;> linarith
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpoint i j hi hj
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hall := transport_total ha (hu.mono hT) hd.le
  have hloss : (∑ i ∈ T, A i) - (∑ i ∈ T, ∑ j ∈ T, V i j) ≤ d := by
    change (∑ i ∈ T, A i) - (∑ i ∈ T, ∑ j ∈ T, transport T A u d i j) ≤ d
    rw [hall]
    linarith [le_max_left ((∑ i ∈ T, A i) - d) (0 : ℝ)]
  have hd' : d / ((R : ℝ) * d / 4) = 4 / (R : ℝ) := by field_simp [hR'.ne', hd.ne']
  rw [hd'] at hUfast hWfast
  rw [← he₁, ← he₂]
  change (∑ i ∈ T, A i) - (∑ i ∈ T, ∑ j ∈ T, J i j) ≤ (1 + 2 * (m : ℝ)) * d + 8 / (R : ℝ)
  change (∑ i ∈ T, ∑ j ∈ T, if (R : ℝ) * d / 4 < U j - U i then V i j else 0) ≤ _ at hUfast
  change (∑ i ∈ T, ∑ j ∈ T, if (R : ℝ) * d / 4 < W j - W i then V i j else 0) ≤ _ at hWfast
  change (∑ i ∈ T, ∑ j ∈ T, if gridBin m (U i) ≠ gridBin m (U j) then V i j else 0) ≤ _ at hUbin
  change (∑ i ∈ T, ∑ j ∈ T, if gridBin m (W i) ≠ gridBin m (W j) then V i j else 0) ≤ _ at hWbin
  have hsum' : (∑ i ∈ T, ∑ j ∈ T, V i j) - (∑ i ∈ T, ∑ j ∈ T, J i j) ≤
      ((m : ℝ) * d + (m : ℝ) * d) + 4 / (R : ℝ) + 4 / (R : ℝ) :=
    hsum.trans (add_le_add (add_le_add (add_le_add hUbin hWbin) hUfast) hWfast)
  calc
    _ = ((∑ i ∈ T, A i) - (∑ i ∈ T, ∑ j ∈ T, V i j)) +
        ((∑ i ∈ T, ∑ j ∈ T, V i j) - (∑ i ∈ T, ∑ j ∈ T, J i j)) := by ring
    _ ≤ d + (((m : ℝ) * d + (m : ℝ) * d) + 4 / (R : ℝ) + 4 / (R : ℝ)) := add_le_add hloss hsum'
    _ = _ := by ring

end Erdos838.Poset.DenseTest

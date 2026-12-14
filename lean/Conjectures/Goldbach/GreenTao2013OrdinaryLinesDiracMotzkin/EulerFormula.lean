import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.ArrangementsEuler

namespace Conjectures.Goldbach.GreenTao2013

lemma two_le_card_linePoints {L : Finset RP2} {v : RP2} (hv : v ∈ linesOf L) :
    2 ≤ (linePoints L v).card := by
  classical
  simp only [linesOf, Finset.mem_image, Finset.mem_offDiag] at hv
  rcases hv with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
  have ha' : a ∈ linePoints L (join a b) :=
    Finset.mem_filter.mpr ⟨ha, incident_join_left hab⟩
  have hb' : b ∈ linePoints L (join a b) :=
    Finset.mem_filter.mpr ⟨hb, incident_join_right hab⟩
  have hsub : ({a, b} : Finset RP2) ⊆ linePoints L (join a b) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({a, b} : Finset RP2).card := (Finset.card_pair hab).symm
    _ ≤ (linePoints L (join a b)).card := Finset.card_le_card hsub

lemma mem_image_meet_iff {L : Finset RP2} {h : RP2} (hh : h ∉ L) (v : RP2) :
    v ∈ L.image (fun l => meet l h) ↔ v ∈ linesOf (insert h L) ∧ incident h v := by
  classical
  constructor
  · intro hv
    obtain ⟨l, hlL, rfl⟩ := Finset.mem_image.mp hv
    have hlh : l ≠ h := fun heq => hh (heq ▸ hlL)
    constructor
    · simp only [linesOf, Finset.mem_image, Finset.mem_offDiag]
      exact ⟨(l, h), ⟨Finset.mem_insert_of_mem hlL, Finset.mem_insert_self h L, hlh⟩, rfl⟩
    · exact (incident_comm _ _).mp (incident_meet_right hlh)
  · rintro ⟨hv, hinc⟩
    simp only [linesOf, Finset.mem_image, Finset.mem_offDiag] at hv
    rcases hv with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
    by_cases ha' : a = h
    · subst ha'
      have hbL : b ∈ L := (Finset.mem_insert.mp hb).resolve_left hab.symm
      refine Finset.mem_image.mpr ⟨b, hbL, ?_⟩
      exact join_comm b a
    · have haL : a ∈ L := (Finset.mem_insert.mp ha).resolve_left ha'
      refine Finset.mem_image.mpr ⟨a, haL, ?_⟩
      have hinc_a : incident (join a b) a := (incident_comm _ _).mp (incident_join_left hab)
      have hinc_h : incident (join a b) h := (incident_comm _ _).mp hinc
      exact (meet_unique ha' hinc_a hinc_h).symm

lemma linesOf_insert_eq {L : Finset RP2} {h : RP2} (hh : h ∉ L) :
    linesOf (insert h L) = linesOf L ∪ L.image (fun l => meet l h) := by
  classical
  ext v
  simp only [Finset.mem_union]
  constructor
  · intro hv
    by_cases hinc : incident h v
    · right; exact (mem_image_meet_iff hh v).mpr ⟨hv, hinc⟩
    · left
      simp only [linesOf, Finset.mem_image, Finset.mem_offDiag] at hv ⊢
      rcases hv with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      have ha' : a ≠ h := fun heq => hinc (heq ▸ incident_join_left hab)
      have hb' : b ≠ h := fun heq => hinc (heq ▸ incident_join_right hab)
      exact ⟨(a, b), ⟨(Finset.mem_insert.mp ha).resolve_left ha',
        (Finset.mem_insert.mp hb).resolve_left hb', hab⟩, rfl⟩
  · rintro (hv | hv)
    · simp only [linesOf, Finset.mem_image, Finset.mem_offDiag] at hv ⊢
      rcases hv with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      exact ⟨(a, b), ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, hab⟩, rfl⟩
    · exact ((mem_image_meet_iff hh v).mp hv).1

lemma sum_sub_one_insert {L : Finset RP2} {h : RP2} (hh : h ∉ L) :
    ∑ v ∈ linesOf (insert h L), ((linePoints (insert h L) v).card - 1) =
      (∑ v ∈ linesOf L, ((linePoints L v).card - 1)) + (L.image (fun l => meet l h)).card := by
  classical
  let Vh := L.image (fun l => meet l h)
  rw [linesOf_insert_eq hh]
  have hunion : linesOf L ∪ Vh = (Vh \ linesOf L) ∪ linesOf L := by
    rw [Finset.sdiff_union_self_eq_union, Finset.union_comm]
  rw [hunion, Finset.sum_union Finset.sdiff_disjoint]
  have h1 : ∑ v ∈ Vh \ linesOf L, ((linePoints (insert h L) v).card - 1) = (Vh \ linesOf L).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_in : v ∈ Vh := (Finset.mem_sdiff.mp hv).1
    have hv_not : v ∉ linesOf L := (Finset.mem_sdiff.mp hv).2
    obtain ⟨l, hlL, rfl⟩ := Finset.mem_image.mp hv_in
    have hlh : l ≠ h := fun heq => hh (heq ▸ hlL)
    have hEq : linePoints (insert h L) (meet l h) = {h, l} := by
      ext x
      simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hinc⟩
        rcases hx with rfl | hxL
        · left; rfl
        · right
          by_contra hxl
          apply hv_not
          simp only [linesOf, Finset.mem_image, Finset.mem_offDiag]
          refine ⟨(x, l), ⟨hxL, hlL, hxl⟩, ?_⟩
          have hinc_l : incident l (meet l h) := (incident_comm _ _).mp (incident_meet_left hlh)
          exact (join_unique hxl hinc hinc_l).symm
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, (incident_comm _ _).mp (incident_meet_right hlh)⟩
        · exact ⟨Or.inr hlL, (incident_comm _ _).mp (incident_meet_left hlh)⟩
    rw [hEq, Finset.card_pair hlh.symm]
  have h2 : ∑ v ∈ linesOf L, ((linePoints (insert h L) v).card - 1) =
      (∑ v ∈ linesOf L, ((linePoints L v).card - 1)) + (linesOf L ∩ Vh).card := by
    have hpoint : ∀ v ∈ linesOf L,
        (linePoints (insert h L) v).card - 1 =
          ((linePoints L v).card - 1) + (if v ∈ Vh then 1 else 0) := by
      intro v hv
      have hge2 : 2 ≤ (linePoints L v).card := two_le_card_linePoints hv
      by_cases hvVh : v ∈ Vh
      · have hinc : incident h v := ((mem_image_meet_iff hh v).mp hvVh).2
        have hEq : linePoints (insert h L) v = insert h (linePoints L v) := by
          ext x
          simp only [linePoints, Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hi⟩ => hx.elim (fun he => Or.inl he) (fun hl => Or.inr ⟨hl, hi⟩),
            fun hx => hx.elim (fun he => ⟨Or.inl he, he ▸ hinc⟩) (fun ⟨hl, hi⟩ => ⟨Or.inr hl, hi⟩)⟩
        have hnot : h ∉ linePoints L v := fun hm => hh (Finset.mem_filter.mp hm).1
        rw [hEq, Finset.card_insert_of_notMem hnot, ite_eq_left_iff.mpr (fun hn => absurd hvVh hn)]
        omega
      · have hnot_inc : ¬ incident h v := by
          intro hinc
          apply hvVh
          exact (mem_image_meet_iff hh v).mpr ⟨by rw [linesOf_insert_eq hh]; exact Finset.mem_union_left _ hv, hinc⟩
        have hEq : linePoints (insert h L) v = linePoints L v := by
          ext x
          simp only [linePoints, Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hi⟩ => ⟨hx.resolve_left (fun he => hnot_inc (he ▸ hi)), hi⟩,
            fun ⟨hl, hi⟩ => ⟨Or.inr hl, hi⟩⟩
        rw [hEq, ite_eq_right_iff.mpr (fun hp => absurd hp hvVh), add_zero]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1
  rw [h1, h2]
  have hcard : (Vh \ linesOf L).card + (linesOf L ∩ Vh).card = Vh.card := by
    rw [Finset.inter_comm, add_comm]
    exact Finset.card_inter_add_card_sdiff Vh (linesOf L)
  dsimp only [Vh] at *; omega

theorem chamberCount_eq_euler (L : Finset RP2) (hne : L.Nonempty) :
    chamberCount L = 2 + 2 * ∑ v ∈ linesOf L, ((linePoints L v).card - 1) := by
  induction L using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert h L hh ih =>
    by_cases hL : L.Nonempty
    · rw [chamberCount_insert hh, ih hL, onPlaneChamberCount_eq L h hL hh, sum_sub_one_insert hh]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      subst hL
      have h1 : linesOf (insert h (∅ : Finset RP2)) = ∅ := by
        ext v; simp [linesOf]
      change chamberCount {h} = 2 + 2 * ∑ v ∈ linesOf (insert h ∅), _
      rw [chamberCount_singleton, h1, Finset.sum_empty, mul_zero, add_zero]

lemma sum_meet_card_eq (L : Finset RP2) :
    ∑ h ∈ L, ((L.erase h).image (fun l => meet l h)).card =
      ∑ v ∈ linesOf L, (linePoints L v).card := by
  classical
  have hL : ∀ h ∈ L, ((L.erase h).image (fun l => meet l h)).card =
      ∑ v ∈ linesOf L, if incident h v then 1 else 0 := by
    intro h hh
    have hEq : (L.erase h).image (fun l => meet l h) = (linesOf L).filter (fun v => incident h v) := by
      ext v
      have hnot : h ∉ L.erase h := Finset.notMem_erase h L
      have hins : insert h (L.erase h) = L := Finset.insert_erase hh
      rw [mem_image_meet_iff hnot v, hins, Finset.mem_filter]
    rw [hEq, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have hR : ∀ v ∈ linesOf L, (linePoints L v).card =
      ∑ h ∈ L, if incident h v then 1 else 0 := by
    intro v _
    simp only [linePoints, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]

end Conjectures.Goldbach.GreenTao2013

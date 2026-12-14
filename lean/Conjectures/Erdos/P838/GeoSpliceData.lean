import Conjectures.Erdos.P838.BandSplice

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem StartTest.x_le {cap : Bool} {S : Finset Pt} {v a : Pt} {t : ℝ}
    (h : StartTest cap S v t) (ha : a ∈ S) : x v ≤ x a := by
  by_cases hav : a = v
  · simp [hav]
  · exact (h.2.2 a ha hav).1.le

theorem before_union_after (S : Finset Pt) (v : Pt) : before S v ∪ after S v = S := by
  ext a
  simp only [mem_union, mem_before, mem_after]
  exact ⟨fun h => h.elim And.left And.left,
    fun ha => (le_total (x a) (x v)).elim (fun h => Or.inl ⟨ha, h⟩) (fun h => Or.inr ⟨ha, h⟩)⟩

theorem end_start_union_count {cap : Bool} {P : Finset Pt} {v : Pt} {t : ℝ} (hP : Regular P) :
    (endChains cap P v t).card * (startChains cap P v t).card ≤ (chains cap P).card := by
  rw [← card_product]
  let A := endChains cap P v t ×ˢ startChains cap P v t
  have data (u : Finset Pt × Finset Pt) (hu : u ∈ A) :
      u.1 ⊆ P ∧ u.2 ⊆ P ∧ EndTest cap u.1 v t ∧ StartTest cap u.2 v t := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hu
    exact ⟨mem_powerset.mp (mem_filter.mp h₁).1, mem_powerset.mp (mem_filter.mp h₂).1,
      (mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩
  have recover (u : Finset Pt × Finset Pt) (hu : u ∈ A) :
      before (u.1 ∪ u.2) v = u.1 ∧ after (u.1 ∪ u.2) v = u.2 := by
    obtain ⟨_, _, h₁, h₂⟩ := data u hu
    constructor
    · ext a
      rw [mem_before, mem_union]
      constructor
      · rintro ⟨ha | ha, hx⟩
        · exact ha
        · by_cases hav : a = v
          · exact hav ▸ h₁.1
          · exact ((h₂.2.2 a ha hav).1.not_ge hx).elim
      · exact fun ha => ⟨Or.inl ha, h₁.x_le ha⟩
    · ext a
      rw [mem_after, mem_union]
      constructor
      · rintro ⟨ha | ha, hx⟩
        · by_cases hav : a = v
          · exact hav ▸ h₂.1
          · exact ((h₁.2.2 a ha hav).1.not_ge hx).elim
        · exact ha
      · exact fun ha => ⟨Or.inr ha, h₂.x_le ha⟩
  refine card_le_card_of_injOn (fun u : Finset Pt × Finset Pt => u.1 ∪ u.2) ?_ ?_
  · intro u hu
    obtain ⟨hsub₁, hsub₂, h₁, h₂⟩ := data u hu
    have hsub := union_subset hsub₁ hsub₂
    refine mem_filter.mpr ⟨mem_powerset.mpr hsub, ⟨v, mem_union_left _ h₁.1⟩, ?_⟩
    refine chain_join_at h₁.2.1 h₂.2.1 h₁.1 h₂.1 (fun _ ha => h₁.x_le ha)
      (fun _ ha => h₂.x_le ha) (hP.inj.mono hsub) ?_
    intro a ha b hb hav hvb
    exact lt_of_le_of_ne
      (((h₁.2.2 a ha (ne_of_apply_ne x hav.ne)).2).trans ((h₂.2.2 b hb
        (ne_of_apply_ne x hvb.ne.symm)).2))
      (hP.time_ne cap (hsub₁ ha) (hsub₁ h₁.1) (hsub₂ hb) hav hvb)
  · intro u hu w hw he
    have hbefore := congrArg (before · v) he
    have hafter := congrArg (after · v) he
    rw [(recover u hu).1, (recover w hw).1] at hbefore
    rw [(recover u hu).2, (recover w hw).2] at hafter
    exact Prod.ext hbefore hafter

def Bridge (cap : Bool) (u : Finset Pt × Finset Pt) (ef : Pt × Pt) : Prop :=
  ef.1 ∈ u.1 ∧ ef.2 ∈ u.2 ∧ ∀ a ∈ u.1 ∪ u.2,
    altitude cap (time cap ef.1 ef.2) ef.1 ≤ altitude cap (time cap ef.1 ef.2) a

def selectedBridge (cap : Bool) (u : Finset Pt × Finset Pt) : Pt × Pt :=
  if h : ∃ ef, Bridge cap u ef then h.choose else (0, 0)

theorem selectedBridge_spec {cap : Bool} {u : Finset Pt × Finset Pt}
    (hnL : u.1.Nonempty) (hnR : u.2.Nonempty) (hsep : ∀ a ∈ u.1, ∀ b ∈ u.2, x a < x b) :
    Bridge cap u (selectedBridge cap u) := by
  obtain ⟨e, he, f, hf, h⟩ := exists_support_bridge cap hnL hnR hsep
  have hbr : ∃ ef, Bridge cap u ef := ⟨(e, f), he, hf, h⟩
  simpa only [selectedBridge, dite_eq_left hbr] using hbr.choose_spec

def splice (cap : Bool) (u : Finset Pt × Finset Pt) : Finset Pt :=
  before u.1 (selectedBridge cap u).1 ∪ after u.2 (selectedBridge cap u).2

def lost (cap : Bool) (u : Finset Pt × Finset Pt) : Finset Pt × Finset Pt :=
  (after u.1 (selectedBridge cap u).1, before u.2 (selectedBridge cap u).2)

theorem rootStarts_data {cap : Bool} {S P : Finset Pt} {p : Pt} (h : S ∈ rootStarts cap P p) :
    S ⊆ P ∧ Chain cap S ∧ p ∈ S ∧ ∀ a ∈ S, x p ≤ x a := by
  obtain ⟨hc, hroot⟩ := mem_filter.mp h
  obtain ⟨hsub, _, hchain⟩ := mem_filter.mp hc
  exact ⟨mem_powerset.mp hsub, hchain, hroot⟩

theorem rootEnds_data {cap : Bool} {S P : Finset Pt} {p : Pt} (h : S ∈ rootEnds cap P p) :
    S ⊆ P ∧ Chain cap S ∧ p ∈ S ∧ ∀ a ∈ S, x a ≤ x p := by
  obtain ⟨hc, hroot⟩ := mem_filter.mp h
  obtain ⟨hsub, _, hchain⟩ := mem_filter.mp hc
  exact ⟨mem_powerset.mp hsub, hchain, hroot⟩

theorem roots_selectedBridge {cap : Bool} {L R : Finset Pt} {p q : Pt} {u : Finset Pt × Finset Pt}
    (hsep : ∀ a ∈ L, ∀ b ∈ R, x a < x b) (hu₁ : u.1 ∈ rootStarts cap L p)
    (hu₂ : u.2 ∈ rootEnds cap R q) : Bridge cap u (selectedBridge cap u) := by
  obtain ⟨h₁, _, hp, _⟩ := rootStarts_data hu₁
  obtain ⟨h₂, _, hq, _⟩ := rootEnds_data hu₂
  exact selectedBridge_spec ⟨p, hp⟩ ⟨q, hq⟩ (fun a ha b hb => hsep a (h₁ ha) b (h₂ hb))

theorem splice_data {cap : Bool} {P L R : Finset Pt} {p q : Pt} {u : Finset Pt × Finset Pt}
    (hP : Regular P) (hL : L ⊆ P) (hR : R ⊆ P)
    (hsep : ∀ a ∈ L, ∀ b ∈ R, x a < x b) (hu₁ : u.1 ∈ rootStarts cap L p)
    (hu₂ : u.2 ∈ rootEnds cap R q) :
    splice cap u ⊆ P ∧ Chain cap (splice cap u) ∧ Endpoints (splice cap u) p q := by
  obtain ⟨h₁, hc₁, hp, hpmin⟩ := rootStarts_data hu₁
  obtain ⟨h₂, hc₂, hq, hqmax⟩ := rootEnds_data hu₂
  obtain ⟨he, hf, hsup⟩ := roots_selectedBridge hsep hu₁ hu₂
  have hsep' (a : Pt) (ha : a ∈ u.1) (b : Pt) (hb : b ∈ u.2) : x a < x b :=
    hsep a (h₁ ha) b (h₂ hb)
  have heq := hsep' _ he _ hq
  have hpf := hsep' _ hp _ hf
  refine ⟨?_, bridge_spliced_chain hP (h₁.trans hL) (h₂.trans hR) hc₁ hc₂ he hf hsep' hsup,
    mem_union_left _ (mem_before.mpr ⟨hp, hpmin _ he⟩),
    mem_union_right _ (mem_after.mpr ⟨hq, hqmax _ hf⟩), ?_⟩
  · intro a ha
    rcases mem_union.mp ha with hl | hr
    · exact hL (h₁ (mem_before.mp hl).1)
    · exact hR (h₂ (mem_after.mp hr).1)
  · intro a ha
    rcases mem_union.mp ha with hl | hr
    · exact ⟨hpmin a (mem_before.mp hl).1, ((mem_before.mp hl).2.trans heq.le)⟩
    · exact ⟨hpf.le.trans (mem_after.mp hr).2, hqmax a (mem_after.mp hr).1⟩

theorem bridge_lost_mem {cap : Bool} {P : Finset Pt} {u : Finset Pt × Finset Pt}
    (hP : Regular P) (hL : u.1 ⊆ P) (hR : u.2 ⊆ P) (hcL : Chain cap u.1) (hcR : Chain cap u.2)
    (hsep : ∀ a ∈ u.1, ∀ b ∈ u.2, x a < x b) (hbr : Bridge cap u (selectedBridge cap u)) :
    lost cap u ∈ startChains cap P (selectedBridge cap u).1 (time cap (selectedBridge cap u).1 (selectedBridge cap u).2) ×ˢ
      endChains cap P (selectedBridge cap u).2 (time cap (selectedBridge cap u).1 (selectedBridge cap u).2) := by
  let e := (selectedBridge cap u).1
  let f := (selectedBridge cap u).2
  let t := time cap e f
  have he : e ∈ u.1 := hbr.1
  have hf : f ∈ u.2 := hbr.2.1
  have hef := hsep e he f hf
  have htEq := altitude_eq_chord cap hef
  have hl : after u.1 e ⊆ u.1 := fun _ ha => (mem_after.mp ha).1
  have hr : before u.2 f ⊆ u.2 := fun _ ha => (mem_before.mp ha).1
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hl.trans hL), ?_⟩,
    mem_filter.mpr ⟨mem_powerset.mpr (hr.trans hR), ?_⟩⟩
  · refine ⟨mem_after.mpr ⟨he, le_rfl⟩, chain_subset hl hcL, ?_⟩
    intro a ha hae
    have hlt := lt_of_le_of_ne (mem_after.mp ha).2 (hP.inj.ne (hL he) (hL (hl ha)) hae.symm)
    exact ⟨hlt, (altitude_le_iff hlt).mp (hbr.2.2 a (mem_union_left _ (hl ha)))⟩
  · refine ⟨mem_before.mpr ⟨hf, le_rfl⟩, chain_subset hr hcR, ?_⟩
    intro a ha haf
    have hlt := lt_of_le_of_ne (mem_before.mp ha).2 (hP.inj.ne (hR (hr ha)) (hR hf) haf)
    have hsup := hbr.2.2 a (mem_union_right _ (hr ha))
    change altitude cap t e ≤ altitude cap t a at hsup
    rw [htEq] at hsup
    exact ⟨hlt, (altitude_le_iff_rev hlt).mp hsup⟩

theorem splice_inter {cap : Bool} {L R : Finset Pt} {u : Finset Pt × Finset Pt}
    (h₁ : u.1 ⊆ L) (h₂ : u.2 ⊆ R) (hd : Disjoint L R) :
    splice cap u ∩ L = before u.1 (selectedBridge cap u).1 ∧
    splice cap u ∩ R = after u.2 (selectedBridge cap u).2 := by
  have hl : before u.1 (selectedBridge cap u).1 ⊆ L := fun _ ha => h₁ (mem_before.mp ha).1
  have hr : after u.2 (selectedBridge cap u).2 ⊆ R := fun _ ha => h₂ (mem_after.mp ha).1
  unfold splice
  constructor
  · rw [union_inter_distrib_right, inter_eq_left.mpr hl, disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hr),
      union_empty]
  · rw [union_inter_distrib_right, inter_eq_left.mpr hr, disjoint_iff_inter_eq_empty.mp (hd.mono_left hl),
      empty_union]

theorem disjoint_of_x_lt {L R : Finset Pt} (hsep : ∀ a ∈ L, ∀ b ∈ R, x a < x b) :
    Disjoint L R :=
  disjoint_left.mpr (fun a ha hb => (hsep a ha a hb).false)

theorem splice_bridge_eq {cap : Bool} {P L R : Finset Pt} {u w : Finset Pt × Finset Pt}
    (hP : Regular P) (hL : L ⊆ P) (hR : R ⊆ P) (hd : Disjoint L R)
    (hu₁ : u.1 ⊆ L) (hu₂ : u.2 ⊆ R) (hw₁ : w.1 ⊆ L) (hw₂ : w.2 ⊆ R)
    (hbrU : Bridge cap u (selectedBridge cap u)) (hbrW : Bridge cap w (selectedBridge cap w))
    (he : splice cap u = splice cap w) : selectedBridge cap u = selectedBridge cap w := by
  have hbefore := congrArg (fun S => S ∩ L) he
  have hafter := congrArg (fun S => S ∩ R) he
  rw [(splice_inter hu₁ hu₂ hd).1, (splice_inter hw₁ hw₂ hd).1] at hbefore
  rw [(splice_inter hu₁ hu₂ hd).2, (splice_inter hw₁ hw₂ hd).2] at hafter
  have heU : (selectedBridge cap u).1 ∈ before u.1 (selectedBridge cap u).1 :=
    mem_before.mpr ⟨hbrU.1, le_rfl⟩
  have heW : (selectedBridge cap w).1 ∈ before w.1 (selectedBridge cap w).1 :=
    mem_before.mpr ⟨hbrW.1, le_rfl⟩
  have hfU : (selectedBridge cap u).2 ∈ after u.2 (selectedBridge cap u).2 :=
    mem_after.mpr ⟨hbrU.2.1, le_rfl⟩
  have hfW : (selectedBridge cap w).2 ∈ after w.2 (selectedBridge cap w).2 :=
    mem_after.mpr ⟨hbrW.2.1, le_rfl⟩
  exact Prod.ext
    (hP.inj (hL (hu₁ hbrU.1)) (hL (hw₁ hbrW.1))
      (le_antisymm (mem_before.mp (hbefore ▸ heU)).2 (mem_before.mp (hbefore.symm ▸ heW)).2))
    (hP.inj (hR (hu₂ hbrU.2.1)) (hR (hw₂ hbrW.2.1))
      (le_antisymm (mem_after.mp (hafter.symm ▸ hfW)).2 (mem_after.mp (hafter ▸ hfU)).2))

theorem splice_lost_recovery {cap : Bool} {L R : Finset Pt} {u w : Finset Pt × Finset Pt}
    (hu₁ : u.1 ⊆ L) (hu₂ : u.2 ⊆ R) (hw₁ : w.1 ⊆ L) (hw₂ : w.2 ⊆ R)
    (hd : Disjoint L R) (hsplice : splice cap u = splice cap w) (hlost : lost cap u = lost cap w) :
    u = w := by
  have hbefore := congrArg (fun S => S ∩ L) hsplice
  have hafter := congrArg (fun S => S ∩ R) hsplice
  rw [(splice_inter hu₁ hu₂ hd).1, (splice_inter hw₁ hw₂ hd).1] at hbefore
  rw [(splice_inter hu₁ hu₂ hd).2, (splice_inter hw₁ hw₂ hd).2] at hafter
  have h₁ := congrArg Prod.fst hlost
  have h₂ := congrArg Prod.snd hlost
  change after u.1 (selectedBridge cap u).1 = after w.1 (selectedBridge cap w).1 at h₁
  change before u.2 (selectedBridge cap u).2 = before w.2 (selectedBridge cap w).2 at h₂
  refine Prod.ext ?_ ?_
  · rw [← before_union_after u.1 (selectedBridge cap u).1,
      ← before_union_after w.1 (selectedBridge cap w).1, hbefore, h₁]
  · rw [← before_union_after u.2 (selectedBridge cap u).2,
      ← before_union_after w.2 (selectedBridge cap w).2, hafter, h₂]

end Erdos838

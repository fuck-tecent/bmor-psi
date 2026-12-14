import Conjectures.Erdos.P838.Basic

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem chain_subset {cap : Bool} {S T : Finset Pt} (h : S ⊆ T) (hc : Chain cap T) :
    Chain cap S := fun a ha b hb c hc' hab hbc => hc a (h ha) b (h hb) c (h hc') hab hbc

theorem time_chord_identity (cap : Bool) {a b c : Pt} (hab : x a < x b) (hbc : x b < x c) :
    time cap a c * (x c - x a) =
      time cap a b * (x b - x a) + time cap b c * (x c - x b) := by
  have h₁ : x b - x a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have h₂ : x c - x b ≠ 0 := ne_of_gt (sub_pos.mpr hbc)
  have h₃ : x c - x a ≠ 0 := ne_of_gt (sub_pos.mpr (hab.trans hbc))
  cases cap <;> simp [time, slope, h₁, h₂, h₃]

theorem time_chord_between (cap : Bool) {a b c : Pt} (hab : x a < x b) (hbc : x b < x c)
    (ht : time cap a b < time cap b c) :
    time cap a b < time cap a c ∧ time cap a c < time cap b c := by
  have hh := time_chord_identity cap hab hbc
  have h₁ := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hab)
  have h₂ := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hbc)
  refine ⟨(mul_lt_mul_iff_of_pos_right (sub_pos.mpr (hab.trans hbc))).mp ?_,
    (mul_lt_mul_iff_of_pos_right (sub_pos.mpr (hab.trans hbc))).mp ?_⟩ <;> linarith

theorem time_chord_between_rev (cap : Bool) {a b c : Pt} (hab : x a < x b) (hbc : x b < x c)
    (ht : time cap b c < time cap a b) :
    time cap b c < time cap a c ∧ time cap a c < time cap a b := by
  have hh := time_chord_identity cap hab hbc
  have h₁ := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hab)
  have h₂ := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hbc)
  refine ⟨(mul_lt_mul_iff_of_pos_right (sub_pos.mpr (hab.trans hbc))).mp ?_,
    (mul_lt_mul_iff_of_pos_right (sub_pos.mpr (hab.trans hbc))).mp ?_⟩ <;> linarith

theorem Regular.time_ne {P : Finset Pt} (hP : Regular P) (cap : Bool) {a b c : Pt}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : x a < x b) (hbc : x b < x c) :
    time cap a b ≠ time cap b c := by
  have hn := hP.neq a ha b hb c hc hab hbc
  cases cap <;> simpa [time] using hn

theorem Regular.incoming_time_inj {P : Finset Pt} (hP : Regular P) (cap : Bool) {a b v : Pt}
    (ha : a ∈ P) (hb : b ∈ P) (hv : v ∈ P) (hav : x a < x v) (hbv : x b < x v)
    (ht : time cap a v = time cap b v) : a = b := by
  have side : ∀ (a b : Pt), a ∈ P → b ∈ P → x a < x b → x b < x v →
      time cap a v ≠ time cap b v := by
    intro a b ha hb hab hbv
    rcases (hP.time_ne cap ha hb hv hab hbv).lt_or_gt with h | h
    · exact ne_of_lt (time_chord_between cap hab hbv h).2
    · exact ne_of_gt (time_chord_between_rev cap hab hbv h).1
  rcases lt_trichotomy (x a) (x b) with h | h | h
  · exact False.elim (side a b ha hb h hbv ht)
  · exact hP.inj ha hb h
  · exact False.elim (side b a hb ha h hav ht.symm)

def EndTest (cap : Bool) (S : Finset Pt) (v : Pt) (t : ℝ) : Prop :=
  v ∈ S ∧ Chain cap S ∧ ∀ a ∈ S, a ≠ v → x a < x v ∧ time cap a v ≤ t

def endChains (cap : Bool) (P : Finset Pt) (v : Pt) (t : ℝ) : Finset (Finset Pt) :=
  P.powerset.filter (fun S => EndTest cap S v t)

def strictEndChains (cap : Bool) (P : Finset Pt) (v : Pt) (t : ℝ) : Finset (Finset Pt) :=
  (endChains cap P v t).filter (fun S => ∀ a ∈ S, a ≠ v → time cap a v < t)

def endLog (cap : Bool) (P : Finset Pt) (v : Pt) (t : ℝ) : ℝ :=
  Real.log (endChains cap P v t).card

def gap (cap : Bool) (P : Finset Pt) (a b : Pt) : ℝ :=
  endLog cap P b (time cap a b) - endLog cap P a (time cap a b)

theorem endTest_mono {cap : Bool} {S : Finset Pt} {v : Pt} {s t : ℝ} (hst : s ≤ t)
    (hS : EndTest cap S v s) : EndTest cap S v t :=
  ⟨hS.1, hS.2.1, fun a ha hav => ⟨(hS.2.2 a ha hav).1, (hS.2.2 a ha hav).2.trans hst⟩⟩

theorem endTest_singleton (cap : Bool) (v : Pt) (t : ℝ) : EndTest cap {v} v t := by
  simp [EndTest, Chain]

theorem endChains_nonempty (cap : Bool) {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    (endChains cap P v t).Nonempty :=
  ⟨{v}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hv), endTest_singleton cap v t⟩⟩

theorem strictEndChains_nonempty (cap : Bool) {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    (strictEndChains cap P v t).Nonempty :=
  ⟨{v}, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hv), endTest_singleton cap v t⟩,
    by simp⟩⟩

theorem endLog_mono (cap : Bool) {P : Finset Pt} {v : Pt} (hv : v ∈ P) :
    Monotone (endLog cap P v) := by
  intro s t hst
  apply Real.log_le_log (by exact_mod_cast card_pos.mpr (endChains_nonempty cap hv s))
  exact_mod_cast card_le_card (fun S hs => mem_filter.mpr
    ⟨(mem_filter.mp hs).1, endTest_mono hst (mem_filter.mp hs).2⟩ :
    endChains cap P v s ⊆ endChains cap P v t)

theorem endLog_nonneg (cap : Bool) {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    0 ≤ endLog cap P v t :=
  Real.log_nonneg (by exact_mod_cast card_pos.mpr (endChains_nonempty cap hv t))

theorem endChains_subset_chains (cap : Bool) (P : Finset Pt) (v : Pt) (t : ℝ) :
    endChains cap P v t ⊆ chains cap P := by
  intro S hS
  obtain ⟨hsub, hv, hc, _⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨hsub, ⟨v, hv⟩, hc⟩

theorem endLog_le (cap : Bool) {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    endLog cap P v t ≤ Real.log (chains cap P).card := by
  apply Real.log_le_log (by exact_mod_cast card_pos.mpr (endChains_nonempty cap hv t))
  exact_mod_cast card_le_card (endChains_subset_chains cap P v t)

theorem EndTest.x_le {cap : Bool} {S : Finset Pt} {v a : Pt} {t : ℝ}
    (h : EndTest cap S v t) (ha : a ∈ S) : x a ≤ x v := by
  by_cases hav : a = v
  · simp [hav]
  · exact (h.2.2 a ha hav).1.le

theorem EndTest.ne_next {cap : Bool} {S : Finset Pt} {v w : Pt} {t : ℝ}
    (h : EndTest cap S v t) (hvw : x v < x w) : w ∉ S :=
  fun hw => (not_lt_of_ge (h.x_le hw)) hvw

theorem chain_insert_right {cap : Bool} {S : Finset Pt} {w : Pt}
    (hS : Chain cap S) (hw : ∀ a ∈ S, x a < x w)
    (ht : ∀ a ∈ S, ∀ b ∈ S, x a < x b → time cap a b < time cap b w) :
    Chain cap (insert w S) := by
  intro a ha b hb c hc hab hbc
  have hb' : b ∈ S := by
    rcases mem_insert.mp hb with rfl | hb'
    · rcases mem_insert.mp hc with rfl | hc'
      · exact (lt_irrefl _ hbc).elim
      · exact ((hw c hc').not_gt hbc).elim
    · exact hb'
  have ha' : a ∈ S := by
    rcases mem_insert.mp ha with rfl | ha'
    · exact ((hw b hb').not_gt hab).elim
    · exact ha'
  rcases mem_insert.mp hc with rfl | hc'
  · exact ht a ha' b hb' hab
  · exact hS a ha' b hb' c hc' hab hbc

theorem endTest_append {cap : Bool} {P S : Finset Pt} {v w : Pt} (hP : Regular P)
    (hsub : S ⊆ P) (hw : w ∈ P) (hvw : x v < x w) (hS : EndTest cap S v (time cap v w)) :
    EndTest cap (insert w S) w (time cap v w) := by
  have hlt : ∀ a ∈ S, a ≠ v → time cap a v < time cap v w := by
    intro a ha hav
    exact lt_of_le_of_ne (hS.2.2 a ha hav).2
      (hP.time_ne cap (hsub ha) (hsub hS.1) hw (hS.2.2 a ha hav).1 hvw)
  have hw' : ∀ a ∈ S, x a < x w := fun a ha => (hS.x_le ha).trans_lt hvw
  refine ⟨mem_insert_self _ _, chain_insert_right hS.2.1 hw' ?_, ?_⟩
  · intro a ha b hb hab
    by_cases hbv : b = v
    · subst b
      exact hlt a ha (ne_of_apply_ne x (ne_of_lt hab))
    · exact (hS.2.1 a ha b hb v hS.1 hab (hS.2.2 b hb hbv).1).trans
        (time_chord_between cap (hS.2.2 b hb hbv).1 hvw (hlt b hb hbv)).1
  · intro a ha haw
    have ha' := (mem_insert.mp ha).resolve_left haw
    refine ⟨hw' a ha', ?_⟩
    by_cases hav : a = v
    · simp [hav]
    · exact (time_chord_between cap (hS.2.2 a ha' hav).1 hvw (hlt a ha' hav)).2.le

theorem endTest_of_subset {cap : Bool} {S T : Finset Pt} {v : Pt} {t : ℝ}
    (hST : S ⊆ T) (hv : v ∈ S) (hT : EndTest cap T v t) : EndTest cap S v t :=
  ⟨hv, chain_subset hST hT.2.1, fun a ha => hT.2.2 a (hST ha)⟩

theorem double_endChains {cap : Bool} {P : Finset Pt} {v w : Pt} (hP : Regular P)
    (_hv : v ∈ P) (hw : w ∈ P) (hvw : x v < x w) :
    2 * (endChains cap P v (time cap v w)).card ≤ (endChains cap P w (time cap v w)).card := by
  let A := endChains cap P v (time cap v w)
  let B := endChains cap P w (time cap v w)
  let f : Finset Pt → Finset Pt := fun S => insert w S
  let g : Finset Pt → Finset Pt := fun S => (insert w S).erase v
  have data : ∀ S ∈ A, S ⊆ P ∧ EndTest cap S v (time cap v w) := by
    intro S hS
    exact ⟨mem_powerset.mp (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩
  have hvw' : w ≠ v := ne_of_apply_ne x (ne_of_gt hvw)
  have hf : A.image f ⊆ B := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw (data S hS).1),
      endTest_append hP (data S hS).1 hw hvw (data S hS).2⟩
  have hg : A.image g ⊆ B := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (insert_subset hw (data S hS).1)),
      endTest_of_subset (erase_subset _ _) (mem_erase.mpr ⟨hvw', mem_insert_self _ _⟩)
        (endTest_append hP (data S hS).1 hw hvw (data S hS).2)⟩
  have hfInv : ∀ S ∈ A, (f S).erase w = S := by
    intro S hS
    exact erase_insert (EndTest.ne_next (data S hS).2 hvw)
  have hgInv : ∀ S ∈ A, insert v ((g S).erase w) = S := by
    intro S hS
    change insert v (((insert w S).erase v).erase w) = S
    rw [erase_right_comm, erase_insert (EndTest.ne_next (data S hS).2 hvw)]
    exact insert_erase (data S hS).2.1
  have hfc : (A.image f).card = A.card :=
    card_image_of_injOn (fun S hs T ht he => by rw [← hfInv S hs, ← hfInv T ht, he])
  have hgc : (A.image g).card = A.card :=
    card_image_of_injOn (fun S hs T ht he => by rw [← hgInv S hs, ← hgInv T ht, he])
  have hd : Disjoint (A.image f) (A.image g) := by
    refine disjoint_left.mpr ?_
    intro T hfT hgT
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hfT
    obtain ⟨U, _, hu⟩ := mem_image.mp hgT
    have hmem : v ∈ f S := mem_insert_of_mem (data S hs).2.1
    rw [← hu] at hmem
    exact notMem_erase _ _ hmem
  have hh := card_le_card (union_subset hf hg)
  rw [card_union_of_disjoint hd, hfc, hgc] at hh
  simpa [A, B, two_mul] using hh

theorem gap_ge_log_two {cap : Bool} {P : Finset Pt} {a b : Pt} (hP : Regular P)
    (ha : a ∈ P) (hb : b ∈ P) (hab : x a < x b) :
    Real.log 2 ≤ gap cap P a b := by
  have hp : 0 < ((endChains cap P a (time cap a b)).card : ℝ) := by
    exact_mod_cast card_pos.mpr (endChains_nonempty cap ha _)
  have hh : (2 : ℝ) * (endChains cap P a (time cap a b)).card ≤
      (endChains cap P b (time cap a b)).card := by
    exact_mod_cast double_endChains (cap := cap) hP ha hb hab
  have h := Real.log_le_log (mul_pos (by norm_num) hp) hh
  rw [Real.log_mul (by norm_num) hp.ne'] at h
  unfold gap endLog
  linarith

end Erdos838

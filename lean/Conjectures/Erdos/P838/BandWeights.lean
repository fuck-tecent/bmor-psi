import Conjectures.Erdos.P838.BandCounts

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def strictEndLog (cap : Bool) (P : Finset Pt) (v : Pt) (t : ℝ) : ℝ :=
  Real.log (strictEndChains cap P v t).card

theorem endTest_erase_right {cap : Bool} {P S : Finset Pt} {a b : Pt}
    (hP : Regular P) (hsub : S ⊆ P) (ha : a ∈ S)
    (hab : x a < x b) (hS : EndTest cap S b (time cap a b)) :
    EndTest cap (S.erase b) a (time cap a b) := by
  refine ⟨mem_erase.mpr ⟨ne_of_apply_ne x hab.ne, ha⟩, chain_subset (erase_subset _ _) hS.2.1, ?_⟩
  intro c hc hca
  obtain ⟨hcb, hcm⟩ := mem_erase.mp hc
  have hcb' := (hS.2.2 c hcm hcb).1
  have hlt : x c < x a := by
    rcases lt_trichotomy (x c) (x a) with h | h | h
    · exact h
    · exact (hca (hP.inj (hsub hcm) (hsub ha) h)).elim
    · have ht := hS.2.1 a ha c hcm b hS.1 h hcb'
      exact ((time_chord_between cap h hcb' ht).2.not_ge (hS.2.2 c hcm hcb).2).elim
  exact ⟨hlt, (hS.2.1 c hcm a ha b hS.1 hlt hab).le⟩

theorem card_endChains_split {cap : Bool} {P : Finset Pt} {a b : Pt} (hP : Regular P)
    (hb : b ∈ P) (hab : x a < x b) (ha : a ∈ P) :
    (endChains cap P b (time cap a b)).card =
      (strictEndChains cap P b (time cap a b)).card + (endChains cap P a (time cap a b)).card := by
  let T := endChains cap P b (time cap a b)
  let U := strictEndChains cap P b (time cap a b)
  let V := endChains cap P a (time cap a b)
  let f : Finset Pt → Finset Pt := fun S => insert b S
  have hV : ∀ S ∈ V, S ⊆ P ∧ EndTest cap S a (time cap a b) := by
    intro S hS
    exact ⟨mem_powerset.mp (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩
  have hT : ∀ S ∈ T, S ⊆ P ∧ EndTest cap S b (time cap a b) := by
    intro S hS
    exact ⟨mem_powerset.mp (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩
  have hsub : U ⊆ T := fun _ h => (mem_filter.mp h).1
  have himg : V.image f ⊆ T := by
    intro S hS
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb (hV R hR).1),
      endTest_append hP (hV R hR).1 hb hab (hV R hR).2⟩
  have hdis : Disjoint U (V.image f) := by
    refine disjoint_left.mpr ?_
    intro S hSU hSV
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hSV
    exact (lt_irrefl _) ((mem_filter.mp hSU).2 a (mem_insert_of_mem (hV R hR).2.1)
      (ne_of_apply_ne x hab.ne))
  have hsplit : T = U ∪ V.image f := by
    refine Subset.antisymm ?_ (union_subset hsub himg)
    intro S hS
    by_cases hU : S ∈ U
    · exact mem_union_left _ hU
    · have hTest : EndTest cap S b (time cap a b) := (hT S hS).2
      have hstrict : ¬ ∀ c ∈ S, c ≠ b → time cap c b < time cap a b := by
        exact fun h => hU (mem_filter.mpr ⟨hS, h⟩)
      push Not at hstrict
      obtain ⟨c, hc, hcb, htime⟩ := hstrict
      have hca : c = a := hP.incoming_time_inj cap ((hT S hS).1 hc) ha hb
        (hTest.2.2 c hc hcb).1 hab ((hTest.2.2 c hc hcb).2.antisymm htime)
      subst c
      refine mem_union_right _ (mem_image.mpr ⟨S.erase b, ?_, insert_erase hTest.1⟩)
      exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (hT S hS).1),
        endTest_erase_right hP (hT S hS).1 hc hab hTest⟩
  have hfInv : ∀ S ∈ V, (f S).erase b = S := by
    intro S hS
    exact erase_insert ((hV S hS).2.ne_next hab)
  have hcard : (V.image f).card = V.card :=
    card_image_of_injOn (fun S hS R hR h => by rw [← hfInv S hS, ← hfInv R hR, h])
  change T.card = U.card + V.card
  rw [hsplit, card_union_of_disjoint hdis, hcard]

theorem endLog_le_strictEndLog {cap : Bool} {P : Finset Pt} {b : Pt} (hb : b ∈ P)
    {s t : ℝ} (hst : s < t) :
    endLog cap P b s ≤ strictEndLog cap P b t := by
  apply Real.log_le_log (by exact_mod_cast card_pos.mpr (endChains_nonempty cap hb s))
  exact_mod_cast card_le_card (show endChains cap P b s ⊆ strictEndChains cap P b t from by
    intro S hS
    have h := mem_filter.mp hS
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.1, endTest_mono hst.le h.2⟩,
      fun a ha hab => ((h.2.2.2 a ha hab).2.trans_lt hst)⟩)

theorem strictEndLog_nonneg (cap : Bool) {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    0 ≤ strictEndLog cap P v t :=
  Real.log_nonneg (by exact_mod_cast card_pos.mpr (strictEndChains_nonempty cap hv t))

theorem exp_neg_gap_le_log_jump {cap : Bool} {P : Finset Pt} {a b : Pt}
    (hP : Regular P) (hb : b ∈ P) (hab : x a < x b) (ha : a ∈ P) :
    Real.exp (-gap cap P a b) ≤
      endLog cap P b (time cap a b) - strictEndLog cap P b (time cap a b) := by
  let A : ℝ := (endChains cap P a (time cap a b)).card
  let B : ℝ := (endChains cap P b (time cap a b)).card
  let C : ℝ := (strictEndChains cap P b (time cap a b)).card
  have hA : 0 < A := by dsimp [A]; exact_mod_cast card_pos.mpr (endChains_nonempty cap ha _)
  have hB : 0 < B := by dsimp [B]; exact_mod_cast card_pos.mpr (endChains_nonempty cap hb _)
  have hC : 0 < C := by dsimp [C]; exact_mod_cast card_pos.mpr (strictEndChains_nonempty cap hb _)
  have hcard : B = C + A := by dsimp [A, B, C]; exact_mod_cast card_endChains_split (cap := cap) hP hb hab ha
  change Real.exp (-(Real.log B - Real.log A)) ≤ Real.log B - Real.log C
  rw [neg_sub, Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hC hB)
  rw [Real.log_div hC.ne' hB.ne'] at hlog
  have heq : A/B + C/B = 1 := by
    rw [← add_div, add_comm, ← hcard, div_self hB.ne']
  linarith

theorem sum_jumps_le {α : Type*} (s : Finset α) (t : α → ℝ) (F G : ℝ → ℝ)
    (hG : ∀ u, 0 ≤ G u) (hFG : ∀ {u v}, u < v → F u ≤ G v)
    (hinj : Set.InjOn t s) (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ i ∈ s, F (t i) ≤ B) :
    ∑ i ∈ s, (F (t i) - G (t i)) ≤ B := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := s.exists_max_image t h
      have hlt : ∀ i ∈ s.erase m, t i < t m := by
        intro i hi
        obtain ⟨hine, his⟩ := mem_erase.mp hi
        exact lt_of_le_of_ne (hmax i his) (fun e => hine (hinj his hm e))
      have hr := ih (s.erase m) (erase_ssubset hm)
        (fun _ hi _ hj he => hinj (mem_of_mem_erase hi) (mem_of_mem_erase hj) he)
        (G (t m)) (hG _) (fun i hi => hFG (hlt i hi))
      rw [← sum_erase_add s (fun i => F (t i) - G (t i)) hm]
      linarith [hbound m hm]
    · simpa [not_nonempty_iff_eq_empty.mp h] using hB

theorem directional_weight_sum_le (cap : Bool) {P : Finset Pt} (hP : Regular P) {b : Pt}
    (hb : b ∈ P) :
    ∑ a ∈ P.filter (fun a => x a < x b), Real.exp (-gap cap P a b) ≤
      Real.log (chains cap P).card := by
  let s := P.filter (fun a => x a < x b)
  have hs : ∀ a ∈ s, a ∈ P ∧ x a < x b := fun _ h => mem_filter.mp h
  calc
    _ ≤ ∑ a ∈ s, (endLog cap P b (time cap a b) - strictEndLog cap P b (time cap a b)) :=
      sum_le_sum (fun a ha => exp_neg_gap_le_log_jump hP hb (hs a ha).2 (hs a ha).1)
    _ ≤ _ :=
      sum_jumps_le s (fun a => time cap a b) (endLog cap P b) (strictEndLog cap P b)
        (strictEndLog_nonneg cap hb) (fun h => endLog_le_strictEndLog hb h)
        (fun _ ha _ hc e => hP.incoming_time_inj cap (hs _ ha).1 (hs _ hc).1 hb
          (hs _ ha).2 (hs _ hc).2 e)
        _ ((endLog_nonneg cap hb 0).trans (endLog_le cap hb 0)) (fun a _ => endLog_le cap hb _)

theorem weight_sum_le {P : Finset Pt} (hP : Regular P) {b : Pt} (hb : b ∈ P) :
    ∑ a ∈ P.filter (fun a => x a < x b), Real.exp (-min (gap true P a b) (gap false P a b)) ≤
      Real.log (chains true P).card + Real.log (chains false P).card := by
  calc
    _ ≤ ∑ a ∈ P.filter (fun a => x a < x b),
        (Real.exp (-gap true P a b) + Real.exp (-gap false P a b)) := by
      refine sum_le_sum fun a _ => ?_
      rcases le_total (gap true P a b) (gap false P a b) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (directional_weight_sum_le true hP hb) (directional_weight_sum_le false hP hb)

end Erdos838

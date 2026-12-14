import Conjectures.Erdos.P838.BandPath

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem incidentTimes_left {P : Finset Pt} {a b : Pt} (hb : b ∈ P) (hab : x a < x b) :
    time true a b ∈ incidentTimes P a := by
  refine mem_image.mpr ⟨b, mem_erase.mpr ⟨ne_of_apply_ne x hab.ne', hb⟩, ?_⟩
  simp [eventTime, hab]

theorem incidentTimes_right {P : Finset Pt} {a b : Pt} (ha : a ∈ P) (hab : x a < x b) :
    time true a b ∈ incidentTimes P b := by
  refine mem_image.mpr ⟨a, mem_erase.mpr ⟨ne_of_apply_ne x hab.ne, ha⟩, ?_⟩
  simp [eventTime, hab.not_gt]

def cutTimeAt (P : Finset Pt) (v : Pt) (u : ℝ) : ℝ :=
  if hv : v ∈ P then (exists_coord_cut hv u).choose else 0

theorem cutTimeAt_iff {P : Finset Pt} {v : Pt} (hv : v ∈ P) {u t : ℝ} (ht : t ∈ incidentTimes P v) :
    (t < cutTimeAt P v u ↔ coordSum P v t < u) ∧
      (cutTimeAt P v u < t ↔ u ≤ coordSum P v t) := by
  have h := (exists_coord_cut hv u).choose_spec t ht
  simp only [cutTimeAt, dite_eq_left hv]
  exact ⟨⟨fun ht => lt_of_not_ge (fun hh => (h.2 hh).not_gt ht), h.1⟩,
    ⟨fun ht => le_of_not_gt (fun hh => (h.1 hh).not_gt ht), h.2⟩⟩

theorem cap_gap_eq_coord {P : Finset Pt} (a b : Pt) :
    gap true P a b = capCoord P b (time true a b) - capCoord P a (time true a b) := rfl

theorem cup_gap_eq_coord {P : Finset Pt} (a b : Pt) :
    gap false P a b = cupCoord P a (time true a b) - cupCoord P b (time true a b) := by
  unfold gap cupCoord
  rw [time_false_eq_neg_true]
  ring

theorem coords_before {P : Finset Pt} {v : Pt} (hv : v ∈ P) {u t : ℝ}
    (ht : coordSum P v t ≤ u) :
    capCoord P v t ≤ pathX P v u ∧ cupCoord P v t ≤ pathY P v u := by
  constructor
  · rw [← pathX_event hv t]
    exact pathX_mono hv ht
  · rw [← pathY_event hv t]
    exact pathY_mono hv ht

theorem coords_after {P : Finset Pt} {v : Pt} (hv : v ∈ P) {u t : ℝ}
    (ht : u ≤ coordSum P v t) :
    pathX P v u ≤ capCoord P v t ∧ pathY P v u ≤ cupCoord P v t := by
  constructor
  · rw [← pathX_event hv t]
    exact pathX_mono hv ht
  · rw [← pathY_event hv t]
    exact pathY_mono hv ht

theorem coords_agree {P : Finset Pt} {a b : Pt} (ha : a ∈ P) (hb : b ∈ P) (u : ℝ)
    {w : ℝ} (hw : |pathX P b u - pathX P a u| ≤ w)
    (hc : w < gap true P a b) (hd : w < gap false P a b) :
    coordSum P a (time true a b) < u ↔ coordSum P b (time true a b) < u := by
  constructor
  · intro haa
    by_contra! hbb
    have h₁ := (coords_before ha haa.le).2
    have h₂ := (coords_after hb hbb).2
    have hw' := (abs_le.mp hw).2
    rw [cup_gap_eq_coord] at hd
    unfold pathY at h₁ h₂
    linarith
  · intro hbb
    by_contra! haa
    have h₁ := (coords_after ha haa).1
    have h₂ := (coords_before hb hbb.le).1
    have hw' := (abs_le.mp hw).2
    rw [cap_gap_eq_coord] at hc
    linarith

structure CoherentCut (S : Finset Pt) where
  cutTime : Pt → ℝ
  agree : ∀ a ∈ S, ∀ b ∈ S, x a < x b →
    (cutTime a < time true a b ∧ cutTime b < time true a b) ∨
    (time true a b < cutTime a ∧ time true a b < cutTime b)

def pathCut {P S : Finset Pt} (hSP : S ⊆ P) (u w : ℝ)
    (hwidth : ∀ a ∈ S, ∀ b ∈ S, x a < x b → |pathX P b u - pathX P a u| ≤ w)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, x a < x b → w < min (gap true P a b) (gap false P a b)) :
    CoherentCut S where
  cutTime v := cutTimeAt P v u
  agree a ha b hb hab := by
    let t := time true a b
    have hcond := hgap a ha b hb hab
    have h := coords_agree (hSP ha) (hSP hb) u (hwidth a ha b hb hab)
      (hcond.trans_le (min_le_left _ _)) (hcond.trans_le (min_le_right _ _))
    have hA := cutTimeAt_iff (hSP ha) (u := u) (incidentTimes_left (hSP hb) hab)
    have hB := cutTimeAt_iff (hSP hb) (u := u) (incidentTimes_right (hSP ha) hab)
    by_cases hu : coordSum P a t < u
    · exact Or.inr ⟨hA.1.mpr hu, hB.1.mpr (h.mp hu)⟩
    · exact Or.inl ⟨hA.2.mpr (le_of_not_gt hu), hB.2.mpr (le_of_not_gt (fun hv => hu (h.mpr hv)))⟩

def score (v : Pt) (t : ℝ) : ℝ := y v + t * x v

theorem score_chord {a b : Pt} (hab : x a < x b) (t : ℝ) :
    score a t - score b t = (time true a b - t) * (x b - x a) := by
  have hh : time true a b * (x b - x a) = -(y b - y a) := by
    simp [time, slope, ne_of_gt (sub_pos.mpr hab)]
  unfold score
  linarith [show (time true a b - t) * (x b - x a) =
    time true a b * (x b - x a) - t * (x b - x a) by ring]

theorem score_left_iff {a b : Pt} (hab : x a < x b) (t : ℝ) :
    score b t < score a t ↔ t < time true a b := by
  rw [← sub_pos, score_chord hab, mul_pos_iff_of_pos_right (sub_pos.mpr hab), sub_pos]

theorem score_right_iff {a b : Pt} (hab : x a < x b) (t : ℝ) :
    score a t < score b t ↔ time true a b < t := by
  rw [← sub_neg, score_chord hab, ← zero_mul (x b - x a),
    mul_lt_mul_iff_of_pos_right (sub_pos.mpr hab), sub_neg]

theorem score_between {a b : Pt} {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u)
    (hs : score b s < score a s) (hu : score b u < score a u) :
    score b t < score a t := by
  unfold score at *
  rcases le_total (x b) (x a) with h | h
  · have hh := mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)
    linarith only [hh, hs]
  · have hh := mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr h)
    linarith only [hh, hu]

theorem score_uIcc {a b : Pt} {s t u : ℝ} (ht : t ∈ Set.uIcc s u)
    (hs : score b s < score a s) (hu : score b u < score a u) :
    score b t < score a t := by
  rcases le_total s u with h | h
  · rw [Set.uIcc_of_le h] at ht
    exact score_between ht.1 ht.2 hs hu
  · rw [Set.uIcc_comm, Set.uIcc_of_le h] at ht
    exact score_between ht.1 ht.2 hu hs

theorem middle_of_three (a b c : ℝ) :
    ∃ t, t ∈ Set.uIcc a b ∧ t ∈ Set.uIcc b c ∧ t ∈ Set.uIcc c a := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨b, Set.right_mem_uIcc, Set.left_mem_uIcc, by
        rw [Set.uIcc_comm, Set.uIcc_of_le (hab.trans hbc)]; exact ⟨hab, hbc⟩⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c, by rw [Set.uIcc_of_le hab]; exact ⟨hac, hcb⟩,
          Set.right_mem_uIcc, Set.left_mem_uIcc⟩
      · exact ⟨a, Set.left_mem_uIcc, by rw [Set.uIcc_comm, Set.uIcc_of_le hcb]; exact ⟨hca, hab⟩,
          Set.right_mem_uIcc⟩
  · rcases le_total a c with hac | hca
    · exact ⟨a, Set.left_mem_uIcc, by rw [Set.uIcc_of_le (hba.trans hac)]; exact ⟨hba, hac⟩,
        Set.right_mem_uIcc⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨c, by rw [Set.uIcc_comm, Set.uIcc_of_le hba]; exact ⟨hbc, hca⟩,
          Set.right_mem_uIcc, Set.left_mem_uIcc⟩
      · exact ⟨b, Set.right_mem_uIcc, Set.left_mem_uIcc, by
          rw [Set.uIcc_of_le (hcb.trans hba)]; exact ⟨hcb, hba⟩⟩

def CoherentCut.before {S : Finset Pt} (C : CoherentCut S) (a b : Pt) : Prop :=
  score b (C.cutTime a) < score a (C.cutTime a) ∧ score b (C.cutTime b) < score a (C.cutTime b)

theorem CoherentCut.before_irrefl {S : Finset Pt} (C : CoherentCut S) (a : Pt) :
    ¬ C.before a a := fun h => (lt_irrefl _) h.1

theorem CoherentCut.before_total {S : Finset Pt} (C : CoherentCut S) (hS : Regular S)
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : C.before a b ∨ C.before b a := by
  have side : ∀ a ∈ S, ∀ b ∈ S, x a < x b → C.before a b ∨ C.before b a := by
    intro a ha b hb h
    rcases C.agree a ha b hb h with hh | hh
    · exact Or.inl ⟨(score_left_iff h _).mpr hh.1, (score_left_iff h _).mpr hh.2⟩
    · exact Or.inr ⟨(score_right_iff h _).mpr hh.2, (score_right_iff h _).mpr hh.1⟩
  rcases lt_trichotomy (x a) (x b) with h | h | h
  · exact side a ha b hb h
  · exact (hab (hS.inj ha hb h)).elim
  · exact (side b hb a ha h).symm

theorem CoherentCut.before_trans {S : Finset Pt} (C : CoherentCut S) (hS : Regular S)
    {a b c : Pt} (ha : a ∈ S) (hc : c ∈ S)
    (hab : C.before a b) (hbc : C.before b c) : C.before a c := by
  have hne : a ≠ c := by
    rintro rfl
    exact hab.1.not_gt hbc.2
  rcases C.before_total hS ha hc hne with h | h
  · exact h
  · obtain ⟨t, ht₁, ht₂, ht₃⟩ := middle_of_three (C.cutTime a) (C.cutTime b) (C.cutTime c)
    exact ((score_uIcc ht₃ h.1 h.2).not_gt
      ((score_uIcc ht₂ hbc.1 hbc.2).trans (score_uIcc ht₁ hab.1 hab.2))).elim

theorem pathCut_reverses {P S : Finset Pt} (hSP : S ⊆ P) (u w : ℝ)
    (hwidth : ∀ a ∈ S, ∀ b ∈ S, x a < x b → |pathX P b u - pathX P a u| ≤ w)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, x a < x b → w < min (gap true P a b) (gap false P a b))
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b) :
    (pathCut hSP u w hwidth hgap).before b a ↔ coordSum P a (time true a b) < u := by
  have ht := cutTimeAt_iff (hSP ha) (u := u) (incidentTimes_left (hSP hb) hab)
  let h := pathCut hSP u w hwidth hgap
  change h.before b a ↔ _
  constructor
  · intro hb
    exact ht.1.mp ((score_right_iff hab _).mp hb.2)
  · intro ha'
    have hl := ht.1.mpr ha'
    rcases h.agree a ha b hb hab with hh | hh
    · exact (hl.not_gt hh.1).elim
    · exact ⟨(score_right_iff hab _).mpr hh.2, (score_right_iff hab _).mpr hh.1⟩

end Erdos838

import Conjectures.ArxivProblems.KalaiTriangulations.KalaiMeagherPart03

noncomputable section
open Finset EarIntersectingTriangulations
open scoped Classical
namespace KalaiMeagher
open Finset
variable {n s : ℕ}

theorem turn_cut {f : Chord n} (h0 : f.lo.val = 0) :
    (rotateChord n (n-f.hi.val) f).lo.val = 0 ∧
      (rotateChord n (n-f.hi.val) f).hi.val = n-f.hi.val := by
  have h₀ : (rotateVertex n (n-f.hi.val) f.lo).val = n-f.hi.val := by
    have hi := f.lo_add_pair_le
    rw [turn_vertex f.hi.isLt,ite_eq_right (by omega),h0,Nat.zero_add]
  have h₁ : (rotateVertex n (n-f.hi.val) f.hi).val = 0 := by
    rw [turn_vertex f.hi.isLt,ite_eq_left le_rfl,Nat.sub_self]
  have h := (rotateChord n (n-f.hi.val) f).lo_add_pair_le
  rcases rotate_ordered_ends (n-f.hi.val) f with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb,h₀,h₁] at h
    omega
  · rw [ha,hb,h₀,h₁]
    exact ⟨rfl,rfl⟩

theorem turn_exterior {f d : Chord n} (h0 : f.lo.val = 0) (hne : d ≠ f)
    (hlo : d.lo.val = 0 ∨ f.hi.val ≤ d.lo.val) (hhi : f.hi.val ≤ d.hi.val) :
    let g := rotateChord n (n-f.hi.val) f
    rotateChord n (n-f.hi.val) d ∈ interiorChords
      (embedChord (arcEmbedding (m := g.hi.val+1)
        (by simp : (g.hi.val+1)-1 ≤ g.hi.val) g.hi.isLt)) := by
  dsimp only
  rw [mem_arcChords]
  have hf := (turn_cut h0).2
  rw [hf]
  have hgap := d.lo_add_pair_le
  have hbound := d.hi_add_succ_lt
  have hF := f.lo_add_pair_le
  have hnd : ¬ (d.lo.val = 0 ∧ d.hi.val = f.hi.val) := fun h =>
    hne ((cut_chord_eq h0).mpr ⟨h.1,Fin.ext h.2⟩)
  have hrot := (rotateChord n (n-f.hi.val) d).lo_add_pair_le
  rcases rotate_ordered_ends (n-f.hi.val) d with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rw [ha,hb,turn_vertex f.hi.isLt,turn_vertex f.hi.isLt] at hrot ⊢ <;>
    split_ifs at hrot ⊢ <;> omega

theorem outside_of_inside_range {f d : Chord n} (h0 : f.lo.val = 0)
    (hcross : ¬ ChordsCross d f)
    (hd : d ∉ interiorChords (embedChord (arcEmbedding (m := f.hi.val+1)
      (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt))) :
    (d.lo.val = 0 ∨ f.hi.val ≤ d.lo.val) ∧ f.hi.val ≤ d.hi.val := by
  rw [mem_arcChords] at hd
  unfold ChordsCross at hcross
  have := d.lo_add_pair_le
  omega

theorem inside_restriction {f : Chord n} (h0 : f.lo.val = 0) {T : Triangulation n}
    (hf : f ∈ T.val) :
    ∃ U : Triangulation (f.hi.val+1), ∀ d,
      d ∈ U.val ↔ embedChord (arcEmbedding (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt) d ∈ T.val := by
  obtain ⟨E,hE⟩ := inside_fill_equiv h0 hf
  let U := E.symm ⟨T,insert_subset_iff.mpr ⟨hf,filter_subset _ _⟩⟩
  have hT : (E U).val = T := congrArg Subtype.val (E.apply_symm_apply _)
  refine ⟨U,fun d => ?_⟩
  have he := hE U
  rw [hT] at he
  have hnc : embedChord (arcEmbedding (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt) d ∉
      insert f (cutExterior f T) := by
    rw [cut_inside_complement h0 hf]
    intro hd
    exact (mem_sdiff.mp hd).2 (mem_map.mpr ⟨d,mem_univ _,rfl⟩)
  rw [he,mem_union,or_iff_right hnc,mem_map]
  constructor
  · intro hd
    exact ⟨d,hd,rfl⟩
  · rintro ⟨c,hc,heq⟩
    exact (Function.Embedding.injective _ heq) ▸ hc

theorem card_cut_star_le {f : Chord n} (h₀ : f.lo.val = 0) :
    (earStar n f).card ≤ catalan (f.hi.val-1) * catalan (n - f.hi.val - 1) := by
  let g := rotateChord n (n-f.hi.val) f
  let φ := rotateTriangulation n (n-f.hi.val)
  have ⟨hg,hg'⟩ := turn_cut h₀
  change g.lo.val = 0 at hg
  change g.hi.val = n-f.hi.val at hg'
  let A := {T : Triangulation n // f ∈ T.val}
  let left : A → Triangulation (f.hi.val+1) := fun T =>
    Classical.choose (inside_restriction h₀ T.property)
  let right : A → Triangulation (g.hi.val+1) := fun T =>
    Classical.choose (inside_restriction hg ((mem_rotateTriangulation_iff _ _ _ _).mpr T.property))
  let P := embedChord (arcEmbedding (m := f.hi.val+1)
    (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt)
  let Q := embedChord (arcEmbedding (m := g.hi.val+1)
    (by simp : (g.hi.val+1)-1 ≤ g.hi.val) g.hi.isLt)
  have hL (T : A) (d : Chord (f.hi.val+1)) : d ∈ (left T).val ↔ P d ∈ T.val.val :=
    Classical.choose_spec (inside_restriction h₀ T.property) d
  have hR (T : A) (d : Chord (g.hi.val+1)) : d ∈ (right T).val ↔ Q d ∈ (φ T.val).val :=
    Classical.choose_spec (inside_restriction hg
      ((mem_rotateTriangulation_iff _ _ _ _).mpr T.property)) d
  have hinj : Function.Injective (fun T : A => (left T, right T)) := by
    intro T U h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hsub {T U : A} (hl : left T = left U) (hr : right T = right U) :
        T.val.val ⊆ U.val.val := by
      intro d hd
      by_cases hdf : d = f
      · subst d
        exact U.property
      by_cases hP : d ∈ interiorChords P
      · obtain ⟨c,_,rfl⟩ := mem_map.mp hP
        exact (hL U c).mp (hl ▸ (hL T c).mpr hd)
      have ht := outside_of_inside_range h₀ (T.val.property.2 d hd f T.property) hP
      have hQ : rotateChord n (n-f.hi.val) d ∈ interiorChords Q := turn_exterior h₀ hdf ht.1 ht.2
      obtain ⟨c,_,he⟩ := mem_map.mp hQ
      apply (mem_rotateTriangulation_iff _ _ _ _).mp
      rw [← he]
      exact (hR U c).mp (hr ▸ (hR T c).mpr
        (he.symm ▸ (mem_rotateTriangulation_iff _ _ _ _).mpr hd))
    exact Subtype.ext (Triangulation.ext (Subset.antisymm (hsub h₁ h₂) (hsub h₁.symm h₂.symm)))
  have hb := Fintype.card_le_of_injective _ hinj
  change Fintype.card A ≤ Fintype.card (Triangulation (f.hi.val+1) × Triangulation (g.hi.val+1)) at hb
  rw [Fintype.card_prod,card_triangulation_eq _ (by have := f.lo_add_pair_le; omega),
    card_triangulation_eq _ (by have := g.lo_add_pair_le; omega),polyTriangCount,polyTriangCount] at hb
  unfold A at hb
  rw [Fintype.card_subtype] at hb
  simpa only [earStar,mem_triangulation_iff,hg',show f.hi.val+1-2 = f.hi.val-1 by omega,
    show n-f.hi.val+1-2 = n-f.hi.val-1 by omega] using hb

theorem catalan_transfer_lt {a b : ℕ} (h : a < b) :
    catalan (a+1)*catalan b < catalan a*catalan (b+1) := by
  have hc : (4*a+2)*(b+2) < (a+2)*(4*b+2) := by nlinarith
  have hU := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos (catalan_pos a) (catalan_pos b))
  apply Nat.lt_of_mul_lt_mul_left (a := (a+2)*(b+2))
  calc
    _ = ((a+2)*catalan (a+1))*((b+2)*catalan b) := by ring
    _ = ((4*a+2)*(b+2))*(catalan a*catalan b) := by rw [catalan_recurrence a]; ring
    _ < ((a+2)*(4*b+2))*(catalan a*catalan b) := hU
    _ = ((a+2)*catalan a)*((b+2)*catalan (b+1)) := by rw [catalan_recurrence b]; ring
    _ = _ := by ring

theorem catalan_product_le {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    catalan a*catalan b ≤ catalan (a+b-1) := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    by_cases h0 : a = 0
    · subst a
      simpa only [Nat.zero_add,catalan_one,one_mul] using
        (show catalan b ≤ catalan (1+b-1) by rw [show 1+b-1 = b by omega])
    have ht := (catalan_transfer_lt (a := a) (b := b) (by omega)).le
    have hi := ih (b := b+1) (by omega) (by omega)
    rw [show a+(b+1)-1 = a+1+b-1 by omega] at hi
    exact ht.trans hi

theorem nonEar_star_lt (hn : 4 ≤ n) {f : Chord n} (hf : ¬ IsEar f) :
    (earStar n f).card < catalan (n-3) := by
  let f' := rotateChord n (arcRotation f) f
  have h' (T : Triangulation n) : f ∈ T ↔ f' ∈ rotateTriangulation n (arcRotation f) T :=
    (mem_rotateTriangulation_iff _ _ _ _).symm
  have hc : (earStar n f).card = (earStar n f').card := card_filter_transport _ _ _ h'
  have ⟨hl,hh⟩ := arcRotation_cut f
  have ht := card_cut_star_le hl
  change (earStar n f').card ≤ catalan (f'.hi.val-1)*catalan (n-f'.hi.val-1) at ht
  have hspan : 3 ≤ span f := by
    have h1 := f.lo_add_pair_le
    have h2 := f.hi_add_succ_lt
    unfold IsEar at hf
    unfold span
    omega
  have hd := span_double_le f
  change f'.hi.val = span f at hh
  rw [hh] at ht
  rw [hc]
  refine lt_of_le_of_lt ht ?_
  obtain ⟨a,ha⟩ : ∃ a : ℕ, span f - 1 = a+1 := ⟨span f-2,by omega⟩
  rw [ha]
  refine lt_of_lt_of_le (catalan_transfer_lt (by omega)) ?_
  have hp := catalan_product_le (a := a) (b := n-span f-1+1) (by omega) (by omega)
  rwa [show a+(n-span f-1+1)-1 = n-3 by omega] at hp

def shortChordEmbedding (f : Chord n) : Chord (f.hi.val+1) ↪ Chord n :=
  embedChord (arcEmbedding (by simp) f.hi.isLt)

def turnChord (f : Chord n) : Chord n ≃ Chord n := rotateChord n (n-f.hi.val)

def turnedCut (f : Chord n) : Chord n := turnChord f f

set_option maxHeartbeats 1200000 in
theorem join_at_cut {f : Chord n} (h0 : f.lo.val = 0)
    (L : Triangulation (f.hi.val+1)) (R : Triangulation ((turnedCut f).hi.val+1)) :
    ∃ T : Triangulation n, T.val =
      insert f (L.val.map (shortChordEmbedding f) ∪
        (R.val.map (shortChordEmbedding (turnedCut f))).map (turnChord f).symm.toEmbedding) := by
  let τ := turnChord f
  let g := turnedCut f
  let P := shortChordEmbedding f
  let Q := shortChordEmbedding g
  have hg : g.lo.val = 0 := (turn_cut h0).1
  have hg' : g.hi.val = n-f.hi.val := (turn_cut h0).2
  have hs := f.lo_add_pair_le
  have hwrap := f.hi_add_succ_lt
  let C₁ := L.val.map P
  let C₂ := (R.val.map Q).map τ.symm.toEmbedding
  have hleft (d : Chord n) (hd : d ∈ C₁) : d.hi.val ≤ f.hi.val := by
    have h := mem_arcChords (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt d
    exact by
      have ht := h.mp (map_subset_map.mpr (subset_univ _) hd)
      omega
  have hright (d : Chord n) (hd : d ∈ C₂) :
      (d.lo.val = 0 ∨ f.hi.val ≤ d.lo.val) ∧ f.hi.val ≤ d.hi.val := by
    obtain ⟨d',hd',he⟩ := mem_map.mp hd
    change τ.symm d' = d at he
    have he' : τ d = d' := by rw [← he,Equiv.apply_symm_apply]
    have h := (mem_arcChords (by simp : (g.hi.val+1)-1 ≤ g.hi.val) g.hi.isLt d').mp
      (map_subset_map.mpr (subset_univ _) hd')
    have hbound : (τ d).hi.val ≤ n-f.hi.val := by rw [he']; omega
    have hgap := (τ d).lo_add_pair_le
    have hlo' : (τ d).lo.val ≤ n-f.hi.val := by omega
    have hdgap := d.lo_add_pair_le
    have hh (v : Fin n) (h : (rotateVertex n (n-f.hi.val) v).val ≤ n-f.hi.val) :
        v.val = 0 ∨ f.hi.val ≤ v.val := by
      rw [turn_vertex f.hi.isLt] at h
      split_ifs at h <;> omega
    rcases rotate_ordered_ends (n-f.hi.val) d with h | h
    · have hl := hh d.lo (h.1 ▸ hlo')
      have hh' := hh d.hi (h.2 ▸ hbound)
      exact ⟨hl,by omega⟩
    · have hl := hh d.lo (h.2 ▸ hbound)
      have hh' := hh d.hi (h.1 ▸ hlo')
      exact ⟨hl,by omega⟩
  have hfL : f ∉ C₁ := by
    intro hf'
    have h := (mem_arcChords (by simp : (f.hi.val+1)-1 ≤ f.hi.val) f.hi.isLt f).mp
      (map_subset_map.mpr (subset_univ _) hf')
    omega
  have hfR : f ∉ C₂ := by
    intro h
    obtain ⟨d,hd,he⟩ := mem_map.mp h
    have he' : g = d := by
      change τ.symm d = f at he
      change τ f = d
      rw [← he,Equiv.apply_symm_apply]
    subst d
    have h := (mem_arcChords (by simp : (g.hi.val+1)-1 ≤ g.hi.val) g.hi.isLt g).mp
      (map_subset_map.mpr (subset_univ _) hd)
    omega
  have hdis : Disjoint C₁ C₂ := by
    apply disjoint_left.mpr
    intro d hd hd'
    have hl := hleft d hd
    have hr := hright d hd'
    have hgap := d.lo_add_pair_le
    have he : d = f := (cut_chord_eq h0).mpr ⟨by omega,Fin.ext (by omega)⟩
    exact hfL (he ▸ hd)
  have hncL : ∀ c ∈ C₁, ∀ d ∈ C₁, ¬ ChordsCross c d := by
    intro c hc d hd hcd
    obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
    obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
    exact L.property.2 c' hc' d' hd' ((embed_cross _ _ _).mp hcd)
  have hncR : ∀ c ∈ C₂, ∀ d ∈ C₂, ¬ ChordsCross c d := by
    intro c hc d hd hcd
    obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
    obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hc'
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hd'
    have hcd' := (chordsCross_rotateChord_iff n (n-f.hi.val) _ _).mpr hcd
    change ChordsCross (τ (τ.symm (Q a))) (τ (τ.symm (Q b))) at hcd'
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hcd'
    exact R.property.2 a ha b hb ((embed_cross
      (arcEmbedding (m := g.hi.val+1) (by simp) g.hi.isLt) a b).mp hcd')
  have hncLR (c : Chord n) (hc : c ∈ C₁) (d : Chord n) (hd : d ∈ C₂) :
      ¬ ChordsCross c d := by
    have hl := hleft c hc
    have hr := hright d hd
    unfold ChordsCross
    omega
  have hncF : ∀ c ∈ C₁ ∪ C₂, ¬ ChordsCross c f := by
    intro c hc
    rcases mem_union.mp hc with hl | hr
    · have hc := hleft c hl
      unfold ChordsCross
      omega
    · have hc := hright c hr
      unfold ChordsCross
      omega
  let T : Triangulation n := ⟨insert f (C₁ ∪ C₂), by
    rw [card_insert_of_notMem (fun h => (mem_union.mp h).elim hfL hfR),card_union_of_disjoint hdis]
    simp only [C₁,C₂,card_map,L.property.1,R.property.1]
    change (f.hi.val+1-3) + (g.hi.val+1-3) + 1 = n-3
    rw [hg']
    omega, by
      intro c hc d hd hcd
      rcases mem_insert.mp hc with he | hc <;> rcases mem_insert.mp hd with he' | hd
      · subst c
        subst d
        exact chordsCross_irrefl f hcd
      · subst c
        exact hncF d hd (chordsCross_symm hcd)
      · subst d
        exact hncF c hc hcd
      · rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hd with hd | hd
        · exact hncL c hc d hd hcd
        · exact hncLR c hc d hd hcd
        · exact hncLR d hd c hc (chordsCross_symm hcd)
        · exact hncR c hc d hd hcd⟩
  exact ⟨T,rfl⟩

set_option maxHeartbeats 1400000 in
 
theorem extend_noncrossing :
    ∀ n, 3 ≤ n → ∀ C : Finset (Chord n), (∀ c ∈ C, ∀ d ∈ C, ¬ ChordsCross c d) →
      ∃ T : Triangulation n, C ⊆ T.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn C hC
    by_cases hne : C.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at hne
      obtain ⟨T⟩ := triangulation_nonempty (by omega : 2 ≤ n)
      exact ⟨T,hne ▸ empty_subset _⟩
    obtain ⟨o,ho⟩ := hne
    let ρ := rotateChord n (arcRotation o)
    let f := ρ o
    let A := C.map ρ.toEmbedding
    have hf : f ∈ A := mem_map.mpr ⟨o,ho,rfl⟩
    have hA : ∀ c ∈ A, ∀ d ∈ A, ¬ ChordsCross c d := by
      intro c hc d hd hcd
      obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
      obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
      exact hC c' hc' d' hd' ((chordsCross_rotateChord_iff _ _ _ _).mp hcd)
    have h0 : f.lo.val = 0 := (arcRotation_cut o).1
    let τ := rotateChord n (n-f.hi.val)
    let g := τ f
    have hg : g.lo.val = 0 := (turn_cut h0).1
    have hg' : g.hi.val = n-f.hi.val := (turn_cut h0).2
    have hs := f.lo_add_pair_le
    have hwrap := f.hi_add_succ_lt
    let e : Fin (f.hi.val+1) ↪o Fin n := arcEmbedding (by simp) f.hi.isLt
    let e' : Fin (g.hi.val+1) ↪o Fin n := arcEmbedding (by simp) g.hi.isLt
    let P := embedChord e
    let Q := embedChord e'
    let B := A.map τ.toEmbedding
    have hB : ∀ c ∈ B, ∀ d ∈ B, ¬ ChordsCross c d := by
      intro c hc d hd hcd
      obtain ⟨c',hc',rfl⟩ := mem_map.mp hc
      obtain ⟨d',hd',rfl⟩ := mem_map.mp hd
      exact hA c' hc' d' hd' ((chordsCross_rotateChord_iff _ _ _ _).mp hcd)
    obtain ⟨L,hL⟩ := ih (f.hi.val+1) (by omega) (by omega) (restrictChords P A)
      (fun c hc d hd hcd => hA (P c) (mem_filter.mp hc).2 (P d) (mem_filter.mp hd).2
        ((embed_cross e c d).mpr hcd))
    obtain ⟨R,hR⟩ := ih (g.hi.val+1) (by omega) (by omega) (restrictChords Q B)
      (fun c hc d hd hcd => hB (Q c) (mem_filter.mp hc).2 (Q d) (mem_filter.mp hd).2
        ((embed_cross e' c d).mpr hcd))
    obtain ⟨T,hT⟩ := join_at_cut h0 L R
    change T.val = insert f (L.val.map P ∪ (R.val.map Q).map τ.symm.toEmbedding) at hT
    have hAT : A ⊆ T.val := by
      intro d hd
      rw [hT]
      by_cases he : d = f
      · exact he.symm ▸ mem_insert_self _ _
      by_cases hP : d ∈ interiorChords P
      · obtain ⟨c,_,hc⟩ := mem_map.mp hP
        have hmem : c ∈ restrictChords P A := mem_filter.mpr ⟨mem_univ _,hc.symm ▸ hd⟩
        exact mem_insert_of_mem (mem_union_left _ (mem_map.mpr ⟨c,hL hmem,hc⟩))
      have h := outside_of_inside_range h0 (hA d hd f hf) hP
      have hQ : τ d ∈ interiorChords Q := turn_exterior h0 he h.1 h.2
      obtain ⟨c,_,hc⟩ := mem_map.mp hQ
      have hdB : τ d ∈ B := mem_map.mpr ⟨d,hd,rfl⟩
      have hmem : c ∈ restrictChords Q B := mem_filter.mpr ⟨mem_univ _,hc.symm ▸ hdB⟩
      have hMap : τ d ∈ R.val.map Q := mem_map.mpr ⟨c,hR hmem,hc⟩
      have hBack : d ∈ (R.val.map Q).map τ.symm.toEmbedding :=
        mem_map.mpr ⟨τ d,hMap,τ.symm_apply_apply d⟩
      exact mem_insert_of_mem (mem_union_right _ hBack)
    let Φ := rotateTriangulation n (arcRotation o)
    refine ⟨Φ.symm T,?_⟩
    intro d hd
    have hrot : ρ d ∈ (Φ (Φ.symm T)).val := by
      rw [Equiv.apply_symm_apply]
      exact hAT (mem_map.mpr ⟨d,hd,rfl⟩)
    exact (mem_rotateTriangulation_iff n (arcRotation o) d (Φ.symm T)).mp hrot

theorem crosses_ear_at_tip (hn : 4 ≤ n) (d : Chord n) (v : Fin n) :
    ChordsCross d (earChord n hn v) ↔ d.lo = v ∨ d.hi = v := by
  let k := n-v.val+1
  have hval : (rotateVertex n k v).val = 1 := by
    rw [rotateVertex_apply,cyclicShift_val]
    rw [show v.val+k = n+1 by dsimp [k]; have := v.isLt; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hl,hh⟩ := earChord_interior_vals hn (rotateVertex n k v) (by omega) (by omega)
  rw [← chordsCross_rotateChord_iff n k, rotateChord_earChord]
  let c := rotateChord n k d
  have hgap := c.lo_add_pair_le
  change ChordsCross c (earChord n hn (rotateVertex n k v)) ↔ _
  unfold ChordsCross
  rw [hl,hh,hval]
  have hi : d.lo = v ↔ (rotateVertex n k d.lo).val = (rotateVertex n k v).val := by
    rw [← Fin.ext_iff,(rotateVertex n k).injective.eq_iff]
  have hi' : d.hi = v ↔ (rotateVertex n k d.hi).val = (rotateVertex n k v).val := by
    rw [← Fin.ext_iff,(rotateVertex n k).injective.eq_iff]
  rw [hi,hi',hval]
  have he := rotate_ordered_ends k d
  change (c.lo = rotateVertex n k d.lo ∧ c.hi = rotateVertex n k d.hi) ∨
    (c.lo = rotateVertex n k d.hi ∧ c.hi = rotateVertex n k d.lo) at he
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [← ha,← hb] <;> omega

def CrossTriangle (s n a b : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < s ∧ s < y ∧ y < n ∧ s < z ∧ z < n ∧ y ≠ z ∧
    x ≠ a ∧ y ≠ a ∧ z ≠ a ∧ (x = b ∨ y = b ∨ z = b)

theorem choose_cross_triangle {s n a b : ℕ} (hs : 3 ≤ s) (hsn : s+s ≤ n)
    (ha : 0 < a ∧ a < n ∧ a ≠ s) (hb : 0 < b ∧ b < n ∧ b ≠ s)
    (hne : a ≠ b) (hna : ¬ Adj a b) :
    CrossTriangle s n a b ∨ CrossTriangle s n b a := by
  have choose (a b : ℕ) (hb : 0 < b ∧ b < n ∧ b ≠ s)
      (hne : a ≠ b) (h : s+3 < n ∨ a ≤ s) : CrossTriangle s n a b := by
    have hx : ∃ x : ℕ, 0 < x ∧ x < s ∧ x ≠ a ∧ (b < s → x=b) := by
      by_cases hb' : b < s
      · exact ⟨b,hb.1,hb',hne.symm,fun _ => rfl⟩
      · by_cases h1 : a = 1
        · exact ⟨2,by omega,by omega,by omega,by omega⟩
        · exact ⟨1,by omega,by omega,Ne.symm h1,by omega⟩
    have hy : ∃ y : ℕ, s < y ∧ y < n ∧ y ≠ a ∧ (s < b → y=b) := by
      by_cases hb' : s < b
      · exact ⟨b,hb',hb.2.1,hne.symm,fun _ => rfl⟩
      · by_cases h1 : a = s+1
        · exact ⟨s+2,by omega,by omega,by omega,by omega⟩
        · exact ⟨s+1,by omega,by omega,Ne.symm h1,by omega⟩
    obtain ⟨x,hxl,hxr,hxa,hxb⟩ := hx
    obtain ⟨y,hyl,hyr,hya,hyb⟩ := hy
    have hz : ∃ z : ℕ, s < z ∧ z < n ∧ z ≠ a ∧ y ≠ z := by
      by_cases h1 : a ≠ s+1 ∧ y ≠ s+1
      · exact ⟨s+1,by omega,by omega,h1.1.symm,h1.2⟩
      by_cases h2 : a ≠ s+2 ∧ y ≠ s+2
      · exact ⟨s+2,by omega,by omega,h2.1.symm,h2.2⟩
      exact ⟨s+3,by omega,by omega,by omega,by omega⟩
    obtain ⟨z,hzl,hzr,hza,hyz⟩ := hz
    exact ⟨x,y,z,hxl,hxr,hyl,hyr,hzl,hzr,hyz,hxa,hya,hza,
      if hb' : b < s then Or.inl (hxb hb') else Or.inr (Or.inl (hyb (by omega)))⟩
  by_cases h : s+3 < n ∨ a ≤ s
  · exact Or.inl (choose a b hb hne h)
  unfold Adj at hna
  exact Or.inr (choose b a ha hne.symm (Or.inr (by omega)))

theorem extend_cross_triangle {f : Chord n} (h0 : f.lo.val = 0) (hn : 4 ≤ n)
    {a b : Fin n} (h : CrossTriangle f.hi.val n a.val b.val) :
    ∃ T : Triangulation n, ∃ c ∈ T.val, ∃ d ∈ T.val,
      ChordsCross c f ∧ ChordsCross d f ∧ c.hi ≠ d.hi ∧
      earChord n hn a ∈ T.val ∧ earChord n hn b ∉ T.val := by
  obtain ⟨x,y,z,hx,hxs,hy,hyn,hz,hzn,hyz,hxa,hya,hza,hb⟩ := h
  let c : Chord n := ⟨⟨x,by omega⟩,⟨y,hyn⟩,by dsimp; omega,by dsimp; omega⟩
  let d : Chord n := ⟨⟨x,by omega⟩,⟨z,hzn⟩,by dsimp; omega,by dsimp; omega⟩
  have hca : ¬ ChordsCross c (earChord n hn a) := by
    rw [crosses_ear_at_tip hn,Fin.ext_iff,Fin.ext_iff]
    exact fun h => h.elim hxa hya
  have hda : ¬ ChordsCross d (earChord n hn a) := by
    rw [crosses_ear_at_tip hn,Fin.ext_iff,Fin.ext_iff]
    exact fun h => h.elim hxa hza
  have hcd : ¬ ChordsCross c d := by unfold ChordsCross; dsimp [c,d]; omega
  have hC : ∀ p ∈ ({c,d,earChord n hn a} : Finset (Chord n)),
      ∀ q ∈ ({c,d,earChord n hn a} : Finset (Chord n)), ¬ ChordsCross p q := by
    intro p hp q hq
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first | exact chordsCross_irrefl _ | exact hca | exact hda | exact hcd |
      exact fun h => hca (chordsCross_symm h) | exact fun h => hda (chordsCross_symm h) |
      exact fun h => hcd (chordsCross_symm h)
  obtain ⟨T,hT⟩ := extend_noncrossing n (by omega) _ hC
  have hcT := hT (mem_insert_self c _)
  have hdT := hT (mem_insert_of_mem (mem_insert_self d _))
  refine ⟨T,c,hcT,d,hdT,?_,?_,?_,hT (by simp),?_⟩
  · exact Or.inr ⟨h0 ▸ hx,hxs,hy⟩
  · exact Or.inr ⟨h0 ▸ hx,hxs,hz⟩
  · exact fun he => hyz (congrArg Fin.val he)
  · intro he
    rcases hb with h | h | h
    · exact T.property.2 c hcT _ he ((crosses_ear_at_tip hn _ _).mpr (Or.inl (Fin.ext h)))
    · exact T.property.2 c hcT _ he ((crosses_ear_at_tip hn _ _).mpr (Or.inr (Fin.ext h)))
    · exact T.property.2 d hdT _ he ((crosses_ear_at_tip hn _ _).mpr (Or.inr (Fin.ext h)))

theorem cover_other_vertices {m : ℕ} {k : Fin m} (hk : 0 < k.val)
    (hk' : k.val+1 < m) :
    ∃ C : Finset (Chord m), (∀ c ∈ C, ∀ d ∈ C, ¬ ChordsCross c d) ∧
      ∀ v : Fin m, 0 < v.val → v.val+1 < m → v ≠ k → ∃ c ∈ C, c.lo = v ∨ c.hi = v := by
  let C := (univ : Finset (Chord m)).filter (fun d =>
    (k.val = 1 ∧ d.lo.val = 0) ∨
    (2 ≤ k.val ∧ ((1 ≤ d.lo.val ∧ d.lo.val < k.val ∧ d.hi.val = k.val+1) ∨
                 (d.lo.val = 1 ∧ k.val+1 ≤ d.hi.val))))
  refine ⟨C,?_,?_⟩
  · intro c hc d hd
    have hc' := (mem_filter.mp hc).2
    have hd' := (mem_filter.mp hd).2
    unfold ChordsCross
    omega
  · intro v hv hv' hne
    have hne' : v.val ≠ k.val := fun he => hne (Fin.ext he)
    by_cases h1 : k.val = 1
    · let d : Chord m := ⟨⟨0,by omega⟩,v,by dsimp; omega,by dsimp; omega⟩
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨h1,rfl⟩⟩,Or.inr rfl⟩
    by_cases hlt : v.val < k.val
    · let d : Chord m := ⟨v,⟨k.val+1,hk'⟩,by dsimp; omega,by dsimp; omega⟩
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨by omega,Or.inl ⟨hv,hlt,rfl⟩⟩⟩,Or.inl rfl⟩
    · let d : Chord m := ⟨⟨1,by omega⟩,v,by dsimp; omega,by dsimp; omega⟩
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨by omega,Or.inr ⟨rfl,by dsimp [d]; omega⟩⟩⟩,Or.inr rfl⟩

theorem support (hs : 3 ≤ s) {S : Record} (hS : S ∈ records s) :
    0 < u s S ↔ S.Nonempty := by
  refine ⟨u_pos_nonempty hs,?_⟩
  rintro ⟨i,hi⟩
  have hbound := (mem_records.mp hS).1
  have hstab := (mem_records.mp hS).2
  have hi' := mem_positions.mp (hbound hi)
  have hn : 4 ≤ s+1 := by omega
  let V := (univ : Finset (Fin (s+1))).filter (fun v => v.val ∉ S)
  let e := V.orderEmbOfFin (k := V.card) rfl
  have he (v : Fin V.card) : (e v).val ∉ S := (mem_filter.mp (V.orderEmbOfFin_mem rfl v)).2
  have hpre (v : Fin (s+1)) (hv : v.val ∉ S) : ∃ j : Fin V.card, e j = v := by
    change v ∈ Set.range e
    rw [range_orderEmbOfFin]
    exact mem_filter.mpr ⟨mem_univ _,hv⟩
  let low : Fin (s+1) := ⟨0,by omega⟩
  let high : Fin (s+1) := ⟨s,by omega⟩
  obtain ⟨l,hl⟩ := hpre low (fun h => by have := mem_positions.mp (hbound h); dsimp [low] at this; omega)
  obtain ⟨r,hr⟩ := hpre high (fun h => by have := mem_positions.mp (hbound h); dsimp [high] at this; omega)
  have hindex (v : Fin V.card) (hv : 0 < (e v).val) (hv' : (e v).val < s) :
      0 < v.val ∧ v.val+1 < V.card := by
    have h₁ : e l < e v := by rw [hl]; exact hv
    have h₂ : e v < e r := by rw [hr]; exact hv'
    have hl' := e.lt_iff_lt.mp h₁
    have hr' := e.lt_iff_lt.mp h₂
    have := r.isLt
    change l.val < v.val at hl'
    change v.val < r.val at hr'
    omega
  obtain ⟨j,hjl,hjr,hji⟩ : ∃ j : ℕ, 1 ≤ j ∧ j < s ∧ Adj i j := by
    by_cases h : i = 1
    · exact ⟨2,by omega,by omega,Or.inl (by omega)⟩
    · exact ⟨i-1,by omega,by omega,Or.inr (by omega)⟩
  let a : Fin (s+1) := ⟨j,by omega⟩
  obtain ⟨k,hk⟩ := hpre a (fun h => stable_not_adj hstab hi h hji)
  obtain ⟨hkl,hkr⟩ := hindex k (by rw [hk]; exact hjl) (by rw [hk]; exact hjr)
  obtain ⟨C,hC,hcover⟩ := cover_other_vertices hkl hkr
  let ears := (univ : Finset (Chord (s+1))).filter (fun d =>
    ∃ i ∈ S, earChord (s+1) hn (cyclicShift i 0) = d)
  have htip (i : ℕ) (hi : i ∈ S) : (cyclicShift i (0 : Fin (s+1))).val = i := by
    have hh := mem_positions.mp (hbound hi)
    simp [cyclicShift_val,Nat.mod_eq_of_lt (by omega : i < s+1)]
  have hcross (c : Chord V.card) (d : Chord (s+1)) (hd : d ∈ ears) :
      ¬ ChordsCross (embedChord e c) d := by
    obtain ⟨k,hk,rfl⟩ := (mem_filter.mp hd).2
    rw [crosses_ear_at_tip hn]
    intro hh
    have h (v : Fin V.card) (heq : e v = cyclicShift k 0) : False := by
      apply he v
      rwa [heq,htip k hk]
    exact hh.elim (h c.lo) (h c.hi)
  have hncall : ∀ c ∈ ears ∪ C.map (embedChord e), ∀ d ∈ ears ∪ C.map (embedChord e),
      ¬ ChordsCross c d := by
    intro c hc d hd hc'
    rcases mem_union.mp hc with h | h <;> rcases mem_union.mp hd with h' | h'
    · obtain ⟨i,hi,rfl⟩ := (mem_filter.mp h).2
      obtain ⟨j,hj,rfl⟩ := (mem_filter.mp h').2
      have i' := mem_positions.mp (hbound hi)
      have j' := mem_positions.mp (hbound hj)
      exact stable_not_adj hstab hi hj
        ((offset_ears_cross_iff hn i'.1 (by omega) j'.1 (by omega)).mp hc')
    · obtain ⟨d',_,rfl⟩ := mem_map.mp h'
      exact hcross d' _ h (chordsCross_symm hc')
    · obtain ⟨c',_,rfl⟩ := mem_map.mp h
      exact hcross c' _ h' hc'
    · obtain ⟨c',hcC,rfl⟩ := mem_map.mp h
      obtain ⟨d',hdC,rfl⟩ := mem_map.mp h'
      exact hC c' hcC d' hdC ((embed_cross e c' d').mp hc')
  obtain ⟨T,hT⟩ := extend_noncrossing (s+1) (by omega) _ hncall
  have hsub : S ⊆ tips s 0 T := by
    intro v hv
    exact mem_filter.mpr ⟨hbound hv,hn,hT (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,v,hv,rfl⟩))⟩
  have heq : tips s 0 T = S := by
    refine Subset.antisymm ?_ hsub
    intro v hv
    by_contra hnv
    have htv : Stable (tips s 0 T) := (mem_records.mp (tips_mem (s := s) hn (by omega) 0 T)).2
    have hnp : v ≠ j := fun heq => stable_not_adj htv (hsub hi) hv (heq.symm ▸ hji)
    obtain ⟨hvp,_,hEar⟩ := mem_filter.mp hv
    have hpos := mem_positions.mp hvp
    have hval : (cyclicShift v (0 : Fin (s+1))).val = v := by
      simp [cyclicShift_val,Nat.mod_eq_of_lt (by omega : v < s+1)]
    obtain ⟨t,ht⟩ := hpre (cyclicShift v 0) (by rwa [hval])
    have htneq : t ≠ k := by
      intro h
      have hvk : e t = a := by rw [h,hk]
      have hh := congrArg Fin.val (ht.symm.trans hvk)
      exact hnp (by simpa only [hval,a] using hh)
    obtain ⟨htl,htr⟩ := hindex t (by rw [ht,hval]; exact hpos.1) (by rw [ht,hval]; exact hpos.2)
    obtain ⟨d,hd,hv⟩ := hcover t htl htr htneq
    have hD := hT (mem_union_right _ (mem_map.mpr ⟨d,hd,rfl⟩))
    apply T.property.2 _ hD _ hEar
    apply (crosses_ear_at_tip hn _ _).mpr
    exact hv.elim (fun h => Or.inl ((congrArg e h).trans ht))
      (fun h => Or.inr ((congrArg e h).trans ht))
  have hp : 0 < countAt s s S := card_pos.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,heq⟩⟩
  unfold u
  exact_mod_cast hp

theorem choose_shortest {E : Finset (Chord n)} (hne : ∃ f ∈ E, ¬ IsEar f) :
    ∃ f, Shortest E f := by
  obtain ⟨d, hd, hne'⟩ := hne
  have h : (E.filter fun c => ¬ IsEar c).Nonempty := ⟨d, mem_filter.mpr ⟨hd,hne'⟩⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image _ span h
  exact ⟨f, (mem_filter.mp hf).1, (mem_filter.mp hf).2,
    fun c hc hnc => hmin c (mem_filter.mpr ⟨hc, hnc⟩)⟩

structure Step (n : ℕ) where
  hn : 4 ≤ n
  E : Finset (Chord n)
  ears : allEars n hn ⊆ E
  F : Family n
  opt : Maximum E F
  f : Chord n
  shortest : Shortest E f

def tickets (s : ℕ) (ij : ℕ × ℕ) : ℤ :=
  let i := ij.1
  let j := ij.2
  p s i * (if i = 1 ∨ i+1 = s then 6
           else if s = 4 then 3
           else if j = 1 ∨ j+1 = s then 4
           else if i = 2 ∨ i+2 = s then 2 else 3)

theorem tickets_pos (s : ℕ) (ij : ℕ × ℕ) : 0 < tickets s ij := by
  unfold tickets p
  dsimp
  split_ifs <;> decide

theorem sum_second_choice {i : ℕ} (hi : i ∈ positions s) (f : ℕ × ℕ → ℤ) :
    (∑ ij ∈ (choices s).filter (fun ij => ij.2 = i), f ij) =
      ∑ j ∈ (positions s).filter (Adj i), f (j,i) := by
  refine sum_nbij' Prod.fst (fun j => (j,i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hab
    have hh := mem_filter.mp hab
    rcases hh.2 with rfl
    exact mem_filter.mpr ⟨(mem_choices.mp hh.1).1, (mem_choices.mp hh.1).2.2.symm⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_choices.mpr
      ⟨(mem_filter.mp hj).1, hi, (mem_filter.mp hj).2.symm⟩, rfl⟩
  · rintro ⟨a,b⟩ hab
    have he := (mem_filter.mp hab).2
    dsimp at he
    subst i
    rfl
  · intro j hj; rfl
  · rintro ⟨a,b⟩ hab
    have he := (mem_filter.mp hab).2
    dsimp at he
    subst i
    rfl

theorem ticket_marginals (hs : 3 ≤ s) {i : ℕ} (hi : i ∈ positions s) :
    (∑ ij ∈ (choices s).filter (fun ij => ij.1 = i), tickets s ij) = 6*p s i ∧
    (if s ≤ 12 then 12 else 16) ≤ 
      ∑ ij ∈ (choices s).filter (fun ij => ij.2 = i), tickets s ij := by
  rw [sum_first_choice hi, sum_second_choice hi, neighbors]
  have hpos := mem_positions.mp hi
  have hd : i-1 ≠ i+1 := by omega
  have hp (i : ℕ) : p s i = 3 ∨ p s i = 4 := by unfold p; split_ifs <;> simp
  by_cases hl : i = 1
  · have hN : ({i-1, i+1} : Record) ∩ positions s = {i+1} := by
      ext j
      simp only [mem_inter, mem_insert, mem_singleton, mem_positions]
      omega
    rw [hN, sum_singleton, sum_singleton]
    simp only [tickets, hl, p, true_or, ite_true]
    split_ifs <;> simp_all
  by_cases hr : i+1 = s
  · have hN : ({i-1, i+1} : Record) ∩ positions s = {i-1} := by
      ext j
      simp only [mem_inter, mem_insert, mem_singleton, mem_positions]
      omega
    rw [hN, sum_singleton, sum_singleton]
    unfold tickets p
    dsimp only
    split_ifs <;> omega
  have hN : ({i-1, i+1} : Record) ∩ positions s = {i-1,i+1} := by
    apply inter_eq_left.mpr
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    simp only [mem_positions]
    omega
  rw [hN, sum_pair hd, sum_pair hd]
  constructor
  · simp only [tickets, p, hl, hr, or_self, ite_false]
    split_ifs <;> omega
  · simp only [tickets, p]
    split_ifs <;> omega

def keep (s : ℕ) (M : Finset Record) (ij : ℕ × ℕ) (S : Record) : Prop :=
  ij.1 ∈ S ∨ ij.2 ∈ exits s M S

theorem keep_disjoint (s : ℕ) (M : Finset Record) (S : Record) (ij : ℕ × ℕ)
    (hij : ij ∈ choices s) : ¬ (ij.1 ∈ S ∧ ij.2 ∈ exits s M S) := by
  rintro ⟨hi, hj⟩
  have ht := (mem_filter.mp (mem_filter.mp hj).1).2.2
  exact stable_not_adj ht (mem_insert_of_mem hi) (mem_insert_self _ _)
    (mem_choices.mp hij).2.2

theorem selected_tickets (hs : 3 ≤ s) (M : Finset Record) {S : Record}
    (hS : S ∈ records s) :
    6 * mass s S + (if s ≤ 12 then 12 else 16) * (exits s M S).card ≤ 
      ∑ ij ∈ (choices s).filter (fun ij => keep s M ij S), tickets s ij := by
  have hsplit : ((choices s).filter (fun ij => keep s M ij S)) =
      ((choices s).filter (fun ij => ij.1 ∈ S)) ∪
      ((choices s).filter (fun ij => ij.2 ∈ exits s M S)) := by
    ext ij
    rw [mem_union]
    constructor
    · intro hj
      obtain ⟨hj, hk⟩ := mem_filter.mp hj
      rcases hk with hi | hi
      · exact Or.inl (mem_filter.mpr ⟨hj, hi⟩)
      · exact Or.inr (mem_filter.mpr ⟨hj, hi⟩)
    · rintro (hj | hj)
      · exact mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inl (mem_filter.mp hj).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inr (mem_filter.mp hj).2⟩
  have hdisj : Disjoint ((choices s).filter (fun ij => ij.1 ∈ S))
      ((choices s).filter (fun ij => ij.2 ∈ exits s M S)) :=
    disjoint_left.mpr fun ij hi hj => keep_disjoint s M S ij (mem_filter.mp hi).1
      ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  rw [hsplit, sum_union hdisj, ← sum_fiberwise_eq_sum_filter _ _ Prod.fst,
    ← sum_fiberwise_eq_sum_filter _ _ Prod.snd, mass, Finset.mul_sum]
  apply add_le_add
  · apply le_of_eq
    exact sum_congr rfl fun i hi => (ticket_marginals hs ((mem_records.mp hS).1 hi)).1.symm
  · calc
      _ = ∑ j ∈ exits s M S, (if s ≤ 12 then (12 : ℤ) else 16) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_comm _ _
      _ ≤ _ := sum_le_sum fun j hj =>
        (ticket_marginals hs (mem_filter.mp (mem_filter.mp hj).1).1).2

theorem local_average (hs : 3 ≤ s) (hpath : PathBound s)
    {M : Finset Record} (hM : M ⊆ records s) :
    (6 * total s) * (∑ S ∈ M, u s S) ≤ 
    ∑ ij ∈ choices s, tickets s ij * (∑ S ∈ M.filter (keep s M ij), w s S) := by
  have hw (S : Record) : 0 ≤ w s S := Int.natCast_nonneg _
  have hbound := hpath M hM
  simp only [excess, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hbound
  have hjoin : (6 * total s) * (∑ S ∈ M, u s S) ≤ 
      ∑ S ∈ M, (6 * mass s S + (if s ≤ 12 then 12 else 16) * (exits s M S).card) * w s S := by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum]
    split_ifs at hbound ⊢ <;> linarith
  refine hjoin.trans ?_
  calc
    _ ≤ ∑ S ∈ M, (∑ ij ∈ (choices s).filter (fun ij => keep s M ij S), tickets s ij) * w s S :=
      sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (selected_tickets hs M (hM hS)) (hw S)
    _ = _ := by
      simp only [sum_filter, Finset.mul_sum, Finset.sum_mul, ite_mul, mul_ite, zero_mul, mul_zero]
      rw [sum_comm]

namespace Step
variable (D : Step n)

abbrev len := span D.f

theorem len_ge : 3 ≤ D.len := by
  have h := D.shortest.2.1
  have h1 := D.f.lo_add_pair_le
  have h2 := D.f.hi_add_succ_lt
  unfold IsEar at h
  unfold len span
  omega

def Partner (A B : Triangulation n) : Prop :=
  A ≠ B ∧ D.f ∈ A.val ∧ D.f ∈ B.val ∧
    ∀ d ∈ D.E, d ∈ A.val → d ∈ B.val → d = D.f

def Marked (A : Triangulation n) : Prop := ∃ B ∈ D.F, D.Partner A B

def exteriors : Finset (Finset (Chord n)) :=
  (D.F.filter fun T => D.f ∈ T.val).image (exterior D.f)

def markedAt (W : Finset (Chord n)) : Finset Record :=
  (D.F.filter fun T => D.Marked T ∧ exterior D.f T = W).image (recOf D.f)

def original (W : Finset (Chord n)) (S : Record) : Family n :=
  univ.filter fun T => D.f ∈ T.val ∧ exterior D.f T = W ∧ recOf D.f T = S

def enlarged (W : Finset (Chord n)) (S : Record) : Family n :=
  univ.filter fun T => W ⊆ T.val ∧ recOf D.f T = S

def chosen (ij : ℕ × ℕ) : Family n :=
  D.F.filter fun T => D.Marked T ∧
    keep D.len (D.markedAt (exterior D.f T)) ij (recOf D.f T)

def outcome (ij : ℕ × ℕ) : Family n :=
  (D.F.filter fun T => ¬ D.Marked T) ∪
  (D.chosen ij).biUnion (fun T => D.enlarged (exterior D.f T) (recOf D.f T))

theorem len_lt : D.len < n := by
  have h := D.f.hi.isLt
  unfold len span
  omega

theorem rec_valid (T : Triangulation n) : recOf D.f T ∈ records D.len :=
  tips_mem D.hn D.len_lt _ T

theorem Marked.has_f {D : Step n} {A : Triangulation n} (h : D.Marked A) : D.f ∈ A.val := by
  obtain ⟨_, _, ab⟩ := h
  exact ab.2.1

theorem Partner.symm {D : Step n} {A B : Triangulation n} (h : D.Partner A B) : D.Partner B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun c hc cb ca => h.2.2.2 c hc ca cb⟩

theorem record_ear {T : Triangulation n} {i : ℕ} (hi : i ∈ recOf D.f T) :
    earChord n D.hn (cyclicShift i (start D.f)) ∈ T.val :=
  let ⟨_, _, h⟩ := mem_filter.mp hi
  h

theorem ear_allowed (i : ℕ) : earChord n D.hn (cyclicShift i (start D.f)) ∈ D.E :=
  D.ears (earChord_mem_allEars _ _ _)

theorem ear_ne_cut (i : ℕ) : earChord n D.hn (cyclicShift i (start D.f)) ≠ D.f := by
  intro he
  exact D.shortest.2.1 (he ▸ (isEar_iff_mem_allEars D.hn _).mpr (earChord_mem_allEars _ _ _))

theorem allowed_mem_iff {T : Triangulation n} (hf : D.f ∈ T.val)
    {d : Chord n} (hd : d ∈ D.E) (hne : d ≠ D.f) :
    d ∈ T.val ↔ d ∈ exterior D.f T ∨
      ∃ i ∈ recOf D.f T, earChord n D.hn (cyclicShift i (start D.f)) = d := by
  constructor
  · intro hT
    by_cases hi : shortInterior D.f d.lo ∨ shortInterior D.f d.hi
    · obtain ⟨i,hi,he⟩ := short_side_ear D.hn D.shortest hd (T.property.2 d hT D.f hf) hi
      exact Or.inr ⟨i,ear_mem_record D.hn hi (he.symm ▸ hT),he⟩
    · exact Or.inl (mem_filter.mpr ⟨hT,hne,fun h => hi (Or.inl h),fun h => hi (Or.inr h)⟩)
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact (mem_filter.mp h).1
    · exact D.record_ear hi

theorem retain_allowed {A B : Triangulation n} (hfa : D.f ∈ A.val)
    (hv : exterior D.f A ⊆ B.val) (hr : recOf D.f A ⊆ recOf D.f B)
    {d : Chord n} (hd : d ∈ D.E) (hne : d ≠ D.f) (ha : d ∈ A.val) : d ∈ B.val := by
  rcases (D.allowed_mem_iff hfa hd hne).mp ha with hv' | ⟨i,hi,rfl⟩
  · exact hv hv'
  · exact D.record_ear (hr hi)

theorem allowed_in_old {A B : Triangulation n} (ha : D.f ∈ A.val)
    (hW : exterior D.f A ⊆ B.val) (hrec : recOf D.f B ⊆ recOf D.f A) {d : Chord n}
    (hd : d ∈ D.E) (hb : d ∈ B.val) (hne : d ≠ D.f) (hnc : ¬ ChordsCross d D.f) :
    d ∈ A.val := by
  by_cases hi : shortInterior D.f d.lo ∨ shortInterior D.f d.hi
  · obtain ⟨i,hi,he⟩ := short_side_ear D.hn D.shortest hd hnc hi
    exact he ▸ D.record_ear (hrec (ear_mem_record D.hn hi (he.symm ▸ hb)))
  · exact exterior_chord_determined (by have := D.hn; omega) hW hb hne
      (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) ha

theorem enlarged_original_of_cut {A B : Triangulation n} (ha : D.f ∈ A.val)
    (hb : D.f ∈ B.val) (he : B ∈ D.enlarged (exterior D.f A) (recOf D.f A)) :
    B ∈ D.original (exterior D.f A) (recOf D.f A) := by
  obtain ⟨hW,hrec⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,hb,
    exterior_eq_of_contains (by have := D.hn; omega) hW ha,hrec⟩

theorem marked_valid (W : Finset (Chord n)) : D.markedAt W ⊆ records D.len := by
  intro S hS
  obtain ⟨T, _, rfl⟩ := mem_image.mp hS
  exact D.rec_valid T

theorem filling_counts {W : Finset (Chord n)} (hW : W ∈ D.exteriors)
    {S : Record} (_hS : S ∈ records D.len) :
    ((D.original W S).card : ℤ) = u D.len S ∧
    ((D.enlarged W S).card : ℤ) = w D.len S := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hW
  have ha := (mem_filter.mp hA).2
  let f := rotateChord n (arcRotation D.f) D.f
  let φ := rotateTriangulation n (arcRotation D.f)
  have hfa : f ∈ (φ A).val := (mem_rotateTriangulation_iff _ _ _ _).mpr ha
  have ⟨h₀,hlen⟩ := arcRotation_cut D.f
  change f.lo.val = 0 at h₀
  change f.hi.val = D.len at hlen
  obtain ⟨hc,hd⟩ := cut_counts h₀ D.hn (hlen.symm ▸ D.len_ge) hfa S
  rw [hlen] at hc hd
  have hW' (T : Triangulation n) :
      cutExterior f (φ A) ⊆ (φ T).val ↔ exterior D.f A ⊆ T.val := by
    rw [← cutExterior_rotation D.f A]
    constructor
    · intro h d hd
      exact (mem_rotateTriangulation_iff _ _ _ _).mp (h (mem_map.mpr ⟨d,hd,rfl⟩))
    · intro h d hd
      obtain ⟨c,hc,rfl⟩ := mem_map.mp hd
      exact (mem_rotateTriangulation_iff _ _ _ _).mpr (h hc)
  have htip (T : Triangulation n) : tips D.len (origin (by have := D.hn; omega)) (φ T) =
      recOf D.f T := tips_rotation D.hn D.f T
  have horig : (D.original (exterior D.f A) S).card =
      (univ.filter fun T : Triangulation n => insert f (cutExterior f (φ A)) ⊆ T.val ∧
        tips D.len (origin (by have := D.hn; omega)) T = S).card := by
    unfold original
    apply card_filter_transport φ
    intro T
    rw [insert_subset_iff,hW' T,htip T]
    have htf : f ∈ (φ T).val ↔ D.f ∈ T.val := mem_rotateTriangulation_iff _ _ _ _
    rw [htf]
    constructor
    · rintro ⟨hf,he,hr⟩
      exact ⟨⟨hf, he ▸ filter_subset _ _⟩,hr⟩
    · rintro ⟨⟨hf,he⟩,hr⟩
      exact ⟨hf,exterior_eq_of_contains (by have := D.hn; omega) he ha,hr⟩
  have henlarged : (D.enlarged (exterior D.f A) S).card =
      (univ.filter fun T : Triangulation n => cutExterior f (φ A) ⊆ T.val ∧
        tips D.len (origin (by have := D.hn; omega)) T = S).card := by
    unfold enlarged
    exact card_filter_transport φ _ _ (fun T => by rw [hW' T,htip T])
  rw [horig,henlarged]
  exact ⟨hc,hd⟩

theorem rec_nonempty {T : Triangulation n} (hT : T ∈ D.F) (hf : D.f ∈ T.val) :
    (recOf D.f T).Nonempty := by
  have hW : exterior D.f T ∈ D.exteriors :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hT, hf⟩)
  have hcount := (D.filling_counts hW (D.rec_valid T)).1
  have hpos : (0 : ℤ) < ((D.original (exterior D.f T) (recOf D.f T)).card : ℤ) := by
    exact_mod_cast card_pos.mpr (⟨T, mem_filter.mpr ⟨mem_univ _, hf, rfl, rfl⟩⟩ :
      (D.original (exterior D.f T) (recOf D.f T)).Nonempty)
  rw [hcount] at hpos
  exact u_pos_nonempty D.len_ge hpos

theorem larger_records {A : Triangulation n} (hA : A ∈ D.F) (hf : D.f ∈ A.val)
    {R : Record} (_hR : R ∈ records D.len) (hle : recOf D.f A ⊆ R) :
    D.original (exterior D.f A) R ⊆ D.F := by
  intro B hB
  obtain ⟨hbf,hbe,hbr⟩ := (mem_filter.mp hB).2
  have hlift : exterior D.f A ⊆ B.val := hbe ▸ filter_subset _ _
  have hrec : recOf D.f A ⊆ recOf D.f B := hbr ▸ hle
  have hpair (T : Triangulation n) (hT : T ∈ D.F) :
      ∃ d ∈ D.E, d ∈ B.val ∧ d ∈ T.val := by
    by_cases ht : D.f ∈ T.val
    · exact ⟨D.f,D.shortest.1,hbf,ht⟩
    have hne : A ≠ T := fun he => ht (he ▸ hf)
    obtain ⟨d,hd,ha,ht'⟩ := D.opt.1 A hA T hT hne
    have hdf : d ≠ D.f := fun he => ht (he ▸ ht')
    exact ⟨d,hd,D.retain_allowed hf hlift hrec hd hdf ha,ht'⟩
  by_contra hnot
  have hmeet : MeetsOn D.E (insert B D.F) := by
    intro T hT U hU hne
    simp only [mem_insert] at hT hU
    rcases hT with he | hT <;> rcases hU with he' | hU
    · exact (hne (he.trans he'.symm)).elim
    · subst T
      exact hpair U hU
    · subst U
      obtain ⟨d,hd,ha,hb⟩ := hpair T hT
      exact ⟨d,hd,hb,ha⟩
    · exact D.opt.1 T hT U hU hne
  have hle := D.opt.2 _ hmeet
  rw [card_insert_of_notMem hnot] at hle
  omega

theorem marking_constant {A B : Triangulation n} (ha : A ∈ D.F) (hb : B ∈ D.F)
    (hfa : D.f ∈ A.val) (hfb : D.f ∈ B.val)
    (hv : exterior D.f A = exterior D.f B) (hr : recOf D.f A = recOf D.f B) :
    D.Marked A ↔ D.Marked B := by
  have htransfer {A B : Triangulation n} (ha : A ∈ D.F) (hfa : D.f ∈ A.val)
      (hfb : D.f ∈ B.val) (hv : exterior D.f A = exterior D.f B)
      (hr : recOf D.f A = recOf D.f B) (hma : D.Marked A) : D.Marked B := by
    obtain ⟨C,hC,hp⟩ := hma
    have hne : B ≠ C := by
      intro he
      subst C
      obtain ⟨i,hi⟩ := D.rec_nonempty ha hfa
      exact D.ear_ne_cut i
        (hp.2.2.2 _ (D.ear_allowed i) (D.record_ear hi) (D.record_ear (hr ▸ hi)))
    refine ⟨C,hC,hne,hfb,hp.2.2.1,?_⟩
    intro d hd hdb hdc
    by_contra he
    have hW : exterior D.f B ⊆ A.val := hv.symm ▸ filter_subset _ _
    exact he (hp.2.2.2 _ hd (D.retain_allowed hfb hW hr.ge hd he hdb) hdc)
  exact ⟨htransfer ha hfa hfb hv hr,htransfer hb hfb hfa hv.symm hr.symm⟩

theorem partners_have_second_tip {A B : Triangulation n} (ha : A ∈ D.F) (hb : B ∈ D.F)
    (hab : D.Partner A B) {j : ℕ}
    (hj : j ∈ exits D.len (D.markedAt (exterior D.f A)) (recOf D.f A)) :
    j ∈ recOf D.f B := by
  have hj' := (mem_filter.mp hj).1
  have hm := (mem_filter.mp hj).2
  have hR := move_record (D.rec_valid A) hj'
  have hW : exterior D.f A ∈ D.exteriors :=
    mem_image_of_mem _ (mem_filter.mpr ⟨ha,hab.2.1⟩)
  have hu := (support D.len_ge hR).mpr ⟨j,mem_insert_self _ _⟩
  rw [← (D.filling_counts hW hR).1] at hu
  obtain ⟨T,hT⟩ := card_pos.mp (by exact_mod_cast hu)
  obtain ⟨hf,hv,hr⟩ := (mem_filter.mp hT).2
  have htF := D.larger_records ha hab.2.1 hR (subset_insert _ _) hT
  by_contra hn
  have htB : T ≠ B := by
    intro he; subst T
    exact hn (hr ▸ mem_insert_self _ _)
  have hp : D.Partner T B := by
    refine ⟨htB,hf,hab.2.2.1,?_⟩
    intro d hd ht hdb
    by_contra hne
    apply hne
    apply hab.2.2.2 d hd _ hdb
    apply (D.allowed_mem_iff hab.2.1 hd hne).mpr
    rcases (D.allowed_mem_iff hf hd hne).mp ht with h | ⟨i,hi,he⟩
    · exact Or.inl (hv ▸ h)
    · rcases mem_insert.mp (hr ▸ hi) with rfl | hi'
      · have hjpos := (mem_filter.mp hj').1
        exact (hn (ear_mem_record D.hn hjpos (he.symm ▸ hdb))).elim
      · exact Or.inr ⟨i,hi',he⟩
  exact hm (mem_image.mpr ⟨T,mem_filter.mpr ⟨htF,⟨B,hb,hp⟩,hv⟩,hr⟩)

theorem no_selected_partners {ij : ℕ × ℕ} (hij : ij ∈ choices D.len)
    {A B : Triangulation n} (ha : A ∈ D.chosen ij) (hb : B ∈ D.chosen ij) :
    ¬ D.Partner A B := by
  intro hp
  obtain ⟨haF, _, hka⟩ := mem_filter.mp ha
  obtain ⟨hbF, _, hkb⟩ := mem_filter.mp hb
  have hsecondA : ij.2 ∉ recOf D.f A := by
    rcases hka with hi | hj
    · exact fun hj => stable_not_adj (mem_records.mp (D.rec_valid A)).2 hi hj
        (mem_choices.mp hij).2.2
    · exact (mem_filter.mp (mem_filter.mp hj).1).2.1
  have hsecondB : ij.2 ∉ recOf D.f B := by
    rcases hkb with hi | hj
    · exact fun hj => stable_not_adj (mem_records.mp (D.rec_valid B)).2 hi hj
        (mem_choices.mp hij).2.2
    · exact (mem_filter.mp (mem_filter.mp hj).1).2.1
  rcases hka with ha' | ha'
  · rcases hkb with hb' | hb'
    · let e := earChord n D.hn (cyclicShift ij.1 (start D.f))
      have he : e ∈ allEars n D.hn := earChord_mem_allEars _ _ _
      have h := hp.2.2.2 e (D.ears he) (D.record_ear ha') (D.record_ear hb')
      exact D.shortest.2.1 (h ▸ (isEar_iff_mem_allEars D.hn e).mpr he)
    · exact hsecondA (D.partners_have_second_tip hbF haF (Partner.symm hp) hb')
  · exact hsecondB (D.partners_have_second_tip haF hbF hp ha')

theorem extra_absent {A B : Triangulation n} (_ha : A ∈ D.F) (hm : D.Marked A)
    (hb : B ∈ D.enlarged (exterior D.f A) (recOf D.f A)) (hf : D.f ∉ B.val) :
    B ∉ D.F := by
  intro hbF
  obtain ⟨C,hC,hp⟩ := hm
  have hne : B ≠ C := fun h => hf (h ▸ hp.2.2.1)
  obtain ⟨d,hd,hdb,hdc⟩ := D.opt.1 B hbF C hC hne
  have hdf : d ≠ D.f := fun h => hf (h ▸ hdb)
  obtain ⟨hW,hrec⟩ := (mem_filter.mp hb).2
  exact hdf (hp.2.2.2 _ hd
    (D.allowed_in_old hp.2.1 hW hrec.le hd hdb hdf (C.property.2 d hdc D.f hp.2.2.1)) hdc)

def Source (ij : ℕ × ℕ) (T A : Triangulation n) : Prop :=
  (A = T ∧ ¬ D.Marked A) ∨
    (A ∈ D.chosen ij ∧ T ∈ D.enlarged (exterior D.f A) (recOf D.f A))

theorem outcome_source {ij : ℕ × ℕ} {T : Triangulation n} (ht : T ∈ D.outcome ij) :
    ∃ A ∈ D.F, D.Source ij T A := by
  rcases mem_union.mp ht with hu | hs
  · exact ⟨T,(mem_filter.mp hu).1,Or.inl ⟨rfl,(mem_filter.mp hu).2⟩⟩
  · obtain ⟨A,ha,hf⟩ := mem_biUnion.mp hs
    exact ⟨A,(mem_filter.mp ha).1,Or.inr ⟨ha,hf⟩⟩

theorem source_retains {ij : ℕ × ℕ} {T A : Triangulation n} (ha : D.Source ij T A)
    {d : Chord n} (hd : d ∈ D.E.erase D.f) (hda : d ∈ A.val) : d ∈ T.val := by
  rcases ha with ⟨rfl,_⟩ | ⟨hc,he⟩
  · exact hda
  · obtain ⟨hW,hr⟩ := (mem_filter.mp he).2
    exact D.retain_allowed (Marked.has_f (mem_filter.mp hc).2.1) hW hr.ge
      (mem_erase.mp hd).2 (mem_erase.mp hd).1 hda

theorem outcome_valid {ij : ℕ × ℕ} (hij : ij ∈ choices D.len) :
    MeetsOn (D.E.erase D.f) (D.outcome ij) := by
  intro T ht U hu hne
  obtain ⟨A,hA,ha⟩ := D.outcome_source ht
  obtain ⟨B,hB,hb⟩ := D.outcome_source hu
  by_cases he : A = B
  · subst B
    have hchosen : A ∈ D.chosen ij := by
      rcases ha with ⟨hat,han⟩ | ⟨hc,_⟩
      · rcases hb with ⟨hau,_⟩ | ⟨hc,_⟩
        · exact (hne (hat.symm.trans hau)).elim
        · exact (han (mem_filter.mp hc).2.1).elim
      · exact hc
    obtain ⟨i,hi⟩ := D.rec_nonempty hA (Marked.has_f (mem_filter.mp hchosen).2.1)
    refine ⟨_,mem_erase.mpr ⟨D.ear_ne_cut i,D.ear_allowed i⟩,?_⟩
    exact ⟨D.source_retains ha (mem_erase.mpr ⟨D.ear_ne_cut i,D.ear_allowed i⟩) (D.record_ear hi),
      D.source_retains hb (mem_erase.mpr ⟨D.ear_ne_cut i,D.ear_allowed i⟩) (D.record_ear hi)⟩
  have hnp : ¬ D.Partner A B := by
    intro hp
    rcases ha with ⟨_,ha'⟩ | ⟨ha',_⟩
    · exact ha' ⟨B,hB,hp⟩
    · rcases hb with ⟨_,hb'⟩ | ⟨hb',_⟩
      · exact hb' ⟨A,hA,hp.symm⟩
      · exact D.no_selected_partners hij ha' hb' hp
  have hshare : ∃ d ∈ D.E.erase D.f, d ∈ A.val ∧ d ∈ B.val := by
    by_contra hn
    have hall (d : Chord n) (hd : d ∈ D.E) (hda : d ∈ A.val) (hdb : d ∈ B.val) :
        d = D.f := by
      by_contra hdf
      exact hn ⟨d,mem_erase.mpr ⟨hdf,hd⟩,hda,hdb⟩
    obtain ⟨d,hd,hda,hdb⟩ := D.opt.1 A hA B hB he
    have hd' := hall d hd hda hdb
    exact hnp ⟨he,hd' ▸ hda,hd' ▸ hdb,hall⟩
  obtain ⟨d,hd,hda,hdb⟩ := hshare
  exact ⟨d,hd,D.source_retains ha hd hda,D.source_retains hb hd hdb⟩

theorem exterior_mem_exteriors {A : Triangulation n} (hA : A ∈ D.F) (hAf : D.f ∈ A.val) :
    exterior D.f A ∈ D.exteriors :=
  mem_image_of_mem _ (mem_filter.mpr ⟨hA,hAf⟩)

theorem enlarged_has_exterior {W : Finset (Chord n)} (hW : W ∈ D.exteriors)
    {S : Record} {T : Triangulation n} (ht : T ∈ D.enlarged W S) :
    exterior D.f T = W := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hW
  exact exterior_eq_of_contains (by have := D.hn; omega) (mem_filter.mp ht).2.1 (mem_filter.mp hA).2

theorem original_subset_enlarged (W : Finset (Chord n)) (S : Record) :
    D.original W S ⊆ D.enlarged W S := by
  intro T ht
  obtain ⟨hf,hW,hS⟩ := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _,hW ▸ filter_subset _ _,hS⟩

theorem original_marked {W : Finset (Chord n)} {S : Record} (hS : S ∈ D.markedAt W)
    {T : Triangulation n} (hT : T ∈ D.original W S) : T ∈ D.F ∧ D.Marked T := by
  obtain ⟨A,hAm,rfl⟩ := mem_image.mp hS
  obtain ⟨hA,hm,hW⟩ := mem_filter.mp hAm
  have hl := D.larger_records hA (Marked.has_f hm) (D.rec_valid A) Subset.rfl (hW.symm ▸ hT)
  obtain ⟨hf,hw,hr⟩ := (mem_filter.mp hT).2
  exact ⟨hl,(D.marking_constant hA hl (Marked.has_f hm) hf (hW.trans hw.symm) hr.symm).mp hm⟩

theorem card_classes (C : Finset (Chord n) → Finset Record)
    (G : Finset (Chord n) → Record → Family n)
    (hG : ∀ W S, G W S ⊆ D.enlarged W S) :
    ((D.exteriors.biUnion fun W => (C W).biUnion (G W)).card : ℤ) =
      ∑ W ∈ D.exteriors, ∑ S ∈ C W, ((G W S).card : ℤ) := by
  have hdis (W : Finset (Chord n)) :
      ((C W : Finset Record) : Set Record).PairwiseDisjoint (G W) := by
    intro S hs S' hs' hne
    apply disjoint_left.mpr
    intro T ht ht'
    exact hne (((mem_filter.mp (hG W S ht)).2.2).symm.trans
      (mem_filter.mp (hG W S' ht')).2.2)
  have hout : (D.exteriors : Set (Finset (Chord n))).PairwiseDisjoint
      (fun W => (C W).biUnion (G W)) := by
    intro W hw W' hw' hne
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨S,_,hS⟩ := mem_biUnion.mp ht
    obtain ⟨S',_,hS'⟩ := mem_biUnion.mp ht'
    exact hne ((D.enlarged_has_exterior hw (hG W S hS)).symm.trans
      (D.enlarged_has_exterior hw' (hG W' S' hS')))
  rw [card_biUnion hout, Nat.cast_sum]
  exact sum_congr rfl fun W _ => by rw [card_biUnion (hdis W), Nat.cast_sum]

theorem outcome_counts {ij : ℕ × ℕ} (_hij : ij ∈ choices D.len) :
    ((D.outcome ij).card : ℤ) - D.F.card =
      ∑ W ∈ D.exteriors,
        ((∑ S ∈ (D.markedAt W).filter (keep D.len (D.markedAt W) ij), w D.len S) -
         ∑ S ∈ D.markedAt W, u D.len S) := by

  let kept := fun W => (D.markedAt W).filter (keep D.len (D.markedAt W) ij)
  let marked := D.exteriors.biUnion fun W => (D.markedAt W).biUnion (D.original W)
  let added := D.exteriors.biUnion fun W => (kept W).biUnion (D.enlarged W)
  let unmarked := D.F.filter fun T => ¬ D.Marked T
  have hF : D.F = unmarked ∪ marked := by
    ext T
    constructor
    · intro ht
      by_cases hm : D.Marked T
      · refine mem_union_right _ (mem_biUnion.mpr ⟨exterior D.f T,
          D.exterior_mem_exteriors ht (Marked.has_f hm),mem_biUnion.mpr ⟨recOf D.f T,?_,?_⟩⟩)
        · exact mem_image_of_mem _ (mem_filter.mpr ⟨ht,hm,rfl⟩)
        · exact mem_filter.mpr ⟨mem_univ _,Marked.has_f hm,rfl,rfl⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,hm⟩)
    · intro ht
      rcases mem_union.mp ht with h | h
      · exact (mem_filter.mp h).1
      · obtain ⟨W,_,hW⟩ := mem_biUnion.mp h
        obtain ⟨S,hS,hT⟩ := mem_biUnion.mp hW
        exact (D.original_marked hS hT).1
  have hout : D.outcome ij = unmarked ∪ added := by
    unfold outcome
    congr 1
    ext T
    constructor
    · intro ht
      obtain ⟨A,hA,hT⟩ := mem_biUnion.mp ht
      obtain ⟨haf,hm,hk⟩ := mem_filter.mp hA
      refine mem_biUnion.mpr ⟨exterior D.f A,D.exterior_mem_exteriors haf (Marked.has_f hm),
        mem_biUnion.mpr ⟨recOf D.f A,?_,hT⟩⟩
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨haf,hm,rfl⟩),hk⟩
    · intro ht
      obtain ⟨W,_,hw⟩ := mem_biUnion.mp ht
      obtain ⟨S,hk,hT⟩ := mem_biUnion.mp hw
      obtain ⟨hS,hk⟩ := mem_filter.mp hk
      obtain ⟨A,ha,hr⟩ := mem_image.mp hS
      obtain ⟨hA,hm,hW⟩ := mem_filter.mp ha
      refine mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨hA,hm,?_⟩,?_⟩
      · simpa only [hW,hr] using hk
      · simpa only [hW,hr] using hT
  have hdF : Disjoint unmarked marked := by
    apply disjoint_left.mpr
    intro T hu hm
    obtain ⟨W,_,hW⟩ := mem_biUnion.mp hm
    obtain ⟨S,hS,ht⟩ := mem_biUnion.mp hW
    exact (mem_filter.mp hu).2 (D.original_marked hS ht).2
  have hdout : Disjoint unmarked added := by
    apply disjoint_left.mpr
    intro T hu hm
    obtain ⟨W,_,hW⟩ := mem_biUnion.mp hm
    obtain ⟨S,hS,ht⟩ := mem_biUnion.mp hW
    have hs := (mem_filter.mp hS).1
    obtain ⟨A,hA,hr⟩ := mem_image.mp hs
    obtain ⟨hA,ha,hv⟩ := mem_filter.mp hA
    have ht' : T ∈ D.enlarged (exterior D.f A) (recOf D.f A) := by simpa only [hv,hr] using ht
    by_cases hf : D.f ∈ T.val
    · have hO := D.enlarged_original_of_cut (Marked.has_f ha) hf ht'
      rw [hv,hr] at hO
      exact (mem_filter.mp hu).2 (D.original_marked hs hO).2
    · exact D.extra_absent hA ha ht' hf (mem_filter.mp hu).1
  have hcF : (marked.card : ℤ) = ∑ W ∈ D.exteriors, ∑ S ∈ D.markedAt W, u D.len S := by
    rw [show marked = _ from rfl, D.card_classes D.markedAt D.original D.original_subset_enlarged]
    exact sum_congr rfl fun W hW => sum_congr rfl fun S hS =>
      (D.filling_counts hW (D.marked_valid W hS)).1
  have hcout : (added.card : ℤ) = ∑ W ∈ D.exteriors, ∑ S ∈ kept W, w D.len S := by
    rw [show added = _ from rfl, D.card_classes kept D.enlarged (fun _ _ => Subset.rfl)]
    exact sum_congr rfl fun W hW => sum_congr rfl fun S hS =>
      (D.filling_counts hW (D.marked_valid W (mem_filter.mp hS).1)).2
  rw [hF,hout,card_union_of_disjoint hdF,card_union_of_disjoint hdout]
  push_cast
  rw [hcF,hcout,sum_sub_distrib]
  dsimp only [kept]
  omega

theorem average (hpath : PathBound D.len) :
    (∑ ij ∈ choices D.len, tickets D.len ij * (D.F.card : ℤ)) ≤ 
      ∑ ij ∈ choices D.len, tickets D.len ij * ((D.outcome ij).card : ℤ) := by
  have htotal : ∑ ij ∈ choices D.len, tickets D.len ij = 6 * total D.len := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := positions D.len)
      (fun ij hij => (mem_choices.mp hij).1), total, mass, Finset.mul_sum]
    exact sum_congr rfl fun i hi => (ticket_marginals D.len_ge hi).1
  have hW (W : Finset (Chord n)) (hW : W ∈ D.exteriors) :
      0 ≤ ∑ ij ∈ choices D.len, tickets D.len ij *
        ((∑ S ∈ (D.markedAt W).filter (keep D.len (D.markedAt W) ij), w D.len S) -
         ∑ S ∈ D.markedAt W, u D.len S) := by
    have h := local_average D.len_ge hpath (D.marked_valid W)
    simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, htotal]
    omega
  rw [← sub_nonneg, ← sum_sub_distrib]
  calc
    0 ≤ ∑ W ∈ D.exteriors, ∑ ij ∈ choices D.len, tickets D.len ij *
        ((∑ S ∈ (D.markedAt W).filter (keep D.len (D.markedAt W) ij), w D.len S) -
          ∑ S ∈ D.markedAt W, u D.len S) := sum_nonneg hW
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ij hij
      rw [← mul_sub, D.outcome_counts hij, Finset.mul_sum]

theorem equality_of_sizes (hpath : PathBound D.len)
    (hle : ∀ ij ∈ choices D.len, (D.outcome ij).card ≤ D.F.card) :
    ∀ ij ∈ choices D.len, (D.outcome ij).card = D.F.card := by
  intro ij hij
  by_contra ne
  have strict := lt_of_le_of_ne (hle ij hij) ne
  apply (D.average hpath).not_gt
  apply Finset.sum_lt_sum
  · intro x hx
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle x hx) (tickets_pos _ _).le
  · exact ⟨ij, hij, mul_lt_mul_of_pos_left (by exact_mod_cast strict) (tickets_pos _ _)⟩

def TwoEnds (T : Triangulation n) : Prop :=
  ∃ c ∈ T.val, ∃ d ∈ T.val, ChordsCross c D.f ∧ ChordsCross d D.f ∧
    ∃ v ∈ ({c.lo, c.hi} : Finset (Fin n)), ∃ w' ∈ ({d.lo, d.hi} : Finset (Fin n)),
      ¬ shortInterior D.f v ∧ ¬ shortInterior D.f w' ∧ v ≠ w'

theorem no_two_ends_of_exterior {A T : Triangulation n} (hA : D.f ∈ A.val)
    (hW : exterior D.f A ⊆ T.val) : ¬ D.TwoEnds T := by
  let f := rotateChord n (arcRotation D.f) D.f
  let φ := rotateTriangulation n (arcRotation D.f)
  have hf : f ∈ (φ A).val := (mem_rotateTriangulation_iff _ _ _ _).mpr hA
  obtain ⟨h₀,hlen⟩ := arcRotation_cut D.f
  change f.lo.val = 0 at h₀
  change f.hi.val = D.len at hlen
  obtain ⟨a,ha,han,hz,hs⟩ := outside_apex h₀ hf
  have hw : cutExterior f (φ A) ⊆ (φ T).val := by
    rw [← cutExterior_rotation D.f A]
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hd
    exact (mem_rotateTriangulation_iff _ _ _ _).mpr (hW hc)
  have hends (d : Chord n) (hd : d ∈ T.val) (hc : ChordsCross d D.f) {v : Fin n}
      (hv : v ∈ ({d.lo,d.hi} : Finset (Fin n))) (hvout : ¬ shortInterior D.f v) :
      offset D.f v = a := by
    let c := rotateChord n (arcRotation D.f) d
    have hcT : c ∈ (φ T).val := (mem_rotateTriangulation_iff _ _ _ _).mpr hd
    have hc₁ : ChordsCross c f :=
      (chordsCross_rotateChord_iff _ _ _ _).mpr hc
    have hc₂ : 0 < c.lo.val ∧ c.lo.val < f.hi.val ∧ f.hi.val < c.hi.val := by
      unfold ChordsCross at hc₁
      omega
    obtain ⟨h1,h2⟩ := exterior_apex_constraints hz hs (fun b hb => (φ T).property.2 c hcT b (hw hb))
    have hc₃ : c.hi.val = a := by omega
    have hlr := arcRotation_ends D.f d
    change (c.lo.val = offset D.f d.lo ∧ c.hi.val = offset D.f d.hi) ∨
      (c.lo.val = offset D.f d.hi ∧ c.hi.val = offset D.f d.lo) at hlr
    simp only [mem_insert,mem_singleton] at hv
    have hlo : 0 < c.lo.val ∧ c.lo.val < D.len := ⟨hc₂.1, hlen ▸ hc₂.2.1⟩
    rcases hlr with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hv with rfl | rfl
    · exact (hvout (by unfold shortInterior; rw [← h₁]; exact hlo)).elim
    · exact h₂.symm.trans hc₃
    · exact h₂.symm.trans hc₃
    · exact (hvout (by unfold shortInterior; rw [← h₁]; exact hlo)).elim
  rintro ⟨c,hc,d,hd,hcf,hdf,v,hv,w,hwv,hvo,hwo,hne⟩
  apply hne
  apply (rotateVertex n (arcRotation D.f)).injective
  apply Fin.ext
  rw [arcRotation_vertex,arcRotation_vertex,hends c hc hcf hv hvo,hends d hd hdf hwv hwo]

theorem two_ends_original {ij : ℕ × ℕ} (_hij : ij ∈ choices D.len)
    {T : Triangulation n} (hT : T ∈ D.outcome ij) (ht : D.TwoEnds T) :
    T ∈ D.F ∧ D.f ∉ T.val := by
  have ht' := ht
  obtain ⟨c,hc,_,_,hcf,_⟩ := ht'
  have hnf : D.f ∉ T.val := fun hf => T.property.2 c hc D.f hf hcf
  refine ⟨?_,hnf⟩
  rcases mem_union.mp hT with h | h
  · exact (mem_filter.mp h).1
  · obtain ⟨A,hA,hB⟩ := mem_biUnion.mp h
    exact (D.no_two_ends_of_exterior (Marked.has_f (mem_filter.mp hA).2.1)
      (mem_filter.mp hB).2.1 ht).elim

theorem separating_triangulation {c d : Chord n}
    (hc : IsEar c) (hd : IsEar d) (hne : c ≠ d) (hcd : ¬ ChordsCross c d)
    (hcf : ¬ ChordsCross c D.f) (hdf : ¬ ChordsCross d D.f) :
    ∃ T : Triangulation n, D.TwoEnds T ∧
      ((c ∈ T.val ∧ d ∉ T.val) ∨ (d ∈ T.val ∧ c ∉ T.val)) := by
  let ρ := rotateChord n (arcRotation D.f)
  let φ := rotateTriangulation n (arcRotation D.f)
  let f := ρ D.f
  have ⟨h₀,hlen⟩ := arcRotation_cut D.f
  change f.lo.val = 0 at h₀
  change f.hi.val = span D.f at hlen
  have hn5 : 5 ≤ n := by
    have hs : 3 ≤ span D.f := D.len_ge
    have hn := span_double_le D.f
    omega
  have htip (d : Chord n) (he : IsEar d) : ∃ v : Fin n, earChord n D.hn v = ρ d := by
    have hh : IsEar (ρ d) := (span_eq_two _).mp
      ((rotate_span (arcRotation D.f) d).trans ((span_eq_two _).mpr he))
    obtain ⟨v,_,hv⟩ := mem_image.mp ((isEar_iff_mem_allEars D.hn _).mp hh)
    exact ⟨v,hv⟩
  obtain ⟨a,ha⟩ := htip c hc
  obtain ⟨b,hb⟩ := htip d hd
  have hstrict (p : Chord n) (v : Fin n) (he : earChord n D.hn v = ρ p)
      (hv : ¬ ChordsCross p D.f) : 0 < v.val ∧ v.val < n ∧ v.val ≠ f.hi.val := by
    have hh : ¬ ChordsCross f (earChord n D.hn v) := by
      rw [he]
      exact fun hn => hv (chordsCross_symm ((chordsCross_rotateChord_iff _ _ _ _).mp hn))
    rw [crosses_ear_at_tip] at hh
    simp only [Fin.ext_iff,h₀] at hh
    exact ⟨by omega,v.isLt,by omega⟩
  have hna : ¬ Adj a.val b.val := by
    intro hh
    have hc₁ : ChordsCross (earChord n D.hn a) (earChord n D.hn b) := by
      apply (chordsCross_earChord_iff hn5 _ _).mpr
      have hne' : a ≠ b := fun h => hne (ρ.injective (ha.symm.trans (h ▸ hb)))
      by_cases hl : a.val < b.val
      · exact (cyclicAdj_iff_val hl).mpr (Or.inl (by unfold Adj at hh; omega))
      · have hr : b.val < a.val := by
          have hab := fun h => hne' (Fin.ext h)
          omega
        exact cyclicAdj_symm ((cyclicAdj_iff_val hr).mpr (Or.inl (by unfold Adj at hh; omega)))
    rw [ha,hb] at hc₁
    exact hcd ((chordsCross_rotateChord_iff _ _ _ _).mp hc₁)
  have hnab : a.val ≠ b.val := fun h => hne (ρ.injective
    (ha.symm.trans ((Fin.ext h : a = b) ▸ hb)))
  have hg := choose_cross_triangle (hlen.symm ▸ D.len_ge)
    (hlen.symm ▸ span_double_le D.f) (hstrict c a ha hcf) (hstrict d b hb hdf) hnab hna
  have hex : ∃ T : Triangulation n, (∃ x ∈ T.val, ∃ y ∈ T.val,
      ChordsCross x f ∧ ChordsCross y f ∧ x.hi ≠ y.hi) ∧
      ((ρ c ∈ T.val ∧ ρ d ∉ T.val) ∨ (ρ d ∈ T.val ∧ ρ c ∉ T.val)) := by
    rcases hg with h | h
    · obtain ⟨T,x,hx,y,hy,hxf,hyf,hxy,hac,hbd⟩ := extend_cross_triangle h₀ D.hn h
      exact ⟨T,⟨x,hx,y,hy,hxf,hyf,hxy⟩,Or.inl ⟨ha ▸ hac,hb ▸ hbd⟩⟩
    · obtain ⟨T,x,hx,y,hy,hxf,hyf,hxy,hbd,hac⟩ := extend_cross_triangle h₀ D.hn h
      exact ⟨T,⟨x,hx,y,hy,hxf,hyf,hxy⟩,Or.inr ⟨hb ▸ hbd,ha ▸ hac⟩⟩
  obtain ⟨T,⟨x,hx,y,hy,hxf,hyf,hxy⟩,hT⟩ := hex
  have hmem (k : Chord n) : k ∈ (φ.symm T).val ↔ ρ k ∈ T.val := by
    rw [← show ρ k ∈ (φ (φ.symm T)).val ↔ k ∈ (φ.symm T).val from
      mem_rotateTriangulation_iff _ _ _ _,Equiv.apply_symm_apply]
  obtain ⟨p,rfl⟩ := ρ.surjective x
  obtain ⟨q,rfl⟩ := ρ.surjective y
  have hent (k : Chord n) (h : ChordsCross (ρ k) f) :
      ∃ v ∈ ({k.lo,k.hi} : Finset (Fin n)), ¬ shortInterior D.f v ∧
        rotateVertex n (arcRotation D.f) v = (ρ k).hi := by
    have h' : f.hi.val < (ρ k).hi.val := by unfold ChordsCross at h; omega
    rcases rotate_ordered_ends (arcRotation D.f) k with ⟨_,he⟩ | ⟨_,he⟩
    · refine ⟨k.hi,mem_insert_of_mem (mem_singleton_self _),?_,he.symm⟩
      unfold shortInterior
      rw [← arcRotation_vertex,← he,← hlen]
      exact fun h => (not_lt_of_gt h') h.2
    · refine ⟨k.lo,mem_insert_self _ _,?_,he.symm⟩
      unfold shortInterior
      rw [← arcRotation_vertex,← he,← hlen]
      exact fun h => (not_lt_of_gt h') h.2
  obtain ⟨v,hv,hvo,hve⟩ := hent p hxf
  obtain ⟨w,hw,hwo,hwe⟩ := hent q hyf
  have hne' : v ≠ w := fun h => hxy (hve.symm.trans (h ▸ hwe))
  refine ⟨φ.symm T,⟨p,(hmem p).mpr hx,q,(hmem q).mpr hy,
    (chordsCross_rotateChord_iff _ _ _ _).mp hxf,(chordsCross_rotateChord_iff _ _ _ _).mp hyf,
    v,hv,w,hw,hvo,hwo,hne'⟩,?_⟩
  simpa only [hmem] using hT

theorem choice_exists_of_pos {i : ℕ} (hi : i ∈ positions D.len) :
    ∃ j : ℕ, (i,j) ∈ choices D.len := by
  have hp := mem_positions.mp hi
  by_cases h : i+1 < D.len
  · exact ⟨i+1, mem_choices.mpr ⟨hi, mem_positions.mpr ⟨by omega, h⟩, Or.inl rfl⟩⟩
  · have hs := D.len_ge
    exact ⟨i-1, mem_choices.mpr ⟨hi, mem_positions.mpr ⟨by omega, by omega⟩, Or.inr (by omega)⟩⟩

theorem choices_nonempty : (choices D.len).Nonempty := by
  obtain ⟨j, hj⟩ := D.choice_exists_of_pos (i := 1) (mem_positions.mpr ⟨by decide,
    by have := D.len_ge; omega⟩)
  exact ⟨(1,j), hj⟩

theorem chosen_mem_outcome {ij : ℕ × ℕ} {T : Triangulation n}
    (h : T ∈ D.chosen ij) : T ∈ D.outcome ij :=
  mem_union_right _ (mem_biUnion.mpr ⟨T, h,
    mem_filter.mpr ⟨mem_univ _, filter_subset _ _, rfl⟩⟩)

theorem outcome_cover : D.F ⊆ (choices D.len).biUnion D.outcome := by
  intro T hT
  apply mem_biUnion.mpr
  by_cases hm : D.Marked T
  · obtain ⟨i, hi⟩ := D.rec_nonempty hT (Marked.has_f hm)
    obtain ⟨j, hj⟩ := D.choice_exists_of_pos ((mem_records.mp (D.rec_valid T)).1 hi)
    exact ⟨(i,j), hj, D.chosen_mem_outcome (mem_filter.mpr ⟨hT, hm, Or.inl hi⟩)⟩
  obtain ⟨ij, hij⟩ := D.choices_nonempty
  exact ⟨ij, hij, mem_union_left _ (mem_filter.mpr ⟨hT, hm⟩)⟩

theorem common_star (hpath : PathBound D.len) (hrich : catalan (n-3) ≤ D.F.card)
    (hs : ∀ ij ∈ choices D.len, FullStar (D.outcome ij)) :
    FullStar D.F := by
  obtain ⟨ij, hij⟩ := D.choices_nonempty
  by_cases hmarked : ∃ T ∈ D.F, D.Marked T
  swap
  · have he : D.outcome ij = D.F := by
      ext T
      simp only [outcome, chosen, mem_union, mem_filter, mem_biUnion]
      constructor
      · rintro (⟨ht, _⟩ | ⟨A, ⟨ha, hm, _⟩, _⟩)
        · exact ht
        · exact (hmarked ⟨A, ha, hm⟩).elim
      · exact fun ht => Or.inl ⟨ht, fun hm => hmarked ⟨T, ht, hm⟩⟩
    exact he ▸ hs ij hij
  obtain ⟨T, hT, hfT⟩ : ∃ T ∈ D.F, D.f ∉ T.val := by
    by_contra! hh
    have hsub : D.F ⊆ earStar n D.f := fun T hT => mem_filter.mpr ⟨mem_univ _, hh T hT⟩
    exact (nonEar_star_lt D.hn D.shortest.2.1).not_ge (hrich.trans (card_le_card hsub))
  have hall (x : ℕ × ℕ) : T ∈ D.outcome x :=
    mem_union_left _ (mem_filter.mpr ⟨hT, fun hm => hfT (Marked.has_f hm)⟩)
  have hsame := D.equality_of_sizes hpath fun x hx =>
    (fullStar_card D.hn (hs x hx)).le.trans hrich
  have hchoose (x : ℕ × ℕ) (hx : x ∈ choices D.len) : (D.chosen x).Nonempty := by
    by_contra! he
    have hcard : (D.outcome x).card < D.F.card := by
      simp only [outcome, he, biUnion_empty, union_empty]
      obtain ⟨B, hB, hm⟩ := hmarked
      apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩)
      intro eq
      have hb : B ∈ D.F.filter (fun A => ¬ D.Marked A) := by rwa [eq]
      exact (mem_filter.mp hb).2 hm
    exact (Nat.ne_of_lt hcard) (hsame x hx)
  obtain ⟨c, hc, hsc⟩ := hs ij hij
  have hcenters (x : ℕ × ℕ) (hx : x ∈ choices D.len) (d : Chord n) (hd : IsEar d)
      (hsd : IsEarStar d (D.outcome x)) : c = d := by
    by_contra hne
    have hnc (x : ℕ × ℕ) (hx : x ∈ choices D.len) (e : Chord n)
        (hse : IsEarStar e (D.outcome x)) : ¬ ChordsCross e D.f := by
      obtain ⟨A, hA⟩ := hchoose x hx
      exact A.property.2 e ((hse A).mp (D.chosen_mem_outcome hA)) D.f
        (Marked.has_f (mem_filter.mp hA).2.1)
    have hcd := T.property.2 c ((hsc T).mp (hall ij)) d ((hsd T).mp (hall x))
    obtain ⟨U, hu, h⟩ := D.separating_triangulation hc hd hne hcd
      (hnc ij hij c hsc) (hnc x hx d hsd)
    rcases h with h | h
    · have huF := D.two_ends_original hij ((hsc U).mpr h.1) hu
      exact h.2 ((hsd U).mp (mem_union_left _ (mem_filter.mpr
        ⟨huF.1, fun hm => huF.2 (Marked.has_f hm)⟩)))
    · have huF := D.two_ends_original hx ((hsd U).mpr h.1) hu
      exact h.2 ((hsc U).mp (mem_union_left _ (mem_filter.mpr
        ⟨huF.1, fun hm => huF.2 (Marked.has_f hm)⟩)))
  have hsub : D.F ⊆ D.outcome ij := by
    intro A hA
    obtain ⟨x, hx, ha⟩ := mem_biUnion.mp (D.outcome_cover hA)
    obtain ⟨d, hd, hsd⟩ := hs x hx
    exact (hsc A).mpr (hcenters x hx d hd hsd ▸ (hsd A).mp ha)
  have hcard := fullStar_card D.hn ⟨c, hc, hsc⟩
  have he := eq_of_subset_of_card_le hsub (hcard.le.trans hrich)
  exact he.symm ▸ ⟨c, hc, hsc⟩

end Step

def Sharp (E : Finset (Chord n)) : Prop :=
  ∀ F : Family n, MeetsOn E F → catalan (n-3) ≤ F.card → FullStar F

theorem sharp_ears (hn : 4 ≤ n) : Sharp (allEars n hn) := by
  intro F hF hge
  have he := ear_case hn hF
  exact (earIntersecting_card_eq_iff hn he).mp
    (le_antisymm (earIntersecting_card_le hn he) hge)

theorem sharp_of_maxima (hn : 4 ≤ n) {E : Finset (Chord n)}
    (hm : ∀ G : Family n, Maximum E G → catalan (n-3) ≤ G.card → FullStar G) :
    Sharp E := by
  intro F hF hge
  obtain ⟨G, hG⟩ := largest_exists E
  have hFG := hG.2 F hF
  have hcard := fullStar_card hn (hm G hG (hge.trans hFG))
  exact hm F ⟨hF, fun H hH => (hG.2 H hH).trans (hcard.le.trans hge)⟩ hge

theorem Step.remove (D : Step n) (hpath : PathBound D.len) (ih : Sharp (D.E.erase D.f))
    (hrich : catalan (n-3) ≤ D.F.card) : FullStar D.F := by
  have le : ∀ ij ∈ choices D.len, (D.outcome ij).card ≤ D.F.card := by
    intro ij hij
    by_contra! h
    have hs := ih _ (D.outcome_valid hij) (hrich.trans h.le)
    exact h.not_ge ((fullStar_card D.hn hs).le.trans hrich)
  have same := D.equality_of_sizes hpath le
  apply D.common_star hpath hrich
  intro ij hij
  exact ih _ (D.outcome_valid hij) (hrich.trans (same ij hij).ge)

theorem sharp_of_path_bound (hn : 4 ≤ n) (E : Finset (Chord n))
    (he : allEars n hn ⊆ E) (hp : ∀ f ∈ E, ¬ IsEar f → PathBound (span f)) : Sharp E := by
  induction hcount : E.card using Nat.strong_induction_on generalizing E with
  | ind k ih =>
    by_cases extra : ∃ f ∈ E, ¬ IsEar f
    · obtain ⟨f, hf⟩ := choose_shortest extra
      have he' : allEars n hn ⊆ E.erase f := by
        intro c hc
        refine mem_erase.mpr ⟨?_, he hc⟩
        intro hcf
        subst c
        exact hf.2.1 ((isEar_iff_mem_allEars hn f).mpr hc)
      have dec := card_erase_lt_of_mem hf.1
      rw [hcount] at dec
      have smaller := ih _ dec _ he' (fun d hd => hp d (mem_of_mem_erase hd)) rfl
      apply sharp_of_maxima hn
      intro F hF hge
      exact (Step.mk hn E he F hF f hf).remove (hp f hf.1 hf.2.1) smaller hge
    · have eq : E = allEars n hn := by
        apply Finset.Subset.antisymm _ he
        intro c hc
        apply (isEar_iff_mem_allEars hn c).mp
        exact Classical.byContradiction fun h => extra ⟨c, hc, h⟩
      rw [eq]
      exact sharp_ears hn

theorem sharp_allowed (hn : 4 ≤ n) (E : Finset (Chord n)) (he : allEars n hn ⊆ E) :
    Sharp E := sharp_of_path_bound hn E he (fun f _ h => path_bound (by
      have h₁ := f.lo_add_pair_le
      have h₂ := f.hi_add_succ_lt
      unfold span IsEar at *
      omega))

theorem sharp_short_spans (hn : 4 ≤ n) (E : Finset (Chord n)) (he : allEars n hn ⊆ E)
    (hs : ∀ f ∈ E, span f ≤ 12) : Sharp E := by
  refine sharp_of_path_bound hn E he (fun f hf h => path_short ?_ (hs f hf))
  have h₁ := f.lo_add_pair_le
  have h₂ := f.hi_add_succ_lt
  unfold span IsEar at *
  omega

theorem sharp_through_twenty_five (hn : 4 ≤ n) (hsmall : n ≤ 25) :
    Sharp (univ : Finset (Chord n)) :=
  sharp_short_spans hn _ (subset_univ _) (fun f _ => by have := span_double_le f; omega)

theorem intersecting_card_le_through_twenty_five (hn : 4 ≤ n) (hsmall : n ≤ 25)
    {F : Family n} (hF : Intersecting F) : F.card ≤ catalan (n-3) := by
  by_cases h : F.card ≤ catalan (n-3)
  · exact h
  have hmeet : MeetsOn (univ : Finset (Chord n)) F := by
    intro A ha B hb hne
    obtain ⟨d,hda,hdb⟩ := hF A ha B hb hne
    exact ⟨d,mem_univ _,hda,hdb⟩
  exact (fullStar_card hn (sharp_through_twenty_five hn hsmall F hmeet (by omega))).le

theorem intersecting_card_eq_iff_through_twenty_five (hn : 4 ≤ n) (hsmall : n ≤ 25)
    {F : Family n} (hF : Intersecting F) : F.card = catalan (n-3) ↔ FullStar F := by
  refine ⟨fun h => sharp_through_twenty_five hn hsmall F ?_ h.ge,fullStar_card hn⟩
  intro A ha B hb hne
  obtain ⟨d,hda,hdb⟩ := hF A ha B hb hne
  exact ⟨d,mem_univ _,hda,hdb⟩

theorem large_intersecting (hn : 4 ≤ n) {F : Family n}
    (hF : Intersecting F) (hge : catalan (n-3) ≤ F.card) : FullStar F := by
  apply sharp_allowed hn univ (Finset.subset_univ _) F _ hge
  intro A ha B hb hne
  obtain ⟨d, hd, hd'⟩ := hF A ha B hb hne
  exact ⟨d, mem_univ _, hd, hd'⟩

theorem kalai_meagher_of_profiles (hn : 4 ≤ n) {F : Family n} (hF : Intersecting F)
    (hgap : ∀ s, 13 ≤ s → GapProfiles s)
    (hexpansion : ∀ s, 13 ≤ s → ∀ S ∈ records s, ExpansionProfile s S) :
    F.card ≤ catalan (n-3) ∧ (F.card = catalan (n-3) ↔ FullStar F) := by
  have hsharp := sharp_of_path_bound hn (univ : Finset (Chord n)) (subset_univ _)
    (fun f _ hne => path_bound_of_profiles (by
      have h₁ := f.lo_add_pair_le
      have h₂ := f.hi_add_succ_lt
      unfold span IsEar at *
      omega) (hgap (span f)) (hexpansion (span f)))
  have hmeet : MeetsOn (univ : Finset (Chord n)) F := by
    intro A ha B hb hne
    obtain ⟨d,hda,hdb⟩ := hF A ha B hb hne
    exact ⟨d,mem_univ _,hda,hdb⟩
  refine ⟨?_,⟨fun h => hsharp F hmeet h.ge, fullStar_card hn⟩⟩
  by_cases h : F.card ≤ catalan (n-3)
  · exact h
  exact (fullStar_card hn (hsharp F hmeet (by omega))).le

theorem intersecting_card_le (hn : 4 ≤ n) {F : Finset (Triangulation n)}
    (hF : Intersecting F) : F.card ≤ catalan (n - 3) := by
  rcases le_total F.card (catalan (n-3)) with h | h
  · exact h
  · exact (fullStar_card hn (large_intersecting hn hF h)).le

theorem intersecting_card_eq_iff (hn : 4 ≤ n) {F : Finset (Triangulation n)}
    (hF : Intersecting F) :
    F.card = catalan (n - 3) ↔ ∃ e : Chord n, IsEar e ∧ IsEarStar e F :=
  ⟨fun h => large_intersecting hn hF h.ge, fullStar_card hn⟩

end KalaiMeagher

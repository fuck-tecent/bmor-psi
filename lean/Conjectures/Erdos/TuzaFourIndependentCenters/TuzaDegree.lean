import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaBase

open Finset

private lemma four_slots {C : Type} [DecidableEq C] {L R Z : Finset C}
    (lim : L.card ≤ 4) (hr : R ⊆ L) (hz : Z ⊆ R) {x y j z : C}
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y)
    (hxr : x ∉ R) (hyr : y ∉ R) (hj : j ∈ R) (hjz : j ∉ Z) (hzz : z ∈ Z) :
    L = {x,y,j,z} ∧ L.card = 4 ∧ R = {j,z} ∧ Z = {z} := by
  have hzr := hz hzz
  have hxj : x ≠ j := fun h => hxr (h ▸ hj)
  have hxz : x ≠ z := fun h => hxr (h ▸ hzr)
  have hyj : y ≠ j := fun h => hyr (h ▸ hj)
  have hyz : y ≠ z := fun h => hyr (h ▸ hzr)
  have hjzne : j ≠ z := fun h => hjz (h ▸ hzz)
  have cnt : ({x,y,j,z} : Finset C).card = 4 := by
    simp [hxy, hxj, hxz, hyj, hyz, hjzne]
  have eq : L = {x,y,j,z} := (eq_of_subset_of_card_le (by
    simp [insert_subset_iff, hx, hy, hr hj, hr hzr]) (lim.trans_eq cnt.symm)).symm
  have er : R = {j,z} := by
    ext i
    rw [mem_insert, mem_singleton]
    constructor
    · intro hi
      have hl := hr hi
      rw [eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hl
      rcases hl with rfl|rfl|h
      · contradiction
      · contradiction
      · exact h
    · rintro (rfl|rfl) <;> assumption
  refine ⟨eq, eq ▸ cnt, er, ?_⟩
  ext i
  rw [mem_singleton]
  constructor
  · intro hi
    have hir := hz hi
    rw [er, mem_insert, mem_singleton] at hir
    exact hir.resolve_left (fun h => hjz (h ▸ hi))
  · rintro rfl
    exact hzz

namespace Four
open scoped Classical
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {E P : Finset (Finset V)} {L : V → Finset C} {p : Finset V → C}

private lemma on_bad (h : Release E P L p) {e : Finset V} (he : e ∈ bad P L p)
    {j : C} (hj : ∀ u ∈ e, j ∈ R P L p u) (v : V) (hv : v ∈ e) :
    j ∉ Z P L p v := by
  obtain ⟨ep, neg, _⟩ := mem_filter.mp he
  obtain ⟨w, hw, hwv⟩ := exists_mem_ne (show 1 < e.card by rw [h.he e (h.hp ep)]; decide) v
  exact fun hz => neg w hw ((h.rel e ep w hw v hv hwv).2 ⟨j, hj w hw, hz⟩)

private lemma free_of_rel {v : V} {j : C} (hj : j ∈ R P L p v) :
    ∃ z, z ∈ Z P L p v := by
  obtain ⟨z,_,hz⟩ := (mem_filter.mp hj).2
  exact ⟨z,hz⟩

private lemma slot [Fintype C] (h : Release E P L p) (hc : Fintype.card C ≤ 4)
    (W : Set V) (v : V)
    (hv : 2 ≤ ((bad P L p).filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ∈ W)).card) :
    ∃ j : C, L v = Finset.univ ∧ j ∈ R P L p v ∧ j ∉ Z P L p v ∧
      (∃ z ∈ Z P L p v, z ≠ j) ∧ (L v \ R P L p v).card = 2 ∧
      (∀ i ∈ R P L p v, i ∉ Z P L p v → i = j) ∧
      ∀ e ∈ P, v ∈ e → (e ∈ bad P L p ∧ ∀ u ∈ e, u ∈ W) ∨
        (p e = j ∧ common (Z P L p) e) := by
  obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp hv
  obtain ⟨eb,ve,ew⟩ := mem_filter.mp he
  obtain ⟨fb,vf,fw⟩ := mem_filter.mp hf
  obtain ⟨ep,en,j,hj⟩ := mem_filter.mp eb
  obtain ⟨fp,fn,_⟩ := mem_filter.mp fb
  have np : p e ≠ p f := fun eq => ne (h.hok.2 e ep f fp v ve vf eq)
  have jr := hj v ve
  have jn := on_bad h eb hj v ve
  obtain ⟨z,hz⟩ := free_of_rel jr
  have lim := (card_le_univ (L v)).trans hc
  obtain ⟨eq,cnt,er,ez⟩ := four_slots lim (h.sub v).2 (h.sub v).1
    (h.hok.1 e ep v ve) (h.hok.1 f fp v vf) np (en v ve) (fn v vf) jr jn hz
  have uniq (i : C) (hi : i ∈ R P L p v) (hn : i ∉ Z P L p v) : i = j := by
    rw [er, mem_insert, mem_singleton] at hi
    exact hi.resolve_right fun a => hn (a ▸ hz)
  have nz : z ≠ j := fun a => jn (a ▸ hz)
  refine ⟨j, eq_of_subset_of_card_le (subset_univ _) (by rw [cnt, card_univ]; exact hc),
    jr, jn, ⟨z,hz,nz⟩, ?_, uniq, ?_⟩
  · rw [card_sdiff_of_subset (h.sub v).2, cnt, er, card_pair nz.symm]
  intro g gp vg
  by_cases ge : g = e
  · exact Or.inl (ge ▸ And.intro eb ew)
  by_cases gf : g = f
  · exact Or.inl (gf ▸ And.intro fb fw)
  have used (d : Finset V) (dp : d ∈ P) (vd : v ∈ d) : p d ∉ Z P L p v :=
    fun a => (mem_filter.mp a).2 d dp vd rfl
  have gj : p g = j := by
    have gl := h.hok.1 g gp v vg
    rw [eq, mem_insert, mem_insert, mem_insert, mem_singleton] at gl
    rcases gl with a|a|a|a
    · exact (ge (h.hok.2 g gp e ep v vg ve a)).elim
    · exact (gf (h.hok.2 g gp f fp v vg vf a)).elim
    · exact a
    · exact (used g gp vg (a ▸ hz)).elim
  obtain ⟨d, dp, vd, z', hd⟩ := h.first v ⟨j,jr,jn⟩
  obtain ⟨w,hw,wv⟩ := exists_mem_ne (show 1 < d.card by rw [h.he d (h.hp dp)]; decide) v
  have dr := (h.rel d dp v vd w hw wv.symm).2 ⟨z',(h.sub v).1 (hd v vd),hd w hw⟩
  have dj := uniq _ dr (used d dp vd)
  have gd := h.hok.2 g gp d dp v vg vd (gj.trans dj.symm)
  exact Or.inr ⟨gj, gd ▸ (show common (Z P L p) d from ⟨z',hd⟩)⟩

private theorem degreeAux [Fintype C] [Nonempty C]
    (h : Release E P L p) (hc : Fintype.card C ≤ 4) (W : Set V)
    (core : ∀ v ∈ W, 2 ≤ ((bad P L p).filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ∈ W)).card) :
    ∃ J : V → C, ∀ v ∈ W, L v = Finset.univ ∧ J v ∈ R P L p v ∧
      (∃ z ∈ Z P L p v, z ≠ J v) ∧ (L v \ R P L p v).card = 2 ∧
      ((bad P L p).filter (fun e => v ∈ e)).card = 2 ∧ ∀ e ∈ P, v ∈ e →
      (e ∈ bad P L p ∧ ∀ u ∈ e, u ∈ W ∧ J u = J v) ∨ (p e = J v ∧ common (Z P L p) e) := by
  choose! J hJ using fun v hv => slot h hc W v (core v hv)
  refine ⟨J, fun v hv => ?_⟩
  obtain ⟨vl,vr,_,vz,card,uniq,inc⟩ := hJ v hv
  refine ⟨vl,vr,vz,card,?_,?_⟩
  · apply le_antisymm
    · let s := (bad P L p).filter (fun e => v ∈ e)
      have inj : Set.InjOn p (s : Set (Finset V)) := by
        intro e he f hf
        obtain ⟨eb,ve⟩ := mem_filter.mp he
        obtain ⟨fb,vf⟩ := mem_filter.mp hf
        exact h.hok.2 e (mem_filter.mp eb).1 f (mem_filter.mp fb).1 v ve vf
      have sub : s.image p ⊆ L v \ R P L p v := by
        intro j hj
        obtain ⟨e,he,rfl⟩ := mem_image.mp hj
        obtain ⟨eb,ve⟩ := mem_filter.mp he
        obtain ⟨ep,en,_⟩ := mem_filter.mp eb
        exact mem_sdiff.mpr ⟨h.hok.1 e ep v ve, en v ve⟩
      exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans_eq card)
    · apply (core v hv).trans
      exact card_le_card fun e he =>
        mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩
  intro e ep ve
  rcases inc e ep ve with ⟨eb,ew⟩|g
  · obtain ⟨j,hj⟩ := (mem_filter.mp eb).2.2
    refine Or.inl ⟨eb, fun u hu => ⟨ew u hu, ?_⟩⟩
    have uuniq := (hJ u (ew u hu)).2.2.2.2.2.1
    exact (uuniq _ (hj u hu) (on_bad h eb hj u hu)).symm.trans
      (uniq _ (hj v ve) (on_bad h eb hj v ve))
  · exact Or.inr g

theorem degree [Fintype V] [Fintype C] [Nonempty C]
    (h : Release E P L p) (hc : Fintype.card C ≤ 4) (W : Set V)
    (core : ∀ v ∈ W, 2 ≤ ((bad P L p).filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ∈ W)).card) :
    ∃ J : V → C, ∀ v ∈ W, L v = Finset.univ ∧ J v ∈ R P L p v ∧
      (∃ z ∈ Z P L p v, z ≠ J v) ∧ (L v \ R P L p v).card = 2 ∧
      ((bad P L p).filter (fun e => v ∈ e)).card = 2 ∧ ∀ e ∈ P, v ∈ e →
      (e ∈ bad P L p ∧ ∀ u ∈ e, u ∈ W ∧ J u = J v) ∨ (p e = J v ∧ common (Z P L p) e) := by
  apply degreeAux h hc W
  intro v hv
  convert! core v hv using 3

end Four

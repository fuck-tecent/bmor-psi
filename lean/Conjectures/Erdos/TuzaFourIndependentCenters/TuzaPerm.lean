import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaBase
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaRelease

namespace Four
open Finset

private theorem permCore {V C : Type} [DecidableEq V] [DecidableEq C]
    {E P : Finset (Finset V)} {L : V → Finset C} {p : Finset V → C}
    (h : Release E P L p) (W : Set V) (j : C)
    (full : ∀ v ∈ W, ∀ i, i ∈ L v)
    (free : ∀ v ∈ W, j ∈ R P L p v ∧ ∃ z ∈ Z P L p v, z ≠ j)
    (cross : ∀ e ∈ P, ∀ v ∈ e, v ∈ W → p e ≠ j → ∀ u ∈ e, u ∈ W)
    {e : Finset V} (he : e ∈ E) (ne : e ∉ P) {v u : V} (hv : v ∈ e) (hw : v ∈ W)
    (hu : u ∈ e) (vu : v ≠ u) : R P L p u = ∅ := by
  classical
  have ee : ({v,u} : Finset V) = e :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu⟩) (by rw [h.he e he, card_pair vu])
  have jn : j ∉ R P L p u := by
    intro hj
    apply ne
    apply h.meet e he
    refine ⟨j, ?_⟩
    rw [← ee]
    exact fun w hwe => by
      rcases mem_insert.mp hwe with rfl|he'
      · exact (free w hw).1
      · rw [mem_singleton.mp he']
        exact hj
  have out : u ∉ W := fun hw' => jn (free u hw').1
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨z, hz, hzj⟩ := (free v hw).2
  let σ := Equiv.swap z i
  have fixj : σ j = j := Equiv.swap_apply_of_ne_of_ne hzj.symm (fun hji => jn (hji ▸ hi))
  let q (f : Finset V) := if ∃ w ∈ f, w ∈ W then σ (p f) else p f
  have inside {x : V} {f : Finset V} (hx : x ∈ W) (hxf : x ∈ f) : q f = σ (p f) :=
    ite_eq_left ⟨x, hxf, hx⟩
  have outside {x : V} {f : Finset V} (hx : x ∉ W) (hf : f ∈ P) (hxf : x ∈ f) :
      q f = p f := by
    unfold q
    split
    · next hsome =>
      obtain ⟨w, hwf, hw'⟩ := hsome
      have eq : p f = j := by
        by_contra hn
        exact hx (cross f hf w hwf hw' hn x hxf)
      rw [eq, fixj]
    · rfl
  have good : ok P L q := by
    constructor
    · intro f hf x hxf
      by_cases hx : x ∈ W
      · exact full x hx _
      · rw [outside hx hf hxf]
        exact h.hok.1 f hf x hxf
    · intro f hf g hg x hxf hxg hq
      apply h.hok.2 f hf g hg x hxf hxg
      by_cases hx : x ∈ W
      · rw [inside hx hxf, inside hx hxg] at hq
        exact σ.injective hq
      · rwa [outside hx hf hxf, outside hx hg hxg] at hq
  have keep {x : V} (hx : x ∉ W) {k : C} (hk : k ∈ Z P L p x) : k ∈ Z P L q x := by
    obtain ⟨hl, hfp⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hl, ?_⟩
    intro f hf hxf
    rw [outside hx hf hxf]
    exact hfp f hf hxf
  have shift : i ∈ Z P L q v := by
    refine mem_filter.mpr ⟨full v hw _, ?_⟩
    intro f hf hvf hq
    apply (mem_filter.mp hz).2 f hf hvf
    apply σ.injective
    rw [← inside hw hvf, hq]
    exact (Equiv.swap_apply_left z i).symm
  have move {a b : C} (path : Relation.ReflTransGen (step P L p u) a b)
      (hb : b ∈ Z P L p u) : Relation.ReflTransGen (step P L q u) a b := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a k hs tail ih =>
      obtain ⟨hk, f, hf, huf, hfa, hfz⟩ := hs
      have fn : p f ≠ j := by
        intro eq
        apply jn
        rw [← eq]
        refine mem_filter.mpr ⟨h.hok.1 f hf u huf, b, ?_, hb⟩
        exact .head ⟨hk, f, hf, huf, rfl, hfz⟩ tail
      refine .head ⟨hk, f, hf, huf, (outside out hf huf).trans hfa, ?_⟩ ih
      intro x hxf hx
      exact keep (fun hw' => out (cross f hf x hxf hw' fn u huf)) (hfz x hxf hx)
  have hit : ∀ x ∈ e, i ∈ R P L q x := by
    rw [← ee]
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨(mem_filter.mp shift).1, i, .refl, shift⟩
    · rw [mem_singleton.mp hx]
      obtain ⟨hl, b, path, hb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hl, b, move path hb, keep out hb⟩
  apply ne
  have rq : Release E P L q := release ⟨h.he, h.hp, good, h.maximal⟩
  exact rq.meet e he ⟨i, hit⟩

theorem perm {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {E P : Finset (Finset V)} {L : V → Finset C} {p : Finset V → C}
    (h : Release E P L p) (W : Set V) (j : C)
    (full : ∀ v ∈ W, L v = Finset.univ)
    (free : ∀ v ∈ W, j ∈ R P L p v ∧ ∃ z ∈ Z P L p v, z ≠ j)
    (cross : ∀ e ∈ P, ∀ v ∈ e, v ∈ W → p e ≠ j → ∀ u ∈ e, u ∈ W)
    {e : Finset V} (he : e ∈ E) (ne : e ∉ P) {v u : V} (hv : v ∈ e) (hw : v ∈ W)
    (hu : u ∈ e) (vu : v ≠ u) : R P L p u = ∅ := by
  exact permCore h W j (fun x hx i => by rw [full x hx]; exact mem_univ i)
    free cross he ne hv hw hu vu

end Four

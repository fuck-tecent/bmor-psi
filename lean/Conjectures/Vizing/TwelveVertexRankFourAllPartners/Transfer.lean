import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Basis
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search

section

open Finset
open scoped Classical

namespace Vizing12

theorem robust_maximal {G : SimpleGraph V} (hG : Robust G) :
    ∃ F : SimpleGraph V, G ≤ F ∧ Robust F ∧ Saturated F := by
  let _ := Fintype.ofFinite (SimpleGraph V)
  let graphs := (univ : Finset (SimpleGraph V)).filter (fun F => G ≤ F ∧ Robust F)
  have hne : graphs.Nonempty := ⟨G, mem_filter.mpr ⟨mem_univ _, le_rfl, hG⟩⟩
  let edges (F : SimpleGraph V) := (univ : Finset (V × V)).filter (fun a => F.Adj a.1 a.2)
  have hedges (F : SimpleGraph V) (a : V × V) : a ∈ edges F ↔ F.Adj a.1 a.2 := by
    simp [edges]
  let edgeCount (F : SimpleGraph V) := (edges F).card
  obtain ⟨F, hF, hmax⟩ := exists_max_image graphs edgeCount hne
  have hf := (mem_filter.mp hF).2
  refine ⟨F, hf.1, hf.2, ?_⟩
  intro u v huv
  have hn : ¬ Robust (F ⊔ SimpleGraph.edge u v) := by
    intro h
    have hle := hmax _ (mem_filter.mpr ⟨mem_univ _, hf.1.trans le_sup_left, h⟩)
    have hstrict : edges F ⊂ edges (F ⊔ SimpleGraph.edge u v) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun a ha => (hedges _ a).mpr (.inl ((hedges _ a).mp ha)), ?_⟩
      intro he
      have huv' : (u,v) ∈ edges (F ⊔ SimpleGraph.edge u v) :=
        (hedges _ (u,v)).mpr (.inr ((SimpleGraph.edge_adj ..).mpr
          ⟨.inl ⟨rfl,rfl⟩, fun h' => huv (.inl h')⟩))
      exact huv (.inr ((hedges F (u,v)).mp (he.symm ▸ huv')))
    exact (card_lt_card hstrict).not_ge hle
  unfold Robust at hn
  push Not at hn
  obtain ⟨x, y, z, hxyz⟩ := hn
  exact ⟨x, y, z, fun a => by have := hxyz a; tauto⟩

theorem transfer_mono {G F : SimpleGraph V} (hGF : G ≤ F) (hF : Transfer F) :
    Transfer G := by
  intro W _ H S hS h hh
  refine hF W H S ?_ h hh
  intro w x hx
  exact hS w x fun y hy hc => hx y hy (hc.imp id (fun ha => hGF ha))

theorem finite_rank_four_transfer (hfinite : ∀ G : SimpleGraph V, Robust G → Transfer G) :
    ∀ (A : Type) [Fintype A] (G : SimpleGraph A), Fintype.card A = 12 →
      IsLeast {k : ℕ | ∃ X : Finset A, X.card = k ∧ Dom G X} 4 →
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (A × W)),
        Dom (G.boxProd H) D →
        ∀ h : ℕ, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ Dom H Q} h →
          4 * h ≤ D.card := by
  intro A _ G hA hG W _ H D hD h hh
  let e : V ≃ A := (Fintype.equivFinOfCardEq hA).symm
  let F : SimpleGraph V := G.comap e
  have hF : Robust F := by
    intro x y z
    by_contra hn
    have hd : Dom G ({e x, e y, e z} : Finset A) := by
      intro a
      have hp : Cvr F x (e.symm a) ∨ Cvr F y (e.symm a) ∨ Cvr F z (e.symm a) := by
        by_contra hnone
        push Not at hnone
        exact hn ⟨e.symm a, hnone⟩
      have hrel (u : V) : Cvr F u (e.symm a) → e u = a ∨ G.Adj (e u) a := by
        rintro (he | he)
        · exact .inl (by simpa using congrArg e he)
        · exact .inr (by simpa [F] using he)
      rcases hp with hx | hy | hz
      · exact ⟨e x, by simp, hrel x hx⟩
      · exact ⟨e y, by simp, hrel y hy⟩
      · exact ⟨e z, by simp, hrel z hz⟩
    have h4 := hG.2 ⟨_, rfl, hd⟩
    exact (show ¬ 4 ≤ (3 : ℕ) by decide) (h4.trans card_le_three)
  let S (w : W) := univ.filter fun x : V => (e x, w) ∈ D
  have hS : ∀ w x, (∀ y ∈ S w, ¬ Cvr F y x) → ∃ w', H.Adj w w' ∧ x ∈ S w' := by
    intro w x hn
    obtain ⟨⟨a,w'⟩, ha, hd⟩ := hD (e x,w)
    have hhorizontal (hwa : w' = w) (hc : a = e x ∨ G.Adj a (e x)) : False := by
      subst w'
      apply hn (e.symm a) (mem_filter.mpr ⟨mem_univ _, by simpa using ha⟩)
      rcases hc with he | he
      · exact .inl (by simp [he])
      · exact .inr (by simpa [F] using he)
    rcases hd with he | he
    · exact (hhorizontal (congrArg Prod.snd he) (.inl (congrArg Prod.fst he))).elim
    · rcases SimpleGraph.boxProd_adj.mp he with ⟨hadj, heq⟩ | ⟨hadj, heq⟩
      · exact (hhorizontal heq (.inr hadj)).elim
      · have heq' : a = e x := heq
        exact ⟨w', hadj.symm, mem_filter.mpr ⟨mem_univ _, by simpa only [heq'] using ha⟩⟩
  have hsum : (∑ w, (S w).card) = D.card := by
    let embed (w : W) : V ↪ A × W :=
      ⟨fun x => (e x,w), fun _ _ h' => e.injective (congrArg Prod.fst h')⟩
    have hfiber (w : W) : (S w).map (embed w) =
        D.filter (fun z => z.2 = w) := by
      ext z
      rcases z with ⟨a,j⟩
      constructor
      · intro hz
        obtain ⟨x, hx, he⟩ := mem_map.mp hz
        have he' : (e x,w) = (a,j) := he
        have hwj : w = j := congrArg Prod.snd he'
        subst j
        have ha : e x = a := congrArg Prod.fst he'
        exact mem_filter.mpr ⟨by simpa only [ha] using (mem_filter.mp hx).2, rfl⟩
      · intro hz
        have hj : j = w := (mem_filter.mp hz).2
        subst j
        exact mem_map.mpr ⟨e.symm a,
          mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hz).1⟩,
          by change (e (e.symm a),w) = (a,w); simp⟩
    calc
      _ = ∑ w : W, (D.filter (fun z => z.2 = w)).card := by
        refine sum_congr rfl fun w _ => ?_
        rw [← hfiber w, card_map]
      _ = _ := by simpa using sum_card_fiberwise_eq_card_filter D univ Prod.snd
  rw [← hsum]
  exact hfinite F hF W H S hS h (fun Q hQ => hh.2 ⟨Q, rfl, hQ⟩)

end Vizing12

end

section

open Finset
open scoped Classical

namespace Vizing12

/-- The packing-plus-one recoloring argument of Wu and Peng, Theorem 4.3 in
Constant-one projections and barriers for Vizing’s domination conjecture. -/
theorem transfer_of_three_pack {G : SimpleGraph V} (hG : Robust G) {p : Fin 3 → V}
    (hp : ∀ i j, i ≠ j → ¬ Meet G (p i) (p j)) : Transfer G := by
  intro W _ H S hs h hdom
  let L : Finset W := univ.filter (fun w => spare G p (S w))
  let E : Finset W := univ.filter (fun w => ∀ z ∈ L, z ≠ w ∧ ¬ H.Adj w z)
  obtain ⟨J, hJE, hJ, hcover⟩ := independent_dominates H E
  have hEB {w : W} (hw : w ∈ E) (z : W) (hz : z = w ∨ H.Adj w z) : ¬ spare G p (S z) := by
    intro hsp
    have hc := (mem_filter.mp hw).2 z (mem_filter.mpr ⟨mem_univ _,hsp⟩)
    exact hz.elim hc.1 hc.2
  have hwitness (w : W) (hw : w ∈ J) :
      ∃ i ∈ hits G p (S w), p i ∉ S w ∧ ∃ z, H.Adj w z ∧ i ∈ hits G p (S z) :=
    safe_recolor hG hp hs (hEB (hJE hw))
  let drop (w : W) : Fin 3 := if hw : w ∈ J then (hwitness w hw).choose else 0
  have hdrop (w : W) (hw : w ∈ J) : drop w ∈ hits G p (S w) ∧
      p (drop w) ∉ S w ∧ ∃ z, H.Adj w z ∧ drop w ∈ hits G p (S z) := by
    simpa only [drop, dite_eq_left hw] using (hwitness w hw).choose_spec
  let P (w : W) : Finset (Fin 3) :=
    if w ∈ J then (hits G p (S w)).erase (drop w) else hits G p (S w)
  let fourth := L ∪ J
  have hfourth : Dom H fourth := by
    intro w
    by_cases hw : w ∈ E
    · obtain ⟨z, hz, hh⟩ := hcover w hw
      exact ⟨z, mem_union_right _ hz, hh⟩
    · have hh : ¬ ∀ z ∈ L, z ≠ w ∧ ¬ H.Adj w z :=
        fun ht => hw (mem_filter.mpr ⟨mem_univ _, ht⟩)
      by_contra hnone
      apply hh
      intro z hz
      exact ⟨fun he => hnone ⟨z, mem_union_left _ hz, .inl he⟩,
        fun ha => hnone ⟨z, mem_union_left _ hz, .inr ha.symm⟩⟩
  have hcolor (i : Fin 3) : Dom H (univ.filter (fun w => i ∈ P w)) := by
    intro w
    by_cases hi : i ∈ hits G p (S w)
    · by_cases hPi : i ∈ P w
      · exact ⟨w, mem_filter.mpr ⟨mem_univ _,hPi⟩, .inl rfl⟩
      · have hw : w ∈ J := by
          by_contra hn
          exact hPi (by simpa only [P, ite_eq_right hn] using hi)
        have hd : i = drop w := by
          by_contra hn
          exact hPi (by simpa only [P, ite_eq_left hw] using mem_erase.mpr ⟨hn,hi⟩)
        obtain ⟨z,hz,hiZ⟩ := (hdrop w hw).2.2
        have hnot : z ∉ J := fun hzJ => hJ w hw z hzJ hz
        exact ⟨z, mem_filter.mpr ⟨mem_univ _,by simpa only [P, ite_eq_right hnot, hd] using hiZ⟩, .inr hz.symm⟩
    · have hn (y : V) (hy : y ∈ S w) : ¬ Cvr G y (p i) :=
        fun ha => hi (mem_hits.mpr ⟨y,hy,cvr_symm ha⟩)
      obtain ⟨z,hz,hm⟩ := hs w (p i) hn
      have hhit : i ∈ hits G p (S z) := mem_hits.mpr ⟨p i,hm,.inl rfl⟩
      have hkeep : i ∈ P z := by
        by_cases hzJ : z ∈ J
        · have hne : i ≠ drop z := fun he => (hdrop z hzJ).2.1 (he ▸ hm)
          simp only [P, ite_eq_left hzJ]
          exact mem_erase.mpr ⟨hne,hhit⟩
        · simpa only [P, ite_eq_right hzJ] using hhit
      exact ⟨z, mem_filter.mpr ⟨mem_univ _,hkeep⟩, .inr hz.symm⟩
  have hcap (w : W) : (P w).card + (if w ∈ fourth then 1 else 0) ≤ (S w).card := by
    have hhit := (hit_card_and_complete hp (S w)).1
    by_cases hwJ : w ∈ J
    · have he : w ∈ fourth := mem_union_right _ hwJ
      simp only [P, ite_eq_left hwJ, ite_eq_left he, card_erase_add_one (hdrop w hwJ).1]
      exact hhit
    · simp only [P, ite_eq_right hwJ]
      by_cases hwL : w ∈ L
      · have he : w ∈ fourth := mem_union_left _ hwL
        rw [ite_eq_left he]
        exact Nat.succ_le_of_lt (mem_filter.mp hwL).2
      · have he : w ∉ fourth := fun hw => (mem_union.mp hw).elim hwL hwJ
        rw [ite_eq_right he, Nat.add_zero]
        exact hhit
  calc
    4 * h = (∑ _i : Fin 3, h) + h := by simp [sum_const, smul_eq_mul]; omega
    _ ≤ (∑ i : Fin 3, (univ.filter (fun w => i ∈ P w)).card) + fourth.card := by
      exact add_le_add (sum_le_sum fun i _ => hdom _ (hcolor i)) (hdom _ hfourth)
    _ = ∑ w, ((P w).card + if w ∈ fourth then 1 else 0) := by
      rw [sum_add_distrib]
      congr 1
      · simp_rw [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun w _ => (card_eq_sum_ite (subset_univ (P w))).symm
      · exact card_eq_sum_ite (subset_univ fourth)
    _ ≤ _ := sum_le_sum fun w _ => hcap w

theorem transfer_of_not_smallPack {G : SimpleGraph V} (hG : Robust G) (hn : ¬ SmallPack G) :
    Transfer G := by
  unfold SmallPack at hn
  push Not at hn
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := hn
  let p : Fin 3 → V := ![x,y,z]
  apply transfer_of_three_pack hG (p := p)
  have hs (a b : V) (h : ¬ Meet G a b) : ¬ Meet G b a :=
    fun ⟨c,hb,ha⟩ => h ⟨c,ha,hb⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p]

end Vizing12

end

section

open Finset
open scoped Classical

namespace Vizing12

theorem cvr_relabel {G : SimpleGraph V} (e : Equiv.Perm V) {u v : V} :
    Cvr (relabel G e) u v ↔ Cvr G (e u) (e v) := by
  change (u = v ∨ G.Adj (e u) (e v)) ↔ (e u = e v ∨ G.Adj (e u) (e v))
  exact or_congr e.injective.eq_iff.symm Iff.rfl

private theorem cvr_relabel_edge (G : SimpleGraph V) (e : Equiv.Perm V) (x y u v : V) :
    Cvr (relabel G e ⊔ SimpleGraph.edge x y) u v ↔
      Cvr (G ⊔ SimpleGraph.edge (e x) (e y)) (e u) (e v) := by
  simp only [Cvr, relabel, SimpleGraph.sup_adj, SimpleGraph.comap_adj,
    SimpleGraph.edge_adj, Equiv.apply_eq_iff_eq, ne_eq]

theorem good_relabel {G : SimpleGraph V} (e : Equiv.Perm V) (h : Good G) :
    Good (relabel G e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨a, ha, hb, hc⟩ := h.1 (e x) (e y) (e z)
    exact ⟨e.symm a, fun h' => ha (by simpa using (cvr_relabel e).mp h'),
      fun h' => hb (by simpa using (cvr_relabel e).mp h'),
      fun h' => hc (by simpa using (cvr_relabel e).mp h')⟩
  · intro x y hn
    obtain ⟨a, b, c, hs⟩ := h.2.1 (e x) (e y) (fun hr => hn ((cvr_relabel e).mpr hr))
    refine ⟨e.symm a, e.symm b, e.symm c, fun t => ?_⟩
    simp only [cvr_relabel_edge, Equiv.apply_symm_apply]
    exact hs (e t)
  · have hm (x y : V) : Meet G (e x) (e y) → Meet (relabel G e) x y := by
      rintro ⟨a, ha, hb⟩
      exact ⟨e.symm a, (cvr_relabel e).mpr (by simpa using ha),
        (cvr_relabel e).mpr (by simpa using hb)⟩
    intro x y z
    exact (h.2.2 (e x) (e y) (e z)).elim (fun hh => Or.inl (hm _ _ hh))
      (fun hh => hh.elim (fun hi => Or.inr (Or.inl (hm _ _ hi))) (fun hi => Or.inr (Or.inr (hm _ _ hi))))

theorem transfer_relabel {G : SimpleGraph V} (e : Equiv.Perm V) (h : Transfer (relabel G e)) :
    Transfer G := by
  intro W _ H S hS k hk
  let T (w : W) := (S w).map e.symm.toEmbedding
  have ht : ∀ w x, (∀ y ∈ T w, ¬ Cvr (relabel G e) y x) → ∃ w', H.Adj w w' ∧ x ∈ T w' := by
    intro w x hx
    have hn (y : V) (hy : y ∈ S w) (hcov : Cvr G y (e x)) : False :=
      hx (e.symm y) (mem_map.mpr ⟨y, hy, rfl⟩)
        ((cvr_relabel e).mpr (by simpa using hcov))
    obtain ⟨w', hww, hmem⟩ := hS w (e x) hn
    exact ⟨w', hww, mem_map.mpr ⟨e x, hmem, by simp⟩⟩
  simpa only [T, card_map] using h W H T ht k hk

end Vizing12

end

section

open scoped Classical

namespace Vizing12

theorem reduction (hgood : ∀ G : SimpleGraph V, Good G → Transfer G) :
    ∀ (A : Type) [Fintype A] (G : SimpleGraph A), Fintype.card A = 12 →
      IsLeast {k : ℕ | ∃ X : Finset A, X.card = k ∧ Dom G X} 4 →
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (A × W)),
        Dom (G.boxProd H) D →
        ∀ h : ℕ, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ Dom H Q} h →
          4 * h ≤ D.card := by
  apply finite_rank_four_transfer
  intro G hG
  obtain ⟨F, hGF, hF, hs⟩ := robust_maximal hG
  apply transfer_mono hGF
  by_cases hp : SmallPack F
  · exact hgood F ⟨hF, hs, hp⟩
  · exact transfer_of_not_smallPack hF hp

end Vizing12

end

section

open Finset
open scoped Classical

namespace Vizing12

noncomputable section

def neighbors (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter (G.Adj x)

def closed (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter (Cvr G x)

theorem mem_neighbors {G : SimpleGraph V} {x y : V} :
    y ∈ neighbors G x ↔ G.Adj x y := by simp [neighbors]

theorem mem_closed {G : SimpleGraph V} {x y : V} :
    y ∈ closed G x ↔ Cvr G x y := by simp [closed]

theorem card_closed (G : SimpleGraph V) (x : V) :
    (closed G x).card = degree G x + 1 := by
  have he : closed G x = insert x (neighbors G x) := by
    ext y
    simp only [mem_closed, mem_insert, mem_neighbors, Cvr]
    rw [eq_comm]
  rw [he, card_insert_of_notMem (fun h => G.irrefl (mem_neighbors.mp h))]
  rfl

private def twoStep (G : SimpleGraph V) (x : V) : Finset V :=
  insert x (neighbors G x ∪ (neighbors G x).biUnion (fun y => (neighbors G y).erase x))

private theorem meet_mem_twoStep {G : SimpleGraph V} {x z : V} (h : Meet G x z) :
    z ∈ twoStep G x := by
  obtain ⟨y,hy,hz⟩ := h
  by_cases he : z = x
  · exact mem_insert.mpr (.inl he)
  apply mem_insert.mpr
  right
  rcases hy with rfl | hy
  · exact mem_union_left _ (mem_neighbors.mpr (hz.resolve_left he).symm)
  · rcases hz with rfl | hz
    · exact mem_union_left _ (mem_neighbors.mpr hy)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨y, mem_neighbors.mpr hy, mem_erase.mpr ⟨he, mem_neighbors.mpr hz.symm⟩⟩)

private theorem twoStep_card {G : SimpleGraph V} (h : ∀ x, degree G x ≤ 2) (x : V) :
    (twoStep G x).card ≤ 5 := by
  let Y := neighbors G x
  have hY : Y.card ≤ 2 := h x
  have hc : (Y.biUnion fun y => (neighbors G y).erase x).card ≤ Y.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _y ∈ Y, 1 := by
        refine sum_le_sum fun y hy => ?_
        have ha : x ∈ neighbors G y := mem_neighbors.mpr (mem_neighbors.mp hy).symm
        have hh : (neighbors G y).card ≤ 2 := h y
        have := card_erase_add_one ha
        omega
      _ = _ := by simp
  unfold twoStep
  change (insert x (Y ∪ Y.biUnion fun y => (neighbors G y).erase x)).card ≤ 5
  have hu := card_union_le Y (Y.biUnion fun y => (neighbors G y).erase x)
  have hi := card_insert_le x (Y ∪ Y.biUnion (fun y => (neighbors G y).erase x))
  omega

theorem degree_at_least_three {G : SimpleGraph V} (hs : SmallPack G) :
    ¬ ∀ x, degree G x ≤ 2 := by
  intro h
  have outside {A : Finset V} (hc : A.card < 12) : ∃ a : V, a ∉ A := by
    by_contra hn
    have he : A = univ := eq_univ_of_forall fun a => by
      by_contra ha
      exact hn ⟨a,ha⟩
    simp only [he, card_univ, Fintype.card_fin, lt_self_iff_false] at hc
  obtain ⟨y, hy⟩ := outside ((twoStep_card h 0).trans_lt (by decide : 5 < 12))
  have hsum := card_union_le (twoStep G 0) (twoStep G y)
  obtain ⟨z, hz⟩ := outside (show (twoStep G 0 ∪ twoStep G y).card < 12 by
    have hx := twoStep_card h 0
    have hyc := twoStep_card h y
    omega)
  rcases hs 0 y z with hxy | hxz | hyz
  · exact hy (meet_mem_twoStep hxy)
  · exact hz (mem_union_left _ (meet_mem_twoStep hxz))
  · exact hz (mem_union_right _ (meet_mem_twoStep hyz))

theorem degree_le_seven {G : SimpleGraph V} (hG : Robust G) (hs : SmallPack G) (r : V) :
    degree G r ≤ 7 := by
  by_contra hn
  let U := univ \ closed G r
  have hu (x : V) : x ∈ U ↔ ¬ Cvr G r x := by simp [U, mem_closed]
  have hU : U.card ≤ 3 := by
    have hc := card_sdiff_of_subset (subset_univ (closed G r))
    rw [card_univ, Fintype.card_fin, card_closed] at hc
    change U.card = _ at hc
    omega
  have hUlarge : 2 < U.card := by
    by_contra hnot
    have hcard : (insert r U).card ≤ 3 := (card_insert_le _ _).trans (by omega)
    obtain ⟨a, ha⟩ := robust_miss hG hcard
    have hra : ¬ Cvr G r a := ha r (mem_insert_self _ _)
    exact ha a (mem_insert_of_mem ((hu a).mpr hra)) (.inl rfl)
  have hsep (x y : V) (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) : ¬ Meet G x y := by
    rintro ⟨b,hxb,hyb⟩
    let R := (U.erase x).erase y
    have hr := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hy⟩)
    have hs' := card_erase_add_one hx
    have hsmall : R.card ≤ 1 := by
      change R.card + 1 = _ at hr
      omega
    have hcard : (insert r (insert b R)).card ≤ 3 := by
      have h1 := card_insert_le r (insert b R)
      have h2 := card_insert_le b R
      omega
    obtain ⟨a, ha⟩ := robust_miss hG hcard
    have har : a ∈ U := (hu a).mpr (ha r (mem_insert_self _ _))
    have hb : ¬ Cvr G b a := ha b (mem_insert_of_mem (mem_insert_self _ _))
    have hax : a ≠ x := fun h => hb (h.symm ▸ cvr_symm hxb)
    have hay : a ≠ y := fun h => hb (h.symm ▸ cvr_symm hyb)
    exact ha a (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
      ⟨hay,mem_erase.mpr ⟨hax,har⟩⟩))) (.inl rfl)
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hUlarge
  rcases hs x y z with hp | hp | hp
  · exact hsep x y hx hy hxy hp
  · exact hsep x z hx hz hxz hp
  · exact hsep y z hy hz hyz hp

end

end Vizing12

end

section

open Finset
open scoped Classical

namespace Vizing12

private theorem perm_of_card {P Q : V → Prop} [DecidablePred P] [DecidablePred Q]
    (h : #{x : V | P x} = #{x : V | Q x}) :
    ∃ e : Equiv.Perm V, ∀ x, Q (e x) ↔ P x := by
  have hcard : Fintype.card {x // P x} = Fintype.card {x // Q x} := by
    simpa only [Fintype.card_subtype] using h
  let g : {x // P x} ≃ {x // Q x} := Fintype.equivOfCardEq hcard
  let gn : {x // ¬ P x} ≃ {x // ¬ Q x} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl P Q hcard)
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr g gn).trans (Equiv.sumCompl Q))
  refine ⟨e, fun x => ?_⟩
  by_cases hx : P x
  · apply iff_of_true _ hx
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
    exact (g ⟨x,hx⟩).property
  · apply iff_of_false _ hx
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx]
    exact (gn ⟨x,hx⟩).property

theorem degree_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (x : V) :
    degree (relabel G e) x = degree G (e x) := by
  have h : (neighbors (relabel G e) x).map e.toEmbedding = neighbors G (e x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      have hadj : (relabel G e).Adj x z := mem_neighbors.mp hz
      exact mem_neighbors.mpr hadj
    · intro hy
      apply mem_map.mpr
      refine ⟨e.symm y, mem_neighbors.mpr ?_, by simp⟩
      change G.Adj (e x) (e (e.symm y))
      simpa using mem_neighbors.mp hy
  change (neighbors (relabel G e) x).card = (neighbors G (e x)).card
  rw [← h, card_map]

theorem root_relabel (G : SimpleGraph V) (r : V) (m : ℕ) (hm : m ≤ 11)
    (hdeg : degree G r = 11 - m) :
    ∃ e : Equiv.Perm V, e 11 = r ∧ ∀ x : V, Cvr G r (e x) ↔ m ≤ x.val := by
  have hl : (univ.filter (fun x : V => m ≤ x.val)).card = 12 - m := by
    have hlt : (univ.filter (fun x : V => x.val < m)).card = m := by
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => x.val < m)
    simpa only [Nat.not_lt, hlt, card_univ, Fintype.card_fin] using (show
      (univ.filter (fun x : V => ¬ x.val < m)).card = 12 - m by
        rw [hlt, card_univ, Fintype.card_fin] at h
        omega)
  have hh : #{x : V | m ≤ x.val} = #{x : V | Cvr G r x} := by
    rw [hl]
    change _ = (closed G r).card
    rw [card_closed, hdeg]
    omega
  obtain ⟨f,hf⟩ := perm_of_card (P := fun x => m ≤ x.val) (Q := Cvr G r) hh
  have hLf : Cvr G r (f 11) := (hf 11).mpr (by simpa using hm)
  let e := f.trans (Equiv.swap (f 11) r)
  have htransport (x : V) : Cvr G r (Equiv.swap (f 11) r x) ↔ Cvr G r x := by
    by_cases hx : x = f 11
    · subst x
      rw [Equiv.swap_apply_left]
      exact iff_of_true (.inl rfl) hLf
    · by_cases hy : x = r
      · subst x
        rw [Equiv.swap_apply_right]
        exact iff_of_true hLf (.inl rfl)
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  exact ⟨e, Equiv.swap_apply_left _ _, fun x => (htransport (f x)).trans (hf x)⟩

end Vizing12

end

section

open Finset
open scoped Classical

namespace Vizing12

noncomputable section

private def upperEdges (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter (fun a => a.1 < a.2 ∧ Cvr G a.1 a.2)

private theorem mem_upperEdges (G : SimpleGraph V) (a : V × V) :
    a ∈ upperEdges G ↔ a.1 < a.2 ∧ Cvr G a.1 a.2 := by
  simp [upperEdges]

private def score (m : ℕ) (G : SimpleGraph V) : ℕ :=
  ∑ a ∈ upperEdges G, 145 ^ wt m a.1.val a.2.val

private theorem higher_loss {m : ℕ} {G F : SimpleGraph V}
    (hle : score m F ≤ score m G) {i j : V}
    (hij : i < j) (hG : ¬ Cvr G i j) (hF : Cvr F i j) :
    ∃ a b : V, a < b ∧ wt m i j ≤ wt m a b ∧ Cvr G a b ∧ ¬ Cvr F a b := by
  let s := upperEdges G
  let t := upperEdges F
  let p (a : V × V) : ℕ := 145 ^ wt m a.1.val a.2.val
  have hadded : (i,j) ∈ t \ s := mem_sdiff.mpr
    ⟨(mem_upperEdges F (i,j)).mpr ⟨hij,hF⟩, fun h => hG ((mem_upperEdges G (i,j)).mp h).2⟩
  have hadd : p (i,j) ≤ ∑ a ∈ t \ s, p a := by
    exact single_le_sum (fun _ _ => Nat.zero_le _) hadded
  change (∑ a ∈ t, p a) ≤ ∑ a ∈ s, p a at hle
  have hsplit (A B : Finset (V × V)) :
      (∑ a ∈ A \ B, p a) + (∑ a ∈ A ∩ B, p a) = ∑ a ∈ A, p a := by
    have he : A \ (A ∩ B) = A \ B := by
      ext a
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [← he]
    exact sum_sdiff inter_subset_left
  have hdiff : (∑ a ∈ t \ s, p a) ≤ ∑ a ∈ s \ t, p a := by
    have h1 := hsplit s t
    have h2 := hsplit t s
    rw [inter_comm t s] at h2
    omega
  by_contra hnone
  have hsmall (a : V × V) (ha : a ∈ s \ t) : wt m a.1.val a.2.val < wt m i j := by
    apply lt_of_not_ge
    intro hweight
    obtain ⟨his,hit⟩ := mem_sdiff.mp ha
    obtain ⟨hab,hG'⟩ := (mem_upperEdges G a).mp his
    exact hnone ⟨a.1,a.2,hab,hweight,hG',fun hf' => hit ((mem_upperEdges F a).mpr ⟨hab,hf'⟩)⟩
  have hcount : (s \ t).card ≤ 144 := by
    simpa using card_le_card (subset_univ (s \ t))
  have hbudget : 145 * (∑ a ∈ s \ t, p a) ≤ 144 * p (i,j) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _a ∈ s \ t, p (i,j) := by
        refine sum_le_sum fun a ha => ?_
        have hp : wt m a.1.val a.2.val + 1 ≤ wt m i j := hsmall a ha
        simp only [p]
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) hp
      _ = (s \ t).card * p (i,j) := by simp [sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ hcount
  have hpos : 0 < p (i,j) := Nat.pow_pos (by decide)
  omega

theorem normalize_order (G : SimpleGraph V) (m : ℕ) :
    ∃ k : Equiv.Perm V, k 11 = 11 ∧ (∀ x : V, (k x).val < m ↔ x.val < m) ∧
      ∀ e : Equiv.Perm V, e 11 = 11 →
        (∀ x : V, (e x).val < m ↔ x.val < m) →
        ∀ i j : V, i < j → ¬ Cvr (relabel G k) i j → Cvr (relabel G k) (e i) (e j) →
          ∃ a b : V, a < b ∧ wt m i j ≤ wt m a b ∧ Cvr (relabel G k) a b ∧
            ¬ Cvr (relabel G k) (e a) (e b) := by
  let perms := (univ : Finset (Equiv.Perm V)).filter
    (fun e => e 11 = 11 ∧ ∀ x : V, (e x).val < m ↔ x.val < m)
  have hne : perms.Nonempty := ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _, rfl, fun _ => Iff.rfl⟩⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image perms (fun f => score m (relabel G f)) hne
  obtain ⟨hkr, hkpart⟩ := (mem_filter.mp hk).2
  refine ⟨k,hkr,hkpart,fun e he hpart i j hij hn hy => ?_⟩
  have hcomp : e.trans k ∈ perms := mem_filter.mpr ⟨mem_univ _,
    by simpa only [Equiv.trans_apply, he] using hkr, fun x => (hkpart (e x)).trans (hpart x)⟩
  have hle : score m (relabel (relabel G k) e) ≤ score m (relabel G k) := hmax _ hcomp
  obtain ⟨a,b,hab,hw,ha,hb⟩ := higher_loss hle hij hn ((cvr_relabel e).mpr hy)
  exact ⟨a,b,hab,hw,ha,fun hc => hb ((cvr_relabel e).mpr hc)⟩

end

end Vizing12

end

section

open Finset
open scoped Classical

namespace Vizing12

theorem reduction_normal
    (hn : ∀ (G : SimpleGraph V) (m : ℕ), 4 ≤ m → m ≤ 8 → Good G → Normal G m → Transfer G)
    (G : SimpleGraph V) (hg : Good G) : Transfer G := by
  obtain ⟨r, _, hr⟩ := exists_max_image (univ : Finset V) (degree G) ⟨0, mem_univ _⟩
  have hmax (x : V) : degree G x ≤ degree G r := hr x (mem_univ _)
  have hlo : 3 ≤ degree G r := by
    by_contra h
    exact degree_at_least_three hg.2.2 (fun x => (hmax x).trans (by omega))
  have hhi := degree_le_seven hg.1 hg.2.2 r
  let m := 11 - degree G r
  have hm₁ : 4 ≤ m := by dsimp [m]; omega
  have hm₂ : m ≤ 8 := by dsimp [m]; omega
  have hd : degree G r = 11 - m := by dsimp [m]; omega
  obtain ⟨f, hf, hfroot⟩ := root_relabel G r m (by omega) hd
  let F := relabel G f
  have hFr (x : V) : Cvr F 11 x ↔ m ≤ x.val := by
    rw [cvr_relabel f, hf]
    exact hfroot x
  obtain ⟨k, hk, hcut, horder⟩ := normalize_order F m
  have hroot (x : V) : Cvr (relabel F k) 11 x ↔ m ≤ x.val := by
    rw [cvr_relabel k, hk, hFr]
    simpa only [Nat.not_lt] using not_congr (hcut x)
  have hcap (x : V) : degree (relabel F k) x ≤ 11 - m := by
    rw [degree_relabel]
    change degree (relabel G f) (k x) ≤ 11 - m
    rw [degree_relabel, ← hd]
    exact hmax _
  exact transfer_relabel f (transfer_relabel k
    (hn _ m hm₁ hm₂ (good_relabel k (good_relabel f hg)) ⟨hroot, hcap, horder⟩))

end Vizing12

end

section

open Finset
open scoped Classical

namespace Vizing12

private def listAllBits (full : ℕ) (L : List ℕ) (f : ℕ → ℕ) : ℕ :=
  L.foldr (fun i z => f i &&& z) full

private def listAnyBits (L : List ℕ) (f : ℕ → ℕ) : ℕ :=
  L.foldr (fun i z => f i ||| z) 0

private theorem listAllBits_bit {full h : ℕ} (hf : full.testBit h = true) (L : List ℕ) (f : ℕ → ℕ) :
    (listAllBits full L f).testBit h = true ↔ ∀ i ∈ L, (f i).testBit h = true := by
  induction L with
  | nil => simp [listAllBits,hf]
  | cons i L ih =>
    change (f i &&& listAllBits full L f).testBit h = true ↔ _
    rw [and_bit,ih]
    simp only [List.mem_cons]
    exact ⟨fun z j hj => hj.elim (fun e => e.symm ▸ z.1) (z.2 j),
      fun z => ⟨z i (Or.inl rfl),fun j hj => z j (Or.inr hj)⟩⟩

private theorem listAnyBits_bit {h : ℕ} (L : List ℕ) (f : ℕ → ℕ) :
    (listAnyBits L f).testBit h = true ↔ ∃ i ∈ L, (f i).testBit h = true := by
  induction L with
  | nil => simp [listAnyBits]
  | cons i L ih =>
    change (f i ||| listAnyBits L f).testBit h = true ↔ _
    rw [or_bit,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨j,hj,he⟩)
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨j,Or.inr hj,he⟩
    · rintro ⟨j,rfl | hj,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨j,hj,he⟩

def columnSupply (full : ℕ) (W : Matrix) (B x : ℕ) : ℕ := if B = 15 then full else W B x

private def smallStates : List ℕ := (List.range 4096).filter fun S => decide (maskCard 12 S < 4)

private def palettes (r : ℕ) : List ℕ := (List.range 16).filter fun C => decide (maskCard 4 C = r)

private def fitsState (full : ℕ) (W : Matrix) (S C : ℕ) : ℕ :=
  allBits full 12 fun x => if S.testBit x then columnSupply full W C x else full

private def stateSupplied (full : ℕ) (N W : Matrix) (S B : ℕ) : ℕ :=
  allBits full 12 fun x => (anyBits 12 fun y => if S.testBit y then N y x else 0) ||| columnSupply full W B x

private def paletteStep (full : ℕ) (N W : Matrix) (S : ℕ) : ℕ :=
  let CS := palettes (maskCard 12 S)
  let allowed := fitsState full W S
  listAnyBits CS allowed &&& allBits full 15 (fun B =>
    negBits full (stateSupplied full N W S B) ||| listAllBits full CS (fun C =>
      if B ||| C = 15 then full else negBits full (allowed C) |||
        listAnyBits (CS.filter fun D => maskImprove B C D) allowed))

def allPass (full : ℕ) (N W : Matrix) : ℕ :=
  let hm := allBits full 15 (fun A => allBits full 15 (fun B =>
    if maskSub A B then allBits full 12 (fun x => negBits full (W A x) ||| W B x) else full))
  hm &&& listAllBits full smallStates (paletteStep full N W)

noncomputable section

private def columnSet (full : ℕ) (W : Matrix) (h B : ℕ) : Finset V :=
  univ.filter fun x => (columnSupply full W B x.val).testBit h

private theorem mem_columnSet {full h B : ℕ} {W : Matrix} {x : V} :
    x ∈ columnSet full W h B ↔ (columnSupply full W B x.val).testBit h = true := by
  simp [columnSet]

private theorem columnSet_full {full h : ℕ} {W : Matrix} (hf : full.testBit h = true) :
    columnSet full W h 15 = univ := by
  ext x
  simp [mem_columnSet,columnSupply,hf]

private theorem fitsState_bit {full h S C : ℕ} {W : Matrix} (hf : full.testBit h = true) :
    (fitsState full W S C).testBit h = true ↔ bitSet 12 S ⊆ columnSet full W h C := by
  rw [fitsState,allBits_bit hf]
  constructor
  · intro ha x hx
    apply mem_columnSet.mpr
    simpa only [mem_bitSet.mp hx,ite_true] using ha x.val x.isLt
  · intro ha x hx
    by_cases hS : S.testBit x = true
    · simpa only [hS,ite_true] using mem_columnSet.mp (ha (show (⟨x,hx⟩ : V) ∈ bitSet 12 S from mem_bitSet.mpr hS))
    · simp [Bool.eq_false_iff.mpr hS,hf]

private theorem supplied_bit {G : SimpleGraph V} {full h S B : ℕ} {N W : Matrix}
    (hf : full.testBit h = true) (hG : Encodes G N h) :
    (stateSupplied full N W S B).testBit h = true ↔ uncovered G (bitSet 12 S) ⊆ columnSet full W h B := by
  rw [stateSupplied,allBits_bit hf]
  have hcover (x : V) : (anyBits 12 fun y => if S.testBit y then N y x.val else 0).testBit h = true ↔
      ∃ y ∈ bitSet 12 S, Cvr G y x := by
    rw [anyBits_bit]
    constructor
    · rintro ⟨i,hi,he⟩
      by_cases hs : S.testBit i = true
      · refine ⟨⟨i,hi⟩,mem_bitSet.mpr hs,(hG _ _).mp ?_⟩
        simpa only [hs,ite_true] using he
      · simp [Bool.eq_false_iff.mpr hs] at he
    · rintro ⟨y,hy,hxy⟩
      refine ⟨y.val,y.isLt,?_⟩
      simpa only [mem_bitSet.mp hy,ite_true] using (hG y x).mpr hxy
  constructor
  · intro ha x hx
    rcases or_bit.mp (ha x.val x.isLt) with h | h
    · obtain ⟨y,hy,hxy⟩ := (hcover x).mp h
      exact ((mem_filter.mp hx).2 y hy hxy).elim
    · exact mem_columnSet.mpr h
  · intro ha x hx
    apply or_bit.mpr
    by_cases hc : ∃ y ∈ bitSet 12 S, Cvr G y (⟨x,hx⟩ : V)
    · exact Or.inl ((hcover ⟨x,hx⟩).mpr hc)
    · exact Or.inr (mem_columnSet.mp (ha (mem_filter.mpr ⟨mem_univ _,fun y hy hxy => hc ⟨y,hy,hxy⟩⟩)))

private theorem mem_palettes {r C : ℕ} : C ∈ palettes r ↔ C < 16 ∧ maskCard 4 C = r := by
  simp [palettes]

private theorem mem_smallStates {S : ℕ} : S ∈ smallStates ↔ S < 4096 ∧ maskCard 12 S < 4 := by
  simp [smallStates]

private def fullOptions (full h : ℕ) (W : Matrix) (S : Finset V) : Finset (Finset Colors) :=
  if S.card < 4 then univ.filter fun C : Finset Colors =>
    C.card = S.card ∧ S ⊆ columnSet full W h (maskFor C)
  else {univ}

private theorem step_of_pass {full h : ℕ} {N W : Matrix} (hf : full.testBit h = true)
    (hp : (allPass full N W).testBit h = true) {S : Finset V} (hS : S.card < 4) :
    (paletteStep full N W (maskFor S)).testBit h = true := by
  have he := (and_bit.mp hp).2
  apply (listAllBits_bit hf _ _).mp he
  exact mem_smallStates.mpr ⟨maskFor_lt S, by simpa [maskCard,bitSet_maskFor] using hS⟩

private theorem fitsState_color {full h C : ℕ} {W : Matrix} {S : Finset V}
    (hf : full.testBit h = true) :
    (fitsState full W (maskFor S) C).testBit h = true ↔ S ⊆ columnSet full W h C := by
  rw [fitsState_bit hf,bitSet_maskFor]

private theorem option_bit {full h C : ℕ} {W : Matrix} {S : Finset V}
    (hf : full.testBit h = true) (hS : S.card < 4) (hC : C < 16) :
    bitSet 4 C ∈ fullOptions full h W S ↔
      C ∈ palettes (maskCard 12 (maskFor S)) ∧ (fitsState full W (maskFor S) C).testBit h = true := by
  rw [fullOptions,ite_eq_left hS,mem_filter,mem_palettes,fitsState_color hf]
  simp only [mem_univ,true_and,hC,maskCard,bitSet_maskFor,maskFor_bitSet (show C < 2^4 from hC)]

private theorem col_mono {full h : ℕ} {N W : Matrix} (hf : full.testBit h = true)
    (hp : (allPass full N W).testBit h = true) :
    Monotone (fun B : Finset Colors => columnSet full W h (maskFor B)) := by
  intro A B hAB
  change columnSet full W h (maskFor A) ⊆ columnSet full W h (maskFor B)
  have hA : maskFor A < 16 := maskFor_lt _
  have hB : maskFor B < 16 := maskFor_lt _
  by_cases hb : maskFor B = 15
  · rw [hb,columnSet_full hf]
    exact subset_univ _
  have hmask : maskSub (maskFor A) (maskFor B) = true :=
    (maskSub_iff (maskFor_lt A)).mpr (by simpa only [bitSet_maskFor] using hAB)
  have ha : maskFor A < 15 := by
    have hnot : maskFor A ≠ 15 := by
      intro he
      have hAl : A = univ := by rw [← bitSet_maskFor A,he]; exact bitSet_full 4
      have hBl : B = univ := Finset.Subset.antisymm (subset_univ _) (hAl ▸ hAB)
      apply hb
      apply bitSet_inj (maskFor_lt B) (show 15 < 2^4 by decide)
      rw [bitSet_maskFor,hBl]
      exact (bitSet_full 4).symm
    omega
  have hb' : maskFor B < 15 := by omega
  have hmono := (allBits_bit hf).mp (and_bit.mp hp).1 _ ha
  have he := (allBits_bit hf).mp hmono _ hb'
  simp only [hmask,ite_true] at he
  intro x hx
  have hx' := mem_columnSet.mp hx
  simp only [columnSupply,ite_eq_right (show maskFor A ≠ 15 by omega)] at hx'
  apply mem_columnSet.mpr
  simp only [columnSupply,ite_eq_right hb]
  exact (or_bit.mp ((allBits_bit hf).mp he x.val x.isLt)).resolve_left (fun hn => ((negBits_bit hf).mp hn) hx')

private theorem col_nonempty {full h : ℕ} {N W : Matrix} (hf : full.testBit h = true)
    (hp : (allPass full N W).testBit h = true) (S : Finset V) : (fullOptions full h W S).Nonempty := by
  by_cases hS : S.card < 4
  · have hstep := step_of_pass hf hp hS
    obtain ⟨C,hC,hfit⟩ := (listAnyBits_bit _ _).mp (and_bit.mp hstep).1
    exact ⟨bitSet 4 C,(option_bit hf hS (mem_palettes.mp hC).1).mpr ⟨hC,hfit⟩⟩
  · simp [fullOptions,hS]

private theorem col_exchange {G : SimpleGraph V} {full h : ℕ} {N W : Matrix} (hf : full.testBit h = true)
    (hG : Encodes G N h) (hp : (allPass full N W).testBit h = true)
    (S : Finset V) (B C : Finset Colors) (hC : C ∈ fullOptions full h W S)
    (hU : uncovered G S ⊆ columnSet full W h (maskFor B)) (hmiss : B ∪ C ≠ univ) :
    ∃ D ∈ fullOptions full h W S, Improves B C D := by
  have hS : S.card < 4 := by
    by_contra hs
    have hC' : C = univ := by simpa [fullOptions,hs] using hC
    exact hmiss (by simp [hC'])
  let b := maskFor B
  let c := maskFor C
  have hb : b < 15 := by
    have hlt : b < 16 := maskFor_lt _
    have hne : b ≠ 15 := by
      intro he
      have hB' : B = univ := by rw [← bitSet_maskFor B]; exact (congrArg (bitSet 4) he).trans (bitSet_full 4)
      exact hmiss (by simp [hB'])
    omega
  have hc : c < 16 := maskFor_lt _
  have hB : bitSet 4 b = B := bitSet_maskFor _
  have hC' : bitSet 4 c = C := bitSet_maskFor _
  have hunion : b ||| c ≠ 15 := by
    apply bitSet_or_ne (n := 4)
    rw [hB,hC']
    simpa only [show bitSet 4 15 = univ from bitSet_full 4] using hmiss
  have hsup : (stateSupplied full N W (maskFor S) b).testBit h = true := by
    apply (supplied_bit hf hG).mpr
    simpa only [bitSet_maskFor] using hU
  have hstep := (and_bit.mp (step_of_pass hf hp hS)).2
  have hh := or_bit.mp ((allBits_bit hf).mp hstep b hb)
  have hk := hh.resolve_left (fun hn => (negBits_bit hf).mp hn hsup)
  rw [← hC'] at hC
  obtain ⟨hcm,hfit⟩ := (option_bit hf hS hc).mp hC
  have he := (listAllBits_bit hf _ _).mp hk c hcm
  rw [ite_eq_right hunion] at he
  have hgood := (or_bit.mp he).resolve_left (fun hn => (negBits_bit hf).mp hn hfit)
  obtain ⟨D,hD,hfitD⟩ := (listAnyBits_bit _ _).mp hgood
  obtain ⟨hDm,hI⟩ := List.mem_filter.mp hD
  refine ⟨bitSet 4 D,(option_bit hf hS (mem_palettes.mp hDm).1).mpr ⟨hDm,hfitD⟩,?_⟩
  simpa only [hB,hC'] using (maskImprove_iff.mp hI)

theorem allPass_transfer {G : SimpleGraph V} {full h : ℕ} {N W : Matrix}
    (hp : (allPass full N W).testBit h = true) (hf : full.testBit h = true) (hG : Encodes G N h) : Transfer G := by
  let group : PaletteGroup G :=
    { K := univ
      options := fullOptions full h W
      supply := fun B => columnSet full W h (maskFor B)
      nonempty := col_nonempty hf hp
      within := fun _ C _ => subset_univ C
      state_supply := by
        intro S C hC
        by_cases hs : S.card < 4
        · exact (mem_filter.mp (show C ∈ univ.filter (fun C => C.card = S.card ∧ S ⊆ columnSet full W h (maskFor C)) from by simpa only [fullOptions,ite_eq_left hs] using hC)).2.2
        · have hc : C = univ := by simpa [fullOptions,hs] using hC
          have he : maskFor C = 15 := by
            apply bitSet_inj (maskFor_lt C) (show 15 < 2^4 by decide)
            rw [bitSet_maskFor,hc]
            exact (bitSet_full 4).symm
          rw [he,columnSet_full hf]
          exact subset_univ S
      mono := col_mono hf hp
      exchange := fun S B C _ => col_exchange hf hG hp S B C }
  apply palette_transfer (fun _ : Unit => group) 1 (by decide) (by simp [group,Colors])
  intro S C hC
  simp only [Fintype.sum_unique,one_mul]
  have hm := hC ()
  change C () ∈ fullOptions full h W S at hm
  by_cases hs : S.card < 4
  · simp only [fullOptions,ite_eq_left hs,mem_filter] at hm
    exact hm.2.1.le
  · have he : C () = univ := by simpa [fullOptions,hs] using hm
    rw [he,card_univ,Fintype.card_fin]
    omega

end

end Vizing12

end

section

open Finset
open scoped Classical

namespace Vizing12

private def states : List ℕ := (List.range 4096).filter fun S => decide (maskCard 12 S < 4)

private def groupSupply (W : List ℕ) (B : ℕ) : ℕ := W[B]?.getD 4095

private def basicCheck (W : List ℕ) : Bool := (W.length == 3 || W.length == 15) &&
  (List.range W.length).all (fun A => (List.range W.length).all (fun B =>
    !(maskSub A B) || maskSub (groupSupply W A) (groupSupply W B))) &&
  W.all (fun w => decide (w < 4096))

private def openMask (N : ℕ → ℕ) (S : ℕ) : ℕ :=
  (List.range 12).foldr (fun v m => if S.testBit v then m &&& (4095 ^^^ N v) else m) 4095

private def relevant (U : ℕ) (W : List ℕ) : List ℕ :=
  (List.range W.length).filter fun B => maskSub U (groupSupply W B)

private def stateChoices (S : ℕ) (W : List ℕ) (r : ℕ) : List ℕ :=
  (List.range (W.length+1)).filter fun C => (maskCard 4 C == r) && maskSub S (groupSupply W C)

private def pushes (W : List ℕ) (rel CList : List ℕ) (C : ℕ) : Bool :=
  rel.all fun B => (B ||| C == W.length) || CList.any (fun D => maskImprove B C D)

private def usable (S : ℕ) (W : List ℕ) (rel : List ℕ) (r : ℕ) : List ℕ :=
  let CList := stateChoices S W r
  CList.filter (pushes W rel CList)

private def hasOptions (S : ℕ) (W : List ℕ) (rel : List ℕ) (r : ℕ) : Bool :=
  let CList := usable S W rel r
  !CList.isEmpty && CList.all (pushes W rel CList)

private def stateCost (S U : ℕ) (W : List ℕ) : ℕ :=
  ((List.range 5).find? (hasOptions S W (relevant U W))).getD 5

private def groupChecks (groups : List (List ℕ)) (M : ℕ) : Bool :=
  decide (0 < M) && groups.all basicCheck && ((groups.map (fun W => maskCard 4 W.length)).sum == 4*M)

private def stateCheck (N : ℕ → ℕ) (groups : List (List ℕ)) (M S : ℕ) : Bool :=
  let U := openMask N S
  let costs := groups.map (stateCost S U)
  costs.all (fun r => decide (r < 5)) && decide (costs.sum ≤ M * maskCard 12 S)

def mixedPass (N : ℕ → ℕ) (groups : List (List ℕ)) (M : ℕ) : Bool :=
  groupChecks groups M && states.all (stateCheck N groups M)

noncomputable section

def EncodesRows (G : SimpleGraph V) (N : ℕ → ℕ) : Prop :=
  ∀ x y : V, (N x.val).testBit y.val = true ↔ Cvr G x y

private theorem maskSub_le {x y : ℕ} (h : maskSub x y = true) : x ≤ y :=
  (beq_iff_eq.mp h) ▸ Nat.and_le_right

private theorem maskSub_refl (x : ℕ) : maskSub x x = true := by simp [maskSub]

private theorem groupSupply_all (W : List ℕ) : groupSupply W W.length = 4095 := by
  rw [groupSupply,List.getElem?_eq_none le_rfl]
  rfl

private theorem groupSupply_bitSet_all (W : List ℕ) : bitSet 12 (groupSupply W W.length) = univ := by
  rw [groupSupply_all]
  exact bitSet_full 12

private theorem state_bit {G : SimpleGraph V} {N : ℕ → ℕ} (hG : EncodesRows G N) (S : ℕ) :
    bitSet 12 (openMask N S) = uncovered G (bitSet 12 S) := by
  have aux (xs : List ℕ) (v : V) :
      ((xs.foldr (fun i m => if S.testBit i then m &&& (4095 ^^^ N i) else m) 4095).testBit v.val = true) ↔
      ∀ i ∈ xs, S.testBit i = true → (N i).testBit v.val ≠ true := by
    have hv : (4095:ℕ).testBit v.val = true := by
      change (2^12-1:ℕ).testBit v.val = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true v.isLt
    induction xs with
    | nil => simp [hv]
    | cons i xs ih =>
      simp only [List.foldr_cons,List.mem_cons]
      by_cases hs : S.testBit i = true
      · simp only [hs,ite_true,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor,hv,ih]
        constructor
        · rintro ⟨ha,hb⟩ j (rfl|hj) h
          · simpa using hb
          · exact ha j hj h
        · intro ha
          exact ⟨fun j hj h => ha j (Or.inr hj) h,by simpa using ha i (Or.inl rfl) hs⟩
      · simp only [ite_eq_right hs,ih]
        constructor
        · intro ha j hj hej
          rcases hj with rfl | hj
          · exact (hs hej).elim
          · exact ha j hj hej
        · exact fun ha j hj => ha j (Or.inr hj)
  ext v
  rw [mem_bitSet,openMask,aux,uncovered,mem_filter]
  simp only [List.mem_range,mem_univ,true_and]
  constructor
  · exact fun ha i hi hn => ha i.val i.isLt (mem_bitSet.mp hi) ((hG i v).mpr hn)
  · exact fun ha i hi hS hN => ha ⟨i,hi⟩ (mem_bitSet.mpr hS) ((hG ⟨i,hi⟩ v).mp hN)

private theorem openMask_lt (N : ℕ → ℕ) (S : ℕ) : openMask N S < 4096 := by
  unfold openMask
  let L := List.range 12
  change L.foldr _ 4095 < 4096
  clear_value L
  induction L with
  | nil => change 4095 < 4096; decide
  | cons i L ih =>
    rw [List.foldr_cons]
    split
    · exact Nat.and_le_left.trans_lt ih
    · exact ih

private theorem usable_facts {W : List ℕ} {S U r C : ℕ} (hC : C ∈ usable S W (relevant U W) r) :
    C ≤ W.length ∧ maskCard 4 C = r ∧ maskSub S (groupSupply W C) = true := by
  have he := (List.mem_filter.mp hC).1
  simpa only [stateChoices,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq,Nat.lt_succ_iff] using he

private theorem good_of_cost {S U : ℕ} {W : List ℕ} (h : stateCost S U W < 5) :
    hasOptions S W (relevant U W) (stateCost S U W) = true := by
  unfold stateCost at h ⊢
  cases he : (List.range 5).find? (hasOptions S W (relevant U W)) with
  | none => simp [he] at h
  | some r => simpa only [he,Option.getD_some] using List.find?_some he

private theorem static_of_check {W : List ℕ} (h : basicCheck W = true) :
    W.length < 16 ∧ (∀ A B, A < W.length → B < W.length → maskSub A B = true →
      maskSub (groupSupply W A) (groupSupply W B) = true) ∧ ∀ A < W.length, groupSupply W A < 4096 := by
  have hh := Bool.and_eq_true_iff.mp h
  obtain ⟨hs,hm⟩ := Bool.and_eq_true_iff.mp hh.1
  have hg := hh.2
  have hlen : W.length = 3 ∨ W.length = 15 := by simpa only [Bool.or_eq_true,beq_iff_eq] using hs
  refine ⟨by omega,?_ ,?_⟩
  · intro A B ha hb hab
    have he := (List.all_eq_true.mp ((List.all_eq_true.mp hm) A (List.mem_range.mpr ha))) B (List.mem_range.mpr hb)
    simpa [hab] using he
  · intro A ha
    rw [groupSupply,List.getElem?_eq_getElem ha,Option.getD_some]
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hg _ (List.get_mem W ⟨A,ha⟩))

private theorem sub_of_rank {W : List ℕ} (hw : basicCheck W = true) {m : ℕ} (hm : m ≤ W.length) :
    maskSub m W.length = true := by
  have hlen : W.length = 3 ∨ W.length = 15 := by
    simpa only [Bool.or_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1
  rw [maskSub,beq_iff_eq]
  rcases hlen with h | h
  · rw [h]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 2) (by omega)
  · rw [h]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 4) (by omega)

private def mixedOptions (N : ℕ → ℕ) (W : List ℕ) (S : Finset V) : Finset (Finset Colors) :=
  if S.card < 4 then
    let m := maskFor S
    let U := openMask N m
    ((usable m W (relevant U W) (stateCost m U W)).toFinset).image (bitSet 4)
  else {bitSet 4 W.length}

private theorem cost_at {N : ℕ → ℕ} {groups : List (List ℕ)} {M : ℕ} (hp : mixedPass N groups M = true)
    {W : List ℕ} (hW : W ∈ groups) {S : Finset V} (hS : S.card < 4) :
    stateCost (maskFor S) (openMask N (maskFor S)) W < 5 := by
  have hs : maskFor S ∈ states := by
    simpa only [states,List.mem_filter,List.mem_range,maskCard,bitSet_maskFor,decide_eq_true_eq] using
      And.intro (show maskFor S < 4096 from maskFor_lt S) hS
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 _ hs
  have hb := (Bool.and_eq_true_iff.mp h).1
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hb _ (List.mem_map_of_mem hW))

private theorem mixedOptions_small {N : ℕ → ℕ} {W : List ℕ} {S : Finset V} (hs : S.card < 4)
    {C : Finset Colors} : C ∈ mixedOptions N W S ↔
      ∃ m ∈ usable (maskFor S) W (relevant (openMask N (maskFor S)) W)
        (stateCost (maskFor S) (openMask N (maskFor S)) W), bitSet 4 m = C := by
  simp only [mixedOptions,ite_eq_left hs,mem_image,List.mem_toFinset]

private theorem mixedOptions_cost {N : ℕ → ℕ} {W : List ℕ} {S : Finset V} (hs : S.card < 4)
    {C : Finset Colors} (hC : C ∈ mixedOptions N W S) : C.card = stateCost (maskFor S) (openMask N (maskFor S)) W := by
  obtain ⟨m,hm,rfl⟩ := (mixedOptions_small hs).mp hC
  exact (usable_facts hm).2.1

private noncomputable def mixedGroup {G : SimpleGraph V} {N : ℕ → ℕ} (hG : EncodesRows G N)
    {groups : List (List ℕ)} {M : ℕ} (hp : mixedPass N groups M = true) (W : List ℕ) (hW : W ∈ groups) :
    PaletteGroup G := by
  have hbasic := List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1).2 _ hW
  have ⟨hK,hmono,hbound⟩ := static_of_check hbasic
  let K := bitSet 4 W.length
  let code (B : Finset Colors) : ℕ := (maskFor B) &&& W.length
  have hcode (B : Finset Colors) : code B ≤ W.length := Nat.and_le_right
  have hcode_eq {B : Finset Colors} (hB : B ⊆ K) : code B = maskFor B :=
    beq_iff_eq.mp ((maskSub_iff (maskFor_lt B)).mpr (by rwa [bitSet_maskFor]))
  have hcodeK : code K = W.length := by
    rw [hcode_eq Subset.rfl]
    exact maskFor_bitSet (n := 4) hK
  have hcodeB {A B : Finset Colors} (h : A ⊆ B) : maskSub (code A) (code B) = true := by
    rw [maskSub,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [code,Nat.testBit_and]
    by_cases hi : (maskFor A).testBit i = true
    · have ha : maskSub (maskFor A) (maskFor B) = true :=
        (maskSub_iff (n := 4) (maskFor_lt A)).mpr (by simpa only [bitSet_maskFor] using h)
      have he := congrArg (fun m : ℕ => m.testBit i) (beq_iff_eq.mp ha)
      rw [Nat.testBit_and,hi,Bool.true_and] at he
      simp [hi,he]
    · simp [Bool.eq_false_iff.mpr hi]
  let supply := fun B : Finset Colors => bitSet 12 (groupSupply W (code B))
  refine ⟨K, mixedOptions N W, supply, ?_, ?_, ?_, ?_, ?_⟩
  · intro S
    by_cases hs : S.card < 4
    · have hg := good_of_cost (cost_at hp hW hs)
      obtain ⟨m,hm⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using (Bool.and_eq_true_iff.mp hg).1)
      exact ⟨_,(mixedOptions_small hs).mpr ⟨m,hm,rfl⟩⟩
    · simp [mixedOptions,hs]
  · intro S C hC
    by_cases hs : S.card < 4
    · obtain ⟨m,hm,rfl⟩ := (mixedOptions_small hs).mp hC
      have hle := (usable_facts hm).1
      exact (maskSub_iff (n := 4) (hle.trans_lt hK)).mp (sub_of_rank hbasic hle)
    · have he : C = K := by simpa [mixedOptions,hs,K] using hC
      rw [he]
  · intro S C hC
    by_cases hs : S.card < 4
    · obtain ⟨m,hm,rfl⟩ := (mixedOptions_small hs).mp hC
      obtain ⟨hle,_,hS⟩ := usable_facts hm
      have hsub := (maskSub_iff (n := 4) (hle.trans_lt hK)).mp (sub_of_rank hbasic hle)
      change S ⊆ bitSet 12 (groupSupply W (code (bitSet 4 m)))
      rw [hcode_eq hsub,maskFor_bitSet (n := 4) (hle.trans_lt hK)]
      simpa only [bitSet_maskFor] using (maskSub_iff (n := 12) (maskFor_lt S)).mp hS
    · have he : C = K := by simpa [mixedOptions,hs,K] using hC
      change S ⊆ bitSet 12 (groupSupply W (code C))
      rw [he,hcodeK,groupSupply_bitSet_all]
      exact subset_univ _
  · intro A B hab
    change bitSet 12 (groupSupply W (code A)) ⊆ bitSet 12 (groupSupply W (code B))
    by_cases hb : code B = W.length
    · rw [hb,groupSupply_bitSet_all]
      exact subset_univ _
    · have hle := maskSub_le (hcodeB hab)
      have hb' : code B < W.length := by have := hcode B; omega
      have ha := hle.trans_lt hb'
      exact (maskSub_iff (n := 12) (hbound _ ha)).mp (hmono _ _ ha hb' (hcodeB hab))
  · intro S B C hB hC hU hmiss
    have hs : S.card < 4 := by
      by_contra hS
      have hC' : C = K := by simpa [mixedOptions,hS,K] using hC
      subst C
      exact hmiss (union_eq_right.mpr hB)
    let m := maskFor S
    let U := openMask N m
    let r := stateCost m U W
    let rel := relevant U W
    let L := usable m W rel r
    let B' := maskFor B
    obtain ⟨C',hC',hCS⟩ := (mixedOptions_small hs).mp hC
    have hb' : B' < W.length := by
      have he := hcode_eq hB
      have hle := hcode B
      have hne : B' ≠ W.length := by
        intro h
        have hBK : B = K := by rw [← bitSet_maskFor B]; exact congrArg (bitSet 4) h
        rw [hBK] at hmiss
        have hCsub : C ⊆ K := hCS ▸ (maskSub_iff (n := 4) ((usable_facts hC').1.trans_lt hK)).mp
          (sub_of_rank hbasic (usable_facts hC').1)
        exact hmiss (union_eq_left.mpr hCsub)
      omega
    have hU' : bitSet 12 U ⊆ bitSet 12 (groupSupply W B') := by
      change uncovered G S ⊆ bitSet 12 (groupSupply W (code B)) at hU
      rw [hcode_eq hB] at hU
      simpa only [U,m,state_bit hG,bitSet_maskFor] using hU
    have hrel : B' ∈ rel := List.mem_filter.mpr ⟨List.mem_range.mpr hb',
      (maskSub_iff (n := 12) (openMask_lt N m)).mpr hU'⟩
    have hbad : B' ||| C' ≠ W.length := by
      apply bitSet_or_ne (n := 4)
      simpa only [B',bitSet_maskFor,hCS] using hmiss
    have hg := good_of_cost (cost_at hp hW hs)
    have hsafe := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg).2 C' hC')
    have hi := List.all_eq_true.mp hsafe B' hrel
    have hd := (Bool.or_eq_true_iff.mp hi).resolve_left (fun h => hbad (beq_iff_eq.mp h))
    obtain ⟨D,hD,hI⟩ := List.any_eq_true.mp hd
    exact ⟨bitSet 4 D,(mixedOptions_small hs).mpr ⟨D,hD,rfl⟩,
      by simpa only [B',bitSet_maskFor,hCS] using maskImprove_iff.mp hI⟩

theorem mixedPass_transfer {G : SimpleGraph V} {N : ℕ → ℕ} {groups : List (List ℕ)} {M : ℕ}
    (hp : mixedPass N groups M = true) (hG : EncodesRows G N) : Transfer G := by
  let row (j : Fin groups.length) := groups[j.val]
  let entries (j : Fin groups.length) := mixedGroup hG hp (row j) (List.get_mem groups j)
  have hg := (Bool.and_eq_true_iff.mp hp).1
  have hm := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).1
  apply palette_transfer entries M hm
  · have he := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hg).2
    change (groups.map (fun W => maskCard 4 W.length)).sum = 4*M at he
    rw [← List.ofFn_getElem_eq_map,List.sum_ofFn] at he
    exact he
  · intro S C hC
    by_cases hs : S.card < 4
    · have hs' : maskFor S ∈ states := by
        simpa only [states,List.mem_filter,List.mem_range,maskCard,bitSet_maskFor,decide_eq_true_eq] using
          And.intro (show maskFor S < 4096 from maskFor_lt S) hs
      have hb := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 _ hs')).2
      have hsum : (∑ j, (C j).card) = (groups.map (stateCost (maskFor S) (openMask N (maskFor S)))).sum := by
        rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
        exact sum_congr rfl (fun j _ => mixedOptions_cost hs (hC j))
      simpa only [hsum,maskCard,bitSet_maskFor] using hb
    · have hcards : (∑ j, (C j).card) = 4*M := by
        calc
          _ = (groups.map fun W => maskCard 4 W.length).sum := by
            rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
            apply sum_congr rfl
            intro j _
            have hc := hC j
            change C j ∈ mixedOptions N (row j) S at hc
            have he : C j = bitSet 4 (row j).length := by simpa [mixedOptions,hs] using hc
            rw [he]
            rfl
          _ = 4*M := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hg).2
      rw [hcards,mul_comm 4]
      exact Nat.mul_le_mul_left M (by omega)

end

end Vizing12

end

section

namespace Vizing12

private def rows1 : List ℕ := [31, 227, 357, 1577, 2705, 2094, 1606, 1426, 2948, 856, 3272, 3376]
private def groups1 : List (List ℕ) := [
  [4064, 4094, 4094],
  [3868, 4093, 4093],
  [3738, 4091, 4091],
  [2518, 4087, 4087],
  [1390, 4079, 4079],
  [2001, 4063, 4063],
  [2489, 4031, 4031],
  [2669, 3967, 3967],
  [1147, 3839, 3839],
  [3239, 3583, 3583],
  [823, 3071, 3071],
  [719, 2047, 2047]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check1 : mixedPass (fun i => rows1[i]?.getD 0) groups1 6 = true := by
  decide +kernel

private def rows2 : List ℕ := [31, 227, 229, 809, 3121, 62, 838, 3206, 3400, 3656, 1936, 2960]
private def groups2 : List (List ℕ) := [
  [57, 825, 3129, 3903, 3129, 3903, 3257, 4031, 825, 889, 3903, 3967, 3903, 3967, 4031],
  [198, 3270, 966, 4071, 966, 4071, 974, 4079, 3270, 3286, 4071, 4087, 4071, 4087, 4079]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check2 : mixedPass (fun i => rows2[i]?.getD 0) groups2 2 = true := by
  decide +kernel

private def rows3 : List ℕ := [63, 455, 1543, 601, 3097, 2273, 2154, 1442, 2946, 780, 1172, 2416]
private def groups3 : List (List ℕ) := [
  [2052, 2645, 2645, 2653, 3366, 3959, 3959, 3967, 3366, 3959, 3959, 3967, 3494, 4087, 4087],
  [136, 504, 1675, 2043, 1675, 2043, 1679, 2047, 504, 2552, 2043, 4091, 2043, 4091, 2047]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check3 : mixedPass (fun i => rows3[i]?.getD 0) groups3 2 = true := by
  decide +kernel

private def rows4 : List ℕ := [63, 455, 1543, 601, 2201, 2849, 3146, 2450, 1442, 556, 1348, 2288]
private def groups4 : List (List ℕ) := [
  [264, 504, 504, 2552, 1803, 2043, 2043, 4091, 1803, 2043, 2043, 4091, 1807, 2047, 2047],
  [2052, 3238, 2645, 3831, 3238, 3494, 3831, 4087, 2645, 3831, 2653, 3839, 3831, 4087, 3839]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check4 : mixedPass (fun i => rows4[i]?.getD 0) groups4 2 = true := by
  decide +kernel

private def rows5 : List ℕ := [63, 79, 391, 651, 1361, 2657, 242, 204, 2836, 1832, 3600, 3360]
private def groups5 : List (List ℕ) := [
  [0, 1873, 136, 2009, 3360, 3953, 3496, 4089, 7, 1911, 975, 2047, 3431, 3959, 4079]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check5 : mixedPass (fun i => rows5[i]?.getD 0) groups5 1 = true := by
  decide +kernel

private def rows6 : List ℕ := [63, 207, 775, 3083, 849, 1441, 3154, 2722, 308, 1684, 1640, 2248]
private def groups6 : List (List ℕ) := [
  [3776, 3839, 4094],
  [1840, 2047, 4093],
  [3246, 4079, 4079],
  [941, 4031, 4031],
  [2411, 3583, 3583],
  [2455, 3071, 3071],
  [1104, 1879, 1650, 1911, 1650, 1911, 1778, 2039, 1113, 1887, 3707, 3967, 3707, 3967, 4091],
  [592, 3675, 1745, 3803, 1745, 3803, 1777, 3835, 598, 3679, 2007, 4063, 2007, 4063, 4087]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check6 : mixedPass (fun i => rows6[i]?.getD 0) groups6 5 = true := by
  decide +kernel

private def rows7 : List ℕ := [63, 207, 791, 3083, 3093, 1377, 2658, 898, 2468, 708, 1080, 2392]
private def groups7 : List (List ℕ) := [
  [576, 1608, 599, 3711, 2660, 3694, 2679, 3839, 2660, 3694, 2679, 3839, 3046, 4078, 3063],
  [384, 1430, 395, 3519, 2470, 3510, 2479, 4031, 2466, 3510, 2479, 4031, 3046, 4086, 3055]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7 : mixedPass (fun i => rows7[i]?.getD 0) groups7 2 = true := by
  decide +kernel

def specialRows (k x : ℕ) : ℕ :=
  match k with
  | 1 => rows1[x]?.getD 0
  | 2 => rows2[x]?.getD 0
  | 3 => rows3[x]?.getD 0
  | 4 => rows4[x]?.getD 0
  | 5 => rows5[x]?.getD 0
  | 6 => rows6[x]?.getD 0
  | 7 => rows7[x]?.getD 0
  | _ => 0

theorem special_transfer (G : SimpleGraph V) {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ 7)
    (hG : EncodesRows G (specialRows k)) : Transfer G := by
  interval_cases k
  · exact mixedPass_transfer check1 hG
  · exact mixedPass_transfer check2 hG
  · exact mixedPass_transfer check3 hG
  · exact mixedPass_transfer check4 hG
  · exact mixedPass_transfer check5 hG
  · exact mixedPass_transfer check6 hG
  · exact mixedPass_transfer check7 hG

end Vizing12

end

section

namespace Vizing12

private def eqCode (full n u : ℕ) (f : ℕ → ℕ) : ℕ :=
  allBits full n fun t => if u.testBit t then f t else negBits full (f t)

private def labelAt (full : ℕ) (W : Matrix) (x u : ℕ) : ℕ :=
  eqCode full 4 u fun t => W (t+1) x

private def isPermutation (full : ℕ) (W : Matrix) : ℕ :=
  allBits full 12 (fun x => anyBits 12 (labelAt full W x)) &&&
  allBits full 12 (fun x => allBits full 12 (fun y =>
    if x = y then full else negBits full (anyBits 12 (fun u => labelAt full W x u &&& labelAt full W y u))))

private def modelEdge (full : ℕ) (W : Matrix) (k x y : ℕ) : ℕ :=
  anyBits 12 fun u => labelAt full W x u &&&
    anyBits 12 (fun v => if (specialRows k u).testBit v then labelAt full W y v else 0)

private def specialCase (full : ℕ) (N W : Matrix) (k : ℕ) : ℕ :=
  let tag := eqCode full 3 k (W 0)
  if tag = 0 then 0 else tag &&& isPermutation full W &&&
    allBits full 12 (fun x => allBits full 12 (fun y => negBits full (N x y ^^^ modelEdge full W k x y)))

def terminalPass (full : ℕ) (N W : Matrix) : ℕ :=
  allPass full N W ||| anyBits 7 (fun k => specialCase full N W (k+1))

private theorem eqCode_bit {full h n u : ℕ} (hf : full.testBit h = true) (f : ℕ → ℕ) :
    (eqCode full n u f).testBit h = true ↔ ∀ t < n, (f t).testBit h = u.testBit t := by
  rw [eqCode,allBits_bit hf]
  apply forall_congr'
  intro t
  apply forall_congr' fun _ => ?_
  by_cases ht : u.testBit t = true
  · simp [ht]
  · simp [Bool.eq_false_iff.mpr ht,negBits_bit hf]

private theorem labelAt_unique {full h x u v : ℕ} {W : Matrix} (hf : full.testBit h = true)
    (hu : u < 12) (hv : v < 12) (ha : (labelAt full W x u).testBit h = true)
    (hb : (labelAt full W x v).testBit h = true) : u = v := by
  apply bitSet_inj (n := 4) (by omega) (by omega)
  ext i
  have he := ((eqCode_bit hf _).mp ha i.val i.isLt).symm.trans ((eqCode_bit hf _).mp hb i.val i.isLt)
  simp only [mem_bitSet,he]

private theorem permutation_of_bit {full h : ℕ} {W : Matrix} (hf : full.testBit h = true)
    (hp : (isPermutation full W).testBit h = true) :
    ∃ e : Equiv.Perm V, ∀ x : V, (labelAt full W x.val (e x).val).testBit h = true := by
  have he := and_bit.mp hp
  have hx (x : V) : ∃ u : V, (labelAt full W x.val u.val).testBit h = true := by
    obtain ⟨u,hu,hp⟩ := anyBits_bit.mp ((allBits_bit hf).mp he.1 x.val x.isLt)
    exact ⟨⟨u,hu⟩,hp⟩
  choose f hf' using hx
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hn
    have ha : x.val ≠ y.val := fun h => hn (Fin.ext h)
    have he' := (allBits_bit hf).mp ((allBits_bit hf).mp he.2 x.val x.isLt) y.val y.isLt
    rw [ite_eq_right ha] at he'
    apply (negBits_bit hf).mp he'
    apply anyBits_bit.mpr
    exact ⟨(f x).val,(f x).isLt,and_bit.mpr ⟨hf' x,hxy.symm ▸ hf' y⟩⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf'⟩

private theorem modelEdge_bit {full h k : ℕ} {W : Matrix} (hf : full.testBit h = true) (e : Equiv.Perm V)
    (he : ∀ x : V, (labelAt full W x.val (e x).val).testBit h = true) (x y : V) :
    (modelEdge full W k x.val y.val).testBit h = true ↔
      (specialRows k (e x).val).testBit (e y).val = true := by
  rw [modelEdge,anyBits_bit]
  constructor
  · rintro ⟨u,hu,hxy⟩
    obtain ⟨v,hv,hy⟩ := anyBits_bit.mp (and_bit.mp hxy).2
    have heu : u = (e x).val := labelAt_unique hf hu (e x).isLt (and_bit.mp hxy).1 (he x)
    by_cases hE : (specialRows k u).testBit v = true
    · have hy' : (labelAt full W y.val v).testBit h = true := by simpa only [hE,ite_true] using hy
      have hev : v = (e y).val := labelAt_unique hf hv (e y).isLt hy' (he y)
      rwa [heu,hev] at hE
    · simp [Bool.eq_false_iff.mpr hE] at hy
  · intro h
    refine ⟨(e x).val,(e x).isLt,and_bit.mpr ⟨he x,anyBits_bit.mpr ⟨(e y).val,(e y).isLt,?_⟩⟩⟩
    simpa only [h,ite_true] using he y

private theorem xor_not_iff {a b : Bool} : !(a ^^ b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

private theorem specialCase_transfer {G : SimpleGraph V} {full h k : ℕ} {N W : Matrix}
    (hf : full.testBit h = true) (hG : Encodes G N h) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 7)
    (hp : (specialCase full N W k).testBit h = true) : Transfer G := by
  simp only [specialCase] at hp
  split at hp
  · simp at hp
  have hs := and_bit.mp hp
  obtain ⟨e,he⟩ := permutation_of_bit hf (and_bit.mp hs.1).2
  have hA (x y : V) : Cvr G x y ↔ (specialRows k (e x).val).testBit (e y).val = true := by
    have hm := (allBits_bit hf).mp ((allBits_bit hf).mp hs.2 x.val x.isLt) y.val y.isLt
    have hN := (negBits_bit hf).mp hm
    rw [Nat.testBit_xor] at hN
    have hfalse := Bool.eq_false_iff.mpr hN
    have hb : !((N x.val y.val).testBit h ^^ (modelEdge full W k x.val y.val).testBit h) = true := by
      rw [hfalse]
      rfl
    exact ((hG x y).symm.trans (xor_not_iff.mp hb)).trans (modelEdge_bit hf e he x y)
  apply transfer_relabel e.symm
  apply special_transfer _ hk₁ hk₂
  intro x y
  rw [cvr_relabel]
  simpa only [Equiv.apply_symm_apply] using (hA (e.symm x) (e.symm y)).symm

theorem terminal_transfer {G : SimpleGraph V} {full h : ℕ} {N W : Matrix}
    (hp : (terminalPass full N W).testBit h = true) (hf : full.testBit h = true)
    (hG : Encodes G N h) : Transfer G := by
  rcases or_bit.mp hp with hr | hr
  · exact allPass_transfer hr hf hG
  · obtain ⟨k,hk,ht⟩ := anyBits_bit.mp hr
    exact specialCase_transfer hf hG (by omega) (by omega) ht

end Vizing12

end

section

namespace Vizing12

def bankCheck (m : ℕ) (D : Deck) (W : Matrix) : Bool :=
  let mask := ones D.width
  terminalPass mask (lowMatrix m 10 mask D.cols) W == mask

theorem bank_valid_of_check {m : ℕ} {D : Deck} {W : Matrix}
    (hc : bankCheck m D W = true) : BankValid m D := by
  intro G hn hp
  obtain ⟨h,hf,hG⟩ := hp
  change (ones D.width).testBit h = true at hf
  have heq : terminalPass (ones D.width) (lowMatrix m 10 (ones D.width) D.cols) W =
      ones D.width := beq_iff_eq.mp hc
  exact terminal_transfer (heq.symm ▸ hf) hf (hG.encodes hn hf)

end Vizing12

end

section

namespace Vizing12

def bankColumn (columns : List (ℕ × Array ℕ)) (i : ℕ) : ℕ :=
  columns.foldr (fun (w,a) rest => a[i]?.getD 0 ||| (rest <<< w)) 0

end Vizing12

end

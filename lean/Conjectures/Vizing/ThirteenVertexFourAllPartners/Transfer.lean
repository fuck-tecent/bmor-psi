import Conjectures.Vizing.ThirteenVertexFourAllPartners.InitialCatalog
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Basis
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Search

section

open Finset
open scoped Classical

namespace Vizing13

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
    ∀ (A : Type) [Fintype A] (G : SimpleGraph A), Fintype.card A = 13 →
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

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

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

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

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

end Vizing13

end

section

open scoped Classical

namespace Vizing13

theorem reduction (hgood : ∀ G : SimpleGraph V, Good G → Transfer G) :
    ∀ (A : Type) [Fintype A] (G : SimpleGraph A), Fintype.card A = 13 →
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

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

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

theorem witness_degree_sum {G : SimpleGraph V} (hs : SmallPack G) {a b c v : V}
    (hc : ∀ z : V, z ≠ v → Cvr G a z ∨ Cvr G b z ∨ Cvr G c z) :
    10 ≤ degree G a + degree G b + degree G c := by
  have pair (x y z : V) (hxy : Meet G x y)
      (cover : ∀ t : V, t ≠ v → Cvr G x t ∨ Cvr G y t ∨ Cvr G z t) :
      10 ≤ degree G x + degree G y + degree G z := by
    obtain ⟨w, hx, hy⟩ := hxy
    have hpos : 0 < (closed G x ∩ closed G y).card :=
      card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_closed.mpr hx, mem_closed.mpr hy⟩⟩
    have hsub : univ.erase v ⊆ (closed G x ∪ closed G y) ∪ closed G z := by
      intro t ht
      simp only [mem_union, mem_closed]
      exact (or_assoc).mpr (cover t (mem_erase.mp ht).1)
    have hlow := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hlow
    have hsum := card_union_add_card_inter (closed G x) (closed G y)
    have htop := card_union_le (closed G x ∪ closed G y) (closed G z)
    rw [card_closed, card_closed] at hsum
    rw [card_closed] at htop
    omega
  rcases hs a b c with hab | hac | hbc
  · exact pair a b c hab hc
  · have h := pair a c b hac (fun t ht => (hc t ht).imp id Or.symm)
    omega
  · have h := pair b c a hbc (fun t ht => (or_assoc.mp (hc t ht).symm))
    omega

theorem degree_at_least_four {G : SimpleGraph V} (hg : Good G) :
    ¬ ∀ x, degree G x ≤ 3 := by
  intro h
  have impossible {i v : V} (hp : Pivot G i v) : False := by
    obtain ⟨x, y, hc, _⟩ := hp
    have := witness_degree_sum hg.2.2 hc
    have hi := h i
    have hx := h x
    have hy := h y
    omega
  obtain ⟨v, hv, _, _⟩ := hg.1 0 0 0
  exact ((edge_witness hg 0 v).resolve_left hv).elim impossible impossible

theorem degree_le_eight {G : SimpleGraph V} (hG : Robust G) (hs : SmallPack G) (r : V) :
    degree G r ≤ 8 := by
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

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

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

theorem root_relabel (G : SimpleGraph V) (r : V) (m : ℕ) (hm : m ≤ 12)
    (hdeg : degree G r = 12 - m) :
    ∃ e : Equiv.Perm V, e 12 = r ∧ ∀ x : V, Cvr G r (e x) ↔ m ≤ x.val := by
  have hl : (univ.filter (fun x : V => m ≤ x.val)).card = 13 - m := by
    have hlt : (univ.filter (fun x : V => x.val < m)).card = m := by
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => x.val < m)
    simpa only [Nat.not_lt, hlt, card_univ, Fintype.card_fin] using (show
      (univ.filter (fun x : V => ¬ x.val < m)).card = 13 - m by
        rw [hlt, card_univ, Fintype.card_fin] at h
        omega)
  have hh : #{x : V | m ≤ x.val} = #{x : V | Cvr G r x} := by
    rw [hl]
    change _ = (closed G r).card
    rw [card_closed, hdeg]
    omega
  obtain ⟨f,hf⟩ := perm_of_card (P := fun x => m ≤ x.val) (Q := Cvr G r) hh
  have hLf : Cvr G r (f 12) := (hf 12).mpr (by simpa using hm)
  let e := f.trans (Equiv.swap (f 12) r)
  have htransport (x : V) : Cvr G r (Equiv.swap (f 12) r x) ↔ Cvr G r x := by
    by_cases hx : x = f 12
    · subst x
      rw [Equiv.swap_apply_left]
      exact iff_of_true (.inl rfl) hLf
    · by_cases hy : x = r
      · subst x
        rw [Equiv.swap_apply_right]
        exact iff_of_true hLf (.inl rfl)
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  exact ⟨e, Equiv.swap_apply_left _ _, fun x => (htransport (f x)).trans (hf x)⟩

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

noncomputable section

private def upperEdges (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter (fun a => a.1 < a.2 ∧ Cvr G a.1 a.2)

private theorem mem_upperEdges (G : SimpleGraph V) (a : V × V) :
    a ∈ upperEdges G ↔ a.1 < a.2 ∧ Cvr G a.1 a.2 := by
  simp [upperEdges]

private def score (m : ℕ) (G : SimpleGraph V) : ℕ :=
  ∑ a ∈ upperEdges G, 170 ^ wt m a.1.val a.2.val

private theorem higher_loss {m : ℕ} {G F : SimpleGraph V}
    (hle : score m F ≤ score m G) {i j : V}
    (hij : i < j) (hG : ¬ Cvr G i j) (hF : Cvr F i j) :
    ∃ a b : V, a < b ∧ wt m i j ≤ wt m a b ∧ Cvr G a b ∧ ¬ Cvr F a b := by
  let s := upperEdges G
  let t := upperEdges F
  let p (a : V × V) : ℕ := 170 ^ wt m a.1.val a.2.val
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
  have hcount : (s \ t).card ≤ 169 := by
    simpa using card_le_card (subset_univ (s \ t))
  have hbudget : 170 * (∑ a ∈ s \ t, p a) ≤ 169 * p (i,j) := by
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
    ∃ k : Equiv.Perm V, k 12 = 12 ∧ (∀ x : V, (k x).val < m ↔ x.val < m) ∧
      ∀ e : Equiv.Perm V, e 12 = 12 →
        (∀ x : V, (e x).val < m ↔ x.val < m) →
        ∀ i j : V, i < j → ¬ Cvr (relabel G k) i j → Cvr (relabel G k) (e i) (e j) →
          ∃ a b : V, a < b ∧ wt m i j ≤ wt m a b ∧ Cvr (relabel G k) a b ∧
            ¬ Cvr (relabel G k) (e a) (e b) := by
  let perms := (univ : Finset (Equiv.Perm V)).filter
    (fun e => e 12 = 12 ∧ ∀ x : V, (e x).val < m ↔ x.val < m)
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

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

theorem reduction_normal
    (hn : ∀ (G : SimpleGraph V) (m : ℕ), 4 ≤ m → m ≤ 8 → Good G → Normal G m → Transfer G)
    (G : SimpleGraph V) (hg : Good G) : Transfer G := by
  obtain ⟨r, _, hr⟩ := exists_max_image (univ : Finset V) (degree G) ⟨0, mem_univ _⟩
  have hmax (x : V) : degree G x ≤ degree G r := hr x (mem_univ _)
  have hlo : 4 ≤ degree G r := by
    by_contra h
    exact degree_at_least_four hg (fun x => (hmax x).trans (by omega))
  have hhi := degree_le_eight hg.1 hg.2.2 r
  let m := 12 - degree G r
  have hm₁ : 4 ≤ m := by dsimp [m]; omega
  have hm₂ : m ≤ 8 := by dsimp [m]; omega
  have hd : degree G r = 12 - m := by dsimp [m]; omega
  obtain ⟨f, hf, hfroot⟩ := root_relabel G r m (by omega) hd
  let F := relabel G f
  have hFr (x : V) : Cvr F 12 x ↔ m ≤ x.val := by
    rw [cvr_relabel f, hf]
    exact hfroot x
  obtain ⟨k, hk, hcut, horder⟩ := normalize_order F m
  have hroot (x : V) : Cvr (relabel F k) 12 x ↔ m ≤ x.val := by
    rw [cvr_relabel k, hk, hFr]
    simpa only [Nat.not_lt] using not_congr (hcut x)
  have hcap (x : V) : degree (relabel F k) x ≤ 12 - m := by
    rw [degree_relabel]
    change degree (relabel G f) (k x) ≤ 12 - m
    rw [degree_relabel, ← hd]
    exact hmax _
  exact transfer_relabel f (transfer_relabel k
    (hn _ m hm₁ hm₂ (good_relabel k (good_relabel f hg)) ⟨hroot, hcap, horder⟩))

end Vizing13

end

section

open Finset
open scoped Classical

namespace Vizing13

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

theorem natLand_bit {a b h : ℕ} : (Nat.land a b).testBit h = true ↔ a.testBit h = true ∧ b.testBit h = true :=
  and_bit

theorem natLor_bit {a b h : ℕ} : (Nat.lor a b).testBit h = true ↔ a.testBit h = true ∨ b.testBit h = true :=
  or_bit

theorem natNeg_bit {full a h : ℕ} (hf : full.testBit h = true) :
    (Nat.xor full a).testBit h = true ↔ a.testBit h ≠ true :=
  negBits_bit hf

private def maskImprove4 (B C D : ℕ) : Bool :=
  let diff := B &&& (C ^^^ D)
  if diff.testBit 0 then C.testBit 0
  else if diff.testBit 1 then C.testBit 1
  else if diff.testBit 2 then C.testBit 2
  else if diff.testBit 3 then C.testBit 3
  else false

private def sup13 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ) (W : Matrix) (B : ℕ) : ℕ :=
  Nat.land (Nat.lor c0 (W B 0)) (Nat.land (Nat.lor c1 (W B 1)) (Nat.land (Nat.lor c2 (W B 2))
  (Nat.land (Nat.lor c3 (W B 3)) (Nat.land (Nat.lor c4 (W B 4)) (Nat.land (Nat.lor c5 (W B 5))
  (Nat.land (Nat.lor c6 (W B 6)) (Nat.land (Nat.lor c7 (W B 7)) (Nat.land (Nat.lor c8 (W B 8))
  (Nat.land (Nat.lor c9 (W B 9)) (Nat.land (Nat.lor c10 (W B 10))
  (Nat.land (Nat.lor c11 (W B 11)) (Nat.lor c12 (W B 12)))))))))))))

private def stepR1_at (full supB a1 a2 a4 a8 : ℕ) : ℕ → ℕ
  | 0 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a1) (Nat.land (Nat.xor full a2) (Nat.land (Nat.xor full a4) (Nat.xor full a8))))
  | 1 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a1) (Nat.lor a2 (Nat.lor a4 a8))) (Nat.land (Nat.xor full a2) (Nat.land (Nat.xor full a4) (Nat.xor full a8))))
  | 2 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a1) (Nat.land (Nat.lor (Nat.xor full a2) (Nat.lor a1 (Nat.lor a4 a8))) (Nat.land (Nat.xor full a4) (Nat.xor full a8))))
  | 3 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a1) (Nat.lor a2 (Nat.lor a4 a8))) (Nat.land (Nat.lor (Nat.xor full a2) (Nat.lor a4 a8)) (Nat.land (Nat.xor full a4) (Nat.xor full a8))))
  | 4 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a1) (Nat.land (Nat.xor full a2) (Nat.land (Nat.lor (Nat.xor full a4) (Nat.lor a1 (Nat.lor a2 a8))) (Nat.xor full a8))))
  | 5 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a1) (Nat.lor a2 (Nat.lor a4 a8))) (Nat.land (Nat.xor full a2) (Nat.land (Nat.lor (Nat.xor full a4) (Nat.lor a2 a8)) (Nat.xor full a8))))
  | 6 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a1) (Nat.land (Nat.lor (Nat.xor full a2) (Nat.lor a1 (Nat.lor a4 a8))) (Nat.land (Nat.lor (Nat.xor full a4) (Nat.lor a1 a8)) (Nat.xor full a8))))
  | 7 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a1) (Nat.lor a2 (Nat.lor a4 a8))) (Nat.land (Nat.lor (Nat.xor full a2) (Nat.lor a4 a8)) (Nat.lor (Nat.xor full a4) a8)))
  | 8 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a1) (Nat.land (Nat.xor full a2) (Nat.land (Nat.xor full a4) (Nat.lor (Nat.xor full a8) (Nat.lor a1 (Nat.lor a2 a4))))))
  | 9 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a1) (Nat.lor a2 (Nat.lor a4 a8))) (Nat.land (Nat.xor full a2) (Nat.land (Nat.xor full a4) (Nat.lor (Nat.xor full a8) (Nat.lor a2 a4)))))
  | 10 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a1) (Nat.land (Nat.lor (Nat.xor full a2) (Nat.lor a1 (Nat.lor a4 a8))) (Nat.land (Nat.xor full a4) (Nat.lor (Nat.xor full a8) (Nat.lor a1 a4)))))
  | 11 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a1) (Nat.lor a2 (Nat.lor a4 a8))) (Nat.land (Nat.lor (Nat.xor full a2) (Nat.lor a4 a8)) (Nat.lor (Nat.xor full a8) a4)))
  | 12 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a1) (Nat.land (Nat.xor full a2) (Nat.land (Nat.lor (Nat.xor full a4) (Nat.lor a1 (Nat.lor a2 a8))) (Nat.lor (Nat.xor full a8) (Nat.lor a1 a2)))))
  | 13 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a1) (Nat.lor a2 (Nat.lor a4 a8))) (Nat.land (Nat.lor (Nat.xor full a4) (Nat.lor a2 a8)) (Nat.lor (Nat.xor full a8) a2)))
  | 14 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a2) (Nat.lor a1 (Nat.lor a4 a8))) (Nat.land (Nat.lor (Nat.xor full a4) (Nat.lor a1 a8)) (Nat.lor (Nat.xor full a8) a1)))
  | _ => full
private def stepR1 (full : ℕ) (sup : ℕ → ℕ) (a1 a2 a4 a8 : ℕ) : ℕ :=
  Nat.land (Nat.lor a1 (Nat.lor a2 (Nat.lor a4 a8))) (Nat.land (stepR1_at full (sup 0) a1 a2 a4 a8 0) (Nat.land (stepR1_at full (sup 1) a1 a2 a4 a8 1) (Nat.land (stepR1_at full (sup 2) a1 a2 a4 a8 2) (Nat.land (stepR1_at full (sup 3) a1 a2 a4 a8 3) (Nat.land (stepR1_at full (sup 4) a1 a2 a4 a8 4) (Nat.land (stepR1_at full (sup 5) a1 a2 a4 a8 5) (Nat.land (stepR1_at full (sup 6) a1 a2 a4 a8 6) (Nat.land (stepR1_at full (sup 7) a1 a2 a4 a8 7) (Nat.land (stepR1_at full (sup 8) a1 a2 a4 a8 8) (Nat.land (stepR1_at full (sup 9) a1 a2 a4 a8 9) (Nat.land (stepR1_at full (sup 10) a1 a2 a4 a8 10) (Nat.land (stepR1_at full (sup 11) a1 a2 a4 a8 11) (Nat.land (stepR1_at full (sup 12) a1 a2 a4 a8 12) (Nat.land (stepR1_at full (sup 13) a1 a2 a4 a8 13) (stepR1_at full (sup 14) a1 a2 a4 a8 14)))))))))))))))

private def stepR2_at (full supB a3 a5 a6 a9 a10 a12 : ℕ) : ℕ → ℕ
  | 0 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a3) (Nat.land (Nat.xor full a5) (Nat.land (Nat.xor full a6) (Nat.land (Nat.xor full a9) (Nat.land (Nat.xor full a10) (Nat.xor full a12))))))
  | 1 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.land (Nat.lor (Nat.xor full a5) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.land (Nat.xor full a6) (Nat.land (Nat.lor (Nat.xor full a9) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.land (Nat.xor full a10) (Nat.xor full a12))))))
  | 2 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a5 (Nat.lor a9 a12))) (Nat.land (Nat.xor full a5) (Nat.land (Nat.lor (Nat.xor full a6) (Nat.lor a5 (Nat.lor a9 a12))) (Nat.land (Nat.xor full a9) (Nat.land (Nat.lor (Nat.xor full a10) (Nat.lor a5 (Nat.lor a9 a12))) (Nat.xor full a12))))))
  | 3 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a5 (Nat.lor a6 (Nat.lor a9 (Nat.lor a10 a12))))) (Nat.land (Nat.lor (Nat.xor full a5) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.land (Nat.lor (Nat.xor full a6) a12) (Nat.land (Nat.lor (Nat.xor full a9) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.lor (Nat.xor full a10) a12)))))
  | 4 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a3) (Nat.land (Nat.lor (Nat.xor full a5) (Nat.lor a3 (Nat.lor a9 a10))) (Nat.land (Nat.lor (Nat.xor full a6) (Nat.lor a3 (Nat.lor a9 a10))) (Nat.land (Nat.xor full a9) (Nat.land (Nat.xor full a10) (Nat.lor (Nat.xor full a12) (Nat.lor a3 (Nat.lor a9 a10))))))))
  | 5 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.land (Nat.lor (Nat.xor full a5) (Nat.lor a3 (Nat.lor a6 (Nat.lor a9 (Nat.lor a10 a12))))) (Nat.land (Nat.lor (Nat.xor full a6) a10) (Nat.land (Nat.lor (Nat.xor full a9) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.lor (Nat.xor full a12) a10)))))
  | 6 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a5 (Nat.lor a9 a12))) (Nat.land (Nat.lor (Nat.xor full a5) a9) (Nat.land (Nat.lor (Nat.xor full a6) (Nat.lor a3 (Nat.lor a5 (Nat.lor a9 (Nat.lor a10 a12))))) (Nat.land (Nat.lor (Nat.xor full a10) (Nat.lor a5 (Nat.lor a9 a12))) (Nat.lor (Nat.xor full a12) a9)))))
  | 7 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a5 (Nat.lor a6 (Nat.lor a9 (Nat.lor a10 a12))))) (Nat.land (Nat.lor (Nat.xor full a5) (Nat.lor a6 (Nat.lor a9 (Nat.lor a10 a12)))) (Nat.lor (Nat.xor full a6) (Nat.lor a10 a12))))
  | 8 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a3) (Nat.land (Nat.xor full a5) (Nat.land (Nat.xor full a6) (Nat.land (Nat.lor (Nat.xor full a9) (Nat.lor a3 (Nat.lor a5 a6))) (Nat.land (Nat.lor (Nat.xor full a10) (Nat.lor a3 (Nat.lor a5 a6))) (Nat.lor (Nat.xor full a12) (Nat.lor a3 (Nat.lor a5 a6))))))))
  | 9 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.land (Nat.lor (Nat.xor full a5) (Nat.lor a6 (Nat.lor a10 a12))) (Nat.land (Nat.lor (Nat.xor full a9) (Nat.lor a3 (Nat.lor a5 (Nat.lor a6 (Nat.lor a10 a12))))) (Nat.land (Nat.lor (Nat.xor full a10) a6) (Nat.lor (Nat.xor full a12) a6)))))
  | 10 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a5 (Nat.lor a9 a12))) (Nat.land (Nat.lor (Nat.xor full a6) (Nat.lor a5 (Nat.lor a9 a12))) (Nat.land (Nat.lor (Nat.xor full a9) a5) (Nat.land (Nat.lor (Nat.xor full a10) (Nat.lor a3 (Nat.lor a5 (Nat.lor a6 (Nat.lor a9 a12))))) (Nat.lor (Nat.xor full a12) a5)))))
  | 11 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a3) (Nat.lor a5 (Nat.lor a6 (Nat.lor a9 (Nat.lor a10 a12))))) (Nat.land (Nat.lor (Nat.xor full a9) (Nat.lor a5 (Nat.lor a6 (Nat.lor a10 a12)))) (Nat.lor (Nat.xor full a10) (Nat.lor a6 a12))))
  | 12 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a5) (Nat.lor a3 (Nat.lor a9 a10))) (Nat.land (Nat.lor (Nat.xor full a6) (Nat.lor a3 (Nat.lor a9 a10))) (Nat.land (Nat.lor (Nat.xor full a9) a3) (Nat.land (Nat.lor (Nat.xor full a10) a3) (Nat.lor (Nat.xor full a12) (Nat.lor a3 (Nat.lor a5 (Nat.lor a6 (Nat.lor a9 a10)))))))))
  | 13 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a5) (Nat.lor a3 (Nat.lor a6 (Nat.lor a9 (Nat.lor a10 a12))))) (Nat.land (Nat.lor (Nat.xor full a9) (Nat.lor a3 (Nat.lor a6 (Nat.lor a10 a12)))) (Nat.lor (Nat.xor full a12) (Nat.lor a6 a10))))
  | 14 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a6) (Nat.lor a3 (Nat.lor a5 (Nat.lor a9 (Nat.lor a10 a12))))) (Nat.land (Nat.lor (Nat.xor full a10) (Nat.lor a3 (Nat.lor a5 (Nat.lor a9 a12)))) (Nat.lor (Nat.xor full a12) (Nat.lor a5 a9))))
  | _ => full
private def stepR2 (full : ℕ) (sup : ℕ → ℕ) (a3 a5 a6 a9 a10 a12 : ℕ) : ℕ :=
  Nat.land (Nat.lor a3 (Nat.lor a5 (Nat.lor a6 (Nat.lor a9 (Nat.lor a10 a12))))) (Nat.land (stepR2_at full (sup 0) a3 a5 a6 a9 a10 a12 0) (Nat.land (stepR2_at full (sup 1) a3 a5 a6 a9 a10 a12 1) (Nat.land (stepR2_at full (sup 2) a3 a5 a6 a9 a10 a12 2) (Nat.land (stepR2_at full (sup 3) a3 a5 a6 a9 a10 a12 3) (Nat.land (stepR2_at full (sup 4) a3 a5 a6 a9 a10 a12 4) (Nat.land (stepR2_at full (sup 5) a3 a5 a6 a9 a10 a12 5) (Nat.land (stepR2_at full (sup 6) a3 a5 a6 a9 a10 a12 6) (Nat.land (stepR2_at full (sup 7) a3 a5 a6 a9 a10 a12 7) (Nat.land (stepR2_at full (sup 8) a3 a5 a6 a9 a10 a12 8) (Nat.land (stepR2_at full (sup 9) a3 a5 a6 a9 a10 a12 9) (Nat.land (stepR2_at full (sup 10) a3 a5 a6 a9 a10 a12 10) (Nat.land (stepR2_at full (sup 11) a3 a5 a6 a9 a10 a12 11) (Nat.land (stepR2_at full (sup 12) a3 a5 a6 a9 a10 a12 12) (Nat.land (stepR2_at full (sup 13) a3 a5 a6 a9 a10 a12 13) (stepR2_at full (sup 14) a3 a5 a6 a9 a10 a12 14)))))))))))))))

private def stepR3_at (full supB a7 a11 a13 a14 : ℕ) : ℕ → ℕ
  | 0 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.xor full a7) (Nat.land (Nat.xor full a11) (Nat.land (Nat.xor full a13) (Nat.xor full a14))))
  | 1 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a7) a14) (Nat.land (Nat.lor (Nat.xor full a11) a14) (Nat.lor (Nat.xor full a13) a14)))
  | 2 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a7) a13) (Nat.land (Nat.lor (Nat.xor full a11) a13) (Nat.lor (Nat.xor full a14) a13)))
  | 3 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a7) (Nat.lor a13 a14)) (Nat.lor (Nat.xor full a11) (Nat.lor a13 a14)))
  | 4 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a7) a11) (Nat.land (Nat.lor (Nat.xor full a13) a11) (Nat.lor (Nat.xor full a14) a11)))
  | 5 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a7) (Nat.lor a11 a14)) (Nat.lor (Nat.xor full a13) (Nat.lor a11 a14)))
  | 6 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a7) (Nat.lor a11 a13)) (Nat.lor (Nat.xor full a14) (Nat.lor a11 a13)))
  | 7 => Nat.lor (Nat.xor full supB) (Nat.lor (Nat.xor full a7) (Nat.lor a11 (Nat.lor a13 a14)))
  | 8 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a11) a7) (Nat.land (Nat.lor (Nat.xor full a13) a7) (Nat.lor (Nat.xor full a14) a7)))
  | 9 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a11) (Nat.lor a7 a14)) (Nat.lor (Nat.xor full a13) (Nat.lor a7 a14)))
  | 10 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a11) (Nat.lor a7 a13)) (Nat.lor (Nat.xor full a14) (Nat.lor a7 a13)))
  | 11 => Nat.lor (Nat.xor full supB) (Nat.lor (Nat.xor full a11) (Nat.lor a7 (Nat.lor a13 a14)))
  | 12 => Nat.lor (Nat.xor full supB) (Nat.land (Nat.lor (Nat.xor full a13) (Nat.lor a7 a11)) (Nat.lor (Nat.xor full a14) (Nat.lor a7 a11)))
  | 13 => Nat.lor (Nat.xor full supB) (Nat.lor (Nat.xor full a13) (Nat.lor a7 (Nat.lor a11 a14)))
  | 14 => Nat.lor (Nat.xor full supB) (Nat.lor (Nat.xor full a14) (Nat.lor a7 (Nat.lor a11 a13)))
  | _ => full
private def stepR3 (full : ℕ) (sup : ℕ → ℕ) (a7 a11 a13 a14 : ℕ) : ℕ :=
  Nat.land (Nat.lor a7 (Nat.lor a11 (Nat.lor a13 a14))) (Nat.land (stepR3_at full (sup 0) a7 a11 a13 a14 0) (Nat.land (stepR3_at full (sup 1) a7 a11 a13 a14 1) (Nat.land (stepR3_at full (sup 2) a7 a11 a13 a14 2) (Nat.land (stepR3_at full (sup 3) a7 a11 a13 a14 3) (Nat.land (stepR3_at full (sup 4) a7 a11 a13 a14 4) (Nat.land (stepR3_at full (sup 5) a7 a11 a13 a14 5) (Nat.land (stepR3_at full (sup 6) a7 a11 a13 a14 6) (Nat.land (stepR3_at full (sup 7) a7 a11 a13 a14 7) (Nat.land (stepR3_at full (sup 8) a7 a11 a13 a14 8) (Nat.land (stepR3_at full (sup 9) a7 a11 a13 a14 9) (Nat.land (stepR3_at full (sup 10) a7 a11 a13 a14 10) (Nat.land (stepR3_at full (sup 11) a7 a11 a13 a14 11) (Nat.land (stepR3_at full (sup 12) a7 a11 a13 a14 12) (Nat.land (stepR3_at full (sup 13) a7 a11 a13 a14 13) (stepR3_at full (sup 14) a7 a11 a13 a14 14)))))))))))))))

private def stepR0 (full : ℕ) (W : Matrix) : ℕ :=
  let s (B : ℕ) := Nat.xor full (sup13 0 0 0 0 0 0 0 0 0 0 0 0 0 W B)
  Nat.land (s 0) (Nat.land (s 1) (Nat.land (s 2) (Nat.land (s 3) (Nat.land (s 4)
  (Nat.land (s 5) (Nat.land (s 6) (Nat.land (s 7) (Nat.land (s 8) (Nat.land (s 9)
  (Nat.land (s 10) (Nat.land (s 11) (Nat.land (s 12) (Nat.land (s 13) (s 14))))))))))))))

private def runS1 (full : ℕ) (N W : Matrix) (i : ℕ) : ℕ :=
  let sup := sup13 (N i 0) (N i 1) (N i 2) (N i 3) (N i 4) (N i 5) (N i 6)
    (N i 7) (N i 8) (N i 9) (N i 10) (N i 11) (N i 12) W
  stepR1 full sup (W 1 i) (W 2 i) (W 4 i) (W 8 i)

private def runS2 (full : ℕ) (N W : Matrix) (i j : ℕ) : ℕ :=
  let sup := sup13 (Nat.lor (N i 0) (N j 0)) (Nat.lor (N i 1) (N j 1)) (Nat.lor (N i 2) (N j 2))
    (Nat.lor (N i 3) (N j 3)) (Nat.lor (N i 4) (N j 4)) (Nat.lor (N i 5) (N j 5))
    (Nat.lor (N i 6) (N j 6)) (Nat.lor (N i 7) (N j 7)) (Nat.lor (N i 8) (N j 8))
    (Nat.lor (N i 9) (N j 9)) (Nat.lor (N i 10) (N j 10)) (Nat.lor (N i 11) (N j 11))
    (Nat.lor (N i 12) (N j 12)) W
  stepR2 full sup (Nat.land (W 3 i) (W 3 j)) (Nat.land (W 5 i) (W 5 j)) (Nat.land (W 6 i) (W 6 j))
    (Nat.land (W 9 i) (W 9 j)) (Nat.land (W 10 i) (W 10 j)) (Nat.land (W 12 i) (W 12 j))

private def runS3 (full : ℕ) (N W : Matrix) (i j k : ℕ) : ℕ :=
  let c (x : ℕ) := Nat.lor (Nat.lor (N i x) (N j x)) (N k x)
  let sup := sup13 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    (c 7) (c 8) (c 9) (c 10) (c 11) (c 12) W
  let f (b : ℕ) := Nat.land (Nat.land (W b i) (W b j)) (W b k)
  stepR3 full sup (f 7) (f 11) (f 13) (f 14)

private def loop1 (full : ℕ) (N W : Matrix) : ℕ → ℕ
  | 0 => full
  | i + 1 => Nat.land (runS1 full N W i) (loop1 full N W i)

private def loop2b (full : ℕ) (N W : Matrix) (j : ℕ) : ℕ → ℕ
  | 0 => full
  | i + 1 => Nat.land (runS2 full N W i j) (loop2b full N W j i)

private def loop2 (full : ℕ) (N W : Matrix) : ℕ → ℕ
  | 0 => full
  | j + 1 => Nat.land (loop2b full N W j j) (loop2 full N W j)

private def loop3c (full : ℕ) (N W : Matrix) (j k : ℕ) : ℕ → ℕ
  | 0 => full
  | i + 1 => Nat.land (runS3 full N W i j k) (loop3c full N W j k i)

private def loop3b (full : ℕ) (N W : Matrix) (k : ℕ) : ℕ → ℕ
  | 0 => full
  | j + 1 => Nat.land (loop3c full N W j k j) (loop3b full N W k j)

private def loop3 (full : ℕ) (N W : Matrix) : ℕ → ℕ
  | 0 => full
  | k + 1 => Nat.land (loop3b full N W k k) (loop3 full N W k)

private def monoPair (full : ℕ) (W : Matrix) (A B : ℕ) : ℕ :=
  Nat.land (Nat.lor (Nat.xor full (W A 0)) (W B 0))
  (Nat.land (Nat.lor (Nat.xor full (W A 1)) (W B 1))
  (Nat.land (Nat.lor (Nat.xor full (W A 2)) (W B 2))
  (Nat.land (Nat.lor (Nat.xor full (W A 3)) (W B 3))
  (Nat.land (Nat.lor (Nat.xor full (W A 4)) (W B 4))
  (Nat.land (Nat.lor (Nat.xor full (W A 5)) (W B 5))
  (Nat.land (Nat.lor (Nat.xor full (W A 6)) (W B 6))
  (Nat.land (Nat.lor (Nat.xor full (W A 7)) (W B 7))
  (Nat.land (Nat.lor (Nat.xor full (W A 8)) (W B 8))
  (Nat.land (Nat.lor (Nat.xor full (W A 9)) (W B 9))
  (Nat.land (Nat.lor (Nat.xor full (W A 10)) (W B 10))
  (Nat.land (Nat.lor (Nat.xor full (W A 11)) (W B 11))
            (Nat.lor (Nat.xor full (W A 12)) (W B 12)))))))))))))

private def monoStep4 (full : ℕ) (W : Matrix) : ℕ :=
  let m := monoPair full W
  Nat.land (m 0 1) (Nat.land (m 0 2) (Nat.land (m 0 4) (Nat.land (m 0 8)
  (Nat.land (m 1 3) (Nat.land (m 1 5) (Nat.land (m 1 9)
  (Nat.land (m 2 3) (Nat.land (m 2 6) (Nat.land (m 2 10)
  (Nat.land (m 4 5) (Nat.land (m 4 6) (Nat.land (m 4 12)
  (Nat.land (m 8 9) (Nat.land (m 8 10) (Nat.land (m 8 12)
  (Nat.land (m 3 7) (Nat.land (m 3 11) (Nat.land (m 5 7) (Nat.land (m 5 13)
  (Nat.land (m 6 7) (Nat.land (m 6 14) (Nat.land (m 9 11) (Nat.land (m 9 13)
  (Nat.land (m 10 11) (Nat.land (m 10 14) (Nat.land (m 12 13) (m 12 14)))))))))))))))))))))))))))

def allPass (full : ℕ) (N W : Matrix) : ℕ :=
  Nat.land (monoStep4 full W)
    (Nat.land (stepR0 full W) (Nat.land (loop1 full N W 13) (Nat.land (loop2 full N W 13) (loop3 full N W 13))))

noncomputable section

private theorem one_shiftLeft_testBit (x v : ℕ) : (1 <<< x).testBit v = true ↔ v = x := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

private theorem maskImprove4_iff {B C D : ℕ} : maskImprove4 B C D = true →
    Improves (bitSet 4 B) (bitSet 4 C) (bitSet 4 D) := by
  have step (i : Fin 4) (hdiff : (B &&& (C ^^^ D)).testBit i.val = true)
      (hC : C.testBit i.val = true)
      (hprev : ∀ j : Fin 4, j < i → (B &&& (C ^^^ D)).testBit j.val = false) :
      Improves (bitSet 4 B) (bitSet 4 C) (bitSet 4 D) := by
    have h1 := and_bit.mp hdiff
    have hD : D.testBit i.val = false := by
      have hx := h1.2
      rw [Nat.testBit_xor, hC] at hx
      cases h : D.testBit i.val <;> simp_all
    refine ⟨i, mem_bitSet.mpr h1.1, mem_bitSet.mpr hC, fun h => by rw [mem_bitSet.mp h] at hD; contradiction, ?_⟩
    intro j hj hBj
    have hp := hprev j hj
    rw [Nat.testBit_and, mem_bitSet.mp hBj, Bool.true_and, Nat.testBit_xor] at hp
    have heq : C.testBit j.val = D.testBit j.val := by
      cases hc : C.testBit j.val <;> cases hd : D.testBit j.val <;> simp_all
    simp only [mem_bitSet, heq]
  intro h
  unfold maskImprove4 at h
  dsimp only at h
  split at h
  · next h0 => exact step 0 h0 h (fun j hj => by omega)
  · next h0 =>
    split at h
    · next h1 =>
      exact step 1 h1 h (fun j hj => by
        have : j = 0 := Fin.ext (by omega)
        subst this; exact Bool.eq_false_iff.mpr h0)
    · next h1 =>
      split at h
      · next h2 =>
        exact step 2 h2 h (fun j hj => by
          fin_cases j
          · exact Bool.eq_false_iff.mpr h0
          · exact Bool.eq_false_iff.mpr h1
          all_goals exact absurd hj (by decide))
      · next h2 =>
        split at h
        · next h3 =>
          exact step 3 h3 h (fun j hj => by
            fin_cases j
            · exact Bool.eq_false_iff.mpr h0
            · exact Bool.eq_false_iff.mpr h1
            · exact Bool.eq_false_iff.mpr h2
            · exact absurd hj (by decide))
        · simp at h

private theorem sup13_bit {h B : ℕ} {W : Matrix} {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ}
    (h0 : c0.testBit h = true ∨ (W B 0).testBit h = true)
    (h1 : c1.testBit h = true ∨ (W B 1).testBit h = true)
    (h2 : c2.testBit h = true ∨ (W B 2).testBit h = true)
    (h3 : c3.testBit h = true ∨ (W B 3).testBit h = true)
    (h4 : c4.testBit h = true ∨ (W B 4).testBit h = true)
    (h5 : c5.testBit h = true ∨ (W B 5).testBit h = true)
    (h6 : c6.testBit h = true ∨ (W B 6).testBit h = true)
    (h7 : c7.testBit h = true ∨ (W B 7).testBit h = true)
    (h8 : c8.testBit h = true ∨ (W B 8).testBit h = true)
    (h9 : c9.testBit h = true ∨ (W B 9).testBit h = true)
    (h10 : c10.testBit h = true ∨ (W B 10).testBit h = true)
    (h11 : c11.testBit h = true ∨ (W B 11).testBit h = true)
    (h12 : c12.testBit h = true ∨ (W B 12).testBit h = true) :
    (sup13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W B).testBit h = true := by
  simp only [sup13, natLand_bit, natLor_bit]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private theorem stepR1_at_bit {full h B C supB a1 a2 a4 a8 : ℕ} (hf : full.testBit h = true)
    (hB : B < 15) (hstep : (stepR1_at full supB a1 a2 a4 a8 B).testBit h = true)
    (hsup : supB.testBit h = true) (hC : C ∈ [1,2,4,8])
    (hu : B ||| C ≠ 15)
    (hfit : (match C with | 1 => a1 | 2 => a2 | 4 => a4 | 8 => a8 | _ => 0).testBit h = true) :
    ∃ D ∈ [1,2,4,8], maskImprove4 B C D = true ∧
      (match D with | 1 => a1 | 2 => a2 | 4 => a4 | 8 => a8 | _ => 0).testBit h = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  interval_cases B
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc1)
    · exact absurd hfit ((natNeg_bit hf).mp hc2)
    · exact absurd hfit ((natNeg_bit hf).mp hc4)
    · exact absurd hfit ((natNeg_bit hf).mp hc8)
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc1).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc2)
    · exact absurd hfit ((natNeg_bit hf).mp hc4)
    · exact absurd hfit ((natNeg_bit hf).mp hc8)
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc1)
    · have hd := (natLor_bit.mp hc2).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc4)
    · exact absurd hfit ((natNeg_bit hf).mp hc8)
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc1).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc2).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨4, by decide, by decide, h0⟩
      · exact ⟨8, by decide, by decide, h1⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc4)
    · exact absurd hfit ((natNeg_bit hf).mp hc8)
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc1)
    · exact absurd hfit ((natNeg_bit hf).mp hc2)
    · have hd := (natLor_bit.mp hc4).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨2, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc8)
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc1).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc2)
    · have hd := (natLor_bit.mp hc4).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨8, by decide, by decide, h1⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc8)
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc1)
    · have hd := (natLor_bit.mp hc2).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc4).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨8, by decide, by decide, h1⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc8)
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc1).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc2).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨4, by decide, by decide, h0⟩
      · exact ⟨8, by decide, by decide, h1⟩
    · exact ⟨8, by decide, by decide, (natLor_bit.mp hc4).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact absurd rfl hu
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc1)
    · exact absurd hfit ((natNeg_bit hf).mp hc2)
    · exact absurd hfit ((natNeg_bit hf).mp hc4)
    · have hd := (natLor_bit.mp hc8).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨2, by decide, by decide, h1⟩
      · exact ⟨4, by decide, by decide, h2⟩
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc1).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc2)
    · exact absurd hfit ((natNeg_bit hf).mp hc4)
    · have hd := (natLor_bit.mp hc8).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc1)
    · have hd := (natLor_bit.mp hc2).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc4)
    · have hd := (natLor_bit.mp hc8).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc1).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc2).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨4, by decide, by decide, h0⟩
      · exact ⟨8, by decide, by decide, h1⟩
    · exact absurd rfl hu
    · exact ⟨4, by decide, by decide, (natLor_bit.mp hc8).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc1)
    · exact absurd hfit ((natNeg_bit hf).mp hc2)
    · have hd := (natLor_bit.mp hc4).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨2, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc8).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨2, by decide, by decide, h1⟩
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc1, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc1).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc4).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨2, by decide, by decide, h0⟩
      · exact ⟨8, by decide, by decide, h1⟩
    · exact ⟨2, by decide, by decide, (natLor_bit.mp hc8).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR1_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc2, hc4, hc8⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc2).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨4, by decide, by decide, h1⟩
      · exact ⟨8, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc4).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨1, by decide, by decide, h0⟩
      · exact ⟨8, by decide, by decide, h1⟩
    · exact ⟨1, by decide, by decide, (natLor_bit.mp hc8).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩

private theorem stepR2_at_bit {full h B C supB a3 a5 a6 a9 a10 a12 : ℕ} (hf : full.testBit h = true)
    (hB : B < 15) (hstep : (stepR2_at full supB a3 a5 a6 a9 a10 a12 B).testBit h = true)
    (hsup : supB.testBit h = true) (hC : C ∈ [3,5,6,9,10,12])
    (hu : B ||| C ≠ 15)
    (hfit : (match C with | 3 => a3 | 5 => a5 | 6 => a6 | 9 => a9 | 10 => a10 | 12 => a12 | _ => 0).testBit h = true) :
    ∃ D ∈ [3,5,6,9,10,12], maskImprove4 B C D = true ∧
      (match D with | 3 => a3 | 5 => a5 | 6 => a6 | 9 => a9 | 10 => a10 | 12 => a12 | _ => 0).testBit h = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  interval_cases B
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6, hc9, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc3)
    · exact absurd hfit ((natNeg_bit hf).mp hc5)
    · exact absurd hfit ((natNeg_bit hf).mp hc6)
    · exact absurd hfit ((natNeg_bit hf).mp hc9)
    · exact absurd hfit ((natNeg_bit hf).mp hc10)
    · exact absurd hfit ((natNeg_bit hf).mp hc12)
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6, hc9, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc6)
    · have hd := (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc10)
    · exact absurd hfit ((natNeg_bit hf).mp hc12)
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6, hc9, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc5)
    · have hd := (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc9)
    · have hd := (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc12)
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6, hc9, hc10⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨6, by decide, by decide, h1⟩
      · exact ⟨9, by decide, by decide, h2⟩
      · exact ⟨10, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · have hd := (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact ⟨12, by decide, by decide, (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · have hd := (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact ⟨12, by decide, by decide, (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact absurd rfl hu
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6, hc9, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc3)
    · have hd := (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨10, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨10, by decide, by decide, h2⟩
    · exact absurd hfit ((natNeg_bit hf).mp hc9)
    · exact absurd hfit ((natNeg_bit hf).mp hc10)
    · have hd := (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨10, by decide, by decide, h2⟩
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6, hc9, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨6, by decide, by decide, h1⟩
      · exact ⟨9, by decide, by decide, h2⟩
      · exact ⟨10, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · exact ⟨10, by decide, by decide, (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · have hd := (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact absurd rfl hu
    · exact ⟨10, by decide, by decide, (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact ⟨9, by decide, by decide, (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · have hd := (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨9, by decide, by decide, h2⟩
      · exact ⟨10, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact ⟨9, by decide, by decide, (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨6, by decide, by decide, h1⟩
      · exact ⟨9, by decide, by decide, h2⟩
      · exact ⟨10, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · have hd := (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨10, by decide, by decide, h2⟩
      · exact ⟨12, by decide, by decide, h3⟩
    · have hd := (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨10, by decide, by decide, h0⟩
      · exact ⟨12, by decide, by decide, h1⟩
    · exact absurd rfl hu
    · exact absurd rfl hu
    · exact absurd rfl hu
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc6, hc9, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc3)
    · exact absurd hfit ((natNeg_bit hf).mp hc5)
    · exact absurd hfit ((natNeg_bit hf).mp hc6)
    · have hd := (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨6, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨6, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨6, by decide, by decide, h2⟩
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc5, hc9, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨6, by decide, by decide, h2⟩
      · exact ⟨10, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · exact ⟨6, by decide, by decide, (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact ⟨6, by decide, by decide, (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc6, hc9, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨12, by decide, by decide, h2⟩
    · exact ⟨5, by decide, by decide, (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · have hd := (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨6, by decide, by decide, h2⟩
      · exact ⟨9, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · exact ⟨5, by decide, by decide, (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc3, hc9, hc10⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc3).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨6, by decide, by decide, h1⟩
      · exact ⟨9, by decide, by decide, h2⟩
      · exact ⟨10, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · exact absurd rfl hu
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨6, by decide, by decide, h1⟩
      · exact ⟨10, by decide, by decide, h2⟩
      · exact ⟨12, by decide, by decide, h3⟩
    · have hd := (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨12, by decide, by decide, h1⟩
    · exact absurd rfl hu
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc5, hc6, hc9, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨10, by decide, by decide, h2⟩
    · have hd := (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩
      · exact ⟨10, by decide, by decide, h2⟩
    · exact ⟨3, by decide, by decide, (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact ⟨3, by decide, by decide, (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · have hd := (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨6, by decide, by decide, h2⟩
      · exact ⟨9, by decide, by decide, h3⟩
      · exact ⟨10, by decide, by decide, h4⟩
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc5, hc9, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc5).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨6, by decide, by decide, h1⟩
      · exact ⟨9, by decide, by decide, h2⟩
      · exact ⟨10, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc9).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨6, by decide, by decide, h1⟩
      · exact ⟨10, by decide, by decide, h2⟩
      · exact ⟨12, by decide, by decide, h3⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨6, by decide, by decide, h0⟩
      · exact ⟨10, by decide, by decide, h1⟩
  · dsimp only [stepR2_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc6, hc10, hc12⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc6).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3 | h4
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨9, by decide, by decide, h2⟩
      · exact ⟨10, by decide, by decide, h3⟩
      · exact ⟨12, by decide, by decide, h4⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc10).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2 | h3
      · exact ⟨3, by decide, by decide, h0⟩
      · exact ⟨5, by decide, by decide, h1⟩
      · exact ⟨9, by decide, by decide, h2⟩
      · exact ⟨12, by decide, by decide, h3⟩
    · have hd := (natLor_bit.mp hc12).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨5, by decide, by decide, h0⟩
      · exact ⟨9, by decide, by decide, h1⟩

private theorem stepR3_at_bit {full h B C supB a7 a11 a13 a14 : ℕ} (hf : full.testBit h = true)
    (hB : B < 15) (hstep : (stepR3_at full supB a7 a11 a13 a14 B).testBit h = true)
    (hsup : supB.testBit h = true) (hC : C ∈ [7,11,13,14])
    (hu : B ||| C ≠ 15)
    (hfit : (match C with | 7 => a7 | 11 => a11 | 13 => a13 | 14 => a14 | _ => 0).testBit h = true) :
    ∃ D ∈ [7,11,13,14], maskImprove4 B C D = true ∧
      (match D with | 7 => a7 | 11 => a11 | 13 => a13 | 14 => a14 | _ => 0).testBit h = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  interval_cases B
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc7, hc11, hc13, hc14⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd hfit ((natNeg_bit hf).mp hc7)
    · exact absurd hfit ((natNeg_bit hf).mp hc11)
    · exact absurd hfit ((natNeg_bit hf).mp hc13)
    · exact absurd hfit ((natNeg_bit hf).mp hc14)
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc7, hc11, hc13⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨14, by decide, by decide, (natLor_bit.mp hc7).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact ⟨14, by decide, by decide, (natLor_bit.mp hc11).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact ⟨14, by decide, by decide, (natLor_bit.mp hc13).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact absurd rfl hu
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc7, hc11, hc14⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨13, by decide, by decide, (natLor_bit.mp hc7).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact ⟨13, by decide, by decide, (natLor_bit.mp hc11).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact absurd rfl hu
    · exact ⟨13, by decide, by decide, (natLor_bit.mp hc14).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc7, hc11⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc7).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨13, by decide, by decide, h0⟩
      · exact ⟨14, by decide, by decide, h1⟩
    · have hd := (natLor_bit.mp hc11).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨13, by decide, by decide, h0⟩
      · exact ⟨14, by decide, by decide, h1⟩
    · exact absurd rfl hu
    · exact absurd rfl hu
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc7, hc13, hc14⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide, (natLor_bit.mp hc7).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact absurd rfl hu
    · exact ⟨11, by decide, by decide, (natLor_bit.mp hc13).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact ⟨11, by decide, by decide, (natLor_bit.mp hc14).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc7, hc13⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc7).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨11, by decide, by decide, h0⟩
      · exact ⟨14, by decide, by decide, h1⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc13).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨11, by decide, by decide, h0⟩
      · exact ⟨14, by decide, by decide, h1⟩
    · exact absurd rfl hu
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc7, hc14⟩
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc7).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨11, by decide, by decide, h0⟩
      · exact ⟨13, by decide, by decide, h1⟩
    · exact absurd rfl hu
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc14).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨11, by decide, by decide, h0⟩
      · exact ⟨13, by decide, by decide, h1⟩
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    have hc7 := h1
    rcases hC with rfl | rfl | rfl | rfl
    · have hd := (natLor_bit.mp hc7).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨11, by decide, by decide, h0⟩
      · exact ⟨13, by decide, by decide, h1⟩
      · exact ⟨14, by decide, by decide, h2⟩
    · exact absurd rfl hu
    · exact absurd rfl hu
    · exact absurd rfl hu
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc11, hc13, hc14⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · exact ⟨7, by decide, by decide, (natLor_bit.mp hc11).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact ⟨7, by decide, by decide, (natLor_bit.mp hc13).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
    · exact ⟨7, by decide, by decide, (natLor_bit.mp hc14).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)⟩
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc11, hc13⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc11).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨14, by decide, by decide, h1⟩
    · have hd := (natLor_bit.mp hc13).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨14, by decide, by decide, h1⟩
    · exact absurd rfl hu
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc11, hc14⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc11).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨13, by decide, by decide, h1⟩
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc14).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨13, by decide, by decide, h1⟩
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    have hc11 := h1
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc11).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨13, by decide, by decide, h1⟩
      · exact ⟨14, by decide, by decide, h2⟩
    · exact absurd rfl hu
    · exact absurd rfl hu
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    rcases (by simpa only [natLand_bit] using h1) with ⟨hc13, hc14⟩
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc13).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨11, by decide, by decide, h1⟩
    · have hd := (natLor_bit.mp hc14).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨11, by decide, by decide, h1⟩
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    have hc13 := h1
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc13).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨11, by decide, by decide, h1⟩
      · exact ⟨14, by decide, by decide, h2⟩
    · exact absurd rfl hu
  · dsimp only [stepR3_at] at hstep
    have h1 := (natLor_bit.mp hstep).resolve_left (fun hn => (natNeg_bit hf).mp hn hsup)
    have hc14 := h1
    rcases hC with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · exact absurd rfl hu
    · exact absurd rfl hu
    · have hd := (natLor_bit.mp hc14).resolve_left (fun hn => (natNeg_bit hf).mp hn hfit)
      rcases (by simpa only [natLor_bit] using hd) with h0 | h1 | h2
      · exact ⟨7, by decide, by decide, h0⟩
      · exact ⟨11, by decide, by decide, h1⟩
      · exact ⟨13, by decide, by decide, h2⟩

private theorem stepR1_ex {full h : ℕ} {sup : ℕ → ℕ} {a1 a2 a4 a8 : ℕ}
    (hp : (stepR1 full sup a1 a2 a4 a8).testBit h = true) :
    (∃ C ∈ [1,2,4,8], (match C with | 1 => a1 | 2 => a2 | 4 => a4 | 8 => a8 | _ => 0).testBit h = true) ∧
    ∀ B < 15, (stepR1_at full (sup B) a1 a2 a4 a8 B).testBit h = true := by
  simp only [stepR1, natLand_bit, natLor_bit] at hp
  constructor
  · rcases hp.1 with h0 | h1 | h2 | h3
    · exact ⟨1, by decide, h0⟩
    · exact ⟨2, by decide, h1⟩
    · exact ⟨4, by decide, h2⟩
    · exact ⟨8, by decide, h3⟩
  · rcases hp.2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
    intro B hB
    interval_cases B <;> assumption

private theorem stepR2_ex {full h : ℕ} {sup : ℕ → ℕ} {a3 a5 a6 a9 a10 a12 : ℕ}
    (hp : (stepR2 full sup a3 a5 a6 a9 a10 a12).testBit h = true) :
    (∃ C ∈ [3,5,6,9,10,12], (match C with | 3 => a3 | 5 => a5 | 6 => a6 | 9 => a9 | 10 => a10 | 12 => a12 | _ => 0).testBit h = true) ∧
    ∀ B < 15, (stepR2_at full (sup B) a3 a5 a6 a9 a10 a12 B).testBit h = true := by
  simp only [stepR2, natLand_bit, natLor_bit] at hp
  constructor
  · rcases hp.1 with h0 | h1 | h2 | h3 | h4 | h5
    · exact ⟨3, by decide, h0⟩
    · exact ⟨5, by decide, h1⟩
    · exact ⟨6, by decide, h2⟩
    · exact ⟨9, by decide, h3⟩
    · exact ⟨10, by decide, h4⟩
    · exact ⟨12, by decide, h5⟩
  · rcases hp.2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
    intro B hB
    interval_cases B <;> assumption

private theorem stepR3_ex {full h : ℕ} {sup : ℕ → ℕ} {a7 a11 a13 a14 : ℕ}
    (hp : (stepR3 full sup a7 a11 a13 a14).testBit h = true) :
    (∃ C ∈ [7,11,13,14], (match C with | 7 => a7 | 11 => a11 | 13 => a13 | 14 => a14 | _ => 0).testBit h = true) ∧
    ∀ B < 15, (stepR3_at full (sup B) a7 a11 a13 a14 B).testBit h = true := by
  simp only [stepR3, natLand_bit, natLor_bit] at hp
  constructor
  · rcases hp.1 with h0 | h1 | h2 | h3
    · exact ⟨7, by decide, h0⟩
    · exact ⟨11, by decide, h1⟩
    · exact ⟨13, by decide, h2⟩
    · exact ⟨14, by decide, h3⟩
  · rcases hp.2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
    intro B hB
    interval_cases B <;> assumption

private theorem loop1_bit {full h : ℕ} {N W : Matrix} {n i : ℕ}
    (hp : (loop1 full N W n).testBit h = true) (hi : i < n) :
    (runS1 full N W i).testBit h = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [loop1, natLand_bit] at hp
    by_cases h' : i = n
    · subst h'; exact hp.1
    · exact ih hp.2 (by omega)

private theorem loop2b_bit {full h : ℕ} {N W : Matrix} {j n i : ℕ}
    (hp : (loop2b full N W j n).testBit h = true) (hi : i < n) :
    (runS2 full N W i j).testBit h = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [loop2b, natLand_bit] at hp
    by_cases h' : i = n
    · subst h'; exact hp.1
    · exact ih hp.2 (by omega)

private theorem loop2_bit {full h : ℕ} {N W : Matrix} {n i j : ℕ}
    (hp : (loop2 full N W n).testBit h = true) (hi : i < j) (hj : j < n) :
    (runS2 full N W i j).testBit h = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [loop2, natLand_bit] at hp
    by_cases h' : j = n
    · subst h'; exact loop2b_bit hp.1 hi
    · exact ih hp.2 (by omega)

private theorem loop3c_bit {full h : ℕ} {N W : Matrix} {j k n i : ℕ}
    (hp : (loop3c full N W j k n).testBit h = true) (hi : i < n) :
    (runS3 full N W i j k).testBit h = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [loop3c, natLand_bit] at hp
    by_cases h' : i = n
    · subst h'; exact hp.1
    · exact ih hp.2 (by omega)

private theorem loop3b_bit {full h : ℕ} {N W : Matrix} {k n i j : ℕ}
    (hp : (loop3b full N W k n).testBit h = true) (hi : i < j) (hj : j < n) :
    (runS3 full N W i j k).testBit h = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [loop3b, natLand_bit] at hp
    by_cases h' : j = n
    · subst h'; exact loop3c_bit hp.1 hi
    · exact ih hp.2 (by omega)

private theorem loop3_bit {full h : ℕ} {N W : Matrix} {n i j k : ℕ}
    (hp : (loop3 full N W n).testBit h = true) (hi : i < j) (hj : j < k) (hk : k < n) :
    (runS3 full N W i j k).testBit h = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [loop3, natLand_bit] at hp
    by_cases h' : k = n
    · subst h'; exact loop3b_bit hp.1 hi hj
    · exact ih hp.2 (by omega)

private def columnSet (full : ℕ) (W : Matrix) (h B : ℕ) : Finset V :=
  univ.filter fun x => (columnSupply full W B x.val).testBit h

private theorem mem_columnSet {full h B : ℕ} {W : Matrix} {x : V} :
    x ∈ columnSet full W h B ↔ (columnSupply full W B x.val).testBit h = true := by
  simp [columnSet]

private theorem columnSet_full {full h : ℕ} {W : Matrix} (hf : full.testBit h = true) :
    columnSet full W h 15 = univ := by
  ext x
  simp [mem_columnSet, columnSupply, hf]

private theorem monoPair_sub {full h A B : ℕ} {W : Matrix} (hf : full.testBit h = true)
    (hA : A ≠ 15) (hB : B ≠ 15) (hm : (monoPair full W A B).testBit h = true) :
    columnSet full W h A ⊆ columnSet full W h B := by
  simp only [monoPair, natLand_bit, natLor_bit, natNeg_bit hf] at hm
  rcases hm with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩
  intro x hx
  have hx' := mem_columnSet.mp hx
  simp only [columnSupply, ite_eq_right hA] at hx'
  apply mem_columnSet.mpr
  simp only [columnSupply, ite_eq_right hB]
  fin_cases x
  · exact m0.resolve_left (fun hn => hn hx')
  · exact m1.resolve_left (fun hn => hn hx')
  · exact m2.resolve_left (fun hn => hn hx')
  · exact m3.resolve_left (fun hn => hn hx')
  · exact m4.resolve_left (fun hn => hn hx')
  · exact m5.resolve_left (fun hn => hn hx')
  · exact m6.resolve_left (fun hn => hn hx')
  · exact m7.resolve_left (fun hn => hn hx')
  · exact m8.resolve_left (fun hn => hn hx')
  · exact m9.resolve_left (fun hn => hn hx')
  · exact m10.resolve_left (fun hn => hn hx')
  · exact m11.resolve_left (fun hn => hn hx')
  · exact m12.resolve_left (fun hn => hn hx')

private def fullOptions (full h : ℕ) (W : Matrix) (S : Finset V) : Finset (Finset (Fin 4)) :=
  if S.card < 4 then univ.filter fun C : Finset (Fin 4) =>
    C.card = S.card ∧ S ⊆ columnSet full W h (maskFor C)
  else {univ}

private theorem col_mono {full h : ℕ} {N W : Matrix} (hf : full.testBit h = true)
    (hp : (allPass full N W).testBit h = true) :
    Monotone (fun B : Finset (Fin 4) => columnSet full W h (maskFor B)) := by
  have hmono : (monoStep4 full W).testBit h = true := (natLand_bit.mp hp).1
  simp only [monoStep4, natLand_bit] at hmono
  rcases hmono with ⟨h01, h02, h04, h08, h13, h15, h19, h23, h26, h2a, h45, h46, h4c, h89, h8a, h8c,
    h37, h3b, h57, h5d, h67, h6e, h9b, h9d, hab, hae, hcd, hce⟩
  have hcover : ∀ (A B : ℕ), A < 15 → B < 15 → (∃ k < 4, B = A ||| (1 <<< k) ∧ B ≠ A) →
      columnSet full W h A ⊆ columnSet full W h B := by
    rintro A B hA hB ⟨k, hk, rfl, hne⟩
    interval_cases A <;> interval_cases k <;> (try exact absurd rfl hne) <;> (try exact absurd hB (by decide))
    all_goals exact monoPair_sub hf (by decide) (by decide) (by assumption)
  have hstep : ∀ (A : Finset (Fin 4)) (i : Fin 4), i ∉ A →
      columnSet full W h (maskFor A) ⊆ columnSet full W h (maskFor (insert i A)) := by
    intro A i hi
    have hA : maskFor A < 16 := maskFor_lt _
    have hAi : maskFor (insert i A) < 16 := maskFor_lt _
    by_cases hfull : maskFor (insert i A) = 15
    · rw [hfull, columnSet_full hf]; exact subset_univ _
    have hA_bit : (maskFor A).testBit i.val = false := by
      cases hb : (maskFor A).testBit i.val
      · rfl
      · exact absurd (by simpa [bitSet_maskFor] using mem_bitSet.mpr hb) hi
    have hor : maskFor (insert i A) = maskFor A ||| (1 <<< i.val) := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 4
      · have h1 : (maskFor (insert i A)).testBit k = true ↔ (⟨k, hk⟩ : Fin 4) ∈ insert i A := by
          simpa only [bitSet_maskFor] using (mem_bitSet (n := 4) (m := maskFor (insert i A)) (i := ⟨k, hk⟩)).symm
        have h2 : (maskFor A ||| (1 <<< i.val)).testBit k = true ↔ (⟨k, hk⟩ : Fin 4) ∈ insert i A := by
          have hA' : (maskFor A).testBit k = true ↔ (⟨k, hk⟩ : Fin 4) ∈ A := by
            simpa only [bitSet_maskFor] using (mem_bitSet (n := 4) (m := maskFor A) (i := ⟨k, hk⟩)).symm
          rw [or_bit, one_shiftLeft_testBit, hA', mem_insert, Fin.ext_iff]
          tauto
        cases ha : (maskFor (insert i A)).testBit k <;> cases hb : (maskFor A ||| (1 <<< i.val)).testBit k <;> simp_all
      · have hk1 : (maskFor (insert i A)).testBit k = false :=
          Nat.testBit_lt_two_pow (hAi.trans_le (show 2 ^ 4 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hk2 : (maskFor A).testBit k = false :=
          Nat.testBit_lt_two_pow (hA.trans_le (show 2 ^ 4 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hk3 : (1 <<< i.val).testBit k = false := by
          by_contra hne
          have := (one_shiftLeft_testBit i.val k).mp (Bool.eq_true_of_not_eq_false hne)
          omega
        simp [hk1, hk2, hk3, Nat.testBit_or]
    have hne : maskFor (insert i A) ≠ maskFor A := by
      intro he
      have := congrArg (fun m => m.testBit i.val) he
      rw [hor, Nat.testBit_or, (one_shiftLeft_testBit i.val i.val).mpr rfl, Bool.or_true, hA_bit] at this
      exact Bool.noConfusion this
    have hA15 : maskFor A < 15 := by
      have hne15 : maskFor A ≠ 15 := by
        intro he
        have : A = univ := by rw [← bitSet_maskFor A, he]; exact bitSet_full 4
        exact hi (this ▸ mem_univ i)
      omega
    exact hcover (maskFor A) (maskFor (insert i A)) hA15 (by omega) ⟨i.val, i.isLt, hor, hne⟩
  intro A B hAB
  suffices h : ∀ n (A : Finset (Fin 4)), A ⊆ B → (B \ A).card = n →
      columnSet full W h (maskFor A) ⊆ columnSet full W h (maskFor B) from h (B \ A).card A hAB rfl
  intro n
  induction n with
  | zero =>
    intro A hsub hcard
    have heq : A = B := Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hcard))
    rw [heq]
  | succ n ih =>
    intro A hsub hcard
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (B \ A).card by omega)
    obtain ⟨hiB, hiA⟩ := mem_sdiff.mp hi
    have hsub' : insert i A ⊆ B := insert_subset hiB hsub
    have hcard' : (B \ insert i A).card = n := by
      have hs : B \ insert i A = (B \ A).erase i := by ext x; simp; tauto
      rw [hs, card_erase_of_mem hi, hcard]; omega
    exact (hstep A i hiA).trans (ih (insert i A) hsub' hcard')

private theorem col_nonempty {full h : ℕ} {N W : Matrix} (_hf : full.testBit h = true)
    (hp : (allPass full N W).testBit h = true) (S : Finset V) : (fullOptions full h W S).Nonempty := by
  by_cases hS : S.card < 4
  · have hrest := (natLand_bit.mp hp).2
    have hL1 := (natLand_bit.mp (natLand_bit.mp hrest).2).1
    have hL2 := (natLand_bit.mp (natLand_bit.mp (natLand_bit.mp hrest).2).2).1
    have hL3 := (natLand_bit.mp (natLand_bit.mp (natLand_bit.mp hrest).2).2).2
    interval_cases hc : S.card
    · refine ⟨∅, ?_⟩
      simp [fullOptions, Finset.card_eq_zero.mp hc]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      obtain ⟨C, hC, hfit⟩ := (stepR1_ex (loop1_bit hL1 a.isLt)).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      have hC15 : C ≠ 15 ∧ C < 16 ∧ (bitSet 4 C).card = 1 := by
        rcases hC with rfl | rfl | rfl | rfl <;> decide
      refine ⟨bitSet 4 C, ?_⟩
      simp only [fullOptions, card_singleton, ite_eq_left (by decide : 1 < 4), mem_filter, mem_univ, true_and, hC15.2.2]
      rw [maskFor_bitSet (n := 4) hC15.2.1, singleton_subset_iff, mem_columnSet, columnSupply, ite_eq_right hC15.1]
      rcases hC with rfl | rfl | rfl | rfl <;> exact hfit
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
      have hpair : ∃ x y : V, x.val < y.val ∧ ({a, b} : Finset V) = {x, y} := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
        · exact ⟨a, b, hlt, rfl⟩
        · exact ⟨b, a, hlt, by ext z; simp [or_comm]⟩
      obtain ⟨x, y, hxy, heq⟩ := hpair
      rw [heq]
      obtain ⟨C, hC, hfit⟩ := (stepR2_ex (loop2_bit hL2 hxy y.isLt)).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      have hC15 : C ≠ 15 ∧ C < 16 ∧ (bitSet 4 C).card = 2 := by
        rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine ⟨bitSet 4 C, ?_⟩
      simp only [fullOptions, ite_eq_left (show ({x, y} : Finset V).card < 4 by rw [← heq, hc]; decide),
        mem_filter, mem_univ, true_and]
      refine ⟨by rw [← heq, hc]; exact hC15.2.2, ?_⟩
      rw [maskFor_bitSet (n := 4) hC15.2.1]
      intro z hz
      rw [mem_columnSet, columnSupply, ite_eq_right hC15.1]
      have hxy_bit : (W C x.val).testBit h = true ∧ (W C y.val).testBit h = true := by
        rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> exact natLand_bit.mp hfit
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxy_bit.1
      · exact hxy_bit.2
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
      have hsort : ∃ x y z : V, x.val < y.val ∧ y.val < z.val ∧ ({a, b, c} : Finset V) = {x, y, z} := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with h2 | h2 <;>
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbc) with h3 | h3
        · exact ⟨a, b, c, h1, h3, rfl⟩
        · exact ⟨a, c, b, h2, h3, by ext v; simp; tauto⟩
        · omega
        · exact ⟨c, a, b, h2, h1, by ext v; simp; tauto⟩
        · exact ⟨b, a, c, h1, h2, by ext v; simp; tauto⟩
        · omega
        · exact ⟨b, c, a, h3, h2, by ext v; simp; tauto⟩
        · exact ⟨c, b, a, h3, h1, by ext v; simp; tauto⟩
      obtain ⟨x, y, z, hxy, hyz, heq⟩ := hsort
      rw [heq]
      obtain ⟨C, hC, hfit⟩ := (stepR3_ex (loop3_bit hL3 hxy hyz z.isLt)).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      have hC15 : C ≠ 15 ∧ C < 16 ∧ (bitSet 4 C).card = 3 := by
        rcases hC with rfl | rfl | rfl | rfl <;> decide
      refine ⟨bitSet 4 C, ?_⟩
      simp only [fullOptions, ite_eq_left (show ({x, y, z} : Finset V).card < 4 by rw [← heq, hc]; decide),
        mem_filter, mem_univ, true_and]
      refine ⟨by rw [← heq, hc]; exact hC15.2.2, ?_⟩
      rw [maskFor_bitSet (n := 4) hC15.2.1]
      intro u hu
      rw [mem_columnSet, columnSupply, ite_eq_right hC15.1]
      have hxyz_bit : ((W C x.val).testBit h = true ∧ (W C y.val).testBit h = true) ∧ (W C z.val).testBit h = true := by
        rcases hC with rfl | rfl | rfl | rfl <;> simpa only [natLand_bit] using hfit
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hxyz_bit.1.1
      · exact hxyz_bit.1.2
      · exact hxyz_bit.2
  · simp [fullOptions, hS]

private theorem col_exchange {G : SimpleGraph V} {full h : ℕ} {N W : Matrix} (hf : full.testBit h = true)
    (hG : Encodes G N h) (hp : (allPass full N W).testBit h = true)
    (S : Finset V) (B C : Finset (Fin 4)) (hC : C ∈ fullOptions full h W S)
    (hU : uncovered G S ⊆ columnSet full W h (maskFor B)) (hmiss : B ∪ C ≠ univ) :
    ∃ D ∈ fullOptions full h W S, Improves B C D := by
  have hS : S.card < 4 := by
    by_contra hs
    have hC' : C = univ := by simpa [fullOptions, hs] using hC
    exact hmiss (by simp [hC'])
  generalize hb_def : maskFor B = b
  generalize hc_def : maskFor C = c
  have hb : b < 15 := by
    have hltb : b < 16 := hb_def ▸ maskFor_lt B
    have hne : b ≠ 15 := by
      intro he
      have hB' : B = univ := by rw [← bitSet_maskFor B, hb_def]; exact (congrArg (bitSet 4) he).trans (bitSet_full 4)
      exact hmiss (by simp [hB'])
    omega
  have hc_lt : c < 16 := hc_def ▸ maskFor_lt C
  have hB : bitSet 4 b = B := hb_def ▸ bitSet_maskFor B
  have hC' : bitSet 4 c = C := hc_def ▸ bitSet_maskFor C
  have hunion : b ||| c ≠ 15 := by
    apply bitSet_or_ne (n := 4)
    rw [hB, hC']
    simpa only [show bitSet 4 15 = univ from bitSet_full 4] using hmiss
  have hCmem : C.card = S.card ∧ S ⊆ columnSet full W h c := by
    simpa only [fullOptions, ite_eq_left hS, mem_filter, mem_univ, true_and, hc_def] using hC
  have hrest := (natLand_bit.mp hp).2
  have hR0 := (natLand_bit.mp hrest).1
  have hL1 := (natLand_bit.mp (natLand_bit.mp hrest).2).1
  have hL2 := (natLand_bit.mp (natLand_bit.mp (natLand_bit.mp hrest).2).2).1
  have hL3 := (natLand_bit.mp (natLand_bit.mp (natLand_bit.mp hrest).2).2).2
  have hcov : ∀ v : V, (∃ y ∈ S, Cvr G y v) ∨ (W b v.val).testBit h = true := by
    intro v
    by_cases hv : ∃ y ∈ S, Cvr G y v
    · exact Or.inl hv
    · apply Or.inr
      have hunc : v ∈ uncovered G S := mem_filter.mpr ⟨mem_univ _, fun y hyS hyc => hv ⟨y, hyS, hyc⟩⟩
      have hm := mem_columnSet.mp (hU hunc)
      rw [hb_def] at hm
      simpa only [columnSupply, ite_eq_right (show b ≠ 15 by omega)] using hm
  interval_cases hcard : S.card
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
    have hsup_pt : ∀ v : V, (0 : ℕ).testBit h = true ∨ (W b v.val).testBit h = true := fun v =>
      Or.inr (by simpa [hS0] using hcov v)
    have hsup0 := sup13_bit (hsup_pt 0) (hsup_pt 1) (hsup_pt 2) (hsup_pt 3) (hsup_pt 4) (hsup_pt 5)
      (hsup_pt 6) (hsup_pt 7) (hsup_pt 8) (hsup_pt 9) (hsup_pt 10) (hsup_pt 11) (hsup_pt 12)
    simp only [stepR0, natLand_bit, natNeg_bit hf] at hR0
    rcases hR0 with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
    interval_cases b <;> first | exact (r0 hsup0).elim | exact (r1 hsup0).elim | exact (r2 hsup0).elim | exact (r3 hsup0).elim | exact (r4 hsup0).elim | exact (r5 hsup0).elim | exact (r6 hsup0).elim | exact (r7 hsup0).elim | exact (r8 hsup0).elim | exact (r9 hsup0).elim | exact (r10 hsup0).elim | exact (r11 hsup0).elim | exact (r12 hsup0).elim | exact (r13 hsup0).elim | exact (r14 hsup0).elim
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have hc_in : c ∈ [1, 2, 4, 8] := by
      have hm : maskCard 4 c = 1 := by simpa [maskCard, hC'] using hCmem.1
      interval_cases c <;> first | decide | exact absurd hm (by decide)
    have hsup_pt : ∀ v : V, (N a.val v.val).testBit h = true ∨ (W b v.val).testBit h = true := by
      intro v
      rcases hcov v with ⟨y, hy, hyc⟩ | hw
      · rw [mem_singleton.mp hy] at hyc; exact Or.inl ((hG a v).mpr hyc)
      · exact Or.inr hw
    have hsup := sup13_bit (hsup_pt 0) (hsup_pt 1) (hsup_pt 2) (hsup_pt 3) (hsup_pt 4) (hsup_pt 5)
      (hsup_pt 6) (hsup_pt 7) (hsup_pt 8) (hsup_pt 9) (hsup_pt 10) (hsup_pt 11) (hsup_pt 12)
    have hfit : (match c with | 1 => W 1 a.val | 2 => W 2 a.val | 4 => W 4 a.val | 8 => W 8 a.val | _ => 0).testBit h = true := by
      have ha := mem_columnSet.mp (hCmem.2 (mem_singleton_self a))
      have hc15 : c ≠ 15 := by intro he; rw [he] at hc_in; simp at hc_in
      simp only [columnSupply, ite_eq_right hc15] at ha
      have hc_in' := hc_in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in'
      rcases hc_in' with h1 | h1 | h1 | h1 <;> simpa [h1] using ha
    have hstepB := (stepR1_ex (loop1_bit hL1 a.isLt)).2 b hb
    obtain ⟨D, hD, hI, hDfit⟩ := stepR1_at_bit hf hb hstepB hsup hc_in hunion hfit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    have hD15 : D ≠ 15 ∧ D < 16 ∧ (bitSet 4 D).card = 1 := by
      rcases hD with rfl | rfl | rfl | rfl <;> decide
    refine ⟨bitSet 4 D, ?_, by simpa only [hB, hC'] using maskImprove4_iff hI⟩
    simp only [fullOptions, card_singleton, ite_eq_left (by decide : 1 < 4), mem_filter, mem_univ, true_and, hD15.2.2]
    rw [maskFor_bitSet (n := 4) hD15.2.1, singleton_subset_iff, mem_columnSet, columnSupply, ite_eq_right hD15.1]
    rcases hD with rfl | rfl | rfl | rfl <;> exact hDfit
  · obtain ⟨a, d, had, rfl⟩ := Finset.card_eq_two.mp hcard
    have hpair : ∃ x y : V, x.val < y.val ∧ ({a, d} : Finset V) = {x, y} := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne had) with hlt | hlt
      · exact ⟨a, d, hlt, rfl⟩
      · exact ⟨d, a, hlt, by ext z; simp [or_comm]⟩
    obtain ⟨x, y, hxy, heq⟩ := hpair
    have hcard_xy : ({x, y} : Finset V).card = 2 := by rw [← heq]; exact hcard
    rw [heq] at hCmem hcov ⊢
    have hc_in : c ∈ [3, 5, 6, 9, 10, 12] := by
      have hm : maskCard 4 c = 2 := by simpa [maskCard, hC'] using hCmem.1
      interval_cases c <;> first | decide | exact absurd hm (by decide)
    have hsup_pt : ∀ v : V, (Nat.lor (N x.val v.val) (N y.val v.val)).testBit h = true ∨ (W b v.val).testBit h = true := by
      intro v
      rcases hcov v with ⟨u, hu, huc⟩ | hw
      · apply Or.inl; rw [natLor_bit]
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with hux | huy
        · rw [hux] at huc; exact Or.inl ((hG x v).mpr huc)
        · rw [huy] at huc; exact Or.inr ((hG y v).mpr huc)
      · exact Or.inr hw
    have hsup := sup13_bit (hsup_pt 0) (hsup_pt 1) (hsup_pt 2) (hsup_pt 3) (hsup_pt 4) (hsup_pt 5)
      (hsup_pt 6) (hsup_pt 7) (hsup_pt 8) (hsup_pt 9) (hsup_pt 10) (hsup_pt 11) (hsup_pt 12)
    have hfit : (match c with
        | 3 => Nat.land (W 3 x.val) (W 3 y.val)
        | 5 => Nat.land (W 5 x.val) (W 5 y.val)
        | 6 => Nat.land (W 6 x.val) (W 6 y.val)
        | 9 => Nat.land (W 9 x.val) (W 9 y.val)
        | 10 => Nat.land (W 10 x.val) (W 10 y.val)
        | 12 => Nat.land (W 12 x.val) (W 12 y.val)
        | _ => 0).testBit h = true := by
      have hx := mem_columnSet.mp (hCmem.2 (mem_insert_self x {y}))
      have hy := mem_columnSet.mp (hCmem.2 (mem_insert_of_mem (mem_singleton_self y)))
      have hc15 : c ≠ 15 := by intro he; rw [he] at hc_in; simp at hc_in
      simp only [columnSupply, ite_eq_right hc15] at hx hy
      have hc_in' := hc_in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in'
      rcases hc_in' with h1 | h1 | h1 | h1 | h1 | h1 <;> simpa [h1] using natLand_bit.mpr ⟨hx, hy⟩
    have hstepB := (stepR2_ex (loop2_bit hL2 hxy y.isLt)).2 b hb
    obtain ⟨D, hD, hI, hDfit⟩ := stepR2_at_bit hf hb hstepB hsup hc_in hunion hfit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    have hD15 : D ≠ 15 ∧ D < 16 ∧ (bitSet 4 D).card = 2 := by
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨bitSet 4 D, ?_, by simpa only [hB, hC'] using maskImprove4_iff hI⟩
    simp only [fullOptions, ite_eq_left (show ({x, y} : Finset V).card < 4 by omega), mem_filter, mem_univ, true_and]
    refine ⟨by rw [hcard_xy]; exact hD15.2.2, ?_⟩
    rw [maskFor_bitSet (n := 4) hD15.2.1]
    intro u hu
    rw [mem_columnSet, columnSupply, ite_eq_right hD15.1]
    have hxy_bit : (W D x.val).testBit h = true ∧ (W D y.val).testBit h = true := by
      rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;> exact natLand_bit.mp hDfit
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hxy_bit.1
    · exact hxy_bit.2
  · obtain ⟨a, d, e, had, hae, hde, rfl⟩ := Finset.card_eq_three.mp hcard
    have hsort : ∃ x y z : V, x.val < y.val ∧ y.val < z.val ∧ ({a, d, e} : Finset V) = {x, y, z} := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne had) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hae) with h2 | h2 <;>
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hde) with h3 | h3
      · exact ⟨a, d, e, h1, h3, rfl⟩
      · exact ⟨a, e, d, h2, h3, by ext v; simp; tauto⟩
      · omega
      · exact ⟨e, a, d, h2, h1, by ext v; simp; tauto⟩
      · exact ⟨d, a, e, h1, h2, by ext v; simp; tauto⟩
      · omega
      · exact ⟨d, e, a, h3, h2, by ext v; simp; tauto⟩
      · exact ⟨e, d, a, h3, h1, by ext v; simp; tauto⟩
    obtain ⟨x, y, z, hxy, hyz, heq⟩ := hsort
    have hcard_xyz : ({x, y, z} : Finset V).card = 3 := by rw [← heq]; exact hcard
    rw [heq] at hCmem hcov ⊢
    have hc_in : c ∈ [7, 11, 13, 14] := by
      have hm : maskCard 4 c = 3 := by simpa [maskCard, hC'] using hCmem.1
      interval_cases c <;> first | decide | exact absurd hm (by decide)
    have hsup_pt : ∀ v : V, (Nat.lor (Nat.lor (N x.val v.val) (N y.val v.val)) (N z.val v.val)).testBit h = true ∨
        (W b v.val).testBit h = true := by
      intro v
      rcases hcov v with ⟨u, hu, huc⟩ | hw
      · apply Or.inl; rw [natLor_bit, natLor_bit]
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with hux | huy | huz
        · rw [hux] at huc; exact Or.inl (Or.inl ((hG x v).mpr huc))
        · rw [huy] at huc; exact Or.inl (Or.inr ((hG y v).mpr huc))
        · rw [huz] at huc; exact Or.inr ((hG z v).mpr huc)
      · exact Or.inr hw
    have hsup := sup13_bit (hsup_pt 0) (hsup_pt 1) (hsup_pt 2) (hsup_pt 3) (hsup_pt 4) (hsup_pt 5)
      (hsup_pt 6) (hsup_pt 7) (hsup_pt 8) (hsup_pt 9) (hsup_pt 10) (hsup_pt 11) (hsup_pt 12)
    have hfit : (match c with
        | 7 => Nat.land (Nat.land (W 7 x.val) (W 7 y.val)) (W 7 z.val)
        | 11 => Nat.land (Nat.land (W 11 x.val) (W 11 y.val)) (W 11 z.val)
        | 13 => Nat.land (Nat.land (W 13 x.val) (W 13 y.val)) (W 13 z.val)
        | 14 => Nat.land (Nat.land (W 14 x.val) (W 14 y.val)) (W 14 z.val)
        | _ => 0).testBit h = true := by
      have hx := mem_columnSet.mp (hCmem.2 (mem_insert_self x {y, z}))
      have hy := mem_columnSet.mp (hCmem.2 (mem_insert_of_mem (mem_insert_self y {z})))
      have hz := mem_columnSet.mp (hCmem.2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))))
      have hc15 : c ≠ 15 := by intro he; rw [he] at hc_in; simp at hc_in
      simp only [columnSupply, ite_eq_right hc15] at hx hy hz
      have hc_in' := hc_in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in'
      rcases hc_in' with h1 | h1 | h1 | h1 <;> simpa [h1] using natLand_bit.mpr ⟨natLand_bit.mpr ⟨hx, hy⟩, hz⟩
    have hstepB := (stepR3_ex (loop3_bit hL3 hxy hyz z.isLt)).2 b hb
    obtain ⟨D, hD, hI, hDfit⟩ := stepR3_at_bit hf hb hstepB hsup hc_in hunion hfit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    have hD15 : D ≠ 15 ∧ D < 16 ∧ (bitSet 4 D).card = 3 := by
      rcases hD with rfl | rfl | rfl | rfl <;> decide
    refine ⟨bitSet 4 D, ?_, by simpa only [hB, hC'] using maskImprove4_iff hI⟩
    simp only [fullOptions, ite_eq_left (show ({x, y, z} : Finset V).card < 4 by omega), mem_filter, mem_univ, true_and]
    refine ⟨by rw [hcard_xyz]; exact hD15.2.2, ?_⟩
    rw [maskFor_bitSet (n := 4) hD15.2.1]
    intro u hu
    rw [mem_columnSet, columnSupply, ite_eq_right hD15.1]
    have hxyz_bit : ((W D x.val).testBit h = true ∧ (W D y.val).testBit h = true) ∧ (W D z.val).testBit h = true := by
      rcases hD with rfl | rfl | rfl | rfl <;> simpa only [natLand_bit] using hDfit
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hxyz_bit.1.1
    · exact hxyz_bit.1.2
    · exact hxyz_bit.2

theorem allPass_transfer {G : SimpleGraph V} {full h : ℕ} {N W : Matrix}
    (hp : (allPass full N W).testBit h = true) (hf : full.testBit h = true) (hG : Encodes G N h) : Transfer G := by
  let group : PaletteGroup 4 G :=
    { K := univ
      options := fullOptions full h W
      supply := fun B => columnSet full W h (maskFor B)
      nonempty := col_nonempty hf hp
      within := fun _ C _ => subset_univ C
      state_supply := by
        intro S C hC
        by_cases hs : S.card < 4
        · exact (mem_filter.mp (show C ∈ univ.filter (fun C => C.card = S.card ∧ S ⊆ columnSet full W h (maskFor C)) from by simpa only [fullOptions, ite_eq_left hs] using hC)).2.2
        · have hc : C = univ := by simpa [fullOptions, hs] using hC
          have he : maskFor C = 15 := by
            apply bitSet_inj (maskFor_lt C) (show 15 < 2 ^ 4 by decide)
            rw [bitSet_maskFor, hc]
            exact (bitSet_full 4).symm
          rw [he, columnSet_full hf]
          exact subset_univ S
      mono := col_mono hf hp
      exchange := fun S B C _ => col_exchange hf hG hp S B C }
  apply palette_transfer (fun _ : Unit => group) 1 (by decide) (by simp [group])
  intro S C hC
  simp only [Fintype.sum_unique, one_mul]
  have hm := hC ()
  change C () ∈ fullOptions full h W S at hm
  by_cases hs : S.card < 4
  · simp only [fullOptions, ite_eq_left hs, mem_filter] at hm
    exact hm.2.1.le
  · have he : C () = univ := by simpa [fullOptions, hs] using hm
    rw [he, card_univ, Fintype.card_fin]
    omega

end

end Vizing13

end

import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part002
import Mathlib.Combinatorics.SimpleGraph.Trails

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_PlanarJordanFacts
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 

lemma adj_dartSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

lemma dartSeq_succ (u v : V) (n : ℕ) :
    P.dartSeq u v (n + 1) = ((P.dartSeq u v n).2, P.rot (P.dartSeq u v n).2 (P.dartSeq u v n).1) :=
  rfl

lemma dartSeq_add (u v : V) (m k : ℕ) :
    P.dartSeq u v (m + k) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, dartSeq_succ, ih, dartSeq_succ]

lemma faceSeq_succ (u v : V) (n : ℕ) : P.faceSeq u v (n + 1) = (P.dartSeq u v n).2 := rfl

lemma dartSeq_eq (u v : V) (n : ℕ) :
    P.dartSeq u v n = (P.faceSeq u v n, P.faceSeq u v (n + 1)) := rfl

lemma adj_faceSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.faceSeq u v n) (P.faceSeq u v (n + 1)) := P.adj_dartSeq h n

lemma rot_faceSeq (u v : V) (n : ℕ) :
    P.rot (P.faceSeq u v (n + 1)) (P.faceSeq u v n) = P.faceSeq u v (n + 2) := rfl

 
lemma dartSeq_step_inj {a b a' b' : V} (h : P.adj a b) (h' : P.adj a' b')
    (e : (b, P.rot b a) = (b', P.rot b' a')) : (a, b) = (a', b') := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  have := P.rot_inj (P.adj_symm h) (P.adj_symm h') e2
  rw [this]

lemma dartSeq_cancel {u v : V} (h : P.adj u v) {a b : ℕ} (hab : a ≤ b)
    (e : P.dartSeq u v a = P.dartSeq u v b) : P.dartSeq u v (b - a) = (u, v) := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, ← e]; rfl
  | succ a ih =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [dartSeq_succ, dartSeq_succ] at e
    have e' := P.dartSeq_step_inj (P.adj_dartSeq h a) (P.adj_dartSeq h b) e
    have := ih (by omega) e'
    rwa [show b + 1 - (a + 1) = b - a by omega]

 
lemma exists_period {u v : V} (h : P.adj u v) : ∃ n, 0 < n ∧ P.dartSeq u v n = (u, v) := by
  have hmaps : ∀ a ∈ Finset.range ((P.verts ×ˢ P.verts).card + 1),
      P.dartSeq u v a ∈ P.verts ×ˢ P.verts := by
    intro a _
    have := P.adj_dartSeq h a
    exact Finset.mem_product.2 ⟨P.adj_mem this, P.adj_mem' this⟩
  obtain ⟨a, ha, b, hb, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨b - a, by omega, P.dartSeq_cancel h hlt.le e⟩
  · exact ⟨a - b, by omega, P.dartSeq_cancel h hlt.le e.symm⟩

 

section side

variable {P} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
  (hflip : ∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ E u v))

include hflip in
lemma side_symm_of_not {x y : V} (h : P.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))

include hface

 
lemma side_dartSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    s (P.dartSeq u v n).1 (P.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dartSeq_succ]; exact (hface (P.adj_dartSeq h n)).trans ih

include hflip

lemma side_flip {x y : V} (h : P.adj x y) (hE : E x y) : s x (P.rot x y) = !s x y := by
  rw [hface (P.adj_symm h)]
  have := (hflip h).2 hE
  cases hs : s x y <;> cases hs' : s y x <;> simp_all

 
lemma side_arc {x y : V} (hy : P.adj x y) (m : ℕ)
    (hm : ∀ m' < m, ¬ E x ((P.rot x)^[m'] y)) : s x ((P.rot x)^[m] y) = s x y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hadj := P.rot_iterate_adj hy m
    rw [hface (P.adj_symm hadj),
      side_symm_of_not hflip hadj (hm m (by omega))]
    exact ih (fun m' hm' => hm m' (by omega))

 
lemma side_const {x y z : V} (hy : P.adj x y) (hz : P.adj x z) (hx : ∀ w, P.adj x w → ¬ E x w) :
    s x z = s x y := by
  obtain ⟨m, rfl⟩ := P.rot_orbit hy hz
  exact side_arc hface hflip hy m (fun m' _ => hx _ (P.rot_iterate_adj hy m'))

 

lemma side_two {x y1 y2 z : V} (h1 : P.adj x y1) (hz : P.adj x z)
    (hE : ∀ w, P.adj x w → (E x w ↔ w = y1 ∨ w = y2)) (hrot : P.rot x y1 = y2) (hzy : z ≠ y2) :
    s x z = !s x y2 := by
  classical
  have hex : ∃ r, (P.rot x)^[r] z = y1 := P.rot_orbit hz h1
  have hr := Nat.find_spec hex
  have hmin : ∀ r' < Nat.find hex, ¬ E x ((P.rot x)^[r'] z) := by
    intro r' hr' hE'
    have hadj := P.rot_iterate_adj hz r'
    rcases (hE _ hadj).1 hE' with h | h
    · exact Nat.find_min hex hr' h
    · rcases r' with _ | r''
      · exact hzy (by simpa using h)
      · rw [Function.iterate_succ_apply', ← hrot] at h
        exact Nat.find_min hex (by omega : r'' < Nat.find hex)
          (P.rot_inj (P.rot_iterate_adj hz r'') h1 h)
  have := side_arc hface hflip hz _ hmin
  rw [hr] at this
  rw [← hrot, side_flip hface hflip h1 ((hE _ h1).2 (Or.inl rfl)), this]
  simp

end side

 

 
def toSG : SimpleGraph V where
  Adj := P.adj
  symm := ⟨fun _ _ h => P.adj_symm h⟩
  loopless := ⟨fun v h => P.adj_irrefl v h⟩

lemma toSG_adj {x y : V} (h : P.adj x y) : P.toSG.Adj x y := h

 
def sgIn (A : Set V) : SimpleGraph V where
  Adj := P.adjIn A
  symm := ⟨fun _ _ h => ⟨P.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => P.adj_irrefl v h.1⟩

lemma reachIn_iff (A : Set V) (x y : V) : P.ReachIn A x y ↔ (P.sgIn A).Reachable x y :=
  ((P.sgIn A).reachable_iff_reflTransGen x y).symm

 
lemma card_filter_edges {a b : V} (c : P.toSG.Walk a b) (hc : c.IsTrail) (v : V) :
    (P.verts.filter (fun u => s(v, u) ∈ c.edges)).card = c.edges.countP (fun e => v ∈ e) := by
  classical
  have hinj : Set.InjOn (fun u => s(v, u)) ↑(P.verts.filter (fun u => s(v, u) ∈ c.edges)) := by
    intro x _ y _ e
    exact Sym2.congr_right.1 e
  rw [← Finset.card_image_of_injOn hinj]
  have himg : (P.verts.filter (fun u => s(v, u) ∈ c.edges)).image (fun u => s(v, u)) =
      c.edges.toFinset.filter (fun e => v ∈ e) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      exact ⟨hu, Sym2.mem_mk_left _ _⟩
    · rintro ⟨he, hv⟩
      refine ⟨Sym2.Mem.other hv, ⟨?_, ?_⟩, Sym2.other_spec hv⟩
      · have hadj : P.adj v (Sym2.Mem.other hv) := by
          have := c.edges_subset_edgeSet he
          rw [← Sym2.other_spec hv] at this
          exact this
        exact P.adj_mem' hadj
      · rw [Sym2.other_spec hv]; exact he
  rw [himg, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _)]
  congr 1
  ext e; simp

 
lemma even_closedTrail {a : V} (c : P.toSG.Walk a a) (hc : c.IsTrail) (v : V) :
    Even (P.verts.filter (fun u => s(v, u) ∈ c.edges)).card := by
  classical
  rw [P.card_filter_edges c hc v]
  have := (hc.even_countP_edges_iff v).2 (fun h => absurd rfl h)
  convert this

 
lemma side_of_closedTrail {a : V} (c : P.toSG.Walk a a) (hc : c.IsTrail) :
    ∃ s : V → V → Bool, (∀ {u v}, P.adj u v → s v (P.rot v u) = s u v) ∧
      (∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ s(u, v) ∈ c.edges)) :=
  P.jordan (fun u v => s(u, v) ∈ c.edges) (fun h => by rwa [Sym2.eq_swap])
    (fun h => c.adj_of_mem_edges h) (fun v => by convert P.even_closedTrail c hc v)

 

 
theorem sameFace_bridge {a b : V} (h : P.adj a b) (hf : P.DartOnFace a b b a) :
    ¬ (P.deleteEdge a b).ReachIn ↑P.verts a b := by
  intro hr
  rw [reachIn_iff] at hr
  obtain ⟨w⟩ := hr
  let R := w.toPath
  have hle : (P.deleteEdge a b).sgIn ↑P.verts ≤ P.toSG := fun x y hxy => hxy.1.1
  let R' := (R : ((P.deleteEdge a b).sgIn ↑P.verts).Walk a b).mapLe hle
  have hR' : R'.IsTrail := R.2.isTrail.mapLe hle
  have hnot : s(b, a) ∉ R'.edges := by
    intro hm
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hm
    have := (R : ((P.deleteEdge a b).sgIn ↑P.verts).Walk a b).adj_of_mem_edges hm
    exact this.1.2 (Or.inr ⟨rfl, rfl⟩)
  have hba : P.toSG.Adj b a := P.adj_symm h
  obtain ⟨s, hface, hflip⟩ := P.side_of_closedTrail (SimpleGraph.Walk.cons hba R')
    (hR'.cons hba hnot)
  have hab : s a b ≠ s b a := (hflip h).2 (by
    rw [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self)
  obtain ⟨n, hn⟩ := hf
  have := side_dartSeq hface h n
  rw [hn] at this
  exact hab this.symm


 

 
lemma sgIn_le (Q : PGraph V) (A : Set V) (hQ : ∀ {x y}, Q.adj x y → P.adj x y) :
    Q.sgIn A ≤ P.toSG := fun _ _ hab => hQ hab.1

lemma exists_path_of_reachIn (Q : PGraph V) (A : Set V) (hQ : ∀ {x y}, Q.adj x y → P.adj x y)
    {x y : V} (h : Q.ReachIn A x y) :
    ∃ R : (Q.sgIn A).Walk x y, R.IsPath ∧ (R.mapLe (P.sgIn_le Q A hQ)).IsPath := by
  classical
  rw [reachIn_iff] at h
  obtain ⟨w⟩ := h
  refine ⟨w.toPath, w.toPath.2, ?_⟩
  exact (SimpleGraph.Walk.isPath_mapLe _).2 w.toPath.2

 
theorem twoConnected_faceCycle (h2 : P.TwoConnected) {u v : V} (h : P.adj u v) :
    ∃ n, P.IsFaceCycle u v n := by
  classical
  obtain ⟨hcard, -, hdel⟩ := h2
  have hex := P.exists_period h
  obtain ⟨n, ⟨hn0, hnp⟩, hmin⟩ : ∃ n, (0 < n ∧ P.dartSeq u v n = (u, v)) ∧
      ∀ m < n, ¬ (0 < m ∧ P.dartSeq u v m = (u, v)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hper : ∀ k, P.dartSeq u v (n + k) = P.dartSeq u v k := by
    intro k; rw [dartSeq_add, hnp]
  have hdist : ∀ a b, a < b → b < a + n → P.dartSeq u v a ≠ P.dartSeq u v b := by
    intro a b hab hb e
    exact hmin (b - a) (by omega) ⟨by omega, P.dartSeq_cancel h hab.le e⟩
  
  have hdelpath : ∀ w ∈ P.verts, ∀ x y, P.adj x w → P.adj y w →
      ∃ R : P.toSG.Walk x y, R.IsTrail ∧ ∀ z, s(w, z) ∉ R.edges := by
    intro w hw x y hx hy
    have hxw : x ∈ (P.deleteVerts {w}).verts :=
      Finset.mem_sdiff.2 ⟨P.adj_mem hx, by simpa using P.adj_ne hx⟩
    have hyw : y ∈ (P.deleteVerts {w}).verts :=
      Finset.mem_sdiff.2 ⟨P.adj_mem hy, by simpa using P.adj_ne hy⟩
    have hr := hdel w hw x hxw y hyw
    have hQ : ∀ {a b}, (P.deleteVerts {w}).adj a b → P.adj a b := fun hab => hab.1
    obtain ⟨R, hR, hR'⟩ := P.exists_path_of_reachIn _ _ hQ hr
    refine ⟨_, hR'.isTrail, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hz
    have := R.adj_of_mem_edges hz
    exact this.1.2.1 (Finset.mem_singleton_self w)
  refine ⟨n, h, ?_, hnp, ?_⟩
  · 
    by_contra hlt
    push_neg at hlt
    interval_cases n
    · 
      have e : P.dartSeq u v 1 = (u, v) := hnp
      rw [dartSeq_succ] at e
      simp only [Prod.mk.injEq] at e
      exact P.adj_ne h e.1.symm
    · 
      have e : P.dartSeq u v 2 = (u, v) := hnp
      rw [dartSeq_succ, dartSeq_succ] at e
      simp only [Prod.mk.injEq] at e
      have hfix : P.rot v u = u := e.1
      obtain ⟨w, hw, hwu, hwv⟩ : ∃ w ∈ P.verts, w ≠ u ∧ w ≠ v := by
        by_contra hc
        push_neg at hc
        have hsub : P.verts ⊆ {u, v} := by
          intro w hw
          by_cases hwu : w = u
          · simp [hwu]
          · simp [hc w hw hwu]
        have := Finset.card_le_card hsub
        have := Finset.card_le_two (a := u) (b := v)
        omega
      have hvu : v ∈ (P.deleteVerts {u}).verts :=
        Finset.mem_sdiff.2 ⟨P.adj_mem' h, by simpa using (P.adj_ne h).symm⟩
      have hwu' : w ∈ (P.deleteVerts {u}).verts :=
        Finset.mem_sdiff.2 ⟨hw, by simpa using hwu⟩
      have hr := hdel u (P.adj_mem h) v hvu w hwu'
      rcases hr.cases_head with hvw | ⟨y, hy, -⟩
      · exact hwv hvw.symm
      · have hyadj : P.adj v y := hy.1.1
        have hyu : y ≠ u := by simpa using hy.1.2.2
        obtain ⟨m, hm⟩ := P.rot_orbit (P.adj_symm h) hyadj
        rw [Function.iterate_fixed hfix] at hm
        exact hyu hm.symm
  · 
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have key : ∀ i j, i < j → j < n' + 1 → P.faceSeq u v i = P.faceSeq u v j → False := by
      intro i j hij hj e
      have hin : ∀ t, (P.dartSeq u v (t + n')).2 = P.faceSeq u v t := by
        intro t
        show (P.dartSeq u v (t + n' + 1)).1 = _
        rw [show t + n' + 1 = (n' + 1) + t by omega, hper]; rfl
      set w := P.faceSeq u v i with hwdef
      set p := (P.dartSeq u v (i + n')).1 with hpdef
      set q := (P.dartSeq u v (j + n')).1 with hqdef
      have hDi : P.dartSeq u v (i + n') = (p, w) := Prod.ext rfl (hin i)
      have hDj : P.dartSeq u v (j + n') = (q, w) := Prod.ext rfl ((hin j).trans e.symm)
      have hpq : p ≠ q := by
        intro hpq
        exact hdist (i + n') (j + n') (by omega) (by omega) (by rw [hDi, hDj, hpq])
      have hpw : P.adj p w := by simpa [hDi] using P.adj_dartSeq h (i + n')
      have hqw : P.adj q w := by simpa [hDj] using P.adj_dartSeq h (j + n')
      have hwp : P.toSG.Adj w p := P.adj_symm hpw
      have hqw' : P.toSG.Adj q w := hqw
      obtain ⟨R, hR, hRw⟩ := hdelpath w (P.adj_mem' hpw) p q hpw hqw
      
      have hT1 : (SimpleGraph.Walk.cons hwp R).IsTrail := hR.cons hwp (hRw p)
      have hT2 : (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).IsTrail := by
        refine hT1.cons hqw' ?_
        rw [SimpleGraph.Walk.edges_cons]
        intro hm
        rcases List.mem_cons.1 hm with hm | hm
        · rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact P.adj_ne hqw h1
          · exact hpq h1.symm
        · exact hRw q (by rwa [Sym2.eq_swap])
      obtain ⟨s, hface, hflip⟩ := P.side_of_closedTrail _ hT2
      have hEw : ∀ y, P.adj w y →
          (s(w, y) ∈ (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).edges ↔
            y = p ∨ y = q) := by
        intro y _
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
        constructor
        · rintro (hm | hm | hm)
          · rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨-, h1⟩
            · exact absurd h1.symm (P.adj_ne hqw)
            · exact Or.inr h1
          · exact Or.inl (Sym2.congr_right.1 hm)
          · exact absurd hm (hRw y)
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl Sym2.eq_swap
      have hsp : s p w = s u v := by
        have := side_dartSeq hface h (i + n'); rwa [hDi] at this
      have hsq : s q w = s u v := by
        have := side_dartSeq hface h (j + n'); rwa [hDj] at this
      
      have hy0 : P.adj w (P.rot w p) := P.rot_adj (P.adj_symm hpw)
      have exm : ∃ m, (P.rot w)^[m] (P.rot w p) = q := P.rot_orbit hy0 (P.adj_symm hqw)
      obtain ⟨m, hm, hmmin⟩ : ∃ m, (P.rot w)^[m] (P.rot w p) = q ∧
          ∀ m' < m, (P.rot w)^[m'] (P.rot w p) ≠ q :=
        ⟨Nat.find exm, Nat.find_spec exm, fun m' h' => Nat.find_min exm h'⟩
      have harc : ∀ m' < m, ¬ s(w, (P.rot w)^[m'] (P.rot w p)) ∈
          (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).edges := by
        intro m' hm' hE
        rcases (hEw _ (P.rot_iterate_adj hy0 m')).1 hE with h1 | h1
        · 
          have hfix' : (P.rot w)^[m' + 1] (P.rot w p) = P.rot w p := by
            rw [Function.iterate_succ_apply', h1]
          have e1 := hm
          rw [show m = (m - m' - 1) + (m' + 1) by omega, Function.iterate_add_apply, hfix'] at e1
          exact hmmin (m - m' - 1) (by omega) e1
        · exact hmmin m' hm' h1
      have h1 := side_arc hface hflip hy0 m harc
      rw [hm] at h1
      have h2 : s w (P.rot w p) = s p w := hface hpw
      have h3 : s w q ≠ s q w :=
        (hflip (P.adj_symm hqw)).2 ((hEw q (P.adj_symm hqw)).2 (Or.inr rfl))
      exact h3 (by rw [h1, h2, hsp, hsq])
    intro i j hi hj e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (key i j hij hj e).elim
    · exact hij
    · exact (key j i hij hi e.symm).elim

 

 
def listWalk : (x : V) → (t : List V) → (x :: t).IsChain P.adj →
    P.toSG.Walk x ((x :: t).getLast (List.cons_ne_nil x t))
  | _, [], _ => SimpleGraph.Walk.nil
  | x, y :: t, h => (SimpleGraph.Walk.cons (P.toSG_adj (List.isChain_cons_cons.1 h).1)
      (listWalk y t (List.isChain_cons_cons.1 h).2)).copy rfl List.getLast_cons_cons.symm

lemma support_listWalk (x : V) (t : List V) (h : (x :: t).IsChain P.adj) :
    (P.listWalk x t h).support = x :: t := by
  induction t generalizing x with
  | nil => rfl
  | cons y t ih =>
    rw [listWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, ih]

lemma exists_walk_of_isPathFT {l : List V} {x y : V} (hl : P.IsPathFT l x y) :
    ∃ W : P.toSG.Walk x y, W.IsPath ∧ W.support = l := by
  obtain ⟨⟨hne, hch, hnd, -⟩, hh, hlast⟩ := hl
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hlast
  refine ⟨(P.listWalk a t hch).copy rfl hlast, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, support_listWalk]; exact hnd
  · rw [SimpleGraph.Walk.support_copy, support_listWalk]

 
def seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) :
    (m d : ℕ) → P.toSG.Walk (f m) (f (m + d))
  | _, 0 => SimpleGraph.Walk.nil
  | m, d + 1 => SimpleGraph.Walk.cons (P.toSG_adj (hf m))
      ((seqWalk f hf (m + 1) d).copy rfl (congrArg f (by omega)))

lemma mem_support_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ) (x : V) :
    x ∈ (P.seqWalk f hf m d).support ↔ ∃ t ≤ d, x = f (m + t) := by
  induction d generalizing m with
  | zero => simp [seqWalk]
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨t + 1, by omega, congrArg f (by omega)⟩
    · rintro ⟨t, ht, rfl⟩
      rcases t with _ | t
      · exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, congrArg f (by omega)⟩

lemma mem_edges_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ)
    (e : Sym2 V) :
    e ∈ (P.seqWalk f hf m d).edges ↔ ∃ t < d, e = s(f (m + t), f (m + t + 1)) := by
  induction d generalizing m with
  | zero => simp [seqWalk]
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨t + 1, by omega, by rw [show m + 1 + t = m + (t + 1) by omega]⟩
    · rintro ⟨t, ht, rfl⟩
      rcases t with _ | t
      · exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, by rw [show m + 1 + t = m + (t + 1) by omega]⟩

lemma isPath_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ)
    (hinj : ∀ a b, a ≤ d → b ≤ d → f (m + a) = f (m + b) → a = b) :
    (P.seqWalk f hf m d).IsPath := by
  induction d generalizing m with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_copy,
      SimpleGraph.Walk.support_copy]
    refine ⟨ih (m + 1) (fun a b ha hb e => ?_), fun hm => ?_⟩
    · have := hinj (a + 1) (b + 1) (by omega) (by omega)
        (by rw [show m + (a + 1) = m + 1 + a by omega, show m + (b + 1) = m + 1 + b by omega]
            exact e)
      omega
    · obtain ⟨t, ht, e⟩ := (P.mem_support_seqWalk f hf (m + 1) d (f m)).1 hm
      have := hinj 0 (t + 1) (by omega) (by omega)
        (by rw [show m + (t + 1) = m + 1 + t by omega]; simpa using e)
      omega

 
lemma even_xor {a b : V} (W1 W2 : P.toSG.Walk a b) (h1 : W1.IsTrail) (h2 : W2.IsTrail) (v : V) :
    Even (P.verts.filter (fun u => ¬ (s(v, u) ∈ W1.edges ↔ s(v, u) ∈ W2.edges))).card := by
  classical
  have e1 := P.card_filter_edges W1 h1 v
  have e2 := P.card_filter_edges W2 h2 v
  have p1 := h1.even_countP_edges_iff v
  have p2 := h2.even_countP_edges_iff v
  have hsum : (P.verts.filter (fun u => s(v, u) ∈ W1.edges)).card +
      (P.verts.filter (fun u => s(v, u) ∈ W2.edges)).card =
      (P.verts.filter (fun u => ¬ (s(v, u) ∈ W1.edges ↔ s(v, u) ∈ W2.edges))).card +
      2 * (P.verts.filter (fun u => s(v, u) ∈ W1.edges ∧ s(v, u) ∈ W2.edges)).card := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hA : s(v, u) ∈ W1.edges <;> by_cases hB : s(v, u) ∈ W2.edges <;> simp [hA, hB]
  have hE : Even ((P.verts.filter (fun u => s(v, u) ∈ W1.edges)).card +
      (P.verts.filter (fun u => s(v, u) ∈ W2.edges)).card) := by
    rw [Nat.even_add, e1, e2]
    constructor
    · intro h; convert p2.2 (p1.1 (by convert h))
    · intro h; convert p1.2 (p2.1 (by convert h))
  rw [hsum, Nat.even_add] at hE
  exact hE.2 (even_two_mul _)

 
theorem faceCycle_noCross {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n) {p q : List V}
    (hp : P.IsPathFT p (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 k))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 l)) : ∃ z, z ∈ p ∧ z ∈ q := by
  classical
  by_contra hdisj
  push_neg at hdisj
  obtain ⟨hadj0, -, -, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ m, P.adj (c m) (c (m + 1)) := P.adj_faceSeq hadj0
  
  obtain ⟨Wq, hWq, hWqs⟩ := P.exists_walk_of_isPathFT hq
  obtain ⟨Wp, -, hWps⟩ := P.exists_walk_of_isPathFT hp
  have hjl : j + (l - j) = l := by omega
  let WA : P.toSG.Walk (c j) (c l) := (P.seqWalk c hcadj j (l - j)).copy rfl (congrArg c hjl)
  have hWA : WA.IsPath := by
    simp only [WA, SimpleGraph.Walk.isPath_copy]
    exact P.isPath_seqWalk c hcadj j (l - j) (fun a b ha hb e => by
      have := hinj (j + a) (j + b) (by omega) (by omega) e; omega)
  have memA : ∀ x, x ∈ WA.support ↔ ∃ t, j ≤ t ∧ t ≤ l ∧ x = c t := by
    intro x
    simp only [WA, SimpleGraph.Walk.support_copy, P.mem_support_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨j + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - j, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have edgeA : ∀ e, e ∈ WA.edges ↔ ∃ t, j ≤ t ∧ t < l ∧ e = s(c t, c (t + 1)) := by
    intro e
    simp only [WA, SimpleGraph.Walk.edges_copy, P.mem_edges_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨j + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      exact ⟨t - j, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  
  let E : V → V → Prop := fun x y => ¬ (s(x, y) ∈ Wq.edges ↔ s(x, y) ∈ WA.edges)
  obtain ⟨s, hface, hflip⟩ := P.jordan E
    (fun {x y} h => by simp only [E] at h ⊢; rwa [Sym2.eq_swap (a := y)])
    (fun {x y} h => by
      simp only [E] at h
      by_cases hA : s(x, y) ∈ Wq.edges
      · exact Wq.adj_of_mem_edges hA
      · have hB : s(x, y) ∈ WA.edges := by
          by_contra hB; exact h (iff_of_false hA hB)
        exact WA.adj_of_mem_edges hB)
    (fun v => by convert P.even_xor Wq WA hWq.isTrail hWA.isTrail v)
  set σ := s u0 v0 with hσdef
  have hσ : ∀ m, s (c m) (c (m + 1)) = σ := fun m => side_dartSeq hface hadj0 m
  
  have hfree : ∀ x, x ∉ q → x ∉ WA.support → ∀ y, ¬ E x y := by
    intro x hxq hxA y hE
    simp only [E] at hE
    by_cases hA : s(x, y) ∈ Wq.edges
    · exact hxq (hWqs ▸ Wq.fst_mem_support_of_mem_edges hA)
    · have hB : s(x, y) ∈ WA.edges := by
        by_contra hB; exact hE (iff_of_false hA hB)
      exact hxA (WA.fst_mem_support_of_mem_edges hB)
  have hcjq : c j ∈ q := hWqs ▸ Wq.start_mem_support
  have hclq : c l ∈ q := hWqs ▸ Wq.end_mem_support
  
  have hmid : ∀ t, j < t → t < l → c t ∉ q → ∀ y,
      (E (c t) y ↔ y = c (t - 1) ∨ y = c (t + 1)) := by
    intro t h1 h2 hq' y
    have hnq : s(c t, y) ∉ Wq.edges := fun hm => hq' (hWqs ▸ Wq.fst_mem_support_of_mem_edges hm)
    simp only [E, hnq, false_iff, not_not, edgeA]
    constructor
    · rintro ⟨m, hm1, hm2, hm⟩
      rcases Sym2.eq_iff.1 hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := hinj t m (by omega) (by omega) e1; subst this; exact Or.inr e2
      · have := hinj t (m + 1) (by omega) (by omega) e1
        subst this; exact Or.inl (by rw [e2]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨t - 1, by omega, by omega, by
          rw [show t - 1 + 1 = t by omega, Sym2.eq_swap]⟩
      · exact ⟨t, by omega, by omega, rfl⟩
  
  have claim : ∀ (L : List V) (x : V), (x :: L).IsChain P.adj → (∀ z ∈ x :: L, z ∉ q) →
      x ∉ WA.support → (∀ y, P.adj x y → s x y = σ) →
      (∃ z ∈ x :: L, ∃ t, j < t ∧ t < l ∧ z = c t) → False := by
    intro L
    induction L with
    | nil =>
      intro x _ _ hxA _ hz
      obtain ⟨z, hz, t, h1, h2, rfl⟩ := hz
      rw [List.mem_singleton] at hz
      subst hz
      exact hxA ((memA _).2 ⟨t, by omega, by omega, rfl⟩)
    | cons y L ih =>
      intro x hch hnq hxA hxs hz
      have hxy : P.adj x y := (List.isChain_cons_cons.1 hch).1
      have hyx : s y x = σ := by
        rw [side_symm_of_not hflip hxy (hfree x (hnq x (by simp)) hxA y)]; exact hxs y hxy
      have hyq : y ∉ q := hnq y (by simp)
      by_cases hyo : ∃ t, j < t ∧ t < l ∧ y = c t
      · obtain ⟨t, h1, h2, rfl⟩ := hyo
        have ht1 : P.adj (c t) (c (t - 1)) := by
          have := hcadj (t - 1); rw [show t - 1 + 1 = t by omega] at this; exact P.adj_symm this
        have hrot : P.rot (c t) (c (t - 1)) = c (t + 1) := by
          have := P.rot_faceSeq u0 v0 (t - 1)
          rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at this
          exact this
        have hxne : x ≠ c (t + 1) := by
          rintro rfl; exact hxA ((memA _).2 ⟨t + 1, by omega, by omega, rfl⟩)
        have := side_two hface hflip ht1 (P.adj_symm hxy)
          (fun w _ => hmid t h1 h2 hyq w) hrot hxne
        rw [hyx, hσ t] at this
        cases σ <;> simp at this
      · have hyA : y ∉ WA.support := by
          intro hyA
          obtain ⟨t, h1, h2, rfl⟩ := (memA _).1 hyA
          rcases Nat.lt_or_ge j t with h1' | h1'
          · rcases Nat.lt_or_ge t l with h2' | h2'
            · exact hyo ⟨t, h1', h2', rfl⟩
            · exact hyq (by rw [show t = l by omega]; exact hclq)
          · exact hyq (by rw [show t = j by omega]; exact hcjq)
        refine ih y (List.isChain_cons_cons.1 hch).2 (fun z hz => hnq z (by simp [hz])) hyA
          (fun z hz => by
            rw [side_const hface hflip (P.adj_symm hxy) hz (fun w _ => hfree y hyq hyA w)]
            exact hyx) ?_
        obtain ⟨z, hz, hzo⟩ := hz
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨t, h1, h2, rfl⟩ := hzo
          exact absurd ((memA _).2 ⟨t, by omega, by omega, rfl⟩) hxA
        · exact ⟨z, hz, hzo⟩
  
  obtain ⟨⟨hne, hch, -, -⟩, hh, -⟩ := hp
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hxq : ∀ z ∈ c i :: L, z ∉ q := fun z hz hzq => hdisj z hz hzq
  have hxA : c i ∉ WA.support := by
    intro hm
    obtain ⟨t, h1, h2, e⟩ := (memA _).1 hm
    have := hinj i t (by omega) (by omega) e
    omega
  have hxs : ∀ y, P.adj (c i) y → s (c i) y = σ := by
    intro y hy
    rw [side_const hface hflip (hcadj i) hy (fun w _ => hfree _ (hxq _ (by simp)) hxA w)]
    exact hσ i
  refine claim L (c i) hch hxq hxA hxs ⟨c k, ?_, k, hjk, hkl, rfl⟩
  rw [← hWps]; exact Wp.end_mem_support

end PGraph

end GNW
end Source_PlanarJordanFacts

section Source_DiscFourMap
open Classical

namespace GNW

namespace PGraph

variable {V W : Type*}

 

section lift

variable (P : PGraph V) (f : V → W)

 
noncomputable def mapOnLift {α : Sort*} (g : V → V → α) (d : W → W → α) (x y : W) : α :=
  if h : (∃ v, v ∈ P.verts ∧ f v = x) ∧ (∃ u, u ∈ P.verts ∧ f u = y) then
    g (Classical.choose h.1) (Classical.choose h.2)
  else d x y

lemma mapOnLift_apply {α : Sort*} (g : V → V → α) (d : W → W → α)
    (hf : Set.InjOn f ↑P.verts) {v u : V} (hv : v ∈ P.verts) (hu : u ∈ P.verts) :
    P.mapOnLift f g d (f v) (f u) = g v u := by
  have h : (∃ v', v' ∈ P.verts ∧ f v' = f v) ∧ (∃ u', u' ∈ P.verts ∧ f u' = f u) :=
    ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩⟩
  have h1 : Classical.choose h.1 = v :=
    hf (Classical.choose_spec h.1).1 hv (Classical.choose_spec h.1).2
  have h2 : Classical.choose h.2 = u :=
    hf (Classical.choose_spec h.2).1 hu (Classical.choose_spec h.2).2
  unfold mapOnLift
  rw [dite_eq_left h, h1, h2]

lemma mapOnLift_of_not_mem {α : Sort*} (g : V → V → α) (d : W → W → α) {x y : W}
    (h : (∀ v ∈ P.verts, f v ≠ x) ∨ (∀ u ∈ P.verts, f u ≠ y)) :
    P.mapOnLift f g d x y = d x y := by
  unfold mapOnLift
  rw [dite_eq_right]
  rintro ⟨⟨v, hv, hvx⟩, ⟨u, hu, huy⟩⟩
  rcases h with h | h
  · exact h v hv hvx
  · exact h u hu huy

 
noncomputable def mapOnRot : W → W → W :=
  P.mapOnLift f (fun v u => f (P.rot v u)) (fun _ y => y)

lemma mapOnRot_apply (hf : Set.InjOn f ↑P.verts) {v u : V} (hv : v ∈ P.verts)
    (hu : u ∈ P.verts) : P.mapOnRot f (f v) (f u) = f (P.rot v u) :=
  P.mapOnLift_apply f _ _ hf hv hu

lemma mapOnRot_iterate (hf : Set.InjOn f ↑P.verts) {v u : V} (h : P.adj v u) (n : ℕ) :
    (P.mapOnRot f (f v))^[n] (f u) = f ((P.rot v)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      P.mapOnRot_apply f hf (P.adj_mem h) (P.adj_mem' (P.rot_iterate_adj h n))]
    exact (congrArg f (Function.iterate_succ_apply' (P.rot v) n u)).symm

end lift

 

variable [DecidableEq W] (P : PGraph V)

 
noncomputable def mapOn (f : V → W) (hf : Set.InjOn f ↑P.verts) : PGraph W where
  verts := P.verts.image f
  adj x y := ∃ u v, f u = x ∧ f v = y ∧ P.adj u v
  adj_symm := by
    rintro x y ⟨u, v, rfl, rfl, h⟩
    exact ⟨v, u, rfl, rfl, P.adj_symm h⟩
  adj_irrefl := by
    rintro x ⟨u, v, rfl, hv, h⟩
    rw [hf (P.adj_mem' h) (P.adj_mem h) hv] at h
    exact P.adj_irrefl u h
  adj_mem := by
    rintro x y ⟨u, v, rfl, rfl, h⟩
    exact Finset.mem_image_of_mem f (P.adj_mem h)
  rot := P.mapOnRot f
  rot_adj := by
    rintro x y ⟨v, u, rfl, rfl, h⟩
    exact ⟨v, P.rot v u, rfl, (P.mapOnRot_apply f hf (P.adj_mem h) (P.adj_mem' h)).symm,
      P.rot_adj h⟩
  rot_inj := by
    rintro x y z ⟨v, u, rfl, rfl, hu⟩ ⟨v', w, hv', rfl, hw⟩ h
    obtain rfl := hf (P.adj_mem hw) (P.adj_mem hu) hv'
    rw [P.mapOnRot_apply f hf (P.adj_mem hu) (P.adj_mem' hu),
      P.mapOnRot_apply f hf (P.adj_mem hu) (P.adj_mem' hw)] at h
    exact congrArg f (P.rot_inj hu hw
      (hf (P.adj_mem' (P.rot_adj hu)) (P.adj_mem' (P.rot_adj hw)) h))
  rot_orbit := by
    rintro x y z ⟨v, u, rfl, rfl, hu⟩ ⟨v', w, hv', rfl, hw⟩
    obtain rfl := hf (P.adj_mem hw) (P.adj_mem hu) hv'
    obtain ⟨n, hn⟩ := P.rot_orbit hu hw
    exact ⟨n, by rw [P.mapOnRot_iterate f hf hu, hn]⟩
  jordan := by
    intro E hEs hEadj hEv
    have hE's : ∀ {u v : V}, (u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) →
        (v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) :=
      fun h => ⟨h.2.1, h.1, hEs h.2.2⟩
    have hE'adj : ∀ {u v : V}, (u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) → P.adj u v := by
      rintro u v ⟨hu, hv, h⟩
      obtain ⟨u', v', hu', hv', h'⟩ := hEadj h
      rw [hf (P.adj_mem h') hu hu', hf (P.adj_mem' h') hv hv'] at h'
      exact h'
    have hE'v : ∀ v : V, Even (P.verts.filter
        (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u))).card := by
      intro v
      by_cases hv : v ∈ P.verts
      · have hset : P.verts.filter (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) =
            P.verts.filter (fun u => E (f v) (f u)) :=
          Finset.filter_congr (fun x hx => ⟨fun h => h.2.2, fun h => ⟨hv, hx, h⟩⟩)
        rw [hset]
        have := hEv (f v)
        rw [Finset.filter_image,
          Finset.card_image_of_injOn (Set.InjOn.mono (Finset.coe_subset.2
            (Finset.filter_subset _ _)) hf)] at this
        exact this
      · have hset : P.verts.filter (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) = ∅ :=
          Finset.filter_false_of_mem (fun x _ h => hv h.1)
        rw [hset, Finset.card_empty]
        exact ⟨0, rfl⟩
    obtain ⟨s, hface, hflip⟩ :=
      P.jordan (fun u v => u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) hE's hE'adj
        (fun v => by convert hE'v v)
    refine ⟨P.mapOnLift f s (fun _ _ => false), ?_, ?_⟩
    · rintro x y ⟨u, v, rfl, rfl, h⟩
      rw [P.mapOnRot_apply f hf (P.adj_mem' h) (P.adj_mem h),
        P.mapOnLift_apply f _ _ hf (P.adj_mem' h) (P.adj_mem' (P.rot_adj (P.adj_symm h))),
        P.mapOnLift_apply f _ _ hf (P.adj_mem h) (P.adj_mem' h)]
      exact hface h
    · rintro x y ⟨u, v, rfl, rfl, h⟩
      rw [P.mapOnLift_apply f _ _ hf (P.adj_mem h) (P.adj_mem' h),
        P.mapOnLift_apply f _ _ hf (P.adj_mem' h) (P.adj_mem h)]
      exact (hflip h).trans ⟨fun h' => h'.2.2, fun h' => ⟨P.adj_mem h, P.adj_mem' h, h'⟩⟩

 

@[simp] lemma mapOn_verts (f : V → W) (hf : Set.InjOn f ↑P.verts) :
    (P.mapOn f hf).verts = P.verts.image f := rfl

lemma mapOn_adj (f : V → W) (hf : Set.InjOn f ↑P.verts) (x y : W) :
    (P.mapOn f hf).adj x y ↔ ∃ u v, f u = x ∧ f v = y ∧ P.adj u v := Iff.rfl

section api

variable (f : V → W) (hf : Set.InjOn f ↑P.verts)

@[simp] lemma mapOn_rot : (P.mapOn f hf).rot = P.mapOnRot f := rfl

lemma mapOn_mem_verts_iff (x : W) : x ∈ (P.mapOn f hf).verts ↔ ∃ v ∈ P.verts, f v = x := by
  simp

lemma mapOn_mem_verts {v : V} (hv : v ∈ P.verts) : f v ∈ (P.mapOn f hf).verts :=
  Finset.mem_image_of_mem f hv

lemma mapOn_mem_verts_apply {v : V} (hv : v ∈ P.verts) :
    f v ∈ (P.mapOn f hf).verts ↔ v ∈ P.verts :=
  ⟨fun _ => hv, fun _ => P.mapOn_mem_verts f hf hv⟩

lemma mapOn_adj_of_adj {u v : V} (h : P.adj u v) : (P.mapOn f hf).adj (f u) (f v) :=
  ⟨u, v, rfl, rfl, h⟩

lemma mapOn_adj_apply {u v : V} (hu : u ∈ P.verts) (hv : v ∈ P.verts) :
    (P.mapOn f hf).adj (f u) (f v) ↔ P.adj u v := by
  constructor
  · rintro ⟨u', v', hu', hv', h⟩
    rw [hf (P.adj_mem h) hu hu', hf (P.adj_mem' h) hv hv'] at h
    exact h
  · exact P.mapOn_adj_of_adj f hf

 
lemma mapOn_adj_iff_of_verts {u : V} (hu : u ∈ P.verts) (y : W) :
    (P.mapOn f hf).adj (f u) y ↔ ∃ v, f v = y ∧ P.adj u v := by
  constructor
  · rintro ⟨u', v, hu', rfl, h⟩
    rw [hf (P.adj_mem h) hu hu'] at h
    exact ⟨v, rfl, h⟩
  · rintro ⟨v, rfl, h⟩
    exact P.mapOn_adj_of_adj f hf h

lemma mapOn_rot_apply {v u : V} (hv : v ∈ P.verts) (hu : u ∈ P.verts) :
    (P.mapOn f hf).rot (f v) (f u) = f (P.rot v u) :=
  P.mapOnRot_apply f hf hv hu

lemma mapOn_rot_iterate {v u : V} (h : P.adj v u) (n : ℕ) :
    ((P.mapOn f hf).rot (f v))^[n] (f u) = f ((P.rot v)^[n] u) :=
  P.mapOnRot_iterate f hf h n

lemma mapOn_card_verts : (P.mapOn f hf).verts.card = P.verts.card :=
  Finset.card_image_of_injOn hf

end api

end PGraph

end GNW
end Source_DiscFourMap

section Source_TorusFiveGlue
namespace GNW

open SimpleGraph

 

section ListAdj

variable {α : Type*}

 
def fgAdjIn (l : List α) (a b : α) : Prop :=
  ∃ i, ∃ h : i + 1 < l.length, l[i] = a ∧ l[i + 1] = b

lemma fg_head_idx {l : List α} {x : α} (hh : l.head? = some x) :
    ∃ h : 0 < l.length, l[0] = x := by
  rw [List.head?_eq_getElem?] at hh
  exact List.getElem?_eq_some_iff.1 hh

lemma fg_last_idx {l : List α} {y : α} (hl : l.getLast? = some y) :
    ∃ h : l.length - 1 < l.length, l[l.length - 1] = y := by
  rw [List.getLast?_eq_getElem?] at hl
  exact List.getElem?_eq_some_iff.1 hl

lemma fg_head_mem {l : List α} {x : α} (hh : l.head? = some x) : x ∈ l := by
  obtain ⟨h, hx⟩ := fg_head_idx hh
  rw [← hx]
  exact List.getElem_mem h

lemma fg_last_mem {l : List α} {y : α} (hl : l.getLast? = some y) : y ∈ l := by
  obtain ⟨h, hy⟩ := fg_last_idx hl
  rw [← hy]
  exact List.getElem_mem h

lemma fg_mem_of_adjIn {l : List α} {a b : α} (h : fgAdjIn l a b) : a ∈ l ∧ b ∈ l := by
  obtain ⟨i, hi, ha, hb⟩ := h
  rw [← ha, ← hb]
  exact ⟨List.getElem_mem _, List.getElem_mem _⟩

lemma fg_ne_of_adjIn {l : List α} (hnd : l.Nodup) {a b : α} (h : fgAdjIn l a b) : a ≠ b := by
  obtain ⟨i, hi, ha, hb⟩ := h
  intro hab
  have := (hnd.getElem_inj_iff).1 (ha.trans (hab.trans hb.symm))
  omega

lemma fg_pred_unique {l : List α} (hnd : l.Nodup) {a a' v : α} (h : fgAdjIn l a v)
    (h' : fgAdjIn l a' v) : a' = a := by
  obtain ⟨i, hi, ha, hv⟩ := h
  obtain ⟨j, hj, ha', hv'⟩ := h'
  have hij : j + 1 = i + 1 := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  obtain rfl : j = i := by omega
  exact ha'.symm.trans ha

lemma fg_succ_unique {l : List α} (hnd : l.Nodup) {v b b' : α} (h : fgAdjIn l v b)
    (h' : fgAdjIn l v b') : b' = b := by
  obtain ⟨i, hi, hv, hb⟩ := h
  obtain ⟨j, hj, hv', hb'⟩ := h'
  obtain rfl : j = i := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  exact hb'.symm.trans hb

lemma fg_pred_ne_succ {l : List α} (hnd : l.Nodup) {a v b : α} (h : fgAdjIn l a v)
    (h' : fgAdjIn l v b) : a ≠ b := by
  obtain ⟨i, hi, ha, hv⟩ := h
  obtain ⟨j, hj, hv', hb⟩ := h'
  have hij : j = i + 1 := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  intro hab
  have := (hnd.getElem_inj_iff).1 (ha.trans (hab.trans hb.symm))
  omega

lemma fg_not_adjIn_head {l : List α} (hnd : l.Nodup) {a v : α} (hh : l.head? = some v) :
    ¬ fgAdjIn l a v := by
  rintro ⟨i, hi, -, hv⟩
  obtain ⟨h0, h0v⟩ := fg_head_idx hh
  have := (hnd.getElem_inj_iff).1 (hv.trans h0v.symm)
  omega

lemma fg_not_adjIn_last {l : List α} (hnd : l.Nodup) {v b : α} (hl : l.getLast? = some v) :
    ¬ fgAdjIn l v b := by
  rintro ⟨i, hi, hv, -⟩
  obtain ⟨h1, h1v⟩ := fg_last_idx hl
  have := (hnd.getElem_inj_iff).1 (hv.trans h1v.symm)
  omega

lemma fg_exists_pred {l : List α} {v x : α} (hv : v ∈ l) (hh : l.head? = some x) (hne : v ≠ x) :
    ∃ a, fgAdjIn l a v := by
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨h0, h0x⟩ := fg_head_idx hh
  cases k with
  | zero => exact absurd (hkv.symm.trans h0x) hne
  | succ j => exact ⟨l[j], j, hk, rfl, hkv⟩

lemma fg_exists_succ {l : List α} {v y : α} (hv : v ∈ l) (hl : l.getLast? = some y) (hne : v ≠ y) :
    ∃ b, fgAdjIn l v b := by
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨h1, h1y⟩ := fg_last_idx hl
  have hk1 : k + 1 < l.length := by
    by_contra hc
    obtain rfl : k = l.length - 1 := by omega
    exact hne (hkv.symm.trans h1y)
  exact ⟨l[k + 1], k, hk1, hkv, rfl⟩

 
lemma fg_sub_core {l : List α} (hnd : l.Nodup) {x y a b : α} (hh : l.head? = some x)
    (hl : l.getLast? = some y) (hadj : fgAdjIn l a b) (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) :
    ∀ z ∈ l, z = a ∨ z = b := by
  obtain ⟨i, hi, hia, hib⟩ := hadj
  obtain ⟨h0, h0x⟩ := fg_head_idx hh
  obtain ⟨h1, h1y⟩ := fg_last_idx hl
  have hi1 : i + 1 = l.length - 1 := by
    rcases hb with hb | hb
    · rw [hb] at hib
      have := (hnd.getElem_inj_iff).1 (hib.trans h0x.symm)
      omega
    · rw [hb] at hib
      exact (hnd.getElem_inj_iff).1 (hib.trans h1y.symm)
  have hi0 : i = 0 := by
    rcases ha with ha | ha
    · rw [ha] at hia
      exact (hnd.getElem_inj_iff).1 (hia.trans h0x.symm)
    · rw [ha] at hia
      have := (hnd.getElem_inj_iff).1 (hia.trans h1y.symm)
      omega
  intro z hz
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hz
  rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl
  · exact Or.inl (hkz.symm.trans hia)
  · exact Or.inr (hkz.symm.trans hib)

lemma fg_sub_of_adj_ends {l : List α} (hnd : l.Nodup) {x y a b : α} (hh : l.head? = some x)
    (hl : l.getLast? = some y) (hadj : fgAdjIn l a b ∨ fgAdjIn l b a) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) : ∀ z ∈ l, z = a ∨ z = b := by
  rcases hadj with h | h
  · exact fg_sub_core hnd hh hl h ha hb
  · intro z hz
    exact (fg_sub_core hnd hh hl h hb ha z hz).symm

lemma fg_rtg_symm {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

end ListAdj

variable {V : Type*} [Fintype V] [DecidableEq V]

 
theorem fg_two_lt_card {G : SimpleGraph V} (h4 : G.IsKVertexConnected 4) :
    2 < Fintype.card V := by
  have h := h4.1
  rw [ENat.card_eq_coe_fintype_card] at h
  have : 4 < Fintype.card V := by exact_mod_cast h
  omega

lemma fg_ncard_two {H : SimpleGraph V} {v a b : V} (hab : a ≠ b) (ha : H.Adj v a)
    (hb : H.Adj v b) (hall : ∀ u, H.Adj v u → u = a ∨ u = b) : (H.neighborSet v).ncard = 2 := by
  have : H.neighborSet v = {a, b} := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact hall u
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  rw [this, Set.ncard_pair hab]

 
theorem fg_isHamiltonian_of_pieces (G : SimpleGraph V) (hV : 2 < Fintype.card V)
    {ι : Type*} (pc : ι → List V) (st en : ι → V)
    (hpc : ∀ c, (pc c).IsChain G.Adj ∧ (pc c).Nodup ∧ (pc c).head? = some (st c) ∧
      (pc c).getLast? = some (en c) ∧ st c ≠ en c)
    (hinner : ∀ c c' v, c' ≠ c → v ∈ pc c → v ∈ pc c' → v = st c ∨ v = en c)
    (hend : ∀ c v, (v = st c ∨ v = en c) → ∃ c', c' ≠ c ∧ (v = st c' ∨ v = en c') ∧
      ∀ c'', (v = st c'' ∨ v = en c'') → c'' = c ∨ c'' = c')
    (x₀ : V) (hconn : ∀ v, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) x₀ v) :
    G.IsHamiltonian := by
  classical
  have hSPsymm : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → ∃ c, b ∈ pc c ∧ a ∈ pc c :=
    fun a b ⟨c, ha, hb⟩ => ⟨c, hb, ha⟩
  obtain ⟨H, hHadj⟩ : ∃ H : SimpleGraph V, ∀ a b, H.Adj a b ↔ a ≠ b ∧
      ((∃ c, fgAdjIn (pc c) a b) ∨ ∃ c, fgAdjIn (pc c) b a) :=
    ⟨SimpleGraph.fromRel (fun a b => ∃ c, fgAdjIn (pc c) a b),
      fun a b => SimpleGraph.fromRel_adj _ a b⟩
  
  have hHG : H ≤ G := by
    intro a b hab
    rcases ((hHadj a b).1 hab).2 with ⟨c, i, hi, ha, hb⟩ | ⟨c, i, hi, ha, hb⟩
    · rw [← ha, ← hb]
      exact (hpc c).1.getElem i hi
    · rw [← ha, ← hb]
      exact ((hpc c).1.getElem i hi).symm
  
  have hstepH : ∀ c i (hi : i + 1 < (pc c).length), H.Adj (pc c)[i] (pc c)[i + 1] := by
    intro c i hi
    exact (hHadj _ _).2 ⟨fg_ne_of_adjIn (hpc c).2.1 ⟨i, hi, rfl, rfl⟩,
      Or.inl ⟨c, i, hi, rfl, rfl⟩⟩
  have hreach0 : ∀ c i (hi : i < (pc c).length),
      H.Reachable ((pc c)[0]'(by omega)) ((pc c)[i]) := by
    intro c i
    induction i with
    | zero => intro hi; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (hstepH c i hi).reachable
  have hreachSP : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → H.Reachable a b := by
    rintro a b ⟨c, ha, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    exact (hreach0 c i hi).symm.trans (hreach0 c j hj)
  have hconnH : H.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable H).2 ⟨x₀, fun v => ?_⟩
    have hv := hconn v
    induction hv with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hab ih => exact ih.trans (hreachSP _ _ hab)
  
  have hmem₀ : ∃ c, x₀ ∈ pc c := by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x₀
    rcases Relation.ReflTransGen.cases_head (hconn w) with h | ⟨y, ⟨c, hc, -⟩, -⟩
    · exact absurd h.symm hw
    · exact ⟨c, hc⟩
  have hcover : ∀ v, ∃ c, v ∈ pc c := by
    intro v
    rcases Relation.ReflTransGen.cases_tail (hconn v) with h | ⟨y, -, c, -, hc⟩
    · rw [h]; exact hmem₀
    · exact ⟨c, hc⟩
  
  have h2 : ∀ v, (H.neighborSet v).ncard = 2 := by
    intro v
    by_cases hin : ∃ c, v ∈ pc c ∧ v ≠ st c ∧ v ≠ en c
    · 
      obtain ⟨c, hv, hvs, hve⟩ := hin
      obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
      obtain ⟨a, ha⟩ := fg_exists_pred hv hh hvs
      obtain ⟨b, hb⟩ := fg_exists_succ hv hl hve
      have honly : ∀ c', v ∈ pc c' → c' = c := by
        intro c' hv'
        by_contra hne
        rcases hinner c c' v hne hv hv' with h | h
        · exact hvs h
        · exact hve h
      refine fg_ncard_two (fg_pred_ne_succ hnd ha hb) ?_ ?_ ?_
      · exact (hHadj _ _).2 ⟨(fg_ne_of_adjIn hnd ha).symm, Or.inr ⟨c, ha⟩⟩
      · exact (hHadj _ _).2 ⟨fg_ne_of_adjIn hnd hb, Or.inl ⟨c, hb⟩⟩
      · intro u hu
        rcases ((hHadj _ _).1 hu).2 with ⟨c', h'⟩ | ⟨c', h'⟩
        · obtain rfl := honly c' (fg_mem_of_adjIn h').1
          exact Or.inr (fg_succ_unique hnd hb h')
        · obtain rfl := honly c' (fg_mem_of_adjIn h').2
          exact Or.inl (fg_pred_unique hnd ha h')
    · 
      have hE : ∀ c, v ∈ pc c → v = st c ∨ v = en c := by
        intro c hv
        by_contra h
        exact hin ⟨c, hv, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      obtain ⟨c₁, hv₁⟩ := hcover v
      have he₁ := hE c₁ hv₁
      obtain ⟨c₂, hc₂, he₂, huniq⟩ := hend c₁ v he₁
      have hnb : ∀ c, (v = st c ∨ v = en c) → ∃ u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) ∧
          ∀ u', (fgAdjIn (pc c) v u' ∨ fgAdjIn (pc c) u' v) → u' = u := by
        intro c hc
        obtain ⟨-, hnd, hh, hl, hse⟩ := hpc c
        rcases hc with hc | hc
        · have hh' : (pc c).head? = some v := by rw [hc]; exact hh
          have hve : v ≠ en c := by rw [hc]; exact hse
          obtain ⟨u, hu⟩ := fg_exists_succ (fg_head_mem hh') hl hve
          refine ⟨u, Or.inl hu, ?_⟩
          rintro u' (h' | h')
          · exact fg_succ_unique hnd hu h'
          · exact absurd h' (fg_not_adjIn_head hnd hh')
        · have hl' : (pc c).getLast? = some v := by rw [hc]; exact hl
          have hvs : v ≠ st c := by rw [hc]; exact hse.symm
          obtain ⟨u, hu⟩ := fg_exists_pred (fg_last_mem hl') hh hvs
          refine ⟨u, Or.inr hu, ?_⟩
          rintro u' (h' | h')
          · exact absurd h' (fg_not_adjIn_last hnd hl')
          · exact fg_pred_unique hnd hu h'
      obtain ⟨u₁, hu₁, hU₁⟩ := hnb c₁ he₁
      obtain ⟨u₂, hu₂, hU₂⟩ := hnb c₂ he₂
      have hpcs : ∀ c, v ∈ pc c → c = c₁ ∨ c = c₂ := fun c hv => huniq c (hE c hv)
      have hadjv : ∀ c u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) → H.Adj v u := by
        intro c u h
        rcases h with h | h
        · exact (hHadj _ _).2 ⟨fg_ne_of_adjIn (hpc c).2.1 h, Or.inl ⟨c, h⟩⟩
        · exact (hHadj _ _).2 ⟨(fg_ne_of_adjIn (hpc c).2.1 h).symm, Or.inr ⟨c, h⟩⟩
      have hmemu : ∀ c u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) → u ∈ pc c := by
        intro c u h
        rcases h with h | h
        · exact (fg_mem_of_adjIn h).2
        · exact (fg_mem_of_adjIn h).1
      have hne12 : u₁ ≠ u₂ := by
        intro h12
        rw [← h12] at hu₂
        have hw₁ : u₁ ∈ pc c₁ := hmemu c₁ u₁ hu₁
        have hw₂ : u₁ ∈ pc c₂ := hmemu c₂ u₁ hu₂
        have hwe₁ : u₁ = st c₁ ∨ u₁ = en c₁ := hinner c₁ c₂ u₁ hc₂ hw₁ hw₂
        have hwe₂ : u₁ = st c₂ ∨ u₁ = en c₂ := hinner c₂ c₁ u₁ (Ne.symm hc₂) hw₂ hw₁
        
        have hsub : ∀ c, (c = c₁ ∨ c = c₂) → ∀ y ∈ pc c, y = v ∨ y = u₁ := by
          rintro c (rfl | rfl) y hy
          · obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
            exact fg_sub_of_adj_ends hnd hh hl hu₁ he₁ hwe₁ y hy
          · obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
            exact fg_sub_of_adj_ends hnd hh hl hu₂ he₂ hwe₂ y hy
        
        have hcl : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → (a = v ∨ a = u₁) → (b = v ∨ b = u₁) := by
          rintro a b ⟨c, ha, hb⟩ hav
          have hc : c = c₁ ∨ c = c₂ := by
            rcases hav with hav | hav
            · rw [hav] at ha
              exact hpcs c ha
            · rw [hav] at ha
              by_cases hcc : c = c₁
              · exact Or.inl hcc
              · have hwc : u₁ = st c ∨ u₁ = en c := hinner c c₁ u₁ (Ne.symm hcc) ha hw₁
                obtain ⟨c', -, -, hu'⟩ := hend c₁ u₁ hwe₁
                rcases hu' c₂ hwe₂ with h | h
                · exact absurd h hc₂
                · rcases hu' c hwc with h' | h'
                  · exact absurd h' hcc
                  · exact Or.inr (h'.trans h.symm)
          exact hsub c hc b hb
        have hall : ∀ y, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v y →
            y = v ∨ y = u₁ := by
          intro y hy
          induction hy with
          | refl => exact Or.inl rfl
          | tail _ hab ih => exact hcl _ _ hab ih
        have hvx : Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v x₀ :=
          fg_rtg_symm (R := fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) hSPsymm (hconn v)
        have hsubV : (Finset.univ : Finset V) ⊆ {v, u₁} := by
          intro y _
          rcases hall y (hvx.trans (hconn y)) with h | h
          · rw [h]; exact Finset.mem_insert_self _ _
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hle := Finset.card_le_card hsubV
        rw [Finset.card_univ] at hle
        have h2' : ({v, u₁} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      refine fg_ncard_two hne12 (hadjv c₁ u₁ hu₁) (hadjv c₂ u₂ hu₂) ?_
      intro u hu
      rcases ((hHadj _ _).1 hu).2 with ⟨c, h⟩ | ⟨c, h⟩
      · rcases hpcs c (fg_mem_of_adjIn h).1 with rfl | rfl
        · exact Or.inl (hU₁ u (Or.inl h))
        · exact Or.inr (hU₂ u (Or.inl h))
      · rcases hpcs c (fg_mem_of_adjIn h).2 with rfl | rfl
        · exact Or.inl (hU₁ u (Or.inr h))
        · exact Or.inr (hU₂ u (Or.inr h))
  exact isHamiltonian_of_twoRegular G H hHG h2 hconnH

 
theorem fg_chain {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {m : ℕ}
    (pp qp pm qm : ℕ → α)
    (harcA : ∀ i ≤ m, Relation.ReflTransGen R (qp i) (pm i))
    (harcB : ∀ i ≤ m, Relation.ReflTransGen R (qm i) (pp i))
    (hplus : ∀ i < m, Relation.ReflTransGen R (pp (i + 1)) (qp i))
    (hminus : ∀ i < m, Relation.ReflTransGen R (pm (i + 1)) (qm i))
    (hzero : Relation.ReflTransGen R (pm 0) (qm 0)) :
    ∀ i ≤ m, Relation.ReflTransGen R (pp 0) (pp i) ∧ Relation.ReflTransGen R (pp 0) (qp i) ∧
      Relation.ReflTransGen R (pp 0) (pm i) ∧ Relation.ReflTransGen R (pp 0) (qm i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h1 : Relation.ReflTransGen R (pp 0) (qm 0) := fg_rtg_symm hR (harcB 0 (Nat.zero_le _))
    have h2 : Relation.ReflTransGen R (pp 0) (pm 0) := h1.trans (fg_rtg_symm hR hzero)
    have h3 : Relation.ReflTransGen R (pp 0) (qp 0) :=
      h2.trans (fg_rtg_symm hR (harcA 0 (Nat.zero_le _)))
    exact ⟨Relation.ReflTransGen.refl, h3, h2, h1⟩
  | succ i ih =>
    intro hi
    obtain ⟨-, hqp, -, hqm⟩ := ih (by omega)
    have h1 : Relation.ReflTransGen R (pp 0) (pp (i + 1)) :=
      hqp.trans (fg_rtg_symm hR (hplus i (by omega)))
    have h2 : Relation.ReflTransGen R (pp 0) (pm (i + 1)) :=
      hqm.trans (fg_rtg_symm hR (hminus i (by omega)))
    have h3 : Relation.ReflTransGen R (pp 0) (qm (i + 1)) :=
      h1.trans (fg_rtg_symm hR (harcB (i + 1) hi))
    have h4 : Relation.ReflTransGen R (pp 0) (qp (i + 1)) :=
      h2.trans (fg_rtg_symm hR (harcA (i + 1) hi))
    exact ⟨h1, h4, h2, h3⟩

 
theorem fg_walk {α : Type*} {R : α → α → Prop} (f : ℕ → α) (Node : ℕ → Prop) {b : ℕ}
    (hstep : ∀ s, Node s → s < b →
      ∃ s', s < s' ∧ s' ≤ b ∧ Node s' ∧ Relation.ReflTransGen R (f s) (f s')) :
    ∀ s, Node s → s ≤ b → Relation.ReflTransGen R (f s) (f b) := by
  have key : ∀ n, ∀ s, b - s ≤ n → Node s → s ≤ b → Relation.ReflTransGen R (f s) (f b) := by
    intro n
    induction n with
    | zero =>
      intro s hn _ hsb
      obtain rfl : s = b := by omega
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro s hn hs hsb
      rcases Nat.lt_or_ge s b with hlt | hge
      · obtain ⟨s', hss', hs'b, hN, hR⟩ := hstep s hs hlt
        exact hR.trans (ih s' (by omega) hN hs'b)
      · obtain rfl : s = b := by omega
        exact Relation.ReflTransGen.refl
  intro s hs hsb
  exact key _ s le_rfl hs hsb

 

theorem fg_isHamiltonian_of_rows (G : SimpleGraph V) (hV : 2 < Fintype.card V)
    {ι : Type*} (pc : ι → List V) (st en : ι → V)
    (hpc : ∀ c, (pc c).IsChain G.Adj ∧ (pc c).Nodup ∧ (pc c).head? = some (st c) ∧
      (pc c).getLast? = some (en c) ∧ st c ≠ en c)
    (hinner : ∀ c c' v, c' ≠ c → v ∈ pc c → v ∈ pc c' → v = st c ∨ v = en c)
    (hend : ∀ c v, (v = st c ∨ v = en c) → ∃ c', c' ≠ c ∧ (v = st c' ∨ v = en c') ∧
      ∀ c'', (v = st c'' ∨ v = en c'') → c'' = c ∨ c'' = c')
    {m : ℕ} (pp qp pm qm : ℕ → V)
    (harcA : ∀ i ≤ m, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (qp i) (pm i))
    (harcB : ∀ i ≤ m, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (qm i) (pp i))
    (hplus : ∀ i < m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pp (i + 1)) (qp i))
    (hminus : ∀ i < m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pm (i + 1)) (qm i))
    (hzero : Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pm 0) (qm 0))
    (hall : ∀ v, ∃ i ≤ m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (pp i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (qp i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (pm i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (qm i)) :
    G.IsHamiltonian := by
  have hsymm : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → ∃ c, b ∈ pc c ∧ a ∈ pc c :=
    fun a b ⟨c, ha, hb⟩ => ⟨c, hb, ha⟩
  have hch := fg_chain (R := fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) hsymm pp qp pm qm harcA harcB
    hplus hminus hzero
  refine fg_isHamiltonian_of_pieces G hV pc st en hpc hinner hend (pp 0) fun v => ?_
  obtain ⟨i, hi, h | h | h | h⟩ := hall v
  · exact (hch i hi).1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.2.1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.2.2.trans (fg_rtg_symm hsymm h)

end GNW
end Source_TorusFiveGlue

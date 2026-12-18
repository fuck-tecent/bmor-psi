import Mathlib

/-- Cycle lengths, expressed via based closed walks. -/
def SimpleGraph.cycleLengths {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {m | ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = m}

/- Adapted from Open Math Agents #9511, MrSeizy and contributors, Apache 2.0. -/

/-!
# Reduction of Dean's conjecture to rooted admissible paths and weak graphs

The separator argument adapts Section 4.1 of Luo, Ma and Zhao, arXiv:2601.13552.
The modulus-three proof is from Pedro Bessa and the authors of open-math-agents PR #4983
(dc5b1aec), following Chen and Saito. The modulus-four proof is from Michael Bisbjerg
and the authors of open-math-agents PR #4281 (819265c6).

The two-path Menger theorem and walk splitting lemmas are from Volkopat's Babai proof,
open-math-agents PR #4047 (6386e400). The odd-cycle extraction is from the formalization
of Li's obligatory triple systems classification by Chad Mazzola and the authors of
open-math-agents PR #6715 (428b4626).
-/


/-
# Cycles of length divisible by 3 in graphs of minimum degree at least 3

We prove the `k = 3` case of Dean's conjecture (Chen and Saito, 1994): every finite simple graph
`G` with `3 ≤ G.minDegree` contains a cycle whose length is divisible by `3`.

## Proof outline
1. **Two-terminal modulo-3 paths (`two_paths_mod3_z`)**: If `4 ≤ Fintype.card W`, `x ≠ y`,
   `addEdge G x y` is `2`-connected, and every vertex `v ∉ {x, y, z}` has `3 ≤ G.degree v`,
   then `G` contains two simple `(x, y)`-paths whose lengths are incongruent modulo `3`.
2. **Chen-Saito one-deficient theorem (`one_deficient`)**: Every connected graph `G` on at least
   `3` vertices with at most one vertex `r` of degree `< 3` contains a cycle of length `0 mod 3`.
   A minimal counterexample is `2`-connected, has no essential `2`-vertex cut (by `two_paths_mod3_z`),
   contains no `3`-cycle or `4`-cycle (by maximal `K_{2, t}` contraction and `two_paths_mod3_z`),
   and therefore contains a non-separating induced cycle `C` in `G - r` of length `m ≥ 5` (`3 ∤ m`).
   Taking a spanning tree `T` of `G - C`, the `4`-point tree condition (for `m ≡ 1 mod 3`) and
   tree Helly property on five diagonal paths (for `m ≡ 2 mod 3`) force a `0 mod 3` cycle.
3. **Main theorem (`prove_dean_three`)**: Restricting `G` (`3 ≤ G.minDegree`) to a connected
   component preserves `∀ v, 3 ≤ degree v` and `4 ≤ card`, yielding a `0 mod 3` cycle.
-/

namespace DeanThreeProof

open SimpleGraph

/- ### Section 1: Graph operations, walk lifting, and cycle helpers -/

def HasMod3Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ 3 ∣ w.length

lemma hasMod3Cycle_iff_cycleLengths {V : Type*} (G : SimpleGraph V) :
    (∃ m ∈ G.cycleLengths, 3 ∣ m) ↔ HasMod3Cycle G := by
  constructor
  · rintro ⟨m, ⟨v, w, hw, rfl⟩, hm⟩
    exact ⟨v, w, hw, hm⟩
  · rintro ⟨v, w, hw, hm⟩
    exact ⟨w.length, ⟨v, w, hw, rfl⟩, hm⟩

lemma HasMod3Cycle.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) (h : HasMod3Cycle G) :
    HasMod3Cycle H := by
  rcases h with ⟨v, w, hw, hm⟩
  refine ⟨v, w.mapLe hle, ?_, by simpa using hm⟩
  exact Walk.IsCycle.map Function.injective_id hw

lemma HasMod3Cycle.of_embedding {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (f : G ↪g H) (h : HasMod3Cycle G) : HasMod3Cycle H := by
  rcases h with ⟨v, w, hw, hm⟩
  refine ⟨f v, w.map f.toHom, hw.map f.injective, by simpa using hm⟩

def addEdge {W : Type*} (G : SimpleGraph W) (x y : W) : SimpleGraph W where
  Adj a b := G.Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun a h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    · exact G.ne_of_adj h rfl
    · exact hne h2
    · exact hne h2.symm⟩

instance instDecidableRelAddEdge {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (x y : W) : DecidableRel (addEdge G x y).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a b ∨ _))

lemma le_addEdge {W : Type*} (G : SimpleGraph W) (x y : W) : G ≤ addEdge G x y :=
  fun _ _ h ↦ Or.inl h

lemma addEdge_adj_self {W : Type*} (G : SimpleGraph W) {x y : W} (hxy : x ≠ y) :
    (addEdge G x y).Adj x y :=
  Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩

def delEdge {W : Type*} (G : SimpleGraph W) (x y : W) : SimpleGraph W where
  Adj a b := G.Adj a b ∧ ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun a h ↦ G.ne_of_adj h.1 rfl⟩

instance instDecidableRelDelEdge {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (x y : W) : DecidableRel (delEdge G x y).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a b ∧ _))

lemma delEdge_le {W : Type*} (G : SimpleGraph W) (x y : W) : delEdge G x y ≤ G :=
  fun _ _ h ↦ h.1

lemma addEdge_delEdge_eq {W : Type*} (G : SimpleGraph W) {x y : W} (hxy : x ≠ y) :
    addEdge (delEdge G x y) x y = addEdge G x y := by
  ext a b
  simp only [addEdge, delEdge]
  by_cases h : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  · simp [h, hxy]
  · simp [h]

lemma degree_delEdge_eq {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {x y v : W} (hvx : v ≠ x) (hvy : v ≠ y) :
    (delEdge G x y).degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  change (G.Adj v w ∧ ¬((v = x ∧ w = y) ∨ (v = y ∧ w = x))) ↔ G.Adj v w
  tauto

lemma edgeFinset_delEdge_lt {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {x y : W} (hadj : G.Adj x y) :
    (delEdge G x y).edgeFinset.card < G.edgeFinset.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s(x, y), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      exact hadj
    · rw [SimpleGraph.mem_edgeFinset]
      change ¬(G.Adj x y ∧ ¬((x = x ∧ y = y) ∨ (x = y ∧ y = x)))
      tauto
  · intro e he
    rcases Sym2.mk_surjective e with ⟨a, b, rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact he.1

def IsTwoConn {W : Type*} (G : SimpleGraph W) : Prop :=
  G.Connected ∧ ∀ c : W, (G.induce {v : W | v ≠ c}).Connected

lemma IsTwoConn.mono {W : Type*} {G H : SimpleGraph W} (hle : G ≤ H) (h : IsTwoConn G) :
    IsTwoConn H := by
  refine ⟨h.1.mono hle, fun c ↦ ?_⟩
  exact (h.2 c).mono (fun a b hab ↦ hle hab)

lemma support_eq_cons_tail {W : Type*} {G : SimpleGraph W} {u v : W} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

lemma one_le_length_of_ne {W : Type*} {G : SimpleGraph W} {u v : W} (huv : u ≠ v)
    (p : G.Walk u v) : 1 ≤ p.length := by
  cases p with
  | nil => exact (huv rfl).elim
  | cons _ _ => simp

lemma induce_adj_val {W : Type*} {G : SimpleGraph W} {U : Set W}
    {u v : {w : W // w ∈ U}} (h : (G.induce U).Adj u v) : G.Adj u.1 v.1 := h

def liftWalk {W : Type*} {G : SimpleGraph W} {U : Set W} :
    ∀ {a b : {v : W // v ∈ U}}, (G.induce U).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons hadj rest => .cons (induce_adj_val hadj) (liftWalk rest)

@[simp]
lemma length_liftWalk {W : Type*} {G : SimpleGraph W} {U : Set W} {a b : {v : W // v ∈ U}}
    (p : (G.induce U).Walk a b) : (liftWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [liftWalk]
    rw [Walk.length_cons, Walk.length_cons, ih]

lemma support_liftWalk_subset {W : Type*} {G : SimpleGraph W} {U : Set W}
    {a b : {v : W // v ∈ U}} (p : (G.induce U).Walk a b) :
    ∀ w ∈ (liftWalk p).support, w ∈ U := by
  induction p with
  | @nil u =>
    intro w hw
    dsimp only [liftWalk] at hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact u.2
  | @cons u _ _ _ rest ih =>
    intro w hw
    dsimp only [liftWalk] at hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact u.2
    · exact ih w hw

lemma support_liftWalk_mem {W : Type*} {G : SimpleGraph W} {U : Set W}
    {a b : {v : W // v ∈ U}} (p : (G.induce U).Walk a b) :
    ∀ w ∈ (liftWalk p).support, ∃ hw : w ∈ U, (⟨w, hw⟩ : {v : W // v ∈ U}) ∈ p.support := by
  induction p with
  | @nil u =>
    intro w hw
    dsimp only [liftWalk] at hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨u.2, Walk.start_mem_support _⟩
  | @cons u _ _ _ rest ih =>
    intro w hw
    dsimp only [liftWalk] at hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨u.2, Walk.start_mem_support _⟩
    · obtain ⟨hwU, hwm⟩ := ih w hw
      exact ⟨hwU, List.mem_cons_of_mem _ hwm⟩

lemma isPath_liftWalk {W : Type*} {G : SimpleGraph W} {U : Set W} {a b : {v : W // v ∈ U}}
    {p : (G.induce U).Walk a b} (hp : p.IsPath) : (liftWalk p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons u _ _ hadj rest ih =>
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    apply Walk.IsPath.cons (ih hp.of_cons)
    intro hum
    obtain ⟨huU, hm⟩ := support_liftWalk_mem rest u.1 hum
    have heq : (⟨u.1, huU⟩ : {v : W // v ∈ U}) = u := Subtype.ext rfl
    exact hnd.1 (heq ▸ hm)

def pushWalk {W : Type*} {G : SimpleGraph W} {U : Set W} :
    ∀ {a b : W} (ha : a ∈ U) (hb : b ∈ U) (p : G.Walk a b),
      (∀ w ∈ p.support, w ∈ U) → (G.induce U).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil, _ => .nil
  | _, _, ha, hb, .cons (v := c) hadj rest, hmem =>
    let hc : c ∈ U := hmem c (by simp)
    let hadj' : (G.induce U).Adj ⟨_, ha⟩ ⟨c, hc⟩ := hadj
    .cons hadj' (pushWalk hc hb rest (fun w hw ↦ hmem w (by simp [hw])))

@[simp]
lemma liftWalk_pushWalk {W : Type*} {G : SimpleGraph W} {U : Set W} {a b : W}
    (ha : a ∈ U) (hb : b ∈ U) (p : G.Walk a b) (hp : ∀ w ∈ p.support, w ∈ U) :
    liftWalk (pushWalk ha hb p hp) = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [pushWalk, liftWalk]
    congr 1
    exact ih _ _ _

@[simp]
lemma length_pushWalk {W : Type*} {G : SimpleGraph W} {U : Set W} {a b : W}
    (ha : a ∈ U) (hb : b ∈ U) (p : G.Walk a b) (hp : ∀ w ∈ p.support, w ∈ U) :
    (pushWalk ha hb p hp).length = p.length := by
  rw [← length_liftWalk (pushWalk ha hb p hp), liftWalk_pushWalk]

lemma reachable_induce_iff {W : Type*} {G : SimpleGraph W} {U : Set W} {a b : W}
    (ha : a ∈ U) (hb : b ∈ U) :
    (G.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ↔
      ∃ p : G.Walk a b, ∀ w ∈ p.support, w ∈ U := by
  constructor
  · rintro ⟨p⟩
    exact ⟨liftWalk p, support_liftWalk_subset p⟩
  · rintro ⟨p, hp⟩
    exact ⟨pushWalk ha hb p hp⟩

lemma connected_induce_of_base {W : Type*} {G : SimpleGraph W} {U : Set W} (b : W) (hb : b ∈ U)
    (hreach : ∀ a (ha : a ∈ U), (G.induce U).Reachable ⟨b, hb⟩ ⟨a, ha⟩) :
    (G.induce U).Connected :=
  @Connected.mk _ (G.induce U)
    (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hreach x hx).symm.trans (hreach y hy)) ⟨⟨b, hb⟩⟩

lemma IsTwoConn.two_le_degree {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card W) (h2 : IsTwoConn G) (v : W) :
    2 ≤ G.degree v := by
  by_contra hlt
  have hle1 : (G.neighborFinset v).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree]
    omega
  rcases Nat.eq_zero_or_pos (G.neighborFinset v).card with h0 | hpos
  · have hex : ∃ w : W, w ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : Fintype.card W ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b ↦ by rw [hall a, hall b])
      omega
    rcases hex with ⟨w, hwv⟩
    obtain ⟨p⟩ := h2.1 v w
    cases p with
    | nil => exact hwv rfl
    | cons hadj _ =>
      have hm : _ ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj
      rw [Finset.card_eq_zero.mp h0] at hm
      simp at hm
  · have hc1 : (G.neighborFinset v).card = 1 := by omega
    rcases Finset.card_eq_one.mp hc1 with ⟨u, hu⟩
    have hex : ∃ w : W, w ≠ v ∧ w ≠ u := by
      have hsub : ({v, u} : Finset W).card ≤ 2 := Finset.card_le_two
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {v, u}) (t := Finset.univ) (by simp; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw⟩
    rcases hex with ⟨w, hwv, hwu⟩
    have hv_ne_u : v ≠ u := by
      rintro rfl
      have hm : v ∈ G.neighborFinset v := by simp [hu]
      exact G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp hm)
    obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : W | t ≠ u}) hv_ne_u hwu).mp
      ((h2.2 u) ⟨v, hv_ne_u⟩ ⟨w, hwu⟩)
    cases p with
    | nil => exact hwv rfl
    | @cons _ nxt _ hadj _ =>
      have hm : nxt ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj
      rw [hu, Finset.mem_singleton] at hm
      exact hp nxt (by simp) hm

lemma append_isPath {W : Type*} {G : SimpleGraph W} {u v w : W}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ t ∈ p.support, t ∈ q.support → t = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  rw [List.disjoint_left]
  intro t htp htq
  have hnodup_q := hq.support_nodup
  rw [support_eq_cons_tail q, List.nodup_cons] at hnodup_q
  have htv : t = v := hinter t htp (List.mem_of_mem_tail htq)
  exact hnodup_q.1 (htv ▸ htq)

lemma cycle_of_two_paths_mod3 {W : Type*} {G : SimpleGraph W} {u v : W} (huv : u ≠ v)
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ t ∈ p.support, t ∈ q.support → t = u ∨ t = v)
    (hmod : (p.length + q.length) % 3 = 0) :
    HasMod3Cycle G := by
  have hp_pos : 1 ≤ p.length := one_le_length_of_ne huv p
  have hq_pos : 1 ≤ q.length := one_le_length_of_ne huv q
  have hgt1 : 1 < p.length ∨ 1 < q.reverse.length := by
    rw [Walk.length_reverse]
    omega
  have htail_disj : p.support.tail.Disjoint q.reverse.support.tail := by
    rw [List.disjoint_left]
    intro t htp htq
    have hnodup_p := hp.support_nodup
    rw [support_eq_cons_tail p, List.nodup_cons] at hnodup_p
    have hnodup_q := hq.reverse.support_nodup
    rw [support_eq_cons_tail q.reverse, List.nodup_cons] at hnodup_q
    have htu : t ≠ u := fun h ↦ hnodup_p.1 (h ▸ htp)
    have htv : t ≠ v := fun h ↦ hnodup_q.1 (h ▸ htq)
    have htp' : t ∈ p.support := List.mem_of_mem_tail htp
    have htq' : t ∈ q.support := by
      have hm : t ∈ q.reverse.support := List.mem_of_mem_tail htq
      simpa [Walk.support_reverse] using hm
    rcases hdisj t htp' htq' with rfl | rfl
    · exact htu rfl
    · exact htv rfl
  refine ⟨u, p.append q.reverse, hp.isCycle_append hq.reverse htail_disj hgt1, ?_⟩
  rw [Walk.length_append, Walk.length_reverse]
  exact Nat.dvd_of_mod_eq_zero hmod

lemma first_exit {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (Q : Finset W) {q z : W} (hq : q ∈ Q) (hz : z ∉ Q) (p : G.Walk q z) :
    ∃ q' ∈ Q, ∃ w ∉ Q, G.Adj q' w ∧ w ∈ p.support ∧
      ∃ r : G.Walk q q', ∀ t ∈ r.support, t ∈ Q ∧ t ∈ p.support := by
  induction p with
  | nil => exact (hz hq).elim
  | @cons a b c hadj rest ih =>
    by_cases hb : b ∈ Q
    · obtain ⟨q', hq'Q, w, hwQ, hadj', hwp, r, hr⟩ := ih hb hz
      refine ⟨q', hq'Q, w, hwQ, hadj', by simp [hwp], .cons hadj r, ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨hq, by simp⟩
      · exact ⟨(hr t ht).1, by simp [(hr t ht).2]⟩
    · refine ⟨a, hq, b, hb, hadj, by simp, .nil, ?_⟩
      intro t ht
      simp only [Walk.support_nil, List.mem_singleton] at ht
      subst ht
      exact ⟨hq, by simp⟩

lemma last_mem_suffix {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (S : Finset W) {a b : W} (ha : a ∈ S) (p : G.Walk a b) (hp : p.IsPath) :
    ∃ s ∈ S, ∃ q : G.Walk s b, q.IsPath ∧
      (∀ t ∈ q.support, t ∈ p.support) ∧
      (∀ t ∈ q.support.tail, t ∉ S) := by
  induction hlen : p.length using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases p with
    | nil =>
      exact ⟨b, ha, Walk.nil, Walk.IsPath.nil, fun t ht ↦ ht, by simp⟩
    | @cons _ nxt _ hadj rest =>
      have hrest_path : rest.IsPath := hp.of_cons
      by_cases hex : ∃ t ∈ rest.support, t ∈ S
      · rcases hex with ⟨t, ht_supp, htS⟩
        let p' := rest.dropUntil t ht_supp
        have hp'_path : p'.IsPath := hrest_path.dropUntil ht_supp
        have hp'_len : (rest.dropUntil t ht_supp).length < n := by
          have hle : (rest.dropUntil t ht_supp).length ≤ rest.length := by
            have hspec := Walk.take_spec rest ht_supp
            have hlen_eq := congrArg Walk.length hspec
            rw [Walk.length_append] at hlen_eq
            omega
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨s, hsS, q, hq_path, hq_sub, hq_tail⟩ :=
          ih p'.length hp'_len htS p' hp'_path rfl
        refine ⟨s, hsS, q, hq_path, fun u hu ↦ ?_, hq_tail⟩
        have hu_rest : u ∈ rest.support :=
          Walk.support_dropUntil_subset_support rest ht_supp (hq_sub u hu)
        simp [hu_rest]
      · push Not at hex
        refine ⟨a, ha, .cons hadj rest, hp, fun u hu ↦ hu, ?_⟩
        intro u hu
        simp only [Walk.support_cons, List.tail_cons] at hu
        exact hex u hu

/- Connected component of `s` inside `U : Finset W`. -/
noncomputable def compIn {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (U : Finset W) (s : W) : Finset W := by
  classical
  exact U.filter (fun v ↦ ∃ p : G.Walk s v, ∀ w ∈ p.support, w ∈ U)

lemma mem_compIn_iff {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s v : W} :
    v ∈ compIn G U s ↔ v ∈ U ∧ ∃ p : G.Walk s v, ∀ w ∈ p.support, w ∈ U := by
  classical
  simp [compIn]

lemma self_mem_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} (hs : s ∈ U) : s ∈ compIn G U s := by
  rw [mem_compIn_iff]
  exact ⟨hs, .nil, by simp [hs]⟩

lemma compIn_subset {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} : compIn G U s ⊆ U := by
  intro v hv
  exact (mem_compIn_iff.mp hv).1

lemma compIn_no_edge_out {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s a b : W} (ha : a ∈ compIn G U s) (hbU : b ∈ U) (hbC : b ∉ compIn G U s) :
    ¬ G.Adj a b := by
  intro hadj
  rcases mem_compIn_iff.mp ha with ⟨_, p, hp⟩
  apply hbC
  rw [mem_compIn_iff]
  refine ⟨hbU, p.append (.cons hadj .nil), ?_⟩
  intro w hw
  rw [Walk.support_append] at hw
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
    List.mem_singleton] at hw
  rcases hw with hw | rfl
  · exact hp w hw
  · exact hbU

lemma walk_in_U_stays_in_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s a b : W} (ha : a ∈ compIn G U s) (p : G.Walk a b)
    (hpU : ∀ w ∈ p.support, w ∈ U) :
    ∀ w ∈ p.support, w ∈ compIn G U s := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]
  | @cons x y z hadj rest ih =>
    have hyU : y ∈ U := hpU y (by simp)
    have hyC : y ∈ compIn G U s := by
      by_contra hyC
      exact compIn_no_edge_out ha hyU hyC hadj
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ha
    · exact ih hyC (fun t ht ↦ hpU t (by simp [ht])) w hw

lemma connected_induce_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} (hs : s ∈ U) :
    (G.induce (compIn G U s : Set W)).Connected := by
  apply connected_induce_of_base s (self_mem_compIn hs)
  intro a ha
  rcases mem_compIn_iff.mp ha with ⟨_, p, hp⟩
  rw [reachable_induce_iff]
  exact ⟨p, walk_in_U_stays_in_compIn (self_mem_compIn hs) p hp⟩

lemma not_connected_induce_exists_disjoint_compIn {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {U : Finset W} (hU : U.Nonempty)
    (hnc : ¬ (G.induce (U : Set W)).Connected) :
    ∃ u ∈ U, ∃ v ∈ U, Disjoint (compIn G U u) (compIn G U v) := by
  rcases hU with ⟨u, hu⟩
  by_contra hall
  push Not at hall
  apply hnc
  apply connected_induce_of_base u hu
  intro v hv
  obtain ⟨w, hw⟩ := Finset.not_disjoint_iff.mp (hall u hu v hv)
  rcases mem_compIn_iff.mp hw.1 with ⟨_, p1, hp1⟩
  rcases mem_compIn_iff.mp hw.2 with ⟨_, p2, hp2⟩
  rw [reachable_induce_iff]
  refine ⟨p1.append p2.reverse, ?_⟩
  intro t ht
  rw [Walk.support_append] at ht
  rcases List.mem_append.mp ht with ht1 | ht2
  · exact hp1 t ht1
  · have ht2' : t ∈ p2.reverse.support := List.mem_of_mem_tail ht2
    rw [Walk.support_reverse, List.mem_reverse] at ht2'
    exact hp2 t ht2'

lemma degree_induce_compIn_union {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {U X : Finset W} {s a : W} (ha : a ∈ compIn G U s)
    (hX : Finset.univ \ U ⊆ X) :
    (G.induce (((compIn G U s ∪ X) : Finset W) : Set W)).degree
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left X ha)⟩ = G.degree a := by
  classical
  set S := compIn G U s ∪ X
  have haS : a ∈ (S : Set W) := Finset.mem_coe.mpr (Finset.mem_union_left X ha)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun (w : {v : W // v ∈ (S : Set W)}) _ ↦ w.1)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hw
  · intro w1 _ w2 _ heq
    exact Subtype.ext heq
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwS : w ∈ S := by
      by_cases hwU : w ∈ U
      · apply Finset.mem_union_left
        by_contra hwC
        exact compIn_no_edge_out ha hwU hwC hw
      · exact Finset.mem_union_right _ (hX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩))
    exact ⟨⟨w, Finset.mem_coe.mpr hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩

/- Contraction of an outside set `X` to `none` on `Option {v // v ∈ A}`. -/
def contractOne {W : Type*} (G : SimpleGraph W) (A X : Finset W) :
    SimpleGraph (Option {v : W // v ∈ A}) where
  Adj o1 o2 :=
    match o1, o2 with
    | none, none => False
    | none, some a => ∃ u ∈ X, G.Adj u a.1
    | some a, none => ∃ u ∈ X, G.Adj u a.1
    | some a, some b => G.Adj a.1 b.1
  symm := ⟨fun o1 o2 h ↦ by
    cases o1 <;> cases o2
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun o h ↦ by
    cases o
    · exact h
    · exact G.ne_of_adj h rfl⟩

noncomputable instance instDecidableRelContractOne {W : Type*} (G : SimpleGraph W)
    (A X : Finset W) : DecidableRel (contractOne G A X).Adj := by
  classical
  infer_instance

lemma isTwoConn_contractOne {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (h2G : IsTwoConn G) {U X : Finset W} {s z_out : W} (hs : s ∈ U)
    (hA_card : 2 ≤ (compIn G U s).card)
    (hz_out : z_out ∉ compIn G U s)
    (hbdy : ∀ a ∈ compIn G U s, ∀ w ∉ compIn G U s, G.Adj a w → w ∈ X) :
    IsTwoConn (contractOne G (compIn G U s) X) := by
  set A := compIn G U s
  set H := contractOne G A X
  have hreach_none : ∀ (c : Option {v : W // v ∈ A}) (hc_none : c ≠ none)
      (a : W) (ha : a ∈ A) (hac : some ⟨a, ha⟩ ≠ c),
        (H.induce {t | t ≠ c}).Reachable ⟨none, Ne.symm hc_none⟩ ⟨some ⟨a, ha⟩, hac⟩ := by
    intro c hc_none a ha hac
    have hwalk : ∃ p : G.Walk a z_out, ∀ x : {v : W // v ∈ A}, c = some x → x.1 ∉ p.support := by
      cases c with
      | none => exact (hc_none rfl).elim
      | some x =>
        have hax : a ≠ x.1 := fun heq ↦ hac (congrArg some (Subtype.ext heq))
        have hzx : z_out ≠ x.1 := fun h ↦ hz_out (h ▸ x.2)
        obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {v : W | v ≠ x.1}) hax hzx).mp
          ((h2G.2 x.1) ⟨a, hax⟩ ⟨z_out, hzx⟩)
        refine ⟨p, fun x' hx' hmem ↦ ?_⟩
        cases hx'
        exact hp x.1 hmem rfl
    rcases hwalk with ⟨p, hp⟩
    obtain ⟨q', hq'A, w, hwA, hadj_qw, _, r, hr⟩ := first_exit A ha hz_out p
    have hwX : w ∈ X := hbdy q' hq'A w hwA hadj_qw
    have hq'_ne_c : (some ⟨q', hq'A⟩ : Option {v : W // v ∈ A}) ≠ c := by
      intro heq
      exact hp ⟨q', hq'A⟩ heq.symm (hr q' (Walk.end_mem_support r)).2
    have hadj_H : (H.induce {t | t ≠ c}).Adj ⟨none, Ne.symm hc_none⟩ ⟨some ⟨q', hq'A⟩, hq'_ne_c⟩ :=
      ⟨w, hwX, hadj_qw.symm⟩
    suffices hsub : (H.induce {t | t ≠ c}).Reachable ⟨some ⟨a, ha⟩, hac⟩ ⟨some ⟨q', hq'A⟩, hq'_ne_c⟩ by
      exact hadj_H.reachable.trans hsub.symm
    have liftToH : ∀ {u v : W} (hu : u ∈ A) (hv : v ∈ A)
        (huc : (some ⟨u, hu⟩ : Option {v : W // v ∈ A}) ≠ c) (hvc : (some ⟨v, hv⟩ : Option {v : W // v ∈ A}) ≠ c)
        (wlk : G.Walk u v),
        (∀ t ∈ wlk.support, ∃ ht : t ∈ A, (some ⟨t, ht⟩ : Option {v : W // v ∈ A}) ≠ c) →
        (H.induce {t | t ≠ c}).Reachable ⟨some ⟨u, hu⟩, huc⟩ ⟨some ⟨v, hv⟩, hvc⟩ := by
      intro u v hu hv huc hvc wlk
      induction wlk with
      | nil => intro _; exact Reachable.refl _
      | @cons x y z hadj_xy tl ihtl =>
        intro hmem
        obtain ⟨hyA, hyc⟩ := hmem y (by simp)
        have hadj_step : (H.induce {t | t ≠ c}).Adj ⟨some ⟨x, hu⟩, huc⟩ ⟨some ⟨y, hyA⟩, hyc⟩ :=
          hadj_xy
        exact hadj_step.reachable.trans (ihtl hyA hv hyc hvc (fun t ht ↦ hmem t (by simp [ht])))
    exact liftToH ha hq'A hac hq'_ne_c r (fun t ht ↦ ⟨(hr t ht).1, fun heq ↦
      hp ⟨t, (hr t ht).1⟩ heq.symm (hr t ht).2⟩)
  refine ⟨?_, fun c ↦ ?_⟩
  · obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb, hab⟩ : ∃ b ∈ A, b ≠ a := by
      obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne hA_card a
      exact ⟨b, hb, hab⟩
    have hc_b : (some ⟨b, hb⟩ : Option {v : W // v ∈ A}) ≠ none := Option.some_ne_none _
    have hconn_sub : (H.induce {t | t ≠ some ⟨b, hb⟩}).Connected := by
      apply connected_induce_of_base none (Ne.symm hc_b)
      intro o ho
      cases o with
      | none => exact Reachable.refl _
      | some x => exact hreach_none (some ⟨b, hb⟩) hc_b x.1 x.2 ho
    have hreach_all : ∀ o : Option {v : W // v ∈ A}, H.Reachable none o := by
      intro o
      by_cases hob : o = some ⟨b, hb⟩
      · subst hob
        have ha_ne_b : (some ⟨a, ha⟩ : Option {v : W // v ∈ A}) ≠ some ⟨b, hb⟩ :=
          fun heq ↦ hab (Subtype.mk.inj (Option.some.inj heq)).symm
        have hc_a : (some ⟨a, ha⟩ : Option {v : W // v ∈ A}) ≠ none := Option.some_ne_none _
        obtain ⟨p⟩ := hreach_none (some ⟨a, ha⟩) hc_a b hb ha_ne_b.symm
        exact ⟨liftWalk p⟩
      · obtain ⟨p⟩ := hconn_sub ⟨none, Ne.symm hc_b⟩ ⟨o, hob⟩
        exact ⟨liftWalk p⟩
    exact @Connected.mk _ H (fun o1 o2 ↦ (hreach_all o1).symm.trans (hreach_all o2)) ⟨none⟩
  · cases c with
    | none =>
      have hA_conn := connected_induce_compIn (G := G) hs
      obtain ⟨a0, ha0⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      set Sno : Set (Option {v : W // v ∈ A}) := {t | t ≠ none}
      refine @Connected.mk _ _ (fun ⟨o1, ho1⟩ ⟨o2, ho2⟩ ↦ ?_)
        ⟨⟨some ⟨a0, ha0⟩, Option.some_ne_none _⟩⟩
      cases o1 with
      | none => exact (ho1 rfl).elim
      | some x1 =>
        cases o2 with
        | none => exact (ho2 rfl).elim
        | some x2 =>
          obtain ⟨p⟩ := hA_conn.preconnected ⟨x1.1, x1.2⟩ ⟨x2.1, x2.2⟩
          let mapSome : ∀ {u v : {w : W // w ∈ (A : Set W)}} (wlk : (G.induce (A : Set W)).Walk u v),
              (H.induce Sno).Walk
                ⟨some ⟨u.1, Finset.mem_coe.mp u.2⟩, Option.some_ne_none _⟩
                ⟨some ⟨v.1, Finset.mem_coe.mp v.2⟩, Option.some_ne_none _⟩ := by
            intro u v wlk
            induction wlk with
            | nil => exact .nil
            | @cons u1 u2 _ hadj tl ihtl =>
              have hadj_H : (H.induce Sno).Adj
                  ⟨some ⟨u1.1, Finset.mem_coe.mp u1.2⟩, Option.some_ne_none _⟩
                  ⟨some ⟨u2.1, Finset.mem_coe.mp u2.2⟩, Option.some_ne_none _⟩ :=
                induce_adj_val hadj
              exact .cons hadj_H ihtl
          exact ⟨mapSome p⟩
    | some x =>
      apply connected_induce_of_base none (Option.some_ne_none x).symm
      intro o ho
      cases o with
      | none => exact Reachable.refl _
      | some y => exact hreach_none (some x) (Option.some_ne_none x) y.1 y.2 ho

lemma degree_le_contractOne {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {A X : Finset W} (a : {v : W // v ∈ A})
    (hbdy : ∀ w ∉ A, G.Adj a.1 w → w ∈ X)
    (hX1 : (G.neighborFinset a.1 ∩ X).card ≤ 1) :
    G.degree a.1 ≤ (contractOne G A X).degree (some a) := by
  classical
  set H := contractOne G A X
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let f : W → Option {v : W // v ∈ A} := fun w ↦
    if hw : w ∈ A then some ⟨w, hw⟩ else none
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    dsimp only [f]
    split_ifs with hwA
    · exact hw
    · exact ⟨w, hbdy w hwA hw, hw.symm⟩
  · intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw1 hw2
    dsimp only [f] at heq
    by_cases h1 : w1 ∈ A <;> by_cases h2 : w2 ∈ A
    · simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at heq
      exact heq
    · simp [h1, h2] at heq
    · simp [h1, h2] at heq
    · have hm1 : w1 ∈ G.neighborFinset a.1 ∩ X :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw1, hbdy w1 h1 hw1⟩
      have hm2 : w2 ∈ G.neighborFinset a.1 ∩ X :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw2, hbdy w2 h2 hw2⟩
      exact Finset.card_le_one.mp hX1 w1 hm1 w2 hm2

lemma lift_some_walk_contractOne {W : Type*} {G : SimpleGraph W} {A X : Finset W}
    {b c : {v : W // v ∈ A}} (wlk : (contractOne G A X).Walk (some b) (some c))
    (hno : none ∉ wlk.support) (hpath : wlk.IsPath) :
    ∃ r : G.Walk b.1 c.1, r.IsPath ∧ r.length = wlk.length ∧
      ∀ t ∈ r.support, ∃ ht : t ∈ A, (some ⟨t, ht⟩ : Option {v : W // v ∈ A}) ∈ wlk.support := by
  suffices hgen : ∀ {o1 o2 : Option {v : W // v ∈ A}} (w : (contractOne G A X).Walk o1 o2),
      none ∉ w.support → w.IsPath → ∀ (b c : {v : W // v ∈ A}), o1 = some b → o2 = some c →
      ∃ r : G.Walk b.1 c.1, r.IsPath ∧ r.length = w.length ∧
        ∀ t ∈ r.support, ∃ ht : t ∈ A, (some ⟨t, ht⟩ : Option {v : W // v ∈ A}) ∈ w.support from
    hgen wlk hno hpath b c rfl rfl
  intro o1 o2 w
  induction w with
  | nil =>
    intro _ _ b c ho1 ho2
    have hbc : b = c := Option.some.inj (ho1.symm.trans ho2)
    subst hbc; subst ho1
    refine ⟨.nil, Walk.IsPath.nil, rfl, fun t ht ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at ht
    subst ht
    exact ⟨b.2, Walk.start_mem_support _⟩
  | @cons u1 u2 u3 hadj_step tl ihtl =>
    intro hno_w hpath_w b c ho1 ho2
    subst ho1
    cases u2 with
    | none => exact (hno_w (by simp)).elim
    | some b' =>
      have hno_tl : none ∉ tl.support := fun hm ↦ hno_w (by simp [hm])
      have hnd := hpath_w.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      obtain ⟨r, hr_path, hr_len, hr_supp⟩ := ihtl hno_tl hpath_w.of_cons b' c rfl ho2
      have hb_not_r : b.1 ∉ r.support := by
        intro hbr
        obtain ⟨hbA, hbm⟩ := hr_supp b.1 hbr
        have heq : (⟨b.1, hbA⟩ : {v : W // v ∈ A}) = b := Subtype.ext rfl
        exact hnd.1 (heq ▸ hbm)
      let hadj_G : G.Adj b.1 b'.1 := hadj_step
      refine ⟨.cons hadj_G r, Walk.IsPath.cons hr_path hb_not_r, ?_, fun t ht ↦ ?_⟩
      · rw [Walk.length_cons, Walk.length_cons, hr_len]
      · simp only [Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact ⟨b.2, Walk.start_mem_support _⟩
        · obtain ⟨htA, htm⟩ := hr_supp t ht
          exact ⟨htA, List.mem_cons_of_mem _ htm⟩

lemma lift_walk_contractOne {W : Type*} {G : SimpleGraph W} {A X : Finset W}
    (hdisj : Disjoint A X) {y : {v : W // v ∈ A}}
    (p : (contractOne G A X).Walk none (some y)) (hp : p.IsPath) :
    ∃ u ∈ X, ∃ q : G.Walk u y.1, q.IsPath ∧ q.length = p.length ∧
      ∀ t ∈ q.support.tail, t ∈ A := by
  cases p with
  | @cons _ mid _ hadj rest =>
    cases mid with
    | none => exact hadj.elim
    | some a =>
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      have hp_tl : rest.IsPath := hp.of_cons
      clear hp
      rw [Walk.length_cons]
      rcases hadj with ⟨u, huX, hadj_ua⟩
      obtain ⟨r, hr_path, hr_len, hr_supp⟩ := lift_some_walk_contractOne rest hnd.1 hp_tl
      have hu_not_r : u ∉ r.support := by
        intro hur
        obtain ⟨huA, _⟩ := hr_supp u hur
        exact Finset.disjoint_left.mp hdisj huA huX
      refine ⟨u, huX, .cons hadj_ua r, Walk.IsPath.cons hr_path hu_not_r, by rw [Walk.length_cons, hr_len], ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.tail_cons] at ht
      exact (hr_supp t ht).1

/- Contraction of two disjoint outside sets `X0, X1` onto `{v // v ∈ Q} ⊕ Fin 2`. -/
def contractTwo {W : Type*} (G : SimpleGraph W) (Q X0 X1 : Finset W) :
    SimpleGraph ({v : W // v ∈ Q} ⊕ Fin 2) where
  Adj s1 s2 :=
    match s1, s2 with
    | .inl a, .inl b => G.Adj a.1 b.1
    | .inl a, .inr i => if i = 0 then ∃ u ∈ X0, G.Adj a.1 u else ∃ u ∈ X1, G.Adj a.1 u
    | .inr i, .inl a => if i = 0 then ∃ u ∈ X0, G.Adj a.1 u else ∃ u ∈ X1, G.Adj a.1 u
    | .inr _, .inr _ => False
  symm := ⟨fun s1 s2 h ↦ by
    cases s1 <;> cases s2
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun s h ↦ by
    cases s
    · exact G.ne_of_adj h rfl
    · exact h⟩

noncomputable instance instDecidableRelContractTwo {W : Type*} (G : SimpleGraph W)
    (Q X0 X1 : Finset W) : DecidableRel (contractTwo G Q X0 X1).Adj := by
  classical
  infer_instance

lemma isTwoConn_addEdge_contractTwo {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (h2G : IsTwoConn G) {U X0 X1 : Finset W} {s : W} (hs : s ∈ U)
    (hdisj0 : Disjoint (compIn G U s) X0)
    (hbdy : ∀ q ∈ compIn G U s, ∀ w ∉ compIn G U s, G.Adj q w → w ∈ X0 ∪ X1)
    (hex0 : ∃ q0 ∈ compIn G U s, ∃ u0 ∈ X0, G.Adj q0 u0)
    (hex1 : ∃ q1 ∈ compIn G U s, ∃ u1 ∈ X1, G.Adj q1 u1) :
    IsTwoConn (addEdge (contractTwo G (compIn G U s) X0 X1) (.inr 0) (.inr 1)) := by
  set Q := compIn G U s
  set H := contractTwo G Q X0 X1
  set K := addEdge H (.inr 0) (.inr 1)
  have h01_ne : (Sum.inr 0 : {v : W // v ∈ Q} ⊕ Fin 2) ≠ Sum.inr 1 := by intro h; simp at h
  have hadj_01 : K.Adj (.inr 0) (.inr 1) := addEdge_adj_self H h01_ne
  rcases hex0 with ⟨q0, hq0Q, u0, hu0X0, hadj_q0⟩
  rcases hex1 with ⟨q1, hq1Q, u1, hu1X1, hadj_q1⟩
  have hu0_not_Q : u0 ∉ Q := Finset.disjoint_right.mp hdisj0 hu0X0
  set S0 : Set ({v : W // v ∈ Q} ⊕ Fin 2) := {t | t ≠ .inr 0}
  set S1 : Set ({v : W // v ∈ Q} ⊕ Fin 2) := {t | t ≠ .inr 1}
  have hcut_inr0 : (K.induce S0).Connected := by
    have h1_ne : (Sum.inr 1 : {v : W // v ∈ Q} ⊕ Fin 2) ∈ S0 := by intro h; simp at h
    apply connected_induce_of_base (.inr 1) h1_ne
    intro t ht
    cases t with
    | inr j =>
      fin_cases j
      · exact (ht rfl).elim
      · exact Reachable.refl _
    | inl a =>
      have hQ_conn := connected_induce_compIn (G := G) hs
      obtain ⟨p⟩ := hQ_conn.preconnected ⟨q1, hq1Q⟩ ⟨a.1, a.2⟩
      let mapInl : ∀ {x y : {v : W // v ∈ (Q : Set W)}} (wlk : (G.induce (Q : Set W)).Walk x y),
          (K.induce S0).Walk
            ⟨.inl ⟨x.1, Finset.mem_coe.mp x.2⟩, Sum.inl_ne_inr⟩
            ⟨.inl ⟨y.1, Finset.mem_coe.mp y.2⟩, Sum.inl_ne_inr⟩ := by
        intro x y wlk
        induction wlk with
        | nil => exact .nil
        | @cons u1 u2 _ hadj tl ihtl =>
          have hadj_K : (K.induce S0).Adj
              ⟨.inl ⟨u1.1, Finset.mem_coe.mp u1.2⟩, Sum.inl_ne_inr⟩
              ⟨.inl ⟨u2.1, Finset.mem_coe.mp u2.2⟩, Sum.inl_ne_inr⟩ :=
            Or.inl (induce_adj_val hadj)
          exact .cons hadj_K ihtl
      have hadj_1_q1 : (K.induce S0).Adj ⟨.inr 1, h1_ne⟩
          ⟨.inl ⟨q1, hq1Q⟩, Sum.inl_ne_inr⟩ := Or.inl (by simp [H, contractTwo]; exact ⟨u1, hu1X1, hadj_q1⟩)
      exact hadj_1_q1.reachable.trans ⟨mapInl p⟩
  have hcut_inr1 : (K.induce S1).Connected := by
    have h0_mem : (Sum.inr 0 : {v : W // v ∈ Q} ⊕ Fin 2) ∈ S1 := h01_ne
    apply connected_induce_of_base (.inr 0) h0_mem
    intro t ht
    cases t with
    | inr j =>
      fin_cases j
      · exact Reachable.refl _
      · exact (ht rfl).elim
    | inl a =>
      have hQ_conn := connected_induce_compIn (G := G) hs
      obtain ⟨p⟩ := hQ_conn.preconnected ⟨q0, hq0Q⟩ ⟨a.1, a.2⟩
      let mapInl : ∀ {x y : {v : W // v ∈ (Q : Set W)}} (wlk : (G.induce (Q : Set W)).Walk x y),
          (K.induce S1).Walk
            ⟨.inl ⟨x.1, Finset.mem_coe.mp x.2⟩, Sum.inl_ne_inr⟩
            ⟨.inl ⟨y.1, Finset.mem_coe.mp y.2⟩, Sum.inl_ne_inr⟩ := by
        intro x y wlk
        induction wlk with
        | nil => exact .nil
        | @cons u1 u2 _ hadj tl ihtl =>
          have hadj_K : (K.induce S1).Adj
              ⟨.inl ⟨u1.1, Finset.mem_coe.mp u1.2⟩, Sum.inl_ne_inr⟩
              ⟨.inl ⟨u2.1, Finset.mem_coe.mp u2.2⟩, Sum.inl_ne_inr⟩ :=
            Or.inl (induce_adj_val hadj)
          exact .cons hadj_K ihtl
      have hadj_0_q0 : (K.induce S1).Adj ⟨.inr 0, h0_mem⟩
          ⟨.inl ⟨q0, hq0Q⟩, Sum.inl_ne_inr⟩ := Or.inl (by simp [H, contractTwo]; exact ⟨u0, hu0X0, hadj_q0⟩)
      exact hadj_0_q0.reachable.trans ⟨mapInl p⟩
  refine ⟨?_, fun c ↦ ?_⟩
  · have hreach0 : ∀ t : {v : W // v ∈ Q} ⊕ Fin 2, K.Reachable (.inr 0) t := by
      intro t
      by_cases ht1 : t = .inr 1
      · subst ht1
        exact hadj_01.reachable
      · obtain ⟨p⟩ := hcut_inr1 ⟨.inr 0, h01_ne⟩ ⟨t, ht1⟩
        exact ⟨liftWalk p⟩
    exact @Connected.mk _ K (fun t1 t2 ↦ (hreach0 t1).symm.trans (hreach0 t2)) ⟨.inr 0⟩
  · cases c with
    | inr j =>
      fin_cases j
      · exact hcut_inr0
      · exact hcut_inr1
    | inl x =>
      set Sx : Set ({v : W // v ∈ Q} ⊕ Fin 2) := {t | t ≠ .inl x}
      have h0_ne : (Sum.inr 0 : {v : W // v ∈ Q} ⊕ Fin 2) ∈ Sx := Sum.inr_ne_inl
      have h1_ne : (Sum.inr 1 : {v : W // v ∈ Q} ⊕ Fin 2) ∈ Sx := Sum.inr_ne_inl
      have hadj_01_sub : (K.induce Sx).Adj ⟨.inr 0, h0_ne⟩ ⟨.inr 1, h1_ne⟩ := hadj_01
      apply connected_induce_of_base (.inr 0) h0_ne
      intro t ht
      cases t with
      | inr j =>
        fin_cases j
        · exact Reachable.refl _
        · exact hadj_01_sub.reachable
      | inl a =>
        have hax : a.1 ≠ x.1 := fun heq ↦ ht (congrArg Sum.inl (Subtype.ext heq))
        have hu0x : u0 ≠ x.1 := fun h ↦ hu0_not_Q (h ▸ x.2)
        obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {v : W | v ≠ x.1}) hax hu0x).mp
          ((h2G.2 x.1) ⟨a.1, hax⟩ ⟨u0, hu0x⟩)
        obtain ⟨q', hq'Q, w, hwQ, hadj_qw, _, r, hr⟩ := first_exit Q a.2 hu0_not_Q p
        have hq'_ne : (Sum.inl ⟨q', hq'Q⟩ : {v : W // v ∈ Q} ⊕ Fin 2) ∈ Sx := by
          intro heq
          have hqx : q' = x.1 := Subtype.mk.inj (Sum.inl.inj heq)
          exact hp q' (hr q' (Walk.end_mem_support r)).2 hqx
        have liftToK : ∀ {u v : W} (hu : u ∈ Q) (hv : v ∈ Q)
            (hux : (Sum.inl ⟨u, hu⟩ : {v : W // v ∈ Q} ⊕ Fin 2) ∈ Sx)
            (hvx : (Sum.inl ⟨v, hv⟩ : {v : W // v ∈ Q} ⊕ Fin 2) ∈ Sx)
            (wlk : G.Walk u v),
            (∀ z ∈ wlk.support, ∃ hz : z ∈ Q, (Sum.inl ⟨z, hz⟩ : {v : W // v ∈ Q} ⊕ Fin 2) ∈ Sx) →
            (K.induce Sx).Reachable ⟨.inl ⟨u, hu⟩, hux⟩ ⟨.inl ⟨v, hv⟩, hvx⟩ := by
          intro u v hu hv hux hvx wlk
          induction wlk with
          | nil => intro _; exact Reachable.refl _
          | @cons z1 z2 z3 hadj_step tl ihtl =>
            intro hmem
            obtain ⟨hz2Q, hz2x⟩ := hmem z2 (by simp)
            have hadj_K : (K.induce Sx).Adj
                ⟨.inl ⟨z1, hu⟩, hux⟩ ⟨.inl ⟨z2, hz2Q⟩, hz2x⟩ := Or.inl hadj_step
            exact hadj_K.reachable.trans
              (ihtl hz2Q hv hz2x hvx (fun z hz ↦ hmem z (by simp [hz])))
        have hreach_aq' : (K.induce Sx).Reachable ⟨.inl a, ht⟩ ⟨.inl ⟨q', hq'Q⟩, hq'_ne⟩ := by
          refine liftToK a.2 hq'Q ht hq'_ne r (fun z hz ↦ ⟨(hr z hz).1, fun heq ↦ ?_⟩)
          have hzx : z = x.1 := Subtype.mk.inj (Sum.inl.inj heq)
          exact hp z (hr z hz).2 hzx
        rcases Finset.mem_union.mp (hbdy q' hq'Q w hwQ hadj_qw) with hw0 | hw1
        · have hadj_0 : (K.induce Sx).Adj ⟨.inr 0, h0_ne⟩ ⟨.inl ⟨q', hq'Q⟩, hq'_ne⟩ :=
            Or.inl (by simp [H, contractTwo]; exact ⟨w, hw0, hadj_qw⟩)
          exact hadj_0.reachable.trans hreach_aq'.symm
        · have hadj_1 : (K.induce Sx).Adj ⟨.inr 1, h1_ne⟩ ⟨.inl ⟨q', hq'Q⟩, hq'_ne⟩ :=
            Or.inl (by simp [H, contractTwo]; exact ⟨w, hw1, hadj_qw⟩)
          exact hadj_01_sub.reachable.trans (hadj_1.reachable.trans hreach_aq'.symm)

lemma degree_le_contractTwo {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {Q X0 X1 : Finset W} (a : {v : W // v ∈ Q})
    (hbdy : ∀ w ∉ Q, G.Adj a.1 w → w ∈ X0 ∪ X1)
    (hX0 : (G.neighborFinset a.1 ∩ X0).card ≤ 1)
    (hX1 : (G.neighborFinset a.1 ∩ X1).card ≤ 1) :
    G.degree a.1 ≤ (contractTwo G Q X0 X1).degree (.inl a) := by
  classical
  set H := contractTwo G Q X0 X1
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let f : W → {v : W // v ∈ Q} ⊕ Fin 2 := fun w ↦
    if hw : w ∈ Q then .inl ⟨w, hw⟩ else if w ∈ X0 then .inr 0 else .inr 1
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    dsimp only [f]
    split_ifs with hwQ hw0
    · exact hw
    · simp [contractTwo]
      exact ⟨w, hw0, hw⟩
    · simp [contractTwo]
      rcases Finset.mem_union.mp (hbdy w hwQ hw) with h0 | h1
      · exact (hw0 h0).elim
      · exact ⟨w, h1, hw⟩
  · intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw1 hw2
    dsimp only [f] at heq
    by_cases h1Q : w1 ∈ Q <;> by_cases h2Q : w2 ∈ Q
    · simp only [h1Q, h2Q, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq
      exact heq
    · simp only [h1Q, h2Q, ↓reduceDIte] at heq
      split_ifs at heq
    · simp only [h1Q, h2Q, ↓reduceDIte] at heq
      split_ifs at heq
    · simp only [h1Q, h2Q, ↓reduceDIte] at heq
      by_cases h10 : w1 ∈ X0 <;> by_cases h20 : w2 ∈ X0
      · have hm1 : w1 ∈ G.neighborFinset a.1 ∩ X0 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw1, h10⟩
        have hm2 : w2 ∈ G.neighborFinset a.1 ∩ X0 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw2, h20⟩
        exact Finset.card_le_one.mp hX0 w1 hm1 w2 hm2
      · simp [h10, h20] at heq
      · simp [h10, h20] at heq
      · have hw1_X1 : w1 ∈ X1 := by
          rcases Finset.mem_union.mp (hbdy w1 h1Q hw1) with h0 | h1
          · exact (h10 h0).elim
          · exact h1
        have hw2_X1 : w2 ∈ X1 := by
          rcases Finset.mem_union.mp (hbdy w2 h2Q hw2) with h0 | h1
          · exact (h20 h0).elim
          · exact h1
        have hm1 : w1 ∈ G.neighborFinset a.1 ∩ X1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw1, hw1_X1⟩
        have hm2 : w2 ∈ G.neighborFinset a.1 ∩ X1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw2, hw2_X1⟩
        exact Finset.card_le_one.mp hX1 w1 hm1 w2 hm2

lemma lift_inl_walk_contractTwo {W : Type*} {G : SimpleGraph W} {Q X0 X1 : Finset W}
    (hdisj1 : Disjoint Q X1)
    {a : {v : W // v ∈ Q}} (wlk : (contractTwo G Q X0 X1).Walk (.inl a) (.inr 1))
    (hno0 : .inr 0 ∉ wlk.support) (hpath : wlk.IsPath) :
    ∃ u1 ∈ X1, ∃ q1 ∈ Q, G.Adj q1 u1 ∧
      ∃ r : G.Walk a.1 q1, r.IsPath ∧ r.length + 1 = wlk.length ∧
        ∀ t ∈ r.support, ∃ ht : t ∈ Q, (Sum.inl ⟨t, ht⟩ : _ ⊕ Fin 2) ∈ wlk.support := by
  induction hlen : wlk.length using Nat.strongRecOn generalizing a with
  | ind k ih =>
    cases wlk with
    | @cons _ nxt _ hadj_step tl =>
      have hnd := hpath.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      cases nxt with
      | inr j =>
        fin_cases j
        · exact (hno0 (by simp)).elim
        · cases tl with
          | nil =>
            obtain ⟨u1, hu1X1, hadj_au1⟩ : ∃ u ∈ X1, G.Adj a.1 u := by
              simpa [contractTwo] using hadj_step
            refine ⟨u1, hu1X1, a.1, a.2, hadj_au1, .nil, Walk.IsPath.nil, hlen, fun t ht ↦ ?_⟩
            simp only [Walk.support_nil, List.mem_singleton] at ht
            subst ht
            exact ⟨a.2, by simp⟩
          | cons _ _ =>
            exfalso
            have hnd_tl := hpath.of_cons.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd_tl
            exact hnd_tl.1 (Walk.end_mem_support _)
      | inl a' =>
        have hno0_tl : .inr 0 ∉ tl.support := fun hm ↦ hno0 (by simp [hm])
        have hlt_tl : tl.length < k := by simp only [Walk.length_cons] at hlen; omega
        obtain ⟨u1, hu1X1, q1, hq1Q, hadj_q1, r, hr_path, hr_len, hr_supp⟩ :=
          ih tl.length hlt_tl tl hno0_tl hpath.of_cons rfl
        have ha_not_r : a.1 ∉ r.support := by
          intro har
          obtain ⟨haQ, ham⟩ := hr_supp a.1 har
          have heq : (⟨a.1, haQ⟩ : {v : W // v ∈ Q}) = a := Subtype.ext rfl
          exact hnd.1 (heq ▸ ham)
        have _ := hdisj1
        have hadj_G : G.Adj a.1 a'.1 := hadj_step
        refine ⟨u1, hu1X1, q1, hq1Q, hadj_q1, .cons hadj_G r,
          Walk.IsPath.cons hr_path ha_not_r, by simp only [Walk.length_cons] at hlen ⊢; omega, fun t ht ↦ ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact ⟨a.2, by simp⟩
        · obtain ⟨htQ, htm⟩ := hr_supp t ht
          exact ⟨htQ, by simp [htm]⟩

lemma lift_walk_contractTwo {W : Type*} {G : SimpleGraph W} {Q X0 X1 : Finset W}
    (hdisj0 : Disjoint Q X0) (hdisj1 : Disjoint Q X1) (hdisj01 : Disjoint X0 X1)
    (p : (contractTwo G Q X0 X1).Walk (.inr 0) (.inr 1)) (hp : p.IsPath) :
    ∃ u0 ∈ X0, ∃ u1 ∈ X1, ∃ q : G.Walk u0 u1, q.IsPath ∧ q.length = p.length ∧
      ∀ t ∈ q.support, t ∈ Q ∨ t = u0 ∨ t = u1 := by
  cases p with
  | @cons _ mid _ hadj0 rest =>
    cases mid with
    | inr _ => exact hadj0.elim
    | inl a =>
      obtain ⟨u0, hu0X0, hadj_au0⟩ : ∃ u ∈ X0, G.Adj a.1 u := by
        simpa [contractTwo] using hadj0
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      obtain ⟨u1, hu1X1, q1, _, hadj_q1u1, r, hr_path, hr_len, hr_supp⟩ :=
        lift_inl_walk_contractTwo hdisj1 rest hnd.1 hp.of_cons
      have hu1_not_r : u1 ∉ r.support := by
        intro hm
        obtain ⟨hu1Q, _⟩ := hr_supp u1 hm
        exact Finset.disjoint_left.mp hdisj1 hu1Q hu1X1
      have hr1_path : (r.append (.cons hadj_q1u1 .nil)).IsPath := by
        apply append_isPath hr_path (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj_q1u1]))
        intro t htr ht_end
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht_end
        rcases ht_end with rfl | rfl
        · rfl
        · exact (hu1_not_r htr).elim
      have hu0_not_r1 : u0 ∉ (r.append (.cons hadj_q1u1 .nil)).support := by
        intro hm
        rw [Walk.support_append] at hm
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
          List.mem_singleton] at hm
        rcases hm with hmr | rfl
        · obtain ⟨hu0Q, _⟩ := hr_supp u0 hmr
          exact Finset.disjoint_left.mp hdisj0 hu0Q hu0X0
        · exact Finset.disjoint_left.mp hdisj01 hu0X0 hu1X1
      set q := Walk.cons hadj_au0.symm (r.append (.cons hadj_q1u1 .nil))
      refine ⟨u0, hu0X0, u1, hu1X1, q, Walk.IsPath.cons hr1_path hu0_not_r1, ?_, ?_⟩
      · simp [q, Walk.length_append, hr_len]
      · intro t ht
        simp only [q, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | htr | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (hr_supp t htr).1
        · exact Or.inr (Or.inr rfl)

end DeanThreeProof

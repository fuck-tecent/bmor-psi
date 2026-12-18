import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

-- Copyright 2026 Ronak Patel (Avon Labs). SPDX-License-Identifier: Apache-2.0.
-- Adapted from https://github.com/ronak14p/wowii-182-lean
-- Revision 44a77a894b855adca1bce2d527d87ac3e805b3cf, modules SquareMetric through MainTheorem.
-- License: https://www.apache.org/licenses/LICENSE-2.0
-- Platform statement bridge and version adaptation: MingyiXue with GPT-6 / Codex.


noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*}

def square (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := 0 < G.dist x y ∧ G.dist x y ≤ 2
  symm := ⟨fun x y h => by simpa [G.dist_comm (u := y) (v := x)] using h⟩
  loopless := ⟨fun x h => by simpa using h.1⟩

theorem le_square (G : SimpleGraph V) : G ≤ square G := by
  intro x y h
  change 0 < G.dist x y ∧ G.dist x y ≤ 2
  rw [dist_eq_one_iff_adj.mpr h]
  decide

theorem layer_witness (G : SimpleGraph V) (hg : G.Connected) (x y : V) {k : ℕ}
    (hk : k ≤ G.dist x y) : ∃ z, G.dist x z = k ∧ G.dist z y + k = G.dist x y := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x y
  have h₁ := G.dist_le (p.take k)
  have h₂ := G.dist_le (p.drop k)
  rw [Walk.take_length,hp,min_eq_left hk] at h₁
  rw [Walk.drop_length,hp] at h₂
  have h₃ : G.dist x y ≤ G.dist x (p.getVert k) + G.dist (p.getVert k) y := hg.dist_triangle
  exact ⟨p.getVert k,by omega,by omega⟩

private theorem expand_bound (G : SimpleGraph V) (hg : G.Connected) {x y : V}
    (p : (square G).Walk x y) : G.dist x y ≤ 2*p.length := by
  induction p with
  | nil => simp
  | @cons a b c edge p ih =>
    have bound : G.dist a b ≤ 2 := edge.2
    have tri : G.dist a c ≤ G.dist a b + G.dist b c := hg.dist_triangle
    simp only [Walk.length_cons]
    omega

private theorem compress_bound (G : SimpleGraph V) (hg : G.Connected) (x y : V) :
    (square G).dist x y ≤ (G.dist x y + 1)/2 := by
  by_cases short : G.dist x y ≤ 1
  · by_cases same : x = y
    · subst y; simp
    · have pos := hg.pos_dist_of_ne same
      have d : G.dist x y = 1 := by omega
      have adj : (square G).Adj x y := ⟨pos,by omega⟩
      rw [dist_eq_one_iff_adj.mpr adj,d]
  obtain ⟨z,hz,rem⟩ := layer_witness G hg x y (k := 2) (by omega)
  have edge : (square G).Adj x z := ⟨by omega,by omega⟩
  have tri : (square G).dist x y ≤ (square G).dist x z + (square G).dist z y :=
    (hg.mono (le_square G)).dist_triangle
  rw [dist_eq_one_iff_adj.mpr edge] at tri
  have tail := compress_bound G hg z y
  omega
termination_by G.dist x y
decreasing_by omega

theorem square_dist (G : SimpleGraph V) (hg : G.Connected) (x y : V) :
    (square G).dist x y = (G.dist x y + 1)/2 := by
  obtain ⟨p,hp⟩ := (hg.mono (le_square G)).exists_walk_length_eq_dist x y
  have h := expand_bound G hg p
  have h' := compress_bound G hg x y
  omega

variable [Fintype V]
def ecc (G : SimpleGraph V) (x : V) := univ.sup fun y => G.dist x y
def diam (G : SimpleGraph V) := univ.sup (ecc G)
def peripheral (G : SimpleGraph V) := univ.filter fun x => ecc G x = diam G

theorem dist_le_ecc (G : SimpleGraph V) (u v : V) : G.dist u v ≤ ecc G u :=
  le_sup (f := fun y => G.dist u y) (mem_univ v)
theorem ecc_le_diam (G : SimpleGraph V) (u : V) : ecc G u ≤ diam G :=
  le_sup (f := ecc G) (mem_univ u)

theorem attains {W : Type*} [Fintype W] [Nonempty W] (f : W → ℕ) : ∃ v, f v = univ.sup f := by
  obtain ⟨v,hv,hmax⟩ := (univ : Finset W).exists_max_image f univ_nonempty
  exact ⟨v,le_antisymm (le_sup hv) (Finset.sup_le hmax)⟩

theorem ecc_square (G : SimpleGraph V) (hg : G.Connected) (v : V) :
    ecc (square G) v = (ecc G v+1)/2 := by
  let := hg.nonempty
  obtain ⟨w,hw⟩ := attains (G.dist v)
  change G.dist v w = ecc G v at hw
  refine le_antisymm (Finset.sup_le (fun y _ => ?_)) ?_
  · rw [square_dist G hg]; have := dist_le_ecc G v y; omega
  · have h := dist_le_ecc (square G) v w
    rw [square_dist G hg,hw] at h
    exact h

theorem diam_square (G : SimpleGraph V) (hg : G.Connected) :
    diam (square G) = (diam G+1)/2 := by
  let := hg.nonempty
  obtain ⟨w,hw⟩ := attains (ecc G)
  change ecc G w = diam G at hw
  refine le_antisymm (Finset.sup_le (fun y _ => ?_)) ?_
  · rw [ecc_square G hg]; have := ecc_le_diam G y; omega
  · have h := ecc_le_diam (square G) w
    rw [ecc_square G hg,hw] at h
    exact h

def gap (G : SimpleGraph V) (v : V) := univ.filter fun z => 2 < G.dist v z

theorem deep_layers (G : SimpleGraph V) (hg : G.Connected) (v : V) :
    Icc 3 (ecc G v) ⊆ (gap G v).image (G.dist v) := by
  let := hg.nonempty
  obtain ⟨w,hw⟩ := attains (G.dist v)
  intro j hj
  obtain ⟨low,high⟩ := mem_Icc.mp hj
  obtain ⟨z,hz,_⟩ := layer_witness G hg v w (k := j) (hw ▸ high)
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,by omega⟩,hz⟩

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def covered (K : Finset V) (x : V) : Prop := x ∈ K ∨ ∃ k ∈ K, G.Adj k x
def linked (K : Finset V) : Prop := (G.induce (K : Set V)).Connected
def proper (P : Finset V) (f : V → Bool) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → f x ≠ f y

omit [Fintype V] in
theorem covered_insert {K : Finset V} {a x : V} (h : covered G K x) :
    covered G (insert a K) x := by
  rcases h with h | ⟨k,hk,adj⟩
  · exact Or.inl (mem_insert_of_mem h)
  · exact Or.inr ⟨k,mem_insert_of_mem hk,adj⟩

omit [Fintype V] in
theorem linked_insert {K : Finset V} {a : V} (conn : linked G K) (ha : covered G K a) :
    linked G (insert a K) := by
  rcases ha with h | ⟨k,hk,edge⟩
  · simpa only [insert_eq_of_mem h] using conn
  let S : Finset V := insert a K
  let base : (S : Set V) := ⟨k,mem_insert_of_mem hk⟩
  let inc : G.induce (K : Set V) →g G.induce (S : Set V) := {
    toFun := fun x => ⟨x.val,mem_insert_of_mem x.property⟩
    map_rel' := fun h => h }
  have reach (x : (S : Set V)) : (G.induce (S : Set V)).Reachable x base := by
    rcases mem_insert.mp x.property with eq | old
    · exact Adj.reachable (show G.Adj x.val k from eq ▸ edge.symm)
    · exact ((conn.preconnected ⟨x.val,old⟩ ⟨k,hk⟩).map inc)
  let : Nonempty (S : Set V) := ⟨base⟩
  exact {preconnected := fun x y => (reach x).trans (reach y).symm}

omit [Fintype V] in
theorem crosses {A : V → Prop} (hg : G.Connected) {u v : V} (hu : A u) (hv : ¬A v) :
    ∃ a b, A a ∧ ¬ A b ∧ G.Adj a b := by
  by_contra! missing
  obtain ⟨p⟩ := hg u v
  apply hv
  induction p with
  | nil => exact hu
  | cons e p ih => exact ih (by by_contra h; exact missing _ _ hu h e) hv

omit [Fintype V] in
theorem append_color {P : Finset V} {f : V → Bool} {y : V} (old : proper G P f)
    (fresh : y ∉ P) (c : Bool) (mono : ∀ x ∈ P, G.Adj x y → f x = c) :
    proper G (insert y P) (fun x => if x = y then !c else f x) := by
  intro a ha b hb edge
  rcases mem_insert.mp ha with rfl | origA
  · have by' := edge.ne.symm
    have oldb := (mem_insert.mp hb).resolve_left by'
    simp [by',mono b oldb edge.symm]
  · have ay : a ≠ y := fun eq => fresh (eq ▸ origA)
    rcases mem_insert.mp hb with rfl | hb
    · simp [ay,mono a origA edge]
    · have by' : b ≠ y := fun eq => fresh (eq ▸ hb)
      simpa [ay,by'] using old a origA b hb edge

private theorem extend_active (hg : G.Connected) (s : ℕ) (P K : Finset V) (r : V) (f : V → Bool)
    (color : proper G P f) (conn : linked G K) (adv : K.card+s ≤ P.card)
    (dom : ∀ x ∈ P, covered G K x) (active : r ∈ P)
    (guard : ∀ y, ¬covered G K y → ∀ x ∈ P, G.Adj x y → x = r) :
    ∃ P' K' : Finset V, K ⊆ K' ∧ P ⊆ P' ∧ (∃ f', proper G P' f') ∧ linked G K' ∧
      (∀ y, covered G K' y) ∧ K'.card+s ≤ P'.card := by
  by_cases done : ∀ y, covered G K y
  · exact ⟨P,K,Subset.rfl,Subset.rfl,⟨f,color⟩,conn,done,adv⟩
  have grow : ∃ y a c, ¬covered G K y ∧ covered G K a ∧ G.Adj a y ∧
      (∀ x ∈ P, G.Adj x y → f x = c) ∧
      (∀ w, ¬covered G (insert a K) w → ∀ x ∈ P, ¬ G.Adj x w) := by
    by_cases needed : ∃ w, ¬covered G K w ∧ ∃ x ∈ P, G.Adj x w
    · obtain ⟨y,hy,x,hx,e⟩ := needed
      have eq := guard y hy x hx e
      subst x
      refine ⟨y,r,f r,hy,dom r active,e,fun v hv ev => congrArg f (guard y hy v hv ev),?_⟩
      intro w hw v hv ev
      have old : ¬covered G K w := fun h => hw (covered_insert G h)
      have eq := guard w old v hv ev
      subst v
      exact hw (Or.inr ⟨r,mem_insert_self _ _,ev⟩)
    · obtain ⟨v,hv⟩ := not_forall.mp done
      obtain ⟨a,y,ha,hy,e⟩ := crosses G hg (dom r active) hv
      have none (w : V) (hn : ¬covered G K w) (x : V) (hx : x ∈ P) (edge : G.Adj x w) :
          False := needed ⟨w,hn,x,hx,edge⟩
      exact ⟨y,a,false,hy,ha,e,fun x hx edge => (none y hy x hx edge).elim,
        fun w hw x hx edge => none w (fun old => hw (covered_insert G old)) x hx edge⟩
  obtain ⟨y,a,c,hy,ha,e,mono,cleared⟩ := grow
  have outside : y ∉ P := fun h => hy (dom y h)
  have count := card_insert_of_notMem outside
  have pay := card_insert_le a K
  have dom' : ∀ x ∈ insert y P, covered G (insert a K) x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact Or.inr ⟨a,mem_insert_self _ _,e⟩
    · exact covered_insert G (dom x h)
  have guard' : ∀ w, ¬covered G (insert a K) w →
      ∀ x ∈ insert y P, G.Adj x w → x = y := by
    intro w hw x hx edge
    rcases mem_insert.mp hx with rfl | h
    · rfl
    · exact (cleared w hw x h edge).elim
  obtain ⟨P',K',hk,hp,col,con,done,bound⟩ := extend_active hg s (insert y P) (insert a K) y _
    (append_color G color outside c mono) (linked_insert G conn ha) (by omega) dom'
    (mem_insert_self _ _) guard'
  exact ⟨P',K',(subset_insert _ _).trans hk,(subset_insert _ _).trans hp,col,con,done,bound⟩
termination_by Fintype.card V - P.card
decreasing_by
  have hc := card_le_univ (insert y P)
  omega

theorem extend_seed (hg : G.Connected) {P K : Finset V} (inh : P.Nonempty)
    {f : V → Bool} (color : proper G P f) (conn : linked G K)
    (safe : ∀ y, covered G P y → covered G K y) {s : ℕ} (adv : K.card+s ≤ P.card) :
    ∃ P' K' : Finset V, (∃ f', proper G P' f') ∧ linked G K' ∧
      (∀ y, covered G K' y) ∧ K'.card+s ≤ P'.card := by
  obtain ⟨r,hr⟩ := inh
  obtain ⟨P',K',_,_,col,con,done,bound⟩ := extend_active G hg s P K r f color conn adv (fun x hx => safe x (.inl hx)) hr
    (fun y hy x hx edge => (hy (safe y (.inr ⟨x,hx,edge⟩))).elim)
  exact ⟨P',K',col,con,done,bound⟩

def saving (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ P K : Finset V, (∃ f, proper G P f) ∧ linked G K ∧
    (∀ y, covered G K y) ∧ K.card+s ≤ P.card

omit [Fintype V] in
theorem linked_singleton (a : V) : linked G {a} := by
    let : Nonempty (({a} : Finset V) : Set V) := ⟨⟨a,mem_singleton_self _⟩⟩
    refine {preconnected := ?_}
    intro x y
    have eq : x = y := Subtype.ext ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm)
    exact eq ▸ .refl _

theorem rooted_saving [Nontrivial V] (hg : G.Connected) (a : V) :
    ∃ P K : Finset V, a ∈ K ∧ a ∈ P ∧ (∃ f, proper G P f) ∧ linked G K ∧
      (∀ y, covered G K y) ∧ K.card+1 ≤ P.card := by
  obtain ⟨b,edge⟩ := (G.degree_pos_iff_exists_adj a).mp (hg.preconnected.degree_pos_of_nontrivial a)
  let K : Finset V := {a}
  let P := insert b K
  have conn : linked G K := linked_singleton G a
  have old : proper G K (fun _ => false) := by
    intro x hx y hy e
    exact (e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  have fresh : b ∉ K := fun h => edge.ne (mem_singleton.mp h).symm
  have col := append_color G old fresh false (by simp)
  have dom : ∀ x ∈ P, covered G K x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | orig
    · exact Or.inr ⟨a,mem_singleton_self _,edge⟩
    · exact Or.inl orig
  have guard : ∀ y, ¬covered G K y → ∀ x ∈ P, G.Adj x y → x = b := by
    intro y hy x hx e
    rcases mem_insert.mp hx with same | old
    · exact same
    · exact (hy (.inr ⟨x,old,e⟩)).elim
  obtain ⟨P',K',hk,hp,col',conn',dom',adv⟩ := extend_active G hg 1 P K b _ col conn
    (by simp [P,fresh]) dom (mem_insert_self _ _) guard
  exact ⟨P',K',hk (mem_singleton_self _),hp (mem_insert_of_mem (mem_singleton_self _)),
    col',conn',dom',adv⟩

theorem one_saving [Nontrivial V] (hg : G.Connected) : saving G 1 := by
  obtain ⟨a⟩ := hg.nonempty
  obtain ⟨P,K,_,_,h⟩ := rooted_saving G hg a
  exact ⟨P,K,h⟩

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem same_pair (M : Finset V) (h : M.card = 3) (f : V → Bool) :
    ∃ t ∈ M, ∃ c, ∀ z ∈ M, z ≠ t → f z = c := by
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp h
  by_cases h : f a = f b
  · exact ⟨d,by simp,f a,by simp_all⟩
  by_cases h' : f a = f d
  · exact ⟨b,by simp,f a,by simp_all⟩
  have eq : f b = f d := by cases ha : f a <;> cases hb : f b <;> cases hd : f d <;> simp_all
  exact ⟨a,by simp,f b,by simp_all⟩

private theorem three_saving (hg : G.Connected) (K M : Finset V) (f : V → Bool)
    (three : M.card = 3) (apart : Disjoint K M) (conn : linked G K)
    (close : ∀ x ∈ M, covered G K x) (color : proper G (K ∪ M) f) : saving G 2 := by
  obtain ⟨t,ht,c,mono⟩ := same_pair M three f
  let P := K ∪ M
  let B := insert t K
  have unionCount : P.card = K.card+M.card := card_union_of_disjoint apart
  by_cases safe : ∀ y, covered G P y → covered G B y
  · have grow := card_insert_le t K
    exact extend_seed G hg (P := P) (K := B) ⟨t,mem_union_right _ ht⟩ color
      (linked_insert G conn (close t ht)) safe (by dsimp [B]; omega)
  push Not at safe
  obtain ⟨y,contact,uncovered⟩ := safe
  have oldCover (x : V) (hx : x ∈ P) : covered G K x := by
    exact (mem_union.mp hx).elim Or.inl (close x)
  have fresh : y ∉ P := fun h => uncovered (covered_insert G (oldCover y h))
  obtain ⟨a,ha,edge⟩ := contact.resolve_left fresh
  have leavesOnly (w : V) (hw : w ∈ P) (hwy : G.Adj w y) : w ∈ M ∧ w ≠ t := by
    have noK : w ∉ K := fun hk => uncovered (.inr ⟨w,mem_insert_of_mem hk,hwy⟩)
    exact ⟨(mem_union.mp hw).resolve_left noK,fun eq => uncovered (.inr ⟨w,mem_insert.mpr (.inl eq),hwy⟩)⟩
  obtain ⟨am,_⟩ := leavesOnly a ha edge
  have monoAll (w : V) (hw : w ∈ P) (hwy : G.Adj w y) : f w = c :=
    (leavesOnly w hw hwy).elim (mono w)
  let K' := insert a K
  let M' := insert y (M.erase a)
  have enlarged : K' ∪ M' = insert y P := by
    ext v; simp [K',M',P]; grind
  have newM : M'.card = 3 := by
    have erase := card_erase_add_one am
    have newY : y ∉ M.erase a := fun h => fresh (mem_union_right _ (mem_of_mem_erase h))
    dsimp [M']; rw [card_insert_of_notMem newY]; omega
  have separate : Disjoint K' M' := by
    apply Finset.disjoint_left.mpr
    intro w hw hm
    rcases mem_insert.mp hm with rfl | hm
    · rcases mem_insert.mp hw with rfl | yk
      · exact edge.ne rfl
      · exact fresh (mem_union_left _ yk)
    · rcases mem_insert.mp hw with rfl | wk
      · exact (mem_erase.mp hm).1 rfl
      · exact Finset.disjoint_left.mp apart wk (mem_of_mem_erase hm)
  refine three_saving hg K' M' (fun x => if x = y then !c else f x) newM separate
    (linked_insert G conn (close a am)) ?_ ?_
  · intro x h
    rcases mem_insert.mp h with rfl | h
    · exact .inr ⟨a,mem_insert_self _ _,edge⟩
    · exact covered_insert G (close x (mem_of_mem_erase h))
  · rw [enlarged]
    exact append_color G color fresh c monoAll
termination_by Fintype.card V - (K ∪ M).card
decreasing_by
  rw [enlarged,card_insert_of_notMem fresh]
  have h := card_le_univ (insert y P)
  rw [card_insert_of_notMem fresh] at h
  change Fintype.card V - (P.card + 1) < Fintype.card V - P.card
  omega

theorem claw_saving (hg : G.Connected) {a : V} (M : Finset V) (hM : M.card = 3)
    (star : ∀ x ∈ M, G.Adj a x) (indep : ∀ x ∈ M, ∀ y ∈ M, ¬G.Adj x y) : saving G 2 := by
  let K : Finset V := {a}
  have notMem : a ∉ M := fun h => (star a h).ne rfl
  have sep : Disjoint K M := by simpa [K] using notMem
  apply three_saving G hg K M (fun x => decide (x = a)) hM sep (linked_singleton G a)
    (fun x hx => .inr ⟨a,mem_singleton_self _,star x hx⟩)
  intro x hx y hy adj
  rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with j | j
  · exact (adj.ne ((mem_singleton.mp h).trans (mem_singleton.mp j).symm)).elim
  · have eq := mem_singleton.mp h
    have diff : y ≠ a := fun e => notMem (e ▸ j)
    simp [eq,diff]
  · have eq := mem_singleton.mp j
    have diff : x ≠ a := fun e => notMem (e ▸ h)
    simp [eq,diff]
  · exact (indep x h y j adj).elim

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem dominating_leaves [Nontrivial V] (G : SimpleGraph V) (K : Finset V)
    (hc : (G.induce (K : Set V)).Connected)
    (dom : ∀ x ∉ K, ∃ y ∈ K, G.Adj x y) :
    ∃ T ≤ G, T.IsTree ∧ ∀ x ∉ K, T.degree x = 1 := by
  let p (x : V) := if h : x ∈ K then x else (dom x h).choose
  have parent_ok (x : V) (hx : x ∉ K) : p x ∈ K ∧ G.Adj x (p x) := by
    simpa only [p,hx,↓reduceDIte] using (dom x hx).choose_spec
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (x ∉ K → y = p x) ∧ (y ∉ K → x = p y)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let lift : G.induce (K : Set V) →g H := {
    toFun := fun x => x.val
    map_rel' := fun {x y} e => ⟨e, fun h => (h x.property).elim, fun h => (h y.property).elim⟩ }
  have inside (x y : V) (hx : x ∈ K) (hy : y ∈ K) : H.Reachable x y :=
    (hc ⟨x,hx⟩ ⟨y,hy⟩).map lift
  have join (x : V) : ∃ q ∈ K, H.Reachable x q := by
    by_cases h : x ∈ K
    · exact ⟨x,h,.refl _⟩
    · obtain ⟨hq,e⟩ := parent_ok x h
      exact ⟨p x,hq,Adj.reachable (show H.Adj x (p x) from
        ⟨e,fun _ => rfl,fun hn => (hn hq).elim⟩)⟩
  have hconn : H.Connected := by
    refine {preconnected := ?_}
    intro x y
    obtain ⟨a,ha,xa⟩ := join x
    obtain ⟨b,hb,yb⟩ := join y
    exact xa.trans ((inside a b ha hb).trans yb.symm)
  obtain ⟨T,th,ht⟩ := hconn.exists_isTree_le
  refine ⟨T,th.trans (fun _ _ h => h.1),ht,?_⟩
  intro x hx
  have inc : T.neighborFinset x ⊆ {p x} := by
    intro q hq
    exact mem_singleton.mpr ((th (show T.Adj x q by simpa using hq)).2.1 hx)
  have up : T.degree x ≤ 1 := by simpa using card_le_card inc
  have pos := ht.connected.preconnected.degree_pos_of_nontrivial x
  omega

def leafCount (T : SimpleGraph V) := (univ.filter fun v => T.degree v = 1).card

def leafBipartiteBound (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ T ≤ G, T.IsTree ∧ ∃ P : Finset V, (∃ f, proper G P f) ∧ m ≤ leafCount T + P.card

theorem saving_bound [Nontrivial V] (G : SimpleGraph V) {s : ℕ} (hs : saving G s) :
    leafBipartiteBound G (Fintype.card V+s) := by
  obtain ⟨P,K,col,conn,dom,h⟩ := hs
  obtain ⟨T,sub,tree,leaf⟩ := dominating_leaves G K conn (fun x hx => by
    obtain ⟨y,hy,e⟩ := (dom x).resolve_left hx
    exact ⟨y,hy,e.symm⟩)
  have included : univ \ K ⊆ univ.filter (fun x => T.degree x = 1) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,leaf x (mem_sdiff.mp hx).2⟩
  have c := card_sdiff_add_card_eq_card (subset_univ K)
  rw [card_univ] at c
  have bound := card_le_card included
  exact ⟨T,sub,tree,P,col,by unfold leafCount; omega⟩

theorem bound_mono (G : SimpleGraph V) {a b : ℕ} (h : a ≤ b) (hb : leafBipartiteBound G b) :
    leafBipartiteBound G a := by
  obtain ⟨T,sub,tree,P,col,ub⟩ := hb
  exact ⟨T,sub,tree,P,col,h.trans ub⟩

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]

def rhs (G : SimpleGraph V) :=
  (peripheral (square G)).sup (fun v => (square G).degree v) + diam G

theorem ambient_overrun (G : SimpleGraph V) (hg : G.Connected)
    (over : Fintype.card V + 1 < rhs G) :
    4 ≤ diam G ∧ diam G  %  2 = 0 ∧ rhs G = Fintype.card V + 2 ∧
    ∃ v ∈ peripheral (square G), ecc G v + 1 = diam G ∧
      Set.InjOn (G.dist v) (gap G v : Set V) := by
  let := hg.nonempty
  obtain ⟨w,hw⟩ := attains (ecc (square G))
  have ne : (peripheral (square G)).Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  obtain ⟨v,per,top⟩ := (peripheral (square G)).exists_max_image (fun v => (square G).degree v) ne
  have eq : rhs G = (square G).degree v + diam G :=
    congrArg (· + diam G) (le_antisymm (Finset.sup_le top) (le_sup (f := fun z => (square G).degree z) per))
  have parts : (square G).neighborFinset v = (univ.erase v) \ gap G v := by
    ext x
    simp only [mem_neighborFinset, mem_sdiff,mem_erase,mem_univ,true_and,and_true,
      gap,mem_filter,not_lt]
    change (0 < G.dist v x ∧ G.dist v x ≤ 2) ↔ x ≠ v ∧ G.dist v x ≤ 2
    constructor
    · rintro ⟨h,b⟩
      exact ⟨fun e => by subst x; simp at h,b⟩
    · exact fun h => ⟨hg.pos_dist_of_ne h.1.symm,h.2⟩
  have sub : gap G v ⊆ univ.erase v := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => by subst x; simpa using (mem_filter.mp hx).2,mem_univ _⟩
  have cnt := card_sdiff_add_card_eq_card sub
  rw [← parts,card_neighborFinset_eq_degree] at cnt
  have order : (univ.erase v).card + 1 = Fintype.card V := card_erase_add_one (mem_univ v)
  have levels := card_le_card (deep_layers G hg v)
  rw [Nat.card_Icc] at levels
  have img : ((gap G v).image (G.dist v)).card ≤ (gap G v).card := card_image_le
  have paired := (mem_filter.mp per).2
  rw [ecc_square G hg, diam_square G hg] at paired
  have cap := ecc_le_diam G v
  exact ⟨by omega,by omega,by omega,v,per,by omega,injOn_of_card_image_eq (by omega)⟩

def selfCentered (G : SimpleGraph V) := ∀ v, ecc G v = diam G

theorem conjecture_of_structure [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected)
    (structural : 4 ≤ diam G → ¬ saving G 2 → selfCentered G) :
    leafBipartiteBound G (rhs G) := by
  by_cases small : rhs G ≤ Fintype.card V + 1
  · exact bound_mono G small (saving_bound G (one_saving G hg))
  obtain ⟨four,_,eq,v,_,ev,_⟩ := ambient_overrun G hg (by omega)
  rw [eq]
  apply saving_bound
  by_contra low
  have h := structural four low v
  omega

theorem conjecture_with_claw [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected)
    {a : V} (M : Finset V) (h : M.card = 3) (star : ∀ x ∈ M, G.Adj a x)
    (indep : ∀ x ∈ M, ∀ y ∈ M, ¬G.Adj x y) : leafBipartiteBound G (rhs G) :=
  conjecture_of_structure G hg (fun _ missing => (missing (claw_saving G hg M h star indep)).elim)

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def step (n : ℕ) (closed : Bool) (i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ closed=true ∧ ((i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n))

structure Layout (G : SimpleGraph V) (n : ℕ) (closed : Bool) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  edge : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) ↔ step n closed i j

def positions (f : ℕ → V) (n : ℕ) := (range n).image f

theorem mem_positions {n : ℕ} {f : ℕ → V} {v : V} :
    v ∈ positions f n ↔ ∃ i < n, f i = v := by simp [positions]

theorem Layout.count {n c f} (p : Layout G n c f) : (positions f n).card = n := by
  unfold positions
  rw [card_image_of_injOn,card_range]
  exact fun i hi j hj => p.inj i (mem_range.mp hi) j (mem_range.mp hj)

theorem Layout.consecutive {n c f} (p : Layout G n c f) {i : ℕ} (h : i+1 < n) :
    G.Adj (f i) (f (i+1)) := (p.edge i (by omega) _ h).mpr (.inl rfl)

theorem Layout.pathPart {n c f} (p : Layout G n c f) (start len : ℕ)
    (fits : start+len ≤ n) (openEnd : c=false ∨ len<n) :
    Layout G len false (fun i => f (start+i)) := by
  constructor
  · intro i hi j hj e
    have := p.inj (start+i) (by omega) (start+j) (by omega) e
    omega
  · intro i hi j hj
    rw [p.edge _ (by omega) _ (by omega)]
    simp only [step,Bool.false_eq_true,false_and,or_false]
    rcases openEnd with rfl | h <;> simp_all <;> omega

theorem Layout.prefixLinked {n c f} (p : Layout G n c f) {k : ℕ} (pos : 0 < k)
    (le : k ≤ n) : linked G (positions f k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [positions] using linked_singleton G (f 0)
    | succ k =>
      have grown : positions f (k+1+1) = insert (f (k+1)) (positions f (k+1)) := by
        simp [positions,range_add_one]
      rw [grown]
      apply linked_insert G (ih (by omega) (by omega))
      exact .inr ⟨f k,mem_positions.mpr ⟨k,by omega,rfl⟩,p.consecutive (by omega)⟩

theorem Layout.bipartite {n c f} (p : Layout G n c f) (par : c=false ∨ n % 2=0) :
    ∃ color, proper G (positions f n) color := by
  let color := fun x => decide (∃ i < n, f i = x ∧ i % 2=0)
  have val (i : ℕ) (hi : i < n) : color (f i) = decide (i % 2=0) := by
    dsimp [color]
    congr 1
    apply propext
    constructor
    · rintro ⟨j,hj,eq,ev⟩
      rwa [← p.inj j hj i hi eq]
    · exact fun h => ⟨i,hi,rfl,h⟩
  refine ⟨color,?_⟩
  intro x hx y hy adj
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_positions.mp hy
  rw [val i hi,val j hj]
  have e := (p.edge i hi j hj).mp adj
  simp only [step] at e
  have different : i % 2 ≠ j % 2 := by
    rcases e with e | e | ⟨hc,h⟩
    · omega
    · omega
    · have even := par.resolve_left (by simp [hc])
      rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;> omega
  by_cases a : i % 2=0 <;> by_cases b : j % 2=0 <;> simp [a,b] <;> omega

theorem geodesic_layout (hg : G.Connected) (a b : V) :
    ∃ f, Layout G (G.dist a b+1) false f := by
  obtain ⟨p,d⟩ := hg.exists_walk_length_eq_dist a b
  have depth (i : ℕ) (hi : i ≤ p.length) : G.dist a (p.getVert i) = i := by
    have ub := G.dist_le (p.take i)
    have rem := G.dist_le (p.drop i)
    rw [Walk.take_length,min_eq_left hi] at ub
    rw [Walk.drop_length] at rem
    have tri : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b := hg.dist_triangle
    omega
  refine ⟨p.getVert,?_⟩
  constructor
  · intro i hi j hj eq
    have h := congrArg (G.dist a) eq
    rwa [depth i (by omega), depth j (by omega)] at h
  · intro i hi j hj
    simp only [step,Bool.false_eq_true,false_and,or_false]
    constructor
    · intro e
      have t : G.dist a (p.getVert i) ≤ G.dist a (p.getVert j) + G.dist (p.getVert j) (p.getVert i) := hg.dist_triangle
      have t' : G.dist a (p.getVert j) ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) (p.getVert j) := hg.dist_triangle
      rw [depth i (by omega),depth j (by omega),dist_eq_one_iff_adj.mpr e.symm] at t
      rw [depth i (by omega),depth j (by omega),dist_eq_one_iff_adj.mpr e] at t'
      have diff : i ≠ j := fun same => e.ne (congrArg p.getVert same)
      omega
    · rintro (rfl | rfl)
      · exact p.adj_getVert_succ (by omega)
      · exact (p.adj_getVert_succ (by omega)).symm

variable [Fintype V]

theorem longest_path (hg : G.Connected) :
    ∃ m f, Layout G m false f ∧ diam G+1 ≤ m ∧
      ∀ k g, Layout G k false g → k ≤ m := by
  let := hg.nonempty
  obtain ⟨a,ha⟩ := attains (ecc G)
  obtain ⟨b,hb⟩ := attains (G.dist a)
  change ecc G a = diam G at ha
  change G.dist a b = ecc G a at hb
  obtain ⟨g,hg'⟩ := geodesic_layout hg a b
  rw [hb,ha] at hg'
  let A := (range (Fintype.card V+1)).filter (fun k => ∃ g, Layout G k false g)
  have mem {k} {g} (layout : Layout G k false g) : k ∈ A := by
    have bound := card_le_univ (positions g k)
    rw [layout.count] at bound
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),g,layout⟩
  obtain ⟨m,hm,top⟩ := A.exists_max_image id ⟨_,mem hg'⟩
  obtain ⟨f,hf⟩ := (mem_filter.mp hm).2
  exact ⟨m,f,hf,top _ (mem hg'),fun _ _ h => top _ (mem h)⟩

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

theorem Layout.reverse {n c f} (p : Layout G n c f) :
    Layout G n c (fun i => f (n-1-i)) := by
  constructor
  · intro i hi j hj e
    have := p.inj (n-1-i) (by omega) (n-1-j) (by omega) e
    omega
  · intro i hi j hj
    rw [p.edge _ (by omega) _ (by omega)]
    cases c <;> simp [step] <;> omega

def shiftIndex (n k i : ℕ) := if i+k<n then i+k else i+k-n

theorem Layout.turn {n f} (p : Layout G n true f) {k : ℕ} (hk : k<n) :
    Layout G n true (fun i => f (shiftIndex n k i)) := by
  have within (i : ℕ) (hi : i<n) : shiftIndex n k i < n := by
    unfold shiftIndex; split <;> omega
  constructor
  · intro i hi j hj eq
    have e := p.inj _ (within i hi) _ (within j hj) eq
    simp only [shiftIndex] at e
    split_ifs at e <;> omega
  · intro i hi j hj
    rw [p.edge _ (within i hi) _ (within j hj)]
    simp [step,shiftIndex]
    split_ifs <;> omega

def putLast (f : ℕ → V) (n : ℕ) (x : V) (i : ℕ) := if i=n then x else f i

theorem Layout.addLast {n f} (p : Layout G n false f) {x : V} (out : x ∉ positions f n)
    (c : Bool) (nondeg : c=true → 0 < n) (contacts : ∀ i<n, G.Adj (f i) x ↔ i+1=n ∨ c=true ∧ i=0) :
    Layout G (n+1) c (putLast f n x) := by
  have diff (i : ℕ) (hi : i<n) : f i ≠ x :=
    fun e => out (mem_positions.mpr ⟨i,hi,e⟩)
  constructor
  · intro i hi j hj eq
    dsimp [putLast] at eq
    split_ifs at eq with h h' h'
    · omega
    · exact (diff j (by omega) eq.symm).elim
    · exact (diff i (by omega) eq).elim
    · exact p.inj i (by omega) j (by omega) eq
  · intro i hi j hj
    simp only [putLast]
    by_cases a : i=n <;> by_cases b : j=n
    · subst i; subst j; simp [step]; intro h; have := nondeg h; omega
    · subst i
      simp only [ite_true,ite_false,b]
      rw [G.adj_comm, contacts j (by omega)]
      cases c <;> simp only [step,Bool.false_eq_true,false_and,or_false,true_and,and_true] <;> omega
    · subst j
      simp only [ite_true,ite_false,a]
      rw [contacts i (by omega)]
      cases c <;> simp only [step,Bool.false_eq_true,false_and,or_false,true_and,and_true] <;> omega
    · simp only [a,b,ite_false]
      rw [p.edge i (by omega) j (by omega)]
      cases c <;> simp [step]
      omega

def Longest (G : SimpleGraph V) (m : ℕ) : Prop := ∀ k g, Layout G k false g → k≤m

theorem must_meet_other_end {m f} (p : Layout G m false f) (maximal : Longest G m)
    {x : V} (out : x ∉ positions f m) (endEdge : G.Adj (f (m-1)) x)
    (inner : ∀ i<m, 0 < i → i+1<m → ¬G.Adj (f i) x) : G.Adj (f 0) x := by
  by_contra miss
  have extended := p.addLast out false (by simp) (fun i hi => by
    simp only [Bool.false_eq_true,false_and,or_false]
    constructor
    · intro e
      by_contra no
      by_cases h : i=0
      · exact miss (h ▸ e)
      · exact inner i hi (by omega) (by omega) e
    · intro h
      have eq : i=m-1 := by omega
      simpa only [eq] using endEdge)
  have := maximal _ _ extended
  omega

variable [Fintype V]

theorem longest_closes (hg : G.Connected) {m f} (p : Layout G m false f)
    (maximal : Longest G m) (five : 5≤m) (missing : ¬saving G 2) :
    ∃ x, Layout G (m+1) true (putLast f m x) := by
  let K := positions (fun i => f (1+i)) (m-2)
  have middle := p.pathPart 1 (m-2) (by omega) (.inl rfl)
  have linkedK : linked G K := middle.prefixLinked (by omega) le_rfl
  have middleMem (i : ℕ) (hi : 0 < i) (end' : i+1<m) : f i ∈ K := by
    exact mem_positions.mpr ⟨i-1,by omega,congrArg f (by omega : 1+(i-1)=i)⟩
  have domP (z : V) (hz : z ∈ positions f m) : covered G K z := by
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz
    by_cases left : i=0
    · subst i
      exact .inr ⟨f 1,middleMem 1 (by omega) (by omega),(p.consecutive (i:=0) (by omega)).symm⟩
    by_cases right : i=m-1
    · have eq : m-2+1=i := by omega
      exact .inr ⟨f (m-2),middleMem _ (by omega) (by omega),eq ▸ p.consecutive (by omega)⟩
    exact .inl (middleMem _ (by omega) (by omega))
  obtain ⟨col,hcol⟩ := p.bipartite (.inl rfl)
  have fail : ¬∀ z, covered G (positions f m) z → covered G K z := by
    intro safe
    apply missing
    exact extend_seed G hg (mem_positions.mpr ⟨0,by omega,rfl⟩ |> fun h => ⟨_,h⟩)
      hcol linkedK safe (by change (positions _ _).card+2 ≤ _; rw [middle.count,p.count]; omega)
  push Not at fail
  obtain ⟨x,hx,no⟩ := fail
  have out : x ∉ positions f m := fun h => no (domP x h)
  obtain ⟨z,hz,edge⟩ := hx.resolve_left out
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz
  have interior (j : ℕ) (_ : j<m) (hj : 0 < j) (end' : j+1<m) : ¬G.Adj (f j) x :=
    fun e => no (.inr ⟨_,middleMem j hj end',e⟩)
  have either : i=0 ∨ i=m-1 := by
    by_contra! h
    exact interior i hi (by omega) (by omega) edge
  have both : G.Adj (f 0) x ∧ G.Adj (f (m-1)) x := by
    rcases either with rfl | rfl
    · refine ⟨edge,?_⟩
      have out' : x ∉ positions (fun i => f (m-1-i)) m := by
        intro bad
        obtain ⟨j,hj,e⟩ := mem_positions.mp bad
        exact out (mem_positions.mpr ⟨_,by omega,e⟩)
      have back := must_meet_other_end p.reverse maximal out' (by simpa using edge)
        (fun j hj hp he => interior _ (by omega) (by omega) (by omega))
      simpa using back
    · exact ⟨must_meet_other_end p maximal out edge interior,edge⟩
  refine ⟨x,p.addLast out true (by omega) (fun j hj => ?_)⟩
  simp only [true_and]
  constructor
  · intro adj
    by_contra! h
    exact interior j hj (by omega) (by omega) adj
  · rintro (end' | rfl)
    · simpa only [(by omega : j=m-1)] using both.2
    · exact both.1

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def NoClaw (G : SimpleGraph V) : Prop :=
  ∀ o u v w, u ≠ v → u ≠ w → v ≠ w → G.Adj o u → G.Adj o v → G.Adj o w →
    G.Adj u v ∨ G.Adj u w ∨ G.Adj v w

theorem noClaw_of_missing [Fintype V] (hg : G.Connected) (missing : ¬saving G 2) : NoClaw G := by
  intro o u v w uv uw vw ou ov ow
  by_contra! bad
  obtain ⟨a,b,d⟩ := bad
  apply missing
  apply claw_saving G hg (a:=o) {u,v,w} (by simp [uv,uw,vw])
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  · intro x hx y hy e
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact e.ne rfl | contradiction | exact a e.symm | exact b e.symm | exact d e.symm

theorem shiftIndex_lt {n k i} (hk : k<n) (hi : i<n) : shiftIndex n k i<n := by
  unfold shiftIndex; split <;> omega

theorem positions_turn {n k : ℕ} (hk : k<n) (f : ℕ → V) :
    positions (fun i => f (shiftIndex n k i)) n = positions f n := by
  ext x
  simp only [mem_positions]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨_,shiftIndex_lt hk hi,h⟩
  · rintro ⟨i,hi,h⟩
    let j := if k ≤ i then i-k else n-k+i
    have lt : j<n := by dsimp [j]; split <;> omega
    have eq : shiftIndex n k j=i := by unfold shiftIndex j; split_ifs <;> omega
    exact ⟨j,lt,by simpa only [eq] using h⟩

theorem Layout.hasTwoNeighbors {n f} (p : Layout G n true f) (six : 6≤n)
    (claw : NoClaw G) {x : V} (out : x ∉ positions f n) (atZero : G.Adj x (f 0)) :
    G.Adj x (f 1) ∨ G.Adj x (f (n-1)) := by
  have diff (i : ℕ) (hi : i<n) : x ≠ f i :=
    fun h => out (mem_positions.mpr ⟨i,hi,h.symm⟩)
  have endEdge := (p.edge 0 (by omega) (n-1) (by omega)).mpr (by simp [step]; omega)
  have other : f 1 ≠ f (n-1) := fun e => by
    have := p.inj 1 (by omega) (n-1) (by omega) e; omega
  have h := claw (f 0) x (f 1) (f (n-1)) (diff _ (by omega)) (diff _ (by omega)) other
    atZero.symm (p.consecutive (i:=0) (by omega)) endEdge
  rcases h with h | h | h
  · exact .inl h
  · exact .inr h
  · have step' := (p.edge 1 (by omega) (n-1) (by omega)).mp h
    unfold step at step'; omega

theorem Layout.meetsMiddle {n f} (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G (n-1)) {x : V} (out : x ∉ positions f n)
    (contact : ∃ i < n, G.Adj (f i) x) :
    ∃ i < n, 0 < i ∧ i+1<n ∧ G.Adj (f i) x := by
  by_contra! none
  obtain ⟨i,hi,e⟩ := contact
  have first_or_last : i=0 ∨ i=n-1 := by
    by_contra! no
    exact none i hi (by omega) (by omega) e
  have impossible {g : ℕ → V} (q : Layout G n true g) (outside : x ∉ positions g n)
      (edge : G.Adj (g (n-1)) x)
      (miss : ∀ j<n, 0 < j → j+1<n → ¬G.Adj (g j) x) : False := by
    have path := q.pathPart 1 (n-1) (by omega) (.inr (by omega))
    have outside' : x ∉ positions (fun j => g (1+j)) (n-1) := by
      intro h; obtain ⟨j,hj,eq⟩ := mem_positions.mp h
      exact outside (mem_positions.mpr ⟨_,by omega,eq⟩)
    have extension := path.addLast outside' false (by simp) (fun j hj => by
      simp only [Bool.false_eq_true,false_and,or_false]
      constructor
      · intro adj
        by_contra neg
        exact miss _ (by omega) (by omega) (by omega) adj
      · intro eq
        simpa only [(by omega : 1+j=n-1)] using edge)
    have := maximal _ _ extension
    omega
  rcases first_or_last with rfl | rfl
  · have outside' : x ∉ positions (fun j => f (n-1-j)) n := by
      intro h; obtain ⟨j,hj,eq⟩ := mem_positions.mp h
      exact out (mem_positions.mpr ⟨_,by omega,eq⟩)
    exact impossible p.reverse outside' (by simpa using e)
      (fun j hj hp he => none _ (by omega) (by omega) (by omega))
  · exact impossible p out e none

theorem Layout.twoNonadjacent {n f} (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G (n-1)) (claw : NoClaw G) {x : V}
    (out : x ∉ positions f n) (touch : ∃ i<n, G.Adj x (f i)) :
    ∃ a ∈ positions f n, ∃ b ∈ positions f n, a≠b ∧ ¬G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
  obtain ⟨k,hk,ek⟩ := touch
  let g := fun i => f (shiftIndex n k i)
  have q : Layout G n true g := p.turn hk
  have setEq : positions g n = positions f n := positions_turn hk f
  have out' : x ∉ positions g n := setEq ▸ out
  have zero : G.Adj x (g 0) := by simpa [g,shiftIndex,hk] using ek
  have go {h : ℕ → V} (layout : Layout G n true h) (eqSet : positions h n = positions f n)
      (e0 : G.Adj x (h 0)) (eL : G.Adj x (h (n-1))) :
      ∃ a ∈ positions f n, ∃ b ∈ positions f n, a≠b ∧ ¬G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
    have hout : x ∉ positions h n := eqSet ▸ out
    obtain ⟨j,hj,lo,up,ej⟩ := layout.meetsMiddle six maximal hout ⟨0,by omega,e0.symm⟩
    have idx (i : ℕ) (lt : i<n) : h i ∈ positions f n := eqSet ▸ mem_positions.mpr ⟨i,lt,rfl⟩
    have pair (i : ℕ) (lt : i<n) (diff : j ≠ i) (non : ¬step n true j i) (ei : G.Adj x (h i)) :=
      And.intro (fun e : h j=h i => diff (layout.inj _ hj _ lt e))
        (And.intro (fun e => non ((layout.edge _ hj _ lt).mp e)) (And.intro ej.symm ei))
    by_cases h1 : j=1
    · exact ⟨_,idx j hj,_,idx (n-1) (by omega),pair _ (by omega) (by omega) (by unfold step; omega) eL⟩
    · exact ⟨_,idx j hj,_,idx 0 (by omega),pair _ (by omega) (by omega) (by unfold step; omega) e0⟩
  rcases q.hasTwoNeighbors six claw out' zero with next | prev
  · have turned := q.turn (k:=1) (by omega)
    exact go turned ((positions_turn (k:=1) (by omega) g).trans setEq)
      (by simpa [shiftIndex,show 1<n by omega] using next)
      (by simpa [shiftIndex,show n-1+1=n by omega] using zero)
  · exact go q setEq zero prev

theorem Layout.dominates [Fintype V] (hg : G.Connected) {n f} (p : Layout G n true f)
    (six : 6≤n) (maximal : Longest G (n-1)) (claw : NoClaw G) :
    ∀ y, covered G (positions f n) y := by
  intro y
  by_contra no
  have start : covered G (positions f n) (f 0) := .inl (mem_positions.mpr ⟨0,by omega,rfl⟩)
  obtain ⟨x,z,hx,hz,xz⟩ := crosses G hg start no
  have outside : x ∉ positions f n := fun h => hz (.inr ⟨_,h,xz⟩)
  obtain ⟨a,ha,ax⟩ := hx.resolve_left outside
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp ha
  obtain ⟨u,hu,v,hv,uv,miss,xu,xv⟩ := p.twoNonadjacent six maximal claw outside ⟨i,hi,ax.symm⟩
  have zu : z ≠ u := fun e => hz (.inl (e ▸ hu))
  have zv : z ≠ v := fun e => hz (.inl (e ▸ hv))
  rcases claw x z u v zu zv uv xz xu xv with h|h|h
  · exact hz (.inr ⟨u,hu,h.symm⟩)
  · exact hz (.inr ⟨v,hv,h.symm⟩)
  · exact miss h

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem Layout.trimmedCore (hg : G.Connected) {n f} (p : Layout G n true f)
    (six : 6≤n) (maximal : Longest G (n-1)) (claw : NoClaw G) :
    let K := positions (fun i => f (1+i)) (n-2)
    linked G K ∧ (∀ z, covered G K z) ∧ K.card=n-2 := by
  let K := positions (fun i => f (1+i)) (n-2)
  have q := p.pathPart 1 (n-2) (by omega) (.inr (by omega))
  have inside (i : ℕ) (lo : 0 < i) (up : i+1<n) : f i ∈ K :=
    mem_positions.mpr ⟨i-1,by omega,congrArg f (by omega : 1+(i-1)=i)⟩
  refine ⟨q.prefixLinked (by omega) le_rfl,?_,q.count⟩
  intro z
  by_cases hz : z ∈ positions f n
  · obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz
    by_cases left : i=0
    · subst i
      exact .inr ⟨_,inside 1 (by omega) (by omega),(p.consecutive (i:=0) (by omega)).symm⟩
    by_cases right : i=n-1
    · exact .inr ⟨_,inside (n-2) (by omega) (by omega),
        (by omega : n-2+1=i) ▸ p.consecutive (by omega)⟩
    exact .inl (inside _ (by omega) (by omega))
  obtain ⟨y,hy,edge⟩ := (p.dominates hg six maximal claw z).resolve_left hz
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hy
  obtain ⟨j,_,lo,up,e⟩ := p.meetsMiddle six maximal hz ⟨_,hi,edge⟩
  exact .inr ⟨_,inside j lo up,e⟩

theorem Layout.oddHole (hg : G.Connected) {n f} (p : Layout G n true f)
    (six : 6≤n) (maximal : Longest G (n-1)) (missing : ¬saving G 2) : n % 2=1 := by
  by_contra no
  obtain ⟨col,proper⟩ := p.bipartite (.inr (by omega))
  obtain ⟨conn,dom,count⟩ := p.trimmedCore hg six maximal (noClaw_of_missing hg missing)
  exact missing ⟨_,_,⟨col,proper⟩,conn,dom,by rw [count,p.count]; omega⟩

omit [Fintype V] in
theorem Layout.coreLower {n f} (p : Layout G n true f) (six : 6≤n)
    (missing : ¬saving G 2) {K : Finset V} (conn : linked G K)
    (dom : ∀ z, covered G K z) : n-2 ≤ K.card := by
  have path := p.pathPart 0 (n-1) (by omega) (.inr (by omega))
  obtain ⟨col,proper⟩ := path.bipartite (.inl rfl)
  by_contra no
  exact missing ⟨_,_,⟨col,proper⟩,conn,dom,by rw [path.count]; omega⟩

theorem extremal_hole (hg : G.Connected) (four : 4≤diam G) (missing : ¬saving G 2) :
    ∃ n f, 7≤n ∧ n % 2=1 ∧ Layout G n true f ∧ Longest G (n-1) ∧
      (∀ z, covered G (positions f n) z) ∧
      (∀ K, linked G K → (∀ z, covered G K z) → n-2≤K.card) := by
  obtain ⟨m,g,path,lower,maximal⟩ := longest_path hg
  obtain ⟨x,hole⟩ := longest_closes hg path maximal (by omega) missing
  have max' : Longest G (m+1-1) := by simpa [Longest] using maximal
  have odd := hole.oddHole hg (by omega) max' missing
  exact ⟨_,_,by omega,odd,hole,max',hole.dominates hg (by omega) max' (noClaw_of_missing hg missing),
    fun _ conn dom => hole.coreLower (by omega) missing conn dom⟩

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def incident (n i j : ℕ) : Prop := j=i ∨ j=i+1 ∨ i+1=n ∧ j=0

structure Caps (G : SimpleGraph V) (n : ℕ) (f a : ℕ → V) : Prop where
  outside : ∀ i<n, a i ∉ positions f n
  contact : ∀ i<n, ∀ j<n, G.Adj (a i) (f j) ↔ incident n i j

private theorem end_distinguishes {n i j k : ℕ} (six : 6≤n) (_hi : i<n) (hj : j<n)
    (hk : k<n) (ij : i≠j) (disj : ¬step n true i j) (next : step n true j k) :
    ∃ t<n, incident n j t ∧ ¬incident n i t ∧ ¬incident n k t := by
  simp [step] at disj next
  by_cases first : incident n k j
  · refine ⟨if j+1=n then 0 else j+1,?_,?_,?_,?_⟩ <;>
      unfold incident at * <;> split_ifs <;> simp_all <;> omega
  · exact ⟨j,hj,.inl rfl,by unfold incident; omega,first⟩

theorem Caps.injective {n f a} (h : Caps G n f a) (six : 6≤n) {i j : ℕ}
    (hi : i<n) (hj : j<n) (eq : a i=a j) : i=j := by
  have same (k : ℕ) (hk : k<n) : incident n i k ↔ incident n j k := by
    rw [← h.contact i hi k hk,← h.contact j hj k hk,eq]
  have x := (same i hi).mp (.inl rfl)
  have y := (same j hj).mpr (.inl rfl)
  unfold incident at x y
  omega

theorem Caps.chordPropagates {n f a} (h : Caps G n f a) (six : 6≤n)
    (claw : NoClaw G) (sides : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j))
    {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) (ij : i≠j) (ik : i≠k)
    (disj : ¬step n true i j) (next : step n true j k) (chord : G.Adj (a i) (a j)) :
    G.Adj (a i) (a k) := by
  obtain ⟨t,ht,tj,ti,tk⟩ := end_distinguishes six hi hj hk ij disj next
  have exterior (s : ℕ) (hs : s<n) : a s ≠ f t :=
    fun e => h.outside s hs (mem_positions.mpr ⟨t,ht,e.symm⟩)
  rcases claw (a j) (a i) (a k) (f t) (fun e => ik (h.injective six hi hk e))
    (exterior i hi) (exterior k hk) chord.symm (sides j hj k hk next) ((h.contact j hj t ht).mpr tj)
    with yes|bad|bad
  · exact yes
  · exact (ti ((h.contact i hi t ht).mp bad)).elim
  · exact (tk ((h.contact k hk t ht).mp bad)).elim

theorem shiftIndex_step {n k i j : ℕ} (hk : k<n) (hi : i<n) (hj : j<n) :
    step n true (shiftIndex n k i) (shiftIndex n k j) ↔ step n true i j := by
  simp [step,shiftIndex]; split_ifs <;> omega

theorem shiftIndex_eq {n k i j : ℕ} (_hk : k<n) (hi : i<n) (hj : j<n) :
    shiftIndex n k i = shiftIndex n k j ↔ i=j := by
  unfold shiftIndex; split_ifs <;> omega

theorem shiftIndex_onto {n k : ℕ} (hk : k<n) {t : ℕ} (ht : t<n) :
    ∃ i<n, shiftIndex n k i=t := by
  refine ⟨if k ≤ t then t-k else n-k+t,?_,?_⟩
  · split <;> omega
  · unfold shiftIndex; split_ifs <;> omega

private theorem flood {P : ℕ → Prop} {n : ℕ} (six : 6≤n)
    (seed : ∃ j, 2≤j ∧ j+2≤n ∧ P j)
    (grow : ∀ j, 2≤j → j+2≤n → P j → P (j-1) ∧ P (j+1)) :
    ∀ k, 1≤k → k<n → P k := by
  classical
  let j := Nat.find seed
  obtain ⟨lo,hi,start⟩ := Nat.find_spec seed
  change 2≤j at lo
  change j+2≤n at hi
  change P j at start
  have two : j=2 := by
    by_contra neg
    have smaller := Nat.find_min seed (m:=j-1) (by change j-1<j; omega)
    exact smaller ⟨by omega,by omega,(grow j lo hi start).1⟩
  have start' : P 2 := two ▸ start
  have forward (k : ℕ) (lo : 2≤k) (hi : k<n) : P k := by
    induction k,lo using Nat.le_induction with
    | base => exact start'
    | succ k lk ih => exact (grow k lk (by omega) (ih (by omega))).2
  intro k lk hk
  by_cases small : k=1
  · subst k; exact (grow 2 (by omega) (by omega) start').1
  · exact forward k (by omega) hk

private theorem chord_universal {n : ℕ} (six : 6≤n) {A : ℕ → ℕ → Prop}
    (grow : ∀ i<n, ∀ j<n, ∀ k<n, i≠j → i≠k → ¬step n true i j →
      step n true j k → A i j → A i k) {i j : ℕ} (hi : i<n) (hj : j<n)
    (ne : i≠j) (far : ¬step n true i j) (edge : A i j) :
    ∀ k<n, k≠i → A i k := by
  let s := shiftIndex n i
  have zero : s 0=i := by simp [s,shiftIndex,hi]
  have ss {u v : ℕ} (hu : u<n) (hv : v<n) : step n true (s u) (s v) ↔ step n true u v :=
    shiftIndex_step hi hu hv
  have eqs {u v : ℕ} (hu : u<n) (hv : v<n) : s u=s v ↔ u=v := shiftIndex_eq hi hu hv
  have small (t : ℕ) (ht : t<n) : s t<n := shiftIndex_lt hi ht
  obtain ⟨u,hu,eu⟩ := shiftIndex_onto hi hj
  change s u=j at eu
  have far' : ¬step n true 0 u := fun h => far (by simpa only [zero,eu] using (ss (by omega) hu).mpr h)
  have u0 : u≠0 := fun h => ne (by rw [← eu,h,zero])
  have seed : ∃ u, 2≤u ∧ u+2≤n ∧ A i (s u) := by
    simp [step] at far'
    exact ⟨u,by omega,by omega,eu ▸ edge⟩
  have around (t : ℕ) (low : 2≤t) (up : t+2≤n) (adj : A i (s t)) {v : ℕ}
      (hv : v<n) (pos : 0 < v) (next : step n true t v) : A i (s v) := by
    have tlt : t<n := by omega
    have diff (u : ℕ) (hu : u<n) (pos : 0 < u) : i ≠ s u := by
      rw [←zero]
      exact fun e => (by omega : 0≠u) ((eqs (by omega) hu).mp e)
    apply grow i hi (s t) (small t tlt) (s v) (small v hv) (diff t tlt (by omega)) (diff v hv pos)
    · rw [←zero]
      intro e
      have q := (ss (by omega) tlt).mp e
      simp [step] at q; omega
    · exact (ss tlt hv).mpr next
    · exact adj
  have full := flood six seed (fun t lo up adj =>
    ⟨around t lo up adj (by omega) (by omega) (by unfold step; omega),
     around t lo up adj (by omega) (by omega) (.inl rfl)⟩)
  intro k hk diff
  obtain ⟨v,hv,ev⟩ := shiftIndex_onto hi hk
  change s v=k at ev
  have vp : v≠0 := fun e => diff (by rw [←ev,e,zero])
  exact ev ▸ full v (by omega) hv

theorem Caps.clique {n f a} (h : Caps G n f a) (six : 6≤n) (claw : NoClaw G)
    (sides : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j))
    (remote : ∃ i<n, ∃ j<n, i≠j ∧ ¬step n true i j ∧ G.Adj (a i) (a j)) :
    ∀ i<n, ∀ j<n, i≠j → G.Adj (a i) (a j) := by
  obtain ⟨u,hu,v,hv,uv,far,e⟩ := remote
  let A := fun i j => G.Adj (a i) (a j)
  have prop := @chord_universal n six A (fun i hi j hj k hk => h.chordPropagates six claw sides hi hj hk)
  have allU := prop hu hv uv far e
  let w := shiftIndex n u 3
  have hw : w<n := shiftIndex_lt hu (by omega)
  have separated : u≠w ∧ ¬step n true u w := by
    dsimp [w,shiftIndex]; simp [step]; split_ifs <;> omega
  have allW := prop hw hu separated.1.symm
    (fun h => separated.2 (by unfold step at *; tauto))
    (allU w hw separated.1.symm).symm
  intro i hi j hj ne
  by_cases iu : i=u
  · subst i; exact allU j hj ne.symm
  by_cases iw : i=w
  · subst i; exact allW j hj ne.symm
  by_cases near : step n true i u
  · have farW : ¬step n true i w := by
      simp [step] at near
      dsimp [w,shiftIndex]; simp [step]; split_ifs <;> omega
    exact prop hi hw iw farW (allW i hi iw).symm j hj ne.symm
  · exact prop hi hu iu near (allU i hi iu).symm j hj ne.symm

theorem Caps.dominates {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n)
    (claw : NoClaw G) (dom : ∀ z, covered G (positions f n) z) :
    ∀ z, covered G (positions a n) z := by
  intro z
  by_contra miss
  have amem (i : ℕ) (hi : i<n) : a i ∈ positions a n := mem_positions.mpr ⟨i,hi,rfl⟩
  have noA (i : ℕ) (hi : i<n) : ¬G.Adj z (a i) := fun e => miss (.inr ⟨_,amem i hi,e.symm⟩)
  have notC : z ∉ positions f n := by
    intro hz
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz
    exact noA i hi ((h.contact i hi i hi).mpr (.inl rfl)).symm
  obtain ⟨v,hv,e⟩ := (dom z).resolve_left notC
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hv
  have prop (i j k : ℕ) (hi : i<n) (hj : j<n) (hk : k<n) (ei : G.Adj z (f i))
      (ij : step n true i j) (ki : incident n k i) (kj : ¬incident n k j) : G.Adj z (f j) := by
    have za : z≠a k := fun eq => miss (.inl (eq ▸ amem k hk))
    have zf : z≠f j := fun eq => notC (mem_positions.mpr ⟨j,hj,eq.symm⟩)
    have af : a k≠f j := fun eq => h.outside k hk (mem_positions.mpr ⟨j,hj,eq.symm⟩)
    rcases claw (f i) z (a k) (f j) za zf af ei.symm ((h.contact k hk i hi).mpr ki).symm
      ((p.edge i hi j hj).mpr ij) with bad|yes|bad
    · exact (noA k hk bad).elim
    · exact yes
    · exact (kj ((h.contact k hk j hj).mp bad)).elim
  have descend (t : ℕ) (ht : t<n) (edge : G.Adj z (f t)) : G.Adj z (f 0) := by
    induction t with
    | zero => exact edge
    | succ t ih => exact ih (by omega) (prop (t+1) t (t+1) ht (by omega) ht edge (.inr (.inl rfl))
        (.inl rfl) (by unfold incident; omega))
  have all (t : ℕ) (ht : t<n) : G.Adj z (f t) := by
    induction t with
    | zero => exact descend i hi e.symm
    | succ t ih =>
      let k := if t=0 then n-1 else t-1
      exact prop t (t+1) k (by omega) ht (by dsimp [k]; split <;> omega) (ih (by omega)) (.inl rfl)
        (by unfold incident k; split_ifs <;> simp_all <;> omega) (by unfold incident k; split_ifs <;> simp_all <;> omega)
  have noPair {i j : ℕ} (hi : i<n) (hj : j<n) (diff : i≠j) (non : ¬step n true i j) :
      f i≠f j ∧ ¬G.Adj (f i) (f j) :=
    ⟨fun eq => diff (p.inj i hi j hj eq),fun adj => non ((p.edge i hi j hj).mp adj)⟩
  have h02 := noPair (i:=0) (j:=2) (by omega) (by omega) (by omega) (by simp [step]; omega)
  have h04 := noPair (i:=0) (j:=4) (by omega) (by omega) (by omega) (by simp [step]; omega)
  have h24 := noPair (i:=2) (j:=4) (by omega) (by omega) (by omega) (by simp [step])
  exact (claw z _ _ _ h02.1 h04.1 h24.1 (all 0 (by omega)) (all 2 (by omega))
    (all 4 (by omega))).elim h02.2 (fun rest => rest.elim h04.2 h24.2)

theorem diameter_of_clique_core [Fintype V] (hg : G.Connected) {K : Finset V}
    (clique : ∀ x ∈ K, ∀ y ∈ K, x≠y → G.Adj x y) (dom : ∀ z, covered G K z) : diam G ≤ 3 := by
  have close (x : V) : ∃ a ∈ K, G.dist x a ≤ 1 := by
    rcases dom x with h | ⟨a,ha,ax⟩
    · exact ⟨x,h,by simp⟩
    · exact ⟨a,ha,le_of_eq (dist_eq_one_iff_adj.mpr ax.symm)⟩
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y _
  obtain ⟨a,ha,xa⟩ := close x
  obtain ⟨b,hb,yb⟩ := close y
  have ab : G.dist a b ≤ 1 := by
    by_cases eq : a=b
    · simp [eq]
    · exact le_of_eq (dist_eq_one_iff_adj.mpr (clique a ha b hb eq))
  have t : G.dist x y ≤ G.dist x a + G.dist a y := hg.dist_triangle
  have t' : G.dist a y ≤ G.dist a b + G.dist b y := hg.dist_triangle
  rw [G.dist_comm (u:=b) (v:=y)] at t'
  omega

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

private def label (f a : ℕ → V) : ℕ ⊕ ℕ → V := Sum.elim f a
private def index : ℕ ⊕ ℕ → ℕ := Sum.elim id id

private def labelEdge (n : ℕ) (A : ℕ → ℕ → Prop) : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop
  | .inl i, .inl j => step n true i j
  | .inl i, .inr j => incident n j i
  | .inr i, .inl j => incident n i j
  | .inr i, .inr j => A i j

private theorem capPath {n m f a} (p : Layout G n true f) (caps : Caps G n f a)
    (six : 6≤n) (A : ℕ → ℕ → Prop) (rel : ∀ i<n, ∀ j<n, G.Adj (a i) (a j) ↔ A i j)
    (g : ℕ → ℕ ⊕ ℕ) (valid : ∀ i<m, index (g i)<n)
    (inj : ∀ i<m, ∀ j<m, g i=g j → i=j)
    (edge : ∀ i<m, ∀ j<m, labelEdge n A (g i) (g j) ↔ step m false i j) :
    Layout G m false (fun i => label f a (g i)) := by
  have apart (i j : ℕ) (hi : i<n) (hj : j<n) : a i ≠ f j :=
    fun e => caps.outside i hi (mem_positions.mpr ⟨j,hj,e.symm⟩)
  constructor
  · intro i hi j hj e
    have gi := valid i hi
    have gj := valid j hj
    apply inj i hi j hj
    cases ei : g i with
    | inl u =>
      cases ej : g j with
      | inl v =>
        simp [ei,ej,index,label] at gi gj e
        exact congrArg Sum.inl (p.inj u gi v gj e)
      | inr v =>
        simp [ei,ej,index,label] at gi gj e
        exact (apart v u gj gi e.symm).elim
    | inr u =>
      cases ej : g j with
      | inl v =>
        simp [ei,ej,index,label] at gi gj e
        exact (apart u v gi gj e).elim
      | inr v =>
        simp [ei,ej,index,label] at gi gj e
        exact congrArg Sum.inr (caps.injective six gi gj e)
  · intro i hi j hj
    rw [← edge i hi j hj]
    have gi := valid i hi
    have gj := valid j hj
    cases ei : g i <;> cases ej : g j <;> simp [ei,ej,index,label,labelEdge] at gi gj ⊢
    · exact p.edge _ gi _ gj
    · rw [G.adj_comm]; exact caps.contact _ gj _ gi
    · exact caps.contact _ gi _ gj
    · exact rel _ gi _ gj

theorem Caps.turn {n f a} (h : Caps G n f a) {k} (hk : k<n) :
    Caps G n (fun i => f (shiftIndex n k i)) (fun i => a (shiftIndex n k i)) := by
  constructor
  · intro i hi
    rw [positions_turn hk]
    exact h.outside _ (shiftIndex_lt hk hi)
  · intro i hi j hj
    rw [h.contact _ (shiftIndex_lt hk hi) _ (shiftIndex_lt hk hj)]
    unfold incident shiftIndex
    split_ifs <;> omega

private def openLabels (n i : ℕ) : ℕ ⊕ ℕ :=
  if i=0 then .inr 0 else if i=n then .inr 1 else .inl (if i=1 then 0 else n+1-i)

theorem Caps.firstEdge {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G n) : G.Adj (a 0) (a 1) := by
  by_contra miss
  have back : ¬G.Adj (a 1) (a 0) := fun e => miss e.symm
  have made := capPath (m:=n+1) p h six (fun i j => G.Adj (a i) (a j)) (fun _ _ _ _ => Iff.rfl)
    (openLabels n) (by
      intro i hi; unfold openLabels; split_ifs <;> simp [index] <;> omega)
    (by
      intro i hi j hj eq
      unfold openLabels at eq; split_ifs at eq <;> simp_all <;> omega)
    (by
      intro i hi j hj
      unfold openLabels
      split_ifs <;> simp [labelEdge,step,incident,miss,back] <;> omega)
  have := maximal _ _ made
  omega

theorem Caps.sides {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G n) : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j) := by
  have next (i : ℕ) (hi : i<n) : G.Adj (a i) (a (if i+1=n then 0 else i+1)) := by
    have e := (h.turn hi).firstEdge (p.turn hi) six maximal
    have e0 : shiftIndex n i 0=i := by simp [shiftIndex,hi]
    have e1 : shiftIndex n i 1=(if i+1=n then 0 else i+1) := by
      unfold shiftIndex; split_ifs <;> omega
    simpa only [e0,e1] using e
  intro i hi j hj s
  have either : j=(if i+1=n then 0 else i+1) ∨ i=(if j+1=n then 0 else j+1) := by
    simp [step] at s
    split_ifs <;> omega
  rcases either with e|e
  · rw [e]; exact next i hi
  · rw [e]; exact (next j hj).symm

private def doubleLabels (i : ℕ) : ℕ ⊕ ℕ :=
  if i=0 then .inr 0 else if i=3 then .inr 2 else if i=4 then .inr 3
  else .inl (if i≤2 then i else i-1)

theorem Caps.remote {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G n) :
    ∃ i<n, ∃ j<n, i≠j ∧ ¬step n true i j ∧ G.Adj (a i) (a j) := by
  by_contra! no
  have rel (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) :
      G.Adj (a i) (a j) ↔ step n true i j := by
    refine ⟨fun e => ?_,h.sides p six maximal i hi j hj⟩
    by_contra miss
    exact no i hi j hj (fun eq => e.ne (congrArg a eq)) miss e
  have made := capPath (m:=n+1) p h six (step n true) rel doubleLabels (by
      intro i hi; unfold doubleLabels; split_ifs <;> simp [index] <;> omega)
    (by
      intro i hi j hj eq
      unfold doubleLabels at eq; split_ifs at eq <;> simp_all <;> omega)
    (by
      intro i hi j hj
      unfold doubleLabels
      split_ifs <;> simp [labelEdge,step,incident] <;> omega)
  have := maximal _ _ made
  omega

theorem Caps.shortDiameter [Fintype V] {n f a} (h : Caps G n f a) (p : Layout G n true f)
    (six : 6≤n) (maximal : Longest G n) (hg : G.Connected) (claw : NoClaw G)
    (dom : ∀ z, covered G (positions f n) z) : diam G ≤ 3 := by
  apply diameter_of_clique_core hg (K:=positions a n) _ (h.dominates p six claw dom)
  intro x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_positions.mp hy
  exact h.clique six claw (h.sides p six maximal) (h.remote p six maximal) i hi j hj
    (fun e => ne (congrArg a e))

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def oneLabel (f : ℕ → V) (x : V) : Option ℕ → V
  | none => x
  | some i => f i

def oneEdge (n : ℕ) (H : ℕ → Prop) : Option ℕ → Option ℕ → Prop
  | none, none => False
  | some i, none => H i
  | none, some j => H j
  | some i, some j => step n true i j

theorem Layout.splice {n f} (p : Layout G n true f) {x : V} (out : x ∉ positions f n)
    (H : ℕ → Prop) (contacts : ∀ i<n, G.Adj x (f i) ↔ H i)
    (m : ℕ) (c : Bool) (g : ℕ → Option ℕ) (valid : ∀ i<m, ∀ j, g i=some j → j<n)
    (inj : ∀ i<m, ∀ j<m, g i=g j → i=j)
    (edges : ∀ i<m, ∀ j<m, oneEdge n H (g i) (g j) ↔ step m c i j) :
    Layout G m c (fun i => oneLabel f x (g i)) := by
  have fresh (i : ℕ) (hi : i<n) : x≠f i := fun e => out (mem_positions.mpr ⟨i,hi,e.symm⟩)
  constructor
  · intro i hi j hj e
    apply inj i hi j hj
    cases ei : g i <;> cases ej : g j <;> simp [ei,ej,oneLabel] at e ⊢
    · exact (fresh _ (valid j hj _ ej) e).elim
    · exact (fresh _ (valid i hi _ ei) e.symm).elim
    · exact p.inj _ (valid i hi _ ei) _ (valid j hj _ ej) e
  · intro i hi j hj
    rw [←edges i hi j hj]
    cases ei : g i <;> cases ej : g j <;> simp [oneLabel,oneEdge]
    · exact contacts _ (valid j hj _ ej)
    · rw [G.adj_comm]; exact contacts _ (valid i hi _ ei)
    · exact p.edge _ (valid i hi _ ei) _ (valid j hj _ ej)

private def shortLabels (i : ℕ) : Option ℕ :=
  if i=1 then none else some (if i=0 then 0 else i+1)

private theorem capEnds {m g} (q : Layout G m true g) (six : 6≤m) (claw : NoClaw G)
    (dom : ∀ z, covered G (positions g m) z)
    (lower : ∀ K, linked G K → (∀ z, covered G K z) → m-1≤K.card) :
    ∃ z, z ∉ positions g m ∧ ∀ i<m, G.Adj z (g i) ↔ i=0 ∨ i+1=m := by
  let K := positions (fun i => g (1+i)) (m-2)
  have inner := q.pathPart 1 (m-2) (by omega) (.inr (by omega))
  have conn : linked G K := inner.prefixLinked (by omega) le_rfl
  have size : K.card=m-2 := inner.count
  have miss : ¬∀ z, covered G K z := by intro h; have := lower K conn h; omega
  obtain ⟨z,no⟩ := not_forall.mp miss
  have inside (i : ℕ) (lo : 0 < i) (up : i+1<m) : g i ∈ K :=
    mem_positions.mpr ⟨i-1,by omega,congrArg g (by omega : 1+(i-1)=i)⟩
  have notTouch (i : ℕ) (lo : 0 < i) (up : i+1<m) : ¬G.Adj z (g i) :=
    fun e => no (.inr ⟨_,inside i lo up,e.symm⟩)
  have out : z ∉ positions g m := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp h
    by_cases first : i=0
    · subst i
      exact no (.inr ⟨_,inside 1 (by omega) (by omega),(q.consecutive (i:=0) (by omega)).symm⟩)
    by_cases last : i=m-1
    · exact no (.inr ⟨_,inside (m-2) (by omega) (by omega),
        (by omega : m-2+1=i) ▸ q.consecutive (by omega)⟩)
    exact no (.inl (inside _ (by omega) (by omega)))
  obtain ⟨v,hv,vz⟩ := (dom z).resolve_left out
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hv
  have where' : i=0 ∨ i=m-1 := by
    by_contra! h
    exact notTouch i (by omega) (by omega) vz.symm
  have both : G.Adj z (g 0) ∧ G.Adj z (g (m-1)) := by
    rcases where' with rfl|rfl
    · exact ⟨vz.symm,(q.hasTwoNeighbors six claw out vz.symm).resolve_left (notTouch 1 (by omega) (by omega))⟩
    · let k := m-1
      have hk : k<m := by dsimp [k]; omega
      have hk0 : shiftIndex m k 0=m-1 := by simp [shiftIndex,k,show m-1<m by omega]
      have hk1 : shiftIndex m k 1=0 := by unfold shiftIndex k; split <;> omega
      have hkL : shiftIndex m k (m-1)=m-2 := by unfold shiftIndex k; split <;> omega
      have out' : z ∉ positions (fun j => g (shiftIndex m k j)) m := by rwa [positions_turn hk]
      have either := (q.turn hk).hasTwoNeighbors six claw out' (by simpa only [hk0] using vz.symm)
      simp only [hk1,hkL] at either
      exact ⟨either.resolve_right (notTouch _ (by omega) (by omega)),vz.symm⟩
  refine ⟨z,out,fun i hi => ⟨fun e => ?_,?_⟩⟩
  · by_contra! h
    exact notTouch i (by omega) (by omega) e
  · rintro (rfl|eq)
    · exact both.1
    · simpa only [(by omega : i=m-1)] using both.2

theorem caps_exist {m g} (q : Layout G m true g) (six : 6≤m) (claw : NoClaw G)
    (dom : ∀ z, covered G (positions g m) z)
    (lower : ∀ K, linked G K → (∀ z, covered G K z) → m-1≤K.card) : ∃ a, Caps G m g a := by
  have each (i : ℕ) (hi : i<m) :
      ∃ z, z ∉ positions g m ∧ ∀ j<m, G.Adj z (g j) ↔ incident m i j := by
    let k := if i+1=m then 0 else i+1
    have hk : k<m := by dsimp [k]; split <;> omega
    have eq := positions_turn hk g
    obtain ⟨z,out,contacts⟩ := capEnds (q.turn hk) six claw (fun z => eq ▸ dom z) lower
    refine ⟨z,eq ▸ out,fun j hj => ?_⟩
    obtain ⟨u,hu,eu⟩ := shiftIndex_onto hk hj
    have h := contacts u hu
    rw [eu] at h
    rw [h,← eu]
    unfold incident shiftIndex k
    split_ifs <;> omega
  let a := fun i => if hi : i<m then (each i hi).choose else g 0
  exact ⟨a,fun i hi => by simpa [a,hi] using (each i hi).choose_spec.1,
    fun i hi j hj => by simpa [a,hi] using (each i hi).choose_spec.2 j hj⟩

theorem no_four_contacts [Fintype V] (hg : G.Connected) (four : 4≤diam G)
    {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n)
    (contacts : ∀ j<n, G.Adj x (f j) ↔ j<4) : False := by
  let m := n-1
  let g := fun i => oneLabel f x (shortLabels i)
  have q : Layout G m true g := p.splice out (· < 4) contacts m true shortLabels
    (by intro i hi j e; unfold shortLabels at e; dsimp [m] at hi; split_ifs at e <;> simp_all <;> omega)
    (by intro i hi j hj e; unfold shortLabels at e; dsimp [m] at hi hj; split_ifs at e <;> simp_all)
    (by intro i hi j hj; unfold shortLabels m at *; split_ifs <;> simp [oneEdge,step] <;> omega)
  have claw := noClaw_of_missing hg missing
  have kept (j : ℕ) (hj : j<n) (one : j≠1) (two : j≠2) : f j ∈ positions g m := by
    refine mem_positions.mpr ⟨if j=0 then 0 else j-1,?_,?_⟩
    · dsimp [m]; split <;> omega
    · dsimp [g,shortLabels]; split_ifs <;> simp_all [oneLabel] <;> congr 1 <;> omega
  have member : x ∈ positions g m := mem_positions.mpr ⟨1,by dsimp [m]; omega,by simp [g,shortLabels,oneLabel]⟩
  have dom (z : V) : covered G (positions g m) z := by
    by_cases hz : z ∈ positions f n
    · obtain ⟨j,hj,rfl⟩ := mem_positions.mp hz
      by_cases e : j=1 ∨ j=2
      · exact .inr ⟨x,member,(contacts _ hj).mpr (by omega)⟩
      · exact .inl (kept j hj (by tauto) (by tauto))
    obtain ⟨u,hu,uz⟩ := (p.dominates hg (by omega) maximal claw z).resolve_left hz
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp hu
    obtain ⟨v,hv,w,hw,diff,non,zv,zw⟩ := p.twoNonadjacent (by omega) maximal claw hz ⟨i,hi,uz.symm⟩
    obtain ⟨j,hj,rfl⟩ := mem_positions.mp hv
    obtain ⟨k,hk,rfl⟩ := mem_positions.mp hw
    by_cases first : j≠1 ∧ j≠2
    · exact .inr ⟨_,kept _ hj first.1 first.2,zv.symm⟩
    have second : k≠1 ∧ k≠2 := by
      by_contra! neg
      have ne : j≠k := fun e => diff (congrArg f e)
      exact non ((p.edge _ hj _ hk).mpr (by unfold step; omega))
    exact .inr ⟨_,kept _ hk second.1 second.2,zw.symm⟩
  have six : 6≤m := by dsimp [m]; omega
  obtain ⟨a,cap⟩ := caps_exist q six claw dom (fun K conn hd => by
    have lower := p.coreLower (by omega) missing conn hd
    dsimp [m]; omega)
  have upper := cap.shortDiameter q six maximal hg claw dom
  omega

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def successor (n i : ℕ) := if i+1=n then 0 else i+1
def predecessor (n i : ℕ) := if i=0 then n-1 else i-1

theorem Layout.noIsolated {n f} (p : Layout G n true f) (six : 6≤n) (claw : NoClaw G)
    {x : V} (out : x ∉ positions f n) {i : ℕ} (hi : i<n) (hit : G.Adj x (f i)) :
    G.Adj x (f (successor n i)) ∨ G.Adj x (f (predecessor n i)) := by
  have out' : x ∉ positions (fun j => f (shiftIndex n i j)) n := by rwa [positions_turn hi]
  have e0 : shiftIndex n i 0=i := by simp [shiftIndex,hi]
  have e1 : shiftIndex n i 1=successor n i := by unfold shiftIndex successor; split_ifs <;> omega
  have eL : shiftIndex n i (n-1)=predecessor n i := by unfold shiftIndex predecessor; split_ifs <;> omega
  have h := (p.turn hi).hasTwoNeighbors six claw out' (by simpa only [e0] using hit)
  simpa only [e1,eL] using h

theorem Layout.threeContacts {n f} (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G (n-1)) (claw : NoClaw G) {x : V} (out : x ∉ positions f n)
    (touch : ∃ i<n, G.Adj x (f i)) :
    ∃ i<n, ∃ j<n, ∃ k<n, i≠j ∧ i≠k ∧ j≠k ∧ G.Adj x (f i) ∧ G.Adj x (f j) ∧ G.Adj x (f k) := by
  obtain ⟨u,hu,v,hv,diff,non,xu,xv⟩ := p.twoNonadjacent six maximal claw out touch
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_positions.mp hv
  have choose (k : ℕ) (hk : k<n) (ep : step n true i k) (xk : G.Adj x (f k)) :=
    let edge := (p.edge i hi k hk).mpr ep
    And.intro (fun e : i=k => edge.ne (congrArg f e))
      (And.intro (fun e : j=k => non (e ▸ edge)) xk)
  refine ⟨i,hi,j,hj,?_⟩
  have ij : i≠j := fun e => diff (congrArg f e)
  rcases p.noIsolated six claw out hi xu with h|h
  · have k := choose (successor n i) (by unfold successor; split <;> omega)
      (by unfold successor; split <;> simp [step]; omega) h
    exact ⟨_,by unfold successor; split <;> omega,ij,k.1,k.2.1,xu,xv,k.2.2⟩
  · have k := choose (predecessor n i) (by unfold predecessor; split <;> omega)
      (by unfold predecessor; split <;> simp [step] <;> omega) h
    exact ⟨_,by unfold predecessor; split <;> omega,ij,k.1,k.2.1,xu,xv,k.2.2⟩

theorem Layout.noIndependentContacts {n f} (p : Layout G n true f) (claw : NoClaw G)
    {x : V} {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n)
    (ij : i≠j ∧ ¬step n true i j) (ik : i≠k ∧ ¬step n true i k)
    (jk : j≠k ∧ ¬step n true j k)
    (xi : G.Adj x (f i)) (xj : G.Adj x (f j)) (xk : G.Adj x (f k)) : False := by
  have pair {a b : ℕ} (ha : a<n) (hb : b<n) (h : a≠b ∧ ¬step n true a b) :
      f a≠f b ∧ ¬G.Adj (f a) (f b) :=
    ⟨fun e => h.1 (p.inj _ ha _ hb e),fun e => h.2 ((p.edge _ ha _ hb).mp e)⟩
  have u := pair hi hj ij
  have v := pair hi hk ik
  have w := pair hj hk jk
  exact (claw x _ _ _ u.1 v.1 w.1 xi xj xk).elim u.2 (fun h => h.elim v.2 w.2)

theorem contact_start {n : ℕ} (P : ℕ → Prop) (hit : ∃ i<n, P i) (blank : ∃ i<n, ¬P i) :
    ∃ i<n, P i ∧ ¬P (predecessor n i) := by
  by_contra! closed
  have descend {i j : ℕ} (hi : i<n) (hj : j ≤ i) (pi : P i) : P j := by
    induction i with
    | zero =>
      have eq : j=0 := by omega
      exact eq ▸ pi
    | succ i ih =>
      by_cases e : j=i+1
      · exact e ▸ pi
      · have next := closed (i+1) hi pi
        exact ih (by omega) (by omega) (by simpa [predecessor] using next)
  obtain ⟨i,hi,pi⟩ := hit
  obtain ⟨j,hj,pj⟩ := blank
  have zero := descend hi (Nat.zero_le _) pi
  have last := closed 0 (by omega) zero
  exact pj (descend (i:=n-1) (by omega) (by omega) (by simpa [predecessor] using last))

theorem no_two_pairs [Fintype V] (hg : G.Connected) (four : 4≤diam G) {n f}
    (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n) {j : ℕ}
    (lo : 3≤j) (hi : j+2<n)
    (contacts : ∀ t<n, G.Adj x (f t) ↔ t=0 ∨ t=1 ∨ t=j ∨ t=j+1) : False := by
  let K := positions (fun i => f (3+i)) (n-4)
  have inner := p.pathPart 3 (n-4) (by omega) (.inr (by omega))
  have kept (i : ℕ) (low : 3 ≤ i) (up : i+1<n) : f i ∈ K :=
    mem_positions.mpr ⟨i-3,by omega,congrArg f (by omega : 3+(i-3)=i)⟩
  have xj := (contacts j (by omega)).mpr (by tauto)
  have conn := linked_insert G (K:=K) (inner.prefixLinked (by omega) le_rfl)
    (show covered G K x from .inr ⟨_,kept j lo (by omega),xj.symm⟩)
  have claw := noClaw_of_missing hg missing
  have dom (z : V) : covered G (insert x K) z := by
    by_contra no
    have zx : z≠x := fun e => no (.inl (mem_insert.mpr (.inl e)))
    have zmiss : ¬G.Adj z x := fun e => no (.inr ⟨x,mem_insert_self _ _,e.symm⟩)
    have outz : z ∉ positions f n := by
      intro h
      obtain ⟨i,ii,rfl⟩ := mem_positions.mp h
      by_cases left : i=0 ∨ i=1
      · exact zmiss ((contacts _ ii).mpr (by omega)).symm
      by_cases isTwo : i=2
      · subst i
        exact no (.inr ⟨f 3,mem_insert_of_mem (kept 3 (by omega) (by omega)),
          (p.consecutive (i:=2) (by omega)).symm⟩)
      by_cases last : i+1=n
      · have eq : n-2+1=i := by omega
        exact no (.inr ⟨_,mem_insert_of_mem (kept (n-2) (by omega) (by omega)),eq ▸ p.consecutive (by omega)⟩)
      exact no (.inl (mem_insert_of_mem (kept i (by omega) (by omega))))
    have confined (i : ℕ) (ii : i<n) (edge : G.Adj z (f i)) : i≤2 ∨ i=n-1 := by
      by_contra! h
      exact no (.inr ⟨_,mem_insert_of_mem (kept i (by omega) (by omega)),edge.symm⟩)
    obtain ⟨v,hv,vz⟩ := (p.dominates hg (by omega) maximal claw z).resolve_left outz
    obtain ⟨i,ii,rfl⟩ := mem_positions.mp hv
    obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,eu,ev,ew⟩ :=
      p.threeContacts (by omega) maximal claw outz ⟨i,ii,vz.symm⟩
    have cu := confined u hu eu
    have cv := confined v hv ev
    have cw := confined w hw ew
    have allThree (a b : ℕ) (ha : ¬G.Adj z (f a)) (hb : ¬G.Adj z (f b)) :
        u≠a ∧ v≠a ∧ w≠a ∧ u≠b ∧ v≠b ∧ w≠b := by
      exact ⟨fun e => ha (e ▸ eu),fun e => ha (e ▸ ev),fun e => ha (e ▸ ew),
        fun e => hb (e ▸ eu),fun e => hb (e ▸ ev),fun e => hb (e ▸ ew)⟩
    have e0 : G.Adj z (f 0) := by
      by_contra neg
      have last : ¬G.Adj z (f (n-1)) := by
        intro e
        have r := p.noIsolated (by omega) claw outz (by omega : n-1<n) e
        have h0 : successor n (n-1)=0 := by unfold successor; split <;> omega
        have hl : predecessor n (n-1)=n-2 := by unfold predecessor; split <;> omega
        rw [h0,hl] at r; have which := confined _ (by omega) (r.resolve_left neg); omega
      have forb := allThree _ _ neg last
      omega
    have e1 : G.Adj z (f 1) := by
      by_contra neg
      have two : ¬G.Adj z (f 2) := by
        intro e
        have r := p.noIsolated (by omega) claw outz (by omega : 2<n) e
        have h3 : successor n 2=3 := by unfold successor; split <;> omega
        rw [h3,show predecessor n 2=1 by rfl] at r
        have which := confined _ (by omega) (r.resolve_right neg); omega
      have forb := allThree _ _ neg two
      omega
    have flank (a b : ℕ) (ha : a<n) (hb : b<n) (za : G.Adj z (f a))
        (xa : G.Adj x (f a)) (ab : step n true a b) (xb : ¬G.Adj x (f b)) : G.Adj z (f b) := by
      have zb : z≠f b := fun e => outz (mem_positions.mpr ⟨_,hb,e.symm⟩)
      have xfb : x≠f b := fun e => out (mem_positions.mpr ⟨_,hb,e.symm⟩)
      exact ((claw (f a) z x (f b) zx zb xfb za.symm xa.symm ((p.edge _ ha _ hb).mpr ab)).resolve_left zmiss).resolve_right xb
    have eL := flank 0 (n-1) (by omega) (by omega) e0 ((contacts _ (by omega)).mpr (by omega))
      (by simp [step]; omega) (fun e => by have := (contacts _ (by omega)).mp e; omega)
    have e2 := flank 1 2 (by omega) (by omega) e1 ((contacts _ (by omega)).mpr (by omega))
      (.inl rfl) (fun e => by have := (contacts _ (by omega)).mp e; omega)
    let k := n-1
    have hk : k<n := by dsimp [k]; omega
    apply no_four_contacts hg four (p.turn hk) seven maximal missing (x:=z)
      (by rwa [positions_turn hk])
    intro t ht
    have below := shiftIndex_lt hk ht
    constructor
    · intro e
      have inside := confined _ below e
      unfold shiftIndex k at inside
      split_ifs at inside <;> omega
    · intro small
      have labels : shiftIndex n k t=n-1 ∨ shiftIndex n k t=0 ∨ shiftIndex n k t=1 ∨ shiftIndex n k t=2 := by
        unfold shiftIndex k; split_ifs <;> omega
      rcases labels with cut|cut|cut|cut <;> simpa only [cut] using (by first | exact eL | exact e0 | exact e1 | exact e2)
  have lower := p.coreLower (by omega) missing conn dom
  have up := card_insert_le x K
  have size : K.card=n-4 := inner.count
  omega

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def TripleContact (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (x : V) :=
  ∃ k<n, ∀ i<n, G.Adj x (f i) ↔ i=k ∨ step n true i k

private theorem normalized_triple (hg : G.Connected) (four : 4≤diam G)
    {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n)
    (zero : G.Adj x (f 0)) (last : ¬G.Adj x (f (n-1))) :
    ∀ i<n, G.Adj x (f i) ↔ i<3 := by
  let hit := fun i => G.Adj x (f i)
  have claw := noClaw_of_missing hg missing
  have one := (p.hasTwoNeighbors (by omega) claw out zero).resolve_right last
  have tail {j k : ℕ} (jp : 2≤j) (separated : j+2≤k) (kl : k+1<n) (ej : hit j) : ¬hit k :=
    fun ek => p.noIndependentContacts claw (i:=0) (j:=j) (k:=k) (by omega) (by omega) (by omega)
      (by simp [step]; omega) (by simp [step]; omega) (by simp [step]; omega) zero ej ek
  by_cases two : hit 2
  · have cap (k : ℕ) (hk : k<n) (ek : hit k) : k<4 := by
      have nlast : k≠n-1 := fun e => last (e ▸ ek)
      by_contra neg
      exact tail (j:=2) (by omega) (by omega) (by omega) two ek
    have three : ¬hit 3 := by
      intro e3
      apply no_four_contacts hg four p seven maximal missing out
      intro k hk
      refine ⟨cap k hk,fun h => ?_⟩
      have val : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
      rcases val with rfl|rfl|rfl|rfl <;> assumption
    intro k hk
    constructor
    · intro ek
      have h := cap k hk ek
      have ne : k≠3 := fun e => three (e ▸ ek)
      omega
    · intro small
      have val : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases val with rfl|rfl|rfl <;> assumption
  · obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,eu,ev,ew⟩ :=
      p.threeContacts (by omega) maximal claw out ⟨0,by omega,zero⟩
    have seed : ∃ j, 3≤j ∧ j<n ∧ hit j := by
      by_contra! none
      have low (t : ℕ) (ht : t<n) (et : hit t) : t≤1 := by
        have ne : t≠2 := fun e => two (e ▸ et)
        by_contra no; exact none t (by omega) ht et
      have := low u hu eu
      have := low v hv ev
      have := low w hw ew
      omega
    let j := Nat.find seed
    have hj : 3≤j ∧ j<n ∧ hit j := Nat.find_spec seed
    have minimal (t : ℕ) (lt : t<j) (lb : 3≤t) (ht : t<n) : ¬hit t :=
      fun e => Nat.find_min seed lt ⟨lb,ht,e⟩
    have previous : ¬hit (j-1) := by
      by_cases eq : j-1=2
      · simpa only [eq] using two
      · exact minimal _ (by omega) (by omega) (by omega)
    have jl : j+1<n := by
      have ne : j≠n-1 := fun eq => last (eq ▸ hj.2.2)
      omega
    have ej1 : hit (j+1) := by
      have eq := p.noIsolated (by omega) claw out hj.2.1 hj.2.2
      simpa [successor,predecessor,show j+1≠n by omega,show j≠0 by omega,previous,hit] using eq
    have room : j+2<n := by
      have neq : j+1≠n-1 := fun e => last (e ▸ ej1)
      omega
    exfalso
    apply no_two_pairs hg four p seven maximal missing out hj.1 room
    intro k hk
    constructor
    · intro ek
      by_contra! neg
      have notLast : k≠n-1 := fun e => last (e ▸ ek)
      by_cases before : k<j
      · have ne : k≠2 := fun e => two (e ▸ ek)
        exact minimal k before (by omega) hk ek
      · exact tail (j:=j) (by omega) (by omega) (by omega) hj.2.2 ek
    · rintro (rfl|rfl|rfl|rfl) <;> first | exact zero | exact one | exact hj.2.2 | exact ej1

theorem all_triples (hg : G.Connected) (four : 4≤diam G) {n f} (p : Layout G n true f)
    (seven : 7≤n) (maximal : Longest G (n-1)) (missing : ¬saving G 2) {x : V}
    (out : x ∉ positions f n) : TripleContact G n f x := by
  let hit := fun i => G.Adj x (f i)
  have claw := noClaw_of_missing hg missing
  obtain ⟨y,hy,yx⟩ := (p.dominates hg (by omega) maximal claw x).resolve_left out
  obtain ⟨j,hj,rfl⟩ := mem_positions.mp hy
  have blank : ∃ i<n, ¬hit i := by
    by_contra! all
    exact p.noIndependentContacts claw (i:=0) (j:=2) (k:=4) (by omega) (by omega) (by omega)
      (by simp [step]; omega) (by simp [step]; omega) (by simp [step])
      (all 0 (by omega)) (all 2 (by omega)) (all 4 (by omega))
  obtain ⟨k,hk,ek,miss⟩ := contact_start hit ⟨j,hj,yx.symm⟩ blank
  let s := shiftIndex n k
  have zero : s 0=k := by simp [s,shiftIndex,hk]
  have last : s (n-1)=predecessor n k := by unfold s shiftIndex predecessor; split_ifs <;> omega
  have turn := normalized_triple hg four (p.turn hk) seven maximal missing
    (x:=x) (by rwa [positions_turn hk]) (by change G.Adj x (f (s 0)); rw [zero]; exact ek)
    (by change ¬G.Adj x (f (s (n-1))); rw [last]; exact miss)
  refine ⟨s 1,shiftIndex_lt hk (by omega),fun i hi => ?_⟩
  obtain ⟨u,hu,eq⟩ := shiftIndex_onto hk hi
  rw [← eq,turn u hu,shiftIndex_eq hk hu (by omega),shiftIndex_step hk hu (by omega)]
  simp [step]; omega

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def contactIndices (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (z : V) :=
  (range n).filter fun i => G.Adj z (f i)

theorem TripleContact.count {n f z} (h : TripleContact G n f z) (seven : 7≤n) :
    (contactIndices G n f z).card=3 := by
  obtain ⟨k,hk,hits⟩ := h
  let u := predecessor n k
  let v := successor n k
  have eq : contactIndices G n f z={k,u,v} := by
    ext i
    simp only [contactIndices,mem_filter,mem_range,mem_insert,mem_singleton]
    by_cases hi : i<n
    · rw [hits i hi]
      unfold u v predecessor successor
      simp [step,hi]; split_ifs <;> omega
    · unfold u v predecessor successor
      split_ifs <;> omega
  have distinct : k≠u ∧ k≠v ∧ u≠v := by
    unfold u v predecessor successor; split_ifs <;> omega
  rw [eq]
  simp [distinct.1,distinct.2.1,distinct.2.2]

def near (G : SimpleGraph V) (x y : V) := x=y ∨ G.Adj x y

theorem near_comm (x y : V) : near G x y ↔ near G y x :=
  or_congr eq_comm (G.adj_comm x y)

private theorem replaced {n f} (p : Layout G n true f) {x : V} (out : x ∉ positions f n)
    {k : ℕ} (hk : k<n) (hit : ∀ i<n, G.Adj x (f i) ↔ i=k ∨ step n true i k) :
    Layout G n true (fun i => if i=k then x else f i) := by
  have diff (i : ℕ) (hi : i<n) : f i ≠ x := fun e => out (mem_positions.mpr ⟨i,hi,e⟩)
  constructor
  · intro i hi j hj e
    split_ifs at e with u v v
    · omega
    · exact (diff j hj e.symm).elim
    · exact (diff i hi e).elim
    · exact p.inj _ hi _ hj e
  · intro i hi j hj
    by_cases ei : i=k <;> by_cases ej : j=k
    · subst i; subst j
      simpa using (p.edge k hk k hk)
    · subst i; simp only [ite_true,ej,ite_false]
      rw [hit _ hj]
      simp [ej,step]; tauto
    · subst j; simp only [ite_true,ei,ite_false]
      rw [G.adj_comm,hit _ hi]; simp [ei]
    · simp only [ei,ej,ite_false]; exact p.edge _ hi _ hj

structure CycleClasses (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (index : V → ℕ) : Prop where
  bound : ∀ x, index x<n
  sectionIndex : ∀ i<n, index (f i)=i
  relation : ∀ x y, near G x y ↔ index x=index y ∨ step n true (index x) (index y)

theorem cycle_classes [Fintype V] (hg : G.Connected) (four : 4≤diam G) {n f}
    (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) : ∃ index, CycleClasses G n f index := by
  have assign (x : V) : ∃ k<n, (x ∈ positions f n → x=f k) ∧
      ∀ z, near G z x ↔ near G z (f k) := by
    by_cases base : x ∈ positions f n
    · obtain ⟨k,hk,rfl⟩ := mem_positions.mp base
      exact ⟨k,hk,fun _ => rfl,fun _ => Iff.rfl⟩
    obtain ⟨k,hk,hit⟩ := all_triples hg four p seven maximal missing base
    let g := fun i => if i=k then x else f i
    have q : Layout G n true g := replaced p base hk hit
    have xk := (hit k hk).mpr (.inl rfl)
    refine ⟨k,hk,fun bad => (base bad).elim,fun z => ?_⟩
    by_cases zx : z=x
    · subst z
      exact ⟨fun _ => .inr xk,fun _ => .inl rfl⟩
    by_cases zj : z ∈ positions f n
    · obtain ⟨j,hj,rfl⟩ := mem_positions.mp zj
      unfold near
      rw [G.adj_comm (v:=x),hit _ hj,p.edge _ hj _ hk]
      constructor
      · rintro (bad|e|e)
        · exact (zx bad).elim
        · exact .inl (congrArg f e)
        · exact .inr e
      · rintro (e|e)
        · exact .inr (.inl (p.inj _ hj _ hk e))
        · exact .inr (.inr e)
    have zk : z≠f k := fun e => zj (mem_positions.mpr ⟨k,hk,e.symm⟩)
    have outg : z ∉ positions g n := by
      intro h
      obtain ⟨i,hi,e⟩ := mem_positions.mp h
      dsimp [g] at e; split at e
      · exact zx e.symm
      · exact zj (mem_positions.mpr ⟨_,hi,e⟩)
    let A := contactIndices G n f z
    let B := contactIndices G n g z
    have counts : A.card=B.card :=
      ((all_triples hg four p seven maximal missing zj).count seven).trans
        ((all_triples hg four q seven maximal missing outg).count seven).symm
    have same : A.erase k = B.erase k := by
      ext i
      by_cases eq : i=k
      · simp [eq]
      · simp [A,B,contactIndices,g,eq]
    have eqMem : k ∈ A ↔ k ∈ B := by
      by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [ha,hb]
      · have cnt := card_erase_add_one ha
        rw [same,erase_eq_of_notMem hb] at cnt; omega
      · have cnt := card_erase_add_one hb
        rw [←same,erase_eq_of_notMem ha] at cnt; omega
    simpa [A,B,contactIndices,g,near,hk,zx,zk] using eqMem.symm
  let index := fun x => (assign x).choose
  have rep (x : V) := (assign x).choose_spec
  have hb (x : V) : index x<n := (rep x).1
  have hs (i : ℕ) (hi : i<n) : index (f i)=i :=
    p.inj _ (hb _) _ hi ((rep (f i)).2.1 (mem_positions.mpr ⟨i,hi,rfl⟩)).symm
  refine ⟨index,hb,hs,fun x y => ?_⟩
  calc
    near G x y ↔ near G x (f (index y)) := (rep y).2.2 x
    _ ↔ near G (f (index y)) x := near_comm _ _
    _ ↔ near G (f (index y)) (f (index x)) := (rep x).2.2 _
    _ ↔ near G (f (index x)) (f (index y)) := near_comm _ _
    _ ↔ _ := by
      unfold near
      rw [p.edge _ (hb _) _ (hb _)]
      exact or_congr ⟨p.inj _ (hb _) _ (hb _),congrArg f⟩ Iff.rfl

end SquarePeriphery

end

noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def unshift (n k i : ℕ) := if k ≤ i then i-k else n-k+i

theorem CycleClasses.turn {n f idx} (C : CycleClasses G n f idx) {k} (hk : k<n) :
    CycleClasses G n (fun i => f (shiftIndex n k i)) (fun x => unshift n k (idx x)) := by
  have bound (i : ℕ) (hi : i<n) : unshift n k i<n := by unfold unshift; split <;> omega
  have inv (i : ℕ) (hi : i<n) : shiftIndex n k (unshift n k i)=i := by
    unfold shiftIndex unshift; split_ifs <;> omega
  refine ⟨fun x => bound _ (C.bound x),fun i hi => ?_,fun x y => ?_⟩
  · rw [C.sectionIndex _ (shiftIndex_lt hk hi)]
    unfold unshift shiftIndex; split_ifs <;> omega
  · rw [C.relation]
    rw [←shiftIndex_eq hk (bound _ (C.bound x)) (bound _ (C.bound y)),
      ←shiftIndex_step hk (bound _ (C.bound x)) (bound _ (C.bound y)),
      inv _ (C.bound x),inv _ (C.bound y)]

private theorem edge_along {n f idx} (C : CycleClasses G n f idx) (hg : G.Connected) {x : V}
    (zero : idx x=0) (d : ℕ → ℕ) (d0 : d 0=0) (bounds : ∀ i<n, d i<n)
    (stepper : ∀ i, i+1<n → step n true (d i) (d (i+1))) :
    ∀ t, 0 < t → t<n → ∀ y, idx y=d t → G.dist x y ≤ t := by
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro _ ht y hy
    have cap {z : V} (hz : idx z=d t) : G.dist z y ≤ 1 := by
      rcases (C.relation z y).mpr (.inr (by rw [hz,hy]; exact stepper _ ht)) with eq | e
      · simp [eq]
      · exact le_of_eq (dist_eq_one_iff_adj.mpr e)
    by_cases base : t=0
    · subst t; exact cap (zero.trans d0.symm)
    · let z := f (d t)
      have hz : idx z=d t := C.sectionIndex _ (bounds _ (by omega))
      have middle := ih (by omega) (by omega) z hz
      have last := cap hz
      have tri : G.dist x y ≤ G.dist x z + G.dist z y := hg.dist_triangle
      omega

private def height (n i : ℕ) := min i (n-i)

private theorem height_walk {n f idx} (C : CycleClasses G n f idx) {u v : V} (p : G.Walk u v) :
    height n (idx v) ≤ height n (idx u) + p.length := by
  induction p with
  | nil => simp
  | @cons a b c e q ih =>
    have inc : height n (idx b) ≤ height n (idx a)+1 := by
      have rel := (C.relation a b).mp (.inr e)
      have ba := C.bound a
      have bb := C.bound b
      simp [step] at rel
      unfold height; omega
    rw [Walk.length_cons]; omega

private theorem zero_ecc [Fintype V] {n f idx} (C : CycleClasses G n f idx) (seven : 7≤n)
    (hg : G.Connected) (x : V) (zero : idx x=0) : ecc G x=n/2 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro y _
    let j := idx y
    have hj : j<n := C.bound y
    by_cases same : j=0
    · rcases (C.relation x y).mpr (.inl (zero.trans same.symm)) with eq|e
      · simp [eq]
      · rw [dist_eq_one_iff_adj.mpr e]; omega
    by_cases short : j≤n/2
    · have ub := edge_along C hg zero id rfl (fun _ hi => hi) (fun _ _ => .inl rfl)
        j (by omega) hj y rfl
      omega
    · let d := fun i => if i=0 then 0 else n-i
      have stepper (i : ℕ) (hi : i+1<n) : step n true (d i) (d (i+1)) := by
        by_cases iz : i=0
        · subst i
          exact Or.inr (Or.inr ⟨rfl,.inl ⟨by simp [d],by simp [d]; omega⟩⟩)
        · apply Or.inr ∘ Or.inl
          simp [d,iz]; omega
      have ub := edge_along C hg zero d (by simp [d]) (fun i hi => by dsimp [d]; split <;> omega)
        stepper (n-j) (by omega) (by omega) y (by change j=d (n-j); dsimp [d]; split <;> omega)
      omega
  · let v := f (n/2)
    have hv : idx v=n/2 := C.sectionIndex _ (by omega)
    obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x v
    have lower := height_walk C p
    rw [hp,hv,zero] at lower
    have upper := dist_le_ecc G x v
    unfold height at lower
    omega

theorem CycleClasses.selfCentered [Fintype V] {n f idx} (C : CycleClasses G n f idx) (seven : 7≤n)
    (hg : G.Connected) : selfCentered G := by
  have constant (x : V) : ecc G x=n/2 := zero_ecc (C.turn (C.bound x)) seven hg x
    (by simp [unshift])
  intro x
  apply le_antisymm (ecc_le_diam _ _)
  exact Finset.sup_le (fun y _ => le_of_eq ((constant y).trans (constant x).symm))

theorem extremal_selfCentered [Fintype V] (hg : G.Connected) (four : 4≤diam G)
    (missing : ¬saving G 2) : selfCentered G := by
  obtain ⟨n,f,seven,_,p,maximal,_,_⟩ := extremal_hole hg four missing
  obtain ⟨idx,classes⟩ := cycle_classes hg four p seven maximal missing
  exact classes.selfCentered seven hg

theorem conjecture182_witness [Fintype V] [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected) :
    leafBipartiteBound G (rhs G) :=
  conjecture_of_structure G hg (extremal_selfCentered hg)

end SquarePeriphery

end

open SimpleGraph

namespace PeripheralSquareBridge

theorem ecc_eq {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (x : V) :
    SquarePeriphery.ecc G x = (G.eccent x).toNat := by
  classical
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite x
  have hn : G.eccent x ≠ ⊤ := by
    rw [← hy]
    exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hc x y)
  apply le_antisymm
  · apply Finset.sup_le
    intro z _
    exact ENat.toNat_le_toNat SimpleGraph.edist_le_eccent hn
  · rw [← hy]
    exact SquarePeriphery.dist_le_ecc G x y

theorem diam_eq {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hc : G.Connected) : SquarePeriphery.diam G = G.diam := by
  classical
  have hn : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hc
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    rw [ecc_eq G hc]
    exact ENat.toNat_le_toNat SimpleGraph.eccent_le_ediam hn
  · obtain ⟨x, hx⟩ := G.exists_eccent_eq_ediam_of_finite
    change G.ediam.toNat ≤ SquarePeriphery.diam G
    rw [← hx, ← ecc_eq G hc]
    exact SquarePeriphery.ecc_le_diam G x

end PeripheralSquareBridge

theorem Conjectures.WrittenOnTheWall.PeripheralSquareDiameter : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
      let L := sSup {m : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
        (Finset.univ.filter (fun v : V => T.degree v = 1)).card = m}
      let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
      let Q := fun v : V => (Finset.univ.filter (fun w : V => v ≠ w ∧ G.dist v w ≤ 2)).card
      let R := fun v : V => ((G.eccent v).toNat + 1) / 2
      ∀ v : V, (∀ w : V, R w ≤ R v) → Q v + G.diam ≤ L + b) := by
  intro V _ _ _ G _ hc
  classical
  intro L b Q R v hv
  have hper : v ∈ SquarePeriphery.peripheral (SquarePeriphery.square G) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply le_antisymm (SquarePeriphery.ecc_le_diam _ _)
    apply Finset.sup_le
    intro w _
    rw [SquarePeriphery.ecc_square G hc, SquarePeriphery.ecc_square G hc,
      PeripheralSquareBridge.ecc_eq G hc, PeripheralSquareBridge.ecc_eq G hc]
    exact hv w
  have hQ : Q v = (SquarePeriphery.square G).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext w
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    change (v ≠ w ∧ G.dist v w ≤ 2) ↔ (0 < G.dist v w ∧ G.dist v w ≤ 2)
    constructor
    · exact fun h => ⟨hc.pos_dist_of_ne h.1, h.2⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun e => by subst w; simpa using h, h'⟩
  obtain ⟨T, hTG, hT, P, ⟨f, hf⟩, hbound⟩ := SquarePeriphery.conjecture182_witness G hc
  have hL : SquarePeriphery.leafCount T ≤ L := by
    apply le_csSup _ (show ∃ U : SimpleGraph V, U ≤ G ∧ U.IsTree ∧
      (Finset.univ.filter (fun x : V => U.degree x = 1)).card = SquarePeriphery.leafCount T
        from ⟨T, hTG, hT, rfl⟩)
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨U, _, _, rfl⟩
    exact Finset.card_le_univ _
  have hcolor : (G.induce (P : Set V)).Colorable 2 := by
    let C : (G.induce (P : Set V)).Coloring Bool :=
      SimpleGraph.Coloring.mk (fun x => f x.val) (fun {x y} h => hf x x.property y y.property h)
    simpa using C.colorable
  have hb : P.card ≤ b := by
    apply le_csSup _ (show ∃ S : Finset V, S.card = P.card ∧
      (G.induce (S : Set V)).Colorable 2 from ⟨P, rfl, hcolor⟩)
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨S, rfl, _⟩
    exact Finset.card_le_univ _
  have hdeg := Finset.le_sup (f := fun x => (SquarePeriphery.square G).degree x) hper
  have hd := PeripheralSquareBridge.diam_eq G hc
  change (SquarePeriphery.peripheral (SquarePeriphery.square G)).sup
      (fun x => (SquarePeriphery.square G).degree x) + SquarePeriphery.diam G ≤
        SquarePeriphery.leafCount T + P.card at hbound
  rw [hQ]
  omega


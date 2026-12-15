import Conjectures.Erdos.P556.GraphBridge
import Conjectures.Erdos.P556.GraphPartition
import Conjectures.Erdos.P556.OddProfile
import Conjectures.Erdos.P556.Pentagon1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- Marked
section
namespace Erdos556.Eight
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cycle_eight {v a b c d e f g : V}
    (nd : [v,a,b,c,d,e,f,g].Nodup)
    (va : G.Adj v a) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ef : G.Adj e f) (fg : G.Adj f g) (gv : G.Adj g v) :
    cycleGraph 8 ⊑ G := by
  let w : Fin 8 → V := [v,a,b,c,d,e,f,g].get
  have step : ∀ i : Fin 8, G.Adj (w i) (w (next i)) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨va, ab, bc, cd, de, ef, fg, gv, fun i => Fin.elim0 i⟩
  refine ⟨⟨⟨w,?_⟩,fun {_ _} eq => nd.get_inj_iff.mp eq⟩⟩
  intro i j ij
  rcases (cycleGraph_adj_iff_next (by decide : 2 ≤ 8) i j).mp ij with rfl | rfl
  · exact (step j).symm
  · exact step i

variable [DecidableEq V] [DecidableRel G.Adj]

def common (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a b : V) :=
  B.filter (fun z => G.Adj a z ∧ G.Adj b z)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pick {B : Finset V} {a b : V} (mark : 3 ≤ (common G B a b).card) (u w : V) :
    ∃ z ∈ B, G.Adj a z ∧ G.Adj b z ∧ z ≠ u ∧ z ≠ w := by
  have sm := card_insert_le u ({w} : Finset V)
  rw [card_singleton] at sm
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,w} : Finset V).card < (common G B a b).card by omega)
  obtain ⟨hz,az,bz⟩ := mem_filter.mp hz
  simp at ne
  exact ⟨z,hz,az,bz,ne⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem marked_no_path {v : V} {A B : Finset V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ a ∈ A, G.Adj v a)
    (sep : Disjoint A B) (out : v ∉ B)
    {a b c d : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (nd : [a,b,c,d].Nodup)
    (ab : 3 ≤ (common G B a b).card)
    (bc : 3 ≤ (common G B b c).card)
    (cd : 3 ≤ (common G B c d).card) : False := by
  obtain ⟨x,hx,ax,bx,_,_⟩ := pick ab v v
  obtain ⟨y,hy,by',cy,yx,_⟩ := pick bc x x
  obtain ⟨z,hz,cz,dz,zx,zy⟩ := pick cd x y
  have av := (star a ha).ne
  have bv := (star b hb).ne
  have cv := (star c hc).ne
  have dv := (star d hd).ne
  have aB := disjoint_left.mp sep ha
  have bB := disjoint_left.mp sep hb
  have cB := disjoint_left.mp sep hc
  have dB := disjoint_left.mp sep hd
  apply free
  apply cycle_eight _ (star a ha) ax bx.symm by' cy.symm cz dz.symm (star d hd).symm
  simp at nd ⊢
  grind (splits := 64)

end Erdos556.Eight
end

-- OddRepair
section
namespace Erdos556.Repair

variable {m : Nat} {c : Coloring m} {r : Color}
variable {C X A B : List (Vertex m)} {x : Vertex m}
variable {F : List (List (Vertex m))}

def ValidChunk (c : Coloring m) (r : Color) (C A : List (Vertex m)) : Prop :=
  ∃ h : A ≠ [], A.head h ∈ C ∧ A.getLast h ∈ C ∧
    A.IsChain (fun a b => c.color a b = r)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem distinctReps (f : List (Vertex m) → Vertex m)
    (h : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A) : (F.map f).Nodup := by
  induction F with
  | nil => simp
  | cons A F ih =>
    rw [List.flatten_cons,List.nodup_append] at h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2.1 (fun B hb => hf B (by simp [hb]))⟩
    intro he
    obtain ⟨B,hB,e⟩ := List.mem_map.mp he
    exact h.2.2 _ (hf A (by simp)) _
      (List.mem_flatten.mpr ⟨B,hB,hf B (by simp [hB])⟩) e.symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem chooseChunk (f : List (Vertex m) → Vertex m)
    (hn : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A ∧ f A ∈ C)
    {N : List (Vertex m)} (nd : N.Nodup) (ns : N ⊆ C)
    (size : C.length < F.length + N.length) :
    ∃ A G, F.Perm (A :: G) ∧ f A ∈ N := by
  by_contra! h
  have dis : ∀ a ∈ F.map f, ∀ b ∈ N, a ≠ b := by
    intro a ha b hb e
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact h A _ (List.perm_cons_erase hA) (e.symm ▸ hb)
  have hd := List.nodup_append.mpr
    ⟨distinctReps f hn (fun A hA => (hf A hA).1), nd, dis⟩
  have ss : F.map f ⊆ C := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact (hf A hA).2
  have le := hd.length_le_of_subset (List.append_subset.mpr ⟨ss,ns⟩)
  simp only [List.length_append,List.length_map] at le
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem mergeChunk (ha : ValidChunk c r C A) (hb : ValidChunk c r C B)
    (left : c.color x (A.getLast?.getD x) = r)
    (right : c.color x (B.head?.getD x) = r) :
    ValidChunk c r C (A ++ x :: B) := by
  obtain ⟨na,fa,_,ca⟩ := ha
  obtain ⟨nb,_,lb,cb⟩ := hb
  have nx : x :: B ≠ [] := by simp
  refine ⟨by simp,by rw [List.head_append_of_ne_nil na]; exact fa,
    by rw [List.getLast_append_of_ne_nil _ nx,List.getLast_cons nb]; exact lb,?_⟩
  refine List.isChain_append.mpr ⟨ca,List.isChain_cons.mpr ⟨?_,cb⟩,?_⟩
  · simpa [List.head?_eq_some_head nb] using right
  · simp only [List.getLast?_eq_some_getLast na,Option.getD_some] at left
    simpa [List.getLast?_eq_some_getLast na] using (c.symmetric _ x).trans left

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem insertOutsiders
    (nd : (X ++ C).Nodup)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      X.length + 1 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    ∃ F : List (List (Vertex m)), F.flatten.Perm (X ++ C) ∧
      F.length + X.length = C.length ∧ ∀ A ∈ F, ValidChunk c r C A := by
  induction X with
  | nil =>
    refine ⟨C.map (fun a => [a]),?_,by simp,?_⟩
    · have e : (C.map fun a => [a]).flatten = C := by
        clear nd near
        induction C with
        | nil => rfl
        | cons a C ih => simp [ih]
      rw [e,List.nil_append]
    · intro A hA
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
      exact ⟨by simp, by simpa, by simpa, by simp⟩
  | cons x X ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    obtain ⟨F,perm,len,valid⟩ := ih nd.2 (by
      intro z hz
      obtain ⟨N,d,s,n,col⟩ := near z (List.mem_cons_of_mem _ hz)
      exact ⟨N,d,s,by simp only [List.length_cons] at n; omega,col⟩)
    obtain ⟨N,ndN,sub,nlen,col⟩ := near x (by simp)
    rw [List.length_cons] at nlen
    have ndF := perm.symm.nodup nd.2
    obtain ⟨A,G,p,qa⟩ := chooseChunk (fun L => L.getLast?.getD x) ndF (by
      intro L hL
      obtain ⟨ne,_,last,_⟩ := valid L hL
      simpa [List.getLast?_eq_some_getLast ne] using And.intro (List.getLast_mem ne) last)
      ndN sub (by omega)
    have ndG : G.flatten.Nodup :=
      (List.nodup_append.mp (List.flatten_cons ▸ (p.flatten.nodup ndF))).2.1
    have validG : ∀ A ∈ G, ValidChunk c r C A :=
      fun D hd => valid D (p.mem_iff.mpr (List.mem_cons_of_mem _ hd))
    have lg := p.length_eq
    rw [List.length_cons] at lg
    obtain ⟨B,H,q,qb⟩ := chooseChunk (fun L => L.head?.getD x) ndG (by
      intro L hL
      obtain ⟨ne,first,_,_⟩ := validG L hL
      simpa [List.head?_eq_some_head ne] using And.intro (List.head_mem ne) first)
      ndN sub (by omega)
    have lh := q.length_eq
    rw [List.length_cons] at lh
    refine ⟨(A ++ x :: B) :: H,?_,by simp only [List.length_cons]; omega,?_⟩
    · have via := (p.trans (q.cons A)).flatten.symm.trans perm
      simp only [List.flatten_cons] at via ⊢
      rw [List.append_assoc,List.cons_append,List.cons_append]
      exact List.perm_middle.trans (via.cons x)
    · intro D hD
      rcases List.mem_cons.mp hD with e | h
      · subst D
        exact mergeChunk (valid A (p.mem_iff.mpr (by simp)))
          (validG B (q.mem_iff.mpr (by simp))) (col _ qa) (col _ qb)
      · exact validG D (q.mem_iff.mpr (List.mem_cons_of_mem _ h))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem joinChunks
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : F.flatten.Nodup) (nf : F ≠ [])
    (valid : ∀ A ∈ F, ValidChunk c r C A) :
    ValidChunk c r C F.flatten := by
  induction F with
  | nil => contradiction
  | cons A F ih =>
    have ha := valid A (by simp)
    rw [List.flatten_cons] at nd ⊢
    by_cases e : F = []
    · simpa [e] using ha
    obtain ⟨na,fa,la,ca⟩ := ha
    obtain ⟨_,ndF,dis⟩ := List.nodup_append.mp nd
    obtain ⟨nb,fb,lb,cb⟩ := ih ndF e (fun B hb => valid B (List.mem_cons_of_mem _ hb))
    refine ⟨by simp [na],by rw [List.head_append_of_ne_nil na]; exact fa,
      by rw [List.getLast_append_of_ne_nil _ nb]; exact lb,?_⟩
    refine List.isChain_append.mpr ⟨ca,cb,?_⟩
    simpa [List.getLast?_eq_some_getLast na,List.head?_eq_some_head nb] using
      clique _ la _ fb (dis _ (List.getLast_mem na) _ (List.head_mem nb))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem closeChunk
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : A.Nodup) (len : 2 ≤ A.length) (valid : ValidChunk c r C A) :
    HasMonoCycle c A.length := by
  obtain ⟨ne,first,last,chain⟩ := valid
  refine ⟨fun i => A[i.val],r,fun i j e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  change c.color A[i.val] A[(next i).val] = r
  by_cases h : i.val + 1 < A.length
  · simp only [next_val_of_lt h]
    exact List.isChain_iff_getElem.mp chain _ h
  · have hi : i.val = A.length - 1 := by omega
    have he : (next i).val = 0 := next_val_of_last (by omega)
    have memlast : A[i.val] ∈ C := by
      rw [List.getLast_eq_getElem] at last
      simpa only [hi] using last
    have memfirst : A[(next i).val] ∈ C := by
      rw [List.head_eq_getElem] at first
      simpa only [he] using first
    exact clique _ memlast _ memfirst (fun eq =>
      (next_ne_self len i) (Fin.ext ((List.getElem_inj nd).mp eq.symm)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem repairedInsertion {k d : Nat} (hk : 1 ≤ k)
    (size : C.length + d = 2*k) (count : X.length = d+1)
    (nd : (X ++ C).Nodup)
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      d + 2 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨F,p,_,v⟩ := insertOutsiders nd (c := c) (r := r) (by
    rw [count]; exact near)
  have eq : F.flatten.length = 2*k+1 := by
    rw [p.length_eq,List.length_append]
    omega
  have ne : F ≠ [] := by
    intro e
    simp [e] at eq
  have good := joinChunks clique (p.symm.nodup nd) ne v
  rw [← eq]
  exact closeChunk clique (p.symm.nodup nd) (by omega) good

end Erdos556.Repair
end

-- FiveSide
section
namespace Erdos556.Five
def bit (r x : Color) : Bool := decide (x.val = (r.val + 1) % 3)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bit_inj : ∀ (r x y : Color), x ≠ r → y ≠ r → bit r x = bit r y → x = y := by
  decide

abbrev Edge := Fin 9 → Fin 9 → Bool

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem boolCycle (e : Edge) (s : ∀ x y, e x y = e y x) :
    ∃ (p : Fin 5 → Fin 9) (k : Bool), Function.Injective p ∧
      ∀ i, e (p i) (p (next i)) = k := by
  classical
  let G : Bool → SimpleGraph (Fin 9) := fun k => {
    Adj := fun x y => x ≠ y ∧ e x y = k
    symm := ⟨fun x y h => ⟨h.1.symm, (s y x).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have mono : ∃ k, (SimpleGraph.cycleGraph 5).IsContained (G k) := by
    by_contra no
    have free (k : Bool) : ¬ (SimpleGraph.cycleGraph 5).IsContained (G k) :=
      fun h => no ⟨k, h⟩
    apply Erdos556C5.ramsey_c5_2color_9 (free true) (free false)
      (S := Finset.univ) (by simp)
    intro x _ y _ h
    cases he : e x y
    · exact Or.inr ⟨h, he⟩
    · exact Or.inl ⟨h, he⟩
  obtain ⟨k, ⟨f⟩⟩ := mono
  refine ⟨f, k, f.injective, fun i => ?_⟩
  exact (f.toHom.map_adj ((cycleGraph_adj_iff_next (by decide : 2 ≤ 5) i (next i)).mpr
    (.inr rfl))).2

end Erdos556.Five
end

-- Density
section
namespace Erdos556.Core

def whole (m : Nat) : Mask m := fun _ => true

variable {m : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem count_whole (c : Coloring m) (r : Color) :
    e c r (whole m) = (edges c r).length :=
  List.countP_eq_length.mpr (fun _ _ => rfl)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem partition (c : Coloring m) (L : List (Fin m × Fin m)) :
    let count := fun r : Color =>
      L.countP fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)
    count 0 + count 1 + count 2 = L.countP (fun p => decide (p.1 < p.2)) := by
  dsimp only
  induction L with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    have point :
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 0 then 1 else 0 : Nat) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 1 then 1 else 0) +
        (if p.1 < p.2 ∧ c.color p.1 p.2 = 2 then 1 else 0) =
        (if p.1 < p.2 then 1 else 0) := by
      have colors : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
      rcases colors (c.color p.1 p.2) with hr | hr | hr <;> simp [hr]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem colour_total (c : Coloring 33) :
    e c 0 (whole 33) + e c 1 (whole 33) + e c 2 (whole 33) = 528 := by
  simp only [count_whole, edges, ← List.countP_eq_length_filter]
  rw [partition]
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem nine (c : Coloring 33) :
    ∃ r B, 176 ≤ e c r (whole 33) ∧ 44 ≤ phi c r 4 (whole 33) ∧
      Optimal c r 4 (Bip c r) B ∧ (0 < size B → 4 * size B < e c r B) := by
  have dense : ∃ r, 176 ≤ e c r (whole 33) := by
    have total := colour_total c
    by_cases h0 : 176 ≤ e c 0 (whole 33)
    · exact ⟨0, h0⟩
    by_cases h1 : 176 ≤ e c 1 (whole 33)
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨r, hr⟩ := dense
  obtain ⟨B, opt, pos⟩ := bip_core c r 4
  refine ⟨r, B, hr, ?_, opt, pos⟩
  have sz : size (whole 33) = 33 :=
    (List.countP_eq_length.mpr (fun _ _ => rfl)).trans List.length_finRange
  unfold phi
  rw [sz]
  omega

end Erdos556.Core
end

-- ColourCount
section
namespace Erdos556

variable {m B : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Coloring.sum_colour_edges (c : Coloring m) :
    (∑ k : Color, (c.colourGraph k).edgeFinset.card) = m.choose 2 := by
  let E := fun k => (c.colourGraph k).edgeFinset
  obtain ⟨cover, separated⟩ := c.isCompletePartition
  have hd : (↑(Finset.univ : Finset Color) : Set Color).PairwiseDisjoint E := by
    intro k _ l _ hkl
    exact SimpleGraph.disjoint_edgeFinset.mpr (separated hkl)
  have hu : Finset.univ.biUnion E = (⊤ : SimpleGraph (Vertex m)).edgeFinset := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [cover, SimpleGraph.iSup_adj]
  calc
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hd).symm
    _ = m.choose 2 := by
      rw [hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem exists_colour_above (c : Coloring m) (hB : 3 * B < m.choose 2) :
    ∃ k, B < (c.colourGraph k).edgeFinset.card := by
  by_contra h
  apply (not_le.mpr hB)
  rw [← c.sum_colour_edges]
  calc
    _ ≤ ∑ _k : Color, B := Finset.sum_le_sum fun k _ => le_of_not_gt fun hk => h ⟨k, hk⟩
    _ = 3 * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Erdos556
end

-- PPDCExist
section
namespace Erdos556.PPDC.Dual
open Finset
variable {V : Type}

structure Price (V : Type) where
  b : V → ℤ
  e : V → V → ℤ
  symm : ∀ u v, e u v = e v u

variable (P : Price V)

def term (f : V → ℤ) (o : Option V) : ℤ := o.elim 0 f

def links (e : V → V → ℤ) : List V → ℤ
  | [] => 0
  | x :: l => term (e x) l.head? + links e l

def value (p : List V) : ℤ :=
  term P.b p.head? + links P.e p + term P.b p.getLast?

def wing (v : V) (p : List V) : ℤ :=
  term (P.e v) p.head? + links P.e p + P.b (p.getLast?.getD v)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma links_snoc (l : List V) (v : V) :
    links P.e (l ++ [v]) = links P.e l + term (P.e v) l.getLast? := by
  induction l with
  | nil => simp [links, term]
  | cons a l ih =>
    cases l with
    | nil => simp [links, term, P.symm a v]
    | cons b l =>
      rw [List.cons_append, links, ih, links.eq_2 P.e a (b :: l)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma links_reverse (l : List V) : links P.e l.reverse = links P.e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, links_snoc, ih, List.getLast?_reverse, links, add_comm]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma links_split (a b : List V) (v : V) :
    links P.e (a ++ v :: b) = links P.e a + term (P.e v) a.getLast? + links P.e (v :: b) := by
  induction a with
  | nil => simp [links, term]
  | cons x a ih =>
    cases a with
    | nil => simp [links, term, P.symm x v]
    | cons y a =>
      rw [List.cons_append, links, ih, links.eq_2 P.e x (y :: a)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma split_value (a b : List V) (v : V) :
    value P (a.reverse ++ v :: b) = wing P v a + wing P v b := by
  unfold value wing
  rw [links_split, links_reverse, List.getLast?_reverse, links.eq_2 P.e v b]
  have h : term P.b (a.reverse ++ v :: b).head? = P.b (a.getLast?.getD v) := by
    rw [List.head?_append, List.head?_reverse]; cases a.getLast? <;> rfl
  have k : term P.b (a.reverse ++ v :: b).getLast? = P.b (b.getLast?.getD v) := by
    simp [List.getLast?_append, List.getLast?_cons, term]
  rw [h,k]; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma value_reverse (l : List V) : value P l.reverse = value P l := by
  unfold value
  rw [links_reverse, List.head?_reverse, List.getLast?_reverse]; omega

variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

def gain (v x : V) : ℤ := if G.Adj v x then max 0 (P.b v + P.e v x - P.b x) else 0

def shift (v : V) : Price V where
  b x := 2 * P.b x + gain P G v x
  e x y := 2 * P.e x y - (if x = v then gain P G v y else 0) -
    (if y = v then gain P G v x else 0)
  symm x y := by rw [P.symm x y]; omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma links_shift (v : V) {p : List V} (h : v ∉ p) :
    links (shift P G v).e p = 2 * links P.e p := by
  induction p with
  | nil => simp [links]
  | cons a p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [links, links, ih h.2]
    cases p with
    | nil => simp [term]
    | cons b p =>
      have ha : a ≠ v := Ne.symm h.1
      have hb : b ≠ v := fun t => h.2 (by simp [t])
      simp only [List.head?_cons, term, Option.elim_some, shift, if_neg ha, if_neg hb]
      omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma wing_shift (v : V) (a : List V) (h : v ∉ a) (c : (v :: a).IsChain G.Adj) :
    ∃ z : List V, z.Perm a ∧ (v :: z).IsChain G.Adj ∧
      wing (shift P G v) v a ≤ 2 * wing P v z := by
  cases a with
  | nil =>
    refine ⟨[], .refl _, c, ?_⟩
    simp [wing, shift, gain, links, term]
  | cons x l =>
    let y := (l.getLast?).getD x
    have hx : x ≠ v := fun e => h (by simp [e])
    have eq : wing (shift P G v) v (x :: l) =
        2 * wing P v (x :: l) + gain P G v y - gain P G v x := by
      unfold wing
      rw [links_shift P G v h]
      simp only [List.head?_cons, List.getLast?_cons, Option.getD_some, term, Option.elim_some,
        shift, if_neg hx]
      dsimp [y]; omega
    by_cases d : gain P G v y ≤ gain P G v x
    · exact ⟨x :: l, .refl _, c, by omega⟩
    have hp : G.Adj v y := by
      by_contra hh
      simp only [gain, if_neg hh, if_pos c.rel] at d
      omega
    have e : wing P v (x :: l).reverse =
        wing P v (x :: l) + (P.b v + P.e v y - P.b y) - (P.b v + P.e v x - P.b x) := by
      unfold wing
      rw [links_reverse, List.getLast?_reverse, List.head?_reverse]
      simp only [List.getLast?_cons, List.head?_cons, Option.getD_some, term, Option.elim_some]
      dsimp [y]; omega
    refine ⟨(x :: l).reverse, List.reverse_perm _, ?_, ?_⟩
    · apply List.IsChain.cons
      · rw [List.isChain_reverse]
        exact List.IsChain.imp (fun {_ _} h' => h'.symm) (List.isChain_cons_cons.mp c).2
      · simpa [List.head?_reverse, List.getLast?_cons, y] using hp
    · simp only [gain, if_pos hp, if_pos c.rel] at d eq
      omega

def capped (L : ℤ) := ∀ p : List V, p.Nodup → p.IsChain G.Adj → value P p ≤ L

omit [DecidableRel G.Adj] [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma split_chain (a b : List V) (v : V) :
    (a.reverse ++ v :: b).IsChain G.Adj ↔
      (v :: a).IsChain G.Adj ∧ (v :: b).IsChain G.Adj := by
  rw [List.isChain_append, List.isChain_reverse, List.getLast?_reverse, List.head?_cons]
  constructor
  · rintro ⟨ha,hb,e⟩
    refine ⟨List.IsChain.cons (ha.imp (fun {_ _} k => k.symm)) ?_,hb⟩
    exact fun y hy => (e y hy v rfl).symm
  · rintro ⟨ha,hb⟩
    refine ⟨List.IsChain.imp (fun {_ _} k => k.symm)
      (show a.IsChain G.Adj from ha.tail), hb, ?_⟩
    intro x hx y hy
    change some v = some y at hy
    obtain rfl := Option.some.inj hy
    cases a with
    | nil => contradiction
    | cons z l =>
      change some z = some x at hx
      obtain rfl := Option.some.inj hx
      exact ha.rel.symm

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma first_gain (v : V) {L : ℤ} (hb : capped P G L) (l : List V)
    (nd : l.Nodup) (hc : l.IsChain G.Adj) (hf : v ∉ l) :
    value P l + term (gain P G v) l.head? ≤ L := by
  have old := hb l nd hc
  cases l with
  | nil => simpa [term] using old
  | cons x xs =>
    by_cases adj : G.Adj v x
    · have he := hb (v :: x :: xs) (List.nodup_cons.mpr ⟨hf,nd⟩)
        (List.isChain_cons_cons.mpr ⟨adj,hc⟩)
      unfold value at he old ⊢
      rw [links] at he
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, gain,
        if_pos adj] at he old ⊢
      omega
    · simpa [gain, term, adj] using old

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma cap_shift (v : V) {L : ℤ} (hb : capped P G L) :
    capped (shift P G v) G (2 * L) := by
  intro p nd hc
  by_cases hv : v ∈ p
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hv
    rw [← List.reverse_reverse a] at nd hc ⊢
    have ha := (List.nodup_append.mp nd).2.2
    have h1 : v ∉ a.reverse := fun h => ha v (by simpa using h) v (by simp) rfl
    have h2 : v ∉ b := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    obtain ⟨c,d⟩ := (split_chain G a.reverse b v).mp hc
    obtain ⟨x,hx,cx,ex⟩ := wing_shift P G v a.reverse h1 c
    obtain ⟨y,hy,cy,ey⟩ := wing_shift P G v b h2 d
    have perm : (x.reverse ++ v :: y).Perm (a.reverse.reverse ++ v :: b) :=
      ((List.reverse_perm x).trans (hx.trans (List.reverse_perm a.reverse).symm)).append (hy.cons v)
    have h := hb _ (perm.nodup_iff.mpr nd) ((split_chain G x y v).mpr ⟨cx,cy⟩)
    rw [split_value] at h ⊢
    omega
  · have first := first_gain P G v hb p nd hc hv
    have last := first_gain P G v hb p.reverse (List.nodup_reverse.mpr nd)
      (List.isChain_reverse.mpr (hc.imp (fun {_ _} k => k.symm)))
      (by simpa using hv)
    rw [value_reverse, List.head?_reverse] at last
    have mult (o : Option V) : term (shift P G v).b o =
        2 * term P.b o + term (gain P G v) o := by
      cases o <;> simp [term,shift]
    unfold value at first last ⊢
    rw [mult,mult,links_shift P G v hv]
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma edge_drop {v w : V} (h : G.Adj v w) :
    (shift (shift P G v) G w).e v w ≤ 0 := by
  have e := P.symm v w
  have hv := h.ne
  have hw := hv.symm
  simp only [shift, gain, if_pos h, if_pos h.symm, if_neg hv, if_neg hw,
    G.loopless.irrefl, ↓reduceIte]
  omega

variable [Fintype V]
def score : ℤ := (∑ x, 2 * P.b x) + ∑ x, ∑ y, if G.Adj x y then P.e x y else 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma score_shift (v : V) : score (shift P G v) G = 2 * score P G := by
  have id (x y : V) : (if G.Adj x y then (shift P G v).e x y else 0) =
      2 * (if G.Adj x y then P.e x y else 0) -
        (if x = v then gain P G v y else 0) -
        (if y = v then gain P G v x else 0) := by
    by_cases h : G.Adj x y
    · simp [shift,h]
    by_cases a : x = v
    · subst x; simp [gain,h]
    by_cases b : y = v
    · subst y
      have hn : ¬G.Adj v x := fun t => h t.symm
      simp [gain,h,hn,a]
    simp [h,a,b]
  have su : (∑ x, ∑ y, if x = v then gain P G v y else 0) =
      ∑ x, gain P G v x := by rw [sum_comm]; simp
  have st : (∑ x, ∑ y, if y = v then gain P G v x else 0) =
      ∑ x, gain P G v x := by simp
  unfold score
  simp only [id, sum_sub_distrib, su, st, ← mul_sum]
  simp only [shift, sum_add_distrib, ← mul_sum]
  omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma score_delete {v w : V} (h : P.e v w ≤ 0)
    [DecidableRel (G.deleteEdges {s(v,w)}).Adj] :
    score P G ≤ score P (G.deleteEdges {s(v,w)}) := by
  unfold score
  apply add_le_add_right
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases a : G.Adj x y
  · rw [if_pos a]
    split
    · exact le_rfl
    · rename_i no
      have bad : s(x,y) = s(v,w) := by
        by_contra ne
        exact no (SimpleGraph.deleteEdges_adj.mpr ⟨a,ne⟩)
      rcases Sym2.eq_iff.mp bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · rw [P.symm]; exact h
  · simp [a]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma dual_bound (L : ℤ) (hb : capped P G L) :
    score P G ≤ L * Fintype.card V := by
  classical
  induction hk : G.edgeFinset.card using Nat.strongRecOn generalizing G P L with
  | ind k ih =>
    by_cases he : ∃ v w, G.Adj v w
    · obtain ⟨v,w,h⟩ := he
      let H := G.deleteEdges {s(v,w)}
      have hl : H < G := by
        refine lt_of_le_not_ge (SimpleGraph.deleteEdges_le _) (fun rev => ?_)
        exact (SimpleGraph.deleteEdges_adj.mp (rev h)).2 rfl
      have sh : H.edgeFinset.card < k := by
        rw [← hk]
        exact Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hl)
      let Q := shift (shift P G v) G w
      have cap : capped Q H (2 * (2 * L)) := by
        intro p nd ch
        exact cap_shift _ G w (cap_shift P G v hb) p nd
          (ch.imp (fun {_ _} t => hl.le t))
      have step := ih H.edgeFinset.card sh Q H _ cap rfl
      have le := score_delete Q G (edge_drop P G h)
      change score Q G ≤ score Q H at le
      have eq : score Q G = 2 * (2 * score P G) := by
        unfold Q
        rw [score_shift, score_shift]
      rw [mul_assoc, mul_assoc] at step
      omega
    · have no (a b : V) : ¬ G.Adj a b := fun t => he ⟨_,_,t⟩
      have hv (a : V) : 2 * P.b a ≤ L := by
        have := hb [a] (by simp) (by simp)
        simpa [value, links, term, two_mul] using this
      simp only [score, if_neg (no _ _), Finset.sum_const_zero, add_zero]
      calc
        _ ≤ ∑ _ : V, L := Finset.sum_le_sum fun a _ => hv a
        _ = _ := by simp [mul_comm]

def pricing (w : V → ℕ) : Price V where
  b x := w x
  e x y := (w x : ℤ) + w y
  symm _ _ := add_comm _ _

omit [DecidableEq V] [Fintype V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma value_pricing (w : V → ℕ) (p : List V) :
    value (pricing w) p = 2 * ((p.map w).sum : ℤ) := by
  induction p with
  | nil => simp [value, links, term]
  | cons a p ih =>
    cases p with
    | nil => simp [value, links, term, pricing, two_mul]
    | cons b p =>
      unfold value at ih ⊢
      rw [links]
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, pricing,
        List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      omega

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma score_pricing (w : V → ℕ) :
    score (pricing w) G = 2 * ((∑ x, w x * (G.degree x + 1)) : ℕ) := by
  have sym :
      (∑ x, ∑ y, if G.Adj x y then (w y : ℤ) else 0) =
      (∑ x, ∑ y, if G.Adj x y then (w x : ℤ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      if_congr (G.adj_comm y x) rfl rfl
  have rows (x : V) : (∑ y, if G.Adj x y then (w x : ℤ) else 0) =
      (w x : ℤ) * (G.degree x : ℤ) := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  have spl (x y : V) :
      (if G.Adj x y then (pricing w).e x y else 0) =
      (if G.Adj x y then (w x : ℤ) else 0) + (if G.Adj x y then (w y : ℤ) else 0) := by
    split <;> simp [pricing]
  unfold score
  simp only [spl, Finset.sum_add_distrib, sym, rows]
  simp only [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_add, mul_add, mul_one, ← Finset.mul_sum, pricing]
  omega

end Erdos556.PPDC.Dual

namespace Erdos556.PPDC
open Dual

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem weighted_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (l : ℕ)
    (budget : ∀ p : List V, p.Nodup → p.IsChain G.Adj → (p.map w).sum ≤ l) :
    (∑ x, w x * (G.degree x + 1)) ≤ l * Fintype.card V := by
  classical
  have hb : capped (pricing w) G (2 * (l : ℤ)) := by
    intro p nd ch
    rw [value_pricing]
    have := budget p nd ch
    omega
  have bound := dual_bound (pricing w) G _ hb
  rw [score_pricing, mul_assoc, ← Nat.cast_mul] at bound
  omega

end Erdos556.PPDC
end

-- OddFamilies
section
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {g r b : Color}
variable {A B S X : List (Vertex m)} {x u : Vertex m}

def contacts (c : Coloring m) (x : Vertex m) (r : Color) (A : List (Vertex m)) : Nat :=
  A.countP (fun a => decide (c.color x a = r))

def Clique (c : Coloring m) (r : Color) (A : List (Vertex m)) : Prop :=
  ∀ a ∈ A, ∀ z ∈ A, a ≠ z → c.color a z = r

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cliqueCycle (cl : Clique c r A) (nd : A.Nodup)
    {n : Nat} (hn : 2 ≤ n) (sn : n ≤ A.length) : HasMonoCycle c n := by
  refine ⟨fun i => A[i.val]'(by omega),r,
    fun _ _ e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  exact cl _ (List.getElem_mem _) _ (List.getElem_mem _)
    (fun e => next_ne_self hn i (Fin.ext ((List.getElem_inj nd).mp e.symm)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem twoContacts (nd : A.Nodup) (h : 2 ≤ contacts c x b A) :
    ∃ w ∈ A, ∃ z ∈ A, w ≠ z ∧ c.color x w = b ∧ c.color x z = b := by
  unfold contacts at h
  rw [List.countP_eq_length_filter] at h
  let p := fun a => decide (c.color x a = b)
  have aux : ∀ L : List (Vertex m), L.Nodup → 2 ≤ L.length →
      ∃ w ∈ L, ∃ z ∈ L, w ≠ z := by
    intro L d n
    refine ⟨L[0],List.getElem_mem _,L[1],List.getElem_mem _,?_⟩
    exact fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e)
  obtain ⟨w,hw,z,hz,ne⟩ := aux _ (nd.filter p) h
  rw [List.mem_filter] at hw hz
  exact ⟨w,hw.1,z,hz.1,ne,of_decide_eq_true hw.2,of_decide_eq_true hz.2⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem bothBlue (hk : 2 ≤ k)
    (na : A.Nodup) (nb : B.Nodup) (sa : k ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = b)
    (xa : x ∉ A) (xb : x ∉ B)
    (ha : ∃ a ∈ A, c.color x a = b)
    (hb : ∃ y ∈ B, c.color x y = b) : HasMonoCycle c (2*k+1) := by
  obtain ⟨a,ma,ea⟩ := ha
  obtain ⟨y,my,ey⟩ := hb
  obtain ⟨z,mz,nz⟩ : ∃ z ∈ B, z ≠ y := by
    by_contra! bad
    have sub : B ⊆ [y] := by intro z hz; simp [bad z hz]
    have h := nb.length_le_of_subset sub
    simp at h
    omega
  refine equalityObstruction (x := x) (u := a) hk (na.erase a) nb ?_ sb
    (fun i hi j hj => join i (List.mem_of_mem_erase hi) j hj) ?_ ?_
    (fun e => xa (e.symm ▸ ma)) ea mz my nz (join a ma z mz).2
    ((c.symmetric y x).trans ey)
  · rw [List.length_erase_of_mem ma]; omega
  · intro i hi
    exact ⟨fun e => xa (e ▸ List.mem_of_mem_erase hi),
      fun e => na.not_mem_erase (e ▸ hi)⟩
  · intro j hj
    exact ⟨fun e => xb (e ▸ hj),(join a ma j hj).1.symm⟩

structure Restored (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) where
  red : Color
  blue : Color
  palette : ∀ e : Color, e = red ∨ e = blue ∨ e = g
  u : Vertex m
  A : List (Vertex m)
  B : List (Vertex m)
  order : S.Perm (u :: (A ++ B))
  nd : S.Nodup
  bigA : k ≤ A.length
  bigB : k ≤ B.length
  smallA : (u :: A).length ≤ 2*k
  smallB : B.length ≤ 2*k
  clA : Clique c red (u :: A)
  clB : Clique c red B
  join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue
  side : ∀ j ∈ B, c.color u j = red ∨ c.color u j = blue

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem contactsBound (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g) :
    A.length ≤ contacts c x r A + contacts c x b A + contacts c x g A := by
  unfold contacts
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
    rcases palette (c.color x a) with h|h|h <;> rw [if_pos h] <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem contactZero (h : ¬ ∃ y ∈ A, c.color x y = b) :
    contacts c x b A = 0 := by
  apply List.countP_eq_zero.mpr
  exact fun y hy e => h ⟨y,hy,of_decide_eq_true e⟩

def Eligible (c : Coloring m) (r : Color) (k : Nat)
    (C : List (Vertex m)) (x : Vertex m) : Prop :=
  2*k - C.length + 2 ≤ contacts c x r C

def Restored.assignable (T : Restored c g k S) (x : Vertex m) : Prop :=
  Eligible c T.red k (T.u :: T.A) x ∨ Eligible c T.red k T.B x

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Restored.localFloor (T : Restored c g k S) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (out : x ∉ S)
    (miss : ¬ T.assignable x) :
    2*k ≤ contacts c x g S + 2*(4*k-S.length) + 1 := by
  have nd := T.order.nodup T.nd
  rw [List.nodup_cons,List.nodup_append] at nd
  have na := nd.2.1
  have nb := nd.2.2.1
  have ho : x ∉ T.u :: (T.A ++ T.B) := fun h => out (T.order.mem_iff.mpr h)
  simp only [List.mem_cons,List.mem_append,not_or] at ho
  have leA := T.smallA
  rw [List.length_cons] at leA
  have leB := T.smallB
  have len := T.order.length_eq
  rw [List.length_cons,List.length_append] at len
  have cA := contactsBound (A := T.A) (c := c) (x := x) T.palette
  have cB := contactsBound (A := T.B) (c := c) (x := x) T.palette
  have hredA : contacts c x T.red T.A + (if c.color x T.u = T.red then 1 else 0)
      ≤ 2*k - (T.A.length+1) + 1 := by
    have h : ¬ Eligible c T.red k (T.u :: T.A) x := fun e => miss (.inl e)
    simp only [Eligible,List.length_cons,contacts,List.countP_cons,decide_eq_true_eq] at h
    unfold contacts
    omega
  have hredB : contacts c x T.red T.B ≤ 2*k - T.B.length + 1 := by
    have h : ¬ Eligible c T.red k T.B x := fun e => miss (.inr e)
    unfold Eligible at h
    omega
  have gr : contacts c x g S = contacts c x g T.A + contacts c x g T.B +
      (if c.color x T.u = g then 1 else 0) := by
    unfold contacts
    rw [T.order.countP_eq,List.countP_cons,List.countP_append]
    simp only [decide_eq_true_eq]
  by_cases hb : ∃ y ∈ T.B, c.color x y = T.blue
  · have ha : ¬ ∃ a ∈ T.A, c.color x a = T.blue :=
      fun h => avoid (bothBlue hk na nb T.bigA T.bigB T.join ho.2.1 ho.2.2 h hb)
    have zero := contactZero ha
    by_contra bad
    have full : T.B.length = 2*k := by omega
    have xu : c.color x T.u = T.blue := by
      rcases T.palette (c.color x T.u) with e|e|e
      · rw [if_pos e] at hredA; omega
      · exact e
      · rw [if_pos e] at gr; omega
    have ub : ∃ y ∈ T.B, c.color T.u y = T.blue := by
      by_contra! h
      have red : ∀ y ∈ T.B, c.color T.u y = T.red :=
        fun y hy => (T.side y hy).resolve_right (h y hy)
      have cl : Clique c T.red (T.u :: T.B) := by
        intro a ha z hz ne
        rcases List.mem_cons.mp ha with rfl|ha <;>
          rcases List.mem_cons.mp hz with rfl|hz
        · exact absurd rfl ne
        · exact red z hz
        · rw [c.symmetric]; exact red a ha
        · exact T.clB a ha z hz ne
      have d : (T.u :: T.B).Nodup :=
        List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_append_right _ h),nb⟩
      exact avoid (cliqueCycle cl d (by omega) (by simp [full]))
    have xb := twoContacts (c := c) (b := T.blue) (x := x) nb (by omega)
    have outs : ∀ z ∈ T.A ++ T.B, z ≠ x ∧ z ≠ T.u := by
      intro z hz
      exact ⟨fun e => out (T.order.mem_iff.mpr (List.mem_cons_of_mem _ (e ▸ hz))),
        fun e => nd.1 (e ▸ hz)⟩
    exact avoid (repairedJoin hk na nb (by have := T.bigA; omega) T.bigB T.join
      (fun i hi => outs i (List.mem_append_left _ hi))
      (fun j hj => outs j (List.mem_append_right _ hj)) ho.1 xu ub xb)
  · have zero := contactZero hb
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem eligibleCapacity (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (size : A.length ≤ 2*k) (cl : Clique c r A)
    (nd : (X ++ A).Nodup) :
    X.countP (fun x => decide (2*k - A.length + 2 ≤ contacts c x r A)) ≤
      2*k - A.length := by
  let d := 2*k - A.length
  let p := fun x => decide (d + 2 ≤ contacts c x r A)
  change X.countP p ≤ d
  rw [List.countP_eq_length_filter]
  by_contra! h
  let Y := (X.filter p).take (d+1)
  have sub : ∀ y ∈ Y, y ∈ X ∧ p y = true :=
    fun _ hy => List.mem_filter.mp (List.mem_of_mem_take hy)
  obtain ⟨nx,na,dis⟩ := List.nodup_append.mp nd
  have dy : (Y ++ A).Nodup :=
    List.nodup_append.mpr ⟨(nx.filter p).sublist (List.take_sublist _ _),na,
      fun a ha => dis a (sub a ha).1⟩
  refine avoid (repairedInsertion (d := d) hk (by unfold d; omega)
    (by simp only [Y,List.length_take]; omega) dy cl ?_)
  intro x hx
  let q := fun y => decide (c.color x y = r)
  refine ⟨A.filter q,na.filter q,fun _ h => (List.mem_filter.mp h).1,?_,
    fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2⟩
  have hr : d+2 ≤ contacts c x r A := of_decide_eq_true (sub x hx).2
  rwa [contacts,List.countP_eq_length_filter] at hr

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem countCover (p q s : Vertex m → Bool)
    (h : ∀ x ∈ X, p x = true → q x = true ∨ s x = true) :
    X.countP p ≤ X.countP q + X.countP s := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.countP_cons]
    split
    · rcases hx (by assumption) with e|e <;> rw [if_pos e] <;> omega
    · omega

def demand (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m))
    (x : Vertex m) : Bool :=
  decide (3*k + 2 ≤ S.length ∧ contacts c x g S + 2*(4*k-S.length) + 1 < 2*k)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sideCapacity (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : (X ++ S).Nodup)
    (structureOn : 3*k+2 ≤ S.length → Nonempty (Restored c g k S)) :
    X.countP (demand c g k S) ≤ 4*k - S.length := by
  by_cases h : 3*k+2 ≤ S.length
  · obtain ⟨T⟩ := structureOn h
    obtain ⟨nx,_,dis⟩ := List.nodup_append.mp nd
    have out : ∀ x ∈ X, x ∉ S := fun x hx hs => dis x hx x hs rfl
    have nd' : (X ++ (T.u :: T.A) ++ T.B).Nodup := by
      rw [List.append_assoc,List.cons_append]
      exact ((List.Perm.refl X).append T.order).nodup nd
    obtain ⟨da,db,disb⟩ := List.nodup_append.mp nd'
    have dxb := List.nodup_append.mpr
      ⟨nx,db,fun x hx => disb x (List.mem_append_left _ hx)⟩
    have ca := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallA T.clA da
    have cb := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallB T.clB dxb
    have cover := countCover (X := X) (demand c g k S)
      (fun x => decide (2*k-(T.u :: T.A).length+2 ≤ contacts c x T.red (T.u :: T.A)))
      (fun x => decide (2*k-T.B.length+2 ≤ contacts c x T.red T.B)) (by
        intro x hx e
        have lt := (of_decide_eq_true e).2
        have yes : T.assignable x := by
          by_contra no
          exact Nat.not_lt_of_ge (T.localFloor hk avoid (out x hx) no) lt
        simpa only [decide_eq_true_eq, Restored.assignable, Eligible] using yes)
    have len := T.order.length_eq
    rw [List.length_cons,List.length_append] at len
    have sa := T.smallA
    have sb := T.smallB
    have la : (T.u :: T.A).length = T.A.length + 1 := rfl
    omega
  · have z : X.countP (demand c g k S) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun x _ e => h (of_decide_eq_true e).1
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem assignmentFloor {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (order : A.length + B.length + X.length = 8*k+1)
    (sa : A.length ≤ 4*k) (sb : B.length ≤ 4*k)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (left : 3*k+2 ≤ A.length → Nonempty (Restored c g k A))
    (right : 3*k+2 ≤ B.length → Nonempty (Restored c g k B))
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  by_contra! bad
  have cover := countCover (X := X) (fun _ => true) (demand c g k A) (demand c g k B)
    (by
      intro x hx _
      by_contra! no
      simp only [demand, ne_eq, decide_eq_true_eq,not_and,not_lt] at no
      exact contactContradiction hk order sa sb bad (cap x hx) no.1 no.2)
  rw [List.countP_true] at cover
  have ca := sideCapacity (by omega : 2 ≤ k) avoid na left
  have cb := sideCapacity (by omega : 2 ≤ k) avoid nb right
  omega

def SideSplit (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
    Clique c r A ∧ Clique c r B ∧ ∀ i ∈ A, ∀ j ∈ B, c.color i j = b

def Free (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∀ a ∈ S, ∀ z ∈ S, a ≠ z → c.color a z ≠ g

def SideLaw (c : Coloring m) (g : Color) (k : Nat) : Prop :=
  ∀ S : List (Vertex m), S.Nodup → Free c g S →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 → SideSplit c g S

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cliqueBound (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : A.Nodup) (cl : Clique c r A) : A.length ≤ 2*k := by
  by_contra! h
  exact avoid (cliqueCycle cl nd (by omega) h)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem putBack (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S)
    (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (p : S.Perm (u :: (A ++ B)))
    (ca : Clique c r A) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b)
    (ba : k ≤ A.length) (bb : k ≤ B.length)
    (miss : ¬ ∃ a ∈ A, c.color u a = b) :
    Nonempty (Restored c g k S) := by
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have ru : ∀ z ∈ A ++ B, c.color u z = r ∨ c.color u z = b := by
    intro z hz
    rcases palette (c.color u z) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact False.elim (free u (p.mem_iff.mpr (by simp)) z
        (p.mem_iff.mpr (List.mem_cons_of_mem _ hz)) (fun e => d.1 (e.symm ▸ hz)) h)
  have red : ∀ z ∈ A, c.color u z = r := by
    intro z hz
    exact (ru z (List.mem_append_left _ hz)).resolve_right (fun e => miss ⟨z,hz,e⟩)
  have cc : Clique c r (u :: A) := by
    intro a ha z hz ne
    rcases List.mem_cons.mp ha with rfl|ha1 <;> rcases List.mem_cons.mp hz with rfl|hz1
    · exact absurd rfl ne
    · exact red z hz1
    · rw [c.symmetric]; exact red a ha1
    · exact ca a ha1 z hz1 ne
  have dn := List.nodup_cons.mpr
    ⟨show u ∉ A from fun h => d.1 (List.mem_append_left _ h),d.2.1⟩
  exact ⟨⟨r,b,palette,u,A,B,p,nd,ba,bb,
    cliqueBound (by omega) avoid dn cc,cliqueBound (by omega) avoid d.2.2.1 cb,
    cc,cb,(fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩),
    fun j hj => ru j (List.mem_append_right _ hj)⟩⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem restoreSide (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (split : SideSplit c g S) :
    Nonempty (Restored c g k S) := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,p,ca,cb,join⟩ := split
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have a := cliqueBound (by omega) avoid d.2.1 ca
  have t := cliqueBound (by omega) avoid d.2.2.1 cb
  have len := p.length_eq
  rw [List.length_cons,List.length_append] at len
  by_cases h : ∃ z ∈ A, c.color u z = b
  · have miss : ¬ ∃ z ∈ B, c.color u z = b := by
      intro h'
      exact avoid (bothBlue hk d.2.1 d.2.2.1 (by omega) (by omega)
        (fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩)
        (fun hh => d.1 (List.mem_append_left _ hh))
        (fun hh => d.1 (List.mem_append_right _ hh)) h h')
    exact putBack hk avoid nd free palette (p.trans (List.perm_append_comm.cons u)) cb ca
      (fun i hi j hj => (c.symmetric i j).trans (join j hj i hi)) (by omega) (by omega) miss
  · exact putBack hk avoid nd free palette p ca cb join (by omega) (by omega) h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sideBound (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (law : SideLaw c g k) (nd : S.Nodup) (free : Free c g S) :
    S.length ≤ 4*k ∧ (3*k+2 ≤ S.length → Nonempty (Restored c g k S)) := by
  have size : S.length ≤ 4*k := by
    by_contra! bad
    let V := S.take (4*k+1)
    have len : V.length = 4*k+1 := by simp only [V,List.length_take]; omega
    have d : V.Nodup := nd.sublist (List.take_sublist _ _)
    have f : Free c g V :=
      fun a ha z hz => free a (List.mem_of_mem_take ha) z (List.mem_of_mem_take hz)
    obtain ⟨T⟩ := restoreSide hk avoid d f (by omega) (law V d f (by omega) (by omega))
    have ha := T.smallA
    have hb := T.smallB
    have le := T.order.length_eq
    rw [List.length_cons] at ha
    rw [List.length_cons,List.length_append] at le
    omega
  exact ⟨size,fun h => restoreSide hk avoid nd free h (law S nd free h (by omega))⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem correctedAssignment {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (law : SideLaw c g k)
    (order : A.length + B.length + X.length = 8*k+1)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (fa : Free c g A) (fb : Free c g B)
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  obtain ⟨sa,a⟩ := sideBound (by omega) avoid law (List.nodup_append.mp na).2.1 fa
  obtain ⟨sb,b⟩ := sideBound (by omega) avoid law (List.nodup_append.mp nb).2.1 fb
  exact assignmentFloor hk avoid order sa sb na nb a b cap

end Erdos556.Repair
end
